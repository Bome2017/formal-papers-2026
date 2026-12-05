module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Alvarez Cruz, E. A. Alvarez Gutierrez,
   "A generalized monoid of infinite words: asymptotic prefix-suffix quotients and algebraic
   structure", arXiv:2608.20444v1, https://arxiv.org/abs/2608.20444. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2608_20444.AlgebraicStructure

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Colombeau Complex Numbers, Logarithmic-Prefix Moulds, and Absorption (`arXiv:2608.20444v1`)

This module formalizes the Colombeau algebra of generalized complex numbers, logarithmic-prefix
word functionals and their window invariance criterion, classical divergence of the first-letter
observable on the dyadically oscillating net, generalized multiplicative and additive mould
evaluations, and right and left absorption for logarithmically long generalized words
(`arXiv:2608.20444v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.20444».IsModerateComplexNet`,
  `Papers.«arxiv-2608.20444».moderateComplexSubalgebra`,
  `Papers.«arxiv-2608.20444».IsNegligibleComplexNet`,
  `Papers.«arxiv-2608.20444».negligibleComplexIdeal`,
  `Papers.«arxiv-2608.20444».GeneralizedComplex`,
  `Papers.«arxiv-2608.20444».mkGeneralizedComplex`: Colombeau algebra `ℰ_M(ℂ) / 𝒩(ℂ)` over `(0, 1]`.
* `Papers.«arxiv-2608.20444».IsLogPrefixInvariant`,
  `Papers.«arxiv-2608.20444».MapsModerateToModerate`,
  `Papers.«arxiv-2608.20444».liftLogPrefixFunctional`,
  `Papers.«arxiv-2608.20444».exists_not_wellDefined_invWindow_succ`,
  `Papers.«arxiv-2608.20444».exists_not_wellDefined_of_superlog_window`: descent of
  logarithmic-prefix functionals and failure on superlogarithmic windows.
* `Papers.«arxiv-2608.20444».firstLetterObservable`,
  `Papers.«arxiv-2608.20444».not_exists_tendsto_firstLetterObservable_oscillatingRawNet`,
  `Papers.«arxiv-2608.20444».generalizedFirstLetterObservable`: classical divergence and
  generalized descent of the first-letter observable.
* `Papers.«arxiv-2608.20444».shiftedInvMould`, `Papers.«arxiv-2608.20444».shiftedInvLogNet`,
  `Papers.«arxiv-2608.20444».generalizedShiftedInvMould`,
  `Papers.«arxiv-2608.20444».additiveLogPrefixMould`,
  `Papers.«arxiv-2608.20444».generalizedAdditiveLogPrefixMould`: generalized multiplicative and
  additive mould evaluations.
* `Papers.«arxiv-2608.20444».liftLogPrefixFunctional_mul_right_of_eventually_logWindow_le`,
  `Papers.«arxiv-2608.20444».generalizedShiftedInvMould_mul_right_of_eventually_logWindow_le`,
  `Papers.«arxiv-2608.20444».not_eventually_logWindow_le_of_eq_iota`,
  `Papers.«arxiv-2608.20444».generalizedReversedShiftedInvMould_mul_left_of_eventually_logWindow_le`
  — right and left absorption for logarithmically long generalized words.

## Source correspondence

* `\label{sec:alg_prop}` — `IsModerateComplexNet`, `moderateComplexSubalgebra`,
  `IsNegligibleComplexNet`, `negligibleComplexIdeal`, `GeneralizedComplex`, `mkGeneralizedComplex`.
* `\label{prop:invariance_window}` — `liftLogPrefixFunctional`, `liftEventuallyLogPrefixFunctional`,
  `exists_not_wellDefined_invWindow_succ`, `exists_not_wellDefined_of_superlog_window`.
* `\label{prop:classical_fail}` — `firstLetterObservable`,
  `not_exists_tendsto_firstLetterObservable_oscillatingRawNet`, `generalizedFirstLetterObservable`.
* `\label{thm:well_def_open}` — `shiftedInvMould`, `shiftedInvLogNet`,
  `isModerateComplexNet_shiftedInvLogNet`, `generalizedShiftedInvMould`.
* `\label{ex:additive_mould}` — `additiveLogPrefixMould`, `generalizedAdditiveLogPrefixMouldOfBdd`,
  `generalizedAdditiveLogPrefixMould`.
* `\label{prop:right_absorption}`, `\label{sec:right_absorption}` —
  `liftLogPrefixFunctional_mul_right_of_eventually_logWindow_le`,
  `generalizedShiftedInvMould_mul_right_of_eventually_logWindow_le`,
  `exists_generalizedShiftedInvMould_mul_eq_and_mul_ne`, `not_eventually_logWindow_le_of_eq_iota`,
  `reversedShiftedInvMould`, `generalizedReversedShiftedInvMould`,
  `generalizedReversedShiftedInvMould_mul_left_of_eventually_logWindow_le`.
-/

public section

namespace Papers.arxiv_2608_20444

open Filter Topology

/-! ### 1. Colombeau algebra of generalized complex numbers -/

private theorem zpow_neg_natCast_mono (ε : Ioc01) {m n : ℕ} (hmn : m ≤ n) :
    (ε : ℝ) ^ (-(m : ℤ)) ≤ (ε : ℝ) ^ (-(n : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
  exact pow_le_pow_right₀ (inv_ge_one ε) hmn

/-- A net `z : Ioc01 → ℂ` is moderate (`z ∈ ℰ_M(ℂ)`) if `‖z ε‖ = O(ε^{-N})` as `ε → 0⁺`. -/
def IsModerateComplexNet (z : Ioc01 → ℂ) : Prop :=
  ∃ N : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → ‖z ε‖ ≤ C * (ε : ℝ) ^ (-(N : ℤ))

theorem isModerateComplexNet_def (z : Ioc01 → ℂ) :
    IsModerateComplexNet z =
      (∃ N : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        ‖z ε‖ ≤ C * (ε : ℝ) ^ (-(N : ℤ))) := by rfl

@[grind =]
theorem isModerateComplexNet_iff {z : Ioc01 → ℂ} :
    IsModerateComplexNet z ↔
      ∃ N : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        ‖z ε‖ ≤ C * (ε : ℝ) ^ (-(N : ℤ)) := by rfl

/-- Every constant complex net is moderate with growth exponent `0`. -/
theorem isModerateComplexNet_const (c : ℂ) : IsModerateComplexNet (fun _ : Ioc01 ↦ c) :=
  ⟨0, ‖c‖ + 1, by positivity, 1, zero_lt_one, fun _ _ ↦ by
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]; linarith⟩

@[simp]
theorem isModerateComplexNet_zero : IsModerateComplexNet (0 : Ioc01 → ℂ) :=
  isModerateComplexNet_const 0

@[simp]
theorem isModerateComplexNet_one : IsModerateComplexNet (1 : Ioc01 → ℂ) :=
  isModerateComplexNet_const 1

/-- Moderate complex nets are closed under pointwise addition. -/
theorem IsModerateComplexNet.add {z w : Ioc01 → ℂ} (hz : IsModerateComplexNet z)
    (hw : IsModerateComplexNet w) : IsModerateComplexNet (z + w) := by
  obtain ⟨N₁, C₁, hC₁, ε₁, hε₁, h₁⟩ := hz
  obtain ⟨N₂, C₂, hC₂, ε₂, hε₂, h₂⟩ := hw
  refine ⟨max N₁ N₂, C₁ + C₂, add_pos hC₁ hC₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  have hz' := (h₁ ε (hε.trans_le (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_left (zpow_neg_natCast_mono ε (le_max_left N₁ N₂)) hC₁.le)
  have hw' := (h₂ ε (hε.trans_le (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left (zpow_neg_natCast_mono ε (le_max_right N₁ N₂)) hC₂.le)
  exact (norm_add_le _ _).trans
    (by linarith [add_mul C₁ C₂ ((ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)))])

/-- Moderate complex nets are closed under pointwise negation. -/
theorem IsModerateComplexNet.neg {z : Ioc01 → ℂ} (hz : IsModerateComplexNet z) :
    IsModerateComplexNet (-z) := by
  obtain ⟨N, C, hC, ε₀, hε₀, h⟩ := hz
  exact ⟨N, C, hC, ε₀, hε₀, fun ε hε ↦ by simpa only [Pi.neg_apply, norm_neg] using h ε hε⟩

/-- Moderate complex nets are closed under pointwise subtraction. -/
theorem IsModerateComplexNet.sub {z w : Ioc01 → ℂ} (hz : IsModerateComplexNet z)
    (hw : IsModerateComplexNet w) : IsModerateComplexNet (z - w) := by
  simpa only [sub_eq_add_neg] using hz.add hw.neg

/-- Moderate complex nets are closed under pointwise multiplication. -/
theorem IsModerateComplexNet.mul {z w : Ioc01 → ℂ} (hz : IsModerateComplexNet z)
    (hw : IsModerateComplexNet w) : IsModerateComplexNet (z * w) := by
  obtain ⟨N₁, C₁, hC₁, ε₁, hε₁, h₁⟩ := hz
  obtain ⟨N₂, C₂, hC₂, ε₂, hε₂, h₂⟩ := hw
  refine ⟨N₁ + N₂, C₁ * C₂, mul_pos hC₁ hC₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  have hprod := mul_le_mul (h₁ ε (hε.trans_le (min_le_left _ _)))
    (h₂ ε (hε.trans_le (min_le_right _ _))) (norm_nonneg _)
    (mul_nonneg hC₁.le (zpow_nonneg (Ioc01.coe_nonneg ε) _))
  calc
    ‖(z * w) ε‖ = ‖z ε‖ * ‖w ε‖ := by simp
    _ ≤ (C₁ * (ε : ℝ) ^ (-(N₁ : ℤ))) * (C₂ * (ε : ℝ) ^ (-(N₂ : ℤ))) := hprod
    _ = (C₁ * C₂) * (ε : ℝ) ^ (-((N₁ + N₂ : ℕ) : ℤ)) := by
      rw [Nat.cast_add, neg_add, zpow_add₀ (Ioc01.coe_ne_zero ε)]
      ring

/-- Moderate complex nets are closed under complex scalar multiplication. -/
theorem IsModerateComplexNet.smul (c : ℂ) {z : Ioc01 → ℂ} (hz : IsModerateComplexNet z) :
    IsModerateComplexNet (c • z) := (isModerateComplexNet_const c).mul hz

/-- The `ℂ`-subalgebra `ℰ_M(ℂ)` of moderate complex nets inside `Ioc01 → ℂ`. -/
def moderateComplexSubalgebra : Subalgebra ℂ (Ioc01 → ℂ) where
  carrier := {z | IsModerateComplexNet z}
  mul_mem' := IsModerateComplexNet.mul
  one_mem' := isModerateComplexNet_one
  add_mem' := IsModerateComplexNet.add
  zero_mem' := isModerateComplexNet_zero
  algebraMap_mem' := isModerateComplexNet_const

@[simp, grind =]
theorem mem_moderateComplexSubalgebra_iff {z : Ioc01 → ℂ} :
    z ∈ moderateComplexSubalgebra ↔ IsModerateComplexNet z := by rfl

/-- Type of moderate complex nets `ℰ_M(ℂ)`. -/
abbrev ModerateComplexNet : Type := ↥moderateComplexSubalgebra

/-- Bundle a net `z : Ioc01 → ℂ` with a moderation proof into `ModerateComplexNet`. -/
def ModerateComplexNet.ofModerate (z : Ioc01 → ℂ) (hz : IsModerateComplexNet z) :
    ModerateComplexNet := ⟨z, hz⟩

@[simp, grind =]
theorem ModerateComplexNet.coe_ofModerate (z : Ioc01 → ℂ) (hz : IsModerateComplexNet z) :
    (ModerateComplexNet.ofModerate z hz : Ioc01 → ℂ) = z := by rfl

/-- A net `z : Ioc01 → ℂ` is negligible (`z ∈ 𝒩(ℂ)`) if `‖z ε‖ = O(ε^m)` for all `m : ℕ`. -/
def IsNegligibleComplexNet (z : Ioc01 → ℂ) : Prop :=
  ∀ m : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → ‖z ε‖ ≤ C * (ε : ℝ) ^ m

theorem isNegligibleComplexNet_def (z : Ioc01 → ℂ) :
    IsNegligibleComplexNet z =
      (∀ m : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → ‖z ε‖ ≤ C * (ε : ℝ) ^ m) := by rfl

@[grind =]
theorem isNegligibleComplexNet_iff {z : Ioc01 → ℂ} :
    IsNegligibleComplexNet z ↔
      ∀ m : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → ‖z ε‖ ≤ C * (ε : ℝ) ^ m := by rfl

/-- Every negligible complex net is moderate (taking `m = 0`). -/
theorem IsNegligibleComplexNet.isModerateComplexNet {z : Ioc01 → ℂ}
    (hz : IsNegligibleComplexNet z) : IsModerateComplexNet z := by
  obtain ⟨C, hC, ε₀, hε₀, h0⟩ := hz 0
  exact ⟨0, C, hC, ε₀, hε₀, fun ε hε ↦ by simpa using h0 ε hε⟩

/-- Any complex net that vanishes for all sufficiently small `ε` is negligible. -/
theorem isNegligibleComplexNet_of_eventually_zero {z : Ioc01 → ℂ}
    (hz : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → z ε = 0) :
    IsNegligibleComplexNet z := by
  obtain ⟨ε₀, hε₀, hev⟩ := hz
  refine fun m ↦ ⟨1, zero_lt_one, ε₀, hε₀, fun ε hε ↦ ?_⟩
  rw [hev ε hε, norm_zero]; exact mul_nonneg zero_le_one (pow_nonneg (Ioc01.coe_nonneg ε) m)

@[simp]
theorem isNegligibleComplexNet_zero : IsNegligibleComplexNet (0 : Ioc01 → ℂ) :=
  isNegligibleComplexNet_of_eventually_zero ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩

/-- Negligible complex nets are closed under pointwise addition. -/
theorem IsNegligibleComplexNet.add {z w : Ioc01 → ℂ} (hz : IsNegligibleComplexNet z)
    (hw : IsNegligibleComplexNet w) : IsNegligibleComplexNet (z + w) := fun m ↦ by
  obtain ⟨C₁, hC₁, ε₁, hε₁, h₁⟩ := hz m
  obtain ⟨C₂, hC₂, ε₂, hε₂, h₂⟩ := hw m
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  exact (norm_add_le _ _).trans ((add_le_add (h₁ ε (hε.trans_le (min_le_left _ _)))
    (h₂ ε (hε.trans_le (min_le_right _ _)))).trans_eq (add_mul _ _ _).symm)

/-- Negligible complex nets are closed under pointwise negation. -/
theorem IsNegligibleComplexNet.neg {z : Ioc01 → ℂ} (hz : IsNegligibleComplexNet z) :
    IsNegligibleComplexNet (-z) := fun m ↦ by
  obtain ⟨C, hC, ε₀, hε₀, h⟩ := hz m
  exact ⟨C, hC, ε₀, hε₀, fun ε hε ↦ by simpa only [Pi.neg_apply, norm_neg] using h ε hε⟩

/-- Ideal absorption: `z ∈ ℰ_M(ℂ)` and `n ∈ 𝒩(ℂ)` imply `z * n ∈ 𝒩(ℂ)`. -/
theorem IsNegligibleComplexNet.mul_of_moderate_left {z n : Ioc01 → ℂ}
    (hz : IsModerateComplexNet z) (hn : IsNegligibleComplexNet n) :
    IsNegligibleComplexNet (z * n) := by
  obtain ⟨N, C, hC, ε₁, hε₁, hmod⟩ := hz
  intro m
  obtain ⟨Cm, hCm, ε₂, hε₂, hneg⟩ := hn (m + N)
  refine ⟨C * Cm, mul_pos hC hCm, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  have hprod := mul_le_mul (hmod ε (hε.trans_le (min_le_left _ _)))
    (hneg ε (hε.trans_le (min_le_right _ _))) (norm_nonneg _)
    (mul_nonneg hC.le (zpow_nonneg (Ioc01.coe_nonneg ε) _))
  have hcancel : (ε : ℝ) ^ (-(N : ℤ)) * (ε : ℝ) ^ (m + N) = (ε : ℝ) ^ m := by
    rw [← zpow_natCast (ε : ℝ) (m + N), ← zpow_add₀ (Ioc01.coe_ne_zero ε)]
    push_cast
    rw [show -(N : ℤ) + ((m : ℤ) + (N : ℤ)) = (m : ℤ) by ring, zpow_natCast]
  calc
    ‖(z * n) ε‖ = ‖z ε‖ * ‖n ε‖ := by simp
    _ ≤ (C * Cm) * (ε : ℝ) ^ m := hprod.trans_eq (by rw [← hcancel]; ring)

/-- Ideal `𝒩(ℂ)` of negligible complex nets inside `ModerateComplexNet`. -/
def negligibleComplexIdeal : Ideal ModerateComplexNet where
  carrier := {z | IsNegligibleComplexNet z.1}
  add_mem' {_ _} hz hw := hz.add hw
  zero_mem' := isNegligibleComplexNet_zero
  smul_mem' c {_} hn := IsNegligibleComplexNet.mul_of_moderate_left c.2 hn

@[simp, grind =]
theorem mem_negligibleComplexIdeal_iff {z : ModerateComplexNet} :
    z ∈ negligibleComplexIdeal ↔ IsNegligibleComplexNet z.1 := by rfl

/-- The constant complex net `1` is not negligible. -/
theorem not_isNegligibleComplexNet_one : ¬ IsNegligibleComplexNet (1 : Ioc01 → ℂ) := by
  intro h
  obtain ⟨C, hC, ε₀, hε₀, h1⟩ := h 1
  have hc1 : 1 / (2 * C + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let ε : Ioc01 := ⟨min (ε₀ / 2) (1 / (2 * C + 1)),
    lt_min (half_pos hε₀) (by positivity), (min_le_right _ _).trans hc1⟩
  have hbound := h1 ε ((min_le_left _ _).trans_lt (half_lt_self hε₀))
  simp only [Pi.one_apply, norm_one, pow_one] at hbound
  have hmul := mul_le_mul_of_nonneg_left (min_le_right (ε₀ / 2) (1 / (2 * C + 1))) hC.le
  have hlt : C * (1 / (2 * C + 1)) < 1 := by
    rw [mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  linarith

/-- Colombeau algebra `ℂ̃ = ℰ_M(ℂ) / 𝒩(ℂ)` of generalized complex numbers. -/
abbrev GeneralizedComplex : Type := ModerateComplexNet ⧸ negligibleComplexIdeal

/-- `GeneralizedComplex` is nontrivial because `1 ∉ 𝒩(ℂ)`. -/
instance instNontrivialGeneralizedComplex : Nontrivial GeneralizedComplex :=
  Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    not_isNegligibleComplexNet_one (mem_negligibleComplexIdeal_iff.mp
      (by rw [htop]; trivial : (1 : ModerateComplexNet) ∈ negligibleComplexIdeal))

/-- Canonical `ℂ`-algebra quotient map `ℰ_M(ℂ) →ₐ[ℂ] ℂ̃`. -/
def mkGeneralizedComplex : ModerateComplexNet →ₐ[ℂ] GeneralizedComplex :=
  Ideal.Quotient.mkₐ ℂ negligibleComplexIdeal

theorem mkGeneralizedComplex_def :
    mkGeneralizedComplex = Ideal.Quotient.mkₐ ℂ negligibleComplexIdeal := by rfl

@[grind =]
theorem mkGeneralizedComplex_eq_iff {z w : ModerateComplexNet} :
    mkGeneralizedComplex z = mkGeneralizedComplex w ↔
      IsNegligibleComplexNet (fun ε ↦ z.1 ε - w.1 ε) := by
  rw [mkGeneralizedComplex_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
    mem_negligibleComplexIdeal_iff]
  rfl

/-- Two moderate complex nets that agree for all sufficiently small `ε` define the same class in
`GeneralizedComplex`. -/
theorem mkGeneralizedComplex_eq_of_eventually_eq {z w : ModerateComplexNet}
    (h : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → z.1 ε = w.1 ε) :
    mkGeneralizedComplex z = mkGeneralizedComplex w := by
  obtain ⟨ε₀, hε₀, hev⟩ := h
  exact mkGeneralizedComplex_eq_iff.mpr
    (isNegligibleComplexNet_of_eventually_zero ⟨ε₀, hε₀, fun ε hε ↦ sub_eq_zero.mpr (hev ε hε)⟩)

/-! ### 2. Logarithmic-prefix functionals and window invariance criterion -/

private theorem getElem?_take_of_lt {α : Type*} (l : List α) {m k : ℕ} (hmk : m < k) :
    (l.take k)[m]? = l[m]? := by
  induction l generalizing k m with
  | nil => simp
  | cons _ xs ih =>
    cases k with
    | zero => omega
    | succ k => cases m with | zero => rfl | succ m => exact ih (by omega)

private theorem toList_of_pow_eq_rep {α : Type*} (a : α) (n : ℕ) :
    (FreeMonoid.of a ^ n).toList = List.replicate n a := by
  induction n with | zero => rfl | succ n ih => simp [pow_succ', ih, List.replicate_succ]

private theorem enat_le_ereal_iff {a b : ℕ∞} :
    ((a : ℕ∞) : EReal) ≤ ((b : ℕ∞) : EReal) ↔ a ≤ b :=
  EReal.coe_ennreal_le_coe_ennreal_iff.trans ENat.toENNReal_le

private theorem ereal_coe_le_natCast_enat {r : ℝ} {k : ℕ} (h : r ≤ (k : ℝ)) :
    (r : EReal) ≤ (((k : ℕ) : ℕ∞) : EReal) := by
  rw [show (((k : ℕ) : ℕ∞) : EReal) = ((k : ℝ) : EReal) by simp, EReal.coe_le_coe_iff]
  exact h

/-- Logarithmic-prefix invariance of `F : Ioc01 → FreeMonoid α → ℂ`. -/
def IsLogPrefixInvariant {α : Type*} (F : Ioc01 → FreeMonoid α → ℂ) : Prop :=
  ∀ ε : Ioc01, ∀ w : FreeMonoid α, F ε w = F ε (wordPrefix (logWindow ε) w)

@[grind =]
theorem isLogPrefixInvariant_iff {α : Type*} {F : Ioc01 → FreeMonoid α → ℂ} :
    IsLogPrefixInvariant F ↔
      ∀ ε : Ioc01, ∀ w : FreeMonoid α, F ε w = F ε (wordPrefix (logWindow ε) w) := by rfl

/-- Eventual logarithmic-prefix invariance of `F : Ioc01 → FreeMonoid α → ℂ` as `ε → 0⁺`. -/
def EventuallyLogPrefixInvariant {α : Type*} (F : Ioc01 → FreeMonoid α → ℂ) : Prop :=
  ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
    ∀ w : FreeMonoid α, F ε w = F ε (wordPrefix (logWindow ε) w)

@[grind =]
theorem eventuallyLogPrefixInvariant_iff {α : Type*} {F : Ioc01 → FreeMonoid α → ℂ} :
    EventuallyLogPrefixInvariant F ↔
      ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        ∀ w : FreeMonoid α, F ε w = F ε (wordPrefix (logWindow ε) w) := by rfl

/-- Global logarithmic-prefix invariance implies eventual logarithmic-prefix invariance. -/
theorem IsLogPrefixInvariant.eventuallyLogPrefixInvariant {α : Type*}
    {F : Ioc01 → FreeMonoid α → ℂ} (hinv : IsLogPrefixInvariant F) :
    EventuallyLogPrefixInvariant F := ⟨1, zero_lt_one, fun ε _ ↦ hinv ε⟩

/-- A family `F : Ioc01 → FreeMonoid α → ℂ` maps moderate word nets into moderate complex nets. -/
def MapsModerateToModerate {α : Type*} (F : Ioc01 → FreeMonoid α → ℂ) : Prop :=
  ∀ w : ModerateWordNet α, IsModerateComplexNet (fun ε ↦ F ε (w.1 ε))

@[grind =]
theorem mapsModerateToModerate_iff {α : Type*} {F : Ioc01 → FreeMonoid α → ℂ} :
    MapsModerateToModerate F ↔
      ∀ w : ModerateWordNet α, IsModerateComplexNet (fun ε ↦ F ε (w.1 ε)) := by rfl

/-- Apply `MapsModerateToModerate` to obtain moderation of `ε ↦ F ε (w.1 ε)`. -/
theorem MapsModerateToModerate.apply {α : Type*} {F : Ioc01 → FreeMonoid α → ℂ}
    (hmod : MapsModerateToModerate F) (w : ModerateWordNet α) :
    IsModerateComplexNet (fun ε ↦ F ε (w.1 ε)) := hmod w

/-- Asymptotically equivalent moderate word nets produce equal classes in `GeneralizedComplex`
under any eventually logarithmic-prefix invariant functional mapping moderate nets to moderate
nets. -/
theorem mkGeneralizedComplex_eq_of_eventuallyLogPrefixInvariant {α : Type*}
    {F : Ioc01 → FreeMonoid α → ℂ} (hinv : EventuallyLogPrefixInvariant F)
    (hmod : MapsModerateToModerate F) {u v : ModerateWordNet α} (huv : AsymptoticWordEquiv u v) :
    mkGeneralizedComplex (ModerateComplexNet.ofModerate (fun ε ↦ F ε (u.1 ε)) (hmod.apply u)) =
      mkGeneralizedComplex (ModerateComplexNet.ofModerate (fun ε ↦ F ε (v.1 ε)) (hmod.apply v)) :=
  by
  obtain ⟨ε₁, hε₁, hinv'⟩ := hinv
  obtain ⟨ε₂, hε₂, hpref⟩ := eventually_wordPrefix_logWindow_eq_of_equiv huv
  refine mkGeneralizedComplex_eq_of_eventually_eq ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  change F ε (u.1 ε) = F ε (v.1 ε)
  rw [hinv' ε (hε.trans_le (min_le_left _ _)) (u.1 ε),
    hinv' ε (hε.trans_le (min_le_left _ _)) (v.1 ε), hpref ε (hε.trans_le (min_le_right _ _))]

/-- Descend a logarithmic-prefix invariant family `F` to `GeneralizedWordMonoid α → ℂ̃`. -/
noncomputable def liftLogPrefixFunctional {α : Type*} (F : Ioc01 → FreeMonoid α → ℂ)
    (hinv : IsLogPrefixInvariant F) (hmod : MapsModerateToModerate F) :
    GeneralizedWordMonoid α → GeneralizedComplex :=
  GeneralizedWordMonoid.lift
    (fun u ↦ mkGeneralizedComplex
      (ModerateComplexNet.ofModerate (fun ε ↦ F ε (u.1 ε)) (hmod.apply u)))
    fun _ _ huv ↦ mkGeneralizedComplex_eq_of_eventuallyLogPrefixInvariant
      hinv.eventuallyLogPrefixInvariant hmod huv

@[simp, grind =]
theorem liftLogPrefixFunctional_mk {α : Type*} (F : Ioc01 → FreeMonoid α → ℂ)
    (hinv : IsLogPrefixInvariant F) (hmod : MapsModerateToModerate F) (u : ModerateWordNet α) :
    liftLogPrefixFunctional F hinv hmod (mkGeneralizedWord u) =
      mkGeneralizedComplex
        (ModerateComplexNet.ofModerate (fun ε ↦ F ε (u.1 ε)) (hmod.apply u)) := by rfl

/-- Descend an eventually logarithmic-prefix invariant family `F` to
`GeneralizedWordMonoid α → ℂ̃`. -/
noncomputable def liftEventuallyLogPrefixFunctional {α : Type*} (F : Ioc01 → FreeMonoid α → ℂ)
    (hinv : EventuallyLogPrefixInvariant F) (hmod : MapsModerateToModerate F) :
    GeneralizedWordMonoid α → GeneralizedComplex :=
  GeneralizedWordMonoid.lift
    (fun u ↦ mkGeneralizedComplex
      (ModerateComplexNet.ofModerate (fun ε ↦ F ε (u.1 ε)) (hmod.apply u)))
    fun _ _ huv ↦ mkGeneralizedComplex_eq_of_eventuallyLogPrefixInvariant hinv hmod huv

@[simp, grind =]
theorem liftEventuallyLogPrefixFunctional_mk {α : Type*} (F : Ioc01 → FreeMonoid α → ℂ)
    (hinv : EventuallyLogPrefixInvariant F) (hmod : MapsModerateToModerate F)
    (u : ModerateWordNet α) :
    liftEventuallyLogPrefixFunctional F hinv hmod (mkGeneralizedWord u) =
      mkGeneralizedComplex
        (ModerateComplexNet.ofModerate (fun ε ↦ F ε (u.1 ε)) (hmod.apply u)) := by rfl

private theorem middleIndicator_sep {α : Type*} {a b : α} (hab : a ≠ b)
    (L M : Ioc01 → ℕ) (u v : ModerateWordNet α)
    (hu_eq : ∀ ε : Ioc01, u.1 ε = FreeMonoid.of a ^ M ε * FreeMonoid.of b * FreeMonoid.of a ^ M ε)
    (hv_eq : ∀ ε : Ioc01, v.1 ε = FreeMonoid.of a ^ M ε * FreeMonoid.of a * FreeMonoid.of a ^ M ε)
    (hML : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → M ε < L ε) :
    ∃ (F : Ioc01 → FreeMonoid α → ℂ) (hmod : MapsModerateToModerate F),
      (∀ ε : Ioc01, ∀ w : FreeMonoid α, F ε w = F ε (wordPrefix (L ε) w)) ∧
      mkGeneralizedComplex (ModerateComplexNet.ofModerate (fun ε ↦ F ε (u.1 ε)) (hmod.apply u)) ≠
        mkGeneralizedComplex
          (ModerateComplexNet.ofModerate (fun ε ↦ F ε (v.1 ε)) (hmod.apply v)) := by
  classical
  let F : Ioc01 → FreeMonoid α → ℂ := fun ε w ↦
    if (wordPrefix (L ε) w).toList[M ε]? = some b then 1 else 0
  have hmod : MapsModerateToModerate F := fun _ ↦
    ⟨0, 1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by
      simp only [F, Nat.cast_zero, neg_zero, zpow_zero, mul_one]; split_ifs <;> norm_num⟩
  refine ⟨F, hmod, fun _ _ ↦ by simp only [F, toList_wordPrefix, List.take_take, min_self]; rfl,
    ?_⟩
  obtain ⟨ε₀, hε₀, hlt⟩ := hML
  have hu1 : mkGeneralizedComplex
      (ModerateComplexNet.ofModerate (fun ε ↦ F ε (u.1 ε)) (hmod.apply u)) = 1 := by
    rw [← map_one mkGeneralizedComplex]
    refine mkGeneralizedComplex_eq_of_eventually_eq ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
    simp [F, getElem?_take_of_lt _ (hlt ε hε), hu_eq ε, toList_of_pow_eq_rep]
  have hv0 : mkGeneralizedComplex
      (ModerateComplexNet.ofModerate (fun ε ↦ F ε (v.1 ε)) (hmod.apply v)) = 0 := by
    rw [← map_zero mkGeneralizedComplex]
    refine mkGeneralizedComplex_eq_of_eventually_eq ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
    simp [F, getElem?_take_of_lt _ (hlt ε hε), hv_eq ε, toList_of_pow_eq_rep, hab]
  rw [hu1, hv0]
  exact one_ne_zero

/-- Explicit failure of descent to `GeneralizedWordMonoid α` for functionals depending on the
linear prefix window `L(ε) = invWindow ε + 1` over any alphabet with at least two letters. -/
theorem exists_not_wellDefined_invWindow_succ {α : Type*} [Nontrivial α] :
    ∃ (u v : ModerateWordNet α) (F : Ioc01 → FreeMonoid α → ℂ) (hmod : MapsModerateToModerate F),
      (∀ ε : Ioc01, ∀ w : FreeMonoid α, F ε w = F ε (wordPrefix (invWindow ε + 1) w)) ∧
      AsymptoticWordEquiv u v ∧
      mkGeneralizedComplex (ModerateComplexNet.ofModerate (fun ε ↦ F ε (u.1 ε)) (hmod.apply u)) ≠
        mkGeneralizedComplex (ModerateComplexNet.ofModerate (fun ε ↦ F ε (v.1 ε)) (hmod.apply v)) :=
  by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let u : ModerateWordNet α :=
    invWindowPowNet a 1 * constModerateNet (FreeMonoid.of b) * invWindowPowNet a 1
  let v : ModerateWordNet α :=
    invWindowPowNet a 1 * constModerateNet (FreeMonoid.of a) * invWindowPowNet a 1
  obtain ⟨F, hmod, hinv, hsep⟩ := middleIndicator_sep hab (fun ε ↦ invWindow ε + 1) invWindow u v
    (fun ε ↦ by simp [u]) (fun ε ↦ by simp [v]) ⟨1, zero_lt_one, fun _ _ ↦ Nat.lt_succ_self _⟩
  exact ⟨u, v, F, hmod, hinv, asymptoticWordEquiv_middle_letter a b a, hsep⟩

/-- Universal failure of descent to `GeneralizedWordMonoid α` for any prefix window `L(ε)`
satisfying `L(ε) / log₂(1 / ε) → +∞` over an alphabet with at least two letters. -/
theorem exists_not_wellDefined_of_superlog_window {α : Type*} [Nontrivial α] (L : Ioc01 → ℕ)
    (hL_super : Filter.Tendsto
      (fun ε : Ioc01 ↦ (L ε : ℝ) / Real.logb 2 (1 / (ε : ℝ))) atZeroIoc Filter.atTop) :
    ∃ (u v : ModerateWordNet α) (F : Ioc01 → FreeMonoid α → ℂ) (hmod : MapsModerateToModerate F),
      (∀ ε : Ioc01, ∀ w : FreeMonoid α, F ε w = F ε (wordPrefix (L ε) w)) ∧
      AsymptoticWordEquiv u v ∧
      mkGeneralizedComplex (ModerateComplexNet.ofModerate (fun ε ↦ F ε (u.1 ε)) (hmod.apply u)) ≠
        mkGeneralizedComplex
          (ModerateComplexNet.ofModerate (fun ε ↦ F ε (v.1 ε)) (hmod.apply v)) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Ioc01 → ℕ := fun ε ↦ min ((L ε - 1) / 2) (invWindow ε)
  have hmod_mid : ∀ c : α, IsModerateWordNet
      (fun ε ↦ FreeMonoid.of a ^ M ε * FreeMonoid.of c * FreeMonoid.of a ^ M ε) := fun c ↦
    isModerateWordNet_of_length_le_invWindow 2 1 fun ε ↦ by
      simp only [FreeMonoid.toList_mul, toList_of_pow_eq_rep, List.length_append,
        List.length_replicate, FreeMonoid.toList_of, List.length_singleton]
      have hM : M ε ≤ invWindow ε := min_le_right _ _
      omega
  let u : ModerateWordNet α := ⟨_, hmod_mid b⟩
  let v : ModerateWordNet α := ⟨_, hmod_mid a⟩
  have huv : AsymptoticWordEquiv u v := fun m ↦ by
    obtain ⟨ε₀, hε₀, hm⟩ := eventually_atZeroIoc_iff.mp
      ((hL_super.eventually_ge_atTop (2 * (m : ℝ) + 3)).and
        ((tendsto_logb_two_one_div_atZeroIoc_atTop.eventually_ge_atTop 1).and
          (tendsto_invWindow_div_logb_atZeroIoc.eventually_ge_atTop (m : ℝ))))
    refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
    obtain ⟨hratio, hlog1, hinv_ratio⟩ := hm ε hε
    have hlog_pos : 0 < Real.logb 2 (1 / (ε : ℝ)) := lt_of_lt_of_le zero_lt_one hlog1
    have hL_ge := (le_div_iff₀ hlog_pos).mp hratio
    have hL3 : 3 ≤ L ε := by exact_mod_cast (by nlinarith : (3 : ℝ) ≤ (L ε : ℝ))
    have hhalf_ge : (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (((L ε - 1) / 2 : ℕ) : ℝ) := by
      have hcast : ((L ε - 2 : ℕ) : ℝ) ≤ ((2 * ((L ε - 1) / 2) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hcast
      nlinarith
    have hinv_ge : (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (invWindow ε : ℝ) :=
      (le_div_iff₀ hlog_pos).mp hinv_ratio
    have hM_ge : (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (M ε : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_min]
      exact le_min hhalf_ge hinv_ge
    have hpref : (M ε : ℕ∞) ≤ lcp (u.1 ε) (v.1 ε) := by
      simpa [u, v, mul_assoc, toList_of_pow_eq_rep] using
        length_le_lcp_mul_right (FreeMonoid.of a ^ M ε)
          (FreeMonoid.of b * FreeMonoid.of a ^ M ε) (FreeMonoid.of a * FreeMonoid.of a ^ M ε)
    have hsuf : (M ε : ℕ∞) ≤ lcs (u.1 ε) (v.1 ε) := by
      simpa [u, v, toList_of_pow_eq_rep] using
        length_le_lcs_mul_left (FreeMonoid.of a ^ M ε * FreeMonoid.of b)
          (FreeMonoid.of a ^ M ε * FreeMonoid.of a) (FreeMonoid.of a ^ M ε)
    exact (ereal_coe_le_natCast_enat hM_ge).trans (enat_le_ereal_iff.mpr (le_min hpref hsuf))
  have hevL : ∀ᶠ ε : Ioc01 in atZeroIoc, M ε < L ε := by
    filter_upwards [hL_super.eventually_ge_atTop 1,
      tendsto_logb_two_one_div_atZeroIoc_atTop.eventually_ge_atTop 1] with ε h1 h2
    have h1L : 1 ≤ L ε := by
      exact_mod_cast (by linarith [(le_div_iff₀ (lt_of_lt_of_le zero_lt_one h2)).mp h1] :
        (1 : ℝ) ≤ L ε)
    have hle1 : M ε ≤ (L ε - 1) / 2 := min_le_left _ _
    omega
  obtain ⟨F, hmod, hinv, hsep⟩ := middleIndicator_sep hab L M u v (fun _ ↦ rfl) (fun _ ↦ rfl)
    (eventually_atZeroIoc_iff.mp hevL)
  exact ⟨u, v, F, hmod, hinv, huv, hsep⟩

/-! ### 3. Classical divergence of the first-letter observable -/

/-- First-letter observable `F(w) ∈ {0, 1} ⊆ ℂ`, equal to `1` if `w` begins with `a` and `0`
otherwise. -/
noncomputable def firstLetterObservable {α : Type*} (a : α) (w : FreeMonoid α) : ℂ := by
  classical exact if w.toList.head? = some a then 1 else 0

theorem firstLetterObservable_def {α : Type*} [DecidableEq α] (a : α) (w : FreeMonoid α) :
    firstLetterObservable a w = if w.toList.head? = some a then 1 else 0 := by
  simp only [firstLetterObservable]
  convert rfl

@[simp, grind =]
theorem firstLetterObservable_one {α : Type*} (a : α) :
    firstLetterObservable a (1 : FreeMonoid α) = 0 := by classical simp [firstLetterObservable]

private theorem head?_pair_pow {α : Type*} (x y : α) {n : ℕ} (hn : 1 ≤ n) :
    ((FreeMonoid.of x * FreeMonoid.of y) ^ n).toList.head? = some x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [pow_succ']
  rfl

/-- On even logarithmic windows, `firstLetterObservable a` evaluates to `1` on
`oscillatingRawNet a b ε`. -/
theorem firstLetterObservable_oscillatingRawNet_even {α : Type*} (a b : α) {ε : Ioc01}
    (heven : Even (logWindow ε)) :
    firstLetterObservable a (oscillatingRawNet a b ε) = 1 := by
  classical
  rw [oscillatingRawNet_of_even a b heven]
  simp [firstLetterObservable, head?_pair_pow a b (one_le_invWindow ε)]

/-- On odd logarithmic windows with `a ≠ b`, `firstLetterObservable a` evaluates to `0` on
`oscillatingRawNet a b ε`. -/
theorem firstLetterObservable_oscillatingRawNet_odd {α : Type*} {a b : α} (hab : a ≠ b)
    {ε : Ioc01} (hodd : Odd (logWindow ε)) :
    firstLetterObservable a (oscillatingRawNet a b ε) = 0 := by
  classical
  rw [oscillatingRawNet_of_odd a b hodd]
  simp [firstLetterObservable, head?_pair_pow b a (one_le_invWindow ε), hab.symm]

/-- Dyadic parameter `2^{-k} ∈ (0, 1]` for `k : ℕ`. -/
noncomputable def dyadicNatParam (k : ℕ) : Ioc01 :=
  ⟨(2 : ℝ) ^ (-(k : ℤ)), by positivity, zpow_le_one_of_nonpos₀ one_le_two (by omega)⟩

@[simp, grind =]
theorem dyadicNatParam_coe (k : ℕ) :
    ((dyadicNatParam k : Ioc01) : ℝ) = (2 : ℝ) ^ (-(k : ℤ)) := by rfl

@[simp, grind =]
theorem logWindow_dyadicNatParam (k : ℕ) : logWindow (dyadicNatParam k) = k := by
  rw [logWindow_def, dyadicNatParam_coe, one_div, ← zpow_neg, neg_neg, zpow_natCast,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.floor_natCast]

/-- Even dyadic sequence `ε_j = 2^{-2j} ∈ (0, 1]`. -/
noncomputable def dyadicEvenParam (j : ℕ) : Ioc01 := dyadicNatParam (2 * j)

@[simp, grind =]
theorem dyadicEvenParam_eq (j : ℕ) : dyadicEvenParam j = dyadicNatParam (2 * j) := by rfl

/-- Odd dyadic sequence `ε'_j = 2^{-(2j + 1)} ∈ (0, 1]`. -/
noncomputable def dyadicOddParam (j : ℕ) : Ioc01 := dyadicNatParam (2 * j + 1)

@[simp, grind =]
theorem dyadicOddParam_eq (j : ℕ) : dyadicOddParam j = dyadicNatParam (2 * j + 1) := by rfl

/-- The dyadic parameter sequence `dyadicNatParam k = 2^{-k}` tends to `0⁺` as `k → ∞`. -/
theorem tendsto_dyadicNatParam_atZeroIoc :
    Filter.Tendsto dyadicNatParam Filter.atTop atZeroIoc := by
  rw [atZeroIoc_def, Filter.tendsto_comap_iff,
    show (Subtype.val ∘ dyadicNatParam) = fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k by
      ext k; simp [dyadicNatParam_coe, zpow_neg, zpow_natCast, inv_pow]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

/-- The even dyadic sequence `dyadicEvenParam j = 2^{-2j}` tends to `0⁺` as `j → ∞`. -/
theorem tendsto_dyadicEvenParam_atZeroIoc :
    Filter.Tendsto dyadicEvenParam Filter.atTop atZeroIoc :=
  tendsto_dyadicNatParam_atZeroIoc.comp
    (tendsto_atTop_mono (fun j ↦ Nat.le_mul_of_pos_left j zero_lt_two) tendsto_id)

/-- The odd dyadic sequence `dyadicOddParam j = 2^{-(2j + 1)}` tends to `0⁺` as `j → ∞`. -/
theorem tendsto_dyadicOddParam_atZeroIoc :
    Filter.Tendsto dyadicOddParam Filter.atTop atZeroIoc :=
  tendsto_dyadicNatParam_atZeroIoc.comp (tendsto_atTop_mono
    (fun j ↦ (Nat.le_mul_of_pos_left j zero_lt_two).trans (Nat.le_succ _)) tendsto_id)

/-- Classical divergence of `firstLetterObservable a` along `oscillatingRawNet a b` for `a ≠ b`:
the complex net takes both values `1` and `0` along sequences tending to `0⁺`. -/
theorem not_exists_tendsto_firstLetterObservable_oscillatingRawNet {α : Type*} {a b : α}
    (hab : a ≠ b) :
    ¬ ∃ z : ℂ, Filter.Tendsto
        (fun ε : Ioc01 ↦ firstLetterObservable a (oscillatingRawNet a b ε)) atZeroIoc (𝓝 z) := by
  rintro ⟨z, hz⟩
  have heven : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℂ)) Filter.atTop (𝓝 z) :=
    (hz.comp tendsto_dyadicEvenParam_atZeroIoc).congr fun j ↦
      firstLetterObservable_oscillatingRawNet_even a b (ε := dyadicEvenParam j)
        ⟨j, by rw [dyadicEvenParam_eq, logWindow_dyadicNatParam, two_mul]⟩
  have hodd : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℂ)) Filter.atTop (𝓝 z) :=
    (hz.comp tendsto_dyadicOddParam_atZeroIoc).congr fun j ↦
      firstLetterObservable_oscillatingRawNet_odd hab (ε := dyadicOddParam j)
        ⟨j, by rw [dyadicOddParam_eq, logWindow_dyadicNatParam]⟩
  exact one_ne_zero ((tendsto_nhds_unique heven tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique hodd tendsto_const_nhds))

/-- For `ε < 1 / 2`, `logWindow ε ≥ 1`, so `firstLetterObservable a` is eventually
logarithmic-prefix invariant. -/
theorem eventuallyLogPrefixInvariant_firstLetterObservable {α : Type*} (a : α) :
    EventuallyLogPrefixInvariant (fun _ : Ioc01 ↦ firstLetterObservable a) := by
  refine ⟨1 / 2, by norm_num, fun ε hε w ↦ ?_⟩
  have hdiv2 : (2 : ℝ) ≤ 1 / (ε : ℝ) := (le_div_iff₀ (Ioc01.coe_pos ε)).mpr (by linarith)
  have hlog1 : 1 ≤ Real.logb 2 (1 / (ε : ℝ)) := by
    have hmono := Real.logb_le_logb_of_le one_lt_two zero_lt_two hdiv2
    rwa [Real.logb_self_eq_one one_lt_two] at hmono
  have hN1 : 1 ≤ logWindow ε := Nat.le_floor (by exact_mod_cast hlog1)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : logWindow ε ≠ 0)
  classical
  have hhead : (wordPrefix (logWindow ε) w).toList.head? = w.toList.head? := by
    rw [toList_wordPrefix, hk]
    cases w.toList <;> rfl
  simp only [firstLetterObservable, hhead]

/-- Since `firstLetterObservable a` takes values in `{0, 1}`, it maps moderate word nets into
moderate complex nets. -/
theorem mapsModerateToModerate_firstLetterObservable {α : Type*} (a : α) :
    MapsModerateToModerate (fun _ : Ioc01 ↦ firstLetterObservable a) := fun _ ↦
  ⟨0, 1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by
    classical
    simp only [firstLetterObservable, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    split_ifs <;> norm_num⟩

/-- Generalized first-letter observable descended to `GeneralizedWordMonoid α → ℂ̃`. -/
noncomputable def generalizedFirstLetterObservable {α : Type*} (a : α) :
    GeneralizedWordMonoid α → GeneralizedComplex :=
  liftEventuallyLogPrefixFunctional (fun _ ↦ firstLetterObservable a)
    (eventuallyLogPrefixInvariant_firstLetterObservable a)
    (mapsModerateToModerate_firstLetterObservable a)

@[simp, grind =]
theorem generalizedFirstLetterObservable_mk {α : Type*} (a : α) (u : ModerateWordNet α) :
    generalizedFirstLetterObservable a (mkGeneralizedWord u) =
      mkGeneralizedComplex
        (ModerateComplexNet.ofModerate (fun ε ↦ firstLetterObservable a (u.1 ε))
          ((mapsModerateToModerate_firstLetterObservable a).apply u)) := by rfl

/-! ### 4. Multiplicative and additive moulds and generalized evaluation -/

/-- Multiplicative shifted-inverse mould `M_s(w) = ∏_{k = 1}^{|w|} (s + val(w_k))⁻¹`. -/
noncomputable def shiftedInvMould {α : Type*} (s : ℝ) (val : α → ℝ) (w : FreeMonoid α) : ℂ :=
  multiplicativeMould (fun _ x ↦ ((s + val x : ℝ) : ℂ)⁻¹) w

theorem shiftedInvMould_def {α : Type*} (s : ℝ) (val : α → ℝ) (w : FreeMonoid α) :
    shiftedInvMould s val w = multiplicativeMould (fun _ x ↦ ((s + val x : ℝ) : ℂ)⁻¹) w := by rfl

@[simp, grind =]
theorem shiftedInvMould_one {α : Type*} (s : ℝ) (val : α → ℝ) :
    shiftedInvMould s val (1 : FreeMonoid α) = 1 := multiplicativeMould_one _

@[simp, grind =]
theorem shiftedInvMould_of {α : Type*} (s : ℝ) (val : α → ℝ) (x : α) :
    shiftedInvMould s val (FreeMonoid.of x) = ((s + val x : ℝ) : ℂ)⁻¹ :=
  multiplicativeMould_of _ x

@[simp, grind =]
theorem shiftedInvMould_mul {α : Type*} (s : ℝ) (val : α → ℝ) (u v : FreeMonoid α) :
    shiftedInvMould s val (u * v) = shiftedInvMould s val u * shiftedInvMould s val v := by
  rw [shiftedInvMould_def, multiplicativeMould_mul]
  rfl

@[simp, grind =]
theorem shiftedInvMould_pow {α : Type*} (s : ℝ) (val : α → ℝ) (w : FreeMonoid α) (n : ℕ) :
    shiftedInvMould s val (w ^ n) = shiftedInvMould s val w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, shiftedInvMould_mul, ih, pow_succ]

/-- Norm of `shiftedInvMould s val w` when `s > 0` and `val` is nonnegative. -/
theorem norm_shiftedInvMould {α : Type*} {s : ℝ} {val : α → ℝ} (hs : 0 < s)
    (hval : ∀ x : α, 0 ≤ val x) (w : FreeMonoid α) :
    ‖shiftedInvMould s val w‖ = ∏ k : Fin w.toList.length, (s + val w.toList[k])⁻¹ := by
  rw [shiftedInvMould_def, multiplicativeMould_def, norm_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith [hval w.toList[k]])]

/-- Nonvanishing of `shiftedInvMould s val w` when `s > 0` and `val` is nonnegative. -/
theorem shiftedInvMould_ne_zero {α : Type*} {s : ℝ} {val : α → ℝ} (hs : 0 < s)
    (hval : ∀ x : α, 0 ≤ val x) (w : FreeMonoid α) : shiftedInvMould s val w ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_shiftedInvMould hs hval]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ inv_ne_zero (by linarith [hval w.toList[k]])

/-- Logarithmic-prefix evaluation net `z_ε = M_s(w_ε[1..N₀(ε)])` of a moderate word net `w`. -/
noncomputable def shiftedInvLogNet {α : Type*} (s : ℝ) (val : α → ℝ) (w : ModerateWordNet α)
    (ε : Ioc01) : ℂ :=
  shiftedInvMould s val (wordPrefix (logWindow ε) (w.1 ε))

theorem shiftedInvLogNet_def {α : Type*} (s : ℝ) (val : α → ℝ) (w : ModerateWordNet α) :
    shiftedInvLogNet s val w =
      fun ε ↦ shiftedInvMould s val (wordPrefix (logWindow ε) (w.1 ε)) := by rfl

@[simp, grind =]
theorem shiftedInvLogNet_apply {α : Type*} (s : ℝ) (val : α → ℝ) (w : ModerateWordNet α)
    (ε : Ioc01) :
    shiftedInvLogNet s val w ε = shiftedInvMould s val (wordPrefix (logWindow ε) (w.1 ε)) := by rfl

/-- Polynomial growth bound (`ℰ_M(ℂ)` membership) for `shiftedInvLogNet s val w` when `s > 0` and
`val ≥ 0`. -/
theorem isModerateComplexNet_shiftedInvLogNet_of_nonneg {α : Type*} {s : ℝ} {val : α → ℝ}
    (hs : 0 < s) (hval : ∀ x : α, 0 ≤ val x) (w : ModerateWordNet α) :
    IsModerateComplexNet (shiftedInvLogNet s val w) := by
  let A : ℝ := max s⁻¹ 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  let N : ℕ := ⌈Real.logb 2 A⌉₊
  have hA_le_two : A ≤ (2 : ℝ) ^ N := by
    rw [← Real.rpow_logb zero_lt_two (by norm_num) hA0, ← Real.rpow_natCast 2 N]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
  refine ⟨N, 1, zero_lt_one, 1, zero_lt_one, fun ε _ ↦ ?_⟩
  rw [one_mul, shiftedInvLogNet_apply, norm_shiftedInvMould hs hval]
  let pref := wordPrefix (logWindow ε) (w.1 ε)
  have hlen : pref.toList.length ≤ logWindow ε := by
    rw [length_toList_wordPrefix]
    exact min_le_left _ _
  have hprod : (∏ k : Fin pref.toList.length, (s + val pref.toList[k])⁻¹) ≤
      A ^ pref.toList.length := by
    have hle := Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun k : Fin pref.toList.length ↦ (s + val pref.toList[k])⁻¹)
      (g := fun _ ↦ A)
      (fun k _ ↦ inv_nonneg.mpr (by linarith [hval pref.toList[k]]))
      fun k _ ↦ (inv_anti₀ hs (by linarith [hval pref.toList[k]])).trans (le_max_left _ _)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle
  have h2pow : (2 : ℝ) ^ logWindow ε ≤ (ε : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast 2, ← one_div,
      ← Real.rpow_logb zero_lt_two (by norm_num) (one_div_pos.mpr (Ioc01.coe_pos ε))]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (logWindow_le_logb ε)
  calc
    (∏ k : Fin pref.toList.length, (s + val pref.toList[k])⁻¹)
      ≤ ((2 : ℝ) ^ N) ^ logWindow ε :=
        (hprod.trans (pow_le_pow_right₀ hA1 hlen)).trans (pow_le_pow_left₀ hA0.le hA_le_two _)
    _ = ((2 : ℝ) ^ logWindow ε) ^ N := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (ε : ℝ) ^ (-(N : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) h2pow N

/-- Moderation in `ℰ_M(ℂ)` of `shiftedInvLogNet s val w` for `s > 0` and positive letter weights
`val x > 0`. -/
theorem isModerateComplexNet_shiftedInvLogNet {α : Type*} {s : ℝ} {val : α → ℝ} (hs : 0 < s)
    (hval : ∀ x : α, 0 < val x) (w : ModerateWordNet α) :
    IsModerateComplexNet (shiftedInvLogNet s val w) :=
  isModerateComplexNet_shiftedInvLogNet_of_nonneg hs (fun x ↦ (hval x).le) w

/-- Generalized evaluation `M̃_s : GeneralizedWordMonoid α → GeneralizedComplex` of the
multiplicative shifted-inverse mould on logarithmic prefixes. -/
noncomputable def generalizedShiftedInvMould {α : Type*} (s : ℝ) (val : α → ℝ) (hs : 0 < s)
    (hval : ∀ x : α, 0 < val x) : GeneralizedWordMonoid α → GeneralizedComplex :=
  liftLogPrefixFunctional
    (fun ε w ↦ shiftedInvMould s val (wordPrefix (logWindow ε) w))
    (fun _ _ ↦ by simp only [wordPrefix_def, List.take_take, min_self])
    (fun w ↦ isModerateComplexNet_shiftedInvLogNet hs hval w)

@[simp, grind =]
theorem generalizedShiftedInvMould_mk {α : Type*} (s : ℝ) (val : α → ℝ) (hs : 0 < s)
    (hval : ∀ x : α, 0 < val x) (w : ModerateWordNet α) :
    generalizedShiftedInvMould s val hs hval (mkGeneralizedWord w) =
      mkGeneralizedComplex
        (ModerateComplexNet.ofModerate (shiftedInvLogNet s val w)
          (isModerateComplexNet_shiftedInvLogNet hs hval w)) := by rfl

/-- Representative-independence of `shiftedInvLogNet` in `GeneralizedComplex` under
`AsymptoticWordEquiv`. -/
theorem mkGeneralizedComplex_shiftedInvLogNet_eq_of_equiv {α : Type*} {s : ℝ} {val : α → ℝ}
    (hs : 0 < s) (hval : ∀ x : α, 0 < val x) {u v : ModerateWordNet α}
    (huv : AsymptoticWordEquiv u v) :
    mkGeneralizedComplex
        (ModerateComplexNet.ofModerate (shiftedInvLogNet s val u)
          (isModerateComplexNet_shiftedInvLogNet hs hval u)) =
      mkGeneralizedComplex
        (ModerateComplexNet.ofModerate (shiftedInvLogNet s val v)
          (isModerateComplexNet_shiftedInvLogNet hs hval v)) := by
  rw [← generalizedShiftedInvMould_mk s val hs hval u,
    ← generalizedShiftedInvMould_mk s val hs hval v, mkGeneralizedWord_eq_iff.mpr huv]

/-- Logarithmic-prefix additive functional `Λ_ε(w) = ∑_{j = 1}^{|w[1..N₀(ε)]|} h(w_j)`. -/
noncomputable def additiveLogPrefixMould {α : Type*} (h : α → ℂ) (ε : Ioc01)
    (w : FreeMonoid α) : ℂ :=
  additiveMould (fun _ x ↦ h x) (wordPrefix (logWindow ε) w)

theorem additiveLogPrefixMould_def {α : Type*} (h : α → ℂ) (ε : Ioc01) (w : FreeMonoid α) :
    additiveLogPrefixMould h ε w =
      additiveMould (fun _ x ↦ h x) (wordPrefix (logWindow ε) w) := by rfl

/-- `additiveLogPrefixMould h` depends only on the logarithmic prefix of length `logWindow ε`. -/
theorem isLogPrefixInvariant_additiveLogPrefixMould {α : Type*} (h : α → ℂ) :
    IsLogPrefixInvariant (additiveLogPrefixMould h) := fun _ _ ↦ by
  simp only [additiveLogPrefixMould_def, wordPrefix_def, List.take_take, min_self]

/-- Whenever `‖h ·‖` is bounded above on `α`, `additiveLogPrefixMould h` maps moderate word nets
into `ℰ_M(ℂ)`. -/
theorem mapsModerateToModerate_additiveLogPrefixMould_of_bddAbove {α : Type*} {h : α → ℂ}
    (hbdd : BddAbove (Set.range fun x ↦ ‖h x‖)) :
    MapsModerateToModerate (additiveLogPrefixMould h) := by
  obtain ⟨B, hB⟩ := hbdd
  let M : ℝ := max B 0 + 1
  have hleM : ∀ x : α, ‖h x‖ ≤ M := fun x ↦ by linarith [hB ⟨x, rfl⟩, le_max_left B 0]
  obtain ⟨ε₀, hε₀, hlog_inv⟩ := exists_mul_logb_le_invWindow 1
  refine fun w ↦ ⟨1, M, by positivity, ε₀, hε₀, fun ε hε ↦ ?_⟩
  let pref := wordPrefix (logWindow ε) (w.1 ε)
  have hlen : pref.toList.length ≤ logWindow ε := by
    rw [length_toList_wordPrefix]
    exact min_le_left _ _
  have h1 : Real.logb 2 (1 / (ε : ℝ)) ≤ (invWindow ε : ℝ) := by simpa using hlog_inv ε hε
  have hlog_le : (logWindow ε : ℝ) ≤ (ε : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
    rw [Nat.cast_one, zpow_neg_one]
    exact (logWindow_le_logb ε).trans (h1.trans (invWindow_le_inv ε))
  have hsum : (∑ k : Fin pref.toList.length, ‖h pref.toList[k]‖) ≤
      (pref.toList.length : ℝ) * M := by
    have hle := Finset.sum_le_sum (s := Finset.univ)
      (f := fun (k : Fin pref.toList.length) ↦ ‖h pref.toList[k]‖) (g := fun _ ↦ M)
      fun (k : Fin pref.toList.length) _ ↦ hleM pref.toList[k]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle
  have hnorm : ‖additiveLogPrefixMould h ε (w.1 ε)‖ ≤
      ∑ k : Fin pref.toList.length, ‖h pref.toList[k]‖ := by
    rw [additiveLogPrefixMould_def, additiveMould_def]
    exact norm_sum_le _ _
  dsimp only
  nlinarith [show (pref.toList.length : ℝ) ≤ logWindow ε from Nat.cast_le.mpr hlen,
    show 0 < M by positivity]

/-- Generalized additive mould evaluation under boundedness of `h`. -/
noncomputable def generalizedAdditiveLogPrefixMouldOfBdd {α : Type*} (h : α → ℂ)
    (hbdd : BddAbove (Set.range fun x ↦ ‖h x‖)) : GeneralizedWordMonoid α → GeneralizedComplex :=
  liftLogPrefixFunctional (additiveLogPrefixMould h)
    (isLogPrefixInvariant_additiveLogPrefixMould h)
    (mapsModerateToModerate_additiveLogPrefixMould_of_bddAbove hbdd)

@[simp, grind =]
theorem generalizedAdditiveLogPrefixMouldOfBdd_mk {α : Type*} (h : α → ℂ)
    (hbdd : BddAbove (Set.range fun x ↦ ‖h x‖)) (u : ModerateWordNet α) :
    generalizedAdditiveLogPrefixMouldOfBdd h hbdd (mkGeneralizedWord u) =
      mkGeneralizedComplex
        (ModerateComplexNet.ofModerate (fun ε ↦ additiveLogPrefixMould h ε (u.1 ε))
          ((mapsModerateToModerate_additiveLogPrefixMould_of_bddAbove hbdd).apply u)) := by rfl

/-- Generalized additive mould evaluation on any finite alphabet `α`. -/
noncomputable def generalizedAdditiveLogPrefixMould {α : Type*} [Finite α] (h : α → ℂ) :
    GeneralizedWordMonoid α → GeneralizedComplex :=
  generalizedAdditiveLogPrefixMouldOfBdd h (Set.Finite.bddAbove (Set.finite_range _))

@[simp, grind =]
theorem generalizedAdditiveLogPrefixMould_mk {α : Type*} [Finite α] (h : α → ℂ)
    (u : ModerateWordNet α) :
    generalizedAdditiveLogPrefixMould h (mkGeneralizedWord u) =
      mkGeneralizedComplex
        (ModerateComplexNet.ofModerate (fun ε ↦ additiveLogPrefixMould h ε (u.1 ε))
          ((mapsModerateToModerate_additiveLogPrefixMould_of_bddAbove
            (Set.Finite.bddAbove (Set.finite_range _))).apply u)) := by rfl

/-! ### 5. Right and left absorption for logarithmically long generalized words -/

/-- Right absorption for any eventually logarithmic-prefix invariant functional when `u` admits a
representative of length eventually at least `logWindow ε`. -/
theorem liftEventuallyLogPrefixFunctional_mul_right_of_eventually_logWindow_le {α : Type*}
    (F : Ioc01 → FreeMonoid α → ℂ) (hinv : EventuallyLogPrefixInvariant F)
    (hmod : MapsModerateToModerate F) {u : GeneralizedWordMonoid α} (v : GeneralizedWordMonoid α)
    {uNet : ModerateWordNet α} (hu : mkGeneralizedWord uNet = u)
    (hlen : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → logWindow ε ≤ (uNet.1 ε).toList.length) :
    liftEventuallyLogPrefixFunctional F hinv hmod (u * v) =
      liftEventuallyLogPrefixFunctional F hinv hmod u := by
  induction v using GeneralizedWordMonoid.ind with | mk vNet =>
  subst hu
  rw [← map_mul, liftEventuallyLogPrefixFunctional_mk, liftEventuallyLogPrefixFunctional_mk]
  obtain ⟨ε₁, hε₁, hinv'⟩ := hinv
  obtain ⟨ε₂, hε₂, hle⟩ := hlen
  refine mkGeneralizedComplex_eq_of_eventually_eq ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  have h1 := hε.trans_le (min_le_left _ _)
  have h2 := hε.trans_le (min_le_right _ _)
  change F ε (uNet.1 ε * vNet.1 ε) = F ε (uNet.1 ε)
  rw [hinv' ε h1 (uNet.1 ε * vNet.1 ε), wordPrefix_mul_of_le_length _ (hle ε h2),
    ← hinv' ε h1 (uNet.1 ε)]

/-- Right absorption for any logarithmic-prefix invariant functional when `u` admits a
representative of length eventually at least `logWindow ε`. -/
theorem liftLogPrefixFunctional_mul_right_of_eventually_logWindow_le {α : Type*}
    (F : Ioc01 → FreeMonoid α → ℂ) (hinv : IsLogPrefixInvariant F)
    (hmod : MapsModerateToModerate F) {u : GeneralizedWordMonoid α} (v : GeneralizedWordMonoid α)
    {uNet : ModerateWordNet α} (hu : mkGeneralizedWord uNet = u)
    (hlen : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → logWindow ε ≤ (uNet.1 ε).toList.length) :
    liftLogPrefixFunctional F hinv hmod (u * v) = liftLogPrefixFunctional F hinv hmod u :=
  liftEventuallyLogPrefixFunctional_mul_right_of_eventually_logWindow_le F
    hinv.eventuallyLogPrefixInvariant hmod v hu hlen

/-- Right absorption for `generalizedShiftedInvMould`: multiplying a logarithmically long
generalized word `u` on the right by any `v` leaves `generalizedShiftedInvMould` unchanged in
`GeneralizedComplex`. -/
theorem generalizedShiftedInvMould_mul_right_of_eventually_logWindow_le {α : Type*} (s : ℝ)
    (val : α → ℝ) (hs : 0 < s) (hval : ∀ x : α, 0 < val x) {u : GeneralizedWordMonoid α}
    (v : GeneralizedWordMonoid α) {uNet : ModerateWordNet α} (hu : mkGeneralizedWord uNet = u)
    (hlen : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → logWindow ε ≤ (uNet.1 ε).toList.length) :
    generalizedShiftedInvMould s val hs hval (u * v) =
      generalizedShiftedInvMould s val hs hval u :=
  liftLogPrefixFunctional_mul_right_of_eventually_logWindow_le _ _ _ v hu hlen

/-- Right absorption holds at the level of `generalizedShiftedInvMould` without `u * v = u` holding
in `GeneralizedWordMonoid α`. -/
theorem exists_generalizedShiftedInvMould_mul_eq_and_mul_ne {α : Type*} [Nontrivial α] (s : ℝ)
    (val : α → ℝ) (hs : 0 < s) (hval : ∀ x : α, 0 < val x) :
    ∃ u v : GeneralizedWordMonoid α,
      (∃ uNet : ModerateWordNet α, mkGeneralizedWord uNet = u ∧
        ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → logWindow ε ≤ (uNet.1 ε).toList.length) ∧
      generalizedShiftedInvMould s val hs hval (u * v) =
        generalizedShiftedInvMould s val hs hval u ∧ u * v ≠ u := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let uNet : ModerateWordNet α := invWindowPowNet a 1
  obtain ⟨ε₀, hε₀, hinv⟩ := exists_mul_logb_le_invWindow 1
  have hlen : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → logWindow ε ≤ (uNet.1 ε).toList.length :=
    ⟨ε₀, hε₀, fun ε hε ↦ by
      have hr : (logWindow ε : ℝ) ≤ (invWindow ε : ℝ) :=
        (logWindow_le_logb ε).trans (by simpa using hinv ε hε)
      simpa [uNet, toList_of_pow_eq_rep] using Nat.cast_le.mp hr⟩
  refine ⟨mkGeneralizedWord uNet, iota (FreeMonoid.of b), ⟨uNet, rfl, hlen⟩,
    generalizedShiftedInvMould_mul_right_of_eventually_logWindow_le s val hs hval _ rfl hlen, ?_⟩
  intro heq
  rw [iota_apply, ← map_mul, mkGeneralizedWord_eq_iff] at heq
  exact not_asymptoticWordEquiv_end_letter hab heq.symm

/-- No embedded finite word `iota w` admits a representative whose length eventually dominates
`logWindow ε`. -/
theorem not_eventually_logWindow_le_of_eq_iota {α : Type*} (w : FreeMonoid α)
    {uNet : ModerateWordNet α} (hu : mkGeneralizedWord uNet = iota w) :
    ¬ ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → logWindow ε ≤ (uNet.1 ε).toList.length := by
  rintro ⟨ε₁, hε₁, hge⟩
  obtain ⟨ε₂, hε₂, heq⟩ := mkGeneralizedWord_eq_iota_iff.mp hu
  have hev1 : ∀ᶠ ε : Ioc01 in atZeroIoc, logWindow ε ≤ w.toList.length :=
    eventually_atZeroIoc_iff.mpr ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ by
      rw [← heq ε (hε.trans_le (min_le_right _ _))]
      exact hge ε (hε.trans_le (min_le_left _ _))⟩
  obtain ⟨_, hle, hgt⟩ :=
    (hev1.and (tendsto_logWindow_atZeroIoc.eventually_ge_atTop (w.toList.length + 1))).exists
  omega

/-- Suffix of length at most `k` of `w`, defined via reversal `star (wordPrefix k (star w))`. -/
def wordSuffix {α : Type*} (k : ℕ) (w : FreeMonoid α) : FreeMonoid α :=
  star (wordPrefix k (star w))

theorem wordSuffix_def {α : Type*} (k : ℕ) (w : FreeMonoid α) :
    wordSuffix k w = star (wordPrefix k (star w)) := by rfl

@[simp, grind =]
theorem star_wordSuffix {α : Type*} (k : ℕ) (w : FreeMonoid α) :
    star (wordSuffix k w) = wordPrefix k (star w) := star_star _

/-- Reversed multiplicative mould `M_s^∨(w) = M_s(w^∨)`. -/
noncomputable def reversedShiftedInvMould {α : Type*} (s : ℝ) (val : α → ℝ)
    (w : FreeMonoid α) : ℂ :=
  shiftedInvMould s val (star w)

theorem reversedShiftedInvMould_def {α : Type*} (s : ℝ) (val : α → ℝ) (w : FreeMonoid α) :
    reversedShiftedInvMould s val w = shiftedInvMould s val (star w) := by rfl

/-- Generalized evaluation `M̃_s^∨(x) = M̃_s(x^∨)` of the reversed mould. -/
noncomputable def generalizedReversedShiftedInvMould {α : Type*} (s : ℝ) (val : α → ℝ)
    (hs : 0 < s) (hval : ∀ x : α, 0 < val x) (x : GeneralizedWordMonoid α) : GeneralizedComplex :=
  generalizedShiftedInvMould s val hs hval (star x)

theorem generalizedReversedShiftedInvMould_def {α : Type*} (s : ℝ) (val : α → ℝ) (hs : 0 < s)
    (hval : ∀ x : α, 0 < val x) (x : GeneralizedWordMonoid α) :
    generalizedReversedShiftedInvMould s val hs hval x =
      generalizedShiftedInvMould s val hs hval (star x) := by rfl

@[simp, grind =]
theorem generalizedReversedShiftedInvMould_mk {α : Type*} (s : ℝ) (val : α → ℝ) (hs : 0 < s)
    (hval : ∀ x : α, 0 < val x) (x : ModerateWordNet α) :
    generalizedReversedShiftedInvMould s val hs hval (mkGeneralizedWord x) =
      mkGeneralizedComplex
        (ModerateComplexNet.ofModerate
          (fun ε ↦ reversedShiftedInvMould s val (wordSuffix (logWindow ε) (x.1 ε)))
          (by simpa [reversedShiftedInvMould_def, shiftedInvLogNet_def] using
            isModerateComplexNet_shiftedInvLogNet hs hval (star x))) := by
  rw [generalizedReversedShiftedInvMould_def, star_mkGeneralizedWord,
    generalizedShiftedInvMould_mk]
  exact mkGeneralizedComplex_eq_of_eventually_eq ⟨1, zero_lt_one, fun _ _ ↦ by
    simp [reversedShiftedInvMould_def, shiftedInvLogNet_apply]⟩

/-- Dual left absorption for `generalizedReversedShiftedInvMould` when the right factor `v` admits
a representative of length eventually at least `logWindow ε`. -/
theorem generalizedReversedShiftedInvMould_mul_left_of_eventually_logWindow_le {α : Type*}
    (s : ℝ) (val : α → ℝ) (hs : 0 < s) (hval : ∀ x : α, 0 < val x)
    (u : GeneralizedWordMonoid α) {v : GeneralizedWordMonoid α} {vNet : ModerateWordNet α}
    (hv : mkGeneralizedWord vNet = v)
    (hlen : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → logWindow ε ≤ (vNet.1 ε).toList.length) :
    generalizedReversedShiftedInvMould s val hs hval (u * v) =
      generalizedReversedShiftedInvMould s val hs hval v := by
  rw [generalizedReversedShiftedInvMould_def, star_mul, generalizedReversedShiftedInvMould_def]
  obtain ⟨ε₀, hε₀, hle⟩ := hlen
  refine generalizedShiftedInvMould_mul_right_of_eventually_logWindow_le s val hs hval (star u)
    (uNet := star vNet) (by rw [← star_mkGeneralizedWord, hv]) ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  exact (hle ε hε).trans_eq List.length_reverse.symm

end Papers.arxiv_2608_20444
