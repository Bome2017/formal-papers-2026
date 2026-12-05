module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16295.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Rescaling Normalization for One-Dimensional $p$-th Order Hölder Smooth Optimization

This module formalizes the rescaling normalization lemma (`lmm:normal`, Appendix `app:1`) of
Huanjian Zhou and Taiji Suzuki, *On the Complexity of Finding Stationary Points of $p$-th Order
Hölder Smooth Functions in One Dimension* (`arXiv:2610.16295v1`,
`arxiv.tex`).

## Main declarations

- `rescaleFun`: function rescaling `g x = f (s * x) / Δ`.
- `rescaleLipschitz`: transformed Hölder constants `L r * s ^ (r + β r) / Δ`.
- `iteratedDeriv_rescaleFun`: derivative scaling
  `iteratedDeriv r (rescaleFun s Δ f) x = (s ^ r / Δ) * iteratedDeriv r f (s * x)`.
- `memHolderSmoothClass_rescaleFun_iff`: equivalence between membership of
  `rescaleFun s Δ f` in the normalized class and membership of `f` in the original class.
- `QueryAlgorithm.mapIO` and
  `RandQueryAlgorithm.mapIO`: deterministic and randomized oracle/coordinate
  rescaling wrappers.
- `detQueryComplexity_rescale_eq` and
  `randQueryComplexity_rescale_eq`: general complexity invariance under
  oracle rescaling.
- `rescaleLipschitz_normScale_self`: normalization identity
  `rescaleLipschitz s Δ β L r₀ = 1` at `s = (Δ / L r₀) ^ (1 / nu β r₀)`.
- `detQueryComplexity_normalization_oracle0`,
  `detQueryComplexity_normalization_oracle1`,
  `detQueryComplexity_normalization_oracle01`,
  `detQueryComplexity_normalization_oracle1ToP`,
  `detQueryComplexity_normalization_oracle0ToP`, and their randomized
  counterparts (`randQueryComplexity_normalization_*`): exact normalization identities for all five
  canonical oracle models.

## Source correspondence

- `arxiv.tex`:
  - Lemma `lmm:normal` (lines 590–617) and Appendix `app:1` (lines 1851–1893).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2610_16295

/-! ### Function and Smoothness-Constant Rescaling -/

section RescaleDefs

/-- Function rescaling `g(x) = f(sx) / Δ`. -/
noncomputable def rescaleFun (s Δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (s * x) / Δ

/-- Definitional unfolding of `rescaleFun`. -/
theorem rescaleFun_def (s Δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaleFun s Δ f x = f (s * x) / Δ := rfl

@[simp, grind =]
theorem rescaleFun_apply (s Δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rescaleFun s Δ f x = f (s * x) / Δ := rfl

/-- Transformed Hölder constants `L r * s ^ (r + β r) / Δ`. -/
noncomputable def rescaleLipschitz (s Δ : ℝ) (β L : ℕ → ℝ) (r : ℕ) : ℝ :=
  L r * s ^ ((r : ℝ) + β r) / Δ

/-- Definitional unfolding of `rescaleLipschitz`. -/
theorem rescaleLipschitz_def (s Δ : ℝ) (β L : ℕ → ℝ) (r : ℕ) :
    rescaleLipschitz s Δ β L r = L r * s ^ ((r : ℝ) + β r) / Δ := rfl

@[simp, grind =]
theorem rescaleLipschitz_apply (s Δ : ℝ) (β L : ℕ → ℝ) (r : ℕ) :
    rescaleLipschitz s Δ β L r = L r * s ^ ((r : ℝ) + β r) / Δ := rfl

/-- Normalization scale `s = (Δ / L r₀) ^ (1 / nu β r₀)`. -/
noncomputable def normScale (β L : ℕ → ℝ) (Δ : ℝ) (r₀ : ℕ) : ℝ :=
  (Δ / L r₀) ^ (1 / nu β r₀)

/-- Definitional unfolding of `normScale`. -/
theorem normScale_def (β L : ℕ → ℝ) (Δ : ℝ) (r₀ : ℕ) :
    normScale β L Δ r₀ = (Δ / L r₀) ^ (1 / nu β r₀) := rfl

@[simp, grind =]
theorem normScale_apply (β L : ℕ → ℝ) (Δ : ℝ) (r₀ : ℕ) :
    normScale β L Δ r₀ = (Δ / L r₀) ^ (1 / nu β r₀) := rfl

/-- Positivity of `normScale β L Δ r₀` when `0 < Δ` and `0 < L r₀`. -/
theorem normScale_pos {β L : ℕ → ℝ} {Δ : ℝ} {r₀ : ℕ} (hΔ : 0 < Δ) (hL : 0 < L r₀) :
    0 < normScale β L Δ r₀ :=
  Real.rpow_pos_of_pos (div_pos hΔ hL) _

/-- At `s = normScale β L Δ r₀`, the rescaled Hölder constant at order `r₀` equals `1`, provided
`0 < Δ`, `0 < L r₀`, and `nu β r₀ ≠ 0`. -/
theorem rescaleLipschitz_normScale_self {β L : ℕ → ℝ} {Δ : ℝ} {r₀ : ℕ}
    (hΔ : 0 < Δ) (hL : 0 < L r₀) (hν : nu β r₀ ≠ 0) :
    rescaleLipschitz (normScale β L Δ r₀) Δ β L r₀ = 1 := by
  rw [rescaleLipschitz_apply, normScale_apply, ← nu_def, ← Real.rpow_mul (div_nonneg hΔ.le hL.le),
    one_div_mul_cancel hν, Real.rpow_one]
  field_simp [hΔ.ne', hL.ne']

/-- Rescaling accuracy identity:
`normScale β L Δ r₀ * ε / Δ = ε / (L r₀ ^ (1 / nu β r₀) * Δ ^ ((nu β r₀ - 1) / nu β r₀))`. -/
theorem normScale_mul_div_eq {β L : ℕ → ℝ} {Δ ε : ℝ} {r₀ : ℕ}
    (hΔ : 0 < Δ) (hL : 0 < L r₀) (hν : nu β r₀ ≠ 0) :
    normScale β L Δ r₀ * ε / Δ =
      ε / (L r₀ ^ (1 / nu β r₀) * Δ ^ ((nu β r₀ - 1) / nu β r₀)) := by
  set ν : ℝ := nu β r₀
  rw [normScale_apply, Real.div_rpow hΔ.le hL.le]
  have hpow : Δ ^ ((ν - 1) / ν) * Δ ^ (1 / ν) = Δ := by
    rw [← Real.rpow_add hΔ, show (ν - 1) / ν + 1 / ν = 1 by field_simp [hν]; ring,
      Real.rpow_one]
  have hL_ne : L r₀ ^ (1 / ν) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have hΔpow_ne : Δ ^ ((ν - 1) / ν) ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
  rw [show Δ ^ (1 / ν) / L r₀ ^ (1 / ν) * ε / Δ =
      (Δ ^ (1 / ν) * ε) / (L r₀ ^ (1 / ν) * (Δ ^ ((ν - 1) / ν) * Δ ^ (1 / ν))) by
      rw [hpow]; ring]
  have h1Δ_ne : Δ ^ (1 / ν) ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
  field_simp [hL_ne, hΔpow_ne, h1Δ_ne]

/-- At any order `r` with `L r ≥ 0` and `nu β r > 0`,
`rescaleLipschitz (normScale β L Δ r₀) Δ β L r` equals the `(nu β r)`-th power of the ratio
of effective smoothness parameters. -/
theorem rescaleLipschitz_normScale_eq {β L : ℕ → ℝ} {Δ : ℝ} {r₀ r : ℕ}
    (hΔ : 0 < Δ) (hL₀ : 0 < L r₀) (hL : 0 ≤ L r) (hν₀ : nu β r₀ ≠ 0) (hν : nu β r ≠ 0) :
    rescaleLipschitz (normScale β L Δ r₀) Δ β L r =
      ((L r) ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r) /
        ((L r₀) ^ (1 / nu β r₀) * Δ ^ ((nu β r₀ - 1) / nu β r₀))) ^ (nu β r) := by
  set ν₀ : ℝ := nu β r₀
  set ν : ℝ := nu β r
  have h1 : (normScale β L Δ r₀) ^ ν = Δ ^ (ν / ν₀) / L r₀ ^ (ν / ν₀) := by
    rw [normScale_apply, ← Real.rpow_mul (div_nonneg hΔ.le hL₀.le),
      Real.div_rpow hΔ.le hL₀.le, show (1 / ν₀) * ν = ν / ν₀ by ring]
  rw [rescaleLipschitz_apply, ← nu_def, h1]
  have hden_pos : 0 < L r₀ ^ (1 / ν₀) * Δ ^ ((ν₀ - 1) / ν₀) :=
    mul_pos (Real.rpow_pos_of_pos hL₀ _) (Real.rpow_pos_of_pos hΔ _)
  rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hΔ.le _)) hden_pos.le,
    Real.mul_rpow (Real.rpow_nonneg hL _) (Real.rpow_nonneg hΔ.le _),
    Real.mul_rpow (Real.rpow_nonneg hL₀.le _) (Real.rpow_nonneg hΔ.le _),
    ← Real.rpow_mul hL, ← Real.rpow_mul hΔ.le, ← Real.rpow_mul hL₀.le,
    ← Real.rpow_mul hΔ.le]
  have e1 : 1 / ν * ν = 1 := one_div_mul_cancel hν
  have e2 : (ν - 1) / ν * ν = ν - 1 := div_mul_cancel₀ _ hν
  have e3 : 1 / ν₀ * ν = ν / ν₀ := by ring
  have e4 : (ν₀ - 1) / ν₀ * ν = ν - ν / ν₀ := by field_simp [hν₀]
  rw [e1, e2, e3, e4, Real.rpow_one]
  have hΔ1 : Δ ^ (ν - 1) = Δ ^ ν / Δ := by
    rw [Real.rpow_sub hΔ, Real.rpow_one]
  have hΔ2 : Δ ^ (ν - ν / ν₀) = Δ ^ ν / Δ ^ (ν / ν₀) := Real.rpow_sub hΔ _ _
  rw [hΔ1, hΔ2]
  have hL₀ν_ne : L r₀ ^ (ν / ν₀) ≠ 0 := (Real.rpow_pos_of_pos hL₀ _).ne'
  have hΔν_ne : Δ ^ (ν / ν₀) ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
  have hΔ_pow_ne : Δ ^ ν ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
  field_simp [hΔ.ne', hL₀ν_ne, hΔν_ne, hΔ_pow_ne]

/-- Iterated derivative of `rescaleFun s Δ f` assuming `ContDiff ℝ r f`. -/
theorem iteratedDeriv_rescaleFun (s Δ : ℝ) {f : ℝ → ℝ} {r : ℕ} (hf : ContDiff ℝ r f) (x : ℝ) :
    iteratedDeriv r (rescaleFun s Δ f) x = (s ^ r / Δ) * iteratedDeriv r f (s * x) := by
  have hfun : rescaleFun s Δ f = fun t ↦ Δ⁻¹ * f (s * t) := by
    ext t
    simp [rescaleFun_apply, div_eq_inv_mul]
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hf]
  dsimp only
  ring

/-- Iterated derivative of `rescaleFun s Δ f` for globally `C^p` functions and `r ≤ p`. -/
theorem iteratedDeriv_rescaleFun_of_contDiff {p r : ℕ} (hrp : r ≤ p) (s Δ : ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ p f) (x : ℝ) :
    iteratedDeriv r (rescaleFun s Δ f) x = (s ^ r / Δ) * iteratedDeriv r f (s * x) :=
  iteratedDeriv_rescaleFun s Δ (hf.of_le (Nat.cast_le.mpr hrp)) x

/-- Inverse rescaling identity: when `s ≠ 0` and `Δ ≠ 0`,
`rescaleFun s⁻¹ Δ⁻¹ (rescaleFun s Δ f) = f`. -/
@[simp]
theorem rescaleFun_inv {s Δ : ℝ} (hs : s ≠ 0) (hΔ : Δ ≠ 0) (f : ℝ → ℝ) :
    rescaleFun s⁻¹ Δ⁻¹ (rescaleFun s Δ f) = f := by
  ext y
  simp [rescaleFun_apply, mul_inv_cancel_left₀ hs, div_inv_eq_mul]
  field_simp [hΔ]

/-- Forward-inverse rescaling identity: when `s ≠ 0` and `Δ ≠ 0`,
`rescaleFun s Δ (rescaleFun s⁻¹ Δ⁻¹ g) = g`. -/
@[simp]
theorem rescaleFun_inv' {s Δ : ℝ} (hs : s ≠ 0) (hΔ : Δ ≠ 0) (g : ℝ → ℝ) :
    rescaleFun s Δ (rescaleFun s⁻¹ Δ⁻¹ g) = g := by
  ext y
  simp [rescaleFun_apply, div_eq_inv_mul, inv_inv, mul_comm Δ⁻¹]
  field_simp [hs, hΔ]

/-- Equivalence between membership of `rescaleFun s Δ f` in the rescaled Hölder class and
membership of `f` in the original class for `0 < s`, `0 < Δ`, and `ℐ ⊆ Finset.Iic p`. -/
theorem memHolderSmoothClass_rescaleFun_iff {p : ℕ} {ℐ : Finset ℕ} (hℐ : ∀ r ∈ ℐ, r ≤ p)
    {β L : ℕ → ℝ} {s Δ : ℝ} (hs : 0 < s) (hΔ : 0 < Δ) (f : ℝ → ℝ) :
    MemHolderSmoothClass p ℐ β (rescaleLipschitz s Δ β L) 1 (rescaleFun s Δ f) ↔
      MemHolderSmoothClass p ℐ β L Δ f := by
  have hrange : Set.range (rescaleFun s Δ f) = (fun y : ℝ ↦ Δ⁻¹ * y) '' Set.range f := by
    ext z
    simp only [Set.mem_range, Set.mem_image, rescaleFun_apply, div_eq_inv_mul]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f (s * x), ⟨s * x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨y / s, ?_⟩
      rw [mul_div_cancel₀ _ hs.ne']
  have hcd_iff : ContDiff ℝ p (rescaleFun s Δ f) ↔ ContDiff ℝ p f := by
    constructor
    · intro hcd
      have hcomp : f = fun y ↦ Δ * rescaleFun s Δ f (y / s) := by
        ext y
        simp [rescaleFun_apply, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hΔ.ne']
      rw [hcomp]
      exact (hcd.comp (contDiff_id.div_const s)).const_smul Δ
    · intro hcd
      have hcomp : rescaleFun s Δ f = fun x ↦ Δ⁻¹ * f (s * x) := by
        ext x
        simp [rescaleFun_apply, div_eq_inv_mul]
      rw [hcomp]
      exact (hcd.comp (contDiff_const.mul contDiff_id)).const_smul Δ⁻¹
  have hhold_iff : ContDiff ℝ p f →
      ((∀ r ∈ ℐ, ∀ x y : ℝ,
        |iteratedDeriv r (rescaleFun s Δ f) x - iteratedDeriv r (rescaleFun s Δ f) y| ≤
          rescaleLipschitz s Δ β L r * |x - y| ^ β r) ↔
      (∀ r ∈ ℐ, ∀ x y : ℝ,
        |iteratedDeriv r f x - iteratedDeriv r f y| ≤ L r * |x - y| ^ β r)) := fun hf_cd ↦ by
    refine ⟨fun h r hr u v ↦ ?_, fun h r hr x y ↦ ?_⟩
    · have hxy := h r hr (u / s) (v / s)
      rw [iteratedDeriv_rescaleFun_of_contDiff (hℐ r hr) s Δ hf_cd (u / s),
        iteratedDeriv_rescaleFun_of_contDiff (hℐ r hr) s Δ hf_cd (v / s),
        mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne', ← mul_sub, abs_mul,
        abs_of_pos (div_pos (pow_pos hs r) hΔ), rescaleLipschitz_apply] at hxy
      have hdiv : u / s - v / s = (u - v) / s := by ring
      rw [hdiv, abs_div, abs_of_pos hs, Real.div_rpow (abs_nonneg _) hs.le,
        Real.rpow_add hs, Real.rpow_natCast] at hxy
      have hsβ_ne : s ^ β r ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      have hstep : (s ^ r / Δ) * |iteratedDeriv r f u - iteratedDeriv r f v| ≤
          (s ^ r / Δ) * (L r * |u - v| ^ β r) := by
        calc (s ^ r / Δ) * |iteratedDeriv r f u - iteratedDeriv r f v|
            ≤ L r * (s ^ r * s ^ β r) / Δ * (|u - v| ^ β r / s ^ β r) := hxy
          _ = (s ^ r / Δ) * (L r * |u - v| ^ β r) := by
              field_simp [hΔ.ne', hsβ_ne]
      exact le_of_mul_le_mul_left hstep (div_pos (pow_pos hs r) hΔ)
    · rw [iteratedDeriv_rescaleFun_of_contDiff (hℐ r hr) s Δ hf_cd x,
        iteratedDeriv_rescaleFun_of_contDiff (hℐ r hr) s Δ hf_cd y, ← mul_sub, abs_mul,
        abs_of_pos (div_pos (pow_pos hs r) hΔ), rescaleLipschitz_apply,
        Real.rpow_add hs, Real.rpow_natCast]
      have hsub : |s * x - s * y| ^ β r = s ^ β r * |x - y| ^ β r := by
        rw [show s * x - s * y = s * (x - y) by ring, abs_mul, abs_of_pos hs,
          Real.mul_rpow hs.le (abs_nonneg _)]
      have hbd : |iteratedDeriv r f (s * x) - iteratedDeriv r f (s * y)| ≤
          L r * (s ^ β r * |x - y| ^ β r) := by
        simpa only [hsub] using h r hr (s * x) (s * y)
      have hstep : (s ^ r / Δ) * |iteratedDeriv r f (s * x) - iteratedDeriv r f (s * y)| ≤
          (s ^ r / Δ) * (L r * (s ^ β r * |x - y| ^ β r)) :=
        mul_le_mul_of_nonneg_left hbd (div_pos (pow_pos hs r) hΔ).le
      calc (s ^ r / Δ) * |iteratedDeriv r f (s * x) - iteratedDeriv r f (s * y)|
          ≤ (s ^ r / Δ) * (L r * (s ^ β r * |x - y| ^ β r)) := hstep
        _ = L r * (s ^ r * s ^ β r) / Δ * |x - y| ^ β r := by ring
  have hbdd_iff : BddBelow (Set.range (rescaleFun s Δ f)) ↔ BddBelow (Set.range f) := by
    rw [hrange]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨Δ * m, ?_⟩
      rintro y ⟨u, rfl⟩
      have hmu : m ≤ Δ⁻¹ * f u := hm ⟨f u, ⟨u, rfl⟩, rfl⟩
      calc Δ * m ≤ Δ * (Δ⁻¹ * f u) := mul_le_mul_of_nonneg_left hmu hΔ.le
        _ = f u := mul_inv_cancel_left₀ hΔ.ne' (f u)
    · rintro ⟨m, hm⟩
      refine ⟨Δ⁻¹ * m, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (hm hy) (inv_nonneg.mpr hΔ.le)
  have hsInf_eq : BddBelow (Set.range f) →
      sInf (Set.range (rescaleFun s Δ f)) = Δ⁻¹ * sInf (Set.range f) := fun hbdd ↦ by
    rw [hrange]
    refine le_antisymm ?_ ?_
    · have hbdd' : BddBelow ((fun t : ℝ ↦ Δ⁻¹ * t) '' Set.range f) := by
        obtain ⟨m, hm⟩ := hbdd
        exact ⟨Δ⁻¹ * m, by
          rintro _ ⟨u, hu, rfl⟩
          exact mul_le_mul_of_nonneg_left (hm hu) (inv_nonneg.mpr hΔ.le)⟩
      have hmul : Δ * sInf ((fun t : ℝ ↦ Δ⁻¹ * t) '' Set.range f) ≤ sInf (Set.range f) := by
        refine le_csInf (Set.range_nonempty f) fun y hy ↦ ?_
        have h1 : sInf ((fun t : ℝ ↦ Δ⁻¹ * t) '' Set.range f) ≤ Δ⁻¹ * y :=
          csInf_le hbdd' ⟨y, hy, rfl⟩
        calc Δ * sInf ((fun t : ℝ ↦ Δ⁻¹ * t) '' Set.range f) ≤ Δ * (Δ⁻¹ * y) :=
              mul_le_mul_of_nonneg_left h1 hΔ.le
          _ = y := mul_inv_cancel_left₀ hΔ.ne' y
      calc sInf ((fun t : ℝ ↦ Δ⁻¹ * t) '' Set.range f)
          = Δ⁻¹ * (Δ * sInf ((fun t : ℝ ↦ Δ⁻¹ * t) '' Set.range f)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hΔ.ne', one_mul]
        _ ≤ Δ⁻¹ * sInf (Set.range f) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hΔ.le)
    · refine le_csInf ((Set.range_nonempty f).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hy) (inv_nonneg.mpr hΔ.le)
  constructor
  · intro hg
    have hcd := hcd_iff.mp hg.contDiff
    have hhold := (hhold_iff hcd).mp hg.2.1
    have hbdd := hbdd_iff.mp hg.bddBelow
    have hgap := hg.gap_le
    rw [hsInf_eq hbdd, rescaleFun_apply, mul_zero, div_eq_inv_mul, ← mul_sub] at hgap
    refine ⟨hcd, hhold, hbdd, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hgap hΔ.le
    rw [← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul, mul_one] at hmul
    exact hmul
  · intro hf
    have hcd := hcd_iff.mpr hf.contDiff
    have hhold := (hhold_iff hf.contDiff).mpr hf.2.1
    have hbdd := hbdd_iff.mpr hf.bddBelow
    refine ⟨hcd, hhold, hbdd, ?_⟩
    rw [hsInf_eq hf.bddBelow, rescaleFun_apply, mul_zero, div_eq_inv_mul, ← mul_sub]
    calc Δ⁻¹ * (f 0 - sInf (Set.range f)) ≤ Δ⁻¹ * Δ :=
          mul_le_mul_of_nonneg_left hf.gap_le (inv_nonneg.mpr hΔ.le)
      _ = 1 := inv_mul_cancel₀ hΔ.ne'

/-- Stationarity equivalence under coordinate and value rescaling:
`IsEpsStationary (s * ε / Δ) (rescaleFun s Δ f) x ↔ IsEpsStationary ε f (s * x)`
for `0 < s`, `0 < Δ`. -/
theorem isEpsStationary_rescaleFun_iff {s Δ ε : ℝ} (hs : 0 < s) (hΔ : 0 < Δ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    IsEpsStationary (s * ε / Δ) (rescaleFun s Δ f) x ↔ IsEpsStationary ε f (s * x) := by
  have hderiv : deriv (rescaleFun s Δ f) x = (s / Δ) * deriv f (s * x) := by
    simpa only [iteratedDeriv_one, pow_one] using
      iteratedDeriv_rescaleFun_of_contDiff (p := 1) le_rfl s Δ hf x
  simp only [isEpsStationary_iff, hderiv, abs_mul, abs_of_pos (div_pos hs hΔ)]
  have hsd : 0 < s / Δ := div_pos hs hΔ
  rw [show s * ε / Δ = (s / Δ) * ε by ring]
  exact mul_lt_mul_iff_right₀ hsd

end RescaleDefs

/-! ### Query-Algorithm Rescaling & Complexity Invariance -/

section AlgorithmRescale

/-- Transform a deterministic query algorithm by mapping outgoing queries by `qMap`, final output
by `oMap`, and incoming oracle responses by `yMap`. -/
def QueryAlgorithm.mapIO {Y : Type*} (qMap oMap : ℝ → ℝ) (yMap : Y → Y)
    (A : QueryAlgorithm Y) : QueryAlgorithm Y where
  step hist :=
    match A.step (hist.map yMap) with
    | Sum.inl q => Sum.inl (qMap q)
    | Sum.inr x => Sum.inr (oMap x)

/-- Definitional unfolding of `QueryAlgorithm.mapIO`. -/
theorem QueryAlgorithm.mapIO_def {Y : Type*} (qMap oMap : ℝ → ℝ) (yMap : Y → Y)
    (A : QueryAlgorithm Y) :
    A.mapIO qMap oMap yMap =
      ⟨fun hist ↦ match A.step (hist.map yMap) with
        | Sum.inl q => Sum.inl (qMap q)
        | Sum.inr x => Sum.inr (oMap x)⟩ := rfl

@[simp, grind =]
theorem QueryAlgorithm.mapIO_step {Y : Type*} (qMap oMap : ℝ → ℝ) (yMap : Y → Y)
    (A : QueryAlgorithm Y) (hist : List Y) :
    (A.mapIO qMap oMap yMap).step hist =
      match A.step (hist.map yMap) with
      | Sum.inl q => Sum.inl (qMap q)
      | Sum.inr x => Sum.inr (oMap x) := rfl

/-- Executing `A.mapIO qMap oMap yMap` against oracle `o'` agrees with `oMap <$> execAux A o`
whenever `yMap (o' (qMap q)) = o q` for all `q`. -/
theorem execAux_mapIO {Y : Type*} (qMap oMap : ℝ → ℝ) (yMap : Y → Y)
    (A : QueryAlgorithm Y) {o o' : ℝ → Y} (ho : ∀ q, yMap (o' (qMap q)) = o q) :
    ∀ (n : ℕ) (hist : List Y),
      execAux (A.mapIO qMap oMap yMap) o' n hist = (execAux A o n (hist.map yMap)).map oMap
  | 0, hist => by
    simp only [execAux_zero, QueryAlgorithm.mapIO_step]
    cases A.step (hist.map yMap) <;> rfl
  | n + 1, hist => by
    simp only [execAux_succ, QueryAlgorithm.mapIO_step]
    cases hstep : A.step (hist.map yMap) with
    | inl q =>
      dsimp only
      rw [execAux_mapIO qMap oMap yMap A ho n (hist ++ [o' (qMap q)])]
      simp [List.map_append, ho q]
    | inr x => rfl

/-- Transform a randomized query algorithm by applying `QueryAlgorithm.mapIO` on each seed. -/
def RandQueryAlgorithm.mapIO {Y : Type*} (qMap oMap : ℝ → ℝ) (yMap : Y → Y)
    (A : RandQueryAlgorithm Y) : RandQueryAlgorithm Y where
  Seed := A.Seed
  measSpace := A.measSpace
  prob := A.prob
  isProb := A.isProb
  run ω := (A.run ω).mapIO qMap oMap yMap

@[simp, grind =]
theorem RandQueryAlgorithm.mapIO_run {Y : Type*} (qMap oMap : ℝ → ℝ) (yMap : Y → Y)
    (A : RandQueryAlgorithm Y) (ω : A.Seed) :
    (A.mapIO qMap oMap yMap).run ω = (A.run ω).mapIO qMap oMap yMap := rfl

/-- General deterministic query complexity equality under coordinate and value rescaling:
if `ψ (𝒪 f (s * q)) = 𝒪 (rescaleFun s Δ f) q` and `φ (𝒪 g (q / s)) = 𝒪 (rescaleFun s⁻¹ Δ⁻¹ g) q`,
then deterministic query complexity is invariant under rescaling when `1 ≤ p` and `ℐ ⊆ [0, p]`. -/
theorem detQueryComplexity_rescale_eq {Y : Type*} {p : ℕ} (hp : 1 ≤ p) {ℐ : Finset ℕ}
    (hℐ : ∀ r ∈ ℐ, r ≤ p) {β L : ℕ → ℝ} {s Δ ε : ℝ} (hs : 0 < s) (hΔ : 0 < Δ)
    (𝒪 : (ℝ → ℝ) → (ℝ → Y)) (φ ψ : Y → Y)
    (hψ : ∀ f, MemHolderSmoothClass p ℐ β L Δ f →
      ∀ q, ψ (𝒪 f (s * q)) = 𝒪 (rescaleFun s Δ f) q)
    (hφ : ∀ g, MemHolderSmoothClass p ℐ β (rescaleLipschitz s Δ β L) 1 g →
      ∀ q, φ (𝒪 g (q / s)) = 𝒪 (rescaleFun s⁻¹ Δ⁻¹ g) q) :
    detQueryComplexity p ℐ β L Δ ε 𝒪 =
      detQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) 𝒪 := by
  refine le_antisymm ?_ ?_
  · rw [detQueryComplexity_def, detQueryComplexity_def]
    refine le_sInf ?_
    rintro k ⟨N, B, rfl, hB⟩
    refine sInf_le ⟨N, B.mapIO (fun q ↦ s * q) (fun x ↦ s * x) ψ, rfl, ?_⟩
    intro f hf
    have hg : MemHolderSmoothClass p ℐ β (rescaleLipschitz s Δ β L) 1 (rescaleFun s Δ f) :=
      (memHolderSmoothClass_rescaleFun_iff hℐ hs hΔ f).mpr hf
    obtain ⟨x, hx, hstat⟩ := hB (rescaleFun s Δ f) hg
    have hf1 : ContDiff ℝ 1 f := hf.contDiff.of_le (Nat.cast_le.mpr hp)
    refine ⟨s * x, ?_, (isEpsStationary_rescaleFun_iff hs hΔ hf1 x).mp hstat⟩
    rw [execAux_mapIO (fun q ↦ s * q) (fun x ↦ s * x) ψ B (hψ f hf), List.map_nil, hx]
    rfl
  · rw [detQueryComplexity_def, detQueryComplexity_def]
    refine le_sInf ?_
    rintro k ⟨N, A, rfl, hA⟩
    refine sInf_le ⟨N, A.mapIO (fun q ↦ q / s) (fun y ↦ y / s) φ, rfl, ?_⟩
    intro g hg
    have hf : MemHolderSmoothClass p ℐ β L Δ (rescaleFun s⁻¹ Δ⁻¹ g) := by
      rw [← memHolderSmoothClass_rescaleFun_iff hℐ hs hΔ (rescaleFun s⁻¹ Δ⁻¹ g),
        rescaleFun_inv' hs.ne' hΔ.ne' g]
      exact hg
    obtain ⟨y, hy, hstat⟩ := hA (rescaleFun s⁻¹ Δ⁻¹ g) hf
    have hf1 : ContDiff ℝ 1 (rescaleFun s⁻¹ Δ⁻¹ g) := hf.contDiff.of_le (Nat.cast_le.mpr hp)
    refine ⟨y / s, ?_, ?_⟩
    · rw [execAux_mapIO (fun q ↦ q / s) (fun y ↦ y / s) φ A (hφ g hg), List.map_nil, hy]
      rfl
    · have hst := (isEpsStationary_rescaleFun_iff hs hΔ hf1 (y / s)).mpr
        (by simpa only [mul_div_cancel₀ _ hs.ne'] using hstat)
      simpa only [rescaleFun_inv' hs.ne' hΔ.ne' g] using hst

/-- General randomized query complexity equality under coordinate and value rescaling. -/
theorem randQueryComplexity_rescale_eq {Y : Type*} {p : ℕ} (hp : 1 ≤ p) {ℐ : Finset ℕ}
    (hℐ : ∀ r ∈ ℐ, r ≤ p) {β L : ℕ → ℝ} {s Δ ε : ℝ} (hs : 0 < s) (hΔ : 0 < Δ)
    (𝒪 : (ℝ → ℝ) → (ℝ → Y)) (φ ψ : Y → Y)
    (hψ : ∀ f, MemHolderSmoothClass p ℐ β L Δ f →
      ∀ q, ψ (𝒪 f (s * q)) = 𝒪 (rescaleFun s Δ f) q)
    (hφ : ∀ g, MemHolderSmoothClass p ℐ β (rescaleLipschitz s Δ β L) 1 g →
      ∀ q, φ (𝒪 g (q / s)) = 𝒪 (rescaleFun s⁻¹ Δ⁻¹ g) q) :
    randQueryComplexity p ℐ β L Δ ε 𝒪 =
      randQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) 𝒪 := by
  refine le_antisymm ?_ ?_
  · rw [randQueryComplexity_def, randQueryComplexity_def]
    refine le_sInf ?_
    rintro k ⟨N, B, rfl, hB⟩
    refine sInf_le ⟨N, B.mapIO (fun q ↦ s * q) (fun x ↦ s * x) ψ, rfl, ?_⟩
    refine ⟨fun f hf ω ↦ ?_, fun f hf ↦ ?_⟩
    · have hg := (memHolderSmoothClass_rescaleFun_iff hℐ hs hΔ f).mpr hf
      dsimp only [RandQueryAlgorithm.mapIO]
      rw [execAux_mapIO (fun q ↦ s * q) (fun x ↦ s * x) ψ (B.run ω) (hψ f hf), List.map_nil]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hB.1 (rescaleFun s Δ f) hg ω)
      rw [hx]
      rfl
    · have hg := (memHolderSmoothClass_rescaleFun_iff hℐ hs hΔ f).mpr hf
      have hf1 : ContDiff ℝ 1 f := hf.contDiff.of_le (Nat.cast_le.mpr hp)
      dsimp only [RandQueryAlgorithm.mapIO]
      have hev :
          {ω : B.Seed |
            ∃ x, execAux ((B.run ω).mapIO (fun q ↦ s * q) (fun x ↦ s * x) ψ) (𝒪 f) N [] =
              some x ∧ IsEpsStationary ε f x} =
            {ω : B.Seed |
              ∃ x, execAux (B.run ω) (𝒪 (rescaleFun s Δ f)) N [] = some x ∧
                IsEpsStationary (s * ε / Δ) (rescaleFun s Δ f) x} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [execAux_mapIO (fun q ↦ s * q) (fun x ↦ s * x) ψ (B.run ω) (hψ f hf), List.map_nil]
        constructor
        · rintro ⟨y, hy, hst⟩
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy
          exact ⟨x, hx, (isEpsStationary_rescaleFun_iff hs hΔ hf1 x).mpr hst⟩
        · rintro ⟨x, hx, hst⟩
          exact ⟨s * x, by rw [hx]; rfl,
            (isEpsStationary_rescaleFun_iff hs hΔ hf1 x).mp hst⟩
      rw [hev]
      exact hB.2 (rescaleFun s Δ f) hg
  · rw [randQueryComplexity_def, randQueryComplexity_def]
    refine le_sInf ?_
    rintro k ⟨N, A, rfl, hA⟩
    refine sInf_le ⟨N, A.mapIO (fun q ↦ q / s) (fun y ↦ y / s) φ, rfl, ?_⟩
    refine ⟨fun g hg ω ↦ ?_, fun g hg ↦ ?_⟩
    · have hf : MemHolderSmoothClass p ℐ β L Δ (rescaleFun s⁻¹ Δ⁻¹ g) := by
        rw [← memHolderSmoothClass_rescaleFun_iff hℐ hs hΔ (rescaleFun s⁻¹ Δ⁻¹ g),
          rescaleFun_inv' hs.ne' hΔ.ne' g]
        exact hg
      dsimp only [RandQueryAlgorithm.mapIO]
      rw [execAux_mapIO (fun q ↦ q / s) (fun y ↦ y / s) φ (A.run ω) (hφ g hg), List.map_nil]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hA.1 (rescaleFun s⁻¹ Δ⁻¹ g) hf ω)
      rw [hy]
      rfl
    · have hf : MemHolderSmoothClass p ℐ β L Δ (rescaleFun s⁻¹ Δ⁻¹ g) := by
        rw [← memHolderSmoothClass_rescaleFun_iff hℐ hs hΔ (rescaleFun s⁻¹ Δ⁻¹ g),
          rescaleFun_inv' hs.ne' hΔ.ne' g]
        exact hg
      have hf1 : ContDiff ℝ 1 (rescaleFun s⁻¹ Δ⁻¹ g) := hf.contDiff.of_le (Nat.cast_le.mpr hp)
      dsimp only [RandQueryAlgorithm.mapIO]
      have hev :
          {ω : A.Seed |
            ∃ x, execAux ((A.run ω).mapIO (fun q ↦ q / s) (fun y ↦ y / s) φ) (𝒪 g) N [] =
              some x ∧ IsEpsStationary (s * ε / Δ) g x} =
            {ω : A.Seed |
              ∃ y, execAux (A.run ω) (𝒪 (rescaleFun s⁻¹ Δ⁻¹ g)) N [] = some y ∧
                IsEpsStationary ε (rescaleFun s⁻¹ Δ⁻¹ g) y} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [execAux_mapIO (fun q ↦ q / s) (fun y ↦ y / s) φ (A.run ω) (hφ g hg), List.map_nil]
        constructor
        · rintro ⟨x, hx, hst⟩
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
          refine ⟨y, hy, ?_⟩
          have hst' := (isEpsStationary_rescaleFun_iff hs hΔ hf1 (y / s)).mp
            (by simpa only [rescaleFun_inv' hs.ne' hΔ.ne' g] using hst)
          simpa only [mul_div_cancel₀ _ hs.ne'] using hst'
        · rintro ⟨y, hy, hst⟩
          refine ⟨y / s, by rw [hy]; rfl, ?_⟩
          have hst' := (isEpsStationary_rescaleFun_iff hs hΔ hf1 (y / s)).mpr
            (by simpa only [mul_div_cancel₀ _ hs.ne'] using hst)
          simpa only [rescaleFun_inv' hs.ne' hΔ.ne' g] using hst'
      rw [hev]
      exact hA.2 (rescaleFun s⁻¹ Δ⁻¹ g) hf

end AlgorithmRescale

/-! ### Oracle-Specific Normalization Identities -/

section OracleNormalizations

private lemma oracle0_rescale_fwd (s Δ : ℝ) (f : ℝ → ℝ) (q : ℝ) :
    (fun v : ℝ ↦ v / Δ) (oracle0 f (s * q)) = oracle0 (rescaleFun s Δ f) q := rfl

private lemma oracle0_rescale_bwd (s Δ : ℝ) (g : ℝ → ℝ) (q : ℝ) :
    (fun v : ℝ ↦ Δ * v) (oracle0 g (q / s)) = oracle0 (rescaleFun s⁻¹ Δ⁻¹ g) q := by
  simp only [oracle0_apply, rescaleFun_apply, div_eq_inv_mul, inv_inv, mul_comm s⁻¹ q]

private lemma oracle1_rescale_fwd (s Δ : ℝ) {p : ℕ} (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf : ContDiff ℝ p f) (q : ℝ) :
    (fun v : ℝ ↦ (s / Δ) * v) (oracle1 f (s * q)) = oracle1 (rescaleFun s Δ f) q := by
  simpa only [oracle1_apply, iteratedDeriv_one, pow_one] using
    (iteratedDeriv_rescaleFun_of_contDiff hp s Δ hf q).symm

private lemma oracle1_rescale_bwd (s Δ : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {g : ℝ → ℝ} (hg : ContDiff ℝ p g) (q : ℝ) :
    (fun v : ℝ ↦ (Δ / s) * v) (oracle1 g (q / s)) = oracle1 (rescaleFun s⁻¹ Δ⁻¹ g) q := by
  have hid := (iteratedDeriv_rescaleFun_of_contDiff hp s⁻¹ Δ⁻¹ hg q).symm
  simp only [iteratedDeriv_one, pow_one] at hid
  rw [← oracle1_apply, ← oracle1_apply] at hid
  rw [← hid]
  simp only [div_eq_inv_mul, inv_inv]
  rw [mul_comm s⁻¹ q]
  ring

private lemma oracle01_rescale_fwd (s Δ : ℝ) {p : ℕ} (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf : ContDiff ℝ p f) (q : ℝ) :
    (fun v : ℝ × ℝ ↦ (v.1 / Δ, (s / Δ) * v.2)) (oracle01 f (s * q)) =
      oracle01 (rescaleFun s Δ f) q := by
  ext
  · exact oracle0_rescale_fwd s Δ f q
  · exact oracle1_rescale_fwd s Δ hp hf q

private lemma oracle01_rescale_bwd (s Δ : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {g : ℝ → ℝ} (hg : ContDiff ℝ p g) (q : ℝ) :
    (fun v : ℝ × ℝ ↦ (Δ * v.1, (Δ / s) * v.2)) (oracle01 g (q / s)) =
      oracle01 (rescaleFun s⁻¹ Δ⁻¹ g) q := by
  ext
  · exact oracle0_rescale_bwd s Δ g q
  · exact oracle1_rescale_bwd s Δ hp hg q

private lemma oracle1ToP_rescale_fwd (p : ℕ) (s Δ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ p f) (q : ℝ) :
    (fun v : Fin p → ℝ ↦ fun i ↦ (s ^ (i.1 + 1) / Δ) * v i) (oracle1ToP p f (s * q)) =
      oracle1ToP p (rescaleFun s Δ f) q := by
  ext i
  exact (iteratedDeriv_rescaleFun_of_contDiff (Nat.succ_le_of_lt i.isLt) s Δ hf q).symm

private lemma oracle1ToP_rescale_bwd (p : ℕ) {s Δ : ℝ} (hs : s ≠ 0) (hΔ : Δ ≠ 0)
    {g : ℝ → ℝ} (hg : ContDiff ℝ p g) (q : ℝ) :
    (fun v : Fin p → ℝ ↦ fun i ↦ (Δ / s ^ (i.1 + 1)) * v i) (oracle1ToP p g (q / s)) =
      oracle1ToP p (rescaleFun s⁻¹ Δ⁻¹ g) q := by
  ext i
  have hid := (iteratedDeriv_rescaleFun_of_contDiff (Nat.succ_le_of_lt i.isLt) s⁻¹ Δ⁻¹ hg q).symm
  simp only [oracle1ToP_apply] at hid ⊢
  rw [← hid, inv_pow, div_eq_inv_mul, div_eq_inv_mul, mul_comm s⁻¹ q]
  field_simp [hs, hΔ]

private lemma oracle0ToP_rescale_fwd (p : ℕ) (s Δ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ p f) (q : ℝ) :
    (fun v : Fin (p + 1) → ℝ ↦ fun i ↦ (s ^ i.1 / Δ) * v i) (oracle0ToP p f (s * q)) =
      oracle0ToP p (rescaleFun s Δ f) q := by
  ext i
  exact (iteratedDeriv_rescaleFun_of_contDiff (Nat.le_of_lt_succ i.isLt) s Δ hf q).symm

private lemma oracle0ToP_rescale_bwd (p : ℕ) {s Δ : ℝ} (hs : s ≠ 0) (hΔ : Δ ≠ 0)
    {g : ℝ → ℝ} (hg : ContDiff ℝ p g) (q : ℝ) :
    (fun v : Fin (p + 1) → ℝ ↦ fun i ↦ (Δ / s ^ i.1) * v i) (oracle0ToP p g (q / s)) =
      oracle0ToP p (rescaleFun s⁻¹ Δ⁻¹ g) q := by
  ext i
  have hid := (iteratedDeriv_rescaleFun_of_contDiff (Nat.le_of_lt_succ i.isLt) s⁻¹ Δ⁻¹ hg q).symm
  simp only [oracle0ToP_apply] at hid ⊢
  rw [← hid, inv_pow, div_eq_inv_mul, div_eq_inv_mul, mul_comm s⁻¹ q]
  field_simp [hs, hΔ]

section GeneralScale

variable {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {s Δ ε : ℝ}

/-- Rescaling invariance of deterministic query complexity for `oracle0`. -/
theorem detQueryComplexity_rescale_oracle0 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hs : 0 < s) (hΔ : 0 < Δ) :
    detQueryComplexity p ℐ β L Δ ε oracle0 =
      detQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) oracle0 :=
  detQueryComplexity_rescale_eq hp hℐ hs hΔ oracle0 (fun v ↦ Δ * v) (fun v ↦ v / Δ)
    (fun f _ q ↦ oracle0_rescale_fwd s Δ f q)
    (fun g _ q ↦ oracle0_rescale_bwd s Δ g q)

/-- Rescaling invariance of randomized query complexity for `oracle0`. -/
theorem randQueryComplexity_rescale_oracle0 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hs : 0 < s) (hΔ : 0 < Δ) :
    randQueryComplexity p ℐ β L Δ ε oracle0 =
      randQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) oracle0 :=
  randQueryComplexity_rescale_eq hp hℐ hs hΔ oracle0 (fun v ↦ Δ * v) (fun v ↦ v / Δ)
    (fun f _ q ↦ oracle0_rescale_fwd s Δ f q)
    (fun g _ q ↦ oracle0_rescale_bwd s Δ g q)

/-- Rescaling invariance of deterministic query complexity for `oracle1`. -/
theorem detQueryComplexity_rescale_oracle1 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hs : 0 < s) (hΔ : 0 < Δ) :
    detQueryComplexity p ℐ β L Δ ε oracle1 =
      detQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) oracle1 :=
  detQueryComplexity_rescale_eq hp hℐ hs hΔ oracle1 (fun v ↦ (Δ / s) * v) (fun v ↦ (s / Δ) * v)
    (fun _ hf q ↦ oracle1_rescale_fwd s Δ hp hf.contDiff q)
    (fun _ hg q ↦ oracle1_rescale_bwd s Δ hp hg.contDiff q)

/-- Rescaling invariance of randomized query complexity for `oracle1`. -/
theorem randQueryComplexity_rescale_oracle1 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hs : 0 < s) (hΔ : 0 < Δ) :
    randQueryComplexity p ℐ β L Δ ε oracle1 =
      randQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) oracle1 :=
  randQueryComplexity_rescale_eq hp hℐ hs hΔ oracle1 (fun v ↦ (Δ / s) * v) (fun v ↦ (s / Δ) * v)
    (fun _ hf q ↦ oracle1_rescale_fwd s Δ hp hf.contDiff q)
    (fun _ hg q ↦ oracle1_rescale_bwd s Δ hp hg.contDiff q)

/-- Rescaling invariance of deterministic query complexity for `oracle01`. -/
theorem detQueryComplexity_rescale_oracle01 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hs : 0 < s) (hΔ : 0 < Δ) :
    detQueryComplexity p ℐ β L Δ ε oracle01 =
      detQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) oracle01 :=
  detQueryComplexity_rescale_eq hp hℐ hs hΔ oracle01
    (fun v ↦ (Δ * v.1, (Δ / s) * v.2)) (fun v ↦ (v.1 / Δ, (s / Δ) * v.2))
    (fun _ hf q ↦ oracle01_rescale_fwd s Δ hp hf.contDiff q)
    (fun _ hg q ↦ oracle01_rescale_bwd s Δ hp hg.contDiff q)

/-- Rescaling invariance of randomized query complexity for `oracle01`. -/
theorem randQueryComplexity_rescale_oracle01 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hs : 0 < s) (hΔ : 0 < Δ) :
    randQueryComplexity p ℐ β L Δ ε oracle01 =
      randQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) oracle01 :=
  randQueryComplexity_rescale_eq hp hℐ hs hΔ oracle01
    (fun v ↦ (Δ * v.1, (Δ / s) * v.2)) (fun v ↦ (v.1 / Δ, (s / Δ) * v.2))
    (fun _ hf q ↦ oracle01_rescale_fwd s Δ hp hf.contDiff q)
    (fun _ hg q ↦ oracle01_rescale_bwd s Δ hp hg.contDiff q)

/-- Rescaling invariance of deterministic query complexity for `oracle1ToP p`. -/
theorem detQueryComplexity_rescale_oracle1ToP (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hs : 0 < s) (hΔ : 0 < Δ) :
    detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) =
      detQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) (oracle1ToP p) :=
  detQueryComplexity_rescale_eq hp hℐ hs hΔ (oracle1ToP p)
    (fun v i ↦ (Δ / s ^ (i.1 + 1)) * v i) (fun v i ↦ (s ^ (i.1 + 1) / Δ) * v i)
    (fun _ hf q ↦ oracle1ToP_rescale_fwd p s Δ hf.contDiff q)
    (fun _ hg q ↦ oracle1ToP_rescale_bwd p hs.ne' hΔ.ne' hg.contDiff q)

/-- Rescaling invariance of randomized query complexity for `oracle1ToP p`. -/
theorem randQueryComplexity_rescale_oracle1ToP (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hs : 0 < s) (hΔ : 0 < Δ) :
    randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) =
      randQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) (oracle1ToP p) :=
  randQueryComplexity_rescale_eq hp hℐ hs hΔ (oracle1ToP p)
    (fun v i ↦ (Δ / s ^ (i.1 + 1)) * v i) (fun v i ↦ (s ^ (i.1 + 1) / Δ) * v i)
    (fun _ hf q ↦ oracle1ToP_rescale_fwd p s Δ hf.contDiff q)
    (fun _ hg q ↦ oracle1ToP_rescale_bwd p hs.ne' hΔ.ne' hg.contDiff q)

/-- Rescaling invariance of deterministic query complexity for `oracle0ToP p`. -/
theorem detQueryComplexity_rescale_oracle0ToP (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hs : 0 < s) (hΔ : 0 < Δ) :
    detQueryComplexity p ℐ β L Δ ε (oracle0ToP p) =
      detQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) (oracle0ToP p) :=
  detQueryComplexity_rescale_eq hp hℐ hs hΔ (oracle0ToP p)
    (fun v i ↦ (Δ / s ^ i.1) * v i) (fun v i ↦ (s ^ i.1 / Δ) * v i)
    (fun _ hf q ↦ oracle0ToP_rescale_fwd p s Δ hf.contDiff q)
    (fun _ hg q ↦ oracle0ToP_rescale_bwd p hs.ne' hΔ.ne' hg.contDiff q)

/-- Rescaling invariance of randomized query complexity for `oracle0ToP p`. -/
theorem randQueryComplexity_rescale_oracle0ToP (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hs : 0 < s) (hΔ : 0 < Δ) :
    randQueryComplexity p ℐ β L Δ ε (oracle0ToP p) =
      randQueryComplexity p ℐ β (rescaleLipschitz s Δ β L) 1 (s * ε / Δ) (oracle0ToP p) :=
  randQueryComplexity_rescale_eq hp hℐ hs hΔ (oracle0ToP p)
    (fun v i ↦ (Δ / s ^ i.1) * v i) (fun v i ↦ (s ^ i.1 / Δ) * v i)
    (fun _ hf q ↦ oracle0ToP_rescale_fwd p s Δ hf.contDiff q)
    (fun _ hg q ↦ oracle0ToP_rescale_bwd p hs.ne' hΔ.ne' hg.contDiff q)

end GeneralScale

section NormalizationLemma

variable {p : ℕ} {ℐ : Finset ℕ} {β L : ℕ → ℝ} {Δ ε : ℝ}

/-- For `1 ≤ p`, `ℐ ⊆ {0, ..., p}`, `0 ≤ β p`, `0 < L p`, and `0 < Δ`, rescaling at spatial scale
`normScale β L Δ p` normalizes `(L p, Δ)` to `(1, 1)` and preserves deterministic `oracle0` query
complexity at rescaled accuracy `ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))`. -/
theorem detQueryComplexity_normalization_oracle0 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hβ : 0 ≤ β p) (hL : 0 < L p) (hΔ : 0 < Δ) :
    rescaleLipschitz (normScale β L Δ p) Δ β L p = 1 ∧
      detQueryComplexity p ℐ β L Δ ε oracle0 =
        detQueryComplexity p ℐ β (rescaleLipschitz (normScale β L Δ p) Δ β L) 1
          (ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))) oracle0 := by
  have hν : nu β p ≠ 0 := by
    rw [nu_def]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rescaleLipschitz_normScale_self hΔ hL hν, ?_⟩
  rw [← normScale_mul_div_eq hΔ hL hν]
  exact detQueryComplexity_rescale_oracle0 hp hℐ (normScale_pos hΔ hL) hΔ

/-- For `1 ≤ p`, `ℐ ⊆ {0, ..., p}`, `0 ≤ β p`, `0 < L p`, and `0 < Δ`, rescaling at spatial scale
`normScale β L Δ p` normalizes `(L p, Δ)` to `(1, 1)` and preserves randomized `oracle0` query
complexity at rescaled accuracy `ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))`. -/
theorem randQueryComplexity_normalization_oracle0 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hβ : 0 ≤ β p) (hL : 0 < L p) (hΔ : 0 < Δ) :
    rescaleLipschitz (normScale β L Δ p) Δ β L p = 1 ∧
      randQueryComplexity p ℐ β L Δ ε oracle0 =
        randQueryComplexity p ℐ β (rescaleLipschitz (normScale β L Δ p) Δ β L) 1
          (ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))) oracle0 := by
  have hν : nu β p ≠ 0 := by
    rw [nu_def]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rescaleLipschitz_normScale_self hΔ hL hν, ?_⟩
  rw [← normScale_mul_div_eq hΔ hL hν]
  exact randQueryComplexity_rescale_oracle0 hp hℐ (normScale_pos hΔ hL) hΔ

/-- For `1 ≤ p`, `ℐ ⊆ {0, ..., p}`, `0 ≤ β p`, `0 < L p`, and `0 < Δ`, rescaling at spatial scale
`normScale β L Δ p` normalizes `(L p, Δ)` to `(1, 1)` and preserves deterministic `oracle1` query
complexity at rescaled accuracy `ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))`. -/
theorem detQueryComplexity_normalization_oracle1 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hβ : 0 ≤ β p) (hL : 0 < L p) (hΔ : 0 < Δ) :
    rescaleLipschitz (normScale β L Δ p) Δ β L p = 1 ∧
      detQueryComplexity p ℐ β L Δ ε oracle1 =
        detQueryComplexity p ℐ β (rescaleLipschitz (normScale β L Δ p) Δ β L) 1
          (ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))) oracle1 := by
  have hν : nu β p ≠ 0 := by
    rw [nu_def]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rescaleLipschitz_normScale_self hΔ hL hν, ?_⟩
  rw [← normScale_mul_div_eq hΔ hL hν]
  exact detQueryComplexity_rescale_oracle1 hp hℐ (normScale_pos hΔ hL) hΔ

/-- For `1 ≤ p`, `ℐ ⊆ {0, ..., p}`, `0 ≤ β p`, `0 < L p`, and `0 < Δ`, rescaling at spatial scale
`normScale β L Δ p` normalizes `(L p, Δ)` to `(1, 1)` and preserves randomized `oracle1` query
complexity at rescaled accuracy `ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))`. -/
theorem randQueryComplexity_normalization_oracle1 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hβ : 0 ≤ β p) (hL : 0 < L p) (hΔ : 0 < Δ) :
    rescaleLipschitz (normScale β L Δ p) Δ β L p = 1 ∧
      randQueryComplexity p ℐ β L Δ ε oracle1 =
        randQueryComplexity p ℐ β (rescaleLipschitz (normScale β L Δ p) Δ β L) 1
          (ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))) oracle1 := by
  have hν : nu β p ≠ 0 := by
    rw [nu_def]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rescaleLipschitz_normScale_self hΔ hL hν, ?_⟩
  rw [← normScale_mul_div_eq hΔ hL hν]
  exact randQueryComplexity_rescale_oracle1 hp hℐ (normScale_pos hΔ hL) hΔ

/-- For `1 ≤ p`, `ℐ ⊆ {0, ..., p}`, `0 ≤ β p`, `0 < L p`, and `0 < Δ`, rescaling at spatial scale
`normScale β L Δ p` normalizes `(L p, Δ)` to `(1, 1)` and preserves deterministic `oracle01` query
complexity at rescaled accuracy `ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))`. -/
theorem detQueryComplexity_normalization_oracle01 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hβ : 0 ≤ β p) (hL : 0 < L p) (hΔ : 0 < Δ) :
    rescaleLipschitz (normScale β L Δ p) Δ β L p = 1 ∧
      detQueryComplexity p ℐ β L Δ ε oracle01 =
        detQueryComplexity p ℐ β (rescaleLipschitz (normScale β L Δ p) Δ β L) 1
          (ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))) oracle01 := by
  have hν : nu β p ≠ 0 := by
    rw [nu_def]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rescaleLipschitz_normScale_self hΔ hL hν, ?_⟩
  rw [← normScale_mul_div_eq hΔ hL hν]
  exact detQueryComplexity_rescale_oracle01 hp hℐ (normScale_pos hΔ hL) hΔ

/-- For `1 ≤ p`, `ℐ ⊆ {0, ..., p}`, `0 ≤ β p`, `0 < L p`, and `0 < Δ`, rescaling at spatial scale
`normScale β L Δ p` normalizes `(L p, Δ)` to `(1, 1)` and preserves randomized `oracle01` query
complexity at rescaled accuracy `ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))`. -/
theorem randQueryComplexity_normalization_oracle01 (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hβ : 0 ≤ β p) (hL : 0 < L p) (hΔ : 0 < Δ) :
    rescaleLipschitz (normScale β L Δ p) Δ β L p = 1 ∧
      randQueryComplexity p ℐ β L Δ ε oracle01 =
        randQueryComplexity p ℐ β (rescaleLipschitz (normScale β L Δ p) Δ β L) 1
          (ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))) oracle01 := by
  have hν : nu β p ≠ 0 := by
    rw [nu_def]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rescaleLipschitz_normScale_self hΔ hL hν, ?_⟩
  rw [← normScale_mul_div_eq hΔ hL hν]
  exact randQueryComplexity_rescale_oracle01 hp hℐ (normScale_pos hΔ hL) hΔ

/-- For `1 ≤ p`, `ℐ ⊆ {0, ..., p}`, `0 ≤ β p`, `0 < L p`, and `0 < Δ`, rescaling at spatial scale
`normScale β L Δ p` normalizes `(L p, Δ)` to `(1, 1)` and preserves deterministic `oracle1ToP p`
query complexity at rescaled accuracy `ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))`. -/
theorem detQueryComplexity_normalization_oracle1ToP (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hβ : 0 ≤ β p) (hL : 0 < L p) (hΔ : 0 < Δ) :
    rescaleLipschitz (normScale β L Δ p) Δ β L p = 1 ∧
      detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) =
        detQueryComplexity p ℐ β (rescaleLipschitz (normScale β L Δ p) Δ β L) 1
          (ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))) (oracle1ToP p) := by
  have hν : nu β p ≠ 0 := by
    rw [nu_def]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rescaleLipschitz_normScale_self hΔ hL hν, ?_⟩
  rw [← normScale_mul_div_eq hΔ hL hν]
  exact detQueryComplexity_rescale_oracle1ToP hp hℐ (normScale_pos hΔ hL) hΔ

/-- For `1 ≤ p`, `ℐ ⊆ {0, ..., p}`, `0 ≤ β p`, `0 < L p`, and `0 < Δ`, rescaling at spatial scale
`normScale β L Δ p` normalizes `(L p, Δ)` to `(1, 1)` and preserves randomized `oracle1ToP p` query
complexity at rescaled accuracy `ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))`. -/
theorem randQueryComplexity_normalization_oracle1ToP (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hβ : 0 ≤ β p) (hL : 0 < L p) (hΔ : 0 < Δ) :
    rescaleLipschitz (normScale β L Δ p) Δ β L p = 1 ∧
      randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) =
        randQueryComplexity p ℐ β (rescaleLipschitz (normScale β L Δ p) Δ β L) 1
          (ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))) (oracle1ToP p) := by
  have hν : nu β p ≠ 0 := by
    rw [nu_def]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rescaleLipschitz_normScale_self hΔ hL hν, ?_⟩
  rw [← normScale_mul_div_eq hΔ hL hν]
  exact randQueryComplexity_rescale_oracle1ToP hp hℐ (normScale_pos hΔ hL) hΔ

/-- For `1 ≤ p`, `ℐ ⊆ {0, ..., p}`, `0 ≤ β p`, `0 < L p`, and `0 < Δ`, rescaling at spatial scale
`normScale β L Δ p` normalizes `(L p, Δ)` to `(1, 1)` and preserves deterministic `oracle0ToP p`
query complexity at rescaled accuracy `ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))`. -/
theorem detQueryComplexity_normalization_oracle0ToP (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hβ : 0 ≤ β p) (hL : 0 < L p) (hΔ : 0 < Δ) :
    rescaleLipschitz (normScale β L Δ p) Δ β L p = 1 ∧
      detQueryComplexity p ℐ β L Δ ε (oracle0ToP p) =
        detQueryComplexity p ℐ β (rescaleLipschitz (normScale β L Δ p) Δ β L) 1
          (ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))) (oracle0ToP p) := by
  have hν : nu β p ≠ 0 := by
    rw [nu_def]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rescaleLipschitz_normScale_self hΔ hL hν, ?_⟩
  rw [← normScale_mul_div_eq hΔ hL hν]
  exact detQueryComplexity_rescale_oracle0ToP hp hℐ (normScale_pos hΔ hL) hΔ

/-- For `1 ≤ p`, `ℐ ⊆ {0, ..., p}`, `0 ≤ β p`, `0 < L p`, and `0 < Δ`, rescaling at spatial scale
`normScale β L Δ p` normalizes `(L p, Δ)` to `(1, 1)` and preserves randomized `oracle0ToP p` query
complexity at rescaled accuracy `ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))`. -/
theorem randQueryComplexity_normalization_oracle0ToP (hp : 1 ≤ p) (hℐ : ∀ r ∈ ℐ, r ≤ p)
    (hβ : 0 ≤ β p) (hL : 0 < L p) (hΔ : 0 < Δ) :
    rescaleLipschitz (normScale β L Δ p) Δ β L p = 1 ∧
      randQueryComplexity p ℐ β L Δ ε (oracle0ToP p) =
        randQueryComplexity p ℐ β (rescaleLipschitz (normScale β L Δ p) Δ β L) 1
          (ε / (L p ^ (1 / nu β p) * Δ ^ ((nu β p - 1) / nu β p))) (oracle0ToP p) := by
  have hν : nu β p ≠ 0 := by
    rw [nu_def]
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rescaleLipschitz_normScale_self hΔ hL hν, ?_⟩
  rw [← normScale_mul_div_eq hΔ hL hν]
  exact randQueryComplexity_rescale_oracle0ToP hp hℐ (normScale_pos hΔ hL) hΔ

end NormalizationLemma

end OracleNormalizations

end Papers.arxiv_2610_16295

