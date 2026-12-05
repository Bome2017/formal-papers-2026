module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Quang Ham, Dung The Tran,
   "Erdős--Falconer distance conjecture from an analytic perspective", arXiv:2607.05926,
   https://arxiv.org/abs/2607.05926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05926.Transfer
public import Mathlib.GroupTheory.Index

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kloosterman Autocorrelation, Model Regimes, Obstructions, and $q^{-1/2}$ Bound

Sections 4.1–4.3 of `arXiv:2607.05926` (Le Quang Ham and Dung The Tran,
*Erdős--Falconer distance conjecture from an analytic perspective*):

- Equations `(4.1)` and `(4.2)` (`sum_erase_zero_kloosterman_mul_eq_complex`,
  `sum_erase_zero_kloosterman_mul_eq`, `sum_erase_zero_kloosterman_sq`): elementary
  autocorrelation and second-moment identities for `R_λ(s)`.
- Subsection 4.1 (`prop_concentrated_measures`, `cosetUnion`, `prop_coset_unions`,
  `prop_coset_unions_of_le`): supporting regimes for concentrated measures (`|supp λ| ≤ A √q`)
  and multiplicative coset unions `H ≤ K^×`.
- Subsection 4.2 (`prop_full_support_eval`, `prop_full_support`, `not_kloostermanL1Conjecture_one`,
  `prop_near_full_bound`, `prop_near_full_tendsto`): failure at full support (`α = 1`) and along
  sequences of densities tending to `1`.
- Subsection 4.3 (`prop_theta_half`): unconditional `q^{-1/2}` lower bound for `0 < α < 1`.

## Main declarations

- `Papers.arxiv_2607_05926.sum_erase_zero_kloosterman_mul_eq`
- `Papers.arxiv_2607_05926.sum_erase_zero_kloosterman_sq`
- `Papers.arxiv_2607_05926.prop_concentrated_measures`
- `Papers.arxiv_2607_05926.cosetUnion`
- `Papers.arxiv_2607_05926.prop_coset_unions`
- `Papers.arxiv_2607_05926.prop_coset_unions_of_le`
- `Papers.arxiv_2607_05926.prop_full_support`
- `Papers.arxiv_2607_05926.not_kloostermanL1Conjecture_one`
- `Papers.arxiv_2607_05926.prop_near_full_bound`
- `Papers.arxiv_2607_05926.prop_near_full_tendsto`
- `Papers.arxiv_2607_05926.prop_theta_half`

## Source correspondence

- `Erdos--Falconer_distance_conjecture_from_an_analytic_perspective.tex` (`arXiv:2607.05926`):
  - Eq. `\eqref{eq:K-autocorrelation-discussion}`, `\eqref{eq:second-moment-discussion}`:
    `sum_erase_zero_kloosterman_mul_eq`, `sum_erase_zero_kloosterman_sq`.
  - Section 4.1: `prop_concentrated_measures`, `prop_coset_unions`,
    `prop_coset_unions_of_le`.
  - Section 4.2:
    `prop_full_support`, `not_kloostermanL1Conjecture_one`, `prop_near_full_bound`,
    `prop_near_full_tendsto`.
  - Section 4.3: `prop_theta_half`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05926

open Filter PaperLib.FiniteFieldDistance

/-! ### Autocorrelation and second moment -/

section Autocorrelation

/-- Sum of an additive character `e(s * w)` over `s ∈ K^×`. -/
lemma sum_erase_zero_addChar_mul {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) (w : K) :
    ∑ s ∈ Finset.univ.erase (0 : K), e (s * w) =
      (if w = 0 then (Fintype.card K : ℂ) else 0) - 1 := by
  have hprim : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  have hfull : ∑ s : K, e (s * w) = if w = 0 then (Fintype.card K : ℂ) else 0 := by
    split_ifs with hw
    · simp [hw]
    · simpa [AddChar.mulShift_apply, mul_comm w] using
        AddChar.sum_eq_zero_of_ne_one (hprim hw)
  have hsplit := Finset.add_sum_erase Finset.univ (fun s : K ↦ e (s * w)) (Finset.mem_univ (0 : K))
  rw [zero_mul, e.map_zero_eq_one, hfull] at hsplit
  exact eq_sub_of_add_eq' hsplit

/-- Sum of `e(w * r)` over `r ∈ Kˣ`. -/
lemma sum_units_addChar_mul {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) (w : K) :
    ∑ r : Kˣ, e (w * (r : K)) = if w = 0 then (Fintype.card K : ℂ) - 1 else -1 := by
  have hsum_univ : ∑ r : Kˣ, e (w * (r : K)) = ∑ r ∈ Finset.univ.erase (0 : K), e (r * w) := by
    refine Finset.sum_bij (s := Finset.univ) (t := Finset.univ.erase (0 : K))
      (fun r _ ↦ (r : K))
      (fun r _ ↦ Finset.mem_erase.mpr ⟨r.ne_zero, Finset.mem_univ _⟩)
      (fun r₁ _ r₂ _ h ↦ Units.ext h)
      (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
      (fun r _ ↦ by rw [mul_comm])
  rw [hsum_univ, sum_erase_zero_addChar_mul he w]
  split_ifs <;> ring

/-- Autocorrelation of complex Kloosterman sums over `K^×`. -/
theorem sum_erase_zero_kloosterman_mul_eq_complex {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {t u : K} (ht : t ≠ 0) (hu : u ≠ 0) :
    ∑ s ∈ Finset.univ.erase (0 : K),
        AddChar.kloostermanSum e 1 (s * t) * AddChar.kloostermanSum e 1 (s * u) =
      if t = u then (Fintype.card K : ℂ) ^ 2 - (Fintype.card K : ℂ) - 1
      else -(Fintype.card K : ℂ) - 1 := by
  simp_rw [AddChar.kloostermanSum_def, one_mul]
  have hexpand :
      ∑ s ∈ Finset.univ.erase (0 : K),
          (∑ r₁ : Kˣ, e ((r₁ : K) + (s * t) * ↑r₁⁻¹)) *
            (∑ r₂ : Kˣ, e ((r₂ : K) + (s * u) * ↑r₂⁻¹)) =
        ∑ r₁ : Kˣ, ∑ r₂ : Kˣ, e ((r₁ : K) + (r₂ : K)) *
          ∑ s ∈ Finset.univ.erase (0 : K), e (s * (t * ↑r₁⁻¹ + u * ↑r₂⁻¹)) := by
    have hterm (s : K) :
        (∑ r₁ : Kˣ, e ((r₁ : K) + (s * t) * ↑r₁⁻¹)) *
            (∑ r₂ : Kˣ, e ((r₂ : K) + (s * u) * ↑r₂⁻¹)) =
          ∑ r₁ : Kˣ, ∑ r₂ : Kˣ,
            e ((r₁ : K) + (r₂ : K)) * e (s * (t * ↑r₁⁻¹ + u * ↑r₂⁻¹)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [← e.map_add_eq_mul, ← e.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexpand]
  simp_rw [sum_erase_zero_addChar_mul he, mul_sub, mul_one, Finset.sum_sub_distrib]
  have hconst : ∑ r₁ : Kˣ, ∑ r₂ : Kˣ, e ((r₁ : K) + (r₂ : K)) = 1 := by
    have h1 : ∑ r : Kˣ, e (r : K) = -1 := by
      simpa using sum_units_addChar_mul he (1 : K)
    calc ∑ r₁ : Kˣ, ∑ r₂ : Kˣ, e ((r₁ : K) + (r₂ : K))
        = ∑ r₁ : Kˣ, ∑ r₂ : Kˣ, e (r₁ : K) * e (r₂ : K) := by
          refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
          exact e.map_add_eq_mul _ _
      _ = (∑ r₁ : Kˣ, e (r₁ : K)) * (∑ r₂ : Kˣ, e (r₂ : K)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (-1) * (-1) := by rw [h1]
      _ = 1 := by ring
  rw [hconst]
  let qU : Kˣ := -(Units.mk0 u hu * (Units.mk0 t ht)⁻¹)
  have hiff (r₁ r₂ : Kˣ) : t * ↑r₁⁻¹ + u * ↑r₂⁻¹ = 0 ↔ r₂ = qU * r₁ := by
    constructor
    · intro h
      apply Units.ext
      have hr1 : (r₁ : K) ≠ 0 := r₁.ne_zero
      have hr2 : (r₂ : K) ≠ 0 := r₂.ne_zero
      have h' : t * (r₁ : K)⁻¹ + u * (r₂ : K)⁻¹ = 0 := by simpa [Units.val_inv_eq_inv_val] using h
      have hmul : (r₂ : K) = -(u * t⁻¹) * (r₁ : K) := by
        have h0 : t * (r₂ : K) + (r₁ : K) * u = 0 := by
          field_simp [hr1, hr2] at h'
          simpa using h'
        have hmul0 : (r₂ : K) * t = -u * (r₁ : K) := by linear_combination h0
        have hdiv := congrArg (· * t⁻¹) hmul0
        simp only [mul_assoc, mul_inv_cancel₀ ht, mul_one] at hdiv
        rw [hdiv]
        ring
      simpa [qU, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val] using hmul
    · intro h
      subst h
      simp only [qU, neg_mul, Units.val_neg, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
      field_simp [ht, hu, r₁.ne_zero]
      ring
  have hmain :
      ∑ r₁ : Kˣ, ∑ r₂ : Kˣ, e ((r₁ : K) + (r₂ : K)) *
          (if t * ↑r₁⁻¹ + u * ↑r₂⁻¹ = 0 then (Fintype.card K : ℂ) else 0) =
        (Fintype.card K : ℂ) * ∑ r₁ : Kˣ, e ((1 - u * t⁻¹) * (r₁ : K)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    have hinner :
        ∑ r₂ : Kˣ, e ((r₁ : K) + (r₂ : K)) *
            (if t * ↑r₁⁻¹ + u * ↑r₂⁻¹ = 0 then (Fintype.card K : ℂ) else 0) =
          e ((r₁ : K) + ((qU * r₁ : Kˣ) : K)) * (Fintype.card K : ℂ) := by
      rw [Fintype.sum_eq_single (qU * r₁)]
      · have hzero : t * ↑r₁⁻¹ + u * ↑(qU * r₁)⁻¹ = 0 := (hiff r₁ (qU * r₁)).mpr rfl
        split_ifs
        rfl
      · intro r₂ hr₂
        have hne : t * ↑r₁⁻¹ + u * ↑r₂⁻¹ ≠ 0 := fun h ↦ hr₂ ((hiff r₁ r₂).mp h)
        split_ifs with hc
        · exact absurd hc hne
        · rw [mul_zero]
    rw [hinner, mul_comm _ (Fintype.card K : ℂ)]
    congr 2
    simp only [qU, Units.val_neg, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
    ring
  rw [hmain, sum_units_addChar_mul he (1 - u * t⁻¹)]
  have h1ut : 1 - u * t⁻¹ = 0 ↔ t = u := by
    rw [sub_eq_zero]
    constructor
    · intro h
      have h' : (1 : K) * t = u * t⁻¹ * t := congrArg (· * t) h
      field_simp [ht] at h'
      exact h'
    · intro h; subst h; simp [ht]
  split_ifs with hzero htu htu'
  · ring
  · exact absurd (h1ut.mp hzero) htu
  · exact absurd (h1ut.mpr htu') hzero
  · ring

/-- Autocorrelation of real Kloosterman values over `K^×`. -/
theorem sum_erase_zero_kloosterman_mul_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {t u : K} (ht : t ≠ 0) (hu : u ≠ 0) :
    ∑ s ∈ Finset.univ.erase (0 : K),
        (AddChar.kloostermanSum e 1 (s * t)).re * (AddChar.kloostermanSum e 1 (s * u)).re =
      if t = u then (Fintype.card K : ℝ) ^ 2 - (Fintype.card K : ℝ) - 1
      else -(Fintype.card K : ℝ) - 1 := by
  have hC := congrArg Complex.re (sum_erase_zero_kloosterman_mul_eq_complex he ht hu)
  have hre :
      (∑ s ∈ Finset.univ.erase (0 : K),
          AddChar.kloostermanSum e 1 (s * t) * AddChar.kloostermanSum e 1 (s * u)).re =
        ∑ s ∈ Finset.univ.erase (0 : K),
          (AddChar.kloostermanSum e 1 (s * t)).re * (AddChar.kloostermanSum e 1 (s * u)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Complex.mul_re, AddChar.im_kloostermanSum_eq_zero]
  have hq2_re : ((Fintype.card K : ℂ) ^ 2).re = (Fintype.card K : ℝ) ^ 2 := by norm_cast
  rw [hre] at hC
  split_ifs with htu
  · simp only [htu, ↓reduceIte] at hC
    simpa [htu, Complex.sub_re, hq2_re] using hC
  · simp only [htu, ↓reduceIte] at hC
    simpa [Complex.sub_re] using hC

/-- Second-moment identity for `R_λ(s) = ∑_{t ∈ T} λ_t K(s t)` over `s ∈ K^×`. -/
theorem sum_erase_zero_kloosterman_sq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {T : Finset K} (h0 : (0 : K) ∉ T) {lam : K → ℝ}
    (hlam : IsProbOn T lam) :
    ∑ s ∈ Finset.univ.erase (0 : K),
        (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 =
      (Fintype.card K : ℝ) ^ 2 * ∑ t ∈ T, lam t ^ 2 - (Fintype.card K : ℝ) - 1 := by
  have hexpand :
      ∑ s ∈ Finset.univ.erase (0 : K),
          (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 =
        ∑ t ∈ T, ∑ u ∈ T, lam t * lam u *
          ∑ s ∈ Finset.univ.erase (0 : K),
            (AddChar.kloostermanSum e 1 (s * t)).re * (AddChar.kloostermanSum e 1 (s * u)).re := by
    have hsq (s : K) :
        (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 =
          ∑ t ∈ T, ∑ u ∈ T, lam t * lam u *
            ((AddChar.kloostermanSum e 1 (s * t)).re *
              (AddChar.kloostermanSum e 1 (s * u)).re) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexpand]
  have hsub :
      ∑ t ∈ T, ∑ u ∈ T, lam t * lam u *
          ∑ s ∈ Finset.univ.erase (0 : K),
            (AddChar.kloostermanSum e 1 (s * t)).re * (AddChar.kloostermanSum e 1 (s * u)).re =
        ∑ t ∈ T, ∑ u ∈ T, lam t * lam u *
          (if t = u then (Fintype.card K : ℝ) ^ 2 - (Fintype.card K : ℝ) - 1
           else -(Fintype.card K : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    have ht0 : t ≠ 0 := fun h ↦ h0 (h ▸ ht)
    have hu0 : u ≠ 0 := fun h ↦ h0 (h ▸ hu)
    rw [sum_erase_zero_kloosterman_mul_eq he ht0 hu0]
  rw [hsub]
  have hsplit :
      ∑ t ∈ T, ∑ u ∈ T, lam t * lam u *
          (if t = u then (Fintype.card K : ℝ) ^ 2 - (Fintype.card K : ℝ) - 1
           else -(Fintype.card K : ℝ) - 1) =
        ∑ t ∈ T, ((Fintype.card K : ℝ) ^ 2 * lam t ^ 2 +
          (-(Fintype.card K : ℝ) - 1) * ∑ u ∈ T, lam t * lam u) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hif (u : K) :
        lam t * lam u *
            (if t = u then (Fintype.card K : ℝ) ^ 2 - (Fintype.card K : ℝ) - 1
             else -(Fintype.card K : ℝ) - 1) =
          (if t = u then (Fintype.card K : ℝ) ^ 2 * lam t ^ 2 else 0) +
            (-(Fintype.card K : ℝ) - 1) * (lam t * lam u) := by
      split_ifs with htu
      · subst htu; ring
      · ring
    simp_rw [hif, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    simp [Finset.sum_ite_eq, ht]
  rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_lam : ∑ t ∈ T, ∑ u ∈ T, lam t * lam u = 1 := by
    calc ∑ t ∈ T, ∑ u ∈ T, lam t * lam u
        = ∑ t ∈ T, lam t * ∑ u ∈ T, lam u :=
          Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum T _ _).symm
      _ = ∑ t ∈ T, lam t * 1 := by simp [hlam.2.2]
      _ = 1 := by simp [hlam.2.2]
  rw [hsum_lam]
  ring

end Autocorrelation

/-! ### Supporting regimes: concentrated measures and coset unions -/

section SupportingExamples

private lemma abs_sum_kloosterman_le_two_sqrt {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {T : Finset K} {lam : K → ℝ}
    (hlam : IsProbOn T lam) (s : K) :
    |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re| ≤
      2 * Real.sqrt (Fintype.card K) := by
  have hterm : ∀ t ∈ T, lam t * |(AddChar.kloostermanSum e 1 (s * t)).re| ≤
      lam t * (2 * Real.sqrt (Fintype.card K)) := by
    intro t _
    have hweil := AddChar.norm_kloostermanSum_le_two_mul_sqrt_card he (a := (1 : K)) (b := s * t)
      (Or.inl one_ne_zero)
    have hre_le : |(AddChar.kloostermanSum e 1 (s * t)).re| ≤ 2 * Real.sqrt (Fintype.card K) := by
      have him := AddChar.im_kloostermanSum_eq_zero e 1 (s * t)
      have hnorm : ‖AddChar.kloostermanSum e 1 (s * t)‖ =
          |(AddChar.kloostermanSum e 1 (s * t)).re| := by
        rw [← Complex.re_add_im (AddChar.kloostermanSum e 1 (s * t)), him,
          Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Complex.ofReal_re,
          Real.norm_eq_abs]
      exact hnorm ▸ hweil
    exact mul_le_mul_of_nonneg_left hre_le (hlam.1 t)
  calc |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re|
      ≤ ∑ t ∈ T, |lam t * (AddChar.kloostermanSum e 1 (s * t)).re| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ T, lam t * |(AddChar.kloostermanSum e 1 (s * t)).re| := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hlam.1 t)]
    _ ≤ ∑ t ∈ T, lam t * (2 * Real.sqrt (Fintype.card K)) := Finset.sum_le_sum hterm
    _ = (∑ t ∈ T, lam t) * (2 * Real.sqrt (Fintype.card K)) := (Finset.sum_mul _ _ _).symm
    _ = 2 * Real.sqrt (Fintype.card K) := by rw [hlam.2.2, one_mul]

/-- Concentrated-measure lower bound: for any fixed `A ≥ 1`, probability measures `λ ∈ P(T)`
supported on at most `A q^{1/2}` points satisfy `Φ_T(λ) ≥ 1 / (4 A)` for all finite fields `K`
with cardinality `|K| ≥ Q₀` depending only on `A`. -/
theorem prop_concentrated_measures {A : ℝ} (hA : 1 ≤ A) :
    ∃ Q₀ : ℕ, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Q₀ ≤ Fintype.card K → ∀ (e : AddChar K ℂ), e ≠ 1 →
      ∀ (T : Finset K), T.Nonempty → (0 : K) ∉ T →
      ∀ lam : K → ℝ, IsProbOn T lam →
      (((Finset.univ.filter (fun t ↦ lam t ≠ 0)).card : ℝ) ≤ A * Real.sqrt (Fintype.card K)) →
      1 / (4 * A) ≤ kloostermanL1Avg e T lam := by
  let Q₀ : ℕ := max 4 (Nat.ceil ((3 * A) ^ 2) + 1)
  refine ⟨Q₀, fun K _ _ _ hq e he T hT h0 lam hlam hsupp ↦ ?_⟩
  let q : ℝ := (Fintype.card K : ℝ)
  let N : ℝ := q - 1
  have hA_pos : 0 < A := by linarith
  have hQ₀_4 : 4 ≤ Fintype.card K := le_trans (le_max_left _ _) hq
  have hq4 : (4 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hQ₀_4
  have hq_pos : 0 < q := by linarith
  have hN_pos : 0 < N := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have h9A2 : (3 * A) ^ 2 ≤ q := by
    have hceil : (3 * A) ^ 2 ≤ (Nat.ceil ((3 * A) ^ 2) + 1 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hq_ge : Nat.ceil ((3 * A) ^ 2) + 1 ≤ Fintype.card K := le_trans (le_max_right _ _) hq
    have hq_ge_r : (Nat.ceil ((3 * A) ^ 2) + 1 : ℝ) ≤ q := by
      dsimp only [q]; exact_mod_cast hq_ge
    exact hceil.trans hq_ge_r
  have h3A_le : 3 * A ≤ Real.sqrt q := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * A)]
    exact Real.sqrt_le_sqrt h9A2
  let supp : Finset K := Finset.univ.filter (fun t ↦ lam t ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hzero : ∀ t ∈ T, lam t = 0 := fun t _ ↦ by
      by_contra hne
      have : t ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩
      rw [hem] at this
      exact Finset.notMem_empty _ this
    have hsum0 : ∑ t ∈ T, lam t = 0 := Finset.sum_eq_zero hzero
    linarith [hlam.2.2]
  have hsupp_pos : (0 : ℝ) < (supp.card : ℝ) := Nat.cast_pos.mpr hsupp_ne.card_pos
  have hsum_supp : ∑ t ∈ supp, lam t = 1 := by
    rw [← hlam.2.2]
    have hinter : ∑ t ∈ T ∩ supp, lam t = ∑ t ∈ T, lam t := by
      refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left (fun t ht ↦ ?_)
        (fun _ _ ↦ rfl)
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, not_and, not_not, supp] at ht
      exact ht.2 ht.1
    rw [← hinter]
    refine (Finset.sum_subset Finset.inter_subset_right fun t ht hni ↦ ?_).symm
    by_contra hne
    have htT : t ∈ T := by
      by_contra htT
      exact hne (hlam.2.1 t htT)
    exact hni (Finset.mem_inter.mpr ⟨htT, ht⟩)
  have hcs : (supp.card : ℝ)⁻¹ ≤ ∑ t ∈ T, lam t ^ 2 := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq supp (fun _ ↦ (1 : ℝ)) lam
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_supp, one_pow]
      at hcs0
    have hinv : (supp.card : ℝ)⁻¹ ≤ ∑ t ∈ supp, lam t ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hsupp_pos, mul_comm]
      exact hcs0
    have hsub_le : ∑ t ∈ supp, lam t ^ 2 ≤ ∑ t ∈ T, lam t ^ 2 := by
      have hsupp_sub : supp ⊆ T := fun t ht ↦ by
        by_contra htT
        exact (Finset.mem_filter.mp ht).2 (hlam.2.1 t htT)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub fun _ _ _ ↦ sq_nonneg _
    exact hinv.trans hsub_le
  have hlam2_ge : (A * Real.sqrt q)⁻¹ ≤ ∑ t ∈ T, lam t ^ 2 :=
    (inv_anti₀ hsupp_pos hsupp).trans hcs
  have h2nd : q ^ 2 * (A * Real.sqrt q)⁻¹ - q - 1 ≤
      ∑ s ∈ Finset.univ.erase (0 : K),
        (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 := by
    rw [sum_erase_zero_kloosterman_sq he h0 hlam]
    have hmul := mul_le_mul_of_nonneg_left hlam2_ge (sq_nonneg q)
    linarith only [hmul]
  have hmain_term : (1 / (2 * A)) * (q * Real.sqrt q) ≤ q ^ 2 * (A * Real.sqrt q)⁻¹ - q - 1 := by
    have hq_eq : q ^ 2 * (A * Real.sqrt q)⁻¹ = A⁻¹ * (q * Real.sqrt q) := by
      have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
      field_simp [hA_pos.ne', hsq_pos.ne']
      rw [hsq]
    have hq1_le : q + 1 ≤ (1 / (2 * A)) * (q * Real.sqrt q) := by
      have h54 : q + 1 ≤ (5 / 4 : ℝ) * q := by linarith only [hq4]
      have h25 : (5 / 4 : ℝ) ≤ (1 / (2 * A)) * Real.sqrt q := by
        rw [one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        linarith only [h3A_le, hA_pos]
      have hmul := mul_le_mul_of_nonneg_right h25 hq_pos.le
      have hrew : (1 / (2 * A)) * Real.sqrt q * q = (1 / (2 * A)) * (q * Real.sqrt q) := by ring
      linarith only [h54, hmul, hrew]
    rw [hq_eq]
    have hhalf : A⁻¹ * (q * Real.sqrt q) - (1 / (2 * A)) * (q * Real.sqrt q) =
        (1 / (2 * A)) * (q * Real.sqrt q) := by ring
    linarith only [hq1_le, hhalf]
  have h2nd_ge : (1 / (2 * A)) * (q * Real.sqrt q) ≤
      ∑ s ∈ Finset.univ.erase (0 : K),
        (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 :=
    hmain_term.trans h2nd
  have hsum_abs_ge : (1 / (2 * A)) * (q * Real.sqrt q) / (2 * Real.sqrt q) ≤
      ∑ s ∈ Finset.univ.erase (0 : K),
        |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re| := by
    have hpt : ∀ s ∈ Finset.univ.erase (0 : K),
        (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 ≤
          (2 * Real.sqrt q) * |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re| := by
      intro s _
      have hwb := abs_sum_kloosterman_le_two_sqrt he hlam s
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hwb (abs_nonneg _)
    have hsum_le := (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
    exact (div_le_iff₀' (by positivity)).mpr (h2nd_ge.trans hsum_le)
  rw [kloostermanL1Avg_eq_abs_re]
  change (1 / (4 * A)) ≤ N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
    |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re|
  have h1 : (1 / (4 * A)) * q ≤
      ∑ s ∈ Finset.univ.erase (0 : K),
        |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re| := by
    have heq : (1 / (2 * A)) * (q * Real.sqrt q) / (2 * Real.sqrt q) = (1 / (4 * A)) * q := by
      field_simp [hA_pos.ne', hsq_pos.ne']
      ring
    exact heq ▸ hsum_abs_ge
  have hdiv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN_pos.le)
  have hNq : 1 ≤ N⁻¹ * q := by
    rw [← div_eq_inv_mul, one_le_div hN_pos]
    dsimp only [N]
    linarith
  have h4A : (1 / (4 * A)) ≤ N⁻¹ * ((1 / (4 * A)) * q) := by
    calc (1 / (4 * A)) = (1 / (4 * A)) * 1 := (mul_one _).symm
      _ ≤ (1 / (4 * A)) * (N⁻¹ * q) := mul_le_mul_of_nonneg_left hNq (by positivity)
      _ = N⁻¹ * ((1 / (4 * A)) * q) := by ring
  exact h4A.trans hdiv

/-- Union of a finset `S` of cosets of a subgroup `H ≤ Kˣ`, embedded into `K`. -/
def cosetUnion (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (H : Subgroup Kˣ) [DecidablePred (· ∈ H)] (S : Finset (Kˣ ⧸ H)) : Finset K :=
  ((Finset.univ : Finset Kˣ).filter (fun x ↦ (QuotientGroup.mk x : Kˣ ⧸ H) ∈ S)).image Units.val

theorem mem_cosetUnion_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {H : Subgroup Kˣ} [DecidablePred (· ∈ H)] {S : Finset (Kˣ ⧸ H)} {t : K} :
    t ∈ cosetUnion K H S ↔ ∃ x : Kˣ, (x : K) = t ∧ (QuotientGroup.mk x : Kˣ ⧸ H) ∈ S := by
  simp only [cosetUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, hx, hxt⟩ ↦ ⟨x, hxt, hx⟩, fun ⟨x, hxt, hx⟩ ↦ ⟨x, hx, hxt⟩⟩

/-- Zero never belongs to `cosetUnion K H S`. -/
theorem zero_notMem_cosetUnion {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (H : Subgroup Kˣ) [DecidablePred (· ∈ H)] (S : Finset (Kˣ ⧸ H)) :
    (0 : K) ∉ cosetUnion K H S := by
  intro h
  obtain ⟨x, hx0, _⟩ := mem_cosetUnion_iff.mp h
  exact x.ne_zero hx0

/-- A union of a nonempty set of cosets of `H ≤ Kˣ` is nonempty. -/
theorem cosetUnion_nonempty {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {H : Subgroup Kˣ} [DecidablePred (· ∈ H)] {S : Finset (Kˣ ⧸ H)} (hS : S.Nonempty) :
    (cosetUnion K H S).Nonempty := by
  obtain ⟨q, hq⟩ := hS
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨(x : K), mem_cosetUnion_iff.mpr ⟨x, rfl, hq⟩⟩

/-- The cardinality of a union of `S.card` cosets of `H ≤ Kˣ` equals `S.card * Fintype.card H`. -/
theorem card_cosetUnion {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (H : Subgroup Kˣ) [DecidablePred (· ∈ H)] (S : Finset (Kˣ ⧸ H)) :
    (cosetUnion K H S).card = S.card * Fintype.card H := by
  classical
  have himg : (cosetUnion K H S).card =
      ((Finset.univ : Finset Kˣ).filter (fun x ↦ (QuotientGroup.mk x : Kˣ ⧸ H) ∈ S)).card :=
    Finset.card_image_of_injective _ Units.val_injective
  rw [himg]
  have hunion :
      ((Finset.univ : Finset Kˣ).filter (fun x ↦ (QuotientGroup.mk x : Kˣ ⧸ H) ∈ S)) =
        S.biUnion (fun q ↦ (Finset.univ : Finset Kˣ).filter
          (fun x ↦ (QuotientGroup.mk x : Kˣ ⧸ H) = q)) := by
    ext x; simp
  have hfib :
      ((Finset.univ : Finset Kˣ).filter (fun x ↦ (QuotientGroup.mk x : Kˣ ⧸ H) ∈ S)).card =
        ∑ q ∈ S, ((Finset.univ : Finset Kˣ).filter
          (fun x ↦ (QuotientGroup.mk x : Kˣ ⧸ H) = q)).card := by
    rw [hunion]
    refine Finset.card_biUnion fun q₁ _ q₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hcoset (q : Kˣ ⧸ H) :
      ((Finset.univ : Finset Kˣ).filter (fun x ↦ (QuotientGroup.mk x : Kˣ ⧸ H) = q)).card =
        Fintype.card H := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine Finset.card_bij (fun x hx ↦ ⟨g⁻¹ * x, by
        have hmem := (Finset.mem_filter.mp hx).2
        rw [QuotientGroup.eq] at hmem
        exact Subgroup.inv_mem _ hmem |> fun hm ↦ by simpa using hm⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ h ↦ by
        have h1 : g⁻¹ * x₁ = g⁻¹ * x₂ := Subtype.ext_iff.mp h
        exact mul_left_cancel h1)
      (fun h _ ↦ ⟨g * h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [QuotientGroup.eq]
          simp [Subgroup.inv_mem H h.2]⟩, Subtype.ext (by simp)⟩)
  rw [hfib]
  simp [hcoset]

private lemma sum_units_quotient_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (H : Subgroup Kˣ) [DecidablePred (· ∈ H)] (f : (Kˣ ⧸ H) → ℝ)
    [Fintype (Kˣ ⧸ H)] :
    ∑ s : Kˣ, f (QuotientGroup.mk s) = (Fintype.card H : ℝ) * ∑ j : Kˣ ⧸ H, f j := by
  have hfib :
      ∑ s : Kˣ, f (QuotientGroup.mk s) =
        ∑ j : Kˣ ⧸ H, ∑ _ ∈ Finset.univ.filter (fun s : Kˣ ↦ QuotientGroup.mk s = j), f j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Kˣ ↦ (QuotientGroup.mk s : Kˣ ⧸ H))
      (t := (Finset.univ : Finset (Kˣ ⧸ H))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2]
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective j
  have hcard_j :
      (Finset.univ.filter
          (fun s : Kˣ ↦ (QuotientGroup.mk s : Kˣ ⧸ H) = QuotientGroup.mk g)).card =
        Fintype.card H := by
    refine Finset.card_bij (fun s hs ↦ ⟨g⁻¹ * s, by
        have hmem := (Finset.mem_filter.mp hs).2
        rw [QuotientGroup.eq] at hmem
        simpa using Subgroup.inv_mem _ hmem⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun s₁ _ s₂ _ h ↦ mul_left_cancel (Subtype.ext_iff.mp h))
      (fun h _ ↦ ⟨g * h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [QuotientGroup.eq]
        simp [Subgroup.inv_mem H h.2]⟩, Subtype.ext (by simp)⟩)
  rw [Finset.sum_const, hcard_j, nsmul_eq_mul]

private lemma cosetUnion_sum_invariant {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : AddChar K ℂ) (H : Subgroup Kˣ) [DecidablePred (· ∈ H)]
    (S : Finset (Kˣ ⧸ H)) (s : Kˣ) (h : H) :
    ∑ t ∈ cosetUnion K H S, uniformWeight (cosetUnion K H S) t *
        (AddChar.kloostermanSum e 1 (((s * h.1 : Kˣ) : K) * t)).re =
      ∑ t ∈ cosetUnion K H S, uniformWeight (cosetUnion K H S) t *
        (AddChar.kloostermanSum e 1 ((s : K) * t)).re := by
  let U := cosetUnion K H S
  have hbij :
      ∑ t ∈ U, uniformWeight U t * (AddChar.kloostermanSum e 1 (((s * h.1 : Kˣ) : K) * t)).re =
        ∑ t ∈ U, uniformWeight U t *
          (AddChar.kloostermanSum e 1 ((s : K) * ((h.1 : K) * t))).re := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [Units.val_mul, mul_assoc]
  rw [hbij]
  refine Finset.sum_bij (fun t _ ↦ (h.1 : K) * t)
    (fun t ht ↦ by
      obtain ⟨x, rfl, hx⟩ := mem_cosetUnion_iff.mp ht
      refine mem_cosetUnion_iff.mpr ⟨h.1 * x, Units.val_mul _ _, ?_⟩
      have hmk : (QuotientGroup.mk (h.1 * x) : Kˣ ⧸ H) = QuotientGroup.mk x := by
        rw [QuotientGroup.eq]; simp [Subgroup.inv_mem H h.2]
      rwa [hmk])
    (fun t₁ _ t₂ _ heq ↦ mul_left_cancel₀ h.1.ne_zero heq)
    (fun u hu ↦ by
      obtain ⟨x, rfl, hx⟩ := mem_cosetUnion_iff.mp hu
      refine ⟨((h.1⁻¹ * x : Kˣ) : K), mem_cosetUnion_iff.mpr ⟨h.1⁻¹ * x, rfl, ?_⟩, ?_⟩
      · have hmk : (QuotientGroup.mk (h.1⁻¹ * x) : Kˣ ⧸ H) = QuotientGroup.mk x := by
          rw [QuotientGroup.eq]; simp [h.2]
        rwa [hmk]
      · simp [Units.val_mul])
    (fun t ht ↦ by
      have hmem : (h.1 : K) * t ∈ U := by
        obtain ⟨x, rfl, hx⟩ := mem_cosetUnion_iff.mp ht
        refine mem_cosetUnion_iff.mpr ⟨h.1 * x, Units.val_mul _ _, ?_⟩
        have hmk : (QuotientGroup.mk (h.1 * x) : Kˣ ⧸ H) = QuotientGroup.mk x := by
          rw [QuotientGroup.eq]; simp [Subgroup.inv_mem H h.2]
        rwa [hmk]
      simp [U, uniformWeight_apply, ht, hmem])

private lemma cosetUnion_second_moment {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) (H : Subgroup Kˣ) [DecidablePred (· ∈ H)]
    {S : Finset (Kˣ ⧸ H)} (hS_ne : S.Nonempty) (hd_pos : 0 < H.index) :
    ((Fintype.card K : ℝ) - 1)⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
        (∑ t ∈ cosetUnion K H S, uniformWeight (cosetUnion K H S) t *
          (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 =
      ((Fintype.card K : ℝ) - 1)⁻¹ ^ 2 *
        (((H.index : ℝ) / (S.card : ℝ) - 1) * (Fintype.card K : ℝ) ^ 2 + 1) := by
  let U := cosetUnion K H S
  let lam := uniformWeight U
  let q : ℝ := (Fintype.card K : ℝ)
  let N : ℝ := q - 1
  have hU_ne : U.Nonempty := cosetUnion_nonempty hS_ne
  have hU0 : (0 : K) ∉ U := zero_notMem_cosetUnion H S
  have hlam : IsProbOn U lam := isProbOn_uniformWeight hU_ne
  have hq2 : 2 ≤ Fintype.card K := by have := Fintype.one_lt_card (α := K); omega
  have hN_pos : 0 < N := by
    have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
    linarith
  have hN_nat : Fintype.card Kˣ = Fintype.card K - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  have hidx_mul : H.index * Fintype.card H = Fintype.card K - 1 := by
    simpa [Nat.card_eq_fintype_card, hN_nat] using H.index_mul_card
  have hN_eq : N = (H.index : ℝ) * (Fintype.card H : ℝ) := by
    have hcast : ((H.index * Fintype.card H : ℕ) : ℝ) = ((Fintype.card K - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast hidx_mul
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one] at hcast
    exact hcast.symm
  have hU_card : (U.card : ℝ) = (S.card : ℝ) * (Fintype.card H : ℝ) := by
    exact_mod_cast card_cosetUnion H S
  rw [sum_erase_zero_kloosterman_sq he hU0 hlam]
  have hlam_sq : ∑ t ∈ U, lam t ^ 2 = (U.card : ℝ)⁻¹ := by
    have hcard_ne : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU_ne.card_pos.ne'
    have hcongr : ∑ t ∈ U, lam t ^ 2 = ∑ _ ∈ U, ((U.card : ℝ)⁻¹) ^ 2 :=
      Finset.sum_congr rfl fun t ht ↦ by simp [lam, ht]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, sq]
    field_simp [hcard_ne]
  rw [hlam_sq, hU_card]
  have hU_eq : (S.card : ℝ) * (Fintype.card H : ℝ) = (S.card : ℝ) * N / (H.index : ℝ) := by
    rw [hN_eq]; field_simp [(Nat.cast_pos.mpr hd_pos).ne']
  rw [hU_eq]
  have hd_ne : (H.index : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
  have hr_ne : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS_ne.card_pos).ne'
  have hq_eq : q = N + 1 := by dsimp only [N]; ring
  change N⁻¹ * (q ^ 2 * ((S.card : ℝ) * N / (H.index : ℝ))⁻¹ - q - 1) =
    N⁻¹ ^ 2 * (((H.index : ℝ) / (S.card : ℝ) - 1) * q ^ 2 + 1)
  field_simp [hN_pos.ne', hd_ne, hr_ne]
  rw [hq_eq]
  ring

/-- Coset-union lower bound: if `H ≤ K^×` has index `d` and `U ⊆ K^×` is a union of `r`
cosets of `H` with `1 ≤ r < d`, then the uniform measure `λ = |U|⁻¹ 1_U` satisfies
`Φ_U(λ) ≥ √((d - r) / (r d))`. -/
theorem prop_coset_unions {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) (H : Subgroup Kˣ) [DecidablePred (· ∈ H)]
    {S : Finset (Kˣ ⧸ H)} (hr1 : 1 ≤ S.card) (hrd : S.card < H.index) :
    Real.sqrt (((H.index : ℝ) - S.card) / ((S.card : ℝ) * H.index)) ≤
      kloostermanL1Avg e (cosetUnion K H S) (uniformWeight (cosetUnion K H S)) := by
  classical
  let U := cosetUnion K H S
  let lam := uniformWeight U
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hU_ne : U.Nonempty := cosetUnion_nonempty hS_ne
  let q : ℝ := (Fintype.card K : ℝ)
  let N : ℝ := q - 1
  have hN_nat : Fintype.card Kˣ = Fintype.card K - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  have hidx_mul : H.index * Fintype.card H = Fintype.card K - 1 := by
    simpa [Nat.card_eq_fintype_card, hN_nat] using H.index_mul_card
  have hq2 : 2 ≤ Fintype.card K := by have := Fintype.one_lt_card (α := K); omega
  have hN_pos : 0 < N := by
    have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
    linarith
  have hd_pos : 0 < H.index := by omega
  have hH_pos : 0 < Fintype.card H := Fintype.card_pos
  have hN_eq : N = (H.index : ℝ) * (Fintype.card H : ℝ) := by
    have hcast : ((H.index * Fintype.card H : ℕ) : ℝ) = ((Fintype.card K - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast hidx_mul
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one] at hcast
    exact hcast.symm
  let R : Kˣ → ℝ := fun s ↦ ∑ t ∈ U, lam t * (AddChar.kloostermanSum e 1 ((s : K) * t)).re
  let c : (Kˣ ⧸ H) → ℝ := Quotient.lift (s := QuotientGroup.leftRel H) R fun s₁ s₂ hs ↦ by
    have hsH : s₁⁻¹ * s₂ ∈ H := (QuotientGroup.leftRel_apply).mp hs
    have heq : s₂ = s₁ * (⟨s₁⁻¹ * s₂, hsH⟩ : H).1 := by simp
    rw [heq]
    exact (cosetUnion_sum_invariant e H S s₁ ⟨s₁⁻¹ * s₂, hsH⟩).symm
  have hsum_coset_bij (g : ℝ → ℝ) :
      ∑ s ∈ Finset.univ.erase (0 : K),
          g (∑ t ∈ U, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) =
        ∑ s : Kˣ, g (c (QuotientGroup.mk s)) :=
    Finset.sum_bij (s := Finset.univ.erase (0 : K)) (t := (Finset.univ : Finset Kˣ))
      (fun s hs ↦ Units.mk0 s (Finset.mem_erase.mp hs).1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa using congrArg Units.val h)
      (fun s _ ↦ ⟨(s : K), Finset.mem_erase.mpr ⟨s.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩)
      (fun _ _ ↦ rfl)
  have hH_ne : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH_pos.ne'
  have hPhi_eq : kloostermanL1Avg e U lam = (H.index : ℝ)⁻¹ * ∑ j : Kˣ ⧸ H, |c j| := by
    rw [kloostermanL1Avg_eq_abs_re]
    change N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
      |∑ t ∈ U, lam t * (AddChar.kloostermanSum e 1 (s * t)).re| = _
    rw [hsum_coset_bij abs, sum_units_quotient_eq H (fun j ↦ |c j|), hN_eq, mul_inv]
    field_simp [hH_ne]
  have hsq_eq :
      N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
          (∑ t ∈ U, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 =
        (H.index : ℝ)⁻¹ * ∑ j : Kˣ ⧸ H, c j ^ 2 := by
    rw [hsum_coset_bij (fun x ↦ x ^ 2), sum_units_quotient_eq H (fun j ↦ c j ^ 2), hN_eq, mul_inv]
    field_simp [hH_ne]
  have hl1_ge_l2 :
      (H.index : ℝ)⁻¹ * (N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
          (∑ t ∈ U, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2) ≤
        kloostermanL1Avg e U lam ^ 2 := by
    rw [hsq_eq, hPhi_eq, mul_pow]
    have hnorm : ∑ j : Kˣ ⧸ H, c j ^ 2 ≤ (∑ j : Kˣ ⧸ H, |c j|) ^ 2 := by
      have hsq_sum : ∑ j : Kˣ ⧸ H, c j ^ 2 = ∑ j : Kˣ ⧸ H, |c j| ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ (sq_abs (c j)).symm
      rw [hsq_sum]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
    calc (H.index : ℝ)⁻¹ * ((H.index : ℝ)⁻¹ * ∑ j : Kˣ ⧸ H, c j ^ 2)
        = ((H.index : ℝ)⁻¹) ^ 2 * ∑ j : Kˣ ⧸ H, c j ^ 2 := by ring
      _ ≤ ((H.index : ℝ)⁻¹) ^ 2 * (∑ j : Kˣ ⧸ H, |c j|) ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
  have h2nd_val := cosetUnion_second_moment he H hS_ne hd_pos
  have hlower_sq :
      ((H.index : ℝ) - S.card) / ((S.card : ℝ) * H.index) ≤ kloostermanL1Avg e U lam ^ 2 := by
    have hd_pos_r : (0 : ℝ) < (H.index : ℝ) := Nat.cast_pos.mpr hd_pos
    have hr_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio_gt : 0 < (H.index : ℝ) / (S.card : ℝ) - 1 := by
      rw [sub_pos, lt_div_iff₀ hr_pos_r, one_mul]; exact_mod_cast hrd
    have hNq : N ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hN_pos.le (by dsimp only [N]; linarith) 2
    have hmain :
        ((H.index : ℝ) - S.card) / ((S.card : ℝ) * H.index) ≤
          (H.index : ℝ)⁻¹ * (N⁻¹ ^ 2 * (((H.index : ℝ) / (S.card : ℝ) - 1) * q ^ 2 + 1)) := by
      have hid : ((H.index : ℝ) - S.card) / ((S.card : ℝ) * H.index) =
          (H.index : ℝ)⁻¹ * (N⁻¹ ^ 2 * (((H.index : ℝ) / (S.card : ℝ) - 1) * N ^ 2)) := by
        field_simp [hd_pos_r.ne', hr_pos_r.ne', hN_pos.ne']
      rw [hid]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        (inv_nonneg.mpr hd_pos_r.le)
      nlinarith [hratio_gt, hNq]
    exact hmain.trans (h2nd_val ▸ hl1_ge_l2)
  exact Real.sqrt_le_iff.mpr ⟨kloostermanL1Avg_nonneg e U lam, hlower_sq⟩

/-- Quantitative density bound for coset unions: when `1 ≤ r < d`, `r / d ≤ α`, and `r ≤ R`,
`|U| ≤ α(q - 1)` and `Φ_U(λ) ≥ √((1 - α) / R)`. -/
theorem prop_coset_unions_of_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) (H : Subgroup Kˣ) [DecidablePred (· ∈ H)]
    {S : Finset (Kˣ ⧸ H)} (hr1 : 1 ≤ S.card) (hrd : S.card < H.index)
    {α R : ℝ} (hα : (S.card : ℝ) / H.index ≤ α) (hR : (S.card : ℝ) ≤ R) :
    ((cosetUnion K H S).card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1) ∧
      Real.sqrt ((1 - α) / R) ≤
        kloostermanL1Avg e (cosetUnion K H S) (uniformWeight (cosetUnion K H S)) := by
  have hd_pos : (0 : ℝ) < (H.index : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos hR
  have hq_ge : 2 ≤ Fintype.card K := by
    have := Fintype.one_lt_card (α := K)
    omega
  have hN_nat : Fintype.card Kˣ = Fintype.card K - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  have hidx_mul : H.index * Fintype.card H = Fintype.card K - 1 := by
    simpa [Nat.card_eq_fintype_card, hN_nat] using H.index_mul_card
  have hN_eq : (Fintype.card K : ℝ) - 1 = (H.index : ℝ) * (Fintype.card H : ℝ) := by
    have hcast : ((H.index * Fintype.card H : ℕ) : ℝ) = ((Fintype.card K - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast hidx_mul
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one] at hcast
    exact hcast.symm
  refine ⟨?_, ?_⟩
  · rw [card_cosetUnion, Nat.cast_mul, hN_eq]
    have hmul : (S.card : ℝ) ≤ α * (H.index : ℝ) := (div_le_iff₀ hd_pos).mp hα
    calc (S.card : ℝ) * (Fintype.card H : ℝ)
        ≤ (α * (H.index : ℝ)) * (Fintype.card H : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
      _ = α * ((H.index : ℝ) * (Fintype.card H : ℝ)) := by ring
  · have hbound : (1 - α) / R ≤ ((H.index : ℝ) - S.card) / ((S.card : ℝ) * H.index) := by
      have hid : ((H.index : ℝ) - S.card) / ((S.card : ℝ) * H.index) =
          (1 - (S.card : ℝ) / H.index) / (S.card : ℝ) := by
        field_simp [hr_pos.ne', hd_pos.ne']
      rw [hid]
      by_cases hα1 : α ≤ 1
      · have h1 : 1 - α ≤ 1 - (S.card : ℝ) / H.index := by linarith
        exact div_le_div₀ (by linarith) h1 hr_pos hR
      · have hneg : (1 - α) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR_pos.le
        have hpos : 0 ≤ (1 - (S.card : ℝ) / H.index) / (S.card : ℝ) := by
          have : (S.card : ℝ) / H.index ≤ 1 :=
            (div_le_one hd_pos).mpr (by exact_mod_cast hrd.le)
          exact div_nonneg (by linarith) hr_pos.le
        exact hneg.trans hpos
    exact (Real.sqrt_le_sqrt hbound).trans (prop_coset_unions he H hr1 hrd)

end SupportingExamples

/-! ### Endpoint and near full support obstructions -/

section Obstructions

/-- Pointwise average over `K^×`: for the uniform measure `λ` on `K^×` and any `s ∈ K^×`,
`R_λ(s) = ∑_{t ∈ K^×} λ_t K(s t) = (q - 1)⁻¹`. -/
theorem prop_full_support_eval {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {s : K} (hs : s ≠ 0) :
    ∑ t ∈ Finset.univ.erase (0 : K),
        uniformWeight (Finset.univ.erase (0 : K)) t *
          (AddChar.kloostermanSum e 1 (s * t)).re =
      ((Fintype.card K : ℝ) - 1)⁻¹ := by
  have hcard : ((Finset.univ.erase (0 : K)).card : ℝ) = (Fintype.card K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos (α := K)), Nat.cast_one]
  have hcongr :
      ∑ t ∈ Finset.univ.erase (0 : K),
          uniformWeight (Finset.univ.erase (0 : K)) t *
            (AddChar.kloostermanSum e 1 (s * t)).re =
        ((Fintype.card K : ℝ) - 1)⁻¹ *
          ∑ t ∈ Finset.univ.erase (0 : K), (AddChar.kloostermanSum e 1 (s * t)).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [uniformWeight_apply]
    split_ifs
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
      Finset.card_univ, Nat.cast_sub (Fintype.card_pos (α := K)), Nat.cast_one]
  have hsum1 : ∑ t ∈ Finset.univ.erase (0 : K), AddChar.kloostermanSum e 1 (s * t) = 1 := by
    have hbi :
        ∑ t ∈ Finset.univ.erase (0 : K), AddChar.kloostermanSum e 1 (s * t) =
          ∑ x : Kˣ, AddChar.kloostermanSum e 1 (x : K) := by
      refine Finset.sum_bij
        (fun t ht ↦ Units.mk0 (s * t) (mul_ne_zero hs (Finset.mem_erase.mp ht).1))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun t₁ _ t₂ _ h ↦ mul_left_cancel₀ hs (Units.ext_iff.mp h))
        (fun x _ ↦ ⟨s⁻¹ * (x : K), Finset.mem_erase.mpr
          ⟨mul_ne_zero (inv_ne_zero hs) x.ne_zero, Finset.mem_univ _⟩,
          by ext; simp [← mul_assoc, mul_inv_cancel₀ hs]⟩)
        (fun _ _ ↦ rfl)
    rw [hbi, AddChar.sum_unit_kloostermanSum_right he one_ne_zero]
  have hre : ∑ t ∈ Finset.univ.erase (0 : K), (AddChar.kloostermanSum e 1 (s * t)).re = 1 := by
    simpa [Complex.re_sum] using congrArg Complex.re hsum1
  rw [hcongr, hre, mul_one]

/-- Full-support evaluation: the uniform measure on `K^×` has Kloosterman `L¹` average
`Φ_{K^×}(λ) = (q - 1)⁻¹`. -/
theorem prop_full_support {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) :
    kloostermanL1Avg e (Finset.univ.erase (0 : K)) (uniformWeight (Finset.univ.erase (0 : K))) =
      ((Fintype.card K : ℝ) - 1)⁻¹ := by
  rw [kloostermanL1Avg_eq_abs_re]
  have hq2 : 2 ≤ Fintype.card K := by
    have := Fintype.one_lt_card (α := K); omega
  have hN_pos : (0 : ℝ) < (Fintype.card K : ℝ) - 1 := by
    have hq_ge : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq2
    linarith
  have hcard : ((Finset.univ.erase (0 : K)).card : ℝ) = (Fintype.card K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos (α := K)), Nat.cast_one]
  have hcongr :
      ∑ s ∈ Finset.univ.erase (0 : K),
          |∑ t ∈ Finset.univ.erase (0 : K),
            uniformWeight (Finset.univ.erase (0 : K)) t *
              (AddChar.kloostermanSum e 1 (s * t)).re| =
        ∑ _ ∈ Finset.univ.erase (0 : K), ((Fintype.card K : ℝ) - 1)⁻¹ := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [prop_full_support_eval he (Finset.mem_erase.mp hs).1,
      abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc,
    inv_mul_cancel₀ hN_pos.ne', one_mul]

/-- Negation of `KloostermanL1Conjecture 1`: no positive `q`-independent lower bound can hold
when `|T| = q - 1` is allowed. -/
theorem not_kloostermanL1Conjecture_one : ¬ KloostermanL1Conjecture 1 := by
  rintro ⟨c, hc_pos, hc⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 3 (Nat.ceil (c⁻¹) + 2))
  have : Fact p.Prime := ⟨hp_prime⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    have : 3 ≤ p := le_trans (le_max_left _ _) hp_ge
    omega
  let e : AddChar (ZMod p) ℂ := AddChar.FiniteField.stdAddChar (ZMod p)
  have he : e ≠ 1 := AddChar.FiniteField.stdAddChar_ne_one (ZMod p)
  let T : Finset (ZMod p) := Finset.univ.erase (0 : ZMod p)
  have hT_ne : T.Nonempty := by
    refine ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩⟩
  have hT_card : (T.card : ℝ) ≤ 1 * ((Fintype.card (ZMod p) : ℝ) - 1) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos (α := ZMod p)), Nat.cast_one, one_mul]
  have hlow := hc (ZMod p) hchar e he T hT_ne (Finset.notMem_erase 0 _) hT_card
    (uniformWeight T) (isProbOn_uniformWeight hT_ne)
  rw [prop_full_support he, ZMod.card] at hlow
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hp_ge
  have hp_gt : c⁻¹ < (p : ℝ) - 1 := by
    have h1 : c⁻¹ + 2 ≤ (Nat.ceil (c⁻¹) + 2 : ℝ) := by
      have := Nat.le_ceil (c⁻¹)
      linarith
    have h2 : Nat.ceil (c⁻¹) + 2 ≤ p := le_trans (le_max_right _ _) hp_ge
    have h3 : (Nat.ceil (c⁻¹) + 2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2
    linarith
  have hlt : ((p : ℝ) - 1)⁻¹ < c := inv_lt_of_inv_lt₀ hc_pos hp_gt
  linarith only [hlow, hlt]

/-- Near-full-support finite upper bound: for any nonempty `T ⊆ K^×` of size `N - r`
(`N = q - 1`), the uniform measure `λ = |T|⁻¹ 1_T` satisfies
`Φ_T(λ) ≤ √(q² / (N (N - r)) - (q² - 1) / N²)`. -/
theorem prop_near_full_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {r : ℕ} {T : Finset K} (hT : T.Nonempty)
    (h0 : (0 : K) ∉ T) (hTcard : T.card = (Fintype.card K - 1) - r) :
    kloostermanL1Avg e T (uniformWeight T) ≤
      Real.sqrt ((Fintype.card K : ℝ) ^ 2 /
          (((Fintype.card K : ℝ) - 1) * (((Fintype.card K : ℝ) - 1) - (r : ℝ))) -
        ((Fintype.card K : ℝ) ^ 2 - 1) / ((Fintype.card K : ℝ) - 1) ^ 2) := by
  let q : ℝ := (Fintype.card K : ℝ)
  let N : ℝ := q - 1
  have hq2 : 2 ≤ Fintype.card K := by
    have := Fintype.one_lt_card (α := K); omega
  have hN_pos : 0 < N := by
    have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
    linarith
  have hcard_pos : 0 < T.card := hT.card_pos
  have hr_lt : r < Fintype.card K - 1 := by omega
  have hNr_pos : 0 < N - (r : ℝ) := by
    have : (r : ℝ) < N := by
      have h1 : (r : ℝ) < ((Fintype.card K - 1 : ℕ) : ℝ) := by exact_mod_cast hr_lt
      rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one] at h1
    linarith
  have hT_cast : (T.card : ℝ) = N - (r : ℝ) := by
    rw [hTcard, Nat.cast_sub hr_lt.le, Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one]
  let lam := uniformWeight T
  have hlam : IsProbOn T lam := isProbOn_uniformWeight hT
  have hlam_sq : ∑ t ∈ T, lam t ^ 2 = (N - (r : ℝ))⁻¹ := by
    have hcongr : ∑ t ∈ T, lam t ^ 2 = ∑ _ ∈ T, ((T.card : ℝ)⁻¹) ^ 2 :=
      Finset.sum_congr rfl fun t ht ↦ by simp [lam, ht]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hT_cast, sq]
    field_simp [hNr_pos.ne']
  have hcs :
      kloostermanL1Avg e T lam ^ 2 ≤
        N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
          (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 := by
    rw [kloostermanL1Avg_eq_abs_re]
    have hcard_erase : ((Finset.univ.erase (0 : K)).card : ℝ) = N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ,
        Nat.cast_sub (Fintype.card_pos (α := K)), Nat.cast_one]
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (0 : K))
      (fun _ ↦ (1 : ℝ))
      (fun s ↦ |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs,
      hcard_erase] at hcs0
    calc (N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
            |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re|) ^ 2
        = N⁻¹ ^ 2 * (∑ s ∈ Finset.univ.erase (0 : K),
            |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re|) ^ 2 := by ring
      _ ≤ N⁻¹ ^ 2 * (N * ∑ s ∈ Finset.univ.erase (0 : K),
            (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs0 (sq_nonneg _)
      _ = N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
            (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 := by
          field_simp [hN_pos.ne']
  have hrhs :
      N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
          (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 =
        q ^ 2 / (N * (N - (r : ℝ))) - (q ^ 2 - 1) / N ^ 2 := by
    rw [sum_erase_zero_kloosterman_sq he h0 hlam, hlam_sq]
    have hq_eq : q = N + 1 := by dsimp only [N]; ring
    field_simp [hN_pos.ne', hNr_pos.ne']
    rw [hq_eq]
    ring
  rw [← Real.sqrt_sq (kloostermanL1Avg_nonneg e T lam)]
  exact Real.sqrt_le_sqrt (hcs.trans_eq hrhs)

/-- Near-full-support asymptotic vanishing: along finite fields `K n` with `q n = |K n| → ∞`,
`0 ≤ r n ≤ (q n - 1) / 2`, and `r n / (q n - 1) → 0`, any sequence `T n ⊆ (K n)^×` of size
`(q n - 1) - r n` satisfies `|T n| / (q n - 1) → 1` and `Φ_{T n}(λ_n) → 0` for the uniform
probability measures `λ_n = |T n|⁻¹ 1_{T n}`. -/
theorem prop_near_full_tendsto
    (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    (hq : Tendsto (fun n ↦ Fintype.card (K n)) atTop atTop)
    (e : ∀ n, AddChar (K n) ℂ) (he : ∀ n, e n ≠ 1)
    (r : ℕ → ℕ) (hr_half : ∀ n, r n ≤ (Fintype.card (K n) - 1) / 2)
    (hr_tendsto : Tendsto (fun n ↦ (r n : ℝ) / ((Fintype.card (K n) : ℝ) - 1)) atTop (nhds 0))
    (T : ∀ n, Finset (K n)) (hT0 : ∀ n, (0 : K n) ∉ T n)
    (hTcard : ∀ n, (T n).card = (Fintype.card (K n) - 1) - r n) :
    Tendsto (fun n ↦ ((T n).card : ℝ) / ((Fintype.card (K n) : ℝ) - 1)) atTop (nhds 1) ∧
      Tendsto (fun n ↦ kloostermanL1Avg (e n) (T n) (uniformWeight (T n))) atTop (nhds 0) := by
  have hq_real : Tendsto (fun n ↦ (Fintype.card (K n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hq
  have hN_tendsto : Tendsto (fun n ↦ (Fintype.card (K n) : ℝ) - 1) atTop atTop :=
    hq_real.atTop_add tendsto_const_nhds
  have hN_inv : Tendsto (fun n ↦ ((Fintype.card (K n) : ℝ) - 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hN_tendsto
  have hdens : Tendsto (fun n ↦ ((T n).card : ℝ) / ((Fintype.card (K n) : ℝ) - 1))
      atTop (nhds 1) := by
    have hcongr : ∀ᶠ n in atTop,
        ((T n).card : ℝ) / ((Fintype.card (K n) : ℝ) - 1) =
          1 - (r n : ℝ) / ((Fintype.card (K n) : ℝ) - 1) := by
      filter_upwards [hq.eventually_ge_atTop 3] with n hqn
      have hN_ne : (Fintype.card (K n) : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hqn
        linarith
      have hr_le : r n ≤ Fintype.card (K n) - 1 := le_trans (hr_half n) (Nat.div_le_self _ 2)
      rw [hTcard n, Nat.cast_sub hr_le, Nat.cast_sub (by omega : 1 ≤ Fintype.card (K n)),
        Nat.cast_one]
      field_simp [hN_ne]
    refine Tendsto.congr' (EventuallyEq.symm hcongr) ?_
    simpa using tendsto_const_nhds.sub hr_tendsto
  refine ⟨hdens, ?_⟩
  let B : ℕ → ℝ := fun n ↦
    Real.sqrt ((Fintype.card (K n) : ℝ) ^ 2 /
        (((Fintype.card (K n) : ℝ) - 1) * (((Fintype.card (K n) : ℝ) - 1) - (r n : ℝ))) -
      ((Fintype.card (K n) : ℝ) ^ 2 - 1) / ((Fintype.card (K n) : ℝ) - 1) ^ 2)
  have hB_tendsto : Tendsto B atTop (nhds 0) := by
    let g : ℕ → ℝ := fun n ↦
      let N : ℝ := (Fintype.card (K n) : ℝ) - 1
      let ρ : ℝ := (r n : ℝ) / N
      (1 + N⁻¹) ^ 2 / (1 - ρ) - (1 + 2 * N⁻¹)
    have hg_tendsto : Tendsto g atTop (nhds 0) := by
      have h1 : Tendsto (fun n ↦ (1 + ((Fintype.card (K n) : ℝ) - 1)⁻¹) ^ 2) atTop (nhds 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hN_inv).pow 2
      have h2 : Tendsto (fun n ↦ 1 - (r n : ℝ) / ((Fintype.card (K n) : ℝ) - 1))
          atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_tendsto
      have h3 : Tendsto (fun n ↦ 1 + 2 * ((Fintype.card (K n) : ℝ) - 1)⁻¹) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.mul hN_inv)
      simpa [g] using (h1.div h2 one_ne_zero).sub h3
    have hcongr : ∀ᶠ n in atTop, Real.sqrt (g n) = B n := by
      filter_upwards [hq.eventually_ge_atTop 4] with n hqn
      congr 1
      let N : ℝ := (Fintype.card (K n) : ℝ) - 1
      have hN_pos : 0 < N := by
        have : (4 : ℝ) ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hqn
        dsimp only [N]; linarith
      have hr_le : (r n : ℝ) ≤ N / 2 := by
        have h1 : (r n : ℝ) ≤ ((Fintype.card (K n) - 1) / 2 : ℕ) := by exact_mod_cast hr_half n
        have h2 : (((Fintype.card (K n) - 1) / 2 : ℕ) : ℝ) ≤
            ((Fintype.card (K n) - 1 : ℕ) : ℝ) / 2 := Nat.cast_div_le
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card (K n)), Nat.cast_one] at h2
        exact h1.trans h2
      have hNr_ne : N - (r n : ℝ) ≠ 0 := by linarith
      have hq_eq : (Fintype.card (K n) : ℝ) = N + 1 := by dsimp only [N]; ring
      dsimp only [g]
      rw [hq_eq]
      field_simp [hN_pos.ne', hNr_ne]
      ring
    have hsqrt_g : Tendsto (fun n ↦ Real.sqrt (g n)) atTop (nhds 0) := by
      simpa using hg_tendsto.sqrt
    exact hsqrt_g.congr' hcongr
  have hle_ev : ∀ᶠ n in atTop, kloostermanL1Avg (e n) (T n) (uniformWeight (T n)) ≤ B n := by
    filter_upwards [hq.eventually_ge_atTop 4] with n hqn
    have hr_lt : r n < Fintype.card (K n) - 1 := by
      have := hr_half n
      omega
    have hTne : (T n).Nonempty := Finset.card_pos.mp (by rw [hTcard n]; omega)
    exact prop_near_full_bound (he n) hTne (hT0 n) (hTcard n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tendsto
    (Eventually.of_forall fun n ↦ kloostermanL1Avg_nonneg (e n) (T n) (uniformWeight (T n))) hle_ev

end Obstructions

/-! ### Unconditional `q^{-1/2}` lower bound -/

section ThetaHalf

/-- Unconditional second-moment lower bound: for `0 < α < 1`, any finite field `K`, `e ≠ 1`,
nonempty `T ⊆ K^×` with `|T| ≤ α(q - 1)`, and `λ ∈ P(T)`,
`Φ_T(λ) ≥ ((1 - α) / (2 α)) q^{-1/2}`. -/
theorem prop_theta_half {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {T : Finset K} (hT : T.Nonempty) (h0 : (0 : K) ∉ T)
    (hTcard : (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1))
    {lam : K → ℝ} (hlam : IsProbOn T lam) :
    (1 - α) / (2 * α) * (Fintype.card K : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      kloostermanL1Avg e T lam := by
  let q : ℝ := (Fintype.card K : ℝ)
  let N : ℝ := q - 1
  have hq2 : 2 ≤ Fintype.card K := by
    have := Fintype.one_lt_card (α := K); omega
  have hq_pos : 0 < q := by
    have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
    linarith
  have hN_pos : 0 < N := by
    have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
    linarith
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hcs : (T.card : ℝ)⁻¹ ≤ ∑ t ∈ T, lam t ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) lam
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hlam.2.2, one_pow] at h1
    rw [inv_le_iff_one_le_mul₀ hT_pos, mul_comm]
    exact h1
  have hlam2_ge : (α * N)⁻¹ ≤ ∑ t ∈ T, lam t ^ 2 :=
    (inv_anti₀ hT_pos hTcard).trans hcs
  have h2nd_ge : (1 - α) / α * q ≤
      ∑ s ∈ Finset.univ.erase (0 : K),
        (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 := by
    rw [sum_erase_zero_kloosterman_sq he h0 hlam]
    have hmul := mul_le_mul_of_nonneg_left hlam2_ge (sq_nonneg q)
    have hid : q ^ 2 * (α * N)⁻¹ - q - 1 = ((1 - α) * q ^ 2 + α) / (α * N) := by
      have hq_eq : q = N + 1 := by dsimp only [N]; ring
      field_simp [hα0.ne', hN_pos.ne']
      rw [hq_eq]
      ring
    have hid2 : (1 - α) / α * q ≤ ((1 - α) * q ^ 2 + α) / (α * N) := by
      have hnum : (1 - α) * q * N ≤ (1 - α) * q ^ 2 + α := by
        have hqN : q * N ≤ q ^ 2 := by
          have : N ≤ q := by dsimp only [N]; linarith
          nlinarith [hq_pos]
        nlinarith [sub_pos.mpr hα1, hα0]
      rw [le_div_iff₀ (mul_pos hα0 hN_pos)]
      calc (1 - α) / α * q * (α * N) = (1 - α) * q * N := by field_simp [hα0.ne']
        _ ≤ (1 - α) * q ^ 2 + α := hnum
    linarith only [hmul, hid, hid2]
  have hsum_abs_ge : (1 - α) / (2 * α) * (q / Real.sqrt q) ≤
      ∑ s ∈ Finset.univ.erase (0 : K),
        |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re| := by
    have hpt : ∀ s ∈ Finset.univ.erase (0 : K),
        (∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re) ^ 2 ≤
          (2 * Real.sqrt q) * |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re| := by
      intro s _
      have hwb := abs_sum_kloosterman_le_two_sqrt he hlam s
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hwb (abs_nonneg _)
    have hsum_le := (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
    have hdiv := (div_le_iff₀' (by positivity : 0 < 2 * Real.sqrt q)).mpr (h2nd_ge.trans hsum_le)
    have heq : (1 - α) / α * q / (2 * Real.sqrt q) = (1 - α) / (2 * α) * (q / Real.sqrt q) := by
      ring
    exact heq ▸ hdiv
  rw [kloostermanL1Avg_eq_abs_re]
  change (1 - α) / (2 * α) * q ^ (-(1 / 2 : ℝ)) ≤
    N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
      |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re|
  have hpow : q ^ (-(1 / 2 : ℝ)) = (Real.sqrt q)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hq_pos.le]
  have hNq : 1 ≤ q / N := (one_le_div hN_pos).mpr (by dsimp only [N]; linarith)
  calc (1 - α) / (2 * α) * q ^ (-(1 / 2 : ℝ))
      = (1 - α) / (2 * α) * (Real.sqrt q)⁻¹ * 1 := by rw [hpow, mul_one]
    _ ≤ (1 - α) / (2 * α) * (Real.sqrt q)⁻¹ * (q / N) :=
        mul_le_mul_of_nonneg_left hNq (by positivity [sub_nonneg.mpr hα1.le])
    _ = N⁻¹ * ((1 - α) / (2 * α) * (q / Real.sqrt q)) := by ring
    _ ≤ N⁻¹ * ∑ s ∈ Finset.univ.erase (0 : K),
          |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re| :=
        mul_le_mul_of_nonneg_left hsum_abs_ge (inv_nonneg.mpr hN_pos.le)

end ThetaHalf

end Papers.arxiv_2607_05926
