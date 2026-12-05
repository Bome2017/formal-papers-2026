module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2610_17883.Defs

import PaperLib.Analysis.DiscreteMarcinkiewicz.CircularMetric
import PaperLib.Analysis.Fourier.CyclicPlancherel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Uniform Boundedness of the Singular Operators `T` and `T'`

This module formalizes Appendix A of `arXiv:2610.17883v1`,
establishing uniform `ℓ² → ℓ²` operator norm bounds for the periodic discrete Hilbert transform
`H_L` and the discrete singular operators `T` and `T'` uniformly in the chain length `L ≥ 2` and
total momentum `K ∈ ℤ`.

## Main declarations

- `Papers.arxiv_2610_17883.hilbertKernel`, `dft_hilbertKernel`, `norm_dft_hilbertKernel_le`:
  periodic discrete Hilbert kernel `c(u) = (π / L) cot(π u / L)` (`c(0) = 0`) and its exact
  discrete Fourier multiplier `m(k) = -i π (1 - 2k / L)` for `k ≠ 0` (`m(0) = 0`).
- `Papers.arxiv_2610_17883.periodicHilbertTransform`,
  `norm_periodicHilbertTransform_apply_le`, `norm_periodicHilbertTransform_le`:
  periodic discrete Hilbert transform `H_L` (`\eqref{eq:def_HL}`) and Lemma A.2: `‖H_L f‖ ≤ π
  ‖f‖` and `‖H_L‖ ≤ π`.
- `Papers.arxiv_2610_17883.targetIndexSet`, `singularOpT`, `singularOpTPrime`:
  target index set `\mathcal{J}_{K,L} \setminus \{L/2\}` and singular operators `T`, `T'`
  (`\eqref{eq:def_T_gen}`, `\eqref{eq:def_T_prime_gen}`).
- `Papers.arxiv_2610_17883.norm_singularOpT_le`, `norm_singularOpTPrime_le`,
  `uniform_boundedness_singularOp`, `sum_norm_singularOpT_sq_le`,
  `sum_norm_singularOpTPrime_sq_le`: Theorem A.1, proving
  `‖T‖ ≤ 2 √2 π` and `‖T'‖ ≤ 2 √2 π` for all `L ≥ 2` and `K ∈ ℤ`.

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`:
  Appendix A: Theorem A.1 (`\label{thm:uniformT}`,
  `\eqref{eq:def_T_gen}`–`\eqref{eq:def_T_prime_gen}`) and Lemma A.2 (`\label{lem:plancherel}`,
  `\eqref{eq:def_HL}`).

## Formalization Notes

None for Appendix A.
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators ZMod

/-! ### 1. Trigonometric Identities and Cotangent Bounds -/

section TrigHelpers

private lemma ofReal_cot (x : ℝ) : ((Real.cot x : ℝ) : ℂ) = Complex.cot (x : ℂ) := by
  rw [Real.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.ofReal_div, Complex.ofReal_cos,
    Complex.ofReal_sin]

private lemma real_cot_add_pi (x : ℝ) : Real.cot (x + Real.pi) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_pi, Real.sin_add_pi,
    neg_div_neg_eq]

private lemma real_cot_pi_sub (x : ℝ) : Real.cot (Real.pi - x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- Cotangent sum identity `\eqref{eq:trig_identity}`:
`cot A + cot B = sin (A + B) / (sin A * sin B)`. -/
theorem cot_add_cot_eq_sin_add_div {A B : ℝ} (hA : Real.sin A ≠ 0) (hB : Real.sin B ≠ 0) :
    Real.cot A + Real.cot B = Real.sin (A + B) / (Real.sin A * Real.sin B) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add]
  field_simp [hA, hB]
  ring

/-- Cotangent difference identity: `cot A - cot B = sin (B - A) / (sin A * sin B)`. -/
theorem cot_sub_cot_eq_sin_sub_div {A B : ℝ} (hA : Real.sin A ≠ 0) (hB : Real.sin B ≠ 0) :
    Real.cot A - Real.cot B = Real.sin (B - A) / (Real.sin A * Real.sin B) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
  field_simp [hA, hB]

private lemma sin_half_sub_mul_sin_half_add (θ₁ θ₂ : ℝ) :
    Real.sin ((θ₂ - θ₁) / 2) * Real.sin ((θ₂ + θ₁) / 2) =
      (Real.cos θ₁ - Real.cos θ₂) / 2 := by
  have h := Real.cos_sub_cos θ₁ θ₂
  have h1 : (θ₁ + θ₂) / 2 = (θ₂ + θ₁) / 2 := by ring
  have h2 : (θ₁ - θ₂) / 2 = -((θ₂ - θ₁) / 2) := by ring
  rw [h1, h2, Real.sin_neg] at h
  linarith

/-- Trigonometric decomposition `\eqref{eq:trig_tilde}` for `T'`. -/
theorem two_mul_sin_div_cos_sub_cos_eq_cot_add_cot {θ₁ θ₂ : ℝ}
    (hsub : Real.sin ((θ₂ - θ₁) / 2) ≠ 0) (hadd : Real.sin ((θ₂ + θ₁) / 2) ≠ 0) :
    2 * Real.sin θ₂ / (Real.cos θ₁ - Real.cos θ₂) =
      Real.cot ((θ₂ - θ₁) / 2) + Real.cot ((θ₂ + θ₁) / 2) := by
  rw [cot_add_cot_eq_sin_add_div hsub hadd, sin_half_sub_mul_sin_half_add]
  have hsum : (θ₂ - θ₁) / 2 + (θ₂ + θ₁) / 2 = θ₂ := by ring
  rw [hsum, div_div_eq_mul_div, mul_comm]

/-- Trigonometric decomposition `\eqref{eq:trig_T}` for `T`. -/
theorem two_mul_sin_div_cos_sub_cos_eq_cot_sub_cot {θ₁ θ₂ : ℝ}
    (hsub : Real.sin ((θ₂ - θ₁) / 2) ≠ 0) (hadd : Real.sin ((θ₂ + θ₁) / 2) ≠ 0) :
    2 * Real.sin θ₁ / (Real.cos θ₁ - Real.cos θ₂) =
      Real.cot ((θ₂ - θ₁) / 2) - Real.cot ((θ₂ + θ₁) / 2) := by
  rw [cot_sub_cot_eq_sin_sub_div hsub hadd, sin_half_sub_mul_sin_half_add]
  have hdiff : (θ₂ + θ₁) / 2 - (θ₂ - θ₁) / 2 = θ₁ := by ring
  rw [hdiff, div_div_eq_mul_div, mul_comm]

private lemma sin_half_sub_ne_zero_of_mem_Ioo {θ₁ θ₂ : ℝ}
    (h1 : 0 < θ₁) (h1' : θ₁ < Real.pi) (h2 : 0 < θ₂) (h2' : θ₂ < Real.pi) (hne : θ₁ ≠ θ₂) :
    Real.sin ((θ₂ - θ₁) / 2) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · have hpos : 0 < Real.sin ((θ₁ - θ₂) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [show (θ₂ - θ₁) / 2 = -((θ₁ - θ₂) / 2) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hpos.ne'

private lemma sin_half_add_ne_zero_of_mem_Ioo {θ₁ θ₂ : ℝ}
    (h1 : 0 < θ₁) (h1' : θ₁ < Real.pi) (h2 : 0 < θ₂) (h2' : θ₂ < Real.pi) :
    Real.sin ((θ₂ + θ₁) / 2) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

private lemma abs_cot_le_inv_of_le_of_le {x c : ℝ} (hc : 0 < c)
    (hx1 : c ≤ x) (hx2 : x ≤ Real.pi - c) :
    |Real.cot x| ≤ c⁻¹ := by
  have hhalf : ∀ y : ℝ, c ≤ y → y ≤ Real.pi / 2 → |Real.cot y| ≤ c⁻¹ := fun y hy1 hy2 ↦ by
    rcases eq_or_lt_of_le hy2 with rfl | hlt
    · rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, abs_zero]
      exact inv_nonneg.mpr hc.le
    · have hy_pos : 0 < y := hc.trans_le hy1
      have htan : y ≤ Real.tan y := Real.le_tan hy_pos.le hlt
      have htan_pos : 0 < Real.tan y := hy_pos.trans_le htan
      have hcot_eq : Real.cot y = (Real.tan y)⁻¹ := by
        rw [← Real.cot_inv_eq_tan, inv_inv]
      rw [hcot_eq, abs_of_pos (inv_pos.mpr htan_pos)]
      exact (inv_anti₀ hy_pos htan).trans (inv_anti₀ hc hy1)
  by_cases hle : x ≤ Real.pi / 2
  · exact hhalf x hx1 hle
  · have hpi : Real.pi - x ≤ Real.pi / 2 := by linarith
    have hge : c ≤ Real.pi - x := by linarith
    rw [show |Real.cot x| = |Real.cot (Real.pi - x)| by rw [real_cot_pi_sub, abs_neg]]
    exact hhalf (Real.pi - x) hge hpi

/-- Diagonal cotangent bound from Appendix A Step 3: for `1 ≤ j` and `2 * j + 2 ≤ L`,
`|(π / L) * cot(2π j / L)| ≤ 1 / 2`. -/
theorem abs_pi_div_mul_cot_two_pi_le_half {L j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j + 2 ≤ L) :
    |Real.pi / (L : ℝ) * Real.cot (2 * Real.pi * (j : ℝ) / (L : ℝ))| ≤ 1 / 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hc_pos : 0 < 2 * Real.pi / (L : ℝ) := by positivity
  have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hj2_r : 2 * (j : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hj2
  have hx1 : 2 * Real.pi / (L : ℝ) ≤ 2 * Real.pi * (j : ℝ) / (L : ℝ) := by
    rw [div_le_div_iff_of_pos_right hL_pos]
    nlinarith [Real.pi_pos]
  have hx2 : 2 * Real.pi * (j : ℝ) / (L : ℝ) ≤ Real.pi - 2 * Real.pi / (L : ℝ) := by
    have hrew : Real.pi - 2 * Real.pi / (L : ℝ) = Real.pi * ((L : ℝ) - 2) / (L : ℝ) := by
      field_simp [hL_pos.ne']
    rw [hrew, div_le_div_iff_of_pos_right hL_pos]
    nlinarith [Real.pi_pos]
  have hcot := abs_cot_le_inv_of_le_of_le hc_pos hx1 hx2
  rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hL_pos)]
  calc Real.pi / (L : ℝ) * |Real.cot (2 * Real.pi * (j : ℝ) / (L : ℝ))|
      ≤ Real.pi / (L : ℝ) * (2 * Real.pi / (L : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hcot (div_nonneg Real.pi_pos.le hL_pos.le)
    _ = 1 / 2 := by field_simp [Real.pi_ne_zero, hL_pos.ne']

end TrigHelpers

/-! ### 2. Periodic Discrete Hilbert Transform and Lemma A.2 -/

section PeriodicHilbertTransform

/-- Kernel of the periodic discrete Hilbert transform on `ZMod L`:
`c(u) = (π / L) * cot(π u / L)` for `u ≠ 0` and `c(0) = 0`. -/
noncomputable def hilbertKernel (L : ℕ) (u : ZMod L) : ℂ :=
  if u = 0 then 0 else ((Real.pi / (L : ℝ) : ℝ) : ℂ) * Complex.cot (Real.pi * (u.val : ℂ) / L)

theorem hilbertKernel_def (L : ℕ) :
    hilbertKernel L = fun u : ZMod L ↦
      if u = 0 then 0
      else ((Real.pi / (L : ℝ) : ℝ) : ℂ) * Complex.cot (Real.pi * (u.val : ℂ) / L) := by
  rfl

@[simp, grind =]
theorem hilbertKernel_apply (L : ℕ) (u : ZMod L) :
    hilbertKernel L u =
      if u = 0 then 0
      else ((Real.pi / (L : ℝ) : ℝ) : ℂ) * Complex.cot (Real.pi * (u.val : ℂ) / L) := by
  rfl

theorem hilbertKernel_zero (L : ℕ) : hilbertKernel L 0 = 0 := by
  simp

private lemma hilbertKernel_eq_mul_cot (L : ℕ) (u : ZMod L) :
    hilbertKernel L u =
      ((Real.pi / (L : ℝ) : ℝ) : ℂ) * Complex.cot (Real.pi * (u.val : ℂ) / L) := by
  by_cases hu : u = 0
  · subst hu
    simp [Complex.cot_zero]
  · simp [hu]

private lemma hilbertKernel_sub_eq_real_cot (L : ℕ) [NeZero L] {j p : ZMod L} (hjp : p ≠ j) :
    hilbertKernel L (j - p) =
      ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
        ((Real.cot (Real.pi * ((j.val : ℝ) - (p.val : ℝ)) / (L : ℝ)) : ℝ) : ℂ) := by
  have hne : j - p ≠ 0 := sub_ne_zero.mpr hjp.symm
  rw [hilbertKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ofReal_cot]
  congr 1
  have harg : (Real.pi : ℂ) * ((j - p).val : ℂ) / (L : ℂ) =
      ((Real.pi * ((j - p).val : ℝ) / (L : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [harg, ← ofReal_cot, ← ofReal_cot]
  congr 1
  have hj_lt : j.val < L := j.val_lt
  have hp_lt : p.val < L := p.val_lt
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  by_cases hle : p.val ≤ j.val
  · have hval : (j - p).val = j.val - p.val := by
      have hcast : ((j.val - p.val : ℕ) : ZMod L) = j - p := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hval, Nat.cast_sub hle]
  · have hval : (j - p).val = L + j.val - p.val := by
      have hcast : ((L + j.val - p.val : ℕ) : ZMod L) = j - p := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hval, Nat.cast_sub (by omega), Nat.cast_add]
    have hshift : Real.pi * ((L : ℝ) + (j.val : ℝ) - (p.val : ℝ)) / (L : ℝ) =
        Real.pi * ((j.val : ℝ) - (p.val : ℝ)) / (L : ℝ) + Real.pi := by
      field_simp [hL_ne]; ring
    rw [hshift, real_cot_add_pi]

/-- Exact discrete Fourier multiplier of `hilbertKernel L` (proof of Lemma A.2):
`𝓕 (hilbertKernel L) 0 = 0` and `𝓕 (hilbertKernel L) k = -i π (1 - 2 k / L)` for `k ≠ 0`. -/
theorem dft_hilbertKernel (L : ℕ) [NeZero L] (k : ZMod L) :
    𝓕 (hilbertKernel L) k =
      if k = 0 then 0 else -Complex.I * Real.pi * (1 - 2 * (k.val : ℂ) / (L : ℂ)) := by
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hdft : 𝓕 (hilbertKernel L) k =
      (L : ℂ)⁻¹ *
        ∑ u : ZMod L, (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((u.val : ℂ) / (L : ℂ))) *
          ZMod.stdAddChar ((-k) * u) := by
    rw [ZMod.dft_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hilbertKernel_eq_mul_cot, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      show -(u * k) = (-k) * u by ring, show (Real.pi : ℂ) * (u.val : ℂ) / (L : ℂ) =
        (Real.pi : ℂ) * ((u.val : ℂ) / (L : ℂ)) by ring]
    ring
  rw [hdft, TauCeti.sum_pi_mul_cot_pi_mul_val_div_mul_stdAddChar L (-k)]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    simp only [hk, hnk, ↓reduceIte]
    have hval : (-k).val = L - k.val := by
      rw [ZMod.neg_val]
      simp [hk]
    rw [hval, Nat.cast_sub k.val_lt.le]
    field_simp [hL_ne]
    ring

/-- Uniform Fourier multiplier bound `‖𝓕 (hilbertKernel L) k‖ ≤ π` for all `k : ZMod L`. -/
theorem norm_dft_hilbertKernel_le (L : ℕ) [NeZero L] (k : ZMod L) :
    ‖𝓕 (hilbertKernel L) k‖ ≤ Real.pi := by
  rw [dft_hilbertKernel]
  by_cases hk : k = 0
  · simp [hk, Real.pi_pos.le]
  · simp only [hk, ↓reduceIte]
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    have hreal : (1 - 2 * (k.val : ℂ) / (L : ℂ)) =
        (((1 - 2 * (k.val : ℝ) / (L : ℝ) : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hreal, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    have hk_pos : (0 : ℝ) < (k.val : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ hk ((ZMod.val_eq_zero k).mp h))
    have hk_lt : (k.val : ℝ) < (L : ℝ) := by exact_mod_cast k.val_lt
    have habs : |1 - 2 * (k.val : ℝ) / (L : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor
      · have : 2 * (k.val : ℝ) / (L : ℝ) < 2 := by
          rw [div_lt_iff₀ hL_pos]; linarith
        linarith
      · have : 0 < 2 * (k.val : ℝ) / (L : ℝ) := by positivity
        linarith
    calc Real.pi * |1 - 2 * (k.val : ℝ) / (L : ℝ)|
        ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left habs Real.pi_pos.le
      _ = Real.pi := mul_one _

/-- The periodic discrete Hilbert transform `H_L : ℓ²(ZMod L) →L[ℂ] ℓ²(ZMod L)`
(`\eqref{eq:def_HL}`). -/
noncomputable def periodicHilbertTransform (L : ℕ) [NeZero L] :
    EuclideanSpace ℂ (ZMod L) →L[ℂ] EuclideanSpace ℂ (ZMod L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ WithLp.toLp 2 fun j : ZMod L ↦
        ∑ p : ZMod L, hilbertKernel L (j - p) * f.ofLp p
      map_add' := fun f g ↦ by
        ext j
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext j
        simp [Finset.mul_sum, mul_left_comm] }

theorem periodicHilbertTransform_def (L : ℕ) [NeZero L] (f : EuclideanSpace ℂ (ZMod L)) :
    periodicHilbertTransform L f =
      WithLp.toLp 2 fun j : ZMod L ↦ ∑ p : ZMod L, hilbertKernel L (j - p) * f.ofLp p := by
  rfl

/-- Pointwise formula `\eqref{eq:def_HL}` for the periodic discrete Hilbert transform `H_L`. -/
theorem periodicHilbertTransform_apply (L : ℕ) [NeZero L]
    (f : EuclideanSpace ℂ (ZMod L)) (j : ZMod L) :
    (periodicHilbertTransform L f).ofLp j =
      ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
        ∑ p ∈ Finset.univ.erase j,
          f.ofLp p * ((Real.cot (Real.pi * ((j.val : ℝ) - (p.val : ℝ)) / (L : ℝ)) : ℝ) : ℂ) := by
  rw [periodicHilbertTransform_def, WithLp.ofLp_toLp,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, hilbertKernel_zero, zero_mul,
    zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hne : p ≠ j := (Finset.mem_erase.mp hp).1
  rw [hilbertKernel_sub_eq_real_cot L hne]
  ring

/-- Squared-sum Plancherel bound for `H_L` (Lemma A.2). -/
theorem sum_norm_periodicHilbertTransform_sq_le (L : ℕ) [NeZero L]
    (f : EuclideanSpace ℂ (ZMod L)) :
    ∑ j : ZMod L, ‖(periodicHilbertTransform L f).ofLp j‖ ^ 2 ≤
      Real.pi ^ 2 * ∑ j : ZMod L, ‖f.ofLp j‖ ^ 2 := by
  simpa [periodicHilbertTransform_def, ZMod.cyclicConvVec_apply] using
    ZMod.sum_norm_cyclicConvVec_sq_le (N := L) Real.pi_pos.le
      (norm_dft_hilbertKernel_le L) f.ofLp

/-- **Lemma A.2**, vector form:
`‖H_L f‖_{ℓ²(ZMod L)} ≤ π * ‖f‖_{ℓ²(ZMod L)}`. -/
theorem norm_periodicHilbertTransform_apply_le (L : ℕ) [NeZero L]
    (f : EuclideanSpace ℂ (ZMod L)) :
    ‖periodicHilbertTransform L f‖ ≤ Real.pi * ‖f‖ := by
  have hsq : ‖periodicHilbertTransform L f‖ ^ 2 ≤ (Real.pi * ‖f‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    exact sum_norm_periodicHilbertTransform_sq_le L f
  exact le_of_sq_le_sq hsq (mul_nonneg Real.pi_pos.le (norm_nonneg f))

/-- **Lemma A.2**, operator norm form: `‖H_L‖ ≤ π`. -/
theorem norm_periodicHilbertTransform_le (L : ℕ) [NeZero L] :
    ‖periodicHilbertTransform L‖ ≤ Real.pi :=
  ContinuousLinearMap.opNorm_le_bound _ Real.pi_pos.le
    (norm_periodicHilbertTransform_apply_le L)

end PeriodicHilbertTransform

/-! ### 3. Index Sets and Singular Operators `T`, `T'` -/

section SingularOperatorDefs

/-- Target index set `\mathcal{J}_{K,L} \setminus \{L/2\}` for the singular operators `T` and
`T'`, where `\mathcal{J}_{K,L} = \{1, \dots, |\mathcal{K}_K|\}` (Corollary `cor:lambdakj` and
`\eqref{appendix_J_def}`). -/
def targetIndexSet (L : ℕ) (K : ℤ) : Finset ℕ :=
  (Finset.Icc 1 (relMomentaSet L K).card).filter (fun j ↦ 2 * j ≠ L)

theorem targetIndexSet_def (L : ℕ) (K : ℤ) :
    targetIndexSet L K =
      (Finset.Icc 1 (relMomentaSet L K).card).filter (fun j ↦ 2 * j ≠ L) := by
  rfl

/-- Exact cardinality of `relMomentaSet L K` (`\eqref{appendix_J_def}`). -/
theorem card_relMomentaSet (L : ℕ) (K : ℤ) :
    (relMomentaSet L K).card =
      if Even L then
        if Even K then L / 2 else L / 2 - 1
      else (L - 1) / 2 := by
  have hinj_nat : Function.Injective (fun m : ℕ ↦ (m : ℚ)) := Nat.cast_injective
  have hinj_half : Function.Injective (fun m : ℕ ↦ (m : ℚ) + 1 / 2) := fun a b h ↦ by
    have : (a : ℚ) = (b : ℚ) := by linarith
    exact Nat.cast_injective this
  rw [relMomentaSet_def]
  split_ifs with hL hK hK'
  · rw [Finset.card_image_of_injective _ hinj_nat, Finset.card_range]
  · rw [Finset.card_image_of_injective _ hinj_half, Finset.card_range]
  · rw [Finset.card_image_of_injective _ hinj_nat, Finset.card_range]
  · rw [Finset.card_image_of_injective _ hinj_half, Finset.card_range]

/-- For every `L ≥ 2` and `K ∈ ℤ`, `j ∈ targetIndexSet L K ↔ 1 ≤ j ∧ 2 * j < L`. -/
theorem mem_targetIndexSet_iff {L : ℕ} (hL : 2 ≤ L) (K : ℤ) (j : ℕ) :
    j ∈ targetIndexSet L K ↔ 1 ≤ j ∧ 2 * j < L := by
  rw [targetIndexSet_def, Finset.mem_filter, Finset.mem_Icc, card_relMomentaSet]
  by_cases hLe : Even L
  · rcases hLe with ⟨q, rfl⟩
    by_cases hK : Even K
    · simp only [Even.add_self, ↓reduceIte, hK]
      omega
    · simp only [Even.add_self, ↓reduceIte, hK]
      omega
  · have hodd : ¬ Even L := hLe
    rw [Nat.not_even_iff_odd] at hLe
    rcases hLe with ⟨q, rfl⟩
    simp only [hodd, ↓reduceIte]
    omega

private lemma mem_relMomentaSet_erase_zero_iff_even {L : ℕ} (hL : 2 ≤ L) {K : ℤ} (hK : Even K)
    (k : ℚ) :
    k ∈ (relMomentaSet L K).erase 0 ↔ ∃ m : ℕ, 1 ≤ m ∧ 2 * m + 2 ≤ L ∧ k = (m : ℚ) := by
  rw [Finset.mem_erase, relMomentaSet_def]
  by_cases hLe : Even L
  · simp only [hLe, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range]
    rcases hLe with ⟨q, rfl⟩
    constructor
    · rintro ⟨hk0, m, hm, rfl⟩
      have hm0 : m ≠ 0 := fun h ↦ hk0 (by simp [h])
      exact ⟨m, by omega, by omega, rfl⟩
    · rintro ⟨m, hm1, hm2, rfl⟩
      exact ⟨by exact_mod_cast (by omega : m ≠ 0), m, by omega, rfl⟩
  · simp only [hLe, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range]
    rw [Nat.not_even_iff_odd] at hLe
    rcases hLe with ⟨q, rfl⟩
    constructor
    · rintro ⟨hk0, m, hm, rfl⟩
      have hm0 : m ≠ 0 := fun h ↦ hk0 (by simp [h])
      exact ⟨m, by omega, by omega, rfl⟩
    · rintro ⟨m, hm1, hm2, rfl⟩
      exact ⟨by exact_mod_cast (by omega : m ≠ 0), m, by omega, rfl⟩

private lemma mem_relMomentaSet_erase_zero_iff_odd {L : ℕ} (hL : 2 ≤ L) {K : ℤ} (hK : ¬ Even K)
    (k : ℚ) :
    k ∈ (relMomentaSet L K).erase 0 ↔ ∃ m : ℕ, Odd m ∧ m + 2 ≤ L ∧ k = (m : ℚ) / 2 := by
  rw [Finset.mem_erase, relMomentaSet_def]
  have hcast_odd : ∀ r : ℕ, (r : ℚ) + 1 / 2 = ((2 * r + 1 : ℕ) : ℚ) / 2 := fun r ↦ by
    push_cast; ring
  have hne_zero : ∀ r : ℕ, (r : ℚ) + 1 / 2 ≠ 0 := fun r ↦ by positivity
  by_cases hLe : Even L
  · simp only [hLe, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range]
    rcases hLe with ⟨q, rfl⟩
    constructor
    · rintro ⟨_, r, hr, rfl⟩
      exact ⟨2 * r + 1, ⟨r, rfl⟩, by omega, hcast_odd r⟩
    · rintro ⟨m, ⟨r, rfl⟩, hm2, rfl⟩
      exact ⟨by rw [← hcast_odd r]; exact hne_zero r, r, by omega, hcast_odd r⟩
  · simp only [hLe, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range]
    rw [Nat.not_even_iff_odd] at hLe
    rcases hLe with ⟨q, rfl⟩
    constructor
    · rintro ⟨_, r, hr, rfl⟩
      exact ⟨2 * r + 1, ⟨r, rfl⟩, by omega, hcast_odd r⟩
    · rintro ⟨m, ⟨r, rfl⟩, hm2, rfl⟩
      exact ⟨by rw [← hcast_odd r]; exact hne_zero r, r, by omega, hcast_odd r⟩

/-- Kernel entry of `T` (`\eqref{eq:def_T_gen}`). -/
noncomputable def singularKernelT (L : ℕ) (j : ℕ) (k : ℚ) : ℂ :=
  (((2 * Real.pi / (L : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) / (L : ℝ)) /
    (Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) -
      Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ)

/-- Kernel entry of `T'` (`\eqref{eq:def_T_prime_gen}`). -/
noncomputable def singularKernelTPrime (L : ℕ) (j : ℕ) (k : ℚ) : ℂ :=
  (((2 * Real.pi / (L : ℝ)) * Real.sin (2 * Real.pi * (j : ℝ) / (L : ℝ)) /
    (Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) -
      Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ)

theorem singularKernelT_def (L : ℕ) (j : ℕ) (k : ℚ) :
    singularKernelT L j k =
      (((2 * Real.pi / (L : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) / (L : ℝ)) /
        (Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) -
          Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ) := by
  rfl

theorem singularKernelTPrime_def (L : ℕ) (j : ℕ) (k : ℚ) :
    singularKernelTPrime L j k =
      (((2 * Real.pi / (L : ℝ)) * Real.sin (2 * Real.pi * (j : ℝ) / (L : ℝ)) /
        (Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) -
          Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ) := by
  rfl

/-- Singular operator `T : ℓ²(𝒦_K \ {0}) →L[ℂ] ℓ²(𝒥_{K,L} \ {L/2})`
defined in `\eqref{eq:def_T_gen}`. -/
noncomputable def singularOpT (L : ℕ) (K : ℤ) :
    EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0} →L[ℂ]
      EuclideanSpace ℂ {j // j ∈ targetIndexSet L K} :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ↦ WithLp.toLp 2 fun j ↦
        ∑ k ∈ Finset.univ.filter
            (fun k : {k // k ∈ (relMomentaSet L K).erase 0} ↦ k.1 ≠ (j.1 : ℚ)),
          singularKernelT L j.1 k.1 * g.ofLp k
      map_add' := fun g₁ g₂ ↦ by
        ext j
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        ext j
        simp [Finset.mul_sum, mul_left_comm] }

/-- Singular operator `T' : ℓ²(𝒦_K \ {0}) →L[ℂ] ℓ²(𝒥_{K,L} \ {L/2})`
defined in `\eqref{eq:def_T_prime_gen}`. -/
noncomputable def singularOpTPrime (L : ℕ) (K : ℤ) :
    EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0} →L[ℂ]
      EuclideanSpace ℂ {j // j ∈ targetIndexSet L K} :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ↦ WithLp.toLp 2 fun j ↦
        ∑ k ∈ Finset.univ.filter
            (fun k : {k // k ∈ (relMomentaSet L K).erase 0} ↦ k.1 ≠ (j.1 : ℚ)),
          singularKernelTPrime L j.1 k.1 * g.ofLp k
      map_add' := fun g₁ g₂ ↦ by
        ext j
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        ext j
        simp [Finset.mul_sum, mul_left_comm] }

theorem singularOpT_def (L : ℕ) (K : ℤ)
    (g : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0}) :
    singularOpT L K g = WithLp.toLp 2 fun j : {j // j ∈ targetIndexSet L K} ↦
      ∑ k ∈ Finset.univ.filter
          (fun k : {k // k ∈ (relMomentaSet L K).erase 0} ↦ k.1 ≠ (j.1 : ℚ)),
        singularKernelT L j.1 k.1 * g.ofLp k := by
  rfl

theorem singularOpTPrime_def (L : ℕ) (K : ℤ)
    (g : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0}) :
    singularOpTPrime L K g = WithLp.toLp 2 fun j : {j // j ∈ targetIndexSet L K} ↦
      ∑ k ∈ Finset.univ.filter
          (fun k : {k // k ∈ (relMomentaSet L K).erase 0} ↦ k.1 ≠ (j.1 : ℚ)),
        singularKernelTPrime L j.1 k.1 * g.ofLp k := by
  rfl

/-- Pointwise formula `\eqref{eq:def_T_gen}` for `singularOpT`. -/
@[simp]
theorem singularOpT_apply (L : ℕ) (K : ℤ)
    (g : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0})
    (j : {j // j ∈ targetIndexSet L K}) :
    (singularOpT L K g).ofLp j =
      ∑ k ∈ Finset.univ.filter
          (fun k : {k // k ∈ (relMomentaSet L K).erase 0} ↦ k.1 ≠ (j.1 : ℚ)),
        (((2 * Real.pi / (L : ℝ)) * Real.sin (2 * Real.pi * (k.1 : ℝ) / (L : ℝ)) /
          (Real.cos (2 * Real.pi * (k.1 : ℝ) / (L : ℝ)) -
            Real.cos (2 * Real.pi * (j.1 : ℝ) / (L : ℝ))) : ℝ) : ℂ) * g.ofLp k := by
  rfl

/-- Pointwise formula `\eqref{eq:def_T_prime_gen}` for `singularOpTPrime`. -/
@[simp]
theorem singularOpTPrime_apply (L : ℕ) (K : ℤ)
    (g : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0})
    (j : {j // j ∈ targetIndexSet L K}) :
    (singularOpTPrime L K g).ofLp j =
      ∑ k ∈ Finset.univ.filter
          (fun k : {k // k ∈ (relMomentaSet L K).erase 0} ↦ k.1 ≠ (j.1 : ℚ)),
        (((2 * Real.pi / (L : ℝ)) * Real.sin (2 * Real.pi * (j.1 : ℝ) / (L : ℝ)) /
          (Real.cos (2 * Real.pi * (k.1 : ℝ) / (L : ℝ)) -
            Real.cos (2 * Real.pi * (j.1 : ℝ) / (L : ℝ))) : ℝ) : ℂ) * g.ofLp k := by
  rfl

end SingularOperatorDefs

/-! ### 4. Proof of Theorem A.1 (`thm:uniformT`) -/

section UniformBoundedness

private lemma singularKernelT_eq_cot_sub {L j : ℕ} {k : ℚ} (hL : 0 < L)
    (hk0 : 0 < (k : ℝ)) (hkL : 2 * (k : ℝ) < (L : ℝ))
    (hj0 : 0 < (j : ℝ)) (hjL : 2 * (j : ℝ) < (L : ℝ)) (hne : k ≠ (j : ℚ)) :
    singularKernelT L j k =
      ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
        (((Real.cot (Real.pi * ((j : ℝ) - (k : ℝ)) / (L : ℝ)) -
          Real.cot (Real.pi * ((j : ℝ) + (k : ℝ)) / (L : ℝ))) : ℝ) : ℂ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set θ₁ : ℝ := 2 * Real.pi * (k : ℝ) / (L : ℝ)
  set θ₂ : ℝ := 2 * Real.pi * (j : ℝ) / (L : ℝ)
  have h1 : 0 < θ₁ := by positivity
  have h1' : θ₁ < Real.pi := by rw [div_lt_iff₀ hL_pos]; nlinarith [Real.pi_pos]
  have h2 : 0 < θ₂ := by positivity
  have h2' : θ₂ < Real.pi := by rw [div_lt_iff₀ hL_pos]; nlinarith [Real.pi_pos]
  have hne_r : θ₁ ≠ θ₂ := fun heq ↦ by
    have hk_eq : (k : ℝ) = (j : ℝ) :=
      mul_left_cancel₀ (by positivity) ((div_left_inj₀ hL_pos.ne').mp heq)
    exact hne (by exact_mod_cast hk_eq)
  have hid := two_mul_sin_div_cos_sub_cos_eq_cot_sub_cot
    (sin_half_sub_ne_zero_of_mem_Ioo h1 h1' h2 h2' hne_r)
    (sin_half_add_ne_zero_of_mem_Ioo h1 h1' h2 h2')
  have harg1 : (θ₂ - θ₁) / 2 = Real.pi * ((j : ℝ) - (k : ℝ)) / (L : ℝ) := by dsimp [θ₁, θ₂]; ring
  have harg2 : (θ₂ + θ₁) / 2 = Real.pi * ((j : ℝ) + (k : ℝ)) / (L : ℝ) := by dsimp [θ₁, θ₂]; ring
  rw [harg1, harg2] at hid
  rw [singularKernelT_def, ← Complex.ofReal_mul]
  congr 1
  calc (2 * Real.pi / (L : ℝ)) * Real.sin θ₁ / (Real.cos θ₁ - Real.cos θ₂)
      = (Real.pi / (L : ℝ)) * (2 * Real.sin θ₁ / (Real.cos θ₁ - Real.cos θ₂)) := by ring
    _ = Real.pi / (L : ℝ) *
          (Real.cot (Real.pi * ((j : ℝ) - (k : ℝ)) / (L : ℝ)) -
            Real.cot (Real.pi * ((j : ℝ) + (k : ℝ)) / (L : ℝ))) := by rw [hid]

private lemma singularKernelTPrime_eq_cot_add {L j : ℕ} {k : ℚ} (hL : 0 < L)
    (hk0 : 0 < (k : ℝ)) (hkL : 2 * (k : ℝ) < (L : ℝ))
    (hj0 : 0 < (j : ℝ)) (hjL : 2 * (j : ℝ) < (L : ℝ)) (hne : k ≠ (j : ℚ)) :
    singularKernelTPrime L j k =
      ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
        (((Real.cot (Real.pi * ((j : ℝ) - (k : ℝ)) / (L : ℝ)) +
          Real.cot (Real.pi * ((j : ℝ) + (k : ℝ)) / (L : ℝ))) : ℝ) : ℂ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set θ₁ : ℝ := 2 * Real.pi * (k : ℝ) / (L : ℝ)
  set θ₂ : ℝ := 2 * Real.pi * (j : ℝ) / (L : ℝ)
  have h1 : 0 < θ₁ := by positivity
  have h1' : θ₁ < Real.pi := by rw [div_lt_iff₀ hL_pos]; nlinarith [Real.pi_pos]
  have h2 : 0 < θ₂ := by positivity
  have h2' : θ₂ < Real.pi := by rw [div_lt_iff₀ hL_pos]; nlinarith [Real.pi_pos]
  have hne_r : θ₁ ≠ θ₂ := fun heq ↦ by
    have hk_eq : (k : ℝ) = (j : ℝ) :=
      mul_left_cancel₀ (by positivity) ((div_left_inj₀ hL_pos.ne').mp heq)
    exact hne (by exact_mod_cast hk_eq)
  have hid := two_mul_sin_div_cos_sub_cos_eq_cot_add_cot
    (sin_half_sub_ne_zero_of_mem_Ioo h1 h1' h2 h2' hne_r)
    (sin_half_add_ne_zero_of_mem_Ioo h1 h1' h2 h2')
  have harg1 : (θ₂ - θ₁) / 2 = Real.pi * ((j : ℝ) - (k : ℝ)) / (L : ℝ) := by dsimp [θ₁, θ₂]; ring
  have harg2 : (θ₂ + θ₁) / 2 = Real.pi * ((j : ℝ) + (k : ℝ)) / (L : ℝ) := by dsimp [θ₁, θ₂]; ring
  rw [harg1, harg2] at hid
  rw [singularKernelTPrime_def, ← Complex.ofReal_mul]
  congr 1
  calc (2 * Real.pi / (L : ℝ)) * Real.sin θ₂ / (Real.cos θ₁ - Real.cos θ₂)
      = (Real.pi / (L : ℝ)) * (2 * Real.sin θ₂ / (Real.cos θ₁ - Real.cos θ₂)) := by ring
    _ = Real.pi / (L : ℝ) *
          (Real.cot (Real.pi * ((j : ℝ) - (k : ℝ)) / (L : ℝ)) +
            Real.cot (Real.pi * ((j : ℝ) + (k : ℝ)) / (L : ℝ))) := by rw [hid]

/-- Unified even-`K` bound for both `T` (`σ = -1`) and `T'` (`σ = 1`) via odd/even periodic
extension into `ZMod L` (Steps 1–5 of Appendix A). -/
private lemma norm_evenK_bound {L : ℕ} (hL : 2 ≤ L) {K : ℤ} (hK : Even K)
    (σ : ℝ) (hσ : σ = -1 ∨ σ = 1)
    (g : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0}) :
    let out : EuclideanSpace ℂ {j // j ∈ targetIndexSet L K} :=
      WithLp.toLp 2 fun j ↦
        ∑ k ∈ Finset.univ.filter
            (fun k : {k // k ∈ (relMomentaSet L K).erase 0} ↦ k.1 ≠ (j.1 : ℚ)),
          (if σ = -1 then singularKernelT L j.1 k.1 else singularKernelTPrime L j.1 k.1) *
            g.ofLp k
    ‖out‖ ≤ (Real.sqrt 2 * Real.pi + 1 / 2) * ‖g‖ := by
  intro out
  have : NeZero L := ⟨by omega⟩
  have hL_pos : 0 < L := by omega
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hσ_abs : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  let Kset := {k // k ∈ (relMomentaSet L K).erase 0}
  let φ_pos : Kset → ZMod L := fun k ↦ (Nat.floor k.1 : ZMod L)
  let φ_neg : Kset → ZMod L := fun k ↦ ((L - Nat.floor k.1 : ℕ) : ZMod L)
  have hfloor : ∀ k : Kset, 1 ≤ Nat.floor k.1 ∧ 2 * Nat.floor k.1 + 2 ≤ L ∧
      (Nat.floor k.1 : ℚ) = k.1 := fun k ↦ by
    rcases (mem_relMomentaSet_erase_zero_iff_even hL hK k.1).mp k.2 with ⟨m, hm1, hm2, hkm⟩
    rw [hkm, Nat.floor_natCast]
    exact ⟨hm1, hm2, rfl⟩
  have hφ_pos_val : ∀ k : Kset, (φ_pos k).val = Nat.floor k.1 := fun k ↦ by
    have := hfloor k; exact ZMod.val_natCast_of_lt (by omega)
  have hφ_neg_val : ∀ k : Kset, (φ_neg k).val = L - Nat.floor k.1 := fun k ↦ by
    have := hfloor k; exact ZMod.val_natCast_of_lt (by omega)
  have hφ_pos_inj : Function.Injective φ_pos := fun a b hab ↦ by
    have hv := congrArg ZMod.val hab
    rw [hφ_pos_val, hφ_pos_val] at hv
    exact Subtype.ext (by rw [← (hfloor a).2.2, ← (hfloor b).2.2, hv])
  have hφ_neg_inj : Function.Injective φ_neg := fun a b hab ↦ by
    have ha := hfloor a; have hb := hfloor b
    have hv := congrArg ZMod.val hab
    rw [hφ_neg_val, hφ_neg_val] at hv
    exact Subtype.ext (by rw [← ha.2.2, ← hb.2.2]; exact_mod_cast (by omega : Nat.floor a.1 = _))
  let S_pos : Finset (ZMod L) := Finset.univ.image φ_pos
  let S_neg : Finset (ZMod L) := Finset.univ.image φ_neg
  have hdisj : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
    rcases Finset.mem_image.mp hu1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨b, _, heq⟩
    have ha := hfloor a; have hb := hfloor b
    have hv := congrArg ZMod.val heq
    rw [hφ_pos_val, hφ_neg_val] at hv
    omega
  -- Odd (`σ = -1`) or even (`σ = 1`) periodic extension `f` on `ZMod L`.
  let f : EuclideanSpace ℂ (ZMod L) := WithLp.toLp 2 fun u : ZMod L ↦
    if h1 : ((u.val : ℚ) ∈ (relMomentaSet L K).erase 0) then
      g.ofLp ⟨(u.val : ℚ), h1⟩
    else if h2 : (u ≠ 0 ∧ (((L - u.val : ℕ) : ℚ) ∈ (relMomentaSet L K).erase 0)) then
      (σ : ℂ) * g.ofLp ⟨((L - u.val : ℕ) : ℚ), h2.2⟩
    else 0
  have hf_pos : ∀ k : Kset, f.ofLp (φ_pos k) = g.ofLp k := fun k ↦ by
    have hk_eq : ((φ_pos k).val : ℚ) = k.1 := by rw [hφ_pos_val, (hfloor k).2.2]
    have h1 : ((φ_pos k).val : ℚ) ∈ (relMomentaSet L K).erase 0 := hk_eq ▸ k.2
    dsimp only [f]
    rw [dite_eq_left h1]
    exact congrArg g.ofLp (Subtype.ext hk_eq)
  have hf_neg : ∀ k : Kset, f.ofLp (φ_neg k) = (σ : ℂ) * g.ofLp k := fun k ↦ by
    have hk := hfloor k
    have hnot1 : ¬ (((φ_neg k).val : ℚ) ∈ (relMomentaSet L K).erase 0) := fun hmem ↦ by
      rcases (mem_relMomentaSet_erase_zero_iff_even hL hK _).mp hmem with ⟨m, hm1, hm2, hq⟩
      have hm_eq : (φ_neg k).val = m := by exact_mod_cast hq
      rw [hφ_neg_val] at hm_eq
      omega
    have hne0 : φ_neg k ≠ 0 := fun h0 ↦ by
      have hv := congrArg ZMod.val h0
      rw [hφ_neg_val, ZMod.val_zero] at hv; omega
    have hsub_eq : ((L - (φ_neg k).val : ℕ) : ℚ) = k.1 := by
      rw [hφ_neg_val, show L - (L - Nat.floor k.1) = Nat.floor k.1 by omega, hk.2.2]
    have h2 : φ_neg k ≠ 0 ∧ (((L - (φ_neg k).val : ℕ) : ℚ) ∈ (relMomentaSet L K).erase 0) :=
      ⟨hne0, hsub_eq ▸ k.2⟩
    dsimp only [f]
    rw [dite_eq_right hnot1, dite_eq_left h2]
    exact congrArg (fun x ↦ (σ : ℂ) * g.ofLp x) (Subtype.ext hsub_eq)
  have hf_zero : ∀ u : ZMod L, u ∉ S_pos → u ∉ S_neg → f.ofLp u = 0 := fun u hp hn ↦ by
    have hnot1 : ¬ ((u.val : ℚ) ∈ (relMomentaSet L K).erase 0) := fun hmem ↦ hp <|
      Finset.mem_image.mpr ⟨⟨(u.val : ℚ), hmem⟩, Finset.mem_univ _, by
        dsimp [φ_pos]; rw [Nat.floor_natCast, ZMod.natCast_zmod_val]⟩
    have hnot2 : ¬ (u ≠ 0 ∧ (((L - u.val : ℕ) : ℚ) ∈ (relMomentaSet L K).erase 0)) := fun h2 ↦
      hn <| Finset.mem_image.mpr ⟨⟨((L - u.val : ℕ) : ℚ), h2.2⟩, Finset.mem_univ _, by
        have hlt : u.val < L := u.val_lt
        dsimp [φ_neg]
        rw [Nat.floor_natCast, show L - (L - u.val) = u.val by omega, ZMod.natCast_zmod_val]⟩
    dsimp only [f]
    rw [dite_eq_right hnot1, dite_eq_right hnot2]
  have hsum_split : ∀ {M : Type} [AddCommMonoid M] (F : ZMod L → M),
      (∀ u, u ∉ S_pos → u ∉ S_neg → F u = 0) →
      ∑ u : ZMod L, F u = ∑ k : Kset, F (φ_pos k) + ∑ k : Kset, F (φ_neg k) := fun F hF ↦ by
    have hsub : ∑ u : ZMod L, F u = ∑ u ∈ S_pos ∪ S_neg, F u :=
      (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ by
        rw [Finset.mem_union, not_or] at hu; exact hF u hu.1 hu.2).symm
    rw [hsub, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ hφ_pos_inj h),
      Finset.sum_image (fun a _ b _ h ↦ hφ_neg_inj h)]
  -- Energy norm: `‖f‖ = √2 * ‖g‖`.
  have hnorm_f : ‖f‖ = Real.sqrt 2 * ‖g‖ := by
    have hsq : ‖f‖ ^ 2 = (Real.sqrt 2 * ‖g‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        PiLp.norm_sq_eq_of_L2, hsum_split (fun u ↦ ‖f.ofLp u‖ ^ 2)
          (fun u hp hn ↦ by rw [hf_zero u hp hn, norm_zero, sq, mul_zero])]
      simp_rw [hf_pos, hf_neg, norm_mul, hσ_abs, one_mul]
      ring
    exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity))
      (le_of_sq_le_sq hsq.ge (norm_nonneg f))
  -- Split `out = H_res + diag`.
  let H_res : EuclideanSpace ℂ {j // j ∈ targetIndexSet L K} :=
    WithLp.toLp 2 fun j ↦ (periodicHilbertTransform L f).ofLp (j.1 : ZMod L)
  let diag : EuclideanSpace ℂ {j // j ∈ targetIndexSet L K} :=
    WithLp.toLp 2 fun j ↦
      if h : ((j.1 : ℚ) ∈ (relMomentaSet L K).erase 0) then
        -(σ : ℂ) * ((Real.pi / (L : ℝ) *
          Real.cot (2 * Real.pi * (j.1 : ℝ) / (L : ℝ)) : ℝ) : ℂ) * g.ofLp ⟨(j.1 : ℚ), h⟩
      else 0
  have hout_eq : out = H_res + diag := by
    ext j
    have hj_bounds := (mem_targetIndexSet_iff hL K j.1).mp j.2
    have hj_val : ((j.1 : ZMod L)).val = j.1 := ZMod.val_natCast_of_lt (by omega)
    rw [WithLp.ofLp_add, Pi.add_apply]
    change out.ofLp j = (periodicHilbertTransform L f).ofLp (j.1 : ZMod L) + diag.ofLp j
    have hH : (periodicHilbertTransform L f).ofLp (j.1 : ZMod L) =
        ∑ k : Kset, hilbertKernel L ((j.1 : ZMod L) - φ_pos k) * g.ofLp k +
        ∑ k : Kset, (σ : ℂ) * hilbertKernel L ((j.1 : ZMod L) - φ_neg k) * g.ofLp k := by
      rw [periodicHilbertTransform_def, WithLp.ofLp_toLp,
        hsum_split (fun u ↦ hilbertKernel L ((j.1 : ZMod L) - u) * f.ofLp u)
          (fun u hp hn ↦ by rw [hf_zero u hp hn, mul_zero])]
      congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
      · rw [hf_pos]
      · rw [hf_neg]; ring
    have hpos_sum : ∑ k : Kset, hilbertKernel L ((j.1 : ZMod L) - φ_pos k) * g.ofLp k =
        ∑ k ∈ Finset.univ.filter (fun k : Kset ↦ k.1 ≠ (j.1 : ℚ)),
          ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
            ((Real.cot (Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (L : ℝ)) : ℝ) : ℂ) * g.ofLp k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := hfloor k
      by_cases hne : k.1 ≠ (j.1 : ℚ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]
        have hne_z : φ_pos k ≠ (j.1 : ZMod L) := fun heq ↦ hne <| by
          have hv := congrArg ZMod.val heq
          rw [hφ_pos_val, hj_val] at hv
          rw [← hk.2.2, hv]
        rw [hilbertKernel_sub_eq_real_cot L hne_z, hj_val, hφ_pos_val,
          show (Nat.floor k.1 : ℝ) = (k.1 : ℝ) by exact_mod_cast hk.2.2]
      · push Not at hne
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd hne h)]
        have heq_z : φ_pos k = (j.1 : ZMod L) := by
          dsimp [φ_pos]; rw [hne, Nat.floor_natCast]
        rw [heq_z, sub_self, hilbertKernel_zero, zero_mul]
    have hneg_sum : ∑ k : Kset, (σ : ℂ) * hilbertKernel L ((j.1 : ZMod L) - φ_neg k) * g.ofLp k =
        ∑ k : Kset, (σ : ℂ) * ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
          ((Real.cot (Real.pi * ((j.1 : ℝ) + (k.1 : ℝ)) / (L : ℝ)) : ℝ) : ℂ) * g.ofLp k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := hfloor k
      have hne_z : φ_neg k ≠ (j.1 : ZMod L) := fun heq ↦ by
        have hv := congrArg ZMod.val heq
        rw [hφ_neg_val, hj_val] at hv; omega
      rw [hilbertKernel_sub_eq_real_cot L hne_z, hj_val, hφ_neg_val,
        Nat.cast_sub (by omega : Nat.floor k.1 ≤ L)]
      have harg : Real.pi * ((j.1 : ℝ) - ((L : ℝ) - (Nat.floor k.1 : ℝ))) / (L : ℝ) + Real.pi =
          Real.pi * ((j.1 : ℝ) + (k.1 : ℝ)) / (L : ℝ) := by
        rw [show (Nat.floor k.1 : ℝ) = (k.1 : ℝ) by exact_mod_cast hk.2.2]
        field_simp [hL_r.ne']; ring
      rw [← real_cot_add_pi (Real.pi * ((j.1 : ℝ) - ((L : ℝ) - (Nat.floor k.1 : ℝ))) / (L : ℝ)),
        harg]
      ring
    have hneg_diag :
        (∑ k : Kset, (σ : ℂ) * ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
          ((Real.cot (Real.pi * ((j.1 : ℝ) + (k.1 : ℝ)) / (L : ℝ)) : ℝ) : ℂ) * g.ofLp k) +
          diag.ofLp j =
        ∑ k ∈ Finset.univ.filter (fun k : Kset ↦ k.1 ≠ (j.1 : ℚ)),
          (σ : ℂ) * ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
            ((Real.cot (Real.pi * ((j.1 : ℝ) + (k.1 : ℝ)) / (L : ℝ)) : ℝ) : ℂ) * g.ofLp k := by
      dsimp only [diag]
      by_cases hj_mem : (j.1 : ℚ) ∈ (relMomentaSet L K).erase 0
      · rw [dite_eq_left hj_mem]
        let kj : Kset := ⟨(j.1 : ℚ), hj_mem⟩
        have hfilt : Finset.univ.filter (fun k : Kset ↦ k.1 ≠ (j.1 : ℚ)) = Finset.univ.erase kj :=
          by ext k
             simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
               kj, ne_eq]
             exact not_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
        rw [hfilt, ← Finset.add_sum_erase _ _ (Finset.mem_univ kj)]
        have harg : Real.pi * ((j.1 : ℝ) + ((j.1 : ℚ) : ℝ)) / (L : ℝ) =
            2 * Real.pi * (j.1 : ℝ) / (L : ℝ) := by push_cast; ring
        simp only [kj, harg, Complex.ofReal_mul]
        ring
      · rw [dite_eq_right hj_mem, add_zero]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k
        simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
        intro heq; exact hj_mem (heq ▸ k.2)
    rw [hH, hpos_sum, hneg_sum, add_assoc, hneg_diag, ← Finset.sum_add_distrib]
    change ∑ k ∈ Finset.univ.filter (fun k : Kset ↦ k.1 ≠ (j.1 : ℚ)), _ = _
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k.1 ≠ (j.1 : ℚ) := (Finset.mem_filter.mp hk).2
    have hfl := hfloor k
    have hk0 : 0 < (k.1 : ℝ) := by
      rw [← show (Nat.floor k.1 : ℝ) = (k.1 : ℝ) by exact_mod_cast hfl.2.2]
      exact_mod_cast (by omega : 0 < Nat.floor k.1)
    have hkL : 2 * (k.1 : ℝ) < (L : ℝ) := by
      rw [← show (Nat.floor k.1 : ℝ) = (k.1 : ℝ) by exact_mod_cast hfl.2.2]
      exact_mod_cast (by omega : 2 * Nat.floor k.1 < L)
    have hj0 : 0 < (j.1 : ℝ) := by exact_mod_cast (by omega : 0 < j.1)
    have hjL : 2 * (j.1 : ℝ) < (L : ℝ) := by exact_mod_cast hj_bounds.2
    rcases hσ with rfl | rfl
    · simp only [↓reduceIte, singularKernelT_eq_cot_sub hL_pos hk0 hkL hj0 hjL hne,
        Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    · have hne1 : (1 : ℝ) ≠ -1 := by norm_num
      simp only [hne1, ↓reduceIte, singularKernelTPrime_eq_cot_add hL_pos hk0 hkL hj0 hjL hne,
        Complex.ofReal_add, Complex.ofReal_one]
      ring
  -- Bound `‖H_res‖ ≤ √2 * π * ‖g‖`.
  have hH_res_le : ‖H_res‖ ≤ Real.sqrt 2 * Real.pi * ‖g‖ := by
    have hle1 : ‖H_res‖ ≤ ‖periodicHilbertTransform L f‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hinj : Set.InjOn (fun j : {j // j ∈ targetIndexSet L K} ↦ (j.1 : ZMod L))
          (Finset.univ : Finset {j // j ∈ targetIndexSet L K}) := fun j₁ _ j₂ _ heq ↦ by
        have h1 := ((mem_targetIndexSet_iff hL K j₁.1).mp j₁.2).2
        have h2 := ((mem_targetIndexSet_iff hL K j₂.1).mp j₂.2).2
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        exact Subtype.ext hv
      calc ∑ j : {j // j ∈ targetIndexSet L K}, ‖H_res.ofLp j‖ ^ 2
          = ∑ u ∈ Finset.univ.image (fun j : {j // j ∈ targetIndexSet L K} ↦ (j.1 : ZMod L)),
              ‖(periodicHilbertTransform L f).ofLp u‖ ^ 2 := by
            rw [Finset.sum_image hinj]
        _ ≤ ∑ u : ZMod L, ‖(periodicHilbertTransform L f).ofLp u‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    calc ‖H_res‖ ≤ ‖periodicHilbertTransform L f‖ := hle1
      _ ≤ Real.pi * ‖f‖ := norm_periodicHilbertTransform_apply_le L f
      _ = Real.sqrt 2 * Real.pi * ‖g‖ := by rw [hnorm_f]; ring
  -- Bound `‖diag‖ ≤ (1 / 2) * ‖g‖`.
  have hdiag_le : ‖diag‖ ≤ (1 / 2) * ‖g‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg g))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    let S_j := Finset.univ.filter
      (fun j : {j // j ∈ targetIndexSet L K} ↦ ((j.1 : ℚ) ∈ (relMomentaSet L K).erase 0))
    have hdiag_supp : ∑ j : {j // j ∈ targetIndexSet L K}, ‖diag.ofLp j‖ ^ 2 =
        ∑ j ∈ S_j.attach, ‖diag.ofLp j.1‖ ^ 2 := by
      rw [Finset.sum_attach S_j (fun j ↦ ‖diag.ofLp j‖ ^ 2)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have hnot : ¬ ((j.1 : ℚ) ∈ (relMomentaSet L K).erase 0) := by simpa [S_j] using hj
      dsimp only [diag]
      rw [dite_eq_right hnot, norm_zero, sq, mul_zero]
    rw [hdiag_supp]
    have hterm : ∀ j : {x // x ∈ S_j}, ‖diag.ofLp j.1‖ ^ 2 ≤
        (1 / 2 : ℝ) ^ 2 * ‖g.ofLp ⟨(j.1.1 : ℚ), (Finset.mem_filter.mp j.2).2⟩‖ ^ 2 := fun j ↦ by
      have hmem : (j.1.1 : ℚ) ∈ (relMomentaSet L K).erase 0 := (Finset.mem_filter.mp j.2).2
      rcases (mem_relMomentaSet_erase_zero_iff_even hL hK (j.1.1 : ℚ)).mp hmem with
        ⟨m, hm1, hm2, hjm⟩
      have hm_eq : j.1.1 = m := by exact_mod_cast hjm
      have hcot := abs_pi_div_mul_cot_two_pi_le_half (L := L) (j := j.1.1) (by omega) (by omega)
      dsimp only [diag]
      rw [dite_eq_left hmem, norm_mul, norm_mul, norm_neg, hσ_abs, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [abs_nonneg (Real.pi / (L : ℝ) *
          Real.cot (2 * Real.pi * (j.1.1 : ℝ) / (L : ℝ)))]) hcot)
        (sq_nonneg _)
    have hinj : Set.InjOn
        (fun j : {x // x ∈ S_j} ↦
          (⟨(j.1.1 : ℚ), (Finset.mem_filter.mp j.2).2⟩ : Kset))
        (Finset.univ : Finset {x // x ∈ S_j}) := fun j₁ _ j₂ _ heq ↦ by
      have hq : (j₁.1.1 : ℚ) = (j₂.1.1 : ℚ) := congrArg Subtype.val heq
      exact Subtype.ext (Subtype.ext (by exact_mod_cast hq))
    calc ∑ j ∈ S_j.attach, ‖diag.ofLp j.1‖ ^ 2
        ≤ ∑ j : {x // x ∈ S_j},
            (1 / 2 : ℝ) ^ 2 * ‖g.ofLp ⟨(j.1.1 : ℚ), (Finset.mem_filter.mp j.2).2⟩‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (1 / 2 : ℝ) ^ 2 * ∑ k ∈ Finset.univ.image
            (fun j : {x // x ∈ S_j} ↦ (⟨(j.1.1 : ℚ), (Finset.mem_filter.mp j.2).2⟩ : Kset)),
            ‖g.ofLp k‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ (1 / 2 : ℝ) ^ 2 * ∑ k : Kset, ‖g.ofLp k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
            (sq_nonneg _)
  calc ‖out‖ = ‖H_res + diag‖ := by rw [hout_eq]
    _ ≤ ‖H_res‖ + ‖diag‖ := norm_add_le H_res diag
    _ ≤ Real.sqrt 2 * Real.pi * ‖g‖ + (1 / 2) * ‖g‖ := add_le_add hH_res_le hdiag_le
    _ = (Real.sqrt 2 * Real.pi + 1 / 2) * ‖g‖ := by ring

/-- Unified odd-`K` bound for both `T` (`σ = -1`) and `T'` (`σ = 1`) via odd/even periodic
extension on odd indices of `ZMod (2 * L)` (Step 6 of Appendix A). -/
private lemma norm_oddK_bound {L : ℕ} (hL : 2 ≤ L) {K : ℤ} (hK : ¬ Even K)
    (σ : ℝ) (hσ : σ = -1 ∨ σ = 1)
    (g : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0}) :
    let out : EuclideanSpace ℂ {j // j ∈ targetIndexSet L K} :=
      WithLp.toLp 2 fun j ↦
        ∑ k ∈ Finset.univ.filter
            (fun k : {k // k ∈ (relMomentaSet L K).erase 0} ↦ k.1 ≠ (j.1 : ℚ)),
          (if σ = -1 then singularKernelT L j.1 k.1 else singularKernelTPrime L j.1 k.1) *
            g.ofLp k
    ‖out‖ ≤ 2 * Real.sqrt 2 * Real.pi * ‖g‖ := by
  intro out
  have : NeZero (2 * L) := ⟨by omega⟩
  have hL_pos : 0 < L := by omega
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hσ_abs : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  let Kset := {k // k ∈ (relMomentaSet L K).erase 0}
  let φ_pos : Kset → ZMod (2 * L) := fun k ↦ (Nat.floor (2 * k.1) : ZMod (2 * L))
  let φ_neg : Kset → ZMod (2 * L) := fun k ↦ ((2 * L - Nat.floor (2 * k.1) : ℕ) : ZMod (2 * L))
  have hfloor : ∀ k : Kset, Odd (Nat.floor (2 * k.1)) ∧ Nat.floor (2 * k.1) + 2 ≤ L ∧
      (Nat.floor (2 * k.1) : ℚ) / 2 = k.1 := fun k ↦ by
    rcases (mem_relMomentaSet_erase_zero_iff_odd hL hK k.1).mp k.2 with ⟨m, hodd, hm2, hkm⟩
    have h2k : 2 * k.1 = (m : ℚ) := by rw [hkm]; ring
    rw [h2k, Nat.floor_natCast]
    exact ⟨hodd, hm2, hkm.symm⟩
  have hφ_pos_val : ∀ k : Kset, (φ_pos k).val = Nat.floor (2 * k.1) := fun k ↦ by
    have := hfloor k; exact ZMod.val_natCast_of_lt (by omega)
  have hφ_neg_val : ∀ k : Kset, (φ_neg k).val = 2 * L - Nat.floor (2 * k.1) := fun k ↦ by
    have hk := hfloor k
    have hpos : 1 ≤ Nat.floor (2 * k.1) := by rcases hk.1 with ⟨r, hr⟩; omega
    exact ZMod.val_natCast_of_lt (by omega)
  have hφ_pos_inj : Function.Injective φ_pos := fun a b hab ↦ by
    have hv := congrArg ZMod.val hab
    rw [hφ_pos_val, hφ_pos_val] at hv
    exact Subtype.ext (by rw [← (hfloor a).2.2, ← (hfloor b).2.2, hv])
  have hφ_neg_inj : Function.Injective φ_neg := fun a b hab ↦ by
    have ha := hfloor a; have hb := hfloor b
    have hv := congrArg ZMod.val hab
    rw [hφ_neg_val, hφ_neg_val] at hv
    have heq : Nat.floor (2 * a.1) = Nat.floor (2 * b.1) := by omega
    exact Subtype.ext (by rw [← ha.2.2, ← hb.2.2, heq])
  let S_pos : Finset (ZMod (2 * L)) := Finset.univ.image φ_pos
  let S_neg : Finset (ZMod (2 * L)) := Finset.univ.image φ_neg
  have hdisj : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
    rcases Finset.mem_image.mp hu1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨b, _, heq⟩
    have ha := hfloor a; have hb := hfloor b
    have hv := congrArg ZMod.val heq
    rw [hφ_pos_val, hφ_neg_val] at hv
    omega
  -- Odd (`σ = -1`) or even (`σ = 1`) periodic extension `f` on `ZMod (2 * L)`.
  let f : EuclideanSpace ℂ (ZMod (2 * L)) := WithLp.toLp 2 fun u : ZMod (2 * L) ↦
    if h1 : (Odd u.val ∧ (((u.val : ℚ) / 2) ∈ (relMomentaSet L K).erase 0)) then
      g.ofLp ⟨(u.val : ℚ) / 2, h1.2⟩
    else if h2 : (Odd (2 * L - u.val) ∧
        ((((2 * L - u.val : ℕ) : ℚ) / 2) ∈ (relMomentaSet L K).erase 0)) then
      (σ : ℂ) * g.ofLp ⟨((2 * L - u.val : ℕ) : ℚ) / 2, h2.2⟩
    else 0
  have hf_pos : ∀ k : Kset, f.ofLp (φ_pos k) = g.ofLp k := fun k ↦ by
    have hk := hfloor k
    have hk_eq : ((φ_pos k).val : ℚ) / 2 = k.1 := by rw [hφ_pos_val, hk.2.2]
    have h1 : Odd (φ_pos k).val ∧ (((φ_pos k).val : ℚ) / 2) ∈ (relMomentaSet L K).erase 0 :=
      ⟨by rw [hφ_pos_val]; exact hk.1, hk_eq ▸ k.2⟩
    dsimp only [f]
    rw [dite_eq_left h1]
    exact congrArg g.ofLp (Subtype.ext hk_eq)
  have hf_neg : ∀ k : Kset, f.ofLp (φ_neg k) = (σ : ℂ) * g.ofLp k := fun k ↦ by
    have hk := hfloor k
    have hnot1 : ¬ (Odd (φ_neg k).val ∧
        (((φ_neg k).val : ℚ) / 2) ∈ (relMomentaSet L K).erase 0) := fun h ↦ by
      rcases (mem_relMomentaSet_erase_zero_iff_odd hL hK _).mp h.2 with ⟨m, _, hm2, hq⟩
      have hm_eq : (φ_neg k).val = m := by
        have : ((φ_neg k).val : ℚ) = (m : ℚ) := by linarith
        exact_mod_cast this
      rw [hφ_neg_val] at hm_eq
      omega
    have hsub : 2 * L - (φ_neg k).val = Nat.floor (2 * k.1) := by rw [hφ_neg_val]; omega
    have hsub_eq : ((2 * L - (φ_neg k).val : ℕ) : ℚ) / 2 = k.1 := by rw [hsub, hk.2.2]
    have h2 : Odd (2 * L - (φ_neg k).val) ∧
        (((2 * L - (φ_neg k).val : ℕ) : ℚ) / 2) ∈ (relMomentaSet L K).erase 0 :=
      ⟨hsub ▸ hk.1, hsub_eq ▸ k.2⟩
    dsimp only [f]
    rw [dite_eq_right hnot1, dite_eq_left h2]
    exact congrArg (fun x ↦ (σ : ℂ) * g.ofLp x) (Subtype.ext hsub_eq)
  have hf_zero : ∀ u : ZMod (2 * L), u ∉ S_pos → u ∉ S_neg → f.ofLp u = 0 := fun u hp hn ↦ by
    have hnot1 : ¬ (Odd u.val ∧ (((u.val : ℚ) / 2) ∈ (relMomentaSet L K).erase 0)) := fun h1 ↦
      hp <| Finset.mem_image.mpr ⟨⟨(u.val : ℚ) / 2, h1.2⟩, Finset.mem_univ _, by
        dsimp [φ_pos]
        rw [show 2 * ((u.val : ℚ) / 2) = (u.val : ℚ) by ring, Nat.floor_natCast,
          ZMod.natCast_zmod_val]⟩
    have hnot2 : ¬ (Odd (2 * L - u.val) ∧
        ((((2 * L - u.val : ℕ) : ℚ) / 2) ∈ (relMomentaSet L K).erase 0)) := fun h2 ↦
      hn <| Finset.mem_image.mpr ⟨⟨((2 * L - u.val : ℕ) : ℚ) / 2, h2.2⟩, Finset.mem_univ _, by
        have hlt : u.val < 2 * L := u.val_lt
        dsimp [φ_neg]
        rw [show 2 * (((2 * L - u.val : ℕ) : ℚ) / 2) = ((2 * L - u.val : ℕ) : ℚ) by ring,
          Nat.floor_natCast, show 2 * L - (2 * L - u.val) = u.val by omega, ZMod.natCast_zmod_val]⟩
    dsimp only [f]
    rw [dite_eq_right hnot1, dite_eq_right hnot2]
  have hsum_split : ∀ {M : Type} [AddCommMonoid M] (F : ZMod (2 * L) → M),
      (∀ u, u ∉ S_pos → u ∉ S_neg → F u = 0) →
      ∑ u : ZMod (2 * L), F u = ∑ k : Kset, F (φ_pos k) + ∑ k : Kset, F (φ_neg k) :=
    fun F hF ↦ by
      have hsub : ∑ u : ZMod (2 * L), F u = ∑ u ∈ S_pos ∪ S_neg, F u :=
        (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ by
          rw [Finset.mem_union, not_or] at hu; exact hF u hu.1 hu.2).symm
      rw [hsub, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h ↦ hφ_pos_inj h),
        Finset.sum_image (fun a _ b _ h ↦ hφ_neg_inj h)]
  -- Energy norm: `‖f‖ = √2 * ‖g‖`.
  have hnorm_f : ‖f‖ = Real.sqrt 2 * ‖g‖ := by
    have hsq : ‖f‖ ^ 2 = (Real.sqrt 2 * ‖g‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        PiLp.norm_sq_eq_of_L2, hsum_split (fun u ↦ ‖f.ofLp u‖ ^ 2)
          (fun u hp hn ↦ by rw [hf_zero u hp hn, norm_zero, sq, mul_zero])]
      simp_rw [hf_pos, hf_neg, norm_mul, hσ_abs, one_mul]
      ring
    exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity))
      (le_of_sq_le_sq hsq.ge (norm_nonneg f))
  -- Pointwise identity `(out j) = 2 * (H_{2L} f)(2 j)` for every `j ∈ targetIndexSet L K`.
  have hout_apply : ∀ j : {j // j ∈ targetIndexSet L K},
      out.ofLp j = 2 * (periodicHilbertTransform (2 * L) f).ofLp ((2 * j.1 : ℕ) : ZMod (2 * L)) :=
    fun j ↦ by
      have hj_bounds := (mem_targetIndexSet_iff hL K j.1).mp j.2
      have h2j_val : (((2 * j.1 : ℕ) : ZMod (2 * L))).val = 2 * j.1 :=
        ZMod.val_natCast_of_lt (by omega)
      have hk_ne_j : ∀ k : Kset, k.1 ≠ (j.1 : ℚ) := fun k heq ↦ by
        have hk := hfloor k
        rcases hk.1 with ⟨r, hr⟩
        have h2 : (Nat.floor (2 * k.1) : ℚ) = 2 * (j.1 : ℚ) := by linarith [hk.2.2]
        have hnat : Nat.floor (2 * k.1) = 2 * j.1 := by exact_mod_cast h2
        omega
      have hfilt_univ : Finset.univ.filter (fun k : Kset ↦ k.1 ≠ (j.1 : ℚ)) = Finset.univ := by
        ext k; simp [hk_ne_j k]
      have hH : (periodicHilbertTransform (2 * L) f).ofLp ((2 * j.1 : ℕ) : ZMod (2 * L)) =
          ∑ k : Kset, hilbertKernel (2 * L) (((2 * j.1 : ℕ) : ZMod (2 * L)) - φ_pos k) * g.ofLp k +
          ∑ k : Kset, (σ : ℂ) *
            hilbertKernel (2 * L) (((2 * j.1 : ℕ) : ZMod (2 * L)) - φ_neg k) * g.ofLp k := by
        rw [periodicHilbertTransform_def, WithLp.ofLp_toLp,
          hsum_split (fun u ↦ hilbertKernel (2 * L) (((2 * j.1 : ℕ) : ZMod (2 * L)) - u) * f.ofLp u)
            (fun u hp hn ↦ by rw [hf_zero u hp hn, mul_zero])]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
        · rw [hf_pos]
        · rw [hf_neg]; ring
      change ∑ k ∈ Finset.univ.filter (fun k : Kset ↦ k.1 ≠ (j.1 : ℚ)), _ = _
      rw [hfilt_univ, hH, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := hfloor k
      have hk_r : (k.1 : ℝ) = (Nat.floor (2 * k.1) : ℝ) / 2 := by
        have h := congrArg (Rat.cast (K := ℝ)) hk.2.2.symm
        simpa using h
      have hne_pos : φ_pos k ≠ ((2 * j.1 : ℕ) : ZMod (2 * L)) := fun heq ↦ by
        have hv := congrArg ZMod.val heq
        rw [hφ_pos_val, h2j_val] at hv
        rcases hk.1 with ⟨r, hr⟩; omega
      have hne_neg : φ_neg k ≠ ((2 * j.1 : ℕ) : ZMod (2 * L)) := fun heq ↦ by
        have hv := congrArg ZMod.val heq
        rw [hφ_neg_val, h2j_val] at hv
        rcases hk.1 with ⟨r, hr⟩; omega
      rw [hilbertKernel_sub_eq_real_cot (2 * L) hne_pos,
        hilbertKernel_sub_eq_real_cot (2 * L) hne_neg,
        h2j_val, hφ_pos_val, hφ_neg_val, Nat.cast_sub (by omega : Nat.floor (2 * k.1) ≤ 2 * L)]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      have harg_pos : Real.pi * (2 * (j.1 : ℝ) - (Nat.floor (2 * k.1) : ℝ)) / (2 * (L : ℝ)) =
          Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (L : ℝ) := by rw [hk_r]; ring
      have harg_neg :
          Real.pi * (2 * (j.1 : ℝ) - (2 * (L : ℝ) - (Nat.floor (2 * k.1) : ℝ))) / (2 * (L : ℝ)) +
            Real.pi = Real.pi * ((j.1 : ℝ) + (k.1 : ℝ)) / (L : ℝ) := by
        rw [hk_r]; field_simp [hL_r.ne']; ring
      rw [harg_pos, ← real_cot_add_pi (Real.pi * (2 * (j.1 : ℝ) -
        (2 * (L : ℝ) - (Nat.floor (2 * k.1) : ℝ))) / (2 * (L : ℝ))), harg_neg]
      have hk0 : 0 < (k.1 : ℝ) := by
        rw [hk_r]
        have hpos : 0 < Nat.floor (2 * k.1) := by rcases hk.1 with ⟨r, hr⟩; omega
        positivity
      have hkL : 2 * (k.1 : ℝ) < (L : ℝ) := by
        rw [hk_r, show 2 * ((Nat.floor (2 * k.1) : ℝ) / 2) = (Nat.floor (2 * k.1) : ℝ) by ring]
        exact_mod_cast (by omega : Nat.floor (2 * k.1) < L)
      have hj0 : 0 < (j.1 : ℝ) := by exact_mod_cast (by omega : 0 < j.1)
      have hjL : 2 * (j.1 : ℝ) < (L : ℝ) := by exact_mod_cast hj_bounds.2
      have hdiv2 : (2 : ℂ) * ((Real.pi / (2 * (L : ℝ)) : ℝ) : ℂ) =
          ((Real.pi / (L : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rcases hσ with rfl | rfl
      · simp only [↓reduceIte, singularKernelT_eq_cot_sub hL_pos hk0 hkL hj0 hjL (hk_ne_j k),
          Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]
        rw [← hdiv2]; ring
      · have hne1 : (1 : ℝ) ≠ -1 := by norm_num
        simp only [hne1, ↓reduceIte, singularKernelTPrime_eq_cot_add hL_pos hk0 hkL hj0 hjL
          (hk_ne_j k), Complex.ofReal_add, Complex.ofReal_one]
        rw [← hdiv2]; ring
  -- Bound `‖out‖ ≤ 2 * ‖H_{2L} f‖ ≤ 2 * π * ‖f‖ = 2 * √2 * π * ‖g‖`.
  have hle_H : ‖out‖ ≤ 2 * ‖periodicHilbertTransform (2 * L) f‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg _))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    have hinj : Set.InjOn
        (fun j : {j // j ∈ targetIndexSet L K} ↦ ((2 * j.1 : ℕ) : ZMod (2 * L)))
        (Finset.univ : Finset {j // j ∈ targetIndexSet L K}) := fun j₁ _ j₂ _ heq ↦ by
      have h1 := ((mem_targetIndexSet_iff hL K j₁.1).mp j₁.2).2
      have h2 := ((mem_targetIndexSet_iff hL K j₂.1).mp j₂.2).2
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact Subtype.ext (by omega)
    calc ∑ j : {j // j ∈ targetIndexSet L K}, ‖out.ofLp j‖ ^ 2
        = 2 ^ 2 * ∑ j : {j // j ∈ targetIndexSet L K},
            ‖(periodicHilbertTransform (2 * L) f).ofLp ((2 * j.1 : ℕ) : ZMod (2 * L))‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hout_apply j, norm_mul, mul_pow, Complex.norm_ofNat]
      _ = 2 ^ 2 * ∑ u ∈ Finset.univ.image
            (fun j : {j // j ∈ targetIndexSet L K} ↦ ((2 * j.1 : ℕ) : ZMod (2 * L))),
            ‖(periodicHilbertTransform (2 * L) f).ofLp u‖ ^ 2 := by rw [Finset.sum_image hinj]
      _ ≤ 2 ^ 2 * ∑ u : ZMod (2 * L),
            ‖(periodicHilbertTransform (2 * L) f).ofLp u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  calc ‖out‖ ≤ 2 * ‖periodicHilbertTransform (2 * L) f‖ := hle_H
    _ ≤ 2 * (Real.pi * ‖f‖) :=
        mul_le_mul_of_nonneg_left (norm_periodicHilbertTransform_apply_le (2 * L) f) (by norm_num)
    _ = 2 * Real.sqrt 2 * Real.pi * ‖g‖ := by rw [hnorm_f]; ring

private lemma sqrt_two_mul_pi_add_half_le :
    Real.sqrt 2 * Real.pi + 1 / 2 ≤ 2 * Real.sqrt 2 * Real.pi := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  nlinarith

/-- Vector-norm form of **Theorem A.1** for `T`. -/
theorem norm_singularOpT_apply_le {L : ℕ} (hL : 2 ≤ L) (K : ℤ)
    (g : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0}) :
    ‖singularOpT L K g‖ ≤ 2 * Real.sqrt 2 * Real.pi * ‖g‖ := by
  have heq : singularOpT L K g = WithLp.toLp 2 fun j : {j // j ∈ targetIndexSet L K} ↦
      ∑ k ∈ Finset.univ.filter
          (fun k : {k // k ∈ (relMomentaSet L K).erase 0} ↦ k.1 ≠ (j.1 : ℚ)),
        (if (-1 : ℝ) = -1 then singularKernelT L j.1 k.1 else singularKernelTPrime L j.1 k.1) *
          g.ofLp k := by
    ext j; simp [singularOpT_def]
  rw [heq]
  by_cases hK : Even K
  · exact (norm_evenK_bound hL hK (-1) (Or.inl rfl) g).trans
      (mul_le_mul_of_nonneg_right sqrt_two_mul_pi_add_half_le (norm_nonneg g))
  · exact norm_oddK_bound hL hK (-1) (Or.inl rfl) g

/-- Vector-norm form of **Theorem A.1** for `T'`. -/
theorem norm_singularOpTPrime_apply_le {L : ℕ} (hL : 2 ≤ L) (K : ℤ)
    (g : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0}) :
    ‖singularOpTPrime L K g‖ ≤ 2 * Real.sqrt 2 * Real.pi * ‖g‖ := by
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  have heq : singularOpTPrime L K g = WithLp.toLp 2 fun j : {j // j ∈ targetIndexSet L K} ↦
      ∑ k ∈ Finset.univ.filter
          (fun k : {k // k ∈ (relMomentaSet L K).erase 0} ↦ k.1 ≠ (j.1 : ℚ)),
        (if (1 : ℝ) = -1 then singularKernelT L j.1 k.1 else singularKernelTPrime L j.1 k.1) *
          g.ofLp k := by
    ext j; simp [singularOpTPrime_def, hne]
  rw [heq]
  by_cases hK : Even K
  · exact (norm_evenK_bound hL hK 1 (Or.inr rfl) g).trans
      (mul_le_mul_of_nonneg_right sqrt_two_mul_pi_add_half_le (norm_nonneg g))
  · exact norm_oddK_bound hL hK 1 (Or.inr rfl) g

/-- **Theorem A.1** for `T`: `‖T‖_{ℓ² → ℓ²} ≤ 2 √2 π` uniformly for all
`L ≥ 2` and `K ∈ ℤ`. -/
theorem norm_singularOpT_le {L : ℕ} (hL : 2 ≤ L) (K : ℤ) :
    ‖singularOpT L K‖ ≤ 2 * Real.sqrt 2 * Real.pi :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_singularOpT_apply_le hL K)

/-- **Theorem A.1** for `T'`: `‖T'‖_{ℓ² → ℓ²} ≤ 2 √2 π` uniformly for all
`L ≥ 2` and `K ∈ ℤ`. -/
theorem norm_singularOpTPrime_le {L : ℕ} (hL : 2 ≤ L) (K : ℤ) :
    ‖singularOpTPrime L K‖ ≤ 2 * Real.sqrt 2 * Real.pi :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_singularOpTPrime_apply_le hL K)

/-- **Theorem A.1** combined statement:
`‖T‖ ≤ 2 √2 π ∧ ‖T'‖ ≤ 2 √2 π` for all `L ≥ 2` and `K ∈ ℤ`. -/
theorem uniform_boundedness_singularOp {L : ℕ} (hL : 2 ≤ L) (K : ℤ) :
    ‖singularOpT L K‖ ≤ 2 * Real.sqrt 2 * Real.pi ∧
      ‖singularOpTPrime L K‖ ≤ 2 * Real.sqrt 2 * Real.pi :=
  ⟨norm_singularOpT_le hL K, norm_singularOpTPrime_le hL K⟩

/-- Squared-sum form of Theorem A.1 for `singularOpT` on `EuclideanSpace`. -/
theorem sum_norm_singularOpT_apply_sq_le {L : ℕ} (hL : 2 ≤ L) (K : ℤ)
    (g : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0}) :
    ∑ j : {j // j ∈ targetIndexSet L K}, ‖(singularOpT L K g).ofLp j‖ ^ 2 ≤
      (2 * Real.sqrt 2 * Real.pi) ^ 2 *
        ∑ k : {k // k ∈ (relMomentaSet L K).erase 0}, ‖g.ofLp k‖ ^ 2 := by
  have h := norm_singularOpT_apply_le hL K g
  have hsq : ‖singularOpT L K g‖ ^ 2 ≤ (2 * Real.sqrt 2 * Real.pi * ‖g‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (singularOpT L K g)]) h
  rwa [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2] at hsq

/-- Squared-sum form of Theorem A.1 for `singularOpTPrime` on `EuclideanSpace`. -/
theorem sum_norm_singularOpTPrime_apply_sq_le {L : ℕ} (hL : 2 ≤ L) (K : ℤ)
    (g : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0}) :
    ∑ j : {j // j ∈ targetIndexSet L K}, ‖(singularOpTPrime L K g).ofLp j‖ ^ 2 ≤
      (2 * Real.sqrt 2 * Real.pi) ^ 2 *
        ∑ k : {k // k ∈ (relMomentaSet L K).erase 0}, ‖g.ofLp k‖ ^ 2 := by
  have h := norm_singularOpTPrime_apply_le hL K g
  have hsq : ‖singularOpTPrime L K g‖ ^ 2 ≤ (2 * Real.sqrt 2 * Real.pi * ‖g‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (singularOpTPrime L K g)]) h
  rwa [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2] at hsq

private lemma sum_filter_subtype_eq_sum_erase {S : Finset ℚ} (a : ℚ) (F : ℚ → ℂ) :
    ∑ k ∈ Finset.univ.filter (fun k : {k // k ∈ S} ↦ k.1 ≠ a), F k.1 =
      ∑ k ∈ S.erase a, F k := by
  refine Finset.sum_bij (fun k _ ↦ k.1)
    (fun k hk ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hk).1⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Unbundled `Finset`-sum form of Theorem A.1 for `T` (`\eqref{eq:def_T_gen}`), for direct
application in Section 4. -/
theorem sum_norm_singularOpT_sq_le {L : ℕ} (hL : 2 ≤ L) (K : ℤ) (g : ℚ → ℂ) :
    ∑ j ∈ targetIndexSet L K,
      ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
        (((2 * Real.pi / (L : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) / (L : ℝ)) /
          (Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) -
            Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ) * g k‖ ^ 2 ≤
      (2 * Real.sqrt 2 * Real.pi) ^ 2 *
        ∑ k ∈ (relMomentaSet L K).erase 0, ‖g k‖ ^ 2 := by
  let gVec : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0} :=
    WithLp.toLp 2 fun k ↦ g k.1
  have h := sum_norm_singularOpT_apply_sq_le hL K gVec
  have hLHS :
      ∑ j : {j // j ∈ targetIndexSet L K}, ‖(singularOpT L K gVec).ofLp j‖ ^ 2 =
        ∑ j ∈ targetIndexSet L K,
          ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
            (((2 * Real.pi / (L : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) / (L : ℝ)) /
              (Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) -
                Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ) * g k‖ ^ 2 := by
    rw [← Finset.sum_coe_sort (targetIndexSet L K)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [singularOpT_apply]
    congr 2
    exact sum_filter_subtype_eq_sum_erase (j.1 : ℚ) fun k ↦ singularKernelT L j.1 k * g k
  have hRHS :
      ∑ k : {k // k ∈ (relMomentaSet L K).erase 0}, ‖gVec.ofLp k‖ ^ 2 =
        ∑ k ∈ (relMomentaSet L K).erase 0, ‖g k‖ ^ 2 := by
    rw [← Finset.sum_coe_sort ((relMomentaSet L K).erase 0)]
  rwa [hLHS, hRHS] at h

/-- Unbundled `Finset`-sum form of Theorem A.1 for `T'` (`\eqref{eq:def_T_prime_gen}`), for direct
application in Section 4. -/
theorem sum_norm_singularOpTPrime_sq_le {L : ℕ} (hL : 2 ≤ L) (K : ℤ) (g : ℚ → ℂ) :
    ∑ j ∈ targetIndexSet L K,
      ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
        (((2 * Real.pi / (L : ℝ)) * Real.sin (2 * Real.pi * (j : ℝ) / (L : ℝ)) /
          (Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) -
            Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ) * g k‖ ^ 2 ≤
      (2 * Real.sqrt 2 * Real.pi) ^ 2 *
        ∑ k ∈ (relMomentaSet L K).erase 0, ‖g k‖ ^ 2 := by
  let gVec : EuclideanSpace ℂ {k // k ∈ (relMomentaSet L K).erase 0} :=
    WithLp.toLp 2 fun k ↦ g k.1
  have h := sum_norm_singularOpTPrime_apply_sq_le hL K gVec
  have hLHS :
      ∑ j : {j // j ∈ targetIndexSet L K}, ‖(singularOpTPrime L K gVec).ofLp j‖ ^ 2 =
        ∑ j ∈ targetIndexSet L K,
          ‖∑ k ∈ ((relMomentaSet L K).erase 0).erase (j : ℚ),
            (((2 * Real.pi / (L : ℝ)) * Real.sin (2 * Real.pi * (j : ℝ) / (L : ℝ)) /
              (Real.cos (2 * Real.pi * (k : ℝ) / (L : ℝ)) -
                Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ) * g k‖ ^ 2 := by
    rw [← Finset.sum_coe_sort (targetIndexSet L K)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [singularOpTPrime_apply]
    congr 2
    exact sum_filter_subtype_eq_sum_erase (j.1 : ℚ) fun k ↦ singularKernelTPrime L j.1 k * g k
  have hRHS :
      ∑ k : {k // k ∈ (relMomentaSet L K).erase 0}, ‖gVec.ofLp k‖ ^ 2 =
        ∑ k ∈ (relMomentaSet L K).erase 0, ‖g k‖ ^ 2 := by
    rw [← Finset.sum_coe_sort ((relMomentaSet L K).erase 0)]
  rwa [hLHS, hRHS] at h

end UniformBoundedness

end Papers.arxiv_2610_17883
