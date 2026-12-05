module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Balk, "Extra Invariant in
   Magnetohydrodynamics of Planets and Stars", arXiv:2607.07654 (v1),
   https://arxiv.org/abs/2607.07654v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07654.ModifiedInvariant

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact Three-Wave Conservation of the Dimensionless Rossby Extra Invariant

This module formalizes the core three-wave conservation theorem of Section 2 of Alexander M.
Balk, *Extra Invariant in Magnetohydrodynamics of
Planets and Stars* (`arXiv:2607.07654v1`), proven under standard Lean axioms:

- `rossbyExtraKernel_threeWave`: the dimensionless arctangent kernel
  $\Phi(P, Q) = \arctan\frac{Q + \sqrt{3}\, P}{P^2 + Q^2} -
  \arctan\frac{Q - \sqrt{3}\, P}{P^2 + Q^2}$ is an exact three-wave
  invariant for $\Omega(P, Q) = P(P^2 + Q^2)/(1 + P^2 + Q^2)$.

## Source correspondence

- `adiabatic3.tex`:
  - `\label{Rossby}`, `\label{RossbyExtra}` (Section 2)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07654

/-! ### Trigonometric representation of `rossbyExtraKernel` -/

private noncomputable def rossbyCosNum (P Q : ℝ) : ℝ :=
  (P ^ 2 + Q ^ 2) ^ 2 + Q ^ 2 - 3 * P ^ 2

private noncomputable def rossbySinNum (P Q : ℝ) : ℝ :=
  2 * Real.sqrt 3 * P * (P ^ 2 + Q ^ 2)

private noncomputable def rossbyNormDen (P Q : ℝ) : ℝ :=
  let K := P ^ 2 + Q ^ 2
  let t₁ := (Q + Real.sqrt 3 * P) / K
  let t₂ := (-Q + Real.sqrt 3 * P) / K
  Real.sqrt (1 + t₁ ^ 2) * Real.sqrt (1 + t₂ ^ 2) * K ^ 2

private lemma rossbyNormDen_pos {P Q : ℝ} (hK : P ^ 2 + Q ^ 2 ≠ 0) :
    0 < rossbyNormDen P Q := by
  dsimp only [rossbyNormDen]
  positivity

private lemma sin_rossbyExtraKernel {P Q : ℝ} (hK : P ^ 2 + Q ^ 2 ≠ 0) :
    Real.sin (rossbyExtraKernel P Q) = rossbySinNum P Q / rossbyNormDen P Q := by
  have hsub : -((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) =
      (-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) := by ring
  rw [rossbyExtraKernel_apply, sub_eq_add_neg, ← Real.arctan_neg, hsub,
    Real.sin_add, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan]
  dsimp only [rossbySinNum, rossbyNormDen]
  have hr1 : Real.sqrt (1 + ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2) ≠ 0 := by positivity
  have hr2 : Real.sqrt (1 + ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2) ≠ 0 := by positivity
  field_simp [hK, hr1, hr2]
  ring

private lemma cos_rossbyExtraKernel {P Q : ℝ} (hK : P ^ 2 + Q ^ 2 ≠ 0) :
    Real.cos (rossbyExtraKernel P Q) = rossbyCosNum P Q / rossbyNormDen P Q := by
  have hsub : -((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) =
      (-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2) := by ring
  rw [rossbyExtraKernel_apply, sub_eq_add_neg, ← Real.arctan_neg, hsub,
    Real.cos_add, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan]
  dsimp only [rossbyCosNum, rossbyNormDen]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr1 : Real.sqrt (1 + ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2) ≠ 0 := by positivity
  have hr2 : Real.sqrt (1 + ((-Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2)) ^ 2) ≠ 0 := by positivity
  field_simp [hK, hr1, hr2]
  linear_combination -P ^ 2 * hs3

private lemma rossbyExtraKernel_bounds (P Q : ℝ) :
    -Real.pi < rossbyExtraKernel P Q ∧ rossbyExtraKernel P Q < Real.pi := by
  rw [rossbyExtraKernel_apply]
  have h1 := Real.neg_pi_div_two_lt_arctan ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2))
  have h2 := Real.arctan_lt_pi_div_two ((Q + Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2))
  have h3 := Real.neg_pi_div_two_lt_arctan ((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2))
  have h4 := Real.arctan_lt_pi_div_two ((Q - Real.sqrt 3 * P) / (P ^ 2 + Q ^ 2))
  exact ⟨by linarith, by linarith⟩

private lemma rossbyExtraKernel_pos_range {P : ℝ} (Q : ℝ) (hP : 0 < P) :
    0 < rossbyExtraKernel P Q ∧ rossbyExtraKernel P Q < Real.pi := by
  have hK : P ^ 2 + Q ^ 2 ≠ 0 := by positivity
  have hb := rossbyExtraKernel_bounds P Q
  refine ⟨?_, hb.2⟩
  by_contra hle
  push Not at hle
  have hsin_nonpos : Real.sin (rossbyExtraKernel P Q) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (le_of_lt hb.1)
  have hsin_pos : 0 < Real.sin (rossbyExtraKernel P Q) := by
    rw [sin_rossbyExtraKernel hK]
    have hnum : 0 < rossbySinNum P Q := by dsimp only [rossbySinNum]; positivity
    exact div_pos hnum (rossbyNormDen_pos hK)
  linarith

/-! ### Resonance polynomial and phase-addition identities -/

private def rossbyResPoly (P₂ P₃ Q₂ Q₃ : ℝ) : ℝ :=
  let P₁ := P₂ + P₃
  let Q₁ := Q₂ + Q₃
  let K₁ := P₁ ^ 2 + Q₁ ^ 2
  let K₂ := P₂ ^ 2 + Q₂ ^ 2
  let K₃ := P₃ ^ 2 + Q₃ ^ 2
  P₁ * (1 + K₂) * (1 + K₃) - P₂ * (1 + K₁) * (1 + K₃) - P₃ * (1 + K₁) * (1 + K₂)

private lemma rossbyFreq_res_iff {P₂ P₃ Q₂ Q₃ : ℝ} :
    rossbyFreq (P₂ + P₃) (Q₂ + Q₃) = rossbyFreq P₂ Q₂ + rossbyFreq P₃ Q₃ ↔
      rossbyResPoly P₂ P₃ Q₂ Q₃ = 0 := by
  rw [rossbyFreq_apply, rossbyFreq_apply, rossbyFreq_apply]
  dsimp only [rossbyResPoly]
  have hd1 : 1 + (P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + P₂ ^ 2 + Q₂ ^ 2 ≠ 0 := by positivity
  have hd3 : 1 + P₃ ^ 2 + Q₃ ^ 2 ≠ 0 := by positivity
  rw [div_add_div _ _ hd2 hd3, div_eq_div_iff hd1 (mul_ne_zero hd2 hd3)]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

private lemma sin_rossbyExtraKernel_diff_eq_zero {P₂ P₃ Q₂ Q₃ : ℝ}
    (hP₂ : 0 < P₂) (hP₃ : 0 < P₃) (hres : rossbyResPoly P₂ P₃ Q₂ Q₃ = 0) :
    Real.sin (rossbyExtraKernel (P₂ + P₃) (Q₂ + Q₃) -
      (rossbyExtraKernel P₂ Q₂ + rossbyExtraKernel P₃ Q₃)) = 0 := by
  have hP₁ : 0 < P₂ + P₃ := by linarith
  have hK₁ : (P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2 ≠ 0 := by positivity
  have hK₂ : P₂ ^ 2 + Q₂ ^ 2 ≠ 0 := by positivity
  have hK₃ : P₃ ^ 2 + Q₃ ^ 2 ≠ 0 := by positivity
  have hS₁ : rossbyNormDen (P₂ + P₃) (Q₂ + Q₃) ≠ 0 := (rossbyNormDen_pos hK₁).ne'
  have hS₂ : rossbyNormDen P₂ Q₂ ≠ 0 := (rossbyNormDen_pos hK₂).ne'
  have hS₃ : rossbyNormDen P₃ Q₃ ≠ 0 := (rossbyNormDen_pos hK₃).ne'
  rw [Real.sin_sub, Real.sin_add, Real.cos_add,
    sin_rossbyExtraKernel hK₁, cos_rossbyExtraKernel hK₁,
    sin_rossbyExtraKernel hK₂, cos_rossbyExtraKernel hK₂,
    sin_rossbyExtraKernel hK₃, cos_rossbyExtraKernel hK₃]
  field_simp [hS₁, hS₂, hS₃]
  dsimp only [rossbySinNum, rossbyCosNum]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let q_im : ℝ :=
    P₂ ^ 4 * P₃ ^ 2 + 2 * P₂ ^ 3 * P₃ ^ 3 + P₂ ^ 2 * P₃ ^ 4 +
    2 * P₂ ^ 2 * P₃ ^ 2 * Q₂ ^ 2 + 2 * P₂ * P₃ ^ 3 * Q₂ ^ 2 + P₃ ^ 4 * Q₂ ^ 2 +
    P₃ ^ 2 * Q₂ ^ 4 + 4 * P₃ ^ 2 * Q₂ ^ 2 +
    Q₃ ^ 4 * (P₂ ^ 2 + Q₂ ^ 2) + Q₃ ^ 3 * (2 * P₂ ^ 2 * Q₂ + 2 * Q₂ ^ 3) +
    Q₃ ^ 2 * (P₂ ^ 4 + 2 * P₂ ^ 3 * P₃ + 2 * P₂ ^ 2 * P₃ ^ 2 + 2 * P₂ ^ 2 * Q₂ ^ 2 +
      4 * P₂ ^ 2 + 2 * P₂ * P₃ * Q₂ ^ 2 + 2 * P₃ ^ 2 * Q₂ ^ 2 + Q₂ ^ 4) +
    Q₃ * (2 * P₂ ^ 2 * P₃ ^ 2 * Q₂ - 8 * P₂ * P₃ * Q₂ + 2 * P₃ ^ 2 * Q₂ ^ 3)
  have hres' : (P₂ + P₃) * (1 + (P₂ ^ 2 + Q₂ ^ 2)) * (1 + (P₃ ^ 2 + Q₃ ^ 2)) -
      P₂ * (1 + ((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2)) * (1 + (P₃ ^ 2 + Q₃ ^ 2)) -
      P₃ * (1 + ((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2)) * (1 + (P₂ ^ 2 + Q₂ ^ 2)) = 0 := hres
  have h1 : (2 * Real.sqrt 3 * (P₂ + P₃) * ((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2)) *
        (((P₂ ^ 2 + Q₂ ^ 2) ^ 2 + Q₂ ^ 2 - 3 * P₂ ^ 2) *
          ((P₃ ^ 2 + Q₃ ^ 2) ^ 2 + Q₃ ^ 2 - 3 * P₃ ^ 2) -
        (2 * Real.sqrt 3 * P₂ * (P₂ ^ 2 + Q₂ ^ 2)) *
          (2 * Real.sqrt 3 * P₃ * (P₃ ^ 2 + Q₃ ^ 2))) -
      ((2 * Real.sqrt 3 * P₂ * (P₂ ^ 2 + Q₂ ^ 2)) *
          ((P₃ ^ 2 + Q₃ ^ 2) ^ 2 + Q₃ ^ 2 - 3 * P₃ ^ 2) +
        ((P₂ ^ 2 + Q₂ ^ 2) ^ 2 + Q₂ ^ 2 - 3 * P₂ ^ 2) *
          (2 * Real.sqrt 3 * P₃ * (P₃ ^ 2 + Q₃ ^ 2))) *
        (((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2) ^ 2 + (Q₂ + Q₃) ^ 2 - 3 * (P₂ + P₃) ^ 2) =
      2 * Real.sqrt 3 * q_im *
        ((P₂ + P₃) * (1 + (P₂ ^ 2 + Q₂ ^ 2)) * (1 + (P₃ ^ 2 + Q₃ ^ 2)) -
          P₂ * (1 + ((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2)) * (1 + (P₃ ^ 2 + Q₃ ^ 2)) -
          P₃ * (1 + ((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2)) * (1 + (P₂ ^ 2 + Q₂ ^ 2))) := by
    dsimp only [q_im]
    linear_combination
      -(8 * Real.sqrt 3 * (P₂ + P₃) * ((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2) *
          P₂ * (P₂ ^ 2 + Q₂ ^ 2) * P₃ * (P₃ ^ 2 + Q₃ ^ 2)) * hs3
  have h0 : (2 * Real.sqrt 3 * (P₂ + P₃) * ((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2)) *
        (((P₂ ^ 2 + Q₂ ^ 2) ^ 2 + Q₂ ^ 2 - 3 * P₂ ^ 2) *
          ((P₃ ^ 2 + Q₃ ^ 2) ^ 2 + Q₃ ^ 2 - 3 * P₃ ^ 2) -
        (2 * Real.sqrt 3 * P₂ * (P₂ ^ 2 + Q₂ ^ 2)) *
          (2 * Real.sqrt 3 * P₃ * (P₃ ^ 2 + Q₃ ^ 2))) -
      (((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2) ^ 2 + (Q₂ + Q₃) ^ 2 - 3 * (P₂ + P₃) ^ 2) *
        (((P₃ ^ 2 + Q₃ ^ 2) ^ 2 + Q₃ ^ 2 - 3 * P₃ ^ 2) *
          (2 * Real.sqrt 3 * P₂ * (P₂ ^ 2 + Q₂ ^ 2)) +
        ((P₂ ^ 2 + Q₂ ^ 2) ^ 2 + Q₂ ^ 2 - 3 * P₂ ^ 2) *
          (2 * Real.sqrt 3 * P₃ * (P₃ ^ 2 + Q₃ ^ 2))) =
      2 * Real.sqrt 3 * q_im *
        ((P₂ + P₃) * (1 + (P₂ ^ 2 + Q₂ ^ 2)) * (1 + (P₃ ^ 2 + Q₃ ^ 2)) -
          P₂ * (1 + ((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2)) * (1 + (P₃ ^ 2 + Q₃ ^ 2)) -
          P₃ * (1 + ((P₂ + P₃) ^ 2 + (Q₂ + Q₃) ^ 2)) * (1 + (P₂ ^ 2 + Q₂ ^ 2))) := by
    rw [← h1]
    ring
  rw [h0, hres', mul_zero]
  ring

private lemma sin_rossbyExtraKernel_sum_pos {P₂ P₃ Q₂ Q₃ : ℝ}
    (hP₂ : 0 < P₂) (hP₃ : 0 < P₃) (hres : rossbyResPoly P₂ P₃ Q₂ Q₃ = 0) :
    0 < Real.sin (rossbyExtraKernel P₂ Q₂ + rossbyExtraKernel P₃ Q₃) := by
  have hK₂ : P₂ ^ 2 + Q₂ ^ 2 ≠ 0 := by positivity
  have hK₃ : P₃ ^ 2 + Q₃ ^ 2 ≠ 0 := by positivity
  rw [Real.sin_add, sin_rossbyExtraKernel hK₂, cos_rossbyExtraKernel hK₂,
    sin_rossbyExtraKernel hK₃, cos_rossbyExtraKernel hK₃]
  have hden : 0 < rossbyNormDen P₂ Q₂ * rossbyNormDen P₃ Q₃ :=
    mul_pos (rossbyNormDen_pos hK₂) (rossbyNormDen_pos hK₃)
  have hnum_eq : rossbySinNum P₂ Q₂ / rossbyNormDen P₂ Q₂ *
        (rossbyCosNum P₃ Q₃ / rossbyNormDen P₃ Q₃) +
      rossbyCosNum P₂ Q₂ / rossbyNormDen P₂ Q₂ *
        (rossbySinNum P₃ Q₃ / rossbyNormDen P₃ Q₃) =
      (rossbySinNum P₂ Q₂ * rossbyCosNum P₃ Q₃ +
        rossbyCosNum P₂ Q₂ * rossbySinNum P₃ Q₃) /
        (rossbyNormDen P₂ Q₂ * rossbyNormDen P₃ Q₃) := by
    ring
  rw [hnum_eq]
  refine div_pos ?_ hden
  let P₁ : ℝ := P₂ + P₃
  let Q₁ : ℝ := Q₂ + Q₃
  let K₁ : ℝ := P₁ ^ 2 + Q₁ ^ 2
  let K₂ : ℝ := P₂ ^ 2 + Q₂ ^ 2
  let K₃ : ℝ := P₃ ^ 2 + Q₃ ^ 2
  let W : ℝ := P₃ * Q₂ - P₂ * Q₃
  let N : ℝ := P₂ * K₂ * (K₃ ^ 2 + Q₃ ^ 2 - 3 * P₃ ^ 2) +
    P₃ * K₃ * (K₂ ^ 2 + Q₂ ^ 2 - 3 * P₂ ^ 2)
  have hfac : rossbySinNum P₂ Q₂ * rossbyCosNum P₃ Q₃ +
      rossbyCosNum P₂ Q₂ * rossbySinNum P₃ Q₃ = 2 * Real.sqrt 3 * N := by
    dsimp only [rossbySinNum, rossbyCosNum, N, K₂, K₃]
    ring
  rw [hfac]
  have hid : P₁ ^ 3 * N =
      K₁ * ((W ^ 2 + P₂ * P₃ * K₁) ^ 2 + ((P₂ - P₃) * W - 2 * P₂ * P₃ * Q₁) ^ 2) +
      P₁ ^ 2 * (P₂ * K₃ + P₃ * K₂) * rossbyResPoly P₂ P₃ Q₂ Q₃ := by
    dsimp only [P₁, Q₁, K₁, K₂, K₃, W, N, rossbyResPoly]
    ring
  rw [hres, mul_zero, add_zero] at hid
  have hP₁ : 0 < P₁ := by dsimp only [P₁]; positivity
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hterm1 : 0 < W ^ 2 + P₂ * P₃ * K₁ := by positivity
  have hprod_pos : 0 < P₁ ^ 3 * N := by rw [hid]; positivity
  have hN_pos : 0 < N := pos_of_mul_pos_right hprod_pos (by positivity)
  positivity

private lemma rossbyExtraKernel_add_of_pos {P₂ P₃ Q₂ Q₃ : ℝ}
    (hP₂ : 0 < P₂) (hP₃ : 0 < P₃)
    (hω : rossbyFreq (P₂ + P₃) (Q₂ + Q₃) = rossbyFreq P₂ Q₂ + rossbyFreq P₃ Q₃) :
    rossbyExtraKernel (P₂ + P₃) (Q₂ + Q₃) =
      rossbyExtraKernel P₂ Q₂ + rossbyExtraKernel P₃ Q₃ := by
  have hres := rossbyFreq_res_iff.1 hω
  have hsin := sin_rossbyExtraKernel_diff_eq_zero hP₂ hP₃ hres
  have hsin_sum := sin_rossbyExtraKernel_sum_pos hP₂ hP₃ hres
  have hb₁ := rossbyExtraKernel_pos_range (Q₂ + Q₃) (by linarith : 0 < P₂ + P₃)
  have hb₂ := rossbyExtraKernel_pos_range Q₂ hP₂
  have hb₃ := rossbyExtraKernel_pos_range Q₃ hP₃
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨n, hn⟩ := hsin
  have hn_gt : (-2 : ℤ) < n := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_neg, Int.cast_ofNat]
    nlinarith [Real.pi_pos]
  have hn_lt : n < (1 : ℤ) := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_one]
    nlinarith [Real.pi_pos]
  have hn_cases : n = -1 ∨ n = 0 := by omega
  rcases hn_cases with rfl | rfl
  · exfalso
    have hsum : rossbyExtraKernel P₂ Q₂ + rossbyExtraKernel P₃ Q₃ =
        rossbyExtraKernel (P₂ + P₃) (Q₂ + Q₃) + Real.pi := by
      push_cast at hn
      linarith
    have hsin_neg : Real.sin (rossbyExtraKernel P₂ Q₂ + rossbyExtraKernel P₃ Q₃) < 0 := by
      rw [hsum, Real.sin_add_pi, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi hb₁.1 hb₁.2
    linarith
  · simp only [Int.cast_zero, zero_mul] at hn
    linarith

private lemma rossbyFreq_neg_fst' (P Q : ℝ) : rossbyFreq (-P) Q = -rossbyFreq P Q := by
  rw [rossbyFreq_apply, rossbyFreq_apply]
  have hnum : -P * ((-P) ^ 2 + Q ^ 2) = -(P * (P ^ 2 + Q ^ 2)) := by ring
  have hden : 1 + (-P) ^ 2 + Q ^ 2 = 1 + P ^ 2 + Q ^ 2 := by ring
  rw [hnum, hden, neg_div]

private lemma rossbyFreq_neg_snd' (P Q : ℝ) : rossbyFreq P (-Q) = rossbyFreq P Q := by
  rw [rossbyFreq_apply, rossbyFreq_apply]
  have hsq : (-Q) ^ 2 = Q ^ 2 := by ring
  rw [hsq]

private lemma rossbyFreq_zero_fst (Q : ℝ) : rossbyFreq 0 Q = 0 := by
  rw [rossbyFreq_apply]; ring

private lemma rossbyExtraKernel_zero_fst (Q : ℝ) : rossbyExtraKernel 0 Q = 0 := by
  rw [rossbyExtraKernel_apply]; ring

private lemma rossbyFreq_eq_imp_sq_eq {P Q₁ Q₂ : ℝ} (hP : P ≠ 0)
    (hω : rossbyFreq P Q₁ = rossbyFreq P Q₂) : Q₁ ^ 2 = Q₂ ^ 2 := by
  rw [rossbyFreq_apply, rossbyFreq_apply] at hω
  have hd1 : 1 + P ^ 2 + Q₁ ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + P ^ 2 + Q₂ ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hd1 hd2] at hω
  have hid : P * (Q₁ ^ 2 - Q₂ ^ 2) =
      P * (P ^ 2 + Q₁ ^ 2) * (1 + P ^ 2 + Q₂ ^ 2) -
        P * (P ^ 2 + Q₂ ^ 2) * (1 + P ^ 2 + Q₁ ^ 2) := by ring
  have hzero : P * (Q₁ ^ 2 - Q₂ ^ 2) = 0 := by linarith
  have hsq0 : Q₁ ^ 2 - Q₂ ^ 2 = 0 := (mul_eq_zero.1 hzero).resolve_left hP
  linarith

private lemma rossbyExtraKernel_add_of_p1_pos {P₂ P₃ Q₂ Q₃ : ℝ}
    (hP₂ : P₂ ≠ 0) (hP₃ : P₃ ≠ 0) (hP₁ : 0 < P₂ + P₃)
    (hω : rossbyFreq (P₂ + P₃) (Q₂ + Q₃) = rossbyFreq P₂ Q₂ + rossbyFreq P₃ Q₃) :
    rossbyExtraKernel (P₂ + P₃) (Q₂ + Q₃) =
      rossbyExtraKernel P₂ Q₂ + rossbyExtraKernel P₃ Q₃ := by
  rcases lt_or_gt_of_ne hP₂ with hP₂_neg | hP₂_pos
  · have hω' : rossbyFreq ((P₂ + P₃) + -P₂) ((Q₂ + Q₃) + -Q₂) =
        rossbyFreq (P₂ + P₃) (Q₂ + Q₃) + rossbyFreq (-P₂) (-Q₂) := by
      have hp : (P₂ + P₃) + -P₂ = P₃ := by ring
      have hq : (Q₂ + Q₃) + -Q₂ = Q₃ := by ring
      rw [hp, hq, rossbyFreq_neg_fst', rossbyFreq_neg_snd']; linarith
    have hadd := rossbyExtraKernel_add_of_pos hP₁ (neg_pos.2 hP₂_neg) hω'
    have hp : (P₂ + P₃) + -P₂ = P₃ := by ring
    have hq : (Q₂ + Q₃) + -Q₂ = Q₃ := by ring
    rw [hp, hq, rossbyExtraKernel_neg_fst, rossbyExtraKernel_neg_snd] at hadd
    linarith
  · rcases lt_or_gt_of_ne hP₃ with hP₃_neg | hP₃_pos
    · have hω' : rossbyFreq ((P₂ + P₃) + -P₃) ((Q₂ + Q₃) + -Q₃) =
          rossbyFreq (P₂ + P₃) (Q₂ + Q₃) + rossbyFreq (-P₃) (-Q₃) := by
        have hp : (P₂ + P₃) + -P₃ = P₂ := by ring
        have hq : (Q₂ + Q₃) + -Q₃ = Q₂ := by ring
        rw [hp, hq, rossbyFreq_neg_fst', rossbyFreq_neg_snd']; linarith
      have hadd := rossbyExtraKernel_add_of_pos hP₁ (neg_pos.2 hP₃_neg) hω'
      have hp : (P₂ + P₃) + -P₃ = P₂ := by ring
      have hq : (Q₂ + Q₃) + -Q₃ = Q₂ := by ring
      rw [hp, hq, rossbyExtraKernel_neg_fst, rossbyExtraKernel_neg_snd] at hadd
      linarith
    · exact rossbyExtraKernel_add_of_pos hP₂_pos hP₃_pos hω

/-- Main theorem of Section 2: the dimensionless kernel $\Phi(P, Q)$ is
an exact three-wave invariant for the Rossby-type dispersion relation
$\Omega(P, Q) = P(P^2 + Q^2)/(1 + P^2 + Q^2)$. -/
theorem rossbyExtraKernel_threeWave :
    isThreeWaveInvariant (fun k ↦ rossbyFreq k.1 k.2) (fun k ↦ rossbyExtraKernel k.1 k.2) := by
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ ⟨hk, hω⟩
  dsimp only at hω ⊢
  have hp1 : k₁.1 = k₂.1 + k₃.1 := congrArg Prod.fst hk
  have hq1 : k₁.2 = k₂.2 + k₃.2 := congrArg Prod.snd hk
  rw [hp1, hq1] at hω ⊢
  by_cases hP₂ : k₂.1 = 0
  · have hQ₂ : k₂.2 ≠ 0 := fun h0 ↦ hk₂ (Prod.ext hP₂ h0)
    rw [hP₂, zero_add] at hω ⊢
    rw [rossbyFreq_zero_fst, zero_add] at hω
    rw [rossbyExtraKernel_zero_fst, zero_add]
    by_cases hP₃ : k₃.1 = 0
    · rw [hP₃, rossbyExtraKernel_zero_fst, rossbyExtraKernel_zero_fst]
    · have hsq := rossbyFreq_eq_imp_sq_eq hP₃ hω
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with heq | hneg
      · exfalso; apply hQ₂; linarith
      · rw [hneg, rossbyExtraKernel_neg_snd]
  · by_cases hP₃ : k₃.1 = 0
    · have hQ₃ : k₃.2 ≠ 0 := fun h0 ↦ hk₃ (Prod.ext hP₃ h0)
      rw [hP₃, add_zero] at hω ⊢
      rw [rossbyFreq_zero_fst, add_zero] at hω
      rw [rossbyExtraKernel_zero_fst, add_zero]
      have hsq := rossbyFreq_eq_imp_sq_eq hP₂ hω
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with heq | hneg
      · exfalso; apply hQ₃; linarith
      · rw [hneg, rossbyExtraKernel_neg_snd]
    · by_cases hP₁ : k₂.1 + k₃.1 = 0
      · have hP₃_eq : k₃.1 = -k₂.1 := by linarith
        have hQ₁ : k₂.2 + k₃.2 ≠ 0 := fun h0 ↦ hk₁ (Prod.ext (hp1.trans hP₁) (hq1.trans h0))
        rw [hP₁, hP₃_eq] at hω ⊢
        rw [rossbyFreq_zero_fst, rossbyFreq_neg_fst'] at hω
        have hsq := rossbyFreq_eq_imp_sq_eq hP₂
          (by linarith : rossbyFreq k₂.1 k₂.2 = rossbyFreq k₂.1 k₃.2)
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with heq | hneg
        · rw [heq, rossbyExtraKernel_zero_fst, rossbyExtraKernel_neg_fst]; ring
        · exfalso; apply hQ₁; linarith
      · rcases lt_or_gt_of_ne hP₁ with hP₁_neg | hP₁_pos
        · have hω' : rossbyFreq (-k₂.1 + -k₃.1) (-k₂.2 + -k₃.2) =
              rossbyFreq (-k₂.1) (-k₂.2) + rossbyFreq (-k₃.1) (-k₃.2) := by
            have hp : -k₂.1 + -k₃.1 = -(k₂.1 + k₃.1) := by ring
            have hq : -k₂.2 + -k₃.2 = -(k₂.2 + k₃.2) := by ring
            rw [hp, hq, rossbyFreq_neg_fst', rossbyFreq_neg_snd',
              rossbyFreq_neg_fst', rossbyFreq_neg_snd',
              rossbyFreq_neg_fst', rossbyFreq_neg_snd']
            linarith
          have hadd := rossbyExtraKernel_add_of_p1_pos (neg_ne_zero.2 hP₂)
            (neg_ne_zero.2 hP₃) (by linarith) hω'
          have hp : -k₂.1 + -k₃.1 = -(k₂.1 + k₃.1) := by ring
          have hq : -k₂.2 + -k₃.2 = -(k₂.2 + k₃.2) := by ring
          rw [hp, hq, rossbyExtraKernel_neg_fst, rossbyExtraKernel_neg_snd,
            rossbyExtraKernel_neg_fst, rossbyExtraKernel_neg_snd,
            rossbyExtraKernel_neg_fst, rossbyExtraKernel_neg_snd] at hadd
          linarith
        · exact rossbyExtraKernel_add_of_p1_pos hP₂ hP₃ hP₁_pos hω

end Papers.arxiv_2607_07654
