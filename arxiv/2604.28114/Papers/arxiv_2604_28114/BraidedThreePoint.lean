module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28114.CylindricalBV
public import Papers.arxiv_2604_28114.HPTContractions

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Braided Cylindrical 3-Point Tree-Level Correlation Function

Formalization of the 3-point braided BV correlator from Section 3.2 of `arXiv:2604.28114v1`,
using standard Lean axioms:

1. **Triple-Bessel permutation & sign symmetries**: `cylTripleBessel_perm`,
   `cylTripleBessel_neg_all`, `cylTripleBessel_rev_negFlip`, and `cylFeynmanProp_ne_zero`.
2. **Braided 3-point correlation function (`\label{C3Tree}`, `\label{C3TreeTypical}`,
   `\label{C3TreeTypicalResult2}`)**: `braidedC3Coeff`, HPT Wick contraction identity
   `braidedC3Coeff_eq_hpt_contraction`, triangle closed form `braidedC3Coeff_of_triangle`,
   outside-triangle vanishing `braidedC3Coeff_eq_zero_of_lt`, braided swap/cyclic symmetries
   (`braidedC3Coeff_swap₁₂`, `braidedC3Coeff_swap₂₃`, `braidedC3Coeff_cyclic`), and `λ = 0`
   `S₃` invariance `braidedC3Coeff_zero_param`.
3. **Erratum 5** (`erratum_braidedC3_phase_sign`) refuting the `+i λ/2` phase sign in L742.
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set
open scoped BigOperators Real

namespace Papers.arxiv_2604_28114

/-! ### 1. Triple-Bessel permutation & sign symmetries, 3-point correlator, and Erratum 5 -/

private lemma neg_one_zpow_three {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0) :
    (-1 : ℝ) ^ l₁ * (-1 : ℝ) ^ l₂ * (-1 : ℝ) ^ l₃ = 1 := by
  rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), hl, zpow_zero]

/-- Full `S₃` permutation invariance of `cylTripleBessel`. -/
theorem cylTripleBessel_perm (σ : Equiv.Perm (Fin 3)) (l : Fin 3 → ℤ) (a : Fin 3 → ℝ) :
    cylTripleBessel (l (σ 0)) (l (σ 1)) (l (σ 2)) (a (σ 0)) (a (σ 1)) (a (σ 2)) =
      cylTripleBessel (l 0) (l 1) (l 2) (a 0) (a 1) (a 2) := by
  simp only [cylTripleBessel_def, Real.tripleBesselIntegral_def]
  congr 1; ext R
  simp only [Real.tripleBesselPartial_def, Real.tripleBesselIntegrand_apply]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hprod :
      (∏ i : Fin 3, Real.besselJ (l (σ i)) (a (σ i) * r)) =
        ∏ i : Fin 3, Real.besselJ (l i) (a i * r) :=
    Fintype.prod_equiv σ (fun i ↦ Real.besselJ (l (σ i)) (a (σ i) * r))
      (fun i ↦ Real.besselJ (l i) (a i * r)) (fun _ ↦ rfl)
  simp only [Fin.prod_univ_three] at hprod
  linear_combination r * hprod

/-- Simultaneous negation of all three integer orders preserves `cylTripleBessel` when
`l₁ + l₂ + l₃ = 0`. -/
theorem cylTripleBessel_neg_all {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0) (a₁ a₂ a₃ : ℝ) :
    cylTripleBessel (-l₁) (-l₂) (-l₃) a₁ a₂ a₃ = cylTripleBessel l₁ l₂ l₃ a₁ a₂ a₃ := by
  simp only [cylTripleBessel_def, Real.tripleBesselIntegral_def]
  congr 1; ext R
  simp only [Real.tripleBesselPartial_def, Real.tripleBesselIntegrand_apply,
    Real.besselJ_neg_int]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have h1 := neg_one_zpow_three hl
  calc r * ((-1 : ℝ) ^ l₁ * Real.besselJ l₁ (a₁ * r)) *
        ((-1 : ℝ) ^ l₂ * Real.besselJ l₂ (a₂ * r)) *
        ((-1 : ℝ) ^ l₃ * Real.besselJ l₃ (a₃ * r))
      = ((-1 : ℝ) ^ l₁ * (-1 : ℝ) ^ l₂ * (-1 : ℝ) ^ l₃) *
          (r * Real.besselJ l₁ (a₁ * r) * Real.besselJ l₂ (a₂ * r) *
            Real.besselJ l₃ (a₃ * r)) := by ring
    _ = _ := by rw [h1, one_mul]

/-- Reversal and dualization invariance of `cylTripleBessel` under `p₁.l + p₂.l + p₃.l = 0`. -/
theorem cylTripleBessel_rev_negFlip {p₁ p₂ p₃ : CylMomentum} (hl : p₁.l + p₂.l + p₃.l = 0) :
    cylTripleBessel p₃.negFlip.l p₂.negFlip.l p₁.negFlip.l
        p₃.negFlip.α p₂.negFlip.α p₁.negFlip.α =
      cylTripleBessel p₁.l p₂.l p₃.l p₁.α p₂.α p₃.α := by
  simp only [CylMomentum.negFlip_l, CylMomentum.negFlip_α]
  rw [cylTripleBessel_neg_all (by omega : p₃.l + p₂.l + p₁.l = 0),
    cylTripleBessel_swap₁₂, cylTripleBessel_cycle, cylTripleBessel_cycle]

/-- Braided 3-point tree-level 1PI correlation coefficient `\label{C3TreeTypical}` (repaired phase
`-i (braidPhase3 lam p₁ p₂ p₃)` matching `\label{C3TreeTypicalResult2}` L796 and L737–740). -/
def braidedC3Coeff (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ : CylMomentum) : ℂ :=
  if p₁.l + p₂.l + p₃.l = 0 then
    (-Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
      cylFeynmanProp m eps heps p₃ *
      Complex.exp (-Complex.I * (braidPhase3 lam p₁ p₂ p₃ : ℂ)) *
      (cylTripleBessel p₁.l p₂.l p₃.l p₁.α p₂.α p₃.α : ℂ)
  else 0

theorem braidedC3Coeff_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ : CylMomentum) :
    braidedC3Coeff lam g m eps heps hbar p₁ p₂ p₃ =
      if p₁.l + p₂.l + p₃.l = 0 then
        (-Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
          cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
          cylFeynmanProp m eps heps p₃ *
          Complex.exp (-Complex.I * (braidPhase3 lam p₁ p₂ p₃ : ℂ)) *
          (cylTripleBessel p₁.l p₂.l p₃.l p₁.α p₂.α p₃.α : ℂ)
      else 0 := by rfl

@[simp] theorem braidedC3Coeff_of_sum_zero (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p₁ p₂ p₃ : CylMomentum} (hl : p₁.l + p₂.l + p₃.l = 0) :
    braidedC3Coeff lam g m eps heps hbar p₁ p₂ p₃ =
      (-Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
        cylFeynmanProp m eps heps p₃ *
        Complex.exp (-Complex.I * (braidPhase3 lam p₁ p₂ p₃ : ℂ)) *
        (cylTripleBessel p₁.l p₂.l p₃.l p₁.α p₂.α p₃.α : ℂ) := by
  rw [braidedC3Coeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hl h]

@[simp] theorem braidedC3Coeff_of_sum_ne_zero (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p₁ p₂ p₃ : CylMomentum} (hl : p₁.l + p₂.l + p₃.l ≠ 0) :
    braidedC3Coeff lam g m eps heps hbar p₁ p₂ p₃ = 0 := by
  rw [braidedC3Coeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hl]

/-- Braided Wick contraction theorem for `\label{C3Tree}` (L737–740): contracting `cylVertexCoeff`
at `((p (σ 2)).negFlip, (p (σ 1)).negFlip, (p (σ 0)).negFlip)` with the three cylindrical
propagators `cylC2Factor` along ANY permutation `σ : Equiv.Perm (Fin 3)` yields
`braidedC3Coeff lam g m eps heps hbar (p 0) (p 1) (p 2)`. -/
theorem braidedC3Coeff_eq_hpt_contraction (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p : Fin 3 → CylMomentum) (σ : Equiv.Perm (Fin 3)) :
    -(-Complex.I * hbar) ^ 2 * braidPermPhase lam p σ *
        cylVertexCoeff lam g (p (σ 2)).negFlip (p (σ 1)).negFlip (p (σ 0)).negFlip *
        ((((2 * Real.pi : ℝ) ^ 3 : ℂ) * (-Complex.I * hbar))⁻¹ *
          cylC2Factor m eps heps hbar (p (σ 0))) *
        ((((2 * Real.pi : ℝ) ^ 3 : ℂ) * (-Complex.I * hbar))⁻¹ *
          cylC2Factor m eps heps hbar (p (σ 1))) *
        ((((2 * Real.pi : ℝ) ^ 3 : ℂ) * (-Complex.I * hbar))⁻¹ *
          cylC2Factor m eps heps hbar (p (σ 2))) =
      braidedC3Coeff lam g m eps heps hbar (p 0) (p 1) (p 2) := by
  by_cases hbar0 : hbar = 0
  · subst hbar0
    by_cases hl : (p 0).l + (p 1).l + (p 2).l = 0 <;> simp [hl]
  have hsum_σ : (p (σ 0)).l + (p (σ 1)).l + (p (σ 2)).l = (p 0).l + (p 1).l + (p 2).l := by
    simpa only [Fin.sum_univ_three] using
      Fintype.sum_equiv σ (fun i ↦ (p (σ i)).l) (fun i ↦ (p i).l) (fun _ ↦ rfl)
  by_cases hl : (p 0).l + (p 1).l + (p 2).l = 0
  · have hl_neg : (p (σ 2)).negFlip.l + (p (σ 1)).negFlip.l + (p (σ 0)).negFlip.l = 0 := by
      simp only [CylMomentum.negFlip_l]; omega
    have hprop_factor : ∀ q : CylMomentum,
        ((((2 * Real.pi : ℝ) ^ 3 : ℂ) * (-Complex.I * hbar))⁻¹ *
          cylC2Factor m eps heps hbar q) = -((-1 : ℂ) ^ q.l * cylFeynmanProp m eps heps q) := by
      intro q
      rw [cylC2Factor_def]
      have h2pi : ((2 * Real.pi : ℝ) ^ 3 : ℂ) ≠ 0 :=
        pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      have hih : Complex.I * hbar ≠ 0 := mul_ne_zero Complex.I_ne_zero hbar0
      field_simp [h2pi, hih]
    have hpow_cancel := braidedHPT3_neg_one_pow_cancel (show (p (σ 0)).l + (p (σ 1)).l +
      (p (σ 2)).l = 0 by omega)
    have hphase := braidedHPT3Phase_eq_perm_contraction lam p σ
    rw [braidedHPT3Phase_def] at hphase
    have hbes : cylTripleBessel (p (σ 2)).negFlip.l (p (σ 1)).negFlip.l (p (σ 0)).negFlip.l
        (p (σ 2)).negFlip.α (p (σ 1)).negFlip.α (p (σ 0)).negFlip.α =
        cylTripleBessel (p 0).l (p 1).l (p 2).l (p 0).α (p 1).α (p 2).α := by
      rw [cylTripleBessel_rev_negFlip (by omega)]
      exact cylTripleBessel_perm σ (fun i ↦ (p i).l) (fun i ↦ (p i).α)
    have hprod_G : cylFeynmanProp m eps heps (p (σ 0)) * cylFeynmanProp m eps heps (p (σ 1)) *
        cylFeynmanProp m eps heps (p (σ 2)) = cylFeynmanProp m eps heps (p 0) *
          cylFeynmanProp m eps heps (p 1) * cylFeynmanProp m eps heps (p 2) := by
      simpa only [Fin.prod_univ_three] using Fintype.prod_equiv σ
        (fun i ↦ cylFeynmanProp m eps heps (p (σ i)))
        (fun i ↦ cylFeynmanProp m eps heps (p i)) (fun _ ↦ rfl)
    rw [braidedC3Coeff_of_sum_zero _ _ _ _ _ _ hl, cylVertexCoeff_of_sum_zero _ _ hl_neg,
      hprop_factor, hprop_factor, hprop_factor, hbes]
    calc -(-Complex.I * hbar) ^ 2 * braidPermPhase lam p σ *
          (-(g / 6 : ℂ) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
            Complex.exp (Complex.I * (braidPhase3 lam (p (σ 2)).negFlip (p (σ 1)).negFlip
              (p (σ 0)).negFlip : ℂ)) *
            (cylTripleBessel (p 0).l (p 1).l (p 2).l (p 0).α (p 1).α (p 2).α : ℂ)) *
          -((-1 : ℂ) ^ (p (σ 0)).l * cylFeynmanProp m eps heps (p (σ 0))) *
          -((-1 : ℂ) ^ (p (σ 1)).l * cylFeynmanProp m eps heps (p (σ 1))) *
          -((-1 : ℂ) ^ (p (σ 2)).l * cylFeynmanProp m eps heps (p (σ 2)))
        = (-Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
            (cylFeynmanProp m eps heps (p (σ 0)) * cylFeynmanProp m eps heps (p (σ 1)) *
              cylFeynmanProp m eps heps (p (σ 2))) *
            ((-1 : ℂ) ^ (p (σ 0)).l * (-1 : ℂ) ^ (p (σ 1)).l * (-1 : ℂ) ^ (p (σ 2)).l) *
            (braidPermPhase lam p σ * Complex.exp (Complex.I *
              (braidPhase3 lam (p (σ 2)).negFlip (p (σ 1)).negFlip (p (σ 0)).negFlip : ℂ))) *
            (cylTripleBessel (p 0).l (p 1).l (p 2).l (p 0).α (p 1).α (p 2).α : ℂ) := by ring
      _ = _ := by rw [hprod_G, hpow_cancel, mul_one, hphase]; ring
  · have hl_neg : (p (σ 2)).negFlip.l + (p (σ 1)).negFlip.l + (p (σ 0)).negFlip.l ≠ 0 := by
      simp only [CylMomentum.negFlip_l]; omega
    rw [braidedC3Coeff_of_sum_ne_zero _ _ _ _ _ _ hl,
      cylVertexCoeff_of_sum_ne_zero _ _ hl_neg]
    ring

/-- Literal intermediate 3-point expression from `\label{C3TreeTypical}` (L741–743) carrying the
erroneous `+i` phase sign instead of `-i`. -/
def braidedC3PaperIntermediate (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ : CylMomentum) : ℂ :=
  if p₁.l + p₂.l + p₃.l = 0 then
    (-Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
      cylFeynmanProp m eps heps p₃ *
      Complex.exp (Complex.I * (braidPhase3 lam p₁ p₂ p₃ : ℂ)) *
      (cylTripleBessel p₁.l p₂.l p₃.l p₁.α p₂.α p₃.α : ℂ)
  else 0

theorem braidedC3PaperIntermediate_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ : CylMomentum) :
    braidedC3PaperIntermediate lam g m eps heps hbar p₁ p₂ p₃ =
      if p₁.l + p₂.l + p₃.l = 0 then
        (-Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
          cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
          cylFeynmanProp m eps heps p₃ *
          Complex.exp (Complex.I * (braidPhase3 lam p₁ p₂ p₃ : ℂ)) *
          (cylTripleBessel p₁.l p₂.l p₃.l p₁.α p₂.α p₃.α : ℂ)
      else 0 := by rfl

/-- Nonvanishing of the cylindrical Feynman propagator (`0 < ε`). -/
theorem cylFeynmanProp_ne_zero (m eps : ℝ) (heps : 0 < eps) (q : CylMomentum) :
    cylFeynmanProp m eps heps q ≠ 0 := by
  intro h
  rw [cylFeynmanProp_def, inv_eq_zero] at h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, sub_self, zero_sub, Complex.zero_im,
    ← Complex.ofReal_pow] at him
  linarith

/-- **Erratum 5 (`\label{C3TreeTypical}` L742 vs. L737–740 & L796)**: the literal `+i` exponent
in L742 disagrees with both the Wick contraction L737–740 and the final formula L796 on an explicit
conserved equilateral witness (`lam = π`, `p₁ = ⟨0, 1, 1, 0⟩`, `p₂ = ⟨0, 1, 0, 1⟩`,
`p₃ = ⟨0, 1, -1, -1⟩`). -/
theorem erratum_braidedC3_phase_sign {g m eps : ℝ} (heps : 0 < eps) (hg : g ≠ 0)
    {hbar : ℂ} (hhbar : hbar ≠ 0) :
    ∃ (lam : ℝ) (p₁ p₂ p₃ : CylMomentum),
      p₁.E + p₂.E + p₃.E = 0 ∧ p₁.kz + p₂.kz + p₃.kz = 0 ∧ p₁.l + p₂.l + p₃.l = 0 ∧
      braidedC3Coeff lam g m eps heps hbar p₁ p₂ p₃ ≠
        braidedC3PaperIntermediate lam g m eps heps hbar p₁ p₂ p₃ := by
  let p₁ : CylMomentum := ⟨0, 1, 1, 0⟩
  let p₂ : CylMomentum := ⟨0, 1, 0, 1⟩
  let p₃ : CylMomentum := ⟨0, 1, -1, -1⟩
  refine ⟨Real.pi, p₁, p₂, p₃, by norm_num [p₁, p₂, p₃], by norm_num [p₁, p₂, p₃],
    by simp [p₁, p₂, p₃], fun heq ↦ ?_⟩
  rw [braidedC3Coeff_of_sum_zero _ _ _ _ _ _ (by simp [p₁, p₂, p₃]),
    braidedC3PaperIntermediate_def,
    ite_eq_left_iff.mpr fun h ↦ absurd (by simp [p₁, p₂, p₃]) h] at heq
  have hphase : braidPhase3 Real.pi p₁ p₂ p₃ = -(Real.pi / 2) := by
    rw [braidPhase3_eq_of_sum_zero Real.pi (by norm_num [p₁, p₂, p₃]) (by simp [p₁, p₂, p₃])]
    simp [p₁, p₂]
  have hbes : cylTripleBessel p₁.l p₂.l p₃.l p₁.α p₂.α p₃.α = -(1 / (Real.pi * Real.sqrt 3)) := by
    simpa [p₁, p₂, p₃, cylTripleBessel_def] using
      Real.tripleBesselIntegral_equilateral_one_zero_neg_one
  have hbes_ne : (cylTripleBessel p₁.l p₂.l p₃.l p₁.α p₂.α p₃.α : ℂ) ≠ 0 := by
    rw [hbes]
    exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (one_div_ne_zero
      (mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')))
  have hpref_ne : (-Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
      cylFeynmanProp m eps heps p₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hhbar))
      (neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr hg) (by norm_num))))
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))))
      (cylFeynmanProp_ne_zero m eps heps p₁)) (cylFeynmanProp_ne_zero m eps heps p₂))
      (cylFeynmanProp_ne_zero m eps heps p₃)
  have hexp := mul_left_cancel₀ hpref_ne (mul_right_cancel₀ hbes_ne heq)
  rw [hphase, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, mul_neg] at hexp
  have hlhs : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hrhs : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    rw [Complex.exp_neg, hlhs, inv_I]
  rw [hlhs, hrhs] at hexp
  exact Complex.I_ne_zero ((mul_eq_zero.mp (by linear_combination hexp :
    (2 : ℂ) * Complex.I = 0)).resolve_left (by norm_num))

/-! ### 2. Triangle closed form (`\label{C3TreeTypicalResult2}`), outside vanishing, symmetries -/

/-- Exact triangle closed form for the braided 3-point correlator (`\label{C3TreeTypicalResult2}`
L749, L796). -/
theorem braidedC3Coeff_of_triangle (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p₁ p₂ p₃ : CylMomentum} {υ₁ υ₂ υ₃ : ℝ}
    (hkz : p₁.kz + p₂.kz + p₃.kz = 0) (hl : p₁.l + p₂.l + p₃.l = 0)
    (ha₁ : 0 < p₁.α) (ha₂ : 0 < p₂.α) (ha₃ : 0 < p₃.α)
    (hυ₁ : 0 < υ₁) (hυ₂ : 0 < υ₂) (hυ₃ : 0 < υ₃) (hsum : υ₁ + υ₂ + υ₃ = Real.pi)
    (hc₁ : p₁.α ^ 2 = p₂.α ^ 2 + p₃.α ^ 2 - 2 * p₂.α * p₃.α * Real.cos υ₁)
    (hc₂ : p₂.α ^ 2 = p₁.α ^ 2 + p₃.α ^ 2 - 2 * p₁.α * p₃.α * Real.cos υ₂)
    (hc₃ : p₃.α ^ 2 = p₁.α ^ 2 + p₂.α ^ 2 - 2 * p₁.α * p₂.α * Real.cos υ₃) :
    braidedC3Coeff lam g m eps heps hbar p₁ p₂ p₃ =
      (-Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        cylFeynmanProp m eps heps p₁ * cylFeynmanProp m eps heps p₂ *
        cylFeynmanProp m eps heps p₃ *
        Complex.exp (-Complex.I * ((lam / 2 * (p₁.kz * p₂.l - p₂.kz * p₁.l) : ℝ) : ℂ)) *
        (((-1 : ℝ) ^ p₃.l * Real.cos (p₁.l * υ₂ - p₂.l * υ₁) /
          (Real.pi * p₁.α * p₂.α * Real.sin υ₃) : ℝ) : ℂ) := by
  rw [braidedC3Coeff_of_sum_zero _ _ _ _ _ _ hl, braidPhase3_eq_of_sum_zero lam hkz hl,
    cylTripleBessel_def, Real.tripleBesselIntegral_of_triangle hl ha₁ ha₂ ha₃ hυ₁ hυ₂ hυ₃
      hsum hc₁ hc₂ hc₃]

/-- Vanishing of `braidedC3Coeff` outside the closed radial triangle inequality (L747). -/
theorem braidedC3Coeff_eq_zero_of_lt (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p₁ p₂ p₃ : CylMomentum} (ha₁ : 0 < p₁.α) (ha₂ : 0 < p₂.α) (ha₃ : 0 < p₃.α)
    (hlt : p₁.α + p₂.α < p₃.α ∨ p₁.α + p₃.α < p₂.α ∨ p₂.α + p₃.α < p₁.α) :
    braidedC3Coeff lam g m eps heps hbar p₁ p₂ p₃ = 0 := by
  by_cases hl : p₁.l + p₂.l + p₃.l = 0
  · rw [braidedC3Coeff_of_sum_zero _ _ _ _ _ _ hl, cylTripleBessel_def,
      Real.tripleBesselIntegral_eq_zero_of_lt hl ha₁ ha₂ ha₃ hlt]
    simp
  · exact braidedC3Coeff_of_sum_ne_zero _ _ _ _ _ _ hl

/-- Braided symmetry of `braidedC3Coeff` under `p₁ ↔ p₂`. -/
theorem braidedC3Coeff_swap₁₂ (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ : CylMomentum) :
    braidedC3Coeff lam g m eps heps hbar p₁ p₂ p₃ =
      cylRMatrixPhase lam p₁ p₂ * braidedC3Coeff lam g m eps heps hbar p₂ p₁ p₃ := by
  by_cases hl : p₁.l + p₂.l + p₃.l = 0
  · rw [braidedC3Coeff_of_sum_zero _ _ _ _ _ _ hl,
      braidedC3Coeff_of_sum_zero _ _ _ _ _ _ (by omega),
      braidPhase3_swap_left, cylTripleBessel_swap₁₂, cylRMatrixPhase_def]
    push_cast; rw [mul_add, Complex.exp_add]; ring
  · rw [braidedC3Coeff_of_sum_ne_zero _ _ _ _ _ _ hl,
      braidedC3Coeff_of_sum_ne_zero _ _ _ _ _ _ (by omega), mul_zero]

/-- Braided symmetry of `braidedC3Coeff` under `p₂ ↔ p₃`. -/
theorem braidedC3Coeff_swap₂₃ (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ : CylMomentum) :
    braidedC3Coeff lam g m eps heps hbar p₁ p₂ p₃ =
      cylRMatrixPhase lam p₂ p₃ * braidedC3Coeff lam g m eps heps hbar p₁ p₃ p₂ := by
  by_cases hl : p₁.l + p₂.l + p₃.l = 0
  · rw [braidedC3Coeff_of_sum_zero _ _ _ _ _ _ hl,
      braidedC3Coeff_of_sum_zero _ _ _ _ _ _ (by omega),
      braidPhase3_swap_right, cylTripleBessel_swap₂₃, cylRMatrixPhase_def]
    push_cast; rw [mul_add, Complex.exp_add]; ring
  · rw [braidedC3Coeff_of_sum_ne_zero _ _ _ _ _ _ hl,
      braidedC3Coeff_of_sum_ne_zero _ _ _ _ _ _ (by omega), mul_zero]

/-- Exact cyclic invariance of `braidedC3Coeff` under longitudinal momentum conservation. -/
theorem braidedC3Coeff_cyclic (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p₁ p₂ p₃ : CylMomentum} (hkz : p₁.kz + p₂.kz + p₃.kz = 0) :
    braidedC3Coeff lam g m eps heps hbar p₁ p₂ p₃ =
      braidedC3Coeff lam g m eps heps hbar p₂ p₃ p₁ := by
  by_cases hl : p₁.l + p₂.l + p₃.l = 0
  · rw [braidedC3Coeff_of_sum_zero _ _ _ _ _ _ hl,
      braidedC3Coeff_of_sum_zero _ _ _ _ _ _ (by omega),
      braidPhase3_cyclic_of_sum_zero lam hkz hl, cylTripleBessel_cycle]
    ring
  · rw [braidedC3Coeff_of_sum_ne_zero _ _ _ _ _ _ hl,
      braidedC3Coeff_of_sum_ne_zero _ _ _ _ _ _ (by omega)]

/-- Commutative (`λ = 0`) `S₃` permutation invariance of `braidedC3Coeff`. -/
theorem braidedC3Coeff_zero_param (g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p : Fin 3 → CylMomentum) (σ : Equiv.Perm (Fin 3)) :
    braidedC3Coeff 0 g m eps heps hbar (p (σ 0)) (p (σ 1)) (p (σ 2)) =
      braidedC3Coeff 0 g m eps heps hbar (p 0) (p 1) (p 2) := by
  have hsum : (p (σ 0)).l + (p (σ 1)).l + (p (σ 2)).l = (p 0).l + (p 1).l + (p 2).l := by
    simpa only [Fin.sum_univ_three] using
      Fintype.sum_equiv σ (fun i ↦ (p (σ i)).l) (fun i ↦ (p i).l) (fun _ ↦ rfl)
  by_cases hl : (p 0).l + (p 1).l + (p 2).l = 0
  · have hprod : cylFeynmanProp m eps heps (p (σ 0)) * cylFeynmanProp m eps heps (p (σ 1)) *
        cylFeynmanProp m eps heps (p (σ 2)) = cylFeynmanProp m eps heps (p 0) *
          cylFeynmanProp m eps heps (p 1) * cylFeynmanProp m eps heps (p 2) := by
      simpa only [Fin.prod_univ_three] using Fintype.prod_equiv σ
        (fun i ↦ cylFeynmanProp m eps heps (p (σ i)))
        (fun i ↦ cylFeynmanProp m eps heps (p i)) (fun _ ↦ rfl)
    rw [braidedC3Coeff_of_sum_zero _ _ _ _ _ _ (by omega),
      braidedC3Coeff_of_sum_zero _ _ _ _ _ _ hl]
    simp only [braidPhase3_def, zero_div, zero_mul, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, cylTripleBessel_perm σ (fun i ↦ (p i).l) (fun i ↦ (p i).α)]
    linear_combination ((-Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      (cylTripleBessel (p 0).l (p 1).l (p 2).l (p 0).α (p 1).α (p 2).α : ℂ)) * hprod
  · rw [braidedC3Coeff_of_sum_ne_zero _ _ _ _ _ _ (by omega),
      braidedC3Coeff_of_sum_ne_zero _ _ _ _ _ _ hl]

end Papers.arxiv_2604_28114

end
