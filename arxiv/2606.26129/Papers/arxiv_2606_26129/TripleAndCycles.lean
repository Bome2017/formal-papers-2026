module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl J. Kreder III, "Universal Hermitian
   Projective Calculus for CH2", arXiv:2606.26129, https://arxiv.org/abs/2606.26129. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26129/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2606_26129.Defs
public import Papers.arxiv_2606_26129.StrataAndPairs

import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Triple Products, Classical Analytic Invariants, Cycles, and Three-Point Gram Identities

Formalizes Sections 6–9 of the paper:
- Section 9: The three-point Hermitian Gram identity over general fields with involution and `ℂ`.
- Section 6: Triple-product scaling, cyclic invariance, and orientation-reversal conjugation.
- Section 7: Analytic recovery of Bergman distance from `η_H` / `q_H` and the Cartan angular
  invariant from the triple-product phase, including the boundary range `[-π/2, π/2]`.
- Section 8: Pair and triple cycles (`C₂`, `C₃`), projective-unitary invariance, stratified
  pair-cycle readouts, modulus-phase decoupling, oriented edge phases (`ωᵢⱼ`) and cyclic
  holonomy, and Gram compatibility of pair moduli and triple phase.
-/

namespace Papers.arxiv_2606_26129

public section

section ThreePointGramIdentity

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- Three-point Hermitian Gram identity over any field with involution (Section 9):
`det(h(zᵢ, zⱼ)) = a b c - c P(z₁, z₂) - a P(z₂, z₃) - b P(z₃, z₁) + τ + τ*`,
where `τ = h(z₁, z₂) h(z₂, z₃) h(z₃, z₁)`. -/
theorem gramDet3_eq_three_point_identity {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (z₁ z₂ z₃ : V) :
    gramDet3 h z₁ z₂ z₃ =
      h z₁ z₁ * h z₂ z₂ * h z₃ z₃ -
        h z₃ z₃ * (h z₁ z₂ * h z₂ z₁) -
        h z₁ z₁ * (h z₂ z₃ * h z₃ z₂) -
        h z₂ z₂ * (h z₃ z₁ * h z₁ z₃) +
        h z₁ z₂ * h z₂ z₃ * h z₃ z₁ + star (h z₁ z₂ * h z₂ z₃ * h z₃ z₁) := by
  rw [gramDet3_def, Matrix.det_fin_three]
  simp only [gramMatrix3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    star_mul, hh.star_apply]
  ring

theorem gramDet3_eq_three_point_identity_tripleProduct {h : V →ₗ[K] V →ₗ⋆[K] K}
    (hh : IsHermitianForm h) (z₁ z₂ z₃ : V) :
    gramDet3 h z₁ z₂ z₃ =
      h z₁ z₁ * h z₂ z₂ * h z₃ z₃ -
        h z₃ z₃ * pairNum h z₁ z₂ -
        h z₁ z₁ * pairNum h z₂ z₃ -
        h z₂ z₂ * pairNum h z₃ z₁ -
        tripleProduct h z₁ z₂ z₃ - star (tripleProduct h z₁ z₂ z₃) := by
  rw [gramDet3_eq_three_point_identity hh, pairNum_def, pairNum_def, pairNum_def,
    tripleProduct_def, star_neg]
  ring

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Complex three-point Hermitian Gram identity written with squared norms `‖h(zᵢ, zⱼ)‖²`. -/
theorem gramDet3_eq_three_point_identity_complex {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    (z₁ z₂ z₃ : W) :
    gramDet3 h z₁ z₂ z₃ =
      h z₁ z₁ * h z₂ z₂ * h z₃ z₃ -
        h z₃ z₃ * ((‖h z₁ z₂‖ ^ 2 : ℝ) : ℂ) -
        h z₁ z₁ * ((‖h z₂ z₃‖ ^ 2 : ℝ) : ℂ) -
        h z₂ z₂ * ((‖h z₃ z₁‖ ^ 2 : ℝ) : ℂ) +
        h z₁ z₂ * h z₂ z₃ * h z₃ z₁ + star (h z₁ z₂ * h z₂ z₃ * h z₃ z₁) := by
  rw [gramDet3_eq_three_point_identity hh, ← pairNum_def, ← pairNum_def, ← pairNum_def,
    hh.pairNum_eq_normSq z₁ z₂, hh.pairNum_eq_normSq z₂ z₃, hh.pairNum_eq_normSq z₃ z₁]

theorem gramDet3_of_VNull {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {ξ₁ ξ₂ ξ₃ : W} (h₁ : ξ₁ ∈ VNull h) (h₂ : ξ₂ ∈ VNull h) (h₃ : ξ₃ ∈ VNull h) :
    gramDet3 h ξ₁ ξ₂ ξ₃ = -(tripleProduct h ξ₁ ξ₂ ξ₃ + star (tripleProduct h ξ₁ ξ₂ ξ₃)) := by
  rw [gramDet3_eq_three_point_identity_tripleProduct hh,
    self_eq_zero_of_mem_VNull h₁, self_eq_zero_of_mem_VNull h₂, self_eq_zero_of_mem_VNull h₃]
  ring

end ThreePointGramIdentity

section TripleProductLaws

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

theorem tripleProduct_cycle (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    tripleProduct h z₁ z₂ z₃ = tripleProduct h z₂ z₃ z₁ := by
  rw [tripleProduct_def, tripleProduct_def]; ring

theorem tripleProduct_reverse {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h)
    (z₁ z₂ z₃ : V) : tripleProduct h z₁ z₃ z₂ = star (tripleProduct h z₁ z₂ z₃) := by
  rw [tripleProduct_def, tripleProduct_def, star_neg, star_mul, star_mul,
    hh.star_apply, hh.star_apply, hh.star_apply]
  ring

theorem tripleProduct_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (z₁ z₂ z₃ : V) :
    tripleProduct h (g z₁) (g z₂) (g z₃) = tripleProduct h z₁ z₂ z₃ := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [tripleProduct_def, tripleProduct_def, hg', hg', hg']

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

private theorem complex_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  rw [show star z = starRingEnd ℂ z from rfl, h1, Complex.normSq_eq_norm_sq]

private theorem complex_add_star (z : ℂ) : z + star z = ((2 * z.re : ℝ) : ℂ) := by
  rw [show star z = starRingEnd ℂ z from rfl, Complex.add_conj z]

theorem tripleProduct_smul_pos_real (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {l₁ l₂ l₃ : ℂ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (z₁ z₂ z₃ : W) :
    ∃ r : ℝ, 0 < r ∧
      tripleProduct h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) = (r : ℂ) * tripleProduct h z₁ z₂ z₃ :=
  ⟨‖l₁ * l₂ * l₃‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)),
    tripleProduct_smul_complex h l₁ l₂ l₃ z₁ z₂ z₃⟩

/-- Normalized phase `T_H / ‖T_H‖` of the triple product (with `0` mapped to `0`). -/
noncomputable def normalizedTriplePhase (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ z₃ : W) : ℂ :=
  tripleProduct h z₁ z₂ z₃ / (‖tripleProduct h z₁ z₂ z₃‖ : ℂ)

theorem normalizedTriplePhase_def (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ z₃ : W) :
    normalizedTriplePhase h z₁ z₂ z₃ =
      tripleProduct h z₁ z₂ z₃ / (‖tripleProduct h z₁ z₂ z₃‖ : ℂ) := by
  rfl

theorem normalizedTriplePhase_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {l₁ l₂ l₃ : ℂ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (z₁ z₂ z₃ : W) :
    normalizedTriplePhase h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) =
      normalizedTriplePhase h z₁ z₂ z₃ := by
  rw [normalizedTriplePhase_def, normalizedTriplePhase_def, tripleProduct_smul_complex]
  set r : ℝ := ‖l₁ * l₂ * l₃‖ ^ 2
  have hr : 0 < r := sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero h₁ h₂) h₃))
  set T : ℂ := tripleProduct h z₁ z₂ z₃
  by_cases hT : T = 0
  · simp [hT]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.ofReal_mul]
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    have hTc : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hT)
    field_simp [hrc, hTc]

end TripleProductLaws

section ClassicalAnalyticInvariants

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Complex-hyperbolic Bergman distance `d(z, w) = 2 arcosh(√(Re η_H(z, w)))`. -/
noncomputable def bergmanDist (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z w : W) : ℝ :=
  2 * Real.arcosh (Real.sqrt (pairInv h z w).re)

theorem bergmanDist_def (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z w : W) :
    bergmanDist h z w = 2 * Real.arcosh (Real.sqrt (pairInv h z w).re) := by
  rfl

theorem bergmanDist_nonneg {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z w : W} (hz : z ∈ VNeg h) (hw : w ∈ VNeg h) : 0 ≤ bergmanDist h z w := by
  have h1 : 1 ≤ (pairInv h z w).re := hh.one_le_pairInv_re_of_VNeg hz hw
  have hsqrt : 1 ≤ Real.sqrt (pairInv h z w).re := by simpa using Real.sqrt_le_sqrt h1
  rw [bergmanDist_def]
  exact mul_nonneg (by norm_num) (Real.arcosh_nonneg hsqrt)

theorem pairInv_re_of_VNeg {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) (z w : W) :
    (pairInv h z w).re = ‖h z w‖ ^ 2 / ((h z z).re * (h w w).re) := by
  conv_lhs =>
    rw [pairInv_def, ← pairNum_def, ← pairDen_def, hh.pairNum_eq_normSq z w, pairDen_def,
      hh.self_eq_ofReal z, hh.self_eq_ofReal w, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.ofReal_re]

theorem cosh_bergmanDist_div_two_sq {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z w : W} (hz : z ∈ VNeg h) (hw : w ∈ VNeg h) :
    Real.cosh (bergmanDist h z w / 2) ^ 2 = (pairInv h z w).re ∧
      Real.cosh (bergmanDist h z w / 2) ^ 2 = ‖h z w‖ ^ 2 / ((h z z).re * (h w w).re) := by
  have h1 : 1 ≤ (pairInv h z w).re := hh.one_le_pairInv_re_of_VNeg hz hw
  have hsqrt : 1 ≤ Real.sqrt (pairInv h z w).re := by simpa using Real.sqrt_le_sqrt h1
  have hcosh : Real.cosh (bergmanDist h z w / 2) ^ 2 = (pairInv h z w).re := by
    rw [bergmanDist_def, mul_div_cancel_left₀ _ (by norm_num), Real.cosh_arcosh hsqrt,
      Real.sq_sqrt (by linarith)]
  exact ⟨hcosh, hcosh.trans (pairInv_re_of_VNeg hh.isHermitian z w)⟩

theorem bergmanDist_eq_two_arcosh_sqrt_one_sub_quadrance (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ)
    (z w : W) : bergmanDist h z w = 2 * Real.arcosh (Real.sqrt (1 - (quadrance h z w).re)) := by
  have hre : 1 - (quadrance h z w).re = (pairInv h z w).re := by
    rw [quadrance_def, Complex.sub_re, Complex.one_re]; ring
  rw [bergmanDist_def, hre]

theorem bergmanDist_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {lam mu : ℂ} (hlam : lam ≠ 0)
    (hmu : mu ≠ 0) (z w : W) : bergmanDist h (lam • z) (mu • w) = bergmanDist h z w := by
  rw [bergmanDist_def, bergmanDist_def, pairInv_smul_complex h hlam hmu]

theorem bergmanDist_unitary (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (z w : W) : bergmanDist h (g z) (g w) = bergmanDist h z w := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [bergmanDist_def, bergmanDist_def, pairInv_def, pairInv_def, hg', hg', hg', hg']

/-- Projective descent of the Bergman distance `d([z], [w])` to `ℙ ℂ W`. -/
noncomputable def projBergmanDist (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (x y : Projectivization ℂ W) : ℝ :=
  2 * Real.arcosh (Real.sqrt (projPairInv h x y).re)

@[simp]
theorem projBergmanDist_mk (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z w : W) (hz : z ≠ 0) (hw : w ≠ 0) :
    projBergmanDist h (Projectivization.mk ℂ z hz) (Projectivization.mk ℂ w hw) =
      bergmanDist h z w := by
  rw [projBergmanDist, projPairInv_mk, bergmanDist_def]

/-- Cartan angular invariant `𝔸(z₁, z₂, z₃) = arg T_H(z₁, z₂, z₃)`. -/
noncomputable def cartanAngle (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ z₃ : W) : ℝ :=
  Complex.arg (tripleProduct h z₁ z₂ z₃)

theorem cartanAngle_def (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ z₃ : W) :
    cartanAngle h z₁ z₂ z₃ = Complex.arg (tripleProduct h z₁ z₂ z₃) := by
  rfl

theorem cartanAngle_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {l₁ l₂ l₃ : ℂ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (z₁ z₂ z₃ : W) :
    cartanAngle h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) = cartanAngle h z₁ z₂ z₃ := by
  rw [cartanAngle_def, cartanAngle_def, tripleProduct_smul_complex]
  exact Complex.arg_real_mul _
    (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)))

theorem cartanAngle_unitary (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {g : W ≃ₗ[ℂ] W}
    (hg : IsHermitianUnitary h g) (z₁ z₂ z₃ : W) :
    cartanAngle h (g z₁) (g z₂) (g z₃) = cartanAngle h z₁ z₂ z₃ := by
  rw [cartanAngle_def, cartanAngle_def, tripleProduct_unitary h hg]

theorem normalizedTriplePhase_eq_exp_I_mul_cartanAngle (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ)
    {z₁ z₂ z₃ : W} (ht : tripleProduct h z₁ z₂ z₃ ≠ 0) :
    normalizedTriplePhase h z₁ z₂ z₃ =
      Complex.exp (Complex.I * (cartanAngle h z₁ z₂ z₃ : ℂ)) := by
  rw [normalizedTriplePhase_def, cartanAngle_def, mul_comm, Complex.exp_arg_mul_I ht]

theorem normalizedTriplePhase_add_star (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {z₁ z₂ z₃ : W}
    (ht : tripleProduct h z₁ z₂ z₃ ≠ 0) :
    normalizedTriplePhase h z₁ z₂ z₃ + star (normalizedTriplePhase h z₁ z₂ z₃) =
      ((2 * Real.cos (cartanAngle h z₁ z₂ z₃) : ℝ) : ℂ) := by
  have hnorm : (‖tripleProduct h z₁ z₂ z₃‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht)
  rw [normalizedTriplePhase_def, star_div₀, Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def, ← add_div, complex_add_star, cartanAngle_def, Complex.cos_arg ht]
  push_cast; field_simp [hnorm]

theorem tripleProduct_ne_zero_of_VNull {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {ξ₁ ξ₂ ξ₃ : W} (h₁ : ξ₁ ∈ VNull h) (h₂ : ξ₂ ∈ VNull h) (h₃ : ξ₃ ∈ VNull h)
    (h12 : Projectivization.mk ℂ ξ₁ (ne_zero_of_mem_VNull h₁) ≠
      Projectivization.mk ℂ ξ₂ (ne_zero_of_mem_VNull h₂))
    (h23 : Projectivization.mk ℂ ξ₂ (ne_zero_of_mem_VNull h₂) ≠
      Projectivization.mk ℂ ξ₃ (ne_zero_of_mem_VNull h₃))
    (h31 : Projectivization.mk ℂ ξ₃ (ne_zero_of_mem_VNull h₃) ≠
      Projectivization.mk ℂ ξ₁ (ne_zero_of_mem_VNull h₁)) :
    tripleProduct h ξ₁ ξ₂ ξ₃ ≠ 0 := by
  rw [tripleProduct_def, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (hh.null_not_orthogonal h₁ h₂ h12)
    (hh.null_not_orthogonal h₂ h₃ h23)) (hh.null_not_orthogonal h₃ h₁ h31)

theorem cartanAngle_mem_Icc_of_VNull {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {ξ₁ ξ₂ ξ₃ : W} (h₁ : ξ₁ ∈ VNull h) (h₂ : ξ₂ ∈ VNull h) (h₃ : ξ₃ ∈ VNull h) :
    -(Real.pi / 2) ≤ cartanAngle h ξ₁ ξ₂ ξ₃ ∧ cartanAngle h ξ₁ ξ₂ ξ₃ ≤ Real.pi / 2 := by
  have hnonpos := hh.gramDet3_re_nonpos ξ₁ ξ₂ ξ₃
  rw [gramDet3_of_VNull hh.isHermitian h₁ h₂ h₃, complex_add_star, Complex.neg_re,
    Complex.ofReal_re] at hnonpos
  have hre : 0 ≤ (tripleProduct h ξ₁ ξ₂ ξ₃).re := by linarith
  exact abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)

end ClassicalAnalyticInvariants

section HermitianCyclesAndHolonomy

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]

/-- Hermitian pair cycle `C₂(z₁, z₂) = η_H(z₁, z₂) = (h(z₁, z₂) h(z₂, z₁)) / (h(z₁, z₁) h(z₂, z₂))`.
-/
def pairCycle (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ : V) : K :=
  pairInv h z₁ z₂

theorem pairCycle_eq_pairInv (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ : V) :
    pairCycle h z₁ z₂ = pairInv h z₁ z₂ := by
  rfl

theorem pairCycle_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ : V) :
    pairCycle h z₁ z₂ = (h z₁ z₂ * h z₂ z₁) / (h z₁ z₁ * h z₂ z₂) := by
  rw [pairCycle_eq_pairInv, pairInv_def]

/-- Normalized Hermitian triple cycle `C₃(z₁, z₂, z₃) = (h₁₂ h₂₃ h₃₁) / (a₁ a₂ a₃)`. -/
def tripleCycle (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) : K :=
  (h z₁ z₂ * h z₂ z₃ * h z₃ z₁) / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃)

theorem tripleCycle_def (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    tripleCycle h z₁ z₂ z₃ = (h z₁ z₂ * h z₂ z₃ * h z₃ z₁) / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) := by
  rfl

theorem tripleProduct_div_eq_neg_tripleCycle (h : V →ₗ[K] V →ₗ⋆[K] K) (z₁ z₂ z₃ : V) :
    tripleProduct h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) = -tripleCycle h z₁ z₂ z₃ := by
  rw [tripleProduct_def, tripleCycle_def, neg_div]

theorem tripleProduct_eq_neg_mul_tripleCycle (h : V →ₗ[K] V →ₗ⋆[K] K) {z₁ z₂ z₃ : V}
    (h₁ : h z₁ z₁ ≠ 0) (h₂ : h z₂ z₂ ≠ 0) (h₃ : h z₃ z₃ ≠ 0) :
    tripleProduct h z₁ z₂ z₃ = -(h z₁ z₁ * h z₂ z₂ * h z₃ z₃) * tripleCycle h z₁ z₂ z₃ := by
  rw [tripleProduct_def, tripleCycle_def]
  have hden : h z₁ z₁ * h z₂ z₂ * h z₃ z₃ ≠ 0 := mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  field_simp [hden]

theorem pairCycle_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (z₁ z₂ : V) :
    pairCycle h (g z₁) (g z₂) = pairCycle h z₁ z₂ := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [pairCycle_def, pairCycle_def, hg', hg', hg', hg']

theorem tripleCycle_unitary (h : V →ₗ[K] V →ₗ⋆[K] K) {g : V ≃ₗ[K] V}
    (hg : IsHermitianUnitary h g) (z₁ z₂ z₃ : V) :
    tripleCycle h (g z₁) (g z₂) (g z₃) = tripleCycle h z₁ z₂ z₃ := by
  have hg' := (isHermitianUnitary_iff h g).mp hg
  rw [tripleCycle_def, tripleCycle_def, hg', hg', hg', hg', hg', hg']

theorem pairCycle_smul (h : V →ₗ[K] V →ₗ⋆[K] K) {l₁ l₂ : K}
    (h₁ : scalarNorm l₁ ≠ 0) (h₂ : scalarNorm l₂ ≠ 0) (z₁ z₂ : V) :
    pairCycle h (l₁ • z₁) (l₂ • z₂) = pairCycle h z₁ z₂ := by
  rw [pairCycle_eq_pairInv, pairCycle_eq_pairInv, pairInv_smul h h₁ h₂]

theorem tripleCycle_smul (h : V →ₗ[K] V →ₗ⋆[K] K) {l₁ l₂ l₃ : K}
    (h₁ : scalarNorm l₁ ≠ 0) (h₂ : scalarNorm l₂ ≠ 0) (h₃ : scalarNorm l₃ ≠ 0) (z₁ z₂ z₃ : V) :
    tripleCycle h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) = tripleCycle h z₁ z₂ z₃ := by
  rw [tripleCycle_def, tripleCycle_def, form_smul_smul, form_smul_smul, form_smul_smul,
    form_smul_smul, form_smul_smul, form_smul_smul]
  have hnum : (l₁ * star l₂ * h z₁ z₂) * (l₂ * star l₃ * h z₂ z₃) * (l₃ * star l₁ * h z₃ z₁) =
      (scalarNorm l₁ * scalarNorm l₂ * scalarNorm l₃) * (h z₁ z₂ * h z₂ z₃ * h z₃ z₁) := by
    simp only [scalarNorm_def]; ring
  have hden : (l₁ * star l₁ * h z₁ z₁) * (l₂ * star l₂ * h z₂ z₂) * (l₃ * star l₃ * h z₃ z₃) =
      (scalarNorm l₁ * scalarNorm l₂ * scalarNorm l₃) * (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) := by
    simp only [scalarNorm_def]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)]

/-- Algebraic modulus-phase decoupling `C₃ * star C₃ = C₂,₁₂ * C₂,₂₃ * C₂,₃₁` over `(K, *)`. -/
theorem tripleCycle_mul_star {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) {z₁ z₂ z₃ : V}
    (h₁ : h z₁ z₁ ≠ 0) (h₂ : h z₂ z₂ ≠ 0) (h₃ : h z₃ z₃ ≠ 0) :
    tripleCycle h z₁ z₂ z₃ * star (tripleCycle h z₁ z₂ z₃) =
      pairCycle h z₁ z₂ * pairCycle h z₂ z₃ * pairCycle h z₃ z₁ := by
  rw [tripleCycle_def, pairCycle_def, pairCycle_def, pairCycle_def]
  simp only [star_div₀, star_mul, hh.star_apply]
  field_simp [h₁, h₂, h₃]

/-- Algebraic Gram compatibility `D₁₂₃ / (a₁ a₂ a₃) = 1 - C₂,₁₂ - C₂,₂₃ - C₂,₃₁ + C₃ + C₃*`. -/
theorem gramDet3_div_eq_cycles {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : IsHermitianForm h) {z₁ z₂ z₃ : V}
    (h₁ : h z₁ z₁ ≠ 0) (h₂ : h z₂ z₂ ≠ 0) (h₃ : h z₃ z₃ ≠ 0) :
    gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) =
      1 - pairCycle h z₁ z₂ - pairCycle h z₂ z₃ - pairCycle h z₃ z₁ +
        tripleCycle h z₁ z₂ z₃ + star (tripleCycle h z₁ z₂ z₃) := by
  rw [gramDet3_eq_three_point_identity hh, pairCycle_def, pairCycle_def, pairCycle_def,
    tripleCycle_def]
  simp only [star_div₀, star_mul, hh.self_star]
  field_simp [h₁, h₂, h₃]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem pairCycle_eq_normSq_div {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) (z₁ z₂ : W) :
    pairCycle h z₁ z₂ = ((‖h z₁ z₂‖ ^ 2 : ℝ) : ℂ) / (h z₁ z₁ * h z₂ z₂) := by
  rw [pairCycle_def, ← pairNum_def, hh.pairNum_eq_normSq z₁ z₂]

theorem pairCycle_smul_complex (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {l₁ l₂ : ℂ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0)
    (z₁ z₂ : W) : pairCycle h (l₁ • z₁) (l₂ • z₂) = pairCycle h z₁ z₂ :=
  pairInv_smul_complex h h₁ h₂ z₁ z₂

theorem tripleCycle_smul_complex (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {l₁ l₂ l₃ : ℂ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (z₁ z₂ z₃ : W) :
    tripleCycle h (l₁ • z₁) (l₂ • z₂) (l₃ • z₃) = tripleCycle h z₁ z₂ z₃ :=
  tripleCycle_smul h ((scalarNorm_ne_zero_iff l₁).mpr h₁) ((scalarNorm_ne_zero_iff l₂).mpr h₂)
    ((scalarNorm_ne_zero_iff l₃).mpr h₃) z₁ z₂ z₃

/-- Projective descent of the pair cycle `C₂([z], [w])` to `ℙ ℂ W`. -/
noncomputable def projPairCycle (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (x y : Projectivization ℂ W) : ℂ :=
  projPairInv h x y

@[simp]
theorem projPairCycle_mk (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z w : W) (hz : z ≠ 0) (hw : w ≠ 0) :
    projPairCycle h (Projectivization.mk ℂ z hz) (Projectivization.mk ℂ w hw) =
      pairCycle h z w := by
  rw [projPairCycle, projPairInv_mk, pairCycle_eq_pairInv]

/-- Projective descent of the triple cycle `C₃([z₁], [z₂], [z₃])` to `ℙ ℂ W`. -/
noncomputable def projTripleCycle (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (x₁ x₂ x₃ : Projectivization ℂ W) :
    ℂ :=
  Projectivization.lift (fun z₁ => Projectivization.lift (fun z₂ => Projectivization.lift
    (fun z₃ => tripleCycle h z₁.1 z₂.1 z₃.1)
    (fun a b t ht => by
      have ht0 : t ≠ 0 := fun h0 => a.2 (by rw [h0, zero_smul] at ht; exact ht)
      rw [ht]; simpa only [one_smul] using
        tripleCycle_smul_complex h one_ne_zero one_ne_zero ht0 z₁.1 z₂.1 b.1) x₃)
    (fun a b t ht => by
      have ht0 : t ≠ 0 := fun h0 => a.2 (by rw [h0, zero_smul] at ht; exact ht)
      induction x₃ using Projectivization.ind with | h z₃ hz₃ =>
        simp only [Projectivization.lift_mk]; rw [ht]
        simpa only [one_smul] using
          tripleCycle_smul_complex h one_ne_zero ht0 one_ne_zero z₁.1 b.1 z₃) x₂)
    (fun a b t ht => by
      have ht0 : t ≠ 0 := fun h0 => a.2 (by rw [h0, zero_smul] at ht; exact ht)
      induction x₂ using Projectivization.ind with | h z₂ hz₂ =>
        induction x₃ using Projectivization.ind with | h z₃ hz₃ =>
          simp only [Projectivization.lift_mk]; rw [ht]
          simpa only [one_smul] using
            tripleCycle_smul_complex h ht0 one_ne_zero one_ne_zero b.1 z₂ z₃) x₁

@[simp]
theorem projTripleCycle_mk (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ z₃ : W)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    projTripleCycle h (Projectivization.mk ℂ z₁ hz₁) (Projectivization.mk ℂ z₂ hz₂)
      (Projectivization.mk ℂ z₃ hz₃) = tripleCycle h z₁ z₂ z₃ := by
  rw [projTripleCycle, Projectivization.lift_mk, Projectivization.lift_mk,
    Projectivization.lift_mk]

theorem pairCycle_ge_one_of_VNeg {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {z₁ z₂ : W} (h₁ : z₁ ∈ VNeg h) (h₂ : z₂ ∈ VNeg h) :
    1 ≤ (pairCycle h z₁ z₂).re ∧ Real.cosh (bergmanDist h z₁ z₂ / 2) ^ 2 = (pairCycle h z₁ z₂).re :=
  ⟨hh.one_le_pairInv_re_of_VNeg h₁ h₂, (cosh_bergmanDist_div_two_sq hh h₁ h₂).1⟩

theorem polarSpread_eq_one_sub_pairCycle (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (p q : W) :
    polarSpread h p q = 1 - pairCycle h p q := by
  rw [polarSpread_def, quadrance_def, pairCycle_eq_pairInv]

theorem pairCycle_null_dichotomy {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : HasSignature21 h)
    {ξ η : W} (hξ : ξ ∈ VNull h) (hη : η ∈ VNull h) :
    pairDen h ξ η = 0 ∧
      (Projectivization.mk ℂ ξ (ne_zero_of_mem_VNull hξ) ≠
        Projectivization.mk ℂ η (ne_zero_of_mem_VNull hη) → h ξ η ≠ 0) :=
  ⟨by rw [pairDen_def, self_eq_zero_of_mem_VNull hξ, zero_mul],
   fun hne => hh.null_not_orthogonal hξ hη hne⟩

theorem norm_tripleCycle_sq {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) {z₁ z₂ z₃ : W}
    (h₁ : h z₁ z₁ ≠ 0) (h₂ : h z₂ z₂ ≠ 0) (h₃ : h z₃ z₃ ≠ 0) :
    ((‖tripleCycle h z₁ z₂ z₃‖ ^ 2 : ℝ) : ℂ) =
      pairCycle h z₁ z₂ * pairCycle h z₂ z₃ * pairCycle h z₃ z₁ := by
  rw [← complex_mul_star, tripleCycle_mul_star hh h₁ h₂ h₃]

private theorem real_div_abs_eq_sign {r : ℝ} (hr : r ≠ 0) : r / |r| = Real.sign r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt, div_neg, div_self (ne_of_lt hlt)]
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt, div_self (ne_of_gt hgt)]

theorem normalizedTriplePhase_eq_neg_sign_mul_normalized_tripleCycle {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : IsHermitianForm h) {z₁ z₂ z₃ : W}
    (h₁ : h z₁ z₁ ≠ 0) (h₂ : h z₂ z₂ ≠ 0) (h₃ : h z₃ z₃ ≠ 0)
    (ht : tripleProduct h z₁ z₂ z₃ ≠ 0) :
    normalizedTriplePhase h z₁ z₂ z₃ =
      -((Real.sign ((h z₁ z₁).re * (h z₂ z₂).re * (h z₃ z₃).re) : ℝ) : ℂ) *
        (tripleCycle h z₁ z₂ z₃ / (‖tripleCycle h z₁ z₂ z₃‖ : ℂ)) := by
  set r : ℝ := (h z₁ z₁).re * (h z₂ z₂).re * (h z₃ z₃).re
  have hr1 : (h z₁ z₁).re ≠ 0 := fun h0 =>
    h₁ (by rw [hh.self_eq_ofReal z₁, h0, Complex.ofReal_zero])
  have hr2 : (h z₂ z₂).re ≠ 0 := fun h0 =>
    h₂ (by rw [hh.self_eq_ofReal z₂, h0, Complex.ofReal_zero])
  have hr3 : (h z₃ z₃).re ≠ 0 := fun h0 =>
    h₃ (by rw [hh.self_eq_ofReal z₃, h0, Complex.ofReal_zero])
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero hr1 hr2) hr3
  have ha : h z₁ z₁ * h z₂ z₂ * h z₃ z₃ = (r : ℂ) := by
    rw [hh.self_eq_ofReal z₁, hh.self_eq_ofReal z₂, hh.self_eq_ofReal z₃,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hT : tripleProduct h z₁ z₂ z₃ = -(r : ℂ) * tripleCycle h z₁ z₂ z₃ := by
    rw [tripleProduct_eq_neg_mul_tripleCycle h h₁ h₂ h₃, ha]
  have hC : tripleCycle h z₁ z₂ z₃ ≠ 0 := fun h0 => ht (by rw [hT, h0, mul_zero])
  have hnormT : ‖tripleProduct h z₁ z₂ z₃‖ = |r| * ‖tripleCycle h z₁ z₂ z₃‖ := by
    rw [hT, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hrc : ((|r| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hr)
  have hCc : (‖tripleCycle h z₁ z₂ z₃‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hC)
  have hden : ((|r| * ‖tripleCycle h z₁ z₂ z₃‖ : ℝ) : ℂ) =
      ((|r| : ℝ) : ℂ) * (‖tripleCycle h z₁ z₂ z₃‖ : ℂ) := Complex.ofReal_mul _ _
  rw [normalizedTriplePhase_def, hnormT, hT, hden, ← real_div_abs_eq_sign hr, Complex.ofReal_div]
  field_simp [hrc, hCc]

/-- Oriented edge phase `ωᵢⱼ = h(zᵢ, zⱼ) / ‖h(zᵢ, zⱼ)‖` (mapped to `0` if `h(zᵢ, zⱼ) = 0`). -/
noncomputable def edgePhase (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ : W) : ℂ :=
  h z₁ z₂ / (‖h z₁ z₂‖ : ℂ)

theorem edgePhase_def (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (z₁ z₂ : W) :
    edgePhase h z₁ z₂ = h z₁ z₂ / (‖h z₁ z₂‖ : ℂ) := by
  rfl

theorem norm_edgePhase (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {z₁ z₂ : W} (hne : h z₁ z₂ ≠ 0) :
    ‖edgePhase h z₁ z₂‖ = 1 := by
  rw [edgePhase_def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.mpr hne)]

theorem edgePhase_symm {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h) (z₁ z₂ : W) :
    edgePhase h z₂ z₁ = star (edgePhase h z₁ z₂) := by
  rw [edgePhase_def, edgePhase_def, ← hh.star_apply z₁ z₂, norm_star, star_div₀,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]

theorem edgePhase_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {l₁ l₂ : ℂ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0)
    (z₁ z₂ : W) :
    edgePhase h (l₁ • z₁) (l₂ • z₂) =
      (l₁ / (‖l₁‖ : ℂ)) * star (l₂ / (‖l₂‖ : ℂ)) * edgePhase h z₁ z₂ := by
  rw [edgePhase_def, edgePhase_def, form_smul_smul, star_div₀, Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def]
  by_cases hz : h z₁ z₂ = 0
  · simp [hz]
  · rw [norm_mul, norm_mul, norm_star, Complex.ofReal_mul, Complex.ofReal_mul]
    have h1 : (‖l₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₁)
    have h2 : (‖l₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₂)
    have h12 : (‖h z₁ z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [h1, h2, h12]

theorem edgePhase_cycle_smul (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {l₁ l₂ l₃ : ℂ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (z₁ z₂ z₃ : W) :
    edgePhase h (l₁ • z₁) (l₂ • z₂) * edgePhase h (l₂ • z₂) (l₃ • z₃) *
        edgePhase h (l₃ • z₃) (l₁ • z₁) =
      edgePhase h z₁ z₂ * edgePhase h z₂ z₃ * edgePhase h z₃ z₁ := by
  rw [edgePhase_smul h h₁ h₂, edgePhase_smul h h₂ h₃, edgePhase_smul h h₃ h₁]
  have cancel (l : ℂ) (hl : l ≠ 0) : (l / (‖l‖ : ℂ)) * star (l / (‖l‖ : ℂ)) = 1 := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, div_mul_div_comm,
      complex_mul_star, ← Complex.ofReal_mul, ← sq, div_self]
    exact Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hl)).ne'
  calc ((l₁ / (‖l₁‖ : ℂ)) * star (l₂ / (‖l₂‖ : ℂ)) * edgePhase h z₁ z₂) *
        ((l₂ / (‖l₂‖ : ℂ)) * star (l₃ / (‖l₃‖ : ℂ)) * edgePhase h z₂ z₃) *
        ((l₃ / (‖l₃‖ : ℂ)) * star (l₁ / (‖l₁‖ : ℂ)) * edgePhase h z₃ z₁)
      = ((l₁ / (‖l₁‖ : ℂ)) * star (l₁ / (‖l₁‖ : ℂ))) *
          ((l₂ / (‖l₂‖ : ℂ)) * star (l₂ / (‖l₂‖ : ℂ))) *
          ((l₃ / (‖l₃‖ : ℂ)) * star (l₃ / (‖l₃‖ : ℂ))) *
          (edgePhase h z₁ z₂ * edgePhase h z₂ z₃ * edgePhase h z₃ z₁) := by ring
    _ = edgePhase h z₁ z₂ * edgePhase h z₂ z₃ * edgePhase h z₃ z₁ := by
          rw [cancel l₁ h₁, cancel l₂ h₂, cancel l₃ h₃, one_mul, one_mul, one_mul]

theorem normalizedTriplePhase_eq_neg_edgePhase_cycle (h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) {z₁ z₂ z₃ : W}
    (h₁₂ : h z₁ z₂ ≠ 0) (h₂₃ : h z₂ z₃ ≠ 0) (h₃₁ : h z₃ z₁ ≠ 0) :
    normalizedTriplePhase h z₁ z₂ z₃ =
      -(edgePhase h z₁ z₂ * edgePhase h z₂ z₃ * edgePhase h z₃ z₁) := by
  rw [normalizedTriplePhase_def, tripleProduct_def, edgePhase_def, edgePhase_def, edgePhase_def,
    norm_neg, norm_mul, norm_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  have n12 : (‖h z₁ z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₁₂)
  have n23 : (‖h z₂ z₃‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₂₃)
  have n31 : (‖h z₃ z₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₃₁)
  field_simp [n12, n23, n31]

theorem normalized_tripleCycle_eq_sign_mul_edgePhase_cycle {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ}
    (hh : IsHermitianForm h) {z₁ z₂ z₃ : W}
    (ha₁ : h z₁ z₁ ≠ 0) (ha₂ : h z₂ z₂ ≠ 0) (ha₃ : h z₃ z₃ ≠ 0)
    (h₁₂ : h z₁ z₂ ≠ 0) (h₂₃ : h z₂ z₃ ≠ 0) (h₃₁ : h z₃ z₁ ≠ 0) :
    tripleCycle h z₁ z₂ z₃ / (‖tripleCycle h z₁ z₂ z₃‖ : ℂ) =
      ((Real.sign ((h z₁ z₁).re * (h z₂ z₂).re * (h z₃ z₃).re) : ℝ) : ℂ) *
        (edgePhase h z₁ z₂ * edgePhase h z₂ z₃ * edgePhase h z₃ z₁) := by
  have ht : tripleProduct h z₁ z₂ z₃ ≠ 0 := by
    rw [tripleProduct_def, neg_ne_zero]; exact mul_ne_zero (mul_ne_zero h₁₂ h₂₃) h₃₁
  have h1 := normalizedTriplePhase_eq_neg_sign_mul_normalized_tripleCycle hh ha₁ ha₂ ha₃ ht
  rw [normalizedTriplePhase_eq_neg_edgePhase_cycle h h₁₂ h₂₃ h₃₁] at h1
  set s : ℂ := ((Real.sign ((h z₁ z₁).re * (h z₂ z₂).re * (h z₃ z₃).re) : ℝ) : ℂ)
  have hr : (h z₁ z₁).re * (h z₂ z₂).re * (h z₃ z₃).re ≠ 0 := by
    have hr1 : (h z₁ z₁).re ≠ 0 := fun h0 =>
      ha₁ (by rw [hh.self_eq_ofReal z₁, h0, Complex.ofReal_zero])
    have hr2 : (h z₂ z₂).re ≠ 0 := fun h0 =>
      ha₂ (by rw [hh.self_eq_ofReal z₂, h0, Complex.ofReal_zero])
    have hr3 : (h z₃ z₃).re ≠ 0 := fun h0 =>
      ha₃ (by rw [hh.self_eq_ofReal z₃, h0, Complex.ofReal_zero])
    exact mul_ne_zero (mul_ne_zero hr1 hr2) hr3
  have hs2 : s * s = 1 := by
    dsimp [s]; rw [← Complex.ofReal_mul]
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  have h2 := congrArg (fun x => -s * x) h1
  calc tripleCycle h z₁ z₂ z₃ / (‖tripleCycle h z₁ z₂ z₃‖ : ℂ)
      = (-s) * (-s * (tripleCycle h z₁ z₂ z₃ / (‖tripleCycle h z₁ z₂ z₃‖ : ℂ))) := by
          linear_combination -(tripleCycle h z₁ z₂ z₃ / (‖tripleCycle h z₁ z₂ z₃‖ : ℂ)) * hs2
    _ = -s * -(edgePhase h z₁ z₂ * edgePhase h z₂ z₃ * edgePhase h z₃ z₁) := by rw [← h2]
    _ = s * (edgePhase h z₁ z₂ * edgePhase h z₂ z₃ * edgePhase h z₃ z₁) := by ring

theorem gramDet3_div_eq_polar {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ : W} (h₁ : h z₁ z₁ ≠ 0) (h₂ : h z₂ z₂ ≠ 0) (h₃ : h z₃ z₃ ≠ 0)
    (ρ α : ℝ) (hc : tripleCycle h z₁ z₂ z₃ = (ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    ((ρ ^ 2 : ℝ) : ℂ) = pairCycle h z₁ z₂ * pairCycle h z₂ z₃ * pairCycle h z₃ z₁ ∧
      gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) =
        1 - pairCycle h z₁ z₂ - pairCycle h z₂ z₃ - pairCycle h z₃ z₁ +
          ((2 * ρ * Real.cos α : ℝ) : ℂ) := by
  have hexp_star : Complex.exp ((α : ℂ) * Complex.I) * star (Complex.exp ((α : ℂ) * Complex.I)) =
      1 := by
    rw [complex_mul_star, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hexp_add : Complex.exp ((α : ℂ) * Complex.I) + star (Complex.exp ((α : ℂ) * Complex.I)) =
      ((2 * Real.cos α : ℝ) : ℂ) := by
    rw [complex_add_star, Complex.exp_ofReal_mul_I_re]
  have hc' : tripleCycle h z₁ z₂ z₃ = (ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    rw [hc, mul_comm Complex.I]
  constructor
  · rw [← tripleCycle_mul_star hh h₁ h₂ h₃, hc', star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def]
    symm
    calc ((ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          (star (Complex.exp ((α : ℂ) * Complex.I)) * (ρ : ℂ))
        = (ρ : ℂ) * (ρ : ℂ) *
            (Complex.exp ((α : ℂ) * Complex.I) * star (Complex.exp ((α : ℂ) * Complex.I))) := by
            ring
      _ = ((ρ ^ 2 : ℝ) : ℂ) := by rw [hexp_star, mul_one, ← sq]; push_cast; rfl
  · rw [gramDet3_div_eq_cycles hh h₁ h₂ h₃, hc', star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def]
    have hsum : (ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) +
        star (Complex.exp ((α : ℂ) * Complex.I)) * (ρ : ℂ) = ((2 * ρ * Real.cos α : ℝ) : ℂ) := by
      calc (ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) +
            star (Complex.exp ((α : ℂ) * Complex.I)) * (ρ : ℂ)
          = (ρ : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) +
              star (Complex.exp ((α : ℂ) * Complex.I))) := by ring
        _ = ((2 * ρ * Real.cos α : ℝ) : ℂ) := by rw [hexp_add]; push_cast; ring
    rw [add_assoc, hsum]

theorem gramDet3_div_eq_polar_canonical {h : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ} (hh : IsHermitianForm h)
    {z₁ z₂ z₃ : W} (h₁ : h z₁ z₁ ≠ 0) (h₂ : h z₂ z₂ ≠ 0) (h₃ : h z₃ z₃ ≠ 0)
    (hc_ne : tripleCycle h z₁ z₂ z₃ ≠ 0) :
    gramDet3 h z₁ z₂ z₃ / (h z₁ z₁ * h z₂ z₂ * h z₃ z₃) =
      1 - pairCycle h z₁ z₂ - pairCycle h z₂ z₃ - pairCycle h z₃ z₁ +
        ((2 * ‖tripleCycle h z₁ z₂ z₃‖ * Real.cos (Complex.arg (tripleCycle h z₁ z₂ z₃)) : ℝ) :
          ℂ) := by
  refine (gramDet3_div_eq_polar hh h₁ h₂ h₃ ‖tripleCycle h z₁ z₂ z₃‖
    (Complex.arg (tripleCycle h z₁ z₂ z₃)) ?_).2
  rw [mul_comm Complex.I, Complex.exp_arg_mul_I hc_ne,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc_ne))]

end HermitianCyclesAndHolonomy

end

end Papers.arxiv_2606_26129
