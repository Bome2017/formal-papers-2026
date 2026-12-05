module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrice Koehl, Stephan Tillmann, "An
   Edge-Based Formulation for the Exact Computation of High-Order Zernike Moments of 2D Shapes
   and Images", arXiv:2607.11158, https://arxiv.org/abs/2607.11158. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11158.RadialPrimitives
public import Papers.arxiv_2607_11158.EdgeIntegrand
public import Papers.arxiv_2607_11158.MeshAndAlgorithm
public import Papers.arxiv_2607_11158.QuaternionMoments

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Concrete, zero-`sorry` counterexamples and exact repairs for sign, parameter, normalization,
and boundary discrepancies in `Zernike2D.tex`
(`arXiv:2607.11158v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Completeness prefactor (`Zernike2D.tex:124, 288`)**: `completeness_extra_sqrt_counterexample`,
   contrasting with `Zernike.hasSum_repr` (`completeness_l2_repair`) and `eq:reconC`.
2. **Swapped Jacobi parameters (`Zernike2D.tex:461`, `eq:jacobi`)**:
   `jacobi_swapped_params_counterexample` and `jacobi_params_repair`.
3. **Omitted signed-area factor $C$ in `A_n^m(t)` (`Zernike2D.tex:492`)**:
   `edgeIntegrand_missing_area_factor_counterexample` and `edgeIntegrand_area_factor_repair`.
4. **Double-counted $\epsilon_{AB}$ factor (`Zernike2D.tex:418, 445-446, 550`)**:
   `double_sign_epsilon_edge_counterexample` and `double_sign_epsilon_triangle_counterexample`.
5. **Discrete pixel moment normalization mismatch (`Zernike2D.tex:309` `eqn:imD2` vs. `eqn:imD1`)**:
   `pixelDiscreteMoment_ne_normalized_witness` (with exact conversion
   `pixelDiscreteMomentNormalized_eq_sqrt_mul` in `MeshAndAlgorithm.lean`).
6. **Noll Bessel integral boundary failure at $r = 1$ (`Zernike2D.tex:954`, `eqn:b0`)**:
   `bessel_noll_boundary_counterexample`.
-/

public section

namespace Papers.arxiv_2607_11158

open Finset Polynomial MeasureTheory Set TauCeti TauCeti.Green

/-! ### 1. Completeness Prefactor Discrepancy (`Zernike2D.tex:288`) -/

private lemma integral_closedBall_one :
    (∫ _z in Metric.closedBall (0 : ℂ) 1, (1 : ℝ)) = Real.pi := by
  have hcb : Metric.closedBall (0 : ℂ) 1 = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} := by
    ext z; simp [dist_eq_norm]
  rw [hcb, TauCeti.integral_annulus_eq_integral_circleMap (le_rfl (a := (0 : ℝ))) zero_le_one
    continuousOn_const]
  simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, mul_one,
    intervalIntegral.integral_mul_const, integral_id]
  norm_num; ring

private lemma moment_zero_zero_const_one :
    Zernike.moment 0 0 (fun _ ↦ (1 : ℂ)) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
  rw [Zernike.moment_def]
  have hconst : ∀ w : ℂ, (1 : ℂ) * starRingEnd ℂ (Zernike.basis 0 0 w) =
      ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) := fun w ↦ by
    rw [one_mul, Zernike.basis_zero_zero, Complex.conj_ofReal]
  have hvol : (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) 1) = Real.pi := by
    simpa [MeasureTheory.setIntegral_const] using integral_closedBall_one
  simp_rw [hconst, MeasureTheory.setIntegral_const, hvol, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [Real.sqrt_inv]
  calc Real.pi * (Real.sqrt Real.pi)⁻¹
      = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt Real.pi)⁻¹ := by
          rw [Real.mul_self_sqrt Real.pi_pos.le]
    _ = Real.sqrt Real.pi := by rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]

/-- Counterexample to the extra $\sqrt{(n+1)/\pi}$ prefactor in `Zernike2D.tex:288`: for
$f \equiv 1$ on the closed unit disk and $(n, m) = (0, 0)$, multiplying
`Zernike.moment 0 0 (fun _ ↦ 1) * Zernike.basis 0 0 z` by $\sqrt{1/\pi}$ yields
$\pi^{-1/2} \neq 1$, whereas the product without the extra prefactor equals `1`. -/
theorem completeness_extra_sqrt_counterexample (z : ℂ) :
    ((Real.sqrt ((0 + 1 : ℝ) / Real.pi) : ℝ) : ℂ) *
        Zernike.moment 0 0 (fun _ ↦ (1 : ℂ)) * Zernike.basis 0 0 z =
      ((Real.sqrt Real.pi)⁻¹ : ℂ) ∧
    ((Real.sqrt ((0 + 1 : ℝ) / Real.pi) : ℝ) : ℂ) *
        Zernike.moment 0 0 (fun _ ↦ (1 : ℂ)) * Zernike.basis 0 0 z ≠ 1 ∧
    Zernike.moment 0 0 (fun _ ↦ (1 : ℂ)) * Zernike.basis 0 0 z = 1 := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hprod : Zernike.moment 0 0 (fun _ ↦ (1 : ℂ)) * Zernike.basis 0 0 z = 1 := by
    rw [moment_zero_zero_const_one, Zernike.basis_zero_zero, Real.sqrt_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hsqrt_pos.ne', Complex.ofReal_one]
  have hextra :
      ((Real.sqrt ((0 + 1 : ℝ) / Real.pi) : ℝ) : ℂ) *
          Zernike.moment 0 0 (fun _ ↦ (1 : ℂ)) * Zernike.basis 0 0 z =
        ((Real.sqrt Real.pi)⁻¹ : ℂ) := by
    rw [mul_assoc, hprod, mul_one, zero_add, one_div, Real.sqrt_inv, Complex.ofReal_inv]
  have hne : ((Real.sqrt Real.pi)⁻¹ : ℂ) ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal, Complex.one_re] at hre
    have hreal : (Real.sqrt Real.pi)⁻¹ = 1 := by
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi ≠ 0 :=
        mul_ne_zero hsqrt_pos.ne' hsqrt_pos.ne'
      field_simp [hsqrt_pos.ne'] at hre ⊢; linarith
    have hsqrt_gt : 1 < Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
    have hinv_lt : (Real.sqrt Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
    linarith
  exact ⟨hextra, hextra ▸ hne, hprod⟩

/-- Sharp $L^2(\overline{\mathbb{D}})$ completeness repair for `Zernike2D.tex:288`: every
$f \in L^2(\overline{\mathbb{D}})$ expands unconditionally as
$\sum_{(n,m)} c_n^m(f)\, Z_n^m$ without an extra $\sqrt{(n+1)/\pi}$ prefactor. -/
theorem completeness_l2_repair
    (f : Lp ℂ 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1))) :
    HasSum (fun idx : Zernike.Index ↦
      Zernike.moment idx.1.1 idx.1.2 f • Zernike.basisLp idx) f :=
  Zernike.hasSum_repr f

/-! ### 2. Swapped Jacobi Parameters Discrepancy (`Zernike2D.tex:461`, `eq:jacobi`) -/

/-- Counterexample to `eq:jacobi` (`Zernike2D.tex:461`): at `(n, m) = (3, 1)` and `r = 1 / 2`,
the swapped parameter order `(α, β) = (0, m)` yields `-1 / 8 ≠ -5 / 8 = R_3^1(1 / 2)`, whereas
the repaired order `(α, β) = (m, 0)` matches `R_3^1(1 / 2) = -5 / 8`. -/
theorem jacobi_swapped_params_counterexample :
    (Zernike.radialPoly ℝ 3 1).eval (1 / 2) ≠
      (-1 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ 1 *
        (Polynomial.jacobiPoly ℝ 0 1 1).eval (1 - 2 * (1 / 2 : ℝ) ^ 2) ∧
    (Zernike.radialPoly ℝ 3 1).eval (1 / 2) =
      (-1 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ 1 *
        (Polynomial.jacobiPoly ℝ 1 0 1).eval (1 - 2 * (1 / 2 : ℝ) ^ 2) := by
  rw [Zernike.radialPoly_three_one, Polynomial.jacobiPoly_one, Polynomial.jacobiPoly_one]
  norm_num

/-- Sharp shifted Jacobi representation repairing `eq:jacobi` (`Zernike2D.tex:461`) for all
characteristic-zero fields `K` and admissible `(n, m)`. -/
theorem jacobi_params_repair (K : Type*) [Field K] [CharZero K] {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) (r : K) :
    (Zernike.radialPoly K n m).eval r =
      (-1 : K) ^ ((n - m.natAbs) / 2) * r ^ m.natAbs *
        (Polynomial.jacobiPoly K (m.natAbs : K) 0 ((n - m.natAbs) / 2)).eval (1 - 2 * r ^ 2) := by
  simpa [eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_sub, eval_one, eval_ofNat] using
    congrArg (Polynomial.eval r) (Zernike.radialPoly_eq_jacobiPoly K hm he)

/-! ### 3. Omitted Signed-Area Factor `C` in `A_n^m(t)` (`Zernike2D.tex:492`) -/

/-- Counterexample to the omitted signed-area factor $C$ in the unnumbered display at
`Zernike2D.tex:492`: for `(n, m) = (0, 0)`, `A = 1`, `B = Complex.I`, and `t = 0`, we have
`signedTriangleArea 1 Complex.I = 1 / 2` and `(edgeIntegrandPoly 0 0 1 Complex.I).eval 0 = 1 / 4`,
whereas omitting $C$ yields `V_0^0(|P(0)|^2) * 1 = 1 / 2 ≠ 1 / 4`. -/
theorem edgeIntegrand_missing_area_factor_counterexample :
    signedTriangleArea 1 Complex.I = 1 / 2 ∧
    (edgeIntegrandPoly 0 0 1 Complex.I).eval 0 = (1 / 4 : ℂ) ∧
    (((radialPrimitiveSqPart 0 0).eval (Complex.normSq (edgePoint 1 Complex.I 0)) : ℝ) : ℂ) * 1 =
      (1 / 2 : ℂ) ∧
    (edgeIntegrandPoly 0 0 1 Complex.I).eval 0 ≠
      (((radialPrimitiveSqPart 0 0).eval (Complex.normSq (edgePoint 1 Complex.I 0)) : ℝ) : ℂ) *
        1 := by
  have hC : signedTriangleArea 1 Complex.I = 1 / 2 := by simp [signedTriangleArea_apply]
  have hsq : radialPrimitiveSqPart 0 0 = C ((2 : ℝ)⁻¹) := by
    simpa using radialPrimitiveSqPart_self 0
  have hpoly : (edgeIntegrandPoly 0 0 1 Complex.I).eval 0 = (1 / 4 : ℂ) := by
    rw [edgeIntegrandPoly_def, hC, hsq, Polynomial.map_C, Polynomial.C_comp, edgeAzimuthPoly_def]
    simp only [eval_mul, eval_C, le_refl, ↓reduceIte, Int.natAbs_zero, pow_zero, mul_one,
      Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_ofNat]
    norm_num
  have hnoC :
      (((radialPrimitiveSqPart 0 0).eval (Complex.normSq (edgePoint 1 Complex.I 0)) : ℝ) : ℂ) *
          1 = (1 / 2 : ℂ) := by
    rw [hsq, eval_C]; norm_num
  refine ⟨hC, hpoly, hnoC, ?_⟩
  rw [hpoly, hnoC]; norm_num

/-- Sharp evaluation of `edgeIntegrandPoly` restoring the signed-area prefactor
$C = \mathrm{signedTriangleArea}\, A\, B$. -/
theorem edgeIntegrand_area_factor_repair (n : ℕ) (m : ℤ) (A B : ℂ) (t : ℝ) :
    (edgeIntegrandPoly n m A B).eval (t : ℂ) =
      (signedTriangleArea A B : ℂ) *
        (((radialPrimitiveSqPart n m).eval (Complex.normSq (edgePoint A B t)) : ℝ) : ℂ) *
        (if 0 ≤ m then (starRingEnd ℂ (edgePoint A B t)) ^ m.natAbs
         else (edgePoint A B t) ^ m.natAbs) := by
  have hmap : ((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).eval
      (Complex.normSq (edgePoint A B t) : ℂ) =
      (((radialPrimitiveSqPart n m).eval (Complex.normSq (edgePoint A B t)) : ℝ) : ℂ) := by
    rw [Polynomial.eval_map_algebraMap, ← Complex.coe_algebraMap,
      Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, Complex.coe_algebraMap]
  rw [edgeIntegrandPoly_def, eval_mul, eval_mul, eval_C, eval_comp, eval_edgeSqPoly,
    eval_edgeAzimuthPoly, hmap]

/-! ### 4. Double-Counted $\epsilon_{AB}$ Factor (`Zernike2D.tex:418, 445-446, 550`) -/

private lemma edgeContribution_zero_zero (A B : ℂ) :
    edgeContribution 0 0 A B =
      ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) * (signedTriangleArea A B : ℂ) := by
  rw [edgeContribution_def, edgeIntegrandPoly_def, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    radialPrimitiveSqPart_self, edgeAzimuthPoly_def]
  simp only [Nat.cast_zero, zero_add, one_div, Polynomial.map_C, Polynomial.C_comp, Int.natAbs_zero,
    pow_zero, le_refl, ↓reduceIte, mul_one, eval_mul, eval_C, intervalIntegral.integral_const,
    sub_neg_eq_add, one_add_one_eq_two, Complex.real_smul, Complex.coe_algebraMap,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

private lemma sqrt_inv_pi_ne_zero : ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) ≠ 0 := by
  have hpos : 0 < Real.sqrt Real.pi⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr Real.pi_pos)
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Single-edge counterexample to the extra $\epsilon_{AB}$ factor in `Zernike2D.tex:418, 445-446,
550`: on the clockwise origin triangle $(0, 1, -i)$ with `signedTriangleArea 1 (-Complex.I) = -1/2`,
`edgeContribution 0 0 1 (-Complex.I)` already equals the signed triangle integral
$-\frac{1}{2}\pi^{-1/2}$, whereas multiplying by $\epsilon_{AB} = -1$ flips its sign to
$+\frac{1}{2}\pi^{-1/2}$. -/
theorem double_sign_epsilon_edge_counterexample :
    signedTriangleArea 1 (-Complex.I) = -1 / 2 ∧
    edgeContribution 0 0 1 (-Complex.I) = -((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) / 2 ∧
    ((Real.sign (signedTriangleArea 1 (-Complex.I)) : ℝ) : ℂ) *
        edgeContribution 0 0 1 (-Complex.I) =
      ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) / 2 ∧
    ((Real.sign (signedTriangleArea 1 (-Complex.I)) : ℝ) : ℂ) *
        edgeContribution 0 0 1 (-Complex.I) ≠
      edgeContribution 0 0 1 (-Complex.I) := by
  have hC : signedTriangleArea 1 (-Complex.I) = -1 / 2 := by simp [signedTriangleArea_apply]
  have hsign : Real.sign (signedTriangleArea 1 (-Complex.I)) = -1 := by
    rw [hC, Real.sign_of_neg (by norm_num)]
  have htrue : edgeContribution 0 0 1 (-Complex.I) = -((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) / 2 := by
    rw [edgeContribution_zero_zero, hC]; push_cast; ring
  have hdouble :
      ((Real.sign (signedTriangleArea 1 (-Complex.I)) : ℝ) : ℂ) *
          edgeContribution 0 0 1 (-Complex.I) =
        ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) / 2 := by
    rw [hsign, htrue]; push_cast; ring
  have hne : ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) / 2 ≠ -((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) / 2 := by
    intro heq
    exact sqrt_inv_pi_ne_zero (by linear_combination heq)
  exact ⟨hC, htrue, hdouble, hdouble ▸ htrue ▸ hne⟩

/-- Three-edge counterexample inside the closed unit disk not containing the origin: for the
positively oriented triangle with vertices `P₀ = ⟨1/2, 1/4⟩`, `P₁ = ⟨1/2, 1/2⟩`, `P₂ = ⟨1/4, 1/2⟩`,
the unsign-multiplied edge sum equals the exact Zernike moment $\frac{1}{32}\pi^{-1/2}$, whereas
multiplying each edge by $\epsilon_{AB} = \mathrm{sign}(A(\sigma_{AB}))$ yields
$\frac{7}{32}\pi^{-1/2}$. -/
theorem double_sign_epsilon_triangle_counterexample :
    let P₀ : ℂ := ⟨1 / 2, 1 / 4⟩
    let P₁ : ℂ := ⟨1 / 2, 1 / 2⟩
    let P₂ : ℂ := ⟨1 / 4, 1 / 2⟩
    (0 : ℂ) ∉ convexHull ℝ ({P₀, P₁, P₂} : Set ℂ) ∧
    convexHull ℝ ({P₀, P₁, P₂} : Set ℂ) ⊆ Metric.closedBall (0 : ℂ) 1 ∧
    edgeContribution 0 0 P₀ P₁ + edgeContribution 0 0 P₁ P₂ + edgeContribution 0 0 P₂ P₀ =
      Zernike.moment 0 0 ((convexHull ℝ ({P₀, P₁, P₂} : Set ℂ)).indicator (fun _ ↦ (1 : ℂ))) ∧
    edgeContribution 0 0 P₀ P₁ + edgeContribution 0 0 P₁ P₂ + edgeContribution 0 0 P₂ P₀ =
      ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) * (1 / 32 : ℂ) ∧
    ((Real.sign (signedTriangleArea P₀ P₁) : ℝ) : ℂ) * edgeContribution 0 0 P₀ P₁ +
        ((Real.sign (signedTriangleArea P₁ P₂) : ℝ) : ℂ) * edgeContribution 0 0 P₁ P₂ +
        ((Real.sign (signedTriangleArea P₂ P₀) : ℝ) : ℂ) * edgeContribution 0 0 P₂ P₀ =
      ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) * (7 / 32 : ℂ) ∧
    ((Real.sign (signedTriangleArea P₀ P₁) : ℝ) : ℂ) * edgeContribution 0 0 P₀ P₁ +
        ((Real.sign (signedTriangleArea P₁ P₂) : ℝ) : ℂ) * edgeContribution 0 0 P₁ P₂ +
        ((Real.sign (signedTriangleArea P₂ P₀) : ℝ) : ℂ) * edgeContribution 0 0 P₂ P₀ ≠
      Zernike.moment 0 0 ((convexHull ℝ ({P₀, P₁, P₂} : Set ℂ)).indicator (fun _ ↦ (1 : ℂ))) := by
  intro P₀ P₁ P₂
  have hnot0 : (0 : ℂ) ∉ convexHull ℝ ({P₀, P₁, P₂} : Set ℂ) := by
    have hsub : convexHull ℝ ({P₀, P₁, P₂} : Set ℂ) ⊆ {z : ℂ | 1 / 4 ≤ z.re} := by
      refine convexHull_min ?_ ?_
      · rintro z (rfl | rfl | rfl) <;> norm_num [P₀, P₁, P₂]
      · intro x hx y hy a b ha hb hab
        simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
        nlinarith
    intro h0; exact absurd (hsub h0) (by norm_num)
  have hdisk : convexHull ℝ ({P₀, P₁, P₂} : Set ℂ) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    refine convexHull_min ?_ (convex_closedBall (0 : ℂ) 1)
    rintro z (rfl | rfl | rfl) <;>
      · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_def, ← Real.sqrt_one]
        refine Real.sqrt_le_sqrt ?_
        norm_num [P₀, P₁, P₂, Complex.normSq_apply]
  have hsum_eq_mom :
      edgeContribution 0 0 P₀ P₁ + edgeContribution 0 0 P₁ P₂ + edgeContribution 0 0 P₂ P₀ =
        Zernike.moment 0 0
          ((convexHull ℝ ({P₀, P₁, P₂} : Set ℂ)).indicator (fun _ ↦ (1 : ℂ))) := by
    have htri_re := green_triangle P₀ P₁ P₂ isOpen_univ (subset_univ _)
      ((contDiff_zernikeGreenFormP 0 0).of_le (by simp)).contDiffOn
      ((contDiff_zernikeGreenFormQ 0 0).of_le (by simp)).contDiffOn
    have htri_im := green_triangle P₀ P₁ P₂ isOpen_univ (subset_univ _)
      ((contDiff_zernikeGreenFormPIm 0 0).of_le (by simp)).contDiffOn
      ((contDiff_zernikeGreenFormQIm 0 0).of_le (by simp)).contDiffOn
    have hdet : triangleDet P₀ P₁ P₂ = 1 / 16 := by
      simp [triangleDet_def, P₀, P₁, P₂]; norm_num
    have hsign_det : Real.sign (triangleDet P₀ P₁ P₂) = 1 := by
      rw [hdet, Real.sign_of_pos (by norm_num)]
    have hre := htri_re.2
    rw [curveIntegral_zernikeGreenForm_segment_eq, curveIntegral_zernikeGreenForm_segment_eq,
      curveIntegral_zernikeGreenForm_segment_eq, hsign_det, one_mul, sub_eq_add_neg,
      ← Complex.neg_re, ← edgeContribution_swap] at hre
    have him := htri_im.2
    rw [curveIntegral_zernikeGreenFormIm_segment_eq, curveIntegral_zernikeGreenFormIm_segment_eq,
      curveIntegral_zernikeGreenFormIm_segment_eq, hsign_det, one_mul, sub_eq_add_neg,
      ← Complex.neg_im, ← edgeContribution_swap] at him
    simp_rw [curl_zernikeGreenForm_eq] at hre
    simp_rw [curl_zernikeGreenFormIm_eq] at him
    let T := convexHull ℝ ({P₀, P₁, P₂} : Set ℂ)
    have hT_comp : IsCompact T := ({P₀, P₁, P₂} : Set ℂ).toFinite.isCompact_convexHull ℝ
    have hint_T : IntegrableOn (fun z : ℂ ↦ starRingEnd ℂ (Zernike.basis 0 0 z)) T :=
      (Complex.conjCLE.continuous.comp
        (Zernike.continuous_basis 0 0)).continuousOn.integrableOn_compact hT_comp
    have hmom : Zernike.moment 0 0 (T.indicator (fun _ ↦ (1 : ℂ))) =
        ∫ z in T, starRingEnd ℂ (Zernike.basis 0 0 z) := by
      rw [Zernike.moment_def]
      have hind : (fun z : ℂ ↦
            T.indicator (fun _ ↦ (1 : ℂ)) z * starRingEnd ℂ (Zernike.basis 0 0 z)) =
          T.indicator (fun z : ℂ ↦ starRingEnd ℂ (Zernike.basis 0 0 z)) := by
        ext z; by_cases hz : z ∈ T <;> simp [hz]
      rw [hind, setIntegral_indicator hT_comp.measurableSet, inter_eq_right.mpr hdisk]
    rw [hmom]
    apply Complex.ext
    · rw [Complex.add_re, Complex.add_re, hre]
      change (∫ z in T, (starRingEnd ℂ (Zernike.basis 0 0 z)).re) =
        Complex.reCLM (∫ z in T, starRingEnd ℂ (Zernike.basis 0 0 z))
      rw [← Complex.reCLM.integral_comp_comm hint_T]
      rfl
    · rw [Complex.add_im, Complex.add_im, him]
      change (∫ z in T, (starRingEnd ℂ (Zernike.basis 0 0 z)).im) =
        Complex.imCLM (∫ z in T, starRingEnd ℂ (Zernike.basis 0 0 z))
      rw [← Complex.imCLM.integral_comp_comm hint_T]
      rfl
  have hC01 : signedTriangleArea P₀ P₁ = 1 / 16 := by
    simp [signedTriangleArea_apply, P₀, P₁]; norm_num
  have hC12 : signedTriangleArea P₁ P₂ = 1 / 16 := by
    simp [signedTriangleArea_apply, P₁, P₂]; norm_num
  have hC20 : signedTriangleArea P₂ P₀ = -3 / 32 := by
    simp [signedTriangleArea_apply, P₂, P₀]; norm_num
  have hs01 : Real.sign (signedTriangleArea P₀ P₁) = 1 := by
    rw [hC01, Real.sign_of_pos (by norm_num)]
  have hs12 : Real.sign (signedTriangleArea P₁ P₂) = 1 := by
    rw [hC12, Real.sign_of_pos (by norm_num)]
  have hs20 : Real.sign (signedTriangleArea P₂ P₀) = -1 := by
    rw [hC20, Real.sign_of_neg (by norm_num)]
  have htrue_val :
      edgeContribution 0 0 P₀ P₁ + edgeContribution 0 0 P₁ P₂ + edgeContribution 0 0 P₂ P₀ =
        ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) * (1 / 32 : ℂ) := by
    rw [edgeContribution_zero_zero, edgeContribution_zero_zero, edgeContribution_zero_zero,
      hC01, hC12, hC20]
    push_cast; ring
  have hdouble_val :
      ((Real.sign (signedTriangleArea P₀ P₁) : ℝ) : ℂ) * edgeContribution 0 0 P₀ P₁ +
        ((Real.sign (signedTriangleArea P₁ P₂) : ℝ) : ℂ) * edgeContribution 0 0 P₁ P₂ +
        ((Real.sign (signedTriangleArea P₂ P₀) : ℝ) : ℂ) * edgeContribution 0 0 P₂ P₀ =
        ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) * (7 / 32 : ℂ) := by
    rw [hs01, hs12, hs20, edgeContribution_zero_zero, edgeContribution_zero_zero,
      edgeContribution_zero_zero, hC01, hC12, hC20]
    push_cast; ring
  have hne : ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) * (7 / 32 : ℂ) ≠
      ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) * (1 / 32 : ℂ) := by
    intro heq
    have hdiff : ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) * (6 / 32 : ℂ) = 0 := by linear_combination heq
    exact sqrt_inv_pi_ne_zero ((mul_eq_zero.mp hdiff).resolve_right (by norm_num))
  refine ⟨hnot0, hdisk, hsum_eq_mom, htrue_val, hdouble_val, ?_⟩
  rw [hdouble_val, ← hsum_eq_mom, htrue_val]
  exact hne

/-! ### 5. Discrete Pixel Moment Normalization Mismatch (`Zernike2D.tex:309`, `eqn:imD2`) -/

/-- Witness contrasting the unnormalized point-mass discrete moment `pixelDiscreteMoment`
(`eqn:imD2` at `Zernike2D.tex:309`) with the $L^2$-normalized point-mass formula
`pixelDiscreteMomentNormalized` (`eqn:imD1` at `Zernike2D.tex:304`): on a $2 \times 2$
constant-`1` raster image at $(n, m) = (0, 0)$, `eqn:imD2` evaluates to `1`, whereas
`pixelDiscreteMomentNormalized` evaluates to `√(π⁻¹) ≠ 1`. -/
theorem pixelDiscreteMoment_ne_normalized_witness :
    pixelDiscreteMoment 0 0 2 2 (fun _ _ ↦ 1) = 1 ∧
    pixelDiscreteMomentNormalized 0 0 2 2 (fun _ _ ↦ 1) =
      ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) ∧
    pixelDiscreteMoment 0 0 2 2 (fun _ _ ↦ 1) ≠
      pixelDiscreteMomentNormalized 0 0 2 2 (fun _ _ ↦ 1) := by
  have hnorm : pixelDiscreteMomentNormalized 0 0 2 2 (fun _ _ ↦ 1) =
      ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) := by
    rw [pixelDiscreteMomentNormalized_def]
    dsimp only
    simp only [Fin.sum_univ_two, Zernike.basis_zero_zero, Complex.conj_ofReal, one_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    have h4 : (((2 : ℂ) * 2)⁻¹) * ((((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) +
        ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ)) +
        (((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) + ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ))) =
        ((Real.sqrt Real.pi⁻¹ : ℝ) : ℂ) := by ring
    exact h4
  have hunnorm : pixelDiscreteMoment 0 0 2 2 (fun _ _ ↦ 1) = 1 := by
    rw [pixelDiscreteMoment_def]
    dsimp only
    rw [show Zernike.radialSqPart ℝ 0 0 = 1 from Zernike.radialSqPart_self ℝ 0]
    simp only [Polynomial.eval_one, Complex.ofReal_one, le_refl, ↓reduceIte,
      Int.natAbs_zero, pow_zero, mul_one, Fin.sum_univ_two, Nat.cast_mul, Nat.cast_ofNat]
    norm_num
  refine ⟨hunnorm, hnorm, ?_⟩
  rw [hunnorm, hnorm]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.one_re, Complex.ofReal_re] at hre
  have hsqrt_gt : 1 < Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  have hinv_lt : (Real.sqrt Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
  rw [Real.sqrt_inv] at hre
  linarith

/-! ### 6. Noll Bessel Integral Boundary Failure at `r = 1` (`Zernike2D.tex:954`, `eqn:b0`) -/

/-- Counterexample to applying Noll's Bessel integral `eqn:b0` (`Zernike2D.tex:954`) on the
boundary $r = 1$ of the closed unit disk $D = \{r \le 1\}$ (`Zernike2D.tex:257`): for
`(n, m) = (0, 0)` and `r = 1`, the improper integral $\int_0^{+\infty} J_1(x) J_0(x)\,dx$
converges to `1 / 2`, whereas $R_0^0(1) = 1 \ne 1 / 2$. (Proposition 1 is proved independently in
`RadialPrimitives.lean` via algebraic recurrences rather than `eqn:b0`.) -/
theorem bessel_noll_boundary_counterexample :
    (Zernike.radialPoly ℝ 0 0).eval 1 = 1 ∧
    Filter.Tendsto (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, Real.besselJ 1 x * Real.besselJ 0 x)
      Filter.atTop (nhds (1 / 2 : ℝ)) ∧
    (1 / 2 : ℝ) ≠ (Zernike.radialPoly ℝ 0 0).eval 1 := by
  have hr0 : (Zernike.radialPoly ℝ 0 0).eval 1 = 1 := by
    rw [Zernike.radialPoly_zero_zero, Polynomial.eval_one]
  have hint_eq : ∀ T : ℝ,
      (∫ x in (0 : ℝ)..T, Real.besselJ 1 x * Real.besselJ 0 x) =
        (1 - (Real.besselJ 0 T) ^ 2) / 2 := by
    intro T
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t : ℝ ↦ (-(1 / 2 : ℝ)) * (Real.besselJ 0 t) ^ 2)
          (Real.besselJ 1 x * Real.besselJ 0 x) x := by
      intro x _
      have h0 := Real.hasDerivAt_besselJ_zero x
      have hsq : HasDerivAt (fun t : ℝ ↦ (Real.besselJ 0 t) ^ 2)
          (2 * Real.besselJ 0 x * (-Real.besselJ 1 x)) x := by
        simpa [pow_one] using h0.fun_pow 2
      simpa [mul_comm, mul_assoc] using (hsq.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    have hcont : Continuous fun x : ℝ ↦ Real.besselJ 1 x * Real.besselJ 0 x :=
      ((by simpa using Real.continuous_besselJ_int 1 :
          Continuous fun x : ℝ ↦ Real.besselJ 1 x)).mul
        (by simpa using Real.continuous_besselJ_int 0)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 T)
    rw [hftc, show Real.besselJ 0 0 = 1 by rw [Real.besselJ_zero]; simp]
    ring
  have htend :
      Filter.Tendsto (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, Real.besselJ 1 x * Real.besselJ 0 x)
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
    simp_rw [hint_eq]
    have hj0 : Filter.Tendsto (Real.besselJ 0) Filter.atTop (nhds 0) := by
      simpa using tendsto_besselJ_int_atTop 0
    have hlim : Filter.Tendsto (fun T : ℝ ↦ (1 - (Real.besselJ 0 T) ^ 2) / 2) Filter.atTop
        (nhds ((1 - (0 : ℝ) ^ 2) / 2)) :=
      ((tendsto_const_nhds.sub (hj0.pow 2)).div_const 2)
    simpa using hlim
  exact ⟨hr0, htend, by rw [hr0]; norm_num⟩

end Papers.arxiv_2607_11158
