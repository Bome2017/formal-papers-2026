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


public import Papers.arxiv_2607_11158.MeshAndAlgorithm
public import Papers.arxiv_2607_11158.QuaternionMoments
public import Papers.arxiv_2607_11158.RadialPrimitives
public import PaperLib.NumericalAnalysis.Quadrature.ClenshawCurtis.BanachQuadrature
public import TauCeti.Analysis.Green.Polygonal.Green
public import TauCeti.Analysis.Green.Jordan

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Quaternion Edge Polynomials, Clenshaw-Curtis Exactness, and Green Triangle/Raster Reduction

This module formalizes the quaternion-valued edge integrand polynomial, its degree bound $\le n$,
exact Clenshaw-Curtis quadrature over `Quaternion ℝ`, exact Green triangle and Jordan-polygon
reduction for uniform quaternion regions, and exact Algorithm 1 Clenshaw-Curtis quadrature for
quaternion (RGB color) raster images from `arXiv:2607.11158v1`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_11158

open Finset Polynomial MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

/-! ### Section 4: Quaternion Edge Polynomial, Clenshaw-Curtis Exactness, and Non-Conjugacy -/

private noncomputable def edgeXPoly (A B : ℂ) : ℝ[X] :=
  Polynomial.C ((A.re + B.re) / 2) + Polynomial.C ((B.re - A.re) / 2) * Polynomial.X

private noncomputable def edgeYPoly (A B : ℂ) : ℝ[X] :=
  Polynomial.C ((A.im + B.im) / 2) + Polynomial.C ((B.im - A.im) / 2) * Polynomial.X

private noncomputable def edgeNormSqPoly (A B : ℂ) : ℝ[X] :=
  edgeXPoly A B ^ 2 + edgeYPoly A B ^ 2

private noncomputable def edgeZPoly (m : ℤ) (A B : ℂ) : ℂ[X] :=
  if 0 ≤ m then
    (edgeXPoly A B).map (algebraMap ℝ ℂ) -
      Polynomial.C Complex.I * (edgeYPoly A B).map (algebraMap ℝ ℂ)
  else
    (edgeXPoly A B).map (algebraMap ℝ ℂ) +
      Polynomial.C Complex.I * (edgeYPoly A B).map (algebraMap ℝ ℂ)

private noncomputable def complexEdgePoly (n : ℕ) (m : ℤ) (A B : ℂ) : ℂ[X] :=
  Polynomial.C ((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
      ((A.re * B.im - A.im * B.re) / 2) : ℝ) : ℂ) *
    ((radialPrimitiveSqPart n m).comp (edgeNormSqPoly A B)).map (algebraMap ℝ ℂ) *
    (edgeZPoly m A B) ^ m.natAbs

/-- The quaternion-valued normalized Zernike edge polynomial on $[-1, 1]$ associated with a
directed edge $(A, B) \in \mathbb{C}^2$ along the space-diagonal axis $\mu$. -/
noncomputable def quatEdgePoly (n : ℕ) (m : ℤ) (A B : ℂ) : (Quaternion ℝ)[X] :=
  (complexEdgePoly n m A B).map embedComplexAlongMu.toRingHom

/-- The intensity-weighted quaternion edge polynomial $q_0 \cdot A_{n,m}^{\mathbb{H}}(t)$ for a
constant region intensity $q_0 \in \mathbb{H}$ along a directed edge $(A, B)$. -/
@[expose] noncomputable def quaternionEdgePoly (q₀ : Quaternion ℝ) (n : ℕ) (m : ℤ) (A B : ℂ) :
    (Quaternion ℝ)[X] :=
  Polynomial.C q₀ * quatEdgePoly n m A B

/-- Unapplied definitional expansion of `quaternionEdgePoly`. -/
theorem quaternionEdgePoly_def (q₀ : Quaternion ℝ) (n : ℕ) (m : ℤ) (A B : ℂ) :
    quaternionEdgePoly q₀ n m A B = Polynomial.C q₀ * quatEdgePoly n m A B := rfl

private lemma natDegree_edgeXPoly_le (A B : ℂ) : (edgeXPoly A B).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

private lemma natDegree_edgeYPoly_le (A B : ℂ) : (edgeYPoly A B).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

private lemma natDegree_edgeNormSqPoly_le (A B : ℂ) : (edgeNormSqPoly A B).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_pow_le.trans (by have := natDegree_edgeXPoly_le A B; omega)
  · exact Polynomial.natDegree_pow_le.trans (by have := natDegree_edgeYPoly_le A B; omega)

private lemma natDegree_edgeZPoly_le (m : ℤ) (A B : ℂ) : (edgeZPoly m A B).natDegree ≤ 1 := by
  rw [edgeZPoly]; split_ifs
  · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_map_le.trans (natDegree_edgeXPoly_le A B))
      ((Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_map_le.trans (natDegree_edgeYPoly_le A B))))
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_map_le.trans (natDegree_edgeXPoly_le A B))
      ((Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_map_le.trans (natDegree_edgeYPoly_le A B))))

/-- Degree bound $\deg(\mathrm{quatEdgePoly}\;n\;m\;A\;B) \le n$. -/
theorem natDegree_quatEdgePoly_le (n : ℕ) (m : ℤ) (A B : ℂ) :
    (quatEdgePoly n m A B).natDegree ≤ n := by
  dsimp only [quatEdgePoly]
  refine Polynomial.natDegree_map_le.trans ?_
  by_cases hm : m.natAbs ≤ n
  · rw [complexEdgePoly]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 :
        (Polynomial.C ((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
            ((A.re * B.im - A.im * B.re) / 2) : ℝ) : ℂ) *
          ((radialPrimitiveSqPart n m).comp (edgeNormSqPoly A B)).map (algebraMap ℝ ℂ)).natDegree ≤
          n - m.natAbs := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans
        (Polynomial.natDegree_comp_le.trans ?_))
      have hmul : (radialPrimitiveSqPart n m).natDegree * (edgeNormSqPoly A B).natDegree ≤
          ((n - m.natAbs) / 2) * 2 :=
        Nat.mul_le_mul (natDegree_radialPrimitiveSqPart_le n m) (natDegree_edgeNormSqPoly_le A B)
      omega
    have h2 : (edgeZPoly m A B ^ m.natAbs).natDegree ≤ m.natAbs :=
      Polynomial.natDegree_pow_le.trans
        ((Nat.mul_le_mul_left m.natAbs (natDegree_edgeZPoly_le m A B)).trans_eq (mul_one _))
    omega
  · simp [complexEdgePoly, radialPrimitiveSqPart_of_not_valid fun h ↦ hm h.1]

/-- Degree bound $\deg(\mathrm{quaternionEdgePoly}\;q_0\;n\;m\;A\;B) \le n$. -/
theorem natDegree_quaternionEdgePoly_le (q₀ : Quaternion ℝ) (n : ℕ) (m : ℤ) (A B : ℂ) :
    (quaternionEdgePoly q₀ n m A B).natDegree ≤ n := by
  rw [quaternionEdgePoly_def]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_quatEdgePoly_le n m A B)

/-- Exactness of $(N + 1)$-point Clenshaw-Curtis quadrature on $[-1, 1]$ for the quaternion edge
polynomial whenever $N \ge n$. -/
theorem clenshawCurtis_exact_quaternionEdgePoly (q₀ : Quaternion ℝ) {n N : ℕ} (hN : n ≤ N)
    (m : ℤ) (A B : ℂ) :
    Polynomial.Chebyshev.clenshawCurtisQuadratureE N
        (fun t : ℝ ↦
          (quaternionEdgePoly q₀ n m A B).eval (algebraMap ℝ (Quaternion ℝ) t)) =
      ∫ t in (-1 : ℝ)..1,
        (quaternionEdgePoly q₀ n m A B).eval (algebraMap ℝ (Quaternion ℝ) t) :=
  Polynomial.Chebyshev.clenshawCurtisQuadratureE_eq_integral_poly N
    ((natDegree_quaternionEdgePoly_le q₀ n m A B).trans hN)

private lemma eval_edgeXPoly (A B : ℂ) (t : ℝ) :
    (edgeXPoly A B).eval t = ((1 - t) * A.re + (1 + t) * B.re) / 2 := by
  simp only [edgeXPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X]; ring

private lemma eval_edgeYPoly (A B : ℂ) (t : ℝ) :
    (edgeYPoly A B).eval t = ((1 - t) * A.im + (1 + t) * B.im) / 2 := by
  simp only [edgeYPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X]; ring

private noncomputable def segPoint (A B : ℂ) (t : ℝ) : ℂ :=
  ((1 - t) / 2 : ℝ) • A + ((1 + t) / 2 : ℝ) • B

private lemma segPoint_re (A B : ℂ) (t : ℝ) :
    (segPoint A B t).re = (edgeXPoly A B).eval t := by
  rw [eval_edgeXPoly]
  simp only [segPoint, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

private lemma segPoint_im (A B : ℂ) (t : ℝ) :
    (segPoint A B t).im = (edgeYPoly A B).eval t := by
  rw [eval_edgeYPoly]
  simp only [segPoint, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring

private lemma eval_edgeNormSqPoly (A B : ℂ) (t : ℝ) :
    (edgeNormSqPoly A B).eval t = Complex.normSq (segPoint A B t) := by
  simp only [edgeNormSqPoly, Polynomial.eval_add, Polynomial.eval_mul, ← segPoint_re,
    ← segPoint_im, Complex.normSq_apply, sq]

private lemma eval_edgeZPoly (m : ℤ) (A B : ℂ) (t : ℝ) :
    (edgeZPoly m A B).eval (t : ℂ) =
      if 0 ≤ m then starRingEnd ℂ (segPoint A B t) else segPoint A B t := by
  rw [edgeZPoly]
  have hx : ((edgeXPoly A B).map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((segPoint A B t).re : ℂ) := by
    change ((edgeXPoly A B).map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ t) = _
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, segPoint_re]; rfl
  have hy : ((edgeYPoly A B).map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((segPoint A B t).im : ℂ) := by
    change ((edgeYPoly A B).map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ t) = _
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, segPoint_im]; rfl
  split_ifs
  · simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, hx, hy]
    apply Complex.ext <;> simp
  · simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, hx, hy]
    apply Complex.ext <;> simp

private noncomputable def zernikePotentialField (n : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  ((Real.sqrt (((n : ℝ) + 1) / Real.pi) *
      (radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
    (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs)

private noncomputable def zernikeFormP (n : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  (-(z.im : ℂ)) * zernikePotentialField n m z

private noncomputable def zernikeFormQ (n : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  (z.re : ℂ) * zernikePotentialField n m z

private lemma contDiff_ofReal_complex : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ)) :=
  (RCLike.ofRealCLM (K := ℂ)).contDiff

private lemma contDiff_zernikePotentialField (n : ℕ) (m : ℤ) :
    ContDiff ℝ ∞ (zernikePotentialField n m) := by
  have hnormSq : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z) := by
    have heq : (fun z : ℂ ↦ Complex.normSq z) =
        fun z : ℂ ↦ (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
      ext z; simp [Complex.normSq_apply, sq]
    rw [heq]; exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have heval : ContDiff ℝ ∞ (fun x : ℝ ↦ (radialPrimitiveSqPart n m).eval x) := by
    have hsum : (fun x : ℝ ↦ (radialPrimitiveSqPart n m).eval x) =
        fun x : ℝ ↦ ∑ i ∈ Finset.range ((radialPrimitiveSqPart n m).natDegree + 1),
          (radialPrimitiveSqPart n m).coeff i * x ^ i := by
      ext x; exact Polynomial.eval_eq_sum_range _
    rw [hsum]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  have haz : ContDiff ℝ ∞
      (fun z : ℂ ↦ if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs) := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte]; exact Complex.conjCLE.contDiff.pow m.natAbs
    · simp only [hm, ↓reduceIte]; exact contDiff_id.pow m.natAbs
  have hfun : zernikePotentialField n m = fun z : ℂ ↦
      ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
        (((radialPrimitiveSqPart n m).eval (Complex.normSq z) : ℝ) : ℂ) *
        (if 0 ≤ m then (starRingEnd ℂ z) ^ m.natAbs else z ^ m.natAbs) := by
    ext z; simp [zernikePotentialField, Complex.ofReal_mul]
  rw [hfun]
  exact (contDiff_const.mul (contDiff_ofReal_complex.comp (heval.comp hnormSq))).mul haz

private lemma contDiff_zernikeFormP_re (n : ℕ) (m : ℤ) :
    ContDiff ℝ 1 (fun z : ℂ ↦ (zernikeFormP n m z).re) :=
  (Complex.reCLM.contDiff.comp ((contDiff_ofReal_complex.comp Complex.imCLM.contDiff).neg.mul
    (contDiff_zernikePotentialField n m))).of_le (by decide)

private lemma contDiff_zernikeFormP_im (n : ℕ) (m : ℤ) :
    ContDiff ℝ 1 (fun z : ℂ ↦ (zernikeFormP n m z).im) :=
  (Complex.imCLM.contDiff.comp ((contDiff_ofReal_complex.comp Complex.imCLM.contDiff).neg.mul
    (contDiff_zernikePotentialField n m))).of_le (by decide)

private lemma contDiff_zernikeFormQ_re (n : ℕ) (m : ℤ) :
    ContDiff ℝ 1 (fun z : ℂ ↦ (zernikeFormQ n m z).re) :=
  (Complex.reCLM.contDiff.comp ((contDiff_ofReal_complex.comp Complex.reCLM.contDiff).mul
    (contDiff_zernikePotentialField n m))).of_le (by decide)

private lemma contDiff_zernikeFormQ_im (n : ℕ) (m : ℤ) :
    ContDiff ℝ 1 (fun z : ℂ ↦ (zernikeFormQ n m z).im) :=
  (Complex.imCLM.contDiff.comp ((contDiff_ofReal_complex.comp Complex.reCLM.contDiff).mul
    (contDiff_zernikePotentialField n m))).of_le (by decide)

private lemma radialPrimitiveSqPart_euler_id (n : ℕ) (m : ℤ) (u : ℝ) :
    ((m.natAbs : ℝ) + 2) * (radialPrimitiveSqPart n m).eval u +
      2 * u * (radialPrimitiveSqPart n m).derivative.eval u =
    (Zernike.radialSqPart ℝ n m).eval u := by
  rw [radialPrimitiveSqPart_def, Zernike.radialSqPart_def]
  split_ifs with h
  · rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
      Polynomial.eval_finsetSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ (n - m.natAbs) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨p, hp⟩ := h.2
    set d : ℕ := (n - m.natAbs) / 2 - k
    set c : ℝ := (-1 : ℝ) ^ k * (Zernike.radialCoeff n m.natAbs k : ℝ)
    have hden : (n : ℝ) - 2 * (k : ℝ) + 2 ≠ 0 := by
      have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
      linarith
    have hnum : ((m.natAbs : ℝ) + 2) + 2 * (d : ℝ) = (n : ℝ) - 2 * (k : ℝ) + 2 := by
      have hd_nat : m.natAbs + 2 + 2 * d = n - 2 * k + 2 := by omega
      have hcast : ((n - 2 * k + 2 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) + 2 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * k ≤ n)]; push_cast; ring
      calc ((m.natAbs : ℝ) + 2) + 2 * (d : ℝ) = ((m.natAbs + 2 + 2 * d : ℕ) : ℝ) := by
            push_cast; ring
        _ = (n : ℝ) - 2 * (k : ℝ) + 2 := by rw [hd_nat, hcast]
    rcases eq_or_ne d 0 with hd0 | hd0
    · simp only [hd0, pow_zero, mul_one, Polynomial.derivative_C, Polynomial.eval_zero,
        Polynomial.eval_C, mul_zero, add_zero]
      have hnum0 : (m.natAbs : ℝ) + 2 = (n : ℝ) - 2 * (k : ℝ) + 2 := by simpa [hd0] using hnum
      rw [hnum0, mul_div_cancel₀ _ hden]
    · have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd0)).symm
      simp only [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hpow : u ^ d = u * u ^ (d - 1) := by conv_lhs => rw [hd1, pow_succ']
      rw [hpow]
      calc ((m.natAbs : ℝ) + 2) * (c / ((n : ℝ) - 2 * (k : ℝ) + 2) * (u * u ^ (d - 1))) +
            2 * u * (c / ((n : ℝ) - 2 * (k : ℝ) + 2) * (d : ℝ) * u ^ (d - 1))
          = (((m.natAbs : ℝ) + 2) + 2 * (d : ℝ)) / ((n : ℝ) - 2 * (k : ℝ) + 2) *
              (c * (u * u ^ (d - 1))) := by ring
        _ = c * (u * u ^ (d - 1)) := by rw [hnum, div_self hden, one_mul]
  · simp

private lemma curl_zernikeForm_eq (n : ℕ) (m : ℤ) (z : ℂ) :
    ((TauCeti.Green.curl
        (fun w : ℂ ↦ (zernikeFormP n m w).re)
        (fun w : ℂ ↦ (zernikeFormQ n m w).re) z : ℝ) : ℂ) +
      Complex.I * ((TauCeti.Green.curl
        (fun w : ℂ ↦ (zernikeFormP n m w).im)
        (fun w : ℂ ↦ (zernikeFormQ n m w).im) z : ℝ) : ℂ) =
      starRingEnd ℂ (Zernike.basis n m z) := by
  let dNormSq : ℂ →L[ℝ] ℝ := (2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM
  have hnormSq : HasFDerivAt (fun w : ℂ ↦ Complex.normSq w) dNormSq z := by
    have heq : (fun w : ℂ ↦ Complex.normSq w) =
        fun w : ℂ ↦ (Complex.reCLM w) ^ 2 + (Complex.imCLM w) ^ 2 := by
      ext w; simp [Complex.normSq_apply, sq]
    rw [heq]
    convert ((Complex.reCLM.hasFDerivAt.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2)) using 1
    ext v
    simp only [dNormSq, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      smul_eq_mul]
    ring
  let V : ℝ → ℂ := fun t ↦ (((radialPrimitiveSqPart n m).eval t : ℝ) : ℂ)
  let dv : ℝ := (radialPrimitiveSqPart n m).derivative.eval (Complex.normSq z)
  have hVreal : HasFDerivAt (fun w : ℂ ↦ (radialPrimitiveSqPart n m).eval (Complex.normSq w))
      (dv • dNormSq) z :=
    ((radialPrimitiveSqPart n m).hasDerivAt (Complex.normSq z)).comp_hasFDerivAt z hnormSq
  have hVcomp : HasFDerivAt (fun w : ℂ ↦ V (Complex.normSq w))
      (Complex.ofRealCLM.comp (dv • dNormSq)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hVreal
  let W : ℂ → ℂ := fun w ↦ if 0 ≤ m then (starRingEnd ℂ w) ^ m.natAbs else w ^ m.natAbs
  let DW : ℂ →L[ℝ] ℂ :=
    if 0 ≤ m then
      ((m.natAbs : ℂ) * (starRingEnd ℂ z) ^ (m.natAbs - 1)) • Complex.conjCLE.toContinuousLinearMap
    else
      ((m.natAbs : ℂ) * z ^ (m.natAbs - 1)) • ContinuousLinearMap.id ℝ ℂ
  have hW : HasFDerivAt W DW z := by
    by_cases hm : 0 ≤ m
    · simp only [W, DW, hm, ↓reduceIte]; simpa using Complex.conjCLE.hasFDerivAt.pow m.natAbs
    · simp only [W, DW, hm, ↓reduceIte]; simpa using (hasFDerivAt_id z).pow m.natAbs
  set c : ℂ := ((Real.sqrt (((n : ℝ) + 1) / Real.pi) : ℝ) : ℂ)
  have hF : HasFDerivAt (zernikePotentialField n m)
      (c • (V (Complex.normSq z) • DW +
        W z • (Complex.ofRealCLM.comp (dv • dNormSq)))) z := by
    have hfun : zernikePotentialField n m = fun w : ℂ ↦ c * (V (Complex.normSq w) * W w) := by
      ext w; simp [zernikePotentialField, c, V, W, Complex.ofReal_mul, mul_assoc]
    rw [hfun]; exact (hVcomp.mul hW).const_smul c
  have hP := (Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt).neg.mul hF
  have hQ := (Complex.ofRealCLM.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).mul hF
  have hP_eq : (-⇑Complex.ofRealCLM ∘ ⇑Complex.imCLM * zernikePotentialField n m) =
      zernikeFormP n m := by
    ext w; simp [zernikeFormP]
  have hQ_eq : (⇑Complex.ofRealCLM ∘ ⇑Complex.reCLM * zernikePotentialField n m) =
      zernikeFormQ n m := by
    ext w; simp [zernikeFormQ]
  rw [hP_eq] at hP
  rw [hQ_eq] at hQ
  have hQre : HasFDerivAt (fun w : ℂ ↦ (zernikeFormQ n m w).re)
      (Complex.reCLM.comp (fderiv ℝ (zernikeFormQ n m) z)) z := by
    rw [hQ.fderiv]
    exact Complex.reCLM.hasFDerivAt.comp z hQ
  have hPre : HasFDerivAt (fun w : ℂ ↦ (zernikeFormP n m w).re)
      (Complex.reCLM.comp (fderiv ℝ (zernikeFormP n m) z)) z := by
    rw [hP.fderiv]
    exact Complex.reCLM.hasFDerivAt.comp z hP
  have hQim : HasFDerivAt (fun w : ℂ ↦ (zernikeFormQ n m w).im)
      (Complex.imCLM.comp (fderiv ℝ (zernikeFormQ n m) z)) z := by
    rw [hQ.fderiv]
    exact Complex.imCLM.hasFDerivAt.comp z hQ
  have hPim : HasFDerivAt (fun w : ℂ ↦ (zernikeFormP n m w).im)
      (Complex.imCLM.comp (fderiv ℝ (zernikeFormP n m) z)) z := by
    rw [hP.fderiv]
    exact Complex.imCLM.hasFDerivAt.comp z hP
  have hcurl_re :
      TauCeti.Green.curl (fun w : ℂ ↦ (zernikeFormP n m w).re)
        (fun w : ℂ ↦ (zernikeFormQ n m w).re) z =
      (fderiv ℝ (zernikeFormQ n m) z 1 - fderiv ℝ (zernikeFormP n m) z Complex.I).re := by
    rw [TauCeti.Green.curl, hQre.fderiv, hPre.fderiv]; simp
  have hcurl_im :
      TauCeti.Green.curl (fun w : ℂ ↦ (zernikeFormP n m w).im)
        (fun w : ℂ ↦ (zernikeFormQ n m w).im) z =
      (fderiv ℝ (zernikeFormQ n m) z 1 - fderiv ℝ (zernikeFormP n m) z Complex.I).im := by
    rw [TauCeti.Green.curl, hQim.fderiv, hPim.fderiv]; simp
  rw [hcurl_re, hcurl_im, mul_comm Complex.I, Complex.re_add_im, hQ.fderiv, hP.fderiv]
  have hDW_comb : (z.re : ℂ) * DW 1 + (z.im : ℂ) * DW Complex.I = (m.natAbs : ℂ) * W z := by
    rcases eq_or_ne m.natAbs 0 with hm0 | hm0
    · by_cases hm : 0 ≤ m <;> simp [DW, W, hm, hm0]
    · have hm1 : m.natAbs = (m.natAbs - 1) + 1 :=
        (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)).symm
      by_cases hm : 0 ≤ m
      · have hconj : (z.re : ℂ) + (z.im : ℂ) * -Complex.I = starRingEnd ℂ z := by
          apply Complex.ext <;> simp
        have hc1 : Complex.conjCLE.toContinuousLinearMap 1 = 1 := by simp
        have hcI : Complex.conjCLE.toContinuousLinearMap Complex.I = -Complex.I := by simp
        simp only [DW, W, hm, ↓reduceIte, smul_apply, hc1, hcI, smul_eq_mul]
        calc (z.re : ℂ) * ((m.natAbs : ℂ) * (starRingEnd ℂ z) ^ (m.natAbs - 1) * 1) +
              (z.im : ℂ) * ((m.natAbs : ℂ) * (starRingEnd ℂ z) ^ (m.natAbs - 1) * -Complex.I)
            = (m.natAbs : ℂ) * ((starRingEnd ℂ z) ^ (m.natAbs - 1) *
                ((z.re : ℂ) + (z.im : ℂ) * -Complex.I)) := by ring
          _ = (m.natAbs : ℂ) * (starRingEnd ℂ z) ^ m.natAbs := by
              rw [hconj, ← pow_succ, ← hm1]
      · simp only [DW, W, hm, ↓reduceIte, smul_apply, ContinuousLinearMap.coe_id', id_eq,
          smul_eq_mul]
        calc (z.re : ℂ) * ((m.natAbs : ℂ) * z ^ (m.natAbs - 1) * 1) +
              (z.im : ℂ) * ((m.natAbs : ℂ) * z ^ (m.natAbs - 1) * Complex.I)
            = (m.natAbs : ℂ) * (z ^ (m.natAbs - 1) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I)) := by
              ring
          _ = (m.natAbs : ℂ) * z ^ m.natAbs := by
              rw [Complex.re_add_im, ← pow_succ, ← hm1]
  have heuler := congrArg (fun x : ℝ ↦ (x : ℂ))
    (radialPrimitiveSqPart_euler_id n m (Complex.normSq z))
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat] at heuler
  simp only [dNormSq, add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    Function.comp_apply, Pi.neg_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Zernike.basis_apply, map_mul, Complex.conj_ofReal]
  have hstarW :
      starRingEnd ℂ (if 0 ≤ m then z ^ m.natAbs else (starRingEnd ℂ z) ^ m.natAbs) = W z := by
    by_cases hm : 0 ≤ m <;> simp [W, hm]
  have hF_def : zernikePotentialField n m z = c * (V (Complex.normSq z) * W z) := by
    simp [zernikePotentialField, c, V, W, Complex.ofReal_mul, mul_assoc]
  rw [hstarW, hF_def]
  calc (z.re : ℂ) * (c * (V (Complex.normSq z) * DW 1 +
          W z * (((dv : ℝ) : ℂ) * (2 * (z.re : ℂ) * 1 + 2 * (z.im : ℂ) * 0)))) +
        c * (V (Complex.normSq z) * W z) * 1 -
      ((-(z.im : ℂ)) * (c * (V (Complex.normSq z) * DW Complex.I +
          W z * (((dv : ℝ) : ℂ) * (2 * (z.re : ℂ) * 0 + 2 * (z.im : ℂ) * 1)))) +
        c * (V (Complex.normSq z) * W z) * -1)
      = c * (V (Complex.normSq z) * ((z.re : ℂ) * DW 1 + (z.im : ℂ) * DW Complex.I) +
          2 * V (Complex.normSq z) * W z +
          2 * (((z.re : ℂ) * (z.re : ℂ) + (z.im : ℂ) * (z.im : ℂ))) *
            ((dv : ℝ) : ℂ) * W z) := by
          ring
    _ = c * ((((m.natAbs : ℂ) + 2) * V (Complex.normSq z) +
          2 * (Complex.normSq z : ℂ) * ((dv : ℝ) : ℂ)) * W z) := by
          rw [hDW_comb]
          simp only [Complex.normSq_apply, Complex.ofReal_add, Complex.ofReal_mul]; ring
    _ = c * (((Zernike.radialSqPart ℝ n m).eval (Complex.normSq z) : ℝ) : ℂ) * W z := by
          dsimp [V, dv]; rw [heuler]; ring

private lemma radial_segment_oneForm_eq_zero (n : ℕ) (m : ℤ) (A : ℂ) :
    ((curveIntegral
        (TauCeti.Green.oneForm
          (fun w : ℂ ↦ (zernikeFormP n m w).re)
          (fun w : ℂ ↦ (zernikeFormQ n m w).re))
        (Path.segment 0 A) : ℝ) : ℂ) +
      Complex.I * ((curveIntegral
        (TauCeti.Green.oneForm
          (fun w : ℂ ↦ (zernikeFormP n m w).im)
          (fun w : ℂ ↦ (zernikeFormQ n m w).im))
        (Path.segment 0 A) : ℝ) : ℂ) = 0 := by
  rw [curveIntegral_segment, curveIntegral_segment]
  have h0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      TauCeti.Green.oneForm (fun w : ℂ ↦ (zernikeFormP n m w).re)
        (fun w : ℂ ↦ (zernikeFormQ n m w).re) (AffineMap.lineMap (0 : ℂ) A t) (A - 0) = 0 ∧
      TauCeti.Green.oneForm (fun w : ℂ ↦ (zernikeFormP n m w).im)
        (fun w : ℂ ↦ (zernikeFormQ n m w).im) (AffineMap.lineMap (0 : ℂ) A t) (A - 0) = 0 := by
    intro t _
    simp only [TauCeti.Green.oneForm_apply, AffineMap.lineMap_apply_module', sub_zero,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, add_zero, zernikeFormP,
      zernikeFormQ]
    constructor <;> ring
  rw [intervalIntegral.integral_congr fun t ht ↦ (h0 t ht).1,
    intervalIntegral.integral_congr fun t ht ↦ (h0 t ht).2]
  simp

private lemma edge_segment_oneForm_eq_complexEdgePoly (n : ℕ) (m : ℤ) (A B : ℂ) :
    ((curveIntegral
        (TauCeti.Green.oneForm
          (fun w : ℂ ↦ (zernikeFormP n m w).re)
          (fun w : ℂ ↦ (zernikeFormQ n m w).re))
        (Path.segment A B) : ℝ) : ℂ) +
      Complex.I * ((curveIntegral
        (TauCeti.Green.oneForm
          (fun w : ℂ ↦ (zernikeFormP n m w).im)
          (fun w : ℂ ↦ (zernikeFormQ n m w).im))
        (Path.segment A B) : ℝ) : ℂ) =
      ∫ t in (-1 : ℝ)..1, (complexEdgePoly n m A B).eval (t : ℂ) := by
  let gRe : ℝ → ℝ := fun t ↦ TauCeti.Green.oneForm (fun w : ℂ ↦ (zernikeFormP n m w).re)
    (fun w : ℂ ↦ (zernikeFormQ n m w).re) (AffineMap.lineMap A B t) (B - A)
  let gIm : ℝ → ℝ := fun t ↦ TauCeti.Green.oneForm (fun w : ℂ ↦ (zernikeFormP n m w).im)
    (fun w : ℂ ↦ (zernikeFormQ n m w).im) (AffineMap.lineMap A B t) (B - A)
  have hsubRe : (∫ t in (0 : ℝ)..1, gRe t) =
      ∫ t in (-1 : ℝ)..1, (1 / 2 : ℝ) * gRe ((1 / 2 : ℝ) * t + 1 / 2) := by
    have h := intervalIntegral.mul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (f := gRe) (c := 1 / 2) (d := 1 / 2)
    rw [show (1 / 2 : ℝ) * (-1 : ℝ) + 1 / 2 = 0 by norm_num,
      show (1 / 2 : ℝ) * (1 : ℝ) + 1 / 2 = 1 by norm_num] at h
    rw [← h, intervalIntegral.integral_const_mul]
  have hsubIm : (∫ t in (0 : ℝ)..1, gIm t) =
      ∫ t in (-1 : ℝ)..1, (1 / 2 : ℝ) * gIm ((1 / 2 : ℝ) * t + 1 / 2) := by
    have h := intervalIntegral.mul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (f := gIm) (c := 1 / 2) (d := 1 / 2)
    rw [show (1 / 2 : ℝ) * (-1 : ℝ) + 1 / 2 = 0 by norm_num,
      show (1 / 2 : ℝ) * (1 : ℝ) + 1 / 2 = 1 by norm_num] at h
    rw [← h, intervalIntegral.integral_const_mul]
  rw [curveIntegral_segment, curveIntegral_segment]
  change ((∫ t in (0 : ℝ)..1, gRe t : ℝ) : ℂ) + Complex.I * ((∫ t in (0 : ℝ)..1, gIm t : ℝ) : ℂ) =
    ∫ t in (-1 : ℝ)..1, (complexEdgePoly n m A B).eval (t : ℂ)
  rw [hsubRe, hsubIm]
  let γ : ℝ → ℂ := fun t ↦ AffineMap.lineMap A B ((1 / 2 : ℝ) * t + 1 / 2)
  have hγ : Continuous γ := by
    dsimp [γ]
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hIntRe : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * gRe ((1 / 2 : ℝ) * t + 1 / 2))
      volume (-1) 1 := by
    have hP := (contDiff_zernikeFormP_re n m).continuous
    have hQ := (contDiff_zernikeFormQ_re n m).continuous
    dsimp [gRe]; simp only [TauCeti.Green.oneForm_apply]
    exact (continuous_const.mul
      (((hP.comp hγ).mul continuous_const).add
        ((hQ.comp hγ).mul continuous_const))).intervalIntegrable (-1) 1
  have hIntIm : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * gIm ((1 / 2 : ℝ) * t + 1 / 2))
      volume (-1) 1 := by
    have hP := (contDiff_zernikeFormP_im n m).continuous
    have hQ := (contDiff_zernikeFormQ_im n m).continuous
    dsimp [gIm]; simp only [TauCeti.Green.oneForm_apply]
    exact (continuous_const.mul
      (((hP.comp hγ).mul continuous_const).add
        ((hQ.comp hγ).mul continuous_const))).intervalIntegrable (-1) 1
  have hIntReC : IntervalIntegrable
      (fun t : ℝ ↦ (((1 / 2 : ℝ) * gRe ((1 / 2 : ℝ) * t + 1 / 2) : ℝ) : ℂ)) volume (-1) 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hIntRe.1, Complex.ofRealCLM.integrable_comp hIntRe.2⟩
  have hIntImC : IntervalIntegrable
      (fun t : ℝ ↦ (((1 / 2 : ℝ) * gIm ((1 / 2 : ℝ) * t + 1 / 2) : ℝ) : ℂ)) volume (-1) 1 :=
    ⟨Complex.ofRealCLM.integrable_comp hIntIm.1, Complex.ofRealCLM.integrable_comp hIntIm.2⟩
  have hLiftRe :
      ((∫ t in (-1 : ℝ)..1, (1 / 2 : ℝ) * gRe ((1 / 2 : ℝ) * t + 1 / 2) : ℝ) : ℂ) =
      ∫ t in (-1 : ℝ)..1, (((1 / 2 : ℝ) * gRe ((1 / 2 : ℝ) * t + 1 / 2) : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.intervalIntegral_comp_comm hIntRe).symm
  have hLiftIm :
      ((∫ t in (-1 : ℝ)..1, (1 / 2 : ℝ) * gIm ((1 / 2 : ℝ) * t + 1 / 2) : ℝ) : ℂ) =
      ∫ t in (-1 : ℝ)..1, (((1 / 2 : ℝ) * gIm ((1 / 2 : ℝ) * t + 1 / 2) : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.intervalIntegral_comp_comm hIntIm).symm
  rw [hLiftRe, hLiftIm, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hIntReC (hIntImC.const_mul Complex.I)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hline : AffineMap.lineMap A B ((1 / 2 : ℝ) * t + 1 / 2) = segPoint A B t := by
    simp only [AffineMap.lineMap_apply_module', segPoint]
    apply Complex.ext <;> simp <;> ring
  dsimp [gRe, gIm]
  rw [hline, TauCeti.Green.oneForm_apply, TauCeti.Green.oneForm_apply]
  have hre_im :
      (((zernikeFormP n m (segPoint A B t)).re * (B - A).re +
          (zernikeFormQ n m (segPoint A B t)).re * (B - A).im : ℝ) : ℂ) +
        Complex.I * (((zernikeFormP n m (segPoint A B t)).im * (B - A).re +
          (zernikeFormQ n m (segPoint A B t)).im * (B - A).im : ℝ) : ℂ) =
      zernikeFormP n m (segPoint A B t) * ((B - A).re : ℂ) +
        zernikeFormQ n m (segPoint A B t) * ((B - A).im : ℂ) := by
    apply Complex.ext <;> simp
  have hcross :
      (-(segPoint A B t).im : ℂ) * ((B - A).re : ℂ) +
        ((segPoint A B t).re : ℂ) * ((B - A).im : ℂ) =
      ((A.re * B.im - A.im * B.re : ℝ) : ℂ) := by
    simp only [segPoint, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      zero_mul, sub_zero, add_zero, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    congr 1; ring
  simp only [Complex.ofReal_mul]
  rw [mul_left_comm Complex.I, ← mul_add, hre_im, zernikeFormP, zernikeFormQ]
  have hform :
      (-(segPoint A B t).im : ℂ) * zernikePotentialField n m (segPoint A B t) * ((B - A).re : ℂ) +
        ((segPoint A B t).re : ℂ) * zernikePotentialField n m (segPoint A B t) * ((B - A).im : ℂ) =
      ((A.re * B.im - A.im * B.re : ℝ) : ℂ) * zernikePotentialField n m (segPoint A B t) := by
    rw [← hcross]; ring
  rw [hform]
  have heval_sq :
      (((radialPrimitiveSqPart n m).comp (edgeNormSqPoly A B)).map (algebraMap ℝ ℂ)).eval
          (t : ℂ) =
        (((radialPrimitiveSqPart n m).eval (Complex.normSq (segPoint A B t)) : ℝ) : ℂ) := by
    change (((radialPrimitiveSqPart n m).comp (edgeNormSqPoly A B)).map (algebraMap ℝ ℂ)).eval
        (algebraMap ℝ ℂ t) = _
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, Polynomial.eval_comp, eval_edgeNormSqPoly]
    rfl
  simp only [complexEdgePoly, zernikePotentialField, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, heval_sq, eval_edgeZPoly, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  by_cases hm : 0 ≤ m <;> simp only [hm, ↓reduceIte] <;> ring

private lemma volume_line_eq_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {z : ℂ | a * z.re + b * z.im = 0} = 0 := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    have hset : {z : ℂ | a * z.re + b * z.im = 0} = {z : ℂ | z.re = 0} := by
      ext z
      simp [hb, ha]
    have hpre : Complex.measurableEquivRealProd ⁻¹' ({0} ×ˢ Set.univ) = {z : ℂ | z.re = 0} := by
      ext z
      simp
    rw [hset, ← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  · let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | a * p.1 + b * p.2 = 0}
    have hT_meas : MeasurableSet T :=
      (isClosed_eq ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)) continuous_const).measurableSet
    have hpre : Complex.measurableEquivRealProd ⁻¹' T = {z : ℂ | a * z.re + b * z.im = 0} := by
      ext z
      simp [T]
    rw [← hpre,
      Complex.volume_preserving_equiv_real_prod.measure_preimage hT_meas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply hT_meas]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) = 0 := by
      intro x
      have heq : Prod.mk x ⁻¹' T = {-(a * x / b)} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, T]
        constructor <;> intro h
        · field_simp [hb]
          linarith
        · rw [h]
          field_simp [hb]
          ring
      rw [heq, Real.volume_singleton]
    simp [hslice]

private lemma q_volume_convexHull_triangle_eq_zero {A B : ℂ}
    (hdet : TauCeti.Green.triangleDet 0 A B = 0) :
    volume (convexHull ℝ ({0, A, B} : Set ℂ)) = 0 := by
  have hdet' : A.re * B.im - A.im * B.re = 0 := by
    simpa [TauCeti.Green.triangleDet_def] using hdet
  have hex : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      a * A.re + b * A.im = 0 ∧ a * B.re + b * B.im = 0 := by
    by_cases hA : A = 0
    · by_cases hB : B = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩ <;> simp [hA, hB]
      · have hB' : B.re ≠ 0 ∨ B.im ≠ 0 := by
          by_contra h
          push Not at h
          exact hB (Complex.ext h.1 h.2)
        refine ⟨-B.im, B.re, ?_, ?_, ?_⟩
        · rcases hB' with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (neg_ne_zero.mpr h2)
        · linarith
        · ring
    · have hA' : A.re ≠ 0 ∨ A.im ≠ 0 := by
        by_contra h
        push Not at h
        exact hA (Complex.ext h.1 h.2)
      refine ⟨-A.im, A.re, ?_, ?_, ?_⟩
      · rcases hA' with h1 | h2
        · exact Or.inr h1
        · exact Or.inl (neg_ne_zero.mpr h2)
      · ring
      · linarith
  rcases hex with ⟨a, b, hab, hA0, hB0⟩
  have hsub : convexHull ℝ ({0, A, B} : Set ℂ) ⊆ {z : ℂ | a * z.re + b * z.im = 0} := by
    refine convexHull_min ?_ ?_
    · rintro z (rfl | rfl | rfl)
      · simp
      · exact hA0
      · exact hB0
    · intro x hx y hy u v _ _ _
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero] at hx hy ⊢
      linear_combination u * hx + v * hy
  exact MeasureTheory.measure_mono_null hsub (volume_line_eq_zero hab)

private lemma integral_triangle_conj_basis_eq_complexEdgePoly (n : ℕ) (m : ℤ) {A B : ℂ}
    (hdet : 0 ≤ TauCeti.Green.triangleDet 0 A B) :
    (∫ z in convexHull ℝ ({0, A, B} : Set ℂ), starRingEnd ℂ (Zernike.basis n m z)) =
      ∫ t in (-1 : ℝ)..1, (complexEdgePoly n m A B).eval (t : ℂ) := by
  rcases eq_or_lt_of_le hdet with hdet0 | hdet_pos
  · have harea0 : A.re * B.im - A.im * B.re = 0 := by
      simpa [TauCeti.Green.triangleDet_def] using hdet0.symm
    rw [MeasureTheory.setIntegral_measure_zero _
      (q_volume_convexHull_triangle_eq_zero hdet0.symm)]
    simp [complexEdgePoly, harea0]
  · have hgreenRe := TauCeti.Green.green_triangle 0 A B isOpen_univ (Set.subset_univ _)
      (contDiff_zernikeFormP_re n m).contDiffOn (contDiff_zernikeFormQ_re n m).contDiffOn
    have hgreenIm := TauCeti.Green.green_triangle 0 A B isOpen_univ (Set.subset_univ _)
      (contDiff_zernikeFormP_im n m).contDiffOn (contDiff_zernikeFormQ_im n m).contDiffOn
    have hsign : Real.sign (TauCeti.Green.triangleDet 0 A B) = 1 := Real.sign_of_pos hdet_pos
    have hRe_eq :
        curveIntegral (TauCeti.Green.oneForm (fun w : ℂ ↦ (zernikeFormP n m w).re)
          (fun w : ℂ ↦ (zernikeFormQ n m w).re)) (Path.segment A B) =
        ∫ z in convexHull ℝ ({0, A, B} : Set ℂ),
          TauCeti.Green.curl (fun w : ℂ ↦ (zernikeFormP n m w).re)
            (fun w : ℂ ↦ (zernikeFormQ n m w).re) z := by
      have h1 := hgreenRe.2; rw [hsign, one_mul] at h1
      have h0A := congrArg Complex.re (radial_segment_oneForm_eq_zero n m A)
      have h0B := congrArg Complex.re (radial_segment_oneForm_eq_zero n m B)
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, zero_mul] at h0A h0B
      linarith
    have hIm_eq :
        curveIntegral (TauCeti.Green.oneForm (fun w : ℂ ↦ (zernikeFormP n m w).im)
          (fun w : ℂ ↦ (zernikeFormQ n m w).im)) (Path.segment A B) =
        ∫ z in convexHull ℝ ({0, A, B} : Set ℂ),
          TauCeti.Green.curl (fun w : ℂ ↦ (zernikeFormP n m w).im)
            (fun w : ℂ ↦ (zernikeFormQ n m w).im) z := by
      have h1 := hgreenIm.2; rw [hsign, one_mul] at h1
      have h0A := congrArg Complex.im (radial_segment_oneForm_eq_zero n m A)
      have h0B := congrArg Complex.im (radial_segment_oneForm_eq_zero n m B)
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, one_mul, zero_mul] at h0A h0B
      linarith
    have hLiftRe :
        ((∫ z in convexHull ℝ ({0, A, B} : Set ℂ),
          TauCeti.Green.curl (fun w : ℂ ↦ (zernikeFormP n m w).re)
            (fun w : ℂ ↦ (zernikeFormQ n m w).re) z : ℝ) : ℂ) =
        ∫ z in convexHull ℝ ({0, A, B} : Set ℂ),
          ((TauCeti.Green.curl (fun w : ℂ ↦ (zernikeFormP n m w).re)
            (fun w : ℂ ↦ (zernikeFormQ n m w).re) z : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hgreenRe.1).symm
    have hLiftIm :
        ((∫ z in convexHull ℝ ({0, A, B} : Set ℂ),
          TauCeti.Green.curl (fun w : ℂ ↦ (zernikeFormP n m w).im)
            (fun w : ℂ ↦ (zernikeFormQ n m w).im) z : ℝ) : ℂ) =
        ∫ z in convexHull ℝ ({0, A, B} : Set ℂ),
          ((TauCeti.Green.curl (fun w : ℂ ↦ (zernikeFormP n m w).im)
            (fun w : ℂ ↦ (zernikeFormQ n m w).im) z : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hgreenIm.1).symm
    have hint1 : Integrable (fun z : ℂ ↦ ((TauCeti.Green.curl
        (fun w : ℂ ↦ (zernikeFormP n m w).re)
        (fun w : ℂ ↦ (zernikeFormQ n m w).re) z : ℝ) : ℂ))
        (volume.restrict (convexHull ℝ ({0, A, B} : Set ℂ))) :=
      hgreenRe.1.ofReal
    have hint2 : Integrable (fun z : ℂ ↦ Complex.I * ((TauCeti.Green.curl
        (fun w : ℂ ↦ (zernikeFormP n m w).im)
        (fun w : ℂ ↦ (zernikeFormQ n m w).im) z : ℝ) : ℂ))
        (volume.restrict (convexHull ℝ ({0, A, B} : Set ℂ))) :=
      (hgreenIm.1.ofReal).const_mul Complex.I
    rw [← edge_segment_oneForm_eq_complexEdgePoly, hRe_eq, hIm_eq, hLiftRe, hLiftIm,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add hint1 hint2]
    exact MeasureTheory.setIntegral_congr_fun
      ((Set.toFinite ({0, A, B} : Set ℂ)).isCompact_convexHull (𝕜 := ℝ)).measurableSet
      fun z _ ↦ (curl_zernikeForm_eq n m z).symm

/-- Exact triangle reduction and Clenshaw-Curtis quadrature evaluation: for a constant pure or
general quaternion region $q_0$ on a positively oriented origin triangle $(0, A, B)$, the
triangle contribution to the right-sided Quaternion Zernike Moment equals the $(N + 1)$-point
Clenshaw-Curtis quadrature of `quaternionEdgePoly q₀ n m A B` for every $N \ge n$. -/
theorem quaternionZernikeMoment_triangle_eq_clenshawCurtis
    (q₀ : Quaternion ℝ) {n N : ℕ} (hN : n ≤ N) (m : ℤ) {A B : ℂ}
    (hdet : 0 ≤ TauCeti.Green.triangleDet 0 A B) :
    (∫ z in convexHull ℝ ({0, A, B} : Set ℂ), q₀ * star (quaternionZernikeBasis n m z)) =
      Polynomial.Chebyshev.clenshawCurtisQuadratureE N
        (fun t : ℝ ↦
          (quaternionEdgePoly q₀ n m A B).eval (algebraMap ℝ (Quaternion ℝ) t)) := by
  let L : ℂ →L[ℝ] Quaternion ℝ :=
    (LinearMap.mulLeft ℝ q₀).toContinuousLinearMap.comp embedComplexAlongMuLI.toContinuousLinearMap
  have hLHS :
      (∫ z in convexHull ℝ ({0, A, B} : Set ℂ), q₀ * star (quaternionZernikeBasis n m z)) =
        L (∫ z in convexHull ℝ ({0, A, B} : Set ℂ), starRingEnd ℂ (Zernike.basis n m z)) := by
    have hcongr : ∀ z : ℂ,
        q₀ * star (quaternionZernikeBasis n m z) = L (starRingEnd ℂ (Zernike.basis n m z)) :=
      fun z ↦ by
        rw [quaternionZernikeBasis_apply, ← embedComplexAlongMu_conj]
        simp [L]
    simp_rw [hcongr]
    exact L.integral_comp_comm
      ((Complex.conjCLE.continuous.comp
        (Zernike.continuous_basis n m)).continuousOn.integrableOn_compact
        ((Set.toFinite ({0, A, B} : Set ℂ)).isCompact_convexHull (𝕜 := ℝ)))
  have hRHS :
      Polynomial.Chebyshev.clenshawCurtisQuadratureE N
          (fun t : ℝ ↦
            (quaternionEdgePoly q₀ n m A B).eval (algebraMap ℝ (Quaternion ℝ) t)) =
        L (∫ t in (-1 : ℝ)..1, (complexEdgePoly n m A B).eval (t : ℂ)) := by
    rw [clenshawCurtis_exact_quaternionEdgePoly q₀ hN m A B]
    have hcongr : ∀ t : ℝ,
        (quaternionEdgePoly q₀ n m A B).eval (algebraMap ℝ (Quaternion ℝ) t) =
          L ((complexEdgePoly n m A B).eval (t : ℂ)) := fun t ↦ by
      dsimp only [L]
      rw [quaternionEdgePoly_def]
      dsimp only [quatEdgePoly]
      rw [Polynomial.eval_C_mul, Quaternion.algebraMap_def, ← embedComplexAlongMu_ofReal t,
        Polynomial.eval_map]
      change q₀ * (complexEdgePoly n m A B).eval₂ embedComplexAlongMu.toRingHom
          (embedComplexAlongMu.toRingHom (t : ℂ)) = _
      rw [Polynomial.eval₂_hom]
      simp
    simp_rw [hcongr]
    exact L.intervalIntegral_comp_comm
      (((complexEdgePoly n m A B).continuous.comp Complex.continuous_ofReal).intervalIntegrable
        (-1) 1)
  rw [hLHS, hRHS, integral_triangle_conj_basis_eq_complexEdgePoly n m hdet]

/-- Unit-disk indicator corollary of `quaternionZernikeMoment_triangle_eq_clenshawCurtis` when
the triangle $\mathrm{convexHull}_{\mathbb{R}}\{0, A, B\}$ lies inside the closed unit disk. -/
theorem quaternionZernikeMoment_indicator_triangle_eq_clenshawCurtis
    (q₀ : Quaternion ℝ) {n N : ℕ} (hN : n ≤ N) (m : ℤ) {A B : ℂ}
    (hdet : 0 ≤ TauCeti.Green.triangleDet 0 A B)
    (hsub : convexHull ℝ ({0, A, B} : Set ℂ) ⊆ Metric.closedBall (0 : ℂ) 1) :
    quaternionZernikeMoment n m
        ((convexHull ℝ ({0, A, B} : Set ℂ)).indicator (fun _ ↦ q₀)) =
      Polynomial.Chebyshev.clenshawCurtisQuadratureE N
        (fun t : ℝ ↦
          (quaternionEdgePoly q₀ n m A B).eval (algebraMap ℝ (Quaternion ℝ) t)) := by
  rw [quaternionZernikeMoment_def]
  have hcongr : ∀ z : ℂ,
      (convexHull ℝ ({0, A, B} : Set ℂ)).indicator (fun _ ↦ q₀) z *
          star (quaternionZernikeBasis n m z) =
        (convexHull ℝ ({0, A, B} : Set ℂ)).indicator
          (fun w ↦ q₀ * star (quaternionZernikeBasis n m w)) z := fun z ↦ by
    by_cases hz : z ∈ convexHull ℝ ({0, A, B} : Set ℂ) <;> simp [hz]
  simp_rw [hcongr]
  rw [MeasureTheory.integral_indicator
      ((Set.toFinite ({0, A, B} : Set ℂ)).isCompact_convexHull (𝕜 := ℝ)).measurableSet,
    Measure.restrict_restrict_of_subset (μ := volume) hsub,
    quaternionZernikeMoment_triangle_eq_clenshawCurtis q₀ hN m hdet]

private lemma integral_complexEdgePoly_eq_edgeContribution (n : ℕ) (m : ℤ) (A B : ℂ) :
    (∫ t in (-1 : ℝ)..1, (complexEdgePoly n m A B).eval (t : ℂ)) = edgeContribution n m A B := by
  rw [edgeContribution_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hmap1 :
      ((radialPrimitiveSqPart n m).comp (edgeNormSqPoly A B)).map (algebraMap ℝ ℂ) =
        ((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).comp
          ((edgeNormSqPoly A B).map (algebraMap ℝ ℂ)) := by
    rw [Polynomial.map_comp]
  have heval_nsq :
      ((edgeNormSqPoly A B).map (algebraMap ℝ ℂ)).eval (t : ℂ) =
        (Complex.normSq (edgePoint A B t) : ℂ) := by
    change ((edgeNormSqPoly A B).map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ t) = _
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, eval_edgeNormSqPoly]
    have hseg : segPoint A B t = edgePoint A B t := rfl
    rw [hseg]; rfl
  have heval_sq :
      (((radialPrimitiveSqPart n m).comp (edgeNormSqPoly A B)).map (algebraMap ℝ ℂ)).eval
          (t : ℂ) =
        (((radialPrimitiveSqPart n m).eval (Complex.normSq (edgePoint A B t)) : ℝ) : ℂ) := by
    rw [hmap1, Polynomial.eval_comp, heval_nsq, Polynomial.eval_map_algebraMap,
      ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval, Complex.coe_algebraMap]
  have heval_map_sq :
      ((radialPrimitiveSqPart n m).map (algebraMap ℝ ℂ)).eval
          (Complex.normSq (edgePoint A B t) : ℂ) =
        (((radialPrimitiveSqPart n m).eval (Complex.normSq (edgePoint A B t)) : ℝ) : ℂ) := by
    rw [Polynomial.eval_map_algebraMap, ← Complex.coe_algebraMap,
      Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, Complex.coe_algebraMap]
  have heval_az :
      (edgeZPoly m A B).eval (t : ℂ) ^ m.natAbs =
        (if 0 ≤ m then (starRingEnd ℂ (edgePoint A B t)) ^ m.natAbs
         else (edgePoint A B t) ^ m.natAbs) := by
    rw [eval_edgeZPoly]
    by_cases hm : 0 ≤ m <;> simp [hm, segPoint, edgePoint_apply]
  rw [complexEdgePoly, edgeIntegrandPoly_def, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, heval_sq, Polynomial.eval_pow, heval_az, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, eval_edgeSqPoly,
    eval_edgeAzimuthPoly, heval_map_sq, signedTriangleArea_apply, Complex.ofReal_mul]
  ring

private lemma clenshawCurtis_quatEdgePoly_eq_embedComplexAlongMu
    {n N_c : ℕ} (hN : n ≤ N_c) (m : ℤ) (A B : ℂ) :
    Polynomial.Chebyshev.clenshawCurtisQuadratureE N_c
        (fun t : ℝ ↦ (quatEdgePoly n m A B).eval (algebraMap ℝ (Quaternion ℝ) t)) =
      embedComplexAlongMu (edgeContribution n m A B) := by
  have hcc := Polynomial.Chebyshev.clenshawCurtisQuadratureE_eq_integral_poly N_c
    ((natDegree_quatEdgePoly_le n m A B).trans hN) (p := quatEdgePoly n m A B)
  rw [hcc]
  have hcongr : ∀ t : ℝ,
      (quatEdgePoly n m A B).eval (algebraMap ℝ (Quaternion ℝ) t) =
        embedComplexAlongMuLI.toContinuousLinearMap ((complexEdgePoly n m A B).eval (t : ℂ)) :=
    fun t ↦ by
      dsimp only [quatEdgePoly]
      rw [Quaternion.algebraMap_def, ← embedComplexAlongMu_ofReal t, Polynomial.eval_map]
      change (complexEdgePoly n m A B).eval₂ embedComplexAlongMu.toRingHom
          (embedComplexAlongMu.toRingHom (t : ℂ)) = _
      rw [Polynomial.eval₂_hom]
      simp
  simp_rw [hcongr]
  have hint_c : IntervalIntegrable (fun t : ℝ ↦ (complexEdgePoly n m A B).eval (t : ℂ))
      volume (-1) 1 :=
    ((complexEdgePoly n m A B).continuous.comp Complex.continuous_ofReal).intervalIntegrable (-1) 1
  rw [embedComplexAlongMuLI.toContinuousLinearMap.intervalIntegral_comp_comm hint_c,
    integral_complexEdgePoly_eq_edgeContribution]
  simp

private lemma clenshawCurtis_quaternionEdgePoly_eq_mul_embedComplexAlongMu
    (q₀ : Quaternion ℝ) {n N_c : ℕ} (hN : n ≤ N_c) (m : ℤ) (A B : ℂ) :
    Polynomial.Chebyshev.clenshawCurtisQuadratureE N_c
        (fun t : ℝ ↦ (quaternionEdgePoly q₀ n m A B).eval (algebraMap ℝ (Quaternion ℝ) t)) =
      q₀ * embedComplexAlongMu (edgeContribution n m A B) := by
  have hcongr : ∀ t : ℝ,
      (quaternionEdgePoly q₀ n m A B).eval (algebraMap ℝ (Quaternion ℝ) t) =
        (LinearMap.mulLeft ℝ q₀).toContinuousLinearMap
          ((quatEdgePoly n m A B).eval (algebraMap ℝ (Quaternion ℝ) t)) := fun t ↦ by
    rw [quaternionEdgePoly_def, Polynomial.eval_C_mul]
    simp
  simp_rw [hcongr, Polynomial.Chebyshev.clenshawCurtisQuadratureE_apply]
  have hmap_sum :
      (∑ j : Fin (N_c + 1), NumericalAnalysis.ClenshawCurtis.ccWeight N_c j •
          (LinearMap.mulLeft ℝ q₀).toContinuousLinearMap
            ((quatEdgePoly n m A B).eval
              (algebraMap ℝ (Quaternion ℝ)
                (Polynomial.Chebyshev.clenshawCurtisNode N_c j)))) =
        (LinearMap.mulLeft ℝ q₀).toContinuousLinearMap
          (∑ j : Fin (N_c + 1), NumericalAnalysis.ClenshawCurtis.ccWeight N_c j •
            (quatEdgePoly n m A B).eval
              (algebraMap ℝ (Quaternion ℝ)
                (Polynomial.Chebyshev.clenshawCurtisNode N_c j))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
  rw [hmap_sum, ← Polynomial.Chebyshev.clenshawCurtisQuadratureE_apply N_c
      (fun t : ℝ ↦ (quatEdgePoly n m A B).eval (algebraMap ℝ (Quaternion ℝ) t)),
    clenshawCurtis_quatEdgePoly_eq_embedComplexAlongMu hN m A B]
  simp

/-- **Jordan polygon QZM Clenshaw–Curtis exactness**: for any simple closed polygonal curve
$\gamma$ on $[a, b]$ ($a < b$) whose interior $D$ lies in the closed unit disk and any constant
quaternion intensity $q_0 \in \mathbb{H}$, the right-sided Quaternion Zernike Moment of
$\mathbf{1}_D \cdot q_0$ equals $\mathrm{jordanSign}(\gamma)$ times the sum over boundary edges of
$(N_c + 1)$-point Clenshaw–Curtis quadratures of `quaternionEdgePoly q₀ n m`. -/
theorem quaternionZernikeMoment_jordan_eq_clenshawCurtis
    (q₀ : Quaternion ℝ) {n N_c : ℕ} (hN : n ≤ N_c) (m : ℤ)
    {γ : ℝ → ℂ} {a b : ℝ} {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hab : a < b) (hs : StrictMono s) (ha : s 0 = a) (hb : s (Fin.last N) = b)
    (hsegments : ∀ i : Fin N, ∀ t ∈ Set.Icc (s i.castSucc) (s i.succ),
      γ t = γ (s i.castSucc) + ((t - s i.castSucc) / (s i.succ - s i.castSucc)) •
        (γ (s i.succ) - γ (s i.castSucc)))
    (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Set.Ico a b))
    (hdisk : TauCeti.filledHull (γ '' Set.uIcc a b) ⊆ Metric.closedBall (0 : ℂ) 1) :
    quaternionZernikeMoment n m
        ((TauCeti.filledHull (γ '' Set.uIcc a b) \
          (γ '' Set.uIcc a b)).indicator (fun _ ↦ q₀)) =
      ((TauCeti.Contour.jordanSign γ a b : ℝ) : Quaternion ℝ) *
        ∑ i : Fin N, Polynomial.Chebyshev.clenshawCurtisQuadratureE N_c
          (fun t : ℝ ↦
            (quaternionEdgePoly q₀ n m (γ (s i.castSucc))
              (γ (s i.succ))).eval (algebraMap ℝ (Quaternion ℝ) t)) := by
  let D : Set ℂ := TauCeti.filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b)
  let L : ℂ →L[ℝ] Quaternion ℝ :=
    (LinearMap.mulLeft ℝ q₀).toContinuousLinearMap.comp embedComplexAlongMuLI.toContinuousLinearMap
  have hL_apply : ∀ w : ℂ, L w = q₀ * embedComplexAlongMu w := fun w ↦ by simp [L]
  have hγ := AbsolutelyContinuousOnInterval.of_affine_subdivision hs ha hb hsegments
  have hD_meas : MeasurableSet D :=
    (IsClosed.isOpen_filledHull_sdiff
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet
  have hD_disk : D ⊆ Metric.closedBall (0 : ℂ) 1 := Set.sdiff_subset.trans hdisk
  have hLHS : quaternionZernikeMoment n m (D.indicator (fun _ ↦ q₀)) =
      L (Zernike.moment n m (D.indicator (fun _ ↦ (1 : ℂ)))) := by
    rw [quaternionZernikeMoment_def, Zernike.moment_def]
    have hind_q : ∀ z : ℂ,
        D.indicator (fun _ ↦ q₀) z * star (quaternionZernikeBasis n m z) =
          D.indicator (fun w ↦ L (starRingEnd ℂ (Zernike.basis n m w))) z := fun z ↦ by
      by_cases hz : z ∈ D
      · simp only [hz, Set.indicator_of_mem, quaternionZernikeBasis_apply,
          ← embedComplexAlongMu_conj]
        simp [L]
      · simp [hz]
    have hind_c : ∀ z : ℂ,
        D.indicator (fun _ ↦ (1 : ℂ)) z * starRingEnd ℂ (Zernike.basis n m z) =
          D.indicator (fun w ↦ starRingEnd ℂ (Zernike.basis n m w)) z := fun z ↦ by
      by_cases hz : z ∈ D <;> simp [hz]
    simp_rw [hind_q, hind_c, MeasureTheory.setIntegral_indicator hD_meas,
      Set.inter_eq_right.mpr hD_disk]
    have hint_D : IntegrableOn (fun z : ℂ ↦ starRingEnd ℂ (Zernike.basis n m z)) D :=
      ((Complex.conjCLE.continuous.comp
        (Zernike.continuous_basis n m)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set hD_disk
    exact L.integral_comp_comm hint_D
  have hsum_L :
      (∑ i : Fin N, Polynomial.Chebyshev.clenshawCurtisQuadratureE N_c
          (fun t : ℝ ↦
            (quaternionEdgePoly q₀ n m (γ (s i.castSucc))
              (γ (s i.succ))).eval (algebraMap ℝ (Quaternion ℝ) t))) =
        L (∑ i : Fin N, edgeContribution n m (γ (s i.castSucc)) (γ (s i.succ))) := by
    simp_rw [clenshawCurtis_quaternionEdgePoly_eq_mul_embedComplexAlongMu q₀ hN m]
    rw [← Finset.mul_sum, ← map_sum embedComplexAlongMu, hL_apply]
  rw [hsum_L, sum_edgeContribution_eq_zernikeMoment_jordan n m hab hs ha hb hsegments hclosed
    hinj hdisk, hLHS]
  have hmul : ∀ z : ℂ, L (((TauCeti.Contour.jordanSign γ a b : ℝ) : ℂ) * z) =
      ((TauCeti.Contour.jordanSign γ a b : ℝ) : Quaternion ℝ) * L z := fun z ↦ by
    have hsmul : ∀ (r : ℝ) (q : Quaternion ℝ), (r : Quaternion ℝ) * q = r • q := fun r q ↦ by
      ext <;> simp
    have hsmul_c : ∀ (r : ℝ) (w : ℂ), ((r : ℝ) : ℂ) * w = r • w := fun r w ↦ by
      simp [Complex.real_smul]
    rw [hsmul_c, map_smul, hsmul]
  rw [hmul, ← mul_assoc]
  rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hsign | hsign <;>
    simp [hsign, D]

/-- Piecewise-constant quaternion intensity field associated with an $N_x \times N_y$ color
raster image $I : \mathrm{Fin}\,N_x \to \mathrm{Fin}\,N_y \to \mathbb{H}$, supported on the
half-open pixel cells `pixelHalfOpenRect Nx Ny i j`. -/
@[expose] noncomputable def quaternionRasterField (Nx Ny : ℕ)
    (I : Fin Nx → Fin Ny → Quaternion ℝ) (z : ℂ) : Quaternion ℝ :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, (pixelHalfOpenRect Nx Ny i j).indicator (fun _ ↦ I i j) z

/-- Zero-padded quaternion intensity array indexed on `{0, ..., Nx + 1} × {0, ..., Ny + 1}`. -/
@[expose] def quaternionIntensityPad (Nx Ny : ℕ)
    (I : Fin Nx → Fin Ny → Quaternion ℝ) (k l : ℕ) : Quaternion ℝ :=
  if hk : 1 ≤ k ∧ k ≤ Nx then
    if hl : 1 ≤ l ∧ l ≤ Ny then I ⟨k - 1, by omega⟩ ⟨l - 1, by omega⟩ else 0
  else 0

/-- Directional quaternion intensity difference $\Delta I_e$ across the horizontal mesh edge from
$(i, j)$ to $(i + 1, j)$. -/
@[expose] def quaternionHorizEdgeDelta (Nx Ny : ℕ)
    (I : Fin Nx → Fin Ny → Quaternion ℝ) (i : Fin Nx) (j : Fin (Ny + 1)) : Quaternion ℝ :=
  quaternionIntensityPad Nx Ny I ((i : ℕ) + 1) ((j : ℕ) + 1) -
    quaternionIntensityPad Nx Ny I ((i : ℕ) + 1) (j : ℕ)

/-- Directional quaternion intensity difference $\Delta I_e$ across the vertical mesh edge from
$(i, j)$ to $(i, j + 1)$. -/
@[expose] def quaternionVertEdgeDelta (Nx Ny : ℕ)
    (I : Fin Nx → Fin Ny → Quaternion ℝ) (i : Fin (Nx + 1)) (j : Fin Ny) : Quaternion ℝ :=
  quaternionIntensityPad Nx Ny I (i : ℕ) ((j : ℕ) + 1) -
    quaternionIntensityPad Nx Ny I ((i : ℕ) + 1) ((j : ℕ) + 1)

private lemma q_measurableSet_pixelHalfOpenRect (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) :
    MeasurableSet (pixelHalfOpenRect Nx Ny i j) :=
  (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
    ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
      ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_lt Complex.continuous_im.measurable measurable_const)))

private lemma q_volume_re_eq_zero (c : ℝ) : volume {z : ℂ | z.re = c} = 0 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ Set.univ) = {z : ℂ | z.re = c} := by
    ext z; simp
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma q_volume_im_eq_zero (c : ℝ) : volume {z : ℂ | z.im = c} = 0 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ {c}) = {z : ℂ | z.im = c} := by
    ext z; simp
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma q_ae_eq_pixelHalfOpenRect_pixelRect (Nx Ny : ℕ) (i : Fin Nx) (j : Fin Ny) :
    (pixelHalfOpenRect Nx Ny i j : Set ℂ) =ᵐ[volume] (pixelRect Nx Ny i j : Set ℂ) := by
  have hsub : pixelHalfOpenRect Nx Ny i j ⊆ pixelRect Nx Ny i j := fun z ⟨h1, h2, h3, h4⟩ ↦
    ⟨h1, h2.le, h3, h4.le⟩
  have hdiff : pixelRect Nx Ny i j \ pixelHalfOpenRect Nx Ny i j ⊆
      {z : ℂ | z.re = pixelXCoord Nx Ny (i + 1)} ∪
        {z : ℂ | z.im = pixelYCoord Nx Ny (j + 1)} := by
    rintro z ⟨⟨h1, h2, h3, h4⟩, hn⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    exact hn ⟨h1, lt_of_le_of_ne h2 hnot.1, h3, lt_of_le_of_ne h4 hnot.2⟩
  have hnull : volume (pixelRect Nx Ny i j \ pixelHalfOpenRect Nx Ny i j) = 0 :=
    MeasureTheory.measure_mono_null hdiff
      (MeasureTheory.measure_union_null (q_volume_re_eq_zero _) (q_volume_im_eq_zero _))
  exact MeasureTheory.ae_eq_set.mpr
    ⟨MeasureTheory.measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp), hnull⟩

private lemma q_integrableOn_finset_sum {ι : Type*} (s : Finset ι)
    {g : ι → ℂ → Quaternion ℝ} {S : Set ℂ} (hg : ∀ q ∈ s, IntegrableOn (g q) S) :
    IntegrableOn (fun z : ℂ ↦ ∑ q ∈ s, g q z) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hg a (Finset.mem_insert_self a s')).add
      (ih fun q hq ↦ hg q (Finset.mem_insert_of_mem hq))

private lemma q_pixelRadius_pos {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    0 < pixelRadius Nx Ny := by
  have hx : (0 : ℝ) < (Nx : ℝ) / 2 := by positivity
  have hy : (0 : ℝ) < (Ny : ℝ) / 2 := by positivity
  exact Real.sqrt_pos.mpr (by positivity)

private lemma q_pixelXCoord_lt_succ {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (k : ℕ) :
    pixelXCoord Nx Ny k < pixelXCoord Nx Ny (k + 1) := by
  refine div_lt_div_of_pos_right ?_ (q_pixelRadius_pos hNx hNy)
  exact sub_lt_sub_right (Nat.cast_lt.mpr (Nat.lt_succ_self k)) _

private lemma q_pixelYCoord_lt_succ {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (l : ℕ) :
    pixelYCoord Nx Ny l < pixelYCoord Nx Ny (l + 1) := by
  refine div_lt_div_of_pos_right ?_ (q_pixelRadius_pos hNx hNy)
  exact sub_lt_sub_right (Nat.cast_lt.mpr (Nat.lt_succ_self l)) _

private lemma q_telescope_sub_edge {N : ℕ} {f g : ℕ → Quaternion ℝ}
    (hf0 : f 0 = 0) (hfN : f (N + 1) = 0) :
    (∑ k ∈ Finset.range N, f (k + 1) * (g k - g (k + 1))) =
      ∑ k ∈ Finset.range (N + 1), (f (k + 1) - f k) * g k := by
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ k ∈ Finset.range N, f (k + 1) * g k) =
      ∑ k ∈ Finset.range (N + 1), f (k + 1) * g k := by
    rw [Finset.sum_range_succ, hfN, zero_mul, add_zero]
  have h2 : (∑ k ∈ Finset.range N, f (k + 1) * g (k + 1)) =
      ∑ k ∈ Finset.range (N + 1), f k * g k := by
    rw [Finset.sum_range_succ', hf0, zero_mul, add_zero]
  rw [h1, h2]

private lemma q_telescope_edge_sub {N : ℕ} {f g : ℕ → Quaternion ℝ}
    (hf0 : f 0 = 0) (hfN : f (N + 1) = 0) :
    (∑ k ∈ Finset.range N, f (k + 1) * (g (k + 1) - g k)) =
      ∑ k ∈ Finset.range (N + 1), (f k - f (k + 1)) * g k := by
  have h := q_telescope_sub_edge (N := N) (f := f) (g := g) hf0 hfN
  have hneg := congrArg Neg.neg h
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib] at hneg
  refine Eq.trans ?_ (hneg.trans ?_)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_neg, neg_sub]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← neg_mul, neg_sub]

/-- **Algorithm 1 exactness for Quaternion Zernike Moments (`algo:alg1`, §3.2)**: for every
quadrature order $N_c \ge n$ and every $N_x \times N_y$ quaternion (RGB color) raster image $I$,
the sum over all horizontal and vertical mesh edges of the directional quaternion intensity
difference $\Delta I_e$ times the $(N_c + 1)$-point Clenshaw–Curtis quadrature of `quatEdgePoly`
equals the exact continuous right-sided Quaternion Zernike Moment
`quaternionZernikeMoment n m (quaternionRasterField Nx Ny I)`. -/
theorem algo1_quaternion_raster_exactness {n N_c : ℕ} (hN : n ≤ N_c) (m : ℤ)
    {Nx Ny : ℕ} (I : Fin Nx → Fin Ny → Quaternion ℝ) :
    (∑ i : Fin Nx, ∑ j : Fin (Ny + 1),
      quaternionHorizEdgeDelta Nx Ny I i j *
        Polynomial.Chebyshev.clenshawCurtisQuadratureE N_c
          (fun t : ℝ ↦ (quatEdgePoly n m (pixelGridVertex Nx Ny i j)
            (pixelGridVertex Nx Ny (i + 1) j)).eval (algebraMap ℝ (Quaternion ℝ) t))) +
    (∑ i : Fin (Nx + 1), ∑ j : Fin Ny,
      quaternionVertEdgeDelta Nx Ny I i j *
        Polynomial.Chebyshev.clenshawCurtisQuadratureE N_c
          (fun t : ℝ ↦ (quatEdgePoly n m (pixelGridVertex Nx Ny i j)
            (pixelGridVertex Nx Ny i (j + 1))).eval (algebraMap ℝ (Quaternion ℝ) t))) =
      quaternionZernikeMoment n m (quaternionRasterField Nx Ny I) := by
  simp_rw [clenshawCurtis_quatEdgePoly_eq_embedComplexAlongMu hN m]
  let H : ℕ → ℕ → Quaternion ℝ := fun i j ↦
    embedComplexAlongMu (edgeContribution n m (pixelGridVertex Nx Ny i j)
      (pixelGridVertex Nx Ny (i + 1) j))
  let V : ℕ → ℕ → Quaternion ℝ := fun i j ↦
    embedComplexAlongMu (edgeContribution n m (pixelGridVertex Nx Ny i j)
      (pixelGridVertex Nx Ny i (j + 1)))
  have hmom : quaternionZernikeMoment n m (quaternionRasterField Nx Ny I) =
      ∑ i : Fin Nx, ∑ j : Fin Ny,
        I i j * ((H i j - H i (j + 1)) + (V (i + 1) j - V i j)) := by
    rw [quaternionZernikeMoment_def]
    have hprod : ∀ z : ℂ,
        quaternionRasterField Nx Ny I z * star (quaternionZernikeBasis n m z) =
          ∑ i : Fin Nx, ∑ j : Fin Ny, (pixelHalfOpenRect Nx Ny i j).indicator
            (fun w ↦ I i j * star (quaternionZernikeBasis n m w)) z := by
      intro z
      rw [quaternionRasterField, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hz : z ∈ pixelHalfOpenRect Nx Ny i j <;> simp [hz]
    simp_rw [hprod]
    have hint_term : ∀ i : Fin Nx, ∀ j : Fin Ny,
        IntegrableOn ((pixelHalfOpenRect Nx Ny i j).indicator
          (fun w ↦ I i j * star (quaternionZernikeBasis n m w)))
          (Metric.closedBall (0 : ℂ) 1) := fun i j ↦
      (((continuous_const.mul (continuous_star.comp
        (continuous_quaternionZernikeBasis n m))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1) |>.mono_set
        (show pixelHalfOpenRect Nx Ny i j ⊆ Metric.closedBall (0 : ℂ) 1 from
          fun z ⟨h1, h2, h3, h4⟩ ↦ pixelRect_subset_closedBall Nx Ny i j ⟨h1, h2.le, h3, h4.le⟩))
        |>.integrable_indicator (q_measurableSet_pixelHalfOpenRect Nx Ny i j)).integrableOn
    rw [MeasureTheory.integral_finsetSum Finset.univ
      fun i _ ↦ q_integrableOn_finset_sum Finset.univ fun j _ ↦ hint_term i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_term i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hNx : 0 < Nx := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hNy : 0 < Ny := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hx : pixelXCoord Nx Ny i < pixelXCoord Nx Ny (i + 1) := q_pixelXCoord_lt_succ hNx hNy i
    have hy : pixelYCoord Nx Ny j < pixelYCoord Nx Ny (j + 1) := q_pixelYCoord_lt_succ hNx hNy j
    have hinter : Metric.closedBall (0 : ℂ) 1 ∩ pixelHalfOpenRect Nx Ny i j =
        pixelHalfOpenRect Nx Ny i j :=
      Set.inter_eq_right.mpr
        (fun z ⟨h1, h2, h3, h4⟩ ↦ pixelRect_subset_closedBall Nx Ny i j ⟨h1, h2.le, h3, h4.le⟩)
    rw [MeasureTheory.setIntegral_indicator (q_measurableSet_pixelHalfOpenRect Nx Ny i j),
      hinter, MeasureTheory.setIntegral_congr_set (q_ae_eq_pixelHalfOpenRect_pixelRect Nx Ny i j)]
    let L : ℂ →L[ℝ] Quaternion ℝ :=
      (LinearMap.mulLeft ℝ (I i j)).toContinuousLinearMap.comp
        embedComplexAlongMuLI.toContinuousLinearMap
    have hL_apply : ∀ w : ℂ, L w = I i j * embedComplexAlongMu w := fun w ↦ by simp [L]
    have hcongr_w : ∀ w : ℂ,
        I i j * star (quaternionZernikeBasis n m w) =
          L (starRingEnd ℂ (Zernike.basis n m w)) := fun w ↦ by
      rw [quaternionZernikeBasis_apply, ← embedComplexAlongMu_conj, hL_apply]
    have hint_rect : IntegrableOn (fun w : ℂ ↦ starRingEnd ℂ (Zernike.basis n m w))
        (pixelRect Nx Ny i j) :=
      ((Complex.conjCLE.continuous.comp
        (Zernike.continuous_basis n m)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set (pixelRect_subset_closedBall Nx Ny i j)
    simp_rw [hcongr_w]
    rw [L.integral_comp_comm hint_rect]
    have hrect_c := rectEdgeContributionSum_eq_integral n m hx hy
    rw [pixelRect_def, ← hrect_c]
    have hdecomp_c :
        rectEdgeContributionSum n m
            (pixelXCoord Nx Ny i) (pixelXCoord Nx Ny (i + 1))
            (pixelYCoord Nx Ny j) (pixelYCoord Nx Ny (j + 1)) =
          (edgeContribution n m (pixelGridVertex Nx Ny i j) (pixelGridVertex Nx Ny (i + 1) j) -
            edgeContribution n m (pixelGridVertex Nx Ny i (j + 1))
              (pixelGridVertex Nx Ny (i + 1) (j + 1))) +
          (edgeContribution n m (pixelGridVertex Nx Ny (i + 1) j)
              (pixelGridVertex Nx Ny (i + 1) (j + 1)) -
            edgeContribution n m (pixelGridVertex Nx Ny i j)
              (pixelGridVertex Nx Ny i (j + 1))) := by
      rw [rectEdgeContributionSum_def]
      change edgeContribution n m (pixelGridVertex Nx Ny i j) (pixelGridVertex Nx Ny (i + 1) j) +
        edgeContribution n m (pixelGridVertex Nx Ny (i + 1) j)
          (pixelGridVertex Nx Ny (i + 1) (j + 1)) +
        edgeContribution n m (pixelGridVertex Nx Ny (i + 1) (j + 1))
          (pixelGridVertex Nx Ny i (j + 1)) +
        edgeContribution n m (pixelGridVertex Nx Ny i (j + 1)) (pixelGridVertex Nx Ny i j) = _
      rw [edgeContribution_swap n m (pixelGridVertex Nx Ny i (j + 1))
            (pixelGridVertex Nx Ny (i + 1) (j + 1)),
          edgeContribution_swap n m (pixelGridVertex Nx Ny i j)
            (pixelGridVertex Nx Ny i (j + 1))]
      ring
    rw [hdecomp_c, map_add, map_sub, map_sub, hL_apply, hL_apply, hL_apply, hL_apply,
      ← mul_sub, ← mul_sub, ← mul_add]
  rw [hmom]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hhoriz :
      (∑ i : Fin Nx, ∑ j : Fin (Ny + 1), quaternionHorizEdgeDelta Nx Ny I i j * H i j) =
        ∑ i : Fin Nx, ∑ j : Fin Ny, I i j * (H i j - H i (j + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [quaternionHorizEdgeDelta]
    have hfin_r :
        (∑ j : Fin Ny, I i j * (H i j - H i (j + 1))) =
          ∑ j ∈ Finset.range Ny,
            quaternionIntensityPad Nx Ny I (i + 1) (j + 1) * (H i j - H i (j + 1)) := by
      have hcast :
          (∑ j : Fin Ny, I i j * (H i j - H i (j + 1))) =
            ∑ j : Fin Ny,
              (if hj : (j : ℕ) < Ny then I i ⟨j, hj⟩ else 0) * (H i j - H i (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.isLt]
      rw [hcast, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        (if hj : j < Ny then I i ⟨j, hj⟩ else 0) * (H i j - H i (j + 1)))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < Ny := Finset.mem_range.mp hj
      have hi_le : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ Nx := ⟨by omega, i.isLt⟩
      have hj_le : 1 ≤ j + 1 ∧ j + 1 ≤ Ny := ⟨by omega, hj_lt⟩
      simp [quaternionIntensityPad, hi_le, hj_le, hj_lt]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (quaternionIntensityPad Nx Ny I (i + 1) (j + 1) -
          quaternionIntensityPad Nx Ny I (i + 1) j) * H i j), hfin_r]
    have hf0 : quaternionIntensityPad Nx Ny I (i + 1) 0 = 0 := by simp [quaternionIntensityPad]
    have hfN : quaternionIntensityPad Nx Ny I (i + 1) (Ny + 1) = 0 := by
      simp [quaternionIntensityPad, show ¬ (Ny + 1 ≤ Ny) by omega]
    rw [← q_telescope_sub_edge (N := Ny) (g := H i) hf0 hfN]
  have hvert :
      (∑ i : Fin (Nx + 1), ∑ j : Fin Ny, quaternionVertEdgeDelta Nx Ny I i j * V i j) =
        ∑ i : Fin Nx, ∑ j : Fin Ny, I i j * (V (i + 1) j - V i j) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin Nx))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [quaternionVertEdgeDelta]
    have hfin_r :
        (∑ i : Fin Nx, I i j * (V (i + 1) j - V i j)) =
          ∑ i ∈ Finset.range Nx,
            quaternionIntensityPad Nx Ny I (i + 1) (j + 1) * (V (i + 1) j - V i j) := by
      have hcast :
          (∑ i : Fin Nx, I i j * (V (i + 1) j - V i j)) =
            ∑ i : Fin Nx,
              (if hi : (i : ℕ) < Nx then I ⟨i, hi⟩ j else 0) * (V (i + 1) j - V i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt]
      rw [hcast, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
        (if hi : i < Nx then I ⟨i, hi⟩ j else 0) * (V (i + 1) j - V i j))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < Nx := Finset.mem_range.mp hi
      have hi_le : 1 ≤ i + 1 ∧ i + 1 ≤ Nx := ⟨by omega, hi_lt⟩
      have hj_le : 1 ≤ (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ Ny := ⟨by omega, j.isLt⟩
      simp [quaternionIntensityPad, hi_le, hj_le, hi_lt]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (quaternionIntensityPad Nx Ny I i (j + 1) -
          quaternionIntensityPad Nx Ny I (i + 1) (j + 1)) * V i j), hfin_r]
    have hf0 : quaternionIntensityPad Nx Ny I 0 (j + 1) = 0 := by simp [quaternionIntensityPad]
    have hfN : quaternionIntensityPad Nx Ny I (Nx + 1) (j + 1) = 0 := by
      simp [quaternionIntensityPad, show ¬ (Nx + 1 ≤ Nx) by omega]
    rw [← q_telescope_edge_sub (N := Nx) (g := fun i ↦ V i j) hf0 hfN]
  rw [hhoriz, hvert]

end Papers.arxiv_2607_11158
