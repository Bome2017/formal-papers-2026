module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Area, "Bernstein-type bases on
   $q$-quadratic lattices and Askey--Wilson\slash $q$-Racah connection coefficients",
   arXiv:2608.04802, https://arxiv.org/abs/2608.04802. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Affine Spectral Bernstein Basis, Bézier Properties, and de Casteljau Algorithm

This module formalizes Section 4.1 and the Bézier and de Casteljau parts of Section 4.2 of
`arXiv:2608.04802v2` under standard Lean
axioms.

## Main declarations

* `barycentricU`, `barycentricV`, `grevilleAbscissa`, `affineBernsteinPoly`: barycentric
  coordinates, Greville abscissae, and the affine spectral Bernstein polynomial basis on
  $[\xi_0, \xi_1]$.
* `affineBernsteinBasis`, `sum_affineBernsteinPoly`, `eval_affineBernsteinPoly_nonneg`,
  `bezierCurve_mem_convexHull`, `eval_affineBernsteinPoly_left`, `eval_affineBernsteinPoly_right`,
  `eval_affineBernsteinPoly_symm`: Bézier properties `(P1)`--`(P5)`.
* `affineBernsteinPoly_degree_elevation`, `deCasteljau`, `deCasteljau_eval`,
  `deCasteljau_mem_Icc`: degree elevation and de Casteljau evaluation and convex-hull stability.

## Source correspondence

`Bernstein_qquadratic_v2.tex`:
* Section 4.1
* Section 4.2

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04802

open Polynomial

section SpectralBernstein

/-- Barycentric coordinate $u(\xi) = (\xi - \xi_0) / (\xi_1 - \xi_0)$. -/
noncomputable def barycentricU {K : Type*} [Field K] (ξ₀ ξ₁ ξ : K) : K :=
  (ξ - ξ₀) / (ξ₁ - ξ₀)

theorem barycentricU_def {K : Type*} [Field K] (ξ₀ ξ₁ ξ : K) :
    barycentricU ξ₀ ξ₁ ξ = (ξ - ξ₀) / (ξ₁ - ξ₀) := by rw [barycentricU]

/-- Barycentric coordinate $v(\xi) = (\xi_1 - \xi) / (\xi_1 - \xi_0)$. -/
noncomputable def barycentricV {K : Type*} [Field K] (ξ₀ ξ₁ ξ : K) : K :=
  (ξ₁ - ξ) / (ξ₁ - ξ₀)

theorem barycentricV_def {K : Type*} [Field K] (ξ₀ ξ₁ ξ : K) :
    barycentricV ξ₀ ξ₁ ξ = (ξ₁ - ξ) / (ξ₁ - ξ₀) := by rw [barycentricV]

@[simp]
theorem barycentricU_add_barycentricV {K : Type*} [Field K] {ξ₀ ξ₁ : K} (hξ : ξ₀ ≠ ξ₁) (ξ : K) :
    barycentricU ξ₀ ξ₁ ξ + barycentricV ξ₀ ξ₁ ξ = 1 := by
  have h10 : ξ₁ - ξ₀ ≠ 0 := sub_ne_zero.mpr hξ.symm
  rw [barycentricU_def, barycentricV_def, ← add_div]
  simp [h10]

@[simp]
theorem barycentricU_left {K : Type*} [Field K] (ξ₀ ξ₁ : K) :
    barycentricU ξ₀ ξ₁ ξ₀ = 0 := by simp [barycentricU_def]

@[simp]
theorem barycentricU_right {K : Type*} [Field K] {ξ₀ ξ₁ : K} (hξ : ξ₀ ≠ ξ₁) :
    barycentricU ξ₀ ξ₁ ξ₁ = 1 := by
  rw [barycentricU_def, div_self (sub_ne_zero.mpr hξ.symm)]

@[simp]
theorem barycentricV_left {K : Type*} [Field K] {ξ₀ ξ₁ : K} (hξ : ξ₀ ≠ ξ₁) :
    barycentricV ξ₀ ξ₁ ξ₀ = 1 := by
  rw [barycentricV_def, div_self (sub_ne_zero.mpr hξ.symm)]

@[simp]
theorem barycentricV_right {K : Type*} [Field K] (ξ₀ ξ₁ : K) :
    barycentricV ξ₀ ξ₁ ξ₁ = 0 := by simp [barycentricV_def]

theorem barycentricU_nonneg {ξ₀ ξ₁ ξ : ℝ} (hξ : ξ₀ < ξ₁) (h0 : ξ₀ ≤ ξ) :
    0 ≤ barycentricU ξ₀ ξ₁ ξ :=
  div_nonneg (sub_nonneg.mpr h0) (sub_pos.mpr hξ).le

theorem barycentricV_nonneg {ξ₀ ξ₁ ξ : ℝ} (hξ : ξ₀ < ξ₁) (h1 : ξ ≤ ξ₁) :
    0 ≤ barycentricV ξ₀ ξ₁ ξ :=
  div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hξ).le

/-- Greville (Bernstein) abscissae $\xi^\ast_k = \xi_0 + \frac{k}{n}(\xi_1 - \xi_0)$. -/
noncomputable def grevilleAbscissa {K : Type*} [Field K] (ξ₀ ξ₁ : K) (n k : ℕ) : K :=
  ξ₀ + (k : K) / (n : K) * (ξ₁ - ξ₀)

theorem grevilleAbscissa_def {K : Type*} [Field K] (ξ₀ ξ₁ : K) (n k : ℕ) :
    grevilleAbscissa ξ₀ ξ₁ n k = ξ₀ + (k : K) / (n : K) * (ξ₁ - ξ₀) := by rw [grevilleAbscissa]

/-- Affine (spectral) Bernstein polynomial
$\mathcal{B}^n_k(\xi) = \binom{n}{k} u(\xi)^k v(\xi)^{n-k}$ on $[\xi_0, \xi_1]$. -/
noncomputable def affineBernsteinPoly {K : Type*} [Field K] (ξ₀ ξ₁ : K) (n k : ℕ) : K[X] :=
  (bernsteinPolynomial K n k).comp (C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀))

theorem affineBernsteinPoly_def {K : Type*} [Field K] (ξ₀ ξ₁ : K) (n k : ℕ) :
    affineBernsteinPoly ξ₀ ξ₁ n k =
      (bernsteinPolynomial K n k).comp (C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀)) := by
  rw [affineBernsteinPoly]

theorem eval_affineBernsteinPoly {K : Type*} [Field K] (ξ₀ ξ₁ : K) (n k : ℕ) (ξ : K) :
    (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ =
      (bernsteinPolynomial K n k).eval (barycentricU ξ₀ ξ₁ ξ) := by
  rw [affineBernsteinPoly_def, eval_comp, barycentricU_def]
  simp [div_eq_mul_inv, mul_comm]

theorem affineBernsteinPoly_apply {K : Type*} [Field K] {ξ₀ ξ₁ : K} (hξ : ξ₀ ≠ ξ₁)
    {n k : ℕ} (hk : k ≤ n) :
    affineBernsteinPoly ξ₀ ξ₁ n k =
      C ((n.choose k : K) / (ξ₁ - ξ₀) ^ n) * (X - C ξ₀) ^ k * (C ξ₁ - X) ^ (n - k) := by
  have h10 : ξ₁ - ξ₀ ≠ 0 := sub_ne_zero.mpr hξ.symm
  have hone : (1 : K[X]) - C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀) = C (ξ₁ - ξ₀)⁻¹ * (C ξ₁ - X) := by
    have hmul : C (ξ₁ - ξ₀)⁻¹ * (C (ξ₁ - ξ₀) - (X - C ξ₀)) = C (ξ₁ - ξ₀)⁻¹ * (C ξ₁ - X) := by
      rw [map_sub]; ring_nf
    calc
      (1 : K[X]) - C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀)
          = C (ξ₁ - ξ₀)⁻¹ * C (ξ₁ - ξ₀) - C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀) := by
            rw [← C_mul, inv_mul_cancel₀ h10, C_1]
      _ = C (ξ₁ - ξ₀)⁻¹ * (C (ξ₁ - ξ₀) - (X - C ξ₀)) := by rw [← mul_sub]
      _ = C (ξ₁ - ξ₀)⁻¹ * (C ξ₁ - X) := hmul
  rw [affineBernsteinPoly_def, bernsteinPolynomial]
  simp only [mul_comp, natCast_comp, pow_comp, X_comp, sub_comp, one_comp, hone, mul_pow,
    ← map_pow C]
  have hpow : C ((ξ₁ - ξ₀)⁻¹ ^ k) * C ((ξ₁ - ξ₀)⁻¹ ^ (n - k)) = C ((ξ₁ - ξ₀) ^ n)⁻¹ := by
    rw [← C_mul, ← pow_add, Nat.add_sub_of_le hk, inv_pow]
  calc
    (n.choose k : K[X]) * (C ((ξ₁ - ξ₀)⁻¹ ^ k) * (X - C ξ₀) ^ k) *
          (C ((ξ₁ - ξ₀)⁻¹ ^ (n - k)) * (C ξ₁ - X) ^ (n - k))
        = C (n.choose k : K) * (C ((ξ₁ - ξ₀)⁻¹ ^ k) * C ((ξ₁ - ξ₀)⁻¹ ^ (n - k))) *
            (X - C ξ₀) ^ k * (C ξ₁ - X) ^ (n - k) := by
          rw [map_natCast]; ring
    _ = C ((n.choose k : K) / (ξ₁ - ξ₀) ^ n) * (X - C ξ₀) ^ k * (C ξ₁ - X) ^ (n - k) := by
          rw [hpow, ← map_mul, div_eq_mul_inv]

theorem eval_affineBernsteinPoly_apply {K : Type*} [Field K] {ξ₀ ξ₁ : K} (hξ : ξ₀ ≠ ξ₁)
    (n k : ℕ) (ξ : K) :
    (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ =
      (n.choose k : K) * barycentricU ξ₀ ξ₁ ξ ^ k * barycentricV ξ₀ ξ₁ ξ ^ (n - k) := by
  have h10 : ξ₁ - ξ₀ ≠ 0 := sub_ne_zero.mpr hξ.symm
  have huv : 1 - barycentricU ξ₀ ξ₁ ξ = barycentricV ξ₀ ξ₁ ξ := by
    rw [barycentricU_def, barycentricV_def]
    field_simp [h10]; ring
  rw [eval_affineBernsteinPoly, bernsteinPolynomial]
  simp only [eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one, huv]

theorem eval_affineBernsteinPoly_eq_intervalBernstein (ξ₀ ξ₁ : ℝ) (n k : ℕ) (ξ : ℝ) :
    (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ = Polynomial.intervalBernstein ξ₀ ξ₁ n k ξ := by
  rw [eval_affineBernsteinPoly, barycentricU_def, Polynomial.intervalBernstein_def]

theorem affineBernsteinPoly_mem_degreeLE {K : Type*} [Field K] (ξ₀ ξ₁ : K) (n k : ℕ) :
    affineBernsteinPoly ξ₀ ξ₁ n k ∈ Polynomial.degreeLE K n := by
  rw [mem_degreeLE]
  by_cases hk : k ≤ n
  · rw [affineBernsteinPoly_def]
    have hnat1 : (C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀) : K[X]).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add, natDegree_X_sub_C])
    have hnatB : (bernsteinPolynomial K n k).natDegree ≤ n := by
      rw [bernsteinPolynomial]
      refine natDegree_mul_le.trans (le_trans (add_le_add natDegree_mul_le natDegree_pow_le) ?_)
      have h1x : (1 - X : K[X]).natDegree ≤ 1 :=
        (natDegree_sub_le (1 : K[X]) X).trans (by simp [natDegree_X])
      have hxk : (X ^ k : K[X]).natDegree ≤ k := (natDegree_X_pow k).le
      have hnch : ((n.choose k : K[X])).natDegree = 0 := by rw [← map_natCast C, natDegree_C]
      have hmul : (n - k) * (1 - X : K[X]).natDegree ≤ n - k := by
        simpa using Nat.mul_le_mul_left (n - k) h1x
      omega
    exact degree_le_natDegree.trans
      (WithBot.coe_le_coe.mpr (natDegree_comp_le.trans (by nlinarith)))
  · rw [affineBernsteinPoly_def, bernsteinPolynomial.eq_zero_of_lt K (Nat.lt_of_not_ge hk),
      zero_comp, degree_zero]
    exact bot_le

private lemma affineBernsteinPoly_linearIndependent {K : Type*} [Field K] [CharZero K]
    (ξ₀ ξ₁ : K) (hξ : ξ₀ ≠ ξ₁) (n : ℕ) :
    LinearIndependent K (fun k : Fin (n + 1) ↦
      (⟨affineBernsteinPoly ξ₀ ξ₁ n k, affineBernsteinPoly_mem_degreeLE ξ₀ ξ₁ n k⟩ :
        Polynomial.degreeLE K n)) := by
  classical
  have h10 : ξ₁ - ξ₀ ≠ 0 := sub_ne_zero.mpr hξ.symm
  let linAlg : K[X] →ₐ[K] K[X] := Polynomial.aeval (C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀) : K[X])
  let invLinAlg : K[X] →ₐ[K] K[X] := Polynomial.aeval (C (ξ₁ - ξ₀) * X + C ξ₀ : K[X])
  have hlin_id : ∀ p : K[X], invLinAlg (linAlg p) = p := fun p ↦ by
    simp only [linAlg, invLinAlg, ← comp_eq_aeval, Polynomial.comp_assoc]
    have hc : (C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀) : K[X]).comp (C (ξ₁ - ξ₀) * X + C ξ₀) = X := by
      simp only [mul_comp, C_comp, sub_comp, X_comp, add_sub_cancel_right]
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h10, C_1, one_mul]
    rw [hc, comp_X]
  have hlin_inj : Function.Injective (linAlg : K[X] → K[X]) := fun p q hpq ↦ by
    have := congrArg invLinAlg hpq
    simpa [hlin_id p, hlin_id q] using this
  have hbern_li : LinearIndependent K (fun k : Fin (n + 1) ↦ bernsteinPolynomial K n k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ c j ≠ 0
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
    let k0 : Fin (n + 1) := S.min' hS
    have hck0 : c k0 ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hderiv := congrArg (fun p : K[X] ↦ (Polynomial.derivative^[k0.1] p).eval 0) hc
    simp only [Polynomial.iterate_derivative_sum, Polynomial.iterate_derivative_smul,
      Polynomial.iterate_derivative_zero, eval_finsetSum, eval_smul, smul_eq_mul,
      eval_zero] at hderiv
    have hterm_zero : ∀ j : Fin (n + 1), j ≠ k0 →
        c j * (Polynomial.derivative^[k0.1] (bernsteinPolynomial K n j)).eval 0 = 0 := by
      intro j hjk
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
        have hlt : k0.1 < j.1 :=
          lt_of_le_of_ne (Finset.min'_le S j hjS) (Fin.val_ne_of_ne hjk).symm
        rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt K n hlt, mul_zero]
    rw [Finset.sum_eq_single k0 (fun j _ hj ↦ hterm_zero j hj) (by simp)] at hderiv
    have hne0 := bernsteinPolynomial.iterate_derivative_at_0_ne_zero K n k0.1
      (Nat.le_of_lt_succ k0.2)
    exact (mul_ne_zero hck0 hne0) hderiv
  refine LinearIndependent.of_comp (Polynomial.degreeLE K n).subtype ?_
  have hcomp : ((Polynomial.degreeLE K n).subtype ∘ fun k : Fin (n + 1) ↦
      (⟨affineBernsteinPoly ξ₀ ξ₁ n k, affineBernsteinPoly_mem_degreeLE ξ₀ ξ₁ n k⟩ :
        Polynomial.degreeLE K n)) =
      fun k : Fin (n + 1) ↦ linAlg.toLinearMap (bernsteinPolynomial K n k) := by
    ext k
    simp [linAlg, affineBernsteinPoly_def, ← comp_eq_aeval]
  rw [hcomp]
  exact hbern_li.map' linAlg.toLinearMap (LinearMap.ker_eq_bot.mpr hlin_inj)

private lemma finrank_degreeLE {K : Type*} [Field K] (n : ℕ) :
    Module.finrank K (Polynomial.degreeLE K n) = n + 1 := by
  have h1 := LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv K (n + 1))
  rw [Module.finrank_fin_fun, Polynomial.degreeLT_succ_eq_degreeLE] at h1
  exact h1

/-- `(P1)` of Proposition `prop:bezier`: `{affineBernsteinPoly ξ₀ ξ₁ n k}_{k=0}^n` is a
$K$-basis of `Polynomial.degreeLE K n` for any field $K$ of characteristic zero and
$\xi_0 \ne \xi_1$. -/
noncomputable def affineBernsteinBasis {K : Type*} [Field K] [CharZero K]
    (ξ₀ ξ₁ : K) (hξ : ξ₀ ≠ ξ₁) (n : ℕ) :
    Module.Basis (Fin (n + 1)) K (Polynomial.degreeLE K n) :=
  let _inst : FiniteDimensional K (Polynomial.degreeLE K n) := by
    rw [← Polynomial.degreeLT_succ_eq_degreeLE]
    exact (Polynomial.degreeLTEquiv K (n + 1)).symm.finiteDimensional
  @basisOfLinearIndependentOfCardEqFinrank' K (Polynomial.degreeLE K n) _ _ _
    (Fin (n + 1)) _ _inst
    (fun k : Fin (n + 1) ↦
      ⟨affineBernsteinPoly ξ₀ ξ₁ n k, affineBernsteinPoly_mem_degreeLE ξ₀ ξ₁ n k⟩)
    (affineBernsteinPoly_linearIndependent ξ₀ ξ₁ hξ n)
    (by simp [finrank_degreeLE])

@[simp]
theorem coe_affineBernsteinBasis_apply {K : Type*} [Field K] [CharZero K]
    (ξ₀ ξ₁ : K) (hξ : ξ₀ ≠ ξ₁) (n : ℕ) (k : Fin (n + 1)) :
    ((affineBernsteinBasis ξ₀ ξ₁ hξ n k : Polynomial.degreeLE K n) : K[X]) =
      affineBernsteinPoly ξ₀ ξ₁ n k := by
  simp [affineBernsteinBasis]

/-- `(P2)` of Proposition `prop:bezier`: partition of unity
$\sum_{k=0}^n \mathcal{B}^n_k = 1$. -/
theorem sum_affineBernsteinPoly {K : Type*} [Field K] (ξ₀ ξ₁ : K) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), affineBernsteinPoly ξ₀ ξ₁ n k = 1 := by
  simp only [affineBernsteinPoly_def, ← Polynomial.sum_comp, bernsteinPolynomial.sum, one_comp]

/-- `(P3)` of Proposition `prop:bezier`: nonnegativity $\mathcal{B}^n_k(\xi) \ge 0$ on
$[\xi_0, \xi_1]$ over $\mathbb{R}$. -/
theorem eval_affineBernsteinPoly_nonneg {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ < ξ₁) (n k : ℕ)
    {ξ : ℝ} (hξ_mem : ξ ∈ Set.Icc ξ₀ ξ₁) :
    0 ≤ (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ := by
  rw [eval_affineBernsteinPoly_eq_intervalBernstein]
  exact Polynomial.intervalBernstein_nonneg hξ n k hξ_mem

/-- `(P3)` of Proposition `prop:bezier`: convex-hull confinement of the B\'ezier curve
$\sum_{k=0}^n \mathcal{B}^n_k(\xi) \mathbf{w}_k$ for $\xi \in [\xi_0, \xi_1]$. -/
theorem bezierCurve_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ξ₀ ξ₁ : ℝ} (hξ : ξ₀ < ξ₁) (n : ℕ) (w : Fin (n + 1) → E)
    {ξ : ℝ} (hξ_mem : ξ ∈ Set.Icc ξ₀ ξ₁) :
    ∑ k : Fin (n + 1), (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ • w k ∈
      convexHull ℝ (Set.range w) := by
  refine mem_convexHull_of_exists_fintype
    (fun k : Fin (n + 1) ↦ (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ) w
    (fun k ↦ eval_affineBernsteinPoly_nonneg hξ n k hξ_mem) ?_ (fun k ↦ ⟨k, rfl⟩) rfl
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ) (n + 1),
    ← Polynomial.eval_finsetSum, sum_affineBernsteinPoly, eval_one]

/-- `(P4)` of Proposition `prop:bezier`: left-endpoint interpolation
$\mathcal{B}^n_k(\xi_0) = \delta_{k,0}$. -/
@[simp]
theorem eval_affineBernsteinPoly_left {K : Type*} [Field K] (ξ₀ ξ₁ : K) (n k : ℕ) :
    (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ₀ = if k = 0 then 1 else 0 := by
  rw [eval_affineBernsteinPoly, barycentricU_left, bernsteinPolynomial.eval_at_0]

/-- `(P4)` of Proposition `prop:bezier`: right-endpoint interpolation
$\mathcal{B}^n_k(\xi_1) = \delta_{k,n}$. -/
@[simp]
theorem eval_affineBernsteinPoly_right {K : Type*} [Field K] {ξ₀ ξ₁ : K} (hξ : ξ₀ ≠ ξ₁)
    (n k : ℕ) :
    (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ₁ = if k = n then 1 else 0 := by
  rw [eval_affineBernsteinPoly, barycentricU_right hξ, bernsteinPolynomial.eval_at_1]

/-- `(P5)` of Proposition `prop:bezier`: polynomial reflection symmetry
$\mathcal{B}^n_{n-k}(\xi_0 + \xi_1 - \xi) = \mathcal{B}^n_k(\xi)$ for $k \le n$. -/
theorem affineBernsteinPoly_symm {K : Type*} [Field K] {ξ₀ ξ₁ : K} (hξ : ξ₀ ≠ ξ₁)
    {n k : ℕ} (hk : k ≤ n) :
    (affineBernsteinPoly ξ₀ ξ₁ n (n - k)).comp (C (ξ₀ + ξ₁) - X) =
      affineBernsteinPoly ξ₀ ξ₁ n k := by
  have h10 : ξ₁ - ξ₀ ≠ 0 := sub_ne_zero.mpr hξ.symm
  have harg : (C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀) : K[X]).comp (C (ξ₀ + ξ₁) - X) =
      (1 - X : K[X]).comp (C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀)) := by
    simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp]
    have h1 : (C (ξ₀ + ξ₁) - X - C ξ₀ : K[X]) = C (ξ₁ - ξ₀) - (X - C ξ₀) := by
      rw [map_add, map_sub]; ring
    rw [h1, mul_sub, ← C_mul, inv_mul_cancel₀ h10, C_1]
  calc
    (affineBernsteinPoly ξ₀ ξ₁ n (n - k)).comp (C (ξ₀ + ξ₁) - X)
        = (bernsteinPolynomial K n (n - k)).comp
            ((C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀)).comp (C (ξ₀ + ξ₁) - X)) := by
          rw [affineBernsteinPoly_def, Polynomial.comp_assoc]
    _ = (bernsteinPolynomial K n (n - k)).comp
          ((1 - X : K[X]).comp (C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀))) := by rw [harg]
    _ = ((bernsteinPolynomial K n (n - k)).comp (1 - X)).comp
          (C (ξ₁ - ξ₀)⁻¹ * (X - C ξ₀)) := (Polynomial.comp_assoc _ _ _).symm
    _ = affineBernsteinPoly ξ₀ ξ₁ n k := by
          rw [bernsteinPolynomial.flip K n (n - k) (Nat.sub_le n k), Nat.sub_sub_self hk,
            ← affineBernsteinPoly_def]

theorem eval_affineBernsteinPoly_symm {K : Type*} [Field K] {ξ₀ ξ₁ : K} (hξ : ξ₀ ≠ ξ₁)
    {n k : ℕ} (hk : k ≤ n) (ξ : K) :
    (affineBernsteinPoly ξ₀ ξ₁ n (n - k)).eval (ξ₀ + ξ₁ - ξ) =
      (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ := by
  simpa [eval_comp] using congrArg (eval ξ) (affineBernsteinPoly_symm hξ hk)

/-- Degree-elevation recurrence of Proposition `prop:decasteljau`:
$\mathcal{B}^n_k(\xi) = \frac{n+1-k}{n+1}\mathcal{B}^{n+1}_k(\xi) +
\frac{k+1}{n+1}\mathcal{B}^{n+1}_{k+1}(\xi)$. -/
theorem affineBernsteinPoly_degree_elevation {K : Type*} [Field K] [CharZero K]
    (ξ₀ ξ₁ : K) {n k : ℕ} (hk : k ≤ n) :
    affineBernsteinPoly ξ₀ ξ₁ n k =
      C (((n + 1 - k : ℕ) : K) / ((n + 1 : ℕ) : K)) * affineBernsteinPoly ξ₀ ξ₁ (n + 1) k +
        C (((k + 1 : ℕ) : K) / ((n + 1 : ℕ) : K)) *
          affineBernsteinPoly ξ₀ ξ₁ (n + 1) (k + 1) := by
  have hbase : bernsteinPolynomial K n k =
      C (((n + 1 - k : ℕ) : K) / ((n + 1 : ℕ) : K)) * bernsteinPolynomial K (n + 1) k +
        C (((k + 1 : ℕ) : K) / ((n + 1 : ℕ) : K)) *
          bernsteinPolynomial K (n + 1) (k + 1) := by
    have hdeg := Polynomial.bernsteinPolynomial_eq_sum_degree_elevation (K := K) hk (Nat.le_succ n)
    simp only [Nat.succ_eq_add_one] at hdeg
    have hIcc : Finset.Icc k (n + 1 - n + k) = {k, k + 1} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_pair (by omega)] at hdeg
    simp only [Nat.sub_self, Nat.add_sub_cancel_left, Nat.choose_zero_right, Nat.choose_one_right,
      mul_one, Nat.cast_one] at hdeg
    have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hch1 : ((n + 1).choose k : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch2 : ((n + 1).choose (k + 1) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc1 : (n.choose k : K) / ((n + 1).choose k : K) =
        ((n + 1 - k : ℕ) : K) / ((n + 1 : ℕ) : K) := by
      have hid : n.choose k * (n + 1) = (n + 1 - k) * (n + 1).choose k := by
        rw [Nat.choose_mul_succ_eq n k, mul_comm]
      have hidK : (n.choose k : K) * ((n + 1 : ℕ) : K) =
          ((n + 1 - k : ℕ) : K) * ((n + 1).choose k : K) := by
        exact_mod_cast hid
      rw [div_eq_div_iff hch1 hn1]
      exact hidK
    have hc2 : (n.choose k : K) / ((n + 1).choose (k + 1) : K) =
        ((k + 1 : ℕ) : K) / ((n + 1 : ℕ) : K) := by
      have hid : n.choose k * (n + 1) = (k + 1) * (n + 1).choose (k + 1) := by
        rw [mul_comm, Nat.add_one_mul_choose_eq n k, mul_comm]
      have hidK : (n.choose k : K) * ((n + 1 : ℕ) : K) =
          ((k + 1 : ℕ) : K) * ((n + 1).choose (k + 1) : K) := by
        exact_mod_cast hid
      rw [div_eq_div_iff hch2 hn1]
      exact hidK
    exact hdeg.trans (by rw [hc1, hc2])
  rw [affineBernsteinPoly_def, hbase, add_comp, mul_comp, mul_comp, C_comp, C_comp]
  simp_rw [← affineBernsteinPoly_def]

/-- The de Casteljau recursion `c^{(r)}_k = v(ξ) c^{(r-1)}_k + u(ξ) c^{(r-1)}_{k+1}`
(Proposition `prop:decasteljau`). -/
noncomputable def deCasteljau {K : Type*} [Field K] (ξ₀ ξ₁ ξ : K) (c : ℕ → K) :
    ℕ → ℕ → K
  | 0, k => c k
  | r + 1, k =>
      barycentricV ξ₀ ξ₁ ξ * deCasteljau ξ₀ ξ₁ ξ c r k +
        barycentricU ξ₀ ξ₁ ξ * deCasteljau ξ₀ ξ₁ ξ c r (k + 1)

theorem deCasteljau_zero {K : Type*} [Field K] (ξ₀ ξ₁ ξ : K) (c : ℕ → K) (k : ℕ) :
    deCasteljau ξ₀ ξ₁ ξ c 0 k = c k := by rw [deCasteljau]

theorem deCasteljau_succ {K : Type*} [Field K] (ξ₀ ξ₁ ξ : K) (c : ℕ → K) (r k : ℕ) :
    deCasteljau ξ₀ ξ₁ ξ c (r + 1) k =
      barycentricV ξ₀ ξ₁ ξ * deCasteljau ξ₀ ξ₁ ξ c r k +
        barycentricU ξ₀ ξ₁ ξ * deCasteljau ξ₀ ξ₁ ξ c r (k + 1) := by rw [deCasteljau]

/-- Invariance of the degree-$n$ Bernstein expansion along each step of de Casteljau's algorithm.
-/
private lemma deCasteljau_invariant {K : Type*} [Field K] {ξ₀ ξ₁ : K} (hξ : ξ₀ ≠ ξ₁)
    (ξ : K) (c : ℕ → K) (r m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        deCasteljau ξ₀ ξ₁ ξ c (r + 1) k * (affineBernsteinPoly ξ₀ ξ₁ m k).eval ξ =
      ∑ k ∈ Finset.range (m + 2),
        deCasteljau ξ₀ ξ₁ ξ c r k * (affineBernsteinPoly ξ₀ ξ₁ (m + 1) k).eval ξ := by
  let u := barycentricU ξ₀ ξ₁ ξ
  let v := barycentricV ξ₀ ξ₁ ξ
  let d := deCasteljau ξ₀ ξ₁ ξ c r
  have heval : ∀ n j : ℕ, (affineBernsteinPoly ξ₀ ξ₁ n j).eval ξ =
      (n.choose j : K) * u ^ j * v ^ (n - j) :=
    fun n j ↦ eval_affineBernsteinPoly_apply hξ n j ξ
  have hleft :
      ∑ k ∈ Finset.range (m + 1), d (k + 1) * ((m.choose k : K) * u ^ (k + 1) * v ^ (m - k)) +
        ∑ k ∈ Finset.range (m + 1), d k * ((m.choose k : K) * u ^ k * v ^ (m + 1 - k)) =
      ∑ k ∈ Finset.range (m + 1),
        deCasteljau ξ₀ ξ₁ ξ c (r + 1) k * (affineBernsteinPoly ξ₀ ξ₁ m k).eval ξ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [deCasteljau_succ, heval m k]
    have h1 : m + 1 - k = (m - k) + 1 := by omega
    change d (k + 1) * ((m.choose k : K) * u ^ (k + 1) * v ^ (m - k)) +
        d k * ((m.choose k : K) * u ^ k * v ^ (m + 1 - k)) =
      (v * d k + u * d (k + 1)) * ((m.choose k : K) * u ^ k * v ^ (m - k))
    rw [h1, pow_succ v (m - k), pow_succ u k]; ring
  have hs1 :
      ∑ k ∈ Finset.range (m + 1), d (k + 1) * ((m.choose k : K) * u ^ (k + 1) * v ^ (m - k)) =
        (∑ k ∈ Finset.range m,
          d (k + 1) * ((m.choose k : K) * u ^ (k + 1) * v ^ (m - k))) +
          d (m + 1) * u ^ (m + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
      mul_one]
  have hs2 :
      ∑ k ∈ Finset.range (m + 1), d k * ((m.choose k : K) * u ^ k * v ^ (m + 1 - k)) =
        d 0 * v ^ (m + 1) +
          ∑ k ∈ Finset.range m,
            d (k + 1) * ((m.choose (k + 1) : K) * u ^ (k + 1) * v ^ (m - k)) := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_mul,
      Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub]
  rw [← hleft, hs1, hs2, Finset.sum_range_succ, Finset.sum_range_succ', heval (m + 1) 0,
    heval (m + 1) (m + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    pow_zero, one_mul, mul_one]
  have hmerge :
      (∑ k ∈ Finset.range m, d (k + 1) * ((m.choose k : K) * u ^ (k + 1) * v ^ (m - k))) +
        (∑ k ∈ Finset.range m,
          d (k + 1) * ((m.choose (k + 1) : K) * u ^ (k + 1) * v ^ (m - k))) =
      ∑ k ∈ Finset.range m,
        deCasteljau ξ₀ ξ₁ ξ c r (k + 1) * (affineBernsteinPoly ξ₀ ξ₁ (m + 1) (k + 1)).eval ξ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [heval (m + 1) (k + 1), Nat.succ_sub_succ_eq_sub]
    have hpas : (((m + 1).choose (k + 1) : ℕ) : K) = (m.choose k : K) + (m.choose (k + 1) : K) :=
      by push_cast [Nat.choose_succ_succ m k]; ring
    rw [hpas]
    change d (k + 1) * _ + d (k + 1) * _ = d (k + 1) * _
    ring
  calc
    (∑ k ∈ Finset.range m, d (k + 1) * ((m.choose k : K) * u ^ (k + 1) * v ^ (m - k))) +
        d (m + 1) * u ^ (m + 1) +
        (d 0 * v ^ (m + 1) +
          ∑ k ∈ Finset.range m, d (k + 1) * ((m.choose (k + 1) : K) * u ^ (k + 1) * v ^ (m - k)))
        = d 0 * v ^ (m + 1) +
            ((∑ k ∈ Finset.range m, d (k + 1) * ((m.choose k : K) * u ^ (k + 1) * v ^ (m - k))) +
              ∑ k ∈ Finset.range m,
                d (k + 1) * ((m.choose (k + 1) : K) * u ^ (k + 1) * v ^ (m - k))) +
            d (m + 1) * u ^ (m + 1) := by ring
    _ = d 0 * v ^ (m + 1) +
          (∑ k ∈ Finset.range m,
            deCasteljau ξ₀ ξ₁ ξ c r (k + 1) * (affineBernsteinPoly ξ₀ ξ₁ (m + 1) (k + 1)).eval ξ) +
          d (m + 1) * u ^ (m + 1) := by rw [hmerge]
    _ = _ := by dsimp only [d]; ring

/-- Termination of de Casteljau's algorithm: `c^{(n)}_0` equals the
evaluation of $\sum_{k=0}^n c_k \mathcal{B}^n_k$ at $\xi$. -/
theorem deCasteljau_eval {K : Type*} [Field K] {ξ₀ ξ₁ : K} (hξ : ξ₀ ≠ ξ₁) (n : ℕ)
    (c : ℕ → K) (ξ : K) :
    deCasteljau ξ₀ ξ₁ ξ c n 0 =
      (∑ k ∈ Finset.range (n + 1), C (c k) * affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ := by
  have hloop : ∀ r m : ℕ, r + m = n →
      ∑ k ∈ Finset.range (m + 1),
          deCasteljau ξ₀ ξ₁ ξ c r k * (affineBernsteinPoly ξ₀ ξ₁ m k).eval ξ =
        ∑ k ∈ Finset.range (n + 1), c k * (affineBernsteinPoly ξ₀ ξ₁ n k).eval ξ := by
    intro r
    induction r with
    | zero => intro m hm; subst hm; simp [deCasteljau_zero]
    | succ r ih => intro m hm; rw [deCasteljau_invariant hξ ξ c r m, ih (m + 1) (by omega)]
  have h0 := hloop n 0 (by omega)
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at h0
  have h00 : (affineBernsteinPoly ξ₀ ξ₁ 0 0).eval ξ = 1 := by
    rw [eval_affineBernsteinPoly, bernsteinPolynomial]
    simp
  rw [h00, mul_one] at h0
  rw [h0, Polynomial.eval_finsetSum]
  simp only [eval_mul, eval_C]

/-- Every step of `deCasteljau` is a convex combination of the previous level when
$\xi \in [\xi_0, \xi_1]$ over $\mathbb{R}$. -/
theorem deCasteljau_mem_Icc {ξ₀ ξ₁ ξ : ℝ} (hξ : ξ₀ < ξ₁) (hξ_mem : ξ ∈ Set.Icc ξ₀ ξ₁)
    (c : ℕ → ℝ) {lo hi : ℝ} (hc : ∀ k, c k ∈ Set.Icc lo hi) :
    ∀ r k : ℕ, deCasteljau ξ₀ ξ₁ ξ c r k ∈ Set.Icc lo hi
  | 0, k => hc k
  | r + 1, k => by
    have ih1 := deCasteljau_mem_Icc hξ hξ_mem c hc r k
    have ih2 := deCasteljau_mem_Icc hξ hξ_mem c hc r (k + 1)
    have hu : 0 ≤ barycentricU ξ₀ ξ₁ ξ := barycentricU_nonneg hξ hξ_mem.1
    have hv : 0 ≤ barycentricV ξ₀ ξ₁ ξ := barycentricV_nonneg hξ hξ_mem.2
    have huv : barycentricU ξ₀ ξ₁ ξ + barycentricV ξ₀ ξ₁ ξ = 1 :=
      barycentricU_add_barycentricV hξ.ne ξ
    rw [deCasteljau_succ]
    refine ⟨?_, ?_⟩
    · have hlo : lo ≤ barycentricV ξ₀ ξ₁ ξ * lo + barycentricU ξ₀ ξ₁ ξ * lo := by
        rw [← add_mul, add_comm, huv, one_mul]
      exact hlo.trans (add_le_add (mul_le_mul_of_nonneg_left ih1.1 hv)
        (mul_le_mul_of_nonneg_left ih2.1 hu))
    · have hhi : barycentricV ξ₀ ξ₁ ξ * hi + barycentricU ξ₀ ξ₁ ξ * hi ≤ hi := by
        rw [← add_mul, add_comm, huv, one_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left ih1.2 hv)
        (mul_le_mul_of_nonneg_left ih2.2 hu)).trans hhi

end SpectralBernstein

end Papers.arxiv_2608_04802
