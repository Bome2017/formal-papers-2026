module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer and Martin Fuchs,
   "Giaquinta's example revisited: the Liouville property for a class of nonuniformly elliptic
   equations in low dimensions", arXiv:2610.11369v1, https://arxiv.org/abs/2610.11369v1.
   Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11369.Defs
public import Papers.arxiv_2610_11369.CutoffPhi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Caccioppoli-Type Inequality for Differentiated Solutions

This module establishes Caccioppoli-type inequalities for entire `C²` solutions `v` of
`div(∇F(∇v)) = 0` with convex `C²` density `F`, together with the diagonal Hessian formula
for separated-variable densities.

## Main declarations

* `Papers.«arxiv-2610.11369».integral_partialDeriv_mul_eq_neg`: integration by parts for coordinate
  partial derivatives of compactly supported `C¹` functions on `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2610.11369».bilinHessian`, `Papers.«arxiv-2610.11369».bilinHessian_symm`,
  `Papers.«arxiv-2610.11369».bilinHessian_nonneg`,
  `Papers.«arxiv-2610.11369».abs_bilinHessian_le_sqrt_mul_sqrt`: bilinear Hessian `D²F(P)(X, Y)`,
  symmetry, positive semidefiniteness for convex `C²` densities, and Cauchy–Schwarz inequality.
* `Papers.«arxiv-2610.11369».bilinHessian_separableDensity`: diagonal Hessian identity
  `D²f(P)(Q, Q) = ∑_{k=1}^n f_k''(P_k) Q_k²`.
* `Papers.«arxiv-2610.11369».integral_bilinHessian_test_eq_zero`: weak differentiated equation
  `∫ D²F(∇v)(∇∂_i v, ∇[η² ∂_i v Φ(∂_i v)]) dx = 0`.
* `Papers.«arxiv-2610.11369».caccioppoli_ineq_sqrt`,
  `Papers.«arxiv-2610.11369».caccioppoli_ineq`: Caccioppoli-type inequalities with explicit
  constants `c = 2` and `c = 4`.

## Source correspondence

* `arXiv:2610.11369` (`Giaquinta.tex:121-151`): Section 2 Lemma 2.1, including equation `(2.2)`
  (`caccioppoli_ineq_sqrt`), equation `(2.3)` (`\label{eq:lemma21_final}`, `caccioppoli_ineq`),
  and the differentiated weak form (`Giaquinta.tex:137`, `integral_bilinHessian_test_eq_zero`).
* `arXiv:2610.11369` (`Giaquinta.tex:164-167`): diagonal Hessian identity for separated-variable
  densities (`bilinHessian_separableDensity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_11369

open Filter _root_.MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

section IntegrationByParts

/-- Integration by parts for coordinate partial derivatives of compactly supported `C¹` functions
on `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_partialDeriv_mul_eq_neg {n : ℕ} (j : Fin n)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hsupp : HasCompactSupport h) :
    ∫ x, partialDeriv n j g x * h x = -∫ x, g x * partialDeriv n j h x := by
  let e := EuclideanSpace.single j (1 : ℝ)
  have hprod_cd : ContDiff ℝ 1 (fun x ↦ g x * h x) := hg.mul hh
  have hprod_supp : HasCompactSupport (fun x ↦ g x * h x) := hsupp.mul_left
  have hzero : ∫ x, fderiv ℝ (fun y ↦ g y * h y) x e = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hprod_cd hprod_supp e
  have hpt : ∀ x, fderiv ℝ (fun y ↦ g y * h y) x e =
      partialDeriv n j g x * h x + g x * partialDeriv n j h x := by
    intro x
    have hdg : HasFDerivAt g (fderiv ℝ g x) x := ((hg.differentiable one_ne_zero) x).hasFDerivAt
    have hdh : HasFDerivAt h (fderiv ℝ h x) x := ((hh.differentiable one_ne_zero) x).hasFDerivAt
    have hprod : (fun y ↦ g y * h y) = g * h := rfl
    rw [hprod, (hdg.mul hdh).fderiv, partialDeriv_def, partialDeriv_def]
    simp only [add_apply, smul_apply, smul_eq_mul, e]
    ring
  simp_rw [hpt] at hzero
  have hint1 : Integrable (fun x ↦ partialDeriv n j g x * h x) :=
    ((contDiff_partialDeriv n j (m := 0) hg).continuous.mul
      hh.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hint2 : Integrable (fun x ↦ g x * partialDeriv n j h x) :=
    (hg.continuous.mul (contDiff_partialDeriv n j (m := 0)
      hh).continuous).integrable_of_hasCompactSupport (hsupp.fderiv_apply (𝕜 := ℝ) e).mul_left
  rw [integral_add hint1 hint2] at hzero
  linarith

end IntegrationByParts

section BilinearHessian

/-- Bilinear Hessian `D²F(P)(X, Y) = D(DF)(P)(X)(Y)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def bilinHessian (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (P X Y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fderiv ℝ F) P X Y

theorem bilinHessian_def (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (P X Y : EuclideanSpace ℝ (Fin n)) :
    bilinHessian n F P X Y = fderiv ℝ (fderiv ℝ F) P X Y := rfl

/-- Left zero linearity of `bilinHessian`. -/
theorem bilinHessian_zero_left (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (P Y : EuclideanSpace ℝ (Fin n)) :
    bilinHessian n F P 0 Y = 0 := by
  simp [bilinHessian_def]

/-- Right zero linearity of `bilinHessian`. -/
theorem bilinHessian_zero_right (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (P X : EuclideanSpace ℝ (Fin n)) :
    bilinHessian n F P X 0 = 0 := by
  simp [bilinHessian_def]

/-- Left additivity of `bilinHessian`. -/
theorem bilinHessian_add_left (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (P X₁ X₂ Y : EuclideanSpace ℝ (Fin n)) :
    bilinHessian n F P (X₁ + X₂) Y = bilinHessian n F P X₁ Y + bilinHessian n F P X₂ Y := by
  simp [bilinHessian_def]

/-- Right additivity of `bilinHessian`. -/
theorem bilinHessian_add_right (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (P X Y₁ Y₂ : EuclideanSpace ℝ (Fin n)) :
    bilinHessian n F P X (Y₁ + Y₂) = bilinHessian n F P X Y₁ + bilinHessian n F P X Y₂ := by
  simp [bilinHessian_def]

/-- Left homogeneity of `bilinHessian`. -/
theorem bilinHessian_smul_left (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ) (P X Y : EuclideanSpace ℝ (Fin n)) :
    bilinHessian n F P (c • X) Y = c * bilinHessian n F P X Y := by
  simp [bilinHessian_def]

/-- Right homogeneity of `bilinHessian`. -/
theorem bilinHessian_smul_right (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ) (P X Y : EuclideanSpace ℝ (Fin n)) :
    bilinHessian n F P X (c • Y) = c * bilinHessian n F P X Y := by
  simp [bilinHessian_def]

/-- Right finite-sum linearity of `bilinHessian`. -/
theorem bilinHessian_sum_right {ι : Type*} (s : Finset ι) (n : ℕ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (P X : EuclideanSpace ℝ (Fin n))
    (Y : ι → EuclideanSpace ℝ (Fin n)) :
    bilinHessian n F P X (∑ i ∈ s, Y i) = ∑ i ∈ s, bilinHessian n F P X (Y i) := by
  simp [bilinHessian_def]

/-- Symmetry of the bilinear Hessian `D²F(P)(X, Y) = D²F(P)(Y, X)` for `F ∈ C²`. -/
theorem bilinHessian_symm {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ 2 F)
    (P X Y : EuclideanSpace ℝ (Fin n)) :
    bilinHessian n F P X Y = bilinHessian n F P Y X :=
  (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq X Y

private lemma partialDeriv_partialDeriv_eq_bilinHessian {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ 2 F) (j k : Fin n)
    (P : EuclideanSpace ℝ (Fin n)) :
    partialDeriv n j (partialDeriv n k F) P =
      bilinHessian n F P (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
  rw [partialDeriv_def, bilinHessian_def]
  have hdf : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) P) P :=
    (((hF.fderiv_right le_rfl).differentiable one_ne_zero) P).hasFDerivAt
  have hev : HasFDerivAt (partialDeriv n k F)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
        (fderiv ℝ (fderiv ℝ F) P)) P :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp P hdf
  rw [hev.fderiv]
  rfl

private lemma partialDeriv_partialDeriv_comm {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 2 v) (i k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv n i (partialDeriv n k v) x = partialDeriv n k (partialDeriv n i v) x := by
  rw [partialDeriv_partialDeriv_eq_bilinHessian hv i k x,
    partialDeriv_partialDeriv_eq_bilinHessian hv k i x, bilinHessian_symm hv]

/-- Positive semidefiniteness `D²F(P)(X, X) ≥ 0` for convex `C²` densities `F`. -/
theorem bilinHessian_nonneg {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hF : ContDiff ℝ 2 F)
    (P X : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bilinHessian n F P X X := by
  let γ : ℝ → ℝ := fun t ↦ F (P + t • X)
  have hline_cd : ContDiff ℝ 2 (fun t : ℝ ↦ P + t • X) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_cd : ContDiff ℝ 2 γ := hF.comp hline_cd
  have hγ_conv : ConvexOn ℝ Set.univ γ := by
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    have hpt : P + (u * a + v * b) • X = u • (P + a • X) + v • (P + b • X) := by
      calc P + (u * a + v * b) • X
          = (1 : ℝ) • P + (u * a + v * b) • X := by rw [one_smul]
        _ = (u + v) • P + (u * a + v * b) • X := by rw [huv]
        _ = (u • P + v • P) + ((u * a) • X + (v * b) • X) := by
            rw [add_smul, add_smul]
        _ = (u • P + u • (a • X)) + (v • P + v • (b • X)) := by
            rw [smul_smul, smul_smul]; abel
        _ = u • (P + a • X) + v • (P + b • X) := by
            rw [smul_add, smul_add]
    dsimp only [γ]
    have h2 := hconv.2 (Set.mem_univ (P + a • X)) (Set.mem_univ (P + b • X)) hu hv huv
    simp only [smul_eq_mul] at h2 ⊢
    rw [hpt]
    exact h2
  have hd1 : ∀ t : ℝ, HasDerivAt γ (fderiv ℝ F (P + t • X) X) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ P + s • X) X t := by
      simpa using ((hasDerivAt_id t).smul_const X).const_add P
    have h2 : HasFDerivAt F (fderiv ℝ F (P + t • X)) (P + t • X) :=
      (((hF.differentiable (by norm_num)) (P + t • X))).hasFDerivAt
    exact h2.comp_hasDerivAt t h1
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv γ) (bilinHessian n F (P + t • X) X X) t := by
    intro t
    have heq : deriv γ = fun s ↦ fderiv ℝ F (P + s • X) X := funext fun s ↦ (hd1 s).deriv
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ ↦ P + s • X) X t := by
      simpa using ((hasDerivAt_id t).smul_const X).const_add P
    have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (P + t • X)) (P + t • X) :=
      (((hF.fderiv_right le_rfl).differentiable one_ne_zero) (P + t • X)).hasFDerivAt
    have h3 : HasDerivAt (fun s ↦ fderiv ℝ F (P + s • X))
        (fderiv ℝ (fderiv ℝ F) (P + t • X) X) t := h2.comp_hasDerivAt t h1
    exact (ContinuousLinearMap.apply ℝ ℝ X).hasFDerivAt.comp_hasDerivAt t h3
  have hd2_0 : deriv (deriv γ) 0 = bilinHessian n F P X X := by
    simpa using (hd2 0).deriv
  rw [← hd2_0]
  by_contra hlt
  push Not at hlt
  set ε : ℝ := -(deriv (deriv γ) 0) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcont2 : Continuous (deriv (deriv γ)) := by
    have heq : deriv (deriv γ) = fun t ↦ bilinHessian n F (P + t • X) X X :=
      funext fun t ↦ (hd2 t).deriv
    rw [heq]
    have h2f : Continuous (fderiv ℝ (fderiv ℝ F)) :=
      (hF.fderiv_right le_rfl).continuous_fderiv one_ne_zero
    exact ((h2f.comp hline_cd.continuous).clm_apply continuous_const).clm_apply continuous_const
  have hopen : IsOpen {t : ℝ | deriv (deriv γ) t < -ε} :=
    isOpen_lt hcont2 continuous_const
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | deriv (deriv γ) t < -ε} := by
    dsimp [ε] at *; linarith
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  let ψ : ℝ → ℝ := fun t ↦ -γ t - (ε / 2) * t ^ 2
  have hψ_cd : ContDiff ℝ 2 ψ :=
    hγ_cd.neg.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hψ_d2 : ∀ t : ℝ, deriv (deriv ψ) t = -deriv (deriv γ) t - ε := by
    intro t
    have h1 : ∀ s : ℝ, HasDerivAt ψ (-deriv γ s - ε * s) s := by
      intro s
      have hsq : HasDerivAt (fun r : ℝ ↦ (ε / 2) * r ^ 2) (ε * s) s := by
        have hid2 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
          simpa [sq, two_mul] using (hasDerivAt_id s).fun_mul (hasDerivAt_id s)
        convert hid2.const_mul (ε / 2) using 1
        ring
      exact ((hd1 s).deriv ▸ hd1 s).neg.sub hsq
    have heq : deriv ψ = fun s ↦ -deriv γ s - ε * s := funext fun s ↦ (h1 s).deriv
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by
      simpa using (hasDerivAt_id t).const_mul ε
    have hsub := (hd2 t).neg.sub hlin
    have hsub_eq : (-deriv γ - fun s ↦ ε * s) = fun s ↦ -deriv γ s - ε * s := rfl
    rw [← hsub_eq, hsub.deriv, (hd2 t).deriv]
  have hψ_conv : ConvexOn ℝ (Set.Ioo (-δ) δ) ψ := by
    refine convexOn_of_deriv2_nonneg (convex_Ioo (-δ) δ) hψ_cd.continuous.continuousOn
      (fun t _ ↦ ((hψ_cd.of_le (by norm_num)).differentiable one_ne_zero t).differentiableWithinAt)
      (fun t _ ↦ (hψ_cd.differentiable_deriv_two t).differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ioo] at ht
    have htb : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    have hlt_ε : deriv (deriv γ) t < -ε := hball htb
    change 0 ≤ deriv (deriv ψ) t
    rw [hψ_d2 t]
    linarith
  have hm1 : -δ / 2 ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hm2 : δ / 2 ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hmid_ψ := hψ_conv.2 hm1 hm2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid_γ := hγ_conv.2 (Set.mem_univ (-δ / 2)) (Set.mem_univ (δ / 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have havg : (1 / 2 : ℝ) * (-δ / 2) + (1 / 2 : ℝ) * (δ / 2) = 0 := by ring
  simp only [smul_eq_mul] at hmid_ψ hmid_γ
  rw [havg] at hmid_ψ hmid_γ
  dsimp [ψ] at hmid_ψ
  have hsq_pos : 0 < (ε / 2) * (δ / 2) ^ 2 := by positivity
  nlinarith

/-- Cauchy–Schwarz inequality `|D²F(P)(X, Y)| ≤ √(D²F(P)(X, X)) √(D²F(P)(Y, Y))` for convex `C²`
densities `F`. -/
theorem abs_bilinHessian_le_sqrt_mul_sqrt {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hF : ContDiff ℝ 2 F)
    (P X Y : EuclideanSpace ℝ (Fin n)) :
    |bilinHessian n F P X Y| ≤
      Real.sqrt (bilinHessian n F P X X) * Real.sqrt (bilinHessian n F P Y Y) := by
  set A := bilinHessian n F P X X
  set B := bilinHessian n F P X Y
  set C := bilinHessian n F P Y Y
  have hA : 0 ≤ A := bilinHessian_nonneg hconv hF P X
  have hC : 0 ≤ C := bilinHessian_nonneg hconv hF P Y
  have hsymm : bilinHessian n F P Y X = B := bilinHessian_symm hF P Y X
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnn := bilinHessian_nonneg hconv hF P (t • X + Y)
    rw [bilinHessian_add_left, bilinHessian_add_right, bilinHessian_add_right,
      bilinHessian_smul_left, bilinHessian_smul_right, bilinHessian_smul_left,
      bilinHessian_smul_right, hsymm] at hnn
    dsimp [A, B, C]
    linarith [show t * (t * bilinHessian n F P X X) + t * bilinHessian n F P X Y +
      (t * bilinHessian n F P X Y + bilinHessian n F P Y Y) =
      bilinHessian n F P X X * t ^ 2 + 2 * bilinHessian n F P X Y * t +
        bilinHessian n F P Y Y by ring]
  have hdisc : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hB0 : B = 0 := by
        by_contra hBne
        have h := hquad (-(C + 1) / (2 * B))
        rw [← hA0] at h
        have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
        have hcalc : 0 * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
          field_simp; ring
        linarith
      simp [← hA0, hB0]
    · have h := hquad (-B / A)
      have hAne : A ≠ 0 := hApos.ne'
      have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
        field_simp; ring
      rw [hcalc, div_nonneg_iff] at h
      rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  calc |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- Diagonal Hessian formula `D²f(P)(Q, Q) = ∑_{k=1}^n f_k''(P_k) Q_k²` for separated-variable
anisotropic densities. -/
theorem bilinHessian_separableDensity {n : ℕ} {p lam Lam : Fin n → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : IsAnisotropicElliptic n p lam Lam f) (P Q : EuclideanSpace ℝ (Fin n)) :
    bilinHessian n (separableDensity n f) P Q Q =
      ∑ k : Fin n, deriv (deriv (f k)) (P k) * (Q k) ^ 2 := by
  have hf_cd : ∀ k : Fin n, ContDiff ℝ 2 (f k) := fun k ↦
    ((isAnisotropicElliptic1D_iff (p k) (lam k) (Lam k) (f k)).mp
      ((isAnisotropicElliptic_iff n p lam Lam f).mp hf k)).1
  let proj : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun k ↦ EuclideanSpace.proj k
  have hproj_apply : ∀ k R, proj k R = R k := fun _ _ ↦ rfl
  have hfderiv1 : fderiv ℝ (separableDensity n f) =
      fun R ↦ ∑ k : Fin n, deriv (f k) (R k) • proj k := by
    ext R
    have heq : separableDensity n f =
        fun S : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ Finset.univ, f k (S k) :=
      funext (separableDensity_def n f)
    rw [heq]
    have hd : HasFDerivAt (fun S : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ Finset.univ, f k (S k))
        (∑ k ∈ Finset.univ, deriv (f k) (R k) • proj k) R := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hfk : Differentiable ℝ (f k) :=
        ((hf_cd k).of_le (by norm_num)).differentiable one_ne_zero
      exact (hfk (R k)).hasDerivAt.comp_hasFDerivAt R (proj k).hasFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L _) hd.fderiv
  rw [bilinHessian_def, hfderiv1]
  have hd2 : HasFDerivAt (fun R ↦ ∑ k ∈ Finset.univ, deriv (f k) (R k) • proj k)
      (∑ k ∈ Finset.univ, (deriv (deriv (f k)) (P k) • proj k).smulRight (proj k)) P := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hdk : Differentiable ℝ (deriv (f k)) := (hf_cd k).differentiable_deriv_two
    have hcomp : HasFDerivAt (fun R : EuclideanSpace ℝ (Fin n) ↦ deriv (f k) (R k))
        (deriv (deriv (f k)) (P k) • proj k) P := by
      have hc := (hdk (P k)).hasDerivAt.comp_hasFDerivAt P (proj k).hasFDerivAt
      simpa [Function.comp_def, hproj_apply] using hc
    exact hcomp.smul_const (proj k)
  rw [hd2.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hproj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end BilinearHessian

section WeakDifferentiatedEquation

private lemma contDiff_gradient {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 0 (∇ v) := by
  have heq : (∇ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ ∑ r : Fin n, partialDeriv n r v x • EuclideanSpace.single r (1 : ℝ) :=
    funext (gradient_eq_sum_partialDeriv n v)
  rw [heq]
  suffices h : ∀ s : Finset (Fin n),
      ContDiff ℝ 0 (fun x ↦ ∑ r ∈ s, partialDeriv n r v x • EuclideanSpace.single r (1 : ℝ)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const :
      ContDiff ℝ 0 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n))))
  | @insert a s ha ih =>
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ r ∈ insert a s, partialDeriv n r v x • EuclideanSpace.single r (1 : ℝ)) =
        fun x ↦ partialDeriv n a v x • EuclideanSpace.single a (1 : ℝ) +
          ∑ r ∈ s, partialDeriv n r v x • EuclideanSpace.single r (1 : ℝ) := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact ((contDiff_partialDeriv n a (m := 0) hv).smul contDiff_const).add ih

private lemma differentiableAt_gradient {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (∇ v) x := by
  have heq : (∇ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun y ↦ ∑ r : Fin n, partialDeriv n r v y • EuclideanSpace.single r (1 : ℝ) :=
    funext (gradient_eq_sum_partialDeriv n v)
  rw [heq]
  suffices h : ∀ s : Finset (Fin n),
      DifferentiableAt ℝ
        (fun y ↦ ∑ r ∈ s, partialDeriv n r v y • EuclideanSpace.single r (1 : ℝ)) x from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert b s hb ih =>
    have hfun : (fun y ↦ ∑ r ∈ insert b s, partialDeriv n r v y • EuclideanSpace.single r (1 : ℝ)) =
        fun y ↦ partialDeriv n b v y • EuclideanSpace.single b (1 : ℝ) +
          ∑ r ∈ s, partialDeriv n r v y • EuclideanSpace.single r (1 : ℝ) := by
      funext y
      exact Finset.sum_insert hb
    rw [hfun]
    exact ((differentiableAt_partialDeriv n b hv).smul_const _).add ih

private lemma partialDeriv_gradient_eq {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 2 v) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (∇ v) x (EuclideanSpace.single i 1) = ∇ (partialDeriv n i v) x := by
  have heq : (∇ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun y ↦ ∑ r : Fin n, partialDeriv n r v y • EuclideanSpace.single r (1 : ℝ) :=
    funext (gradient_eq_sum_partialDeriv n v)
  rw [heq]
  have hd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ r ∈ Finset.univ,
        partialDeriv n r v y • EuclideanSpace.single r (1 : ℝ))
      (∑ r ∈ Finset.univ,
        (fderiv ℝ (partialDeriv n r v) x).smulRight (EuclideanSpace.single r (1 : ℝ))) x := by
    refine HasFDerivAt.fun_sum fun r _ ↦ ?_
    exact ((differentiableAt_partialDeriv n r hv).hasFDerivAt).smul_const
      (EuclideanSpace.single r (1 : ℝ))
  rw [hd.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [gradient_eq_sum_partialDeriv n (partialDeriv n i v) x]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← partialDeriv_def, partialDeriv_partialDeriv_comm hv i r x]

private lemma partialDeriv_partialDeriv_comp_gradient {n : ℕ}
    {F v : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ 2 F) (hv : ContDiff ℝ 2 v)
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv n i (fun y ↦ partialDeriv n j F (∇ v y)) x =
      bilinHessian n F (∇ v x) (∇ (partialDeriv n i v) x) (EuclideanSpace.single j 1) := by
  rw [partialDeriv_def]
  have hdF : HasFDerivAt (partialDeriv n j F) (fderiv ℝ (partialDeriv n j F) (∇ v x)) (∇ v x) :=
    (differentiableAt_partialDeriv n j hF).hasFDerivAt
  have hdv : HasFDerivAt (∇ v) (fderiv ℝ (∇ v) x) x :=
    (differentiableAt_gradient hv x).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ partialDeriv n j F (∇ v y))
      ((fderiv ℝ (partialDeriv n j F) (∇ v x)).comp (fderiv ℝ (∇ v) x)) x :=
    hdF.comp x hdv
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, partialDeriv_gradient_eq hv i x]
  have hdf : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (∇ v x)) (∇ v x) :=
    (((hF.fderiv_right le_rfl).differentiable one_ne_zero) (∇ v x)).hasFDerivAt
  have hev : HasFDerivAt (partialDeriv n j F)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (fderiv ℝ (fderiv ℝ F) (∇ v x))) (∇ v x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp (∇ v x) hdf
  rw [hev.fderiv]
  rfl

private lemma partialDeriv_translate {n : ℕ} (j : Fin n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (h x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv n j (fun y ↦ φ (y + h)) x = partialDeriv n j φ (x + h) := by
  rw [partialDeriv_def, partialDeriv_def]
  have hd1 : HasFDerivAt φ (fderiv ℝ φ (x + h)) (x + h) :=
    ((hφ.differentiable one_ne_zero) (x + h)).hasFDerivAt
  have hd2 : HasFDerivAt (fun y ↦ y + h) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const h
  have hcomp : (fun y ↦ φ (y + h)) = φ ∘ fun y ↦ y + h := rfl
  rw [hcomp, (hd1.comp x hd2).fderiv]
  rfl

private lemma sum_integral_eq_integral_sum {n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ j : Fin n, Integrable (f j)) :
    ∑ j : Fin n, ∫ x, f j x = ∫ x, ∑ j : Fin n, f j x := by
  suffices h : ∀ s : Finset (Fin n),
      (∑ j ∈ s, ∫ x, f j x = ∫ x, ∑ j ∈ s, f j x) ∧ Integrable (fun x ↦ ∑ j ∈ s, f j x) from
    (h Finset.univ).1
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨(integral_zero (EuclideanSpace ℝ (Fin n)) ℝ).symm, integrable_zero _ _ _⟩
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact ⟨by rw [ih.1, ← integral_add (hf b) ih.2], (hf b).add ih.2⟩

/-- Weak differentiated equation for entire `C²` solutions of `div(∇F(∇v)) = 0` tested against
`φ = η² ∂_i v Φ(∂_i v)`. -/
theorem integral_bilinHessian_test_eq_zero {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : IsEntireConvexDivSolution n F v)
    {m : ℕ} {Φ : ℝ → ℝ} (hΦ : IsCutoffPowPhi m Φ) (i : Fin n)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη_cd : ContDiff ℝ 1 η) (hη_cpt : HasCompactSupport η) :
    ∫ x, bilinHessian n F (∇ v x) (∇ (partialDeriv n i v) x)
      (∇ (fun y ↦ η y ^ 2 * partialDeriv n i v y * Φ (partialDeriv n i v y)) x) = 0 := by
  obtain ⟨_, hF_cd, hv_cd, hv_sol⟩ := (isEntireConvexDivSolution_iff n F v).mp hv
  obtain ⟨hΦ_cd, _, _, _⟩ := (isCutoffPowPhi_iff m Φ).mp hΦ
  let w : EuclideanSpace ℝ (Fin n) → ℝ := partialDeriv n i v
  have hw_cd : ContDiff ℝ 1 w := contDiff_partialDeriv n i (m := 1) hv_cd
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ η y ^ 2 * w y * Φ (w y)
  have hφ_cd : ContDiff ℝ 1 φ := ((hη_cd.pow 2).mul hw_cd).mul (hΦ_cd.comp hw_cd)
  have hη2_cpt : HasCompactSupport (fun y ↦ η y ^ 2) := by
    have hsq : (fun y ↦ η y ^ 2) = η * η := funext fun y ↦ sq (η y)
    rw [hsq]
    exact hη_cpt.mul_left
  have hφ_supp : HasCompactSupport φ := hη2_cpt.mul_right.mul_right
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hei_norm : ‖ei‖ ≤ 1 := by
    simp only [ei, PiLp.norm_single, Real.norm_eq_abs, abs_one, le_rfl]
  let A : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦ partialDeriv n j F (∇ v x)
  have hA_cd : ∀ j : Fin n, ContDiff ℝ 1 (A j) := fun j ↦
    (contDiff_partialDeriv n j (m := 1) hF_cd).comp
      (hv_cd.gradient_right le_rfl)
  obtain ⟨Rφ, hRφ⟩ := (hφ_supp.isCompact.isBounded).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max Rφ 0 + 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right Rφ 0]
  have hφ_zero_outside : ∀ y : EuclideanSpace ℝ (Fin n), Rφ < ‖y‖ → φ y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := hRφ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    linarith
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp [a]; positivity
  have ha_le : ∀ k : ℕ, a k ≤ 1 := fun k ↦ by
    dsimp [a]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep : ∀ k : ℕ, ∑ j : Fin n,
      ∫ y, ((a k)⁻¹ * (A j (y - a k • ei) - A j y)) * partialDeriv n j φ y = 0 := by
    intro k
    let ψk : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (a k)⁻¹ * (φ (x + a k • ei) - φ x)
    have hψk_cd : ContDiff ℝ 1 ψk :=
      contDiff_const.mul ((hφ_cd.comp (contDiff_id.add contDiff_const)).sub hφ_cd)
    have hψk_supp : HasCompactSupport ψk := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ?_
      intro x hx
      rw [Function.mem_support] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have hx1 : Rφ < ‖x‖ := by dsimp [R] at hgt; linarith [le_max_left Rφ 0]
      have hx2 : Rφ < ‖x + a k • ei‖ := by
        have htri : ‖x‖ ≤ ‖x + a k • ei‖ + ‖a k • ei‖ := by
          simpa using norm_sub_le (x + a k • ei) (a k • ei)
        have hsm : ‖a k • ei‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha_pos k)]
          calc a k * ‖ei‖ ≤ 1 * 1 := by gcongr; exact ha_le k
            _ = 1 := one_mul 1
        dsimp [R] at hgt
        linarith [le_max_left Rφ 0]
      simp [ψk, hφ_zero_outside x hx1, hφ_zero_outside (x + a k • ei) hx2] at hx
    have hibp : ∀ j : Fin n,
        ∫ x, A j x * partialDeriv n j ψk x = -∫ x, partialDeriv n j (A j) x * ψk x :=
      fun j ↦ by linarith [integral_partialDeriv_mul_eq_neg j (hA_cd j) hψk_cd hψk_supp]
    have hsum_zero : ∑ j : Fin n, ∫ x, A j x * partialDeriv n j ψk x = 0 := by
      simp_rw [hibp, ← integral_neg]
      have hint_j : ∀ j : Fin n, Integrable (fun x ↦ -(partialDeriv n j (A j) x * ψk x)) :=
        fun j ↦ (((contDiff_partialDeriv n j (m := 0) (hA_cd j)).continuous).mul
          hψk_cd.continuous).integrable_of_hasCompactSupport hψk_supp.mul_left |>.neg
      rw [sum_integral_eq_integral_sum hint_j]
      have hzero_fn : (fun x ↦ ∑ j : Fin n, -(partialDeriv n j (A j) x * ψk x)) = 0 := by
        ext x
        simp only [Pi.zero_apply]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_eq_zero, hv_sol x, zero_mul]
      rw [hzero_fn]
      simp
    have hshift : ∀ j : Fin n,
        ∫ x, A j x * partialDeriv n j ψk x =
          ∫ y, ((a k)⁻¹ * (A j (y - a k • ei) - A j y)) * partialDeriv n j φ y := by
      intro j
      have hdψ : ∀ x, partialDeriv n j ψk x =
          (a k)⁻¹ * (partialDeriv n j φ (x + a k • ei) - partialDeriv n j φ x) := by
        intro x
        dsimp [ψk]
        rw [partialDeriv_def, partialDeriv_def, partialDeriv_def]
        have hd1 : HasFDerivAt (fun y ↦ φ (y + a k • ei))
            (fderiv ℝ (fun y ↦ φ (y + a k • ei)) x) x :=
          (((hφ_cd.comp (contDiff_id.add contDiff_const)).differentiable one_ne_zero) x).hasFDerivAt
        have hd2 : HasFDerivAt φ (fderiv ℝ φ x) x :=
          ((hφ_cd.differentiable one_ne_zero) x).hasFDerivAt
        have hfeq : (fun y ↦ (a k)⁻¹ * (φ (y + a k • ei) - φ y)) =
            (a k)⁻¹ • ((fun y ↦ φ (y + a k • ei)) - φ) := by
          ext y; simp [smul_eq_mul]
        rw [hfeq, ((hd1.sub hd2).const_smul (a k)⁻¹).fderiv]
        simp only [smul_apply, sub_apply, smul_eq_mul]
        have htr := partialDeriv_translate j hφ_cd (a k • ei) x
        rw [partialDeriv_def, partialDeriv_def] at htr
        rw [htr]
      have hint_a : Integrable (fun x ↦ (a k)⁻¹ * (A j x * partialDeriv n j φ (x + a k • ei))) := by
        refine Integrable.const_mul ?_ _
        refine ((hA_cd j).continuous.mul
          ((contDiff_partialDeriv n j (m := 0) hφ_cd).continuous.comp
            (continuous_id.add continuous_const))).integrable_of_hasCompactSupport ?_
        have hsupp_tr : HasCompactSupport (fun x ↦ partialDeriv n j φ (x + a k • ei)) := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ?_
          intro x hx
          rw [Function.mem_support] at hx
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt
          push Not at hgt
          have hx2 : Rφ < ‖x + a k • ei‖ := by
            have htri : ‖x‖ ≤ ‖x + a k • ei‖ + ‖a k • ei‖ := by
              simpa using norm_sub_le (x + a k • ei) (a k • ei)
            have hsm : ‖a k • ei‖ ≤ 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha_pos k)]
              calc a k * ‖ei‖ ≤ 1 * 1 := by gcongr; exact ha_le k
                _ = 1 := one_mul 1
            dsimp [R] at hgt
            linarith [le_max_left Rφ 0]
          have hnot : x + a k • ei ∉ tsupport φ := by
            intro hmem
            have hb := hRφ hmem
            rw [Metric.mem_closedBall, dist_zero_right] at hb
            linarith
          have h0 : partialDeriv n j φ (x + a k • ei) = 0 := by
            rw [partialDeriv_def, fderiv_of_notMem_tsupport ℝ hnot]; rfl
          exact hx h0
        exact hsupp_tr.mul_left
      have hint_b : Integrable (fun x ↦ (a k)⁻¹ * (A j x * partialDeriv n j φ x)) := by
        refine Integrable.const_mul ?_ _
        exact ((hA_cd j).continuous.mul
          (contDiff_partialDeriv n j (m := 0) hφ_cd).continuous).integrable_of_hasCompactSupport
          (hφ_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)).mul_left
      have hsplit : (fun x ↦ A j x * partialDeriv n j ψk x) =
          fun x ↦ (a k)⁻¹ * (A j x * partialDeriv n j φ (x + a k • ei)) -
            (a k)⁻¹ * (A j x * partialDeriv n j φ x) := by
        ext x; rw [hdψ x]; ring
      rw [hsplit, integral_sub hint_a hint_b]
      have htr_int : ∫ x, (a k)⁻¹ * (A j x * partialDeriv n j φ (x + a k • ei)) =
          ∫ y, (a k)⁻¹ * (A j (y - a k • ei) * partialDeriv n j φ y) := by
        have hadd := MeasureTheory.integral_add_right_eq_self
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (fun y ↦ (a k)⁻¹ * (A j (y - a k • ei) * partialDeriv n j φ y)) (a k • ei)
        simpa only [add_sub_cancel_right] using hadd
      rw [htr_int]
      have hint_a' :
          Integrable (fun y ↦ (a k)⁻¹ * (A j (y - a k • ei) * partialDeriv n j φ y)) := by
        refine Integrable.const_mul ?_ _
        exact (((hA_cd j).continuous.comp (continuous_id.sub continuous_const)).mul
          (contDiff_partialDeriv n j (m := 0) hφ_cd).continuous).integrable_of_hasCompactSupport
          (hφ_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)).mul_left
      rw [← integral_sub hint_a' hint_b]
      congr 1; ext y; ring
    simp_rw [hshift] at hsum_zero
    exact hsum_zero
  have hlim : ∀ j : Fin n,
      Tendsto (fun k ↦ ∫ y, ((a k)⁻¹ * (A j (y - a k • ei) - A j y)) * partialDeriv n j φ y)
        atTop (𝓝 (∫ y, -partialDeriv n i (A j) y * partialDeriv n j φ y)) := by
    intro j
    have hcont_df : Continuous (fun y ↦ ‖fderiv ℝ (A j) y‖) :=
      ((hA_cd j).continuous_fderiv one_ne_zero).norm
    obtain ⟨MA, hMA_bd⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
        hcont_df.continuousOn
    set M : ℝ := max MA 0
    have hM_nonneg : 0 ≤ M := le_max_right MA 0
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y ↦ M * |partialDeriv n j φ y|) ?_ ?_ ?_ ?_
    · intro k
      exact ((continuous_const.mul (((hA_cd j).continuous.comp
        (continuous_id.sub continuous_const)).sub (hA_cd j).continuous)).mul
        (contDiff_partialDeriv n j (m := 0) hφ_cd).continuous).aestronglyMeasurable
    · exact (continuous_const.mul
        (contDiff_partialDeriv n j (m := 0) hφ_cd).continuous.abs).integrable_of_hasCompactSupport
        ((hφ_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)).abs).mul_left
    · intro k
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ tsupport φ
      · have hy_ball : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
          have hb := hRφ hy
          rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
          dsimp [R]; linarith [le_max_left Rφ 0]
        have hy_sub_ball : y - a k • ei ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
          rw [Metric.mem_closedBall, dist_zero_right] at hy_ball ⊢
          have hb := hRφ hy
          rw [Metric.mem_closedBall, dist_zero_right] at hb
          have hsm : ‖a k • ei‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha_pos k)]
            calc a k * ‖ei‖ ≤ 1 * 1 := by gcongr; exact ha_le k
              _ = 1 := one_mul 1
          calc ‖y - a k • ei‖ ≤ ‖y‖ + ‖a k • ei‖ := norm_sub_le y (a k • ei)
            _ ≤ Rφ + 1 := by linarith
            _ ≤ R := by dsimp [R]; linarith [le_max_left Rφ 0]
        have hmvt : ‖A j (y - a k • ei) - A j y‖ ≤ M * ‖(y - a k • ei) - y‖ := by
          have hconvB : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
            convex_closedBall 0 R
          refine hconvB.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ (hA_cd j).differentiable one_ne_zero z)
            (fun z hz ↦ ?_) hy_ball hy_sub_ball
          have hzb := hMA_bd z hz
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hzb
          exact hzb.trans (le_max_left MA 0)
        have hdiff_norm : ‖(y - a k • ei) - y‖ ≤ a k := by
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (ha_pos k)]
          exact mul_le_of_le_one_right (ha_pos k).le hei_norm
        have hquot_le : |(a k)⁻¹ * (A j (y - a k • ei) - A j y)| ≤ M := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (ha_pos k)), ← Real.norm_eq_abs]
          calc (a k)⁻¹ * ‖A j (y - a k • ei) - A j y‖
              ≤ (a k)⁻¹ * (M * a k) := by
                gcongr
                exact hmvt.trans (mul_le_mul_of_nonneg_left hdiff_norm hM_nonneg)
            _ = M := by field_simp [(ha_pos k).ne']
        exact mul_le_mul_of_nonneg_right hquot_le (abs_nonneg _)
      · have h0 : partialDeriv n j φ y = 0 := by
          rw [partialDeriv_def, fderiv_of_notMem_tsupport ℝ hy]; rfl
        simp [h0]
    · filter_upwards with y
      have hderiv : HasDerivAt (fun t : ℝ ↦ A j (y - t • ei)) (-partialDeriv n i (A j) y) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ y - t • ei) (-ei) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_sub y
        have h2 : HasFDerivAt (A j) (fderiv ℝ (A j) (y - (0 : ℝ) • ei)) (y - (0 : ℝ) • ei) :=
          ((hA_cd j).differentiable one_ne_zero (y - (0 : ℝ) • ei)).hasFDerivAt
        have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
        simpa [Function.comp_def, partialDeriv_def, ei] using h3
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (A j (y - t • ei) - A j y))
          (𝓝[≠] 0) (𝓝 (-partialDeriv n i (A j) y)) := by
        have hs := hderiv.tendsto_slope_zero
        simpa [slope_def_field, div_eq_inv_mul] using hs
      have ha_nhds : Tendsto a atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tendsto
          (Eventually.of_forall fun k ↦ (ha_pos k).ne')
      exact (hslope.comp ha_nhds).mul_const (partialDeriv n j φ y)
  have hsum_lim : Tendsto (fun k ↦ ∑ j : Fin n,
      ∫ y, ((a k)⁻¹ * (A j (y - a k • ei) - A j y)) * partialDeriv n j φ y)
      atTop (𝓝 (∑ j : Fin n, ∫ y, -partialDeriv n i (A j) y * partialDeriv n j φ y)) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact (hlim b).add ih
  have hsum_const : (fun k ↦ ∑ j : Fin n,
      ∫ y, ((a k)⁻¹ * (A j (y - a k • ei) - A j y)) * partialDeriv n j φ y) = fun _ ↦ 0 :=
    funext hstep
  rw [hsum_const] at hsum_lim
  have heq0 : ∑ j : Fin n, ∫ y, -partialDeriv n i (A j) y * partialDeriv n j φ y = 0 :=
    tendsto_nhds_unique hsum_lim tendsto_const_nhds
  have hint_term :
      ∀ j : Fin n, Integrable (fun y ↦ -partialDeriv n i (A j) y * partialDeriv n j φ y) :=
    fun j ↦ (((contDiff_partialDeriv n i (m := 0) (hA_cd j)).continuous.neg).mul
      (contDiff_partialDeriv n j (m := 0) hφ_cd).continuous).integrable_of_hasCompactSupport
      (hφ_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)).mul_left
  rw [sum_integral_eq_integral_sum hint_term] at heq0
  have hpointwise : ∀ y, ∑ j : Fin n, -partialDeriv n i (A j) y * partialDeriv n j φ y =
      -(bilinHessian n F (∇ v y) (∇ (partialDeriv n i v) y) (∇ φ y)) := by
    intro y
    rw [gradient_eq_sum_partialDeriv n φ y, bilinHessian_sum_right]
    simp only [bilinHessian_smul_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [A]
    rw [partialDeriv_partialDeriv_comp_gradient hF_cd hv_cd i j y]
    ring
  simp_rw [hpointwise, integral_neg, neg_eq_zero] at heq0
  exact heq0

end WeakDifferentiatedEquation

section Lemma21

private lemma gradient_phi_eq {n : ℕ} {η w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hη : ContDiff ℝ 1 η) (hw : ContDiff ℝ 1 w) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ η y ^ 2 * w y * Φ (w y)) x =
      (2 * η x * w x * Φ (w x)) • ∇ η x +
        (η x ^ 2 * Φ (w x)) • ∇ w x +
        (η x ^ 2 * w x * deriv Φ (w x)) • ∇ w x := by
  have hdη : HasFDerivAt η (fderiv ℝ η x) x := ((hη.differentiable one_ne_zero) x).hasFDerivAt
  have hdw : HasFDerivAt w (fderiv ℝ w x) x := ((hw.differentiable one_ne_zero) x).hasFDerivAt
  have hdΦ : HasDerivAt Φ (deriv Φ (w x)) (w x) :=
    ((hΦ.differentiable one_ne_zero) (w x)).hasDerivAt
  have hdη2 : HasFDerivAt (fun y ↦ η y ^ 2) ((2 * η x) • fderiv ℝ η x) x := by
    have hmul : HasFDerivAt (fun y ↦ η y * η y) (η x • fderiv ℝ η x + η x • fderiv ℝ η x) x :=
      hdη.mul hdη
    have hsq : (fun y ↦ η y ^ 2) = fun y ↦ η y * η y := funext fun y ↦ sq (η y)
    rw [hsq]
    refine hmul.congr_fderiv ?_
    ext z; simp; ring
  have hd12 : HasFDerivAt (fun y ↦ η y ^ 2 * w y)
      ((η x ^ 2) • fderiv ℝ w x + w x • ((2 * η x) • fderiv ℝ η x)) x :=
    hdη2.mul hdw
  have hdΦw : HasFDerivAt (fun y ↦ Φ (w y)) (deriv Φ (w x) • fderiv ℝ w x) x :=
    hdΦ.comp_hasFDerivAt x hdw
  have hd_eq : fderiv ℝ (fun y ↦ η y ^ 2 * w y * Φ (w y)) x =
      fderiv ℝ ((fun y ↦ η y ^ 2 * w y) * fun y ↦ Φ (w y)) x := rfl
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, hd_eq, (hd12.mul hdΦw).fderiv]
  simp only [map_add, map_smul, toDual_gradient]
  module

private lemma integral_mul_le_sqrt_mul_sqrt {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁_meas : AEStronglyMeasurable f₁ μ) (hf₂_meas : AEStronglyMeasurable f₂ μ)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₁_sq : Integrable (fun x ↦ f₁ x ^ 2) μ)
    (hf₂_sq : Integrable (fun x ↦ f₂ x ^ 2) μ) :
    ∫ x, f₁ x * f₂ x ∂μ ≤
      Real.sqrt (∫ x, f₁ x ^ 2 ∂μ) * Real.sqrt (∫ x, f₂ x ^ 2 ∂μ) := by
  have hprod_int : Integrable (fun x ↦ f₁ x * f₂ x) μ := by
    refine (hf₁_sq.add hf₂_sq).mono' (hf₁_meas.mul hf₂_meas) (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf₁_nn x) (hf₂_nn x))]
    nlinarith [sq_nonneg (f₁ x - f₂ x)]
  set A := ∫ x, f₁ x ^ 2 ∂μ
  set B := ∫ x, f₁ x * f₂ x ∂μ
  set C := ∫ x, f₂ x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f₁ x)
  have hB : 0 ≤ B := integral_nonneg fun x ↦ mul_nonneg (hf₁_nn x) (hf₂_nn x)
  have hC : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg (f₂ x)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f₁ x - f₂ x) ^ 2 ∂μ :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * f₁ x - f₂ x) ^ 2) =
        fun x ↦ (t ^ 2 * f₁ x ^ 2 - 2 * t * (f₁ x * f₂ x)) + f₂ x ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x ↦ t ^ 2 * f₁ x ^ 2 - 2 * t * (f₁ x * f₂ x)) μ :=
      (hf₁_sq.const_mul (t ^ 2)).sub (hprod_int.const_mul (2 * t))
    rw [hexp, integral_add hsub_int hf₂_sq,
      integral_sub (hf₁_sq.const_mul (t ^ 2)) (hprod_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    dsimp [A, B, C]
    linarith [show t ^ 2 * ∫ x, f₁ x ^ 2 ∂μ - 2 * t * ∫ x, f₁ x * f₂ x ∂μ + ∫ x, f₂ x ^ 2 ∂μ =
      (∫ x, f₁ x ^ 2 ∂μ) * t ^ 2 - 2 * (∫ x, f₁ x * f₂ x ∂μ) * t + ∫ x, f₂ x ^ 2 ∂μ by ring]
  have hdisc : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hB0 : B = 0 := by
        by_contra hBne
        have h := hquad ((C + 1) / (2 * B))
        rw [← hA0] at h
        have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
        have hcalc : 0 * ((C + 1) / (2 * B)) ^ 2 - 2 * B * ((C + 1) / (2 * B)) + C = -1 := by
          field_simp; ring
        linarith
      simp [← hA0, hB0]
    · have h := hquad (B / A)
      have hAne : A ≠ 0 := hApos.ne'
      have hcalc : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
        field_simp; ring
      rw [hcalc, div_nonneg_iff] at h
      rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

private lemma tsupport_gradient_subset {n : ℕ} (η : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (∇ η) ⊆ tsupport η := by
  intro x hx
  by_contra hxη
  have hnear : ∀ᶠ y in 𝓝 x, ∇ η y = 0 := by
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hxη] with y hy
    have hloc : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    rw [TauCeti.gradient_eq_zero_iff, hloc.fderiv_eq, fderiv_zero]
    simp only [Pi.zero_apply]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hnear) hx

/-- Square-root Caccioppoli-type inequality with constant `c = 2` for entire `C²` solutions of
`div(∇F(∇v)) = 0` with convex `C²` density `F`. -/
theorem caccioppoli_ineq_sqrt {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : IsEntireConvexDivSolution n F v)
    {m : ℕ} {Φ : ℝ → ℝ} (hΦ : IsCutoffPowPhi m Φ) (i : Fin n)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    (hη_cpt : HasCompactSupport η) (hη_rng : ∀ x, η x ∈ Set.Icc 0 1) :
    ∫ x in tsupport η,
      bilinHessian n F (∇ v x) (∇ (partialDeriv n i v) x) (∇ (partialDeriv n i v) x) *
        Φ (partialDeriv n i v x) * η x ^ 2 ≤
      2 * Real.sqrt (∫ x in tsupport (∇ η),
        bilinHessian n F (∇ v x) (∇ (partialDeriv n i v) x) (∇ (partialDeriv n i v) x) *
          Φ (partialDeriv n i v x) * η x ^ 2) *
        Real.sqrt (∫ x in tsupport (∇ η),
          bilinHessian n F (∇ v x) (∇ η x) (∇ η x) *
            |partialDeriv n i v x| ^ 2 * Φ (partialDeriv n i v x)) := by
  obtain ⟨hF_conv, hF_cd, hv_cd, _⟩ := (isEntireConvexDivSolution_iff n F v).mp hv
  obtain ⟨hΦ_cd, _, _, hΦ_mono⟩ := (isCutoffPowPhi_iff m Φ).mp hΦ
  let w : EuclideanSpace ℝ (Fin n) → ℝ := partialDeriv n i v
  have hw_cd : ContDiff ℝ 1 w := contDiff_partialDeriv n i (m := 1) hv_cd
  have h2F_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF_cd.fderiv_right le_rfl).continuous_fderiv one_ne_zero
  have hgv_cont : Continuous (∇ v) :=
    (contDiff_gradient (hv_cd.of_le (by norm_num))).continuous
  have hgw_cont : Continuous (∇ w) := (contDiff_gradient hw_cd).continuous
  have hgη_cont : Continuous (∇ η) := (contDiff_gradient hη_cd).continuous
  have hη2_cpt : HasCompactSupport (fun y ↦ η y ^ 2) := by
    have hsq : (fun y ↦ η y ^ 2) = η * η := funext fun y ↦ sq (η y)
    rw [hsq]
    exact hη_cpt.mul_left
  let T1 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    bilinHessian n F (∇ v x) (∇ w x) (∇ w x) * Φ (w x) * η x ^ 2
  let T2 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    bilinHessian n F (∇ v x) (∇ w x) (∇ w x) * (w x * deriv Φ (w x)) * η x ^ 2
  let T3 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    bilinHessian n F (∇ v x) (∇ w x) (∇ η x) * η x * w x * Φ (w x)
  have hT1_cont : Continuous T1 :=
    ((((h2F_cont.comp hgv_cont).clm_apply hgw_cont).clm_apply hgw_cont).mul
      (hΦ_cd.continuous.comp hw_cd.continuous)).mul (hη_cd.continuous.pow 2)
  have hT2_cont : Continuous T2 :=
    ((((h2F_cont.comp hgv_cont).clm_apply hgw_cont).clm_apply hgw_cont).mul
      (hw_cd.continuous.mul ((hΦ_cd.continuous_deriv le_rfl).comp hw_cd.continuous))).mul
      (hη_cd.continuous.pow 2)
  have hT3_cont : Continuous T3 :=
    (((((h2F_cont.comp hgv_cont).clm_apply hgw_cont).clm_apply hgη_cont).mul hη_cd.continuous).mul
      hw_cd.continuous).mul (hΦ_cd.continuous.comp hw_cd.continuous)
  have hT1_int : Integrable T1 :=
    hT1_cont.integrable_of_hasCompactSupport hη2_cpt.mul_left
  have hT2_int : Integrable T2 :=
    hT2_cont.integrable_of_hasCompactSupport hη2_cpt.mul_left
  have hT3_int : Integrable T3 :=
    hT3_cont.integrable_of_hasCompactSupport hη_cpt.mul_left.mul_right.mul_right
  have hweak := integral_bilinHessian_test_eq_zero hv hΦ i hη_cd hη_cpt
  have hexp : (fun x ↦ bilinHessian n F (∇ v x) (∇ (partialDeriv n i v) x)
      (∇ (fun y ↦ η y ^ 2 * partialDeriv n i v y * Φ (partialDeriv n i v y)) x)) =
      fun x ↦ (T1 x + T2 x) + 2 * T3 x := by
    ext x
    change bilinHessian n F (∇ v x) (∇ w x) (∇ (fun y ↦ η y ^ 2 * w y * Φ (w y)) x) = _
    rw [gradient_phi_eq hη_cd hw_cd hΦ_cd x, bilinHessian_add_right, bilinHessian_add_right,
      bilinHessian_smul_right, bilinHessian_smul_right, bilinHessian_smul_right]
    dsimp [T1, T2, T3]
    ring
  rw [hexp] at hweak
  have hT12_int : Integrable (fun x ↦ T1 x + T2 x) := hT1_int.add hT2_int
  have h2T3_int : Integrable (fun x ↦ 2 * T3 x) := hT3_int.const_mul 2
  rw [integral_add hT12_int h2T3_int, integral_add hT1_int hT2_int, integral_const_mul] at hweak
  have hT2_nonneg : 0 ≤ ∫ x, T2 x := by
    refine integral_nonneg fun x ↦ ?_
    dsimp [T2]
    exact mul_nonneg
      (mul_nonneg (bilinHessian_nonneg hF_conv hF_cd (∇ v x) (∇ w x)) (hΦ_mono (w x)))
      (sq_nonneg (η x))
  have hbound1 : ∫ x, T1 x ≤ -2 * ∫ x, T3 x := by linarith
  have hT1_set : ∫ x in tsupport η, T1 x = ∫ x, T1 x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    dsimp [T1]
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hT3_set : ∫ x in tsupport (∇ η), T3 x = ∫ x, T3 x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    dsimp [T3]
    rw [image_eq_zero_of_notMem_tsupport hx, bilinHessian_zero_right]
    ring
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sqrt (T1 x)
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    Real.sqrt (bilinHessian n F (∇ v x) (∇ η x) (∇ η x) * |w x| ^ 2 * Φ (w x))
  have hT1_nn : ∀ x, 0 ≤ T1 x := fun x ↦
    mul_nonneg (mul_nonneg (bilinHessian_nonneg hF_conv hF_cd (∇ v x) (∇ w x)) (hΦ.nonneg (w x)))
      (sq_nonneg (η x))
  have hR_nn : ∀ x, 0 ≤ bilinHessian n F (∇ v x) (∇ η x) (∇ η x) * |w x| ^ 2 * Φ (w x) :=
    fun x ↦ mul_nonneg
      (mul_nonneg (bilinHessian_nonneg hF_conv hF_cd (∇ v x) (∇ η x)) (sq_nonneg (|w x|)))
      (hΦ.nonneg (w x))
  have hpt_cs : ∀ x, |T3 x| ≤ f₁ x * f₂ x := by
    intro x
    dsimp [T3, f₁, f₂]
    have hcs := abs_bilinHessian_le_sqrt_mul_sqrt hF_conv hF_cd (∇ v x) (∇ w x) (∇ η x)
    have hη_nn : 0 ≤ η x := (hη_rng x).1
    have hΦ_nn : 0 ≤ Φ (w x) := hΦ.nonneg (w x)
    have hH1 : 0 ≤ bilinHessian n F (∇ v x) (∇ w x) (∇ w x) :=
      bilinHessian_nonneg hF_conv hF_cd (∇ v x) (∇ w x)
    have hH2 : 0 ≤ bilinHessian n F (∇ v x) (∇ η x) (∇ η x) :=
      bilinHessian_nonneg hF_conv hF_cd (∇ v x) (∇ η x)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hη_nn, abs_of_nonneg hΦ_nn,
      Real.sqrt_mul (mul_nonneg hH1 hΦ_nn) (η x ^ 2), Real.sqrt_mul hH1 (Φ (w x)),
      Real.sqrt_sq hη_nn, Real.sqrt_mul (mul_nonneg hH2 (sq_nonneg _)) (Φ (w x)),
      Real.sqrt_mul hH2 (|w x| ^ 2), Real.sqrt_sq (abs_nonneg (w x))]
    have hΦ_sq : Real.sqrt (Φ (w x)) * Real.sqrt (Φ (w x)) = Φ (w x) := Real.mul_self_sqrt hΦ_nn
    calc |bilinHessian n F (∇ v x) (∇ w x) (∇ η x)| * η x * |w x| * Φ (w x)
        ≤ (Real.sqrt (bilinHessian n F (∇ v x) (∇ w x) (∇ w x)) *
            Real.sqrt (bilinHessian n F (∇ v x) (∇ η x) (∇ η x))) *
          η x * |w x| * (Real.sqrt (Φ (w x)) * Real.sqrt (Φ (w x))) := by
          rw [hΦ_sq]
          gcongr
      _ = (Real.sqrt (bilinHessian n F (∇ v x) (∇ w x) (∇ w x)) * Real.sqrt (Φ (w x)) * η x) *
          (Real.sqrt (bilinHessian n F (∇ v x) (∇ η x) (∇ η x)) * |w x| * Real.sqrt (Φ (w x))) := by
          ring
  have hf₂_sq_cont : Continuous (fun x ↦
      bilinHessian n F (∇ v x) (∇ η x) (∇ η x) * |w x| ^ 2 * Φ (w x)) :=
    ((((h2F_cont.comp hgv_cont).clm_apply hgη_cont).clm_apply hgη_cont).mul
      (hw_cd.continuous.abs.pow 2)).mul (hΦ_cd.continuous.comp hw_cd.continuous)
  have hf₂_sq_int : Integrable (fun x ↦
      bilinHessian n F (∇ v x) (∇ η x) (∇ η x) * |w x| ^ 2 * Φ (w x)) :=
    hf₂_sq_cont.integrable_of_hasCompactSupport
      (((hη_cpt.fderiv (𝕜 := ℝ)).mono (fun x hx ↦ by
        simp only [Function.mem_support, ne_eq] at hx ⊢
        intro hf0
        have hg0 : ∇ η x = 0 := TauCeti.gradient_eq_zero_iff.mpr hf0
        simp [hg0, bilinHessian_zero_left] at hx)).mul_right.mul_right)
  have hf₁_sq_eq : (fun x ↦ f₁ x ^ 2) = T1 := funext fun x ↦ Real.sq_sqrt (hT1_nn x)
  have hf₂_sq_eq : (fun x ↦ f₂ x ^ 2) = fun x ↦
      bilinHessian n F (∇ v x) (∇ η x) (∇ η x) * |w x| ^ 2 * Φ (w x) :=
    funext fun x ↦ Real.sq_sqrt (hR_nn x)
  have hcs_int := integral_mul_le_sqrt_mul_sqrt
    (μ := volume.restrict (tsupport (∇ η)))
    (hT1_cont.sqrt.aestronglyMeasurable)
    (hf₂_sq_cont.sqrt.aestronglyMeasurable)
    (fun x ↦ Real.sqrt_nonneg _)
    (fun x ↦ Real.sqrt_nonneg _)
    (by rw [hf₁_sq_eq]; exact hT1_int.integrableOn)
    (by rw [hf₂_sq_eq]; exact hf₂_sq_int.integrableOn)
  rw [hf₁_sq_eq, hf₂_sq_eq] at hcs_int
  have hT3_le_abs : -(∫ x in tsupport (∇ η), T3 x) ≤
      ∫ x in tsupport (∇ η), f₁ x * f₂ x := by
    calc -(∫ x in tsupport (∇ η), T3 x)
        ≤ |∫ x in tsupport (∇ η), T3 x| := neg_le_abs _
      _ = ‖∫ x in tsupport (∇ η), T3 x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in tsupport (∇ η), ‖T3 x‖ := norm_integral_le_integral_norm _
      _ = ∫ x in tsupport (∇ η), |T3 x| := by simp only [Real.norm_eq_abs]
      _ ≤ ∫ x in tsupport (∇ η), f₁ x * f₂ x := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ abs_nonneg _)
            (((hT1_cont.sqrt.mul hf₂_sq_cont.sqrt).integrable_of_hasCompactSupport
              (hη_cpt.mono fun x hx ↦ by
                simp only [Function.mem_support, ne_eq] at hx
                intro hnot
                have h0 : T1 x = 0 := by
                  dsimp [T1]; simp [hnot]
                simp [h0] at hx)).integrableOn)
            (Eventually.of_forall hpt_cs)
  rw [hT3_set] at hT3_le_abs
  rw [hT1_set]
  dsimp [T1, w] at hbound1 hT3_le_abs hcs_int ⊢
  linarith

/-- Caccioppoli-type inequality with constant `c = 4` for entire `C²` solutions of
`div(∇F(∇v)) = 0` with convex `C²` density `F`. -/
theorem caccioppoli_ineq {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : IsEntireConvexDivSolution n F v)
    {m : ℕ} {Φ : ℝ → ℝ} (hΦ : IsCutoffPowPhi m Φ) (i : Fin n)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    (hη_cpt : HasCompactSupport η) (hη_rng : ∀ x, η x ∈ Set.Icc 0 1) :
    ∫ x in tsupport η,
      bilinHessian n F (∇ v x) (∇ (partialDeriv n i v) x) (∇ (partialDeriv n i v) x) *
        Φ (partialDeriv n i v x) * η x ^ 2 ≤
      4 * ∫ x in tsupport (∇ η),
        bilinHessian n F (∇ v x) (∇ η x) (∇ η x) *
          |partialDeriv n i v x| ^ 2 * Φ (partialDeriv n i v x) := by
  obtain ⟨hF_conv, hF_cd, hv_cd, _⟩ := (isEntireConvexDivSolution_iff n F v).mp hv
  obtain ⟨hΦ_cd, _, _, _⟩ := (isCutoffPowPhi_iff m Φ).mp hΦ
  have hsqrt := caccioppoli_ineq_sqrt hv hΦ i hη_cd hη_cpt hη_rng
  set I_left := ∫ x in tsupport η,
    bilinHessian n F (∇ v x) (∇ (partialDeriv n i v) x) (∇ (partialDeriv n i v) x) *
      Φ (partialDeriv n i v x) * η x ^ 2
  set I_mid := ∫ x in tsupport (∇ η),
    bilinHessian n F (∇ v x) (∇ (partialDeriv n i v) x) (∇ (partialDeriv n i v) x) *
      Φ (partialDeriv n i v x) * η x ^ 2
  set I_right := ∫ x in tsupport (∇ η),
    bilinHessian n F (∇ v x) (∇ η x) (∇ η x) *
      |partialDeriv n i v x| ^ 2 * Φ (partialDeriv n i v x)
  have h2F_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF_cd.fderiv_right le_rfl).continuous_fderiv one_ne_zero
  have hgv_cont : Continuous (∇ v) :=
    (contDiff_gradient (hv_cd.of_le (by norm_num))).continuous
  have hgw_cont : Continuous (∇ (partialDeriv n i v)) :=
    (contDiff_gradient (contDiff_partialDeriv n i (m := 1) hv_cd)).continuous
  have hη2_cpt : HasCompactSupport (fun y ↦ η y ^ 2) := by
    convert hη_cpt.mul_left using 1
    · ext y; exact sq (η y)
  have hint_left : IntegrableOn (fun x ↦
      bilinHessian n F (∇ v x) (∇ (partialDeriv n i v) x) (∇ (partialDeriv n i v) x) *
        Φ (partialDeriv n i v x) * η x ^ 2) (tsupport η) :=
    (((((h2F_cont.comp hgv_cont).clm_apply hgw_cont).clm_apply hgw_cont).mul
      (hΦ_cd.continuous.comp (contDiff_partialDeriv n i (m := 1) hv_cd).continuous)).mul
      (hη_cd.continuous.pow 2)).integrable_of_hasCompactSupport hη2_cpt.mul_left |>.integrableOn
  have hmid_nn : 0 ≤ I_mid :=
    setIntegral_nonneg (isClosed_tsupport _).measurableSet fun x _ ↦
      mul_nonneg
        (mul_nonneg (bilinHessian_nonneg hF_conv hF_cd _ _)
          (hΦ.nonneg (partialDeriv n i v x)))
        (sq_nonneg (η x))
  have hright_nn : 0 ≤ I_right :=
    setIntegral_nonneg (isClosed_tsupport _).measurableSet fun x _ ↦
      mul_nonneg
        (mul_nonneg (bilinHessian_nonneg hF_conv hF_cd _ _)
          (sq_nonneg (|partialDeriv n i v x|)))
        (hΦ.nonneg (partialDeriv n i v x))
  have hmid_le_left : I_mid ≤ I_left :=
    setIntegral_mono_set hint_left
      (Eventually.of_forall fun x ↦
        mul_nonneg
          (mul_nonneg (bilinHessian_nonneg hF_conv hF_cd _ _)
            (hΦ.nonneg (partialDeriv n i v x)))
          (sq_nonneg (η x)))
      (Eventually.of_forall (tsupport_gradient_subset η))
  have hyoung : 2 * Real.sqrt I_mid * Real.sqrt I_right ≤ I_mid / 2 + 2 * I_right := by
    have hsq := sq_nonneg (Real.sqrt I_mid - 2 * Real.sqrt I_right)
    have h1 : Real.sqrt I_mid ^ 2 = I_mid := Real.sq_sqrt hmid_nn
    have h2 : Real.sqrt I_right ^ 2 = I_right := Real.sq_sqrt hright_nn
    nlinarith
  linarith

end Lemma21

end Papers.arxiv_2610_11369

end
