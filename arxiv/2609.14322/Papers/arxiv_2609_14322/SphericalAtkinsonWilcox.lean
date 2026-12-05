module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan K. Zhogolev, Mikhail Y. Petrov,
   Aleksandr O. Makarenko, Mikhail Lapine, Alexey A. Shcherbakov, "Efficient calculation of
   inductive coupling for arrays of wire ring resonators", arXiv:2609.14322 (v1),
   https://arxiv.org/abs/2609.14322. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2609_14322.Defs

import PaperLib.Analysis.RetardedLayerPotential.OutgoingWaves
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spherical Laplacian, Atkinson–Wilcox Recurrence, and Eq. (14) Monopole Counterexample

Spherical-coordinate representation of the Laplacian (`eq:Ln_recurrence`), finite-sum and
convergent-series Atkinson–Wilcox recurrence theorems (`eq:Ln_recurrence`), and refutations of the
claimed `|\mathcal{L}_n| \sim n` growth and universal `kR > 1` convergence range for the constant
mode and shifted monopole (`main.tex:181-189`; the constructive loop series and recurrence
instantiation are proved in `LoopAtkinsonWilcoxSeries`, and the parallel circular loop `k = 4`
refutation `no_atkinsonWilcox_series_parallel_k4_to_one` is proved in `LoopInductanceFormulas`).

## Main declarations

* `Papers.arxiv_2609_14322.laplacian_spherical`: spherical-coordinate decomposition of `Δ u`.
* `Papers.arxiv_2609_14322.helmholtz_atkinsonWilcox_finite_sum`,
  `Papers.arxiv_2609_14322.helmholtz_atkinsonWilcox_recurrence`: finite-sum Helmholtz identity
  and recurrence `L (n + 1) = atkinsonWilcoxRecurrenceStep (L n) n` (`eq:Ln_recurrence`).
* `Papers.arxiv_2609_14322.atkinsonWilcoxRecurrenceStep_const_one`,
  `Papers.arxiv_2609_14322.shifted_monopole_atkinsonWilcox_counterexample`: Eq. (14)
  counterexamples for constant modes and shifted Helmholtz monopoles.

## Source correspondence

* `main.tex` (`arXiv:2609.14322v1`):
  Sec. 3 (`main.tex:167-190`), `eq:L_ansatz`, `eq:Ln_recurrence`, and the convergence claim at
  `main.tex:181-189`.

## Formalization Notes

At `main.tex:181-189`, the paper claims `|\mathcal{L}_n| \sim n` and absolute convergence for all
`kR > 1`. Theorems `atkinsonWilcoxRecurrenceStep_const_one` and
`shifted_monopole_atkinsonWilcox_counterexample` (together with
`no_atkinsonWilcox_series_parallel_k4_to_one` in `LoopInductanceFormulas`) establish that
`|\mathcal{L}_n| \sim n` fails in general and the `kR > 1` convergence claim fails even for a
shifted monopole and for parallel circular loops (`k = 4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_14322

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Interval Real

/-! ### Spherical-coordinate Laplacian (`eq:Ln_recurrence`) -/

private def sphER (ϑ φ : ℝ) : Euclid3 := sphericalUnitVec ϑ φ

private def sphETheta (ϑ φ : ℝ) : Euclid3 :=
  euc3 (Real.cos ϑ * Real.cos φ) (Real.cos ϑ * Real.sin φ) (-Real.sin ϑ)

private def sphEPhi (φ : ℝ) : Euclid3 := euc3 (-Real.sin φ) (Real.cos φ) 0

private def sphFrame (ϑ φ : ℝ) : Fin 3 → Euclid3
  | 0 => sphER ϑ φ
  | 1 => sphETheta ϑ φ
  | 2 => sphEPhi φ

private lemma orthonormal_sphFrame (ϑ φ : ℝ) : Orthonormal ℝ (sphFrame ϑ φ) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [sphFrame, sphER, sphETheta, sphEPhi, sphericalUnitVec_def, inner_euc3] <;>
    simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte]
  · linear_combination Real.sin ϑ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq ϑ
  · linear_combination (Real.sin ϑ * Real.cos ϑ) * Real.cos_sq_add_sin_sq φ
  · ring
  · linear_combination (Real.sin ϑ * Real.cos ϑ) * Real.cos_sq_add_sin_sq φ
  · linear_combination Real.cos ϑ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.cos_sq_add_sin_sq ϑ
  · ring
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq φ

private def sphBasis (ϑ φ : ℝ) : OrthonormalBasis (Fin 3) ℝ Euclid3 :=
  OrthonormalBasis.mk (orthonormal_sphFrame ϑ φ) (by
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Euclid3 := by simp
    exact (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card (orthonormal_sphFrame ϑ φ).linearIndependent).trans hcard)).ge)

private lemma deriv_sphThetaCurve (R ϑ φ : ℝ) :
    ContDiff ℝ 2 (fun t ↦ sphericalVec R t φ) ∧
      deriv (fun t ↦ sphericalVec R t φ) ϑ = R • sphETheta ϑ φ ∧
      iteratedDeriv 2 (fun t ↦ sphericalVec R t φ) ϑ = (-R) • sphER ϑ φ := by
  have hfn : (fun t ↦ sphericalVec R t φ) = fun t ↦
      euc3 (R * Real.sin t * Real.cos φ) (R * Real.sin t * Real.sin φ) (R * Real.cos t) := by
    ext t; simp [sphericalVec_def, sphericalUnitVec_def, mul_assoc]
  have hd1 : ∀ t, HasDerivAt (fun s ↦ sphericalVec R s φ) (R • sphETheta t φ) t := fun t ↦ by
    rw [hfn, sphETheta, smul_euc3]
    exact (hasDerivAt_euc3
      (by simpa [mul_assoc] using ((Real.hasDerivAt_sin t).const_mul R).mul_const (Real.cos φ))
      (by simpa [mul_assoc] using ((Real.hasDerivAt_sin t).const_mul R).mul_const (Real.sin φ))
      (by simpa [mul_neg] using (Real.hasDerivAt_cos t).const_mul R)).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun t ↦ R • sphETheta t φ) ((-R) • sphER ϑ φ) ϑ := by
    rw [sphER, sphericalUnitVec_def, smul_euc3]
    have hfn2 : (fun t ↦ R • sphETheta t φ) = fun t ↦ euc3 (R * Real.cos t * Real.cos φ)
        (R * Real.cos t * Real.sin φ) (-R * Real.sin t) := by
      ext t; simp [sphETheta, mul_assoc]
    rw [hfn2]
    exact (hasDerivAt_euc3
      (by simpa [mul_neg, neg_mul] using ((Real.hasDerivAt_cos ϑ).const_mul R).mul_const _)
      (by simpa [mul_neg, neg_mul] using ((Real.hasDerivAt_cos ϑ).const_mul R).mul_const _)
      (by simpa [neg_mul] using (Real.hasDerivAt_sin ϑ).const_mul (-R))).congr_deriv (by
      simp [neg_mul, mul_assoc])
  refine ⟨?_, (hd1 ϑ).deriv, ?_⟩
  · rw [hfn]
    exact contDiff_euc3 ((contDiff_const.mul Real.contDiff_sin).mul contDiff_const)
      ((contDiff_const.mul Real.contDiff_sin).mul contDiff_const)
      (contDiff_const.mul Real.contDiff_cos)
  · rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (hd1 t).deriv, hd2.deriv]

private lemma deriv_sphPhiCurve (R ϑ φ : ℝ) :
    ContDiff ℝ 2 (fun p ↦ sphericalVec R ϑ p) ∧
      deriv (fun p ↦ sphericalVec R ϑ p) φ = (R * Real.sin ϑ) • sphEPhi φ ∧
      iteratedDeriv 2 (fun p ↦ sphericalVec R ϑ p) φ =
        (-R * Real.sin ϑ ^ 2) • sphER ϑ φ + (-R * Real.sin ϑ * Real.cos ϑ) • sphETheta ϑ φ := by
  have hfn : (fun q ↦ sphericalVec R ϑ q) = fun q ↦
      euc3 (R * Real.sin ϑ * Real.cos q) (R * Real.sin ϑ * Real.sin q) (R * Real.cos ϑ) := by
    ext q; simp [sphericalVec_def, sphericalUnitVec_def, mul_assoc]
  have hd1 : ∀ p, HasDerivAt (fun q ↦ sphericalVec R ϑ q) ((R * Real.sin ϑ) • sphEPhi p) p :=
      fun p ↦ by
    rw [hfn, sphEPhi, smul_euc3]
    exact (hasDerivAt_euc3
      (by simpa [mul_neg] using (Real.hasDerivAt_cos p).const_mul (R * Real.sin ϑ))
      (by simpa using (Real.hasDerivAt_sin p).const_mul (R * Real.sin ϑ))
      (hasDerivAt_const p _)).congr_deriv (by simp [mul_neg])
  have hd2 : HasDerivAt (fun p ↦ (R * Real.sin ϑ) • sphEPhi p)
      ((-R * Real.sin ϑ ^ 2) • sphER ϑ φ + (-R * Real.sin ϑ * Real.cos ϑ) • sphETheta ϑ φ) φ := by
    have hfn2 : (fun p ↦ (R * Real.sin ϑ) • sphEPhi p) = fun p ↦
        euc3 (-R * Real.sin ϑ * Real.sin p) (R * Real.sin ϑ * Real.cos p) 0 := by
      ext p; simp [sphEPhi]
    have hvec : (-R * Real.sin ϑ ^ 2) • sphER ϑ φ +
        (-R * Real.sin ϑ * Real.cos ϑ) • sphETheta ϑ φ =
        euc3 (-R * Real.sin ϑ * Real.cos φ) (-R * Real.sin ϑ * Real.sin φ) 0 := by
      rw [sphER, sphericalUnitVec_def, sphETheta, smul_euc3, smul_euc3, euc3_add]
      ext i; fin_cases i <;> simp
      · linear_combination -R * Real.sin ϑ * Real.cos φ * Real.sin_sq_add_cos_sq ϑ
      · linear_combination -R * Real.sin ϑ * Real.sin φ * Real.sin_sq_add_cos_sq ϑ
      · ring
    rw [hfn2, hvec]
    exact (hasDerivAt_euc3
      (by simpa [mul_neg, neg_mul] using (Real.hasDerivAt_sin φ).const_mul (-R * Real.sin ϑ))
      (by simpa [neg_mul] using (Real.hasDerivAt_cos φ).const_mul (R * Real.sin ϑ))
      (hasDerivAt_const φ 0)).congr_deriv (by simp [neg_mul])
  refine ⟨?_, (hd1 φ).deriv, ?_⟩
  · rw [hfn]
    exact contDiff_euc3 (contDiff_const.mul Real.contDiff_cos)
      (contDiff_const.mul Real.contDiff_sin) contDiff_const
  · rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun p ↦ (hd1 p).deriv, hd2.deriv]

/-- Spherical-coordinate decomposition of the 3D Laplacian `Δ u` at `sphericalVec R ϑ φ` for
`R ≠ 0` and `Real.sin ϑ ≠ 0` (`eq:Ln_recurrence`). -/
theorem laplacian_spherical {u : Euclid3 → ℂ} {R ϑ φ : ℝ}
    (hu : ContDiffAt ℝ 2 u (sphericalVec R ϑ φ)) (hR : R ≠ 0) (hsin : Real.sin ϑ ≠ 0) :
    Δ u (sphericalVec R ϑ φ) =
      iteratedDeriv 2 (fun r ↦ u (sphericalVec r ϑ φ)) R +
        ((2 / R : ℝ) : ℂ) * deriv (fun r ↦ u (sphericalVec r ϑ φ)) R +
        (((R ^ 2)⁻¹ : ℝ) : ℂ) * angularLaplacian (fun t p ↦ u (sphericalVec R t p)) ϑ φ := by
  let x := sphericalVec R ϑ φ
  let D := fderiv ℝ u x
  let H := fderiv ℝ (fderiv ℝ u) x
  have hDiff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hR_cd : ContDiff ℝ 2 (fun r ↦ sphericalVec r ϑ φ) := by
    rw [show (fun r ↦ sphericalVec r ϑ φ) = fun r ↦ r • sphER ϑ φ from
      funext fun r ↦ sphericalVec_def r ϑ φ]
    exact contDiff_id.smul contDiff_const
  have hR_d1 : ∀ r, HasDerivAt (fun s ↦ sphericalVec s ϑ φ) (sphER ϑ φ) r := fun r ↦ by
    rw [show (fun s ↦ sphericalVec s ϑ φ) = fun s ↦ s • sphER ϑ φ from
      funext fun s ↦ sphericalVec_def s ϑ φ]
    simpa using (hasDerivAt_id r).smul_const (sphER ϑ φ)
  have hR_d2 : iteratedDeriv 2 (fun r ↦ sphericalVec r ϑ φ) R = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun r ↦ (hR_d1 r).deriv]
    exact deriv_const R _
  have hr2 : iteratedDeriv 2 (fun r ↦ u (sphericalVec r ϑ φ)) R = H (sphER ϑ φ) (sphER ϑ φ) := by
    change iteratedDeriv 2 (u ∘ fun r ↦ sphericalVec r ϑ φ) R = _
    rw [TauCeti.iteratedDeriv_two_comp (γ := fun r ↦ sphericalVec r ϑ φ) hu
      (hR_cd.contDiffAt (x := R)), (hR_d1 R).deriv, hR_d2, map_zero, add_zero]
  have hr1 : deriv (fun r ↦ u (sphericalVec r ϑ φ)) R = D (sphER ϑ φ) :=
    (hDiff.hasFDerivAt.comp_hasDerivAt R (hR_d1 R)).deriv
  obtain ⟨ht_cd, ht_d1, ht_d2⟩ := deriv_sphThetaCurve R ϑ φ
  have ht1 : deriv (fun t ↦ u (sphericalVec R t φ)) ϑ = R • D (sphETheta ϑ φ) := by
    have hc :=
      hDiff.hasFDerivAt.comp_hasDerivAt ϑ ((ht_cd.differentiable (by norm_num) ϑ).hasDerivAt)
    change deriv (u ∘ fun t ↦ sphericalVec R t φ) ϑ = _
    rw [hc.deriv, ht_d1, ContinuousLinearMap.map_smul]
  have ht2 : iteratedDeriv 2 (fun t ↦ u (sphericalVec R t φ)) ϑ =
      (R ^ 2) • H (sphETheta ϑ φ) (sphETheta ϑ φ) + (-R) • D (sphER ϑ φ) := by
    change iteratedDeriv 2 (u ∘ fun t ↦ sphericalVec R t φ) ϑ = _
    rw [TauCeti.iteratedDeriv_two_comp (γ := fun t ↦ sphericalVec R t φ) hu
      (ht_cd.contDiffAt (x := ϑ)), ht_d1, ht_d2]
    dsimp only [x, D, H]
    rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_apply,
      ContinuousLinearMap.map_smul, smul_smul, ← sq]
  obtain ⟨hp_cd, hp_d1, hp_d2⟩ := deriv_sphPhiCurve R ϑ φ
  have hp2 : iteratedDeriv 2 (fun p ↦ u (sphericalVec R ϑ p)) φ =
      ((R * Real.sin ϑ) ^ 2) • H (sphEPhi φ) (sphEPhi φ) +
        ((-R * Real.sin ϑ ^ 2) • D (sphER ϑ φ) +
          (-R * Real.sin ϑ * Real.cos ϑ) • D (sphETheta ϑ φ)) := by
    change iteratedDeriv 2 (u ∘ fun p ↦ sphericalVec R ϑ p) φ = _
    rw [TauCeti.iteratedDeriv_two_comp (γ := fun p ↦ sphericalVec R ϑ p) hu
      (hp_cd.contDiffAt (x := φ)), hp_d1, hp_d2]
    dsimp only [x, D, H]
    rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_apply,
      ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
      smul_smul, ← sq]
  have hlap : Δ u (sphericalVec R ϑ φ) = H (sphER ϑ φ) (sphER ϑ φ) +
      H (sphETheta ϑ φ) (sphETheta ϑ φ) + H (sphEPhi φ) (sphEPhi φ) := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u (sphBasis ϑ φ)) x,
      Fin.sum_univ_three]
    simp only [iteratedFDeriv_two_apply, sphBasis, OrthonormalBasis.coe_mk, sphFrame,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [x, H]
  rw [hlap, angularLaplacian_def, hr2, hr1, ht2, ht1, hp2]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hsinC : (Real.sin ϑ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  field_simp [hRC, hsinC]
  ring

/-! ### Finite-sum Helmholtz identity and Atkinson–Wilcox recurrence (`eq:Ln_recurrence`) -/

private lemma contDiffWithinAt_cdiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℂ} {s : Set E} {x : E}
    (hf : ContDiffWithinAt ℝ n f s x) (hg : ContDiffWithinAt ℝ n g s x) (hgx : g x ≠ 0) :
    ContDiffWithinAt ℝ n (fun y ↦ f y / g y) s x := by
  have hd : ContDiffAt ℝ ⊤ (fun p : ℂ × ℂ ↦ p.1 / p.2) (f x, g x) :=
    (((analyticAt_fst (𝕜 := ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.1) (f x, g x)).div
      (analyticAt_snd (𝕜 := ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.2) (f x, g x))
      hgx).contDiffAt.restrict_scalars ℝ)
  exact (hd.of_le le_top).comp_contDiffWithinAt x (hf.prodMk hg)

private lemma contDiffAt_cdiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hgx : g x ≠ 0) :
    ContDiffAt ℝ n (fun y ↦ f y / g y) x :=
  (contDiffWithinAt_cdiv hf.contDiffWithinAt hg.contDiffWithinAt hgx).contDiffAt
    Filter.univ_mem

private lemma contDiffOn_cdiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℂ} {s : Set E}
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) (hgs : ∀ x ∈ s, g x ≠ 0) :
    ContDiffOn ℝ n (fun y ↦ f y / g y) s :=
  fun x hx ↦ contDiffWithinAt_cdiv (hf x hx) (hg x hx) (hgs x hx)

private lemma deriv_exp_div_pow {k : ℝ} (hk : k ≠ 0) (m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) /
        ((k : ℂ) * (s : ℂ)) ^ m) r =
      (Complex.I * (k : ℂ) - (m : ℂ) / (r : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ)) ^ m) ∧
    iteratedDeriv 2 (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) /
        ((k : ℂ) * (s : ℂ)) ^ m) r =
      ((Complex.I * (k : ℂ) - (m : ℂ) / (r : ℂ)) ^ 2 + (m : ℂ) / (r : ℂ) ^ 2) *
        (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ)) ^ m) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hd1 : ∀ s : ℝ, s ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) /
          ((k : ℂ) * (t : ℂ)) ^ m)
        ((Complex.I * (k : ℂ) - (m : ℂ) / (s : ℂ)) *
          (Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) / ((k : ℂ) * (s : ℂ)) ^ m)) s := by
    intro s hs
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have h1 := ((hasDerivAt_id' s).ofReal_comp.const_mul (Complex.I * (k : ℂ))).cexp
    have h2 := ((hasDerivAt_id' s).ofReal_comp.const_mul (k : ℂ)).pow m
    refine (h1.div h2 (pow_ne_zero m (mul_ne_zero hkC hsC))).congr_deriv ?_
    dsimp only [Pi.pow_apply]
    rcases m with _ | m
    · simp [mul_comm]
    · simp only [Nat.add_sub_cancel, Complex.ofReal_one, mul_one, pow_succ']
      field_simp [hsC, hkC]
  have hfac : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) - (m : ℂ) / (t : ℂ))
      ((m : ℂ) / (r : ℂ) ^ 2) r := by
    have hinv := (hasDerivAt_const r (m : ℂ)).div (hasDerivAt_id' r).ofReal_comp hrC
    refine ((hasDerivAt_const r _).sub hinv).congr_deriv ?_
    simp; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ (Complex.I * (k : ℂ) - (m : ℂ) / (t : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / ((k : ℂ) * (t : ℂ)) ^ m))
      (((Complex.I * (k : ℂ) - (m : ℂ) / (r : ℂ)) ^ 2 + (m : ℂ) / (r : ℂ) ^ 2) *
        (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ)) ^ m)) r := by
    refine (hfac.mul (hd1 r hr)).congr_deriv ?_
    field_simp [hrC, hkC]; ring
  have hev : deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) /
      ((k : ℂ) * (t : ℂ)) ^ m) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (Complex.I * (k : ℂ) - (m : ℂ) / (t : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / ((k : ℂ) * (t : ℂ)) ^ m) :=
    (eventually_ne_nhds hr).mono fun t ht ↦ (hd1 t ht).deriv
  exact ⟨(hd1 r hr).deriv, by rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd2.deriv]⟩

private lemma mode_helmholtz_identity {k : ℝ} (hk : k ≠ 0) (m : ℕ) (L : ℝ → ℝ → ℂ)
    {R ϑ φ : ℝ} (hR : R ≠ 0) :
    iteratedDeriv 2 (fun r : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        L ϑ φ / ((k : ℂ) * (r : ℂ)) ^ m) R +
      ((2 / R : ℝ) : ℂ) * deriv (fun r : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        L ϑ φ / ((k : ℂ) * (r : ℂ)) ^ m) R +
      (((R ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        angularLaplacian L ϑ φ / ((k : ℂ) * (R : ℂ)) ^ m) +
      ((k : ℂ) ^ 2) * (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        L ϑ φ / ((k : ℂ) * (R : ℂ)) ^ m) =
      (((R ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        ((-2 * Complex.I * (k : ℂ) * (R : ℂ) * ((m : ℂ) - 1) * L ϑ φ +
          (((m : ℂ) * ((m : ℂ) - 1)) * L ϑ φ + angularLaplacian L ϑ φ)) /
          ((k : ℂ) * (R : ℂ)) ^ m) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  obtain ⟨hd1, hd2⟩ := deriv_exp_div_pow hk m hR
  have hmul : (fun r : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
      L ϑ φ / ((k : ℂ) * (r : ℂ)) ^ m) =
      fun r : ℝ ↦ (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((k : ℂ) * (r : ℂ)) ^ m) *
        L ϑ φ := by ext r; ring
  rw [hmul, deriv_mul_const_field, iteratedDeriv_mul_const_field, hd1, hd2]
  simp only [Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp [hRC, hkC]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma finset_Icc_sum_shift (N : ℕ) (a b : ℕ → ℂ) (ha1 : a 1 = 0) :
    (∑ n ∈ Finset.Icc 1 N, (a n + b n)) =
      (∑ n ∈ Finset.Icc 1 (N - 1), (a (n + 1) + b n)) +
        (if 1 ≤ N then b N else 0) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsub1 : (∑ n ∈ Finset.Icc 1 N, a n) = ∑ n ∈ Finset.Icc 1 (N - 1), a (n + 1) := by
      rw [show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) from by ext n; simp; omega,
        Finset.sum_insert (by simp), ha1, zero_add]
      exact Finset.sum_bij (fun n _ ↦ n - 1) (fun n hn ↦ by simp at hn ⊢; omega)
        (fun n₁ hn₁ n₂ hn₂ h ↦ by simp at hn₁ hn₂; omega)
        (fun m hm ↦ ⟨m + 1, by simp at hm ⊢; omega, by omega⟩)
        (fun n hn ↦ by simp at hn; rw [Nat.sub_add_cancel (by omega)])
    have hsub2 : (∑ n ∈ Finset.Icc 1 N, b n) = (∑ n ∈ Finset.Icc 1 (N - 1), b n) + b N := by
      rw [show Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) from by ext n; simp; omega,
        Finset.sum_insert (by simp; omega), add_comm]
    have h1N : 1 ≤ N := hN
    rw [Finset.sum_add_distrib, hsub1, hsub2]
    simp only [h1N, ↓reduceIte, Finset.sum_add_distrib]
    ring

/-- Finite-sum Helmholtz operator identity `(Δ + k²) u_N` isolating the Atkinson–Wilcox
recurrence coefficients for `1 ≤ n ≤ N - 1` and the `N`-th remainder term (`eq:Ln_recurrence`). -/
theorem helmholtz_atkinsonWilcox_finite_sum {k : ℝ} (hk : k ≠ 0) (N : ℕ)
    (L : ℕ → ℝ → ℝ → ℂ) {u : Euclid3 → ℂ} {R ϑ φ : ℝ} (hR : R ≠ 0)
    (hsin : Real.sin ϑ ≠ 0) (hu_cd : ContDiffAt ℝ 2 u (sphericalVec R ϑ φ))
    (hL : ∀ n ∈ Finset.Icc 1 N,
      ContDiffAt ℝ 2 (fun t ↦ L n t φ) ϑ ∧ ContDiffAt ℝ 2 (fun p ↦ L n ϑ p) φ)
    (hu_eq : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (R, ϑ, φ),
      u (sphericalVec q.1 q.2.1 q.2.2) =
        Complex.exp (Complex.I * (k : ℂ) * (q.1 : ℂ)) *
          ∑ n ∈ Finset.Icc 1 N, L n q.2.1 q.2.2 / ((k : ℂ) * (q.1 : ℂ)) ^ n) :
    Δ u (sphericalVec R ϑ φ) + ((k : ℂ) ^ 2) * u (sphericalVec R ϑ φ) =
      (((R ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        ((∑ n ∈ Finset.Icc 1 (N - 1),
            (-2 * Complex.I * (n : ℂ) * L (n + 1) ϑ φ +
              ((n * (n - 1) : ℕ) : ℂ) * L n ϑ φ + angularLaplacian (L n) ϑ φ) /
              ((k : ℂ) * (R : ℂ)) ^ n) +
          (if 1 ≤ N then (((N * (N - 1) : ℕ) : ℂ) * L N ϑ φ + angularLaplacian (L N) ϑ φ) /
            ((k : ℂ) * (R : ℂ)) ^ N else 0)) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hu_r : (fun r ↦ u (sphericalVec r ϑ φ)) =ᶠ[𝓝 R] fun r ↦
      ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        L n ϑ φ / ((k : ℂ) * (r : ℂ)) ^ n := by
    filter_upwards [(continuous_id'.prodMk
      (continuous_const.prodMk continuous_const)).continuousAt.eventually hu_eq] with r hr
    simpa [Finset.mul_sum, mul_div_assoc'] using hr
  have hu_t : (fun t ↦ u (sphericalVec R t φ)) =ᶠ[𝓝 ϑ] fun t ↦
      ∑ n ∈ Finset.Icc 1 N, (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
        ((k : ℂ) * (R : ℂ)) ^ n) * L n t φ := by
    filter_upwards [(continuous_const.prodMk
      (continuous_id'.prodMk continuous_const)).continuousAt.eventually hu_eq] with t ht
    rw [ht, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hu_p : (fun p ↦ u (sphericalVec R ϑ p)) =ᶠ[𝓝 φ] fun p ↦
      ∑ n ∈ Finset.Icc 1 N, (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
        ((k : ℂ) * (R : ℂ)) ^ n) * L n ϑ p := by
    filter_upwards [(continuous_const.prodMk
      (continuous_const.prodMk continuous_id')).continuousAt.eventually hu_eq] with p hp
    rw [hp, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hterm_cd : ∀ n ∈ Finset.Icc 1 N, ContDiffAt ℝ 2 (fun r : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * L n ϑ φ / ((k : ℂ) * (r : ℂ)) ^ n) R := by
    intro n _
    have hkr : ContDiffAt ℝ 2 (fun r : ℝ ↦ (k : ℂ) * (r : ℂ)) R :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt (x := R))
    have harg : ContDiffAt ℝ 2 (fun r : ℝ ↦ Complex.I * (k : ℂ) * (r : ℂ)) R :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt (x := R))
    exact contDiffAt_cdiv (harg.cexp.mul contDiffAt_const)
      (hkr.pow n) (pow_ne_zero n (mul_ne_zero hkC hRC))
  have hr_d1 : deriv (fun r ↦ u (sphericalVec r ϑ φ)) R =
      ∑ n ∈ Finset.Icc 1 N, deriv (fun r : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        L n ϑ φ / ((k : ℂ) * (r : ℂ)) ^ n) R := by
    rw [hu_r.deriv_eq, show (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * L n ϑ φ / ((k : ℂ) * (r : ℂ)) ^ n) =
      ∑ n ∈ Finset.Icc 1 N, fun r : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * L n ϑ φ / ((k : ℂ) * (r : ℂ)) ^ n from
      by ext r; simp]
    exact deriv_sum fun n hn ↦
      (hterm_cd n hn).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hr_d2 : iteratedDeriv 2 (fun r ↦ u (sphericalVec r ϑ φ)) R =
      ∑ n ∈ Finset.Icc 1 N,
        iteratedDeriv 2 (fun r : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
          L n ϑ φ / ((k : ℂ) * (r : ℂ)) ^ n) R := by
    rw [hu_r.iteratedDeriv_eq, show (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * L n ϑ φ / ((k : ℂ) * (r : ℂ)) ^ n) =
      ∑ n ∈ Finset.Icc 1 N, fun r : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * L n ϑ φ / ((k : ℂ) * (r : ℂ)) ^ n from
      by ext r; simp]
    exact iteratedDeriv_sum fun n hn ↦ hterm_cd n hn
  have hang : angularLaplacian (fun t p ↦ u (sphericalVec R t p)) ϑ φ =
      ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        angularLaplacian (L n) ϑ φ / ((k : ℂ) * (R : ℂ)) ^ n := by
    rw [angularLaplacian_def, hu_t.deriv_eq, hu_t.iteratedDeriv_eq, hu_p.iteratedDeriv_eq,
      show (fun t ↦ ∑ n ∈ Finset.Icc 1 N, (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
          ((k : ℂ) * (R : ℂ)) ^ n) * L n t φ) =
        ∑ n ∈ Finset.Icc 1 N, fun t ↦ (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
          ((k : ℂ) * (R : ℂ)) ^ n) * L n t φ from by ext t; simp,
      show (fun p ↦ ∑ n ∈ Finset.Icc 1 N, (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
          ((k : ℂ) * (R : ℂ)) ^ n) * L n ϑ p) =
        ∑ n ∈ Finset.Icc 1 N, fun p ↦ (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) /
          ((k : ℂ) * (R : ℂ)) ^ n) * L n ϑ p from by ext p; simp,
      deriv_sum fun n hn ↦ ((hL n hn).1.differentiableAt
        (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).const_mul _,
      iteratedDeriv_sum fun n hn ↦ contDiffAt_const.mul (hL n hn).1,
      iteratedDeriv_sum fun n hn ↦ contDiffAt_const.mul (hL n hn).2]
    simp_rw [deriv_const_mul_field, iteratedDeriv_const_mul_field, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [angularLaplacian_def]; ring
  have hu0 : u (sphericalVec R ϑ φ) =
      ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        L n ϑ φ / ((k : ℂ) * (R : ℂ)) ^ n := hu_r.self_of_nhds
  rw [laplacian_spherical hu_cd hR hsin, hr_d2, hr_d1, hang, hu0,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [mode_helmholtz_identity hk _ _ hR, ← Finset.mul_sum]
  congr 1
  let a : ℕ → ℂ := fun n ↦
    (-2 * Complex.I * (k : ℂ) * (R : ℂ) * ((n : ℂ) - 1) * L n ϑ φ) / ((k : ℂ) * (R : ℂ)) ^ n
  let b : ℕ → ℂ := fun n ↦
    ((((n : ℂ) * ((n : ℂ) - 1)) * L n ϑ φ + angularLaplacian (L n) ϑ φ)) /
      ((k : ℂ) * (R : ℂ)) ^ n
  have hsum : (∑ n ∈ Finset.Icc 1 N,
      (-2 * Complex.I * (k : ℂ) * (R : ℂ) * ((n : ℂ) - 1) * L n ϑ φ +
        (((n : ℂ) * ((n : ℂ) - 1)) * L n ϑ φ + angularLaplacian (L n) ϑ φ)) /
        ((k : ℂ) * (R : ℂ)) ^ n) = ∑ n ∈ Finset.Icc 1 N, (a n + b n) :=
    Finset.sum_congr rfl fun n _ ↦ by dsimp [a, b]; ring
  rw [hsum, finset_Icc_sum_shift N a b (by simp [a])]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [Finset.mem_Icc] at hn
    dsimp [a, b]
    rw [Nat.cast_mul, Nat.cast_sub hn.1, pow_succ]
    push_cast; field_simp [hkC, hRC]; ring
  · split_ifs with hN
    · dsimp [b]; rw [Nat.cast_mul, Nat.cast_sub hN]; push_cast; ring
    · rfl

private lemma coeff_bound_of_hasSum {k R₀ : ℝ} (hk : k ≠ 0) (hR₀ : 0 < R₀) {f : ℕ → ℂ}
    (hf : Summable fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R₀ : ℂ)) *
      f n / ((k : ℂ) * (R₀ : ℂ)) ^ (n + 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖f n‖ ≤ M * (|k| * R₀) ^ (n + 1) := by
  obtain ⟨M, hM⟩ := (hf.tendsto_atTop_zero.norm).bddAbove_range
  refine ⟨max 0 M, le_max_left 0 M, fun n ↦ ?_⟩
  have hn := (hM ⟨n, rfl⟩).trans (le_max_right 0 M)
  have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (R₀ : ℂ))‖ = 1 := by
    rw [show Complex.I * (k : ℂ) * (R₀ : ℂ) = ((k * R₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  dsimp only at hn
  rw [norm_div, norm_mul, hexp, one_mul, norm_pow, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hR₀.le] at hn
  exact (div_le_iff₀ (pow_pos (mul_pos (abs_pos.mpr hk) hR₀) _)).mp hn

private lemma deriv_cexp_mul_comp_inv {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0)
    {h : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hh : DifferentiableOn ℂ h s)
    (hmem : ((k : ℂ) * (r : ℂ))⁻¹ ∈ s) :
    deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        h (((k : ℂ) * (t : ℂ))⁻¹)) r =
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        (Complex.I * (k : ℂ) * h (((k : ℂ) * (r : ℂ))⁻¹) -
          ((k : ℂ) * (r : ℂ) ^ 2)⁻¹ * deriv h (((k : ℂ) * (r : ℂ))⁻¹)) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have he : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * z))
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))) (r : ℂ) := by
    have h1 := ((hasDerivAt_id (r : ℂ)).const_mul (Complex.I * (k : ℂ))).cexp
    refine h1.congr_deriv ?_
    simp only [id_eq, mul_one]; ring
  have hφ : HasDerivAt (fun z : ℂ ↦ ((k : ℂ) * z)⁻¹) (-((k : ℂ) * (r : ℂ) ^ 2)⁻¹) (r : ℂ) := by
    have h1 : (fun z : ℂ ↦ ((k : ℂ) * z)⁻¹) = fun z ↦ (k : ℂ)⁻¹ * z⁻¹ := by
      ext z; rw [mul_inv, mul_comm]
    rw [h1]
    refine ((hasDerivAt_inv hrC).const_mul (k : ℂ)⁻¹).congr_deriv ?_
    field_simp [hkC, hrC]
  have hh_at : DifferentiableAt ℂ h (((k : ℂ) * (r : ℂ))⁻¹) :=
    hh.differentiableAt (hs.mem_nhds hmem)
  have hg := he.mul (hh_at.hasDerivAt.comp (r : ℂ) hφ)
  refine (hg.comp_ofReal.deriv).trans ?_
  simp only [Function.comp_apply]
  field_simp [hkC, hrC]
  ring

private lemma iteratedDeriv_two_cexp_mul_comp_inv {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0)
    {h : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hh : DifferentiableOn ℂ h s)
    (hmem : ((k : ℂ) * (r : ℂ))⁻¹ ∈ s) :
    iteratedDeriv 2 (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        h (((k : ℂ) * (t : ℂ))⁻¹)) r =
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        (-((k : ℂ) ^ 2) * h (((k : ℂ) * (r : ℂ))⁻¹) +
          (2 * ((k : ℂ) * (r : ℂ) ^ 3)⁻¹ - 2 * Complex.I / (r : ℂ) ^ 2) *
            deriv h (((k : ℂ) * (r : ℂ))⁻¹) +
          ((k : ℂ) ^ 2 * (r : ℂ) ^ 4)⁻¹ * iteratedDeriv 2 h (((k : ℂ) * (r : ℂ))⁻¹)) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hana : AnalyticOnNhd ℂ h s := hh.analyticOnNhd hs
  have hh1 : DifferentiableOn ℂ (deriv h) s := (hana.deriv).differentiableOn
  have hh_at : DifferentiableAt ℂ h (((k : ℂ) * (r : ℂ))⁻¹) :=
    hh.differentiableAt (hs.mem_nhds hmem)
  have hh1_at : DifferentiableAt ℂ (deriv h) (((k : ℂ) * (r : ℂ))⁻¹) :=
    hh1.differentiableAt (hs.mem_nhds hmem)
  have hφ_cont : ContinuousAt (fun t : ℝ ↦ ((k : ℂ) * (t : ℂ))⁻¹) r :=
    (continuousAt_const.mul Complex.continuous_ofReal.continuousAt).inv₀ (mul_ne_zero hkC hrC)
  have hev : deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        h (((k : ℂ) * (t : ℂ))⁻¹)) =ᶠ[𝓝 r] fun t : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        (Complex.I * (k : ℂ) * h (((k : ℂ) * (t : ℂ))⁻¹) -
          ((k : ℂ) * (t : ℂ) ^ 2)⁻¹ * deriv h (((k : ℂ) * (t : ℂ))⁻¹)) := by
    filter_upwards [eventually_ne_nhds hr, hφ_cont.eventually (hs.mem_nhds hmem)] with t ht htm
    exact deriv_cexp_mul_comp_inv hk ht hs hh htm
  have he : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * z))
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))) (r : ℂ) := by
    have h1 := ((hasDerivAt_id (r : ℂ)).const_mul (Complex.I * (k : ℂ))).cexp
    refine h1.congr_deriv ?_
    simp only [id_eq, mul_one]; ring
  have hφ : HasDerivAt (fun z : ℂ ↦ ((k : ℂ) * z)⁻¹) (-((k : ℂ) * (r : ℂ) ^ 2)⁻¹) (r : ℂ) := by
    have h1 : (fun z : ℂ ↦ ((k : ℂ) * z)⁻¹) = fun z ↦ (k : ℂ)⁻¹ * z⁻¹ := by
      ext z; rw [mul_inv, mul_comm]
    rw [h1]
    refine ((hasDerivAt_inv hrC).const_mul (k : ℂ)⁻¹).congr_deriv ?_
    field_simp [hkC, hrC]
  have hψ : HasDerivAt (fun z : ℂ ↦ ((k : ℂ) * z ^ 2)⁻¹)
      (-2 * ((k : ℂ) * (r : ℂ) ^ 3)⁻¹) (r : ℂ) := by
    have hpow2 : HasDerivAt (fun z : ℂ ↦ (k : ℂ) * z ^ 2) ((k : ℂ) * (2 * (r : ℂ))) (r : ℂ) := by
      simpa using (hasDerivAt_pow 2 (r : ℂ)).const_mul (k : ℂ)
    refine (hpow2.inv (mul_ne_zero hkC (pow_ne_zero 2 hrC))).congr_deriv ?_
    field_simp [hkC, hrC]
  have hbr := ((hh_at.hasDerivAt.comp (r : ℂ) hφ).const_mul (Complex.I * (k : ℂ))).sub
    (hψ.mul (hh1_at.hasDerivAt.comp (r : ℂ) hφ))
  have hprod := he.mul hbr
  rw [iteratedDeriv_succ', iteratedDeriv_one, hev.deriv_eq]
  refine (hprod.comp_ofReal.deriv).trans ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, iteratedDeriv_succ,
    iteratedDeriv_zero]
  field_simp [hkC, hrC]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- From a convergent Atkinson–Wilcox expansion solving `(Δ + k²) u = 0` on `R > R_b` (`k ≠ 0`,
`sin ϑ ≠ 0`), every coefficient satisfies the forward recurrence `eq:Ln_recurrence`. -/
theorem helmholtz_atkinsonWilcox_recurrence {k : ℝ} (hk : k ≠ 0) (R_b : ℝ)
    (L : ℕ → ℝ → ℝ → ℂ) {u : Euclid3 → ℂ} {ϑ φ : ℝ} (hsin : Real.sin ϑ ≠ 0)
    (hu_cd : ∀ R > R_b, ContDiffAt ℝ 2 u (sphericalVec R ϑ φ))
    (hu_helm : ∀ R > R_b, Δ u (sphericalVec R ϑ φ) + ((k : ℂ) ^ 2) * u (sphericalVec R ϑ φ) = 0)
    (hu_sum : ∀ R > R_b,
      HasSum (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        L (n + 1) ϑ φ / ((k : ℂ) * (R : ℂ)) ^ (n + 1)) (u (sphericalVec R ϑ φ)))
    (hu_ang : ∀ R > R_b,
      HasSum (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        angularLaplacian (L (n + 1)) ϑ φ / ((k : ℂ) * (R : ℂ)) ^ (n + 1))
        (angularLaplacian (fun t p ↦ u (sphericalVec R t p)) ϑ φ)) :
    ∀ n : ℕ, 1 ≤ n →
      -2 * Complex.I * (n : ℂ) * L (n + 1) ϑ φ + ((n * (n - 1) : ℕ) : ℂ) * L n ϑ φ +
          angularLaplacian (L n) ϑ φ = 0 ∧
        L (n + 1) ϑ φ = atkinsonWilcoxRecurrenceStep (L n) n ϑ φ := by
  let R₁ : ℝ := max R_b 0 + 1 / 2
  let R₀ : ℝ := max R_b 0 + 1
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith [le_max_right R_b 0]
  have hR₁_gt : R_b < R₁ := by dsimp [R₁]; linarith [le_max_left R_b 0]
  have hR₁₀ : R₁ < R₀ := by dsimp [R₁, R₀]; linarith
  have hR₀_pos : 0 < R₀ := hR₁_pos.trans hR₁₀
  have hR₀_gt : R_b < R₀ := hR₁_gt.trans hR₁₀
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  obtain ⟨M₁, hM₁, hL_bd1⟩ := coeff_bound_of_hasSum hk hR₁_pos (hu_sum R₁ hR₁_gt).summable
  obtain ⟨M₀, hM₀, hL_bd⟩ := coeff_bound_of_hasSum hk hR₀_pos (hu_sum R₀ hR₀_gt).summable
  obtain ⟨M₂, hM₂, hA_bd⟩ := coeff_bound_of_hasSum hk hR₀_pos (hu_ang R₀ hR₀_gt).summable
  let a : ℕ → ℂ
    | 0 => 0
    | m + 1 => L (m + 1) ϑ φ
  let r₁ : ℝ := (|k| * R₁)⁻¹
  have hr₁_pos : 0 < r₁ := inv_pos.mpr (mul_pos (abs_pos.mpr hk) hR₁_pos)
  have hradS : ENNReal.ofReal r₁ ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_bound M₁ fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal r₁ hr₁_pos.le]
    rcases n with _ | m
    · simp only [a, norm_zero, pow_zero, mul_one]; exact hM₁
    · calc ‖a (m + 1)‖ * r₁ ^ (m + 1)
          ≤ (M₁ * (|k| * R₁) ^ (m + 1)) * ((|k| * R₁)⁻¹) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (hL_bd1 m) (by positivity)
        _ = M₁ := by
            rw [mul_assoc M₁, ← mul_pow,
              mul_inv_cancel₀ (mul_ne_zero (abs_ne_zero.mpr hk) hR₁_pos.ne'), one_pow, mul_one]
  have hradS_pos : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius :=
    (ENNReal.ofReal_pos.mpr hr₁_pos).trans_le hradS
  have hpwsS := (FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall hradS_pos
  let S : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (E := ℂ) a
  have hS_ana : AnalyticOnNhd ℂ S (Metric.ball 0 r₁) :=
    hpwsS.analyticOnNhd.mono fun z hz ↦ by
      rw [Metric.mem_eball, edist_dist]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr (Metric.mem_ball.mp hz)).trans_le hradS
  have hS_diff : DifferentiableOn ℂ S (Metric.ball 0 r₁) := hS_ana.differentiableOn
  have hu_eq_S : ∀ r : ℝ, R₁ < r →
      u (sphericalVec r ϑ φ) =
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * S (((k : ℂ) * (r : ℂ))⁻¹) := by
    intro r hr
    have hr_pos : 0 < r := hR₁_pos.trans hr
    have hw_ball : ((k : ℂ) * (r : ℂ))⁻¹ ∈ Metric.ball (0 : ℂ) r₁ := by
      rw [mem_ball_zero_iff, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hr_pos.le]
      exact inv_strictAnti₀ (mul_pos (abs_pos.mpr hk) hR₁_pos)
        (mul_lt_mul_of_pos_left hr (abs_pos.mpr hk))
    have hw_eb : ((k : ℂ) * (r : ℂ))⁻¹ ∈ Metric.eball (0 : ℂ)
        (FormalMultilinearSeries.ofScalars ℂ a).radius := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr (mem_ball_zero_iff.mp hw_ball)).trans_le
        hradS
    have hS_sum : HasSum (fun n : ℕ ↦ L (n + 1) ϑ φ / ((k : ℂ) * (r : ℂ)) ^ (n + 1))
        (S (((k : ℂ) * (r : ℂ))⁻¹)) := by
      have hs0 : HasSum (fun n : ℕ ↦ a n • (((k : ℂ) * (r : ℂ))⁻¹) ^ n)
          (S (((k : ℂ) * (r : ℂ))⁻¹)) := by
        have hs0' := hpwsS.hasSum hw_eb
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add] at hs0'
        exact hs0'
      have hs1 := (hasSum_nat_add_iff' 1).mpr hs0
      rw [Finset.sum_range_one, show a 0 = 0 from rfl, zero_smul, sub_zero] at hs1
      refine hs1.congr_fun fun n ↦ ?_
      simp only [a, smul_eq_mul, div_eq_mul_inv, ← inv_pow, mul_inv]
    have hprod := hS_sum.mul_left (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)))
    exact ((hu_sum r (hR₁_gt.trans hr)).unique (hprod.congr_fun fun n ↦ by ring))
  have htay0 : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      HasSum (fun n : ℕ ↦ L (n + 1) ϑ φ * w ^ (n + 1)) (S w) := by
    intro w hw_ball
    have h0 := Complex.hasSum_taylorSeries_on_ball hS_diff hw_ball
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    have hS0 : S 0 = 0 := by
      dsimp [S]
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      simp only [smul_eq_mul]
      rw [show (fun n : ℕ ↦ a n * (0 : ℂ) ^ n) = fun _ ↦ 0 from
        funext fun n ↦ by rcases n with _ | m <;> simp [a], tsum_zero]
    simp only [Finset.sum_range_one, pow_zero, one_smul, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, inv_one, hS0, sub_zero] at h1
    refine h1.congr_fun fun n ↦ ?_
    have hd0 := FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a hradS_pos (n + 1)
    change iteratedDeriv (n + 1) S 0 = _ at hd0
    rw [hd0]
    have hfac : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [a, smul_eq_mul]
    field_simp [hfac]
  have htay1 : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * L (n + 1) ϑ φ * w ^ n) (deriv S w) := by
    intro w hw_ball
    have h0 := Complex.hasSum_taylorSeries_on_ball (hS_ana.deriv).differentiableOn hw_ball
    refine h0.congr_fun fun n ↦ ?_
    have hd0 := FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a hradS_pos (n + 1)
    change iteratedDeriv (n + 1) S 0 = _ at hd0
    rw [← iteratedDeriv_succ', hd0, sub_zero]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul]
    simp only [a, smul_eq_mul]
    field_simp [hfac]
  have hw_mem : ∀ R : ℝ, R₁ < R → ((k : ℂ) * (R : ℂ))⁻¹ ∈ Metric.ball (0 : ℂ) r₁ := by
    intro R hR1
    have hR_pos : 0 < R := hR₁_pos.trans hR1
    rw [mem_ball_zero_iff, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hR_pos.le]
    exact inv_strictAnti₀ (mul_pos (abs_pos.mpr hk) hR₁_pos)
      (mul_lt_mul_of_pos_left hR1 (abs_pos.mpr hk))
  have hu_deriv : ∀ R : ℝ, R₀ < R →
      HasSum (fun n : ℕ ↦ deriv (fun r : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        L (n + 1) ϑ φ / ((k : ℂ) * (r : ℂ)) ^ (n + 1)) R)
        (deriv (fun r ↦ u (sphericalVec r ϑ φ)) R) := by
    intro R hR
    have hR1 : R₁ < R := hR₁₀.trans hR
    have hR_pos : 0 < R := hR₁_pos.trans hR1
    let w : ℂ := ((k : ℂ) * (R : ℂ))⁻¹
    have hw_ball : w ∈ Metric.ball (0 : ℂ) r₁ := hw_mem R hR1
    have hev : (fun r ↦ u (sphericalVec r ϑ φ)) =ᶠ[𝓝 R] fun r ↦
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * S (((k : ℂ) * (r : ℂ))⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hR1) fun r hr ↦ hu_eq_S r hr
    rw [hev.deriv_eq, deriv_cexp_mul_comp_inv hk hR_pos.ne' Metric.isOpen_ball hS_diff hw_ball]
    have hcomb := ((htay0 w hw_ball).mul_left (Complex.I * (k : ℂ))).sub
      ((htay1 w hw_ball).mul_left (((k : ℂ) * (R : ℂ) ^ 2)⁻¹))
    refine (hcomb.mul_left (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)))).congr_fun fun n ↦ ?_
    let hn : ℂ → ℂ := fun z ↦ L (n + 1) ϑ φ * z ^ (n + 1)
    have hhn_diff : DifferentiableOn ℂ hn Set.univ :=
      (differentiable_const _ |>.mul (differentiable_id.pow _)).differentiableOn
    have hterm_eq : (fun r : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
          L (n + 1) ϑ φ / ((k : ℂ) * (r : ℂ)) ^ (n + 1)) = fun r : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * hn (((k : ℂ) * (r : ℂ))⁻¹) := by
      ext r; simp only [hn, inv_pow, div_eq_mul_inv, mul_assoc]
    rw [hterm_eq, deriv_cexp_mul_comp_inv hk hR_pos.ne' isOpen_univ hhn_diff trivial]
    have hdn : deriv hn w = ((n + 1 : ℕ) : ℂ) * L (n + 1) ϑ φ * w ^ n := by
      have h1 : HasDerivAt hn (L (n + 1) ϑ φ * (((n + 1 : ℕ) : ℂ) * w ^ n)) w := by
        simpa [hn] using (hasDerivAt_pow (n + 1) w).const_mul (L (n + 1) ϑ φ)
      rw [h1.deriv]; ring
    rw [hdn]
  have hu_deriv2 : ∀ R : ℝ, R₀ < R →
      HasSum (fun n : ℕ ↦ iteratedDeriv 2 (fun r : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
          L (n + 1) ϑ φ / ((k : ℂ) * (r : ℂ)) ^ (n + 1)) R)
        (iteratedDeriv 2 (fun r ↦ u (sphericalVec r ϑ φ)) R) := by
    intro R hR
    have hR1 : R₁ < R := hR₁₀.trans hR
    have hR_pos : 0 < R := hR₁_pos.trans hR1
    let w : ℂ := ((k : ℂ) * (R : ℂ))⁻¹
    have hw_ball : w ∈ Metric.ball (0 : ℂ) r₁ := hw_mem R hR1
    have htay2 : HasSum (fun n : ℕ ↦
        if n = 0 then (0 : ℂ) else ((n + 1 : ℕ) : ℂ) * (n : ℂ) * L (n + 1) ϑ φ * w ^ (n - 1))
        (iteratedDeriv 2 S w) := by
      have h0 := Complex.hasSum_taylorSeries_on_ball
        ((hS_ana.deriv).deriv).differentiableOn hw_ball
      have h1 : HasSum (fun m : ℕ ↦
          ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * L (m + 2) ϑ φ * w ^ m)
          (iteratedDeriv 2 S w) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        refine h0.congr_fun fun m ↦ ?_
        have hd0 := FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a hradS_pos (m + 2)
        change iteratedDeriv (m + 2) S 0 = _ at hd0
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', hd0, sub_zero]
        have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
        simp only [a, smul_eq_mul]
        field_simp [hfac]
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      simpa [Nat.add_assoc] using h1
    have hev : (fun r ↦ u (sphericalVec r ϑ φ)) =ᶠ[𝓝 R] fun r ↦
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * S (((k : ℂ) * (r : ℂ))⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hR1) fun r hr ↦ hu_eq_S r hr
    rw [hev.iteratedDeriv_eq,
      iteratedDeriv_two_cexp_mul_comp_inv hk hR_pos.ne' Metric.isOpen_ball hS_diff hw_ball]
    have hcomb := (((htay0 w hw_ball).mul_left (-((k : ℂ) ^ 2))).add
      ((htay1 w hw_ball).mul_left
        (2 * ((k : ℂ) * (R : ℂ) ^ 3)⁻¹ - 2 * Complex.I / (R : ℂ) ^ 2))).add
      (htay2.mul_left (((k : ℂ) ^ 2 * (R : ℂ) ^ 4)⁻¹))
    refine (hcomb.mul_left (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)))).congr_fun fun n ↦ ?_
    let hn : ℂ → ℂ := fun z ↦ L (n + 1) ϑ φ * z ^ (n + 1)
    have hhn_diff : DifferentiableOn ℂ hn Set.univ :=
      (differentiable_const _ |>.mul (differentiable_id.pow _)).differentiableOn
    have hterm_eq : (fun r : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
          L (n + 1) ϑ φ / ((k : ℂ) * (r : ℂ)) ^ (n + 1)) = fun r : ℝ ↦
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * hn (((k : ℂ) * (r : ℂ))⁻¹) := by
      ext r; simp only [hn, inv_pow, div_eq_mul_inv, mul_assoc]
    rw [hterm_eq, iteratedDeriv_two_cexp_mul_comp_inv hk hR_pos.ne' isOpen_univ hhn_diff trivial]
    have hdn : deriv hn w = ((n + 1 : ℕ) : ℂ) * L (n + 1) ϑ φ * w ^ n := by
      have h1 : HasDerivAt hn (L (n + 1) ϑ φ * (((n + 1 : ℕ) : ℂ) * w ^ n)) w := by
        simpa [hn] using (hasDerivAt_pow (n + 1) w).const_mul (L (n + 1) ϑ φ)
      rw [h1.deriv]; ring
    have hd2n : iteratedDeriv 2 hn w =
        if n = 0 then (0 : ℂ) else ((n + 1 : ℕ) : ℂ) * (n : ℂ) * L (n + 1) ϑ φ * w ^ (n - 1) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hder : deriv hn = fun z ↦ L (n + 1) ϑ φ * (((n + 1 : ℕ) : ℂ) * z ^ n) := by
        ext z
        have h1 : HasDerivAt hn (L (n + 1) ϑ φ * (((n + 1 : ℕ) : ℂ) * z ^ n)) z := by
          simpa [hn] using (hasDerivAt_pow (n + 1) z).const_mul (L (n + 1) ϑ φ)
        exact h1.deriv
      rw [hder]
      rcases n with _ | m
      · simp
      · have h1 : HasDerivAt (fun z ↦ L (m + 2) ϑ φ * (((m + 2 : ℕ) : ℂ) * z ^ (m + 1)))
            (L (m + 2) ϑ φ * (((m + 2 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * w ^ m))) w :=
          ((hasDerivAt_pow (m + 1) w).const_mul _).const_mul _
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [h1.deriv]; ring
    rw [hdn, hd2n]
  let c : ℕ → ℂ
    | 0 => 0
    | m + 1 => -2 * Complex.I * ((m + 1 : ℕ) : ℂ) * L (m + 2) ϑ φ +
        (((m + 1) * m : ℕ) : ℂ) * L (m + 1) ϑ φ + angularLaplacian (L (m + 1)) ϑ φ
  let r₀ : ℝ := (|k| * R₀)⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr (mul_pos (abs_pos.mpr hk) hR₀_pos)
  have hrad : ENNReal.ofReal r₀ ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ_lt : (ρ : ℝ) < r₀ := (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mp (by simpa using hρ)
    let q : ℝ := (ρ : ℝ) * (|k| * R₀)
    have hq_nn : 0 ≤ q := mul_nonneg ρ.2 (by positivity)
    have hq_lt : q < 1 := by
      dsimp [q]; rwa [← lt_div_iff₀ (mul_pos (abs_pos.mpr hk) hR₀_pos), one_div]
    have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq_nn]
    obtain ⟨C0, hC0⟩ :=
      (summable_pow_mul_geometric_of_norm_lt_one 2 hq_norm).tendsto_atTop_zero.bddAbove_range
    refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound
      (max 0 C0 * (2 * M₀ * (|k| * R₀) + M₀ + M₂)) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    rcases n with _ | m
    · simp only [c, norm_zero, zero_mul]; positivity
    · have h1 : ‖-2 * Complex.I * ((m + 1 : ℕ) : ℂ) * L (m + 2) ϑ φ‖ ≤
          2 * ((m : ℝ) + 1) * (M₀ * (|k| * R₀) ^ (m + 2)) := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_natCast, Nat.cast_succ]
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hL_bd (m + 1)) (by positivity)
      have h2 : ‖(((m + 1) * m : ℕ) : ℂ) * L (m + 1) ϑ φ‖ ≤
          (((m : ℝ) + 1) * (m : ℝ)) * (M₀ * (|k| * R₀) ^ (m + 1)) := by
        rw [norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
        exact mul_le_mul_of_nonneg_left (hL_bd m) (by positivity)
      have hcm := ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (hA_bd m))).trans
        (add_le_add (add_le_add h1 h2) le_rfl)
      have hm1 : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
      have h12 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
      have hm2 : ((m : ℝ) + 1) * (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
      have hC_bd : ((m : ℝ) + 1) ^ 2 * q ^ (m + 1) ≤ max 0 C0 := by
        simpa [Nat.cast_succ] using (hC0 ⟨m + 1, rfl⟩).trans (le_max_right 0 C0)
      calc ‖c (m + 1)‖ * (ρ : ℝ) ^ (m + 1)
          ≤ (2 * ((m : ℝ) + 1) * M₀ * (|k| * R₀) + ((m : ℝ) + 1) * (m : ℝ) * M₀ + M₂) *
              q ^ (m + 1) := by
            refine (mul_le_mul_of_nonneg_right hcm (pow_nonneg ρ.2 _)).trans_eq ?_
            dsimp [q]; rw [pow_succ (|k| * R₀) (m + 1), mul_pow (ρ : ℝ)]; ring
        _ ≤ (((m : ℝ) + 1) ^ 2 * q ^ (m + 1)) * (2 * M₀ * (|k| * R₀) + M₀ + M₂) := by
            have ha : 2 * ((m : ℝ) + 1) * M₀ * (|k| * R₀) + ((m : ℝ) + 1) * (m : ℝ) * M₀ + M₂ ≤
                ((m : ℝ) + 1) ^ 2 * (2 * M₀ * (|k| * R₀) + M₀ + M₂) := by
              have hA : 2 * ((m : ℝ) + 1) * (M₀ * (|k| * R₀)) ≤
                  2 * ((m : ℝ) + 1) ^ 2 * (M₀ * (|k| * R₀)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 zero_le_two)
                  (mul_nonneg hM₀ (abs_nonneg k |>.trans_eq rfl |> fun _ ↦ by positivity))
              have hB : ((m : ℝ) + 1) * (m : ℝ) * M₀ ≤ ((m : ℝ) + 1) ^ 2 * M₀ :=
                mul_le_mul_of_nonneg_right hm2 hM₀
              have hC : M₂ ≤ ((m : ℝ) + 1) ^ 2 * M₂ := by
                simpa using mul_le_mul_of_nonneg_right h12 hM₂
              linarith
            exact (mul_le_mul_of_nonneg_right ha (pow_nonneg hq_nn (m + 1))).trans_eq (by ring)
        _ ≤ max 0 C0 * (2 * M₀ * (|k| * R₀) + M₀ + M₂) :=
            mul_le_mul_of_nonneg_right hC_bd (by positivity)
  have hrad_pos : 0 < (FormalMultilinearSeries.ofScalars ℂ c).radius :=
    (ENNReal.ofReal_pos.mpr hr₀_pos).trans_le hrad
  have hpws := (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall hrad_pos
  have hana : AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c)
      (Metric.ball 0 r₀) :=
    hpws.analyticOnNhd.mono fun z hz ↦ by
      rw [Metric.mem_eball, edist_dist]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr (Metric.mem_ball.mp hz)).trans_le hrad
  have hzero_on : ∀ R : ℝ, R₀ < R →
      FormalMultilinearSeries.ofScalarsSum (E := ℂ) c (((k : ℂ) * (R : ℂ))⁻¹) = 0 := by
    intro R hR
    have hR_pos : 0 < R := hR₀_pos.trans hR
    have hR_gt : R_b < R := hR₀_gt.trans hR
    have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hcomb := (((hu_deriv2 R hR).add ((hu_deriv R hR).mul_left ((2 / R : ℝ) : ℂ))).add
      ((hu_ang R hR_gt).mul_left (((R ^ 2)⁻¹ : ℝ) : ℂ))).add
      ((hu_sum R hR_gt).mul_left ((k : ℂ) ^ 2))
    rw [← laplacian_spherical (hu_cd R hR_gt) hR_pos.ne' hsin, hu_helm R hR_gt] at hcomb
    let a' : ℕ → ℂ := fun n ↦
      (-2 * Complex.I * (n : ℂ) * L (n + 1) ϑ φ) / ((k : ℂ) * (R : ℂ)) ^ n
    let b' : ℕ → ℂ := fun n ↦
      ((((n + 1) * n : ℕ) : ℂ) * L (n + 1) ϑ φ + angularLaplacian (L (n + 1)) ϑ φ) /
        ((k : ℂ) * (R : ℂ)) ^ (n + 1)
    have hcomb' : HasSum (fun n : ℕ ↦ a' n + b' n) 0 := by
      have hm := hcomb.mul_left (((R : ℂ) ^ 2) * Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)))
      rw [mul_zero] at hm
      refine hm.congr_fun fun n ↦ ?_
      have hid := mode_helmholtz_identity hk (n + 1) (L (n + 1)) (ϑ := ϑ) (φ := φ) hR_pos.ne'
      simp only [add_assoc] at hid ⊢
      rw [hid, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hpow : ((k : ℂ) * (R : ℂ)) ^ (n + 1) = ((k : ℂ) * (R : ℂ)) ^ n * ((k : ℂ) * (R : ℂ)) :=
        pow_succ _ _
      simp only [a', b', Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp [hRC, hkC, hpow]
      rw [mul_assoc (((k : ℂ) * (R : ℂ)) ^ n), ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero]
      push_cast; ring
    have hs1 : Summable a' := by
      have hq : ‖R₀ / R‖ < 1 := by
        rw [Real.norm_of_nonneg (div_nonneg hR₀_pos.le hR_pos.le), div_lt_one hR_pos]; exact hR
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦
          ((n : ℝ) ^ 1 * (R₀ / R) ^ n) * (2 * M₀ * (|k| * R₀)))
        ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_right _) fun n ↦ ?_
      rcases n with _ | m
      · simp [a']
      · have hn : ‖a' (m + 1)‖ =
            2 * ((m + 1 : ℕ) : ℝ) * ‖L (m + 2) ϑ φ‖ / (|k| * R) ^ (m + 1) := by
          simp only [a', norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg hR_pos.le]
        rw [hn]
        calc 2 * ((m + 1 : ℕ) : ℝ) * ‖L (m + 2) ϑ φ‖ / (|k| * R) ^ (m + 1)
            ≤ 2 * ((m + 1 : ℕ) : ℝ) * (M₀ * (|k| * R₀) ^ (m + 2)) / (|k| * R) ^ (m + 1) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hL_bd (m + 1)) (by positivity)) (by positivity)
          _ = (((m + 1 : ℕ) : ℝ) ^ 1 * (R₀ / R) ^ (m + 1)) * (2 * M₀ * (|k| * R₀)) := by
              rw [pow_succ (|k| * R₀) (m + 1), div_pow, mul_pow, mul_pow]
              have hk0 : |k| ≠ 0 := abs_ne_zero.mpr hk
              field_simp [hk0, hR_pos.ne']
    have hs2 : Summable b' := (hcomb'.summable.sub hs1).congr fun n ↦ add_sub_cancel_left _ _
    have hshift : HasSum (fun m ↦ a' (m + 1)) (∑' n, a' n) := by
      simpa [a'] using (hasSum_nat_add_iff' 1).mpr hs1.hasSum
    have h0 : (∑' n, a' n) + (∑' n, b' n) = 0 := by
      rw [← hs1.tsum_add hs2]; exact hcomb'.tsum_eq
    have hsum_c : HasSum (fun m ↦ c (m + 1) * (((k : ℂ) * (R : ℂ))⁻¹) ^ (m + 1)) 0 := by
      rw [← h0]
      refine (hshift.add hs2.hasSum).congr_fun fun m ↦ ?_
      simp only [a', b', c, inv_pow, pow_succ]; push_cast; ring
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    have hsum_all : Summable fun n ↦ c n • (((k : ℂ) * (R : ℂ))⁻¹) ^ n := by
      rw [← summable_nat_add_iff 1]; simpa [smul_eq_mul] using hsum_c.summable
    rw [hsum_all.tsum_eq_zero_add]
    simp_rw [smul_eq_mul]
    rw [show c 0 = 0 from rfl, zero_mul, zero_add]
    exact hsum_c.tsum_eq
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), FormalMultilinearSeries.ofScalarsSum (E := ℂ) c z = 0 := by
    let wseq : ℕ → ℂ := fun j ↦ ((k : ℂ) * ((R₀ + (j : ℝ) + 1 : ℝ) : ℂ))⁻¹
    have ht0 : Tendsto wseq atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hden : Tendsto (fun j : ℕ ↦ |k| * (R₀ + (j : ℝ) + 1)) atTop atTop :=
        ((tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_add
          tendsto_const_nhds).const_mul_atTop (abs_pos.mpr hk)
      refine (tendsto_inv_atTop_zero.comp hden).congr fun j ↦ ?_
      have hj : 0 ≤ R₀ + (j : ℝ) + 1 := by positivity
      dsimp [wseq]
      rw [norm_inv, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hj]
    exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within wseq ht0
      (Eventually.of_forall fun j ↦ inv_ne_zero (mul_ne_zero hkC
        (Complex.ofReal_ne_zero.mpr (by positivity))))).frequently
      (Filter.Eventually.frequently (Eventually.of_forall fun j : ℕ ↦
        show FormalMultilinearSeries.ofScalarsSum (E := ℂ) c (wseq j) = 0 from
          hzero_on (R₀ + (j : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) j])))
  have hev0 : FormalMultilinearSeries.ofScalarsSum (E := ℂ) c =ᶠ[𝓝 0] 0 :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hr₀_pos)
      (hana.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 r₀).isPreconnected
        (Metric.mem_ball_self hr₀_pos) hfreq)
  have hc0 : ∀ n : ℕ, c n = 0 := fun n ↦ by
    have hd := FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c hrad_pos n
    rw [hev0.iteratedDeriv_eq] at hd
    simp only [Pi.zero_def, iteratedDeriv_const, ite_self] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  intro n hn
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨m, rfl⟩
  have hcm : c (m + 1) = 0 := hc0 (m + 1)
  dsimp [c] at hcm
  refine ⟨hcm, ?_⟩
  rw [atkinsonWilcoxRecurrenceStep_def, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero
    Complex.I_ne_zero) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at *
  linear_combination -hcm

/-! ### Eq. (14) counterexamples: constant mode and shifted monopole -/

/-- For the constant mode `L 1 ϑ φ = 1`, the forward Atkinson–Wilcox recurrence yields
`L 2 ϑ φ = 0`, refuting the generic `|L_n| ~ n` growth claim (`main.tex:181-184`). -/
theorem atkinsonWilcoxRecurrenceStep_const_one (ϑ φ : ℝ) :
    atkinsonWilcoxRecurrenceStep (fun _ _ ↦ 1) 1 ϑ φ = 0 := by
  simp [atkinsonWilcoxRecurrenceStep_def, angularLaplacian_def, iteratedDeriv_const]

private lemma not_summable_of_norm_ge {f : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ n : ℕ, δ ≤ ‖f n‖) : ¬ Summable f := by
  intro hs
  have h0 : δ ≤ 0 := by
    simpa using ge_of_tendsto hs.tendsto_atTop_zero.norm (Eventually.of_forall hbd)
  linarith

/-- Shifted Helmholtz monopole `u(R) = helmholtzGreen k ‖R - euc3 0 0 d‖` (`d > 0`, `k > 0`)
solves `(Δ + k²) u = 0` away from `euc3 0 0 d`, has along `ϑ = 0` (`R > d`) the Atkinson–Wilcox
expansion with `‖c n‖ = k^(n+1) * d^n` (exponential growth in `n`), and diverges at `k * R = 2`
when `2 ≤ k * d` (`main.tex:181-189`). -/
theorem shifted_monopole_atkinsonWilcox_counterexample {d k : ℝ} (hd : 0 < d) (hk : 0 < k) :
    let u : Euclid3 → ℂ := fun R ↦ helmholtzGreen k ‖R - euc3 0 0 d‖
    let c : ℕ → ℂ := fun n ↦
      Complex.exp (-Complex.I * (k : ℂ) * (d : ℂ)) * (k : ℂ) ^ (n + 1) * (d : ℂ) ^ n
    (∀ x : Euclid3, x ≠ euc3 0 0 d → Δ u x + ((k : ℂ) ^ 2) * u x = 0) ∧
    (∀ R : ℝ, d < R → ∀ φ : ℝ,
      HasSum (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        c n / ((k : ℂ) * (R : ℂ)) ^ (n + 1)) (u (sphericalVec R 0 φ))) ∧
    (∀ n : ℕ, ‖c n‖ = k ^ (n + 1) * d ^ n) ∧
    (2 ≤ k * d →
      ¬ Summable (fun n : ℕ ↦ c n / ((k : ℂ) * ((2 / k : ℝ) : ℂ)) ^ (n + 1)) ∧
      ¬ Summable (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * ((2 / k : ℝ) : ℂ)) *
        c n / ((k : ℂ) * ((2 / k : ℝ) : ℂ)) ^ (n + 1))) := by
  intro u c
  have hcn : ∀ n : ℕ, ‖c n‖ = k ^ (n + 1) * d ^ n := fun n ↦ by
    dsimp only [c]
    rw [norm_mul, norm_mul,
      show -Complex.I * (k : ℂ) * (d : ℂ) = ((-k * d : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hk.le, Real.norm_of_nonneg hd.le]
  refine ⟨?_, ?_, hcn, ?_⟩
  · intro x hxd
    have hev : u =ᶠ[𝓝 x] fun y ↦ ((4 * Real.pi : ℝ) : ℂ) *
        TauCeti.outgoingHelmholtzKernel 1 y (euc3 0 0 d) (-k) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hxd] with y hyd
      have hn : (‖y - euc3 0 0 d‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyd))
      have hpi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      dsimp only [u]
      rw [helmholtzGreen_def, TauCeti.outgoingHelmholtzKernel_def]
      push_cast
      rw [show -Complex.I * (-(k : ℂ) / 1) * (‖y - euc3 0 0 d‖ : ℂ) =
        Complex.I * (k : ℂ) * (‖y - euc3 0 0 d‖ : ℂ) by ring]
      field_simp [hn, hpi]
    have hcd : ContDiffAt ℝ 2 (fun y ↦ TauCeti.outgoingHelmholtzKernel 1 y (euc3 0 0 d) (-k)) x :=
      ((TauCeti.contDiffOn_outgoingHelmholtzKernel 1 (euc3 0 0 d) (-k)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hxd)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hl := hcd.laplacian_CLM_comp_left
      (l := ContinuousLinearMap.mul ℝ ℂ ((4 * Real.pi : ℝ) : ℂ))
    have hlap := TauCeti.laplacian_outgoingHelmholtzKernel (by norm_num : (0 : ℝ) < 1) hxd (-k)
    simp only [div_one, Complex.ofReal_neg] at hlap
    rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds, hev.self_of_nhds]
    change Δ (fun y ↦ ((4 * Real.pi : ℝ) : ℂ) *
        TauCeti.outgoingHelmholtzKernel 1 y (euc3 0 0 d) (-k)) x +
      ((k : ℂ) ^ 2) * (((4 * Real.pi : ℝ) : ℂ) *
        TauCeti.outgoingHelmholtzKernel 1 x (euc3 0 0 d) (-k)) = 0
    rw [(by exact hl : Δ (fun y ↦ ((4 * Real.pi : ℝ) : ℂ) *
        TauCeti.outgoingHelmholtzKernel 1 y (euc3 0 0 d) (-k)) x =
      ((4 * Real.pi : ℝ) : ℂ) *
        Δ (fun y ↦ TauCeti.outgoingHelmholtzKernel 1 y (euc3 0 0 d) (-k)) x)]
    linear_combination ((4 * Real.pi : ℝ) : ℂ) * hlap
  · intro R hR φ
    have hR_pos : 0 < R := hd.trans hR
    have hnorm : ‖sphericalVec R 0 φ - euc3 0 0 d‖ = R - d := by
      simp only [sphericalVec_def, sphericalUnitVec_def, Real.sin_zero, Real.cos_zero, zero_mul,
        mul_one, smul_euc3, mul_zero, euc3_sub, sub_zero]
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euc3]
      simp [Real.sqrt_sq (sub_pos.mpr hR).le]
    have hq : ‖(d : ℂ) / (R : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hd.le,
        Real.norm_of_nonneg hR_pos.le, div_lt_one hR_pos]
      exact hR
    have hgeom := (hasSum_geometric_of_norm_lt_one hq).mul_left
      (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (d : ℂ)) / (R : ℂ))
    have hlim : Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (d : ℂ)) / (R : ℂ) *
          (1 - (d : ℂ) / (R : ℂ))⁻¹ = u (sphericalVec R 0 φ) := by
      have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hRd : (R : ℂ) - (d : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.ne.mpr hR.ne')
      dsimp only [u]; rw [hnorm, helmholtzGreen_def]
      calc Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (d : ℂ)) / (R : ℂ) *
            (1 - (d : ℂ) / (R : ℂ))⁻¹
          = Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (d : ℂ)) / ((R : ℂ) - (d : ℂ)) := by
            field_simp [hRC, hRd]
        _ = Complex.exp (Complex.I * (k : ℂ) * ((R - d : ℝ) : ℂ)) / ((R - d : ℝ) : ℂ) := by
            rw [← Complex.exp_add]; push_cast; congr 2; ring
    rw [hlim] at hgeom
    refine hgeom.congr_fun fun n ↦ ?_
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    dsimp only [c]
    rw [div_pow, pow_succ (k : ℂ) n, mul_pow, pow_succ (R : ℂ) n]
    field_simp [hkC, hRC]; ring
  · intro hkd
    have hden : ‖(k : ℂ) * ((2 / k : ℝ) : ℂ)‖ = 2 := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hk.ne', Complex.norm_real,
        Real.norm_of_nonneg zero_le_two]
    have hbd : ∀ n : ℕ, k / 2 ≤ ‖c n / ((k : ℂ) * ((2 / k : ℝ) : ℂ)) ^ (n + 1)‖ := fun n ↦ by
      rw [norm_div, norm_pow, hden, hcn n]
      have h1 : (1 : ℝ) ≤ (k * d / 2) ^ n := one_le_pow₀ (by linarith)
      calc k / 2 ≤ (k / 2) * (k * d / 2) ^ n := by nlinarith
        _ = k ^ (n + 1) * d ^ n / 2 ^ (n + 1) := by
          rw [div_pow, pow_succ k n, pow_succ (2 : ℝ) n, mul_pow]; ring
    refine ⟨not_summable_of_norm_ge (half_pos hk) hbd,
      not_summable_of_norm_ge (half_pos hk) fun n ↦ ?_⟩
    rw [mul_div_assoc, norm_mul,
      show Complex.I * (k : ℂ) * ((2 / k : ℝ) : ℂ) = ((k * (2 / k) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hbd n

end Papers.arxiv_2609_14322

end
