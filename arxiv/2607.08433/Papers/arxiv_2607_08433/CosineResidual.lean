/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization by Google DeepMind / The Formal Papers
   contributors) from: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, "A note on
   the convergence of the eigenvalues in a subdomain to the continuous spectrum",
   arXiv:2607.08433v1, https://arxiv.org/abs/2607.08433. Original paper copyright (c) 2026
   Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08433.WeylResidual

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Cosine Residual Integration by Parts & Operator Residual Convergence

This module completes Step 3 of Section 3 (`sec:proof` and `sec:appendix`) of `arXiv:2607.08433`:

* Integrating `I_n^{\cos}(\psi)` by parts in `s` and `t` on smooth test functions
  `\psi \in \mathcal{D}(\Omega, \mathbb{R})`, where the mixed second-order derivatives
  `\partial_s\partial_t \widetilde{\psi} = \partial_t\partial_s \widetilde{\psi}` cancel
  identically (`weylCosineResidual_ofTestFunction_eq`);
* Establishing the uniform Cauchy--Schwarz bound
  `|I_n^{\cos}(\psi)| \le \frac{4 d \sqrt{c} (1 + 1/c)}{\sqrt{n}} |\psi|_{H^1(\Omega)}`
  first on `\mathcal{D}(\Omega, \mathbb{R})` (`abs_weylCosineResidual_ofTestFunction_le`) and then
  on all of `W^{1,2}_0(\Omega)` by density (`TauCeti.w1p0Submodule_subset_of_isClosed`,
  `abs_weylCosineResidual_le`);
* Combining `I_n^{\sin}` and `I_n^{\cos}` to establish
  `\|(\mathcal{A} - \lambda \mathcal{L}) u_n\|_{H^{-1}(\Omega)} \to 0` and
  `\|(\mathcal{L}^{-1}\mathcal{A} - \lambda \mathcal{I}) u_n\|_{H^1_0(\Omega)} \to 0`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Equations `\eqref{eq:con:Weyl}` (lines 310--322) and Subsection `sec:appendix`,
  equations `(A.6)`--`(A.10)` (lines 832--1024).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix Real Topology

/-- Canonical embedding of a smooth compactly supported test function
`\psi \in \mathcal{D}(\Omega, \mathbb{R})` into `H^1_0(\Omega)`. -/
def testFunctionH10 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (ψ : 𝓓(Ω, ℝ)) :
    TauCeti.W1p0 volume Ω 2 :=
  ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩

private lemma integral_sin_one_sub_sq_mul_eq {n : ℕ} (hn : 1 ≤ n)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    let r := 1 / Real.sqrt n
    ∫ u in (-r)..r, Real.sin (n * u) * (1 - (n : ℝ) * u ^ 2) * g u =
      ∫ u in (-r)..r,
        (-2 * u * Real.cos (n * u) * g u +
          (1 / (n : ℝ)) * Real.cos (n * u) * (1 - (n : ℝ) * u ^ 2) * deriv g u) := by
  intro r
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hr_bd : 1 - (n : ℝ) * r ^ 2 = 0 := by
    dsimp only [r]
    rw [one_div_pow, Real.sq_sqrt hn_pos.le, mul_one_div, div_self hn_pos.ne', sub_self]
  let H : ℝ → ℝ := fun u ↦ -(1 / (n : ℝ)) * Real.cos (n * u) * (1 - (n : ℝ) * u ^ 2) * g u
  have hH_deriv : ∀ u : ℝ, HasDerivAt H
      (Real.sin (n * u) * (1 - (n : ℝ) * u ^ 2) * g u +
        2 * u * Real.cos (n * u) * g u -
        (1 / (n : ℝ)) * Real.cos (n * u) * (1 - (n : ℝ) * u ^ 2) * deriv g u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / (n : ℝ)) * Real.cos (n * x))
        (Real.sin (n * u)) u := by
      have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos ((n : ℝ) * x))
          (-Real.sin ((n : ℝ) * u) * (n : ℝ)) u := by
        simpa using ((hasDerivAt_id u).const_mul (n : ℝ)).cos
      convert hcos.const_mul (-(1 / (n : ℝ))) using 1
      field_simp
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - (n : ℝ) * x ^ 2) (-2 * (n : ℝ) * u) u := by
      have hp := (hasDerivAt_pow 2 u).const_mul (n : ℝ)
      convert hp.const_sub 1 using 1
      ring
    have h3 : HasDerivAt g (deriv g u) u := (hg.differentiable (by decide) u).hasDerivAt
    convert ((h1.mul h2).mul h3) using 1
    dsimp only [Pi.mul_apply]
    field_simp
    ring
  have hcont_g' : Continuous (deriv g) := hg.continuous_deriv (by decide)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hH_deriv u)
    ((by fun_prop : Continuous fun u : ℝ ↦
      Real.sin (n * u) * (1 - (n : ℝ) * u ^ 2) * g u +
        2 * u * Real.cos (n * u) * g u -
        (1 / (n : ℝ)) * Real.cos (n * u) * (1 - (n : ℝ) * u ^ 2) * deriv g u).intervalIntegrable
      (-r) r)
  have hH_r : H r = 0 := by simp [H, hr_bd]
  have hH_nr : H (-r) = 0 := by simp [H, hr_bd]
  rw [hH_r, hH_nr, sub_zero] at hftc
  have hi1 : IntervalIntegrable
      (fun u : ℝ ↦ Real.sin (n * u) * (1 - (n : ℝ) * u ^ 2) * g u) volume (-r) r :=
    (by fun_prop : Continuous fun u : ℝ ↦
      Real.sin (n * u) * (1 - (n : ℝ) * u ^ 2) * g u).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun u : ℝ ↦ 2 * u * Real.cos (n * u) * g u) volume (-r) r :=
    (by fun_prop : Continuous fun u : ℝ ↦
      2 * u * Real.cos (n * u) * g u).intervalIntegrable _ _
  have hi2_neg : IntervalIntegrable
      (fun u : ℝ ↦ -2 * u * Real.cos (n * u) * g u) volume (-r) r :=
    (by fun_prop : Continuous fun u : ℝ ↦
      -2 * u * Real.cos (n * u) * g u).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun u : ℝ ↦ (1 / (n : ℝ)) * Real.cos (n * u) * (1 - (n : ℝ) * u ^ 2) * deriv g u)
      volume (-r) r :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (1 / (n : ℝ)) * Real.cos (n * u) * (1 - (n : ℝ) * u ^ 2) * deriv g u).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_sub (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2] at hftc
  have hneg : (∫ u in (-r)..r, -2 * u * Real.cos (n * u) * g u) =
      -(∫ u in (-r)..r, 2 * u * Real.cos (n * u) * g u) := by
    have hrew : (fun u : ℝ ↦ -2 * u * Real.cos (n * u) * g u) =
        fun u ↦ -(2 * u * Real.cos (n * u) * g u) := by funext u; ring
    rw [hrew, intervalIntegral.integral_neg]
  have hadd_neg : (∫ u in (-r)..r,
      -2 * u * Real.cos (n * u) * g u +
        (1 / (n : ℝ)) * Real.cos (n * u) * (1 - (n : ℝ) * u ^ 2) * deriv g u) =
      (∫ u in (-r)..r, -2 * u * Real.cos (n * u) * g u) +
        (∫ u in (-r)..r,
          (1 / (n : ℝ)) * Real.cos (n * u) * (1 - (n : ℝ) * u ^ 2) * deriv g u) :=
    intervalIntegral.integral_add hi2_neg hi3
  rw [hadd_neg, hneg]
  linarith

private lemma deriv_fderiv_coord0 {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    (x₀ y₀ c t s : ℝ) :
    deriv (fun u : ℝ ↦ fderiv ℝ f !₂[x₀ + t, y₀ + u / c] (EuclideanSpace.single 0 1)) s =
      (1 / c) * fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by decide)
  have hp_deriv : HasDerivAt (fun u : ℝ ↦ (!₂[x₀ + t, y₀ + u / c] : EuclideanSpace ℝ (Fin 2)))
      ((1 / c) • EuclideanSpace.single (1 : Fin 2) 1) s := by
    have hd : HasDerivAt (fun u : ℝ ↦ y₀ + u / c) (1 / c) s := by
      simpa using ((hasDerivAt_id s).div_const c).const_add y₀
    have hlin : HasFDerivAt (fun v : ℝ ↦ (!₂[x₀ + t, v] : EuclideanSpace ℝ (Fin 2)))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (EuclideanSpace.single (1 : Fin 2) 1))) (y₀ + s / c) := by
      have haff : (fun v : ℝ ↦ (!₂[x₀ + t, v] : EuclideanSpace ℝ (Fin 2))) =
          fun v ↦ !₂[x₀ + t, 0] + v • EuclideanSpace.single (1 : Fin 2) 1 := by
        funext v; ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [haff]
      exact (((hasFDerivAt_id (y₀ + s / c)).smul_const
        (EuclideanSpace.single (1 : Fin 2) 1)).const_add
        (!₂[x₀ + t, 0] : EuclideanSpace ℝ (Fin 2)))
    convert hlin.comp_hasDerivAt s hd using 1
    · rfl
    · simp only [ContinuousLinearMap.smulRight_apply]; rfl
  have hcomp := ((hdf.differentiable (by decide) !₂[x₀ + t, y₀ + s / c]).hasFDerivAt.comp_hasDerivAt
    s hp_deriv).clm_apply (hasDerivAt_const s (EuclideanSpace.single (0 : Fin 2) 1))
  simpa [smul_apply, smul_eq_mul] using hcomp.deriv

private lemma deriv_fderiv_coord1 {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    (x₀ y₀ c t s : ℝ) :
    deriv (fun u : ℝ ↦ fderiv ℝ f !₂[x₀ + u, y₀ + s / c] (EuclideanSpace.single 1 1)) t =
      fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by decide)
  have hp_deriv : HasDerivAt (fun u : ℝ ↦ (!₂[x₀ + u, y₀ + s / c] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single (0 : Fin 2) 1) t := by
    have haff : (fun u : ℝ ↦ (!₂[x₀ + u, y₀ + s / c] : EuclideanSpace ℝ (Fin 2))) =
        fun u ↦ !₂[x₀, y₀ + s / c] + u • EuclideanSpace.single (0 : Fin 2) 1 := by
      funext u; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [haff]
    simpa using (((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 2) 1)).const_add
      (!₂[x₀, y₀ + s / c] : EuclideanSpace ℝ (Fin 2)))
  have hcomp := ((hdf.differentiable (by decide) !₂[x₀ + t, y₀ + s / c]).hasFDerivAt.comp_hasDerivAt
    t hp_deriv).clm_apply (hasDerivAt_const t (EuclideanSpace.single (1 : Fin 2) 1))
  simpa using hcomp.deriv

private lemma intervalIntegral_swap {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    (∫ t in a..b, ∫ s in a..b, F t s) = ∫ s in a..b, ∫ t in a..b, F t s := by
  simp_rw [intervalIntegral.integral_of_le hab]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    rw [Integrable, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF.integrableOn_Icc (a := (a, a)) (b := (b, b))).mono_set
      (fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ⟨⟨le_of_lt hx.1, le_of_lt hy.1⟩, ⟨hx.2, hy.2⟩⟩)
  exact MeasureTheory.integral_integral_swap hint

private lemma weylCosineResidual_smooth_eq
    {x₀ y₀ k₁ k₂ lam : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂)
    {n : ℕ} (hn : 1 ≤ n) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f) :
    let c := waveSpeed k₁ k₂ lam
    let d := Real.sqrt ((lam - k₁) * (k₂ - lam))
    let r := 1 / Real.sqrt n
    (-(Real.sqrt n * d) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1)) +
    (Real.sqrt n * d / c) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1))) =
    ((2 * Real.sqrt n * d) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1)) -
    (2 * Real.sqrt n * d / c) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1))) := by
  intro c d r
  have hc : 0 < c := waveSpeed_pos h₁ h₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hr : 0 ≤ r := by positivity
  have hvec : ∀ u v : ℝ, (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) =
      u • EuclideanSpace.single (0 : Fin 2) 1 + v • EuclideanSpace.single (1 : Fin 2) 1 := by
    intro u v; ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hmap_cd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (!₂[x₀ + q.1, y₀ + q.2 / c] :
      EuclideanSpace ℝ (Fin 2))) := by
    simp_rw [hvec]
    fun_prop
  have hf0 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
      fderiv ℝ f !₂[x₀ + q.1, y₀ + q.2 / c] (EuclideanSpace.single 0 1)) :=
    ((hf.fderiv_right (m := 1) (by decide)).comp hmap_cd).clm_apply contDiff_const
  have hf1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
      fderiv ℝ f !₂[x₀ + q.1, y₀ + q.2 / c] (EuclideanSpace.single 1 1)) :=
    ((hf.fderiv_right (m := 1) (by decide)).comp hmap_cd).clm_apply contDiff_const
  have hibp_s : ∀ t : ℝ,
      ∫ s in (-r)..r,
        Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1) =
      ∫ s in (-r)..r,
        (-2 * Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1) +
        (1 / ((n : ℝ) * c)) * Real.cos (n * t) * Real.cos (n * s) *
          (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
            (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)) := by
    intro t
    have h1 := integral_sin_one_sub_sq_mul_eq hn
      (hf0.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ 1 fun s ↦
        fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1))
    dsimp only [r, Function.comp_def, id_eq] at h1
    have hfac : (fun s : ℝ ↦
        Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1)) =
        fun s ↦ (Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2)) *
          (Real.sin (n * s) * (1 - (n : ℝ) * s ^ 2) *
            fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1)) := by
      funext s; rw [weylSmooth1D_def]; ring
    rw [hfac, intervalIntegral.integral_const_mul, h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [deriv_fderiv_coord0 hf x₀ y₀ c t s]
    ring
  have hibp_t : ∀ s : ℝ,
      ∫ t in (-r)..r,
        Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1) =
      ∫ t in (-r)..r,
        (-2 * Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1) +
        (1 / (n : ℝ)) * Real.cos (n * t) * Real.cos (n * s) *
          (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) := by
    intro s
    have h1 := integral_sin_one_sub_sq_mul_eq hn
      (hf1.comp (contDiff_id.prodMk contDiff_const) : ContDiff ℝ 1 fun t ↦
        fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1))
    dsimp only [r, Function.comp_def, id_eq] at h1
    have hfac : (fun t : ℝ ↦
        Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1)) =
        fun t ↦ (Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2)) *
          (Real.sin (n * t) * (1 - (n : ℝ) * t ^ 2) *
            fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1)) := by
      funext t; rw [weylSmooth1D_def]; ring
    rw [hfac, intervalIntegral.integral_const_mul, h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [deriv_fderiv_coord1 hf x₀ y₀ c t s]
    ring
  have hsymm : ∀ t s : ℝ,
      fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
    fun t s ↦ ((hf.contDiffAt (x := !₂[x₀ + t, y₀ + s / c])).isSymmSndFDerivAt
      (by simp)).eq _ _
  have h2nd_cont : Continuous fun q : ℝ × ℝ ↦
      fderiv ℝ (fderiv ℝ f) !₂[x₀ + q.1, y₀ + q.2 / c]
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
    ((((hf.fderiv_right (m := 1) (by decide)).continuous_fderiv (by decide)).comp
      hmap_cd.continuous).clm_apply continuous_const).clm_apply continuous_const
  have hwc := (contDiff_weylSmooth1D n).continuous
  have hswap2 : (∫ t in (-r)..r, ∫ s in (-r)..r,
      Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
        fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1)) =
      ∫ s in (-r)..r, ∫ t in (-r)..r,
        Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1) := by
    have hc2 : Continuous (Function.uncurry fun t s : ℝ ↦
        Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1)) := by
      have hp : Continuous fun q : ℝ × ℝ ↦
          Real.cos (n * q.2) * (1 - (n : ℝ) * q.2 ^ 2) * weylSmooth1D n q.1 := by fun_prop
      exact hp.mul hf1.continuous
    exact intervalIntegral_swap (by linarith) hc2
  have hc_b1 : Continuous (Function.uncurry fun s t : ℝ ↦
      -2 * Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
        fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1)) := by
    have hp : Continuous fun q : ℝ × ℝ ↦
        -2 * Real.cos (n * q.2) * Real.cos (n * q.1) * q.2 * (1 - (n : ℝ) * q.1 ^ 2) := by
      fun_prop
    exact hp.mul (hf1.continuous.comp continuous_swap)
  have hc_b2 : Continuous (Function.uncurry fun s t : ℝ ↦
      (1 / (n : ℝ)) * Real.cos (n * t) * Real.cos (n * s) *
        (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
        fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) := by
    have hp : Continuous fun q : ℝ × ℝ ↦
        (1 / (n : ℝ)) * Real.cos (n * q.2) * Real.cos (n * q.1) *
          (1 - (n : ℝ) * q.2 ^ 2) * (1 - (n : ℝ) * q.1 ^ 2) := by fun_prop
    exact hp.mul (h2nd_cont.comp continuous_swap)
  have hc_a1 : Continuous (Function.uncurry fun t s : ℝ ↦
      -2 * Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
        fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1)) := by
    have hp : Continuous fun q : ℝ × ℝ ↦
        -2 * Real.cos (n * q.1) * Real.cos (n * q.2) * q.2 * (1 - (n : ℝ) * q.1 ^ 2) := by
      fun_prop
    exact hp.mul hf0.continuous
  have hc_a2 : Continuous (Function.uncurry fun t s : ℝ ↦
      (1 / ((n : ℝ) * c)) * Real.cos (n * t) * Real.cos (n * s) *
        (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
        fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)) := by
    have hp : Continuous fun q : ℝ × ℝ ↦
        (1 / ((n : ℝ) * c)) * Real.cos (n * q.1) * Real.cos (n * q.2) *
          (1 - (n : ℝ) * q.1 ^ 2) * (1 - (n : ℝ) * q.2 ^ 2) := by fun_prop
    exact hp.mul (by simp_rw [hsymm]; exact h2nd_cont)
  simp_rw [hibp_s]
  rw [hswap2]
  simp_rw [hibp_t]
  have hswap_t1 : (∫ s in (-r)..r, ∫ t in (-r)..r,
      -2 * Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
        fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1)) =
      ∫ t in (-r)..r, ∫ s in (-r)..r,
        -2 * Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1) :=
    intervalIntegral_swap (by linarith)
      (F := fun s t : ℝ ↦
        -2 * Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1))
      hc_b1
  have hswap_t2 : (∫ s in (-r)..r, ∫ t in (-r)..r,
      (1 / (n : ℝ)) * Real.cos (n * t) * Real.cos (n * s) *
        (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
        fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) =
      ∫ t in (-r)..r, ∫ s in (-r)..r,
        (1 / (n : ℝ)) * Real.cos (n * t) * Real.cos (n * s) *
          (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) :=
    intervalIntegral_swap (by linarith)
      (F := fun s t : ℝ ↦
        (1 / (n : ℝ)) * Real.cos (n * t) * Real.cos (n * s) *
          (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
      hc_b2
  have hi_a1 : IntegrableOn (Function.uncurry fun t s : ℝ ↦
      -2 * Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
        fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1))
      (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    (hc_a1.integrableOn_Icc (a := (-r, -r)) (b := (r, r))).mono_set
      (fun ⟨q₁, q₂⟩ ⟨h1, h2⟩ ↦ ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩)
  have hi_a2 : IntegrableOn (Function.uncurry fun t s : ℝ ↦
      (1 / ((n : ℝ) * c)) * Real.cos (n * t) * Real.cos (n * s) *
        (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
        fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1))
      (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    (hc_a2.integrableOn_Icc (a := (-r, -r)) (b := (r, r))).mono_set
      (fun ⟨q₁, q₂⟩ ⟨h1, h2⟩ ↦ ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩)
  have hi_b1 : IntegrableOn (Function.uncurry fun s t : ℝ ↦
      -2 * Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
        fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1))
      (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    (hc_b1.integrableOn_Icc (a := (-r, -r)) (b := (r, r))).mono_set
      (fun ⟨q₁, q₂⟩ ⟨h1, h2⟩ ↦ ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩)
  have hi_b2 : IntegrableOn (Function.uncurry fun s t : ℝ ↦
      (1 / (n : ℝ)) * Real.cos (n * t) * Real.cos (n * s) *
        (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
        fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
      (Icc (-r) r ×ˢ Icc (-r) r) volume :=
    (hc_b2.integrableOn_Icc (a := (-r, -r)) (b := (r, r))).mono_set
      (fun ⟨q₁, q₂⟩ ⟨h1, h2⟩ ↦ ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩)
  rw [double_intervalIntegral_add hr hi_a1 hi_a2, double_intervalIntegral_add hr hi_b1 hi_b2,
    hswap_t1, hswap_t2]
  have hcancel : -(Real.sqrt n * d) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        (1 / ((n : ℝ) * c)) * Real.cos (n * t) * Real.cos (n * s) *
          (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
            (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)) +
      (Real.sqrt n * d / c) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        (1 / (n : ℝ)) * Real.cos (n * t) * Real.cos (n * s) *
          (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
            (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) = 0 := by
    simp_rw [hsymm]
    have hp1 : ∀ t : ℝ,
        ∫ s in (-r)..r,
          (1 / ((n : ℝ) * c)) * Real.cos (n * t) * Real.cos (n * s) *
            (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
            fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
              (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
        (1 / ((n : ℝ) * c)) *
          ∫ s in (-r)..r,
            Real.cos (n * t) * Real.cos (n * s) *
              (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
              fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
                (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
      intro t
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hp2 : ∀ t : ℝ,
        ∫ s in (-r)..r,
          (1 / (n : ℝ)) * Real.cos (n * t) * Real.cos (n * s) *
            (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
            fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
              (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
        (1 / (n : ℝ)) *
          ∫ s in (-r)..r,
            Real.cos (n * t) * Real.cos (n * s) *
              (1 - (n : ℝ) * t ^ 2) * (1 - (n : ℝ) * s ^ 2) *
              fderiv ℝ (fderiv ℝ f) !₂[x₀ + t, y₀ + s / c]
                (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
      intro t
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    simp_rw [hp1, hp2, intervalIntegral.integral_const_mul]
    ring
  have hmain1 : -(Real.sqrt n * d) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        -2 * Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1)) =
      (2 * Real.sqrt n * d) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1)) := by
    have hp : ∀ t : ℝ,
        ∫ s in (-r)..r,
          -2 * Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
            fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1) =
        (-2) *
          ∫ s in (-r)..r,
            Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
              fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 0 1) := by
      intro t
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    simp_rw [hp, intervalIntegral.integral_const_mul]
    ring
  have hmain2 : (Real.sqrt n * d / c) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        -2 * Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
          fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1)) =
      -((2 * Real.sqrt n * d / c) *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
            fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1))) := by
    have hp : ∀ t : ℝ,
        ∫ s in (-r)..r,
          -2 * Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
            fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1) =
        (-2) *
          ∫ s in (-r)..r,
            Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
              fderiv ℝ f !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single 1 1) := by
      intro t
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    simp_rw [hp, intervalIntegral.integral_const_mul]
    ring
  linarith [hcancel, hmain1, hmain2]

private lemma double_integral_testFunction_grad_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    (hsub : weylRect x₀ y₀ c n ≤ Ω) (ψ : 𝓓(Ω, ℝ))
    {W : ℝ → ℝ → ℝ} (hW : Continuous (Function.uncurry W)) (i : Fin 2) :
    let r := 1 / Real.sqrt n
    ∫ t in (-r)..r, ∫ s in (-r)..r,
      W t s *
        TauCeti.W1p.gradient
          (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2)
          !₂[x₀ + t, y₀ + s / c] i =
    ∫ t in (-r)..r, ∫ s in (-r)..r,
      W t s * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
        !₂[x₀ + t, y₀ + s / c] (EuclideanSpace.single i 1) := by
  intro r
  have h1 := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ
  have h2 := TauCeti.W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) ψ
  have hgrad_ae : ∀ᵐ p ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.gradient
        (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2) p i =
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single i 1) := by
    filter_upwards [h1] with p hp
    have hgp : TauCeti.W1p.gradient
        (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2) p =
        gradient (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p :=
      (congrFun (congrArg
        (fun f : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict Ω) ↦
          (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) h2) p).trans hp
    rw [hgp]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (gradient (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p) =
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p :=
      LinearIsometryEquiv.apply_symm_apply _ _
    have hinner : ⟪gradient (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p,
        EuclideanSpace.single i 1⟫_ℝ =
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single i 1) := by
      simp
    rw [← hinner, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> simp [dotProduct, EuclideanSpace.single]
  let W2D : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ W (p 0 - x₀) (c * (p 1 - y₀))
  have hW2D : Continuous W2D := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1' : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact hW.comp
      ((h0.sub continuous_const).prodMk (continuous_const.mul (h1'.sub continuous_const)))
  have hW_eval : ∀ t s : ℝ, W2D !₂[x₀ + t, y₀ + s / c] = W t s := fun t s ↦ by
    simp only [W2D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_sub_cancel_left, mul_div_cancel₀ s hc.ne']
  have hint_lhs : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        W2D p * TauCeti.W1p.gradient
          (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2) p i)
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    have hbdd := (isBounded_weylRect x₀ y₀ c n).isCompact_closure
    obtain ⟨M, hM⟩ := hbdd.exists_bound_of_continuousOn hW2D.continuousOn
    have hg := (Lp.memLp (TauCeti.W1p.gradient
      (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2))).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hsub) le_rfl)
    have hW_mem : MemLp W2D ⊤
        (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_top_of_bound hW2D.aestronglyMeasurable M
        (ae_restrict_of_forall_mem (weylRect x₀ y₀ c n).isOpen.measurableSet fun p hp ↦
          hM p (subset_closure hp))
    have : IsFiniteMeasure
        (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_weylRect x₀ y₀ c n).measure_lt_top⟩
    have hg_int : Integrable (TauCeti.W1p.gradient
        (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2))
        (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num))
    have hgi_mem : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.W1p.gradient
          (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2) p i)
        1 (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_one_iff_integrable.mpr ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg_int)
    exact hW_mem.integrable_mul hgi_mem
  have hint_rhs : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        W2D p * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single i 1))
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    have hcont_rhs : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
        W2D p * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single i 1) :=
      hW2D.mul ((ψ.contDiff.continuous_fderiv (by decide)).clm_apply continuous_const)
    exact (hcont_rhs.continuousOn.integrableOn_compact
      (isBounded_weylRect x₀ y₀ c n).isCompact_closure).mono_set subset_closure
  have hl := integral_weylRect_eq (x₀ := x₀) (y₀ := y₀) hc hn hint_lhs
  have hr_eq := integral_weylRect_eq (x₀ := x₀) (y₀ := y₀) hc hn hint_rhs
  simp_rw [hW_eval] at hl hr_eq
  have hae_rect : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      W2D p * TauCeti.W1p.gradient
        (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2) p i)
      =ᵐ[volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦
        W2D p * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single i 1) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub) hgrad_ae]
      with p hp
    rw [hp]
  have heq_set : ∫ p in weylRect x₀ y₀ c n,
      W2D p * TauCeti.W1p.gradient
        (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2) p i =
      ∫ p in weylRect x₀ y₀ c n,
        W2D p * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p (EuclideanSpace.single i 1) :=
    integral_congr_ae hae_rect
  rw [hl, hr_eq] at heq_set
  exact mul_left_cancel₀ (one_div_ne_zero hc.ne') heq_set

/-- Integration-by-parts identity for `I_n^{\cos}(\psi)` on smooth test functions
`\psi \in \mathcal{D}(\Omega, \mathbb{R})`, where the mixed second-order derivatives
`\partial_s\partial_t \widetilde{\psi} = \partial_t\partial_s \widetilde{\psi}` cancel
identically (`sec:appendix`, equations `(A.6)`--`(A.9)`). -/
theorem weylCosineResidual_ofTestFunction_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ k₁ k₂ lam : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂)
    {n : ℕ} (hn : 1 ≤ n)
    (hsub : weylRect x₀ y₀ (waveSpeed k₁ k₂ lam) n ≤ Ω)
    (ψ : 𝓓(Ω, ℝ)) :
    let c := waveSpeed k₁ k₂ lam
    let d := Real.sqrt ((lam - k₁) * (k₂ - lam))
    let r := 1 / Real.sqrt n
    weylCosineResidual x₀ y₀ k₁ k₂ lam n (testFunctionH10 Ω ψ) =
      (2 * Real.sqrt n * d) *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
            TauCeti.W1p.gradient
              (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2)
              !₂[x₀ + t, y₀ + s / c] 0) -
      (2 * Real.sqrt n * d / c) *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
            TauCeti.W1p.gradient
              (testFunctionH10 Ω ψ : TauCeti.W1p volume Ω 2)
              !₂[x₀ + t, y₀ + s / c] 1) := by
  intro c d r
  have hc : 0 < c := waveSpeed_pos h₁ h₂
  have hf := (contDiff_weylSmooth1D n).continuous
  rw [weylCosineResidual_def]
  dsimp only [c, d, r]
  rw [double_integral_testFunction_grad_eq hc hn hsub ψ
      (by fun_prop : Continuous (Function.uncurry fun t s ↦
        Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s)) 0,
    double_integral_testFunction_grad_eq hc hn hsub ψ
      (by fun_prop : Continuous (Function.uncurry fun t s ↦
        Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t)) 1,
    double_integral_testFunction_grad_eq hc hn hsub ψ
      (by fun_prop : Continuous (Function.uncurry fun t s ↦
        Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2))) 0,
    double_integral_testFunction_grad_eq hc hn hsub ψ
      (by fun_prop : Continuous (Function.uncurry fun t s ↦
        Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2))) 1]
  exact weylCosineResidual_smooth_eq h₁ h₂ hn (ψ.contDiff.of_le (by decide))

/-- Uniform Cauchy--Schwarz bound on `I_n^{\cos}(\psi)` for test functions
`\psi \in \mathcal{D}(\Omega, \mathbb{R})`. -/
theorem abs_weylCosineResidual_ofTestFunction_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ k₁ k₂ lam : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂)
    {n : ℕ} (hn : 1 ≤ n)
    (hsub : weylRect x₀ y₀ (waveSpeed k₁ k₂ lam) n ≤ Ω)
    (ψ : 𝓓(Ω, ℝ)) :
    let c := waveSpeed k₁ k₂ lam
    let d := Real.sqrt ((lam - k₁) * (k₂ - lam))
    |weylCosineResidual x₀ y₀ k₁ k₂ lam n (testFunctionH10 Ω ψ)| ≤
      (4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n) *
        h1SemiNorm (testFunctionH10 Ω ψ) := by
  intro c d
  let r := 1 / Real.sqrt n
  let u := testFunctionH10 Ω ψ
  have hc : 0 < c := waveSpeed_pos h₁ h₂
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hr_pos : 0 < r := by positivity
  have hr : 0 ≤ r := hr_pos.le
  obtain ⟨haesm, hsq⟩ := rescaled_aestronglyMeasurable_and_integrableOn_sq hc hn hsub u
  have hgi_aesm : ∀ i : Fin 2, AEStronglyMeasurable
      (Function.uncurry fun t s ↦
        TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i)
      (volume.restrict (Icc (-r) r ×ˢ Icc (-r) r)) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
      haesm
  have hgi_sq : ∀ i : Fin 2, IntegrableOn
      (fun q : ℝ × ℝ ↦
        (Function.uncurry (fun t s ↦
          TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i) q) ^ 2)
      (Icc (-r) r ×ˢ Icc (-r) r) volume := by
    intro i
    refine hsq.mono' ((hgi_aesm i).pow 2) (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    fin_cases i <;> dsimp [Function.uncurry]
    · linarith [sq_nonneg
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 1)]
    · linarith [sq_nonneg
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 0)]
  have hgrad_bound : ∀ i : Fin 2,
      Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r,
        TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i ^ 2) ≤
      Real.sqrt c * h1SemiNorm u := by
    intro i
    let S := Ioc (-r) r ×ˢ Ioc (-r) r
    let μ : Measure (ℝ × ℝ) := (volume.prod volume).restrict S
    have hS_sub : S ⊆ Icc (-r) r ×ˢ Icc (-r) r :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    let gi : ℝ × ℝ → ℝ := fun q ↦
      TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] i ^ 2
    let gsum : ℝ × ℝ → ℝ := fun q ↦
      TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 0 ^ 2 +
      TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 1 ^ 2
    have hgi_int : Integrable gi μ := by
      rw [Integrable]; dsimp only [μ]; rw [← Measure.volume_eq_prod]
      exact (hgi_sq i).mono_set hS_sub
    have hgsum_int : Integrable gsum μ := by
      rw [Integrable]; dsimp only [μ]; rw [← Measure.volume_eq_prod]
      exact hsq.mono_set hS_sub
    have hle : ∫ t in (-r)..r, ∫ s in (-r)..r,
        TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i ^ 2 ≤
        c * h1SemiNorm u ^ 2 := by
      have heq1 : ∫ t in (-r)..r, ∫ s in (-r)..r, gi (t, s) = ∫ q : ℝ × ℝ, gi q ∂μ := by
        rw [setIntegral_prod _ hgi_int]
        simp_rw [← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
      have heq2 : ∫ t in (-r)..r, ∫ s in (-r)..r, gsum (t, s) = ∫ q : ℝ × ℝ, gsum q ∂μ := by
        rw [setIntegral_prod _ hgsum_int]
        simp_rw [← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
      calc ∫ t in (-r)..r, ∫ s in (-r)..r,
              TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i ^ 2
          = ∫ q : ℝ × ℝ, gi q ∂μ := heq1
        _ ≤ ∫ q : ℝ × ℝ, gsum q ∂μ := by
            refine integral_mono hgi_int hgsum_int fun q ↦ ?_
            dsimp only [gi, gsum]
            fin_cases i <;> dsimp
            · linarith [sq_nonneg
                (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 1)]
            · linarith [sq_nonneg
                (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 0)]
        _ = ∫ t in (-r)..r, ∫ s in (-r)..r, gsum (t, s) := heq2.symm
        _ ≤ c * h1SemiNorm u ^ 2 := double_integral_gradient_sq_le hc hn hsub u
    calc Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i ^ 2)
        ≤ Real.sqrt (c * h1SemiNorm u ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt c * Real.sqrt (h1SemiNorm u ^ 2) := Real.sqrt_mul hc.le _
      _ = Real.sqrt c * h1SemiNorm u := by
          rw [Real.sqrt_sq (by rw [h1SemiNorm_def]; exact norm_nonneg _)]
  have hwt_bound :
      Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r,
        (Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2)) ^ 2) ≤ 2 / (n : ℝ) := by
    have hpt : ∀ t ∈ Ioc (-r) r, ∀ s ∈ Ioc (-r) r,
        (Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2)) ^ 2 ≤ 1 / (n : ℝ) := by
      intro t ht s hs
      have ht_abs : |t| ≤ r := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hs_abs : |s| ≤ r := abs_le.mpr ⟨hs.1.le, hs.2⟩
      have ht_sq : t ^ 2 ≤ 1 / (n : ℝ) := by
        calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          _ ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hr]; exact ht_abs)
          _ = 1 / (n : ℝ) := by dsimp only [r]; rw [one_div_pow, Real.sq_sqrt hn_pos.le]
      have hs_sq : s ^ 2 ≤ 1 / (n : ℝ) := by
        calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
          _ ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hr]; exact hs_abs)
          _ = 1 / (n : ℝ) := by dsimp only [r]; rw [one_div_pow, Real.sq_sqrt hn_pos.le]
      have hpoly0 : 0 ≤ 1 - (n : ℝ) * t ^ 2 := by
        have : (n : ℝ) * t ^ 2 ≤ 1 := by
          calc (n : ℝ) * t ^ 2 ≤ (n : ℝ) * (1 / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left ht_sq hn_pos.le
            _ = 1 := mul_one_div_cancel hn_pos.ne'
        linarith
      have hpoly1 : (1 - (n : ℝ) * t ^ 2) ^ 2 ≤ 1 := by
        have hle1 : 1 - (n : ℝ) * t ^ 2 ≤ 1 := by linarith [mul_nonneg hn_pos.le (sq_nonneg t)]
        nlinarith
      have hc1 : Real.cos (n * t) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have hc2 : Real.cos (n * s) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      calc (Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2)) ^ 2
          = Real.cos (n * t) ^ 2 * Real.cos (n * s) ^ 2 * s ^ 2 * (1 - (n : ℝ) * t ^ 2) ^ 2 := by
              ring
        _ ≤ 1 * 1 * (1 / (n : ℝ)) * 1 := by
              gcongr
        _ = 1 / (n : ℝ) := by ring
    have hint_le : ∫ t in (-r)..r, ∫ s in (-r)..r,
        (Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2)) ^ 2 ≤
        (2 / (n : ℝ)) ^ 2 := by
      have hinner_le : ∀ t ∈ Ioc (-r) r,
          ∫ s in (-r)..r,
            (Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2)) ^ 2 ≤
            (2 * r) * (1 / (n : ℝ)) := by
        intro t ht
        rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
        calc ∫ s in Ioc (-r) r,
                (Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2)) ^ 2
            ≤ ∫ _ in Ioc (-r) r, (1 / (n : ℝ)) := by
              refine setIntegral_mono_on
                ((by fun_prop : Continuous fun s : ℝ ↦
                  (Real.cos (n * t) * Real.cos (n * s) * s *
                    (1 - (n : ℝ) * t ^ 2)) ^ 2).continuousOn.integrableOn_Icc.mono_set
                  Ioc_subset_Icc_self)
                (integrableOn_const (by simp)) measurableSet_Ioc fun s hs ↦ hpt t ht s hs
          _ = (2 * r) * (1 / (n : ℝ)) := by
              simp [max_eq_left (by linarith : 0 ≤ r + r), hn_pos.ne']
              ring
      rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
      calc ∫ t in Ioc (-r) r, ∫ s in (-r)..r,
              (Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2)) ^ 2
          ≤ ∫ _ in Ioc (-r) r, (2 * r) * (1 / (n : ℝ)) := by
            refine setIntegral_mono_on
              (((by fun_prop : Continuous fun t : ℝ ↦ ∫ s in (-r)..r,
                (Real.cos (n * t) * Real.cos (n * s) * s *
                  (1 - (n : ℝ) * t ^ 2)) ^ 2).continuousOn.integrableOn_Icc).mono_set
                Ioc_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioc hinner_le
        _ = (2 * r) * ((2 * r) * (1 / (n : ℝ))) := by
            simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, subset_univ,
              inf_of_le_right, Real.volume_real_Ioc, sub_neg_eq_add,
              max_eq_left (by linarith : 0 ≤ r + r), smul_eq_mul]
            ring
        _ = (2 / (n : ℝ)) ^ 2 := by
            dsimp only [r]
            have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
            calc (2 * (1 / Real.sqrt n)) * ((2 * (1 / Real.sqrt n)) * (1 / (n : ℝ)))
                = 4 / (Real.sqrt n ^ 2 * (n : ℝ)) := by ring
              _ = (2 / (n : ℝ)) ^ 2 := by rw [hsq_n]; ring
    calc Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r,
            (Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2)) ^ 2)
        ≤ Real.sqrt ((2 / (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hint_le
      _ = 2 / (n : ℝ) := Real.sqrt_sq (by positivity)
  have hwt_bound_swap :
      Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r,
        (Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2)) ^ 2) ≤ 2 / (n : ℝ) := by
    have hswap : ∫ t in (-r)..r, ∫ s in (-r)..r,
        (Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2)) ^ 2 =
        ∫ s in (-r)..r, ∫ t in (-r)..r,
          (Real.cos (n * s) * Real.cos (n * t) * t * (1 - (n : ℝ) * s ^ 2)) ^ 2 := by
      have heq : (fun t s : ℝ ↦
          (Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2)) ^ 2) =
          fun t s ↦ (Real.cos (n * s) * Real.cos (n * t) * t * (1 - (n : ℝ) * s ^ 2)) ^ 2 := by
        funext t s; ring
      rw [intervalIntegral.integral_congr fun t _ ↦
        intervalIntegral.integral_congr fun s _ ↦ congrFun (congrFun heq t) s]
      exact intervalIntegral_swap (by linarith)
        (by fun_prop : Continuous (Function.uncurry fun t s : ℝ ↦
          (Real.cos (n * s) * Real.cos (n * t) * t * (1 - (n : ℝ) * s ^ 2)) ^ 2))
    rw [hswap]
    exact hwt_bound
  have hcs1 := abs_double_intervalIntegral_mul_le hr
    (by fun_prop : Continuous (Function.uncurry fun t s ↦
      Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2)))
    (hgi_aesm 0) (hgi_sq 0)
  have hcs2 := abs_double_intervalIntegral_mul_le hr
    (by fun_prop : Continuous (Function.uncurry fun t s ↦
      Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2)))
    (hgi_aesm 1) (hgi_sq 1)
  have hterm1 : |(2 * Real.sqrt n * d) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
          TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0)| ≤
      (4 * d * Real.sqrt c / Real.sqrt n) * h1SemiNorm u := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul hwt_bound (hgrad_bound 0)
      (Real.sqrt_nonneg _) (by positivity)
    calc (2 * Real.sqrt n * d) *
            |∫ t in (-r)..r, ∫ s in (-r)..r,
              Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
                TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0|
        ≤ (2 * Real.sqrt n * d) * ((2 / (n : ℝ)) * (Real.sqrt c * h1SemiNorm u)) :=
          mul_le_mul_of_nonneg_left (hcs1.trans hmul) (by positivity)
      _ = (4 * d * Real.sqrt c / Real.sqrt n) * h1SemiNorm u := by
          have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
          calc (2 * Real.sqrt n * d) * ((2 / (n : ℝ)) * (Real.sqrt c * h1SemiNorm u))
              = (4 * Real.sqrt n * d * Real.sqrt c / Real.sqrt n ^ 2) * h1SemiNorm u := by
                  rw [hsq_n]; ring
            _ = _ := by field_simp
  have hterm2 : |(2 * Real.sqrt n * d / c) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
          TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)| ≤
      (4 * d * Real.sqrt c * (1 / c) / Real.sqrt n) * h1SemiNorm u := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul hwt_bound_swap (hgrad_bound 1)
      (Real.sqrt_nonneg _) (by positivity)
    calc (2 * Real.sqrt n * d / c) *
            |∫ t in (-r)..r, ∫ s in (-r)..r,
              Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
                TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1|
        ≤ (2 * Real.sqrt n * d / c) * ((2 / (n : ℝ)) * (Real.sqrt c * h1SemiNorm u)) :=
          mul_le_mul_of_nonneg_left (hcs2.trans hmul) (by positivity)
      _ = (4 * d * Real.sqrt c * (1 / c) / Real.sqrt n) * h1SemiNorm u := by
          have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
          calc (2 * Real.sqrt n * d / c) * ((2 / (n : ℝ)) * (Real.sqrt c * h1SemiNorm u))
              = (4 * Real.sqrt n * d * Real.sqrt c / (c * Real.sqrt n ^ 2)) * h1SemiNorm u := by
                  rw [hsq_n]; ring
            _ = _ := by field_simp
  rw [weylCosineResidual_ofTestFunction_eq h₁ h₂ hn hsub ψ]
  dsimp only [c, d, r, u] at hterm1 hterm2 ⊢
  calc |(2 * Real.sqrt n * d) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
              TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0) -
        (2 * Real.sqrt n * d / c) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
              TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)|
      ≤ |(2 * Real.sqrt n * d) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            Real.cos (n * t) * Real.cos (n * s) * s * (1 - (n : ℝ) * t ^ 2) *
              TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0)| +
        |(2 * Real.sqrt n * d / c) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            Real.cos (n * t) * Real.cos (n * s) * t * (1 - (n : ℝ) * s ^ 2) *
              TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)| :=
        abs_sub _ _
    _ ≤ (4 * d * Real.sqrt c / Real.sqrt n) * h1SemiNorm u +
        (4 * d * Real.sqrt c * (1 / c) / Real.sqrt n) * h1SemiNorm u :=
        add_le_add hterm1 hterm2
    _ = (4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n) * h1SemiNorm u := by ring

private lemma continuous_weylRect_weighted_grad
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    (hsub : weylRect x₀ y₀ c n ≤ Ω)
    {W : ℝ → ℝ → ℝ} (hW : Continuous (Function.uncurry W)) (i : Fin 2) :
    let r := 1 / Real.sqrt n
    Continuous fun w : TauCeti.W1p volume Ω 2 ↦
      ∫ t in (-r)..r, ∫ s in (-r)..r,
        W t s * TauCeti.W1p.gradient w !₂[x₀ + t, y₀ + s / c] i := by
  intro r
  let W2D : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ W (p 0 - x₀) (c * (p 1 - y₀))
  have hW2D : Continuous W2D := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1' : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact hW.comp
      ((h0.sub continuous_const).prodMk (continuous_const.mul (h1'.sub continuous_const)))
  have hW_eval : ∀ t s : ℝ, W2D !₂[x₀ + t, y₀ + s / c] = W t s := fun t s ↦ by
    simp only [W2D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_sub_cancel_left, mul_div_cancel₀ s hc.ne']
  obtain ⟨M, hM⟩ := (isBounded_weylRect x₀ y₀ c n).isCompact_closure.exists_bound_of_continuousOn
    hW2D.continuousOn
  have hM_nonneg : 0 ≤ M := by
    have h0mem : !₂[x₀, y₀] ∈ closure (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) := by
      apply subset_closure
      rw [SetLike.mem_coe, mem_weylRect_iff]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor <;> constructor <;> linarith [show 0 < 1 / Real.sqrt n by positivity,
        show 0 < 1 / (c * Real.sqrt n) by positivity]
    exact le_trans (norm_nonneg _) (hM !₂[x₀, y₀] h0mem)
  have hint_w : ∀ w : TauCeti.W1p volume Ω 2, IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ W2D p * TauCeti.W1p.gradient w p i)
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    intro w
    have hg := (Lp.memLp (TauCeti.W1p.gradient w)).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hsub) le_rfl)
    have hWm : MemLp W2D ⊤
        (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_top_of_bound hW2D.aestronglyMeasurable M
        (ae_restrict_of_forall_mem (weylRect x₀ y₀ c n).isOpen.measurableSet fun p hp ↦
          hM p (subset_closure hp))
    have : IsFiniteMeasure
        (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_weylRect x₀ y₀ c n).measure_lt_top⟩
    have hg_int : Integrable (TauCeti.W1p.gradient w)
        (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num))
    have hgi : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.W1p.gradient w p i) 1
        (volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))) :=
      memLp_one_iff_integrable.mpr ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg_int)
    exact hWm.integrable_mul hgi
  have heq_w : ∀ w : TauCeti.W1p volume Ω 2,
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        W t s * TauCeti.W1p.gradient w !₂[x₀ + t, y₀ + s / c] i) =
      c * ∫ p in weylRect x₀ y₀ c n, W2D p * TauCeti.W1p.gradient w p i := by
    intro w
    have hcov := integral_weylRect_eq (x₀ := x₀) (y₀ := y₀) hc hn (hint_w w)
    simp_rw [hW_eval] at hcov
    rw [hcov, one_div, mul_inv_cancel_left₀ hc.ne']
  let L : TauCeti.W1p volume Ω 2 →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦
        ∫ t in (-r)..r, ∫ s in (-r)..r,
          W t s * TauCeti.W1p.gradient w !₂[x₀ + t, y₀ + s / c] i
      map_add' := fun u v ↦ by
        rw [heq_w (u + v), heq_w u, heq_w v, ← mul_add]
        congr 1
        have hadd_ae : (fun p : EuclideanSpace ℝ (Fin 2) ↦
            W2D p * TauCeti.W1p.gradient (u + v) p i)
            =ᵐ[volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))]
            fun p ↦ W2D p * TauCeti.W1p.gradient u p i + W2D p * TauCeti.W1p.gradient v p i := by
          have hg_add := TauCeti.W1p.gradient_add u v
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub)
            (Lp.coeFn_add (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v))] with p hp
          have hpi : TauCeti.W1p.gradient (u + v) p =
              TauCeti.W1p.gradient u p + TauCeti.W1p.gradient v p := by
            rw [hg_add]; exact hp
          rw [hpi, PiLp.add_apply, mul_add]
        rw [integral_congr_ae hadd_ae, integral_add (hint_w u) (hint_w v)]
      map_smul' := fun a u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [heq_w (a • u), heq_w u]
        have hsmul_ae : (fun p : EuclideanSpace ℝ (Fin 2) ↦
            W2D p * TauCeti.W1p.gradient (a • u) p i)
            =ᵐ[volume.restrict (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))]
            fun p ↦ a * (W2D p * TauCeti.W1p.gradient u p i) := by
          have hg_smul : TauCeti.W1p.gradient (a • u) = a • TauCeti.W1p.gradient u := by
            rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub)
            (Lp.coeFn_smul a (TauCeti.W1p.gradient u))] with p hp
          have hpi : TauCeti.W1p.gradient (a • u) p = a • TauCeti.W1p.gradient u p := by
            rw [hg_smul]; exact hp
          rw [hpi, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [integral_congr_ae hsmul_ae, integral_const_mul]
        ring }
  let B₀ : ℝ :=
    c * ((M ^ 2 * (volume (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))).toReal + 1) / 2)
  have hB₀_nonneg : 0 ≤ B₀ := by positivity
  have hunit_bound : ∀ z : TauCeti.W1p volume Ω 2, ‖z‖ ≤ 1 → ‖L z‖ ≤ B₀ := by
    intro z hz
    have hLz : L z = c * ∫ p in weylRect x₀ y₀ c n, W2D p * TauCeti.W1p.gradient z p i :=
      heq_w z
    rw [hLz, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have hfin : volume (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
      (isBounded_weylRect x₀ y₀ c n).measure_lt_top
    have hgrad_rect : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ‖TauCeti.W1p.gradient z p‖ ^ 2)
        (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume :=
      IntegrableOn.mono_set (integrableOn_norm_gradient_sq z)
        (SetLike.coe_subset_coe.mpr hsub)
    have hdom : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (M ^ 2 + ‖TauCeti.W1p.gradient z p‖ ^ 2) / 2)
        (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))) volume :=
      ((integrableOn_const (hs := hfin.ne) (C := M ^ 2)).add hgrad_rect).div_const 2
    have h1 : |∫ p in weylRect x₀ y₀ c n, W2D p * TauCeti.W1p.gradient z p i| ≤
        ∫ p in weylRect x₀ y₀ c n, (M ^ 2 + ‖TauCeti.W1p.gradient z p‖ ^ 2) / 2 := by
      calc |∫ p in weylRect x₀ y₀ c n, W2D p * TauCeti.W1p.gradient z p i|
          ≤ ∫ p in weylRect x₀ y₀ c n, |W2D p * TauCeti.W1p.gradient z p i| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p in weylRect x₀ y₀ c n, (M ^ 2 + ‖TauCeti.W1p.gradient z p‖ ^ 2) / 2 := by
            refine setIntegral_mono_on (hint_w z).abs hdom
              (weylRect x₀ y₀ c n).isOpen.measurableSet fun p hp ↦ ?_
            rw [abs_mul]
            have hWp : |W2D p| ≤ M := hM p (subset_closure hp)
            have hgp : |TauCeti.W1p.gradient z p i| ≤ ‖TauCeti.W1p.gradient z p‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient z p) i
            have hsq1 : |W2D p| ^ 2 ≤ M ^ 2 :=
              sq_le_sq.mpr (by simpa [abs_of_nonneg hM_nonneg] using hWp)
            have hsq2 : |TauCeti.W1p.gradient z p i| ^ 2 ≤ ‖TauCeti.W1p.gradient z p‖ ^ 2 :=
              sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hgp)
            nlinarith [sq_nonneg (|W2D p| - |TauCeti.W1p.gradient z p i|)]
    have h2 : ∫ p in weylRect x₀ y₀ c n, (M ^ 2 + ‖TauCeti.W1p.gradient z p‖ ^ 2) / 2 ≤
        (M ^ 2 * (volume (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))).toReal + 1) /
          2 := by
      rw [integral_div, integral_add (integrableOn_const (hs := hfin.ne) (C := M ^ 2)) hgrad_rect]
      have hc_int : ∫ _ in (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))), M ^ 2 =
          M ^ 2 * (volume (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
        simp [Measure.real, mul_comm]
      have hg_int : ∫ p in (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))),
          ‖TauCeti.W1p.gradient z p‖ ^ 2 ≤ 1 := by
        calc ∫ p in (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))),
                ‖TauCeti.W1p.gradient z p‖ ^ 2
            ≤ ∫ p in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖TauCeti.W1p.gradient z p‖ ^ 2 :=
              setIntegral_mono_set (integrableOn_norm_gradient_sq z)
                (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (Eventually.of_forall fun _ hp ↦ SetLike.coe_subset_coe.mpr hsub hp)
          _ = ‖TauCeti.W1p.gradient z‖ ^ 2 :=
              TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq z
          _ ≤ ‖z‖ ^ 2 := sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
              exact TauCeti.W1p.norm_gradient_le z)
          _ ≤ 1 ^ 2 := sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_one]; exact hz)
          _ = 1 := one_pow 2
      rw [hc_int]
      linarith
    exact h1.trans h2
  have hbound : ∃ C : ℝ, ∀ w : TauCeti.W1p volume Ω 2, ‖L w‖ ≤ C * ‖w‖ := by
    refine ⟨B₀, fun w ↦ ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hz_norm : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have h1 := hunit_bound (‖w‖⁻¹ • w) hz_norm
      rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_le_iff₀ hpos, mul_comm] at h1
      exact h1
  exact (L.mkContinuousOfExistsBound hbound).continuous

/-- Uniform Cauchy--Schwarz bound on `I_n^{\cos}(\psi)` for all `\psi \in W^{1,2}_0(\Omega)`,
obtained by density from `abs_weylCosineResidual_ofTestFunction_le` via
`TauCeti.w1p0Submodule_subset_of_isClosed`. -/
theorem abs_weylCosineResidual_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x₀ y₀ k₁ k₂ lam : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂)
    {n : ℕ} (hn : 1 ≤ n)
    (hsub : weylRect x₀ y₀ (waveSpeed k₁ k₂ lam) n ≤ Ω)
    (ψ : TauCeti.W1p0 volume Ω 2) :
    let c := waveSpeed k₁ k₂ lam
    let d := Real.sqrt ((lam - k₁) * (k₂ - lam))
    |weylCosineResidual x₀ y₀ k₁ k₂ lam n ψ| ≤
      (4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n) * h1SemiNorm ψ := by
  intro c d
  let r := 1 / Real.sqrt n
  let B := 4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n
  have hc : 0 < c := waveSpeed_pos h₁ h₂
  have hf := (contDiff_weylSmooth1D n).continuous
  let F : TauCeti.W1p volume Ω 2 → ℝ := fun w ↦
    -(Real.sqrt n * d) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
          TauCeti.W1p.gradient w !₂[x₀ + t, y₀ + s / c] 0) +
    (Real.sqrt n * d / c) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
          TauCeti.W1p.gradient w !₂[x₀ + t, y₀ + s / c] 1)
  have hF_cont : Continuous F := by
    have h1 := continuous_weylRect_weighted_grad (x₀ := x₀) (y₀ := y₀) hc hn hsub
      (by fun_prop : Continuous (Function.uncurry fun t s ↦
        Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s)) 0
    have h2 := continuous_weylRect_weighted_grad (x₀ := x₀) (y₀ := y₀) hc hn hsub
      (by fun_prop : Continuous (Function.uncurry fun t s ↦
        Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t)) 1
    dsimp only [r] at h1 h2
    exact (continuous_const.mul h1).add (continuous_const.mul h2)
  have hgrad_cont : Continuous fun w : TauCeti.W1p volume Ω 2 ↦
      B * ‖TauCeti.W1p.gradient w‖ := by
    have heq_g : (fun w : TauCeti.W1p volume Ω 2 ↦ B * ‖TauCeti.W1p.gradient w‖) =
        fun w ↦ B * ‖TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) w‖ := by
      funext w; rw [TauCeti.W1p.gradientL_apply]
    rw [heq_g]
    exact continuous_const.mul
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.norm
  have hclosed : IsClosed
      {w : TauCeti.W1p volume Ω 2 | |F w| ≤ B * ‖TauCeti.W1p.gradient w‖} :=
    isClosed_le hF_cont.abs hgrad_cont
  rw [weylCosineResidual_def, h1SemiNorm_def]
  exact TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ by
    have h := abs_weylCosineResidual_ofTestFunction_le h₁ h₂ hn hsub φ
    rw [weylCosineResidual_def, h1SemiNorm_def] at h
    exact h) ψ.2

/-- **Property b) in dual form (`sec:proof` and `sec:appendix`)**:
`\|(\mathcal{A} - \lambda \mathcal{L}) u_n\|_{H^{-1}(\Omega)} \to 0` as `n \to \infty`
whenever `K` equals `\mathrm{diag}(\overline{k}_1, \overline{k}_2)` a.e. on an open
neighborhood `S \subseteq \Omega` of `(x_0, y_0)` and
`\lambda \in (\overline{k}_1, \overline{k}_2)`. -/
theorem tendsto_anisotropicOp_sub_smul_laplacianOp_weylSeqH10
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ lam x₀ y₀ : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂)
    (hS_sub : S ≤ Ω)
    (hp₀ : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hκ₁ : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂ : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂) :
    let c := waveSpeed k₁ k₂ lam
    Tendsto
      (fun n : ℕ ↦
        anisotropicOp hcoeff (weylSeqH10 Ω x₀ y₀ c n) -
          lam • laplacianOp hΩ (weylSeqH10 Ω x₀ y₀ c n))
      atTop (𝓝 0) := by
  intro c
  let d := Real.sqrt ((lam - k₁) * (k₂ - lam))
  let C₀ := 8 * d * Real.sqrt c * (1 + 1 / c)
  have hc : 0 < c := waveSpeed_pos h₁ h₂
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hC₀ : 0 ≤ C₀ := by positivity
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      ‖anisotropicOp hcoeff (weylSeqH10 Ω x₀ y₀ c n) -
        lam • laplacianOp hΩ (weylSeqH10 Ω x₀ y₀ c n)‖ ≤
        C₀ / Real.sqrt n := by
    filter_upwards [eventually_ge_atTop 1, eventually_weylRect_le_of_mem hc hp₀] with n hn hsubS
    have hsubΩ : weylRect x₀ y₀ c n ≤ Ω := hsubS.trans hS_sub
    refine norm_le_of_forall_h1SemiNorm_le_one _ (by positivity) fun ψ hψ ↦ ?_
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [anisotropicOp_sub_smul_laplacianOp_weylSeqH10_eq
      hΩ hS_sub hcoeff h₁ h₂ hκ₁ hκ₂ hn hsubS ψ]
    have hsin := abs_weylSineResidual_le h₁ h₂ hn hsubΩ ψ
    have hcos := abs_weylCosineResidual_le h₁ h₂ hn hsubΩ ψ
    dsimp only [c, d] at hsin hcos ⊢
    have hB_nonneg : 0 ≤ 4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n := by positivity
    calc |weylSineResidual x₀ y₀ k₁ k₂ lam n ψ + weylCosineResidual x₀ y₀ k₁ k₂ lam n ψ|
        ≤ |weylSineResidual x₀ y₀ k₁ k₂ lam n ψ| + |weylCosineResidual x₀ y₀ k₁ k₂ lam n ψ| :=
          abs_add_le _ _
      _ ≤ (4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n) * h1SemiNorm ψ +
          (4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n) * h1SemiNorm ψ :=
          add_le_add hsin hcos
      _ ≤ (4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n) * 1 +
          (4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hψ hB_nonneg)
            (mul_le_mul_of_nonneg_left hψ hB_nonneg)
      _ = C₀ / Real.sqrt n := by dsimp only [C₀]; ring
  have htend0 : Tendsto (fun n : ℕ ↦ C₀ / Real.sqrt n) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev htend0

private lemma mem_spectrum_of_weyl_helper
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    (lam : ℝ) (u : ℕ → TauCeti.W1p0 volume Ω 2)
    (hex : ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, β ≤ h1SemiNorm (u n))
    (hres : Tendsto (fun n ↦ anisotropicOp hcoeff (u n) - lam • laplacianOp hΩ (u n))
      atTop (𝓝 0)) :
    lam ∈ spectrum ℝ (preconditionedOp hΩ hcoeff) :=
  mem_spectrum_preconditionedOp_of_weylSequence hΩ hcoeff lam u
    hex.choose_spec.1 hex.choose_spec.2 hres

/-- Open interval spectral inclusion `(k_1, k_2) \subseteq \mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})`
via the Weyl singular sequence `weylSeqH10`. -/
theorem mem_spectrum_preconditionedOp_of_weylSeqH10
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ x₀ y₀ : ℝ}
    (hS : S ≤ Ω)
    (hp₀ : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hκ₁ : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂ : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂) :
    Ioo k₁ k₂ ⊆ spectrum ℝ (preconditionedOp hΩ hcoeff) := by
  intro lam ⟨h₁, h₂⟩
  exact mem_spectrum_of_weyl_helper hΩ hcoeff lam _
    (eventually_h1SemiNorm_ge_weylSeqH10 (Ω := Ω) (waveSpeed_pos h₁ h₂)
      (SetLike.coe_subset_coe.mpr hS hp₀))
    (tendsto_anisotropicOp_sub_smul_laplacianOp_weylSeqH10 hΩ hcoeff h₁ h₂ hS hp₀ hκ₁ hκ₂)

end Papers.arxiv_2607_08433
