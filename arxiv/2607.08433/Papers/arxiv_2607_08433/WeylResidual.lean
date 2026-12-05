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

public import Papers.arxiv_2607_08433.LocalWave
public import Papers.arxiv_2607_08433.WeylRescaling

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Residual Splitting and Sine-Residual Decay `|I_n^{\sin}(\psi)| \to 0`

This module formalizes Steps 2 and 3(a) of Section 3 (`sec:proof` and `sec:appendix`) of
`arXiv:2607.08433`:

* Splitting `\langle (\mathcal{A} - \lambda \mathcal{L}) u_n, \psi \rangle =`
  `I_n^{\sin}(\psi) + I_n^{\cos}(\psi)` (`weylSineResidual` and `weylCosineResidual`) when
  `\kappa_1 = \overline{k}_1` and `\kappa_2 = \overline{k}_2` on `S \le \Omega` and
  `\Sigma_n \le S`;
* Establishing the uniform Cauchy--Schwarz bound
  `|I_n^{\sin}(\psi)| \le \frac{4 d \sqrt{c} (1 + 1/c)}{\sqrt{n}} |\psi|_{H^1(\Omega)}`.

## Main declarations

* `Papers.arxiv_2607_08433.weylSineResidual`: the oscillatory sine residual `I_n^{\sin}(\psi)`.
* `Papers.arxiv_2607_08433.weylCosineResidual`: the oscillatory cosine residual
  `I_n^{\cos}(\psi)`.
* `Papers.arxiv_2607_08433.anisotropicOp_sub_smul_laplacianOp_weylSeqH10_eq`: exact
  decomposition `\langle (\mathcal{A} - \lambda \mathcal{L}) u_n, \psi \rangle =`
  `I_n^{\sin}(\psi) + I_n^{\cos}(\psi)`.
* `Papers.arxiv_2607_08433.abs_weylSineResidual_le`: uniform `O(n^{-1/2})` Cauchy--Schwarz
  bound on `I_n^{\sin}(\psi)`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Equations `\eqref{eq:con:Weyl}`, `\eqref{eq:con:Weyl:In}` (lines 311--321, 402--508) and
  Subsection `sec:appendix` (lines 714--860).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix Real Topology

attribute [local irreducible] laplacianOp

/-- The sine-part residual `I_n^{\sin}(\psi)` in Section 3 (`sec:proof` and `sec:appendix`). -/
def weylSineResidual {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (x₀ y₀ k₁ k₂ lam : ℝ) (n : ℕ) (ψ : TauCeti.W1p0 volume Ω 2) : ℝ :=
  let c := waveSpeed k₁ k₂ lam;
  let d := Real.sqrt ((lam - k₁) * (k₂ - lam));
  let r := 1 / Real.sqrt n;
  2 * Real.sqrt n * d *
    (∫ t in (-r)..r, ∫ s in (-r)..r,
      t * Real.sin (n * t) * weylSmooth1D n s *
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0) -
  (2 * Real.sqrt n * d / c) *
    (∫ t in (-r)..r, ∫ s in (-r)..r,
      s * Real.sin (n * s) * weylSmooth1D n t *
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)

theorem weylSineResidual_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (x₀ y₀ k₁ k₂ lam : ℝ) (n : ℕ) (ψ : TauCeti.W1p0 volume Ω 2) :
    weylSineResidual x₀ y₀ k₁ k₂ lam n ψ =
      (let c := waveSpeed k₁ k₂ lam;
      let d := Real.sqrt ((lam - k₁) * (k₂ - lam));
      let r := 1 / Real.sqrt n;
      2 * Real.sqrt n * d *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          t * Real.sin (n * t) * weylSmooth1D n s *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0) -
      (2 * Real.sqrt n * d / c) *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          s * Real.sin (n * s) * weylSmooth1D n t *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)) := rfl

/-- The cosine-part residual `I_n^{\cos}(\psi)` in Section 3 (`sec:proof` and `sec:appendix`). -/
def weylCosineResidual {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (x₀ y₀ k₁ k₂ lam : ℝ) (n : ℕ) (ψ : TauCeti.W1p0 volume Ω 2) : ℝ :=
  let c := waveSpeed k₁ k₂ lam;
  let d := Real.sqrt ((lam - k₁) * (k₂ - lam));
  let r := 1 / Real.sqrt n;
  -(Real.sqrt n * d) *
    (∫ t in (-r)..r, ∫ s in (-r)..r,
      Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0) +
  (Real.sqrt n * d / c) *
    (∫ t in (-r)..r, ∫ s in (-r)..r,
      Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)

theorem weylCosineResidual_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (x₀ y₀ k₁ k₂ lam : ℝ) (n : ℕ) (ψ : TauCeti.W1p0 volume Ω 2) :
    weylCosineResidual x₀ y₀ k₁ k₂ lam n ψ =
      (let c := waveSpeed k₁ k₂ lam;
      let d := Real.sqrt ((lam - k₁) * (k₂ - lam));
      let r := 1 / Real.sqrt n;
      -(Real.sqrt n * d) *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0) +
      (Real.sqrt n * d / c) *
        (∫ t in (-r)..r, ∫ s in (-r)..r,
          Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)) := rfl

private lemma waveSpeed_mul_coupling {k₁ k₂ lam : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂) :
    waveSpeed k₁ k₂ lam * Real.sqrt ((lam - k₁) * (k₂ - lam)) = lam - k₁ := by
  have h1 : 0 ≤ (lam - k₁) / (k₂ - lam) := div_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₂.le)
  rw [waveSpeed_def, ← Real.sqrt_mul h1]
  have hsq : ((lam - k₁) / (k₂ - lam)) * ((lam - k₁) * (k₂ - lam)) = (lam - k₁) ^ 2 := by
    field_simp
  rw [hsq, Real.sqrt_sq (sub_nonneg.mpr h₁.le)]

private lemma coupling_div_waveSpeed {k₁ k₂ lam : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂) :
    Real.sqrt ((lam - k₁) * (k₂ - lam)) / waveSpeed k₁ k₂ lam = k₂ - lam := by
  have h1 : 0 ≤ (lam - k₁) * (k₂ - lam) := mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₂.le)
  rw [waveSpeed_def, ← Real.sqrt_div h1]
  have hsq : ((lam - k₁) * (k₂ - lam)) / ((lam - k₁) / (k₂ - lam)) = (k₂ - lam) ^ 2 := by
    field_simp
  rw [hsq, Real.sqrt_sq (sub_nonneg.mpr h₂.le)]

private lemma anisotropicOp_of_gradient_eq_rect
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))} (hS : S ≤ Ω)
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ x₀ y₀ c : ℝ}
    (hκ₁_eq : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂_eq : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂)
    {n : ℕ} (hsub_S : weylRect x₀ y₀ c n ≤ S)
    (u ψ : TauCeti.W1p0 volume Ω 2)
    (hu_grad : TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))).indicator fun q ↦
        !₂[weylSmooth2DDx x₀ y₀ c n q, weylSmooth2DDy x₀ y₀ c n q]) :
    anisotropicOp hcoeff u ψ =
      ∫ p in weylRect x₀ y₀ c n,
        (k₁ * (weylSmooth2DDx x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0) +
          k₂ * (weylSmooth2DDy x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1)) := by
  have hsub_Ω : weylRect x₀ y₀ c n ≤ Ω := hsub_S.trans hS
  rw [anisotropicOp_apply_eq_setIntegral]
  have hae : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      κ₁ p * (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) p 0 *
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0) +
      κ₂ p * (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) p 1 *
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))).indicator fun p ↦
        k₁ * (weylSmooth2DDx x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0) +
          k₂ * (weylSmooth2DDy x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1) := by
    have hκ₁_ae := (ae_restrict_iff' S.isOpen.measurableSet).mp hκ₁_eq
    have hκ₂_ae := (ae_restrict_iff' S.isOpen.measurableSet).mp hκ₂_eq
    filter_upwards [hu_grad, ae_restrict_of_ae hκ₁_ae, ae_restrict_of_ae hκ₂_ae] with
      p hp hk1 hk2
    rw [hp]
    by_cases hmem : p ∈ (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))
    · have hmemS : p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
        SetLike.coe_subset_coe.mpr hsub_S hmem
      simp [indicator_of_mem hmem, hk1 hmemS, hk2 hmemS]
    · simp [indicator_of_notMem hmem]
  rw [integral_congr_ae hae,
    setIntegral_indicator (weylRect x₀ y₀ c n).isOpen.measurableSet,
    inter_eq_right.mpr (SetLike.coe_subset_coe.mpr hsub_Ω)]

private lemma laplacianOp_of_gradient_eq_rect
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {x₀ y₀ c : ℝ} {n : ℕ}
    (hsub_Ω : weylRect x₀ y₀ c n ≤ Ω)
    (u ψ : TauCeti.W1p0 volume Ω 2)
    (hu_grad : TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))).indicator fun q ↦
        !₂[weylSmooth2DDx x₀ y₀ c n q, weylSmooth2DDy x₀ y₀ c n q]) :
    laplacianOp hΩ u ψ =
      ∫ p in weylRect x₀ y₀ c n,
        (weylSmooth2DDx x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0 +
          weylSmooth2DDy x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1) := by
  have h0 := laplacianOp_apply_eq_setIntegral hΩ u ψ
  have hae : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) p,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))).indicator fun p ↦
        weylSmooth2DDx x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0 +
          weylSmooth2DDy x₀ y₀ c n p *
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1 := by
    filter_upwards [hu_grad] with p hp
    rw [hp]
    by_cases hmem : p ∈ (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2)))
    · simp [indicator_of_mem hmem, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    · simp [indicator_of_notMem hmem]
  calc laplacianOp hΩ u ψ
      = ∫ x in Ω, ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) x⟫_ℝ := h0
    _ = ∫ x in Ω, (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun p ↦
          weylSmooth2DDx x₀ y₀ c n p *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0 +
            weylSmooth2DDy x₀ y₀ c n p *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1) x :=
        integral_congr_ae hae
    _ = ∫ p in weylRect x₀ y₀ c n,
          (weylSmooth2DDx x₀ y₀ c n p *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 0 +
            weylSmooth2DDy x₀ y₀ c n p *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) p 1) := by
        rw [setIntegral_indicator (weylRect x₀ y₀ c n).isOpen.measurableSet,
          inter_eq_right.mpr (SetLike.coe_subset_coe.mpr hsub_Ω)]

private lemma anisotropicOp_sub_smul_laplacianOp_of_params_eq
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (hS : S ≤ Ω)
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ lam x₀ y₀ c d : ℝ} (hc : 0 < c)
    (hcd : c * d = lam - k₁) (hdc : d / c = k₂ - lam)
    (hκ₁_eq : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂_eq : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂)
    {n : ℕ} (hn : 1 ≤ n)
    (hsub_S : weylRect x₀ y₀ c n ≤ S)
    (u ψ : TauCeti.W1p0 volume Ω 2)
    (hu_grad : TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (weylRect x₀ y₀ c n : Set (EuclideanSpace ℝ (Fin 2))).indicator fun q ↦
        !₂[weylSmooth2DDx x₀ y₀ c n q, weylSmooth2DDy x₀ y₀ c n q]) :
    let r := 1 / Real.sqrt n
    anisotropicOp hcoeff u ψ - lam * laplacianOp hΩ u ψ =
      (2 * Real.sqrt n * d *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            t * Real.sin (n * t) * weylSmooth1D n s *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0) -
        (2 * Real.sqrt n * d / c) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            s * Real.sin (n * s) * weylSmooth1D n t *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)) +
      (-(Real.sqrt n * d) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            Real.cos (n * t) * (1 - (n : ℝ) * t ^ 2) * weylSmooth1D n s *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0) +
        (Real.sqrt n * d / c) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            Real.cos (n * s) * (1 - (n : ℝ) * s ^ 2) * weylSmooth1D n t *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)) :=
  (congrArg₂ (fun a b ↦ a - lam * b)
    (anisotropicOp_of_gradient_eq_rect hS hcoeff hκ₁_eq hκ₂_eq hsub_S u ψ hu_grad)
    (laplacianOp_of_gradient_eq_rect hΩ (hsub_S.trans hS) u ψ hu_grad)).trans
    (rect_sub_smul_integral_eq_rescaled hc hcd hdc hn (hsub_S.trans hS) ψ)

private lemma anisotropicOp_sub_smul_laplacianOp_of_gradient_eq
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (hS : S ≤ Ω)
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ lam x₀ y₀ : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂)
    (hκ₁_eq : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂_eq : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂)
    {n : ℕ} (hn : 1 ≤ n)
    (hsub_S : weylRect x₀ y₀ (waveSpeed k₁ k₂ lam) n ≤ S)
    (u ψ : TauCeti.W1p0 volume Ω 2)
    (hu_grad : TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      (weylRect x₀ y₀ (waveSpeed k₁ k₂ lam) n : Set (EuclideanSpace ℝ (Fin 2))).indicator fun q ↦
        !₂[weylSmooth2DDx x₀ y₀ (waveSpeed k₁ k₂ lam) n q,
          weylSmooth2DDy x₀ y₀ (waveSpeed k₁ k₂ lam) n q]) :
    anisotropicOp hcoeff u ψ - lam * laplacianOp hΩ u ψ =
      weylSineResidual x₀ y₀ k₁ k₂ lam n ψ + weylCosineResidual x₀ y₀ k₁ k₂ lam n ψ :=
  anisotropicOp_sub_smul_laplacianOp_of_params_eq hΩ hS hcoeff
    (waveSpeed_pos h₁ h₂) (waveSpeed_mul_coupling h₁ h₂) (coupling_div_waveSpeed h₁ h₂)
    hκ₁_eq hκ₂_eq hn hsub_S u ψ hu_grad

/-- Exact decomposition
`\langle (\mathcal{A} - \lambda \mathcal{L}) u_n, \psi \rangle =`
`I_n^{\sin}(\psi) + I_n^{\cos}(\psi)` whenever `\kappa_1 = \overline{k}_1` and
`\kappa_2 = \overline{k}_2` a.e. on `S \le \Omega` and `\Sigma_n \le S`. -/
theorem anisotropicOp_sub_smul_laplacianOp_weylSeqH10_eq
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (hS : S ≤ Ω)
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (diagTensor κ₁ κ₂ x) 0 0) ⊤
      (volume.restrict Ω))
    {k₁ k₂ lam x₀ y₀ : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂)
    (hκ₁_eq : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂_eq : ∀ᵐ p ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂)
    {n : ℕ} (hn : 1 ≤ n)
    (hsub_S : weylRect x₀ y₀ (waveSpeed k₁ k₂ lam) n ≤ S)
    (ψ : TauCeti.W1p0 volume Ω 2) :
    anisotropicOp hcoeff (weylSeqH10 Ω x₀ y₀ (waveSpeed k₁ k₂ lam) n) ψ -
      lam * laplacianOp hΩ (weylSeqH10 Ω x₀ y₀ (waveSpeed k₁ k₂ lam) n) ψ =
      weylSineResidual x₀ y₀ k₁ k₂ lam n ψ + weylCosineResidual x₀ y₀ k₁ k₂ lam n ψ :=
  anisotropicOp_sub_smul_laplacianOp_of_gradient_eq hΩ hS hcoeff h₁ h₂ hκ₁_eq hκ₂_eq hn hsub_S
    (weylSeqH10 Ω x₀ y₀ (waveSpeed k₁ k₂ lam) n) ψ
    (gradient_weylSeqH10_ae (waveSpeed_pos h₁ h₂) hn (hsub_S.trans hS))

/-- Uniform Cauchy--Schwarz bound on `I_n^{\sin}(\psi)`:
`|I_n^{\sin}(\psi)| \le \frac{4 d \sqrt{c} (1 + 1/c)}{\sqrt{n}} |\psi|_{H^1(\Omega)}`. -/
theorem abs_weylSineResidual_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {k₁ k₂ lam x₀ y₀ : ℝ} (h₁ : k₁ < lam) (h₂ : lam < k₂)
    {n : ℕ} (hn : 1 ≤ n)
    (hsub : weylRect x₀ y₀ (waveSpeed k₁ k₂ lam) n ≤ Ω)
    (ψ : TauCeti.W1p0 volume Ω 2) :
    let c := waveSpeed k₁ k₂ lam
    let d := Real.sqrt ((lam - k₁) * (k₂ - lam))
    |weylSineResidual x₀ y₀ k₁ k₂ lam n ψ| ≤
      (4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n) * h1SemiNorm ψ := by
  intro c d
  let r := 1 / Real.sqrt n
  have hc : 0 < c := waveSpeed_pos h₁ h₂
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hr : 0 ≤ r := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  obtain ⟨haesm, hsq⟩ := rescaled_aestronglyMeasurable_and_integrableOn_sq hc hn hsub ψ
  have hgi_aesm : ∀ i : Fin 2, AEStronglyMeasurable
      (Function.uncurry fun t s ↦
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i)
      (volume.restrict (Icc (-r) r ×ˢ Icc (-r) r)) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable haesm
  have hgi_sq : ∀ i : Fin 2, IntegrableOn
      (fun q : ℝ × ℝ ↦
        (Function.uncurry (fun t s ↦
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i) q) ^ 2)
      (Icc (-r) r ×ˢ Icc (-r) r) volume := by
    intro i
    refine hsq.mono' ((hgi_aesm i).pow 2) (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    fin_cases i <;> dsimp [Function.uncurry]
    · linarith [sq_nonneg
        (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 1)]
    · linarith [sq_nonneg
        (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 0)]
  have hgrad_bound : ∀ i : Fin 2,
      Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i ^ 2) ≤
      Real.sqrt c * h1SemiNorm ψ := by
    intro i
    let S := Ioc (-r) r ×ˢ Ioc (-r) r
    let μ : Measure (ℝ × ℝ) := (volume.prod volume).restrict S
    have hS_sub : S ⊆ Icc (-r) r ×ˢ Icc (-r) r :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    let gi : ℝ × ℝ → ℝ := fun q ↦
      TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] i ^ 2
    let gsum : ℝ × ℝ → ℝ := fun q ↦
      TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 0 ^ 2 +
      TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 1 ^ 2
    have hgi_int : Integrable gi μ := by
      rw [Integrable]
      dsimp only [μ]
      rw [← Measure.volume_eq_prod]
      exact (hgi_sq i).mono_set hS_sub
    have hgsum_int : Integrable gsum μ := by
      rw [Integrable]
      dsimp only [μ]
      rw [← Measure.volume_eq_prod]
      exact hsq.mono_set hS_sub
    have hle : ∫ t in (-r)..r, ∫ s in (-r)..r,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i ^ 2 ≤
        c * h1SemiNorm ψ ^ 2 := by
      have heq1 : ∫ t in (-r)..r, ∫ s in (-r)..r, gi (t, s) = ∫ q : ℝ × ℝ, gi q ∂μ := by
        rw [setIntegral_prod _ hgi_int]
        simp_rw [← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
      have heq2 : ∫ t in (-r)..r, ∫ s in (-r)..r, gsum (t, s) = ∫ q : ℝ × ℝ, gsum q ∂μ := by
        rw [setIntegral_prod _ hgsum_int]
        simp_rw [← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
      calc ∫ t in (-r)..r, ∫ s in (-r)..r,
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i ^ 2
          = ∫ q : ℝ × ℝ, gi q ∂μ := heq1
        _ ≤ ∫ q : ℝ × ℝ, gsum q ∂μ := by
            refine integral_mono hgi_int hgsum_int fun q ↦ ?_
            dsimp only [gi, gsum]
            fin_cases i <;> dsimp
            · linarith [sq_nonneg
                (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 1)]
            · linarith [sq_nonneg
                (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + q.1, y₀ + q.2 / c] 0)]
        _ = ∫ t in (-r)..r, ∫ s in (-r)..r, gsum (t, s) := heq2.symm
        _ ≤ c * h1SemiNorm ψ ^ 2 := double_integral_gradient_sq_le hc hn hsub ψ
    have hsemi_nonneg : 0 ≤ h1SemiNorm ψ := by
      rw [h1SemiNorm_def]; exact norm_nonneg _
    calc Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] i ^ 2)
        ≤ Real.sqrt (c * h1SemiNorm ψ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt c * Real.sqrt (h1SemiNorm ψ ^ 2) := Real.sqrt_mul hc.le _
      _ = Real.sqrt c * h1SemiNorm ψ := by rw [Real.sqrt_sq hsemi_nonneg]
  have hfac : ∫ t in (-r)..r, ∫ s in (-r)..r,
      (t * Real.sin (n * t) * weylSmooth1D n s) ^ 2 =
      (∫ t in (-r)..r, t ^ 2 * Real.sin (n * t) ^ 2) *
        (∫ s in (-r)..r, weylSmooth1D n s ^ 2) := by
    have hsq_eq : ∀ t s : ℝ, (t * Real.sin (n * t) * weylSmooth1D n s) ^ 2 =
        (t ^ 2 * Real.sin (n * t) ^ 2) * weylSmooth1D n s ^ 2 := fun t s ↦ by ring
    simp_rw [hsq_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hprof_bound :
      Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r,
        (t * Real.sin (n * t) * weylSmooth1D n s) ^ 2) ≤ 2 / (n : ℝ) := by
    have h1_le : n * Real.sqrt n * (∫ t in (-r)..r, t ^ 2 * Real.sin (n * t) ^ 2) ≤ 2 := by
      have h0 := n_sqrt_mul_integral_t_sq_sin_sq_le hn
      have hsq_eq : ∀ t : ℝ, (t * Real.sin (n * t)) ^ 2 = t ^ 2 * Real.sin (n * t) ^ 2 :=
        fun t ↦ by ring
      simp_rw [hsq_eq] at h0
      simpa [r] using h0
    have h2_eq : ∫ s in (-r)..r, weylSmooth1D n s ^ 2 =
        ∫ s in (-r)..r, weylProfile1D n s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by linarith : -r ≤ r), mem_Icc, ← abs_le] at hs
      rw [weylProfile1D_eq_weylSmooth1D_of_abs_le hn hs]
    have h2_le : Real.sqrt n * (∫ s in (-r)..r, weylSmooth1D n s ^ 2) ≤ 2 := by
      rw [h2_eq]
      simpa [r] using sqrt_mul_integral_weylProfile1D_sq_le hn
    have hnn1 : 0 ≤ ∫ t in (-r)..r, t ^ 2 * Real.sin (n * t) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ by positivity
    have hnn2 : 0 ≤ ∫ s in (-r)..r, weylSmooth1D n s ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ sq_nonneg _
    have hprod_le : (∫ t in (-r)..r, t ^ 2 * Real.sin (n * t) ^ 2) *
        (∫ s in (-r)..r, weylSmooth1D n s ^ 2) ≤ (2 / (n : ℝ)) ^ 2 := by
      have hmul := mul_le_mul h1_le h2_le
        (mul_nonneg hsn_pos.le hnn2) (by positivity)
      have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
      have hrew : (n * Real.sqrt n * ∫ t in (-r)..r, t ^ 2 * Real.sin (n * t) ^ 2) *
          (Real.sqrt n * ∫ s in (-r)..r, weylSmooth1D n s ^ 2) =
          (n : ℝ) ^ 2 * ((∫ t in (-r)..r, t ^ 2 * Real.sin (n * t) ^ 2) *
            (∫ s in (-r)..r, weylSmooth1D n s ^ 2)) := by
        calc _ = (n : ℝ) * Real.sqrt n ^ 2 *
              ((∫ t in (-r)..r, t ^ 2 * Real.sin (n * t) ^ 2) *
                (∫ s in (-r)..r, weylSmooth1D n s ^ 2)) := by ring
          _ = _ := by rw [hsq_n]; ring
      rw [hrew] at hmul
      have hinv : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
      have hmul' := mul_le_mul_of_nonneg_left hmul hinv
      have hcancel : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) ^ 2 *
          ((∫ t in (-r)..r, t ^ 2 * Real.sin (n * t) ^ 2) *
            (∫ s in (-r)..r, weylSmooth1D n s ^ 2))) =
          (∫ t in (-r)..r, t ^ 2 * Real.sin (n * t) ^ 2) *
            (∫ s in (-r)..r, weylSmooth1D n s ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      rw [hcancel] at hmul'
      exact hmul'.trans_eq (by ring)
    rw [hfac]
    calc Real.sqrt ((∫ t in (-r)..r, t ^ 2 * Real.sin (n * t) ^ 2) *
            (∫ s in (-r)..r, weylSmooth1D n s ^ 2))
        ≤ Real.sqrt ((2 / (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_le
      _ = 2 / (n : ℝ) := Real.sqrt_sq (by positivity)
  have hprof_bound_swap :
      Real.sqrt (∫ t in (-r)..r, ∫ s in (-r)..r,
        (s * Real.sin (n * s) * weylSmooth1D n t) ^ 2) ≤ 2 / (n : ℝ) := by
    have hfac_swap : ∫ t in (-r)..r, ∫ s in (-r)..r,
        (s * Real.sin (n * s) * weylSmooth1D n t) ^ 2 =
        ∫ t in (-r)..r, ∫ s in (-r)..r,
          (t * Real.sin (n * t) * weylSmooth1D n s) ^ 2 := by
      have hsq_eq : ∀ t s : ℝ, (s * Real.sin (n * s) * weylSmooth1D n t) ^ 2 =
          weylSmooth1D n t ^ 2 * (s ^ 2 * Real.sin (n * s) ^ 2) := fun t s ↦ by ring
      have hlhs : ∫ t in (-r)..r, ∫ s in (-r)..r,
          (s * Real.sin (n * s) * weylSmooth1D n t) ^ 2 =
          (∫ t in (-r)..r, weylSmooth1D n t ^ 2) *
            (∫ s in (-r)..r, s ^ 2 * Real.sin (n * s) ^ 2) := by
        simp_rw [hsq_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
      rw [hlhs, hfac, mul_comm]
    rw [hfac_swap]
    exact hprof_bound
  have hf := contDiff_weylSmooth1D n
  have hcs1 := abs_double_intervalIntegral_mul_le hr
    (by fun_prop : Continuous (Function.uncurry fun t s ↦
      t * Real.sin (n * t) * weylSmooth1D n s))
    (hgi_aesm 0) (hgi_sq 0)
  have hcs2 := abs_double_intervalIntegral_mul_le hr
    (by fun_prop : Continuous (Function.uncurry fun t s ↦
      s * Real.sin (n * s) * weylSmooth1D n t))
    (hgi_aesm 1) (hgi_sq 1)
  have hterm1 : |(2 * Real.sqrt n * d) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        t * Real.sin (n * t) * weylSmooth1D n s *
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0)| ≤
      (4 * d * Real.sqrt c / Real.sqrt n) * h1SemiNorm ψ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul hprof_bound (hgrad_bound 0)
      (Real.sqrt_nonneg _) (by positivity)
    calc (2 * Real.sqrt n * d) *
            |∫ t in (-r)..r, ∫ s in (-r)..r,
              t * Real.sin (n * t) * weylSmooth1D n s *
                TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0|
        ≤ (2 * Real.sqrt n * d) * ((2 / (n : ℝ)) * (Real.sqrt c * h1SemiNorm ψ)) :=
          mul_le_mul_of_nonneg_left (hcs1.trans hmul) (by positivity)
      _ = (4 * d * Real.sqrt c / Real.sqrt n) * h1SemiNorm ψ := by
          have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
          calc (2 * Real.sqrt n * d) * ((2 / (n : ℝ)) * (Real.sqrt c * h1SemiNorm ψ))
              = (4 * Real.sqrt n * d * Real.sqrt c / Real.sqrt n ^ 2) * h1SemiNorm ψ := by
                  rw [hsq_n]; ring
            _ = _ := by field_simp
  have hterm2 : |(2 * Real.sqrt n * d / c) *
      (∫ t in (-r)..r, ∫ s in (-r)..r,
        s * Real.sin (n * s) * weylSmooth1D n t *
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)| ≤
      (4 * d * Real.sqrt c * (1 / c) / Real.sqrt n) * h1SemiNorm ψ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul hprof_bound_swap (hgrad_bound 1)
      (Real.sqrt_nonneg _) (by positivity)
    calc (2 * Real.sqrt n * d / c) *
            |∫ t in (-r)..r, ∫ s in (-r)..r,
              s * Real.sin (n * s) * weylSmooth1D n t *
                TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1|
        ≤ (2 * Real.sqrt n * d / c) * ((2 / (n : ℝ)) * (Real.sqrt c * h1SemiNorm ψ)) :=
          mul_le_mul_of_nonneg_left (hcs2.trans hmul) (by positivity)
      _ = (4 * d * Real.sqrt c * (1 / c) / Real.sqrt n) * h1SemiNorm ψ := by
          have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
          calc (2 * Real.sqrt n * d / c) * ((2 / (n : ℝ)) * (Real.sqrt c * h1SemiNorm ψ))
              = (4 * Real.sqrt n * d * Real.sqrt c / (c * Real.sqrt n ^ 2)) * h1SemiNorm ψ := by
                  rw [hsq_n]; ring
            _ = _ := by field_simp
  unfold weylSineResidual
  dsimp only [c, d, r] at hterm1 hterm2 ⊢
  calc |2 * Real.sqrt n * d *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            t * Real.sin (n * t) * weylSmooth1D n s *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0) -
        (2 * Real.sqrt n * d / c) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            s * Real.sin (n * s) * weylSmooth1D n t *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)|
      ≤ |(2 * Real.sqrt n * d) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            t * Real.sin (n * t) * weylSmooth1D n s *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 0)| +
        |(2 * Real.sqrt n * d / c) *
          (∫ t in (-r)..r, ∫ s in (-r)..r,
            s * Real.sin (n * s) * weylSmooth1D n t *
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Ω 2) !₂[x₀ + t, y₀ + s / c] 1)| :=
        abs_sub _ _
    _ ≤ (4 * d * Real.sqrt c / Real.sqrt n) * h1SemiNorm ψ +
        (4 * d * Real.sqrt c * (1 / c) / Real.sqrt n) * h1SemiNorm ψ :=
        add_le_add hterm1 hterm2
    _ = (4 * d * Real.sqrt c * (1 + 1 / c) / Real.sqrt n) * h1SemiNorm ψ := by ring

end Papers.arxiv_2607_08433
