/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Jarosław Mederski,
   "Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector
   Sobolev inequalities", arXiv:2610.15787, https://arxiv.org/abs/2610.15787. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15787.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Gauge Minimization, Weak Derivative Bridges, and Product Rules

This module establishes the foundational analytical results of Section 2 and related auxiliary
lemmas (`arXiv:2610.15787`):

* Weak derivative bridges connecting `TauCeti.HasWeakFDerivOn` with `HasWeakCliffordDirac`,
  `HasWeakDiracDeriv3D`, `HasWeakExtDeriv`, and `HasWeakCurl3D`.
* Closedness of weak `L^q` gradients via `PaperLib.Analysis.Sobolev.HomogeneousGradient`
  and non-degeneracy of `gaugeSeminorm` for fields with non-vanishing exterior derivative.
* The gauge minimization lemma (`lem:gauge`): `∇ · (|A|^{q-2} A) = 0` implies
  `gaugeSeminorm n q A = lpNorm q A` for `n ≥ 2` and `1 < q`.
* Divergence-freeness of `|A| A` for the 3D axisymmetric azimuthal class `IsAzimuthal3D`.
* Pointwise wedge product `wedgeVec`, classical exterior derivative `extDerivClassic`, and the
  product rule `hasWeakExtDeriv_smul_of_contDiff` (used for smooth density and conformal
  invariance in `Papers.arxiv-2610.15787.Conformal`).

## Source correspondence

* `Frank_Loss_conjectures17.tex`:
  * Lines 286–297, 941–945: gradient closedness, non-degeneracy of `gaugeSeminorm`, and
    `sharpCurlConst3D_mul_gaugeSeminorm_le`.
  * `\label{lem:gauge}` (lines 521–553): `lem_gauge`, `sharpCurlConst3D_ineq_of_hasWeakDivZero`.
  * Lines 354–367: `hasWeakDivZero_of_isAzimuthal3D`.
  * Lines 962–964: `wedgeVec`, `extDerivClassic`, `hasWeakExtDeriv_smul_of_contDiff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15787

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
  Topology

/-! ### 1. Weak derivative bridges -/

section WeakBridges

/-- Evaluating `cliffordVec` on a standard basis vector `e_j` gives left multiplication by `γ_j`. -/
theorem cliffordVec_single {d N : ℕ} (γ : Fin d → Matrix (Fin N) (Fin N) ℂ) (j : Fin d)
    (η : EuclideanSpace ℂ (Fin N)) :
    cliffordVec γ (EuclideanSpace.single j 1) η = WithLp.toLp 2 (γ j *ᵥ η.ofLp) := by
  rw [cliffordVec_apply]
  congr 1
  have hsum : (∑ k : Fin d, ((EuclideanSpace.single j (1 : ℝ) k : ℝ) : ℂ) • γ k) = γ j := by
    refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)).trans
      (by simp)
    simp [hkj]
  rw [hsum]

private def matrixMulCLM {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
  let L : EuclideanSpace ℂ (Fin N) →ₗ[ℝ] EuclideanSpace ℂ (Fin N) :=
    { toFun := fun η ↦ WithLp.toLp 2 (M *ᵥ η.ofLp)
      map_add' := fun η₁ η₂ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c η ↦ by
        ext i
        simp only [RingHom.id_apply, PiLp.smul_apply, WithLp.ofLp_smul, Matrix.mulVec_smul]
        rfl }
  L.toContinuousLinearMap

@[simp] private lemma matrixMulCLM_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (η : EuclideanSpace ℂ (Fin N)) :
    matrixMulCLM M η = WithLp.toLp 2 (M *ᵥ η.ofLp) := rfl

private lemma locallyIntegrable_of_univ {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [NormedAddCommGroup F] {μ : Measure E} {f : E → F}
    (h : LocallyIntegrableOn f ((⊤ : Opens E) : Set E) μ) : LocallyIntegrable f μ := by
  rwa [Opens.coe_top, locallyIntegrableOn_univ] at h

private lemma locallyIntegrable_clm_comp {E F G : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure E} (L : F →L[ℝ] G) {f : E → F} (hf : LocallyIntegrable f μ) :
    LocallyIntegrable (fun x ↦ L (f x)) μ := by
  intro x
  obtain ⟨s, hs, hfs⟩ := hf x
  exact ⟨s, hs, L.integrable_comp hfs⟩

private lemma integrable_coord_lineDeriv {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : LocallyIntegrable A volume) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (i j : Fin d) :
    Integrable (fun x ↦ A x j *
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single i 1)) volume := by
  have h := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hA.locallyIntegrableOn Set.univ) φ (EuclideanSpace.single i 1))
  exact h.congr (ae_of_all _ fun x ↦ by simp [PiLp.proj_apply, mul_comm])

private lemma integrable_test_coord {d : ℕ} {ι : Type*} [Fintype ι]
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    (hB : LocallyIntegrable B volume) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (p : ι) :
    Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B x p) volume := by
  have h := (EuclideanSpace.proj p : EuclideanSpace ℝ ι →L[ℝ] ℝ).integrable_comp
    (φ.integrable_smul (hB.locallyIntegrableOn Set.univ))
  exact h.congr (ae_of_all _ fun x ↦ by simp [PiLp.proj_apply])

/-- Replacing the derivative field of `HasWeakCliffordDirac` by an a.e. equal function
preserves the weak Clifford--Dirac relation. -/
theorem HasWeakCliffordDirac.congr_ae_deriv {d N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℂ}
    {ψ D₁ D₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    (h : HasWeakCliffordDirac γ ψ D₁) (hae : D₁ =ᵐ[volume] D₂) :
    HasWeakCliffordDirac γ ψ D₂ := by
  rcases hasWeakCliffordDirac_def γ ψ D₁ ▸ h with ⟨hψ, hD₁, hpair⟩
  refine hasWeakCliffordDirac_def γ ψ D₂ ▸ ⟨hψ, hD₁.congr hae, fun φ ↦ ?_⟩
  rw [← hpair φ]
  refine integral_congr_ae (hae.symm.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]

/-- Replacing the derivative field of `HasWeakDiracDeriv3D` by an a.e. equal function preserves
the weak 3D Dirac derivative relation. -/
theorem HasWeakDiracDeriv3D.congr_ae_deriv
    {ψ D₁ D₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)}
    (h : HasWeakDiracDeriv3D ψ D₁) (hae : D₁ =ᵐ[volume] D₂) :
    HasWeakDiracDeriv3D ψ D₂ := by
  rcases hasWeakDiracDeriv3D_iff.1 h with ⟨hψ, hD₁, hpair⟩
  refine hasWeakDiracDeriv3D_iff.2 ⟨hψ, hD₁.congr hae, fun φ ↦ ?_⟩
  rw [← hpair φ]
  refine integral_congr_ae (hae.symm.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]

/-- Replacing `A` and `B` by a.e. equal functions preserves `HasWeakExtDeriv`. -/
theorem HasWeakExtDeriv.congr_ae {d : ℕ}
    {A₁ A₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B₁ B₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (h : HasWeakExtDeriv A₁ B₁) (hA : A₁ =ᵐ[volume] A₂) (hB : B₁ =ᵐ[volume] B₂) :
    HasWeakExtDeriv A₂ B₂ := by
  rcases hasWeakExtDeriv_iff.1 h with ⟨hlocA, hlocB, hpair⟩
  refine hasWeakExtDeriv_iff.2 ⟨hlocA.congr hA, hlocB.congr hB, fun p φ ↦ ?_⟩
  have hL : ∫ x, (A₂ x p.1.2 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
      A₂ x p.1.1 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) =
      ∫ x, (A₁ x p.1.2 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
      A₁ x p.1.1 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) :=
    integral_congr_ae (hA.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hR : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B₂ x p =
      ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B₁ x p :=
    integral_congr_ae (hB.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hL, hR, hpair p φ]

/-- Bridge from whole-space `HasWeakFDerivOn` to `HasWeakCliffordDirac`. -/
theorem hasWeakCliffordDirac_of_hasWeakFDerivOn {d N : ℕ}
    (γ : Fin d → Matrix (Fin N) (Fin N) ℂ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N)}
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin N)}
    (hψ : HasWeakFDerivOn volume ⊤ ψ U) :
    HasWeakCliffordDirac γ ψ (fun x ↦ (-Complex.I) • ∑ j : Fin d,
      cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1))) := by
  have hψ_loc : LocallyIntegrable ψ volume := locallyIntegrable_of_univ hψ.locallyIntegrableOn
  have hU_loc (j : Fin d) :
      LocallyIntegrable (fun x ↦ cliffordVec γ (EuclideanSpace.single j 1)
        (U x (EuclideanSpace.single j 1))) volume := by
    have hd := locallyIntegrable_of_univ
      (hψ.hasWeakLineDerivOn (EuclideanSpace.single j 1)).locallyIntegrableOn_deriv
    simpa using locallyIntegrable_clm_comp (matrixMulCLM (γ j)) hd
  have hD_loc : LocallyIntegrable (fun x ↦ (-Complex.I) • ∑ j : Fin d,
      cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1))) volume :=
    (locallyIntegrable_finsetSum Finset.univ fun j _ ↦ hU_loc j).smul (-Complex.I)
  refine hasWeakCliffordDirac_def γ ψ _ ▸ ⟨hψ_loc, hD_loc, fun φ ↦ ?_⟩
  have hint_φ (j : Fin d) : Integrable (fun x ↦
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
        cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1))) volume :=
    (hU_loc j).integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hL : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
      ((-Complex.I) • ∑ j : Fin d,
        cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1))) =
      (-Complex.I) • ∑ j : Fin d, ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
        cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1)) := by
    have h1 : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
        ((-Complex.I) • ∑ j : Fin d,
          cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1)))) =
        fun x ↦ (-Complex.I) • ∑ j : Fin d, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1)) := by
      ext1 x
      rw [smul_comm, Finset.smul_sum]
    rw [h1, integral_smul, integral_finsetSum _ fun j _ ↦ hint_φ j]
  have hibp (j : Fin d) :
      ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1)) =
        -∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) •
          cliffordVec γ (EuclideanSpace.single j 1) (ψ x) := by
    have hwd := (hψ.hasWeakLineDerivOn
      (EuclideanSpace.single j 1)).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have h1 := ((matrixMulCLM (γ j)).integral_comp_comm
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        hψ.locallyIntegrableOn φ (EuclideanSpace.single j 1))).symm
    have h2 := ((matrixMulCLM (γ j)).integral_comp_comm
      (φ.integrable_smul (hψ.hasWeakLineDerivOn
        (EuclideanSpace.single j 1)).locallyIntegrableOn_deriv)).symm
    have heq := congrArg (matrixMulCLM (γ j)) hwd
    rw [map_neg, h1, h2] at heq
    have hL' : ∫ x, (matrixMulCLM (γ j)) (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single j 1) • ψ x) =
        ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) •
          cliffordVec γ (EuclideanSpace.single j 1) (ψ x) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [map_smul])
    have hR' : ∫ x, (matrixMulCLM (γ j)) ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
        U x (EuclideanSpace.single j 1)) =
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1)) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [map_smul])
    rw [hL', hR'] at heq
    rw [← neg_neg (∫ x, _), heq, neg_neg]
  have hint_ld (j : Fin d) : Integrable (fun x ↦
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) •
        cliffordVec γ (EuclideanSpace.single j 1) (ψ x)) volume := by
    have h := (matrixMulCLM (γ j)).integrable_comp
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        hψ.locallyIntegrableOn φ (EuclideanSpace.single j 1))
    exact h.congr (ae_of_all _ fun x ↦ by simp [map_smul])
  have hgrad_exp (x : EuclideanSpace ℝ (Fin d)) :
      cliffordVec γ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) (ψ x) =
        ∑ j : Fin d, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single j 1) • cliffordVec γ (EuclideanSpace.single j 1) (ψ x) := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hbj (j : Fin d) : b j = EuclideanSpace.single j 1 := by
      ext k; simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    have hgrad : ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
        ∑ j : Fin d, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single j 1) • EuclideanSpace.single j 1 := by
      conv_lhs => rw [← b.sum_repr' (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hbj j, real_inner_comm, inner_gradient_left]
      congr 1
      have hd := (φ.contDiff.of_le (by simp)).differentiable one_ne_zero x
      exact (hd.hasFDerivAt.hasLineDerivAt _).lineDeriv.symm
    have hcoord (k : Fin d) :
        (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) k =
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single k 1) := by
      rw [hgrad]; simp [Finset.sum_apply, Pi.single_apply]
    ext i
    simp only [cliffordVec_apply, hcoord, WithLp.ofLp_toLp]
    simp [Finset.sum_apply, Matrix.sum_mulVec, Matrix.smul_mulVec, Complex.real_smul]
  rw [hL]
  simp_rw [hibp, Finset.sum_neg_distrib, smul_neg, ← neg_smul, neg_neg]
  rw [← integral_finsetSum _ fun j _ ↦ hint_ld j]
  simp_rw [← hgrad_exp]

/-- Bridge from whole-space `HasWeakFDerivOn` to `HasWeakDiracDeriv3D` via `pauliVec`. -/
theorem hasWeakDiracDeriv3D_of_hasWeakFDerivOn
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2)}
    {U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 2)}
    (hψ : HasWeakFDerivOn volume ⊤ ψ U) :
    HasWeakDiracDeriv3D ψ (fun x ↦ (-Complex.I) • ∑ j : Fin 3,
      pauliVec (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1))) := by
  let γ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ TauCeti.pauli (Pi.single j 1)
  have hcl : ∀ (v : EuclideanSpace ℝ (Fin 3)) (η : EuclideanSpace ℂ (Fin 2)),
      cliffordVec γ v η = pauliVec v η := by
    intro v η
    rw [cliffordVec_apply, pauliVec_apply]
    congr 2
    have hv : v.ofLp = ∑ j : Fin 3, v j • Pi.single j 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [γ, map_smul]; rfl
  have hbridge := hasWeakCliffordDirac_of_hasWeakFDerivOn γ hψ
  rcases hasWeakCliffordDirac_def γ ψ _ ▸ hbridge with ⟨hloc1, hloc2, hpair⟩
  have hfun : (fun x ↦ (-Complex.I) • ∑ j : Fin 3,
        cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1))) =
      fun x ↦ (-Complex.I) • ∑ j : Fin 3,
        pauliVec (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1)) := by
    ext1 x; congr 1; refine Finset.sum_congr rfl fun j _ ↦ hcl _ _
  rw [hfun] at hloc2
  refine hasWeakDiracDeriv3D_iff.2 ⟨hloc1, hloc2, fun φ ↦ ?_⟩
  have hp := hpair φ
  have hL : ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x •
        ((-Complex.I) • ∑ j : Fin 3,
          cliffordVec γ (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1))) =
      ∫ x, (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x •
        ((-Complex.I) • ∑ j : Fin 3,
          pauliVec (EuclideanSpace.single j 1) (U x (EuclideanSpace.single j 1))) := by
    have hpt := congrFun hfun
    simp_rw [hpt]
  have hR : ∫ x, cliffordVec γ (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) (ψ x) =
      ∫ x, pauliVec (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x) (ψ x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ hcl _ _)
  rwa [hL, hR] at hp

/-- Bridge from whole-space `HasWeakFDerivOn` to `HasWeakExtDeriv`. -/
theorem hasWeakExtDeriv_of_hasWeakFDerivOn {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DA : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : HasWeakFDerivOn volume ⊤ A DA) :
    HasWeakExtDeriv A (fun x ↦ WithLp.toLp 2 fun p : AntisymPair d ↦
      DA x (EuclideanSpace.single p.1.1 1) p.1.2 -
        DA x (EuclideanSpace.single p.1.2 1) p.1.1) := by
  have hA_loc : LocallyIntegrable A volume := locallyIntegrable_of_univ hA.locallyIntegrableOn
  have hcomp_loc (i j : Fin d) :
      LocallyIntegrable (fun x ↦ DA x (EuclideanSpace.single i 1) j) volume := by
    have hd := locallyIntegrable_of_univ
      (hA.hasWeakLineDerivOn (EuclideanSpace.single i 1)).locallyIntegrableOn_deriv
    simpa [PiLp.proj_apply] using
      locallyIntegrable_clm_comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) hd
  have hB_loc : LocallyIntegrable (fun x ↦ WithLp.toLp 2 fun p : AntisymPair d ↦
      DA x (EuclideanSpace.single p.1.1 1) p.1.2 -
        DA x (EuclideanSpace.single p.1.2 1) p.1.1) volume := by
    have hsum : (fun x ↦ WithLp.toLp 2 fun p : AntisymPair d ↦
        DA x (EuclideanSpace.single p.1.1 1) p.1.2 -
          DA x (EuclideanSpace.single p.1.2 1) p.1.1) =
        fun x ↦ ∑ p : AntisymPair d,
          (DA x (EuclideanSpace.single p.1.1 1) p.1.2 -
            DA x (EuclideanSpace.single p.1.2 1) p.1.1) •
            EuclideanSpace.single p (1 : ℝ) := by
      ext1 x; ext p; simp [Pi.single_apply]
    rw [hsum]
    exact locallyIntegrable_finsetSum Finset.univ fun p _ ↦
      ((hcomp_loc p.1.1 p.1.2).sub (hcomp_loc p.1.2 p.1.1)).smul_continuous continuous_const
  refine hasWeakExtDeriv_iff.2 ⟨hA_loc, hB_loc, fun p φ ↦ ?_⟩
  have hproj (i j : Fin d) :
      ∫ x, A x j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i 1) =
        -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * DA x (EuclideanSpace.single i 1) j := by
    have hwd := (hA.hasWeakLineDerivOn
      (EuclideanSpace.single i 1)).integral_lineDeriv_smul_eq_neg_integral_smul φ
    let π := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    have h1 := (π.integral_comp_comm
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        hA.locallyIntegrableOn φ (EuclideanSpace.single i 1))).symm
    have h2 := (π.integral_comp_comm
      (φ.integrable_smul (hA.hasWeakLineDerivOn
        (EuclideanSpace.single i 1)).locallyIntegrableOn_deriv)).symm
    have heq := congrArg π hwd
    rw [map_neg, h1, h2] at heq
    have hL' : ∫ x, π (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i 1) • A x) =
        ∫ x, A x j * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i 1) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [π, PiLp.proj_apply, mul_comm])
    have hR' : ∫ x, π ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
        DA x (EuclideanSpace.single i 1)) =
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * DA x (EuclideanSpace.single i 1) j :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [π, PiLp.proj_apply])
    rwa [hL', hR'] at heq
  have hi1 := integrable_coord_lineDeriv hA_loc φ p.1.1 p.1.2
  have hi2 := integrable_coord_lineDeriv hA_loc φ p.1.2 p.1.1
  have hi3 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
      DA x (EuclideanSpace.single p.1.1 1) p.1.2) volume := by
    have h := (EuclideanSpace.proj p.1.2 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp
      (φ.integrable_smul (hA.hasWeakLineDerivOn
        (EuclideanSpace.single p.1.1 1)).locallyIntegrableOn_deriv)
    exact h.congr (ae_of_all _ fun x ↦ by simp [PiLp.proj_apply])
  have hi4 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
      DA x (EuclideanSpace.single p.1.2 1) p.1.1) volume := by
    have h := (EuclideanSpace.proj p.1.1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp
      (φ.integrable_smul (hA.hasWeakLineDerivOn
        (EuclideanSpace.single p.1.2 1)).locallyIntegrableOn_deriv)
    exact h.congr (ae_of_all _ fun x ↦ by simp [PiLp.proj_apply])
  rw [integral_sub hi1 hi2, hproj p.1.1 p.1.2, hproj p.1.2 p.1.1]
  have hsub : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (DA x (EuclideanSpace.single p.1.1 1) p.1.2 -
        DA x (EuclideanSpace.single p.1.2 1) p.1.1) =
      (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
          DA x (EuclideanSpace.single p.1.1 1) p.1.2) -
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x *
          DA x (EuclideanSpace.single p.1.2 1) p.1.1 := by
    rw [← integral_sub hi3 hi4]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  simp only [hsub]
  ring

/-- Bridge from whole-space `HasWeakFDerivOn` to `HasWeakCurl3D`. -/
theorem hasWeakCurl3D_of_hasWeakFDerivOn
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DA : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : HasWeakFDerivOn volume ⊤ A DA) :
    HasWeakCurl3D A (fun x ↦ WithLp.toLp 2
      ![DA x (EuclideanSpace.single 1 1) 2 - DA x (EuclideanSpace.single 2 1) 1,
        DA x (EuclideanSpace.single 2 1) 0 - DA x (EuclideanSpace.single 0 1) 2,
        DA x (EuclideanSpace.single 0 1) 1 - DA x (EuclideanSpace.single 1 1) 0]) := by
  rw [hasWeakCurl3D_def]
  have heq : (fun x ↦ curl3DEquiv.symm (WithLp.toLp 2
      ![DA x (EuclideanSpace.single 1 1) 2 - DA x (EuclideanSpace.single 2 1) 1,
        DA x (EuclideanSpace.single 2 1) 0 - DA x (EuclideanSpace.single 0 1) 2,
        DA x (EuclideanSpace.single 0 1) 1 - DA x (EuclideanSpace.single 1 1) 0])) =
      fun x ↦ WithLp.toLp 2 fun p : AntisymPair 3 ↦
        DA x (EuclideanSpace.single p.1.1 1) p.1.2 -
          DA x (EuclideanSpace.single p.1.2 1) p.1.1 := by
    ext1 x
    have hvec : WithLp.toLp 2
        ![DA x (EuclideanSpace.single 1 1) 2 - DA x (EuclideanSpace.single 2 1) 1,
          DA x (EuclideanSpace.single 2 1) 0 - DA x (EuclideanSpace.single 0 1) 2,
          DA x (EuclideanSpace.single 0 1) 1 - DA x (EuclideanSpace.single 1 1) 0] =
        curl3DEquiv (WithLp.toLp 2 fun q : AntisymPair 3 ↦
          DA x (EuclideanSpace.single q.1.1 1) q.1.2 -
            DA x (EuclideanSpace.single q.1.2 1) q.1.1) := by
      rw [curl3DEquiv_apply]; ext i; fin_cases i <;> simp
    rw [hvec, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact hasWeakExtDeriv_of_hasWeakFDerivOn hA

/-- Linearity: subtraction preserves `HasWeakExtDeriv`. -/
theorem HasWeakExtDeriv.sub {d : ℕ}
    {A₁ A₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B₁ B₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (h₁ : HasWeakExtDeriv A₁ B₁) (h₂ : HasWeakExtDeriv A₂ B₂) :
    HasWeakExtDeriv (A₁ - A₂) (B₁ - B₂) := by
  rcases hasWeakExtDeriv_iff.1 h₁ with ⟨hA₁, hB₁, hp₁⟩
  rcases hasWeakExtDeriv_iff.1 h₂ with ⟨hA₂, hB₂, hp₂⟩
  refine hasWeakExtDeriv_iff.2 ⟨hA₁.sub hA₂, hB₁.sub hB₂, fun p φ ↦ ?_⟩
  have hi1 := (integrable_coord_lineDeriv hA₁ φ p.1.1 p.1.2).sub
    (integrable_coord_lineDeriv hA₁ φ p.1.2 p.1.1)
  have hi2 := (integrable_coord_lineDeriv hA₂ φ p.1.1 p.1.2).sub
    (integrable_coord_lineDeriv hA₂ φ p.1.2 p.1.1)
  have hL : ∫ x, ((A₁ - A₂) x p.1.2 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
      (A₁ - A₂) x p.1.1 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) =
      (∫ x, (A₁ x p.1.2 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
      A₁ x p.1.1 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1))) -
      ∫ x, (A₂ x p.1.2 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
      A₂ x p.1.1 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) := by
    have hsub := integral_sub hi1 hi2
    simp only [Pi.sub_apply] at hsub
    rw [← hsub]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Pi.sub_apply]; ring)
  have hR : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (B₁ - B₂) x p =
      (∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B₁ x p) -
        ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B₂ x p := by
    rw [← integral_sub (integrable_test_coord hB₁ φ p) (integrable_test_coord hB₂ φ p)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [Pi.sub_apply]; ring)
  rw [hL, hR, hp₁ p φ, hp₂ p φ]
  ring

/-- Linearity: addition preserves `HasWeakExtDeriv`. -/
theorem HasWeakExtDeriv.add {d : ℕ}
    {A₁ A₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B₁ B₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (h₁ : HasWeakExtDeriv A₁ B₁) (h₂ : HasWeakExtDeriv A₂ B₂) :
    HasWeakExtDeriv (A₁ + A₂) (B₁ + B₂) := by
  have hneg : HasWeakExtDeriv (-A₂) (-B₂) := by
    have hz : HasWeakExtDeriv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 0 :=
      (hasWeakExtDeriv_zero_iff_isDistributionalCurlFree _).2 (isDistributionalCurlFree_zero _)
    simpa using hz.sub h₂
  simpa [sub_neg_eq_add] using h₁.sub hneg

/-- Linearity: scalar multiplication preserves `HasWeakExtDeriv`. -/
theorem HasWeakExtDeriv.const_smul {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (h : HasWeakExtDeriv A B) (c : ℝ) :
    HasWeakExtDeriv (c • A) (c • B) := by
  rcases hasWeakExtDeriv_iff.1 h with ⟨hA, hB, hp⟩
  refine hasWeakExtDeriv_iff.2 ⟨hA.smul c, hB.smul c, fun p φ ↦ ?_⟩
  have hL : ∫ x, ((c • A) x p.1.2 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
      (c • A) x p.1.1 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) =
      c * ∫ x, (A x p.1.2 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.1 1) -
      A x p.1.1 *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single p.1.2 1)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [Pi.smul_apply]; ring
  have hR : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * (c • B) x p =
      c * ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * B x p := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [Pi.smul_apply]; ring
  rw [hL, hR, hp p φ]
  ring

/-- Gauge invariance of the weak exterior derivative: subtracting any weak gradient leaves
`HasWeakExtDeriv` unchanged. -/
theorem hasWeakExtDeriv_sub_gradient {d : ℕ}
    {A G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : HasWeakExtDeriv A B) (hφ : HasWeakFDerivOn volume ⊤ φ fun x ↦ innerSL ℝ (G x)) :
    HasWeakExtDeriv (A - G) B := by
  have hG0 : HasWeakExtDeriv G 0 :=
    (hasWeakExtDeriv_zero_iff_isDistributionalCurlFree G).2
      (MeasureTheory.HasWeakFDerivOn.isDistributionalCurlFree hφ)
  simpa using hB.sub hG0

/-- Gauge invariance of the weak 3D curl: subtracting any weak gradient leaves `HasWeakCurl3D`
unchanged. -/
theorem hasWeakCurl3D_sub_gradient
    {A G C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hC : HasWeakCurl3D A C) (hφ : HasWeakFDerivOn volume ⊤ φ fun x ↦ innerSL ℝ (G x)) :
    HasWeakCurl3D (A - G) C := by
  rw [hasWeakCurl3D_def] at hC ⊢
  exact hasWeakExtDeriv_sub_gradient hC hφ

end WeakBridges

/-! ### 2. Closedness of weak gradients and non-degeneracy of `gaugeSeminorm` -/

section GaugeNonDegeneracy

/-- Almost-everywhere equal vector fields have equal `gaugeSeminorm`. -/
theorem gaugeSeminorm_congr_ae {d : ℕ} {q : ℝ}
    {A₁ A₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hae : A₁ =ᵐ[volume] A₂) :
    gaugeSeminorm d q A₁ = gaugeSeminorm d q A₂ := by
  rw [gaugeSeminorm_def, gaugeSeminorm_def]
  congr 1
  ext r
  constructor <;> rintro ⟨φ, G, hφ, hG, rfl⟩ <;> refine ⟨φ, G, hφ, hG, ?_⟩
  · exact lpNorm_congr_ae (hae.mono fun x hx ↦ by simp [hx])
  · exact lpNorm_congr_ae (hae.mono fun x hx ↦ by simp [hx])

/-- Closedness of weak `L^q` gradients: `gaugeSeminorm d q A = 0` iff `A` is distributionally
curl-free (`2 ≤ d`, `1 ≤ q`, `A ∈ L^q`). -/
theorem gaugeSeminorm_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : MemLp A (ENNReal.ofReal q) volume) :
    gaugeSeminorm d q A = 0 ↔ IsDistributionalCurlFree volume A := by
  constructor
  · intro h0
    let p : ℝ≥0∞ := ENNReal.ofReal q
    have hp1 : 1 ≤ p := by simpa [p] using ENNReal.ofReal_le_ofReal hq
    have : Fact (1 ≤ p) := ⟨hp1⟩
    have hp_top : p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      simpa [finrank_euclideanSpace_fin] using hd
    have hμ : volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) = volume := by
      rw [Opens.coe_top, Measure.restrict_univ]
    have hA_top : MemLp A p (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) := by
      simpa [hμ] using hA
    let A_Lp : Lp (EuclideanSpace ℝ (Fin d)) p
        (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) := hA_top.toLp A
    have hset_ne : {r : ℝ | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) ∧
          MemLp G p volume ∧ r = lpNorm q (A - G)}.Nonempty := by
      have hz : (fun x : EuclideanSpace ℝ (Fin d) ↦
          innerSL ℝ ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) = 0 := by
        funext x; simp
      exact ⟨lpNorm q A, 0, 0, hz ▸ hasWeakFDerivOn_zero, MemLp.zero, by simp⟩
    have hex (ε : ℝ) (hε : 0 < ε) :
        ∃ G_Lp ∈ (d1p0Submodule (E := EuclideanSpace ℝ (Fin d)) volume ⊤ p : Set _),
        dist A_Lp G_Lp < ε := by
      have hlt : sInf {r : ℝ | ∃ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
          (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) ∧
            MemLp G p volume ∧ r = lpNorm q (A - G)} < ε := by
        rwa [← gaugeSeminorm_def, h0]
      obtain ⟨r, ⟨φ, G, hφ, hG, hr⟩, hrlt⟩ := exists_lt_of_csInf_lt hset_ne hlt
      have hG_top :
          MemLp G p (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) := by
        simpa [hμ] using hG
      let G_Lp : Lp (EuclideanSpace ℝ (Fin d)) p
          (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) := hG_top.toLp G
      have hφ' : HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ ((G_Lp : _ → _) x)) := by
        refine hφ.congr_ae_deriv ?_
        filter_upwards [hG_top.coeFn_toLp] with x hx
        ext w
        simp [G_Lp, hx]
      have hmem : G_Lp ∈ d1p0Submodule volume ⊤ p :=
        mem_d1p0Submodule_of_hasWeakFDerivOn hdim hp_top hφ'
      refine ⟨G_Lp, hmem, ?_⟩
      rw [dist_eq_norm, Lp.norm_def]
      have hae : (⇑(A_Lp - G_Lp) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin d)))] A - G := by
        filter_upwards [Lp.coeFn_sub A_Lp G_Lp, hA_top.coeFn_toLp,
          hG_top.coeFn_toLp] with x hs h1 h2
        rw [hs]
        simp [A_Lp, G_Lp, h1, h2]
      have heLp : (eLpNorm (⇑(A_Lp - G_Lp) : _ → _) p
          (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin d))))).toReal =
          lpNorm q (A - G) := by
        rw [eLpNorm_congr_ae hae, hμ, lpNorm_def]
      rw [heLp, ← hr]
      exact hrlt
    have hA_cl :
        A_Lp ∈ closure (d1p0Submodule (E := EuclideanSpace ℝ (Fin d)) volume ⊤ p : Set _) := by
      rw [Metric.mem_closure_iff]
      exact hex
    have hA_mem : A_Lp ∈ d1p0Submodule (E := EuclideanSpace ℝ (Fin d)) volume ⊤ p := by
      change A_Lp ∈ (d1p0Submodule (E := EuclideanSpace ℝ (Fin d)) volume ⊤ p : Set _)
      rwa [(d1p0Submodule (E := EuclideanSpace ℝ (Fin d)) volume ⊤ p).isClosed.closure_eq] at
        hA_cl
    have hae_vol : (A_Lp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] A :=
      Filter.Eventually.filter_mono (ae_mono hμ.ge) hA_top.coeFn_toLp
    exact (isDistributionalCurlFree_of_mem_d1p0Submodule (μ := volume) hA_mem).congr_ae hae_vol
  · intro hcf
    obtain ⟨φ, _, hφ⟩ := exists_hasWeakFDerivOn_of_isDistributionalCurlFree (μ := volume) hcf
    refine le_antisymm ?_ (gaugeSeminorm_nonneg d q A)
    rw [gaugeSeminorm_def]
    refine csInf_le ⟨0, fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ lpNorm_nonneg _ _⟩ ?_
    exact ⟨φ, A, hφ, hA, by simp⟩

/-- A field in `L^q` (`2 ≤ d`, `1 ≤ q`) with nonzero weak exterior derivative has strictly positive
`gaugeSeminorm d q`. -/
theorem gaugeSeminorm_pos_of_hasWeakExtDeriv {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    (hA : MemLp A (ENNReal.ofReal q) volume) (hB : HasWeakExtDeriv A B)
    (hne : ¬ (B =ᵐ[volume] 0)) :
    0 < gaugeSeminorm d q A := by
  refine lt_of_le_of_ne (gaugeSeminorm_nonneg d q A) fun h0 ↦ hne ?_
  have hcf := (gaugeSeminorm_eq_zero_iff hd hq hA).1 h0.symm
  exact hB.ae_eq ((hasWeakExtDeriv_zero_iff_isDistributionalCurlFree A).2 hcf)

/-- A field in `L^3(ℝ^3)` with nonzero weak curl has strictly positive `gaugeSeminorm 3 3`. -/
theorem gaugeSeminorm_pos_of_hasWeakCurl3D
    {A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : MemLp A 3 volume) (hC : HasWeakCurl3D A C) (hne : ¬ (C =ᵐ[volume] 0)) :
    0 < gaugeSeminorm 3 3 A := by
  have hA' : MemLp A (ENNReal.ofReal 3) volume := by simpa using hA
  refine gaugeSeminorm_pos_of_hasWeakExtDeriv (by norm_num) (by norm_num) hA'
    (hasWeakCurl3D_def A C ▸ hC) ?_
  intro hz
  apply hne
  filter_upwards [hz] with x hx
  exact curl3DEquiv.symm.injective (by simpa using hx)

/-- The sharp 3D vector Sobolev inequality in gauge-seminorm form:
`C_v * |||A|||_3 ≤ ‖∇ × A‖_{3/2}` for every `A ∈ Y`. -/
theorem sharpCurlConst3D_mul_gaugeSeminorm_le
    {A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hC : HasWeakCurl3D A C) (hA : MemLp A 3 volume)
    (hCm : MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume) :
    sharpCurlConst3D * gaugeSeminorm 3 3 A ≤ lpNorm (3 / 2) C := by
  by_cases hz : C =ᵐ[volume] 0
  · have hC0 : HasWeakExtDeriv A 0 := by
      refine (hasWeakCurl3D_def A C ▸ hC).congr_ae (ae_eq_refl A) ?_
      filter_upwards [hz] with x hx
      simp [hx]
    have hcf := (hasWeakExtDeriv_zero_iff_isDistributionalCurlFree A).1 hC0
    have hA' : MemLp A (ENNReal.ofReal 3) volume := by simpa using hA
    have hg0 : gaugeSeminorm 3 3 A = 0 :=
      (gaugeSeminorm_eq_zero_iff (by norm_num) (by norm_num) hA').2 hcf
    have hl0 : lpNorm (3 / 2) C = 0 := (lpNorm_congr_ae hz).trans (lpNorm_zero _)
    rw [hg0, hl0, mul_zero]
  · have hs : sharpCurlS3D ≤ sobolevCurlQuotient3D A C := sharpCurlS3D_le hC hA hCm hz
    have hs_nn : 0 ≤ sharpCurlS3D := by
      rw [sharpCurlS3D_def]
      refine Real.sInf_nonneg fun r ⟨_, _, _, _, _, _, hr⟩ ↦ ?_
      rw [hr, sobolevCurlQuotient3D_def]
      exact div_nonneg (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
        (Real.rpow_nonneg (gaugeSeminorm_nonneg _ _ _) _)
    have hrpow : sharpCurlS3D ^ (2 / 3 : ℝ) ≤
        (lpNorm (3 / 2) C ^ (3 / 2 : ℝ) / gaugeSeminorm 3 3 A ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [sobolevCurlQuotient3D_def] at hs
      exact Real.rpow_le_rpow hs_nn hs (by norm_num)
    have hg_pos : 0 < gaugeSeminorm 3 3 A := gaugeSeminorm_pos_of_hasWeakCurl3D hA hC hz
    rw [← sharpCurlConst3D_def,
      Real.div_rpow (Real.rpow_nonneg (lpNorm_nonneg _ _) _)
        (Real.rpow_nonneg hg_pos.le _),
      ← Real.rpow_mul (lpNorm_nonneg _ _), ← Real.rpow_mul hg_pos.le] at hrpow
    norm_num at hrpow
    exact (le_div_iff₀ hg_pos).1 hrpow

end GaugeNonDegeneracy

/-! ### 3. Gauge minimization lemma (`lem:gauge`) -/

section GaugeMinimization

private lemma norm_rpow_smul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 1 < q) (v : E) :
    ‖‖v‖ ^ (q - 2) • v‖ = ‖v‖ ^ (q - 1) := by
  by_cases hv : v = 0
  · subst hv
    simp [Real.zero_rpow (sub_ne_zero.2 hq.ne')]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnv.le _),
      ← Real.rpow_add_one hnv.ne']
    ring_nf

private lemma real_holderConjugate_self_div_sub {q : ℝ} (hq : 1 < q) :
    Real.HolderConjugate q (q / (q - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hq, ?_⟩
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'
  field_simp
  ring

/-- If `1 < q` and `A ∈ L^q(ℝ^d; ℝ^d)`, then `|A|^{q-2} A ∈ L^{q/(q-1)}(ℝ^d; ℝ^d)`. -/
theorem memLp_norm_rpow_smul {d : ℕ} {q : ℝ} (hq : 1 < q)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : MemLp A (ENNReal.ofReal q) volume) :
    MemLp (fun x ↦ ‖A x‖ ^ (q - 2) • A x) (ENNReal.ofReal (q / (q - 1))) volume := by
  have hm_fun : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ (q - 2) • v) :=
    (continuous_norm.measurable.pow_const (q - 2)).smul measurable_id
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖A x‖ ^ (q - 2) • A x) volume :=
    (hm_fun.comp_aemeasurable hA.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hq' : 0 < q / (q - 1) := div_pos hq0 hq1
  have hp0 : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hp'0 : ENNReal.ofReal (q / (q - 1)) ≠ 0 := by simpa using hq'
  change eLpNorm (fun x ↦ ‖A x‖ ^ (q - 2) • A x) (ENNReal.ofReal (q / (q - 1))) volume < ⊤
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp'0 ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hq'.le]
  have hA_int : ∫⁻ x, ‖A x‖ₑ ^ q ∂volume < ⊤ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top
      hA.aestronglyMeasurable).1 hA.eLpNorm_lt_top
    simpa [ENNReal.toReal_ofReal hq0.le] using h
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hA_int
  have hexp : (q - 1) * (q / (q - 1)) = q := by
    have hq1' : q - 1 ≠ 0 := hq1.ne'
    field_simp
  have hrpow : (‖A x‖ ^ (q - 1)) ^ (q / (q - 1)) = ‖A x‖ ^ q := by
    rw [← Real.rpow_mul (norm_nonneg _), hexp]
  rw [← ofReal_norm, ← ofReal_norm, norm_rpow_smul_norm hq,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq'.le,
    hrpow, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]

private lemma norm_rpow_sub_le_norm_sub_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : ℝ} (hq : 1 < q) (a b : E) :
    ‖a‖ ^ q - q * ⟪‖a‖ ^ (q - 2) • a, b⟫_ℝ ≤ ‖a - b‖ ^ q := by
  by_cases ha : a = 0
  · subst ha
    simp only [norm_zero, smul_zero, inner_zero_left, mul_zero, sub_zero, zero_sub, norm_neg,
      Real.zero_rpow (by linarith : q ≠ 0)]
    exact Real.rpow_nonneg (norm_nonneg b) _
  · have hq0 : 0 < q := by linarith
    have hq1 : 0 < q - 1 := sub_pos.2 hq
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hconj : Real.HolderConjugate (q / (q - 1)) q :=
      (real_holderConjugate_self_div_sub hq).symm
    have hyoung := Real.young_inequality_of_nonneg
      (Real.rpow_nonneg (norm_nonneg a) (q - 1)) (norm_nonneg (a - b)) hconj
    have hexp : (q - 1) * (q / (q - 1)) = q := by
      have hq1' : q - 1 ≠ 0 := hq1.ne'
      field_simp
    rw [← Real.rpow_mul (norm_nonneg a), hexp] at hyoung
    have hmul : q * (‖a‖ ^ (q - 1) * ‖a - b‖) ≤ (q - 1) * ‖a‖ ^ q + ‖a - b‖ ^ q := by
      have h1 := mul_le_mul_of_nonneg_left hyoung hq0.le
      have hq'0 : q / (q - 1) ≠ 0 := (div_pos hq0 hq1).ne'
      have heq : q * (‖a‖ ^ q / (q / (q - 1)) + ‖a - b‖ ^ q / q) =
          (q - 1) * ‖a‖ ^ q + ‖a - b‖ ^ q := by
        have hq0' : q ≠ 0 := hq0.ne'
        have hq1' : q - 1 ≠ 0 := hq1.ne'
        field_simp
      exact h1.trans_eq heq
    have hcs : ⟪‖a‖ ^ (q - 2) • a, a - b⟫_ℝ ≤ ‖a‖ ^ (q - 1) * ‖a - b‖ := by
      calc ⟪‖a‖ ^ (q - 2) • a, a - b⟫_ℝ
          ≤ ‖‖a‖ ^ (q - 2) • a‖ * ‖a - b‖ := real_inner_le_norm _ _
        _ = ‖a‖ ^ (q - 1) * ‖a - b‖ := by rw [norm_rpow_smul_norm hq]
    have hinner : ⟪‖a‖ ^ (q - 2) • a, a - b⟫_ℝ = ‖a‖ ^ q - ⟪‖a‖ ^ (q - 2) • a, b⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
        ← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_add ha_pos]
      norm_num
    have hqcs := mul_le_mul_of_nonneg_left hcs hq0.le
    rw [hinner] at hqcs
    linarith

/-- **Lemma `lem:gauge`**: if `2 ≤ n`, `1 < q`, `A ∈ L^q(ℝ^n; ℝ^n)`, and
`∇ · (|A|^{q-2} A) = 0` distributionally, then `gaugeSeminorm n q A = lpNorm q A`. -/
theorem lem_gauge {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 < q)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA : MemLp A (ENNReal.ofReal q) volume) (hdiv : HasWeakDivZero q A) :
    gaugeSeminorm n q A = lpNorm q A := by
  refine le_antisymm (gaugeSeminorm_le_lpNorm n q A) ?_
  have hz : (fun x : EuclideanSpace ℝ (Fin n) ↦
      innerSL ℝ ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)) = 0 := by
    funext x; simp
  have hne : {r : ℝ | ∃ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      HasWeakFDerivOn volume ⊤ φ (fun x ↦ innerSL ℝ (G x)) ∧
        MemLp G (ENNReal.ofReal q) volume ∧ r = lpNorm q (A - G)}.Nonempty :=
    ⟨lpNorm q A, 0, 0, hz ▸ hasWeakFDerivOn_zero, MemLp.zero, by simp⟩
  rw [gaugeSeminorm_def]
  refine le_csInf hne ?_
  rintro r ⟨φ, G, hφ, hG, rfl⟩
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ‖A x‖ ^ (q - 2) • A x
  have hB_mem : MemLp B (ENNReal.ofReal (q / (q - 1))) volume := memLp_norm_rpow_smul hq hA
  let p : ℝ≥0∞ := ENNReal.ofReal q
  let p' : ℝ≥0∞ := ENNReal.ofReal (q / (q - 1))
  have hconj_r : Real.HolderConjugate q (q / (q - 1)) := real_holderConjugate_self_div_sub hq
  have hconj : p.HolderConjugate p' := hconj_r.ennrealOfReal
  have hconj' : p'.HolderConjugate p := hconj.symm
  have hp_ge1 : 1 ≤ p := by simpa [p] using ENNReal.ofReal_le_ofReal hq.le
  have hp'_ge1 : 1 ≤ p' := by
    have hle : 1 ≤ q / (q - 1) := hconj_r.symm.lt.le
    simpa [p'] using ENNReal.ofReal_le_ofReal hle
  have : Fact (1 ≤ p) := ⟨hp_ge1⟩
  have : Fact (1 ≤ p') := ⟨hp'_ge1⟩
  have : p'.HolderTriple p 1 := hconj'
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  obtain ⟨ψ, hψ_lim⟩ := exists_tendsto_eLpNorm_gradient_of_hasWeakFDerivOn
    (μ := volume) hdim (p := p) ENNReal.ofReal_ne_top hφ hG
  let B_Lp : Lp (EuclideanSpace ℝ (Fin n)) p' volume := hB_mem.toLp B
  let G_Lp : Lp (EuclideanSpace ℝ (Fin n)) p volume := hG.toLp G
  have hgrad_mem (k : ℕ) : MemLp (fun x ↦ ∇ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x) p volume :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((ψ k).contDiff.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
        (ψ k).hasCompactSupport.gradient
  let grad_Lp (k : ℕ) : Lp (EuclideanSpace ℝ (Fin n)) p volume :=
    (hgrad_mem k).toLp (fun x ↦ ∇ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x)
  have hdist_lim : Tendsto (fun k ↦ dist (grad_Lp k) G_Lp) atTop (𝓝 0) := by
    have htoReal : Tendsto (fun k ↦ (eLpNorm (fun x ↦
        ∇ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x - G x) p volume).toReal) atTop (𝓝 0) :=
      ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hψ_lim
    refine htoReal.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [dist_eq_norm, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hgrad_mem k).coeFn_toLp, hG.coeFn_toLp,
      Lp.coeFn_sub (grad_Lp k) G_Lp] with x h1 h2 hsub
    rw [hsub]
    simp [grad_Lp, G_Lp, h1, h2]
  have hLp_lim : Tendsto grad_Lp atTop (𝓝 G_Lp) := tendsto_iff_dist_tendsto_zero.2 hdist_lim
  let pairing := (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).lpPairing volume p' p B_Lp
  have hpair_lim : Tendsto (fun k ↦ pairing (grad_Lp k)) atTop (𝓝 (pairing G_Lp)) :=
    pairing.continuous.continuousAt.tendsto.comp hLp_lim
  have hpair_zero (k : ℕ) : pairing (grad_Lp k) = 0 := by
    dsimp [pairing]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    have hdiv_k := (hasWeakDivZero_iff.1 hdiv).2 (ψ k)
    have hae : (fun x ↦ innerSL ℝ (B_Lp x) (grad_Lp k x)) =ᵐ[volume]
        fun x ↦ ⟪∇ (ψ k : EuclideanSpace ℝ (Fin n) → ℝ) x, B x⟫_ℝ := by
      filter_upwards [hB_mem.coeFn_toLp, (hgrad_mem k).coeFn_toLp] with x h1 h2
      simp only [B_Lp, grad_Lp]
      rw [h1, h2, innerSL_apply_apply, real_inner_comm]
    exact (integral_congr_ae hae).trans hdiv_k
  have hpair_G : pairing G_Lp = ∫ x, ⟪B x, G x⟫_ℝ := by
    dsimp [pairing]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hB_mem.coeFn_toLp, hG.coeFn_toLp] with x h1 h2
    simp only [B_Lp, G_Lp]
    rw [h1, h2, innerSL_apply_apply]
  have hBG_zero : ∫ x, ⟪B x, G x⟫_ℝ = 0 := by
    rw [← hpair_G]
    exact tendsto_nhds_unique hpair_lim (tendsto_const_nhds.congr fun k ↦ (hpair_zero k).symm)
  have hint_A : Integrable (fun x ↦ ‖A x‖ ^ q) volume := by
    have h := hA.integrable_norm_rpow (by simpa using hq0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq0.le] using h
  have hint_AG : Integrable (fun x ↦ ‖A x - G x‖ ^ q) volume := by
    have h := (hA.sub hG).integrable_norm_rpow (by simpa using hq0) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq0.le] using h
  have hint_BG : Integrable (fun x ↦ ⟪B x, G x⟫_ℝ) volume := by
    have hmem1 : MemLp (fun x ↦ ⟪B x, G x⟫_ℝ) 1 volume :=
      ContinuousLinearMap.memLp_of_bilin (μ := volume) 1 (innerSL ℝ) hB_mem hG
    exact memLp_one_iff_integrable.1 hmem1
  have hmono : ∫ x, (‖A x‖ ^ q - q * ⟪B x, G x⟫_ℝ) ≤ ∫ x, ‖A x - G x‖ ^ q :=
    integral_mono (hint_A.sub (hint_BG.const_mul q)) hint_AG
      fun x ↦ norm_rpow_sub_le_norm_sub_rpow hq (A x) (G x)
  rw [integral_sub hint_A (hint_BG.const_mul q), integral_const_mul, hBG_zero, mul_zero,
    sub_zero, ← lpNorm_rpow_eq_integral hq0 hA.aestronglyMeasurable] at hmono
  change lpNorm q A ^ q ≤ ∫ x, ‖(A - G) x‖ ^ q at hmono
  rw [← lpNorm_rpow_eq_integral hq0 (hA.sub hG).aestronglyMeasurable] at hmono
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg _ _) (lpNorm_nonneg _ _) hq0).1 hmono

/-- Sharp 3D vector Sobolev inequality for fields in the nonlinear gauge `∇ · (|A| A) = 0`. -/
theorem sharpCurlConst3D_ineq_of_hasWeakDivZero
    {A C : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hC : HasWeakCurl3D A C) (hA : MemLp A 3 volume)
    (hCm : MemLp C (ENNReal.ofReal (3 / 2 : ℝ)) volume) (hdiv : HasWeakDivZero 3 A) :
    sharpCurlConst3D * lpNorm 3 A ≤ lpNorm (3 / 2) C := by
  have hA' : MemLp A (ENNReal.ofReal 3) volume := by simpa using hA
  have hg := lem_gauge (n := 3) (by norm_num) (by norm_num) hA' hdiv
  simpa [hg] using sharpCurlConst3D_mul_gaugeSeminorm_le hC hA hCm

end GaugeMinimization

/-! ### 4. Axisymmetric azimuthal fields satisfy `∇ · (|A| A) = 0` -/

section AzimuthalDivZero

private lemma rotXY_eq_add (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
      Real.sin θ * x 0 + Real.cos θ * x 1, x 2] =
      Real.cos θ • WithLp.toLp 2 ![x 0, x 1, 0] +
        Real.sin θ • WithLp.toLp 2 ![-x 1, x 0, 0] + WithLp.toLp 2 ![0, 0, x 2] := by
  ext i
  fin_cases i <;> simp <;> ring

private def rotXY (θ : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
        Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
      invFun := fun x ↦ WithLp.toLp 2 ![Real.cos (-θ) * x 0 - Real.sin (-θ) * x 1,
        Real.sin (-θ) * x 0 + Real.cos (-θ) * x 1, x 2]
      left_inv := fun x ↦ by
        ext i
        fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]
        · linear_combination (x 0) * Real.sin_sq_add_cos_sq θ
        · linear_combination (x 1) * Real.sin_sq_add_cos_sq θ
      right_inv := fun y ↦ by
        ext i
        fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]
        · linear_combination (y 0) * Real.sin_sq_add_cos_sq θ
        · linear_combination (y 1) * Real.sin_sq_add_cos_sq θ
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
  norm_map' := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
        Real.sin θ * x 0 + Real.cos θ * x 1, x 2]‖ ^ 2 = ‖x‖ ^ 2
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three, Fin.sum_univ_three]
    change ‖Real.cos θ * x 0 - Real.sin θ * x 1‖ ^ 2 +
        ‖Real.sin θ * x 0 + Real.cos θ * x 1‖ ^ 2 + ‖x 2‖ ^ 2 =
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs]
    linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * Real.sin_sq_add_cos_sq θ

private lemma rotXY_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotXY θ x = WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
      Real.sin θ * x 0 + Real.cos θ * x 1, x 2] := rfl

private lemma rotXY_decomp (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotXY θ x = Real.cos θ • WithLp.toLp 2 ![x 0, x 1, 0] +
      Real.sin θ • WithLp.toLp 2 ![-x 1, x 0, 0] + WithLp.toLp 2 ![0, 0, x 2] :=
  rotXY_eq_add θ x

private lemma rotXY_zero (x : EuclideanSpace ℝ (Fin 3)) : rotXY 0 x = x := by
  ext i
  fin_cases i <;> simp [rotXY_apply]

private lemma rotXY_two_pi (x : EuclideanSpace ℝ (Fin 3)) : rotXY (2 * Real.pi) x = x := by
  ext i
  fin_cases i <;> simp [rotXY_apply, Real.cos_two_pi, Real.sin_two_pi]

private lemma rotXY_cyl (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (rotXY θ x) 0 ^ 2 + (rotXY θ x) 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 ∧ (rotXY θ x) 2 = x 2 := by
  refine ⟨?_, ?_⟩
  · change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
        (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    linear_combination ((x 0) ^ 2 + (x 1) ^ 2) * Real.sin_sq_add_cos_sq θ
  · rfl

private lemma rotXY_azimVec (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    azimVec (rotXY θ x) = rotXY θ (azimVec x) := by
  ext i
  fin_cases i <;> simp [azimVec_apply, rotXY_apply] <;> ring

private def projXYCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private def azimVecCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := azimVec
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [azimVec_apply]; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [azimVec_apply] }

private lemma continuous_uncurry_rotXY :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rotXY p.1 p.2) := by
  have hfn : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rotXY p.1 p.2) = fun p ↦
      Real.cos p.1 • projXYCLM p.2 + Real.sin p.1 • azimVecCLM p.2 +
        (p.2 - projXYCLM p.2) := by
    ext1 ⟨θ, x⟩
    ext i
    fin_cases i <;> simp [rotXY_apply, projXYCLM, azimVecCLM, azimVec_apply] <;> ring
  rw [hfn]
  exact (((Real.continuous_cos.comp continuous_fst).smul
      (projXYCLM.continuous.comp continuous_snd)).add
    ((Real.continuous_sin.comp continuous_fst).smul
      (azimVecCLM.continuous.comp continuous_snd))).add
    (continuous_snd.sub (projXYCLM.continuous.comp continuous_snd))

private lemma continuous_rotXY_const (x : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun t : ℝ ↦ rotXY t x) := by
  simp_rw [rotXY_decomp]
  exact ((Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)).add continuous_const

private lemma hasDerivAt_rotXY (x : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    HasDerivAt (fun t ↦ rotXY t x) (azimVec (rotXY θ x)) θ := by
  simp_rw [rotXY_decomp]
  convert (((Real.hasDerivAt_cos θ).smul_const (WithLp.toLp 2 ![x 0, x 1, 0])).add
    ((Real.hasDerivAt_sin θ).smul_const (WithLp.toLp 2 ![-x 1, x 0, 0]))).add_const
      (WithLp.toLp 2 ![0, 0, x 2]) using 1
  ext i
  fin_cases i <;> simp [azimVec_apply]
  ring

private lemma ae_cyl_radius_ne_zero :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 3), Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := by
  let zAxis : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    { carrier := {x | x 0 = 0 ∧ x 1 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' := fun c _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  have hne : zAxis ≠ ⊤ := by
    intro h
    have hmem : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ zAxis := h ▸ Submodule.mem_top
    have h0 := hmem.1
    simp at h0
  have hnull : volume (zAxis : Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
    Measure.addHaar_submodule volume zAxis hne
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin 3), x ∉ (zAxis : Set (EuclideanSpace ℝ (Fin 3))) := by
    simpa [ae_iff] using hnull
  filter_upwards [hae] with x hx hsqrt
  apply hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 hsqrt
  have h01 : x 0 ^ 2 + x 1 ^ 2 = 0 := le_antisymm hsq (by positivity)
  have h0 : x 0 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (x 1)]) (sq_nonneg _)
  have h1 : x 1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (x 0)]) (sq_nonneg _)
  exact ⟨sq_eq_zero_iff.1 h0, sq_eq_zero_iff.1 h1⟩

/-- Every `A ∈ L^3(ℝ^3; ℝ^3)` in the axisymmetric azimuthal class `IsAzimuthal3D` satisfies
the nonlinear gauge condition `∇ · (|A| A) = 0` distributionally. -/
theorem hasWeakDivZero_of_isAzimuthal3D
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : MemLp A 3 volume) (hAz : IsAzimuthal3D A) :
    HasWeakDivZero 3 A := by
  have hA' : MemLp A (ENNReal.ofReal 3) volume := by simpa using hA
  let B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ ‖A x‖ ^ ((3 : ℝ) - 2) • A x
  have hB_mem : MemLp B (ENNReal.ofReal (3 / (3 - 1 : ℝ))) volume :=
    memLp_norm_rpow_smul (by norm_num) hA'
  have hB_loc : LocallyIntegrable B volume := by
    refine hB_mem.locallyIntegrable ?_
    simpa using (by norm_num : (1 : ℝ) ≤ 3 / (3 - 1))
  refine hasWeakDivZero_iff.2 ⟨hB_loc, fun φ ↦ ?_⟩
  rcases isAzimuthal3D_def A ▸ hAz with ⟨a, ha⟩
  let I : ℝ := ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x, B x⟫_ℝ
  have hrot_eq (θ : ℝ) : I = ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (rotXY θ x),
      rotXY θ (B x)⟫_ℝ := by
    have hmp := (rotXY θ).measurePreserving
    have hcomp : I = ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (rotXY θ x),
        B (rotXY θ x)⟫_ℝ :=
      (hmp.integral_comp' (f := (rotXY θ).toHomeomorph.toMeasurableEquiv)
        (fun y ↦ ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y, B y⟫_ℝ)).symm
    rw [hcomp]
    refine integral_congr_ae ?_
    have ha_rot : ∀ᵐ x : EuclideanSpace ℝ (Fin 3),
        (let ρ := Real.sqrt ((rotXY θ x) 0 ^ 2 + (rotXY θ x) 1 ^ 2)
        ρ ≠ 0 → A (rotXY θ x) = (a (ρ, (rotXY θ x) 2) / ρ) • azimVec (rotXY θ x)) :=
      hmp.quasiMeasurePreserving.ae ha
    filter_upwards [ha, ha_rot, ae_cyl_radius_ne_zero] with x hx hrx hρ
    dsimp only at hx hrx ⊢
    obtain ⟨hcyl, hz⟩ := rotXY_cyl θ x
    have hρr : Real.sqrt ((rotXY θ x) 0 ^ 2 + (rotXY θ x) 1 ^ 2) ≠ 0 := by rwa [hcyl]
    dsimp only [B]
    rw [hrx hρr, hcyl, hz, rotXY_azimVec, ← (rotXY θ).map_smul, ← hx hρ,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.map_smul]
  let f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun θ x ↦
    ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (rotXY θ x), rotXY θ (B x)⟫_ℝ
  have hgrad_cont : Continuous (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod volume) := by
    have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (rotXY p.1 p.2)) :=
      hgrad_cont.comp continuous_uncurry_rotXY
    have h2 : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        rotXY p.1 (B p.2)) ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod volume) := by
      have hp : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (p.1, B p.2))
          ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod volume) :=
        continuous_fst.aestronglyMeasurable.prodMk hB_mem.aestronglyMeasurable.comp_snd
      exact continuous_uncurry_rotXY.comp_aestronglyMeasurable hp
    exact h1.aestronglyMeasurable.inner h2
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball 0
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).exists_bound_of_continuousOn
      hgrad_cont.continuousOn
  have hgrad_bd (y : EuclideanSpace ℝ (Fin 3)) :
      ‖∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y‖ ≤
        (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).indicator (fun _ ↦ max M 0) y := by
    by_cases hy : y ∈ closedBall 0 R
    · rw [Set.indicator_of_mem hy]
      exact (hM y hy).trans (le_max_left M 0)
    · rw [Set.indicator_of_notMem hy]
      have hnt : y ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := fun h ↦
        hy (ball_subset_closedBall (hR h))
      have hfd : fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) y = 0 :=
        fderiv_of_notMem_tsupport ℝ hnt
      simp [gradient, hfd]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).indicator (fun _ ↦ max M 0) x * ‖B x‖
  have hg_int : Integrable g volume := by
    have hBn_loc : LocallyIntegrable (fun x ↦ ‖B x‖) volume :=
      (hB_mem.norm.locallyIntegrable (by simpa using (by norm_num : (1 : ℝ) ≤ 3 / (3 - 1))))
    have hloc : IntegrableOn (fun x ↦ max M 0 * ‖B x‖) (closedBall 0 R) volume :=
      (hBn_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).const_mul (max M 0)
    rw [← integrable_indicator_iff isClosed_closedBall.measurableSet] at hloc
    refine hloc.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ closedBall 0 R <;> simp [g, hx]
  have hf_int : Integrable (Function.uncurry f)
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod volume) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
      ⟨by
        rw [Set.uIoc_of_le (by positivity), Measure.restrict_apply_univ]
        exact measure_Ioc_lt_top⟩
    refine (hg_int.comp_snd (μ := volume.restrict (Set.uIoc 0 (2 * Real.pi)))).mono'
      hf_meas (ae_of_all _ fun ⟨θ, x⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, f, g]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hbd := hgrad_bd (rotXY θ x)
    have hmem : rotXY θ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ↔
        x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
      simp
    by_cases hx : x ∈ closedBall 0 R
    · simpa [hx, hmem.2 hx] using hbd
    · have hnr : rotXY θ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := fun h ↦
        hx (hmem.1 h)
      simpa [hx, hnr] using hbd
  have hswap := intervalIntegral_integral_swap hf_int
  have hI_int : (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ x, f θ x) = (2 * Real.pi) * I := by
    have heq : (fun θ ↦ ∫ x, f θ x) = fun _ ↦ I := funext fun θ ↦ (hrot_eq θ).symm
    rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hI_int] at hswap
  have hinner_zero : ∀ᵐ x : EuclideanSpace ℝ (Fin 3), ∫ θ in (0 : ℝ)..2 * Real.pi, f θ x = 0 := by
    filter_upwards [ha, ae_cyl_radius_ne_zero] with x hx hρ
    dsimp only at hx
    let c : ℝ := ‖A x‖ ^ ((3 : ℝ) - 2) *
      (a (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) / Real.sqrt (x 0 ^ 2 + x 1 ^ 2))
    have hB_eq : B x = c • azimVec x := by
      simp only [B, c, hx hρ, smul_smul]
    have hf_eq (θ : ℝ) : f θ x =
        c * ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (rotXY θ x), azimVec (rotXY θ x)⟫_ℝ := by
      simp only [f, hB_eq, LinearIsometryEquiv.map_smul, real_inner_smul_right, rotXY_azimVec]
    simp_rw [hf_eq, intervalIntegral.integral_const_mul]
    have hderiv (θ : ℝ) (_ : θ ∈ Set.uIcc 0 (2 * Real.pi)) :
        HasDerivAt (fun t ↦ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (rotXY t x))
          ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (rotXY θ x), azimVec (rotXY θ x)⟫_ℝ θ := by
      have hfd := ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero
        (rotXY θ x)).hasGradientAt.hasFDerivAt
      exact (hfd.comp_hasDerivAt θ (hasDerivAt_rotXY x θ)).congr_deriv
        (by rw [InnerProductSpace.toDual_apply_apply])
    have hint_θ : IntervalIntegrable (fun θ ↦
        ⟪∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (rotXY θ x), azimVec (rotXY θ x)⟫_ℝ) volume
        0 (2 * Real.pi) :=
      ((hgrad_cont.comp (continuous_rotXY_const x)).inner
        (azimVecCLM.continuous.comp (continuous_rotXY_const x))).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_θ, rotXY_two_pi, rotXY_zero,
      sub_self, mul_zero]
  have hrhs : ∫ x, (∫ θ in (0 : ℝ)..2 * Real.pi, f θ x) = 0 := by
    simpa using integral_congr_ae hinner_zero
  rw [hrhs] at hswap
  exact (mul_eq_zero.1 hswap).resolve_left (by positivity)

/-- Every `A ∈ L^3(ℝ^3; ℝ^3)` in the axisymmetric azimuthal class `IsAzimuthal3D` achieves
`gaugeSeminorm 3 3 A = lpNorm 3 A`. -/
theorem gaugeSeminorm_eq_lpNorm_of_isAzimuthal3D
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : MemLp A 3 volume) (hAz : IsAzimuthal3D A) :
    gaugeSeminorm 3 3 A = lpNorm 3 A := by
  have hA' : MemLp A (ENNReal.ofReal 3) volume := by simpa using hA
  exact lem_gauge (n := 3) (by norm_num) (by norm_num) hA' (hasWeakDivZero_of_isAzimuthal3D hA hAz)

end AzimuthalDivZero

/-! ### 5. Wedge product, classical exterior derivative, and product rule -/

section ExteriorProductRule

/-- Pointwise exterior wedge product `(u ∧ v)_{ij} = u_i v_j - u_j v_i` for `i < j`. -/
def wedgeVec {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (AntisymPair d) :=
  WithLp.toLp 2 fun p : AntisymPair d ↦ u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1

/-- Component evaluation of `wedgeVec`. -/
@[simp] theorem wedgeVec_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (p : AntisymPair d) :
    wedgeVec u v p = u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1 := by
  rw [wedgeVec]

/-- Pointwise norm bound `‖u ∧ v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_wedgeVec_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖wedgeVec u v‖ ≤ ‖u‖ * ‖v‖ := by
  let f : Fin d × Fin d → ℝ := fun q ↦ (u q.1 * v q.2 - u q.2 * v q.1) ^ 2
  have hf_nn (q : Fin d × Fin d) : 0 ≤ f q := sq_nonneg _
  have hlt : ∑ p : AntisymPair d, f p.1 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d ↦ q.1 < q.2), f q := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun p _ ↦ by simp [p.2])
      (fun a b _ _ h ↦ Subtype.ext h) (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.1 hq).2⟩, by simp⟩)
      (fun _ _ ↦ rfl)
  have hgt : ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d ↦ q.2 < q.1), f q =
      ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d ↦ q.1 < q.2), f q := by
    refine Finset.sum_bij (fun q _ ↦ (q.2, q.1))
      (fun q hq ↦ by simpa using (Finset.mem_filter.1 hq).2)
      (fun a b _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa using (Finset.mem_filter.1 hq).2, rfl⟩)
      (fun q _ ↦ by dsimp [f]; ring)
  have hdisj : Disjoint (Finset.univ.filter (fun q : Fin d × Fin d ↦ q.1 < q.2))
      (Finset.univ.filter (fun q : Fin d × Fin d ↦ q.2 < q.1)) :=
    Finset.disjoint_filter.2 fun q _ h1 h2 ↦ lt_asymm h1 h2
  have h2le : 2 * ∑ p : AntisymPair d, f p.1 ≤ ∑ q : Fin d × Fin d, f q := by
    calc 2 * ∑ p : AntisymPair d, f p.1
        = ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d ↦ q.1 < q.2), f q +
          ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d ↦ q.2 < q.1), f q := by
            rw [hlt, hgt, two_mul]
      _ = ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d ↦ q.1 < q.2) ∪
            Finset.univ.filter (fun q : Fin d × Fin d ↦ q.2 < q.1), f q :=
            (Finset.sum_union hdisj).symm
      _ ≤ ∑ q : Fin d × Fin d, f q := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun q _ _ ↦ hf_nn q
  have hsum : ∑ q : Fin d × Fin d, f q =
      2 * (∑ i : Fin d, u i ^ 2) * (∑ j : Fin d, v j ^ 2) - 2 * (∑ i : Fin d, u i * v i) ^ 2 := by
    simp only [f, Fintype.sum_prod_type]
    have hexp (i j : Fin d) : (u i * v j - u j * v i) ^ 2 =
        u i ^ 2 * v j ^ 2 + u j ^ 2 * v i ^ 2 - 2 * ((u i * v i) * (u j * v j)) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ i : Fin d, ∑ j : Fin d, u i ^ 2 * v j ^ 2 =
        (∑ i : Fin d, u i ^ 2) * (∑ j : Fin d, v j ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hs2 : ∑ i : Fin d, ∑ j : Fin d, u j ^ 2 * v i ^ 2 =
        (∑ i : Fin d, u i ^ 2) * (∑ j : Fin d, v j ^ 2) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hs3 : ∑ i : Fin d, ∑ j : Fin d, 2 * ((u i * v i) * (u j * v j)) =
        2 * (∑ i : Fin d, u i * v i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hs1, hs2, hs3]
    ring
  have hsq : ‖wedgeVec u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hle : ∑ p : AntisymPair d, (u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1) ^ 2 ≤
        (∑ i : Fin d, u i ^ 2) * (∑ j : Fin d, v j ^ 2) := by
      have h0 : 0 ≤ (∑ i : Fin d, u i * v i) ^ 2 := sq_nonneg _
      linarith [h2le, hsum]
    simpa [Real.norm_eq_abs, sq_abs] using hle
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))

/-- Classical pointwise exterior derivative `(∇ ∧ A)_{ij} = ∂_i A_j - ∂_j A_i`. -/
def extDerivClassic {d : ℕ} (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (AntisymPair d) :=
  WithLp.toLp 2 fun p : AntisymPair d ↦
    fderiv ℝ A x (EuclideanSpace.single p.1.1 1) p.1.2 -
      fderiv ℝ A x (EuclideanSpace.single p.1.2 1) p.1.1

/-- Component evaluation of `extDerivClassic`. -/
@[simp] theorem extDerivClassic_apply {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (p : AntisymPair d) :
    extDerivClassic A x p = fderiv ℝ A x (EuclideanSpace.single p.1.1 1) p.1.2 -
      fderiv ℝ A x (EuclideanSpace.single p.1.2 1) p.1.1 := by
  rw [extDerivClassic]

/-- Smoothness of the classical exterior derivative of a `C^∞` vector field. -/
theorem contDiff_extDerivClassic {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ContDiff ℝ (⊤ : ℕ∞) (extDerivClassic A) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : AntisymPair d ↦ ℝ).symm
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ A) :=
    hA.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))
  have hcomp (i j : Fin d) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ fderiv ℝ A x (EuclideanSpace.single i 1) j) := by
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single i 1)
    exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
      (ev.contDiff.comp hfd)
  have hfn : extDerivClassic A = fun x ↦
      e (fun p : AntisymPair d ↦
        fderiv ℝ A x (EuclideanSpace.single p.1.1 1) p.1.2 -
          fderiv ℝ A x (EuclideanSpace.single p.1.2 1) p.1.1) := by
    ext1 x; ext p; simp [e]
  rw [hfn]
  exact e.contDiff.comp (contDiff_pi.2 fun p ↦ (hcomp p.1.1 p.1.2).sub (hcomp p.1.2 p.1.1))

/-- Compact support of the classical exterior derivative of a compactly supported field. -/
theorem hasCompactSupport_extDerivClassic {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hAc : HasCompactSupport A) :
    HasCompactSupport (extDerivClassic A) :=
  HasCompactSupport.of_support_subset_isCompact hAc.isCompact fun x hx ↦ by
    by_contra hnt
    apply hx
    ext p
    simp [fderiv_of_notMem_tsupport ℝ hnt]

/-- Every `C^1` vector field satisfies `HasWeakExtDeriv` with its classical exterior derivative. -/
theorem hasWeakExtDeriv_of_contDiff {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiff ℝ 1 A) :
    HasWeakExtDeriv A (extDerivClassic A) := by
  have heq : (fun x ↦ WithLp.toLp 2 fun p : AntisymPair d ↦
      fderiv ℝ A x (EuclideanSpace.single p.1.1 1) p.1.2 -
        fderiv ℝ A x (EuclideanSpace.single p.1.2 1) p.1.1) = extDerivClassic A := by
    ext1 x; ext p; simp
  rw [← heq]
  exact hasWeakExtDeriv_of_hasWeakFDerivOn (TauCeti.hasWeakFDerivOn_of_differentiableOn
    ((hA.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
    fun x _ ↦ (hA.differentiable one_ne_zero) x)

/-- Product rule for the weak exterior derivative: `∇ ∧ (η A) = η (∇ ∧ A) + ∇η ∧ A`
for any smooth scalar function `η`. -/
theorem hasWeakExtDeriv_smul_of_contDiff {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (AntisymPair d)}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hB : HasWeakExtDeriv A B) :
    HasWeakExtDeriv (fun x ↦ η x • A x) (fun x ↦ η x • B x + wedgeVec (∇ η x) (A x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  rcases hasWeakExtDeriv_iff.1 hB with ⟨hA_loc, hB_loc, hpair⟩
  have hgrad_cont : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hη.continuous_fderiv (by simp))
  have hgradA_loc (i j : Fin d) :
      LocallyIntegrable (fun x ↦ ∇ η x i * A x j) volume := by
    have hAj : LocallyIntegrable (fun x ↦ A x j) volume := by
      simpa [PiLp.proj_apply] using locallyIntegrable_clm_comp
        (EuclideanSpace.proj j : E →L[ℝ] ℝ) hA_loc
    exact hAj.continuous_smul ((PiLp.continuous_apply 2 _ i).comp hgrad_cont)
  have hwedge_loc : LocallyIntegrable (fun x ↦ wedgeVec (∇ η x) (A x)) volume := by
    have hsum : (fun x ↦ wedgeVec (∇ η x) (A x)) = fun x ↦ ∑ p : AntisymPair d,
        (∇ η x p.1.1 * A x p.1.2 - ∇ η x p.1.2 * A x p.1.1) •
          EuclideanSpace.single p (1 : ℝ) := by
      ext1 x; ext p; simp [Pi.single_apply]
    rw [hsum]
    exact locallyIntegrable_finsetSum Finset.univ fun p _ ↦
      ((hgradA_loc p.1.1 p.1.2).sub (hgradA_loc p.1.2 p.1.1)).smul_continuous continuous_const
  refine hasWeakExtDeriv_iff.2 ⟨hA_loc.continuous_smul hη.continuous,
    (hB_loc.continuous_smul hη.continuous).add hwedge_loc, fun p φ ↦ ?_⟩
  let ψ : 𝓓((⊤ : Opens E), ℝ) :=
    ⟨fun x ↦ η x * (φ : E → ℝ) x, hη.mul φ.contDiff, φ.hasCompactSupport.mul_left,
      fun _ _ ↦ trivial⟩
  have hψx (x : E) : (ψ : E → ℝ) x = η x * (φ : E → ℝ) x := rfl
  have hprod (i : Fin d) (x : E) :
      lineDeriv ℝ (ψ : E → ℝ) x (EuclideanSpace.single i 1) =
        η x * lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single i 1) +
          ∇ η x i * (φ : E → ℝ) x := by
    have hd1 := (hη.differentiable (by simp) x).hasFDerivAt
    have hd2 := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hdψ := ((hd1.mul hd2).hasLineDerivAt (EuclideanSpace.single i 1)).lineDeriv
    have hdη : fderiv ℝ η x (EuclideanSpace.single i 1) = ∇ η x i := by
      rw [(hη.differentiable (by simp) x).hasGradientAt.hasFDerivAt.fderiv,
        InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
      simp
    change lineDeriv ℝ (η * (φ : E → ℝ)) x (EuclideanSpace.single i 1) = _
    rw [hdψ]
    have hφd : fderiv ℝ (φ : E → ℝ) x (EuclideanSpace.single i 1) =
        lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single i 1) :=
      (hd2.hasLineDerivAt (EuclideanSpace.single i 1)).lineDeriv.symm
    simp only [add_apply, smul_apply, smul_eq_mul, hdη, hφd]
    ring
  have hiA (i j : Fin d) : Integrable (fun x ↦ η x * A x j *
      lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single i 1)) volume := by
    simpa [mul_assoc] using integrable_coord_lineDeriv (hA_loc.continuous_smul hη.continuous) φ i j
  have hiG (i j : Fin d) : Integrable
      (fun x ↦ (φ : E → ℝ) x * (∇ η x i * A x j)) volume :=
    (hgradA_loc i j).integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hψp := hpair p ψ
  have hψ_split : ∫ x, (A x p.1.2 * lineDeriv ℝ (ψ : E → ℝ) x (EuclideanSpace.single p.1.1 1) -
      A x p.1.1 * lineDeriv ℝ (ψ : E → ℝ) x (EuclideanSpace.single p.1.2 1)) =
      (∫ x, ((η x • A x) p.1.2 * lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single p.1.1 1) -
        (η x • A x) p.1.1 * lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single p.1.2 1))) +
      ∫ x, (φ : E → ℝ) x * wedgeVec (∇ η x) (A x) p := by
    have h1 := (hiA p.1.1 p.1.2).sub (hiA p.1.2 p.1.1)
    have h2 := (hiG p.1.1 p.1.2).sub (hiG p.1.2 p.1.1)
    have hadd := integral_add h1 h2
    simp only [Pi.sub_apply] at hadd
    have heqL : ∫ x, ((η x • A x) p.1.2 *
        lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single p.1.1 1) -
        (η x • A x) p.1.1 * lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single p.1.2 1)) =
        ∫ x, (η x * A x p.1.2 * lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single p.1.1 1) -
          η x * A x p.1.1 * lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single p.1.2 1)) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [PiLp.smul_apply, smul_eq_mul, mul_assoc])
    have heqR : ∫ x, (φ : E → ℝ) x * wedgeVec (∇ η x) (A x) p =
        ∫ x, ((φ : E → ℝ) x * (∇ η x p.1.1 * A x p.1.2) -
          (φ : E → ℝ) x * (∇ η x p.1.2 * A x p.1.1)) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp only [wedgeVec_apply]; ring)
    rw [heqL, heqR, ← hadd]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hprod]
    ring
  have hBφ : Integrable (fun x ↦ (φ : E → ℝ) x * (η x * B x p)) volume := by
    simpa [mul_assoc] using integrable_test_coord (hB_loc.continuous_smul hη.continuous) φ p
  have hWφ : Integrable (fun x ↦ (φ : E → ℝ) x * wedgeVec (∇ η x) (A x) p) volume :=
    ((hiG p.1.1 p.1.2).sub (hiG p.1.2 p.1.1)).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.sub_apply, wedgeVec_apply]; ring)
  have hR_split : ∫ x, (ψ : E → ℝ) x * B x p =
      (∫ x, (φ : E → ℝ) x * (η x • B x + wedgeVec (∇ η x) (A x)) p) -
        ∫ x, (φ : E → ℝ) x * wedgeVec (∇ η x) (A x) p := by
    have heq1 : ∫ x, (ψ : E → ℝ) x * B x p = ∫ x, (φ : E → ℝ) x * (η x * B x p) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hψx]; ring)
    have heq2 : ∫ x, (φ : E → ℝ) x * (η x • B x + wedgeVec (∇ η x) (A x)) p =
        (∫ x, (φ : E → ℝ) x * (η x * B x p)) +
          ∫ x, (φ : E → ℝ) x * wedgeVec (∇ η x) (A x) p := by
      rw [← integral_add hBφ hWφ]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    linarith
  linarith [hψp, hψ_split, hR_split]

end ExteriorProductRule

end Papers.arxiv_2610_15787

