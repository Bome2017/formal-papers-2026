module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.PositivityFormulas

import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff

/-!
# The Positivity Criterion for `arXiv:2608.21053`

Explicit coordinate pullback `\eqref{eq:omegaV-explicit}`, the `3 × 3` Hermitian matrix
`\eqref{eq:hermitian-matrix}` in `(e_⊥, e_r, e_w)`, and `\cref{lem:positivity}`
(`\eqref{eq:three-minors}`) for Mingchen Xia and Kewei Zhang, *"A counterexample to the bounded
mass property"* (`arXiv:2608.21053`).

## Main declarations

- `mapCoeff_mpullback_trivChartMap_perturbedForm`: pullback formula `\eqref{eq:omegaV-explicit}`.
- `frameHermitianMatrix`, `positivityTestFrame`, `positivityMatrix`,
  `frameHermitianMatrix_perturbedForm_extendRadialFiberPotential`: `3 × 3` Hermitian matrix.
- `perturbedForm_extendRadialFiberPotential_pos_{iff_ne,iff_zero,outside}`,
  `isHermitian_perturbedForm_extendRadialFiberPotential`: `\cref{lem:positivity}`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2608.21053`), §2.3:
  `\eqref{eq:hermitian-matrix}`, `\eqref{eq:omegaV-explicit}`, `\eqref{eq:three-minors}`,
  `\cref{lem:positivity}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Projectivization Set TauCeti TauCeti.SmoothForm
open scoped ComplexConjugate ComplexOrder ContDiff LinearAlgebra.Projectivization
open scoped Manifold Matrix TauCeti.ComplexManifold Topology

namespace Papers.arxiv_2608_21053

private lemma eval₂_complex_eq_of_hermMat {n : ℕ} {A B : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℂ}
    (hA : ∀ u v : Fin n → ℂ, A ![Complex.I • u, Complex.I • v] = A ![u, v])
    (hB : ∀ u v : Fin n → ℂ, B ![Complex.I • u, Complex.I • v] = B ![u, v])
    (hM : ∀ a b : Fin n, A ![stdReVec a, stdImVec b] + Complex.I * A ![stdReVec a, stdReVec b] =
      B ![stdReVec a, stdImVec b] + Complex.I * B ![stdReVec a, stdReVec b]) : A = B := by
  let D := A - B
  have hD (u v) : D ![Complex.I • u, Complex.I • v] = D ![u, v] := by simp [D, hA, hB]
  have hDM (a b) : D ![stdReVec a, stdImVec b] + Complex.I * D ![stdReVec a, stdReVec b] = 0 := by
    simp only [D, ContinuousAlternatingMap.sub_apply]; linear_combination hM a b
  have hsw (x y) : D ![y, x] = -D ![x, y] := by
    simpa [show ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] by ext i; fin_cases i <;> rfl]
      using D.toAlternatingMap.map_swap ![x, y] (by decide : (0 : Fin 2) ≠ 1)
  have hu0 (a b c : Fin n → ℂ) : Function.update ![a, c] 0 b = ![b, c] := by
    ext i; fin_cases i <;> rfl
  have hu1 (a b c : Fin n → ℂ) : Function.update ![a, c] 1 b = ![a, b] := by
    ext i; fin_cases i <;> rfl
  let bilin : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ (fun x y ↦ D ![x, y])
    (fun x₁ x₂ y ↦ by simpa [hu0] using D.map_update_add ![x₁, y] 0 x₁ x₂)
    (fun r x y ↦ by simpa [hu0] using D.map_update_smul ![x, y] 0 r x)
    (fun x y₁ y₂ ↦ by simpa [hu1] using D.map_update_add ![x, y₁] 1 y₁ y₂)
    (fun r x y ↦ by simpa [hu1] using D.map_update_smul ![x, y] 1 r y)
  have hswap (a b) : D ![stdReVec b, stdImVec a] = D ![stdReVec a, stdImVec b] := by
    have h1 := (hD (stdReVec b) (stdImVec a)).symm; rw [I_smul_stdReVec, I_smul_stdImVec] at h1
    refine h1.trans ?_; change bilin (stdImVec b) (-stdReVec a) = D ![stdReVec a, stdImVec b]
    rw [(bilin (stdImVec b)).map_neg]; change -D ![stdImVec b, stdReVec a] = _; rw [hsw, neg_neg]
  have hre_im (a b) : D ![stdReVec a, stdImVec b] = 0 := mul_left_cancel₀ two_ne_zero (by
    linear_combination hDM a b + hDM b a - hswap a b - Complex.I * hsw (stdReVec a) (stdReVec b))
  have hre_re (a b) : D ![stdReVec a, stdReVec b] = 0 :=
    (mul_eq_zero.mp (by simpa [hre_im a b] using hDM a b)).resolve_left Complex.I_ne_zero
  refine sub_eq_zero.mp (ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [show v = ![v 0, v 1] from (FinVec.etaExpand_eq v).symm]; change bilin (v 0) (v 1) = 0
  rw [← (stdRealBasis n).sum_repr (v 0), ← (stdRealBasis n).sum_repr (v 1)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun q _ ↦ smul_eq_zero.mpr <| Or.inr <|
    Finset.sum_eq_zero fun p _ ↦ smul_eq_zero.mpr <| Or.inr ?_
  rcases p with ⟨a, ia⟩; rcases q with ⟨b, ib⟩
  change D ![(stdRealBasis n) (a, ia), (stdRealBasis n) (b, ib)] = 0
  fin_cases ia <;> fin_cases ib <;> dsimp <;> simp only [stdRealBasis_zero, stdRealBasis_one]
  · exact hre_re a b
  · exact hre_im a b
  · rw [hsw, hre_im b a, neg_zero]
  · rw [← I_smul_stdReVec, ← I_smul_stdReVec, hD, hre_re a b]

private def tangentId {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℂ)} (_z : U) :
    (Fin n → ℂ) →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) _z := ContinuousLinearMap.id ℝ (Fin n → ℂ)

private lemma mapCoeff_ofReal_eval₂ {U : TopologicalSpace.Opens (Fin 3 → ℂ)}
    (σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) U) (z : U) (u v : Fin 3 → ℂ) :
    ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 z).compContinuousLinearMap (tangentId z)
        ![u, v] = (σ.eval₂ z u v : ℂ) := by
  let uT : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z := u; let vT : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z := v
  have hv : (tangentId z ∘ ![u, v] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) = ![uT, vT] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hv, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
  exact congrArg Complex.ofReal (SmoothBundleForm.eval₂_apply σ z uT vT).symm

private lemma hermMat_ofReal_eq {U : TopologicalSpace.Opens (Fin 3 → ℂ)}
    (σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) U) (z : U) (a b : Fin 3) :
    ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 z).compContinuousLinearMap (tangentId z)
        ![stdReVec a, stdImVec b] + Complex.I *
      ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 z).compContinuousLinearMap (tangentId z)
        ![stdReVec a, stdReVec b] = hermMat σ z a b := by
  rw [mapCoeff_ofReal_eval₂ σ z (stdReVec a) (stdImVec b),
    mapCoeff_ofReal_eval₂ σ z (stdReVec a) (stdReVec b), hermMat_apply]

private lemma mapCoeff_ofReal_invariant {U : TopologicalSpace.Opens (Fin 3 → ℂ)}
    (σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) U)
    (hσ : σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) U))
    (z : U) (u v : Fin 3 → ℂ) :
    ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 z).compContinuousLinearMap (tangentId z)
        ![Complex.I • u, Complex.I • v] =
      ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 z).compContinuousLinearMap (tangentId z)
        ![u, v] := by
  rw [mapCoeff_ofReal_eval₂, mapCoeff_ofReal_eval₂]
  have hinv := SmoothTwoForm.invariant_iff.mp hσ z u v
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
    SmoothAlmostComplexStructure.ofComplexManifold_apply] at hinv
  exact congrArg Complex.ofReal hinv

private lemma hermEntry_I_wedge {U : TopologicalSpace.Opens (Fin 3 → ℂ)} {z : U}
    (η₁ η₂ : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) U ℂ 1)
    (hη₁ : ∀ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z,
      η₁.1 z ![SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) U z v] =
        Complex.I * η₁.1 z ![v])
    (hη₂ : ∀ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z,
      η₂.1 z ![SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) U z v] =
        -Complex.I * η₂.1 z ![v]) :
    let mulℂ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ
    let W := ((SmoothForm.wedgeWith mulℂ η₁ η₂).1 z).compContinuousLinearMap (tangentId z)
    (∀ u v : Fin 3 → ℂ, W ![Complex.I • u, Complex.I • v] = W ![u, v]) ∧
    (∀ a b : Fin 3, Complex.I * W ![stdReVec a, stdImVec b] +
        Complex.I * (Complex.I * W ![stdReVec a, stdReVec b]) =
      2 * η₂.1 z ![tangentId z (stdReVec a)] * η₁.1 z ![tangentId z (stdReVec b)]) := by
  have hIt (w : Fin 3 → ℂ) : tangentId z (Complex.I • w) =
      SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) U z (tangentId z w) :=
    (SmoothAlmostComplexStructure.ofComplexManifold_apply z w).symm
  have hvec (u v : Fin 3 → ℂ) : (tangentId z ∘ ![u, v] : Fin 2 → TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) =
      ![tangentId z u, tangentId z v] := funext fun i ↦ by fin_cases i <;> rfl
  refine ⟨fun u v ↦ ?_, fun a b ↦ ?_⟩
  · simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hvec, hIt,
      SmoothForm.wedgeWith_apply_one_one, ContinuousLinearMap.bilinearRestrictScalars_apply_apply,
      ContinuousLinearMap.mul_apply', hη₁, hη₂]; ring_nf; simp only [Complex.I_sq]; ring
  · simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hvec, ← I_smul_stdReVec,
      hIt, SmoothForm.wedgeWith_apply_one_one,
      ContinuousLinearMap.bilinearRestrictScalars_apply_apply, ContinuousLinearMap.mul_apply',
      hη₁, hη₂]; ring_nf; simp only [Complex.I_sq]; ring

private lemma punctured_delX_eval (z : puncturedBaseOpen) :
    let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) puncturedBaseOpen
    let delX :=
      J.del (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction logRadialCoord))
    let delBarX :=
      J.delBar (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction logRadialCoord))
    (∀ v, delX.1 z ![J z v] = Complex.I * delX.1 z ![v]) ∧
    (∀ v, delBarX.1 z ![J z v] = -Complex.I * delBarX.1 z ![v]) ∧
    (∀ b, delX.1 z ![tangentId z (stdReVec b)] =
      wirtDel (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ))
        z.1 b) ∧
    (∀ a, delBarX.1 z ![tangentId z (stdReVec a)] =
      wirtDelBar (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ))
        z.1 a) := by
  have hx := (contDiffAt_extZero_of_contMDiffAt (logRadialCoord.contMDiff z)).differentiableAt
    (by simp)
  have hmv (v : Fin 3 → ℂ) : mvfderiv 𝓘(ℝ, Fin 3 → ℂ) (fun y ↦ (SmoothForm.mapCoeff
      Complex.ofRealCLM (SmoothForm.ofFunction logRadialCoord)).1 y 0) z (tangentId z v) =
      (fderiv ℝ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ)) z.1 v : ℂ) := by
    have hmd := (Complex.ofRealCLM.contDiff.contMDiff.comp logRadialCoord.contMDiff)
      |>.mdifferentiableAt (by simp) (x := z)
    have hev : extZero (Complex.ofRealCLM ∘ (logRadialCoord : puncturedBaseOpen → ℝ)) =ᶠ[𝓝 z.1]
        fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ) := by
      filter_upwards [puncturedBaseOpen.isOpen.mem_nhds z.2] with u hu
      simp [extZero_of_mem _ hu]
    have hfun : (fun y ↦ (SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.ofFunction logRadialCoord)).1 y 0) =
        Complex.ofRealCLM ∘ (logRadialCoord : puncturedBaseOpen → ℝ) :=
      funext fun y ↦ by simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    let vT : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z := v
    change mvfderiv 𝓘(ℝ, Fin 3 → ℂ) _ z vT = _
    rw [hfun, mvfderiv_eq_fderiv_extZero hmd v, hev.fderiv_eq, fderiv_ofReal_apply hx]
  have hJstd (w : Fin 3 → ℂ) : SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
      puncturedBaseOpen z (tangentId z w) = tangentId z (Complex.I • w) :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply z w
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun b ↦ ?_, fun a ↦ ?_⟩
  · simp only [SmoothAlmostComplexStructure.del_apply_apply,
      SmoothAlmostComplexStructure.apply_apply, map_neg]; ring_nf; simp only [Complex.I_sq]; ring
  · simp only [SmoothAlmostComplexStructure.delBar_apply_apply,
      SmoothAlmostComplexStructure.apply_apply, map_neg]; ring_nf; simp only [Complex.I_sq]; ring
  · simp only [SmoothAlmostComplexStructure.del_apply_apply, hJstd, I_smul_stdReVec, hmv,
      wirtDel_def, fderiv_ofReal_apply hx, smul_eq_mul]
  · simp only [SmoothAlmostComplexStructure.delBar_apply_apply, hJstd, I_smul_stdReVec, hmv,
      wirtDelBar_def, fderiv_ofReal_apply hx, smul_eq_mul]

private lemma punctured_dw_eval (z : puncturedBaseOpen) :
    let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) puncturedBaseOpen
    let dw := mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction fiberCoord)
    let dwBar := mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction fiberConjCoord)
    (∀ v, dw.1 z ![v] = (v : Fin 3 → ℂ) 2) ∧ (∀ v, dwBar.1 z ![v] = conj ((v : Fin 3 → ℂ) 2)) ∧
    (∀ v, dw.1 z ![J z v] = Complex.I * dw.1 z ![v]) ∧
    (∀ v, dwBar.1 z ![J z v] = -Complex.I * dwBar.1 z ![v]) := by
  have hlin (L : (Fin 3 → ℂ) →L[ℝ] ℂ)
      (g : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), puncturedBaseOpen; 𝓘(ℝ, ℂ), ℂ⟯)
      (hg : ∀ u : puncturedBaseOpen, g u = L u.1) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) :
      (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction g)).1 z ![v] = L v := by
    rw [mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]
    let vE : Fin 3 → ℂ := v
    change mvfderiv 𝓘(ℝ, Fin 3 → ℂ) (g : puncturedBaseOpen → ℂ) z vE = L vE
    have hev : extZero (g : puncturedBaseOpen → ℂ) =ᶠ[𝓝 z.1] L := by
      filter_upwards [puncturedBaseOpen.isOpen.mem_nhds z.2] with u hu
      rw [extZero_of_mem _ hu, hg]
    rw [mvfderiv_eq_fderiv_extZero (g.contMDiff.mdifferentiableAt (by simp)) vE,
      hev.fderiv_eq, L.fderiv]
  let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2
  have hdw := hlin p2 fiberCoord fun _ ↦ fiberCoord_apply _
  have hdwB := hlin (Complex.conjCLE.toContinuousLinearMap.comp p2) fiberConjCoord
    fun _ ↦ fiberConjCoord_apply _
  refine ⟨hdw, hdwB, fun v ↦ ?_, fun v ↦ ?_⟩
  · let vE : Fin 3 → ℂ := v
    have hJ : SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) puncturedBaseOpen z v =
        (Complex.I • vE : Fin 3 → ℂ) := SmoothAlmostComplexStructure.ofComplexManifold_apply z vE
    rw [hdw, hdw, hJ]; rfl
  · let vE : Fin 3 → ℂ := v
    have hJ : SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) puncturedBaseOpen z v =
        (Complex.I • vE : Fin 3 → ℂ) := SmoothAlmostComplexStructure.ofComplexManifold_apply z vE
    rw [hdwB, hdwB, hJ]; change conj (Complex.I * vE 2) = -Complex.I * conj (vE 2); simp

private lemma linear_comb_five_inv (T₀ T₁ T₂ T₃ T₄ : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (k₀ k₁ k₂ k₃ k₄ : ℂ)
    (h₀ : ∀ u v, T₀ ![Complex.I • u, Complex.I • v] = T₀ ![u, v])
    (h₁ : ∀ u v, T₁ ![Complex.I • u, Complex.I • v] = T₁ ![u, v])
    (h₂ : ∀ u v, T₂ ![Complex.I • u, Complex.I • v] = T₂ ![u, v])
    (h₃ : ∀ u v, T₃ ![Complex.I • u, Complex.I • v] = T₃ ![u, v])
    (h₄ : ∀ u v, T₄ ![Complex.I • u, Complex.I • v] = T₄ ![u, v]) (u v : Fin 3 → ℂ) :
    (k₀ • T₀ + k₁ • T₁ + k₂ • T₂ + k₃ • T₃ + k₄ • T₄) ![Complex.I • u, Complex.I • v] =
      (k₀ • T₀ + k₁ • T₁ + k₂ • T₂ + k₃ • T₃ + k₄ • T₄) ![u, v] := by
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    h₀, h₁, h₂, h₃, h₄]

private lemma linear_comb_five_hermMat (T₀ T₁ T₂ T₃ T₄ : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    (c₀ c₁ c₂ c₃ c₄ : ℂ) (a b : Fin 3) :
    (c₀ • T₀ + (Complex.I * c₁) • T₁ + (Complex.I * c₂) • T₂ + (Complex.I * c₃) • T₃ +
        (Complex.I * c₄) • T₄) ![stdReVec a, stdImVec b] +
      Complex.I * (c₀ • T₀ + (Complex.I * c₁) • T₁ + (Complex.I * c₂) • T₂ +
        (Complex.I * c₃) • T₃ + (Complex.I * c₄) • T₄) ![stdReVec a, stdReVec b] =
      c₀ * (T₀ ![stdReVec a, stdImVec b] + Complex.I * T₀ ![stdReVec a, stdReVec b]) +
        c₁ * (Complex.I * T₁ ![stdReVec a, stdImVec b] +
          Complex.I * (Complex.I * T₁ ![stdReVec a, stdReVec b])) +
        c₂ * (Complex.I * T₂ ![stdReVec a, stdImVec b] +
          Complex.I * (Complex.I * T₂ ![stdReVec a, stdReVec b])) +
        c₃ * (Complex.I * T₃ ![stdReVec a, stdImVec b] +
          Complex.I * (Complex.I * T₃ ![stdReVec a, stdReVec b])) +
        c₄ * (Complex.I * T₄ ![stdReVec a, stdImVec b] +
          Complex.I * (Complex.I * T₄ ![stdReVec a, stdReVec b])) := by
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

private lemma mapCoeff_five_comb_eq {L αT WXX WXW WWX WWW : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ}
    (c₀ c₁ c₂ c₃ c₄ : ℂ)
    (hL_inv : ∀ u v, L ![Complex.I • u, Complex.I • v] = L ![u, v])
    (hα_inv : ∀ u v, αT ![Complex.I • u, Complex.I • v] = αT ![u, v])
    (h1_inv : ∀ u v, WXX ![Complex.I • u, Complex.I • v] = WXX ![u, v])
    (h2_inv : ∀ u v, WXW ![Complex.I • u, Complex.I • v] = WXW ![u, v])
    (h3_inv : ∀ u v, WWX ![Complex.I • u, Complex.I • v] = WWX ![u, v])
    (h4_inv : ∀ u v, WWW ![Complex.I • u, Complex.I • v] = WWW ![u, v])
    (hM : ∀ a b : Fin 3,
      L ![stdReVec a, stdImVec b] + Complex.I * L ![stdReVec a, stdReVec b] =
        c₀ * (αT ![stdReVec a, stdImVec b] + Complex.I * αT ![stdReVec a, stdReVec b]) +
        c₁ * (Complex.I * WXX ![stdReVec a, stdImVec b] +
          Complex.I * (Complex.I * WXX ![stdReVec a, stdReVec b])) +
        c₂ * (Complex.I * WXW ![stdReVec a, stdImVec b] +
          Complex.I * (Complex.I * WXW ![stdReVec a, stdReVec b])) +
        c₃ * (Complex.I * WWX ![stdReVec a, stdImVec b] +
          Complex.I * (Complex.I * WWX ![stdReVec a, stdReVec b])) +
        c₄ * (Complex.I * WWW ![stdReVec a, stdImVec b] +
          Complex.I * (Complex.I * WWW ![stdReVec a, stdReVec b]))) :
    L = c₀ • αT + (Complex.I * c₁) • WXX + (Complex.I * c₂) • WXW +
      (Complex.I * c₃) • WWX + (Complex.I * c₄) • WWW := by
  have hR_inv := linear_comb_five_inv αT WXX WXW WWX WWW c₀ (Complex.I * c₁) (Complex.I * c₂)
    (Complex.I * c₃) (Complex.I * c₄) hα_inv h1_inv h2_inv h3_inv h4_inv
  refine eval₂_complex_eq_of_hermMat hL_inv hR_inv fun a b ↦ ?_
  rw [linear_comb_five_hermMat]
  exact hM a b

private lemma comp_tangentId_five_comb_eq {U : TopologicalSpace.Opens (Fin 3 → ℂ)} (z : U)
    (L αT WXX WXW WWX WWW : (TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) [⋀^Fin 2]→L[ℝ] ℂ)
    (c₀ c₁ c₂ c₃ c₄ : ℂ)
    (h : L.compContinuousLinearMap (tangentId z) =
      c₀ • αT.compContinuousLinearMap (tangentId z) +
      (Complex.I * c₁) • WXX.compContinuousLinearMap (tangentId z) +
      (Complex.I * c₂) • WXW.compContinuousLinearMap (tangentId z) +
      (Complex.I * c₃) • WWX.compContinuousLinearMap (tangentId z) +
      (Complex.I * c₄) • WWW.compContinuousLinearMap (tangentId z)) :
    L = c₀ • αT + (Complex.I * c₁) • WXX + (Complex.I * c₂) • WXW +
      (Complex.I * c₃) • WWX + (Complex.I * c₄) • WWW := by
  ext v
  let vE : Fin 2 → Fin 3 → ℂ := v
  have hveq : (tangentId z ∘ vE : Fin 2 → TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) = v := rfl
  have hv := congrArg (fun F ↦ F vE) h
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hveq] at hv
  exact hv

private lemma mapCoeff_five_comb_entry_alg (μ Vx Vxx L : ℝ) (Vxw r2 za zb : ℂ)
    (hμ : μ ≠ 0) (hr2 : r2 ≠ 0) (a b : Fin 3) :
    let A : ℂ := ((μ + Vx : ℝ) : ℂ)
    let B : ℂ := ((Vxx - Vx : ℝ) : ℂ)
    let C : ℂ := (μ : ℂ) + Vxw
    let D : ℂ := ((1 + L : ℝ) : ℂ)
    let c₀ : ℂ := (((μ + Vx) / μ : ℝ) : ℂ)
    let c₁ : ℂ := ((μ ^ 2 + Vxx - (1 - μ) * Vx : ℝ) : ℂ)
    let c₂ : ℂ := (μ : ℂ) + Vxw
    let c₃ : ℂ := (μ : ℂ) + conj Vxw
    let c₄ : ℂ := ((1 + L : ℝ) : ℂ)
    (if a = 2 ∧ b = 2 then 2 * D
     else if b = 2 then 2 * conj C * r2⁻¹ * za
     else if a = 2 then 2 * C * r2⁻¹ * conj zb
     else 2 * (A * r2⁻¹ * (if a = b then 1 else 0) + B * r2⁻¹ ^ 2 * za * conj zb)) =
      c₀ * (if a = 2 ∨ b = 2 then 0
        else 2 * (μ : ℂ) * r2⁻¹ * (if a = b then 1 else 0) -
          2 * (μ : ℂ) ^ 2 * r2⁻¹ ^ 2 * za * conj zb) +
      c₁ * (2 * (if a = 2 then 0 else r2⁻¹ * za) *
        (if b = 2 then 0 else r2⁻¹ * conj zb)) +
      c₂ * (2 * (if a = 2 then 1 else 0) * (if b = 2 then 0 else r2⁻¹ * conj zb)) +
      c₃ * (2 * (if a = 2 then 0 else r2⁻¹ * za) * (if b = 2 then 1 else 0)) +
      c₄ * (2 * (if a = 2 then 1 else 0) * (if b = 2 then 1 else 0)) := by
  dsimp only
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  by_cases ha : a = 2 <;> by_cases hb : b = 2
  · simp only [ha, hb, and_self, or_self, ↓reduceIte, mul_zero, add_zero, zero_add,
      mul_one, Complex.ofReal_add, Complex.ofReal_one]
    ring
  · simp only [ha, hb, and_false, true_or, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      mul_one]
    ring
  · simp only [ha, hb, false_and, or_true, ↓reduceIte, mul_zero, add_zero, zero_add,
      mul_one, map_add, Complex.conj_ofReal]
    ring
  · simp only [ha, hb, and_false, or_self, ↓reduceIte, mul_zero, zero_mul, add_zero,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_pow]
    field_simp
    ring

private lemma mapCoeff_mpullback_trivChartMap_inv
    (σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold) (hσ : σ.IsRealOneOne (Fin 3 → ℂ))
    (z : puncturedBaseOpen) (u v : Fin 3 → ℂ) :
    ((SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real σ)).1 z
      ).compContinuousLinearMap (tangentId z) ![Complex.I • u, Complex.I • v] =
      ((SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real σ)).1 z
      ).compContinuousLinearMap (tangentId z) ![u, v] := by
  rw [mapCoeff_ofReal_eval₂, mapCoeff_ofReal_eval₂]
  refine congrArg Complex.ofReal ?_
  let uT : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z := u
  let vT : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z := v
  let IuT : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z := Complex.I • u
  let IvT : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z := Complex.I • v
  change (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real σ).eval₂ z IuT IvT =
      (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real σ).eval₂ z uT vT
  rw [SmoothForm.eval₂_mpullback _ contMDiff_trivChartMap_real,
    SmoothForm.eval₂_mpullback _ contMDiff_trivChartMap_real]
  have hcomm := (isPseudoholomorphic_iff.mp (isPseudoholomorphic_ofComplexManifold_iff.mpr
    (isLocalDiffeomorph_trivChartMap.contMDiff.mdifferentiable (by simp)))
    z).mfderiv_apply_commute
  have hJ (x : Fin 3 → ℂ) :
      mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) trivChartMap z (Complex.I • x) =
        SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold
          (trivChartMap z) (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) trivChartMap z x) := by
    have hx := hcomm x
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hx
    exact hx
  change σ.eval₂ (trivChartMap z)
      (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) trivChartMap z (Complex.I • u))
      (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) trivChartMap z (Complex.I • v)) =
    σ.eval₂ (trivChartMap z)
      (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) trivChartMap z u)
      (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) trivChartMap z v)
  rw [hJ u, hJ v]
  exact SmoothTwoForm.invariant_iff.mp (SmoothTwoForm.isRealOneOne_iff.mp hσ)
    (trivChartMap z) _ _

private lemma eq_of_herm_entry_eq {A B C D E F : ℂ} {c₀ c₁ c₂ c₃ c₄ hA hB hC hD hE hF : ℂ}
    (eA : A = hA) (eB : B = hB) (eC : C = hC) (eD : D = hD) (eE : E = hE) (eF : F = hF)
    (h : hA = c₀ * hB + c₁ * hC + c₂ * hD + c₃ * hE + c₄ * hF) :
    A = c₀ * B + c₁ * C + c₂ * D + c₃ * E + c₄ * F := by
  subst eA eB eC eD eE eF; exact h

private lemma mapCoeff_five_hermMat_comb (z : puncturedBaseOpen)
    (σL σA : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) puncturedBaseOpen)
    (delX delBarX dw dwBar : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) puncturedBaseOpen ℂ 1)
    (c₀ c₁ c₂ c₃ c₄ : ℂ)
    (hL_inv : ∀ u v : Fin 3 → ℂ,
      ((SmoothForm.mapCoeff Complex.ofRealCLM σL).1 z).compContinuousLinearMap (tangentId z)
        ![Complex.I • u, Complex.I • v] =
      ((SmoothForm.mapCoeff Complex.ofRealCLM σL).1 z).compContinuousLinearMap (tangentId z)
        ![u, v])
    (hα_inv : ∀ u v : Fin 3 → ℂ,
      ((SmoothForm.mapCoeff Complex.ofRealCLM σA).1 z).compContinuousLinearMap (tangentId z)
        ![Complex.I • u, Complex.I • v] =
      ((SmoothForm.mapCoeff Complex.ofRealCLM σA).1 z).compContinuousLinearMap (tangentId z)
        ![u, v])
    (hdelX_J : ∀ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z,
      delX.1 z ![SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
        puncturedBaseOpen z v] = Complex.I * delX.1 z ![v])
    (hdelBarX_J : ∀ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z,
      delBarX.1 z ![SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
        puncturedBaseOpen z v] = -Complex.I * delBarX.1 z ![v])
    (hdw_J : ∀ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z,
      dw.1 z ![SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
        puncturedBaseOpen z v] = Complex.I * dw.1 z ![v])
    (hdwBar_J : ∀ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z,
      dwBar.1 z ![SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
        puncturedBaseOpen z v] = -Complex.I * dwBar.1 z ![v])
    (hentry : ∀ a b : Fin 3,
      hermMat σL z a b = c₀ * hermMat σA z a b +
        c₁ * (2 * delBarX.1 z ![tangentId z (stdReVec a)] *
          delX.1 z ![tangentId z (stdReVec b)]) +
        c₂ * (2 * dwBar.1 z ![tangentId z (stdReVec a)] *
          delX.1 z ![tangentId z (stdReVec b)]) +
        c₃ * (2 * delBarX.1 z ![tangentId z (stdReVec a)] *
          dw.1 z ![tangentId z (stdReVec b)]) +
        c₄ * (2 * dwBar.1 z ![tangentId z (stdReVec a)] *
          dw.1 z ![tangentId z (stdReVec b)])) :
    let mulℂ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ
    (SmoothForm.mapCoeff Complex.ofRealCLM σL).1 z =
      c₀ • (SmoothForm.mapCoeff Complex.ofRealCLM σA).1 z +
        (Complex.I * c₁) • (SmoothForm.wedgeWith mulℂ delX delBarX).1 z +
        (Complex.I * c₂) • (SmoothForm.wedgeWith mulℂ delX dwBar).1 z +
        (Complex.I * c₃) • (SmoothForm.wedgeWith mulℂ dw delBarX).1 z +
        (Complex.I * c₄) • (SmoothForm.wedgeWith mulℂ dw dwBar).1 z := by
  intro mulℂ
  have hwXX := hermEntry_I_wedge delX delBarX hdelX_J hdelBarX_J
  have hwXW := hermEntry_I_wedge delX dwBar hdelX_J hdwBar_J
  have hwWX := hermEntry_I_wedge dw delBarX hdw_J hdelBarX_J
  have hwWW := hermEntry_I_wedge dw dwBar hdw_J hdwBar_J
  have hcomp_eq := mapCoeff_five_comb_eq
    (L := ((SmoothForm.mapCoeff Complex.ofRealCLM σL).1 z).compContinuousLinearMap (tangentId z))
    (αT := ((SmoothForm.mapCoeff Complex.ofRealCLM σA).1 z).compContinuousLinearMap (tangentId z))
    (WXX := ((SmoothForm.wedgeWith mulℂ delX delBarX).1 z).compContinuousLinearMap (tangentId z))
    (WXW := ((SmoothForm.wedgeWith mulℂ delX dwBar).1 z).compContinuousLinearMap (tangentId z))
    (WWX := ((SmoothForm.wedgeWith mulℂ dw delBarX).1 z).compContinuousLinearMap (tangentId z))
    (WWW := ((SmoothForm.wedgeWith mulℂ dw dwBar).1 z).compContinuousLinearMap (tangentId z))
    c₀ c₁ c₂ c₃ c₄ hL_inv hα_inv hwXX.1 hwXW.1 hwWX.1 hwWW.1 fun a b ↦
      eq_of_herm_entry_eq
        (hermMat_ofReal_eq σL z a b) (hermMat_ofReal_eq σA z a b)
        (hwXX.2 a b) (hwXW.2 a b) (hwWX.2 a b) (hwWW.2 a b) (hentry a b)
  exact comp_tangentId_five_comb_eq z _ _ _ _ _ _ c₀ c₁ c₂ c₃ c₄ hcomp_eq

private lemma perturbedForm_hermMat_entry_eq (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c) (z : puncturedBaseOpen)
    (delX delBarX dw dwBar : SmoothForm 𝓘(ℝ, Fin 3 → ℂ) puncturedBaseOpen ℂ 1)
    (hdelX_std : ∀ b : Fin 3, delX.1 z ![tangentId z (stdReVec b)] =
      wirtDel (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ))
        z.1 b)
    (hdelBarX_std : ∀ a : Fin 3, delBarX.1 z ![tangentId z (stdReVec a)] =
      wirtDelBar (fun u ↦ (extZero (F := ℝ) (logRadialCoord : puncturedBaseOpen → ℝ) u : ℂ))
        z.1 a)
    (hdw_std : ∀ b : Fin 3, dw.1 z ![tangentId z (stdReVec b)] = if b = 2 then 1 else 0)
    (hdwBar_std : ∀ a : Fin 3,
      dwBar.1 z ![tangentId z (stdReVec a)] = if a = 2 then 1 else 0) :
    let V_ext := extendRadialFiberPotential V hV hV_neg hV_pos
    let x := logRadialCoord z; let μ := muCoord x; let w := ellipticProj (z.1 2)
    ∀ a b : Fin 3,
      hermMat (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real
          (ω₀.perturbedForm V_ext)) z a b =
        (((μ + deriv (fun s ↦ V s w) x) / μ : ℝ) : ℂ) *
            hermMat (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real α) z a b +
          ((μ ^ 2 + deriv (fun s ↦ deriv (fun r ↦ V r w) s) x -
              (1 - μ) * deriv (fun s ↦ V s w) x : ℝ) : ℂ) *
            (2 * delBarX.1 z ![tangentId z (stdReVec a)] *
              delX.1 z ![tangentId z (stdReVec b)]) +
          ((μ : ℂ) + deriv (fun s ↦ fiberDelBar (V s) w) x) *
            (2 * dwBar.1 z ![tangentId z (stdReVec a)] *
              delX.1 z ![tangentId z (stdReVec b)]) +
          ((μ : ℂ) + deriv (fun s ↦ fiberDel (V s) w) x) *
            (2 * delBarX.1 z ![tangentId z (stdReVec a)] *
              dw.1 z ![tangentId z (stdReVec b)]) +
          ((1 + fiberLaplacian (V x) w : ℝ) : ℂ) *
            (2 * dwBar.1 z ![tangentId z (stdReVec a)] *
              dw.1 z ![tangentId z (stdReVec b)]) := by
  intro V_ext x μ w a b
  have hμ : μ ≠ 0 := (muCoord_pos x).ne'
  have hr2 : ((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((mem_puncturedBaseOpen_iff z.1).mp z.2)
  rw [hermMat_mpullback_trivChartMap_perturbedForm_entries V hV hV_neg hV_pos z a b,
    hermMat_mpullback_trivChartMap_α, hdelX_std, hdelBarX_std, hdw_std, hdwBar_std,
    wirtDel_logRadialCoord, wirtDelBar_logRadialCoord, deriv_fiberDel_eq_conj V hV x w]
  exact mapCoeff_five_comb_entry_alg μ (deriv (fun s ↦ V s w) x)
    (deriv (fun s ↦ deriv (fun r ↦ V r w) s) x) (fiberLaplacian (V x) w)
    (deriv (fun s ↦ fiberDelBar (V s) w) x) ((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)
    (z.1 a) (z.1 b) hμ hr2 a b

/-- Explicit coordinate pullback formula `\eqref{eq:omegaV-explicit}` on `ξ ≠ 0`. -/
theorem mapCoeff_mpullback_trivChartMap_perturbedForm (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c) (z : puncturedBaseOpen) :
    let V_ext := extendRadialFiberPotential V hV hV_neg hV_pos
    let x := logRadialCoord z; let μ := muCoord x; let w := ellipticProj (z.1 2)
    let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) puncturedBaseOpen
    let mulℂ := (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ
    let delX := J.del (SmoothForm.mapCoeff Complex.ofRealCLM
      (SmoothForm.ofFunction logRadialCoord))
    let delBarX := J.delBar (SmoothForm.mapCoeff Complex.ofRealCLM
      (SmoothForm.ofFunction logRadialCoord))
    let dw := mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction fiberCoord)
    let dwBar := mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (SmoothForm.ofFunction fiberConjCoord)
    (SmoothForm.mapCoeff Complex.ofRealCLM
      (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real
        (ω₀.perturbedForm V_ext))).1 z =
      (((μ + deriv (fun s ↦ V s w) x) / μ : ℝ) : ℂ) •
          (SmoothForm.mapCoeff Complex.ofRealCLM
            (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real α)).1 z +
        (Complex.I * ((μ ^ 2 + deriv (fun s ↦ deriv (fun r ↦ V r w) s) x -
            (1 - μ) * deriv (fun s ↦ V s w) x : ℝ) : ℂ)) •
          (SmoothForm.wedgeWith mulℂ delX delBarX).1 z +
        (Complex.I * ((μ : ℂ) + deriv (fun s ↦ fiberDelBar (V s) w) x)) •
          (SmoothForm.wedgeWith mulℂ delX dwBar).1 z +
        (Complex.I * ((μ : ℂ) + deriv (fun s ↦ fiberDel (V s) w) x)) •
          (SmoothForm.wedgeWith mulℂ dw delBarX).1 z +
        (Complex.I * ((1 + fiberLaplacian (V x) w : ℝ) : ℂ)) •
          (SmoothForm.wedgeWith mulℂ dw dwBar).1 z := by
  intro V_ext x μ w J mulℂ delX delBarX dw dwBar
  have hdel := punctured_delX_eval z
  have hdw := punctured_dw_eval z
  have hdw_std (b : Fin 3) : dw.1 z ![tangentId z (stdReVec b)] = if b = 2 then 1 else 0 := by
    rw [hdw.1]; fin_cases b <;> rfl
  have hdwBar_std (a : Fin 3) :
      dwBar.1 z ![tangentId z (stdReVec a)] = if a = 2 then 1 else 0 := by
    rw [hdw.2.1]; fin_cases a <;>
      (change (starRingEnd ℂ) (stdReVec _ 2) = _; simp [stdReVec_apply])
  exact mapCoeff_five_hermMat_comb z
    (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real (ω₀.perturbedForm V_ext))
    (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real α)
    delX delBarX dw dwBar _ _ _ _ _
    (mapCoeff_mpullback_trivChartMap_inv (ω₀.perturbedForm V_ext)
      (ω₀_isRealOneOne.perturbedForm V_ext) z)
    (mapCoeff_mpullback_trivChartMap_inv α α_isRealOneOne z)
    hdel.1 hdel.2.1 hdw.2.2.1 hdw.2.2.2
    (perturbedForm_hermMat_entry_eq V hV hV_neg hV_pos z delX delBarX dw dwBar
      hdel.2.2.1 hdel.2.2.2 hdw_std hdwBar_std)

/-! ### 2D. The `3 × 3` Hermitian Matrix in the Frame `(e_⊥, e_r, e_w)` -/

/-- Frame Hermitian matrix `2⁻¹ * (f k)^* H_σ (f j)` matching `\eqref{eq:hermitian-matrix}`. -/
def frameHermitianMatrix {U : TopologicalSpace.Opens (Fin 3 → ℂ)}
    (σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) U) (z : U) (f : Fin 3 → Fin 3 → ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j k ↦ (2⁻¹ : ℂ) * (star (f k) ⬝ᵥ (hermMat σ z *ᵥ f j))

/-- Unitary-normalized frame `(e_⊥, e_r, e_w)` at `z ∈ puncturedBaseOpen`. -/
def positivityTestFrame (z : puncturedBaseOpen) : Fin 3 → Fin 3 → ℂ
  | 0 => ((Real.sqrt (muCoord (logRadialCoord z)))⁻¹ : ℂ) • ![-conj (z.1 1), conj (z.1 0), 0]
  | 1 => ((Real.sqrt (muCoord (logRadialCoord z) * (1 - muCoord (logRadialCoord z))))⁻¹ : ℂ) •
      ![z.1 0, z.1 1, 0]
  | 2 => stdReVec 2

/-- Explicit `3 × 3` Hermitian matrix `\eqref{eq:hermitian-matrix}` in `(e_⊥, e_r, e_w)`. -/
def positivityMatrix (V : ℝ → EllipticFiber → ℝ) (x : ℝ) (w : EllipticFiber) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![(((muCoord x + deriv (fun s ↦ V s w) x) / muCoord x : ℝ) : ℂ), 0, 0;
     0, (((muCoord x + deriv (fun s ↦ deriv (fun r ↦ V r w) s) x) /
       (muCoord x * (1 - muCoord x)) : ℝ) : ℂ),
       ((muCoord x : ℂ) + deriv (fun s ↦ fiberDelBar (V s) w) x) /
         (Real.sqrt (muCoord x * (1 - muCoord x)) : ℂ);
     0, ((muCoord x : ℂ) + deriv (fun s ↦ fiberDel (V s) w) x) /
       (Real.sqrt (muCoord x * (1 - muCoord x)) : ℂ),
       ((1 + fiberLaplacian (V x) w : ℝ) : ℂ)]

private lemma frame_eval_block_alg (z : Fin 3 → ℂ) (r2 : ℂ) (s₀ s₁ : ℝ) (A B C D : ℂ)
    (H : Matrix (Fin 3) (Fin 3) ℂ) (hr2 : r2 ≠ 0) (hs₀ : (s₀ : ℂ) ≠ 0) (hs₁ : (s₁ : ℂ) ≠ 0)
    (hnorm : z 0 * conj (z 0) + z 1 * conj (z 1) = r2)
    (hH : ∀ a b : Fin 3, H a b =
      if a = 2 ∧ b = 2 then 2 * D else if b = 2 then 2 * conj C * r2⁻¹ * z a
      else if a = 2 then 2 * C * r2⁻¹ * conj (z b)
      else 2 * (A * r2⁻¹ * (if a = b then 1 else 0) + B * r2⁻¹ ^ 2 * z a * conj (z b))) :
    let f : Fin 3 → Fin 3 → ℂ :=
      ![((s₀⁻¹ : ℝ) : ℂ) • ![-conj (z 1), conj (z 0), 0],
        ((s₁⁻¹ : ℝ) : ℂ) • ![z 0, z 1, 0], stdReVec 2]
    Matrix.of (fun j k ↦ (2⁻¹ : ℂ) * (star (f k) ⬝ᵥ (H *ᵥ f j))) =
      !![A / (s₀ ^ 2 : ℝ), 0, 0; 0, (A + B) / (s₁ ^ 2 : ℝ), C / (s₁ : ℂ);
         0, conj C / (s₁ : ℂ), D] := by
  have hu0 : H *ᵥ ![-conj (z 1), conj (z 0), 0] =
      ![(2 * A * r2⁻¹) * (-conj (z 1)), (2 * A * r2⁻¹) * conj (z 0), 0] := by
    ext k; fin_cases k <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hH, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    all_goals simp
    all_goals ring
  have hu1 : H *ᵥ ![z 0, z 1, 0] =
      ![(2 * (A + B) * r2⁻¹) * z 0, (2 * (A + B) * r2⁻¹) * z 1, 2 * C] := by
    ext k; fin_cases k <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hH, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; simp;
        field_simp; rw [← hnorm]; ring)
  have hu2 : H *ᵥ stdReVec 2 =
      ![2 * conj C * r2⁻¹ * z 0, 2 * conj C * r2⁻¹ * z 1, 2 * D] := by
    ext k; fin_cases k <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hH, stdReVec_apply]
    all_goals simp
  let f : Fin 3 → Fin 3 → ℂ :=
    ![((s₀⁻¹ : ℝ) : ℂ) • ![-conj (z 1), conj (z 0), 0],
      ((s₁⁻¹ : ℝ) : ℂ) • ![z 0, z 1, 0], stdReVec 2]
  have hf0 : H *ᵥ f 0 =
      ((s₀⁻¹ : ℝ) : ℂ) • ![(2 * A * r2⁻¹) * (-conj (z 1)), (2 * A * r2⁻¹) * conj (z 0), 0] := by
    change H *ᵥ (((s₀⁻¹ : ℝ) : ℂ) • ![-conj (z 1), conj (z 0), 0]) = _
    rw [Matrix.mulVec_smul, hu0]
  have hf1 : H *ᵥ f 1 =
      ((s₁⁻¹ : ℝ) : ℂ) •
        ![(2 * (A + B) * r2⁻¹) * z 0, (2 * (A + B) * r2⁻¹) * z 1, 2 * C] := by
    change H *ᵥ (((s₁⁻¹ : ℝ) : ℂ) • ![z 0, z 1, 0]) = _
    rw [Matrix.mulVec_smul, hu1]
  have hf2 : H *ᵥ f 2 = ![2 * conj C * r2⁻¹ * z 0, 2 * conj C * r2⁻¹ * z 1, 2 * D] := hu2
  have hv0 (a b c : ℂ) : ![a, b, c] 0 = a := rfl
  have hv1 (a b c : ℂ) : ![a, b, c] 1 = b := rfl
  have hv2 (a b c : ℂ) : ![a, b, c] 2 = c := rfl
  have hdot0 (v : Fin 3 → ℂ) :
      star (((s₀⁻¹ : ℝ) : ℂ) • ![-conj (z 1), conj (z 0), 0]) ⬝ᵥ v =
        ((s₀⁻¹ : ℝ) : ℂ) * (-z 1 * v 0 + z 0 * v 1) := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.star_def, Pi.smul_apply,
      smul_eq_mul, hv0, hv1, hv2, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_conj,
      map_zero]
    ring
  have hdot1 (v : Fin 3 → ℂ) :
      star (((s₁⁻¹ : ℝ) : ℂ) • ![z 0, z 1, 0]) ⬝ᵥ v =
        ((s₁⁻¹ : ℝ) : ℂ) * (conj (z 0) * v 0 + conj (z 1) * v 1) := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.star_def, Pi.smul_apply,
      smul_eq_mul, hv0, hv1, hv2, map_mul, Complex.conj_ofReal, map_zero]
    ring
  have hdot2 (v : Fin 3 → ℂ) : star (stdReVec (2 : Fin 3)) ⬝ᵥ v = v 2 := by
    simp [dotProduct, stdReVec_apply]
  have hf_0 : f 0 = ((s₀⁻¹ : ℝ) : ℂ) • ![-conj (z 1), conj (z 0), 0] := rfl
  have hf_1 : f 1 = ((s₁⁻¹ : ℝ) : ℂ) • ![z 0, z 1, 0] := by simp [f]
  have hf_2 : f 2 = stdReVec 2 := by simp [f]
  have h00 : (2⁻¹ : ℂ) * (star (f 0) ⬝ᵥ (H *ᵥ f 0)) = A / (s₀ ^ 2 : ℝ) := by
    rw [hf0, hf_0, hdot0]
    simp only [Pi.smul_apply, smul_eq_mul, hv0, hv1]
    have h1 := hs₀; have h2 := hr2
    push_cast; field_simp; rw [← hnorm]; ring
  have h01 : (2⁻¹ : ℂ) * (star (f 1) ⬝ᵥ (H *ᵥ f 0)) = 0 := by
    rw [hf0, hf_1, hdot1]
    simp only [Pi.smul_apply, smul_eq_mul, hv0, hv1]
    ring
  have h02 : (2⁻¹ : ℂ) * (star (f 2) ⬝ᵥ (H *ᵥ f 0)) = 0 := by
    rw [hf0, hf_2, hdot2, Pi.smul_apply, smul_eq_mul, hv2]; ring
  have h10 : (2⁻¹ : ℂ) * (star (f 0) ⬝ᵥ (H *ᵥ f 1)) = 0 := by
    rw [hf1, hf_0, hdot0]
    simp only [Pi.smul_apply, smul_eq_mul, hv0, hv1]
    ring
  have h11 : (2⁻¹ : ℂ) * (star (f 1) ⬝ᵥ (H *ᵥ f 1)) = (A + B) / (s₁ ^ 2 : ℝ) := by
    rw [hf1, hf_1, hdot1]
    simp only [Pi.smul_apply, smul_eq_mul, hv0, hv1]
    have h1 := hs₁; have h2 := hr2
    push_cast; field_simp; rw [← hnorm]; ring
  have h12 : (2⁻¹ : ℂ) * (star (f 2) ⬝ᵥ (H *ᵥ f 1)) = C / (s₁ : ℂ) := by
    rw [hf1, hf_2, hdot2, Pi.smul_apply, smul_eq_mul, hv2]
    have h1 := hs₁; push_cast; field_simp
  have h20 : (2⁻¹ : ℂ) * (star (f 0) ⬝ᵥ (H *ᵥ f 2)) = 0 := by
    rw [hf2, hf_0, hdot0, hv0, hv1]; ring
  have h21 : (2⁻¹ : ℂ) * (star (f 1) ⬝ᵥ (H *ᵥ f 2)) = conj C / (s₁ : ℂ) := by
    rw [hf2, hf_1, hdot1, hv0, hv1]
    have h1 := hs₁; have h2 := hr2
    push_cast; field_simp; rw [← hnorm]; ring
  have h22 : (2⁻¹ : ℂ) * (star (f 2) ⬝ᵥ (H *ᵥ f 2)) = D := by
    rw [hf2, hf_2, hdot2, hv2]; ring
  ext j k; fin_cases j <;> fin_cases k
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

/-- The `3 × 3` Hermitian matrix `\eqref{eq:hermitian-matrix}` of `ω + dd^c V` in
`(e_⊥, e_r, e_w)` on `ξ ≠ 0`. -/
theorem frameHermitianMatrix_perturbedForm_extendRadialFiberPotential
    (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c) (z : puncturedBaseOpen) :
    frameHermitianMatrix
        (SmoothForm.mpullback trivChartMap contMDiff_trivChartMap_real
          (ω₀.perturbedForm (extendRadialFiberPotential V hV hV_neg hV_pos)))
        z (positivityTestFrame z) =
      positivityMatrix V (logRadialCoord z) (ellipticProj (z.1 2)) := by
  set x := logRadialCoord z; set μ := muCoord x; set w := ellipticProj (z.1 2)
  set r2 : ℝ := ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2; have hμ := muCoord_pos x
  have hp : 0 < μ * (1 - μ) := mul_pos hμ (sub_pos.mpr (muCoord_lt_one x))
  have hnorm : z.1 0 * conj (z.1 0) + z.1 1 * conj (z.1 1) = (r2 : ℂ) := by
    simp only [r2, ← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_add]
  have halg := frame_eval_block_alg z.1 (r2 : ℂ) (Real.sqrt μ) (Real.sqrt (μ * (1 - μ)))
    ((μ + deriv (fun s ↦ V s w) x : ℝ) : ℂ)
    ((deriv (fun s ↦ deriv (fun r ↦ V r w) s) x - deriv (fun s ↦ V s w) x : ℝ) : ℂ)
    ((μ : ℂ) + deriv (fun s ↦ fiberDelBar (V s) w) x) ((1 + fiberLaplacian (V x) w : ℝ) : ℂ)
    _ (Complex.ofReal_ne_zero.mpr ((mem_puncturedBaseOpen_iff z.1).mp z.2))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne')
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne') hnorm
    (hermMat_mpullback_trivChartMap_perturbedForm_entries V hV hV_neg hV_pos z)
  dsimp only at halg
  rw [frameHermitianMatrix, show positivityTestFrame z =
      ![(((Real.sqrt μ)⁻¹ : ℝ) : ℂ) • ![-conj (z.1 1), conj (z.1 0), 0],
        (((Real.sqrt (μ * (1 - μ)))⁻¹ : ℝ) : ℂ) • ![z.1 0, z.1 1, 0], stdReVec 2] from
      funext fun j ↦ by fin_cases j <;> simp [positivityTestFrame, μ, x], halg]
  ext j k; fin_cases j <;> fin_cases k <;> try rfl
  · dsimp [positivityMatrix]; rw [Real.sq_sqrt hμ.le, Complex.ofReal_div]
  · dsimp [positivityMatrix]
    rw [Real.sq_sqrt hp.le, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_add,
      Complex.ofReal_sub]; ring
  · dsimp [positivityMatrix]
    rw [map_add, Complex.conj_ofReal, ← deriv_fiberDel_eq_conj V hV x w]

/-! ### 3. The Positivity Criterion (`\cref{lem:positivity}`, `\eqref{eq:three-minors}`) -/

private lemma pointwise_pos_mpullback_iff {E E' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace N]
    [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N] {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) {σ : SmoothTwoForm 𝓘(ℝ, E') N} (z : M) :
    (∀ v : TangentSpace 𝓘(ℝ, E') (f z), v ≠ 0 →
      0 < σ.eval₂ (f z) v (SmoothAlmostComplexStructure.ofComplexManifold E' N (f z) v)) ↔
    (∀ u : TangentSpace 𝓘(ℝ, E) z, u ≠ 0 →
      0 < (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff σ).eval₂ z u
        (SmoothAlmostComplexStructure.ofComplexManifold E M z u)) := by
  have hfR := hf.restrictScalars ℝ; have hinv := hfR.isInvertible_mfderiv (by simp) z
  have hcomm := (isPseudoholomorphic_iff.mp (isPseudoholomorphic_ofComplexManifold_iff.mpr
    (hf.contMDiff.mdifferentiable (by simp))) z).mfderiv_apply_commute
  refine ⟨fun h u hu ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [SmoothForm.eval₂_mpullback, hcomm u]
    exact h _ fun h0 ↦ hu ((injective_iff_map_eq_zero _).mp hinv.injective u h0)
  · obtain ⟨u, rfl⟩ := hinv.surjective v
    rw [← hcomm u, ← SmoothForm.eval₂_mpullback f hfR.contMDiff]
    exact h u fun h0 ↦ hv (by simp [h0])

private def positivityFrameEquiv (z : puncturedBaseOpen) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  let μ := muCoord (logRadialCoord z); let s₀ : ℂ := (Real.sqrt μ : ℂ)
  let s₁ : ℂ := (Real.sqrt (μ * (1 - μ)) : ℂ)
  let r2 : ℂ := ((‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 : ℝ) : ℂ)
  have hμ := muCoord_pos (logRadialCoord z)
  have hp : 0 < μ * (1 - μ) := mul_pos hμ (sub_pos.mpr (muCoord_lt_one _))
  have hs₀ : s₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne'
  have hs₁ : s₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hr2 : r2 ≠ 0 := Complex.ofReal_ne_zero.mpr ((mem_puncturedBaseOpen_iff z.1).mp z.2)
  have hnorm : z.1 0 * conj (z.1 0) + z.1 1 * conj (z.1 1) = r2 := by
    simp only [r2, ← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_add]
  have hpf0 : positivityTestFrame z 0 = s₀⁻¹ • ![-conj (z.1 1), conj (z.1 0), 0] := by
    simp [positivityTestFrame, s₀, μ]
  have hpf1 : positivityTestFrame z 1 = s₁⁻¹ • ![z.1 0, z.1 1, 0] := by
    simp [positivityTestFrame, s₁, μ]
  have hpf2 : positivityTestFrame z 2 = stdReVec 2 := rfl
  { toFun := fun w ↦ w 0 • positivityTestFrame z 0 + w 1 • positivityTestFrame z 1 +
      w 2 • positivityTestFrame z 2
    invFun := fun v ↦ ![s₀ * r2⁻¹ * (-z.1 1 * v 0 + z.1 0 * v 1),
      s₁ * r2⁻¹ * (conj (z.1 0) * v 0 + conj (z.1 1) * v 1), v 2]
    map_add' := fun _ _ ↦ by
      ext k; fin_cases k <;> dsimp [positivityTestFrame] <;> simp [stdReVec_apply] <;> ring
    map_smul' := fun _ _ ↦ by
      ext k; fin_cases k <;> dsimp [positivityTestFrame] <;> simp [stdReVec_apply] <;> ring
    left_inv := fun w ↦ by
      ext k; fin_cases k <;>
        simp only [hpf0, hpf1, hpf2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, stdReVec_apply] <;> simp
      · field_simp; rw [← hnorm]; ring
      · field_simp; rw [← hnorm]; ring
    right_inv := fun v ↦ by
      ext k; fin_cases k <;>
        simp only [hpf0, hpf1, hpf2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, stdReVec_apply] <;> simp
      · field_simp; rw [← hnorm]; ring
      · field_simp; rw [← hnorm]; ring }

private lemma frameHermitianMatrix_posDef_iff
    {σ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) puncturedBaseOpen}
    (hσ : σ.Invariant
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) puncturedBaseOpen))
    (z : puncturedBaseOpen) :
    (frameHermitianMatrix σ z (positivityTestFrame z)).PosDef ↔
      ∀ u : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z, u ≠ 0 → 0 < σ.eval₂ z u
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) puncturedBaseOpen z u) := by
  have hH : (frameHermitianMatrix σ z (positivityTestFrame z)).IsHermitian := by
    have hHσ := hermMat_isHermitian hσ z
    have he (a b : Fin 3) : conj (hermMat σ z b a) = hermMat σ z a b := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHσ.eq a) b
    ext j k
    rw [Matrix.conjTranspose_apply, frameHermitianMatrix, Matrix.of_apply, Matrix.of_apply]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, Complex.star_def,
      map_mul, map_inv₀, map_add, Complex.conj_ofNat, Complex.conj_conj, he]; ring
  rw [Matrix.posDef_iff_dotProduct_mulVec, and_iff_right hH]
  have hdot (w : Fin 3 → ℂ) : let u := positivityFrameEquiv z (fun j ↦ conj (w j))
      star w ⬝ᵥ (frameHermitianMatrix σ z (positivityTestFrame z) *ᵥ w) =
        (((2⁻¹ : ℝ) * σ.eval₂ z u (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
          puncturedBaseOpen z u) : ℝ) : ℂ) := by
    intro u; let uT : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z := u
    have hu : u = conj (w 0) • positivityTestFrame z 0 + conj (w 1) • positivityTestFrame z 1 +
        conj (w 2) • positivityTestFrame z 2 := rfl
    have hJu : SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) puncturedBaseOpen z uT =
        (Complex.I • u : Fin 3 → ℂ) := SmoothAlmostComplexStructure.ofComplexManifold_apply z u
    rw [show star w ⬝ᵥ (frameHermitianMatrix σ z (positivityTestFrame z) *ᵥ w) =
        (2⁻¹ : ℂ) * (star u ⬝ᵥ (hermMat σ z *ᵥ u)) by
      rw [hu]; simp [frameHermitianMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring,
      dotProduct_star_hermMat_mulVec hσ z u u, SmoothBundleForm.eval₂_self σ z u,
      Complex.ofReal_zero, mul_zero, add_zero]
    change _ = (((2⁻¹ : ℝ) * σ.eval₂ z uT _ : ℝ) : ℂ)
    rw [hJu]; push_cast; ring
  refine ⟨fun h u hu ↦ ?_, fun h w hw ↦ ?_⟩
  · let uE : Fin 3 → ℂ := u
    let w : Fin 3 → ℂ := fun j ↦ conj ((positivityFrameEquiv z).symm uE j)
    have hu_eq : positivityFrameEquiv z (fun j ↦ conj (w j)) = uE := by
      have hcw : (fun j ↦ conj (w j)) = (positivityFrameEquiv z).symm uE :=
        funext fun j ↦ Complex.conj_conj _
      rw [hcw, LinearEquiv.apply_symm_apply]
    have hpos := (RCLike.pos_iff.mp (@h w fun h0 ↦ hu <| by
      have hu0 : uE = 0 := by
        rw [← hu_eq, show (fun j ↦ conj (w j)) = 0 from funext fun j ↦ by simp [h0]]
        exact (positivityFrameEquiv z).map_zero
      exact hu0)).1
    rw [hdot w, hu_eq] at hpos
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2⁻¹)).mp (by simpa [uE] using hpos)
  · have hu_ne : positivityFrameEquiv z (fun j ↦ conj (w j)) ≠ 0 := fun h0 ↦ hw <| by
      ext j; have hj := congrFun ((positivityFrameEquiv z).injective (by simpa using h0)) j
      simpa using congrArg conj hj
    rw [hdot w, RCLike.pos_iff]
    exact ⟨by simpa using mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) (h _ hu_ne), by simp⟩

private lemma posDef_blockDiag_iff {α β ρ : ℝ} {γ : ℂ} (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hM : M = !![(α : ℂ), 0, 0; 0, (β : ℂ), γ; 0, conj γ, (ρ : ℂ)]) :
    M.PosDef ↔ 0 < ρ ∧ 0 < α ∧ 0 < β * ρ - ‖γ‖ ^ 2 := by
  subst hM
  set M0 : Matrix (Fin 3) (Fin 3) ℂ := !![(α : ℂ), 0, 0; 0, (β : ℂ), γ; 0, conj γ, (ρ : ℂ)]
  rw [Matrix.posDef_iff_dotProduct_mulVec,
    and_iff_right (by ext j k; fin_cases j <;> fin_cases k <;> simp [M0])]
  have hq (v : Fin 3 → ℂ) : (ρ : ℂ) * (star v ⬝ᵥ (M0 *ᵥ v)) =
      ((ρ * α * ‖v 0‖ ^ 2 + (β * ρ - ‖γ‖ ^ 2) * ‖v 1‖ ^ 2 +
        ‖conj γ * v 1 + (ρ : ℂ) * v 2‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [M0, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      Pi.star_apply, Complex.star_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, zero_mul, mul_zero, add_zero,
      zero_add, sub_zero] <;> ring
  refine ⟨fun h ↦ ?_, fun ⟨hρ, hα, hdet⟩ v hv ↦ ?_⟩
  · have hρ' : 0 < ρ := by simpa [M0, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using
      (RCLike.pos_iff.mp (@h ![0, 0, 1] fun h0 ↦ one_ne_zero (congrFun h0 2))).1
    have hα' : 0 < α := by simpa [M0, dotProduct, Matrix.mulVec, Fin.sum_univ_three] using
      (RCLike.pos_iff.mp (@h ![1, 0, 0] fun h0 ↦ one_ne_zero (congrFun h0 0))).1
    have h1 := (RCLike.pos_iff.mp (@h ![0, (ρ : ℂ), -conj γ] fun h0 ↦ hρ'.ne'
      (Complex.ofReal_eq_zero.mp (congrFun h0 1)))).1
    have hid : ρ * (star ![0, (ρ : ℂ), -conj γ] ⬝ᵥ (M0 *ᵥ ![0, (ρ : ℂ), -conj γ])).re =
        (β * ρ - ‖γ‖ ^ 2) * ρ ^ 2 := by
      have h := congrArg Complex.re (hq ![0, (ρ : ℂ), -conj γ])
      rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at h
      rw [h]; simp; ring
    exact ⟨hρ', hα', (mul_pos_iff_of_pos_right (sq_pos_of_pos hρ')).mp (hid ▸ mul_pos hρ' h1)⟩
  · have him : ρ * (star v ⬝ᵥ (M0 *ᵥ v)).im = 0 := by
      have h := congrArg Complex.im (hq v)
      rw [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero] at h; exact h
    have hre : ρ * (star v ⬝ᵥ (M0 *ᵥ v)).re = ρ * α * ‖v 0‖ ^ 2 +
        (β * ρ - ‖γ‖ ^ 2) * ‖v 1‖ ^ 2 + ‖conj γ * v 1 + (ρ : ℂ) * v 2‖ ^ 2 := by
      have h := congrArg Complex.re (hq v)
      rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at h; exact h
    have h0 := mul_nonneg (mul_nonneg hρ.le hα.le) (sq_nonneg ‖v 0‖)
    have h1 := mul_nonneg hdet.le (sq_nonneg ‖v 1‖)
    have h2 := sq_nonneg ‖conj γ * v 1 + (ρ : ℂ) * v 2‖
    have hsum : 0 < ρ * α * ‖v 0‖ ^ 2 + (β * ρ - ‖γ‖ ^ 2) * ‖v 1‖ ^ 2 +
        ‖conj γ * v 1 + (ρ : ℂ) * v 2‖ ^ 2 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hv; fin_cases k <;> dsimp at hk
      · have := mul_pos (mul_pos hρ hα) (sq_pos_of_pos (norm_pos_iff.mpr hk)); linarith
      · have := mul_pos hdet (sq_pos_of_pos (norm_pos_iff.mpr hk)); linarith
      · by_cases hv1 : v 1 = 0
        · have h2p : 0 < ‖conj γ * v 1 + (ρ : ℂ) * v 2‖ ^ 2 := by
            rw [hv1, mul_zero, zero_add]
            have hne := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') hk
            exact sq_pos_of_pos (norm_pos_iff.mpr hne)
          linarith
        · have := mul_pos hdet (sq_pos_of_pos (norm_pos_iff.mpr hv1)); linarith
    exact RCLike.pos_iff.mpr ⟨(mul_pos_iff_of_pos_left hρ).mp (hre.symm ▸ hsum),
      (mul_eq_zero.mp him).resolve_left hρ.ne'⟩

/-- Pointwise positivity criterion `\eqref{eq:three-minors}` at `hopfTrivMap (ξ, w)` with
`ξ ≠ 0`. -/
theorem perturbedForm_extendRadialFiberPotential_pos_iff_ne (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c) {ξ : Fin 2 → ℂ} (hξ : ξ ≠ 0)
    (w : EllipticFiber) :
    let V_ext := extendRadialFiberPotential V hV hV_neg hV_pos
    let x := Real.log (‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2)
    (∀ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) (hopfTrivMap (ξ, w)), v ≠ 0 →
      0 < (ω₀.perturbedForm V_ext).eval₂ (hopfTrivMap (ξ, w)) v
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold
          (hopfTrivMap (ξ, w)) v)) ↔
      0 < 1 + fiberLaplacian (V x) w ∧ 0 < muCoord x + deriv (fun s ↦ V s w) x ∧
        0 < QOp V x w := by
  intro V_ext x; induction w using Quotient.inductionOn with | h w₀ =>
  let z : puncturedBaseOpen := ⟨![ξ 0, ξ 1, w₀],
    by rw [mem_puncturedBaseOpen_iff]; exact ((xiNormSq_pos_iff ξ).mpr hξ).ne'⟩
  have hinv := SmoothTwoForm.isRealOneOne_iff.mp ((ω₀_isRealOneOne.perturbedForm V_ext)
    |>.mpullback_of_holomorphic isLocalDiffeomorph_trivChartMap.contMDiff)
  rw [← show trivChartMap z = hopfTrivMap (ξ, ellipticProj w₀) from by
      rw [trivChartMap_apply, trivCoordMap_def, trivLift_def, trivCoord_apply]
      exact congrArg hopfTrivMap (Prod.ext (funext fun j ↦ by fin_cases j <;> rfl) rfl),
    pointwise_pos_mpullback_iff isLocalDiffeomorph_trivChartMap z,
    ← frameHermitianMatrix_posDef_iff hinv z,
    frameHermitianMatrix_perturbedForm_extendRadialFiberPotential V hV hV_neg hV_pos z,
    show logRadialCoord z = x by simp [z, x]]
  change (positivityMatrix V x (ellipticProj w₀)).PosDef ↔ _
  set w := ellipticProj w₀; set μ := muCoord x; have hμ := muCoord_pos x
  have hprod : 0 < μ * (1 - μ) := mul_pos hμ (sub_pos.mpr (muCoord_lt_one x))
  have hpm : positivityMatrix V x w =
      !![(((μ + deriv (fun s ↦ V s w) x) / μ : ℝ) : ℂ), 0, 0;
        0, (((μ + deriv (fun s ↦ deriv (fun r ↦ V r w) s) x) / (μ * (1 - μ)) : ℝ) : ℂ),
        ((μ : ℂ) + deriv (fun s ↦ fiberDelBar (V s) w) x) / (Real.sqrt (μ * (1 - μ)) : ℂ);
        0, conj (((μ : ℂ) + deriv (fun s ↦ fiberDelBar (V s) w) x) /
          (Real.sqrt (μ * (1 - μ)) : ℂ)), ((1 + fiberLaplacian (V x) w : ℝ) : ℂ)] := by
    ext j k; fin_cases j <;> fin_cases k <;> try rfl
    change ((μ : ℂ) + deriv (fun s ↦ fiberDel (V s) w) x) / _ = conj ((_ + _) / _)
    rw [map_div₀, map_add, Complex.conj_ofReal, Complex.conj_ofReal,
      ← deriv_fiberDel_eq_conj V hV]
  rw [posDef_blockDiag_iff _ hpm, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hprod.le]
  have hde (hρ : 0 < 1 + fiberLaplacian (V x) w) :
      (μ + deriv (fun s ↦ deriv (fun r ↦ V r w) s) x) / (μ * (1 - μ)) *
          (1 + fiberLaplacian (V x) w) -
        ‖(μ : ℂ) + deriv (fun s ↦ fiberDelBar (V s) w) x‖ ^ 2 / (μ * (1 - μ)) =
      (1 + fiberLaplacian (V x) w) / (μ * (1 - μ)) * QOp V x w := by
    rw [QOp_def]; have := hρ.ne'; field_simp; ring
  refine ⟨fun ⟨hρ, hα, hd⟩ ↦ ⟨hρ, (div_pos_iff_of_pos_right hμ).mp hα,
      (mul_pos_iff_of_pos_left (div_pos hρ hprod)).mp (hde hρ ▸ hd)⟩,
    fun ⟨hρ, hVx, hQ⟩ ↦ ⟨hρ, div_pos hVx hμ, (hde hρ).symm ▸ mul_pos (div_pos hρ hprod) hQ⟩⟩

/-- Pointwise positivity along the zero section `ξ = 0` is equivalent to
`1 + V_{w \bar w} > 0`. -/
theorem perturbedForm_extendRadialFiberPotential_pos_iff_zero (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c)
    {x₀ : ℝ} (hx₀ : ∀ x ≤ x₀, ∀ w, V x w = V x₀ w) (w : EllipticFiber) :
    let V_ext := extendRadialFiberPotential V hV hV_neg hV_pos
    (∀ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) (hopfTrivMap (0, w)), v ≠ 0 →
      0 < (ω₀.perturbedForm V_ext).eval₂ (hopfTrivMap (0, w)) v
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold
          (hopfTrivMap (0, w)) v)) ↔
      0 < 1 + fiberLaplacian (V x₀) w := by
  intro V_ext; induction w using Quotient.inductionOn with | h w₀ =>
  let z : fullBaseOpen := ⟨![0, 0, w₀], mem_fullBaseOpen _⟩
  let trivFullMap : fullBaseOpen → HopfThreefold := fun y ↦ trivCoordMap y.1
  have htriv_hol : IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ trivFullMap :=
    isLocalDiffeomorph_trivCoordMap_open fullBaseOpen
  have htriv_R : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ trivFullMap := by
    simpa only [modelWithCornersSelf_restrictScalars] using (htriv_hol.restrictScalars ℝ).contMDiff
  have hz0 : (‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2) < Real.exp x₀ := by simpa [z] using Real.exp_pos x₀
  have hev_V : extZero (vPullChart V hV hV_neg hV_pos fullBaseOpen : fullBaseOpen → ℝ) =ᶠ[𝓝 z.1]
      fun u ↦ V x₀ (ellipticProj (u 2)) := by
    filter_upwards [(isOpen_Iio.preimage contDiff_baseNormSq.continuous).mem_nhds hz0] with u hu
    rw [extZero_of_mem _ (mem_fullBaseOpen u), vPullChart_apply, trivCoordMap_def, trivLift_def,
      trivCoord_apply]
    by_cases hξ : (fun j : Fin 2 ↦ u j.castSucc) = 0
    · rw [hξ, extendRadialFiberPotential_apply_zero V hV hV_neg hV_pos hx₀]
    · rw [extendRadialFiberPotential_apply_ne V hV hV_neg hV_pos hξ]
      exact hx₀ _ ((Real.log_lt_iff_lt_exp ((xiNormSq_pos_iff _).mpr hξ)).mpr hu).le _
  have hcomp2 (g : ℂ → ℂ) (y v : Fin 3 → ℂ) (hg : DifferentiableAt ℝ g (y 2)) :
      fderiv ℝ (fun u : Fin 3 → ℂ ↦ g (u 2)) y v = fderiv ℝ g (y 2) (v 2) :=
    congrArg (fun L ↦ L v) (hg.hasFDerivAt.comp y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 2).hasFDerivAt).fderiv
  have hw_V (y : Fin 3 → ℂ) (b : Fin 3) : wirtDel (fun u ↦ (V x₀ (ellipticProj (u 2)) : ℂ)) y b =
      if b = 2 then fiberDel (V x₀) (ellipticProj (y 2)) else 0 := by
    have hGx : DifferentiableAt ℝ (fun t : ℂ ↦ V x₀ (ellipticProj t)) (y 2) :=
      ((contDiff_liftPotential V hV).comp
        ((contDiff_const (c := x₀)).prodMk contDiff_id)).differentiable (by simp) (y 2)
    have hGc : DifferentiableAt ℝ (fun t : ℂ ↦ (V x₀ (ellipticProj t) : ℂ)) (y 2) :=
      Complex.ofRealCLM.differentiableAt.comp (y 2) hGx
    have hf_re (d : ℂ) : fderiv ℝ (fun t : ℂ ↦ (V x₀ (ellipticProj t) : ℂ)) (y 2) d =
        (fderiv ℝ (fun t : ℂ ↦ V x₀ (ellipticProj t)) (y 2) d : ℂ) :=
      congrArg (fun L ↦ L d) (Complex.ofRealCLM.hasFDerivAt.comp (y 2) hGx.hasFDerivAt).fderiv
    rw [wirtDel_def, hcomp2 (fun t : ℂ ↦ (V x₀ (ellipticProj t) : ℂ)) y (stdReVec b) hGc,
      hcomp2 (fun t : ℂ ↦ (V x₀ (ellipticProj t) : ℂ)) y (stdImVec b) hGc, hf_re, hf_re]
    by_cases hb : b = 2 <;>
      simp [hb, Ne.symm, fiberDel_def, fiberDerivRe_ellipticProj, fiberDerivIm_ellipticProj]
  have hwb2 (a : Fin 3) : wirtDelBar (fun y : Fin 3 → ℂ ↦ fiberDel (V x₀) (ellipticProj (y 2)))
      z.1 a = if a = 2 then (fiberLaplacian (V x₀) (ellipticProj w₀) : ℂ) else 0 := by
    have hfd : DifferentiableAt ℝ (fun t : ℂ ↦ fiberDel (V x₀) (ellipticProj t)) w₀ :=
      ((contDiff_liftFiberDel V hV).comp
        ((contDiff_const (c := x₀)).prodMk contDiff_id)).differentiable (by simp) w₀
    rw [wirtDelBar_def, hcomp2 _ z.1 (stdReVec a) hfd, hcomp2 _ z.1 (stdImVec a) hfd]
    by_cases ha : a = 2 <;> [(subst ha; simp [z, wirtDelBar_fiberDel_coord2 V hV x₀ w₀]);
      simp [ha, Ne.symm ha]]
  have hmat (a b : Fin 3) :
      hermMat (SmoothForm.mpullback trivFullMap htriv_R (ω₀.perturbedForm V_ext)) z a b =
        if a = 2 ∧ b = 2 then 2 * ((1 + fiberLaplacian (V x₀) (ellipticProj w₀) : ℝ) : ℂ)
        else if a = b then 2 else 0 := by
    have hpull : SmoothForm.mpullback trivFullMap htriv_R (ω₀.perturbedForm V_ext) =
        SmoothForm.mpullback (fun y : fullBaseOpen ↦ trivCoordMap y.1)
          (contMDiff_trivCoordMap_real.comp contMDiff_subtype_val) α +
        SmoothForm.mpullback (fun y : fullBaseOpen ↦ trivCoordMap y.1)
          (contMDiff_trivCoordMap_real.comp contMDiff_subtype_val) β +
        realIDelDelBar (Fin 3 → ℂ) (vPullChart V hV hV_neg hV_pos fullBaseOpen) := by
      rw [SmoothTwoForm.perturbedForm_def, ω₀_def, map_add, map_add,
        TauCeti.mpullback_realIDelDelBar htriv_hol.contMDiff]
      dsimp only [trivFullMap, V_ext]; rw [← vPullChart_def]
    have hev_w : (fun y ↦ wirtDel (fun u ↦ (extZero (F := ℝ)
        (vPullChart V hV hV_neg hV_pos fullBaseOpen : fullBaseOpen → ℝ) u : ℂ)) y b) =ᶠ[𝓝 z.1]
        fun y ↦ if b = 2 then fiberDel (V x₀) (ellipticProj (y 2)) else 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hev_V] with y hy
      rw [wirtDel_congr_of_eventuallyEq (hy.mono fun _ h ↦ congrArg Complex.ofReal h) b, hw_V]
    rw [hpull, hermMat_add, hermMat_add, Matrix.add_apply, Matrix.add_apply,
      mpullback_trivMap_α fullBaseOpen, hermMat_realIDelDelBar_uPullFun_explicit,
      hermMat_mpullback_trivMap_β, wirtDel_uPullFun, wirtDel_uPullFun, hermMat_realIDelDelBar,
      wirtDelBar_congr_of_eventuallyEq hev_w a]
    fin_cases a <;> fin_cases b <;>
      simp [z, hwb2, Complex.ofReal_add, Complex.ofReal_one, mul_add]
  have hinv := SmoothTwoForm.isRealOneOne_iff.mp ((ω₀_isRealOneOne.perturbedForm V_ext)
    |>.mpullback_of_holomorphic htriv_hol.contMDiff)
  have heval (u : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z) :
      (SmoothForm.mpullback trivFullMap htriv_R (ω₀.perturbedForm V_ext)).eval₂ z u
          (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) fullBaseOpen z u) =
        2 * ‖(u : Fin 3 → ℂ) 0‖ ^ 2 + 2 * ‖(u : Fin 3 → ℂ) 1‖ ^ 2 +
          2 * (1 + fiberLaplacian (V x₀) (ellipticProj w₀)) * ‖(u : Fin 3 → ℂ) 2‖ ^ 2 := by
    let uE : Fin 3 → ℂ := u
    have hJu : SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) fullBaseOpen z u =
        (Complex.I • uE : Fin 3 → ℂ) := SmoothAlmostComplexStructure.ofComplexManifold_apply z uE
    have hd := dotProduct_star_hermMat_mulVec hinv z uE uE
    rw [SmoothBundleForm.eval₂_self _ z uE, Complex.ofReal_zero, mul_zero, add_zero] at hd
    have hd_re : (star uE ⬝ᵥ (hermMat (SmoothForm.mpullback trivFullMap htriv_R
        (ω₀.perturbedForm V_ext)) z *ᵥ uE)).re =
        (SmoothForm.mpullback trivFullMap htriv_R (ω₀.perturbedForm V_ext)).eval₂
          z uE (Complex.I • uE) := by
      simpa using congrArg Complex.re hd
    change (SmoothForm.mpullback trivFullMap htriv_R (ω₀.perturbedForm V_ext)).eval₂
      z uE (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) fullBaseOpen z u) = _
    have hmat_fn : hermMat (SmoothForm.mpullback trivFullMap htriv_R (ω₀.perturbedForm V_ext)) z =
        Matrix.of fun a b : Fin 3 ↦
          if a = 2 ∧ b = 2 then
            2 * ((1 + fiberLaplacian (V x₀) (ellipticProj w₀) : ℝ) : ℂ)
          else if a = b then 2 else 0 := Matrix.ext fun a b ↦ hmat a b
    rw [hJu, ← hd_re, hmat_fn]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply, Pi.star_apply,
      Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  rw [← show trivFullMap z = hopfTrivMap (0, ellipticProj w₀) from by
      change trivCoordMap z.1 = hopfTrivMap (0, ellipticProj w₀)
      rw [trivCoordMap_def, trivLift_def, trivCoord_apply]
      exact congrArg hopfTrivMap (Prod.ext (funext fun j ↦ by fin_cases j <;> rfl) rfl),
    pointwise_pos_mpullback_iff htriv_hol z]
  refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
  · let e2T : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z := stdReVec 2
    have hpos := h e2T fun h0 ↦ by
      have h2 : (stdReVec (2 : Fin 3) 2) = (0 : ℂ) := congrFun h0 2
      simp [stdReVec_apply] at h2
    rw [heval e2T] at hpos
    simp only [e2T, stdReVec_apply, Fin.reduceEq, ↓reduceIte, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero, zero_add, norm_one, one_pow, mul_one] at hpos
    linarith
  · let uE : Fin 3 → ℂ := u
    have huE : uE ≠ 0 := hu
    obtain ⟨k, hk⟩ := Function.ne_iff.mp huE
    change 0 < (SmoothForm.mpullback trivFullMap htriv_R (ω₀.perturbedForm V_ext)).eval₂ z u
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) fullBaseOpen z u)
    rw [heval u]
    have hnn0 : 0 ≤ 2 * ‖(u : Fin 3 → ℂ) 0‖ ^ 2 := by positivity
    have hnn1 : 0 ≤ 2 * ‖(u : Fin 3 → ℂ) 1‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ 2 * (1 + fiberLaplacian (V x₀) (ellipticProj w₀)) *
        ‖(u : Fin 3 → ℂ) 2‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hk_pos : 0 < ‖(u : Fin 3 → ℂ) 0‖ ^ 2 ∨ 0 < ‖(u : Fin 3 → ℂ) 1‖ ^ 2 ∨
        0 < ‖(u : Fin 3 → ℂ) 2‖ ^ 2 := by
      fin_cases k
      · exact Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hk))
      · exact Or.inr (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hk)))
      · exact Or.inr (Or.inr (sq_pos_of_pos (norm_pos_iff.mpr hk)))
    rcases hk_pos with h0 | h1 | h2
    · linarith
    · linarith
    · have h1L : 0 < 1 + fiberLaplacian (V x₀) (ellipticProj w₀) := h
      nlinarith

/-- Positivity holds automatically where `extendRadialFiberPotential` is locally constant. -/
theorem perturbedForm_extendRadialFiberPotential_pos_outside (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c)
    {x₁ c : ℝ} (hx₁ : ∀ x ≥ x₁, ∀ w, V x w = c) {p : HopfThreefold}
    (hp : p ∉ hopfProjPlane ⁻¹' ((affineChart (K := ℂ) 0).symm ''
      {ξ : Fin 2 → ℂ | ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 ≤ Real.exp x₁})) :
    let V_ext := extendRadialFiberPotential V hV hV_neg hV_pos
    ∀ v : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) p, v ≠ 0 →
      0 < (ω₀.perturbedForm V_ext).eval₂ p v
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) HopfThreefold p v) := by
  intro V_ext
  obtain ⟨U, z₀, ψ, _, hzψ, hψ⟩ :=
    exists_holomorphicChart (E := Fin 3 → ℂ) (M := HopfThreefold) (Module.finrank_fin_fun ℂ) p
  rw [← hzψ, pointwise_pos_mpullback_iff hψ z₀]
  have hψR : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ ψ := (hψ.restrictScalars ℝ).contMDiff
  have hev_c : extZero ((V_ext.comp ⟨ψ, hψR⟩ : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) :
      U → ℝ) =ᶠ[𝓝 z₀.1] fun _ ↦ c := by
    have h1 : ∀ᶠ y : U in 𝓝 z₀, V_ext (ψ y) = c := hψR.continuous.continuousAt.eventually
      (extendRadialFiberPotential_eventuallyEq_const V hV hV_neg hV_pos hx₁ (hzψ ▸ hp))
    obtain ⟨t, ht_sub, ht_open, hzt⟩ := eventually_nhds_iff.mp h1
    obtain ⟨V₀, hV₀_open, hV₀_eq⟩ := isOpen_induced_iff.mp ht_open
    have hzV : z₀.1 ∈ V₀ := by rw [← Set.mem_preimage, hV₀_eq]; exact hzt
    filter_upwards [U.isOpen.mem_nhds z₀.2, hV₀_open.mem_nhds hzV] with u huU huV
    rw [extZero_of_mem _ huU]; exact ht_sub ⟨u, huU⟩ (by rw [← hV₀_eq]; exact huV)
  have hmat0 : hermMat (realIDelDelBar (Fin 3 → ℂ) (V_ext.comp ⟨ψ, hψR⟩)) z₀ =
      hermMat (realIDelDelBar (Fin 3 → ℂ) (ContMDiffMap.const c)) z₀ := by
    rw [realIDelDelBar_const]; ext a b
    have hev_w : (fun y ↦ wirtDel (fun u ↦ (extZero (F := ℝ) ((V_ext.comp ⟨ψ, hψR⟩ :
        C^∞⟮𝓘(ℝ, Fin 3 → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) : U → ℝ) u : ℂ)) y b) =ᶠ[𝓝 z₀.1]
        fun _ ↦ 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hev_c] with y hy
      rw [wirtDel_congr_of_eventuallyEq (hy.mono fun _ h ↦ congrArg Complex.ofReal h) b,
        wirtDel_const]
    rw [hermMat_realIDelDelBar, wirtDelBar_congr_of_eventuallyEq hev_w a, wirtDelBar_const,
      hermMat_apply]
    let eA : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z₀ := stdReVec a
    let eB : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z₀ := stdImVec b
    let eB0 : TangentSpace 𝓘(ℝ, Fin 3 → ℂ) z₀ := stdReVec b
    change _ = ((0 : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) U).eval₂ z₀ eA eB : ℂ) +
      Complex.I * ((0 : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) U).eval₂ z₀ eA eB0 : ℂ)
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]; simp
  intro u hu
  let uE : Fin 3 → ℂ := u
  let JuE : Fin 3 → ℂ := SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) U z₀ u
  have hdd0 := eval₂_eq_of_hermMat_eq (invariant_realIDelDelBar (V_ext.comp ⟨ψ, hψR⟩))
    (invariant_realIDelDelBar (ContMDiffMap.const c)) hmat0 uE JuE
  have hzero_eval :
      (realIDelDelBar (Fin 3 → ℂ) (V_ext.comp ⟨ψ, hψR⟩)).eval₂ z₀ u
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) U z₀ u) = 0 := by
    change (realIDelDelBar (Fin 3 → ℂ) (V_ext.comp ⟨ψ, hψR⟩)).eval₂ z₀ uE JuE = 0
    rw [hdd0, realIDelDelBar_const, SmoothBundleForm.eval₂_apply]; simp
  have heq_f : SmoothForm.mpullback ψ hψR (ω₀.perturbedForm V_ext) =
      SmoothForm.mpullback ψ hψR ω₀ + realIDelDelBar (Fin 3 → ℂ) (V_ext.comp ⟨ψ, hψR⟩) := by
    rw [SmoothTwoForm.perturbedForm_def, map_add]
    exact congrArg (SmoothForm.mpullback ψ hψR ω₀ + ·)
      (TauCeti.mpullback_realIDelDelBar hψ.contMDiff V_ext)
  rw [heq_f, SmoothBundleForm.eval₂_add, hzero_eval, add_zero]
  exact SmoothTwoForm.tames_iff.mp (isHermitian_ω₀.mpullback_of_isLocalDiffeomorph hψ).tames
    z₀ u hu

/-- The positivity criterion `\cref{lem:positivity}` (`\eqref{eq:three-minors}`) on
`HopfThreefold`. -/
theorem isHermitian_perturbedForm_extendRadialFiberPotential (V : ℝ → EllipticFiber → ℝ)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry V))
    (hV_neg : ∃ x₀, ∀ x ≤ x₀, ∀ w, V x w = V x₀ w)
    (hV_pos : ∃ x₁ c, ∀ x ≥ x₁, ∀ w, V x w = c) :
    (ω₀.perturbedForm (extendRadialFiberPotential V hV hV_neg hV_pos)).IsHermitian (Fin 3 → ℂ) ↔
      ∀ (x : ℝ) (w : EllipticFiber),
        0 < 1 + fiberLaplacian (V x) w ∧ 0 < muCoord x + deriv (fun s ↦ V s w) x ∧
          0 < QOp V x w := by
  set V_ext := extendRadialFiberPotential V hV hV_neg hV_pos
  refine ⟨fun h x w ↦ ?_, fun hcond ↦ ?_⟩
  · let ξ : Fin 2 → ℂ := ![((Real.exp (x / 2) : ℝ) : ℂ), 0]
    have hξ : ξ ≠ 0 := fun h0 ↦ (Real.exp_pos (x / 2)).ne'
      (Complex.ofReal_eq_zero.mp (congrFun h0 0))
    have hx : Real.log (‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2) = x := by
      simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, zero_pow two_ne_zero,
        add_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← Real.exp_nat_mul, Nat.cast_ofNat]
      rw [show (2 : ℝ) * (x / 2) = x by ring, Real.log_exp]
    rw [← hx]
    exact (perturbedForm_extendRadialFiberPotential_pos_iff_ne V hV hV_neg hV_pos hξ w).mp
      fun v hv ↦ SmoothTwoForm.tames_iff.mp h.tames (hopfTrivMap (ξ, w)) v hv
  · rw [SmoothTwoForm.isHermitian_iff]
    refine ⟨SmoothTwoForm.isRealOneOne_iff.mp (ω₀_isRealOneOne.perturbedForm V_ext),
      SmoothTwoForm.tames_iff.mpr fun p ↦ ?_⟩
    have ⟨x₀, hx₀⟩ := hV_neg; have ⟨x₁, c, hx₁⟩ := hV_pos
    by_cases hp_mem : p ∈ hopfProjPlane ⁻¹' ((affineChart (K := ℂ) 0).symm ''
        {ξ : Fin 2 → ℂ | ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 ≤ Real.exp x₁})
    · obtain ⟨ξ₀, _, hξp⟩ := hp_mem
      obtain ⟨⟨ξ, w⟩, rfl⟩ : p ∈ Set.range hopfTrivMap := by
        rw [range_hopfTrivMap, mem_preimage, ← hξp, Projectivization.affineChart_symm_apply,
          Projectivization.mk_mem_affineOpen_iff]; simp
      by_cases hξ : ξ = 0
      · subst hξ
        exact (perturbedForm_extendRadialFiberPotential_pos_iff_zero V hV hV_neg hV_pos hx₀ w).mpr
          (hcond x₀ w).1
      · exact (perturbedForm_extendRadialFiberPotential_pos_iff_ne V hV hV_neg hV_pos hξ w).mpr
          (hcond _ w)
    · exact perturbedForm_extendRadialFiberPotential_pos_outside V hV hV_neg hV_pos hx₁ hp_mem

end Papers.arxiv_2608_21053

end
