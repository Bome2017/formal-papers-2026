module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2603_21870.SurfaceClassesOmega

import PaperLib.Geometry.DifferentialGeometry.LorentzBoost
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Papers.arxiv_2603_21870.SmoothIsothermic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# 2D Cylinder Smooth Isothermic and Euclidean CMC Witness

This module constructs a concrete 2-dimensional (`M = ℝ × ℝ`, `I = 𝓘(ℝ, ℝ × ℝ)`) non-vacuity
witness for `arXiv:2603.21870`:

- The round cylinder in Euclidean `ℝ³ ⊂ ℙ(ℒ) ⊂ ℙ(ℝ^{4,1})` with genuine 2D closedness `dη = 0`
  (`cylEta_closed`), `cylinderSurface : SmoothIsothermicSurface (pseudoMetric 3 0) 𝓘(ℝ, ℝ × ℝ)
  (ℝ × ℝ)`, and `cylinderSurface_euclidean_cmc` (mean curvature `H = -1/2`, lightlike space-form
  vector `𝔮 = -(1/2) • v_+`).

See `Papers.arxiv_2603_21870.WitnessesLattice` for the full `ℕ²` `BacklundLattice` witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

private theorem mem_mk_submodule_2d {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : V) (hv : v ≠ 0) :
    v ∈ (Projectivization.mk ℝ v hv).submodule := by
  rw [Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self v

/-- Type of continuous linear endomorphisms of `ℝ^{4,1}`. -/
abbrev End41 : Type :=
  PseudoEuclideanSpace 3 0 →L[ℝ] PseudoEuclideanSpace 3 0

private def wedgeCLM41 :
    PseudoEuclideanSpace 3 0 →L[ℝ] PseudoEuclideanSpace 3 0 →L[ℝ] End41 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ ((pseudoMetric 3 0).wedgeSkewEndo
            (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ w)).toContinuousLinearMap
          map_add' := fun _ _ ↦ by ext y; simp [mul_add, map_add]
          map_smul' := fun _ _ ↦ by ext y; simp [Algebra.mul_smul_comm, map_smul] }
      map_add' := fun _ _ ↦ by
        ext w y; simp [add_mul, map_add, LinearMap.coe_toContinuousLinearMap']
      map_smul' := fun _ _ ↦ by
        ext w y; simp [Algebra.smul_mul_assoc, map_smul, LinearMap.coe_toContinuousLinearMap'] }

private theorem wedgeCLM41_apply (u w y : PseudoEuclideanSpace 3 0) :
    wedgeCLM41 u w y =
      (pseudoMetric 3 0).wedgeSkewEndo (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ w) y := by
  simp [wedgeCLM41, LinearMap.coe_toContinuousLinearMap']

private theorem wedgeCLM41_antisymm (u w : PseudoEuclideanSpace 3 0) :
    wedgeCLM41 u w = -wedgeCLM41 w u := by
  ext y i
  simp only [wedgeCLM41_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
    neg_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def duForm2D41CLM : End41 →L[ℝ] ((ℝ × ℝ) [⋀^Fin 1]→L[ℝ] End41) :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ) (F := End41)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) End41 (ContinuousLinearMap.fst ℝ ℝ ℝ))

private def dvForm2D41CLM : End41 →L[ℝ] ((ℝ × ℝ) [⋀^Fin 1]→L[ℝ] End41) :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ) (F := End41)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) End41 (ContinuousLinearMap.snd ℝ ℝ ℝ))

private def duForm2D41 (A : End41) : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] End41 :=
  duForm2D41CLM A

private def dvForm2D41 (B : End41) : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] End41 :=
  dvForm2D41CLM B

private theorem duForm2D41_apply (A : End41) (v : Fin 1 → ℝ × ℝ) :
    duForm2D41 A v = (v 0).1 • A := by
  change (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ) (F := End41)
    (0 : Fin 1)) (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) End41
      (ContinuousLinearMap.fst ℝ ℝ ℝ) A) v = (v 0).1 • A
  simp

private theorem dvForm2D41_apply (B : End41) (v : Fin 1 → ℝ × ℝ) :
    dvForm2D41 B v = (v 0).2 • B := by
  change (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ) (F := End41)
    (0 : Fin 1)) (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) End41
      (ContinuousLinearMap.snd ℝ ℝ ℝ) B) v = (v 0).2 • B
  simp

section Cylinder2D

private def cylBasis (i : Fin 5) : PseudoEuclideanSpace 3 0 :=
  Pi.single i 1

@[simp]
private theorem cylPseudoMetric_basis (i j : Fin 5) :
    pseudoMetric 3 0 (cylBasis i) (cylBasis j) = if i = j then signatureSign 3 0 i else 0 := by
  simp only [pseudoMetric_apply, cylBasis, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Lightlike vector `v_+ = e₀ + e₄` in `ℝ^{4,1}` for the 2D cylinder witness. -/
def cylVPlus : PseudoEuclideanSpace 3 0 := cylBasis 0 + cylBasis 4

/-- Coordinate expression for `cylVPlus`. -/
theorem cylVPlus_def :
    cylVPlus = (Pi.single 0 1 : PseudoEuclideanSpace 3 0) + Pi.single 4 1 := by rfl

/-- Lightlike vector `v_- = e₀ - e₄` in `ℝ^{4,1}` for the 2D cylinder witness. -/
def cylVMinus : PseudoEuclideanSpace 3 0 := cylBasis 0 - cylBasis 4

/-- Coordinate expression for `cylVMinus`. -/
theorem cylVMinus_def :
    cylVMinus = (Pi.single 0 1 : PseudoEuclideanSpace 3 0) - Pi.single 4 1 := by rfl

/-- `cylVPlus` is null with respect to `pseudoMetric 3 0`. -/
theorem cylVPlus_null : pseudoMetric 3 0 cylVPlus cylVPlus = 0 := by
  simp [cylVPlus, map_add]

private theorem cylVMinus_null : pseudoMetric 3 0 cylVMinus cylVMinus = 0 := by
  simp [cylVMinus, map_sub]

private theorem cylVPlus_cylVMinus_inner : pseudoMetric 3 0 cylVPlus cylVMinus = 2 := by
  simp [cylVPlus, cylVMinus, map_add, map_sub]
  norm_num

/-- `cylVPlus` is nonzero. -/
theorem cylVPlus_ne_zero : cylVPlus ≠ 0 := by
  intro h
  have h0 := congrArg (pseudoMetric 3 0 · cylVMinus) h
  rw [map_zero, cylVPlus_cylVMinus_inner] at h0
  norm_num at h0

/-- Smooth lift `σ(u, v) = v_- + cos u • e₁ + sin u • e₂ + v • e₃ - ((1 + v²) / 4) • v_+`
of the round cylinder in `ℝ³ ⊂ ℙ(ℒ) ⊂ ℙ(ℝ^{4,1})`. -/
def cylLift (p : ℝ × ℝ) : PseudoEuclideanSpace 3 0 :=
  cylVMinus + Real.cos p.1 • cylBasis 1 + Real.sin p.1 • cylBasis 2 +
    p.2 • cylBasis 3 - ((1 + p.2 ^ 2) / 4) • cylVPlus

/-- Coordinate expression for `cylLift`. -/
theorem cylLift_def (p : ℝ × ℝ) :
    cylLift p = cylVMinus + Real.cos p.1 • (Pi.single 1 1 : PseudoEuclideanSpace 3 0) +
      Real.sin p.1 • (Pi.single 2 1 : PseudoEuclideanSpace 3 0) +
      p.2 • (Pi.single 3 1 : PseudoEuclideanSpace 3 0) - ((1 + p.2 ^ 2) / 4) • cylVPlus := by rfl

/-- Partial derivative `σ_u(u, v) = -sin u • e₁ + cos u • e₂`. -/
def cylSigmaU (p : ℝ × ℝ) : PseudoEuclideanSpace 3 0 :=
  (-Real.sin p.1) • cylBasis 1 + Real.cos p.1 • cylBasis 2

/-- Coordinate expression for `cylSigmaU`. -/
theorem cylSigmaU_def (p : ℝ × ℝ) :
    cylSigmaU p = (-Real.sin p.1) • (Pi.single 1 1 : PseudoEuclideanSpace 3 0) +
      Real.cos p.1 • (Pi.single 2 1 : PseudoEuclideanSpace 3 0) := by rfl

/-- Partial derivative `σ_v(u, v) = e₃ - (v / 2) • v_+`. -/
def cylSigmaV (p : ℝ × ℝ) : PseudoEuclideanSpace 3 0 :=
  cylBasis 3 - (p.2 / 2) • cylVPlus

/-- Coordinate expression for `cylSigmaV`. -/
theorem cylSigmaV_def (p : ℝ × ℝ) :
    cylSigmaV p = (Pi.single 3 1 : PseudoEuclideanSpace 3 0) - (p.2 / 2) • cylVPlus := by rfl

/-- Coordinate expansion of `pseudoMetric 3 0` on `ℝ^{4,1}`. -/
theorem cylBilin_eq (x y : PseudoEuclideanSpace 3 0) :
    pseudoMetric 3 0 x y =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 - x 4 * y 4 := by
  simp only [pseudoMetric_apply, signatureSign_apply]
  rw [Fin.sum_univ_five]
  norm_num
  ring

/-- Inner product of `cylLift p` with `cylVPlus` equals `2`. -/
theorem cylLift_vPlus_inner (p : ℝ × ℝ) :
    pseudoMetric 3 0 (cylLift p) cylVPlus = 2 := by
  rw [cylBilin_eq]
  simp only [cylLift, cylVPlus, cylVMinus, cylBasis, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  norm_num

/-- `cylLift p` is null with respect to `pseudoMetric 3 0`. -/
theorem cylLift_null (p : ℝ × ℝ) :
    pseudoMetric 3 0 (cylLift p) (cylLift p) = 0 := by
  rw [cylBilin_eq]
  simp only [cylLift, cylVPlus, cylVMinus, cylBasis, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  norm_num
  linear_combination Real.cos_sq_add_sin_sq p.1

/-- `cylLift p` is nonzero everywhere. -/
theorem cylLift_ne_zero (p : ℝ × ℝ) : cylLift p ≠ 0 := by
  intro h
  have h0 := congrArg (pseudoMetric 3 0 · cylVPlus) h
  rw [map_zero, cylLift_vPlus_inner] at h0
  norm_num at h0

/-- `cylLift p` is orthogonal to `cylSigmaU p`. -/
theorem cylLift_ortho_u (p : ℝ × ℝ) :
    pseudoMetric 3 0 (cylLift p) (cylSigmaU p) = 0 := by
  rw [cylBilin_eq]
  simp only [cylLift, cylSigmaU, cylVPlus, cylVMinus, cylBasis, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  norm_num
  ring

/-- `cylLift p` is orthogonal to `cylSigmaV p`. -/
theorem cylLift_ortho_v (p : ℝ × ℝ) :
    pseudoMetric 3 0 (cylLift p) (cylSigmaV p) = 0 := by
  rw [cylBilin_eq]
  simp only [cylLift, cylSigmaV, cylVPlus, cylVMinus, cylBasis, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  norm_num
  ring

/-- Smoothness of `cylLift`. -/
theorem cylLift_contDiff : ContDiff ℝ ∞ cylLift := by
  have h1 : ContDiff ℝ ∞ (fun _ : ℝ × ℝ ↦ cylVMinus) := contDiff_const
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.cos p.1 • cylBasis 1) :=
    (Real.contDiff_cos.comp contDiff_fst).smul contDiff_const
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sin p.1 • cylBasis 2) :=
    (Real.contDiff_sin.comp contDiff_fst).smul contDiff_const
  have h4 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 • cylBasis 3) :=
    contDiff_snd.smul contDiff_const
  have h5 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ((1 + p.2 ^ 2) / 4) • cylVPlus) :=
    (((contDiff_const.add (contDiff_snd.pow 2)).div_const 4).smul contDiff_const)
  exact (((h1.add h2).add h3).add h4).sub h5

private theorem cylSigmaU_contDiff : ContDiff ℝ ∞ cylSigmaU :=
  ((Real.contDiff_sin.comp contDiff_fst).neg.smul contDiff_const).add
    ((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const)

private theorem cylSigmaV_contDiff : ContDiff ℝ ∞ cylSigmaV :=
  contDiff_const.sub ((contDiff_snd.div_const 2).smul contDiff_const)

private theorem hasFDerivAt_smulRight_fst (p : ℝ × ℝ) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' p.1) (v : PseudoEuclideanSpace 3 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ g q.1 • v)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (g' • v)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ g q.1)
      (g' • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hg.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h2 := h1.smul_const v
  have heq2 : ((g' • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (g' • v) :=
    ContinuousLinearMap.ext fun q ↦ by simp [smul_smul, mul_comm]
  rwa [heq2] at h2

private theorem hasFDerivAt_smulRight_snd (p : ℝ × ℝ) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' p.2) (v : PseudoEuclideanSpace 3 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ g q.2 • v)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (g' • v)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ g q.2)
      (g' • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hg.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h2 := h1.smul_const v
  have heq2 : ((g' • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (g' • v) :=
    ContinuousLinearMap.ext fun q ↦ by simp [smul_smul, mul_comm]
  rwa [heq2] at h2

/-- Fréchet derivative of `cylLift`. -/
theorem cylLift_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt cylLift
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cylSigmaU p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cylSigmaV p)) p := by
  have h1 : HasFDerivAt (fun _ : ℝ × ℝ ↦ cylVMinus) 0 p :=
    hasFDerivAt_const (𝕜 := ℝ) (E := ℝ × ℝ) cylVMinus p
  have h2 := hasFDerivAt_smulRight_fst p (Real.hasDerivAt_cos p.1) (cylBasis 1)
  have h3 := hasFDerivAt_smulRight_fst p (Real.hasDerivAt_sin p.1) (cylBasis 2)
  have h4 := hasFDerivAt_smulRight_snd p (hasDerivAt_id p.2) (cylBasis 3)
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) / 4) (p.2 / 2) p.2 := by
    have hp := ((hasDerivAt_const p.2 (1 : ℝ)).add (hasDerivAt_pow 2 p.2)).div_const 4
    convert hp using 1
    norm_num
    ring
  have h5 := hasFDerivAt_smulRight_snd p hpow cylVPlus
  refine ((((h1.add h2).add h3).add h4).sub h5).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ ?_)
  simp [cylSigmaU, cylSigmaV]
  module

private theorem cylSigmaU_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt cylSigmaU
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        ((-Real.cos p.1) • cylBasis 1 + (-Real.sin p.1) • cylBasis 2)) p := by
  have h1 := hasFDerivAt_smulRight_fst p (Real.hasDerivAt_sin p.1).neg (cylBasis 1)
  have h2 := hasFDerivAt_smulRight_fst p (Real.hasDerivAt_cos p.1) (cylBasis 2)
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  simp

private theorem cylSigmaV_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt cylSigmaV
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((-(1 / 2 : ℝ)) • cylVPlus)) p := by
  have hd : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) p.2 := by
    have hp := (hasDerivAt_id p.2).div_const 2
    have hfun : (fun x : ℝ ↦ id x / 2) = fun t : ℝ ↦ t / 2 := rfl
    rwa [hfun] at hp
  have h5 := hasFDerivAt_smulRight_snd p hd cylVPlus
  refine ((hasFDerivAt_const (𝕜 := ℝ) (E := ℝ × ℝ) (cylBasis 3) p).sub h5).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ ?_)
  simp

private def cylEtaAU (p : ℝ × ℝ) : End41 :=
  (1 / 2 : ℝ) • wedgeCLM41 (cylLift p) (cylSigmaU p)

private def cylEtaAV (p : ℝ × ℝ) : End41 :=
  -(1 / 2 : ℝ) • wedgeCLM41 (cylLift p) (cylSigmaV p)

private def cylFormRaw (p : ℝ × ℝ) : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] End41 :=
  duForm2D41 (cylEtaAU p) + dvForm2D41 (cylEtaAV p)

private theorem cylFormRaw_apply (p : ℝ × ℝ) (w : ℝ × ℝ) :
    cylFormRaw p ![w] = w.1 • cylEtaAU p + w.2 • cylEtaAV p := by
  simp [cylFormRaw, duForm2D41_apply, dvForm2D41_apply]

private theorem cylEtaAU_contDiff : ContDiff ℝ ∞ cylEtaAU :=
  ((wedgeCLM41.contDiff.comp cylLift_contDiff).clm_apply cylSigmaU_contDiff).const_smul _

private theorem cylEtaAV_contDiff : ContDiff ℝ ∞ cylEtaAV :=
  ((wedgeCLM41.contDiff.comp cylLift_contDiff).clm_apply cylSigmaV_contDiff).const_smul _

private theorem cylFormRaw_contDiff : ContDiff ℝ ∞ cylFormRaw := by
  change ContDiff ℝ ∞ (fun p ↦ duForm2D41CLM (cylEtaAU p) + dvForm2D41CLM (cylEtaAV p))
  exact (duForm2D41CLM.contDiff.comp cylEtaAU_contDiff).add
    (dvForm2D41CLM.contDiff.comp cylEtaAV_contDiff)

/-- Associated `𝔬(ℝ^{4,1})`-valued `1`-form `η` on `ℝ × ℝ` for the round cylinder. -/
def cylEta : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) End41 1 where
  val := cylFormRaw
  property := IsSmoothForm.mem_smoothBundleForms (isSmoothForm_modelSpace_iff.2 cylFormRaw_contDiff)

/-- Pointwise evaluation of `cylEta` on a tangent vector `w : ℝ × ℝ` and vector `y ∈ ℝ^{4,1}`. -/
theorem cylEta_apply (p w : ℝ × ℝ) (y : PseudoEuclideanSpace 3 0) :
    cylEta.1 p ![w] y =
      (w.1 / 2) • (pseudoMetric 3 0).wedgeSkewEndo
        (ExteriorAlgebra.ι ℝ (cylLift p) * ExteriorAlgebra.ι ℝ (cylSigmaU p)) y -
      (w.2 / 2) • (pseudoMetric 3 0).wedgeSkewEndo
        (ExteriorAlgebra.ι ℝ (cylLift p) * ExteriorAlgebra.ι ℝ (cylSigmaV p)) y := by
  change cylFormRaw p ![w] y = _
  rw [cylFormRaw_apply]
  simp only [cylEtaAU, cylEtaAV, add_apply, smul_apply, neg_smul, neg_apply, wedgeCLM41_apply]
  module

private theorem cylEtaAU_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt cylEtaAU
      ((1 / 2 : ℝ) •
        ((wedgeCLM41 (cylLift p)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            ((-Real.cos p.1) • cylBasis 1 + (-Real.sin p.1) • cylBasis 2)) +
          ((wedgeCLM41.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cylSigmaU p) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cylSigmaV p))).flip (cylSigmaU p)))) p :=
  ((wedgeCLM41.hasFDerivAt.comp p (cylLift_hasFDerivAt p)).clm_apply
    (cylSigmaU_hasFDerivAt p)).const_smul (1 / 2 : ℝ)

private theorem cylEtaAV_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt cylEtaAV
      (-(1 / 2 : ℝ) •
        ((wedgeCLM41 (cylLift p)).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((-(1 / 2 : ℝ)) • cylVPlus)) +
          ((wedgeCLM41.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cylSigmaU p) +
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cylSigmaV p))).flip (cylSigmaV p)))) p :=
  ((wedgeCLM41.hasFDerivAt.comp p (cylLift_hasFDerivAt p)).clm_apply
    (cylSigmaV_hasFDerivAt p)).const_smul (-(1 / 2 : ℝ))

private theorem cylEtaAU_fderiv (p q : ℝ × ℝ) :
    fderiv ℝ cylEtaAU p q =
      (1 / 2 : ℝ) •
        (wedgeCLM41 (q.1 • cylSigmaU p + q.2 • cylSigmaV p) (cylSigmaU p) +
          wedgeCLM41 (cylLift p)
            (q.1 • ((-Real.cos p.1) • cylBasis 1 + (-Real.sin p.1) • cylBasis 2))) := by
  rw [(cylEtaAU_hasFDerivAt p).fderiv]
  ext z i
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply,
    Pi.smul_apply, Pi.add_apply]
  rw [add_comm]
  rfl

private theorem cylEtaAV_fderiv (p q : ℝ × ℝ) :
    fderiv ℝ cylEtaAV p q =
      -(1 / 2 : ℝ) •
        (wedgeCLM41 (q.1 • cylSigmaU p + q.2 • cylSigmaV p) (cylSigmaV p) +
          wedgeCLM41 (cylLift p) (q.2 • ((-(1 / 2 : ℝ)) • cylVPlus))) := by
  rw [(cylEtaAV_hasFDerivAt p).fderiv]
  ext z i
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply,
    Pi.smul_apply, Pi.add_apply]
  rw [add_comm]
  rfl

/-- Genuine 2D exterior-derivative proof of `dη = 0` on `ℝ × ℝ` via `mextDeriv_eq_extDeriv`
and `extDeriv_apply_pair_of_differentiableAt`. -/
theorem cylEta_closed : cylEta.IsClosed := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro p
  rw [mextDeriv_eq_extDeriv]
  change extDeriv cylFormRaw p = 0
  refine ContinuousAlternatingMap.ext fun vw ↦ ContinuousLinearMap.ext fun y ↦ ?_
  have hvw : vw = ![vw 0, vw 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hvw, TauCeti.extDeriv_apply_pair_of_differentiableAt
    (cylFormRaw_contDiff.differentiable (by simp) p) (vw 0) (vw 1)]
  have hfun (w : ℝ × ℝ) :
      (fun q : ℝ × ℝ ↦ cylFormRaw q (fun _ ↦ w)) =
        fun q ↦ w.1 • cylEtaAU q + w.2 • cylEtaAV q := funext fun q ↦ by
    rw [show (fun _ : Fin 1 ↦ w) = ![w] from funext fun i ↦ by fin_cases i; rfl]
    exact cylFormRaw_apply q w
  have hder (w₁ w₂ : ℝ × ℝ) :
      fderiv ℝ (fun q : ℝ × ℝ ↦ cylFormRaw q (fun _ ↦ w₁)) p w₂ =
        w₁.1 • fderiv ℝ cylEtaAU p w₂ + w₁.2 • fderiv ℝ cylEtaAV p w₂ := by
    rw [hfun w₁]
    have hsum := (((cylEtaAU_hasFDerivAt p).const_smul w₁.1).add
      ((cylEtaAV_hasFDerivAt p).const_smul w₁.2)).fderiv
    have h1 := (cylEtaAU_hasFDerivAt p).fderiv
    have h2 := (cylEtaAV_hasFDerivAt p).fderiv
    rw [h1, h2]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] End41 ↦ L w₂) hsum
  change (fderiv ℝ (fun q : ℝ × ℝ ↦ cylFormRaw q (fun _ ↦ vw 1)) p (vw 0) -
    fderiv ℝ (fun q : ℝ × ℝ ↦ cylFormRaw q (fun _ ↦ vw 0)) p (vw 1)) y = 0
  rw [sub_apply, hder (vw 1) (vw 0), hder (vw 0) (vw 1),
    cylEtaAU_fderiv p (vw 0), cylEtaAV_fderiv p (vw 0),
    cylEtaAU_fderiv p (vw 1), cylEtaAV_fderiv p (vw 1)]
  have huu : wedgeCLM41 (cylSigmaU p) (cylSigmaU p) = 0 := by
    ext z
    simp [wedgeCLM41_apply]
  have hvv : wedgeCLM41 (cylSigmaV p) (cylSigmaV p) = 0 := by
    ext z
    simp [wedgeCLM41_apply]
  have hvu : wedgeCLM41 (cylSigmaV p) (cylSigmaU p) = -wedgeCLM41 (cylSigmaU p) (cylSigmaV p) :=
    wedgeCLM41_antisymm _ _
  simp only [map_add, map_smul, add_apply, smul_apply,
    huu, hvv, hvu, neg_apply,
    smul_zero, add_zero, zero_add, smul_neg]
  module

private theorem cylEta_pt_ne_zero (p : ℝ × ℝ) : cylEta.1 p ≠ 0 := by
  intro h
  have h0 : cylEta.1 p ![(1, 0)] cylVPlus = 0 := by
    rw [h]
    rfl
  change cylFormRaw p ![(1, 0)] cylVPlus = 0 at h0
  rw [cylFormRaw_apply] at h0
  simp only [one_smul, zero_smul, add_zero, cylEtaAU, smul_apply, wedgeCLM41_apply,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι] at h0
  have hortho : pseudoMetric 3 0 cylVPlus (cylSigmaU p) = 0 := by
    simp [cylVPlus, cylSigmaU, map_add, map_smul]
  rw [hortho, zero_smul, sub_zero, (pseudoMetric_isSymm 3 0).eq cylVPlus (cylLift p),
    cylLift_vPlus_inner] at h0
  have hcos_sin : Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.1
  have hc1 := congrArg (pseudoMetric 3 0 (cylBasis 1)) h0
  have hc2 := congrArg (pseudoMetric 3 0 (cylBasis 2)) h0
  simp only [cylSigmaU, map_add, map_smul, map_zero, smul_eq_mul,
    cylPseudoMetric_basis] at hc1 hc2
  simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add,
    signatureSign_apply, Nat.reduceAdd, Fin.isValue] at hc1 hc2
  norm_num at hc1 hc2
  nlinarith

/-- Non-degenerate 2D (`M = ℝ × ℝ`) smooth isothermic surface in Euclidean `ℝ³ ⊂ ℙ(ℒ) ⊂ ℙ(ℝ^{4,1})`
given by the round cylinder `σ(u, v)`. -/
def cylinderSurface : SmoothIsothermicSurface (pseudoMetric 3 0) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  f p := Projectivization.mk ℝ (cylLift p) (cylLift_ne_zero p)
  null_line p := by
    rw [(pseudoMetric 3 0).isNullLine_iff_of_mem
      (mem_mk_submodule_2d (cylLift p) (cylLift_ne_zero p)) (cylLift_ne_zero p)]
    exact cylLift_null p
  lift := cylLift
  lift_mem p := mem_mk_submodule_2d (cylLift p) (cylLift_ne_zero p)
  lift_ne_zero := cylLift_ne_zero
  lift_smooth := cylLift_contDiff.contMDiff
  etaWedge p :=
    { toFun := fun w ↦ let q : ℝ × ℝ := w
        (1 / 2 : ℝ) • (ExteriorAlgebra.ι ℝ (cylLift p) *
          ExteriorAlgebra.ι ℝ (q.1 • cylSigmaU p - q.2 • cylSigmaV p))
      map_add' := fun w₁ w₂ ↦ by
        let q₁ : ℝ × ℝ := w₁
        let q₂ : ℝ × ℝ := w₂
        have hlin : (q₁ + q₂).1 • cylSigmaU p - (q₁ + q₂).2 • cylSigmaV p =
            (q₁.1 • cylSigmaU p - q₁.2 • cylSigmaV p) +
              (q₂.1 • cylSigmaU p - q₂.2 • cylSigmaV p) := by
          simp only [Prod.fst_add, Prod.snd_add]
          module
        change (1 / 2 : ℝ) • (ExteriorAlgebra.ι ℝ (cylLift p) *
          ExteriorAlgebra.ι ℝ ((q₁ + q₂).1 • cylSigmaU p - (q₁ + q₂).2 • cylSigmaV p)) = _
        rw [hlin, map_add, mul_add, smul_add]
      map_smul' := fun c w ↦ by
        let q : ℝ × ℝ := w
        have hlin : (c • q).1 • cylSigmaU p - (c • q).2 • cylSigmaV p =
            c • (q.1 • cylSigmaU p - q.2 • cylSigmaV p) := by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          module
        change (1 / 2 : ℝ) • (ExteriorAlgebra.ι ℝ (cylLift p) *
          ExteriorAlgebra.ι ℝ ((c • q).1 • cylSigmaU p - (c • q).2 • cylSigmaV p)) = _
        rw [hlin, map_smul, Algebra.mul_smul_comm, smul_comm]
        rfl }
  etaWedge_mem p w := by
    let q : ℝ × ℝ := w
    rw [inWedgePerp_iff]
    refine Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.subset_span ⟨cylLift p,
      mem_mk_submodule_2d (cylLift p) (cylLift_ne_zero p),
      q.1 • cylSigmaU p - q.2 • cylSigmaV p, fun z hz ↦ ?_, rfl⟩)
    rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    simp only [map_smul, map_sub, LinearMap.smul_apply, smul_eq_mul]
    rw [cylLift_ortho_u p, cylLift_ortho_v p]
    ring
  eta := cylEta
  eta_eq_wedgeSkewEndo p w y := by
    let q : ℝ × ℝ := w
    change cylFormRaw p ![q] y = ((pseudoMetric 3 0).wedgeSkewEndo
      ((1 / 2 : ℝ) • (ExteriorAlgebra.ι ℝ (cylLift p) *
        ExteriorAlgebra.ι ℝ (q.1 • cylSigmaU p - q.2 • cylSigmaV p)))) y
    rw [cylFormRaw_apply]
    simp only [cylEtaAU, cylEtaAV, add_apply, smul_apply, wedgeCLM41_apply,
      map_sub, map_smul, mul_sub, Algebra.mul_smul_comm, LinearMap.sub_apply,
      LinearMap.smul_apply]
    module
  eta_ne_zero h := cylEta_pt_ne_zero (0, 0) (by rw [h]; rfl)
  eta_pt_ne_zero := cylEta_pt_ne_zero
  eta_closed := cylEta_closed

/-- Projective line map `.f` of `cylinderSurface`. -/
theorem cylinderSurface_f (p : ℝ × ℝ) :
    cylinderSurface.f p = Projectivization.mk ℝ (cylLift p) (cylLift_ne_zero p) := by rfl

/-- Null lift `.lift` of `cylinderSurface`. -/
theorem cylinderSurface_lift (p : ℝ × ℝ) : cylinderSurface.lift p = cylLift p := by rfl

/-- Associated `1`-form `.eta` of `cylinderSurface`. -/
theorem cylinderSurface_eta : cylinderSurface.eta = cylEta := by rfl

/-- Unit normal sphere congruence `Y(u, v) = cos u • e₁ + sin u • e₂ - (1/2) • v_+ - (1/2) • σ`
for the round cylinder in `ℝ³`. -/
def cylY (p : ℝ × ℝ) : PseudoEuclideanSpace 3 0 :=
  Real.cos p.1 • cylBasis 1 + Real.sin p.1 • cylBasis 2 -
    (1 / 2 : ℝ) • cylVPlus - (1 / 2 : ℝ) • cylLift p

/-- Coordinate expression for `cylY`. -/
theorem cylY_def (p : ℝ × ℝ) :
    cylY p = Real.cos p.1 • (Pi.single 1 1 : PseudoEuclideanSpace 3 0) +
      Real.sin p.1 • (Pi.single 2 1 : PseudoEuclideanSpace 3 0) -
      (1 / 2 : ℝ) • cylVPlus - (1 / 2 : ℝ) • cylLift p := by rfl

/-- Smoothness of `cylY`. -/
theorem cylY_contDiff : ContDiff ℝ ∞ cylY :=
  (((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
    ((Real.contDiff_sin.comp contDiff_fst).smul contDiff_const)).sub
    contDiff_const |>.sub (cylLift_contDiff.const_smul (1 / 2 : ℝ))

/-- Unit normalization `(Y, Y) = 1` of `cylY`. -/
theorem cylY_norm (p : ℝ × ℝ) : pseudoMetric 3 0 (cylY p) (cylY p) = 1 := by
  rw [cylBilin_eq]
  simp only [cylY, cylLift, cylVPlus, cylVMinus, cylBasis, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  norm_num
  linear_combination (1 / 4 : ℝ) * Real.cos_sq_add_sin_sq p.1

/-- Mean curvature inner product `-(𝔮, Y) = -1/2` for `𝔮 = -(1/2) • cylVPlus`. -/
theorem cylQ_Y_inner (p : ℝ × ℝ) :
    -pseudoMetric 3 0 (-(1 / 2 : ℝ) • cylVPlus) (cylY p) = -(1 / 2 : ℝ) := by
  rw [cylBilin_eq]
  simp only [cylY, cylLift, cylVPlus, cylVMinus, cylBasis, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  norm_num
  ring

/-- Fréchet derivative of `cylY`. -/
theorem cylY_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt cylY
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((1 / 2 : ℝ) • cylSigmaU p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((-(1 / 2 : ℝ)) • cylSigmaV p)) p := by
  have h2 := hasFDerivAt_smulRight_fst p (Real.hasDerivAt_cos p.1) (cylBasis 1)
  have h3 := hasFDerivAt_smulRight_fst p (Real.hasDerivAt_sin p.1) (cylBasis 2)
  have hc := hasFDerivAt_const (𝕜 := ℝ) (E := ℝ × ℝ) ((1 / 2 : ℝ) • cylVPlus) p
  have hl := (cylLift_hasFDerivAt p).const_smul (1 / 2 : ℝ)
  refine (((h2.add h3).sub hc).sub hl).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  simp [cylSigmaU]
  module

/-- Evaluation of `cylinderSurface.eta` on `cylVPlus`. -/
theorem cylEta_vPlus_eval (p w : ℝ × ℝ) :
    cylinderSurface.eta.1 p ![w] cylVPlus =
      w.1 • cylSigmaU p - w.2 • cylSigmaV p := by
  change cylFormRaw p ![w] cylVPlus = _
  rw [cylFormRaw_apply]
  have hu : pseudoMetric 3 0 cylVPlus (cylSigmaU p) = 0 := by
    simp [cylVPlus, cylSigmaU, map_add, map_smul]
  have hv : pseudoMetric 3 0 cylVPlus (cylSigmaV p) = 0 := by
    simp [cylVPlus, cylSigmaV, map_add, map_sub, map_smul]
  simp only [cylEtaAU, cylEtaAV, add_apply, smul_apply, wedgeCLM41_apply,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, hu, hv, zero_smul, sub_zero,
    (pseudoMetric_isSymm 3 0).eq cylVPlus (cylLift p), cylLift_vPlus_inner]
  module

/-- Evaluation of `cylinderSurface.eta` on `cylY p` vanishes identically. -/
theorem cylEta_Y_eval (p w : ℝ × ℝ) :
    cylinderSurface.eta.1 p ![w] (cylY p) = 0 := by
  change cylFormRaw p ![w] (cylY p) = 0
  rw [cylFormRaw_apply]
  have hYL : pseudoMetric 3 0 (cylY p) (cylLift p) = 0 := by
    rw [cylBilin_eq]
    simp only [cylY, cylLift, cylVPlus, cylVMinus, cylBasis, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    norm_num
    linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq p.1
  have hYU : pseudoMetric 3 0 (cylY p) (cylSigmaU p) = 0 := by
    rw [cylBilin_eq]
    simp only [cylY, cylLift, cylSigmaU, cylVPlus, cylVMinus, cylBasis, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    norm_num
    ring
  have hYV : pseudoMetric 3 0 (cylY p) (cylSigmaV p) = 0 := by
    rw [cylBilin_eq]
    simp only [cylY, cylLift, cylSigmaV, cylVPlus, cylVMinus, cylBasis, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    norm_num
    ring
  simp [cylEtaAU, cylEtaAV, wedgeCLM41_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
    hYL, hYU, hYV]

/-- Linear conserved quantity `p(t) = -(1/2) • v_+ + t • Y` on `cylinderSurface`. -/
def cylLinearCQ : LinearConservedQuantity cylinderSurface.eta where
  coeff ι p := if ι = 0 then -(1 / 2 : ℝ) • cylVPlus else cylY p
  coeff_smooth ι := by
    fin_cases ι
    · exact mdifferentiable_const
    · exact cylY_contDiff.contMDiff.mdifferentiable (by simp)
  parallel t p w := by
    let q : ℝ × ℝ := w
    let qVec : PseudoEuclideanSpace 3 0 := -(1 / 2 : ℝ) • cylVPlus
    have hsum : (fun x : ℝ × ℝ ↦ ∑ ι : Fin 2, (t ^ ι.1) • (if ι = 0 then qVec else cylY x)) =
        fun x : ℝ × ℝ ↦ qVec + t • cylY x := funext fun x ↦ by
      simp [Fin.sum_univ_two]
    have hfd : HasFDerivAt (fun x : ℝ × ℝ ↦ qVec + t • cylY x)
        (t • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((1 / 2 : ℝ) • cylSigmaU p) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((-(1 / 2 : ℝ)) • cylSigmaV p))) p := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) (E := ℝ × ℝ) qVec p).add
        ((cylY_hasFDerivAt p).const_smul t)
    have hderiv : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ × ℝ ↦ qVec + t • cylY x) p w =
        (t / 2) • (q.1 • cylSigmaU p - q.2 • cylSigmaV p) := by
      rw [mvfderiv, mfderiv_eq_fderiv, hfd.fderiv]
      change (t • (q.1 • ((1 / 2 : ℝ) • cylSigmaU p) +
        q.2 • ((-(1 / 2 : ℝ)) • cylSigmaV p))) = _
      module
    simp only [assocConn_apply]
    rw [hsum, hderiv, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, ↓reduceIte, Fin.val_one, pow_one,
      Fin.reduceEq, map_add, map_smul]
    change (t / 2) • (q.1 • cylSigmaU p - q.2 • cylSigmaV p) +
      t • ((-(1 / 2 : ℝ)) • cylinderSurface.eta.1 p ![q] cylVPlus +
        t • cylinderSurface.eta.1 p ![q] (cylY p)) = 0
    rw [cylEta_vPlus_eval p q, cylEta_Y_eval p q]
    module

/-- Constant term of `cylLinearCQ`. -/
theorem cylLinearCQ_coeff_zero (p : ℝ × ℝ) :
    cylLinearCQ.coeff 0 p = -(1 / 2 : ℝ) • cylVPlus := by rfl

/-- Linear term of `cylLinearCQ`. -/
theorem cylLinearCQ_coeff_one (p : ℝ × ℝ) : cylLinearCQ.coeff 1 p = cylY p := by rfl

/-- Unconditional proof that `cylinderSurface` is a smooth Euclidean CMC surface in `ℝ³`
with lightlike space-form vector `𝔮 = -(1/2) • v_+` (`(𝔮, 𝔮) = 0`) and constant mean curvature
`H = -1/2`. -/
theorem cylinderSurface_euclidean_cmc :
    IsSmoothEuclideanCMCSurface cylinderSurface (-(1 / 2 : ℝ) • cylVPlus) (-(1 / 2 : ℝ)) := by
  refine ⟨by simp [map_neg, map_smul, cylVPlus_null],
    fun h ↦ cylVPlus_ne_zero (by
      have h0 : (-(1 / 2 : ℝ)) • cylVPlus = 0 := by simpa using h
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)), ?_⟩
  exact ⟨cylLinearCQ, cylLinearCQ_coeff_zero, cylY_norm, cylQ_Y_inner⟩

end Cylinder2D

end Papers.arxiv_2603_21870
