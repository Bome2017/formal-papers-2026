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

public import Papers.arxiv_2608_21053.Defs

import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Background Forms and Affine Trivialization for `arXiv:2608.21053`

Cone potential `u = log |z|²`, descended Hermitian form `ω = α + β` on `HopfThreefold`, and the
affine trivialization `π⁻¹(U₀) ≃ U₀ × E`.

## Main declarations

- `euclideanNormSq`, `uCone`, `αCone`, `βCone`, `α`, `β`, `ω₀`, `ω₀_def`: the background Hermitian
  form `ω = α + β` on `X`.
- `hopfTrivMap`, `hopfProjPlane_hopfTrivMap`, `hopfTrivMap_injective`, `range_hopfTrivMap`,
  `isLocalDiffeomorph_hopfTrivMap`: the affine trivialization `π⁻¹(U₀) ≃ U₀ × E`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2608.21053`), §§2.1–2.2:
  `\eqref{eq:affine-trivialization}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Projectivization Set TauCeti TauCeti.SmoothForm
open scoped ComplexConjugate ContDiff LinearAlgebra.Projectivization Manifold Topology
open scoped TauCeti.ComplexManifold

namespace Papers.arxiv_2608_21053

private lemma one_lt_exp_one_bg : (1 : ℝ) < Real.exp 1 :=
  Real.one_lt_exp_iff.mpr one_pos

/-! ### 1. The Background Forms `α`, `β`, `ω` on `HopfThreefold` -/

/-- Squared Euclidean norm `|z|² = ∑ j, ‖z j‖²` on `Fin 3 → ℂ` (distinct from Pi sup norm). -/
def euclideanNormSq (z : Fin 3 → ℂ) : ℝ :=
  ∑ j : Fin 3, ‖z j‖ ^ 2

/-- Definitional formula for `euclideanNormSq`. -/
theorem euclideanNormSq_def (z : Fin 3 → ℂ) :
    euclideanNormSq z = ∑ j : Fin 3, ‖z j‖ ^ 2 := by
  rw [euclideanNormSq]

/-- `euclideanNormSq z` is strictly positive for nonzero `z`. -/
theorem euclideanNormSq_pos {z : Fin 3 → ℂ} (hz : z ≠ 0) : 0 < euclideanNormSq z := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
    ⟨j, Finset.mem_univ j, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩

/-- `euclideanNormSq` scales quadratically under real scalar multiplication. -/
@[simp, grind =]
theorem euclideanNormSq_smul_real (r : ℝ) (z : Fin 3 → ℂ) :
    euclideanNormSq (r • z) = r ^ 2 * euclideanNormSq z := by
  simp only [euclideanNormSq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ← Finset.mul_sum]

/-- Smooth potential `u(z) = log |z|²` on `ℂ³ \ {0}`. -/
def uCone : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), PuncturedNormed (Fin 3 → ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ Real.log (euclideanNormSq z.1), by
    have hnsq (j : Fin 3) : ContDiff ℝ ∞ (fun z : Fin 3 → ℂ ↦ ‖z j‖ ^ 2) := by
      have hc : ContDiff ℝ ∞ (fun z : Fin 3 → ℂ ↦ z j) := contDiff_apply ℝ _ j
      have hre := Complex.reCLM.contDiff.comp hc
      have him := Complex.imCLM.contDiff.comp hc
      have heq : (fun z : Fin 3 → ℂ ↦ ‖z j‖ ^ 2) = fun z ↦ (z j).re ^ 2 + (z j).im ^ 2 := by
        ext z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [heq]; exact (hre.pow 2).add (him.pow 2)
    have hcd : ContDiff ℝ ∞ (fun z : Fin 3 → ℂ ↦ euclideanNormSq z) := ContDiff.sum fun j _ ↦ hnsq j
    intro z
    exact ((hcd.contDiffAt.log (euclideanNormSq_pos z.2).ne').contMDiffAt).comp z
      (contMDiff_puncturedVal ℝ z)⟩

/-- Pointwise value of `uCone`. -/
@[simp, grind =]
theorem uCone_apply (z : PuncturedNormed (Fin 3 → ℂ)) :
    uCone z = Real.log (euclideanNormSq z.1) := by
  rw [uCone]; rfl

/-- The `(1, 1)`-form `α̃ = i ∂ ∂̄ u` on `ℂ³ \ {0}`. -/
def αCone : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) (PuncturedNormed (Fin 3 → ℂ)) :=
  realIDelDelBar (Fin 3 → ℂ) uCone

/-- Definitional formula for `αCone`. -/
theorem αCone_def : αCone = realIDelDelBar (Fin 3 → ℂ) uCone := by
  rw [αCone]

/-- The rank-one form `β̃ = i ∂u ∧ ∂̄u = du ∧ d^c_{1/2} u` on `ℂ³ \ {0}`. -/
def βCone : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) (PuncturedNormed (Fin 3 → ℂ)) :=
  wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (ofFunction uCone)) (realHalfDC (Fin 3 → ℂ) uCone)

/-- Definitional formula for `βCone`. -/
theorem βCone_def :
    βCone = wedge (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (ofFunction uCone))
      (realHalfDC (Fin 3 → ℂ) uCone) := by
  rw [βCone]

/-- The pullback Fubini–Study `(1, 1)`-form `α = π^* ω_FS` on `HopfThreefold`. -/
def α : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold :=
  mpullback hopfProjPlane contMDiff_hopfProjPlane_real (fubiniStudyKahlerForm 2)

/-- Definitional formula for `α`. -/
theorem α_def :
    α = mpullback hopfProjPlane contMDiff_hopfProjPlane_real (fubiniStudyKahlerForm 2) := by
  rw [α]

private lemma contMDiff_hopfDilationReal (m : ℤ) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (⇑(hopfDilationHomeomorph (Fin 3 → ℂ) one_lt_exp_one_bg m)) := fun z ↦ by
  refine contMDiffAt_punctured_iff.mpr
    ⟨(hopfDilationHomeomorph _ _ m).continuous.continuousAt, ?_⟩
  have hcd : ContDiff ℝ ∞ (fun v : Fin 3 → ℂ ↦ (Real.exp 1 ^ m : ℝ) • v) :=
    (contDiff_const (𝕜 := ℝ) (c := (Real.exp 1 ^ m : ℝ))).smul contDiff_id
  exact hcd.contDiffAt.contMDiffAt.comp z (contMDiff_puncturedVal ℝ z)

private lemma exists_descend_β :
    ∃ η : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold,
      mpullback hopfProjMap contMDiff_hopfProjMap_real η = βCone := by
  have hloc := isLocalDiffeomorph_hopfProjMap.restrictScalars ℝ
  refine (hloc.exists_smoothForm_mpullback_eq_iff
    (hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_bg)
    (σ := fun m : ℤ ↦ ⇑(hopfDilationHomeomorph (Fin 3 → ℂ) one_lt_exp_one_bg m))
    contMDiff_hopfDilationReal
    (fun m ↦ funext fun z ↦ hopfProj_dilation one_lt_exp_one_bg m z)
    (fun z w hzw ↦ Or.inr (by
      obtain ⟨m, hm⟩ := (hopfProj_eq_iff one_lt_exp_one_bg).mp hzw.symm
      exact ⟨m, Subtype.ext hm.symm⟩))).mpr fun m ↦ ?_
  set φ := hopfDilationHomeomorph (Fin 3 → ℂ) one_lt_exp_one_bg m
  have hφ : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ φ := contMDiff_hopfDilationReal m
  have hφ_hol : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ φ := fun z ↦ by
    refine contMDiffAt_punctured_iff.mpr ⟨φ.continuous.continuousAt, ?_⟩
    have hcd : ContDiff ℂ ∞ (fun v : Fin 3 → ℂ ↦ ((Real.exp 1 ^ m : ℝ) : ℂ) • v) :=
      (contDiff_const (𝕜 := ℂ) (c := ((Real.exp 1 ^ m : ℝ) : ℂ))).smul contDiff_id
    refine (hcd.contDiffAt.contMDiffAt.comp z (contMDiff_puncturedVal ℂ z)).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ ?_)
    ext j
    simp only [φ, hopfDilationHomeomorph_coe_apply, Function.comp_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul]
  have hu_shift : uCone ∘ φ = fun z ↦ uCone z + 2 * (m : ℝ) := by
    ext z
    simp only [Function.comp_apply, uCone_apply, φ, hopfDilationHomeomorph_coe_apply,
      euclideanNormSq_smul_real]
    rw [Real.log_mul (sq_pos_of_pos (zpow_pos (zero_lt_one.trans one_lt_exp_one_bg) m)).ne'
      (euclideanNormSq_pos z.2).ne', Real.log_pow, Real.log_zpow, Real.log_exp]
    ring
  have hJ : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) (PuncturedNormed (Fin 3 → ℂ)))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ) (PuncturedNormed (Fin 3 → ℂ)))
      φ :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      (hφ_hol.mdifferentiable (by simp))
  let uAdd : C^∞⟮𝓘(ℝ, Fin 3 → ℂ), PuncturedNormed (Fin 3 → ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
    uCone + ContMDiffMap.const (2 * (m : ℝ))
  have hdu : SmoothForm.mpullback φ hφ (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (ofFunction uCone)) =
      mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (ofFunction uCone) := by
    rw [← SmoothForm.mextDerivₗ_mpullback]
    have hc : SmoothForm.mpullback φ hφ (ofFunction uCone) = ofFunction uAdd := by
      ext y v
      have hv0 : v = 0 := Subsingleton.elim v 0
      rw [hv0, SmoothForm.mpullback_apply]
      have hzero : (fun i : Fin 0 ↦
          mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) φ y ((0 : Fin 0 → _) i)) = 0 :=
        Subsingleton.elim _ 0
      rw [hzero, congrFun (SmoothForm.ofFunction_apply_zero uCone) (φ y),
        congrFun (SmoothForm.ofFunction_apply_zero uAdd) y]
      exact congrFun hu_shift y
    rw [hc]
    ext z v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, mextDerivₗ_zero_apply, mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero,
      SmoothForm.ofFunction_apply_zero]
    have hd1 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ) uCone z (mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z) :=
      (uCone.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    have hdadd := (hd1.add (hasMFDerivAt_const (2 * (m : ℝ)) z)).mfderiv
    change mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uAdd z = mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z + 0 at hdadd
    rw [hdadd, add_zero]
  have hdc : SmoothForm.mpullback φ hφ (realHalfDC (Fin 3 → ℂ) uCone) =
      realHalfDC (Fin 3 → ℂ) uCone := by
    ext z v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, SmoothForm.mpullback_apply]
    have hmap : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) φ z (![v 0] i)) =
        ![mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) φ z (v 0)] :=
      funext fun i ↦ by fin_cases i; rfl
    change (realHalfDC (Fin 3 → ℂ) uCone).1 (φ z)
        (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) φ z (![v 0] i)) =
      (realHalfDC (Fin 3 → ℂ) uCone).1 z ![v 0]
    rw [hmap, realHalfDC_apply, realHalfDC_apply]
    have hcomm := (isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute (v 0)
    rw [← hcomm]
    have hdf : mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone (φ z)
        (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) φ z
          (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
            (PuncturedNormed (Fin 3 → ℂ)) z (v 0))) =
        mvfderiv 𝓘(ℝ, Fin 3 → ℂ) (uCone ∘ φ) z
          (SmoothAlmostComplexStructure.ofComplexManifold (Fin 3 → ℂ)
            (PuncturedNormed (Fin 3 → ℂ)) z (v 0)) := by
      have hdf' := mvfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℂ)) (I' := 𝓘(ℝ, Fin 3 → ℂ))
        z (uCone.contMDiff.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
      exact (DFunLike.congr_fun hdf' _).symm
    rw [hdf, hu_shift]
    have hd1 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ) uCone z (mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z) :=
      (uCone.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    have hdadd := (hd1.add (hasMFDerivAt_const (2 * (m : ℝ)) z)).mfderiv
    change mvfderiv 𝓘(ℝ, Fin 3 → ℂ) (fun y ↦ uCone y + 2 * (m : ℝ)) z =
      mvfderiv 𝓘(ℝ, Fin 3 → ℂ) uCone z + 0 at hdadd
    rw [hdadd, add_zero]
  rw [βCone_def]
  have hw := SmoothForm.mpullback_wedge (⇑φ) hφ
    (mextDerivₗ 𝓘(ℝ, Fin 3 → ℂ) 0 (ofFunction uCone))
    (realHalfDC (Fin 3 → ℂ) uCone)
  rw [hw, hdu, hdc]

/-- The rank-one form `β` on `HopfThreefold` descended from `βCone`. -/
def β : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold :=
  Classical.choose exists_descend_β

/-- Pullback of `β` along `hopfProjMap` equals `βCone`. -/
@[simp, grind =]
theorem mpullback_hopfProjMap_β :
    mpullback hopfProjMap contMDiff_hopfProjMap_real β = βCone :=
  Classical.choose_spec exists_descend_β

/-- The background Hermitian form `ω = α + β` on `HopfThreefold`. -/
def ω₀ : SmoothTwoForm 𝓘(ℝ, Fin 3 → ℂ) HopfThreefold :=
  α + β

/-- Definitional formula for `ω₀`. -/
theorem ω₀_def : ω₀ = α + β := by
  rw [ω₀]

/-! ### 2. The Affine Trivialization `π⁻¹(U₀) ≃ U₀ × E` -/

/-- The affine trivialization map `ℂ² × E → HopfThreefold`, sending `(ξ, [w])` to `[e^w (1, ξ)]`. -/
def hopfTrivMap (p : (Fin 2 → ℂ) × EllipticFiber) : HopfThreefold :=
  Quotient.liftOn p.2
    (fun w ↦ hopfProjMap ⟨Complex.exp w • Fin.cons (1 : ℂ) p.1,
      smul_ne_zero (Complex.exp_ne_zero w) (by
        intro h0
        have := congrFun h0 0
        simp at this)⟩)
    fun w₁ w₂ h ↦ by
      obtain ⟨l, hl⟩ := h
      have hl' : (l : ℂ) + w₂ = w₁ := hl
      obtain ⟨m, n, hmn⟩ := (mem_ellipticLattice_iff l.1).mp l.2
      apply Quotient.sound
      refine ⟨⟨hopfDilationHomeomorph (Fin 3 → ℂ) one_lt_exp_one_bg m,
        Multiplicative.ofAdd m, rfl⟩, Subtype.ext ?_⟩
      change (Real.exp 1 ^ m : ℝ) • (Complex.exp w₂ • Fin.cons (1 : ℂ) p.1) =
        Complex.exp w₁ • Fin.cons (1 : ℂ) p.1
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_zpow,
        Complex.ofReal_exp, Complex.ofReal_one, ← Complex.exp_int_mul, mul_one]
      have hw1 : w₁ = (m : ℂ) + w₂ + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination -hl' + hmn
      rw [hw1, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I n, mul_one]
      ring

/-- Formula for `hopfTrivMap` at `(ξ, ellipticProj w)`. -/
@[simp, grind =]
theorem hopfTrivMap_apply (ξ : Fin 2 → ℂ) (w : ℂ) :
    hopfTrivMap (ξ, ellipticProj w) =
      hopfProjMap ⟨Complex.exp w • Fin.cons (1 : ℂ) ξ,
        smul_ne_zero (Complex.exp_ne_zero w) (fun h0 ↦ by simpa using congrFun h0 0)⟩ := by
  rw [hopfTrivMap]; rfl

/-- Projection compatibility `π (hopfTrivMap (ξ, w)) = (affineChart 0).symm ξ`. -/
@[simp, grind =]
theorem hopfProjPlane_hopfTrivMap (ξ : Fin 2 → ℂ) (w : EllipticFiber) :
    hopfProjPlane (hopfTrivMap (ξ, w)) = (affineChart (K := ℂ) 0).symm ξ := by
  induction w using Quotient.inductionOn with | h z =>
  rw [hopfTrivMap_apply, hopfProjPlane_hopfProjMap, affineChart_symm_apply,
    Projectivization.mk_eq_mk_iff']
  refine ⟨Complex.exp z, ?_⟩
  ext k
  induction k using Fin.cases with
  | zero => simp
  | succ j => simp

/-- `hopfTrivMap` is injective. -/
theorem hopfTrivMap_injective : Function.Injective hopfTrivMap := by
  intro ⟨ξ₁, w₁⟩ ⟨ξ₂, w₂⟩ h
  induction w₁ using Quotient.inductionOn with | h z₁ =>
  induction w₂ using Quotient.inductionOn with | h z₂ =>
  rw [hopfTrivMap_apply, hopfTrivMap_apply, hopfProj_eq_iff] at h
  obtain ⟨m, hm⟩ := h
  have h0 := congrFun hm 0
  simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, mul_one, Complex.real_smul,
    Complex.ofReal_zpow, Complex.ofReal_exp, Complex.ofReal_one, ← Complex.exp_int_mul,
    mul_one, ← Complex.exp_add] at h0
  have hexp : Complex.exp (z₁ - (m + z₂)) = 1 := by
    rw [Complex.exp_sub, h0, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hlat : z₁ - z₂ ∈ ellipticLattice := by
    rw [mem_ellipticLattice_iff]
    exact ⟨m, n, by linear_combination hn⟩
  have hw : ellipticProj z₁ = ellipticProj z₂ :=
    Quotient.sound ⟨⟨z₁ - z₂, hlat⟩, by change (z₁ - z₂) + z₂ = z₁; ring⟩
  have hξ : ξ₁ = ξ₂ := by
    ext j
    have hj := congrFun hm j.succ
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ] at hj
    rw [Complex.real_smul, Complex.ofReal_zpow, Complex.ofReal_exp, Complex.ofReal_one,
      ← Complex.exp_int_mul, mul_one, ← mul_assoc, ← Complex.exp_add] at hj
    rw [← h0] at hj
    exact mul_left_cancel₀ (Complex.exp_ne_zero z₁) hj
  exact Prod.ext hξ hw

/-- The range of `hopfTrivMap` is `π⁻¹(U₀)`. -/
theorem range_hopfTrivMap :
    Set.range hopfTrivMap = hopfProjPlane ⁻¹' Projectivization.affineOpen (K := ℂ) 0 := by
  ext p
  constructor
  · rintro ⟨⟨ξ, w⟩, rfl⟩
    rw [mem_preimage, hopfProjPlane_hopfTrivMap, Projectivization.affineChart_symm_apply,
      Projectivization.mk_mem_affineOpen_iff]
    simp
  · intro hp
    obtain ⟨z, rfl⟩ := hopfProj_surjective (V := Fin 3 → ℂ) one_lt_exp_one_bg p
    have hz0 : z.1 0 ≠ 0 := by
      rwa [mem_preimage, hopfProjPlane_hopfProjMap,
        Projectivization.mk_mem_affineOpen_iff] at hp
    let ξ : Fin 2 → ℂ := fun j ↦ z.1 j.succ / z.1 0
    refine ⟨(ξ, ellipticProj (Complex.log (z.1 0))), ?_⟩
    rw [hopfTrivMap_apply]
    congr 1
    ext k
    induction k using Fin.cases with
    | zero => simp [Complex.exp_log hz0]
    | succ j => simp [ξ, Complex.exp_log hz0, mul_div_cancel₀ _ hz0]

/-- Holomorphic local diffeomorphism property of `hopfTrivMap`. -/
theorem isLocalDiffeomorph_hopfTrivMap :
    IsLocalDiffeomorph (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, Fin 3 → ℂ) ∞ hopfTrivMap := by
  let lift : (Fin 2 → ℂ) × ℂ → PuncturedNormed (Fin 3 → ℂ) := fun ⟨ξ, w⟩ ↦
    ⟨Complex.exp w • Fin.cons (1 : ℂ) ξ,
      smul_ne_zero (Complex.exp_ne_zero w) (fun h0 ↦ by simpa using congrFun h0 0)⟩
  have hlift_cd : ContDiff ℂ ∞ (fun p : (Fin 2 → ℂ) × ℂ ↦ (lift p).1) := by
    refine ContDiff.smul (Complex.contDiff_exp.comp contDiff_snd) ?_
    refine contDiff_pi.mpr fun k ↦ ?_
    induction k using Fin.cases with
    | zero => exact contDiff_const
    | succ j => exact (contDiff_apply ℂ _ j).comp contDiff_fst
  have hlift_loc : IsLocalDiffeomorph 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞ lift := by
    intro p
    let A : ((Fin 2 → ℂ) × ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun v ↦ Fin.cons (Complex.exp p.2 * v.2)
          (fun j ↦ Complex.exp p.2 * (v.1 j + p.1 j * v.2))
        invFun := fun y ↦
          (fun j ↦ (Complex.exp p.2)⁻¹ * y j.succ - p.1 j * ((Complex.exp p.2)⁻¹ * y 0),
           (Complex.exp p.2)⁻¹ * y 0)
        left_inv := fun ⟨v₁, v₂⟩ ↦ Prod.ext
          (funext fun j ↦ by simp [Complex.exp_ne_zero])
          (by simp [Complex.exp_ne_zero])
        right_inv := fun y ↦ by
          ext k
          induction k using Fin.cases with
          | zero => simp [Complex.exp_ne_zero]
          | succ j => simp [Complex.exp_ne_zero]
        map_add' := fun u v ↦ by
          ext k; induction k using Fin.cases with
          | zero => simp; ring
          | succ j => simp; ring
        map_smul' := fun c v ↦ by
          ext k; induction k using Fin.cases with
          | zero => simp; ring
          | succ j => simp; ring
        continuous_toFun := by
          refine continuous_pi fun k ↦ ?_
          induction k using Fin.cases with
          | zero => exact continuous_const.mul continuous_snd
          | succ j =>
            exact continuous_const.mul
              ((continuous_apply j |>.comp continuous_fst).add
                (continuous_const.mul continuous_snd))
        continuous_invFun := by
          refine Continuous.prodMk (continuous_pi fun j ↦ ?_)
            (continuous_const.mul (continuous_apply 0))
          exact (continuous_const.mul (continuous_apply j.succ)).sub
            (continuous_const.mul (continuous_const.mul (continuous_apply 0))) }
    have hfd : HasFDerivAt (fun q ↦ (lift q).1)
        (A : ((Fin 2 → ℂ) × ℂ) →L[ℂ] (Fin 3 → ℂ)) p := by
      have h0 : HasFDerivAt (fun q : (Fin 2 → ℂ) × ℂ ↦ (lift q).1 0)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0).comp
            (A : ((Fin 2 → ℂ) × ℂ) →L[ℂ] (Fin 3 → ℂ))) p := by
        have heq : (fun q : (Fin 2 → ℂ) × ℂ ↦ (lift q).1 0) = fun q ↦ Complex.exp q.2 := by
          ext q; simp [lift]
        rw [heq]
        have hcomp := (Complex.hasDerivAt_exp p.2).hasFDerivAt.comp p
          (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) ℂ).hasFDerivAt
        exact hcomp.congr_fderiv
          (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [A, smul_eq_mul]; ring)
      have hs (j : Fin 2) : HasFDerivAt (fun q : (Fin 2 → ℂ) × ℂ ↦ (lift q).1 j.succ)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) j.succ).comp
            (A : ((Fin 2 → ℂ) × ℂ) →L[ℂ] (Fin 3 → ℂ))) p := by
        have heq : (fun q : (Fin 2 → ℂ) × ℂ ↦ (lift q).1 j.succ) =
            fun q ↦ Complex.exp q.2 * q.1 j := by
          ext q; simp [lift]
        rw [heq]
        have he1 := (Complex.hasDerivAt_exp p.2).hasFDerivAt.comp p
          (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) ℂ).hasFDerivAt
        have hq1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j).hasFDerivAt.comp
          p (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) ℂ).hasFDerivAt
        exact (he1.mul hq1).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [A, smul_eq_mul]; ring)
      have hpi : HasFDerivAt (fun q ↦ (lift q).1)
          (ContinuousLinearMap.pi fun k : Fin 3 ↦
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k).comp
              (A : ((Fin 2 → ℂ) × ℂ) →L[ℂ] (Fin 3 → ℂ))) p := by
        refine hasFDerivAt_pi.mpr fun k ↦ ?_
        induction k using Fin.cases with
        | zero => exact h0
        | succ j => exact hs j
      exact hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ funext fun k ↦ by simp)
    have hinv : IsLocalDiffeomorphAt 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞
        (fun q ↦ (lift q).1) p := by
      have hmfd : HasMFDerivAt 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, Fin 3 → ℂ)
          (fun q ↦ (lift q).1) p (A : ((Fin 2 → ℂ) × ℂ) →L[ℂ] (Fin 3 → ℂ)) :=
        hfd.hasMFDerivAt
      exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hlift_cd.contMDiff.contMDiffOn isOpen_univ
        (mem_univ p) BoundarylessManifold.isInteriorPoint (by simp) (e := A) hmfd.mfderiv.symm
    have hval_eq : ⇑(chartAt (Fin 3 → ℂ) (lift p)) =
        (Subtype.val : PuncturedNormed (Fin 3 → ℂ) → Fin 3 → ℂ) :=
      funext fun y ↦ PuncturedNormed.chartAt_apply (lift p) y
    have hval_loc : IsLocalDiffeomorphAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞
        (Subtype.val : PuncturedNormed (Fin 3 → ℂ) → Fin 3 → ℂ) (lift p) := by
      rw [← hval_eq]
      exact (chartAt (Fin 3 → ℂ) (lift p)).isLocalDiffeomorphAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (lift p)) (mem_chart_source (Fin 3 → ℂ) (lift p))
    exact hinv.of_comp_left hval_loc (hlift_cd.continuous.subtype_mk _).continuousAt
  let q : (Fin 2 → ℂ) × ℂ → (Fin 2 → ℂ) × EllipticFiber := Prod.map id ellipticProj
  have hq_loc : IsLocalDiffeomorph 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, ℂ)) ∞
      q := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (Diffeomorph.refl 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ) ∞).isLocalDiffeomorph.prodMap
      isLocalDiffeomorph_ellipticProj
  intro ⟨ξ, w⟩
  induction w using Quotient.inductionOn with | h z =>
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞
      (hopfTrivMap ∘ q) (ξ, z) := by
    have heq : hopfTrivMap ∘ q = hopfProjMap ∘ lift := funext fun ⟨_, _⟩ ↦ rfl
    rw [heq]
    exact (hlift_loc (ξ, z)).comp (hg := isLocalDiffeomorph_hopfProjMap (lift (ξ, z)))
  exact hcomp.of_comp_right (hq_loc (ξ, z))

end Papers.arxiv_2608_21053

end
