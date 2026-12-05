module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.Fourier.Pontryagin.DualEval

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Harmonic Duality, Stationary Kernels, and Spectral RKHS Foundations

This module formalizes the core harmonic-analytic and stationary-kernel definitions from
Section 2.1–2.2 of Daniel Winkle, *"Minimal-Norm Extensions of Stationary Kernels on Subgroups
of Locally Compact Abelian Groups and Gaussian Conditioning"* (`arXiv:2608.04853`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **LCA subgroup harmonic analysis (`prelim.tex` §2.1, `lem:Fubini`)**: `quotCharEval`,
   `FourierDualityPair`, `SubgroupFourierDuality`, coset independence
   `integral_annihilator_coset_eq`, real Weil decomposition `weil_integral_real`, and
   `weil_fourierInversion_eq`.
2. **Stationary kernels (`prelim.tex` §2.2)**: `IsStationaryKernel`, derived inversion symmetry
   `IsStationaryKernel.ae_inv`, and spectral-integral construction
   `IsStationaryKernel.ofSpectralIntegral`.
3. **Spectral RKHS (`prelim.tex` §2.2)**: `SpectralRKHS`, `fHat`, `weightedFun`, `toWeightedLp`,
   algebraic space structure, and `toWeightedLpLinear`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2608_04853

/-! ### 1. Harmonic Analysis on Locally Compact Abelian Groups and Closed Subgroups -/

section QuotChar

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Canonical pairing between a dual coset `ξH : PontryaginDual (Multiplicative G) ⧸
PontryaginDual.dualAnnihilator H.toSubgroup` and a subgroup element `x : H`. -/
def quotCharEval {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (x : H) : Circle :=
  Quotient.liftOn' ξH (fun ξ ↦ ξ (Multiplicative.ofAdd (x : G))) fun ξ₁ ξ₂ hrel ↦ by
    rw [QuotientGroup.leftRel_apply] at hrel
    have hx : (ξ₁⁻¹ * ξ₂) (Multiplicative.ofAdd (x : G)) = 1 :=
      (PontryaginDual.mem_dualAnnihilator_iff.mp hrel) (Multiplicative.ofAdd (x : G)) x.2
    change (ξ₁ (Multiplicative.ofAdd (x : G)))⁻¹ * ξ₂ (Multiplicative.ofAdd (x : G)) = 1 at hx
    exact inv_mul_eq_one.mp hx

@[simp]
theorem quotCharEval_mk {H : AddSubgroup G} (ξ : PontryaginDual (Multiplicative G)) (x : H) :
    quotCharEval (QuotientGroup.mk ξ) x = ξ (Multiplicative.ofAdd (x : G)) := by
  unfold quotCharEval
  rfl

theorem quotCharEval_out {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (x : H) :
    quotCharEval ξH x = ξH.out (Multiplicative.ofAdd (x : G)) := by
  conv_lhs => rw [← Quotient.out_eq' ξH]
  exact quotCharEval_mk ξH.out x

theorem quotCharEval_mul_annihilator {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup) (x : H) :
    (ξH.out * ξPerp.1) (Multiplicative.ofAdd (x : G)) = quotCharEval ξH x := by
  have h1 : ξPerp.1 (Multiplicative.ofAdd (x : G)) = 1 :=
    PontryaginDual.mem_dualAnnihilator_iff.mp ξPerp.2 (Multiplicative.ofAdd (x : G)) x.2
  change ξH.out (Multiplicative.ofAdd (x : G)) * ξPerp.1 (Multiplicative.ofAdd (x : G)) = _
  rw [h1, mul_one, quotCharEval_out]

@[simp]
theorem quotCharEval_zero {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    quotCharEval ξH 0 = 1 := by
  rw [quotCharEval_out, ZeroMemClass.coe_zero, ofAdd_zero, map_one]

@[simp]
theorem quotCharEval_add {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (x y : H) :
    quotCharEval ξH (x + y) = quotCharEval ξH x * quotCharEval ξH y := by
  rw [quotCharEval_out, AddSubgroup.coe_add, ofAdd_add, map_mul, quotCharEval_out,
    quotCharEval_out]

@[simp]
theorem quotCharEval_neg {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (x : H) :
    quotCharEval ξH (-x) = (quotCharEval ξH x)⁻¹ := by
  rw [quotCharEval_out, AddSubgroup.coe_neg, ofAdd_neg, map_inv, quotCharEval_out]

@[simp]
theorem quotCharEval_one {H : AddSubgroup G} (x : H) :
    quotCharEval (1 : PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) x = 1 := by
  rw [← QuotientGroup.mk_one, quotCharEval_mk]
  rfl

@[simp]
theorem quotCharEval_mul {H : AddSubgroup G}
    (ξH₁ ξH₂ : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (x : H) :
    quotCharEval (ξH₁ * ξH₂) x = quotCharEval ξH₁ x * quotCharEval ξH₂ x := by
  refine Quotient.inductionOn₂' ξH₁ ξH₂ fun ξ₁ ξ₂ ↦ ?_
  change quotCharEval (QuotientGroup.mk (ξ₁ * ξ₂)) x = _
  rw [quotCharEval_mk]
  rfl

@[simp]
theorem quotCharEval_inv {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (x : H) :
    quotCharEval ξH⁻¹ x = (quotCharEval ξH x)⁻¹ := by
  refine Quotient.inductionOn' ξH fun ξ ↦ ?_
  change quotCharEval (QuotientGroup.mk ξ⁻¹) x = _
  rw [quotCharEval_mk]
  rfl

@[fun_prop]
theorem continuous_quotCharEval_left {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    Continuous (fun x : H ↦ (quotCharEval ξH x : ℂ)) := by
  have h : (fun x : H ↦ (quotCharEval ξH x : ℂ)) =
      fun x : H ↦ (ξH.out (Multiplicative.ofAdd (x : G)) : ℂ) :=
    funext (fun x ↦ congrArg Subtype.val (quotCharEval_out ξH x))
  rw [h]
  exact continuous_subtype_val.comp
    ((map_continuous ξH.out).comp (continuous_ofAdd.comp continuous_subtype_val))

@[fun_prop]
theorem continuous_quotCharEval_right {H : AddSubgroup G} (x : H) :
    Continuous (fun ξH : PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup ↦ (quotCharEval ξH x : ℂ)) := by
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
  exact TauCeti.PontryaginDual.continuous_coe_eval_const (Multiplicative.ofAdd (x : G))

end QuotChar

/-- Fourier duality on a locally compact abelian group `A` paired with a dual group `Dual` via
characters `pair : A → Dual → Circle`, packaging Haar measures, unitary Plancherel transform, and
Fourier inversion (`prelim.tex` §2.1). -/
structure FourierDualityPair (A : Type*) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [MeasurableSpace A] [BorelSpace A]
    (Dual : Type*) [CommGroup Dual] [TopologicalSpace Dual]
    [IsTopologicalGroup Dual] [MeasurableSpace Dual] [BorelSpace Dual]
    (pair : A → Dual → Circle) where
  pair_zero_left : ∀ ξ, pair 0 ξ = 1
  pair_add_left : ∀ x y ξ, pair (x + y) ξ = pair x ξ * pair y ξ
  pair_neg_left : ∀ x ξ, pair (-x) ξ = (pair x ξ)⁻¹
  pair_one_right : ∀ x, pair x 1 = 1
  pair_mul_right : ∀ x ξ η, pair x (ξ * η) = pair x ξ * pair x η
  pair_inv_right : ∀ x ξ, pair x ξ⁻¹ = (pair x ξ)⁻¹
  continuous_pair : Continuous (fun p : A × Dual ↦ (pair p.1 p.2 : ℂ))
  /-- Chosen Haar measure on the primal group `A`. -/
  μA : Measure A
  instHaarA : Measure.IsAddHaarMeasure μA
  instSigmaFiniteA : SigmaFinite μA
  /-- Plancherel-dual Haar measure on `Dual`. -/
  μDual : Measure Dual
  instHaarDual : Measure.IsHaarMeasure μDual
  instSigmaFiniteDual : SigmaFinite μDual
  instInvInvariantDual : μDual.IsInvInvariant
  instInnerRegularDual : μDual.InnerRegularCompactLTTop
  /-- Unitary Plancherel isomorphism `L²(μA) ≃ₗᵢ[ℂ] L²(μDual)`. -/
  plancherel : Lp ℂ 2 μA ≃ₗᵢ[ℂ] Lp ℂ 2 μDual
  plancherel_ae_eq_fourierTransform : ∀ {f : A → ℂ}, MemLp f 1 μA → ∀ (hf2 : MemLp f 2 μA),
    (plancherel (hf2.toLp f) : Dual → ℂ) =ᵐ[μDual]
      fun ξ ↦ ∫ x, f x * star (pair x ξ : ℂ) ∂μA
  plancherel_symm_ae_eq_inverseFourier : ∀ {φ : Dual → ℂ},
    MemLp φ 1 μDual → ∀ (hφ2 : MemLp φ 2 μDual),
    (plancherel.symm (hφ2.toLp φ) : A → ℂ) =ᵐ[μA]
      fun x ↦ ∫ ξ, φ ξ * (pair x ξ : ℂ) ∂μDual
  fourier_inversion : ∀ {f : A → ℂ}, Continuous f → MemLp f 1 μA →
    MemLp (fun ξ ↦ ∫ x, f x * star (pair x ξ : ℂ) ∂μA) 1 μDual →
    ∀ x, f x = ∫ ξ, (∫ y, f y * star (pair y ξ : ℂ) ∂μA) * (pair x ξ : ℂ) ∂μDual

namespace FourierDualityPair

variable {A Dual : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [MeasurableSpace A] [BorelSpace A]
  [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
  [MeasurableSpace Dual] [BorelSpace Dual]
  {pair : A → Dual → Circle} (sys : FourierDualityPair A Dual pair)

scoped instance instHaarAScoped : Measure.IsAddHaarMeasure sys.μA := sys.instHaarA

scoped instance instSigmaFiniteAScoped : SigmaFinite sys.μA := sys.instSigmaFiniteA

scoped instance instHaarDualScoped : Measure.IsHaarMeasure sys.μDual := sys.instHaarDual

scoped instance instSigmaFiniteDualScoped : SigmaFinite sys.μDual := sys.instSigmaFiniteDual

scoped instance instInvInvariantDualScoped : sys.μDual.IsInvInvariant := sys.instInvInvariantDual

scoped instance instInnerRegularDualScoped : sys.μDual.InnerRegularCompactLTTop :=
  sys.instInnerRegularDual

include sys in
theorem continuous_pair_left (ξ : Dual) : Continuous (fun x ↦ (pair x ξ : ℂ)) :=
  Continuous.comp (g := fun p : A × Dual ↦ (pair p.1 p.2 : ℂ)) (f := fun x : A ↦ (x, ξ))
    sys.continuous_pair (continuous_id.prodMk continuous_const)

include sys in
theorem continuous_pair_right (x : A) : Continuous (fun ξ ↦ (pair x ξ : ℂ)) :=
  Continuous.comp (g := fun p : A × Dual ↦ (pair p.1 p.2 : ℂ)) (f := fun ξ : Dual ↦ (x, ξ))
    sys.continuous_pair (continuous_const.prodMk continuous_id)

/-- The `L¹` Fourier transform on `A` relative to `sys`. -/
def fourierTransform (f : A → ℂ) (ξ : Dual) : ℂ :=
  ∫ x, f x * star (pair x ξ : ℂ) ∂sys.μA

theorem fourierTransform_def (f : A → ℂ) (ξ : Dual) :
    sys.fourierTransform f ξ = ∫ x, f x * star (pair x ξ : ℂ) ∂sys.μA := by
  rfl

/-- Embeds real-valued `Lp ℝ 2 sys.μA` isometrically into complex-valued `Lp ℂ 2 sys.μA`. -/
def lpRealToComplex : Lp ℝ 2 sys.μA →ₗᵢ[ℝ] Lp ℂ 2 sys.μA where
  toLinearMap :=
    { toFun := Complex.ofRealCLM.compLp
      map_add' u v := by
        ext1
        filter_upwards [Complex.ofRealCLM.coeFn_compLp (p := 2) (μ := sys.μA) (u + v),
          Lp.coeFn_add (Complex.ofRealCLM.compLp u) (Complex.ofRealCLM.compLp v),
          Complex.ofRealCLM.coeFn_compLp (p := 2) (μ := sys.μA) u,
          Complex.ofRealCLM.coeFn_compLp (p := 2) (μ := sys.μA) v,
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]
      map_smul' c u := by
        ext1
        filter_upwards [Complex.ofRealCLM.coeFn_compLp (p := 2) (μ := sys.μA) (c • u),
          Lp.coeFn_smul c (Complex.ofRealCLM.compLp u),
          Complex.ofRealCLM.coeFn_compLp (p := 2) (μ := sys.μA) u,
          Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul] }
  norm_map' u := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable u) <|
      (Complex.ofRealCLM.coeFn_compLp (p := 2) (μ := sys.μA) u).mono fun x hx ↦ by simp [hx]

theorem lpRealToComplex_ae_eq (u : Lp ℝ 2 sys.μA) :
    (sys.lpRealToComplex u : A → ℂ) =ᵐ[sys.μA] fun x ↦ ((u : A → ℝ) x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp u

/-- Plancherel transform restricted to real-valued `Lp ℝ 2 sys.μA`. -/
def plancherelReal : Lp ℝ 2 sys.μA →ₗᵢ[ℝ] Lp ℂ 2 sys.μDual where
  toLinearMap :=
    { toFun u := sys.plancherel (sys.lpRealToComplex u)
      map_add' u v := by simp
      map_smul' c u := by
        rw [map_smul, ← algebraMap_smul ℂ c, map_smul, algebraMap_smul]; rfl }
  norm_map' u := by simp

theorem plancherelReal_def (u : Lp ℝ 2 sys.μA) :
    sys.plancherelReal u = sys.plancherel (sys.lpRealToComplex u) := by
  rfl

/-- Inverse Fourier representation in `L²` when the Plancherel transform is integrable. -/
theorem ae_eq_inverseFourier_of_integrable
    (u : Lp ℂ 2 sys.μDual) (hu1 : Integrable (u : Dual → ℂ) sys.μDual) :
    (sys.plancherel.symm u : A → ℂ) =ᵐ[sys.μA]
      fun x ↦ ∫ ξ, (u : Dual → ℂ) ξ * (pair x ξ : ℂ) ∂sys.μDual := by
  have h1 : MemLp (u : Dual → ℂ) 1 sys.μDual := memLp_one_iff_integrable.mpr hu1
  have h2 : MemLp (u : Dual → ℂ) 2 sys.μDual := Lp.memLp u
  simpa only [Lp.toLp_coeFn u] using sys.plancherel_symm_ae_eq_inverseFourier h1 h2

private noncomputable def invDualLp : Lp ℂ 2 sys.μDual →L[ℝ] Lp ℂ 2 sys.μDual :=
  let _ := sys.instInvInvariantDual
  let hmp : MeasurePreserving Inv.inv sys.μDual sys.μDual :=
    Measure.measurePreserving_inv sys.μDual
  { toLinearMap :=
      { toFun φ := Lp.compMeasurePreserving Inv.inv hmp φ
        map_add' φ ψ := by
          ext1
          filter_upwards [Lp.coeFn_compMeasurePreserving (φ + ψ) hmp,
            (Lp.coeFn_add φ ψ).comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae,
            Lp.coeFn_add (Lp.compMeasurePreserving Inv.inv hmp φ)
              (Lp.compMeasurePreserving Inv.inv hmp ψ),
            Lp.coeFn_compMeasurePreserving φ hmp,
            Lp.coeFn_compMeasurePreserving ψ hmp] with ξ h1 h2 h3 h4 h5
          dsimp only [Function.comp_def] at h1 h2 h4 h5
          rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5]
        map_smul' c φ := by
          ext1
          filter_upwards [Lp.coeFn_compMeasurePreserving (c • φ) hmp,
            (Lp.coeFn_smul c φ).comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae,
            Lp.coeFn_smul c (Lp.compMeasurePreserving Inv.inv hmp φ),
            Lp.coeFn_compMeasurePreserving φ hmp] with ξ h1 h2 h3 h4
          dsimp only [Function.comp_def] at h1 h2 h4
          rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4] }
    cont := (Lp.isometry_compMeasurePreserving hmp).continuous }

private lemma coeFn_invDualLp (φ : Lp ℂ 2 sys.μDual) :
    (sys.invDualLp φ : Dual → ℂ) =ᵐ[sys.μDual] fun ξ ↦ (φ : Dual → ℂ) ξ⁻¹ :=
  let _ := sys.instInvInvariantDual
  Lp.coeFn_compMeasurePreserving φ (Measure.measurePreserving_inv sys.μDual)

private noncomputable def conjDualLp : Lp ℂ 2 sys.μDual →L[ℝ] Lp ℂ 2 sys.μDual :=
  LinearMap.mkContinuous
    { toFun φ := Complex.conjCLE.toContinuousLinearMap.compLp φ
      map_add' φ ψ := by
        ext1
        filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (p := 2) (μ := sys.μDual)
          (φ + ψ),
          Lp.coeFn_add (Complex.conjCLE.toContinuousLinearMap.compLp (p := 2) (μ := sys.μDual) φ)
            (Complex.conjCLE.toContinuousLinearMap.compLp (p := 2) (μ := sys.μDual) ψ),
          Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (p := 2) (μ := sys.μDual) φ,
          Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (p := 2) (μ := sys.μDual) ψ,
          Lp.coeFn_add φ ψ] with ξ h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, map_add, h2, Pi.add_apply, h3, h4]
      map_smul' c φ := by
        ext1
        filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (p := 2) (μ := sys.μDual)
          (c • φ),
          Lp.coeFn_smul c
            (Complex.conjCLE.toContinuousLinearMap.compLp (p := 2) (μ := sys.μDual) φ),
          Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (p := 2) (μ := sys.μDual) φ,
          Lp.coeFn_smul c φ] with ξ h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply, map_smul, RingHom.id_apply, h2, Pi.smul_apply, h3] }
    ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖
    fun φ ↦ Complex.conjCLE.toContinuousLinearMap.norm_compLp_le φ

private lemma coeFn_conjDualLp (φ : Lp ℂ 2 sys.μDual) :
    (sys.conjDualLp φ : Dual → ℂ) =ᵐ[sys.μDual] fun ξ ↦ star ((φ : Dual → ℂ) ξ) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp φ

private noncomputable def conjALp : Lp ℂ 2 sys.μA →L[ℝ] Lp ℂ 2 sys.μA :=
  LinearMap.mkContinuous
    { toFun u := Complex.conjCLE.toContinuousLinearMap.compLp u
      map_add' u v := by
        ext1
        filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (p := 2) (μ := sys.μA)
          (u + v),
          Lp.coeFn_add (Complex.conjCLE.toContinuousLinearMap.compLp (p := 2) (μ := sys.μA) u)
            (Complex.conjCLE.toContinuousLinearMap.compLp (p := 2) (μ := sys.μA) v),
          Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (p := 2) (μ := sys.μA) u,
          Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (p := 2) (μ := sys.μA) v,
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, map_add, h2, Pi.add_apply, h3, h4]
      map_smul' c u := by
        ext1
        filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (p := 2) (μ := sys.μA)
          (c • u),
          Lp.coeFn_smul c (Complex.conjCLE.toContinuousLinearMap.compLp (p := 2) (μ := sys.μA) u),
          Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (p := 2) (μ := sys.μA) u,
          Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply, map_smul, RingHom.id_apply, h2, Pi.smul_apply, h3] }
    ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖
    fun u ↦ Complex.conjCLE.toContinuousLinearMap.norm_compLp_le u

private lemma coeFn_conjALp (u : Lp ℂ 2 sys.μA) :
    (sys.conjALp u : A → ℂ) =ᵐ[sys.μA] fun x ↦ star ((u : A → ℂ) x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp u

/-- The Plancherel transform of a real-valued `L²(A)` function satisfies Hermitian inversion
symmetry `û(ξ⁻¹) = star (û(ξ))` almost everywhere on `Dual`. -/
theorem plancherelReal_inv_ae_eq_star (u : Lp ℝ 2 sys.μA) :
    (fun ξ ↦ (sys.plancherelReal u : Dual → ℂ) ξ⁻¹) =ᵐ[sys.μDual]
      fun ξ ↦ star ((sys.plancherelReal u : Dual → ℂ) ξ) := by
  let _ := sys.instInvInvariantDual
  have hmp : MeasurePreserving Inv.inv sys.μDual sys.μDual :=
    Measure.measurePreserving_inv sys.μDual
  let S : Set (Lp ℝ 2 sys.μA) :=
    {v | sys.invDualLp (sys.plancherelReal v) = sys.conjDualLp (sys.plancherelReal v)}
  have hSclosed : IsClosed S :=
    isClosed_eq (sys.invDualLp.continuous.comp sys.plancherelReal.continuous)
      (sys.conjDualLp.continuous.comp sys.plancherelReal.continuous)
  have hSdense : ∀ v ∈ (Lp.simpleFunc ℝ 2 sys.μA : Set (Lp ℝ 2 sys.μA)), v ∈ S := by
    intro v hv
    lift v to Lp.simpleFunc ℝ 2 sys.μA using hv
    let s : SimpleFunc A ℝ := Lp.simpleFunc.toSimpleFunc v
    have hs1 : MemLp s 1 sys.μA :=
      (SimpleFunc.memLp_iff one_ne_zero ENNReal.coe_ne_top).mpr
        ((SimpleFunc.memLp_iff two_ne_zero ENNReal.coe_ne_top).mp (Lp.simpleFunc.memLp v))
    have hs2 : MemLp s 2 sys.μA := Lp.simpleFunc.memLp v
    let sC : A → ℂ := fun x ↦ (s x : ℂ)
    have hc1 : MemLp sC 1 sys.μA := Complex.ofRealCLM.comp_memLp' hs1
    have hc2 : MemLp sC 2 sys.μA := Complex.ofRealCLM.comp_memLp' hs2
    have hcoe : sys.lpRealToComplex (v : Lp ℝ 2 sys.μA) = hc2.toLp sC := by
      ext1
      filter_upwards [sys.lpRealToComplex_ae_eq (v : Lp ℝ 2 sys.μA), hc2.coeFn_toLp,
        Lp.simpleFunc.toSimpleFunc_eq_toFun v] with x h1 h2 h3
      rw [h1, h2]
      dsimp only [sC, s]
      rw [h3]
    have hft : (sys.plancherelReal (v : Lp ℝ 2 sys.μA) : Dual → ℂ) =ᵐ[sys.μDual]
        fun ξ ↦ ∫ x, sC x * star (pair x ξ : ℂ) ∂sys.μA := by
      simpa only [plancherelReal_def, hcoe] using sys.plancherel_ae_eq_fourierTransform hc1 hc2
    have hinv : (fun ξ ↦ (sys.plancherelReal (v : Lp ℝ 2 sys.μA) : Dual → ℂ) ξ⁻¹) =ᵐ[sys.μDual]
        fun ξ ↦ ∫ x, sC x * star (pair x ξ⁻¹ : ℂ) ∂sys.μA :=
      hft.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae
    have hstar (ξ : Dual) : ∫ x, sC x * star (pair x ξ⁻¹ : ℂ) ∂sys.μA =
        star (∫ x, sC x * star (pair x ξ : ℂ) ∂sys.μA) := by
      rw [RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [sC]
      rw [map_mul, Complex.conj_ofReal]
      congr 1
      change star (pair x ξ⁻¹ : ℂ) = (starRingEnd ℂ) (star (pair x ξ : ℂ))
      rw [sys.pair_inv_right, Circle.coe_inv_eq_conj]
      rfl
    refine Lp.ext ?_
    filter_upwards [sys.coeFn_invDualLp (sys.plancherelReal (v : Lp ℝ 2 sys.μA)),
      sys.coeFn_conjDualLp (sys.plancherelReal (v : Lp ℝ 2 sys.μA)),
      hinv, hft] with ξ h1 h2 h3 h4
    rw [h1, h2, h3, hstar ξ, ← h4]
  have hSu : u ∈ S := by
    have hsub : (Lp.simpleFunc ℝ 2 sys.μA : Set (Lp ℝ 2 sys.μA)) ⊆ S := hSdense
    have hcl := closure_mono hsub
    rw [(Lp.simpleFunc.dense (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).closure_eq,
      hSclosed.closure_eq] at hcl
    exact hcl (Set.mem_univ u)
  filter_upwards [sys.coeFn_invDualLp (sys.plancherelReal u),
    sys.coeFn_conjDualLp (sys.plancherelReal u)] with ξ h1 h2
  rw [← h1, ← h2, hSu]

/-- Converse to `plancherelReal_inv_ae_eq_star`: any `φ ∈ L²(Dual; ℂ)` satisfying
`φ(ξ⁻¹) = star (φ(ξ))` almost everywhere is the Plancherel transform of a real-valued
`u ∈ L²(A; ℝ)`. -/
theorem exists_plancherelReal_eq_of_inv_ae_eq_star (φ : Lp ℂ 2 sys.μDual)
    (hφ : (fun ξ ↦ (φ : Dual → ℂ) ξ⁻¹) =ᵐ[sys.μDual] fun ξ ↦ star ((φ : Dual → ℂ) ξ)) :
    ∃ u : Lp ℝ 2 sys.μA, sys.plancherelReal u = φ := by
  let _ := sys.instInvInvariantDual
  have hmp : MeasurePreserving Inv.inv sys.μDual sys.μDual :=
    Measure.measurePreserving_inv sys.μDual
  have hJC : sys.invDualLp φ = sys.conjDualLp φ := by
    ext1
    filter_upwards [sys.coeFn_invDualLp φ, sys.coeFn_conjDualLp φ, hφ] with ξ h1 h2 h3
    rw [h1, h2, h3]
  have h_real : sys.conjALp (sys.plancherel.symm φ) = sys.plancherel.symm φ := by
    let T : Set (Lp ℂ 2 sys.μDual) :=
      {ψ | sys.conjALp (sys.plancherel.symm ψ) = sys.plancherel.symm ψ}
    have hTclosed : IsClosed T :=
      isClosed_eq (sys.conjALp.continuous.comp sys.plancherel.symm.continuous)
        sys.plancherel.symm.continuous
    have hsym_approx : ∀ s : Lp.simpleFunc ℂ 2 sys.μDual,
        (1 / 2 : ℝ) • ((s : Lp ℂ 2 sys.μDual) + sys.conjDualLp (sys.invDualLp s)) ∈ T := by
      intro s
      let sc : SimpleFunc Dual ℂ := Lp.simpleFunc.toSimpleFunc s
      have hsc1 : MemLp sc 1 sys.μDual :=
        (SimpleFunc.memLp_iff one_ne_zero ENNReal.coe_ne_top).mpr
          ((SimpleFunc.memLp_iff two_ne_zero ENNReal.coe_ne_top).mp (Lp.simpleFunc.memLp s))
      have hsc2 : MemLp sc 2 sys.μDual := Lp.simpleFunc.memLp s
      let ψ : Dual → ℂ := fun ξ ↦ (1 / 2 : ℝ) • (sc ξ + star (sc ξ⁻¹))
      have hinv1 : MemLp (fun ξ ↦ star (sc ξ⁻¹)) 1 sys.μDual :=
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hsc1.comp_measurePreserving hmp))
      have hinv2 : MemLp (fun ξ ↦ star (sc ξ⁻¹)) 2 sys.μDual :=
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hsc2.comp_measurePreserving hmp))
      have hψ1 : MemLp ψ 1 sys.μDual := (hsc1.add hinv1).const_smul (1 / 2 : ℝ)
      have hψ2 : MemLp ψ 2 sys.μDual := (hsc2.add hinv2).const_smul (1 / 2 : ℝ)
      have hψLp : hψ2.toLp ψ =
          (1 / 2 : ℝ) • ((s : Lp ℂ 2 sys.μDual) + sys.conjDualLp (sys.invDualLp s)) := by
        ext1
        filter_upwards [hψ2.coeFn_toLp,
          Lp.coeFn_smul (1 / 2 : ℝ) ((s : Lp ℂ 2 sys.μDual) + sys.conjDualLp (sys.invDualLp s)),
          Lp.coeFn_add (s : Lp ℂ 2 sys.μDual) (sys.conjDualLp (sys.invDualLp s)),
          Lp.simpleFunc.toSimpleFunc_eq_toFun s,
          (Lp.simpleFunc.toSimpleFunc_eq_toFun s).comp_tendsto
            hmp.quasiMeasurePreserving.tendsto_ae,
          sys.coeFn_conjDualLp (sys.invDualLp s),
          sys.coeFn_invDualLp (s : Lp ℂ 2 sys.μDual)] with ξ h1 h2 h3 h4 h4inv h5 h6
        rw [h1, h2, Pi.smul_apply, h3, Pi.add_apply, h5, h6]
        change (1 / 2 : ℝ) • (sc ξ + star (sc ξ⁻¹)) =
          (1 / 2 : ℝ) • ((s : Dual → ℂ) ξ + star ((s : Dual → ℂ) ξ⁻¹))
        dsimp only [Function.comp_def, sc] at h4 h4inv
        rw [h4, h4inv]
      change sys.conjALp (sys.plancherel.symm _) = sys.plancherel.symm _
      rw [← hψLp]
      have hinv_ft := sys.plancherel_symm_ae_eq_inverseFourier hψ1 hψ2
      refine Lp.ext ?_
      filter_upwards [sys.coeFn_conjALp (sys.plancherel.symm (hψ2.toLp ψ)), hinv_ft]
        with x h1 h2
      rw [h1, h2]
      have hself : star (∫ ξ, ψ ξ * (pair x ξ : ℂ) ∂sys.μDual) =
          ∫ ξ, ψ ξ * (pair x ξ : ℂ) ∂sys.μDual := by
        rw [RCLike.star_def, ← integral_conj]
        have h1 : (fun ξ ↦ (starRingEnd ℂ) (ψ ξ * (pair x ξ : ℂ))) =
            fun ξ ↦ ψ ξ⁻¹ * (pair x ξ⁻¹ : ℂ) := by
          ext ξ
          rw [map_mul]
          have hstar_ψ : (starRingEnd ℂ) (ψ ξ) = ψ ξ⁻¹ := by
            simp only [ψ, Complex.real_smul, map_mul, Complex.conj_ofReal,
              map_add, ← RCLike.star_def, star_star, inv_inv, add_comm]
          have hstar_p : (starRingEnd ℂ) (pair x ξ : ℂ) = (pair x ξ⁻¹ : ℂ) := by
            rw [sys.pair_inv_right, Circle.coe_inv_eq_conj]
          rw [hstar_ψ, hstar_p]
        rw [h1, integral_inv_eq_self (fun ξ ↦ ψ ξ * (pair x ξ : ℂ)) sys.μDual]
      exact hself
    let symMap : Lp ℂ 2 sys.μDual →L[ℝ] Lp ℂ 2 sys.μDual :=
      (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + sys.conjDualLp.comp sys.invDualLp)
    have hsym_φ : symMap φ = φ := by
      have hcc : sys.conjDualLp (sys.conjDualLp φ) = φ := by
        ext1
        filter_upwards [sys.coeFn_conjDualLp (sys.conjDualLp φ),
          sys.coeFn_conjDualLp φ] with ξ h1 h2
        rw [h1, h2, star_star]
      simp only [symMap, smul_apply, add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, hJC, hcc]
      rw [← two_smul ℝ φ, smul_smul]
      norm_num
    have hmem_cl : φ ∈ closure (Lp.simpleFunc ℂ 2 sys.μDual : Set (Lp ℂ 2 sys.μDual)) := by
      rw [(Lp.simpleFunc.dense (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).closure_eq]
      exact Set.mem_univ φ
    obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hmem_cl
    have htend : Filter.Tendsto (fun n ↦ symMap (seq n)) Filter.atTop (𝓝 φ) := by
      simpa only [hsym_φ, Function.comp_def] using
        (symMap.continuous.tendsto φ).comp hseq_tend
    refine hTclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn : seq n ∈ (Lp.simpleFunc ℂ 2 sys.μDual : Set (Lp ℂ 2 sys.μDual)) := hseq_mem n
    lift seq n to Lp.simpleFunc ℂ 2 sys.μDual using hn with sn
    exact hsym_approx sn
  have hreal_ae : (fun x ↦ ((sys.plancherel.symm φ : A → ℂ) x).im) =ᵐ[sys.μA] 0 := by
    filter_upwards [sys.coeFn_conjALp (sys.plancherel.symm φ)] with x h1
    have h2 : (sys.conjALp (sys.plancherel.symm φ) : A → ℂ) x =
        (sys.plancherel.symm φ : A → ℂ) x :=
      congrArg (fun f : Lp ℂ 2 sys.μA ↦ (f : A → ℂ) x) h_real
    have him := congrArg Complex.im (h1.symm.trans h2)
    simp only [RCLike.star_def, Complex.conj_im] at him
    rw [Pi.zero_apply]
    linarith
  let u : Lp ℝ 2 sys.μA := Complex.reCLM.compLp (sys.plancherel.symm φ)
  refine ⟨u, ?_⟩
  have huC : sys.lpRealToComplex u = sys.plancherel.symm φ := by
    ext1
    filter_upwards [sys.lpRealToComplex_ae_eq u,
      Complex.reCLM.coeFn_compLp (p := 2) (μ := sys.μA) (sys.plancherel.symm φ),
      hreal_ae] with x h1 h2 h3
    rw [h1, h2]
    exact Complex.ext rfl (by simpa using h3.symm)
  rw [plancherelReal_def, huC, LinearIsometryEquiv.apply_symm_apply]

end FourierDualityPair

/-- Complete harmonic-analytic duality for an additive LCA group `G` and closed subgroup `H`,
combining `FourierDualityPair` on `G` and `H`, Haar measure on `dualAnnihilator H.toSubgroup`,
and Weil's quotient Haar decomposition (`lem:Fubini`). -/
structure SubgroupFourierDuality (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (H : AddSubgroup G)
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)] where
  isClosed_subgroup : IsClosed (H : Set G)
  /-- Ambient group Fourier duality package on `G` and `Ĝ`. -/
  systemG : FourierDualityPair G (PontryaginDual (Multiplicative G))
    (fun x ξ ↦ ξ (Multiplicative.ofAdd x))
  /-- Subgroup Fourier duality package on `H` and `Ĝ / H⊥`. -/
  systemH : FourierDualityPair H
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (fun x ξH ↦ quotCharEval ξH x)
  /-- Haar measure on the annihilator `H⊥` normalized for Weil's coset formula. -/
  μPerp : Measure (PontryaginDual.dualAnnihilator H.toSubgroup)
  instHaarPerp : Measure.IsHaarMeasure μPerp
  instSigmaFinitePerp : SigmaFinite μPerp
  instInvInvariantPerp : μPerp.IsInvInvariant
  weil_lintegral : ∀ {Φ : PontryaginDual (Multiplicative G) → ℝ≥0∞},
    AEMeasurable Φ systemG.μDual →
    (∀ᵐ ξH ∂systemH.μDual,
      AEMeasurable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        Φ (ξH.out * ξPerp.1)) μPerp) ∧
    AEMeasurable
      (fun ξH ↦ ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        Φ (ξH.out * ξPerp.1) ∂μPerp)
      systemH.μDual ∧
    ∫⁻ ξ, Φ ξ ∂systemG.μDual =
      ∫⁻ ξH, ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        Φ (ξH.out * ξPerp.1) ∂μPerp ∂systemH.μDual

namespace SubgroupFourierDuality

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {H : AddSubgroup G}
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]
  [MeasurableSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [MeasurableSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  (sys : SubgroupFourierDuality G H)

scoped instance instHaarPerpScoped : Measure.IsHaarMeasure sys.μPerp := sys.instHaarPerp

scoped instance instSigmaFinitePerpScoped : SigmaFinite sys.μPerp := sys.instSigmaFinitePerp

scoped instance instInvInvariantPerpScoped : sys.μPerp.IsInvInvariant := sys.instInvInvariantPerp

/-- Fiberwise Lebesgue integral over `dualAnnihilator H.toSubgroup` is independent of the
chosen coset representative `ξ₀` with `QuotientGroup.mk ξ₀ = ξH`. -/
theorem lintegral_annihilator_coset_eq (Φ : PontryaginDual (Multiplicative G) → ℝ≥0∞)
    {ξ₀ : PontryaginDual (Multiplicative G)}
    {ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup}
    (hξ : QuotientGroup.mk ξ₀ = ξH) :
    ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, Φ (ξ₀ * ξPerp.1) ∂sys.μPerp =
      ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, Φ (ξH.out * ξPerp.1) ∂sys.μPerp := by
  have hmem : ξ₀⁻¹ * ξH.out ∈ PontryaginDual.dualAnnihilator H.toSubgroup := by
    rw [← QuotientGroup.leftRel_apply]
    exact Quotient.exact' (hξ.trans (Quotient.out_eq' ξH).symm)
  let η₀ : PontryaginDual.dualAnnihilator H.toSubgroup := ⟨ξ₀⁻¹ * ξH.out, hmem⟩
  have hshift := lintegral_mul_left_eq_self
    (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (ξ₀ * ξPerp.1))
    (μ := sys.μPerp) η₀
  have hfun : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (ξ₀ * (η₀ * ξPerp).1)) =
      fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (ξH.out * ξPerp.1) := by
    ext ξPerp
    change Φ (ξ₀ * ((ξ₀⁻¹ * ξH.out) * ξPerp.1)) = Φ (ξH.out * ξPerp.1)
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hfun] at hshift
  exact hshift.symm

/-- Fiberwise Bochner integral over `dualAnnihilator H.toSubgroup` is independent of the chosen
coset representative `ξ₀` with `QuotientGroup.mk ξ₀ = ξH`. -/
theorem integral_annihilator_coset_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : PontryaginDual (Multiplicative G) → E)
    {ξ₀ : PontryaginDual (Multiplicative G)}
    {ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup}
    (hξ : QuotientGroup.mk ξ₀ = ξH) :
    ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, Φ (ξ₀ * ξPerp.1) ∂sys.μPerp =
      ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup, Φ (ξH.out * ξPerp.1) ∂sys.μPerp := by
  have hmem : ξ₀⁻¹ * ξH.out ∈ PontryaginDual.dualAnnihilator H.toSubgroup := by
    rw [← QuotientGroup.leftRel_apply]
    exact Quotient.exact' (hξ.trans (Quotient.out_eq' ξH).symm)
  let η₀ : PontryaginDual.dualAnnihilator H.toSubgroup := ⟨ξ₀⁻¹ * ξH.out, hmem⟩
  have hshift := integral_mul_left_eq_self
    (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (ξ₀ * ξPerp.1))
    (μ := sys.μPerp) η₀
  have hfun : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (ξ₀ * (η₀ * ξPerp).1)) =
      fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (ξH.out * ξPerp.1) := by
    ext ξPerp
    change Φ (ξ₀ * ((ξ₀⁻¹ * ξH.out) * ξPerp.1)) = Φ (ξH.out * ξPerp.1)
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hfun] at hshift
  exact hshift.symm

/-- Preimages under `QuotientGroup.mk` of `systemH.μDual`-null sets are `systemG.μDual`-null. -/
theorem null_preimage_mk_of_null
    {s : Set (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)}
    (hs : sys.systemH.μDual s = 0) :
    sys.systemG.μDual (QuotientGroup.mk ⁻¹' s) = 0 := by
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
  have hmk : Measurable (QuotientGroup.mk : PontryaginDual (Multiplicative G) →
      PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :=
    continuous_quotient_mk'.measurable
  have hS : MeasurableSet (QuotientGroup.mk ⁻¹' t) := htm.preimage hmk
  have hmeas : AEMeasurable
      ((QuotientGroup.mk ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞))) sys.systemG.μDual :=
    (measurable_const.indicator hS).aemeasurable
  have hw := (sys.weil_lintegral hmeas).2.2
  have hlin : ∫⁻ ξ, (QuotientGroup.mk ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ ∂sys.systemG.μDual =
      sys.systemG.μDual (QuotientGroup.mk ⁻¹' t) := by
    simp [lintegral_indicator hS]
  have hcoset : ∀ ξH : PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup,
      (∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        (QuotientGroup.mk ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξH.out * ξPerp.1) ∂sys.μPerp) =
      t.indicator (fun _ ↦ sys.μPerp Set.univ) ξH := by
    intro ξH
    have hq : ∀ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        QuotientGroup.mk (ξH.out * ξPerp.1) = ξH := by
      intro ξPerp
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr ξPerp.2, mul_one]
      exact Quotient.out_eq' ξH
    by_cases hξH : ξH ∈ t
    · rw [Set.indicator_of_mem hξH]
      have h1 : ∀ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          (QuotientGroup.mk ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξH.out * ξPerp.1) = 1 :=
        fun ξPerp ↦ Set.indicator_of_mem (by simpa [Set.mem_preimage, hq ξPerp] using hξH) _
      simp_rw [h1, lintegral_const, one_mul]
    · rw [Set.indicator_of_notMem hξH]
      have h0 : ∀ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          (QuotientGroup.mk ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξH.out * ξPerp.1) = 0 :=
        fun ξPerp ↦ Set.indicator_of_notMem (by simpa [Set.mem_preimage, hq ξPerp] using hξH) _
      simp_rw [h0, lintegral_zero]
  have hzero : sys.systemG.μDual (QuotientGroup.mk ⁻¹' t) = 0 := by
    rw [← hlin, hw]
    simp_rw [hcoset]
    rw [lintegral_indicator htm, setLIntegral_const, ht0, mul_zero]
  exact measure_mono_null (Set.preimage_mono hst) hzero

/-- Almost-everywhere equality on the quotient dual pulls back along `QuotientGroup.mk` to
almost-everywhere equality on `PontryaginDual (Multiplicative G)`. -/
theorem ae_comp_mk_of_ae {α : Type*}
    {f g : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup → α}
    (h : f =ᵐ[sys.systemH.μDual] g) :
    (fun ξ ↦ f (QuotientGroup.mk ξ)) =ᵐ[sys.systemG.μDual]
      fun ξ ↦ g (QuotientGroup.mk ξ) := by
  rw [Filter.EventuallyEq, ae_iff] at h ⊢
  have hsub : {ξ | ¬f (QuotientGroup.mk ξ) = g (QuotientGroup.mk ξ)} =
      QuotientGroup.mk ⁻¹' {ξH | ¬f ξH = g ξH} := rfl
  rw [hsub]
  exact sys.null_preimage_mk_of_null h

/-- Pullback along `QuotientGroup.mk` preserves `AEMeasurable`. -/
theorem aemeasurable_comp_mk {α : Type*} [MeasurableSpace α]
    {f : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup → α}
    (hf : AEMeasurable f sys.systemH.μDual) :
    AEMeasurable (fun ξ ↦ f (QuotientGroup.mk ξ)) sys.systemG.μDual :=
  ⟨fun ξ ↦ hf.mk f (QuotientGroup.mk ξ),
    hf.measurable_mk.comp continuous_quotient_mk'.measurable,
    sys.ae_comp_mk_of_ae hf.ae_eq_mk⟩

/-- Pullback along `QuotientGroup.mk` preserves `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_comp_mk {E : Type*} [TopologicalSpace E]
    {f : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup → E}
    (hf : AEStronglyMeasurable f sys.systemH.μDual) :
    AEStronglyMeasurable (fun ξ ↦ f (QuotientGroup.mk ξ)) sys.systemG.μDual :=
  ⟨fun ξ ↦ hf.mk f (QuotientGroup.mk ξ),
    hf.stronglyMeasurable_mk.comp_measurable continuous_quotient_mk'.measurable,
    sys.ae_comp_mk_of_ae hf.ae_eq_mk⟩

private theorem weil_integral_nonneg_measurable {f : PontryaginDual (Multiplicative G) → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ ξ, 0 ≤ f ξ) (hf_int : Integrable f sys.systemG.μDual) :
    (∀ᵐ ξH ∂sys.systemH.μDual,
      Integrable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        f (ξH.out * ξPerp.1)) sys.μPerp) ∧
    Integrable
      (fun ξH ↦ ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        f (ξH.out * ξPerp.1) ∂sys.μPerp)
      sys.systemH.μDual ∧
    ∫ ξ, f ξ ∂sys.systemG.μDual =
      ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        f (ξH.out * ξPerp.1) ∂sys.μPerp ∂sys.systemH.μDual := by
  let Φ : PontryaginDual (Multiplicative G) → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (f ξ)
  have hΦ_meas : AEMeasurable Φ sys.systemG.μDual := hf_meas.ennreal_ofReal.aemeasurable
  obtain ⟨h1, h2, h3⟩ := sys.weil_lintegral hΦ_meas
  have hlt_top : ∫⁻ ξ, Φ ξ ∂sys.systemG.μDual < ⊤ := by
    simpa [Φ, hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn)] using
      hf_int.hasFiniteIntegral
  have houter_lt : ∫⁻ ξH, ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      Φ (ξH.out * ξPerp.1) ∂sys.μPerp ∂sys.systemH.μDual < ⊤ := by
    rwa [← h3]
  have hae_lt : ∀ᵐ ξH ∂sys.systemH.μDual,
      (∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        Φ (ξH.out * ξPerp.1) ∂sys.μPerp) < ⊤ :=
    ae_lt_top' h2 houter_lt.ne
  have hfib_int : ∀ᵐ ξH ∂sys.systemH.μDual,
      Integrable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        f (ξH.out * ξPerp.1)) sys.μPerp := by
    filter_upwards [hae_lt] with ξH hξH
    have hcont : Continuous (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        ξH.out * ξPerp.1) := continuous_const.mul continuous_subtype_val
    have hm : AEStronglyMeasurable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        f (ξH.out * ξPerp.1)) sys.μPerp := (hf_meas.comp hcont.measurable).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ξPerp ↦ hf_nn _)]
  let Gfun : (PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) → ℝ≥0∞ :=
    fun ξH ↦ ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      Φ (ξH.out * ξPerp.1) ∂sys.μPerp
  have hG_ae : (fun ξH ↦ ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      f (ξH.out * ξPerp.1) ∂sys.μPerp) =ᵐ[sys.systemH.μDual] fun ξH ↦ (Gfun ξH).toReal := by
    filter_upwards [hfib_int] with ξH hξH
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ hf_nn _)
      hξH.aestronglyMeasurable]
  have hG_int : Integrable (fun ξH ↦ (Gfun ξH).toReal) sys.systemH.μDual := by
    refine ⟨h2.ennreal_toReal.aestronglyMeasurable, ?_⟩
    change ∫⁻ ξH, ‖(Gfun ξH).toReal‖ₑ ∂sys.systemH.μDual < ⊤
    calc
      ∫⁻ ξH, ‖(Gfun ξH).toReal‖ₑ ∂sys.systemH.μDual
          = ∫⁻ ξH, ENNReal.ofReal (Gfun ξH).toReal ∂sys.systemH.μDual := by
            refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξH ↦ ?_)
            dsimp only
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∫⁻ ξH, Gfun ξH ∂sys.systemH.μDual :=
            lintegral_mono fun ξH ↦ ENNReal.ofReal_toReal_le
      _ < ⊤ := houter_lt
  have hint_out := hG_int.congr hG_ae.symm
  have heq : ∫ ξ, f ξ ∂sys.systemG.μDual =
      ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        f (ξH.out * ξPerp.1) ∂sys.μPerp ∂sys.systemH.μDual := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
        hf_int.aestronglyMeasurable,
      h3, ← integral_toReal h2 hae_lt, integral_congr_ae hG_ae.symm]
  exact ⟨hfib_int, hint_out, heq⟩

private lemma integral_split_re_im {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c d : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) :
    ∫ x, ((a x - b x : ℝ) : ℂ) + Complex.I * ((c x - d x : ℝ) : ℂ) ∂μ =
      ((∫ x, a x ∂μ - ∫ x, b x ∂μ : ℝ) : ℂ) +
        Complex.I * ((∫ x, c x ∂μ - ∫ x, d x ∂μ : ℝ) : ℂ) := by
  have h1 : Integrable (fun x ↦ ((a x - b x : ℝ) : ℂ)) μ := (ha.sub hb).ofReal
  have h2 : Integrable (fun x ↦ Complex.I * ((c x - d x : ℝ) : ℂ)) μ :=
    (hc.sub hd).ofReal.const_mul Complex.I
  rw [integral_add h1 h2, integral_complex_ofReal, integral_sub ha hb, integral_const_mul,
    integral_complex_ofReal, integral_sub hc hd]

/-- Complex Bochner version of Weil's quotient Haar decomposition (`lem:Fubini`). -/
theorem weil_integral {Φ : PontryaginDual (Multiplicative G) → ℂ}
    (hΦ : Integrable Φ sys.systemG.μDual) :
    (∀ᵐ ξH ∂sys.systemH.μDual,
      Integrable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        Φ (ξH.out * ξPerp.1)) sys.μPerp) ∧
    Integrable
      (fun ξH ↦ ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        Φ (ξH.out * ξPerp.1) ∂sys.μPerp)
      sys.systemH.μDual ∧
    ∫ ξ, Φ ξ ∂sys.systemG.μDual =
      ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        Φ (ξH.out * ξPerp.1) ∂sys.μPerp ∂sys.systemH.μDual := by
  let Φ₀ : PontryaginDual (Multiplicative G) → ℂ := hΦ.aestronglyMeasurable.mk Φ
  have hΦ_eq : Φ =ᵐ[sys.systemG.μDual] Φ₀ := hΦ.aestronglyMeasurable.ae_eq_mk
  have hΦ₀_meas : Measurable Φ₀ := hΦ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hΦ₀_int : Integrable Φ₀ sys.systemG.μDual := hΦ.congr hΦ_eq
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp hΦ_eq)
  have hN_lin : AEMeasurable (N.indicator (fun _ ↦ (1 : ℝ≥0∞))) sys.systemG.μDual :=
    (measurable_const.indicator hNm).aemeasurable
  have hN_w := (sys.weil_lintegral hN_lin).2.2
  have hN_zero : ∫⁻ ξ, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ ∂sys.systemG.μDual = 0 := by
    simp [lintegral_indicator hNm, hN0]
  have hae_fib : ∀ᵐ ξH ∂sys.systemH.μDual,
      (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ (ξH.out * ξPerp.1))
        =ᵐ[sys.μPerp]
      fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ₀ (ξH.out * ξPerp.1) := by
    have hzero_ae : ∀ᵐ ξH ∂sys.systemH.μDual,
        (∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
          N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξH.out * ξPerp.1) ∂sys.μPerp) = 0 :=
      (lintegral_eq_zero_iff' (sys.weil_lintegral hN_lin).2.1).mp (by rw [← hN_w, hN_zero])
    filter_upwards [hzero_ae] with ξH hξH
    have hcont : Continuous (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        ξH.out * ξPerp.1) := continuous_const.mul continuous_subtype_val
    have hm : AEMeasurable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξH.out * ξPerp.1)) sys.μPerp :=
      ((measurable_const.indicator hNm).comp hcont.measurable).aemeasurable
    have hae0 : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξH.out * ξPerp.1)) =ᵐ[sys.μPerp] 0 :=
      (lintegral_eq_zero_iff' hm).mp hξH
    filter_upwards [hae0] with ξPerp hξPerp
    by_contra hne
    have hmem : ξH.out * ξPerp.1 ∈ N := hNsub hne
    simp [Set.indicator_of_mem hmem] at hξPerp
  let rp : PontryaginDual (Multiplicative G) → ℝ := fun ξ ↦ max (Φ₀ ξ).re 0
  let rn : PontryaginDual (Multiplicative G) → ℝ := fun ξ ↦ max (-(Φ₀ ξ).re) 0
  let ip : PontryaginDual (Multiplicative G) → ℝ := fun ξ ↦ max (Φ₀ ξ).im 0
  let ineg : PontryaginDual (Multiplicative G) → ℝ := fun ξ ↦ max (-(Φ₀ ξ).im) 0
  have hrp_m : Measurable rp :=
    (Complex.continuous_re.measurable.comp hΦ₀_meas).max measurable_const
  have hrn_m : Measurable rn :=
    (Complex.continuous_re.measurable.comp hΦ₀_meas).neg.max measurable_const
  have hip_m : Measurable ip :=
    (Complex.continuous_im.measurable.comp hΦ₀_meas).max measurable_const
  have hin_m : Measurable ineg :=
    (Complex.continuous_im.measurable.comp hΦ₀_meas).neg.max measurable_const
  have hrp_int : Integrable rp sys.systemG.μDual :=
    (hΦ₀_int.re.pos_part.congr (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hrn_int : Integrable rn sys.systemG.μDual :=
    (hΦ₀_int.re.neg.pos_part.congr (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hip_int : Integrable ip sys.systemG.μDual :=
    (hΦ₀_int.im.pos_part.congr (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hin_int : Integrable ineg sys.systemG.μDual :=
    (hΦ₀_int.im.neg.pos_part.congr (Filter.Eventually.of_forall fun _ ↦ rfl))
  obtain ⟨hrp1, hrp2, hrp3⟩ := sys.weil_integral_nonneg_measurable hrp_m (fun _ ↦ le_max_right _ _)
    hrp_int
  obtain ⟨hrn1, hrn2, hrn3⟩ := sys.weil_integral_nonneg_measurable hrn_m (fun _ ↦ le_max_right _ _)
    hrn_int
  obtain ⟨hip1, hip2, hip3⟩ := sys.weil_integral_nonneg_measurable hip_m (fun _ ↦ le_max_right _ _)
    hip_int
  obtain ⟨hin1, hin2, hin3⟩ := sys.weil_integral_nonneg_measurable hin_m (fun _ ↦ le_max_right _ _)
    hin_int
  have hdecomp (z : ℂ) : z = ((max z.re 0 - max (-z.re) 0 : ℝ) : ℂ) +
      Complex.I * ((max z.im 0 - max (-z.im) 0 : ℝ) : ℂ) := by
    rcases le_total z.re 0 with hr | hr <;> rcases le_total z.im 0 with hi | hi <;>
      apply Complex.ext <;> simp [hr, hi]
  have hfib : ∀ᵐ ξH ∂sys.systemH.μDual,
      Integrable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        Φ (ξH.out * ξPerp.1)) sys.μPerp := by
    filter_upwards [hae_fib, hrp1, hrn1, hip1, hin1] with ξH heq hp1 hn1 hp2 hn2
    have hΦ₀_fib : Integrable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        Φ₀ (ξH.out * ξPerp.1)) sys.μPerp := by
      have hc : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ₀ (ξH.out * ξPerp.1)) =
          fun ξPerp ↦ ((rp (ξH.out * ξPerp.1) - rn (ξH.out * ξPerp.1) : ℝ) : ℂ) +
            Complex.I * ((ip (ξH.out * ξPerp.1) - ineg (ξH.out * ξPerp.1) : ℝ) : ℂ) := by
        ext ξPerp; exact hdecomp _
      rw [hc]
      exact (hp1.sub hn1).ofReal.add (((hp2.sub hn2).ofReal).const_mul Complex.I)
    exact hΦ₀_fib.congr heq.symm
  have houter_ae : (fun ξH ↦ ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      Φ (ξH.out * ξPerp.1) ∂sys.μPerp) =ᵐ[sys.systemH.μDual]
      fun ξH ↦ ((∫ ξPerp, rp (ξH.out * ξPerp.1) ∂sys.μPerp -
          ∫ ξPerp, rn (ξH.out * ξPerp.1) ∂sys.μPerp : ℝ) : ℂ) +
        Complex.I * ((∫ ξPerp, ip (ξH.out * ξPerp.1) ∂sys.μPerp -
          ∫ ξPerp, ineg (ξH.out * ξPerp.1) ∂sys.μPerp : ℝ) : ℂ) := by
    filter_upwards [hae_fib, hrp1, hrn1, hip1, hin1] with ξH heq h1 h2 h3 h4
    rw [integral_congr_ae heq]
    have hc : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ Φ₀ (ξH.out * ξPerp.1)) =
        fun ξPerp ↦ ((rp (ξH.out * ξPerp.1) - rn (ξH.out * ξPerp.1) : ℝ) : ℂ) +
          Complex.I * ((ip (ξH.out * ξPerp.1) - ineg (ξH.out * ξPerp.1) : ℝ) : ℂ) := by
      ext ξPerp; exact hdecomp _
    rw [hc]
    exact integral_split_re_im h1 h2 h3 h4
  have houter_int : Integrable (fun ξH ↦ ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      Φ (ξH.out * ξPerp.1) ∂sys.μPerp) sys.systemH.μDual :=
    ((hrp2.sub hrn2).ofReal.add ((hip2.sub hin2).ofReal.const_mul Complex.I)).congr houter_ae.symm
  refine ⟨hfib, houter_int, ?_⟩
  have hG_decomp : (fun ξ ↦ Φ₀ ξ) =
      fun ξ ↦ ((rp ξ - rn ξ : ℝ) : ℂ) + Complex.I * ((ip ξ - ineg ξ : ℝ) : ℂ) :=
    funext fun ξ ↦ hdecomp _
  rw [integral_congr_ae hΦ_eq]
  change ∫ ξ, Φ₀ ξ ∂sys.systemG.μDual = _
  rw [hG_decomp, integral_split_re_im hrp_int hrn_int hip_int hin_int, hrp3, hrn3, hip3,
    hin3, integral_congr_ae houter_ae, integral_split_re_im hrp2 hrn2 hip2 hin2]

/-- Real-valued version of Weil's quotient Haar decomposition (`lem:Fubini`). -/
theorem weil_integral_real {Φ : PontryaginDual (Multiplicative G) → ℝ}
    (hΦ : Integrable Φ sys.systemG.μDual) :
    (∀ᵐ ξH ∂sys.systemH.μDual,
      Integrable (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        Φ (ξH.out * ξPerp.1)) sys.μPerp) ∧
    Integrable
      (fun ξH ↦ ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        Φ (ξH.out * ξPerp.1) ∂sys.μPerp)
      sys.systemH.μDual ∧
    ∫ ξ, Φ ξ ∂sys.systemG.μDual =
      ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        Φ (ξH.out * ξPerp.1) ∂sys.μPerp ∂sys.systemH.μDual := by
  obtain ⟨h1, h2, h3⟩ := sys.weil_integral (Φ := fun ξ ↦ (Φ ξ : ℂ)) hΦ.ofReal
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with ξH hξH
    exact hξH.re
  · simpa only [RCLike.re_to_complex, integral_complex_ofReal, Complex.ofReal_re] using h2.re
  · have h3re := congrArg Complex.re h3
    simpa only [integral_complex_ofReal, Complex.ofReal_re] using h3re

/-- Fourier inversion decomposed along cosets of `dualAnnihilator H.toSubgroup` (`lem:Fubini`). -/
theorem weil_fourierInversion_eq {f : G → ℂ} (hf_cont : Continuous f)
    (hf1 : MemLp f 1 sys.systemG.μA)
    (hfHat1 : MemLp (sys.systemG.fourierTransform f) 1 sys.systemG.μDual) (x : G) :
    f x = ∫ ξH, ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      sys.systemG.fourierTransform f (ξH.out * ξPerp.1) *
        ((ξH.out * ξPerp.1) (Multiplicative.ofAdd x) : ℂ) ∂sys.μPerp ∂sys.systemH.μDual := by
  have hinv := sys.systemG.fourier_inversion hf_cont hf1 hfHat1 x
  have hprod : Integrable
      (fun ξ : PontryaginDual (Multiplicative G) ↦
        sys.systemG.fourierTransform f ξ * (ξ (Multiplicative.ofAdd x) : ℂ))
      sys.systemG.μDual := by
    have h1 := memLp_one_iff_integrable.mp hfHat1
    refine h1.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · exact h1.aestronglyMeasurable.mul
        ((TauCeti.PontryaginDual.continuous_coe_eval_const
          (Multiplicative.ofAdd x)).aestronglyMeasurable)
    · rw [norm_mul, Circle.norm_coe, mul_one]
  exact hinv.trans (sys.weil_integral hprod).2.2

end SubgroupFourierDuality

/-! ### 2. Stationary Kernels and Spectral Reproducing Kernel Hilbert Space -/

section StationaryKernel

universe u v

/-- A real-valued kernel `k : A → A → ℝ` on an LCA group `A` is stationary with spectral
density `kHat : Dual → ℝ` if `k` admits a Hilbert-space feature realization and
`kHat ∈ L¹(μDual) ∩ L∞(μDual)` is almost everywhere nonnegative and represents `k(x, y)` via
Bochner's Fourier integral (`prelim.tex` §2.2). -/
structure IsStationaryKernel {A : Type u} {Dual : Type v}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [MeasurableSpace A] [BorelSpace A]
    [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
    [MeasurableSpace Dual] [BorelSpace Dual]
    {pair : A → Dual → Circle} (sys : FourierDualityPair A Dual pair)
    (k : A → A → ℝ) (kHat : Dual → ℝ) : Prop where
  isKernel : ∃ (H₀ : Type u) (_ : NormedAddCommGroup H₀) (_ : InnerProductSpace ℝ H₀)
    (_ : CompleteSpace H₀) (Φ₀ : A → H₀), ∀ x y : A, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y
  memLp_one : MemLp kHat 1 sys.μDual
  memLp_top : MemLp kHat ⊤ sys.μDual
  ae_nonneg : 0 ≤ᵐ[sys.μDual] kHat
  integral_eq : ∀ x y : A,
    (k x y : ℂ) = ∫ ξ, (kHat ξ : ℂ) * (pair (x - y) ξ : ℂ) ∂sys.μDual

namespace IsStationaryKernel

variable {A : Type u} {Dual : Type v}
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [MeasurableSpace A] [BorelSpace A]
  [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
  [MeasurableSpace Dual] [BorelSpace Dual]
  {pair : A → Dual → Circle} {sys : FourierDualityPair A Dual pair}
  {k : A → A → ℝ} {kHat : Dual → ℝ}

theorem integrable_kHat (hk : IsStationaryKernel sys k kHat) : Integrable kHat sys.μDual :=
  memLp_one_iff_integrable.mp hk.memLp_one

theorem exists_ae_le (hk : IsStationaryKernel sys k kHat) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ξ ∂sys.μDual, kHat ξ ≤ C := by
  have hlt : eLpNormEssSup kHat sys.μDual < ⊤ := by
    rw [← eLpNorm_exponent_top hk.memLp_one.aestronglyMeasurable]
    exact hk.memLp_top.eLpNorm_lt_top
  refine ⟨(eLpNormEssSup kHat sys.μDual).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := kHat) (μ := sys.μDual)] with ξ hξ
  exact (le_abs_self (kHat ξ)).trans
    ((ENNReal.toReal_le_toReal (ne_of_lt (hξ.trans_lt hlt)) hlt.ne).mpr hξ)

theorem memLp_two_kHat (hk : IsStationaryKernel sys k kHat) : MemLp kHat 2 sys.μDual := by
  obtain ⟨C, hC0, hC⟩ := hk.exists_ae_le
  have hmeas := hk.memLp_one.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq (hf := hmeas)).mpr ?_
  refine (hk.integrable_kHat.const_mul C).mono' (hmeas.pow 2) ?_
  filter_upwards [hk.ae_nonneg, hC] with ξ h0 hle
  rw [Real.norm_eq_abs, abs_sq, sq]
  exact mul_le_mul hle le_rfl h0 hC0

theorem integral_kHat_nonneg (hk : IsStationaryKernel sys k kHat) : 0 ≤ ∫ ξ, kHat ξ ∂sys.μDual :=
  integral_nonneg_of_ae hk.ae_nonneg

/-- Since `k` is real-valued and `μDual` is inversion-invariant, `kHat(ξ⁻¹) = kHat(ξ)` almost
everywhere on `Dual`. -/
theorem ae_inv (hk : IsStationaryKernel sys k kHat) :
    (fun ξ ↦ kHat ξ⁻¹) =ᵐ[sys.μDual] kHat := by
  let _ := sys.instHaarDual
  let _ := sys.instSigmaFiniteDual
  let _ := sys.instInvInvariantDual
  let _ := sys.instHaarA
  let _ := sys.instSigmaFiniteA
  have hmp : MeasurePreserving Inv.inv sys.μDual sys.μDual :=
    Measure.measurePreserving_inv sys.μDual
  let φ₁ : Dual → ℂ := fun ξ ↦ (kHat ξ : ℂ)
  let φ₂ : Dual → ℂ := fun ξ ↦ (kHat ξ⁻¹ : ℂ)
  have hφ₁_1 : MemLp φ₁ 1 sys.μDual := Complex.ofRealCLM.comp_memLp' hk.memLp_one
  have hφ₁_2 : MemLp φ₁ 2 sys.μDual := Complex.ofRealCLM.comp_memLp' hk.memLp_two_kHat
  have hφ₂_1 : MemLp φ₂ 1 sys.μDual := hφ₁_1.comp_measurePreserving hmp
  have hφ₂_2 : MemLp φ₂ 2 sys.μDual := hφ₁_2.comp_measurePreserving hmp
  have h_inv_eq (x : A) :
      ∫ ξ, φ₂ ξ * (pair x ξ : ℂ) ∂sys.μDual = ∫ ξ, φ₁ ξ * (pair x ξ : ℂ) ∂sys.μDual := by
    have hcomp : ∫ ξ, φ₂ ξ * (pair x ξ : ℂ) ∂sys.μDual =
        ∫ ξ, (kHat ξ : ℂ) * (pair x ξ⁻¹ : ℂ) ∂sys.μDual := by
      have hi := integral_inv_eq_self (fun ξ ↦ (kHat ξ : ℂ) * (pair x ξ⁻¹ : ℂ)) sys.μDual
      simpa only [inv_inv] using hi
    rw [hcomp]
    have hconj : ∫ ξ, (kHat ξ : ℂ) * (pair x ξ⁻¹ : ℂ) ∂sys.μDual =
        star (∫ ξ, φ₁ ξ * (pair x ξ : ℂ) ∂sys.μDual) := by
      rw [RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [φ₁]
      rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, ← sys.pair_inv_right]
    have hreal : ∫ ξ, φ₁ ξ * (pair x ξ : ℂ) ∂sys.μDual = (k x 0 : ℂ) := by
      simpa only [sub_zero] using (hk.integral_eq x 0).symm
    rw [hconj, hreal, RCLike.star_def, Complex.conj_ofReal]
  have hLp_eq : sys.plancherel.symm (hφ₂_2.toLp φ₂) = sys.plancherel.symm (hφ₁_2.toLp φ₁) := by
    ext1
    filter_upwards [sys.plancherel_symm_ae_eq_inverseFourier hφ₂_1 hφ₂_2,
      sys.plancherel_symm_ae_eq_inverseFourier hφ₁_1 hφ₁_2] with x hx₂ hx₁
    rw [hx₂, hx₁, h_inv_eq x]
  have hLp_dual : hφ₂_2.toLp φ₂ = hφ₁_2.toLp φ₁ := sys.plancherel.symm.injective hLp_eq
  have haeC : φ₂ =ᵐ[sys.μDual] φ₁ := by
    filter_upwards [hφ₂_2.coeFn_toLp, hφ₁_2.coeFn_toLp] with ξ h2 h1
    rw [← h2, ← h1, hLp_dual]
  filter_upwards [haeC] with ξ hξ
  exact Complex.ofReal_injective hξ

open scoped ComplexOrder in
/-- Constructs `IsStationaryKernel` directly from a nonnegative spectral density `kHat ∈ L¹ ∩ L∞`
and Bochner's Fourier integral representation, realizing the kernel on `RKHS.OfKernel`. -/
theorem ofSpectralIntegral
    (hk1 : MemLp kHat 1 sys.μDual)
    (hktop : MemLp kHat ⊤ sys.μDual)
    (hknn : 0 ≤ᵐ[sys.μDual] kHat)
    (hkint : ∀ x y : A,
      (k x y : ℂ) = ∫ ξ, (kHat ξ : ℂ) * (pair (x - y) ξ : ℂ) ∂sys.μDual) :
    IsStationaryKernel sys k kHat := by
  let Φ₁ (x : A) (ξ : Dual) : ℂ := (Real.sqrt (kHat ξ) : ℂ) * (pair x ξ : ℂ)
  have hΦ_mem (x : A) : MemLp (Φ₁ x) 2 sys.μDual := by
    have hmeas : AEStronglyMeasurable (Φ₁ x) sys.μDual :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_sqrt.comp_aestronglyMeasurable hk1.aestronglyMeasurable)).mul
        (sys.continuous_pair_right x).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine (memLp_one_iff_integrable.mp hk1).congr ?_
    filter_upwards [hknn] with ξ hξ
    rw [Pi.zero_apply] at hξ
    simp [Φ₁, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hξ]
  let v (x : A) : Lp ℂ 2 sys.μDual := (hΦ_mem x).toLp (Φ₁ x)
  have hsymm (x y : A) : k y x = k x y := by
    have h1 : (k y x : ℂ) = star (k x y : ℂ) := by
      rw [hkint y x, hkint x y, RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, ← sys.pair_neg_left, neg_sub]
    have h2 := congrArg Complex.re h1
    simpa only [Complex.ofReal_re, RCLike.star_def, Complex.conj_re] using h2
  have hinner (x y : A) : ⟪v x, v y⟫_ℂ = (k x y : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun ξ ↦ ⟪(v x : Dual → ℂ) ξ, (v y : Dual → ℂ) ξ⟫_ℂ) =ᵐ[sys.μDual]
        fun ξ ↦ (kHat ξ : ℂ) * (pair (y - x) ξ : ℂ) := by
      filter_upwards [(hΦ_mem x).coeFn_toLp, (hΦ_mem y).coeFn_toLp, hknn] with ξ hx hy hnn
      rw [Pi.zero_apply] at hnn
      rw [hx, hy, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
      have hch : (starRingEnd ℂ) (pair x ξ : ℂ) * (pair y ξ : ℂ) = (pair (y - x) ξ : ℂ) := by
        rw [← Circle.coe_inv_eq_conj, ← sys.pair_neg_left, sub_eq_add_neg, add_comm,
          sys.pair_add_left, Circle.coe_mul]
      calc
        (Real.sqrt (kHat ξ) : ℂ) * (starRingEnd ℂ) (pair x ξ : ℂ) *
            ((Real.sqrt (kHat ξ) : ℂ) * (pair y ξ : ℂ))
            = ((Real.sqrt (kHat ξ) * Real.sqrt (kHat ξ) : ℝ) : ℂ) *
                ((starRingEnd ℂ) (pair x ξ : ℂ) * (pair y ξ : ℂ)) := by
              push_cast; ring
        _ = (kHat ξ : ℂ) * (pair (y - x) ξ : ℂ) := by rw [Real.mul_self_sqrt hnn, hch]
    rw [integral_congr_ae hae, ← hkint y x, hsymm x y]
  have hC : Matrix.PosSemidef (fun x y : A ↦ (k x y : ℂ)) :=
    TauCeti.posSemidef_of_inner_eq hinner
  have hpsd : Matrix.PosSemidef k := by
    refine ⟨?_, fun x ↦ ?_⟩
    · ext s t; exact hsymm s t
    · let xC : A →₀ ℂ := x.mapRange Complex.ofReal Complex.ofReal_zero
      have hnonneg := (Complex.nonneg_iff.mp (hC.2 xC)).1
      have hsupp : xC.support ⊆ x.support := Finsupp.support_mapRange
      have hsum : (x.sum fun i a ↦ x.sum fun j b ↦ star a * k i j * b) =
          Complex.re (xC.sum fun i a ↦ xC.sum fun j b ↦ star a * (k i j : ℂ) * b) := by
        simp only [Finsupp.sum]
        rw [Finset.sum_subset hsupp (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
        have hin : ∀ i ∈ x.support,
            (∑ j ∈ xC.support, star (xC i) * (k i j : ℂ) * xC j) =
              ∑ j ∈ x.support, ((star (x i) * k i j * x j : ℝ) : ℂ) := by
          intro i _
          rw [Finset.sum_subset hsupp (fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj])]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [xC, RCLike.star_def]
        rw [Finset.sum_congr rfl hin]
        simp_rw [← Complex.ofReal_sum, Complex.ofReal_re]
      rw [hsum]
      exact hnonneg
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hpsd⟩
  refine ⟨⟨RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator k), inferInstance,
    inferInstance, inferInstance,
    fun x ↦ RKHS.kerFun (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator k)) x 1,
    fun x y ↦ ?_⟩, hk1, hktop, hknn, hkint⟩
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
  simp [RCLike.inner_apply]

end IsStationaryKernel

section SpectralRKHSDef

variable {A Dual : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [MeasurableSpace A] [BorelSpace A]
  [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
  [MeasurableSpace Dual] [BorelSpace Dual]
  {pair : A → Dual → Circle} (sys : FourierDualityPair A Dual pair)

/-- Spectral reproducing kernel Hilbert space associated with a stationary kernel having
spectral density `kHat : Dual → ℝ`, realized as real-valued `L²(A)` functions whose Plancherel
Fourier transform vanishes almost everywhere on `{kHat = 0}` and is square-integrable against
`kHat⁻¹`. -/
structure SpectralRKHS (kHat : Dual → ℝ) where
  /-- Underlying real-valued `L²(μA)` representative. -/
  toLp : Lp ℝ 2 sys.μA
  vanish_ae : ∀ᵐ ξ ∂sys.μDual, kHat ξ = 0 → (sys.plancherelReal toLp : Dual → ℂ) ξ = 0
  integrable_div :
    Integrable (fun ξ ↦ ‖(sys.plancherelReal toLp : Dual → ℂ) ξ‖ ^ 2 / kHat ξ) sys.μDual

namespace SpectralRKHS

variable {sys} {kHat : Dual → ℝ}

@[ext]
theorem ext_toLp {f g : SpectralRKHS sys kHat} (h : f.toLp = g.toLp) : f = g := by
  cases f; cases g; cases h; rfl

/-- Complex Plancherel Fourier transform representative of `f : SpectralRKHS sys kHat`. -/
def fHat (f : SpectralRKHS sys kHat) : Dual → ℂ :=
  (sys.plancherelReal f.toLp : Dual → ℂ)

theorem fHat_def (f : SpectralRKHS sys kHat) :
    f.fHat = (sys.plancherelReal f.toLp : Dual → ℂ) := by
  rfl

/-- Weighted frequency-domain representative `fHat(ξ) / √(kHat(ξ))`. -/
def weightedFun (f : SpectralRKHS sys kHat) (ξ : Dual) : ℂ :=
  f.fHat ξ / (Real.sqrt (kHat ξ) : ℂ)

theorem weightedFun_def (f : SpectralRKHS sys kHat) (ξ : Dual) :
    weightedFun f ξ = f.fHat ξ / (Real.sqrt (kHat ξ) : ℂ) := by
  rfl

lemma memLp_weightedFun {k : A → A → ℝ} (hk : IsStationaryKernel sys k kHat)
    (f : SpectralRKHS sys kHat) : MemLp (weightedFun f) 2 sys.μDual := by
  have hsqrt : AEStronglyMeasurable (fun ξ ↦ (Real.sqrt (kHat ξ) : ℂ)) sys.μDual :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hk.memLp_one.aestronglyMeasurable)
  have hsqrtInv : AEStronglyMeasurable (fun ξ ↦ ((Real.sqrt (kHat ξ) : ℂ))⁻¹) sys.μDual :=
    ((measurable_id.inv : Measurable (Inv.inv : ℂ → ℂ)).comp_aemeasurable
      hsqrt.aemeasurable).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (weightedFun f) sys.μDual := by
    have hmul : AEStronglyMeasurable
        (fun ξ ↦ f.fHat ξ * ((Real.sqrt (kHat ξ) : ℂ))⁻¹) sys.μDual :=
      (Lp.aestronglyMeasurable _).mul hsqrtInv
    refine hmul.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp [weightedFun, div_eq_mul_inv]
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine f.integrable_div.congr ?_
  filter_upwards [hk.ae_nonneg] with ξ hξ
  change ‖f.fHat ξ‖ ^ 2 / kHat ξ = ‖weightedFun f ξ‖ ^ 2
  rw [Pi.zero_apply] at hξ
  simp [weightedFun, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hξ]

/-- Canonical `L²(μDual; ℂ)` representative `fHat / √kHat` of `f : SpectralRKHS sys kHat`. -/
def toWeightedLp {k : A → A → ℝ} (hk : IsStationaryKernel sys k kHat)
    (f : SpectralRKHS sys kHat) : Lp ℂ 2 sys.μDual :=
  (memLp_weightedFun hk f).toLp (weightedFun f)

theorem toWeightedLp_ae_eq {k : A → A → ℝ} (hk : IsStationaryKernel sys k kHat)
    (f : SpectralRKHS sys kHat) :
    (toWeightedLp hk f : Dual → ℂ) =ᵐ[sys.μDual] weightedFun f :=
  MemLp.coeFn_toLp _

instance instZero : Zero (SpectralRKHS sys kHat) where
  zero :=
    { toLp := 0
      vanish_ae := by
        filter_upwards [Lp.coeFn_zero ℂ 2 sys.μDual] with ξ hξ _
        rw [map_zero, hξ]; rfl
      integrable_div := by
        refine (integrable_zero Dual ℝ sys.μDual).congr ?_
        filter_upwards [Lp.coeFn_zero ℂ 2 sys.μDual] with ξ hξ
        rw [map_zero, hξ]
        simp }

@[simp]
theorem toLp_zero : ((0 : SpectralRKHS sys kHat).toLp) = 0 := by rfl

instance instAdd : Add (SpectralRKHS sys kHat) where
  add f g :=
    { toLp := f.toLp + g.toLp
      vanish_ae := by
        filter_upwards [Lp.coeFn_add (sys.plancherelReal f.toLp) (sys.plancherelReal g.toLp),
          f.vanish_ae, g.vanish_ae] with ξ hsum hf hg hk0
        rw [map_add, hsum, Pi.add_apply, hf hk0, hg hk0, add_zero]
      integrable_div := by
        let r : Dual → ℝ := fun ξ ↦
          ‖f.fHat ξ + g.fHat ξ‖ ^ 2 / (‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2)
        have hnum : AEStronglyMeasurable (fun ξ ↦ ‖f.fHat ξ + g.fHat ξ‖ ^ 2) sys.μDual :=
          ((Lp.aestronglyMeasurable _).add (Lp.aestronglyMeasurable _)).norm.pow 2
        have hdenm : AEStronglyMeasurable (fun ξ ↦ ‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2) sys.μDual :=
          ((Lp.aestronglyMeasurable _).norm.pow 2).add ((Lp.aestronglyMeasurable _).norm.pow 2)
        have hdiv : Measurable (fun p : ℝ × ℝ ↦ p.1 / p.2) := measurable_fst.div measurable_snd
        have hr_meas : AEStronglyMeasurable r sys.μDual :=
          (hdiv.comp_aemeasurable (hnum.prodMk hdenm).aemeasurable).aestronglyMeasurable
        have hr_bdd : ∀ᵐ ξ ∂sys.μDual, ‖r ξ‖ ≤ 2 := ae_of_all _ fun ξ ↦ by
          have hden : 0 ≤ ‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden)]
          by_cases h0 : ‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2 = 0
          · simp [h0]
          · have hpos : 0 < ‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2 := lt_of_le_of_ne hden (Ne.symm h0)
            rw [div_le_iff₀ hpos]
            have h1 : ‖f.fHat ξ + g.fHat ξ‖ ≤ ‖f.fHat ξ‖ + ‖g.fHat ξ‖ := norm_add_le _ _
            have h2 : (‖f.fHat ξ‖ + ‖g.fHat ξ‖) ^ 2 ≤ 2 * (‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2) := by
              nlinarith [sq_nonneg (‖f.fHat ξ‖ - ‖g.fHat ξ‖)]
            exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
        refine ((f.integrable_div.add g.integrable_div).bdd_mul hr_meas hr_bdd).congr ?_
        filter_upwards [Lp.coeFn_add (sys.plancherelReal f.toLp) (sys.plancherelReal g.toLp)]
          with ξ hsum
        have heq : (sys.plancherelReal (f.toLp + g.toLp) : Dual → ℂ) ξ = f.fHat ξ + g.fHat ξ := by
          rw [map_add, hsum, Pi.add_apply]; rfl
        rw [heq]
        by_cases h0 : ‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2 = 0
        · have hf0 : f.fHat ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
            (le_antisymm (by linarith [sq_nonneg ‖g.fHat ξ‖]) (sq_nonneg _)))
          have hg0 : g.fHat ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
            (le_antisymm (by linarith [sq_nonneg ‖f.fHat ξ‖]) (sq_nonneg _)))
          dsimp only [r, Pi.add_apply]; simp [hf0, hg0]
        · change ‖f.fHat ξ + g.fHat ξ‖ ^ 2 / (‖f.fHat ξ‖ ^ 2 + ‖g.fHat ξ‖ ^ 2) *
            (‖f.fHat ξ‖ ^ 2 / kHat ξ + ‖g.fHat ξ‖ ^ 2 / kHat ξ) =
            ‖f.fHat ξ + g.fHat ξ‖ ^ 2 / kHat ξ
          rw [← add_div, div_mul_div_cancel₀ h0] }

@[simp]
theorem toLp_add (f g : SpectralRKHS sys kHat) : (f + g).toLp = f.toLp + g.toLp := by rfl

instance instNeg : Neg (SpectralRKHS sys kHat) where
  neg f :=
    { toLp := -f.toLp
      vanish_ae := by
        filter_upwards [Lp.coeFn_neg (sys.plancherelReal f.toLp), f.vanish_ae] with ξ hneg hf hk0
        rw [map_neg, hneg, Pi.neg_apply, hf hk0, neg_zero]
      integrable_div := by
        refine f.integrable_div.congr ?_
        filter_upwards [Lp.coeFn_neg (sys.plancherelReal f.toLp)] with ξ hneg
        rw [map_neg, hneg, Pi.neg_apply, norm_neg] }

@[simp]
theorem toLp_neg (f : SpectralRKHS sys kHat) : (-f).toLp = -f.toLp := by rfl

instance instSub : Sub (SpectralRKHS sys kHat) where
  sub f g := f + -g

@[simp]
theorem toLp_sub (f g : SpectralRKHS sys kHat) : (f - g).toLp = f.toLp - g.toLp :=
  (sub_eq_add_neg f.toLp g.toLp).symm

instance instSMul : SMul ℝ (SpectralRKHS sys kHat) where
  smul c f :=
    { toLp := c • f.toLp
      vanish_ae := by
        filter_upwards [Lp.coeFn_smul c (sys.plancherelReal f.toLp), f.vanish_ae]
          with ξ hsmul hf hk0
        rw [map_smul, hsmul, Pi.smul_apply, hf hk0, smul_zero]
      integrable_div := by
        refine (f.integrable_div.const_mul (‖c‖ ^ 2)).congr ?_
        filter_upwards [Lp.coeFn_smul c (sys.plancherelReal f.toLp)] with ξ hsmul
        rw [map_smul, hsmul, Pi.smul_apply, norm_smul, mul_pow, mul_div_assoc] }

@[simp]
theorem toLp_smul (c : ℝ) (f : SpectralRKHS sys kHat) : (c • f).toLp = c • f.toLp := by rfl

instance instAddCommGroup : AddCommGroup (SpectralRKHS sys kHat) where
  add_assoc a b c := ext_toLp (add_assoc a.toLp b.toLp c.toLp)
  zero_add a := ext_toLp (zero_add a.toLp)
  add_zero a := ext_toLp (add_zero a.toLp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext_toLp (neg_add_cancel a.toLp)
  add_comm a b := ext_toLp (add_comm a.toLp b.toLp)
  sub_eq_add_neg _ _ := rfl

instance instModule : Module ℝ (SpectralRKHS sys kHat) where
  one_smul a := ext_toLp (one_smul ℝ a.toLp)
  mul_smul c d a := ext_toLp (mul_smul c d a.toLp)
  smul_zero c := ext_toLp (smul_zero c)
  smul_add c a b := ext_toLp (smul_add c a.toLp b.toLp)
  add_smul c d a := ext_toLp (add_smul c d a.toLp)
  zero_smul a := ext_toLp (zero_smul ℝ a.toLp)

lemma toWeightedLp_injective {k : A → A → ℝ} (hk : IsStationaryKernel sys k kHat) :
    Function.Injective (toWeightedLp hk) := by
  intro f g hfg
  have hae : weightedFun f =ᵐ[sys.μDual] weightedFun g := by
    filter_upwards [toWeightedLp_ae_eq hk f, toWeightedLp_ae_eq hk g] with ξ hf hg
    rw [← hf, ← hg, hfg]
  have hhat : sys.plancherelReal f.toLp = sys.plancherelReal g.toLp := by
    ext1
    filter_upwards [hae, hk.ae_nonneg, f.vanish_ae, g.vanish_ae]
      with ξ hξ hnn hvf hvg
    by_cases hk0 : kHat ξ = 0
    · exact (hvf hk0).trans (hvg hk0).symm
    · have hkpos : 0 < Real.sqrt (kHat ξ) := Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hk0))
      have hc : (Real.sqrt (kHat ξ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
      exact div_left_inj₀ hc |>.mp hξ
  exact ext_toLp (sys.plancherelReal.injective hhat)

/-- `ℝ`-linear map embedding `SpectralRKHS sys kHat` into `Lp ℂ 2 sys.μDual` via `fHat / √kHat`. -/
def toWeightedLpLinear {k : A → A → ℝ} (hk : IsStationaryKernel sys k kHat) :
    SpectralRKHS sys kHat →ₗ[ℝ] Lp ℂ 2 sys.μDual where
  toFun := toWeightedLp hk
  map_add' f g := by
    ext1
    filter_upwards [toWeightedLp_ae_eq hk (f + g),
      Lp.coeFn_add (toWeightedLp hk f) (toWeightedLp hk g),
      toWeightedLp_ae_eq hk f, toWeightedLp_ae_eq hk g,
      Lp.coeFn_add (sys.plancherelReal f.toLp) (sys.plancherelReal g.toLp)] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    simp only [weightedFun, fHat, toLp_add, map_add, h5, Pi.add_apply, add_div]
  map_smul' c f := by
    ext1
    filter_upwards [toWeightedLp_ae_eq hk (c • f),
      Lp.coeFn_smul c (toWeightedLp hk f),
      toWeightedLp_ae_eq hk f,
      Lp.coeFn_smul c (sys.plancherelReal f.toLp)] with ξ h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    simp only [weightedFun, fHat, toLp_smul, map_smul, h4, Pi.smul_apply,
      mul_div_assoc, Complex.real_smul]

@[simp]
theorem toWeightedLpLinear_apply {k : A → A → ℝ} (hk : IsStationaryKernel sys k kHat)
    (f : SpectralRKHS sys kHat) :
    toWeightedLpLinear hk f = toWeightedLp hk f := by
  rfl

end SpectralRKHS

end SpectralRKHSDef

end StationaryKernel

end Papers.arxiv_2608_04853
