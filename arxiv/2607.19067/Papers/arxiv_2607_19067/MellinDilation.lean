module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kejun Liu, "Metric completion of the
   Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates",
   arXiv:2607.19067 (v1), https://arxiv.org/abs/2607.19067. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.MellinTransform
public import Papers.arxiv_2607_19067.MetricCompletion

import TauCeti.Analysis.Fourier.LpSpace

/-!
# Dilation Core, Unitary Mellin Transform, and Canonical Commutator

This module develops the differential dilation operator `D = -i(2x ∂_x + 1)` and momentum
operator `p = -i ∂_x` on the smooth compactly supported core `𝓓₀ = C_c^∞(0, ∞) ⊂ L²(ℝ₊)`,
establishes their canonical commutation relation `[D, p] = 2 i p` and the formal symmetry of
`D` on `𝓓₀` and `Δ 𝓓₀`, and constructs the unitary Mellin equivalence
`𝓜 : L²(ℝ₊) ≃ₗᵢ[ℂ] L²(ℝ)` (`arXiv:2607.19067v1`).

## Main declarations

* `Papers.«arxiv-2607.19067».dilationDiffFun`, `Papers.«arxiv-2607.19067».momentumDiffFun`,
  `Papers.«arxiv-2607.19067».testDilation`, `Papers.«arxiv-2607.19067».testMomentum`,
  `Papers.«arxiv-2607.19067».commutator_testDilation_testMomentum`,
  `Papers.«arxiv-2607.19067».commutator_half_testDilation_testMomentum`: differential dilation,
  momentum, and scale--momentum commutation relation on `TestDomain`.
* `Papers.«arxiv-2607.19067».dilationCore`,
  `Papers.«arxiv-2607.19067».isFormalAdjoint_dilationCore`,
  `Papers.«arxiv-2607.19067».inner_shiftDiff_testDilation_eq`: core dilation operator and formal
  metric symmetry on `TestDomain`.
* `Papers.«arxiv-2607.19067».logCoordEquiv`, `Papers.«arxiv-2607.19067».freqScaleEquiv`,
  `Papers.«arxiv-2607.19067».mellinUnitary`, `Papers.«arxiv-2607.19067».twoTauMulOp`,
  `Papers.«arxiv-2607.19067».coeFn_mellinUnitary_of_integrable`,
  `Papers.«arxiv-2607.19067».coeFn_mellinUnitary_testDomain`: unitary Mellin transform and
  multiplication by `2τ` on `L²(ℝ)`.

## Source correspondence

* Dilation generator, metric symmetry, and commutator (`main.tex` L58, L88--90, eq. (144);
  `supp.tex` L70, L97--103): `dilationDiffFun`, `momentumDiffFun`, `testDilation`, `testMomentum`,
  `commutator_testDilation_testMomentum`, `commutator_half_testDilation_testMomentum`,
  `dilationCore`, `isFormalAdjoint_dilationCore`, `inner_shiftDiff_testDilation_eq`.
* Unitary Mellin transform (`main.tex` `eq:mellin`; `supp.tex` L282--285): `logCoordEquiv`,
  `freqScaleEquiv`, `mellinUnitary`, `twoTauMulOp`, `coeFn_mellinUnitary_of_integrable`,
  `coeFn_mellinUnitary_testDomain`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace Distributions ENNReal Topology FourierTransform ContDiff LinearPMap

/-! ### 1. Differential dilation `D = -i(2x ∂_x + 1)` and momentum `p = -i ∂_x` on `TestDomain` -/

/-- Pointwise differential dilation expression `(D ψ)(x) = -i (2 x ψ'(x) + ψ(x))` on `ℝ → ℂ`. -/
def dilationDiffFun (ψ : ℝ → ℂ) (x : ℝ) : ℂ := -Complex.I * (2 * (x : ℂ) * deriv ψ x + ψ x)

/-- Definitional expansion of `dilationDiffFun`. -/
theorem dilationDiffFun_def (ψ : ℝ → ℂ) :
    dilationDiffFun ψ = fun x : ℝ ↦ -Complex.I * (2 * (x : ℂ) * deriv ψ x + ψ x) := (rfl)

/-- Pointwise formula for `dilationDiffFun`. -/
@[simp] theorem dilationDiffFun_apply (ψ : ℝ → ℂ) (x : ℝ) :
    dilationDiffFun ψ x = -Complex.I * (2 * (x : ℂ) * deriv ψ x + ψ x) := (rfl)

/-- Pointwise differential momentum expression `(p ψ)(x) = -i ψ'(x)` on `ℝ → ℂ`. -/
def momentumDiffFun (ψ : ℝ → ℂ) (x : ℝ) : ℂ := -Complex.I * deriv ψ x

/-- Definitional expansion of `momentumDiffFun`. -/
theorem momentumDiffFun_def (ψ : ℝ → ℂ) :
    momentumDiffFun ψ = fun x : ℝ ↦ -Complex.I * deriv ψ x := (rfl)

/-- Pointwise formula for `momentumDiffFun`. -/
@[simp] theorem momentumDiffFun_apply (ψ : ℝ → ℂ) (x : ℝ) :
    momentumDiffFun ψ x = -Complex.I * deriv ψ x := (rfl)

private theorem contDiff_deriv_testDomain (ψ : TestDomain) : ContDiff ℝ ∞ (deriv (ψ : ℝ → ℂ)) :=
  (contDiff_infty_iff_deriv.mp ψ.contDiff).2

private theorem differentiable_testDomain (ψ : TestDomain) : Differentiable ℝ (ψ : ℝ → ℂ) :=
  (contDiff_infty_iff_deriv.mp ψ.contDiff).1

private theorem tsupport_deriv_subset_tsupport (f : ℝ → ℂ) : tsupport (deriv f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hnot
  exact hx ((notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq.trans (deriv_const x (0 : ℂ)))

private def mkTestDomainOfTsupportSubset (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) {ψ : TestDomain}
    (hsub : tsupport f ⊆ tsupport (ψ : ℝ → ℂ)) : TestDomain where
  toFun := f
  contDiff' := hf
  hasCompactSupport' :=
    IsCompact.of_isClosed_subset ψ.hasCompactSupport (isClosed_tsupport f) hsub
  tsupport_subset' := hsub.trans ψ.tsupport_subset

/-- Differential dilation operator `D = -i(2x ∂_x + 1)` acting on `C_c^∞(0, ∞)`. -/
def testDilation : TestDomain →ₗ[ℂ] TestDomain where
  toFun ψ := mkTestDomainOfTsupportSubset (dilationDiffFun ψ)
    (contDiff_const.mul
      (((contDiff_const.mul Complex.ofRealCLM.contDiff).mul (contDiff_deriv_testDomain ψ)).add
        ψ.contDiff))
    (closure_minimal (fun x hx ↦ by
      by_contra hnot
      have h0 : (ψ : ℝ → ℂ) x = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hd0 : deriv (ψ : ℝ → ℂ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hd ↦ hnot (tsupport_deriv_subset_tsupport ψ hd)
      exact hx (by simp [dilationDiffFun_apply, h0, hd0])) (isClosed_tsupport (ψ : ℝ → ℂ)))
  map_add' φ ψ := by
    ext x; change dilationDiffFun ((φ : ℝ → ℂ) + (ψ : ℝ → ℂ)) x =
      dilationDiffFun φ x + dilationDiffFun ψ x
    rw [dilationDiffFun_apply, deriv_add (differentiable_testDomain φ x)
      (differentiable_testDomain ψ x), Pi.add_apply, dilationDiffFun_apply, dilationDiffFun_apply]
    ring
  map_smul' c ψ := by
    ext x; change dilationDiffFun (c • (ψ : ℝ → ℂ)) x = c * dilationDiffFun ψ x
    rw [dilationDiffFun_apply, deriv_const_smul c (differentiable_testDomain ψ x),
      Pi.smul_apply, smul_eq_mul, dilationDiffFun_apply]; ring

/-- Pointwise evaluation of `testDilation`. -/
@[simp] theorem testDilation_apply (ψ : TestDomain) (x : ℝ) :
    testDilation ψ x = dilationDiffFun ψ x := (rfl)

/-- Function-coercion expansion of `testDilation`. -/
theorem coe_testDilation_def (ψ : TestDomain) :
    (testDilation ψ : ℝ → ℂ) = dilationDiffFun ψ := (rfl)

/-- Differential momentum operator `p = -i ∂_x` acting on `C_c^∞(0, ∞)`. -/
def testMomentum : TestDomain →ₗ[ℂ] TestDomain where
  toFun ψ := mkTestDomainOfTsupportSubset (momentumDiffFun ψ)
    (contDiff_const.mul (contDiff_deriv_testDomain ψ))
    (closure_minimal (fun x hx ↦ by
      by_contra hnot
      have hd0 : deriv (ψ : ℝ → ℂ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hd ↦ hnot (tsupport_deriv_subset_tsupport ψ hd)
      exact hx (by simp [momentumDiffFun_apply, hd0])) (isClosed_tsupport (ψ : ℝ → ℂ)))
  map_add' φ ψ := by
    ext x; change momentumDiffFun ((φ : ℝ → ℂ) + (ψ : ℝ → ℂ)) x =
      momentumDiffFun φ x + momentumDiffFun ψ x
    rw [momentumDiffFun_apply, deriv_add (differentiable_testDomain φ x)
      (differentiable_testDomain ψ x), momentumDiffFun_apply, momentumDiffFun_apply]; ring
  map_smul' c ψ := by
    ext x; change momentumDiffFun (c • (ψ : ℝ → ℂ)) x = c * momentumDiffFun ψ x
    rw [momentumDiffFun_apply, deriv_const_smul c (differentiable_testDomain ψ x),
      smul_eq_mul, momentumDiffFun_apply]; ring

/-- Pointwise evaluation of `testMomentum`. -/
@[simp] theorem testMomentum_apply (ψ : TestDomain) (x : ℝ) :
    testMomentum ψ x = momentumDiffFun ψ x := (rfl)

/-- Function-coercion expansion of `testMomentum`. -/
theorem coe_testMomentum_def (ψ : TestDomain) :
    (testMomentum ψ : ℝ → ℂ) = momentumDiffFun ψ := (rfl)

/-- Scale--momentum commutation relation `[D, p] = 2 i p` on `C_c^∞(0, ∞)`. -/
theorem commutator_testDilation_testMomentum (ψ : TestDomain) :
    testDilation (testMomentum ψ) - testMomentum (testDilation ψ) =
      (2 * Complex.I) • testMomentum ψ := by
  ext x
  have hdψ := (differentiable_testDomain ψ x).hasDerivAt
  have hdψ' := ((contDiff_infty_iff_deriv.mp (contDiff_deriv_testDomain ψ)).1 x).hasDerivAt
  have hdx : HasDerivAt (fun y : ℝ ↦ (2 : ℂ) * (y : ℂ)) (2 : ℂ) x := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul 2
  have hd_mom : deriv (testMomentum ψ : ℝ → ℂ) x = -Complex.I * deriv (deriv (ψ : ℝ → ℂ)) x := by
    rw [coe_testMomentum_def, momentumDiffFun_def]; exact (hdψ'.const_mul (-Complex.I)).deriv
  have hd_dil : deriv (testDilation ψ : ℝ → ℂ) x = -Complex.I *
      ((2 : ℂ) * deriv (ψ : ℝ → ℂ) x + (2 : ℂ) * (x : ℂ) * deriv (deriv (ψ : ℝ → ℂ)) x +
        deriv (ψ : ℝ → ℂ) x) := by
    rw [coe_testDilation_def, dilationDiffFun_def]
    exact (((hdx.mul hdψ').add hdψ).const_mul (-Complex.I)).deriv
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    testDilation_apply, testMomentum_apply, dilationDiffFun_apply, momentumDiffFun_apply, hd_mom,
    hd_dil]; ring

/-- Half-dilation commutation relation `[D / 2, p] = i p` on `C_c^∞(0, ∞)`. -/
theorem commutator_half_testDilation_testMomentum (ψ : TestDomain) :
    ((1 / 2 : ℂ) • testDilation) (testMomentum ψ) -
      testMomentum (((1 / 2 : ℂ) • testDilation) ψ) = Complex.I • testMomentum ψ := by
  have hc : (1 / 2 : ℂ) * (2 * Complex.I) = Complex.I := by ring
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub,
    commutator_testDilation_testMomentum, smul_smul, hc]

/-- Linear equivalence identifying `C_c^∞(0, ∞)` with its image `testDomainSubmodule ⊆ L²(ℝ₊)`. -/
def testDomainSubmoduleEquiv : TestDomain ≃ₗ[ℂ] testDomainSubmodule :=
  (LinearEquiv.ofInjective testDomainToL2 testDomainToL2_injective).trans
    (LinearEquiv.ofEq _ _ testDomainSubmodule_def.symm)

/-- Definitional expansion of `testDomainSubmoduleEquiv`. -/
theorem testDomainSubmoduleEquiv_def :
    testDomainSubmoduleEquiv =
      (LinearEquiv.ofInjective testDomainToL2 testDomainToL2_injective).trans
        (LinearEquiv.ofEq _ _ testDomainSubmodule_def.symm) := (rfl)

/-- Coercion of `testDomainSubmoduleEquiv ψ` to `L²(ℝ₊)` equals `testDomainToL2 ψ`. -/
@[simp] theorem coe_testDomainSubmoduleEquiv_apply (ψ : TestDomain) :
    (testDomainSubmoduleEquiv ψ : HalfLineL2) = testDomainToL2 ψ := (rfl)

private theorem testDomainSubmoduleEquiv_symm_testDomainToL2 (ψ : TestDomain)
    (hu : testDomainToL2 ψ ∈ testDomainSubmodule) :
    testDomainSubmoduleEquiv.symm ⟨testDomainToL2 ψ, hu⟩ = ψ :=
  testDomainSubmoduleEquiv.injective ((LinearEquiv.apply_symm_apply _ _).trans (Subtype.ext rfl))

/-- Core unbounded dilation operator `D` on `L²(ℝ₊)` with domain `𝓓₀ = C_c^∞(0, ∞)`. -/
def dilationCore : HalfLineL2 →ₗ.[ℂ] HalfLineL2 where
  domain := testDomainSubmodule
  toFun := (testDomainToL2.comp testDilation).comp testDomainSubmoduleEquiv.symm.toLinearMap

/-- Definitional expansion of `dilationCore`. -/
theorem dilationCore_def : dilationCore =
    { domain := testDomainSubmodule
      toFun := (testDomainToL2.comp testDilation).comp
        testDomainSubmoduleEquiv.symm.toLinearMap } := (rfl)

/-- The domain of `dilationCore` is `testDomainSubmodule`. -/
@[simp] theorem dilationCore_domain : dilationCore.domain = testDomainSubmodule := (rfl)

/-- Membership of `testDomainToL2 ψ` in `dilationCore.domain`. -/
theorem testDomainToL2_mem_dilationCore_domain (ψ : TestDomain) :
    testDomainToL2 ψ ∈ dilationCore.domain :=
  dilationCore_domain.symm ▸ mem_testDomainSubmodule_iff.2 ⟨ψ, rfl⟩

/-- Evaluation of `dilationCore` on any embedded test function `testDomainToL2 ψ`. -/
@[simp] theorem dilationCore_apply_testDomainToL2 (ψ : TestDomain)
    (hu : testDomainToL2 ψ ∈ dilationCore.domain) :
    dilationCore ⟨testDomainToL2 ψ, hu⟩ = testDomainToL2 (testDilation ψ) :=
  congrArg (fun φ ↦ testDomainToL2 (testDilation φ))
    (testDomainSubmoduleEquiv_symm_testDomainToL2 ψ hu)

/-- Evaluation of `dilationCore` on `testDomainToL2 ψ` with canonical domain proof. -/
theorem dilationCore_testDomainToL2 (ψ : TestDomain) :
    dilationCore ⟨testDomainToL2 ψ, testDomainToL2_mem_dilationCore_domain ψ⟩ =
      testDomainToL2 (testDilation ψ) :=
  dilationCore_apply_testDomainToL2 ψ _

/-- The core dilation operator `D` on `C_c^∞(0, ∞)` is densely defined in `L²(ℝ₊)`. -/
theorem dense_dilationCore_domain : Dense (dilationCore.domain : Set HalfLineL2) :=
  dilationCore_domain.symm ▸ dense_testDomainSubmodule

private theorem integral_Ioi_eq_zero_of_hasDerivAt_testDomain (φ ψ : TestDomain) :
    ∫ x in Set.Ioi (0 : ℝ),
        (star (dilationDiffFun φ x) * ψ x - star (φ x) * dilationDiffFun ψ x) = 0 := by
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.bddAbove
  set R : ℝ := max M 1 + 1
  have hMR : M < R := lt_of_le_of_lt (le_max_left M 1) (lt_add_one _)
  have hφ_out : ∀ x : ℝ, R ≤ x → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by linarith [hM hmem]
  have hφ_nonpos : ∀ x : ℝ, x ≤ 0 → φ x = 0 := fun x hx ↦ φ.zero_on_compl (by simp [hx])
  have hR_pos : 0 < R := by positivity
  let G : ℝ → ℂ := fun x ↦ ((2 * Complex.I) * (x : ℂ) * star (φ x)) * ψ x
  let g : ℝ → ℂ := fun x ↦ star (dilationDiffFun φ x) * ψ x - star (φ x) * dilationDiffFun ψ x
  have hderiv : ∀ x : ℝ, HasDerivAt G (g x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (2 * Complex.I) * (y : ℂ)) (2 * Complex.I) x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul
        (2 * Complex.I)
    have h2 : HasDerivAt (fun y : ℝ ↦ star (φ y)) (star (deriv (φ : ℝ → ℂ) x)) x :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (differentiable_testDomain φ x).hasDerivAt
    have h3 := (differentiable_testDomain ψ x).hasDerivAt
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    simp only [g, Pi.mul_apply, dilationDiffFun_apply, RCLike.star_def, map_mul, map_add, map_neg,
      Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
  have hg_cont : Continuous g :=
    ((continuous_star.comp (testDilation φ).continuous).mul ψ.continuous).sub
      ((continuous_star.comp φ.continuous).mul (testDilation ψ).continuous)
  have hg_zero_Ioi_R : ∀ x ∈ Set.Ioi R, g x = 0 := fun x hx ↦ by
    have hφx : φ x = 0 := hφ_out x (le_of_lt hx)
    have hdφx : deriv (φ : ℝ → ℂ) x = 0 := image_eq_zero_of_notMem_tsupport fun hd ↦ by
      linarith [hM (tsupport_deriv_subset_tsupport φ hd), Set.mem_Ioi.mp hx]
    simp [g, dilationDiffFun_apply, hφx, hdφx]
  have hint_Ioi_R : IntegrableOn g (Set.Ioi R) volume :=
    integrableOn_zero.congr_fun (fun x hx ↦ (hg_zero_Ioi_R x hx).symm) measurableSet_Ioi
  rw [(Set.Ioc_union_Ioi_eq_Ioi hR_pos.le).symm,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg_cont.integrableOn_Ioc hint_Ioi_R,
    setIntegral_eq_zero_of_forall_eq_zero hg_zero_Ioi_R, add_zero,
    ← intervalIntegral.integral_of_le hR_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hg_cont.intervalIntegrable 0 R)]
  simp [G, hφ_out R le_rfl, hφ_nonpos 0 le_rfl]

/-- The dilation generator `D = -i(2x ∂_x + 1)` is formally symmetric on `C_c^∞(0, ∞)`. -/
theorem isFormalAdjoint_dilationCore : dilationCore.IsFormalAdjoint dilationCore := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨φ, rfl⟩ := mem_testDomainSubmodule_iff.mp (dilationCore_domain ▸ hu)
  obtain ⟨ψ, rfl⟩ := mem_testDomainSubmodule_iff.mp (dilationCore_domain ▸ hv)
  rw [dilationCore_apply_testDomainToL2, dilationCore_apply_testDomainToL2,
    inner_testDomainToL2, inner_testDomainToL2]
  have hint1 : IntegrableOn (fun x ↦ star (testDilation φ x) * ψ x) (Set.Ioi 0) volume :=
    (((continuous_star.comp (testDilation φ).continuous).mul
      ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left).integrableOn
  have hint2 : IntegrableOn (fun x ↦ star (φ x) * testDilation ψ x) (Set.Ioi 0) volume :=
    (((continuous_star.comp φ.continuous).mul
      (testDilation ψ).continuous).integrable_of_hasCompactSupport
      (testDilation ψ).hasCompactSupport.mul_left).integrableOn
  exact sub_eq_zero.mp
    ((integral_sub hint1 hint2).symm.trans (integral_Ioi_eq_zero_of_hasDerivAt_testDomain φ ψ))

/-- Formal metric symmetry of `D` on `Δ 𝓓₀`: for all `φ, ψ ∈ C_c^∞(0, ∞)`,
`⟪Δ φ, D (Δ ψ)⟫ = ⟪D (Δ φ), Δ ψ⟫` in `L²(ℝ₊)`. -/
theorem inner_shiftDiff_testDilation_eq (φ ψ : TestDomain) :
    ⟪shiftDiff (testDomainToL2 φ), testDomainToL2 (testDilation (testShiftDiff ψ))⟫_ℂ =
      ⟪testDomainToL2 (testDilation (testShiftDiff φ)), shiftDiff (testDomainToL2 ψ)⟫_ℂ := by
  rw [← testDomainToL2_testShiftDiff φ, ← testDomainToL2_testShiftDiff ψ]
  simpa only [dilationCore_apply_testDomainToL2] using (isFormalAdjoint_dilationCore
    ⟨testDomainToL2 (testShiftDiff φ), testDomainToL2_mem_dilationCore_domain (testShiftDiff φ)⟩
    ⟨testDomainToL2 (testShiftDiff ψ),
      testDomainToL2_mem_dilationCore_domain (testShiftDiff ψ)⟩).symm

/-! ### 2. Unitary Mellin transform & `2τ` multiplication model -/

private theorem lp_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖(u : X → ℂ) x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective; rw [← integral_complex_ofReal]
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp
    _ = ∫ x, ⟪(u : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ := L2.inner_def u u
    _ = ∫ x, ((‖(u : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by congr 1; ext x; simp

private theorem quasiMeasurePreserving_exp_halfLine :
    QuasiMeasurePreserving Real.exp (volume : Measure ℝ) halfLineMeasure := by
  refine ⟨Real.measurable_exp.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [halfLineMeasure_def, Measure.restrict_apply hs] at hs0
  have hpre : Real.exp ⁻¹' s = Real.log '' (s ∩ Set.Ioi 0) := by
    ext t; simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_Ioi]
    exact ⟨fun ht ↦ ⟨Real.exp t, ⟨ht, Real.exp_pos t⟩, Real.log_exp t⟩,
      fun ⟨x, ⟨hxs, hx0⟩, hlog⟩ ↦ hlog ▸ (Real.exp_log hx0).symm ▸ hxs⟩
  rw [Measure.map_apply Real.measurable_exp hs, hpre]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (Real.differentiableOn_log.mono fun x hx ↦ ne_of_gt hx.2) hs0

private theorem quasiMeasurePreserving_log_halfLine :
    QuasiMeasurePreserving Real.log halfLineMeasure (volume : Measure ℝ) := by
  refine ⟨Real.measurable_log.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  have hpre : Real.log ⁻¹' s ∩ Set.Ioi 0 = Real.exp '' s := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_image]
    exact ⟨fun ⟨hxs, hx0⟩ ↦ ⟨Real.log x, hxs, Real.exp_log hx0⟩,
      fun ⟨t, hts, hexp⟩ ↦ hexp ▸ ⟨(Real.log_exp t).symm ▸ hts, Real.exp_pos t⟩⟩
  rw [Measure.map_apply Real.measurable_log hs, halfLineMeasure_def,
    Measure.restrict_apply (Real.measurable_log hs), hpre]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    Real.differentiable_exp.differentiableOn hs0

private theorem quasiMeasurePreserving_mul_const {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ ↦ c * x) (volume : Measure ℝ) (volume : Measure ℝ) := by
  refine ⟨(measurable_const_mul c).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  have hpre : (fun x : ℝ ↦ c * x) ⁻¹' s = (fun y : ℝ ↦ c⁻¹ * y) '' s := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨c * x, hx, inv_mul_cancel_left₀ hc x⟩,
      fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (mul_inv_cancel_left₀ hc y).symm ▸ hy⟩
  rw [Measure.map_apply (measurable_const_mul c) hs, hpre]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((differentiable_id.const_mul c⁻¹).differentiableOn) hs0

private def logCoordFun (f : ℝ → ℂ) (t : ℝ) : ℂ := Real.exp (t / 2) • f (Real.exp t)

private def expCoordFun (g : ℝ → ℂ) (x : ℝ) : ℂ := (x ^ (-(1 / 2 : ℝ))) • g (Real.log x)

private theorem norm_sq_logCoordFun (f : ℝ → ℂ) (t : ℝ) :
    ‖logCoordFun f t‖ ^ 2 = Real.exp t • ‖f (Real.exp t)‖ ^ 2 := by
  simp only [logCoordFun, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    ← Real.exp_nat_mul, smul_eq_mul]; congr 2; ring

private theorem norm_sq_expCoordFun_of_pos (g : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    ‖expCoordFun g x‖ ^ 2 = x⁻¹ • ‖g (Real.log x)‖ ^ 2 := by
  simp only [expCoordFun, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _),
    mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, smul_eq_mul]
  congr 1; norm_num; exact Real.rpow_neg_one x

private theorem memLp_logCoordFun (u : HalfLineL2) :
    MemLp (logCoordFun (u : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · exact (Real.continuous_exp.comp (continuous_id.div_const 2)).aestronglyMeasurable.smul
      ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
        quasiMeasurePreserving_exp_halfLine)
  · simp_rw [norm_sq_logCoordFun]
    rw [integrable_comp_exp (g := fun y : ℝ ↦ ‖(u : ℝ → ℂ) y‖ ^ 2), IntegrableOn,
      ← halfLineMeasure_def]
    exact (Lp.memLp u).norm.integrable_sq

private theorem memLp_expCoordFun (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (expCoordFun (g : ℝ → ℂ)) 2 halfLineMeasure := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · exact (measurable_id.pow_const (-(1 / 2 : ℝ))).aestronglyMeasurable.smul
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
        quasiMeasurePreserving_log_halfLine)
  · rw [halfLineMeasure_def, ← IntegrableOn]
    have hcongr : EqOn (fun x ↦ ‖expCoordFun (g : ℝ → ℂ) x‖ ^ 2)
        (fun x ↦ x⁻¹ • ‖(g : ℝ → ℂ) (Real.log x)‖ ^ 2) (Set.Ioi 0) :=
      fun x hx ↦ norm_sq_expCoordFun_of_pos _ hx
    rw [integrableOn_congr_fun hcongr measurableSet_Ioi,
      integrableOn_comp_log_Ioi_zero (g := fun y : ℝ ↦ ‖(g : ℝ → ℂ) y‖ ^ 2)]
    exact (Lp.memLp g).norm.integrable_sq

private def logCoordLinearEquiv : HalfLineL2 ≃ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun u := (memLp_logCoordFun u).toLp (logCoordFun (u : ℝ → ℂ))
  invFun g := (memLp_expCoordFun g).toLp (expCoordFun (g : ℝ → ℂ))
  map_add' u v := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [quasiMeasurePreserving_exp_halfLine.ae_eq_comp (Lp.coeFn_add u v)] with t ht
    have ht' : ((u + v : HalfLineL2) : ℝ → ℂ) (Real.exp t) =
        (u : ℝ → ℂ) (Real.exp t) + (v : ℝ → ℂ) (Real.exp t) := ht
    simp only [logCoordFun, Pi.add_apply, ht', smul_add]
  map_smul' c u := by
    simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [quasiMeasurePreserving_exp_halfLine.ae_eq_comp (Lp.coeFn_smul c u)] with t ht
    have ht' : ((c • u : HalfLineL2) : ℝ → ℂ) (Real.exp t) = c • (u : ℝ → ℂ) (Real.exp t) := ht
    simp only [Pi.smul_apply, logCoordFun]; rw [ht', smul_comm]
  left_inv u := by
    rw [Lp.ext_iff]; refine (MemLp.coeFn_toLp _).trans ?_
    filter_upwards [quasiMeasurePreserving_log_halfLine.ae_eq_comp
      (MemLp.coeFn_toLp (memLp_logCoordFun u)),
      ae_halfLineMeasure_iff.2 (Eventually.of_forall fun _ hx ↦ hx)] with x hx hxpos
    have hx' : (((memLp_logCoordFun u).toLp (logCoordFun (u : ℝ → ℂ))) : ℝ → ℂ) (Real.log x) =
        logCoordFun (u : ℝ → ℂ) (Real.log x) := hx
    have hmul : x ^ (-(1 / 2 : ℝ)) * Real.exp (Real.log x / 2) = 1 := by
      rw [Real.rpow_def_of_pos hxpos, ← Real.exp_add,
        show Real.log x * -(1 / 2) + Real.log x / 2 = 0 by ring, Real.exp_zero]
    simp only [expCoordFun, hx', logCoordFun, Real.exp_log hxpos, smul_smul, hmul, one_smul]
  right_inv g := by
    rw [Lp.ext_iff]; refine (MemLp.coeFn_toLp _).trans ?_
    filter_upwards [quasiMeasurePreserving_exp_halfLine.ae_eq_comp
      (MemLp.coeFn_toLp (memLp_expCoordFun g))] with t ht
    have ht' : (((memLp_expCoordFun g).toLp (expCoordFun (g : ℝ → ℂ))) : ℝ → ℂ) (Real.exp t) =
        expCoordFun (g : ℝ → ℂ) (Real.exp t) := ht
    have hmul : Real.exp (t / 2) * (Real.exp t) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← Real.exp_add,
        show t / 2 + t * -(1 / 2) = 0 by ring, Real.exp_zero]
    simp only [logCoordFun, ht', expCoordFun, Real.log_exp, smul_smul, hmul, one_smul]

private theorem norm_logCoordLinearEquiv (u : HalfLineL2) : ‖logCoordLinearEquiv u‖ = ‖u‖ := by
  have hdef : logCoordLinearEquiv u = (memLp_logCoordFun u).toLp (logCoordFun (u : ℝ → ℂ)) := rfl
  rw [hdef]; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
  have hcongr : (fun t ↦ ‖(((memLp_logCoordFun u).toLp _) : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t ↦ Real.exp t • ‖(u : ℝ → ℂ) (Real.exp t)‖ ^ 2 := by
    filter_upwards [MemLp.coeFn_toLp (memLp_logCoordFun u)] with t ht
    rw [ht, norm_sq_logCoordFun]
  rw [integral_congr_ae hcongr, integral_comp_exp (g := fun y : ℝ ↦ ‖(u : ℝ → ℂ) y‖ ^ 2),
    ← halfLineMeasure_def]

/-- Unitary logarithmic change-of-variables equivalence `L²(ℝ₊) ≃ₗᵢ[ℂ] L²(ℝ)` sending `ψ(x)` to
`t ↦ e^{t / 2} ψ(e^t)` with inverse `g(t) ↦ x^{-1 / 2} g(\log x)`. -/
def logCoordEquiv : HalfLineL2 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  { logCoordLinearEquiv with norm_map' := norm_logCoordLinearEquiv }

/-- Almost-everywhere evaluation of `logCoordEquiv` on `L²(ℝ₊)`. -/
theorem coeFn_logCoordEquiv (u : HalfLineL2) :
    (logCoordEquiv u : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ Real.exp (t / 2) • (u : ℝ → ℂ) (Real.exp t) :=
  MemLp.coeFn_toLp (memLp_logCoordFun u)

/-- Almost-everywhere evaluation of `logCoordEquiv.symm` on `L²(ℝ)`. -/
theorem coeFn_logCoordEquiv_symm (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (logCoordEquiv.symm g : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x : ℝ ↦ (x ^ (-(1 / 2 : ℝ))) • (g : ℝ → ℂ) (Real.log x) :=
  MemLp.coeFn_toLp (memLp_expCoordFun g)

/-- On `TestDomain`, `logCoordEquiv` acts almost everywhere by `t ↦ e^{t / 2} ψ(e^t)`. -/
theorem coeFn_logCoordEquiv_testDomain (ψ : TestDomain) :
    (logCoordEquiv (testDomainToL2 ψ) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ Real.exp (t / 2) • ψ (Real.exp t) := by
  filter_upwards [coeFn_logCoordEquiv (testDomainToL2 ψ),
    quasiMeasurePreserving_exp_halfLine.ae_eq_comp (coeFn_testDomainToL2 ψ)] with t h1 h2
  have h2' : (testDomainToL2 ψ : ℝ → ℂ) (Real.exp t) = ψ (Real.exp t) := h2
  rw [h1, h2']

private def freqScaleFun (h : ℝ → ℂ) (τ : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi))⁻¹ • h (τ / (2 * Real.pi))

private def freqUnscaleFun (k : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  Real.sqrt (2 * Real.pi) • k (2 * Real.pi * ξ)

private theorem quasiMeasurePreserving_div_two_pi :
    QuasiMeasurePreserving (fun τ : ℝ ↦ τ / (2 * Real.pi)) volume volume := by
  have h : (fun τ : ℝ ↦ τ / (2 * Real.pi)) = fun τ : ℝ ↦ (2 * Real.pi)⁻¹ * τ := by ext τ; ring
  rw [h]; exact quasiMeasurePreserving_mul_const (inv_ne_zero Real.two_pi_pos.ne')

private theorem quasiMeasurePreserving_mul_two_pi :
    QuasiMeasurePreserving (fun ξ : ℝ ↦ 2 * Real.pi * ξ) volume volume :=
  quasiMeasurePreserving_mul_const Real.two_pi_pos.ne'

private theorem memLp_freqScaleFun (h : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (freqScaleFun (h : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · exact ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving
      quasiMeasurePreserving_div_two_pi).const_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ)
  · have hfun : (fun τ : ℝ ↦ ‖freqScaleFun (h : ℝ → ℂ) τ‖ ^ 2) =
        fun τ : ℝ ↦ (2 * Real.pi)⁻¹ * ‖(h : ℝ → ℂ) ((2 * Real.pi)⁻¹ * τ)‖ ^ 2 := by
      ext τ; simp only [freqScaleFun, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.2 Real.two_pi_pos), mul_pow, inv_pow,
        Real.sq_sqrt Real.two_pi_pos.le, div_eq_inv_mul]
    rw [hfun]
    exact (((Lp.memLp h).norm.integrable_sq).comp_mul_left'
      (inv_ne_zero Real.two_pi_pos.ne')).const_mul _

private theorem memLp_freqUnscaleFun (k : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (freqUnscaleFun (k : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · exact ((Lp.aestronglyMeasurable k).comp_quasiMeasurePreserving
      quasiMeasurePreserving_mul_two_pi).const_smul (Real.sqrt (2 * Real.pi))
  · have hfun : (fun ξ : ℝ ↦ ‖freqUnscaleFun (k : ℝ → ℂ) ξ‖ ^ 2) =
        fun ξ : ℝ ↦ (2 * Real.pi) * ‖(k : ℝ → ℂ) (2 * Real.pi * ξ)‖ ^ 2 := by
      ext ξ; simp only [freqUnscaleFun, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.2 Real.two_pi_pos), mul_pow, Real.sq_sqrt Real.two_pi_pos.le]
    rw [hfun]
    exact (((Lp.memLp k).norm.integrable_sq).comp_mul_left' Real.two_pi_pos.ne').const_mul _

private def freqScaleLinearEquiv :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun h := (memLp_freqScaleFun h).toLp (freqScaleFun (h : ℝ → ℂ))
  invFun k := (memLp_freqUnscaleFun k).toLp (freqUnscaleFun (k : ℝ → ℂ))
  map_add' h₁ h₂ := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [quasiMeasurePreserving_div_two_pi.ae_eq_comp (Lp.coeFn_add h₁ h₂)] with τ hτ
    have hτ' : ((h₁ + h₂ : Lp ℂ 2 volume) : ℝ → ℂ) (τ / (2 * Real.pi)) =
        (h₁ : ℝ → ℂ) (τ / (2 * Real.pi)) + (h₂ : ℝ → ℂ) (τ / (2 * Real.pi)) := hτ
    simp only [freqScaleFun, hτ', Pi.add_apply, smul_add]
  map_smul' c h := by
    simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [quasiMeasurePreserving_div_two_pi.ae_eq_comp (Lp.coeFn_smul c h)] with τ hτ
    have hτ' : ((c • h : Lp ℂ 2 volume) : ℝ → ℂ) (τ / (2 * Real.pi)) =
        c • (h : ℝ → ℂ) (τ / (2 * Real.pi)) := hτ
    simp only [Pi.smul_apply, freqScaleFun]; rw [hτ', smul_comm]
  left_inv h := by
    rw [Lp.ext_iff]; refine (MemLp.coeFn_toLp _).trans ?_
    filter_upwards [quasiMeasurePreserving_mul_two_pi.ae_eq_comp
      (MemLp.coeFn_toLp (memLp_freqScaleFun h))] with ξ hξ
    have hξ' : (((memLp_freqScaleFun h).toLp (freqScaleFun (h : ℝ → ℂ))) : ℝ → ℂ)
        (2 * Real.pi * ξ) = freqScaleFun (h : ℝ → ℂ) (2 * Real.pi * ξ) := hξ
    simp only [freqUnscaleFun, hξ', freqScaleFun, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 Real.two_pi_pos).ne', one_smul,
      mul_div_cancel_left₀ ξ Real.two_pi_pos.ne']
  right_inv k := by
    rw [Lp.ext_iff]; refine (MemLp.coeFn_toLp _).trans ?_
    filter_upwards [quasiMeasurePreserving_div_two_pi.ae_eq_comp
      (MemLp.coeFn_toLp (memLp_freqUnscaleFun k))] with τ hτ
    have hτ' : (((memLp_freqUnscaleFun k).toLp (freqUnscaleFun (k : ℝ → ℂ))) : ℝ → ℂ)
        (τ / (2 * Real.pi)) = freqUnscaleFun (k : ℝ → ℂ) (τ / (2 * Real.pi)) := hτ
    simp only [freqScaleFun, hτ', freqUnscaleFun, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.2 Real.two_pi_pos).ne', one_smul,
      mul_div_cancel₀ τ Real.two_pi_pos.ne']

private theorem norm_freqScaleLinearEquiv (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖freqScaleLinearEquiv h‖ = ‖h‖ := by
  have hdef : freqScaleLinearEquiv h =
      (memLp_freqScaleFun h).toLp (freqScaleFun (h : ℝ → ℂ)) := rfl
  rw [hdef]; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
  have hcongr : (fun τ ↦ ‖(((memLp_freqScaleFun h).toLp _) : ℝ → ℂ) τ‖ ^ 2) =ᵐ[volume]
      fun τ ↦ (2 * Real.pi)⁻¹ * ‖(h : ℝ → ℂ) ((2 * Real.pi)⁻¹ * τ)‖ ^ 2 := by
    filter_upwards [MemLp.coeFn_toLp (memLp_freqScaleFun h)] with τ hτ
    rw [hτ]; simp only [freqScaleFun, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 Real.two_pi_pos), mul_pow, inv_pow,
      Real.sq_sqrt Real.two_pi_pos.le, div_eq_inv_mul]
  rw [integral_congr_ae hcongr, MeasureTheory.integral_const_mul,
    Measure.integral_comp_mul_left (fun ξ ↦ ‖(h : ℝ → ℂ) ξ‖ ^ 2) (2 * Real.pi)⁻¹,
    inv_inv, abs_of_pos Real.two_pi_pos, smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- Unitary frequency rescaling `h ↦ (2π)^{-1/2} h(· / (2π))` on `L²(ℝ)`. -/
def freqScaleEquiv : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  { freqScaleLinearEquiv with norm_map' := norm_freqScaleLinearEquiv }

/-- Almost-everywhere evaluation of `freqScaleEquiv` on `L²(ℝ)`. -/
theorem coeFn_freqScaleEquiv (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (freqScaleEquiv h : ℝ → ℂ) =ᵐ[volume]
      fun τ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ • (h : ℝ → ℂ) (τ / (2 * Real.pi)) :=
  MemLp.coeFn_toLp (memLp_freqScaleFun h)

/-- Unitary Mellin transform `𝓜 : L²(ℝ₊) ≃ₗᵢ[ℂ] L²(ℝ)` normalizing
`(𝓜 ψ)(τ) = (2π)^{-1/2} ∫_0^∞ x^{-1/2 - i τ} ψ(x) dx`. -/
def mellinUnitary : HalfLineL2 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (logCoordEquiv.trans (Lp.fourierTransformₗᵢ ℝ ℂ)).trans freqScaleEquiv

/-- Definitional factorization of `mellinUnitary` into logarithmic change of variables, Plancherel
Fourier transform, and `(2π)`-frequency rescaling. -/
theorem mellinUnitary_def : mellinUnitary =
    (logCoordEquiv.trans (Lp.fourierTransformₗᵢ ℝ ℂ)).trans freqScaleEquiv := (rfl)

private theorem hasCompactSupport_logCoordFun_testDomain (ψ : TestDomain) :
    HasCompactSupport (logCoordFun (ψ : ℝ → ℂ)) := by
  obtain ⟨a, b, hab, ha0⟩ : ∃ a b : ℝ, tsupport (ψ : ℝ → ℂ) ⊆ Set.Icc a b ∧ 0 < a := by
    rcases Set.eq_empty_or_nonempty (tsupport (ψ : ℝ → ℂ)) with hemp | hne
    · exact ⟨1, 2, by simp [hemp], zero_lt_one⟩
    · obtain ⟨a, ha_mem, ha_min⟩ :=
        ψ.hasCompactSupport.isCompact.exists_isMinOn hne continuous_id.continuousOn
      obtain ⟨b, _, hb_max⟩ :=
        ψ.hasCompactSupport.isCompact.exists_isMaxOn hne continuous_id.continuousOn
      exact ⟨a, b, fun x hx ↦ ⟨ha_min hx, hb_max hx⟩,
        mem_posHalfLineOpens_iff.mp (ψ.tsupport_subset ha_mem)⟩
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := Real.log a) (b := Real.log b))
    (isClosed_tsupport _) (closure_minimal (fun t ht ↦ ?_) isClosed_Icc)
  have hmem : Real.exp t ∈ Set.Icc a b :=
    hab (subset_tsupport _ fun h0 ↦ ht (by simp [logCoordFun, h0]))
  exact ⟨by simpa [Real.log_exp] using Real.log_le_log ha0 hmem.1,
    by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos t) hmem.2⟩

private theorem integrable_logCoordFun_testDomain (ψ : TestDomain) :
    Integrable (logCoordFun (ψ : ℝ → ℂ)) (volume : Measure ℝ) :=
  ((Real.continuous_exp.comp (continuous_id.div_const 2)).smul
    (ψ.continuous.comp Real.continuous_exp)).integrable_of_hasCompactSupport
    (hasCompactSupport_logCoordFun_testDomain ψ)

private theorem memLp_logCoordFun_testDomain (ψ : TestDomain) :
    MemLp (logCoordFun (ψ : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
  refine (memLp_logCoordFun (testDomainToL2 ψ)).ae_eq ?_
  filter_upwards [quasiMeasurePreserving_exp_halfLine.ae_eq_comp
    (coeFn_testDomainToL2 ψ)] with t ht
  have ht' : (testDomainToL2 ψ : ℝ → ℂ) (Real.exp t) = ψ (Real.exp t) := ht
  simp [logCoordFun, ht']

private theorem fourier_logCoordFun_eq_mellin (f : ℝ → ℂ) (τ : ℝ) :
    𝓕 (logCoordFun f) (τ / (2 * Real.pi)) = mellin f ((1 / 2 : ℂ) - Complex.I * (τ : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, mellin, ← integral_comp_exp]
  congr 1; ext t; simp only [logCoordFun, smul_eq_mul, Complex.real_smul]
  have hcpow : ((Real.exp t : ℝ) : ℂ) ^ (((1 / 2 : ℂ) - Complex.I * (τ : ℂ)) - 1) =
      Complex.exp ((t : ℂ) * (((1 / 2 : ℂ) - Complex.I * (τ : ℂ)) - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  rw [hcpow, Complex.ofReal_exp, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, ← mul_assoc]
  congr 1; rw [← Complex.exp_add]; congr 1; push_cast; field_simp [Real.pi_ne_zero]; ring

/-- For `u ∈ L²(ℝ₊)` with `x^{-1/2} u(x)` integrable on `(0, ∞)`, `mellinUnitary u` agrees almost
everywhere with the classical normalized Mellin integral along `1 / 2 - i τ`. -/
theorem coeFn_mellinUnitary_of_integrable (u : HalfLineL2)
    (hint : IntegrableOn (fun x : ℝ ↦ (x ^ (-(1 / 2 : ℝ))) • (u : ℝ → ℂ) x) (Set.Ioi 0) volume) :
    (mellinUnitary u : ℝ → ℂ) =ᵐ[volume]
      fun τ : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        mellin (u : ℝ → ℂ) ((1 / 2 : ℂ) - Complex.I * (τ : ℂ)) := by
  have hint_log : Integrable (logCoordFun (u : ℝ → ℂ)) volume := by
    rw [← integrable_comp_exp] at hint; refine hint.congr (Eventually.of_forall fun t ↦ ?_)
    simp only [logCoordFun, smul_smul, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp,
      ← Real.exp_add]; congr 2; ring
  have hmem := memLp_logCoordFun u
  have hl2 : logCoordEquiv u = hmem.toLp (logCoordFun (u : ℝ → ℂ)) := rfl
  have hf_ae : (Lp.fourierTransformₗᵢ ℝ ℂ (logCoordEquiv u) : ℝ → ℂ) =ᵐ[volume]
      𝓕 (logCoordFun (u : ℝ → ℂ)) := hl2 ▸ hint_log.coeFn_fourier_toLp hmem
  filter_upwards [coeFn_freqScaleEquiv (Lp.fourierTransformₗᵢ ℝ ℂ (logCoordEquiv u)),
    quasiMeasurePreserving_div_two_pi.ae_eq_comp hf_ae] with τ h1 h2
  have h2' : (Lp.fourierTransformₗᵢ ℝ ℂ (logCoordEquiv u) : ℝ → ℂ) (τ / (2 * Real.pi)) =
      𝓕 (logCoordFun (u : ℝ → ℂ)) (τ / (2 * Real.pi)) := h2
  change (freqScaleEquiv (Lp.fourierTransformₗᵢ ℝ ℂ (logCoordEquiv u)) : ℝ → ℂ) τ = _
  rw [h1, h2', fourier_logCoordFun_eq_mellin, Complex.real_smul, Complex.ofReal_inv]

/-- Compatibility of `mellinUnitary` with `Mathlib.Analysis.MellinTransform.mellin` on
`C_c^∞(0, ∞)`. -/
theorem coeFn_mellinUnitary_testDomain (ψ : TestDomain) :
    (mellinUnitary (testDomainToL2 ψ) : ℝ → ℂ) =ᵐ[volume]
      fun τ : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        mellin (ψ : ℝ → ℂ) ((1 / 2 : ℂ) - Complex.I * (τ : ℂ)) := by
  have hl2 : logCoordEquiv (testDomainToL2 ψ) =
      (memLp_logCoordFun_testDomain ψ).toLp (logCoordFun (ψ : ℝ → ℂ)) :=
    Lp.ext_iff.mpr ((coeFn_logCoordEquiv_testDomain ψ).trans
      (MemLp.coeFn_toLp (memLp_logCoordFun_testDomain ψ)).symm)
  have hf_ae : (Lp.fourierTransformₗᵢ ℝ ℂ (logCoordEquiv (testDomainToL2 ψ)) : ℝ → ℂ) =ᵐ[volume]
      𝓕 (logCoordFun (ψ : ℝ → ℂ)) :=
    hl2 ▸ (integrable_logCoordFun_testDomain ψ).coeFn_fourier_toLp
      (memLp_logCoordFun_testDomain ψ)
  filter_upwards [coeFn_freqScaleEquiv
    (Lp.fourierTransformₗᵢ ℝ ℂ (logCoordEquiv (testDomainToL2 ψ))),
    quasiMeasurePreserving_div_two_pi.ae_eq_comp hf_ae] with τ h1 h2
  have h2' : (Lp.fourierTransformₗᵢ ℝ ℂ (logCoordEquiv (testDomainToL2 ψ)) : ℝ → ℂ)
      (τ / (2 * Real.pi)) = 𝓕 (logCoordFun (ψ : ℝ → ℂ)) (τ / (2 * Real.pi)) := h2
  change (freqScaleEquiv (Lp.fourierTransformₗᵢ ℝ ℂ
    (logCoordEquiv (testDomainToL2 ψ))) : ℝ → ℂ) τ = _
  rw [h1, h2', fourier_logCoordFun_eq_mellin, Complex.real_smul, Complex.ofReal_inv]

/-- Maximal real multiplication operator `(f(τ) ↦ 2 τ f(τ))` on `L²(ℝ)`. -/
def twoTauMulOp : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.mulRealLp (volume : Measure ℝ) (fun τ : ℝ ↦ 2 * τ)

/-- Definitional expansion of `twoTauMulOp`. -/
theorem twoTauMulOp_def :
    twoTauMulOp = MeasureTheory.mulRealLp (volume : Measure ℝ) (fun τ : ℝ ↦ 2 * τ) := (rfl)

/-- Domain membership criterion for `twoTauMulOp`. -/
@[simp] theorem mem_twoTauMulOp_domain_iff {g : Lp ℂ 2 (volume : Measure ℝ)} :
    g ∈ twoTauMulOp.domain ↔
      MemLp (fun τ : ℝ ↦ ((2 * τ : ℝ) : ℂ) * g τ) 2 (volume : Measure ℝ) := by
  rw [twoTauMulOp_def, MeasureTheory.mem_mulRealLp_domain_iff]

/-- Pointwise almost-everywhere action of `twoTauMulOp`. -/
theorem coeFn_twoTauMulOp_apply (w : twoTauMulOp.domain) :
    (twoTauMulOp w : ℝ → ℂ) =ᵐ[volume]
      fun τ : ℝ ↦ ((2 * τ : ℝ) : ℂ) * (w : ℝ → ℂ) τ := by
  let w' : (MeasureTheory.mulRealLp (volume : Measure ℝ) (fun τ : ℝ ↦ 2 * τ)).domain :=
    ⟨w.1, twoTauMulOp_def ▸ w.2⟩
  have heq : twoTauMulOp w =
      MeasureTheory.mulRealLp (volume : Measure ℝ) (fun τ : ℝ ↦ 2 * τ) w' := rfl
  exact heq ▸ MeasureTheory.coeFn_mulRealLp_apply volume (fun τ : ℝ ↦ 2 * τ) w'

/-- Absence of eigenvalues of `twoTauMulOp` when level sets of `τ ↦ 2τ` are Lebesgue-null. -/
theorem no_eigenvalue_twoTauMulOp_of_preimage_null {r : ℝ}
    (hnull : (volume : Measure ℝ) ((fun τ : ℝ ↦ 2 * τ) ⁻¹' {r}) = 0)
    (g : twoTauMulOp.domain) (heig : twoTauMulOp g = (r : ℂ) • (g : Lp ℂ 2 (volume : Measure ℝ))) :
    (g : Lp ℂ 2 (volume : Measure ℝ)) = 0 := by
  let g' : (MeasureTheory.mulRealLp (volume : Measure ℝ) (fun τ : ℝ ↦ 2 * τ)).domain :=
    ⟨g.1, twoTauMulOp_def ▸ g.2⟩
  have heig' : MeasureTheory.mulRealLp (volume : Measure ℝ) (fun τ : ℝ ↦ 2 * τ) g' =
      (r : ℂ) • (g' : Lp ℂ 2 (volume : Measure ℝ)) := heig
  exact MeasureTheory.no_eigenvalue_of_measure_preimage_eq_zero volume (fun τ : ℝ ↦ 2 * τ) hnull
    g' heig'

end Papers.arxiv_2607_19067
