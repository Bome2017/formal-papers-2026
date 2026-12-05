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

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import Mathlib.Analysis.Distribution.Distribution
public import Papers.arxiv_2607_19067.Dilation
public import TauCeti.Analysis.Distribution.ComplexPairing

import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# Distributional Deficiency Criterion for the Transported BBM Operator

This module characterizes the distributional annihilator of `Δ 𝓓₀` on `(0, ∞)` as period-one
distributions, constructs the weak distributional dilation pairing `(D - μ) g` for `g ∈ L²(ℝ₊)`,
establishes its agreement with the classical `(D - μ) G` expression on `C¹(0, ∞) ∩ L²(ℝ₊)`, and
proves the distributional deficiency criterion
`g ∈ ker(T† - μ) ↔ IsPeriodOneDistribution (weakDilationSub μ g)` together with unitary
transport onto `formalBbmCoreOp` (`arXiv:2607.19067v1`).

## Main declarations

* `Papers.«arxiv-2607.19067».shiftLeftDistribution`,
  `Papers.«arxiv-2607.19067».IsPeriodOneDistribution`,
  `Papers.«arxiv-2607.19067».forall_complexPairing_testShiftDiff_eq_zero_iff`,
  `Papers.«arxiv-2607.19067».isPeriodOneDistribution_ofFun_iff`: period-one distributions and
  annihilation of `Δ 𝓓₀`.
* `Papers.«arxiv-2607.19067».weakDilationPairing`, `Papers.«arxiv-2607.19067».weakDilationSub`,
  `Papers.«arxiv-2607.19067».weakDilationSub_toLp_of_contDiffOn`,
  `Papers.«arxiv-2607.19067».mem_deficiencySubspace_transportedMinimalOp_iff`,
  `Papers.«arxiv-2607.19067».mem_deficiencySubspace_of_contDiffOn_period_one`,
  `Papers.«arxiv-2607.19067».formalBbmCoreOpDeficiencyEquiv`: distributional deficiency criterion
  and transport to `H̃_{η₀}`.

## Source correspondence

* Weak pairing (`supp.tex` `eq:S-weak-pairing`, L299--308): `weakDilationPairing`,
  `weakDilationSub`, `weakDilationPairing_eq_conj_complexPairing`,
  `weakDilationSub_toLp_of_contDiffOn`.
* Lemma S9 (`supp.tex` `lem:S-annihilator`): `shiftLeftDistribution`, `IsPeriodOneDistribution`,
  `forall_apply_testShiftDiffRealCLM_eq_zero_iff`,
  `forall_complexPairing_testShiftDiff_eq_zero_iff`, `isPeriodOneDistribution_ofFun_iff`.
* Lemma S10 (`supp.tex` `lem:S-defcriterion`): `mem_deficiencySubspace_transportedMinimalOp_iff`,
  `mem_deficiencySubspace_of_contDiffOn_period_one`.
-/

public section
noncomputable section
namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace Distributions ENNReal Topology ContDiff LinearPMap

/-! ### 1. Unit-translated distributions and annihilator of `Δ 𝓓₀` -/

/-- Continuous `ℝ`-linear right shift `(Ŝ φ)(x) = φ(x - 1)` on `𝓓((0, ∞), ℝ)`. -/
def testRightShiftRealCLM : 𝓓(posHalfLineOpens, ℝ) →L[ℝ] 𝓓(posHalfLineOpens, ℝ) :=
  (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM).comp
    (testRightShiftCLM.comp (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM))
/-- Explicit formula for `testRightShiftRealCLM`. -/
theorem testRightShiftRealCLM_def :
    testRightShiftRealCLM = (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM).comp
      (testRightShiftCLM.comp (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)) := (rfl)
/-- Pointwise evaluation of `testRightShiftRealCLM`. -/
@[simp] theorem testRightShiftRealCLM_apply (φ : 𝓓(posHalfLineOpens, ℝ)) (x : ℝ) :
    testRightShiftRealCLM φ x = φ (x - 1) := by
  simp only [testRightShiftRealCLM_def, ContinuousLinearMap.comp_apply,
    TestFunction.postcompCLM_apply, Function.comp_apply, testRightShiftCLM_apply,
    testRightShift_eq_sub, Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re]

/-- Continuous `ℝ`-linear shift-difference map `Δ = I - Ŝ` on `𝓓((0, ∞), ℝ)`. -/
def testShiftDiffRealCLM : 𝓓(posHalfLineOpens, ℝ) →L[ℝ] 𝓓(posHalfLineOpens, ℝ) :=
  ContinuousLinearMap.id ℝ 𝓓(posHalfLineOpens, ℝ) - testRightShiftRealCLM
/-- Explicit formula for `testShiftDiffRealCLM`. -/
theorem testShiftDiffRealCLM_def : testShiftDiffRealCLM =
    ContinuousLinearMap.id ℝ 𝓓(posHalfLineOpens, ℝ) - testRightShiftRealCLM := (rfl)
/-- Pointwise evaluation of `testShiftDiffRealCLM`. -/
@[simp] theorem testShiftDiffRealCLM_apply (φ : 𝓓(posHalfLineOpens, ℝ)) (x : ℝ) :
    testShiftDiffRealCLM φ x = φ x - φ (x - 1) := by
  change φ x - testRightShiftRealCLM φ x = φ x - φ (x - 1); rw [testRightShiftRealCLM_apply]

/-- Distributional unit left translation `R ↦ R(· + 1)` on `𝓓'((0, ∞), ℂ)`. -/
def shiftLeftDistribution : 𝓓'(posHalfLineOpens, ℂ) →L[ℝ] 𝓓'(posHalfLineOpens, ℂ) :=
  testRightShiftRealCLM.precompCompactConvergenceCLM ℂ
/-- Explicit formula for `shiftLeftDistribution`. -/
theorem shiftLeftDistribution_def :
    shiftLeftDistribution = testRightShiftRealCLM.precompCompactConvergenceCLM ℂ := (rfl)
/-- Evaluation of `shiftLeftDistribution` on a real test function. -/
@[simp] theorem shiftLeftDistribution_apply (R : 𝓓'(posHalfLineOpens, ℂ))
    (φ : 𝓓(posHalfLineOpens, ℝ)) :
    shiftLeftDistribution R φ = R (testRightShiftRealCLM φ) := (rfl)

private theorem testRightShiftRealCLM_postcomp (L : ℂ →L[ℝ] ℝ) (ψ : TestDomain) :
    testRightShiftRealCLM (TestFunction.postcompCLM (𝕜 := ℝ) L ψ) =
      TestFunction.postcompCLM (𝕜 := ℝ) L (testRightShift ψ) := by
  ext x; simp only [testRightShiftRealCLM_apply, TestFunction.postcompCLM_apply,
    Function.comp_apply, testRightShift_eq_sub]
private theorem testShiftDiff_postcomp_ofRealCLM (φ : 𝓓(posHalfLineOpens, ℝ)) :
    testShiftDiff (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) =
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (testShiftDiffRealCLM φ) := by
  ext x; simp only [testShiftDiff_def, LinearMap.sub_apply, LinearMap.id_apply, FunLike.coe_sub,
    Pi.sub_apply, TestFunction.postcompCLM_apply, Function.comp_apply, testRightShift_eq_sub,
    testShiftDiffRealCLM_apply, map_sub]

/-- Complex pairing of `shiftLeftDistribution R` equals pairing of `R` with `testRightShift`. -/
@[simp] theorem complexPairing_shiftLeftDistribution (R : 𝓓'(posHalfLineOpens, ℂ))
    (ψ : TestDomain) :
    (shiftLeftDistribution R).complexPairing ψ = R.complexPairing (testRightShift ψ) := by
  simp only [Distribution.complexPairing_apply, shiftLeftDistribution_apply,
    testRightShiftRealCLM_postcomp]

/-- Predicate asserting that `R ∈ 𝓓'((0, ∞), ℂ)` satisfies `R(· + 1) = R`. -/
def IsPeriodOneDistribution (R : 𝓓'(posHalfLineOpens, ℂ)) : Prop := shiftLeftDistribution R = R
/-- Unfolding characterization of `IsPeriodOneDistribution`. -/
theorem isPeriodOneDistribution_def (R : 𝓓'(posHalfLineOpens, ℂ)) :
    IsPeriodOneDistribution R ↔ shiftLeftDistribution R = R := Iff.rfl
/-- Simp characterization of `IsPeriodOneDistribution`. -/
@[simp] theorem isPeriodOneDistribution_iff {R : 𝓓'(posHalfLineOpens, ℂ)} :
    IsPeriodOneDistribution R ↔ shiftLeftDistribution R = R := Iff.rfl

/-- `R ∈ 𝓓'((0, ∞), ℂ)` annihilates all real shift differences `Δ φ` iff `R` is period-one. -/
theorem forall_apply_testShiftDiffRealCLM_eq_zero_iff (R : 𝓓'(posHalfLineOpens, ℂ)) :
    (∀ φ : 𝓓(posHalfLineOpens, ℝ), R (testShiftDiffRealCLM φ) = 0) ↔
      IsPeriodOneDistribution R := by
  rw [isPeriodOneDistribution_iff]; refine ⟨fun h ↦ ?_, fun h φ ↦ ?_⟩
  · ext φ; symm; rw [← sub_eq_zero]
    simpa only [testShiftDiffRealCLM_def, sub_apply, ContinuousLinearMap.id_apply, map_sub,
      shiftLeftDistribution_apply] using h φ
  · rw [testShiftDiffRealCLM_def, sub_apply, ContinuousLinearMap.id_apply, map_sub,
      ← shiftLeftDistribution_apply, h, sub_self]

/-- `R ∈ 𝓓'((0, ∞), ℂ)` annihilates `Δ 𝓓₀` under `complexPairing` iff `R` is period-one. -/
theorem forall_complexPairing_testShiftDiff_eq_zero_iff (R : 𝓓'(posHalfLineOpens, ℂ)) :
    (∀ ψ : TestDomain, R.complexPairing (testShiftDiff ψ) = 0) ↔ IsPeriodOneDistribution R := by
  rw [← forall_apply_testShiftDiffRealCLM_eq_zero_iff]; refine ⟨fun h φ ↦ ?_, fun h ψ ↦ ?_⟩
  · have hφ := h (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)
    rwa [testShiftDiff_postcomp_ofRealCLM,
      Distribution.complexPairing_postcompCLM_ofRealCLM] at hφ
  · rw [forall_apply_testShiftDiffRealCLM_eq_zero_iff, isPeriodOneDistribution_iff] at h
    rw [testShiftDiff_def, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      ← complexPairing_shiftLeftDistribution, h, sub_self]

private theorem locallyIntegrableOn_shift_add_one {r : ℝ → ℂ}
    (hr : LocallyIntegrableOn r (Set.Ioi (0 : ℝ)) volume) :
    LocallyIntegrableOn (fun x : ℝ ↦ r (x + 1)) (Set.Ioi (0 : ℝ)) volume := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed] at hr ⊢; intro K hKsub hK
  have hK1 : (fun x : ℝ ↦ x + 1) '' K ⊆ Set.Ioi (0 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩; exact Set.mem_Ioi.2 (by linarith [Set.mem_Ioi.1 (hKsub hx)])
  rw [← Set.preimage_image_eq K (add_left_injective (1 : ℝ))]
  exact ((measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
    (Homeomorph.addRight (1 : ℝ)).measurableEmbedding).2
    (hr _ hK1 (hK.image (continuous_id.add continuous_const)))

/-- Pullback of a regular distribution `Distribution.ofFun` on `(0, ∞)` under unit shift. -/
theorem shiftLeftDistribution_ofFun {r : ℝ → ℂ}
    (hr : LocallyIntegrableOn r (Set.Ioi (0 : ℝ)) volume) :
    shiftLeftDistribution (Distribution.ofFun posHalfLineOpens r volume ⊤) =
      Distribution.ofFun posHalfLineOpens (fun x : ℝ ↦ r (x + 1)) volume ⊤ := by
  have hr0 : LocallyIntegrableOn r posHalfLineOpens volume := coe_posHalfLineOpens.symm ▸ hr
  have hr1 : LocallyIntegrableOn (fun x : ℝ ↦ r (x + 1)) posHalfLineOpens volume :=
    coe_posHalfLineOpens.symm ▸ locallyIntegrableOn_shift_add_one hr
  ext φ
  rw [shiftLeftDistribution_apply, Distribution.ofFun_apply hr0, Distribution.ofFun_apply hr1]
  simpa only [testRightShiftRealCLM_apply, add_sub_cancel_right] using
    (integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ ↦ φ (y - 1) • r y) (1 : ℝ)).symm

/-- A locally integrable function `r` on `(0, ∞)` defines a period-one distribution iff
`r(x + 1) = r(x)` almost everywhere on `(0, ∞)`. -/
theorem isPeriodOneDistribution_ofFun_iff {r : ℝ → ℂ}
    (hr : LocallyIntegrableOn r (Set.Ioi (0 : ℝ)) volume) :
    IsPeriodOneDistribution (Distribution.ofFun posHalfLineOpens r volume ⊤) ↔
      (∀ᵐ x ∂halfLineMeasure, r (x + 1) = r x) := by
  have hr0 : LocallyIntegrableOn r posHalfLineOpens volume := coe_posHalfLineOpens.symm ▸ hr
  have hr1 : LocallyIntegrableOn (fun x : ℝ ↦ r (x + 1)) posHalfLineOpens volume :=
    coe_posHalfLineOpens.symm ▸ locallyIntegrableOn_shift_add_one hr
  rw [isPeriodOneDistribution_iff, shiftLeftDistribution_ofFun hr]
  refine ⟨fun heq ↦ ?_, fun hae ↦ Distribution.ofFun_congr_ae ?_⟩
  · have hae := Distribution.ofFun_injective hr1 hr0 heq
    rwa [coe_posHalfLineOpens, ← halfLineMeasure_def] at hae
  · rwa [coe_posHalfLineOpens, ← halfLineMeasure_def]

/-! ### 2. Weak distributional dilation `[D - μ] g` and deficiency criterion -/

/-- Sesquilinear weak pairing `⟨[D - μ] g, f⟩_w := ⟪g, (D - conj μ) f⟫_{L²(ℝ₊)}`. -/
def weakDilationPairing (μ : ℂ) (g : HalfLineL2) (f : TestDomain) : ℂ :=
  ⟪g, testDomainToL2 (testDilation f - starRingEnd ℂ μ • f)⟫_ℂ
/-- Explicit formula for `weakDilationPairing`. -/
theorem weakDilationPairing_def (μ : ℂ) (g : HalfLineL2) (f : TestDomain) :
    weakDilationPairing μ g f =
      ⟪g, testDomainToL2 (testDilation f - starRingEnd ℂ μ • f)⟫_ℂ := (rfl)
/-- Simp evaluation of `weakDilationPairing`. -/
@[simp] theorem weakDilationPairing_apply (μ : ℂ) (g : HalfLineL2) (f : TestDomain) :
    weakDilationPairing μ g f =
      ⟪g, testDomainToL2 (testDilation f - starRingEnd ℂ μ • f)⟫_ℂ := (rfl)

/-- Pointwise complex conjugation `f ↦ conj ∘ f` on `C_c^∞(0, ∞)`. -/
def conjTestDomain : TestDomain ≃ₗ⋆[ℂ] TestDomain where
  toFun f := TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap f
  invFun f := TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
/-- Explicit formula for `conjTestDomain`. -/
theorem conjTestDomain_def (f : TestDomain) : conjTestDomain f =
    TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap f := (rfl)
/-- Pointwise evaluation of `conjTestDomain`. -/
@[simp] theorem conjTestDomain_apply (f : TestDomain) (x : ℝ) :
    conjTestDomain f x = starRingEnd ℂ (f x) := (rfl)
/-- `conjTestDomain` is an involution. -/
@[simp] theorem conjTestDomain_conjTestDomain (f : TestDomain) :
    conjTestDomain (conjTestDomain f) = f := conjTestDomain.apply_symm_apply f
/-- `conjTestDomain` commutes with `testShiftDiff`. -/
@[simp] theorem conjTestDomain_testShiftDiff (f : TestDomain) :
    conjTestDomain (testShiftDiff f) = testShiftDiff (conjTestDomain f) := by
  ext x; simp only [conjTestDomain_apply, testShiftDiff_apply, shiftDiffFun_apply, map_sub,
    rightShiftFun_def]; split_ifs <;> simp

/-- Continuous `ℝ`-linear differential map `φ ↦ 2 x φ' + φ` on `𝓓((0, ∞), ℝ)`. -/
def formalDilationAdjRealCLM : 𝓓(posHalfLineOpens, ℝ) →L[ℝ] 𝓓(posHalfLineOpens, ℝ) :=
  (2 : ℝ) • (TestFunction.smulLeftCLM (n := (⊤ : ℕ∞)) contDiff_id).comp
    (TestFunction.lineDerivCLM ℝ (1 : ℝ)) + ContinuousLinearMap.id ℝ 𝓓(posHalfLineOpens, ℝ)
/-- Pointwise evaluation of `formalDilationAdjRealCLM`. -/
@[simp] theorem formalDilationAdjRealCLM_apply (φ : 𝓓(posHalfLineOpens, ℝ)) (x : ℝ) :
    formalDilationAdjRealCLM φ x = 2 * x * deriv (φ : ℝ → ℝ) x + φ x := by
  change ((2 : ℝ) • (TestFunction.smulLeftCLM (n := (⊤ : ℕ∞)) contDiff_id)
    (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) + φ) x = _
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    TestFunction.smulLeftCLM_apply, id_eq, smul_eq_mul]
  rw [← TestFunction.lineDerivOp_eq_lineDerivCLM, TestFunction.lineDerivOp_one_apply_eq_deriv]
  ring

private theorem locallyIntegrableOn_halfLineL2 (g : HalfLineL2) :
    LocallyIntegrableOn (g : ℝ → ℂ) (Set.Ioi (0 : ℝ)) volume := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]; intro K hKsub hK
  have hres : (volume : Measure ℝ).restrict K = halfLineMeasure.restrict K := by
    rw [halfLineMeasure_def, Measure.restrict_restrict hK.measurableSet,
      Set.inter_eq_self_of_subset_left hKsub]
  rw [IntegrableOn, hres]; have : Fact (halfLineMeasure K < ⊤) := ⟨hK.measure_lt_top⟩
  exact ((Lp.memLp g).restrict K).integrable one_le_two

/-- Schwartz distribution `(D - μ) g ∈ 𝓓'((0, ∞), ℂ)` associated to `g ∈ L²(ℝ₊)` and `μ ∈ ℂ`. -/
def weakDilationSub (μ : ℂ) (g : HalfLineL2) : 𝓓'(posHalfLineOpens, ℂ) :=
  let Rg : 𝓓'(posHalfLineOpens, ℂ) := Distribution.ofFun posHalfLineOpens (g : ℝ → ℂ) volume ⊤
  Complex.I • (formalDilationAdjRealCLM.precompCompactConvergenceCLM ℂ Rg) - μ • Rg
/-- Explicit formula for `weakDilationSub`. -/
theorem weakDilationSub_def (μ : ℂ) (g : HalfLineL2) : weakDilationSub μ g =
    Complex.I • (formalDilationAdjRealCLM.precompCompactConvergenceCLM ℂ
      (Distribution.ofFun posHalfLineOpens (g : ℝ → ℂ) volume ⊤)) -
      μ • Distribution.ofFun posHalfLineOpens (g : ℝ → ℂ) volume ⊤ := (rfl)

private theorem integrable_testDomain_mul_loc {r : ℝ → ℂ}
    (hr : LocallyIntegrableOn r posHalfLineOpens volume) (ψ : TestDomain) :
    Integrable (fun x : ℝ ↦ ψ x * r x) volume := by
  have h1 := TestFunction.integrable_smul (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ) hr
  have h2 := (TestFunction.integrable_smul
    (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ) hr).const_mul Complex.I
  refine (h1.add h2).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im (ψ x)]
  ring

/-- Integral formula for the complex pairing of `weakDilationSub μ g` with `φ ∈ C_c^∞(0, ∞)`. -/
theorem complexPairing_weakDilationSub (μ : ℂ) (g : HalfLineL2) (φ : TestDomain) :
    (weakDilationSub μ g).complexPairing φ = ∫ x in Set.Ioi (0 : ℝ),
      (g : ℝ → ℂ) x * (Complex.I * (2 * (x : ℂ) * deriv (φ : ℝ → ℂ) x + φ x) - μ * φ x) := by
  have hgloc : LocallyIntegrableOn (g : ℝ → ℂ) posHalfLineOpens volume :=
    coe_posHalfLineOpens.symm ▸ locallyIntegrableOn_halfLineL2 g
  let Rg : 𝓓'(posHalfLineOpens, ℂ) := Distribution.ofFun posHalfLineOpens (g : ℝ → ℂ) volume ⊤
  let S : 𝓓'(posHalfLineOpens, ℂ) := formalDilationAdjRealCLM.precompCompactConvergenceCLM ℂ Rg
  let ψ : TestDomain := (2 : ℂ) • (TestFunction.smulLeftCLM (n := (⊤ : ℕ∞)) contDiff_id
    (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ)) + φ
  have hψ_val (x : ℝ) : ψ x = 2 * (x : ℂ) * deriv (φ : ℝ → ℂ) x + φ x := by
    change ((2 : ℂ) • (TestFunction.smulLeftCLM (n := (⊤ : ℕ∞)) contDiff_id
      (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ)) + φ) x = _
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      TestFunction.smulLeftCLM_apply, id_eq, smul_eq_mul, Complex.real_smul]
    rw [← TestFunction.lineDerivOp_eq_lineDerivCLM, TestFunction.lineDerivOp_one_apply_eq_deriv]
    ring
  have hpost (L : ℂ →L[ℝ] ℝ) : formalDilationAdjRealCLM (TestFunction.postcompCLM (𝕜 := ℝ) L φ) =
      TestFunction.postcompCLM (𝕜 := ℝ) L ψ := by
    ext x; have hd : DifferentiableAt ℝ (φ : ℝ → ℂ) x := (φ.contDiff.differentiable (by decide)) x
    have hcoe : (TestFunction.postcompCLM (𝕜 := ℝ) L φ : ℝ → ℝ) = L ∘ φ := rfl
    rw [formalDilationAdjRealCLM_apply, hcoe,
      (L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv]
    simp only [TestFunction.postcompCLM_apply, Function.comp_apply, hψ_val, map_add]
    have hsm : 2 * (x : ℂ) * deriv (φ : ℝ → ℂ) x = (2 * x : ℝ) • deriv (φ : ℝ → ℂ) x := by
      rw [Complex.real_smul]; push_cast; ring
    rw [hsm, L.map_smul, smul_eq_mul]
  have hpair (χ : TestDomain) :
      Rg.complexPairing χ = ∫ x in Set.Ioi (0 : ℝ), χ x * (g : ℝ → ℂ) x := by
    rw [Distribution.complexPairing_ofFun hgloc χ]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [χ.zero_on_compl (coe_posHalfLineOpens.symm ▸ hx), Pi.zero_apply, zero_mul]).symm
  have hSeq : S.complexPairing φ = Rg.complexPairing ψ := by
    rw [Distribution.complexPairing_apply, Distribution.complexPairing_apply]
    change Rg (formalDilationAdjRealCLM _) + Complex.I * Rg (formalDilationAdjRealCLM _) = _
    rw [hpost, hpost]
  have hint1 : IntegrableOn (fun x : ℝ ↦ Complex.I * (ψ x * (g : ℝ → ℂ) x))
      (Set.Ioi (0 : ℝ)) volume :=
    ((integrable_testDomain_mul_loc hgloc ψ).const_mul Complex.I).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ ↦ μ * (φ x * (g : ℝ → ℂ) x)) (Set.Ioi (0 : ℝ)) volume :=
    ((integrable_testDomain_mul_loc hgloc φ).const_mul μ).integrableOn
  have hsub_cp (A B : 𝓓'(posHalfLineOpens, ℂ)) :
      (A - B).complexPairing φ = A.complexPairing φ - B.complexPairing φ := by
    simp [Distribution.complexPairing_apply]; ring
  rw [weakDilationSub_def, hsub_cp, Distribution.complexPairing_smul,
    Distribution.complexPairing_smul, hSeq, hpair ψ, hpair φ, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub hint1 hint2]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [hψ_val]; ring

/-- Bridge between `weakDilationPairing` and `complexPairing` of `weakDilationSub`. -/
theorem weakDilationPairing_eq_conj_complexPairing (μ : ℂ) (g : HalfLineL2) (f : TestDomain) :
    weakDilationPairing μ g f =
      starRingEnd ℂ ((weakDilationSub μ g).complexPairing (conjTestDomain f)) := by
  rw [weakDilationPairing_apply, inner_right_testDomainToL2, complexPairing_weakDilationSub,
    ← integral_conj]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  have hd : DifferentiableAt ℝ (f : ℝ → ℂ) x := (f.contDiff.differentiable (by decide)) x
  have hdf : deriv (conjTestDomain f : ℝ → ℂ) x = starRingEnd ℂ (deriv (f : ℝ → ℂ) x) :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, testDilation_apply,
    dilationDiffFun_apply, conjTestDomain_apply, hdf, RCLike.star_def, smul_eq_mul, map_mul,
    map_sub, map_add, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.conj_conj]

private theorem continuousOn_dilationDiffFun_sub (μ : ℂ) {G : ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 G (Set.Ioi (0 : ℝ))) :
    ContinuousOn (fun x : ℝ ↦ dilationDiffFun G x - μ * G x) (Set.Ioi (0 : ℝ)) := by
  have hdG : ContinuousOn (deriv G) (Set.Ioi (0 : ℝ)) :=
    (hG.continuousOn_derivWithin (uniqueDiffOn_Ioi (0 : ℝ)) le_rfl).congr fun x hx ↦
      (derivWithin_of_isOpen isOpen_Ioi hx).symm
  rw [dilationDiffFun_def]; exact (continuousOn_const.mul
    (((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul hdG).add
      hG.continuousOn)).sub (continuousOn_const.mul hG.continuousOn)

/-- For `G ∈ C¹(0, ∞) ∩ L²(ℝ₊)`, `weakDilationSub μ (hg.toLp G)` agrees with the regular
distribution generated by `(D - μ) G`. -/
theorem weakDilationSub_toLp_of_contDiffOn (μ : ℂ) {G : ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 G (Set.Ioi (0 : ℝ))) (hg : MemLp G 2 halfLineMeasure) :
    weakDilationSub μ (hg.toLp G) = Distribution.ofFun posHalfLineOpens
      (fun x : ℝ ↦ dilationDiffFun G x - μ * G x) volume ⊤ := by
  have hrhs_cont := continuousOn_dilationDiffFun_sub μ hG
  have hrhs_loc : LocallyIntegrableOn (fun x : ℝ ↦ dilationDiffFun G x - μ * G x)
      posHalfLineOpens volume :=
    coe_posHalfLineOpens.symm ▸ hrhs_cont.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  ext φ₀; let φ : TestDomain := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₀
  rw [← Distribution.complexPairing_postcompCLM_ofRealCLM (weakDilationSub μ (hg.toLp G)) φ₀,
    ← Distribution.complexPairing_postcompCLM_ofRealCLM _ φ₀]
  change (weakDilationSub μ (hg.toLp G)).complexPairing φ = _
  rw [complexPairing_weakDilationSub, Distribution.complexPairing_ofFun hrhs_loc φ]
  conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [φ.zero_on_compl (coe_posHalfLineOpens.symm ▸ hx), Pi.zero_apply, zero_mul]]
  rw [← halfLineMeasure_def]
  refine (integral_congr_ae (by filter_upwards [MemLp.coeFn_toLp hg] with x hx; rw [hx])).trans ?_
  rw [halfLineMeasure_def]
  have hK_pos : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioi (0 : ℝ) := coe_posHalfLineOpens ▸ φ.tsupport_subset
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((isClosed_tsupport (φ : ℝ → ℂ)).isOpen_compl
    |>.mem_nhds fun h0 ↦ lt_irrefl (0 : ℝ) (hK_pos h0))
  obtain ⟨B, hB⟩ := φ.hasCompactSupport.isCompact.bddAbove
  let a : ℝ := ε / 2; let b : ℝ := max B a + 1
  have ha_pos : 0 < a := half_pos hε
  have hab : a < b := lt_of_le_of_lt (le_max_right B a) (lt_add_one _)
  have hnot_tsupp : ∀ x : ℝ, x ≤ a ∨ b ≤ x → x ∉ tsupport (φ : ℝ → ℂ) := fun x hx hm ↦
    hx.elim (fun hle ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hK_pos hm)]
      dsimp [a] at hle; linarith) hm) (fun hge ↦ by linarith [hB hm, le_max_left B a])
  have hφ_out : ∀ x : ℝ, x ≤ a ∨ b ≤ x → (φ : ℝ → ℂ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (hnot_tsupp x hx)
  have hdφ_out : ∀ x : ℝ, x ≤ a ∨ b ≤ x → deriv (φ : ℝ → ℂ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_tsupp x hx <| closure_minimal (fun y hy ↦ by
      by_contra hn; exact hy ((notMem_tsupport_iff_eventuallyEq.mp hn).deriv_eq.trans
        (deriv_const y (0 : ℂ)))) (isClosed_tsupport _) hm
  let F : ℝ → ℂ := fun x ↦ (2 * Complex.I) * (x : ℂ) * G x * φ x
  let f₁ : ℝ → ℂ := fun x ↦
    G x * (Complex.I * (2 * (x : ℂ) * deriv (φ : ℝ → ℂ) x + φ x) - μ * φ x)
  let f₂ : ℝ → ℂ := fun x ↦ φ x * (dilationDiffFun G x - μ * G x)
  have hsub_Ioc (g₀ : ℝ → ℂ) (hg₀ : ∀ x : ℝ, x ≤ a ∨ b ≤ x → g₀ x = 0) :
      ∫ x in Set.Ioi (0 : ℝ), g₀ x = ∫ x in a..b, g₀ x := by
    rw [intervalIntegral.integral_of_le hab.le]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (fun x (hx : x ∈ Set.Ioc a b) ↦ lt_trans ha_pos hx.1)
      (Eventually.of_forall fun x ⟨_, hxn⟩ ↦ hg₀ x ?_)
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hxn; exact hxn.imp id le_of_lt
  rw [hsub_Ioc f₁ (fun x hx ↦ by simp [f₁, hφ_out x hx, hdφ_out x hx]),
    hsub_Ioc f₂ (fun x hx ↦ by simp [f₂, hφ_out x hx])]
  have hsub_Ioi : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hab.le]; exact fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  have hf₁ : ContinuousOn f₁ (Set.uIcc a b) := (hG.continuousOn.mono hsub_Ioi).mul
    (((continuous_const.mul (((continuous_const.mul Complex.continuous_ofReal).mul
      (contDiff_infty_iff_deriv.mp φ.contDiff).2.continuous).add φ.continuous)).sub
        (continuous_const.mul φ.continuous)).continuousOn)
  have hf₂ : ContinuousOn f₂ (Set.uIcc a b) :=
    φ.continuous.continuousOn.mul (hrhs_cont.mono hsub_Ioi)
  have hF_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (f₁ x - f₂ x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hsub_Ioi hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ (2 * Complex.I) * (y : ℂ)) (2 * Complex.I) x := by
      simpa using (hasDerivAt_id x).ofReal_comp.const_mul (2 * Complex.I)
    have hd2 := ((hG.differentiableOn one_ne_zero x hx_pos).differentiableAt
      (isOpen_Ioi.mem_nhds hx_pos)).hasDerivAt
    have hd3 := ((contDiff_infty_iff_deriv.mp φ.contDiff).1 x).hasDerivAt
    exact ((hd1.mul hd2).mul hd3).congr_deriv
      (by simp only [f₁, f₂, dilationDiffFun_apply, Pi.mul_apply]; ring)
  have hint0 : ∫ x in a..b, (f₁ x - f₂ x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hf₁.sub hf₂).intervalIntegrable]
    simp [F, hφ_out a (Or.inl le_rfl), hφ_out b (Or.inr le_rfl)]
  exact sub_eq_zero.mp ((intervalIntegral.integral_sub hf₁.intervalIntegrable
    hf₂.intervalIntegrable).symm.trans hint0)

/-- **Distributional deficiency criterion**: `g ∈ L²(ℝ₊)` lies in `ker(T† - μ)` if and only if
`(D - μ) g` is a period-one distribution on `(0, ∞)`. -/
theorem mem_deficiencySubspace_transportedMinimalOp_iff (μ : ℂ) (g : HalfLineL2) :
    g ∈ transportedMinimalOp.deficiencySubspace μ ↔
      IsPeriodOneDistribution (weakDilationSub μ g) := by
  rw [LinearPMap.deficiencySubspace_eq_range_orthogonal dense_transportedMinimalOp_domain μ,
    Submodule.mem_orthogonal', ← forall_complexPairing_testShiftDiff_eq_zero_iff]
  have hvec (f : TestDomain) : (starRingEnd ℂ μ) • shiftDiff (testDomainToL2 f) -
      transportedMinimalOp ⟨shiftDiff (testDomainToL2 f),
        shiftDiff_mem_transportedMinimalOp_domain f⟩ =
      -testDomainToL2 (testDilation (testShiftDiff f) - starRingEnd ℂ μ • testShiftDiff f) := by
    rw [transportedMinimalOp_apply_shiftDiff, ← testDomainToL2_testShiftDiff, map_sub, map_smul,
      neg_sub]
  refine ⟨fun horth ψ ↦ ?_, fun hper y hy ↦ ?_⟩
  · let f : TestDomain := conjTestDomain ψ
    let v : transportedMinimalOp.domain :=
      ⟨shiftDiff (testDomainToL2 f), shiftDiff_mem_transportedMinimalOp_domain f⟩
    have hv := horth (transportedMinimalOp.smulSub (starRingEnd ℂ μ) v)
      (LinearMap.mem_range.2 ⟨v, rfl⟩)
    rw [LinearPMap.smulSub_apply] at hv; dsimp only [v] at hv
    rwa [hvec f, inner_neg_right, neg_eq_zero, ← weakDilationPairing_apply,
      weakDilationPairing_eq_conj_complexPairing, conjTestDomain_testShiftDiff,
      conjTestDomain_conjTestDomain, map_eq_zero] at hv
  · obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hy; let u : HalfLineL2 := v
    have hv2 : u ∈ transportedMinimalOp.domain := v.2
    rw [transportedMinimalOp_domain] at hv2; obtain ⟨f, hf⟩ := mem_deltaTestSubmodule_iff.1 hv2
    have hv_sub : v = ⟨shiftDiff (testDomainToL2 f),
      shiftDiff_mem_transportedMinimalOp_domain f⟩ := Subtype.ext hf.symm
    rw [hv_sub, LinearPMap.smulSub_apply]; dsimp only
    rw [hvec f, inner_neg_right, neg_eq_zero, ← weakDilationPairing_apply,
      weakDilationPairing_eq_conj_complexPairing, conjTestDomain_testShiftDiff,
      hper (conjTestDomain f), map_zero]

/-- Smooth/`C¹` deficiency criterion: if `G ∈ C¹(0, ∞) ∩ L²(ℝ₊)` satisfies
`(D - μ) G(x + 1) = (D - μ) G(x)` for all `x > 0`, then `G` lies in `ker(T† - μ)`. -/
theorem mem_deficiencySubspace_of_contDiffOn_period_one {μ : ℂ} {G : ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 G (Set.Ioi (0 : ℝ))) (hg : MemLp G 2 halfLineMeasure)
    (hper : ∀ x : ℝ, 0 < x →
      dilationDiffFun G (x + 1) - μ * G (x + 1) = dilationDiffFun G x - μ * G x) :
    hg.toLp G ∈ transportedMinimalOp.deficiencySubspace μ := by
  have hrhs_loc := (continuousOn_dilationDiffFun_sub μ hG).locallyIntegrableOn
    (μ := volume) measurableSet_Ioi
  rw [mem_deficiencySubspace_transportedMinimalOp_iff, weakDilationSub_toLp_of_contDiffOn μ hG hg,
    isPeriodOneDistribution_ofFun_iff hrhs_loc, ae_halfLineMeasure_iff]
  exact Eventually.of_forall hper

private theorem map_mem_unitaryConj_deficiencySubspace {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (μ : ℂ) {g : H} (hg : g ∈ T.deficiencySubspace μ) :
    U g ∈ (LinearPMap.unitaryConj U T).deficiencySubspace μ := by
  rw [LinearPMap.deficiencySubspace_eq_range_orthogonal
    (LinearPMap.dense_unitaryConj_domain U T hd) μ, Submodule.mem_orthogonal']
  rintro _ ⟨x, rfl⟩
  let x₀ : T.domain := ⟨U.symm (x : H'), LinearPMap.mem_unitaryConj_domain_iff.1 x.2⟩
  have hmap : (LinearPMap.unitaryConj U T).smulSub (starRingEnd ℂ μ) x =
      U (T.smulSub (starRingEnd ℂ μ) x₀) := by
    rw [LinearPMap.smulSub_apply, LinearPMap.smulSub_apply, LinearPMap.unitaryConj_apply,
      map_sub, map_smul, U.apply_symm_apply]
  rw [hmap, U.inner_map_map]; rw [LinearPMap.deficiencySubspace_eq_range_orthogonal hd μ] at hg
  exact (Submodule.mem_orthogonal' _ _).1 hg _ (LinearMap.mem_range.2 ⟨x₀, rfl⟩)
private def unitaryConjDeficiencyEquiv {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (μ : ℂ) : T.deficiencySubspace μ ≃ₗ[ℂ] (LinearPMap.unitaryConj U T).deficiencySubspace μ where
  toFun g := ⟨U (g : H), map_mem_unitaryConj_deficiencySubspace U hd μ g.2⟩
  invFun h := ⟨U.symm (h : H'), by
    have hm := map_mem_unitaryConj_deficiencySubspace U.symm
      (LinearPMap.dense_unitaryConj_domain U T hd) μ h.2
    rwa [LinearPMap.unitaryConj_symm_unitaryConj] at hm⟩
  left_inv g := Subtype.ext (U.symm_apply_apply _)
  right_inv h := Subtype.ext (U.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add U _ _)
  map_smul' c _ := Subtype.ext (map_smul U c _)

/-- Linear equivalence transporting deficiency subspaces of `transportedMinimalOp` onto those of
`formalBbmCoreOp` via `Δ̄⁻¹`. -/
def formalBbmCoreOpDeficiencyEquiv (μ : ℂ) :
    transportedMinimalOp.deficiencySubspace μ ≃ₗ[ℂ] formalBbmCoreOp.deficiencySubspace μ :=
  (unitaryConjDeficiencyEquiv completedShiftDiff.symm dense_transportedMinimalOp_domain μ).trans
    (LinearEquiv.ofEq _ _ (congrArg (fun S ↦ S.deficiencySubspace μ) formalBbmCoreOp_def.symm))
/-- Underlying `H̃_{η₀}` vector of `formalBbmCoreOpDeficiencyEquiv`. -/
@[simp] theorem coe_formalBbmCoreOpDeficiencyEquiv (μ : ℂ)
    (g : transportedMinimalOp.deficiencySubspace μ) :
    (formalBbmCoreOpDeficiencyEquiv μ g : BbmCompletion) =
      completedShiftDiff.symm (g : HalfLineL2) := (rfl)

end Papers.arxiv_2607_19067
