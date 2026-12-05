module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Frédéric
   Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha, Nozah Mba Frankel,
   "Geometric Dissipation Structures and the Koszul Form", arXiv:2609.30976,
   https://arxiv.org/abs/2609.30976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.30976/README.md.
-/

public import PaperLib.Geometry.Symplectic.PrequantumConnection
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_30976.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Kostant Geometric Quantization with Bi-Lagrangian Structures

Under standard Lean axioms, this module formalizes Section 7 (`\label{sec7}`,
`\label{thm:kostant_bilagrangian}`) of Prosper Rosaire Mama Assandje, Frédéric Barbaresco,
Romain Nimpa Pefoukeu, Michel Bertrand Djiadeu Ngaha, and Nozah Mba Frankel, *"Geometric
Dissipation Structures and the Koszul Form"* (`arXiv:2609.30976v1`).

* Part 1 (`thm:kostant_bilagrangian`): `biLagrangian_isRealPolarization₁`,
  `biLagrangian_isRealPolarization₂`, `biLagrangian_complexifyDistribution_ne`,
  `complexifiedCovariantDerivative`, `kostantStateSpace₁`, `kostantStateSpace₂`,
  `mem_kostantStateSpace₁_iff_complexified`, `mem_kostantStateSpace₂_iff_complexified`,
  `darbouxVerticalFoliation`, `isBiLagrangian_darboux`, `darbouxHorizontalStateEquiv`,
  `darbouxVerticalStateEquiv`.
* Part 2 (`thm:kostant_bilagrangian`): `koszulShiftedConnection`,
  `curvatureOperator_koszulShiftedConnection_of_lagrangian`,
  `isLeafwiseFlatAlong_koszulShiftedConnection_iff`, `isLeafwiseFlatAlong_koszulOneForm₁`,
  `isLeafwiseFlatAlong_koszulOneForm₂`, `koszulGaugeTransform`, `koszulGaugeStateEquiv`,
  `lineIntegralOneForm`, `lineIntegralOneForm_koszulOneForm`, `IsBKSIntegrable`,
  `dissipativeBKSPairing`, `dissipativeBKSPairing_koszulOneForm`,
  `kostant_biLagrangian_quantization`, `darbouxKostantQuantization_nonvacuous`.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_30976

open Bundle Complex Filter Function MeasureTheory Module Set SymplecticGeometry TauCeti Topology
open scoped ContDiff Manifold TensorProduct

/-! ### Part 1: Dual real polarizations and Kostant quantum state spaces -/

section PolarizationsAndStates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section BiLagrangianPolarizations
variable [IsManifold I ∞ M] {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M]
  {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
  {F₁ : Foliation I n₁ M k₁} {F₂ : Foliation I n₂ M k₂}

/-- First real polarization from a bi-Lagrangian structure (`thm:kostant_bilagrangian`). -/
theorem biLagrangian_isRealPolarization₁ (hbi : IsBiLagrangian hσ F₁ F₂) :
    IsRealPolarization hσ F₁ :=
  (isRealPolarization_iff hσ F₁).mpr ((isBiLagrangian_iff hσ F₁ F₂).mp hbi).1

/-- Second real polarization from a bi-Lagrangian structure (`thm:kostant_bilagrangian`). -/
theorem biLagrangian_isRealPolarization₂ (hbi : IsBiLagrangian hσ F₁ F₂) :
    IsRealPolarization hσ F₂ :=
  (isRealPolarization_iff hσ F₂).mpr ((isBiLagrangian_iff hσ F₁ F₂).mp hbi).2.1

/-- On a positive-dimensional manifold, `𝒫₁(x)` and `𝒫₂(x)` are distinct at every point. -/
theorem biLagrangian_complexifyDistribution_ne [Nontrivial E] (hbi : IsBiLagrangian hσ F₁ F₂)
    (x : M) :
    complexifyDistribution F₁.distribution x ≠ complexifyDistribution F₂.distribution x := by
  intro heq
  have hc : IsCompl (F₁.distribution x) (F₁.distribution x) :=
    (complexifyDistribution_injective heq) ▸ hbi.isCompl x
  have hbot : F₁.distribution x = ⊥ := by simpa using hc.inf_eq_bot
  have htop : (⊥ : Submodule ℝ (TangentSpace I x)) = ⊤ := by simpa [hbot] using hc.sup_eq_top
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); let v : TangentSpace I x := v₀
  exact hv₀ ((Submodule.mem_bot ℝ).mp (htop.symm ▸ Submodule.mem_top : v ∈ ⊥))
end BiLagrangianPolarizations

section ComplexifiedCovariantDerivative
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V]

/-- Complex-linear extension of `cov s x` to `ℂ ⊗[ℝ] TangentSpace I x`. -/
def complexifiedCovariantDerivative (cov : _root_.CovariantDerivative I F V)
    (s : Π x : M, V x) (x : M) : (ℂ ⊗[ℝ] TangentSpace I x) →ₗ[ℂ] V x :=
  LinearMap.liftBaseChange ℂ (cov s x).toLinearMap
theorem complexifiedCovariantDerivative_def (cov : _root_.CovariantDerivative I F V)
    (s : Π x : M, V x) (x : M) : complexifiedCovariantDerivative cov s x =
      LinearMap.liftBaseChange ℂ (cov s x).toLinearMap := by rfl
@[simp] theorem complexifiedCovariantDerivative_tmul (cov : _root_.CovariantDerivative I F V)
    (s : Π x : M, V x) (x : M) (z : ℂ) (v : TangentSpace I x) :
    complexifiedCovariantDerivative cov s x (z ⊗ₜ[ℝ] v) = z • cov s x v := by
  simp [complexifiedCovariantDerivative]

/-- Vanishing of `complexifiedCovariantDerivative` on `D(x) ⊗ ℂ` iff `cov s x` vanishes on `D(x)`.
-/
theorem complexifiedCovariantDerivative_eq_zero_iff (cov : _root_.CovariantDerivative I F V)
    (s : Π x : M, V x) (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    (∀ w ∈ complexifyDistribution D x, complexifiedCovariantDerivative cov s x w = 0) ↔
      ∀ v ∈ D x, cov s x v = 0 := by
  rw [complexifyDistribution_def]
  refine ⟨fun hw v hv ↦ by simpa using hw _ (Submodule.tmul_mem_baseChange_of_mem 1 hv),
    fun hv w hw ↦ ?_⟩
  rw [Submodule.baseChange_eq_span] at hw
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hw
  rintro _ ⟨v, hvD, rfl⟩; simp [hv v hvD]

section KostantStateSpaces
variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℝ F V] [VectorBundle ℂ F V]

/-- First Kostant quantum state space `ℋ_{𝒫₁}` (`thm:kostant_bilagrangian`). -/
def kostantStateSpace₁ (cov : _root_.CovariantDerivative I F V)
    (hcov : IsComplexCovariantDerivative cov) {n₁ : ℕ∞ω} [IsManifold I (n₁ + 1) M] {k₁ : ℕ}
    (F₁ : Foliation I n₁ M k₁) : Submodule ℂ (ContMDiffSection I F ∞ V) :=
  polarizedSections cov hcov F₁.distribution
theorem kostantStateSpace₁_def (cov : _root_.CovariantDerivative I F V)
    (hcov : IsComplexCovariantDerivative cov) {n₁ : ℕ∞ω} [IsManifold I (n₁ + 1) M] {k₁ : ℕ}
    (F₁ : Foliation I n₁ M k₁) :
    kostantStateSpace₁ cov hcov F₁ = polarizedSections cov hcov F₁.distribution := by rfl

/-- Second Kostant quantum state space `ℋ_{𝒫₂}` (`thm:kostant_bilagrangian`). -/
def kostantStateSpace₂ (cov : _root_.CovariantDerivative I F V)
    (hcov : IsComplexCovariantDerivative cov) {n₂ : ℕ∞ω} [IsManifold I (n₂ + 1) M] {k₂ : ℕ}
    (F₂ : Foliation I n₂ M k₂) : Submodule ℂ (ContMDiffSection I F ∞ V) :=
  polarizedSections cov hcov F₂.distribution
theorem kostantStateSpace₂_def (cov : _root_.CovariantDerivative I F V)
    (hcov : IsComplexCovariantDerivative cov) {n₂ : ℕ∞ω} [IsManifold I (n₂ + 1) M] {k₂ : ℕ}
    (F₂ : Foliation I n₂ M k₂) :
    kostantStateSpace₂ cov hcov F₂ = polarizedSections cov hcov F₂.distribution := by rfl

section Membership
variable {cov : _root_.CovariantDerivative I F V} {hcov : IsComplexCovariantDerivative cov}
  {s : ContMDiffSection I F ∞ V}
@[simp] theorem mem_kostantStateSpace₁ {n₁ : ℕ∞ω} [IsManifold I (n₁ + 1) M] {k₁ : ℕ}
    {F₁ : Foliation I n₁ M k₁} : s ∈ kostantStateSpace₁ cov hcov F₁ ↔
      ∀ (x : M) (v : TangentSpace I x), v ∈ F₁.distribution x → cov s x v = 0 := by
  rw [kostantStateSpace₁_def, mem_polarizedSections]
@[simp] theorem mem_kostantStateSpace₂ {n₂ : ℕ∞ω} [IsManifold I (n₂ + 1) M] {k₂ : ℕ}
    {F₂ : Foliation I n₂ M k₂} : s ∈ kostantStateSpace₂ cov hcov F₂ ↔
      ∀ (x : M) (v : TangentSpace I x), v ∈ F₂.distribution x → cov s x v = 0 := by
  rw [kostantStateSpace₂_def, mem_polarizedSections]
/-- Characterization of `ℋ_{𝒫₁}` via `𝒫₁ = Tℱ₁ ⊗ ℂ` (`thm:kostant_bilagrangian`). -/
theorem mem_kostantStateSpace₁_iff_complexified {n₁ : ℕ∞ω} [IsManifold I (n₁ + 1) M] {k₁ : ℕ}
    {F₁ : Foliation I n₁ M k₁} : s ∈ kostantStateSpace₁ cov hcov F₁ ↔
      ∀ (x : M) (w : ℂ ⊗[ℝ] TangentSpace I x), w ∈ complexifyDistribution F₁.distribution x →
        complexifiedCovariantDerivative cov s x w = 0 :=
  mem_kostantStateSpace₁.trans <|
    forall_congr' fun x ↦ (complexifiedCovariantDerivative_eq_zero_iff cov s _ x).symm
/-- Characterization of `ℋ_{𝒫₂}` via `𝒫₂ = Tℱ₂ ⊗ ℂ` (`thm:kostant_bilagrangian`). -/
theorem mem_kostantStateSpace₂_iff_complexified {n₂ : ℕ∞ω} [IsManifold I (n₂ + 1) M] {k₂ : ℕ}
    {F₂ : Foliation I n₂ M k₂} : s ∈ kostantStateSpace₂ cov hcov F₂ ↔
      ∀ (x : M) (w : ℂ ⊗[ℝ] TangentSpace I x), w ∈ complexifyDistribution F₂.distribution x →
        complexifiedCovariantDerivative cov s x w = 0 :=
  mem_kostantStateSpace₂.trans <|
    forall_congr' fun x ↦ (complexifiedCovariantDerivative_eq_zero_iff cov s _ x).symm
end Membership
end KostantStateSpaces
end ComplexifiedCovariantDerivative
end PolarizationsAndStates

/-! ### Transverse Künneth parameterization on a Darboux bi-Lagrangian chart -/

section DarbouxKunneth
private def mkTrivialSection {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (f : E₀ → ℂ) (hf : ContDiff ℝ ∞ f) : ContMDiffSection 𝓘(ℝ, E₀) ℂ ∞ (Trivial E₀ ℂ) :=
  ⟨f, fun x ↦ by simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply] using hf.contMDiff x⟩
@[simp] private theorem mkTrivialSection_apply {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (f : E₀ → ℂ) (hf : ContDiff ℝ ∞ f) (x : E₀) :
    mkTrivialSection f hf x = f x := rfl
private theorem contDiff_coe_trivialSection {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (s : ContMDiffSection 𝓘(ℝ, E₀) ℂ ∞ (Trivial E₀ ℂ)) :
    ContDiff ℝ ∞ (s : E₀ → ℂ) :=
  contMDiff_iff_contDiff.mp fun x ↦ by simpa only [contMDiffAt_section_iff,
    Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using s.contMDiff x
private def darbouxHorizVec (p : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := ((1 : ℝ), (0 : ℝ))
private def darbouxVertVec (p : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := ((0 : ℝ), (1 : ℝ))

/-- Vectors in `horizontalProdFoliation.distribution p` have vanishing second component. -/
theorem mem_horizontalProdFoliation_distribution (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    v ∈ horizontalProdFoliation.distribution p ↔ (v : ℝ × ℝ).2 = 0 := by
  have hfst : ∀ u ∈ horizontalProdFoliation.distribution p, (u : ℝ × ℝ).2 = 0 := fun u hu ↦ by
    have hlc := isLeafwiseConstant_snd_horizontalProdFoliation
    rw [Foliation.isLeafwiseConstant_def] at hlc
    have h0 := hlc p u hu; rwa [mvfderiv_eq_fderiv_apply, fderiv_snd] at h0
  refine ⟨hfst v, fun hv2 ↦ ?_⟩
  have hne : horizontalProdFoliation.distribution p ≠ ⊥ := fun hbot ↦ by
    have hfin := (horizontalProdFoliation.finrank_distribution p).trans finrank_prod_top_bot_real
    rw [hbot, finrank_bot] at hfin; exact zero_ne_one hfin
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hw2 := hfst w hw_mem
  have hw1 : (w : ℝ × ℝ).1 ≠ 0 := fun h1 ↦ hw_ne (Prod.ext h1 hw2)
  have hv_eq : v = ((v : ℝ × ℝ).1 / (w : ℝ × ℝ).1) • w := Prod.ext
    (show (v : ℝ × ℝ).1 = ((v : ℝ × ℝ).1 / (w : ℝ × ℝ).1) * (w : ℝ × ℝ).1 from
      (div_mul_cancel₀ _ hw1).symm)
    (show (v : ℝ × ℝ).2 = ((v : ℝ × ℝ).1 / (w : ℝ × ℝ).1) * (w : ℝ × ℝ).2 by
      rw [hv2, hw2, mul_zero])
  exact hv_eq ▸ (horizontalProdFoliation.distribution p).smul_mem _ hw_mem

/-- Coordinate vertical foliation of `ℝ × ℝ` by lines `{x} × ℝ`. -/
def darbouxVerticalFoliation : Foliation 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
    (Module.finrank ℝ ((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ))) :=
  Foliation.ofSubmodule (((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)) : Submodule ℝ (ℝ × ℝ))
    (by simp)
@[simp] theorem mem_darbouxVerticalFoliation_distribution (p : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    v ∈ darbouxVerticalFoliation.distribution p ↔ (v : ℝ × ℝ).1 = 0 := by
  rw [darbouxVerticalFoliation, Foliation.ofSubmodule_distribution]
  let v' : ℝ × ℝ := v
  change v' ∈ (⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ) ↔ v'.1 = 0; simp [Submodule.mem_prod]

/-- Bi-Lagrangian structure `(horizontalProdFoliation, darbouxVerticalFoliation)` on `ℝ × ℝ`. -/
theorem isBiLagrangian_darboux : IsBiLagrangian
    (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
    horizontalProdFoliation darbouxVerticalFoliation := by
  refine IsBiLagrangian.of_isIsotropic_of_isCompl _ _ _
    (fun p ↦ isLagrangianFoliation_horizontalProdFoliation.isIsotropic p)
    (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [SymplecticForm.isNondegenerate_constSmooth_symplecticFormAt, darbouxVerticalFoliation,
      Foliation.ofSubmodule_distribution]
    exact SymplecticForm.isLagrangian_prod_bot_top.isIsotropic
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    refine ⟨fun v hv ↦ (Submodule.mem_bot ℝ).mpr ?_, fun v _ ↦ ?_⟩
    · rw [Submodule.mem_inf, mem_horizontalProdFoliation_distribution,
        mem_darbouxVerticalFoliation_distribution] at hv; exact Prod.ext hv.2 hv.1
    · let v₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := ((v : ℝ × ℝ).1, 0)
      let v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (0, (v : ℝ × ℝ).2)
      have hv_sum : v = v₁ + v₂ :=
        Prod.ext (add_zero (v : ℝ × ℝ).1).symm (zero_add (v : ℝ × ℝ).2).symm
      exact hv_sum ▸ Submodule.add_mem_sup
        ((mem_horizontalProdFoliation_distribution p v₁).mpr rfl)
        ((mem_darbouxVerticalFoliation_distribution p v₂).mpr rfl)

/-- `darbouxPrequantumConnection` is complex-linear. -/
theorem isComplexCovariantDerivative_darbouxPrequantumConnection :
    IsComplexCovariantDerivative darbouxPrequantumConnection :=
  (isPrequantumConnection_iff.mp isPrequantumConnection_darbouxPrequantumConnection).1

private theorem hasDerivAt_darboux_horizontal (σ : ℝ × ℝ → ℂ) (hσ : ContDiff ℝ ∞ σ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (I * (t : ℂ) * (y : ℂ)) * σ (t, y))
      (Complex.exp (I * (x : ℂ) * (y : ℂ)) *
        darbouxPrequantumConnection σ (x, y) (darbouxHorizVec (x, y))) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (I * (t : ℂ) * (y : ℂ)))
      (Complex.exp (I * (x : ℂ) * (y : ℂ)) * (I * (1 : ℂ) * (y : ℂ))) x :=
    (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul I).mul_const (y : ℂ)).cexp
  have hσd : HasDerivAt (fun t : ℝ ↦ σ (t, y)) (fderiv ℝ σ (x, y) ((1 : ℝ), (0 : ℝ))) x :=
    (hσ.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  refine (hexp.mul hσd).congr_deriv ?_
  rw [darbouxPrequantumConnection_apply, mvfderiv_eq_fderiv_apply]
  change _ = Complex.exp (I * (x : ℂ) * (y : ℂ)) *
    (fderiv ℝ σ (x, y) ((1 : ℝ), (0 : ℝ)) + ((y * 1 : ℝ) : ℂ) * (I * σ (x, y))); push_cast; ring

private theorem hasDerivAt_darboux_vertical (σ : ℝ × ℝ → ℂ) (hσ : ContDiff ℝ ∞ σ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ σ (x, t))
      (darbouxPrequantumConnection σ (x, y) (darbouxVertVec (x, y))) y := by
  have hσd : HasDerivAt (fun t : ℝ ↦ σ (x, t)) (fderiv ℝ σ (x, y) ((0 : ℝ), (1 : ℝ))) y :=
    (hσ.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  refine hσd.congr_deriv ?_; rw [darbouxPrequantumConnection_apply, mvfderiv_eq_fderiv_apply]
  change _ = fderiv ℝ σ (x, y) ((0 : ℝ), (1 : ℝ)) + ((y * 0 : ℝ) : ℂ) * (I * σ (x, y)); simp

/-- Parallel-transport lift `s(x, y) = exp(-i x y) g(y)` along `horizontalProdFoliation`. -/
def darbouxHorizontalWavefunction (g : ContMDiffSection 𝓘(ℝ, ℝ) ℂ ∞ (Trivial ℝ ℂ)) :
    ContMDiffSection 𝓘(ℝ, ℝ × ℝ) ℂ ∞ (Trivial (ℝ × ℝ) ℂ) :=
  mkTrivialSection (fun p : ℝ × ℝ ↦ Complex.exp (-I * (p.1 : ℂ) * (p.2 : ℂ)) * g p.2)
    (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul
      (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp.mul
      ((contDiff_coe_trivialSection g).comp contDiff_snd))
@[simp] theorem darbouxHorizontalWavefunction_apply
    (g : ContMDiffSection 𝓘(ℝ, ℝ) ℂ ∞ (Trivial ℝ ℂ)) (p : ℝ × ℝ) :
    darbouxHorizontalWavefunction g p =
      Complex.exp (-I * (p.1 : ℂ) * (p.2 : ℂ)) * g p.2 := by rfl

/-- Parallel-transport lift `s(x, y) = f(x)` along `darbouxVerticalFoliation`. -/
def darbouxVerticalWavefunction (f : ContMDiffSection 𝓘(ℝ, ℝ) ℂ ∞ (Trivial ℝ ℂ)) :
    ContMDiffSection 𝓘(ℝ, ℝ × ℝ) ℂ ∞ (Trivial (ℝ × ℝ) ℂ) :=
  mkTrivialSection (fun p : ℝ × ℝ ↦ f p.1) ((contDiff_coe_trivialSection f).comp contDiff_fst)
@[simp] theorem darbouxVerticalWavefunction_apply (f : ContMDiffSection 𝓘(ℝ, ℝ) ℂ ∞ (Trivial ℝ ℂ))
    (p : ℝ × ℝ) : darbouxVerticalWavefunction f p = f p.1 := by rfl

/-- Transverse parameterization of `ℋ_{𝒫₁}` on `(ℝ × ℝ, d + i y dx)`. -/
theorem mem_kostantStateSpace₁_darboux_iff
    {hcov : IsComplexCovariantDerivative darbouxPrequantumConnection}
    (s : ContMDiffSection 𝓘(ℝ, ℝ × ℝ) ℂ ∞ (Trivial (ℝ × ℝ) ℂ)) :
    s ∈ kostantStateSpace₁ darbouxPrequantumConnection hcov horizontalProdFoliation ↔
      ∀ x y : ℝ, s (x, y) = Complex.exp (-I * (x : ℂ) * (y : ℂ)) * s (0, y) := by
  have hs := contDiff_coe_trivialSection s; rw [mem_kostantStateSpace₁]; constructor
  · intro hpol x y
    let φ : ℝ → ℂ := fun t ↦ Complex.exp (I * (t : ℂ) * (y : ℂ)) * s (t, y)
    have hφ (t : ℝ) : HasDerivAt φ 0 t :=
      (hasDerivAt_darboux_horizontal s hs t y).congr_deriv (by
        rw [hpol (t, y) _ ((mem_horizontalProdFoliation_distribution (t, y) _).mpr rfl),
          mul_zero])
    have hc := is_const_of_deriv_eq_zero
      (fun t ↦ (hφ t).differentiableAt) (fun t ↦ (hφ t).deriv) x 0
    calc s (x, y) = Complex.exp (-I * (x : ℂ) * (y : ℂ)) * φ x := by
          simp only [φ, ← mul_assoc, ← Complex.exp_add]
          rw [show -I * (x : ℂ) * (y : ℂ) + I * (x : ℂ) * (y : ℂ) = 0 by ring,
            Complex.exp_zero, one_mul]
      _ = Complex.exp (-I * (x : ℂ) * (y : ℂ)) * s (0, y) := by simp [hc, φ]
  · intro hform p v hv
    have hv2 := (mem_horizontalProdFoliation_distribution p v).mp hv
    have hv_eq : v = (v : ℝ × ℝ).1 • darbouxHorizVec p := Prod.ext (mul_one (v : ℝ × ℝ).1).symm
      (show (v : ℝ × ℝ).2 = (v : ℝ × ℝ).1 * 0 by rw [hv2, mul_zero])
    have hc (t : ℝ) : Complex.exp (I * (t : ℂ) * (p.2 : ℂ)) * s (t, p.2) = s (0, p.2) := by
      rw [hform t p.2, ← mul_assoc, ← Complex.exp_add,
        show I * (t : ℂ) * (p.2 : ℂ) + -I * (t : ℂ) * (p.2 : ℂ) = 0 by ring,
        Complex.exp_zero, one_mul]
    have hd0 : HasDerivAt
        (fun t : ℝ ↦ Complex.exp (I * (t : ℂ) * (p.2 : ℂ)) * s (t, p.2)) 0 p.1 := by
      simpa [funext hc] using hasDerivAt_const p.1 (s (0, p.2))
    rw [hv_eq, (darbouxPrequantumConnection s p).map_smul, (mul_eq_zero.mp
      ((hasDerivAt_darboux_horizontal s hs p.1 p.2).unique hd0)).resolve_left
      (Complex.exp_ne_zero _), smul_zero]

/-- Transverse parameterization of `ℋ_{𝒫₂}` on `(ℝ × ℝ, d + i y dx)`. -/
theorem mem_kostantStateSpace₂_darboux_iff
    {hcov : IsComplexCovariantDerivative darbouxPrequantumConnection}
    (s : ContMDiffSection 𝓘(ℝ, ℝ × ℝ) ℂ ∞ (Trivial (ℝ × ℝ) ℂ)) :
    s ∈ kostantStateSpace₂ darbouxPrequantumConnection hcov darbouxVerticalFoliation ↔
      ∀ x y : ℝ, s (x, y) = s (x, 0) := by
  have hs := contDiff_coe_trivialSection s; rw [mem_kostantStateSpace₂]; constructor
  · intro hpol x y
    have hd (t : ℝ) : HasDerivAt (fun u : ℝ ↦ s (x, u)) 0 t :=
      (hasDerivAt_darboux_vertical s hs x t).congr_deriv
        (hpol (x, t) _ ((mem_darbouxVerticalFoliation_distribution (x, t) _).mpr rfl))
    exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) y 0
  · intro hform p v hv
    have hv1 := (mem_darbouxVerticalFoliation_distribution p v).mp hv
    have hv_eq : v = (v : ℝ × ℝ).2 • darbouxVertVec p := Prod.ext
      (show (v : ℝ × ℝ).1 = (v : ℝ × ℝ).2 * 0 by rw [hv1, mul_zero]) (mul_one (v : ℝ × ℝ).2).symm
    have hd0 : HasDerivAt (fun t : ℝ ↦ s (p.1, t)) 0 p.2 := by
      simpa [funext (hform p.1)] using hasDerivAt_const p.2 (s (p.1, 0))
    rw [hv_eq, (darbouxPrequantumConnection s p).map_smul,
      (hasDerivAt_darboux_vertical s hs p.1 p.2).unique hd0, smul_zero]

/-- Linear isomorphism identifying `ℋ_{𝒫₁}` on `ℝ × ℝ` with smooth functions of `y`. -/
def darbouxHorizontalStateEquiv :
    kostantStateSpace₁ darbouxPrequantumConnection
      isComplexCovariantDerivative_darbouxPrequantumConnection horizontalProdFoliation ≃ₗ[ℂ]
      ContMDiffSection 𝓘(ℝ, ℝ) ℂ ∞ (Trivial ℝ ℂ) where
  toFun s := mkTrivialSection (fun y : ℝ ↦ s.1 (0, y))
    ((contDiff_coe_trivialSection s.1).comp (contDiff_const.prodMk contDiff_id))
  map_add' _ _ := by ext; rfl
  map_smul' z s := by
    ext y; simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, mkTrivialSection_apply]
    rw [congrFun (ContMDiffSection.coe_smul_of_normedAlgebra z s.1) (0, y),
      congrFun (ContMDiffSection.coe_smul_of_normedAlgebra z _) y, Pi.smul_apply, Pi.smul_apply,
      mkTrivialSection_apply]
  invFun g := ⟨darbouxHorizontalWavefunction g,
    (mem_kostantStateSpace₁_darboux_iff _).mpr fun _ _ ↦ by simp⟩
  left_inv s := by ext ⟨x, y⟩; exact ((mem_kostantStateSpace₁_darboux_iff s.1).mp s.2 x y).symm
  right_inv g := by ext y; simp

/-- Linear isomorphism identifying `ℋ_{𝒫₂}` on `ℝ × ℝ` with smooth functions of `x`. -/
def darbouxVerticalStateEquiv :
    kostantStateSpace₂ darbouxPrequantumConnection
      isComplexCovariantDerivative_darbouxPrequantumConnection darbouxVerticalFoliation ≃ₗ[ℂ]
      ContMDiffSection 𝓘(ℝ, ℝ) ℂ ∞ (Trivial ℝ ℂ) where
  toFun s := mkTrivialSection (fun x : ℝ ↦ s.1 (x, 0))
    ((contDiff_coe_trivialSection s.1).comp (contDiff_id.prodMk contDiff_const))
  map_add' _ _ := by ext; rfl
  map_smul' z s := by
    ext x; simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, mkTrivialSection_apply]
    rw [congrFun (ContMDiffSection.coe_smul_of_normedAlgebra z s.1) (x, 0),
      congrFun (ContMDiffSection.coe_smul_of_normedAlgebra z _) x, Pi.smul_apply, Pi.smul_apply,
      mkTrivialSection_apply]
  invFun f := ⟨darbouxVerticalWavefunction f,
    (mem_kostantStateSpace₂_darboux_iff _).mpr fun _ _ ↦ by simp⟩
  left_inv s := by ext ⟨x, y⟩; exact ((mem_kostantStateSpace₂_darboux_iff s.1).mp s.2 x y).symm
  right_inv f := by ext x; simp
end DarbouxKunneth

/-! ### Part 2: Koszul-modified connection, leafwise flatness and gauge intertwining -/

section KoszulModifiedConnection
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section BasicShift
variable [IsManifold I 1 M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousConstSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- Koszul-modified prequantum connection `∇̃ = ∇ + (i / ħ) β` (`thm:kostant_bilagrangian`). -/
def koszulShiftedConnection (cov : _root_.CovariantDerivative I F V) (ħ : ℝ)
    (β : SmoothForm I M ℝ 1) : _root_.CovariantDerivative I F V :=
  hermitianGaugeConnection cov (1 / ħ) β
theorem koszulShiftedConnection_def (cov : _root_.CovariantDerivative I F V) (ħ : ℝ)
    (β : SmoothForm I M ℝ 1) :
    koszulShiftedConnection cov ħ β = hermitianGaugeConnection cov (1 / ħ) β := by rfl
@[simp] theorem koszulShiftedConnection_apply (cov : _root_.CovariantDerivative I F V) (ħ : ℝ)
    (β : SmoothForm I M ℝ 1) (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    koszulShiftedConnection cov ħ β σ x v =
      cov σ x v + ((1 / ħ) * β.1 x ![v]) • (Complex.I • σ x) := by
  rw [koszulShiftedConnection_def, hermitianGaugeConnection_apply]

/-- Modifying a complex covariant derivative by `(i / ħ) β` preserves complex linearity. -/
theorem isComplexCovariantDerivative_koszulShiftedConnection
    {cov : _root_.CovariantDerivative I F V} (hcov : IsComplexCovariantDerivative cov)
    (ħ : ℝ) (β : SmoothForm I M ℝ 1) :
    IsComplexCovariantDerivative (koszulShiftedConnection cov ħ β) :=
  isComplexCovariantDerivative_hermitianGaugeConnection hcov (1 / ħ) β

/-- Curvature formula `R^{∇̃}(X, Y) s = R^∇(X, Y) s + ((1 / ħ) dβ(X, Y)) • (i • s)`. -/
theorem curvatureOperator_koszulShiftedConnection [IsManifold I 2 M] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V] {cov : _root_.CovariantDerivative I F V}
    (hcov : IsComplexCovariantDerivative cov) (ħ : ℝ) (β : SmoothForm I M ℝ 1)
    {X Y : Π x : M, TangentSpace I x} {s : Π x : M, V x} {x : M} (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) (hs : MDiffAt (T% s) x) (hXσ : MDiffAt (T% (fun y ↦ cov s y (X y))) x)
    (hYσ : MDiffAt (T% (fun y ↦ cov s y (Y y))) x) :
    CovariantDerivative.curvatureOperator (koszulShiftedConnection cov ħ β) X Y s x =
      CovariantDerivative.curvatureOperator cov X Y s x +
        ((1 / ħ) * SmoothBundleForm.eval₂ (mextDerivₗ I 1 β) x (X x) (Y x)) • (Complex.I • s x) :=
  curvatureOperator_hermitianGaugeConnection hcov (1 / ħ) β hX hY hs hXσ hYσ

/-- Along a Lagrangian foliation `F_fol`, `R^{∇̃}(X, Y) s = ((1 / ħ) dβ(X, Y)) • (i • s)`. -/
theorem curvatureOperator_koszulShiftedConnection_of_lagrangian [IsManifold I ∞ M]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V] {n : ℕ∞ω}
    [IsManifold I (n + 1) M] {k : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {F_fol : Foliation I n M k} (hF : IsLagrangianFoliation hσ F_fol)
    {cov : _root_.CovariantDerivative I F V} {ħ : ℝ} (hcov : IsPrequantumConnection cov σ (1 / ħ))
    (β : SmoothForm I M ℝ 1) {X Y : Π x : M, TangentSpace I x} {s : Π x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% s) x)
    (hXσ : MDiffAt (T% (fun y ↦ cov s y (X y))) x) (hYσ : MDiffAt (T% (fun y ↦ cov s y (Y y))) x)
    (hXF : X x ∈ F_fol.distribution x) (hYF : Y x ∈ F_fol.distribution x) :
    CovariantDerivative.curvatureOperator (koszulShiftedConnection cov ħ β) X Y s x =
      ((1 / ħ) * SmoothBundleForm.eval₂ (mextDerivₗ I 1 β) x (X x) (Y x)) •
        (Complex.I • s x) := by
  let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rcases isPrequantumConnection_iff.mp hcov with ⟨hcovC, hcurv⟩
  rw [curvatureOperator_koszulShiftedConnection hcovC ħ β hX hY (hs.mdifferentiableAt (by simp))
    hXσ hYσ, hcurv X Y s x hX hY hs hXσ hYσ, hF.eval₂_eq_zero hXF hYF, mul_zero, zero_smul,
    zero_add]
end BasicShift

/-- Modifying a Hermitian-compatible connection by `(i / ħ) β` preserves compatibility. -/
theorem isHermitianCompatible_koszulShiftedConnection [IsManifold I 1 M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V]
    [VectorBundle ℝ F V] {cov : _root_.CovariantDerivative I F V}
    (hcov : IsHermitianCompatible cov) (ħ : ℝ) (β : SmoothForm I M ℝ 1) :
    IsHermitianCompatible (koszulShiftedConnection cov ħ β) :=
  isHermitianCompatible_hermitianGaugeConnection hcov (1 / ħ) β

section FlatnessAndGauge
private theorem exp_phase_smul_eq {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℂ W]
    [IsScalarTower ℝ ℂ W] (r : ℝ) (w : W) : Complex.exp (-Complex.I * (r : ℂ)) • w =
      Real.cos (-r) • w + Real.sin (-r) • (Complex.I • w) := by
  have hexp : Complex.exp (-Complex.I * (r : ℂ)) =
      (Real.cos (-r) : ℂ) + (Real.sin (-r) : ℂ) * Complex.I := by
    rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]; push_cast; rfl
  rw [hexp, add_smul, mul_smul, ← algebraMap_smul ℂ (Real.cos (-r)) w,
    ← algebraMap_smul ℂ (Real.sin (-r)) (Complex.I • w), Complex.coe_algebraMap]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

section LeafwiseFlatness
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [∀ x, Nontrivial (V x)]
  {cov : _root_.CovariantDerivative I F V}
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}

/-- Necessary and sufficient leafwise flatness criterion (`thm:kostant_bilagrangian`). -/
theorem isLeafwiseFlatAlong_koszulShiftedConnection_iff [IsManifold I 1 M] {n : ℕ∞ω}
    [IsManifold I (n + 1) M] {k : ℕ} {F_fol : Foliation I n M k}
    (hF : IsLagrangianFoliation hσ F_fol) {ħ : ℝ} (hħ : ħ ≠ 0)
    (hcov : IsPrequantumConnection cov σ (1 / ħ)) (β : SmoothForm I M ℝ 1) :
    IsLeafwiseFlatAlong (koszulShiftedConnection cov ħ β) F_fol.distribution ↔
      ∀ (x : M) (v w : TangentSpace I x), v ∈ F_fol.distribution x → w ∈ F_fol.distribution x →
        SmoothBundleForm.eval₂ (mextDerivₗ I 1 β) x v w = 0 :=
  isLeafwiseFlatAlong_hermitianGaugeConnection_iff hF (one_div_ne_zero hħ) hcov β

/-- For `β = koszulOneForm Φ`, `∇̃` is unconditionally leafwise flat along `F₁`. -/
theorem isLeafwiseFlatAlong_koszulOneForm₁ [IsManifold I 2 M] {n₁ n₂ : ℕ∞ω}
    [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M] {k₁ k₂ : ℕ}
    {F₁ : Foliation I n₁ M k₁} {F₂ : Foliation I n₂ M k₂} (hbi : IsBiLagrangian hσ F₁ F₂)
    {ħ : ℝ} (hħ : ħ ≠ 0) (hcov : IsPrequantumConnection cov σ (1 / ħ)) (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    IsLeafwiseFlatAlong (koszulShiftedConnection cov ħ (koszulOneForm Φ)) F₁.distribution := by
  rw [isLeafwiseFlatAlong_koszulShiftedConnection_iff ((isBiLagrangian_iff hσ F₁ F₂).mp hbi).1
    hħ hcov]; intro x v w _ _; rw [mextDerivₗ_koszulOneForm, SmoothBundleForm.eval₂_apply]; simp

/-- For `β = koszulOneForm Φ`, `∇̃` is unconditionally leafwise flat along `F₂`. -/
theorem isLeafwiseFlatAlong_koszulOneForm₂ [IsManifold I 2 M] {n₁ n₂ : ℕ∞ω}
    [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M] {k₁ k₂ : ℕ}
    {F₁ : Foliation I n₁ M k₁} {F₂ : Foliation I n₂ M k₂} (hbi : IsBiLagrangian hσ F₁ F₂)
    {ħ : ℝ} (hħ : ħ ≠ 0) (hcov : IsPrequantumConnection cov σ (1 / ħ)) (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    IsLeafwiseFlatAlong (koszulShiftedConnection cov ħ (koszulOneForm Φ)) F₂.distribution :=
  isLeafwiseFlatAlong_koszulOneForm₁ hbi.symm hħ hcov Φ
end LeafwiseFlatness

/-- Gauge transformation `s ↦ exp(-(i / ħ) Φ) • s` on smooth sections. -/
def koszulGaugeTransform (ħ : ℝ) (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (s : ContMDiffSection I F ∞ V) :
    ContMDiffSection I F ∞ V :=
  ⟨fun y ↦ Complex.exp (-Complex.I * (((1 / ħ) * Φ y : ℝ) : ℂ)) • s y, by
    let θ : M → ℝ := fun y ↦ -((1 / ħ) * Φ y)
    have hθ : ContMDiff I 𝓘(ℝ) ∞ θ := ((contMDiff_const (c := 1 / ħ)).mul Φ.contMDiff).neg
    refine (((Real.contDiff_cos.contMDiff.comp hθ).smul_section s.contMDiff).add_section
      ((Real.contDiff_sin.contMDiff.comp hθ).smul_section (Complex.I • s).contMDiff)).congr
      fun y ↦ congrArg (TotalSpace.mk' F y) ?_
    have hI := congrFun (ContMDiffSection.coe_smul_of_normedAlgebra Complex.I s) y
    change Complex.exp (-Complex.I * (((1 / ħ) * Φ y : ℝ) : ℂ)) • s y =
      Real.cos (θ y) • s y + Real.sin (θ y) • (Complex.I • s : ContMDiffSection I F ∞ V) y
    rw [hI, Pi.smul_apply]; exact exp_phase_smul_eq ((1 / ħ) * Φ y) (s y)⟩
omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)] [ContMDiffVectorBundle ∞ F V I] in
@[simp] theorem koszulGaugeTransform_apply (ħ : ℝ) (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (s : ContMDiffSection I F ∞ V) (x : M) : koszulGaugeTransform ħ Φ s x =
      Complex.exp (-Complex.I * (((1 / ħ) * Φ x : ℝ) : ℂ)) • s x := by rfl

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Gauge conjugation by `exp(-(i / ħ) Φ)` intertwines `cov` with `koszulShiftedConnection`. -/
theorem koszulShiftedConnection_koszulGaugeTransform [IsManifold I 2 M]
    {cov : _root_.CovariantDerivative I F V} (hcov : IsComplexCovariantDerivative cov) (ħ : ℝ)
    (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (s : ContMDiffSection I F ∞ V) (x : M) (v : TangentSpace I x) :
    koszulShiftedConnection cov ħ (koszulOneForm Φ) (koszulGaugeTransform ħ Φ s) x v =
      Complex.exp (-Complex.I * (((1 / ħ) * Φ x : ℝ) : ℂ)) • cov s x v := by
  let θ : M → ℝ := (-(1 / ħ)) • (Φ : M → ℝ)
  have hθd : MDiffAt θ x := ((Φ.contMDiff x).mdifferentiableAt (by simp)).const_smul (-(1 / ħ))
  have hθv : mvfderiv I θ x v = -((1 / ħ) * mvfderiv I Φ x v) := by
    rw [show θ = (-(1 / ħ)) • (Φ : M → ℝ) from rfl, TauCeti.mvfderiv_const_smul_field,
      smul_apply, smul_eq_mul, neg_mul]
  have hsd : MDiffAt (T% (s : Π y : M, V y)) x := (s.contMDiff.mdifferentiable (by simp)) x
  have hIsd : MDiffAt (T% (fun y ↦ Complex.I • s y)) x := hsd.const_smul_section Complex.I
  have hcd : MDiffAt (Real.cos ∘ θ) x := Real.differentiableAt_cos.mdifferentiableAt.comp x hθd
  have hsn : MDiffAt (Real.sin ∘ θ) x := Real.differentiableAt_sin.mdifferentiableAt.comp x hθd
  have hsec : (koszulGaugeTransform ħ Φ s : Π y : M, V y) =
      ((Real.cos ∘ θ) • (s : Π y : M, V y)) + ((Real.sin ∘ θ) • fun y ↦ Complex.I • s y) :=
    funext fun y ↦ by simpa [θ, neg_mul] using exp_phase_smul_eq ((1 / ħ) * Φ y) (s y)
  rw [koszulShiftedConnection_apply, koszulOneForm_apply, koszulGaugeTransform_apply,
    exp_phase_smul_eq ((1 / ħ) * Φ x) (s x), exp_phase_smul_eq ((1 / ħ) * Φ x) (cov s x v),
    hsec, cov.isCovariantDerivativeOnUniv.add (hcd.smul_section hsd) (hsn.smul_section hIsd),
    add_apply, cov.covariantDerivative_smul_section_apply hcd hsd v,
    cov.covariantDerivative_smul_section_apply hsn hIsd v, hcov.complex_I_smul hsd v,
    TauCeti.mvfderiv_scalar_comp hθd Real.differentiableAt_cos, Real.deriv_cos, smul_apply,
    TauCeti.mvfderiv_scalar_comp hθd Real.differentiableAt_sin, Real.deriv_sin, smul_apply,
    smul_eq_mul, smul_eq_mul, hθv]
  have hII (w : V x) : Complex.I • (Complex.I • w) = -w := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [Function.comp_apply, θ, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul, mul_neg,
    neg_neg, smul_add, smul_comm Complex.I (Real.cos _), smul_comm Complex.I (Real.sin _), hII,
    smul_neg, neg_smul, ← mul_smul, mul_comm (Real.sin _), mul_comm (Real.cos _), mul_assoc]
  abel

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousConstSMul ℂ (V x)] [ContMDiffVectorBundle ∞ F V I] in
private theorem koszulGaugeTransform_neg_cancel (ħ : ℝ) (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (s : ContMDiffSection I F ∞ V) :
    koszulGaugeTransform ħ Φ (koszulGaugeTransform (-ħ) Φ s) = s := by
  ext y; rw [koszulGaugeTransform_apply, koszulGaugeTransform_apply, smul_smul, ← Complex.exp_add]
  have h0 : -Complex.I * (((1 / ħ) * Φ y : ℝ) : ℂ) +
      -Complex.I * (((1 / -ħ) * Φ y : ℝ) : ℂ) = 0 := by push_cast; simp [one_div]
  rw [h0, Complex.exp_zero, one_smul]

/-- Linear isomorphism intertwining polarized sections of `cov` and `koszulShiftedConnection`. -/
def koszulGaugeStateEquiv [IsManifold I 2 M] {cov : _root_.CovariantDerivative I F V}
    (hcov : IsComplexCovariantDerivative cov) (ħ : ℝ) (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) :
    polarizedSections cov hcov D ≃ₗ[ℂ]
      polarizedSections (koszulShiftedConnection cov ħ (koszulOneForm Φ))
        (isComplexCovariantDerivative_koszulShiftedConnection hcov ħ (koszulOneForm Φ)) D where
  toFun s := ⟨koszulGaugeTransform ħ Φ s.1, mem_polarizedSections.mpr fun x v hv ↦ by
    rw [koszulShiftedConnection_koszulGaugeTransform hcov ħ Φ s.1 x v,
      mem_polarizedSections.mp s.2 x v hv, smul_zero]⟩
  map_add' s t := by ext x; exact smul_add _ (s.1 x) (t.1 x)
  map_smul' z s := by
    ext x; simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
    rw [congrFun (ContMDiffSection.coe_smul_of_normedAlgebra z (koszulGaugeTransform ħ Φ s.1)) x,
      Pi.smul_apply, koszulGaugeTransform_apply, koszulGaugeTransform_apply,
      congrFun (ContMDiffSection.coe_smul_of_normedAlgebra z s.1) x, Pi.smul_apply, smul_comm]
  invFun s := ⟨koszulGaugeTransform (-ħ) Φ s.1, mem_polarizedSections.mpr fun x v hv ↦ by
    have hint := koszulShiftedConnection_koszulGaugeTransform hcov ħ Φ
      (koszulGaugeTransform (-ħ) Φ s.1) x v
    rw [koszulGaugeTransform_neg_cancel ħ Φ s.1, mem_polarizedSections.mp s.2 x v hv] at hint
    exact (smul_eq_zero.mp hint.symm).resolve_left (Complex.exp_ne_zero _)⟩
  left_inv s := Subtype.ext (by simpa using koszulGaugeTransform_neg_cancel (-ħ) Φ s.1)
  right_inv s := Subtype.ext (koszulGaugeTransform_neg_cancel ħ Φ s.1)
end FlatnessAndGauge
end KoszulModifiedConnection

/-! ### Dissipative Blattner–Kostant–Sternberg (BKS) pairing -/

section DissipativeBKSPairing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Path integral `∫_γ β = ∫₀¹ β_{γ(t)}(γ'(t)) dt` along `γ : ℝ → M` (`sec7`). -/
def lineIntegralOneForm [IsManifold I 1 M] (β : SmoothForm I M ℝ 1) (γ : ℝ → M) : ℝ :=
  ∫ t in (0 : ℝ)..1, β.1 (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t (show TangentSpace 𝓘(ℝ, ℝ) t from (1 : ℝ))]
theorem lineIntegralOneForm_def [IsManifold I 1 M] (β : SmoothForm I M ℝ 1) (γ : ℝ → M) :
    lineIntegralOneForm β γ = ∫ t in (0 : ℝ)..1,
      β.1 (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t (show TangentSpace 𝓘(ℝ, ℝ) t from (1 : ℝ))] := by rfl

private theorem koszulOneForm_curve_ae_eq [IsManifold I 2 M] (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.uIcc 0 1)) :
    (fun t : ℝ ↦ (koszulOneForm Φ).1 (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t
        (show TangentSpace 𝓘(ℝ, ℝ) t from (1 : ℝ))]) =ᵐ[volume.restrict (Set.uIoc 0 1)]
      derivWithin (Φ ∘ γ) (Set.Icc 0 1) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t hne ht_ioc
  rw [Set.uIoc_of_le zero_le_one] at ht_ioc
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 hne⟩
  have hγt : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t := by
    rw [Set.uIcc_of_le zero_le_one] at hγ; exact hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  have hγd : MDiffAt γ t := hγt.mdifferentiableAt one_ne_zero
  have hΦd : MDiffAt Φ (γ t) := (Φ.contMDiff (γ t)).mdifferentiableAt (by simp)
  have hcd := mdifferentiableAt_iff_differentiableAt.mp (hΦd.comp t hγd)
  let e₁ : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
  rw [koszulOneForm_apply, ← mvfderiv_comp_apply t hΦd hγd e₁,
    mvfderiv_eq_fderiv_apply (Φ ∘ γ) t e₁]
  change fderiv ℝ (Φ ∘ γ) t (1 : ℝ) = derivWithin (Φ ∘ γ) (Set.Icc 0 1) t
  rw [hcd.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    ← hcd.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t (Ioo_subset_Icc_self ht))]

private theorem contDiffOn_comp_curve (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.uIcc 0 1)) :
    ContDiffOn ℝ 1 (Φ ∘ γ) (Set.Icc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one] at hγ
  exact contMDiffOn_iff_contDiffOn.mp ((Φ.contMDiff.of_le (m := 1) (by simp)).comp_contMDiffOn hγ)

/-- Interval integrability of `koszulOneForm Φ` along any `C¹` curve on `[0, 1]`. -/
theorem intervalIntegrable_koszulOneForm_along [IsManifold I 2 M] (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.uIcc 0 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (koszulOneForm Φ).1 (γ t)
      ![mfderiv 𝓘(ℝ, ℝ) I γ t (show TangentSpace 𝓘(ℝ, ℝ) t from (1 : ℝ))]) volume 0 1 :=
  (intervalIntegrable_congr_ae (koszulOneForm_curve_ae_eq Φ hγ)).mpr
    (((contDiffOn_comp_curve Φ hγ).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).intervalIntegrable_of_Icc zero_le_one)

/-- Fundamental theorem of calculus for `koszulOneForm Φ` along any `C¹` curve `γ` on `[0, 1]`. -/
theorem lineIntegralOneForm_koszulOneForm [IsManifold I 2 M] (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.uIcc 0 1)) :
    lineIntegralOneForm (koszulOneForm Φ) γ = Φ (γ 1) - Φ (γ 0) := by
  have hcomp := contDiffOn_comp_curve Φ hγ
  rw [lineIntegralOneForm_def,
    intervalIntegral.integral_congr_ae_restrict (koszulOneForm_curve_ae_eq Φ hγ)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcomp.continuousOn
    (fun t ht ↦ ?_) ((intervalIntegrable_congr_ae (koszulOneForm_curve_ae_eq Φ hγ)).mp
      (intervalIntegrable_koszulOneForm_along Φ hγ))
  have hd := (hcomp.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
  exact hd.hasDerivAt.congr_deriv (hd.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t (Ioo_subset_Icc_self ht))).symm

/-- Path independence of `lineIntegralOneForm (koszulOneForm Φ)` between fixed endpoints. -/
theorem lineIntegralOneForm_koszulOneForm_path_indep [IsManifold I 2 M] (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    {γ₁ γ₂ : ℝ → M} (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ₁ (Set.uIcc 0 1))
    (hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ₂ (Set.uIcc 0 1)) (h0 : γ₁ 0 = γ₂ 0) (h1 : γ₁ 1 = γ₂ 1) :
    lineIntegralOneForm (koszulOneForm Φ) γ₁ = lineIntegralOneForm (koszulOneForm Φ) γ₂ := by
  rw [lineIntegralOneForm_koszulOneForm Φ hγ₁, lineIntegralOneForm_koszulOneForm Φ hγ₂, h0, h1]

/-- Strict positivity of the thermodynamic BKS transition weight `exp(-(1 / ħ) ∫_{γ_z} β)`. -/
theorem bksTransitionWeight_pos [IsManifold I 1 M] (ħ : ℝ) (β : SmoothForm I M ℝ 1)
    (γ : M → ℝ → M) (z : M) : 0 < Real.exp (-(1 / ħ) * lineIntegralOneForm β (γ z)) :=
  Real.exp_pos _

section BKSPairing
variable [MeasurableSpace M] {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)]

section LevelOne
variable [IsManifold I 1 M]

/-- Lebesgue integrability guard for the dissipative BKS pairing (`sec7`). -/
def IsBKSIntegrable (μ : Measure M) (ħ : ℝ) (β : SmoothForm I M ℝ 1) (γ : M → ℝ → M)
    (s₁ s₂ : Π x : M, V x) : Prop :=
  Integrable (fun z : M ↦ (Real.exp (-(1 / ħ) * lineIntegralOneForm β (γ z)) : ℂ) *
    @inner ℂ (V z) _ (s₁ z) (s₂ z)) μ
theorem isBKSIntegrable_def (μ : Measure M) (ħ : ℝ) (β : SmoothForm I M ℝ 1) (γ : M → ℝ → M)
    (s₁ s₂ : Π x : M, V x) : IsBKSIntegrable μ ħ β γ s₁ s₂ = Integrable
      (fun z : M ↦ (Real.exp (-(1 / ħ) * lineIntegralOneForm β (γ z)) : ℂ) *
        @inner ℂ (V z) _ (s₁ z) (s₂ z)) μ := by rfl
@[simp] theorem isBKSIntegrable_iff {μ : Measure M} {ħ : ℝ} {β : SmoothForm I M ℝ 1}
    {γ : M → ℝ → M} {s₁ s₂ : Π x : M, V x} : IsBKSIntegrable μ ħ β γ s₁ s₂ ↔ Integrable
      (fun z : M ↦ (Real.exp (-(1 / ħ) * lineIntegralOneForm β (γ z)) : ℂ) *
        @inner ℂ (V z) _ (s₁ z) (s₂ z)) μ := by rw [isBKSIntegrable_def]

/-- Dissipative BKS pairing `∫_M exp(-(1/ħ) ∫_{γ_z} β) (s₁(z), s₂(z)) dμ(z)` (`sec7`). -/
def dissipativeBKSPairing (μ : Measure M) (ħ : ℝ) (β : SmoothForm I M ℝ 1) (γ : M → ℝ → M)
    (s₁ s₂ : Π x : M, V x) : ℂ :=
  ∫ z : M, (Real.exp (-(1 / ħ) * lineIntegralOneForm β (γ z)) : ℂ) *
    @inner ℂ (V z) _ (s₁ z) (s₂ z) ∂μ
theorem dissipativeBKSPairing_def (μ : Measure M) (ħ : ℝ) (β : SmoothForm I M ℝ 1)
    (γ : M → ℝ → M) (s₁ s₂ : Π x : M, V x) : dissipativeBKSPairing μ ħ β γ s₁ s₂ =
      ∫ z : M, (Real.exp (-(1 / ħ) * lineIntegralOneForm β (γ z)) : ℂ) *
        @inner ℂ (V z) _ (s₁ z) (s₂ z) ∂μ := by rfl

section Sesquilinear
variable {μ : Measure M} {ħ : ℝ} {β : SmoothForm I M ℝ 1} {γ : M → ℝ → M}

/-- Additivity of `dissipativeBKSPairing` in its first wavefunction argument. -/
theorem dissipativeBKSPairing_add_left {s₁ s₁' s₂ : Π x : M, V x}
    (h₁ : IsBKSIntegrable μ ħ β γ s₁ s₂) (h₁' : IsBKSIntegrable μ ħ β γ s₁' s₂) :
    dissipativeBKSPairing μ ħ β γ (fun z ↦ s₁ z + s₁' z) s₂ =
      dissipativeBKSPairing μ ħ β γ s₁ s₂ + dissipativeBKSPairing μ ħ β γ s₁' s₂ := by
  simp only [dissipativeBKSPairing_def, ← integral_add h₁ h₁']
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [inner_add_left, mul_add])

/-- Additivity of `dissipativeBKSPairing` in its second wavefunction argument. -/
theorem dissipativeBKSPairing_add_right {s₁ s₂ s₂' : Π x : M, V x}
    (h₂ : IsBKSIntegrable μ ħ β γ s₁ s₂) (h₂' : IsBKSIntegrable μ ħ β γ s₁ s₂') :
    dissipativeBKSPairing μ ħ β γ s₁ (fun z ↦ s₂ z + s₂' z) =
      dissipativeBKSPairing μ ħ β γ s₁ s₂ + dissipativeBKSPairing μ ħ β γ s₁ s₂' := by
  simp only [dissipativeBKSPairing_def, ← integral_add h₂ h₂']
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [inner_add_right, mul_add])

/-- Conjugate-linearity of `dissipativeBKSPairing` in its first wavefunction argument. -/
theorem dissipativeBKSPairing_smul_left (μ : Measure M) (ħ : ℝ) (β : SmoothForm I M ℝ 1)
    (γ : M → ℝ → M) (c : ℂ) (s₁ s₂ : Π x : M, V x) :
    dissipativeBKSPairing μ ħ β γ (fun z ↦ c • s₁ z) s₂ =
      starRingEnd ℂ c * dissipativeBKSPairing μ ħ β γ s₁ s₂ := by
  simp only [dissipativeBKSPairing_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [inner_smul_left]; ring)

/-- Complex-linearity of `dissipativeBKSPairing` in its second wavefunction argument. -/
theorem dissipativeBKSPairing_smul_right (μ : Measure M) (ħ : ℝ) (β : SmoothForm I M ℝ 1)
    (γ : M → ℝ → M) (c : ℂ) (s₁ s₂ : Π x : M, V x) :
    dissipativeBKSPairing μ ħ β γ s₁ (fun z ↦ c • s₂ z) =
      c * dissipativeBKSPairing μ ħ β γ s₁ s₂ := by
  simp only [dissipativeBKSPairing_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [inner_smul_right]; ring)

/-- Hermitian conjugate symmetry of `dissipativeBKSPairing` for a fixed path family `γ`. -/
theorem dissipativeBKSPairing_conj_symm (μ : Measure M) (ħ : ℝ) (β : SmoothForm I M ℝ 1)
    (γ : M → ℝ → M) (s₁ s₂ : Π x : M, V x) :
    starRingEnd ℂ (dissipativeBKSPairing μ ħ β γ s₁ s₂) =
      dissipativeBKSPairing μ ħ β γ s₂ s₁ := by
  simp only [dissipativeBKSPairing_def, ← integral_conj]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [map_mul, Complex.conj_ofReal, inner_conj_symm])
end Sesquilinear
end LevelOne

/-- Exact Koszul path-difference reduction of `dissipativeBKSPairing` (`sec7`). -/
theorem dissipativeBKSPairing_koszulOneForm [IsManifold I 2 M] (μ : Measure M) (ħ : ℝ)
    (Φ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {γ : M → ℝ → M}
    (hγ : ∀ z : M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (γ z) (Set.uIcc 0 1)) (s₁ s₂ : Π x : M, V x) :
    dissipativeBKSPairing μ ħ (koszulOneForm Φ) γ s₁ s₂ =
      ∫ z : M, (Real.exp (-(Φ (γ z 1) - Φ (γ z 0)) / ħ) : ℂ) *
        @inner ℂ (V z) _ (s₁ z) (s₂ z) ∂μ := by
  rw [dissipativeBKSPairing_def]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [lineIntegralOneForm_koszulOneForm Φ (hγ z)]; congr 3; ring)
end BKSPairing
end DissipativeBKSPairing

/-! ### Combined theorem (`\label{thm:kostant_bilagrangian}`) and intended-domain non-vacuity -/

section MainTheoremAndWitness

/-- **Kostant Geometric Quantization with Bi-Lagrangian Structures**
(`thm:kostant_bilagrangian`). -/
theorem kostant_biLagrangian_quantization
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [MeasurableSpace M] [IsManifold I 1 M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Nontrivial (V x)] [FiberBundle F V]
    [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
    {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M] {k₁ k₂ : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F₁ : Foliation I n₁ M k₁}
    {F₂ : Foliation I n₂ M k₂} (hbi : IsBiLagrangian hσ F₁ F₂)
    {cov : _root_.CovariantDerivative I F V}
    [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {ħ : ℝ} (hħ : ħ ≠ 0)
    (hcov : IsPrequantumConnection cov σ (1 / ħ)) (hHerm : IsHermitianCompatible cov)
    (β : SmoothForm I M ℝ 1) :
    let hcovC := (isPrequantumConnection_iff.mp hcov).1
    (IsLibermannFoliation hσ F₁ ∧ IsLibermannFoliation hσ F₂) ∧
    (IsRealPolarization hσ F₁ ∧ IsRealPolarization hσ F₂) ∧
    (∀ x : M, IsCompl (complexifyDistribution F₁.distribution x)
        (complexifyDistribution F₂.distribution x) ∧
      2 * Module.finrank ℂ (complexifyDistribution F₁.distribution x) = Module.finrank ℝ E ∧
      2 * Module.finrank ℂ (complexifyDistribution F₂.distribution x) = Module.finrank ℝ E) ∧
    (∀ s : ContMDiffSection I F ∞ V,
      (s ∈ kostantStateSpace₁ cov hcovC F₁ ↔ ∀ (x : M) (w : ℂ ⊗[ℝ] TangentSpace I x),
        w ∈ complexifyDistribution F₁.distribution x →
          complexifiedCovariantDerivative cov s x w = 0) ∧
      (s ∈ kostantStateSpace₂ cov hcovC F₂ ↔ ∀ (x : M) (w : ℂ ⊗[ℝ] TangentSpace I x),
        w ∈ complexifyDistribution F₂.distribution x →
          complexifiedCovariantDerivative cov s x w = 0)) ∧
    (IsComplexCovariantDerivative (koszulShiftedConnection cov ħ β) ∧
      IsHermitianCompatible (koszulShiftedConnection cov ħ β)) ∧
    ((IsLeafwiseFlatAlong (koszulShiftedConnection cov ħ β) F₁.distribution ↔
        ∀ (x : M) (v w : TangentSpace I x), v ∈ F₁.distribution x → w ∈ F₁.distribution x →
          SmoothBundleForm.eval₂ (mextDerivₗ I 1 β) x v w = 0) ∧
      (IsLeafwiseFlatAlong (koszulShiftedConnection cov ħ β) F₂.distribution ↔
        ∀ (x : M) (v w : TangentSpace I x), v ∈ F₂.distribution x → w ∈ F₂.distribution x →
          SmoothBundleForm.eval₂ (mextDerivₗ I 1 β) x v w = 0)) ∧
    (∀ (μ : Measure M) (γ : M → ℝ → M)
        (s₁ : kostantStateSpace₁ cov hcovC F₁) (s₂ : kostantStateSpace₂ cov hcovC F₂),
      (∀ z : M, 0 < Real.exp (-(1 / ħ) * lineIntegralOneForm β (γ z))) ∧
        starRingEnd ℂ (dissipativeBKSPairing μ ħ β γ s₁.1 s₂.1) =
          dissipativeBKSPairing μ ħ β γ s₂.1 s₁.1) := by
  intro hcovC; have hP₁ := biLagrangian_isRealPolarization₁ hbi
  have hP₂ := biLagrangian_isRealPolarization₂ hbi
  exact ⟨⟨hbi.isLibermannFoliation₁, hbi.isLibermannFoliation₂⟩, ⟨hP₁, hP₂⟩,
    fun x ↦ ⟨IsRealPolarization.isCompl_complexifyDistribution hbi x,
      hP₁.two_mul_finrank_complexifyDistribution x, hP₂.two_mul_finrank_complexifyDistribution x⟩,
    fun _ ↦ ⟨mem_kostantStateSpace₁_iff_complexified, mem_kostantStateSpace₂_iff_complexified⟩,
    ⟨isComplexCovariantDerivative_koszulShiftedConnection hcovC ħ β,
      isHermitianCompatible_koszulShiftedConnection hHerm ħ β⟩,
    ⟨isLeafwiseFlatAlong_koszulShiftedConnection_iff
        ((isBiLagrangian_iff hσ F₁ F₂).mp hbi).1 hħ hcov β,
      isLeafwiseFlatAlong_koszulShiftedConnection_iff
        ((isBiLagrangian_iff hσ F₁ F₂).mp hbi).2.1 hħ hcov β⟩,
    fun μ γ s₁ s₂ ↦ ⟨bksTransitionWeight_pos ħ β γ,
      dissipativeBKSPairing_conj_symm μ ħ β γ s₁.1 s₂.1⟩⟩

/-- Smooth Gaussian horizontal Kostant state `s₁(x, y) = exp(-i x y) exp(-y² / 2)` on `ℝ × ℝ`. -/
def darbouxHorizontalGaussianState : ContMDiffSection 𝓘(ℝ, ℝ × ℝ) ℂ ∞ (Trivial (ℝ × ℝ) ℂ) :=
  darbouxHorizontalWavefunction <|
    mkTrivialSection (fun y : ℝ ↦ (Real.exp (-(1 / 2) * y ^ 2) : ℂ))
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow 2)).exp)
@[simp] theorem darbouxHorizontalGaussianState_apply (p : ℝ × ℝ) :
    darbouxHorizontalGaussianState p =
      Complex.exp (-I * (p.1 : ℂ) * (p.2 : ℂ)) * (Real.exp (-(1 / 2) * p.2 ^ 2) : ℂ) := by rfl

/-- Smooth Gaussian vertical Kostant state `s₂(x, y) = exp(-x² / 2)` on `ℝ × ℝ`. -/
def darbouxVerticalGaussianState : ContMDiffSection 𝓘(ℝ, ℝ × ℝ) ℂ ∞ (Trivial (ℝ × ℝ) ℂ) :=
  darbouxVerticalWavefunction <| mkTrivialSection (fun x : ℝ ↦ (Real.exp (-(1 / 2) * x ^ 2) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow 2)).exp)
@[simp] theorem darbouxVerticalGaussianState_apply (p : ℝ × ℝ) :
    darbouxVerticalGaussianState p = (Real.exp (-(1 / 2) * p.1 ^ 2) : ℂ) := by rfl

/-- Smooth strictly convex quadratic Koszul potential `Φ(x, y) = (5 / 2)(x² + y²)` on `ℝ × ℝ`. -/
def darbouxKoszulPotential : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun p : ℝ × ℝ ↦ (5 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2),
    (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).contMDiff⟩
@[simp] theorem darbouxKoszulPotential_apply (p : ℝ × ℝ) :
    darbouxKoszulPotential p = (5 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by rfl

/-- Smooth transversal dissipative path `γ_p(t) = (t p₁, t p₂)` on `ℝ × ℝ`. -/
def darbouxDissipativePath (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (t * p.1, t * p.2)

private theorem darboux_bks_integrand_eq (p : ℝ × ℝ) :
    (Real.exp (-(1 / (1 : ℝ)) * lineIntegralOneForm (koszulOneForm darbouxKoszulPotential)
        (darbouxDissipativePath p)) : ℂ) *
      @inner ℂ (Trivial (ℝ × ℝ) ℂ p) _
        (darbouxHorizontalGaussianState p) (darbouxVerticalGaussianState p) =
      Complex.exp (((p.1 * p.2 : ℝ) : ℂ) * I) *
        ((Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2) : ℝ) : ℂ) := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (darbouxDissipativePath p) (Set.uIcc 0 1) :=
    (((contDiff_id.mul contDiff_const).prodMk
      (contDiff_id.mul contDiff_const)).contMDiff (n := 1)).contMDiffOn
  rw [lineIntegralOneForm_koszulOneForm darbouxKoszulPotential hγ]
  simp only [darbouxDissipativePath, darbouxKoszulPotential_apply,
    darbouxHorizontalGaussianState_apply, darbouxVerticalGaussianState_apply, one_mul, zero_mul]
  change (Real.exp _ : ℂ) * ((Real.exp (-(1 / 2) * p.1 ^ 2) : ℂ) * starRingEnd ℂ
    (Complex.exp (-I * (p.1 : ℂ) * (p.2 : ℂ)) * (Real.exp (-(1 / 2) * p.2 ^ 2) : ℂ))) = _
  have hre : Real.exp (-(1 / 1) * ((5 / 2) * (p.1 ^ 2 + p.2 ^ 2) - (5 / 2) * (0 ^ 2 + 0 ^ 2))) *
      Real.exp (-(1 / 2) * p.1 ^ 2) * Real.exp (-(1 / 2) * p.2 ^ 2) =
      Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, neg_neg,
    show I * (p.1 : ℂ) * (p.2 : ℂ) = ((p.1 * p.2 : ℝ) : ℂ) * I by push_cast; ring]
  calc _ = Complex.exp (((p.1 * p.2 : ℝ) : ℂ) * I) *
          ((Real.exp (-(1 / 1) * ((5 / 2) * (p.1 ^ 2 + p.2 ^ 2) - (5 / 2) * (0 ^ 2 + 0 ^ 2))) *
            Real.exp (-(1 / 2) * p.1 ^ 2) * Real.exp (-(1 / 2) * p.2 ^ 2) : ℝ) : ℂ) := by
          push_cast; ring
    _ = _ := by rw [hre]

/-- **Joint non-vacuity witness on `(ℝ × ℝ, stdSymplecticForm.constSmooth, volume)`**: all
hypotheses of `kostant_biLagrangian_quantization` hold at `ħ = 1` with nonzero Gaussian polarized
states `s₁ ∈ ℋ_{𝒫₁}`, `s₂ ∈ ℋ_{𝒫₂}` whose Koszul BKS pairing is integrable and nonzero. -/
theorem darbouxKostantQuantization_nonvacuous :
    let hpre : IsPrequantumConnection darbouxPrequantumConnection
        (stdSymplecticForm (V := ℝ)).constSmooth (1 / (1 : ℝ)) := by
      simpa using isPrequantumConnection_darbouxPrequantumConnection
    let hcovC := (isPrequantumConnection_iff.mp hpre).1
    IsLeafwiseFlatAlong (koszulShiftedConnection darbouxPrequantumConnection 1
        (koszulOneForm darbouxKoszulPotential)) horizontalProdFoliation.distribution ∧
    IsLeafwiseFlatAlong (koszulShiftedConnection darbouxPrequantumConnection 1
        (koszulOneForm darbouxKoszulPotential)) darbouxVerticalFoliation.distribution ∧
    darbouxHorizontalGaussianState ∈
      kostantStateSpace₁ darbouxPrequantumConnection hcovC horizontalProdFoliation ∧
    darbouxVerticalGaussianState ∈
      kostantStateSpace₂ darbouxPrequantumConnection hcovC darbouxVerticalFoliation ∧
    darbouxHorizontalGaussianState ≠ 0 ∧ darbouxVerticalGaussianState ≠ 0 ∧
    IsBKSIntegrable (V := Trivial (ℝ × ℝ) ℂ) volume 1 (koszulOneForm darbouxKoszulPotential)
      darbouxDissipativePath darbouxHorizontalGaussianState darbouxVerticalGaussianState ∧
    dissipativeBKSPairing (V := Trivial (ℝ × ℝ) ℂ) volume 1 (koszulOneForm darbouxKoszulPotential)
      darbouxDissipativePath darbouxHorizontalGaussianState darbouxVerticalGaussianState ≠ 0 := by
  let _ := contMDiffCovariantDerivative_darbouxPrequantumConnection
  have hpre : IsPrequantumConnection darbouxPrequantumConnection
      (stdSymplecticForm (V := ℝ)).constSmooth (1 / (1 : ℝ)) := by
    simpa using isPrequantumConnection_darbouxPrequantumConnection
  have hmain := kostant_biLagrangian_quantization isBiLagrangian_darboux one_ne_zero hpre
    isHermitianCompatible_darbouxPrequantumConnection (koszulOneForm darbouxKoszulPotential)
  have hg3 : Integrable (fun x : ℝ ↦ Real.exp (-3 * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hg1 : Integrable (fun x : ℝ ↦ Real.exp (-1 * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hprod3 : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2))
      volume := hg3.mul_prod hg3
  let w : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (((p.1 * p.2 : ℝ) : ℂ) * I) *
    ((Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2) : ℝ) : ℂ)
  have hw_cont : Continuous w :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_fst.mul continuous_snd)).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.pow 2))).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2)))))
  have hw_int : Integrable w volume :=
    hprod3.mono' hw_cont.aestronglyMeasurable (.of_forall fun p ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le])
  have hw_re (p : ℝ × ℝ) : (w p).re =
      Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2) * Real.cos (p.1 * p.2) := by
    dsimp only [w]; rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  have hbks_ne : dissipativeBKSPairing (V := Trivial (ℝ × ℝ) ℂ) volume 1
      (koszulOneForm darbouxKoszulPotential) darbouxDissipativePath
      darbouxHorizontalGaussianState darbouxVerticalGaussianState ≠ 0 := fun hzero ↦ by
    have hre0 : (∫ p : ℝ × ℝ, Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2) *
        Real.cos (p.1 * p.2)) = 0 := by
      have h1 : (∫ p : ℝ × ℝ, w p).re = 0 := by
        rw [← integral_congr_ae (.of_forall darboux_bks_integrand_eq),
          ← dissipativeBKSPairing_def, hzero, Complex.zero_re]
      rw [← h1, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hw_int]
      exact integral_congr_ae (.of_forall fun p ↦ (hw_re p).symm)
    have hprod1 : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-1 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2))
        volume := hg1.mul_prod hg1
    have hsq (u : ℝ) : u ^ 2 * Real.exp (-3 * u ^ 2) ≤ (1 / 2) * Real.exp (-1 * u ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (2 * u ^ 2)))
        (Real.exp_pos (-3 * u ^ 2)).le
      rw [← Real.exp_add, show 2 * u ^ 2 + -3 * u ^ 2 = -1 * u ^ 2 by ring] at hmul; linarith
    have hcos_int : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2) * Real.cos (p.1 * p.2)) volume :=
      (Complex.reCLM.integrable_comp hw_int).congr (.of_forall hw_re)
    have hint : (∫ p : ℝ × ℝ, Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2) -
          (1 / 8 : ℝ) * (Real.exp (-1 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2))) ≤
        ∫ p : ℝ × ℝ, Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2) *
          Real.cos (p.1 * p.2) := by
      refine integral_mono (hprod3.sub (hprod1.const_mul (1 / 8))) hcos_int fun p ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := p.1 * p.2))
        (mul_pos (Real.exp_pos (-3 * p.1 ^ 2)) (Real.exp_pos (-3 * p.2 ^ 2))).le
      have h2 := mul_le_mul (hsq p.1) (hsq p.2)
        (mul_nonneg (sq_nonneg p.2) (Real.exp_pos _).le)
        (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      linarith [show Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2) *
            (1 - (p.1 * p.2) ^ 2 / 2) =
          Real.exp (-3 * p.1 ^ 2) * Real.exp (-3 * p.2 ^ 2) -
            (1 / 2) * ((p.1 ^ 2 * Real.exp (-3 * p.1 ^ 2)) *
              (p.2 ^ 2 * Real.exp (-3 * p.2 ^ 2))) by ring,
        show (1 / 2 : ℝ) * Real.exp (-1 * p.1 ^ 2) * ((1 / 2 : ℝ) * Real.exp (-1 * p.2 ^ 2)) =
          (1 / 4 : ℝ) * (Real.exp (-1 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2)) by ring]
    rw [integral_sub hprod3 (hprod1.const_mul (1 / 8)), integral_const_mul, hre0] at hint
    have hgauss (c : ℝ) (hc : 0 ≤ c) :
        ∫ p : ℝ × ℝ, Real.exp (-c * p.1 ^ 2) * Real.exp (-c * p.2 ^ 2) = Real.pi / c :=
      (integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) (fun y : ℝ ↦ Real.exp (-c * y ^ 2))).trans
        (by rw [integral_gaussian, ← sq, Real.sq_sqrt (div_nonneg Real.pi_pos.le hc)])
    rw [hgauss 3 (by norm_num), hgauss 1 (by norm_num), div_one] at hint; linarith [Real.pi_pos]
  exact ⟨(hmain.2.2.2.2.2.1.1).mpr fun x v w _ _ ↦ by
      rw [mextDerivₗ_koszulOneForm, SmoothBundleForm.eval₂_apply]; simp,
    (hmain.2.2.2.2.2.1.2).mpr fun x v w _ _ ↦ by
      rw [mextDerivₗ_koszulOneForm, SmoothBundleForm.eval₂_apply]; simp,
    (mem_kostantStateSpace₁_darboux_iff _).mpr fun _ _ ↦ by simp,
    (mem_kostantStateSpace₂_darboux_iff _).mpr fun _ _ ↦ by simp,
    fun h0 ↦ by simpa using congrFun (congrArg DFunLike.coe h0) (0, 0),
    fun h0 ↦ by simpa using congrFun (congrArg DFunLike.coe h0) (0, 0),
    isBKSIntegrable_iff.mpr (hw_int.congr (.of_forall fun p ↦ (darboux_bks_integrand_eq p).symm)),
    hbks_ne⟩

end MainTheoremAndWitness
end Papers.arxiv_2609_30976
