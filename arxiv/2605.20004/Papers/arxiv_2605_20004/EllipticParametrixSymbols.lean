module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20004.GreenOperators
public import Papers.arxiv_2605_20004.InteriorSymbolCalculus
public import TauCeti.Analysis.Pseudodifferential.Quantization

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Pseudodifferential.DifferentialSymbol
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Divergence-Schrödinger Differential Symbols and Complexified PDE Inverse

Conductivity test-function PDE identity `conductivityGreen_testFunction`, smooth compactly
perturbed global coefficient extensions `smoothExtPotential` and `smoothExtConductivity`, the
second-order differential symbol `divSchrodDiffSymbol`, Schwartz action `divSchrodApplySchwartz`,
and $H^0$ complexified PDE left-inverse identities on compactly supported Schwartz functions inside
$\Omega$ in Lean with standard axioms for Cătălin I. Cârstea, *"A note on several inverse problems
with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `conductivityTestForcing`, `conductivityGreen_testFunction`: $L^2(\Omega)$ representation of
  $-\nabla\cdot(\gamma\nabla\varphi)$ and its inversion by `SmoothPosConductivity.greenOp`.
* `smoothExtPotential`, `smoothExtConductivity`, `divSchrodDiffSymbol`, `divSchrodApplySchwartz`:
  smooth global coefficient extensions and differential symbol/operator of
  $-\nabla\cdot(\gamma_{\mathrm{ext}}\nabla) + q_{\mathrm{ext}}$.
* `extendComplexOp_schrodingerGreen_divSchrodDiff`,
  `extendComplexOp_conductivityGreen_divSchrodDiff`: $H^0$ complexified PDE left-inverse relations
  for compactly supported Schwartz functions inside $\Omega$.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: elliptic differential
  operators $-\Delta + q$ and $-\nabla\cdot(\gamma\nabla)$ acting as left inverses on compactly
  supported interior Schwartz functions.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory
open Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform Gradient
open scoped InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace SchwartzMap

/-! ### 1. Conductivity Test-Function Identity, Smooth Extensions, and PDE Inverse -/

section ConductivityTestAndExtensions

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

private lemma inner_eVec_right {n : ℕ} (ξ : CoordinateSpace n) (j : Fin n) :
    ⟪ξ, eVec j⟫_ℝ = ξ j := by
  simp [EuclideanSpace.inner_single_right]

private lemma inner_eVec_eVec {n : ℕ} (i j : Fin n) :
    ⟪eVec i, eVec j⟫_ℝ = if i = j then (1 : ℝ) else 0 := by
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

private lemma sum_inner_eVec_sq {n : ℕ} (ξ : CoordinateSpace n) :
    ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner ξ ξ
  simp only [EuclideanSpace.basisFun_apply] at h
  calc ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ ^ 2
      = ∑ j : Fin n, ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ *
          ⟪EuclideanSpace.single j (1 : ℝ), ξ⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (EuclideanSpace.single j 1) ξ, sq]
    _ = ⟪ξ, ξ⟫_ℝ := h
    _ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ

private lemma inner_gradient_eq_lineDeriv {n : ℕ} {f : CoordinateSpace n → ℝ}
    {x : CoordinateSpace n} (hf : DifferentiableAt ℝ f x) (v : CoordinateSpace n) :
    ⟪∇ f x, v⟫_ℝ = lineDeriv ℝ f x v := by
  rw [inner_gradient_left, hf.lineDeriv_eq_fderiv]

private lemma testMulDeriv {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (γ : SmoothPosConductivity Ω) (φ : 𝓓(Ω, ℝ)) (j : Fin n) :
    ∃ ψ : 𝓓(Ω, ℝ), ⇑ψ = fun x ↦ γ.eval x * lineDeriv ℝ (φ : CoordinateSpace n → ℝ) x (eVec j) :=
  (TestFunction.exists_coe_eq_smul_of_contDiffOn γ.contDiffOn_eval (∂_{eVec j} φ)).imp
    fun ψ hψ ↦ hψ.trans <| funext fun x ↦ by
      simp only [smul_eq_mul, TestFunction.lineDerivOp_apply]

/-- Canonical $L^2(\Omega)$ element representing $-\nabla\cdot(\gamma\nabla\varphi)$ for
`φ : 𝓓(Ω, ℝ)`. -/
def conductivityTestForcing {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (γ : SmoothPosConductivity Ω) (φ : 𝓓(Ω, ℝ)) : L2Space Ω :=
  testFunctionLp (mu := volume) 2
    (-(∑ j : Fin n, ∂_{eVec j} (testMulDeriv γ φ j).choose))

private lemma testFunction_coe_sum {n : ℕ} {Ω : Opens (CoordinateSpace n)} {ι : Type*}
    (s : Finset ι) (f : ι → 𝓓(Ω, ℝ)) (x : CoordinateSpace n) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

theorem conductivityTestForcing_apply_ae {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (γ : SmoothPosConductivity Ω) (φ : 𝓓(Ω, ℝ)) :
    (conductivityTestForcing γ φ : CoordinateSpace n → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ -∑ j : Fin n, lineDeriv ℝ
        (fun y ↦ γ.eval y * lineDeriv ℝ (φ : CoordinateSpace n → ℝ) y (eVec j)) x (eVec j) := by
  refine (testFunctionLp_apply_ae (mu := volume) 2
    (-(∑ j : Fin n, ∂_{eVec j} (testMulDeriv γ φ j).choose))).mono fun x hx ↦ ?_
  change (testFunctionLp (mu := volume) 2
    (-(∑ j : Fin n, ∂_{eVec j} (testMulDeriv γ φ j).choose)) : CoordinateSpace n → ℝ) x = _
  rw [hx, neg_apply, testFunction_coe_sum]
  simp only [TestFunction.lineDerivOp_apply, (testMulDeriv γ φ _).choose_spec]

/-- On a bounded open set `Ω`, `γ.greenOp hΩ` sends `conductivityTestForcing γ φ` back to
`testFunctionLp 2 φ`. -/
theorem conductivityGreen_testFunction {n : ℕ} [NeZero n] {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (γ : SmoothPosConductivity Ω)
    (φ : 𝓓(Ω, ℝ)) :
    γ.greenOp hΩ (conductivityTestForcing γ φ) = testFunctionLp (mu := volume) 2 φ := by
  let hγ := γ.memLp_top_eval_of_isBounded hΩ volume
  let hγ_pos : ∃ c₀ > (0 : ℝ), ∀ᵐ x ∂volume.restrict (Ω : Set (CoordinateSpace n)),
      c₀ ≤ γ.eval x :=
    ⟨γ.exists_pos_lower.choose, γ.exists_pos_lower.choose_spec.1, γ.ae_lower_eval volume⟩
  let u : W1p0 volume Ω 2 :=
    ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hu_sol : IsWeakSolutionDirichlet (fun x ↦ γ.eval x • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
      (conductivityTestForcing γ φ) u := by
    rw [isWeakSolutionDirichlet_iff]
    intro v
    let μΩ := volume.restrict (Ω : Set (CoordinateSpace n))
    have : IsFiniteMeasure μΩ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
    let ψ := fun j : Fin n ↦ (testMulDeriv γ φ j).choose
    have hgrad_ibp : ∀ j : Fin n,
        ∫ x in (Ω : Set (CoordinateSpace n)),
            γ.eval x * lineDeriv ℝ (φ : CoordinateSpace n → ℝ) x (eVec j) *
              ⟪W1p.gradient (v : W1p volume Ω 2) x, eVec j⟫_ℝ =
          -∫ x in (Ω : Set (CoordinateSpace n)),
              lineDeriv ℝ (ψ j : CoordinateSpace n → ℝ) x (eVec j) *
                W1p.value (v : W1p volume Ω 2) x := fun j ↦ by
      have hw : HasWeakLineDerivOn volume Ω (W1p.value (v : W1p volume Ω 2))
          (fun x ↦ ⟪W1p.gradient (v : W1p volume Ω 2) x, eVec j⟫_ℝ) (eVec j) :=
        (hasWeakFDerivOn_iff.mp (W1p.hasWeakFDerivOn (v : W1p volume Ω 2)) (eVec j)).congr_ae_deriv
          (.of_forall fun _ ↦ rfl)
      have hibp := hw.integral_lineDeriv_smul_eq_neg_integral_smul (ψ j)
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (ψ j) (eVec j) (μ := volume),
        ← setIntegral_smul_eq_integral_smul (ψ j) (μ := volume)] at hibp
      have hlhs : ∫ x in (Ω : Set (CoordinateSpace n)), (ψ j : CoordinateSpace n → ℝ) x •
            ⟪W1p.gradient (v : W1p volume Ω 2) x, eVec j⟫_ℝ =
          ∫ x in (Ω : Set (CoordinateSpace n)),
            γ.eval x * lineDeriv ℝ (φ : CoordinateSpace n → ℝ) x (eVec j) *
              ⟪W1p.gradient (v : W1p volume Ω 2) x, eVec j⟫_ℝ := by
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
        simp [ψ, (testMulDeriv γ φ j).choose_spec, smul_eq_mul]
      have hmul_eq : ∫ x in (Ω : Set (CoordinateSpace n)),
            lineDeriv ℝ (ψ j : CoordinateSpace n → ℝ) x (eVec j) *
              W1p.value (v : W1p volume Ω 2) x =
          ∫ x in (Ω : Set (CoordinateSpace n)),
            lineDeriv ℝ (ψ j : CoordinateSpace n → ℝ) x (eVec j) •
              W1p.value (v : W1p volume Ω 2) x :=
        setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by simp [smul_eq_mul]
      rw [← hlhs, hmul_eq, hibp, neg_neg]
    have hterm_int : ∀ j : Fin n, Integrable (fun x ↦
        γ.eval x * lineDeriv ℝ (φ : CoordinateSpace n → ℝ) x (eVec j) *
          ⟪W1p.gradient (v : W1p volume Ω 2) x, eVec j⟫_ℝ) μΩ := fun j ↦ by
      have hψ_int := (Lp.memLp (testFunctionLp (mu := volume) 2 (ψ j))).norm.integrable_mul
        (Lp.memLp (W1p.gradient (v : W1p volume Ω 2))).norm
      refine hψ_int.mono'
        (((ψ j).contDiff.continuous.aestronglyMeasurable.congr
          (.of_forall fun x ↦ congrFun (testMulDeriv γ φ j).choose_spec x)).mul
          ((Lp.aestronglyMeasurable (W1p.gradient (v : W1p volume Ω 2))).inner
            aestronglyMeasurable_const)) ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 (ψ j)] with x hx
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
        show ‖γ.eval x * lineDeriv ℝ (φ : CoordinateSpace n → ℝ) x (eVec j)‖ =
          ‖(testFunctionLp (mu := volume) 2 (ψ j)) x‖ by
          rw [hx, ← congrFun (testMulDeriv γ φ j).choose_spec x]]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have he : ‖(eVec j : CoordinateSpace n)‖ = 1 := by simp
      simpa [he] using abs_real_inner_le_norm (W1p.gradient (v : W1p volume Ω 2) x) (eVec j)
    have hRHS_int : ∀ j : Fin n, Integrable (fun x ↦
        lineDeriv ℝ (ψ j : CoordinateSpace n → ℝ) x (eVec j) *
          W1p.value (v : W1p volume Ω 2) x) μΩ := fun j ↦ by
      have h1 := (Lp.memLp (testFunctionLp (mu := volume) 2 (∂_{eVec j} (ψ j)))).integrable_mul
        (Lp.memLp (W1p.value (v : W1p volume Ω 2)))
      refine h1.congr ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 (∂_{eVec j} (ψ j))] with x hx
      simp [hx, TestFunction.lineDerivOp_apply]
    have hL : ∫ x in (Ω : Set (CoordinateSpace n)),
          energyIntegrand (γ.eval x • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
            (jetField (u : W1p volume Ω 2) x) (jetField (v : W1p volume Ω 2) x) =
        ∑ j : Fin n, ∫ x in (Ω : Set (CoordinateSpace n)),
          γ.eval x * lineDeriv ℝ (φ : CoordinateSpace n → ℝ) x (eVec j) *
            ⟪W1p.gradient (v : W1p volume Ω 2) x, eVec j⟫_ℝ := by
      have hae : (fun x ↦ energyIntegrand (γ.eval x • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
            (jetField (u : W1p volume Ω 2) x) (jetField (v : W1p volume Ω 2) x)) =ᵐ[μΩ]
          fun x ↦ ∑ j : Fin n, γ.eval x * lineDeriv ℝ (φ : CoordinateSpace n → ℝ) x (eVec j) *
            ⟪W1p.gradient (v : W1p volume Ω 2) x, eVec j⟫_ℝ := by
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hgφ
        have hg_eq : W1p.gradient (u : W1p volume Ω 2) x = ∇ (φ : CoordinateSpace n → ℝ) x := by
          simpa only [u, W1p.gradient_ofTestFunctionₗ] using hgφ
        simp only [energyIntegrand_apply, jetField_apply, hg_eq, massForm_apply,
          matrixBilinearForm_apply, driftForm_apply, zero_mul, inner_zero_left, add_zero,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        have hdot : (W1p.gradient (v : W1p volume Ω 2) x).ofLp ⬝ᵥ
              (∇ (φ : CoordinateSpace n → ℝ) x).ofLp =
            ⟪∇ (φ : CoordinateSpace n → ℝ) x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hbas := (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner
          (∇ (φ : CoordinateSpace n → ℝ) x) (W1p.gradient (v : W1p volume Ω 2) x)
        have hinner : ⟪∇ (φ : CoordinateSpace n → ℝ) x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ =
            ∑ j : Fin n, lineDeriv ℝ (φ : CoordinateSpace n → ℝ) x (eVec j) *
              ⟪W1p.gradient (v : W1p volume Ω 2) x, eVec j⟫_ℝ := by
          rw [← hbas]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [EuclideanSpace.basisFun_apply,
            inner_gradient_eq_lineDeriv (φ.contDiff.differentiable (by simp) x) (eVec j),
            real_inner_comm (eVec j)]
        rw [hdot, hinner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [integral_congr_ae hae, integral_finsetSum _ fun j _ ↦ hterm_int j]
    have hR : ∫ x in (Ω : Set (CoordinateSpace n)),
          (conductivityTestForcing γ φ) x * W1p.value (v : W1p volume Ω 2) x =
        ∑ j : Fin n, -∫ x in (Ω : Set (CoordinateSpace n)),
          lineDeriv ℝ (ψ j : CoordinateSpace n → ℝ) x (eVec j) *
            W1p.value (v : W1p volume Ω 2) x := by
      have hae : (fun x ↦ (conductivityTestForcing γ φ) x * W1p.value (v : W1p volume Ω 2) x) =ᵐ[μΩ]
          fun x ↦ ∑ j : Fin n, -(lineDeriv ℝ (ψ j : CoordinateSpace n → ℝ) x (eVec j) *
            W1p.value (v : W1p volume Ω 2) x) := by
        filter_upwards [conductivityTestForcing_apply_ae γ φ] with x hx
        simp only [hx, neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul, ψ,
          (testMulDeriv γ φ _).choose_spec]
      let gR : Fin n → CoordinateSpace n → ℝ := fun j x ↦
        -(lineDeriv ℝ (ψ j : CoordinateSpace n → ℝ) x (eVec j) *
          W1p.value (v : W1p volume Ω 2) x)
      rw [integral_congr_ae hae, integral_finsetSum (f := gR) _ fun j _ ↦ (hRHS_int j).neg]
      simp_rw [gR, integral_neg, μΩ]
    rw [energyFormH1_def]
    simp only [Pi.zero_apply]
    rw [hL, hR]
    exact Finset.sum_congr rfl fun j _ ↦ hgrad_ibp j
  have hw := eq_conductivityGreenW1p0_of_isWeakSolutionDirichlet hΩ hγ hγ_pos hu_sol
  rw [γ.greenOp_eq_conductivityGreen hΩ hγ_pos.choose_spec.1 hγ_pos.choose_spec.2,
    conductivityGreen_apply, ← hw]
  simp [u, W1p0.valueL_apply (p := 2)]

/-- Smooth compactly supported extension `x ↦ η x * q.eval x` of a potential `q` along a cutoff
`η : 𝓓(Ω, ℝ)`. -/
def smoothExtPotential {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (q : SmoothNonnegPotential Ω) (η : 𝓓(Ω, ℝ)) (x : CoordinateSpace n) : ℝ :=
  η x * q.eval x

/-- Smooth global extension `x ↦ 1 + η x * (γ.eval x - 1)` of a conductivity `γ` along a cutoff
`η : 𝓓(Ω, ℝ)`. -/
def smoothExtConductivity {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (γ : SmoothPosConductivity Ω) (η : 𝓓(Ω, ℝ)) (x : CoordinateSpace n) : ℝ :=
  1 + η x * (γ.eval x - 1)

theorem contDiff_smoothExtPotential {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (q : SmoothNonnegPotential Ω) (η : 𝓓(Ω, ℝ)) :
    ContDiff ℝ ∞ (smoothExtPotential q η) := by
  have h : smoothExtPotential q η = fun x ↦ η x • q.toSmooth.eval x := by
    ext x; simp [smoothExtPotential, smul_eq_mul]
  rw [h]
  exact q.toSmooth.contDiffOn_eval.contDiff_smul_of_tsupport_subset Ω.isOpen
    η.contDiff.contDiffOn η.tsupport_subset

theorem contDiff_smoothExtConductivity {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (γ : SmoothPosConductivity Ω) (η : 𝓓(Ω, ℝ)) :
    ContDiff ℝ ∞ (smoothExtConductivity γ η) := by
  have hmul : ContDiff ℝ ∞ fun x ↦ η x • (γ.eval x - 1) :=
    (γ.contDiffOn_eval.sub contDiffOn_const).contDiff_smul_of_tsupport_subset Ω.isOpen
      η.contDiff.contDiffOn η.tsupport_subset
  unfold smoothExtConductivity
  simpa [smul_eq_mul] using contDiff_const.add hmul

theorem smoothExtConductivity_lower {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (γ : SmoothPosConductivity Ω) (η : 𝓓(Ω, ℝ))
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) {c₀ : ℝ} (_hc₀ : 0 < c₀)
    (hγ : ∀ x : closure (Ω : Set (CoordinateSpace n)), c₀ ≤ γ x) (x : CoordinateSpace n) :
    min 1 c₀ ≤ smoothExtConductivity γ η x := by
  by_cases hx : x ∈ Ω
  · have hγx : min 1 c₀ ≤ γ.eval x := (min_le_right 1 c₀).trans <|
      by simpa [SmoothPosConductivity.eval_of_mem _ hx] using hγ ⟨x, subset_closure hx⟩
    have h1 : min 1 c₀ ≤ (1 : ℝ) := min_le_left 1 c₀
    have h0 := (hη x).1
    have h2 := (hη x).2
    dsimp [smoothExtConductivity]
    nlinarith
  · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (η.tsupport_subset h)
    simp [smoothExtConductivity, hη0]

theorem smoothExtPotential_eventuallyEq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (q : SmoothNonnegPotential Ω) {η : 𝓓(Ω, ℝ)} {x : CoordinateSpace n}
    (hη : ∀ᶠ y in 𝓝 x, η y = 1) :
    smoothExtPotential q η =ᶠ[𝓝 x] q.eval :=
  hη.mono fun y hy ↦ by simp [smoothExtPotential, hy]

theorem smoothExtConductivity_eventuallyEq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (γ : SmoothPosConductivity Ω) {η : 𝓓(Ω, ℝ)} {x : CoordinateSpace n}
    (hη : ∀ᶠ y in 𝓝 x, η y = 1) :
    smoothExtConductivity γ η =ᶠ[𝓝 x] γ.eval :=
  hη.mono fun y hy ↦ by simp [smoothExtConductivity, hy]

/-- Index type for the differential symbol of `-∇·(γ_ext ∇) + q_ext`. -/
abbrev DivSchrodIdx (n : ℕ) := Fin n ⊕ Fin n ⊕ Unit

private def divSchrodOrders (n : ℕ) : DivSchrodIdx n → ℕ
  | Sum.inl _ => 2
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ()) => 0

private def divSchrodDirs {n : ℕ} : ∀ i : DivSchrodIdx n, Fin (divSchrodOrders n i) →
    CoordinateSpace n
  | Sum.inl j, _ => eVec j
  | Sum.inr (Sum.inl j), _ => eVec j
  | Sum.inr (Sum.inr ()), i => Fin.elim0 i

private def divSchrodCoeffs {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ) :
    DivSchrodIdx n → CoordinateSpace n → ℂ →L[ℂ] ℂ
  | Sum.inl _, x => ((-(γ_ext x) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | Sum.inr (Sum.inl j), x =>
      ((-lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | Sum.inr (Sum.inr ()), x => ((q_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

private lemma contDiff_divSchrodCoeffs {n : ℕ} {γ_ext q_ext : CoordinateSpace n → ℝ}
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext) (i : DivSchrodIdx n) :
    ContDiff ℝ ∞ (divSchrodCoeffs γ_ext q_ext i) := by
  cases i with
  | inl j => exact (Complex.ofRealCLM.contDiff.comp hγ.neg).smul contDiff_const
  | inr i' => cases i' with
    | inl j =>
      have hld : (fun x ↦ lineDeriv ℝ γ_ext x (eVec j)) = fun x ↦ fderiv ℝ γ_ext x (eVec j) :=
        funext fun x ↦ (hγ.differentiable (by simp) x).lineDeriv_eq_fderiv
      have hcd : ContDiff ℝ ∞ fun x ↦ lineDeriv ℝ γ_ext x (eVec j) := by
        rw [hld]
        exact (hγ.fderiv_right (by simp)).clm_apply contDiff_const
      exact (Complex.ofRealCLM.contDiff.comp hcd.neg).smul contDiff_const
    | inr u => exact (Complex.ofRealCLM.contDiff.comp hq).smul contDiff_const

/-- Differential symbol coefficient corresponding to
`u ↦ -∑ j, ∂_{e_j}(γ_ext ∂_{e_j} u) + q_ext u`. -/
def divSchrodDiffSymbol {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ) :
    CoordinateSpace n × CoordinateSpace n → ℂ →L[ℂ] ℂ :=
  differentialSymbol Finset.univ divSchrodDirs (divSchrodCoeffs γ_ext q_ext)

theorem divSchrodDiffSymbol_apply {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (x ξ : CoordinateSpace n) :
    divSchrodDiffSymbol γ_ext q_ext (x, ξ) =
      ((((γ_ext x * ‖ξ‖ ^ 2 + q_ext x : ℝ) : ℂ) -
        Complex.I * ∑ j : Fin n, ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ)) •
          ContinuousLinearMap.id ℂ ℂ) := by
  rw [divSchrodDiffSymbol, differentialSymbol_eq_sum_pow_mul]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have h1 : (∑ j : Fin n,
      (Complex.I ^ divSchrodOrders n (Sum.inl j) *
        ∏ l, (⟪ξ, divSchrodDirs (Sum.inl j) l⟫_ℝ : ℂ)) •
        divSchrodCoeffs γ_ext q_ext (Sum.inl j) x) =
      ((γ_ext x * ‖ξ‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    have h1j : ∀ j : Fin n,
        (Complex.I ^ divSchrodOrders n (Sum.inl j) *
          ∏ l, (⟪ξ, divSchrodDirs (Sum.inl j) l⟫_ℝ : ℂ)) •
          divSchrodCoeffs γ_ext q_ext (Sum.inl j) x =
        ((γ_ext x * ⟪ξ, eVec j⟫_ℝ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      intro j
      change (Complex.I ^ 2 * ∏ _l : Fin 2, (⟪ξ, eVec j⟫_ℝ : ℂ)) •
        (((-γ_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) = _
      simp only [Fin.prod_univ_two, Complex.I_sq, smul_smul, Complex.ofReal_neg]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun j _ ↦ h1j j, ← Finset.sum_smul]
    congr 1
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, sum_inner_eVec_sq]
  have h2 : (∑ j : Fin n,
      (Complex.I ^ divSchrodOrders n (Sum.inr (Sum.inl j)) *
        ∏ l, (⟪ξ, divSchrodDirs (Sum.inr (Sum.inl j)) l⟫_ℝ : ℂ)) •
        divSchrodCoeffs γ_ext q_ext (Sum.inr (Sum.inl j)) x) =
      (-(Complex.I * ∑ j : Fin n,
          ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ))) •
        ContinuousLinearMap.id ℂ ℂ := by
    have h2j : ∀ j : Fin n,
        (Complex.I ^ divSchrodOrders n (Sum.inr (Sum.inl j)) *
          ∏ l, (⟪ξ, divSchrodDirs (Sum.inr (Sum.inl j)) l⟫_ℝ : ℂ)) •
          divSchrodCoeffs γ_ext q_ext (Sum.inr (Sum.inl j)) x =
        (-(Complex.I * ((lineDeriv ℝ γ_ext x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ))) •
          ContinuousLinearMap.id ℂ ℂ := by
      intro j
      change (Complex.I ^ 1 * ∏ _l : Fin 1, (⟪ξ, eVec j⟫_ℝ : ℂ)) •
        (((-lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) = _
      simp_rw [Fin.prod_univ_one, pow_one, smul_smul, Complex.ofReal_neg, mul_neg]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun j _ ↦ h2j j, ← Finset.sum_smul]
    congr 1
    simp_rw [Finset.sum_neg_distrib, Finset.mul_sum]
  have h3 : (Complex.I ^ divSchrodOrders n (Sum.inr (Sum.inr default)) *
      ∏ l, (⟪ξ, divSchrodDirs (Sum.inr (Sum.inr default)) l⟫_ℝ : ℂ)) •
      divSchrodCoeffs γ_ext q_ext (Sum.inr (Sum.inr default)) x =
      ((q_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    change (Complex.I ^ 0 * ∏ l : Fin 0, (⟪ξ, Fin.elim0 l⟫_ℝ : ℂ)) •
      (((q_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) = _
    simp
  rw [h1, h2, h3, ← add_smul, ← add_smul]
  congr 1
  simp only [Complex.ofReal_add]
  ring

/-- Apply the differential operator `-∇·(γ_ext ∇) + q_ext` to a compactly supported Schwartz
function `u` and obtain a Schwartz function with support in `tsupport u`. -/
def divSchrodApplySchwartz {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (u : 𝓢(CoordinateSpace n, ℂ)) (hu : HasCompactSupport (u : CoordinateSpace n → ℂ)) :
    𝓢(CoordinateSpace n, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact hu.isCompact
      (support_quantizeSchwartzValue_differentialSymbol_subset Finset.univ divSchrodDirs
        (divSchrodCoeffs γ_ext q_ext) u)).toSchwartzMap
    (contDiff_quantizeSchwartzValue_differentialSymbol Finset.univ divSchrodDirs
      (divSchrodCoeffs γ_ext q_ext) (fun i _ ↦ contDiff_divSchrodCoeffs hγ hq i) u)

@[simp, grind =]
theorem divSchrodApplySchwartz_apply {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (hγ : ContDiff ℝ ∞ γ_ext) (hq : ContDiff ℝ ∞ q_ext)
    (u : 𝓢(CoordinateSpace n, ℂ)) (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (x : CoordinateSpace n) :
    divSchrodApplySchwartz γ_ext q_ext hγ hq u hu x =
      quantizeSchwartzValue (divSchrodDiffSymbol γ_ext q_ext) u x := by
  rw [divSchrodApplySchwartz, HasCompactSupport.toSchwartzMap_toFun]
  rfl

private lemma lineDeriv_complex_reCLM {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ)) (v : CoordinateSpace n)
    (x : CoordinateSpace n) :
    (lineDeriv ℝ (u : CoordinateSpace n → ℂ) x v).re =
      lineDeriv ℝ (fun y ↦ (u y).re) x v := by
  have h1 : HasFDerivAt (fun y ↦ Complex.reCLM (u y))
      (Complex.reCLM.comp (fderiv ℝ (u : CoordinateSpace n → ℂ) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x (u.differentiableAt.hasFDerivAt)
  change _ = lineDeriv ℝ (fun y ↦ Complex.reCLM (u y)) x v
  rw [u.differentiableAt.lineDeriv_eq_fderiv, h1.differentiableAt.lineDeriv_eq_fderiv,
    h1.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]

private lemma lineDeriv_two_complex_reCLM {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ))
    (v₁ v₂ : CoordinateSpace n) (x : CoordinateSpace n) :
    (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁) x v₂).re =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ (u z).re) y v₁) x v₂ := by
  have hldu : (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁) =
      fun y ↦ fderiv ℝ (u : CoordinateSpace n → ℂ) y v₁ :=
    funext fun y ↦ u.differentiableAt.lineDeriv_eq_fderiv
  have hcd : ContDiff ℝ ∞ fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁ := by
    rw [hldu]
    exact ((u.smooth ⊤).fderiv_right (by simp)).clm_apply contDiff_const
  have h2 : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁) x :=
    hcd.differentiable (by simp) x
  have h1 : HasFDerivAt
      (fun y ↦ Complex.reCLM (lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁))
      (Complex.reCLM.comp
        (fderiv ℝ (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x h2.hasFDerivAt
  have heq : (fun y ↦ lineDeriv ℝ (fun z ↦ (u z).re) y v₁) =
      fun y ↦ Complex.reCLM (lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁) :=
    funext fun y ↦ (lineDeriv_complex_reCLM u v₁ y).symm
  rw [heq, h2.lineDeriv_eq_fderiv, h1.differentiableAt.lineDeriv_eq_fderiv, h1.fderiv,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply]

private lemma lineDeriv_complex_imCLM {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ)) (v : CoordinateSpace n)
    (x : CoordinateSpace n) :
    (lineDeriv ℝ (u : CoordinateSpace n → ℂ) x v).im =
      lineDeriv ℝ (fun y ↦ (u y).im) x v := by
  have h1 : HasFDerivAt (fun y ↦ Complex.imCLM (u y))
      (Complex.imCLM.comp (fderiv ℝ (u : CoordinateSpace n → ℂ) x)) x :=
    Complex.imCLM.hasFDerivAt.comp x (u.differentiableAt.hasFDerivAt)
  change _ = lineDeriv ℝ (fun y ↦ Complex.imCLM (u y)) x v
  rw [u.differentiableAt.lineDeriv_eq_fderiv, h1.differentiableAt.lineDeriv_eq_fderiv,
    h1.fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]

private lemma lineDeriv_two_complex_imCLM {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ))
    (v₁ v₂ : CoordinateSpace n) (x : CoordinateSpace n) :
    (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁) x v₂).im =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ (u z).im) y v₁) x v₂ := by
  have hldu : (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁) =
      fun y ↦ fderiv ℝ (u : CoordinateSpace n → ℂ) y v₁ :=
    funext fun y ↦ u.differentiableAt.lineDeriv_eq_fderiv
  have hcd : ContDiff ℝ ∞ fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁ := by
    rw [hldu]
    exact ((u.smooth ⊤).fderiv_right (by simp)).clm_apply contDiff_const
  have h2 : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁) x :=
    hcd.differentiable (by simp) x
  have h1 : HasFDerivAt
      (fun y ↦ Complex.imCLM (lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁))
      (Complex.imCLM.comp
        (fderiv ℝ (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁) x)) x :=
    Complex.imCLM.hasFDerivAt.comp x h2.hasFDerivAt
  have heq : (fun y ↦ lineDeriv ℝ (fun z ↦ (u z).im) y v₁) =
      fun y ↦ Complex.imCLM (lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v₁) :=
    funext fun y ↦ (lineDeriv_complex_imCLM u v₁ y).symm
  rw [heq, h2.lineDeriv_eq_fderiv, h1.differentiableAt.lineDeriv_eq_fderiv, h1.fderiv,
    ContinuousLinearMap.comp_apply, Complex.imCLM_apply]

private lemma iteratedFDeriv_two_schwartz_eq_lineDeriv {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ))
    (v x : CoordinateSpace n) :
    iteratedFDeriv ℝ 2 (u : CoordinateSpace n → ℂ) x (fun _ ↦ v) =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v) x v := by
  rw [iteratedFDeriv_two_apply]
  have h1 : DifferentiableAt ℝ (fderiv ℝ (u : CoordinateSpace n → ℂ)) x :=
    ((u.smooth ⊤).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  have h2 : HasFDerivAt
      (fun y ↦ ContinuousLinearMap.apply ℝ ℂ v (fderiv ℝ (u : CoordinateSpace n → ℂ) y))
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ (u : CoordinateSpace n → ℂ)) x))
      x :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x h1.hasFDerivAt
  have hld : (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y v) =
      fun y ↦ ContinuousLinearMap.apply ℝ ℂ v (fderiv ℝ (u : CoordinateSpace n → ℂ) y) :=
    funext fun y ↦ u.differentiableAt.lineDeriv_eq_fderiv
  conv_rhs => rw [hld]
  rw [h2.differentiableAt.lineDeriv_eq_fderiv, h2.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

private lemma divSchrodApply_eq_components {n : ℕ} (γ_ext q_ext : CoordinateSpace n → ℝ)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (divSchrodDiffSymbol γ_ext q_ext) u x =
      (-∑ j : Fin n,
          (γ_ext x • lineDeriv ℝ (fun y ↦ lineDeriv ℝ (u : _ → ℂ) y (eVec j)) x (eVec j) +
            lineDeriv ℝ γ_ext x (eVec j) • lineDeriv ℝ (u : _ → ℂ) x (eVec j))) +
        q_ext x • u x := by
  rw [divSchrodDiffSymbol, quantizeSchwartzValue_differentialSymbol_eq_sum_iteratedFDeriv]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have h1 : (∑ j : Fin n, (divSchrodCoeffs γ_ext q_ext (Sum.inl j) x)
      (iteratedFDeriv ℝ (divSchrodOrders n (Sum.inl j)) (u : CoordinateSpace n → ℂ) x
        (divSchrodDirs (Sum.inl j)))) =
      -∑ j : Fin n, γ_ext x •
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y (eVec j)) x (eVec j) := by
    have h1j : ∀ j : Fin n, (divSchrodCoeffs γ_ext q_ext (Sum.inl j) x)
        (iteratedFDeriv ℝ (divSchrodOrders n (Sum.inl j)) (u : CoordinateSpace n → ℂ) x
          (divSchrodDirs (Sum.inl j))) =
        -(γ_ext x •
          lineDeriv ℝ (fun y ↦ lineDeriv ℝ (u : CoordinateSpace n → ℂ) y (eVec j)) x (eVec j)) := by
      intro j
      change (((-γ_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
        (iteratedFDeriv ℝ 2 (u : CoordinateSpace n → ℂ) x (fun _ ↦ eVec j)) = _
      simp only [smul_apply, ContinuousLinearMap.id_apply]
      rw [iteratedFDeriv_two_schwartz_eq_lineDeriv, Complex.ofReal_neg, neg_smul, Complex.coe_smul]
    rw [Finset.sum_congr rfl fun j _ ↦ h1j j, Finset.sum_neg_distrib]
  have h2 : (∑ j : Fin n, (divSchrodCoeffs γ_ext q_ext (Sum.inr (Sum.inl j)) x)
      (iteratedFDeriv ℝ (divSchrodOrders n (Sum.inr (Sum.inl j))) (u : CoordinateSpace n → ℂ) x
        (divSchrodDirs (Sum.inr (Sum.inl j))))) =
      -∑ j : Fin n, lineDeriv ℝ γ_ext x (eVec j) •
        lineDeriv ℝ (u : CoordinateSpace n → ℂ) x (eVec j) := by
    have h2j : ∀ j : Fin n, (divSchrodCoeffs γ_ext q_ext (Sum.inr (Sum.inl j)) x)
        (iteratedFDeriv ℝ (divSchrodOrders n (Sum.inr (Sum.inl j))) (u : CoordinateSpace n → ℂ) x
          (divSchrodDirs (Sum.inr (Sum.inl j)))) =
        -(lineDeriv ℝ γ_ext x (eVec j) • lineDeriv ℝ (u : CoordinateSpace n → ℂ) x (eVec j)) := by
      intro j
      change (((-lineDeriv ℝ γ_ext x (eVec j) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
        (iteratedFDeriv ℝ 1 (u : CoordinateSpace n → ℂ) x (fun _ ↦ eVec j)) = _
      simp only [smul_apply, ContinuousLinearMap.id_apply]
      rw [iteratedFDeriv_one_apply, ← u.differentiableAt.lineDeriv_eq_fderiv,
        Complex.ofReal_neg, neg_smul, Complex.coe_smul]
    rw [Finset.sum_congr rfl fun j _ ↦ h2j j, Finset.sum_neg_distrib]
  have h3 : (divSchrodCoeffs γ_ext q_ext (Sum.inr (Sum.inr default)) x)
      (iteratedFDeriv ℝ (divSchrodOrders n (Sum.inr (Sum.inr default))) (u : CoordinateSpace n → ℂ)
        x (divSchrodDirs (Sum.inr (Sum.inr default)))) = q_ext x • u x := by
    change (((q_ext x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
      (iteratedFDeriv ℝ 0 (u : CoordinateSpace n → ℂ) x Fin.elim0) = _
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    rw [iteratedFDeriv_zero_apply, Complex.coe_smul]
  rw [h1, h2, h3, Finset.sum_add_distrib, neg_add, add_assoc]

private lemma divSchrodApply_re_im_test {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (γ_ext q_ext : CoordinateSpace n → ℝ)
    {u : 𝓢(CoordinateSpace n, ℂ)} (φ : 𝓓(Ω, ℝ)) (hφ : ∀ x, φ x = (u x).re)
    (x : CoordinateSpace n) :
    (quantizeSchwartzValue (divSchrodDiffSymbol γ_ext q_ext) u x).re =
      -∑ j : Fin n,
          (γ_ext x * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) x (eVec j) +
            lineDeriv ℝ γ_ext x (eVec j) * lineDeriv ℝ (φ : _ → ℝ) x (eVec j)) +
        q_ext x * φ x := by
  rw [divSchrodApply_eq_components γ_ext q_ext u x]
  have heq : (fun y ↦ (u y).re) = (φ : CoordinateSpace n → ℝ) := funext fun y ↦ (hφ y).symm
  simp only [Complex.add_re, Complex.neg_re, Complex.re_sum, Complex.real_smul,
    Complex.re_ofReal_mul, lineDeriv_two_complex_reCLM, lineDeriv_complex_reCLM, heq, hφ]

private lemma divSchrodApply_im_test {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (γ_ext q_ext : CoordinateSpace n → ℝ)
    {u : 𝓢(CoordinateSpace n, ℂ)} (φ : 𝓓(Ω, ℝ)) (hφ : ∀ x, φ x = (u x).im)
    (x : CoordinateSpace n) :
    (quantizeSchwartzValue (divSchrodDiffSymbol γ_ext q_ext) u x).im =
      -∑ j : Fin n,
          (γ_ext x * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) x (eVec j) +
            lineDeriv ℝ γ_ext x (eVec j) * lineDeriv ℝ (φ : _ → ℝ) x (eVec j)) +
        q_ext x * φ x := by
  rw [divSchrodApply_eq_components γ_ext q_ext u x]
  have heq : (fun y ↦ (u y).im) = (φ : CoordinateSpace n → ℝ) := funext fun y ↦ (hφ y).symm
  simp only [Complex.add_im, Complex.neg_im, Complex.im_sum, Complex.real_smul,
    Complex.im_ofReal_mul, lineDeriv_two_complex_imCLM, lineDeriv_complex_imCLM, heq, hφ]

private lemma coeFn_extendZeroLp_testFunctionLp {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (φ : 𝓓(Ω, ℝ)) :
    (extendZeroLp Ω 2 (testFunctionLp (mu := volume) 2 φ) : CoordinateSpace n → ℝ) =ᵐ[volume]
      (φ : CoordinateSpace n → ℝ) := by
  refine (coeFn_extendZeroLp Ω 2 (testFunctionLp (mu := volume) 2 φ)).trans ?_
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp
    (testFunctionLp_apply_ae (mu := volume) 2 φ)] with x hx
  by_cases hxΩ : x ∈ (Ω : Set (CoordinateSpace n))
  · simp [hxΩ, hx hxΩ]
  · simp [hxΩ, image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (φ.tsupport_subset h)]

private lemma extendComplexOp_inv_of_components {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (T : L2Space Ω →L[ℝ] L2Space Ω) {u w : 𝓢(CoordinateSpace n, ℂ)}
    (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (huΩ : tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)))
    (fRe fIm : L2Space Ω)
    (hRe : restrictLp Ω 2 (Complex.reCLM.compLp (w.toLp 2 volume)) = fRe)
    (hIm : restrictLp Ω 2 (Complex.imCLM.compLp (w.toLp 2 volume)) = fIm)
    (hTRe : T fRe = testFunctionLp (mu := volume) 2 (schwartzReToTest u hu huΩ))
    (hTIm : T fIm = testFunctionLp (mu := volume) 2 (schwartzImToTest u hu huΩ)) :
    extendComplexOp Ω T (SchwartzMap.toBesselPotentialSpaceCLM 0 2 w) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 u := by
  apply (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ 0 2).injective
  simp only [BesselPotentialSpace.toLpₗᵢ_apply]
  rw [extendComplexOp_toLp, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero, hRe, hIm, hTRe, hTIm]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add
      (Complex.ofRealCLM.compLp (extendZeroLp Ω 2 (testFunctionLp 2 (schwartzReToTest u hu huΩ))))
      (Complex.I • Complex.ofRealCLM.compLp
        (extendZeroLp Ω 2 (testFunctionLp 2 (schwartzImToTest u hu huΩ)))),
    Complex.ofRealCLM.coeFn_compLp
      (extendZeroLp Ω 2 (testFunctionLp 2 (schwartzReToTest u hu huΩ))),
    Lp.coeFn_smul Complex.I
      (Complex.ofRealCLM.compLp
        (extendZeroLp Ω 2 (testFunctionLp 2 (schwartzImToTest u hu huΩ)))),
    Complex.ofRealCLM.coeFn_compLp
      (extendZeroLp Ω 2 (testFunctionLp 2 (schwartzImToTest u hu huΩ))),
    coeFn_extendZeroLp_testFunctionLp Ω (schwartzReToTest u hu huΩ),
    coeFn_extendZeroLp_testFunctionLp Ω (schwartzImToTest u hu huΩ),
    u.coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, h5, h6, h7, Complex.ofRealCLM_apply,
    Complex.ofRealCLM_apply, schwartzReToTest_apply, schwartzImToTest_apply, smul_eq_mul,
    mul_comm Complex.I]
  exact Complex.re_add_im (u x)

private lemma test_derivs_eq_zero_of_notMem_tsupport {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {u : 𝓢(CoordinateSpace n, ℂ)} {φ : 𝓓(Ω, ℝ)} {L : ℂ →L[ℝ] ℝ}
    (hL : ∀ x, L (u x) = φ x) {x : CoordinateSpace n}
    (hxu : x ∉ tsupport (u : CoordinateSpace n → ℂ)) :
    φ x = 0 ∧ (∀ j : Fin n, lineDeriv ℝ (φ : _ → ℝ) x (eVec j) = 0) ∧
      ∀ j : Fin n, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) x (eVec j) = 0 := by
  have hφ0 : ∀ᶠ y in 𝓝 x, φ y = 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxu] with y hy
    rw [← hL y, image_eq_zero_of_notMem_tsupport hy, map_zero]
  have hφ0' : (φ : CoordinateSpace n → ℝ) =ᶠ[𝓝 x] 0 := hφ0
  have h1 : ∀ j, ∀ᶠ y in 𝓝 x, lineDeriv ℝ (φ : _ → ℝ) y (eVec j) = 0 := fun j ↦ by
    filter_upwards [hφ0'.eventually_nhds] with y hy
    have hy' : (φ : CoordinateSpace n → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := hy
    rw [(φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, hy'.fderiv_eq]
    simp
  refine ⟨hφ0.self_of_nhds, fun j ↦ (h1 j).self_of_nhds, fun j ↦ ?_⟩
  have hldφ : (fun y ↦ lineDeriv ℝ (φ : CoordinateSpace n → ℝ) y (eVec j)) =
      fun y ↦ fderiv ℝ (φ : CoordinateSpace n → ℝ) y (eVec j) :=
    funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hcd : ContDiff ℝ ∞ fun y ↦ lineDeriv ℝ (φ : CoordinateSpace n → ℝ) y (eVec j) := by
    rw [hldφ]
    exact (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hd : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) x :=
    hcd.differentiable (by simp) x
  have h1' : (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := h1 j
  rw [hd.lineDeriv_eq_fderiv, h1'.fderiv_eq]
  simp

/-- PDE left-inverse identity for `q.greenOp hΩ` on `divSchrodApplySchwartz (fun _ ↦ 1)
(smoothExtPotential q η)` whenever `u` is compactly supported in `Ω` and `η = 1` near `tsupport u`.
-/
theorem extendComplexOp_schrodingerGreen_divSchrodDiff {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (q : SmoothNonnegPotential Ω) {η : 𝓓(Ω, ℝ)} {u : 𝓢(CoordinateSpace n, ℂ)}
    (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (huΩ : tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)))
    (hη : ∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x, η y = 1) :
    extendComplexOp Ω (q.greenOp hΩ)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (fun _ ↦ 1) (smoothExtPotential q η)
            contDiff_const (contDiff_smoothExtPotential q η) u hu)) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 u := by
  let q_ext := smoothExtPotential q η
  let hq_ext := contDiff_smoothExtPotential q η
  let w := divSchrodApplySchwartz (fun _ ↦ 1) q_ext contDiff_const hq_ext u hu
  let hqM := q.memLp_top_eval_of_isBounded hΩ volume
  have hcomp : ∀ (φ : 𝓓(Ω, ℝ)) (L : ℂ →L[ℝ] ℝ),
      (∀ x, L (u x) = φ x) →
      (∀ x, L (w x) = -∑ j : Fin n, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j))
        x (eVec j) + q_ext x * φ x) →
      restrictLp Ω 2 (L.compLp (w.toLp 2 volume)) = schrodingerTestForcing hqM φ := by
    intro φ L hL hLw
    refine Lp.ext ?_
    filter_upwards [coeFn_restrictLp Ω 2 (L.compLp (w.toLp 2 volume)),
      (L.coeFn_compLp (w.toLp 2 volume)).filter_mono (ae_mono Measure.restrict_le_self),
      (w.coeFn_toLp 2 volume).filter_mono (ae_mono Measure.restrict_le_self),
      Lp.coeFn_add
        (testFunctionLp (mu := volume) 2
          (-LineDeriv.laplacianCLM ℝ (CoordinateSpace n) (𝓓(Ω, ℝ)) φ))
        (mulL2 hqM (testFunctionLp (mu := volume) 2 φ)),
      testFunctionLp_apply_ae (mu := volume) 2
        (-LineDeriv.laplacianCLM ℝ (CoordinateSpace n) (𝓓(Ω, ℝ)) φ),
      coeFn_mulL2 hqM (testFunctionLp (mu := volume) 2 φ),
      testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7
    rw [hx1, hx2, hx3, hLw x]
    change _ = (schrodingerTestForcing hqM φ : CoordinateSpace n → ℝ) x
    rw [schrodingerTestForcing_def, hx4, Pi.add_apply, hx5, hx6, hx7]
    simp only [FunLike.coe_neg, Pi.neg_apply, TestFunction.laplacianCLM_apply]
    have hlap : Δ (φ : CoordinateSpace n → ℝ) x =
        ∑ j : Fin n, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) x (eVec j) := by
      have hfd := ((φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hfd]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply, ← TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv]
    rw [hlap]
    by_cases hxu : x ∈ tsupport (u : CoordinateSpace n → ℂ)
    · have hqx : q_ext x = q.eval x := (smoothExtPotential_eventuallyEq q (hη x hxu)).self_of_nhds
      rw [hqx]
    · obtain ⟨hφ0, -, hld0⟩ := test_derivs_eq_zero_of_notMem_tsupport hL hxu
      simp [hφ0, hld0]
  have hwRe : ∀ x, Complex.reCLM (w x) =
      -∑ j : Fin n, lineDeriv ℝ
        (fun y ↦ lineDeriv ℝ (schwartzReToTest u hu huΩ : _ → ℝ) y (eVec j)) x (eVec j) +
        q_ext x * schwartzReToTest u hu huΩ x := fun x ↦ by
    have h0 := divSchrodApply_re_im_test (fun _ ↦ 1) q_ext (schwartzReToTest u hu huΩ)
      (fun y ↦ schwartzReToTest_apply u hu huΩ y) x
    have hld0 : ∀ j : Fin n, lineDeriv ℝ (fun _ : CoordinateSpace n ↦ (1 : ℝ)) x (eVec j) = 0 :=
      fun j ↦ by simp [(differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
    rw [Complex.reCLM_apply]
    dsimp only [w]
    rw [divSchrodApplySchwartz_apply]
    simpa [hld0] using h0
  have hwIm : ∀ x, Complex.imCLM (w x) =
      -∑ j : Fin n, lineDeriv ℝ
        (fun y ↦ lineDeriv ℝ (schwartzImToTest u hu huΩ : _ → ℝ) y (eVec j)) x (eVec j) +
        q_ext x * schwartzImToTest u hu huΩ x := fun x ↦ by
    have h0 := divSchrodApply_im_test (fun _ ↦ 1) q_ext (schwartzImToTest u hu huΩ)
      (fun y ↦ schwartzImToTest_apply u hu huΩ y) x
    have hld0 : ∀ j : Fin n, lineDeriv ℝ (fun _ : CoordinateSpace n ↦ (1 : ℝ)) x (eVec j) = 0 :=
      fun j ↦ by simp [(differentiableAt_const (1 : ℝ)).lineDeriv_eq_fderiv]
    rw [Complex.imCLM_apply]
    dsimp only [w]
    rw [divSchrodApplySchwartz_apply]
    simpa [hld0] using h0
  exact extendComplexOp_inv_of_components (q.greenOp hΩ) hu huΩ
    (schrodingerTestForcing hqM (schwartzReToTest u hu huΩ))
    (schrodingerTestForcing hqM (schwartzImToTest u hu huΩ))
    (hcomp (schwartzReToTest u hu huΩ) Complex.reCLM
      (fun y ↦ by simp [Complex.reCLM_apply]) hwRe)
    (hcomp (schwartzImToTest u hu huΩ) Complex.imCLM
      (fun y ↦ by simp [Complex.imCLM_apply]) hwIm)
    (q.greenOp_testFunction hΩ (schwartzReToTest u hu huΩ))
    (q.greenOp_testFunction hΩ (schwartzImToTest u hu huΩ))

/-- PDE left-inverse identity for `γ.greenOp hΩ` on `divSchrodApplySchwartz
(smoothExtConductivity γ η) (fun _ ↦ 0)` whenever `u` is compactly supported in `Ω` and `η = 1`
near `tsupport u`. -/
theorem extendComplexOp_conductivityGreen_divSchrodDiff {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (γ : SmoothPosConductivity Ω) {η : 𝓓(Ω, ℝ)} {u : 𝓢(CoordinateSpace n, ℂ)}
    (hu : HasCompactSupport (u : CoordinateSpace n → ℂ))
    (huΩ : tsupport (u : CoordinateSpace n → ℂ) ⊆ (Ω : Set (CoordinateSpace n)))
    (hη : ∀ x ∈ tsupport (u : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x, η y = 1) :
    extendComplexOp Ω (γ.greenOp hΩ)
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (divSchrodApplySchwartz (smoothExtConductivity γ η) (fun _ ↦ 0)
            (contDiff_smoothExtConductivity γ η) contDiff_const u hu)) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 u := by
  let γ_ext := smoothExtConductivity γ η
  let hγ_ext := contDiff_smoothExtConductivity γ η
  let w := divSchrodApplySchwartz γ_ext (fun _ ↦ 0) hγ_ext contDiff_const u hu
  have hcomp : ∀ (φ : 𝓓(Ω, ℝ)) (L : ℂ →L[ℝ] ℝ),
      (∀ x, L (u x) = φ x) →
      (∀ x, L (w x) = -∑ j : Fin n,
        (γ_ext x * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) x (eVec j) +
          lineDeriv ℝ γ_ext x (eVec j) * lineDeriv ℝ (φ : _ → ℝ) x (eVec j))) →
      restrictLp Ω 2 (L.compLp (w.toLp 2 volume)) = conductivityTestForcing γ φ := by
    intro φ L hL hLw
    refine Lp.ext ?_
    filter_upwards [coeFn_restrictLp Ω 2 (L.compLp (w.toLp 2 volume)),
      (L.coeFn_compLp (w.toLp 2 volume)).filter_mono (ae_mono Measure.restrict_le_self),
      (w.coeFn_toLp 2 volume).filter_mono (ae_mono Measure.restrict_le_self),
      conductivityTestForcing_apply_ae γ φ,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hx3 hx4 hxΩ
    rw [hx1, hx2, hx3, hLw x, hx4]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hldφ : (fun y ↦ lineDeriv ℝ (φ : CoordinateSpace n → ℝ) y (eVec j)) =
        fun y ↦ fderiv ℝ (φ : CoordinateSpace n → ℝ) y (eVec j) :=
      funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
    have hφj : ContDiff ℝ ∞ fun y ↦ lineDeriv ℝ (φ : CoordinateSpace n → ℝ) y (eVec j) := by
      rw [hldφ]
      exact (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
    have hγd : DifferentiableAt ℝ γ.eval x :=
      ((γ.contDiffOn_eval.contDiffAt (Ω.isOpen.mem_nhds hxΩ)).differentiableAt (by simp))
    have hφd : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) x :=
      hφj.differentiable (by simp) x
    have hmul : HasFDerivAt
        (fun y ↦ γ.eval y * lineDeriv ℝ (φ : _ → ℝ) y (eVec j))
        (γ.eval x • fderiv ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) x +
          lineDeriv ℝ (φ : _ → ℝ) x (eVec j) • fderiv ℝ γ.eval x) x :=
      hγd.hasFDerivAt.mul hφd.hasFDerivAt
    have hderiv : lineDeriv ℝ (fun y ↦ γ.eval y * lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) x (eVec j) =
        γ.eval x * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (eVec j)) x (eVec j) +
          lineDeriv ℝ γ.eval x (eVec j) * lineDeriv ℝ (φ : _ → ℝ) x (eVec j) := by
      rw [hmul.differentiableAt.lineDeriv_eq_fderiv, hmul.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        hγd.lineDeriv_eq_fderiv, hφd.lineDeriv_eq_fderiv]
      ring
    rw [hderiv]
    by_cases hxu : x ∈ tsupport (u : CoordinateSpace n → ℂ)
    · have hγev : γ_ext =ᶠ[𝓝 x] γ.eval := smoothExtConductivity_eventuallyEq γ (hη x hxu)
      have hγx : γ_ext x = γ.eval x := hγev.self_of_nhds
      have hγ' : lineDeriv ℝ γ_ext x (eVec j) = lineDeriv ℝ γ.eval x (eVec j) := by
        rw [(hγ_ext.differentiable (by simp) x).lineDeriv_eq_fderiv, hγd.lineDeriv_eq_fderiv,
          hγev.fderiv_eq]
      rw [hγx, hγ']
    · obtain ⟨-, h1, h2⟩ := test_derivs_eq_zero_of_notMem_tsupport hL hxu
      simp [h1 j, h2 j]
  have hwRe : ∀ x, Complex.reCLM (w x) = -∑ j : Fin n,
      (γ_ext x * lineDeriv ℝ
        (fun y ↦ lineDeriv ℝ (schwartzReToTest u hu huΩ : _ → ℝ) y (eVec j)) x (eVec j) +
        lineDeriv ℝ γ_ext x (eVec j) *
          lineDeriv ℝ (schwartzReToTest u hu huΩ : _ → ℝ) x (eVec j)) := fun x ↦ by
    rw [Complex.reCLM_apply]
    dsimp only [w]
    rw [divSchrodApplySchwartz_apply]
    simpa using divSchrodApply_re_im_test γ_ext (fun _ ↦ 0)
      (schwartzReToTest u hu huΩ) (fun y ↦ schwartzReToTest_apply u hu huΩ y) x
  have hwIm : ∀ x, Complex.imCLM (w x) = -∑ j : Fin n,
      (γ_ext x * lineDeriv ℝ
        (fun y ↦ lineDeriv ℝ (schwartzImToTest u hu huΩ : _ → ℝ) y (eVec j)) x (eVec j) +
        lineDeriv ℝ γ_ext x (eVec j) *
          lineDeriv ℝ (schwartzImToTest u hu huΩ : _ → ℝ) x (eVec j)) := fun x ↦ by
    rw [Complex.imCLM_apply]
    dsimp only [w]
    rw [divSchrodApplySchwartz_apply]
    simpa using divSchrodApply_im_test γ_ext (fun _ ↦ 0)
      (schwartzImToTest u hu huΩ) (fun y ↦ schwartzImToTest_apply u hu huΩ y) x
  exact extendComplexOp_inv_of_components (γ.greenOp hΩ) hu huΩ
    (conductivityTestForcing γ (schwartzReToTest u hu huΩ))
    (conductivityTestForcing γ (schwartzImToTest u hu huΩ))
    (hcomp (schwartzReToTest u hu huΩ) Complex.reCLM
      (fun y ↦ by simp [Complex.reCLM_apply]) hwRe)
    (hcomp (schwartzImToTest u hu huΩ) Complex.imCLM
      (fun y ↦ by simp [Complex.imCLM_apply]) hwIm)
    (conductivityGreen_testFunction hΩ γ (schwartzReToTest u hu huΩ))
    (conductivityGreen_testFunction hΩ γ (schwartzImToTest u hu huΩ))

end ConductivityTestAndExtensions

end Papers.arxiv_2605_20004
