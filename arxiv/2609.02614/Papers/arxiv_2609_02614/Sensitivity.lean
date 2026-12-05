module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02614.RPBlocks
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Ruelle--Pollicott Sensitivity, Residue Selection, $L^2_\mu$ Bounds, and Covariance Perturbation

Formalizes Section 2.2, Appendix A, and Appendix B of Chekroun and Lucarini
(`arXiv:2609.02614v1`): `pairL2BL`, `PerturbedInvariantCurve`, `perturbationFunctional`,
`rpResponseResidue`, `rp_sensitivity_residue_formula`, `IsResponseVisible`, `activeNilpotentLevel`,
Appendix B (`norm_rp_sensitivity_le`, `RPWindow.op_proj_eq_rpBlockExp`, `IsBAdmissibleRemainder`,
`norm_remainder_B_le`), Appendix A (`complexEucHessian`, `hessianContraction`, `covPertOp`,
`covPert_rpResponseResidue`, `covPert_rp_sensitivity`), and a two-state Markov chain witness.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology TauCeti TauCeti.Contour
  TauCeti.Semigroups
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_02614

section BilinearPairing

variable {α : Type*} [MeasurableSpace α]

private def pairL2LeftCLM (μ : Measure α) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun := pairL2 μ f, map_add' := pairL2_add_right μ f,
    map_smul' := fun c g ↦ pairL2_smul_right μ c f g } ‖f‖ (norm_pairL2_le μ f)

/-- **Continuous bilinear `L²_μ` expectation pairing** `(f, g) ↦ μ(f g)`. -/
def pairL2BL (μ : Measure α) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun := pairL2LeftCLM μ,
    map_add' := fun f₁ f₂ ↦ by ext g; exact pairL2_add_left μ f₁ f₂ g,
    map_smul' := fun c f ↦ by ext g; exact pairL2_smul_left μ c f g } 1 fun f ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg f)) fun g ↦ by
      simpa [pairL2LeftCLM, one_mul] using norm_pairL2_le μ f g

theorem pairL2BL_def (μ : Measure α) (f g : Lp ℂ 2 μ) : pairL2BL μ f g = pairL2 μ f g := by
  rw [pairL2BL]; rfl

@[simp, grind =] theorem pairL2BL_apply (μ : Measure α) (f g : Lp ℂ 2 μ) :
    pairL2BL μ f g = pairL2 μ f g := pairL2BL_def μ f g

@[simp] theorem pairL2BL_const_one (μ : Measure α) [IsProbabilityMeasure μ] :
    pairL2BL μ (Lp.const 2 μ (1 : ℂ)) = l2Mean μ := by
  ext f; rw [pairL2BL_apply, pairL2_const_one_left]

/-- Norm bound `‖pairL2BL μ f‖ ≤ ‖f‖`. -/
theorem norm_pairL2BL_apply_le (μ : Measure α) (f : Lp ℂ 2 μ) : ‖pairL2BL μ f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun g ↦
    (pairL2BL_def μ f g ▸ norm_pairL2_le μ f g)

private lemma lp_const_eq_smul (μ : Measure α) [IsFiniteMeasure μ] (c : ℂ) :
    Lp.const 2 μ c = c • Lp.const 2 μ (1 : ℂ) := by
  change (Lp.constL 2 μ ℂ) c = c • (Lp.constL 2 μ ℂ) 1; rw [← map_smul, smul_eq_mul, mul_one]

private lemma integral_withDensity_eq_pairL2 {μ ν : Measure α} {r : α → ℝ} {rLp ψ : Lp ℂ 2 μ}
    (hr : ∀ x, 0 ≤ r x) (hν : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (r x)))
    (hae : (rLp : α → ℂ) =ᵐ[μ] fun x ↦ (r x : ℂ)) : ∫ x, (ψ : α → ℂ) x ∂ν = pairL2 μ rLp ψ := by
  have hm : AEMeasurable r μ := (Complex.continuous_re.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable rLp)).aemeasurable.congr (hae.mono fun x hx ↦ by simp [hx])
  rw [hν, TauCeti.Probability.integral_withDensity_ofReal hm (ae_of_all μ hr), pairL2_def]
  exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [Complex.real_smul, ← hx])

private lemma pmap_congr_fun {𝕜 E F : Type*} [Ring 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] {A B : E →ₗ.[𝕜] F} (h : A = B) {x : E}
    (hA : x ∈ A.domain) (hB : x ∈ B.domain) : A ⟨x, hA⟩ = B ⟨x, hB⟩ := by cases h; rfl

variable {μ : Measure α} [IsProbabilityMeasure μ]

/-- Each RP resonance is a finite-order spectral pole of `W.generator`. -/
theorem RPWindow.isFinitePole_generator (W : RPWindow α μ) (j : Fin W.numBlocks) :
    W.generator.IsFiniteSpectralPole (W.resonance j) (W.order j) :=
  W.generator_def ▸ W.isFinitePole j

private lemma rpWindow_mem_semigroup_domain (W : RPWindow α μ) {y : Lp ℂ 2 μ}
    (hy : y ∈ W.generator.domain) : y ∈ W.semigroup.domain := by
  rwa [← W.semigroup.mem_complexDomain_iff W.isComplexLinear,
    ← W.semigroup.complexGenerator_domain W.isComplexLinear, ← W.generator_def]

private lemma rpWindow_apply_generator_eq (W : RPWindow α μ) (y : W.generator.domain) :
    W.generator y = W.semigroup.generator ⟨y.1, by
      rw [W.semigroup.generator_domain]; exact rpWindow_mem_semigroup_domain W y.2⟩ := by
  rw [pmap_congr_fun W.generator_def y.2 (W.generator_def ▸ y.2),
    W.semigroup.complexGenerator_apply W.isComplexLinear]

/-- The stationary mean annihilates the range of the Kolmogorov generator `K`. -/
@[simp] theorem l2Mean_generator_eq_zero (W : RPWindow α μ) (y : W.generator.domain) :
    l2Mean μ (W.generator y) = 0 := by
  have ht := ((l2Mean μ).continuous.tendsto _).comp
    (W.semigroup.generator_tendsto ⟨y.1, rpWindow_mem_semigroup_domain W y.2⟩)
  have h0 : ∀ t : ℝ, (l2Mean μ ∘ fun s : ℝ ↦
      (1 / s) • (W.semigroup.realOperator s y.1 - y.1)) t = 0 := fun t ↦ by
    dsimp only [Function.comp_def]
    rw [(l2Mean μ).map_smul_of_tower (1 / t : ℝ), (l2Mean μ).map_sub,
      StronglyContinuousSemigroup.realOperator_def, W.l2Mean_map, sub_self, smul_zero]
  rw [rpWindow_apply_generator_eq W y]; exact tendsto_nhds_unique (ht.congr h0) tendsto_const_nhds

/-- Every RP block vector `(N_j^k Π_j) g` lies in `W.generator.domain`. -/
theorem RPWindow.nilp_pow_mul_proj_mem_domain (W : RPWindow α μ) (g : Lp ℂ 2 μ)
    (j : Fin W.numBlocks) (k : ℕ) : (W.nilp j ^ k * W.proj j) g ∈ W.generator.domain := by
  rw [W.nilp_def, W.proj_def]
  exact LinearPMap.pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain
    (W.isFinitePole_generator j).isIsolated k g

/-- Every RP block inverse vector lies in `W.generator.domain`. -/
theorem RPWindow.rpBlockInverse_mem_domain (W : RPWindow α μ) (g : Lp ℂ 2 μ)
    (j : Fin W.numBlocks) :
    rpBlockInverse W.generator (W.resonance j) (W.order j) g ∈ W.generator.domain :=
  Papers.arxiv_2609_02614.rpBlockInverse_mem_domain (W.isFinitePole_generator j).isIsolated
    (W.order j) g

end BilinearPairing

section PerturbationResponse

variable {α : Type*} [MeasurableSpace α]

/-- **Perturbation functional** `ℒ_B(g) = μ(B g)` for `g ∈ D(B)` (Eq. 26 / Eq. A16). -/
def perturbationFunctional (μ : Measure α) [IsProbabilityMeasure μ]
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (g : Lp ℂ 2 μ) (hg : g ∈ B.domain) : ℂ := l2Mean μ (B ⟨g, hg⟩)

theorem perturbationFunctional_def (μ : Measure α) [IsProbabilityMeasure μ]
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (g : Lp ℂ 2 μ) (hg : g ∈ B.domain) :
    perturbationFunctional μ B g hg = l2Mean μ (B ⟨g, hg⟩) := by rw [perturbationFunctional]

variable {μ : Measure α} [IsProbabilityMeasure μ]

/-- Additivity of `perturbationFunctional` on `B.domain`. -/
theorem perturbationFunctional_add (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) {g₁ g₂ : Lp ℂ 2 μ}
    (hg₁ : g₁ ∈ B.domain) (hg₂ : g₂ ∈ B.domain) :
    perturbationFunctional μ B (g₁ + g₂) (B.domain.add_mem hg₁ hg₂) =
      perturbationFunctional μ B g₁ hg₁ + perturbationFunctional μ B g₂ hg₂ := by
  simp only [perturbationFunctional_def]; change l2Mean μ (B (⟨g₁, hg₁⟩ + ⟨g₂, hg₂⟩)) = _
  rw [B.map_add, map_add]

/-- $L^2_\mu$ bound `|ℒ_B(g)| ≤ ‖B g‖` on `B.domain` (Eq. A21). -/
theorem norm_perturbationFunctional_le (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (g : Lp ℂ 2 μ)
    (hg : g ∈ B.domain) : ‖perturbationFunctional μ B g hg‖ ≤ ‖B ⟨g, hg⟩‖ := by
  rw [perturbationFunctional_def]; exact norm_l2Mean_le μ (B ⟨g, hg⟩)

/-- **RP response residue** `ℛ_{j,k}^f(B) = ℒ_B(N_j^k Π_j f^c)` (Eq. 27 / Eq. A17). -/
def rpResponseResidue (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (f : Lp ℂ 2 μ)
    (j : Fin W.numBlocks) (k : ℕ) (hk : (W.nilp j ^ k * W.proj j) (centeredObs μ f) ∈ B.domain) :
    ℂ := perturbationFunctional μ B ((W.nilp j ^ k * W.proj j) (centeredObs μ f)) hk

theorem rpResponseResidue_def (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (f : Lp ℂ 2 μ)
    (j : Fin W.numBlocks) (k : ℕ) (hk : (W.nilp j ^ k * W.proj j) (centeredObs μ f) ∈ B.domain) :
    rpResponseResidue W B f j k hk =
      perturbationFunctional μ B ((W.nilp j ^ k * W.proj j) (centeredObs μ f)) hk := by
  rw [rpResponseResidue]

/-- Total evaluation of a partial linear map `A`, returning `0` outside `A.domain`. -/
def evalPMap {E : Type*} [AddCommGroup E] [Module ℂ E] (A : E →ₗ.[ℂ] E) (u : E) : E :=
  @dite _ (u ∈ A.domain) (Classical.propDecidable _) (fun h ↦ A ⟨u, h⟩) (fun _ ↦ 0)

theorem evalPMap_def {E : Type*} [AddCommGroup E] [Module ℂ E] (A : E →ₗ.[ℂ] E) (u : E) :
    evalPMap A u =
      @dite _ (u ∈ A.domain) (Classical.propDecidable _) (fun h ↦ A ⟨u, h⟩) (fun _ ↦ 0) := by
  rw [evalPMap]

theorem evalPMap_of_mem {E : Type*} [AddCommGroup E] [Module ℂ E] (A : E →ₗ.[ℂ] E) {u : E}
    (hu : u ∈ A.domain) : evalPMap A u = A ⟨u, hu⟩ := by classical rw [evalPMap]; split_ifs; rfl

/-- Smooth one-parameter perturbation curve `(μ_ε, K_ε)` around `W : RPWindow α μ`. -/
structure PerturbedInvariantCurve (W : RPWindow α μ) where
  /-- Perturbed invariant measure `μ_ε`. -/
  measure : ℝ → Measure α
  /-- Radon--Nikodym relative density `ρ_ε / ρ`. -/
  relDensity : ℝ → α → ℝ
  /-- `L²_μ` representative of the relative density `ρ_ε / ρ`. -/
  relDensityLp : ℝ → Lp ℂ 2 μ
  /-- Weak derivative `ρ̇ / ρ` in `L²_μ` at `ε = 0`. -/
  relDensityDot : Lp ℂ 2 μ
  /-- First-order generator perturbation `B = ∂_ε K_ε |_{ε = 0}`. -/
  pertOp : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ
  /-- Differentiable generator family `ε ↦ K_ε`. -/
  genFam : ℝ → Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ
  /-- Common core `𝒞 ⊂ D(K) ∩ D(B)` where stationarity is differentiated. -/
  core : Submodule ℂ (Lp ℂ 2 μ)
  relDensity_nonneg : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x : α, 0 ≤ relDensity ε x
  measure_eq_withDensity :
    ∀ᶠ ε in 𝓝 (0 : ℝ), measure ε = μ.withDensity (fun x ↦ ENNReal.ofReal (relDensity ε x))
  isProb_eventually : ∀ᶠ ε in 𝓝 (0 : ℝ), IsProbabilityMeasure (measure ε)
  relDensityLp_ae :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (relDensityLp ε : α → ℂ) =ᵐ[μ] fun x ↦ (relDensity ε x : ℂ)
  relDensityLp_zero : relDensityLp 0 = Lp.const 2 μ (1 : ℂ)
  hasDerivAt_relDensityLp : HasDerivAt relDensityLp relDensityDot 0
  genFam_zero : genFam 0 = W.generator
  core_le_dom : core ≤ W.generator.domain ⊓ pertOp.domain
  core_mem_genFam_dom : ∀ u ∈ core, ∀ᶠ ε in 𝓝 (0 : ℝ), u ∈ (genFam ε).domain
  hasDerivAt_genFam : ∀ u (hu : u ∈ core),
    HasDerivAt (fun ε : ℝ ↦ evalPMap (genFam ε) u) (pertOp ⟨u, (core_le_dom hu).2⟩) 0
  stationary_eventually : ∀ u ∈ core, ∀ᶠ ε in 𝓝 (0 : ℝ),
    ∫ x, ((evalPMap (genFam ε) u : Lp ℂ 2 μ) : α → ℂ) x ∂(measure ε) = 0

namespace PerturbedInvariantCurve

variable {W : RPWindow α μ}

/-- Weak derivative functional `μ̇(φ) = ⟨ρ̇/ρ, φ⟩_{L²_μ}` induced by a perturbed curve. -/
def responseFunctional (P : PerturbedInvariantCurve W) : Lp ℂ 2 μ →L[ℂ] ℂ :=
  pairL2BL μ P.relDensityDot

theorem responseFunctional_def (P : PerturbedInvariantCurve W) (φ : Lp ℂ 2 μ) :
    P.responseFunctional φ = pairL2 μ P.relDensityDot φ := by
  rw [responseFunctional, pairL2BL_apply]

/-- Evaluation of `∫ φ dμ_ε` via `pairL2` against `P.relDensityLp ε` near `ε = 0`. -/
theorem integral_measure_eq_pairL2 (P : PerturbedInvariantCurve W) (φ : Lp ℂ 2 μ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∫ x, (φ : α → ℂ) x ∂(P.measure ε) = pairL2 μ (P.relDensityLp ε) φ := by
  filter_upwards [P.relDensity_nonneg, P.measure_eq_withDensity, P.relDensityLp_ae] with
    ε hnn hm hae using integral_withDensity_eq_pairL2 hnn hm hae

/-- Curve differentiability `HasDerivAt (fun ε ↦ ∫ φ dμ_ε) (P.responseFunctional φ) 0`. -/
theorem hasDerivAt_integral (P : PerturbedInvariantCurve W) (φ : Lp ℂ 2 μ) :
    HasDerivAt (fun ε : ℝ ↦ ∫ x, (φ : α → ℂ) x ∂(P.measure ε)) (P.responseFunctional φ) 0 := by
  let L : Lp ℂ 2 μ →L[ℝ] ℂ := ((pairL2BL μ).flip φ).restrictScalars ℝ
  have hval : (fun ε : ℝ ↦ L (P.relDensityLp ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ∫ x, (φ : α → ℂ) x ∂(P.measure ε) :=
    (P.integral_measure_eq_pairL2 φ).mono fun ε hε ↦ by simpa [L] using hε.symm
  rw [P.responseFunctional_def]
  exact (L.hasFDerivAt.comp_hasDerivAt 0 P.hasDerivAt_relDensityLp).congr_of_eventuallyEq hval.symm

/-- Conservation of total mass implies `μ̇(1) = 0`. -/
@[simp] theorem responseFunctional_const_one (P : PerturbedInvariantCurve W) :
    P.responseFunctional (Lp.const 2 μ (1 : ℂ)) = 0 := by
  have hconst : (fun ε : ℝ ↦ ∫ x, (Lp.const 2 μ (1 : ℂ) : α → ℂ) x ∂(P.measure ε)) =ᶠ[𝓝 0]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [P.measure_eq_withDensity, P.isProb_eventually] with ε hm _
    have hae : (Lp.const 2 μ (1 : ℂ) : α → ℂ) =ᵐ[P.measure ε] fun _ ↦ (1 : ℂ) :=
      (hm ▸ withDensity_absolutelyContinuous _ _).ae_eq (Lp.coeFn_const 2 μ (1 : ℂ))
    rw [integral_congr_ae hae, integral_const]; simp [measureReal_def]
  exact (P.hasDerivAt_integral (Lp.const 2 μ (1 : ℂ))).unique
    ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq hconst)

/-- **Linearized stationarity** (Eq. 30 / Eq. A9): `μ̇(K u) + μ(B u) = 0` for every `u ∈ 𝒞`. -/
theorem linearized_stationarity (P : PerturbedInvariantCurve W) (u : Lp ℂ 2 μ) (hu : u ∈ P.core) :
    P.responseFunctional (W.generator ⟨u, (P.core_le_dom hu).1⟩) +
      l2Mean μ (P.pertOp ⟨u, (P.core_le_dom hu).2⟩) = 0 := by
  let pBL : Lp ℂ 2 μ →L[ℝ] (Lp ℂ 2 μ →L[ℝ] ℂ) := LinearMap.mkContinuous {
    toFun := fun f ↦ (pairL2BL μ f).restrictScalars ℝ, map_add' := fun _ _ ↦ by ext g; simp,
    map_smul' := fun _ _ ↦ by ext g; simp } 1 fun f ↦ ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg zero_le_one (norm_nonneg f)) fun g ↦ by
      simpa [pairL2BL_apply, one_mul] using norm_pairL2_le μ f g
  have hk0 : evalPMap (P.genFam 0) u = W.generator ⟨u, (P.core_le_dom hu).1⟩ := by
    have h0 : u ∈ (P.genFam 0).domain := P.genFam_zero ▸ (P.core_le_dom hu).1
    rw [evalPMap_of_mem _ h0, pmap_congr_fun P.genFam_zero h0 (P.core_le_dom hu).1]
  have hev0 : (fun ε : ℝ ↦ pBL (P.relDensityLp ε) (evalPMap (P.genFam ε) u)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [P.relDensity_nonneg, P.measure_eq_withDensity, P.relDensityLp_ae,
      P.stationary_eventually u hu] with ε hnn hm hae hstat
    change pairL2BL μ (P.relDensityLp ε) (evalPMap (P.genFam ε) u) = 0
    rw [pairL2BL_apply, ← integral_withDensity_eq_pairL2 hnn hm hae]; exact hstat
  have hsum := ((pBL.hasFDerivAt.comp_hasDerivAt 0 P.hasDerivAt_relDensityLp).clm_apply
    (P.hasDerivAt_genFam u hu)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev0)
  dsimp only [Function.comp_def] at hsum
  have hc0 : pBL (P.relDensityLp 0) = (l2Mean μ).restrictScalars ℝ := by
    ext v; change pairL2BL μ (P.relDensityLp 0) v = l2Mean μ v
    rw [P.relDensityLp_zero, pairL2BL_const_one]
  rw [hk0, hc0] at hsum; exact hsum

end PerturbedInvariantCurve

/-- **Poisson linear response formula from linearized stationarity** (Eq. 24 / Eq. A13). -/
theorem linear_response_poisson_of_stationarity (W : RPWindow α μ)
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (μDot : Lp ℂ 2 μ →L[ℂ] ℂ)
    (hconst : μDot (Lp.const 2 μ (1 : ℂ)) = 0) (f : Lp ℂ 2 μ)
    (huB : W.poissonCorrector f ∈ B.domain)
    (hstat : μDot (W.generator ⟨W.poissonCorrector f, W.poissonCorrector_mem_domain f⟩) +
      l2Mean μ (B ⟨W.poissonCorrector f, huB⟩) = 0) :
    μDot f = -perturbationFunctional μ B (W.poissonCorrector f) huB := by
  have hfc : μDot (centeredObs μ f) = μDot f := by
    rw [centeredObs_def, map_sub, centeringProj_apply, lp_const_eq_smul, map_smul, hconst,
      smul_zero, sub_zero]
  rw [← hfc, ← W.poissonCorrector_apply_generator f, perturbationFunctional_def]
  exact eq_neg_of_add_eq_zero_left hstat

/-- Curve-differentiation Poisson response formula (Eq. 24 / Eq. A13). -/
theorem PerturbedInvariantCurve.deriv_integral_eq_neg_perturbationFunctional {W : RPWindow α μ}
    (P : PerturbedInvariantCurve W) {f : Lp ℂ 2 μ} (huf : W.poissonCorrector f ∈ P.core) :
    deriv (fun ε : ℝ ↦ ∫ x, (f : α → ℂ) x ∂(P.measure ε)) 0 =
      -perturbationFunctional μ P.pertOp (W.poissonCorrector f) (P.core_le_dom huf).2 := by
  rw [(P.hasDerivAt_integral f).deriv]
  exact linear_response_poisson_of_stationarity W P.pertOp P.responseFunctional
    P.responseFunctional_const_one f (P.core_le_dom huf).2
    (P.linearized_stationarity (W.poissonCorrector f) huf)

private lemma l2Mean_pmap_sum {ι : Type*} (s : Finset ι) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (g : ι → B.domain) {v : Lp ℂ 2 μ} (hv : v ∈ B.domain) (h : v = ∑ i ∈ s, (g i : Lp ℂ 2 μ)) :
    perturbationFunctional μ B v hv = ∑ i ∈ s, l2Mean μ (B (g i)) := by
  have hsub : (⟨v, hv⟩ : B.domain) = ∑ i ∈ s, g i := Subtype.ext (by simpa using h)
  rw [perturbationFunctional_def]; change l2Mean μ (B.toFun ⟨v, hv⟩) = _
  rw [hsub, map_sum, map_sum]; rfl

/-- **Theorem (`thm:RP_sensitivity_residue_selection`, Eq. 25 / A15 / A18)**:
`-ℒ_B(u_f) = ∑_{j,k} (1 / (-λ_j)^{k+1}) ℛ_{j,k}^f(B) - ℒ_B(ℛ_N^{(0)} f^c)`. -/
theorem rp_sensitivity_residue_formula (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ) :
    -perturbationFunctional μ B (W.poissonCorrector f) (hdom (W.poissonCorrector_mem_domain f)) =
      (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) * rpResponseResidue W B f j k
          (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k))) -
      perturbationFunctional μ B (W.poissonRemainder (centeredObs μ f))
        (hdom (W.poissonRemainder_centeredObs_mem_domain f)) := by
  let fc := centeredObs μ f
  let bSum := ∑ j : Fin W.numBlocks, rpBlockInverse W.generator (W.resonance j) (W.order j) fc
  have hbm : bSum ∈ B.domain := B.domain.sum_mem fun j _ ↦ hdom (W.rpBlockInverse_mem_domain fc j)
  have hrm : W.poissonRemainder fc ∈ B.domain := hdom (W.poissonRemainder_centeredObs_mem_domain f)
  have hu_eq : perturbationFunctional μ B (W.poissonCorrector f)
      (hdom (W.poissonCorrector_mem_domain f)) =
      perturbationFunctional μ B (bSum + W.poissonRemainder fc) (B.domain.add_mem hbm hrm) := by
    simp only [perturbationFunctional_def]; congr 2
    exact Subtype.ext (W.poissonCorrector_rp_expansion f)
  rw [hu_eq, perturbationFunctional_add B hbm hrm, neg_add, sub_eq_add_neg]; congr 1
  rw [l2Mean_pmap_sum Finset.univ B (fun j ↦ ⟨_, hdom (W.rpBlockInverse_mem_domain fc j)⟩) hbm
    (by simp [bSum]), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let g : ℕ → B.domain := fun k ↦ ((-1 : ℂ) ^ k / W.resonance j ^ (k + 1)) •
    ⟨(W.nilp j ^ k * W.proj j) fc, hdom (W.nilp_pow_mul_proj_mem_domain fc j k)⟩
  have hj := l2Mean_pmap_sum (Finset.range (W.order j)) B g
    (hdom (W.rpBlockInverse_mem_domain fc j))
    (by simp [rpBlockInverse_def, g, W.nilp_def, W.proj_def])
  rw [perturbationFunctional_def] at hj; rw [hj, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change -(l2Mean μ (B (((-1 : ℂ) ^ k / W.resonance j ^ (k + 1)) • _))) = _
  rw [B.map_smul, map_smul, smul_eq_mul, ← neg_mul, neg_neg_one_pow_div_eq_inv_neg, one_div,
    rpResponseResidue_def, perturbationFunctional_def]

/-- Curve-differentiation form of `thm:RP_sensitivity_residue_selection` (Eq. 25 / A15 / A18). -/
theorem PerturbedInvariantCurve.deriv_integral_eq_rp_sensitivity {W : RPWindow α μ}
    (P : PerturbedInvariantCurve W) (hdom : W.generator.domain ≤ P.pertOp.domain)
    {f : Lp ℂ 2 μ} (huf : W.poissonCorrector f ∈ P.core) :
    deriv (fun ε : ℝ ↦ ∫ x, (f : α → ℂ) x ∂(P.measure ε)) 0 =
      (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) * rpResponseResidue W P.pertOp f j k
          (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k))) -
      perturbationFunctional μ P.pertOp (W.poissonRemainder (centeredObs μ f))
        (hdom (W.poissonRemainder_centeredObs_mem_domain f)) := by
  rw [P.deriv_integral_eq_neg_perturbationFunctional huf]
  exact rp_sensitivity_residue_formula W P.pertOp hdom f

/-- **Response visibility** of the `j`-th RP block for `(f, B)` (Eq. 33). -/
def IsResponseVisible (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ) (j : Fin W.numBlocks) : Prop :=
  ∃ k ∈ Finset.range (W.order j),
    rpResponseResidue W B f j k (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)) ≠ 0

@[simp, grind =] theorem isResponseVisible_iff (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ) (j : Fin W.numBlocks) :
    IsResponseVisible W B hdom f j ↔ ∃ k ∈ Finset.range (W.order j), rpResponseResidue W B f j k
      (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)) ≠ 0 := by rw [IsResponseVisible]

/-- An invisible RP block contributes `0` to the first-order sensitivity (Eq. 33). -/
theorem blockContribution_eq_zero_of_not_isResponseVisible (W : RPWindow α μ)
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ)
    (j : Fin W.numBlocks) (hnv : ¬ IsResponseVisible W B hdom f j) :
    ∑ k ∈ Finset.range (W.order j), ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) *
      rpResponseResidue W B f j k
        (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)) = 0 :=
  Finset.sum_eq_zero fun k hk ↦ by
    rw [show rpResponseResidue W B f j k _ = 0 from by_contra fun h ↦ hnv ⟨k, hk, h⟩, mul_zero]

/-- If every RP block is response-invisible, the sensitivity reduces to `-ℒ_B(ℛ_N^{(0)} f^c)`. -/
theorem response_eq_neg_rem_of_all_residues_zero (W : RPWindow α μ)
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ)
    (hall : ∀ j : Fin W.numBlocks, ¬ IsResponseVisible W B hdom f j) :
    -perturbationFunctional μ B (W.poissonCorrector f) (hdom (W.poissonCorrector_mem_domain f)) =
      -perturbationFunctional μ B (W.poissonRemainder (centeredObs μ f))
        (hdom (W.poissonRemainder_centeredObs_mem_domain f)) := by
  rw [rp_sensitivity_residue_formula W B hdom f, Finset.sum_eq_zero (fun j _ ↦
    blockContribution_eq_zero_of_not_isResponseVisible W B hdom f j (hall j)), zero_sub]

private def activeResidueFinset (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ) (j : Fin W.numBlocks) : Finset ℕ := by
  classical exact (Finset.range (W.order j)).filter fun k ↦
    rpResponseResidue W B f j k (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)) ≠ 0

private lemma activeResidueFinset_nonempty {W : RPWindow α μ} {B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ}
    {hdom : W.generator.domain ≤ B.domain} {f : Lp ℂ 2 μ} {j : Fin W.numBlocks}
    (hvis : IsResponseVisible W B hdom f j) : (activeResidueFinset W B hdom f j).Nonempty := by
  classical obtain ⟨k, hk, hne⟩ := hvis; exact ⟨k, Finset.mem_filter.mpr ⟨hk, hne⟩⟩

/-- **Active nilpotent level** `κ_j^f(B) = max { 0 ≤ k < m_j : ℛ_{j,k}^f(B) ≠ 0 }` (Eq. 28). -/
def activeNilpotentLevel (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ) (j : Fin W.numBlocks)
    (hvis : IsResponseVisible W B hdom f j) : ℕ :=
  (activeResidueFinset W B hdom f j).max' (activeResidueFinset_nonempty hvis)

/-- Characterization of `activeNilpotentLevel` as a supremum over nonzero-residue levels. -/
theorem activeNilpotentLevel_eq_sSup (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ) (j : Fin W.numBlocks)
    (hvis : IsResponseVisible W B hdom f j) :
    activeNilpotentLevel W B hdom f j hvis = sSup {k : ℕ | k < W.order j ∧
      rpResponseResidue W B f j k
        (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)) ≠ 0} := by
  classical
  have hm := Finset.mem_filter.mp (Finset.max'_mem _ (activeResidueFinset_nonempty hvis))
  exact le_antisymm (le_csSup ⟨W.order j, fun k hk ↦ hk.1.le⟩ ⟨Finset.mem_range.mp hm.1, hm.2⟩)
    (csSup_le (let ⟨k, hk, hne⟩ := hvis; ⟨k, Finset.mem_range.mp hk, hne⟩) fun k hk ↦
      Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hk.2⟩))

/-- The active nilpotent level satisfies `κ_j^f(B) < W.order j`. -/
theorem activeNilpotentLevel_lt_order {W : RPWindow α μ} {B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ}
    {hdom : W.generator.domain ≤ B.domain} {f : Lp ℂ 2 μ} {j : Fin W.numBlocks}
    (hvis : IsResponseVisible W B hdom f j) :
    activeNilpotentLevel W B hdom f j hvis < W.order j := by
  classical exact Finset.mem_range.mp (Finset.mem_filter.mp
    (Finset.max'_mem _ (activeResidueFinset_nonempty hvis))).1

/-- The residue at `κ_j^f(B)` is nonzero. -/
theorem rpResponseResidue_activeNilpotentLevel_ne_zero {W : RPWindow α μ}
    {B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} {hdom : W.generator.domain ≤ B.domain} {f : Lp ℂ 2 μ}
    {j : Fin W.numBlocks} (hvis : IsResponseVisible W B hdom f j) :
    rpResponseResidue W B f j (activeNilpotentLevel W B hdom f j hvis)
      (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j _)) ≠ 0 := by
  classical exact (Finset.mem_filter.mp
    (Finset.max'_mem _ (activeResidueFinset_nonempty hvis))).2

/-- All residues strictly above `κ_j^f(B)` vanish. -/
theorem rpResponseResidue_eq_zero_of_activeNilpotentLevel_lt {W : RPWindow α μ}
    {B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} {hdom : W.generator.domain ≤ B.domain} {f : Lp ℂ 2 μ}
    {j : Fin W.numBlocks} (hvis : IsResponseVisible W B hdom f j) {k : ℕ}
    (hk_gt : activeNilpotentLevel W B hdom f j hvis < k) (hk_lt : k < W.order j) :
    rpResponseResidue W B f j k
      (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)) = 0 := by
  classical by_contra hne
  exact not_le_of_gt hk_gt (Finset.le_max' (activeResidueFinset W B hdom f j) k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hne⟩))

/-- Truncating the `j`-th block sum at `κ_j^f(B)` isolates the leading singular term (Eq. 29). -/
theorem blockContribution_eq_sum_le_activeNilpotentLevel {W : RPWindow α μ}
    {B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} {hdom : W.generator.domain ≤ B.domain} {f : Lp ℂ 2 μ}
    {j : Fin W.numBlocks} (hvis : IsResponseVisible W B hdom f j) :
    ∑ k ∈ Finset.range (W.order j), ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) *
        rpResponseResidue W B f j k (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)) =
      ((1 : ℂ) / (-W.resonance j) ^ (activeNilpotentLevel W B hdom f j hvis + 1)) *
          rpResponseResidue W B f j (activeNilpotentLevel W B hdom f j hvis)
            (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j _)) +
        ∑ k ∈ Finset.range (activeNilpotentLevel W B hdom f j hvis),
          ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) * rpResponseResidue W B f j k
            (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)) := by
  rw [← Finset.sum_range_add_sum_Ico _ (activeNilpotentLevel_lt_order hvis)]
  have htail : ∑ k ∈ Finset.Ico (activeNilpotentLevel W B hdom f j hvis + 1) (W.order j),
      ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) * rpResponseResidue W B f j k
        (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      rw [rpResponseResidue_eq_zero_of_activeNilpotentLevel_lt hvis hk.1 hk.2, mul_zero]
  rw [htail, add_zero, Finset.sum_range_succ, add_comm]

/-- Maximal-order condition (Eq. 30): `κ_j^f(B) = m_j - 1` iff `ℛ_{j, m_j - 1}^f(B) ≠ 0`. -/
theorem activeNilpotentLevel_eq_order_sub_one_iff {W : RPWindow α μ}
    {B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} {hdom : W.generator.domain ≤ B.domain} {f : Lp ℂ 2 μ}
    {j : Fin W.numBlocks} (hvis : IsResponseVisible W B hdom f j) :
    activeNilpotentLevel W B hdom f j hvis = W.order j - 1 ↔
      rpResponseResidue W B f j (W.order j - 1)
        (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j _)) ≠ 0 := by
  refine ⟨fun heq ↦ heq ▸ rpResponseResidue_activeNilpotentLevel_ne_zero hvis, fun hne ↦ ?_⟩
  classical
  exact le_antisymm (Nat.le_sub_one_of_lt (activeNilpotentLevel_lt_order hvis))
    (Finset.le_max' (activeResidueFinset W B hdom f j) (W.order j - 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.sub_lt (W.isFinitePole j).one_le_order zero_lt_one), hne⟩))

/-- Semisimple reduction (`m_j = 1`, Eq. 32). -/
theorem blockContribution_of_order_one (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ) (j : Fin W.numBlocks)
    (hm : W.order j = 1) :
    ∑ k ∈ Finset.range (W.order j), ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) *
        rpResponseResidue W B f j k (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)) =
      perturbationFunctional μ B (W.proj j (centeredObs μ f))
        (hdom (by simpa using W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j 0)) /
          (-W.resonance j) := by
  have hp : (⟨(W.nilp j ^ 0 * W.proj j) (centeredObs μ f),
      hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j 0)⟩ : B.domain) =
      ⟨W.proj j (centeredObs μ f),
        hdom (by simpa using W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j 0)⟩ :=
    Subtype.ext (by simp)
  rw [hm, Finset.sum_range_one, zero_add, pow_one, rpResponseResidue_def,
    perturbationFunctional_def, perturbationFunctional_def, hp, one_div, mul_comm, div_eq_mul_inv]

end PerturbationResponse

section RemainderBounds

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private lemma circleIntegral_inv_sub_eq_zero {c z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hdist : r < dist c z) : Cycle.integral (fun s : ℂ ↦ (s - z)⁻¹) (circleCycle c r) = 0 := by
  have hz : z ∉ Cycle.trace (circleCycle c r) := fun h ↦ by
    rw [Cycle.trace_circleCycle, abs_of_nonneg hr, Metric.mem_sphere, dist_comm] at h; linarith
  have h := Cycle.cauchyIntegralFormula_nullHomologous (f := fun _ : ℂ ↦ (1 : ℂ)) isOpen_univ
    (differentiableOn_const 1) (Cycle.isIn_iff.mpr (subset_univ _))
    (Cycle.isNullHomologous_univ _) hz
  rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr (by rwa [dist_comm])] at h
  simpa using h

/-- **$L^2_\mu$ sensitivity bound** (Appendix B, Eq. A22). -/
theorem norm_rp_sensitivity_le (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ) :
    ‖-perturbationFunctional μ B (W.poissonCorrector f)
        (hdom (W.poissonCorrector_mem_domain f))‖ ≤
      (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        ‖B ⟨(W.nilp j ^ k * W.proj j) (centeredObs μ f),
            hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j k)⟩‖ /
          ‖W.resonance j‖ ^ (k + 1)) +
      ‖B ⟨W.poissonRemainder (centeredObs μ f),
          hdom (W.poissonRemainder_centeredObs_mem_domain f)⟩‖ := by
  rw [rp_sensitivity_residue_formula W B hdom f]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_perturbationFunctional_le B _ _))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
  rw [norm_mul, norm_div, norm_one, norm_pow, norm_neg, one_div, inv_mul_eq_div]
  gcongr; exact norm_perturbationFunctional_le B _ _

private lemma realOperator_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : StronglyContinuousSemigroup E) {g : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous g) (hmem : ∀ u, g u ∈ S.domain)
    (hderiv : ∀ u, HasDerivAt g (S.generator ⟨g u, by rw [S.generator_domain]; exact hmem u⟩) u) :
    S.realOperator t (g 0) = g t := by
  have hd : ∀ u ∈ Set.Ico (0 : ℝ) t,
      HasDerivWithinAt (fun v : ℝ ↦ S.realOperator (t - v) (g v)) 0 (Set.Ici u) u := fun u hu ↦ by
    have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨g u, hmem u⟩ (sub_pos.mpr hu.2).le).hasDerivAt
      (Ici_mem_nhds (sub_pos.mpr hu.2))
    rw [S.realOperator_generator_map ⟨g u, hmem u⟩] at h1
    have hslope_g : Tendsto (fun v : ℝ ↦ (v - u)⁻¹ • (g v - g u)) (𝓝[>] u)
        (𝓝 (S.generator ⟨g u, by rw [S.generator_domain]; exact hmem u⟩)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hderiv u)).mono_left
        (nhdsWithin_mono u fun _ hv ↦ ne_of_gt hv)).congr fun v ↦
        slope_def_module g u v
    have hs1 := S.tendsto_realOperator_apply
      (((continuous_sub_left t).tendsto u).mono_left nhdsWithin_le_nhds) hslope_g
    have hs2 : Tendsto (fun v : ℝ ↦
        (v - u)⁻¹ • (S.realOperator (t - v) (g u) - S.realOperator (t - u) (g u))) (𝓝[>] u)
        (𝓝 (-S.realOperator (t - u)
          (S.generator ⟨g u, by rw [S.generator_domain]; exact hmem u⟩))) :=
      ((hasDerivAt_iff_tendsto_slope.mp (HasDerivAt.comp_const_sub t u h1)).mono_left
        (nhdsWithin_mono u fun _ hv ↦ ne_of_gt hv)).congr fun v ↦
        slope_def_module (fun s ↦ S.realOperator (t - s) (g u)) u v
    have hsum := hs1.add hs2; rw [add_neg_cancel] at hsum
    have hIoi : (𝓝[>] u) = 𝓝[Set.Ici u \ {u}] u := by congr 1; ext v; simp [lt_iff_le_and_ne]
    refine hasDerivWithinAt_iff_tendsto_slope.mpr (hIoi ▸ hsum.congr fun v ↦ ?_)
    simp only [slope_def_module, map_sub, map_smul, smul_sub, sub_add_sub_cancel]
  simpa [S.realOperator_zero_apply] using (S.realOperator_apply_eq_of_hasDerivWithinAt_zero
    (continuous_sub_left t).continuousOn hcont.continuousOn hd t (Set.right_mem_Icc.mpr ht)).symm

private lemma rpWindow_const_one_gen_tendsto (W : RPWindow α μ) :
    Tendsto (fun t : ℝ ↦ (1 / t) • (W.semigroup.realOperator t (Lp.const 2 μ (1 : ℂ)) -
      Lp.const 2 μ (1 : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  rw [show (fun t : ℝ ↦ (1 / t) • (W.semigroup.realOperator t (Lp.const 2 μ (1 : ℂ)) -
      Lp.const 2 μ (1 : ℂ))) = fun _ ↦ (0 : Lp ℂ 2 μ) from funext fun t ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def, W.map_const_one t.toNNReal,
      sub_self, smul_zero]]
  exact tendsto_const_nhds

/-- Constant functions lie in `W.generator.domain`. -/
theorem RPWindow.const_one_mem_generator_domain (W : RPWindow α μ) :
    Lp.const 2 μ (1 : ℂ) ∈ W.generator.domain := by
  rw [W.generator_def, W.semigroup.complexGenerator_domain W.isComplexLinear,
    W.semigroup.mem_complexDomain_iff, W.semigroup.mem_domain_iff_tendsto]
  exact ⟨0, rpWindow_const_one_gen_tendsto W⟩

/-- The generator annihilates constants: `W.generator ⟨1, _⟩ = 0`. -/
@[simp] theorem RPWindow.apply_generator_const_one (W : RPWindow α μ) :
    W.generator ⟨Lp.const 2 μ (1 : ℂ), W.const_one_mem_generator_domain⟩ = 0 := by
  rw [rpWindow_apply_generator_eq W ⟨Lp.const 2 μ (1 : ℂ), W.const_one_mem_generator_domain⟩]
  exact tendsto_nhds_unique (W.semigroup.generator_tendsto
    ⟨Lp.const 2 μ (1 : ℂ), rpWindow_mem_semigroup_domain W W.const_one_mem_generator_domain⟩)
    (rpWindow_const_one_gen_tendsto W)

/-- Nonzero RP block projections annihilate constant observables: `W.proj j (1) = 0`. -/
@[simp] theorem RPWindow.proj_const_one (W : RPWindow α μ) (j : Fin W.numBlocks) :
    W.proj j (Lp.const 2 μ (1 : ℂ)) = 0 := by
  obtain ⟨r, hr, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp
    (W.isFinitePole_generator j).isIsolated
  let ρ := min (r / 2) (‖W.resonance j‖ / 2)
  have hρ0 : 0 < ρ := lt_min (half_pos hr) (half_pos (norm_pos_iff.mpr (W.resonance_ne_zero j)))
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hρd : ρ < dist (W.resonance j) 0 := by
    rw [dist_zero_right]; exact (min_le_right _ _).trans_lt
      (half_lt_self (norm_pos_iff.mpr (W.resonance_ne_zero j)))
  have hres : ∀ s ∈ Cycle.trace (circleCycle (W.resonance j) ρ), s ∈ W.generator.resolventSet :=
    fun s hs ↦ by
      rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere] at hs; by_contra hnot
      have hmem : s ∈ Metric.ball (W.resonance j) r ∩ W.generator.spectrum :=
        ⟨by simpa [Metric.mem_ball, hs] using hρr, (LinearPMap.mem_spectrum_iff _ _).mpr hnot⟩
      rw [hball, Set.mem_singleton_iff] at hmem; rw [hmem, dist_self] at hs; linarith
  rw [W.proj_def, LinearPMap.pointRieszProjection_eq_circleCycle hball hρ0 hρr,
    LinearPMap.rieszProjection_def,
    LinearPMap.rieszIntegral_apply (Cycle.isIn_iff.mpr hres) continuousOn_const]
  have hcongr : Cycle.integral (fun s ↦ (1 : ℂ) • W.generator.resolvent s (Lp.const 2 μ (1 : ℂ)))
      (circleCycle (W.resonance j) ρ) =
      Cycle.integral (fun s ↦ (s - 0)⁻¹ • Lp.const 2 μ (1 : ℂ))
        (circleCycle (W.resonance j) ρ) :=
    Cycle.integral_congr fun s hs ↦ by
      rw [one_smul, LinearPMap.resolvent_apply_of_apply_eq_smul (hres s hs)
        ⟨Lp.const 2 μ (1 : ℂ), W.const_one_mem_generator_domain⟩
        (by rw [W.apply_generator_const_one, zero_smul])]
  rw [hcongr, Cycle.integral_smul_const, circleIntegral_inv_sub_eq_zero hρ0.le hρd,
    zero_smul, smul_zero]

/-- Nonzero RP block projections kill `centeringProj μ g`. -/
@[simp] theorem RPWindow.proj_centeringProj (W : RPWindow α μ) (j : Fin W.numBlocks)
    (g : Lp ℂ 2 μ) : W.proj j (centeringProj μ g) = 0 := by
  rw [centeringProj_apply, lp_const_eq_smul, map_smul, W.proj_const_one, smul_zero]

private lemma cexp_mul_pow_div_factorial_hasDerivAt (lam : ℂ) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ Complex.exp (lam * (v : ℂ)) * ((v : ℂ) ^ k / (Nat.factorial k : ℂ)))
      (lam * (Complex.exp (lam * (u : ℂ)) * ((u : ℂ) ^ k / (Nat.factorial k : ℂ))) +
        if k = 0 then 0 else Complex.exp (lam * (u : ℂ)) *
          ((u : ℂ) ^ (k - 1) / (Nat.factorial (k - 1) : ℂ))) u := by
  have hexp : HasDerivAt (fun v : ℝ ↦ Complex.exp (lam * (v : ℂ)))
      (lam * Complex.exp (lam * (u : ℂ))) u :=
    ((((hasDerivAt_id (u : ℂ)).const_mul lam).congr_deriv (by simp)).cexp.congr_deriv
      (mul_comm _ _)).comp_ofReal
  cases k with
  | zero => simpa using hexp
  | succ k =>
    have h2 : (((k + 1 : ℕ) : ℂ) * (u : ℂ) ^ k / (Nat.factorial (k + 1) : ℂ)) =
        (u : ℂ) ^ k / (Nat.factorial k : ℂ) := by
      rw [Nat.factorial_succ]; push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    have h1 : HasDerivAt (fun z : ℂ ↦ z ^ (k + 1) / (Nat.factorial (k + 1) : ℂ))
        ((u : ℂ) ^ k / (Nat.factorial k : ℂ)) (u : ℂ) := by
      convert (hasDerivAt_pow (k + 1) (u : ℂ)).div_const (Nat.factorial (k + 1) : ℂ) using 1
      rw [← h2]; push_cast; rfl
    convert (hexp.mul h1.comp_ofReal) using 1; simp; ring

private lemma rpBlockExp_hasDerivAt (W : RPWindow α μ) (j : Fin W.numBlocks) (x : Lp ℂ 2 μ)
    (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ rpBlockExp W.generator (W.resonance j) (W.order j) (v : ℂ) x)
      (W.generator ⟨rpBlockExp W.generator (W.resonance j) (W.order j) (u : ℂ) x,
        rpBlockExp_mem_domain (W.isFinitePole_generator j).isIsolated (W.order j) (u : ℂ) x⟩)
      u := by
  let lam := W.resonance j; let m := W.order j
  let term : ℕ → Lp ℂ 2 μ := fun k ↦ (W.nilp j ^ k * W.proj j) x
  let c : ℕ → ℝ → ℂ := fun k v ↦ Complex.exp (lam * (v : ℂ)) * ((v : ℂ) ^ k / (Nat.factorial k : ℂ))
  have hterm_eq : ∀ v : ℝ, rpBlockExp W.generator lam m (v : ℂ) x =
      ∑ k ∈ Finset.range m, c k v • term k := fun v ↦ by
    simp only [lam, m, c, term, rpBlockExp_def, _root_.smul_apply, _root_.sum_apply,
      Finset.smul_sum, smul_smul, W.nilp_def, W.proj_def]
  have hsd : HasDerivAt (fun v : ℝ ↦ ∑ k ∈ Finset.range m, c k v • term k)
      (∑ k ∈ Finset.range m, (lam * c k u + if k = 0 then 0 else c (k - 1) u) • term k) u :=
    (HasDerivAt.sum fun k _ ↦
      (cexp_mul_pow_div_factorial_hasDerivAt lam k u).smul_const (term k)).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ by simp only [Finset.sum_apply, c])
  rw [show (fun v : ℝ ↦ rpBlockExp W.generator lam m (v : ℂ) x) = _ from funext hterm_eq]
  convert hsd using 1
  let g : ℕ → W.generator.domain := fun k ↦ c k u • ⟨term k, W.nilp_pow_mul_proj_mem_domain x j k⟩
  have hsub : (⟨rpBlockExp W.generator lam m (u : ℂ) x,
      rpBlockExp_mem_domain (W.isFinitePole_generator j).isIsolated m (u : ℂ) x⟩ :
      W.generator.domain) = ∑ k ∈ Finset.range m, g k := Subtype.ext (by simp [hterm_eq u, g])
  rw [hsub]; change W.generator.toFun (∑ k ∈ Finset.range m, g k) = _; rw [map_sum]
  have hgen_term : ∑ k ∈ Finset.range m, W.generator.toFun (g k) =
      ∑ k ∈ Finset.range m, ((lam * c k u) • term k + c k u • term (k + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      change W.generator (c k u • ⟨term k, _⟩) = _; rw [LinearPMap.map_smul]
      have hrec := LinearPMap.apply_pointRieszNilpotent_pow_mul_pointRieszProjection
        (W.isFinitePole_generator j).isIsolated k x
      have hsubk : (⟨(W.generator.pointRieszNilpotent (W.resonance j) ^ k *
          W.generator.pointRieszProjection (W.resonance j)) x,
          LinearPMap.pointRieszNilpotent_pow_mul_pointRieszProjection_mem_domain
            (W.isFinitePole_generator j).isIsolated k x⟩ : W.generator.domain) =
          ⟨term k, W.nilp_pow_mul_proj_mem_domain x j k⟩ :=
        Subtype.ext (by simp [term, W.nilp_def, W.proj_def])
      rw [hsubk] at hrec
      rw [hrec, smul_add, smul_smul, mul_comm (c k u), ← W.nilp_def, ← W.proj_def]
  have hsplit : (∑ k ∈ Finset.range m, (lam * c k u + if k = 0 then 0 else c (k - 1) u) • term k) =
      (∑ k ∈ Finset.range m, (lam * c k u) • term k) +
      ∑ k ∈ Finset.range m, (if k = 0 then (0 : ℂ) else c (k - 1) u) • term k := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ add_smul _ _ _
  rw [hgen_term, hsplit, Finset.sum_add_distrib]; congr 1
  cases hm : m with
  | zero => simp
  | succ m' =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    have hm0 : term (m' + 1) = 0 := by
      dsimp [term]; rw [← show W.order j = m' + 1 from hm, W.nilp_pow_order, zero_mul,
        _root_.zero_apply]
    simp [hm0]

private lemma continuous_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    rw [show (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a from
      funext fun a ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- On `range (W.proj j)`, `W.op t` equals `rpBlockExp` for all `t ≥ 0`. -/
theorem RPWindow.op_proj_eq_rpBlockExp (W : RPWindow α μ) (j : Fin W.numBlocks) {t : ℝ}
    (ht : 0 ≤ t) (x : Lp ℂ 2 μ) :
    W.op t.toNNReal (W.proj j x) =
      rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) x := by
  let g : ℝ → Lp ℂ 2 μ := fun v ↦ rpBlockExp W.generator (W.resonance j) (W.order j) (v : ℂ) x
  have hcont : Continuous g := by
    simp only [g, rpBlockExp_def, _root_.smul_apply, _root_.sum_apply]
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (continuous_sum_finset _ fun k _ ↦
        ((Complex.continuous_ofReal.pow k).div_const _).smul continuous_const)
  have hmem : ∀ u, g u ∈ W.semigroup.domain := fun u ↦ rpWindow_mem_semigroup_domain W
    (rpBlockExp_mem_domain (W.isFinitePole_generator j).isIsolated (W.order j) (u : ℂ) x)
  have hderiv : ∀ u, HasDerivAt g (W.semigroup.generator
      ⟨g u, by rw [W.semigroup.generator_domain]; exact hmem u⟩) u := fun u ↦ by
    rw [← rpWindow_apply_generator_eq W ⟨g u, rpBlockExp_mem_domain
      (W.isFinitePole_generator j).isIsolated (W.order j) (u : ℂ) x⟩]
    exact rpBlockExp_hasDerivAt W j x u
  have hres := realOperator_eq_of_hasDerivAt W.semigroup ht hcont hmem hderiv
  have hg0 : g 0 = W.proj j x := by
    simp only [g, rpBlockExp_def, _root_.smul_apply, _root_.sum_apply, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_smul]
    rw [Finset.sum_eq_single 0 (fun k _ hk0 ↦ by simp [zero_pow hk0])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (W.isFinitePole_generator j).one_le_order) h0)]
    simp [W.proj_def]
  rwa [hg0, StronglyContinuousSemigroup.realOperator_def,
    ← W.semigroup.complexLinearOperator_apply W.isComplexLinear, ← W.op_def] at hres

/-- `W.remainderOp t` annihilates `centeringProj μ g` for `t ≥ 0`. -/
theorem RPWindow.remainderOp_centeringProj (W : RPWindow α μ) {t : ℝ} (ht : 0 ≤ t)
    (g : Lp ℂ 2 μ) : W.remainderOp t (centeringProj μ g) = 0 := by
  rw [W.remainderOp_def]; simp only [_root_.sub_apply, _root_.sum_apply]
  have hop : W.op t.toNNReal (centeringProj μ g) = centeringProj μ g := by
    rw [centeringProj_apply, W.op_const]
  have hidem : centeringProj μ (centeringProj μ g) = centeringProj μ g := by
    rw [centeringProj_apply, l2Mean_centeringProj, ← centeringProj_apply]
  have hblk : ∑ j : Fin W.numBlocks,
      rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) (centeringProj μ g) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [← W.op_proj_eq_rpBlockExp j ht (centeringProj μ g), W.proj_centeringProj, map_zero]
  rw [hop, hidem, hblk, sub_self, sub_zero]

/-- When resonances are distinct, `W.remainderOp t` annihilates `W.proj j g` for `t ≥ 0`. -/
theorem RPWindow.remainderOp_proj (W : RPWindow α μ) (hinj : Function.Injective W.resonance)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin W.numBlocks) (g : Lp ℂ 2 μ) :
    W.remainderOp t (W.proj j g) = 0 := by
  rw [W.remainderOp_def]; simp only [_root_.sub_apply, _root_.sum_apply]
  have hmean : l2Mean μ (W.proj j g) = 0 := by
    have ht1 := ((l2Mean μ).continuous.tendsto 0).comp
      (tendsto_rpBlockExp_atTop_zero W.generator (W.resonance_re_lt_zero j) (W.order j) g)
    have ht2 : Tendsto (fun s : ℝ ↦ l2Mean μ (rpBlockExp W.generator (W.resonance j)
        (W.order j) (s : ℂ) g)) atTop (𝓝 (l2Mean μ (W.proj j g))) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by
        dsimp only; rw [← W.op_proj_eq_rpBlockExp j hs g, W.l2Mean_op])
    exact (tendsto_nhds_unique (by simpa [Function.comp_def] using ht1) ht2).symm
  have hc0 : centeringProj μ (W.proj j g) = 0 := by rw [centeringProj_apply, hmean, map_zero]
  have hblk : ∑ ℓ : Fin W.numBlocks,
      rpBlockExp W.generator (W.resonance ℓ) (W.order ℓ) (t : ℂ) (W.proj j g) =
      rpBlockExp W.generator (W.resonance j) (W.order j) (t : ℂ) g := by
    rw [Finset.sum_eq_single j]
    · rw [← W.op_proj_eq_rpBlockExp j ht (W.proj j g), W.proj_def]
      have hidem := congrArg (fun T : _ →L[ℂ] _ ↦ T g)
        (LinearPMap.pointRieszProjection_mul_self (W.isFinitePole_generator j).isIsolated)
      change W.op t.toNNReal ((W.generator.pointRieszProjection (W.resonance j) *
        W.generator.pointRieszProjection (W.resonance j)) g) = _
      rw [hidem, ← W.proj_def, W.op_proj_eq_rpBlockExp j ht g]
    · intro ℓ _ hne
      rw [← W.op_proj_eq_rpBlockExp ℓ ht (W.proj j g)]
      obtain ⟨C₁, hC₁⟩ := (W.isFinitePole_generator ℓ).isIsolated.exists_isSpectralCycle
      obtain ⟨C₂, hC₂⟩ := (W.isFinitePole_generator j).isIsolated.exists_isSpectralCycle
      have hmul : W.proj ℓ * W.proj j = 0 := by
        rw [W.proj_def, W.proj_def, LinearPMap.pointRieszProjection_eq_rieszProjection
            (W.isFinitePole_generator ℓ).isIsolated hC₁,
          LinearPMap.pointRieszProjection_eq_rieszProjection
            (W.isFinitePole_generator j).isIsolated hC₂]
        exact LinearPMap.rieszProjection_mul_eq_zero hC₁ hC₂
          (Set.disjoint_singleton.mpr fun heq ↦ hne (hinj heq))
      change W.op t.toNNReal ((W.proj ℓ * W.proj j) g) = 0; rw [hmul, _root_.zero_apply, map_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [W.op_proj_eq_rpBlockExp j ht g, hc0, sub_zero, hblk, sub_self]

/-- Idempotence of `ℛ_N^{(0)}` on `(I - Π_0 - ∑ Π_j)` when resonances are distinct (Eq. A24). -/
theorem RPWindow.poissonRemainder_comp_residualProj (W : RPWindow α μ)
    (hinj : Function.Injective W.resonance) (f : Lp ℂ 2 μ) :
    W.poissonRemainder
        ((1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) (centeredObs μ f)) =
      W.poissonRemainder (centeredObs μ f) := by
  let fc := centeredObs μ f
  rw [W.poissonRemainder_def, W.poissonRemainder_def]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp only [_root_.sub_apply, one_apply_eq_self, _root_.sum_apply, map_sub, map_sum]
  rw [W.remainderOp_centeringProj ht.le fc, sub_zero,
    Finset.sum_eq_zero (fun j _ ↦ W.remainderOp_proj hinj ht.le j fc), sub_zero]

/-- `$B$-admissibility` of the residual reduced resolvent `ℛ_N^{(0)}` (Appendix B, Eq. A23). -/
def IsBAdmissibleRemainder (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (g : Lp ℂ 2 μ)
    (hg : W.poissonRemainder ((1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) g) ∈
      B.domain),
    ‖B ⟨W.poissonRemainder ((1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) g), hg⟩‖ ≤
      C * ‖(1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) g‖

theorem isBAdmissibleRemainder_iff (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (C : ℝ) :
    IsBAdmissibleRemainder W B C ↔ 0 ≤ C ∧ ∀ (g : Lp ℂ 2 μ)
      (hg : W.poissonRemainder ((1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) g) ∈
        B.domain),
      ‖B ⟨W.poissonRemainder ((1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) g), hg⟩‖ ≤
        C * ‖(1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) g‖ := by
  rw [IsBAdmissibleRemainder]

/-- Residual $L^2_\mu$ bound `‖B (ℛ_N^{(0)} f^c)‖ ≤ C_{N,B} ‖(I - Π_0 - ∑ Π_j) f^c‖` (Eq. A24). -/
theorem norm_remainder_B_le (W : RPWindow α μ) (hinj : Function.Injective W.resonance)
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (hdom : W.generator.domain ≤ B.domain) {C : ℝ}
    (hadm : IsBAdmissibleRemainder W B C) (f : Lp ℂ 2 μ) :
    ‖B ⟨W.poissonRemainder (centeredObs μ f),
        hdom (W.poissonRemainder_centeredObs_mem_domain f)⟩‖ ≤
      C * ‖(1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) (centeredObs μ f)‖ := by
  have heq := W.poissonRemainder_comp_residualProj hinj f
  have hmem : W.poissonRemainder
      ((1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) (centeredObs μ f)) ∈ B.domain :=
    heq.symm ▸ hdom (W.poissonRemainder_centeredObs_mem_domain f)
  have hsub : (⟨W.poissonRemainder (centeredObs μ f),
      hdom (W.poissonRemainder_centeredObs_mem_domain f)⟩ : B.domain) =
      ⟨W.poissonRemainder
        ((1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) (centeredObs μ f)), hmem⟩ :=
    Subtype.ext heq.symm
  rw [hsub]; exact hadm.2 (centeredObs μ f) hmem

end RemainderBounds

section CovariancePerturbation

variable {d : ℕ}

/-- Complex-valued second coordinate partial derivative `∂_i ∂_j φ` on `EuclideanSpace ℝ (Fin d)`.
-/
def complexEucHessian (i j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (eucHessian i j (fun y ↦ (φ y).re) x : ℂ) +
    Complex.I * (eucHessian i j (fun y ↦ (φ y).im) x : ℂ)

theorem complexEucHessian_def (i j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexEucHessian i j φ x = (eucHessian i j (fun y ↦ (φ y).re) x : ℂ) +
      Complex.I * (eucHessian i j (fun y ↦ (φ y).im) x : ℂ) := by rw [complexEucHessian]

private lemma eucHessian_zero (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
  have h0 : eucPartial j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 := funext fun y ↦ by
    rw [eucPartial_apply]; simp
  rw [eucHessian_apply, h0, eucPartial_apply]; simp

@[simp] theorem complexEucHessian_ofReal (i j : Fin d) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    complexEucHessian i j (fun y ↦ (ψ y : ℂ)) x = (eucHessian i j ψ x : ℂ) := by
  simp only [complexEucHessian_def, Complex.ofReal_re, Complex.ofReal_im, eucHessian_zero]; simp

private lemma eucHessian_add {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun y ↦ u y + v y) x = eucHessian i j u x + eucHessian i j v x := by
  have heq : eucPartial j (fun y ↦ u y + v y) = fun y ↦ eucPartial j u y + eucPartial j v y :=
    funext fun y ↦
      eucPartial_add j (hu.differentiable (by norm_num) y) (hv.differentiable (by norm_num) y)
  simp only [eucHessian_apply, heq]
  exact eucPartial_add i ((contDiff_one_eucPartial hu j).differentiable one_ne_zero x)
    ((contDiff_one_eucPartial hv j).differentiable one_ne_zero x)

private lemma eucHessian_const_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun y ↦ c • u y) x = c * eucHessian i j u x := by
  have heq : eucPartial j (fun y ↦ c • u y) = fun y ↦ c * eucPartial j u y := funext fun y ↦ by
    change fderiv ℝ (c • u) y (EuclideanSpace.single j 1) = _
    rw [fderiv_const_smul (hu.differentiable (by norm_num) y), _root_.smul_apply, smul_eq_mul,
      eucPartial_apply]
  simp only [eucHessian_apply, heq]
  change fderiv ℝ (c • eucPartial j u) x (EuclideanSpace.single i 1) = _
  rw [fderiv_const_smul ((contDiff_one_eucPartial hu j).differentiable one_ne_zero x),
    _root_.smul_apply, smul_eq_mul, eucPartial_apply]

/-- **Hessian contraction** `Σ : ∇² φ = ∑_{i,j} Σ_{ij} ∂_i ∂_j φ` (Eq. A1 / Eq. 11). -/
def hessianContraction (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, (covField x i j : ℂ) * complexEucHessian i j φ x

theorem hessianContraction_def (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianContraction covField φ x =
      ∑ i : Fin d, ∑ j : Fin d, (covField x i j : ℂ) * complexEucHessian i j φ x := by
  rw [hessianContraction]

/-- Additivity of `hessianContraction` on `ContDiff ℝ 2` observables. -/
theorem hessianContraction_add (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianContraction covField (fun y ↦ φ y + ψ y) x =
      hessianContraction covField φ x + hessianContraction covField ψ x := by
  have hre1 : ContDiff ℝ 2 (fun y ↦ (φ y).re) := Complex.reCLM.contDiff.comp hφ
  have him1 : ContDiff ℝ 2 (fun y ↦ (φ y).im) := Complex.imCLM.contDiff.comp hφ
  have hre2 : ContDiff ℝ 2 (fun y ↦ (ψ y).re) := Complex.reCLM.contDiff.comp hψ
  have him2 : ContDiff ℝ 2 (fun y ↦ (ψ y).im) := Complex.imCLM.contDiff.comp hψ
  simp only [hessianContraction_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [complexEucHessian_def, Complex.add_re, Complex.add_im]
  rw [eucHessian_add hre1 hre2, eucHessian_add him1 him2]; push_cast; ring

/-- Complex homogeneity of `hessianContraction` on `ContDiff ℝ 2` observables. -/
theorem hessianContraction_smul (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : ℂ) {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianContraction covField (fun y ↦ c * φ y) x = c * hessianContraction covField φ x := by
  have hre : ContDiff ℝ 2 (fun y ↦ (φ y).re) := Complex.reCLM.contDiff.comp hφ
  have him : ContDiff ℝ 2 (fun y ↦ (φ y).im) := Complex.imCLM.contDiff.comp hφ
  have hre_eq : (fun y ↦ (c * φ y).re) = fun y ↦ c.re • (φ y).re + (-c.im) • (φ y).im := by
    ext y; simp [Complex.mul_re, sub_eq_add_neg]
  have him_eq : (fun y ↦ (c * φ y).im) = fun y ↦ c.re • (φ y).im + c.im • (φ y).re := by
    ext y; simp [Complex.mul_im]
  simp only [hessianContraction_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : complexEucHessian i j (fun y ↦ c * φ y) x = c * complexEucHessian i j φ x := by
    rw [complexEucHessian_def, complexEucHessian_def, hre_eq, him_eq,
      eucHessian_add (hre.const_smul c.re) (him.const_smul (-c.im)),
      eucHessian_add (him.const_smul c.re) (hre.const_smul c.im),
      eucHessian_const_smul c.re hre, eucHessian_const_smul (-c.im) him,
      eucHessian_const_smul c.re him, eucHessian_const_smul c.im hre]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
  rw [hc]; ring

/-- Normalized continuous positive densities yield `IsOpenPosMeasure` on `EuclideanSpace`. -/
theorem isOpenPosMeasure_lebesgueDensityMeasure {dens : EuclideanSpace ℝ (Fin d) → ℝ}
    (hd_cont : Continuous dens) (hd_pos : ∀ x, 0 < dens x) (hd_int : Integrable dens volume) :
    (lebesgueDensityMeasure dens).IsOpenPosMeasure := by
  have hint := integral_pos_of_continuous_pos hd_cont hd_pos hd_int
  rw [lebesgueDensityMeasure_def]
  exact (MeasureTheory.absolutelyContinuous_withDensity_ofReal
    (hd_cont.aemeasurable.const_mul (∫ y, dens y)⁻¹)
    (ae_of_all _ fun x ↦ mul_pos (inv_pos.mpr hint) (hd_pos x))).isOpenPosMeasure

/-- Domain of the direct covariance perturbation `B_Σ` (Eq. A3 / Eq. A12). -/
def covPertDomain (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g | ∃ φ : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ 2 φ ∧
    (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] φ ∧
    MemLp (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField φ x) 2 μ}
  zero_mem' := ⟨0, contDiff_const, Lp.coeFn_zero ℂ 2 μ, by
    have hz : ∀ x, hessianContraction covField 0 x = 0 := fun x ↦
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        change (covField x i j : ℂ) * complexEucHessian i j (fun _ ↦ 0) x = 0
        simp only [complexEucHessian_def, Complex.zero_re, Complex.zero_im, eucHessian_zero]; simp
    have h0 : (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField 0 x) = 0 := by
      ext x; rw [hz x, mul_zero]; rfl
    rw [h0]; exact MemLp.zero⟩
  add_mem' := by
    rintro g₁ g₂ ⟨φ₁, h1, hae1, hm1⟩ ⟨φ₂, h2, hae2, hm2⟩
    refine ⟨φ₁ + φ₂, h1.add h2, (Lp.coeFn_add g₁ g₂).trans (hae1.add hae2), ?_⟩
    have heq : (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField (φ₁ + φ₂) x) =
        (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField φ₁ x) +
        (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField φ₂ x) := by
      ext x; exact (congrArg (((σ ^ 2 / 2 : ℝ) : ℂ) * ·)
        (hessianContraction_add covField h1 h2 x)).trans (mul_add _ _ _)
    exact heq ▸ hm1.add hm2
  smul_mem' := by
    rintro c g ⟨φ, hφ, hae, hm⟩
    refine ⟨fun x ↦ c * φ x, contDiff_const.mul hφ,
      (Lp.coeFn_smul c g).trans (hae.mono fun x hx ↦ by simp [hx]), ?_⟩
    have heq : (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) *
        hessianContraction covField (fun y ↦ c * φ y) x) =
        c • fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField φ x := by
      ext x; rw [hessianContraction_smul covField c hφ x]; simp [Pi.smul_apply]; ring
    exact heq ▸ hm.const_smul c

@[simp] theorem mem_covPertDomain_iff (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) {g : Lp ℂ 2 μ} :
    g ∈ covPertDomain μ covField σ ↔
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ 2 φ ∧
        (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] φ ∧
        MemLp (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField φ x) 2 μ := by
  rw [covPertDomain]; rfl

private lemma eq_of_covPert_rep {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsOpenPosMeasure]
    {g : Lp ℂ 2 μ} {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℂ} (h1 : ContDiff ℝ 2 φ₁)
    (h2 : ContDiff ℝ 2 φ₂) (hae1 : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] φ₁)
    (hae2 : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] φ₂) : φ₁ = φ₂ :=
  (h1.continuous.ae_eq_iff_eq μ h2.continuous).mp (hae1.symm.trans hae2)

private lemma mem_covPertDomain_witness {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ} {g : Lp ℂ 2 μ}
    (hg : g ∈ covPertDomain μ covField σ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ 2 φ ∧ (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] φ
      ∧ MemLp (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField φ x) 2 μ :=
  (mem_covPertDomain_iff μ covField σ).mp hg

/-- **Direct covariance perturbation operator** `B_Σ φ = (σ² / 2)(Σ : ∇² φ)` (Eq. A3). -/
def covPertOp (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsOpenPosMeasure]
    (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ where
  domain := covPertDomain μ covField σ
  toFun :=
    { toFun := fun g ↦ (mem_covPertDomain_witness g.2).choose_spec.2.2.toLp _
      map_add' := fun g₁ g₂ ↦ by
        obtain ⟨h1, hae1, hm1⟩ := (mem_covPertDomain_witness g₁.2).choose_spec
        obtain ⟨h2, hae2, hm2⟩ := (mem_covPertDomain_witness g₂.2).choose_spec
        obtain ⟨hs, haes, hms⟩ := (mem_covPertDomain_witness (g₁ + g₂).2).choose_spec
        have hrep : (mem_covPertDomain_witness (g₁ + g₂).2).choose =
            (mem_covPertDomain_witness g₁.2).choose + (mem_covPertDomain_witness g₂.2).choose :=
          eq_of_covPert_rep hs (h1.add h2) haes ((Lp.coeFn_add g₁.1 g₂.1).trans (hae1.add hae2))
        apply Lp.ext
        filter_upwards [hms.coeFn_toLp, Lp.coeFn_add (hm1.toLp _) (hm2.toLp _),
          hm1.coeFn_toLp, hm2.coeFn_toLp] with x hxs hadd hx1 hx2
        rw [hxs, hadd, Pi.add_apply, hx1, hx2, hrep]
        change _ * hessianContraction covField (fun y ↦
          (mem_covPertDomain_witness g₁.2).choose y +
          (mem_covPertDomain_witness g₂.2).choose y) x = _
        rw [hessianContraction_add covField h1 h2 x, mul_add]
      map_smul' := fun c g ↦ by
        obtain ⟨hφ, hae, hm⟩ := (mem_covPertDomain_witness g.2).choose_spec
        obtain ⟨hs, haes, hms⟩ := (mem_covPertDomain_witness (c • g).2).choose_spec
        have hrep : (mem_covPertDomain_witness (c • g).2).choose =
            fun x ↦ c * (mem_covPertDomain_witness g.2).choose x := eq_of_covPert_rep hs
          (contDiff_const.mul hφ) haes
          ((Lp.coeFn_smul c g.1).trans (hae.mono fun x hx ↦ by simp [hx]))
        apply Lp.ext
        filter_upwards [hms.coeFn_toLp, Lp.coeFn_smul c (hm.toLp _), hm.coeFn_toLp] with
          x hxs hsm hx
        rw [hxs, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hx, hrep,
          hessianContraction_smul covField c hφ x]; ring }

@[simp] theorem covPertOp_domain (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsOpenPosMeasure]
    (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    (covPertOp μ covField σ).domain = covPertDomain μ covField σ := by rw [covPertOp]

theorem covPertOp_apply (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsOpenPosMeasure]
    (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    {g : Lp ℂ 2 μ} (hg : g ∈ (covPertOp μ covField σ).domain) {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hae : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] φ)
    (hm : MemLp (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField φ x) 2 μ) :
    covPertOp μ covField σ ⟨g, hg⟩ = hm.toLp _ := by
  have hg' : g ∈ covPertDomain μ covField σ := covPertOp_domain μ covField σ ▸ hg
  let w := mem_covPertDomain_witness hg'
  have hrep : w.choose = φ := eq_of_covPert_rep w.choose_spec.1 hφ w.choose_spec.2.1 hae
  have hsub : (⟨g, hg⟩ : (covPertOp μ covField σ).domain) =
      covPertOp_domain μ covField σ ▸ (⟨g, hg'⟩ : covPertDomain μ covField σ) := by
    cases covPertOp_domain μ covField σ; rfl
  rw [hsub]; change w.choose_spec.2.2.toLp _ = hm.toLp _; apply Lp.ext
  filter_upwards [w.choose_spec.2.2.coeFn_toLp, hm.coeFn_toLp] with x h1 h2; rw [h1, h2, hrep]

/-- Expectation of `covPertOp` against a probability measure (Eq. A5). -/
theorem l2Mean_covPertOp (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) {g : Lp ℂ 2 μ} (hg : g ∈ (covPertOp μ covField σ).domain)
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hae : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] φ)
    (hm : MemLp (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField φ x) 2 μ) :
    l2Mean μ (covPertOp μ covField σ ⟨g, hg⟩) =
      ((σ ^ 2 / 2 : ℝ) : ℂ) * ∫ x, hessianContraction covField φ x ∂μ := by
  rw [covPertOp_apply μ covField σ hg hφ hae hm, l2Mean_apply, integral_congr_ae hm.coeFn_toLp,
    integral_const_mul]

/-- **Hessian RP response residue formula** (Appendix A, Eq. A7). -/
theorem covPert_rpResponseResidue {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (W : RPWindow (EuclideanSpace ℝ (Fin d)) μ)
    (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (f : Lp ℂ 2 μ) (j : Fin W.numBlocks) (k : ℕ)
    (hjk : (W.nilp j ^ k * W.proj j) (centeredObs μ f) ∈ (covPertOp μ covField σ).domain)
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hae : ((W.nilp j ^ k * W.proj j) (centeredObs μ f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] φ)
    (hm : MemLp (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField φ x) 2 μ) :
    rpResponseResidue W (covPertOp μ covField σ) f j k hjk =
      ((σ ^ 2 / 2 : ℝ) : ℂ) * ∫ x, hessianContraction covField φ x ∂μ := by
  rw [rpResponseResidue_def, perturbationFunctional_def]
  exact l2Mean_covPertOp μ covField σ hjk hφ hae hm

/-- **Direct covariance RP sensitivity formula** (Appendix A, Eq. A8). -/
theorem covPert_rp_sensitivity {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (W : RPWindow (EuclideanSpace ℝ (Fin d)) μ)
    (covField : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (hdom : W.generator.domain ≤ (covPertOp μ covField σ).domain) (f : Lp ℂ 2 μ)
    (φ : Fin W.numBlocks → ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (hφ : ∀ j k, ContDiff ℝ 2 (φ j k))
    (hae : ∀ j k, ((W.nilp j ^ k * W.proj j) (centeredObs μ f) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] φ j k)
    (hm : ∀ j k,
      MemLp (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField (φ j k) x) 2 μ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (hψ : ContDiff ℝ 2 ψ)
    (haeψ : (W.poissonRemainder (centeredObs μ f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] ψ)
    (hmψ : MemLp (fun x ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * hessianContraction covField ψ x) 2 μ) :
    -perturbationFunctional μ (covPertOp μ covField σ) (W.poissonCorrector f)
        (hdom (W.poissonCorrector_mem_domain f)) =
      ((σ ^ 2 / 2 : ℝ) : ℂ) * (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) * ∫ x, hessianContraction covField (φ j k) x ∂μ) -
      ((σ ^ 2 / 2 : ℝ) : ℂ) * ∫ x, hessianContraction covField ψ x ∂μ := by
  rw [rp_sensitivity_residue_formula W (covPertOp μ covField σ) hdom f, Finset.mul_sum]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covPert_rpResponseResidue W covField σ f j k _ (hφ j k) (hae j k) (hm j k)]; ring
  · rw [perturbationFunctional_def]; exact l2Mean_covPertOp μ covField σ _ hψ haeψ hmψ

end CovariancePerturbation

section Witnesses

/-- Uniform probability measure on `Fin 2`. -/
def twoStateMeasure : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count

theorem twoStateMeasure_def : twoStateMeasure = (1 / 2 : ℝ≥0∞) • Measure.count := by
  rw [twoStateMeasure]

/-- `twoStateMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTwoStateMeasure : IsProbabilityMeasure twoStateMeasure :=
  ⟨by simp [twoStateMeasure_def, Measure.count_univ, ENNReal.inv_mul_cancel]⟩

private lemma twoState_integral (h : Fin 2 → ℂ) :
    ∫ i, h i ∂twoStateMeasure = (1 / 2 : ℂ) * (h 0 + h 1) := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  have hs : ∀ i : Fin 2, twoStateMeasure.real {i} = 1 / 2 := fun i ↦ by
    simp [measureReal_def, twoStateMeasure_def]
  rw [hs 0, hs 1, Complex.real_smul, Complex.real_smul]; push_cast; ring

private lemma twoState_ae_eq_iff (f g : Fin 2 → ℂ) : f =ᵐ[twoStateMeasure] g ↔ f = g := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ EventuallyEq.rfl⟩
  by_contra hne
  have hm := measure_mono (μ := twoStateMeasure) (s := {i}) (t := {x | f x ≠ g x})
    fun x hx ↦ hx ▸ hne
  rw [ae_iff.mp h, nonpos_iff_eq_zero] at hm; simp [twoStateMeasure_def] at hm

private lemma twoState_memLp (h : Fin 2 → ℂ) : MemLp h 2 twoStateMeasure :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (max ‖h 0‖ ‖h 1‖)
    (ae_of_all _ fun i ↦ by fin_cases i <;> simp)

private def toRealCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ E _ _
      NormedSpace.complexToReal.toModule NormedSpace.complexToReal.toModule :=
  { toLinearMap :=
      { toFun := T, map_add' := T.map_add,
        map_smul' := fun r x ↦ T.map_smul (algebraMap ℝ ℂ r) x }
    cont := T.continuous }

/-- **Two-state Markov chain non-vacuity witness** on `Fin 2`: constructs an `RPWindow` with one
semisimple block at `λ = -1` and a `PerturbedInvariantCurve` whose first-order response matches
the active RP residue `1`. -/
theorem exists_twoState_perturbedInvariantCurve :
    ∃ (W : RPWindow (Fin 2) twoStateMeasure) (P : PerturbedInvariantCurve W)
      (f : Lp ℂ 2 twoStateMeasure) (hdom : W.generator.domain ≤ P.pertOp.domain),
      W.numBlocks = 1 ∧ (∀ j : Fin W.numBlocks, W.resonance j = -1 ∧ W.order j = 1 ∧
        IsResponseVisible W P.pertOp hdom f j ∧ rpResponseResidue W P.pertOp f j 0
          (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs twoStateMeasure f) j 0)) = 1) ∧
      deriv (fun ε : ℝ ↦ ∫ x, (f : Fin 2 → ℂ) x ∂(P.measure ε)) 0 = 1 := by
  let vFun : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -1
  let v : Lp ℂ 2 twoStateMeasure := (twoState_memLp vFun).toLp vFun
  have hv_coe : (v : Fin 2 → ℂ) = vFun :=
    (twoState_ae_eq_iff _ _).mp (twoState_memLp vFun).coeFn_toLp
  have hv_mean : l2Mean twoStateMeasure v = 0 := by
    rw [l2Mean_apply, twoState_integral]; simp [hv_coe, vFun]
  have hv_norm2 : pairL2 twoStateMeasure v v = 1 := by
    rw [pairL2_def, twoState_integral]; simp [hv_coe, vFun]; norm_num
  let P0 := centeringProj twoStateMeasure
  let K : Lp ℂ 2 twoStateMeasure →L[ℂ] Lp ℂ 2 twoStateMeasure := -(1 - P0)
  let P1 : Lp ℂ 2 twoStateMeasure →L[ℂ] Lp ℂ 2 twoStateMeasure := -K
  have hP0K : ∀ x, K (P0 x) = 0 := fun x ↦ by simp [K, P0, centeringProj_apply]
  have hKP0 : ∀ x, P0 (K x) = 0 := fun x ↦ by simp [P0, K, centeringProj_apply]
  have hKK : ∀ x, K (K x) = -K x := fun x ↦ by
    change -(K x - P0 (K x)) = -K x; rw [hKP0 x, sub_zero]
  have hsumP : ∀ x, P0 x + P1 x = x := fun x ↦ by simp [P1, K]
  have hdecomp : ∀ x : Lp ℂ 2 twoStateMeasure,
      x = P0 x + pairL2 twoStateMeasure v x • v := fun x ↦ by
    apply Lp.ext; rw [twoState_ae_eq_iff]; ext i
    have hP0x : (P0 x : Fin 2 → ℂ) = fun _ ↦ l2Mean twoStateMeasure x :=
      (twoState_ae_eq_iff _ _).mp
        (by dsimp [P0]; rw [centeringProj_apply]; exact Lp.coeFn_const _ _ _)
    have hsm : ((pairL2 twoStateMeasure v x • v : Lp ℂ 2 twoStateMeasure) : Fin 2 → ℂ) =
        fun j ↦ pairL2 twoStateMeasure v x * vFun j :=
      (twoState_ae_eq_iff _ _).mp ((Lp.coeFn_smul _ v).trans (by rw [hv_coe]; rfl))
    rw [congrFun ((twoState_ae_eq_iff _ _).mp (Lp.coeFn_add _ _)) i, Pi.add_apply, hP0x, hsm,
      l2Mean_apply, pairL2_def, twoState_integral, twoState_integral, hv_coe]
    fin_cases i <;> simp [vFun] <;> ring
  let Kr := toRealCLM K
  let S : @StronglyContinuousSemigroup (Lp ℂ 2 twoStateMeasure) _ NormedSpace.complexToReal :=
    @StronglyContinuousSemigroup.ofBounded _ _ NormedSpace.complexToReal _ Kr
  have hS_dom : S.domain = ⊤ :=
    @StronglyContinuousSemigroup.ofBounded_domain_eq_top _ _ NormedSpace.complexToReal _ Kr
  have hS_gen : ∀ u (hu : u ∈ S.generator.domain), S.generator ⟨u, hu⟩ = K u := fun u hu ↦
    pmap_congr_fun (@StronglyContinuousSemigroup.ofBounded_generator
      (Lp ℂ 2 twoStateMeasure) _ NormedSpace.complexToReal _ Kr) hu trivial
  have hS_eq : ∀ t : ℝ, 0 ≤ t → ∀ x : Lp ℂ 2 twoStateMeasure,
      S.realOperator t x = P0 x + Real.exp (-t) • P1 x := fun t ht x ↦ by
    let g : ℝ → Lp ℂ 2 twoStateMeasure := fun s ↦ P0 x + Real.exp (-s) • P1 x
    have hg_deriv : ∀ s, HasDerivAt g
        (S.generator ⟨g s, by rw [S.generator_domain, hS_dom]; trivial⟩) s := fun s ↦ by
      convert ((hasDerivAt_neg s).exp.smul_const (P1 x)).const_add (P0 x) using 1
      rw [hS_gen]; dsimp [g, P1]; rw [K.map_add, K.map_smul_of_tower, hP0K x, zero_add]
      change _ • K (-(K x)) = _; rw [K.map_neg, hKK x]; simp [neg_smul, smul_neg]
    simpa [g, P1, K] using realOperator_eq_of_hasDerivAt S ht
      (continuous_const.add ((Real.continuous_exp.comp continuous_neg).smul continuous_const))
      (fun _ ↦ hS_dom.symm ▸ Set.mem_univ _) hg_deriv
  have hS : S.IsComplexLinear := S.isComplexLinear_iff.mpr fun t z x ↦ by
    rw [← S.realOperator_coe, hS_eq t t.2 (z • x), hS_eq t t.2 x, P0.map_smul, P1.map_smul,
      smul_add, smul_comm (Real.exp (-t : ℝ)) z]
  let A := S.complexGenerator hS
  have hA_dom : A.domain = ⊤ := by
    rw [S.complexGenerator_domain]; ext x; simp [S.mem_complexDomain_iff, hS_dom]
  have hA_apply : ∀ x (hx : x ∈ A.domain), A ⟨x, hx⟩ = K x := fun x hx ↦ by
    rw [S.complexGenerator_apply hS, hS_gen]
  have hres : ∀ z : ℂ, z ≠ 0 → z ≠ -1 → z ∈ A.resolventSet ∧
      A.resolvent z = z⁻¹ • P0 + (z + 1)⁻¹ • P1 := fun z hz0 hz1 ↦ by
    have hz1' : z + 1 ≠ 0 := fun h ↦ hz1 (eq_neg_of_add_eq_zero_left h)
    have hmul : z * (z + 1)⁻¹ + (z + 1)⁻¹ = 1 := by field_simp [hz1']
    let R := z⁻¹ • P0 + (z + 1)⁻¹ • P1
    have hP1Kx : ∀ y, P1 (K y) = -P1 y := fun y ↦ by change -K (K y) = -(-K y); rw [hKK y]
    have hR : A.IsResolventAt z R :=
      { mem_domain := fun _ ↦ by rw [hA_dom]; trivial
        smul_sub_apply := fun y ↦ by
          have hKR : K (R y) = -((z + 1)⁻¹ • P1 y) := by
            have hKP1 : K (P1 y) = -P1 y := by
              change K (-K y) = -(-K y)
              rw [K.map_neg, hKK y]
            simp only [R, _root_.add_apply, _root_.smul_apply, K.map_add, K.map_smul, hP0K,
              smul_zero, zero_add, hKP1, smul_neg]
          rw [hA_apply, hKR]
          simp only [R, _root_.add_apply, _root_.smul_apply, smul_add, smul_smul,
            mul_inv_cancel₀ hz0, one_smul, sub_neg_eq_add]
          rw [add_assoc, ← add_smul, hmul, one_smul, hsumP y]
        apply_smul_sub := fun x ↦ by
          rw [hA_apply]
          simp only [R, _root_.add_apply, _root_.smul_apply, map_sub, map_smul, hKP0 x.1, hP1Kx x.1,
            smul_add, smul_smul, smul_zero, zero_add, smul_neg, sub_neg_eq_add,
            mul_inv_cancel₀ hz0, one_smul]
          rw [add_assoc, ← add_smul, hmul, one_smul, hsumP x.1] }
    exact ⟨hR.mem_resolventSet, LinearPMap.resolvent_eq_of_isResolventAt hR⟩
  have hspec_neg1 : (-1 : ℂ) ∈ A.spectrum := by
    rw [LinearPMap.mem_spectrum_iff]; intro hmem
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h, pairL2_def] at hv_norm2
    have hKv : A ⟨v, by rw [hA_dom]; trivial⟩ = (-1 : ℂ) • v := by
      rw [hA_apply]; simp [K, P0, centeringProj_apply, hv_mean]
    exact hv_ne (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hmem _ hKv))
  have hball : Metric.ball (-1 : ℂ) 1 ∩ A.spectrum = {-1} := by
    ext z; refine ⟨fun ⟨hzb, hzs⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rw [Set.mem_singleton_iff]; by_contra hne
      have hz0 : z ≠ 0 := fun h ↦ by subst h; simp [Metric.mem_ball] at hzb
      exact ((LinearPMap.mem_spectrum_iff A z).mp hzs) (hres z hz0 hne).1
    · rw [Set.mem_singleton_iff.mp hz]; exact ⟨Metric.mem_ball_self zero_lt_one, hspec_neg1⟩
  have hiso : A.IsIsolatedSpectralPoint (-1) :=
    LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨1, zero_lt_one, hball⟩
  have hP_eq : A.pointRieszProjection (-1) = P1 := by
    ext1 x
    rw [LinearPMap.pointRieszProjection_eq_circleCycle hball (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num), LinearPMap.rieszProjection_def]
    have htr0 : ∀ s ∈ Cycle.trace (circleCycle (-1) (1 / 2)), s ≠ 0 ∧ s - (-1) ≠ 0 := fun s hs ↦ by
      rw [Cycle.trace_circleCycle, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Metric.mem_sphere] at hs
      exact ⟨fun h ↦ by subst h; norm_num at hs, fun h ↦ by
        rw [sub_eq_zero.mp h, dist_self] at hs; norm_num at hs⟩
    have hCin : (circleCycle (-1) (1 / 2)).IsIn A.resolventSet := Cycle.isIn_iff.mpr fun s hs ↦
      (hres s (htr0 s hs).1 fun h ↦ (htr0 s hs).2 (by rw [h, sub_self])).1
    rw [LinearPMap.rieszIntegral_apply hCin continuousOn_const]
    have hcongr : Cycle.integral (fun s ↦ (1 : ℂ) • A.resolvent s x) (circleCycle (-1) (1 / 2)) =
        Cycle.integral (fun s ↦ s⁻¹ • P0 x + (s - (-1))⁻¹ • P1 x)
          (circleCycle (-1) (1 / 2)) :=
      Cycle.integral_congr fun s hs ↦ by
        rw [one_smul, (hres s (htr0 s hs).1 fun h ↦ (htr0 s hs).2 (by rw [h, sub_self])).2,
          sub_neg_eq_add]; rfl
    have hc1 : ContinuousOn (fun s ↦ s⁻¹ • P0 x) (Cycle.trace (circleCycle (-1) (1 / 2))) :=
      (continuousOn_id.inv₀ fun s hs ↦ (htr0 s hs).1).smul continuousOn_const
    have hc2 : ContinuousOn (fun s ↦ (s - (-1))⁻¹ • P1 x)
        (Cycle.trace (circleCycle (-1) (1 / 2))) :=
      ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦
        (htr0 s hs).2).smul continuousOn_const
    have hI0 : Cycle.integral (fun s : ℂ ↦ s⁻¹) (circleCycle (-1) (1 / 2)) = 0 := by
      simpa using circleIntegral_inv_sub_eq_zero (c := -1) (z := 0) (r := 1 / 2)
        (by norm_num) (by norm_num [dist_eq_norm])
    have hI1 : Cycle.integral (fun s : ℂ ↦ (s - (-1))⁻¹) (circleCycle (-1) (1 / 2)) =
        2 * (Real.pi : ℂ) * Complex.I := by
      rw [Cycle.integral_circleCycle]
      simpa using circleIntegral.integral_sub_center_inv (-1 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [hcongr, Cycle.integral_add hc1 hc2, Cycle.integral_smul_const, Cycle.integral_smul_const,
      hI0, hI1, zero_smul, zero_add, smul_smul,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  have hfp : A.IsFiniteSpectralPole (-1) 1 := by
    rw [LinearPMap.isFiniteSpectralPole_one_iff_isSimpleSpectralPole]
    refine ⟨hiso, fun x ↦ A.mem_graph_iff.mpr ⟨⟨_, by rw [hA_dom]; trivial⟩, rfl, ?_⟩⟩
    rw [hA_apply, hP_eq]; change K (-(K x)) = (-1 : ℂ) • (-K x); rw [K.map_neg, hKK x]; simp
  have hrem_zero : ∀ t : ℝ, 0 ≤ t → S.complexLinearOperator hS t.toNNReal - P0 -
      ∑ j : Fin 1, rpBlockExp A (-1) 1 (t : ℂ) = 0 := fun t ht ↦ by
    ext1 x
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, _root_.sub_apply,
      _root_.zero_apply, rpBlockExp_def, Finset.range_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul, one_mul, hP_eq, _root_.smul_apply]
    rw [S.complexLinearOperator_apply hS, ← S.realOperator_coe, Real.coe_toNNReal t ht,
      hS_eq t ht x, ← algebraMap_smul ℂ (Real.exp (-t)) (P1 x), Complex.coe_algebraMap,
      Complex.ofReal_exp]; simp
  let W : RPWindow (Fin 2) twoStateMeasure :=
    { semigroup := S, isComplexLinear := hS, numBlocks := 1, resonance := fun _ ↦ -1,
      order := fun _ ↦ 1, remConst := 1, remRate := 1,
      map_const_one := fun t ↦ by rw [← S.realOperator_coe, hS_eq t t.2 _]; simp [P0, P1, K],
      l2Mean_map := fun t g ↦ by
        rw [← S.realOperator_coe, hS_eq t t.2 g, map_add,
          (l2Mean twoStateMeasure).map_smul_of_tower]; simp [P0, P1, K],
      resonance_re_lt_zero := fun _ ↦ by norm_num, isFinitePole := fun _ ↦ hfp,
      remConst_pos := zero_lt_one, remRate_pos := zero_lt_one,
      rem_norm_le := fun t ht ↦ by rw [hrem_zero t ht, norm_zero]; positivity }
  let B : Lp ℂ 2 twoStateMeasure →L[ℂ] Lp ℂ 2 twoStateMeasure :=
    (pairL2BL twoStateMeasure v).smulRight (Lp.const 2 twoStateMeasure (1 : ℂ))
  have hnn : ∀ ε ∈ Metric.ball (0 : ℝ) 1, ∀ x : Fin 2, 0 ≤ 1 + ε * (vFun x).re := fun ε hε x ↦ by
    have h1 : |ε| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hε
    fin_cases x <;> simp [vFun] <;> linarith [abs_lt.mp h1]
  have hrho_ae : ∀ ε : ℝ, ((Lp.const 2 twoStateMeasure (1 : ℂ) + (ε : ℂ) • v :
      Lp ℂ 2 twoStateMeasure) : Fin 2 → ℂ) =ᵐ[twoStateMeasure]
      fun x ↦ ((1 + ε * (vFun x).re : ℝ) : ℂ) := fun ε ↦ by
    rw [twoState_ae_eq_iff]; ext x
    have hadd := (twoState_ae_eq_iff _ _).mp
      (Lp.coeFn_add (Lp.const 2 twoStateMeasure (1 : ℂ)) ((ε : ℂ) • v))
    have hc := (twoState_ae_eq_iff _ _).mp (Lp.coeFn_const 2 twoStateMeasure (1 : ℂ))
    have hsm := (twoState_ae_eq_iff _ _).mp (Lp.coeFn_smul (ε : ℂ) v)
    rw [congrFun hadd x, Pi.add_apply, congrFun hc x, Function.const_apply, congrFun hsm x,
      Pi.smul_apply, smul_eq_mul, hv_coe]
    fin_cases x <;> simp [vFun]
  let P : PerturbedInvariantCurve W :=
    { measure := fun ε ↦ twoStateMeasure.withDensity (fun x ↦ ENNReal.ofReal (1 + ε * (vFun x).re)),
      relDensity := fun ε x ↦ 1 + ε * (vFun x).re,
      relDensityLp := fun ε ↦ Lp.const 2 twoStateMeasure (1 : ℂ) + (ε : ℂ) • v,
      relDensityDot := v,
      pertOp := (B : Lp ℂ 2 twoStateMeasure →ₗ[ℂ] Lp ℂ 2 twoStateMeasure).toPMap ⊤,
      genFam := fun ε ↦ ((K + (ε : ℂ) • B : Lp ℂ 2 twoStateMeasure →L[ℂ]
        Lp ℂ 2 twoStateMeasure) : Lp ℂ 2 twoStateMeasure →ₗ[ℂ] Lp ℂ 2 twoStateMeasure).toPMap ⊤,
      core := ⊤,
      relDensity_nonneg := Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hnn,
      measure_eq_withDensity := Eventually.of_forall fun _ ↦ rfl,
      isProb_eventually := Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
        fun ε hε ↦ ⟨by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          simp only [twoStateMeasure_def, lintegral_fintype, Fin.sum_univ_two, vFun, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, Complex.one_re, mul_one, Complex.neg_re, mul_neg]
          have h1 : 0 ≤ 1 + ε := by simpa [vFun] using hnn ε hε 0
          have h2 : 0 ≤ 1 + -ε := by simpa [vFun] using hnn ε hε 1
          have hm0 : ((1 / 2 : ℝ≥0∞) • Measure.count) {(0 : Fin 2)} = 1 / 2 := by simp
          have hm1 : ((1 / 2 : ℝ≥0∞) • Measure.count) {(1 : Fin 2)} = 1 / 2 := by simp
          rw [hm0, hm1, ← add_mul, ← ENNReal.ofReal_add h1 h2,
            show (1 + ε) + (1 + -ε) = 2 by ring, ENNReal.ofReal_ofNat, one_div]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩,
      relDensityLp_ae := Eventually.of_forall hrho_ae,
      relDensityLp_zero := by rw [Complex.ofReal_zero, zero_smul, add_zero],
      hasDerivAt_relDensityLp := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const v).const_add
          (Lp.const 2 twoStateMeasure (1 : ℂ)),
      genFam_zero := by
        rw [W.generator_def, Complex.ofReal_zero, zero_smul, add_zero]
        exact (LinearPMap.ext hA_dom fun x hx _ ↦ (hA_apply x hx).symm ▸ rfl).symm,
      core_le_dom := fun _ _ ↦ ⟨by rw [W.generator_def, hA_dom]; trivial, trivial⟩,
      core_mem_genFam_dom := fun _ _ ↦ Eventually.of_forall fun _ ↦ trivial,
      hasDerivAt_genFam := fun u _ ↦ by
        have heq : (fun ε : ℝ ↦ evalPMap (((K + (ε : ℂ) • B : Lp ℂ 2 twoStateMeasure →L[ℂ]
            Lp ℂ 2 twoStateMeasure) : Lp ℂ 2 twoStateMeasure →ₗ[ℂ]
            Lp ℂ 2 twoStateMeasure).toPMap ⊤) u) = fun ε : ℝ ↦ K u + (ε : ℂ) • B u :=
          funext fun ε ↦ by rw [evalPMap_of_mem _ trivial]; rfl
        rw [heq]; simpa using (Complex.ofRealCLM.hasDerivAt.smul_const (B u)).const_add (K u),
      stationary_eventually := fun u _ ↦ Filter.Eventually.mono
        (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun ε hε ↦ by
          have hstat : ∫ x, ((evalPMap (((K + (ε : ℂ) • B : Lp ℂ 2 twoStateMeasure →L[ℂ]
              Lp ℂ 2 twoStateMeasure) : Lp ℂ 2 twoStateMeasure →ₗ[ℂ]
              Lp ℂ 2 twoStateMeasure).toPMap ⊤) u : Lp ℂ 2 twoStateMeasure) : Fin 2 → ℂ) x
              ∂(twoStateMeasure.withDensity (fun x ↦ ENNReal.ofReal (1 + ε * (vFun x).re))) =
              pairL2 twoStateMeasure (Lp.const 2 twoStateMeasure 1 + (ε : ℂ) • v)
                (K u + (ε : ℂ) • B u) := by
            rw [evalPMap_of_mem _ trivial]
            exact integral_withDensity_eq_pairL2 (hnn ε hε) rfl (hrho_ae ε)
          have hK_eq : K u = (-pairL2 twoStateMeasure v u) • v := by
            calc K u = -(u - P0 u) := rfl
              _ = -((P0 u + pairL2 twoStateMeasure v u • v) - P0 u) := by nth_rw 1 [hdecomp u]
              _ = (-pairL2 twoStateMeasure v u) • v := by rw [add_sub_cancel_left, neg_smul]
          have hB_eq : B u = pairL2 twoStateMeasure v u • Lp.const 2 twoStateMeasure 1 := by
            simp [B, pairL2BL_apply]
          rw [hstat]; simp only [pairL2_add_left, pairL2_add_right, pairL2_const_one_left,
            pairL2_smul_left, pairL2_smul_right, hK_eq, hB_eq, map_add, map_smul, smul_eq_mul,
            hv_mean, l2Mean_const, pairL2_const_one_right, hv_norm2]; ring }
  have hdom : W.generator.domain ≤ P.pertOp.domain := fun _ _ ↦ trivial
  have hvc : centeredObs twoStateMeasure v = v := by
    rw [centeredObs_def, centeringProj_apply, hv_mean, map_zero, sub_zero]
  have hpv : ∀ j : Fin W.numBlocks, (W.nilp j ^ 0 * W.proj j) v = v := fun j ↦ by
    rw [pow_zero, one_mul, W.proj_def, W.generator_def]
    dsimp [W]; rw [hP_eq]; change P1 v = v; simp [P1, K, P0, centeringProj_apply, hv_mean]
  have hres1 : ∀ j : Fin W.numBlocks, rpResponseResidue W P.pertOp v j 0
      (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs twoStateMeasure v) j 0)) = 1 :=
    fun j ↦ by
      rw [rpResponseResidue_def, perturbationFunctional_def]
      have hsub : (⟨(W.nilp j ^ 0 * W.proj j) (centeredObs twoStateMeasure v),
          hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs twoStateMeasure v) j 0)⟩ :
          P.pertOp.domain) = ⟨v, trivial⟩ := Subtype.ext (by
        change (W.nilp j ^ 0 * W.proj j) (centeredObs twoStateMeasure v) = v; rw [hvc, hpv j])
      rw [hsub]; change l2Mean twoStateMeasure (B v) = 1
      simp [B, pairL2BL_apply, hv_norm2, l2Mean_const]
  refine ⟨W, P, v, hdom, rfl, fun j ↦ ⟨rfl, rfl, ⟨0, Finset.mem_range.mpr
    (W.isFinitePole j).one_le_order, by simp [hres1 j]⟩, hres1 j⟩, ?_⟩
  rw [PerturbedInvariantCurve.deriv_integral_eq_rp_sensitivity P hdom (by trivial)]
  have hsum : (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
      ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) * rpResponseResidue W P.pertOp v j k
        (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs twoStateMeasure v) j k))) = 1 := by
    rw [Finset.sum_congr rfl fun j _ ↦ by
      rw [show W.order j = 1 from rfl, Finset.sum_range_one, zero_add, pow_one,
        show W.resonance j = -1 from rfl, hres1 j]]
    simp
  have hrem0 : W.poissonRemainder (centeredObs twoStateMeasure v) = 0 := by
    rw [W.poissonRemainder_def]; simp only [neg_eq_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [W.remainderOp_def]; simp only [W.op_def, W.generator_def]
    change (S.complexLinearOperator hS t.toNNReal - P0 -
      ∑ j : Fin 1, rpBlockExp A (-1) 1 (t : ℂ)) (centeredObs twoStateMeasure v) = 0
    rw [hrem_zero t ht.le, _root_.zero_apply]
  have hpert0 : perturbationFunctional twoStateMeasure P.pertOp
      (W.poissonRemainder (centeredObs twoStateMeasure v))
      (hdom (W.poissonRemainder_centeredObs_mem_domain v)) = 0 := by
    rw [perturbationFunctional_def]
    have hsub : (⟨W.poissonRemainder (centeredObs twoStateMeasure v),
        hdom (W.poissonRemainder_centeredObs_mem_domain v)⟩ : P.pertOp.domain) = 0 :=
      Subtype.ext hrem0
    rw [hsub, P.pertOp.map_zero, map_zero]
  rw [hsum, hpert0, sub_zero]

end Witnesses

end Papers.arxiv_2609_02614

end
