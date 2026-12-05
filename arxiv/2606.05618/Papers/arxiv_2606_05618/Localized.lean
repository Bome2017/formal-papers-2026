module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Zolman, Sajeda Mokbel, Samuel E.
   Otto, Steven L. Brunton, "Uncovering Extreme Event Mechanisms for Prediction and Control with
   Sensitivity-Balanced Projections", arXiv:2606.05618 (v1), https://arxiv.org/abs/2606.05618v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Localized Sensitivity-Balanced Projections and Symmetric-Space Signal Reconstruction

This module formalizes localized sensitivity-balanced signal reconstruction on symmetric spaces,
translation-equivariant sliding cross-correlation filters and feedback controllers, and the
moving-frame Gaussian localized wave-energy functional for the Modified Nonlinear Schrödinger
(MNLS) system from `arXiv:2606.05618v1` (Sections 2.1–2.3, Section 3.3, and Supplementary Sections
S-2 and S-5), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_05618.EpsReconstructsOn`, `LocallyEpsReconstructs`,
  `GloballyEpsReconstructs`: pointwise $\varepsilon$-reconstruction on subsets, neighborhoods of a
  reference point $\eta_{\mathrm{ref}}$, and the full spatial domain $\Omega$.
- `Papers.arxiv_2606_05618.localProjOp`, `localProjOp_eq_lp_inner`, `continuousL2Signals`,
  `continuousL2Signals_smul_mem`: finite-rank $L^2(\Omega, \mu)$ local projection operator, its
  representation via canonical `MeasureTheory.Lp ℝ 2 μ` inner products, and $G$-invariance of the
  continuous square-integrable signal class $\mathcal{C}(\Omega) \cap L^2(\Omega, \mu)$.
- `Papers.arxiv_2606_05618.groupCorrelation`, `groupCorrelationVec`, `globalReconOp`,
  `groupCorrelation_eq_integral_smul`, `globalReconOp_eq_localProjOp_smul`,
  `global_eps_reconstructs_of_local`, `exists_global_eps_reconstructs_of_isPretransitive`:
  group-transformed correlation $\psi \star_G x$, single-point global reconstruction
  $\Phi(\eta_{\mathrm{ref}}) \cdot (\Psi \star_G x)(g_\eta)$, and global $\varepsilon$-accuracy on
  $G$-invariant signal families over symmetric spaces with $G$-invariant measure.
- `Papers.arxiv_2606_05618.crossCorrelation`, `crossCorrelationVec`,
  `translationGlobalReconOp`, `translation_global_eps_reconstructs_of_local`,
  `localizedNonlinearFilter`, `localizedFeedbackControl`: additive translation specialization,
  sliding nonlinear decision filters, localized feedback lift, and spatial shift equivariance.
- `Papers.arxiv_2606_05618.movingGaussianKernel`, `integral_movingGaussianKernel`,
  `localizedWaveEnergy`, `localizedWaveQoiTrajectory`: normalized moving-frame Gaussian bump and
  localized wave-energy quantity of interest for dispersive wave packets.
- `Papers.arxiv_2606_05618.torusHarmonic_global_eps_reconstructs`,
  `circleHarmonic_exists_global_eps_reconstructs`: intended-domain non-vacuity witnesses on the
  periodic 1-torus `AddCircle (2 * Real.pi)` and the compact rotation group `Circle`.

## Source correspondence

- `arXiv:2606.05618v1`, Supplementary Section S-2, Definition S-2.1 (`app.tex:66-69`):
  `EpsReconstructsOn`, `LocallyEpsReconstructs`, `GloballyEpsReconstructs`.
- `arXiv:2606.05618v1`, Supplementary Section S-2, Eq. (S-5) and signal class
  (`app.tex:52, 71-76`):
  `continuousL2Signals`, `continuousL2Signals_smul_mem`, `localProjOp`, `localProjOp_eq_lp_inner`.
- `arXiv:2606.05618v1`, Supplementary Section S-2, Proposition S-2.2 and Eqs. (S-6)–(S-8)
  (`app.tex:79-137`): `groupCorrelation`, `groupCorrelationVec`, `globalReconOp`,
  `globalReconOp_eq_sum`, `groupCorrelation_eq_integral_smul`,
  `globalReconOp_eq_localProjOp_smul`, `global_eps_reconstructs_of_local`,
  `global_eps_reconstructs_of_locallyEpsReconstructs`,
  `exists_global_eps_reconstructs_of_isPretransitive`,
  `exists_global_eps_reconstructs_of_locallyEpsReconstructs`.
- `arXiv:2606.05618v1`, Sections 2.1–2.3, Eqs. (5)–(6), (9) (`main.tex:350-407`) and Supplementary
  Sections S-5B–S-5C (`app.tex:595-615`): `crossCorrelation`, `crossCorrelationVec`,
  `translationGlobalReconOp`, `translation_global_eps_reconstructs_of_local`,
  `localizedNonlinearFilter`, `localizedFeedbackControl`, `localizedNonlinearFilter_shift`,
  `localizedFeedbackControl_shift`.
- `arXiv:2606.05618v1`, Section 3.3, Eq. (11) (`main.tex:591-602`) and Supplementary Section S-5
  (`app.tex:525-532, 574-578`): `movingGaussianKernel`, `integral_movingGaussianKernel`,
  `localizedWaveEnergy`, `localizedWaveEnergy_shift`, `localizedWaveQoiTrajectory`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_05618

/-! ### 1. Pointwise, Local, and Global $\varepsilon$-Reconstruction -/

section EpsReconstruction

/-- An operator `P` $\varepsilon$-reconstructs a real-valued signal `x` on a subset `U ⊆ Ω` when
`|P x η - x η| < ε` for every point `η ∈ U`. -/
def EpsReconstructsOn {Ω : Type*} (P : (Ω → ℝ) → Ω → ℝ) (ε : ℝ) (U : Set Ω) (x : Ω → ℝ) : Prop :=
  ∀ η ∈ U, |P x η - x η| < ε

/-- Definitional expansion of `EpsReconstructsOn`. -/
theorem epsReconstructsOn_def {Ω : Type*} (P : (Ω → ℝ) → Ω → ℝ) (ε : ℝ) (U : Set Ω)
    (x : Ω → ℝ) :
    EpsReconstructsOn P ε U x = (∀ η ∈ U, |P x η - x η| < ε) := rfl

/-- Pointwise characterization of `EpsReconstructsOn`. -/
@[simp, grind =]
theorem epsReconstructsOn_iff {Ω : Type*} (P : (Ω → ℝ) → Ω → ℝ) (ε : ℝ) (U : Set Ω)
    (x : Ω → ℝ) :
    EpsReconstructsOn P ε U x ↔ ∀ η ∈ U, |P x η - x η| < ε := Iff.rfl

/-- Subset monotonicity of `EpsReconstructsOn`. -/
theorem EpsReconstructsOn.mono_set {Ω : Type*} {P : (Ω → ℝ) → Ω → ℝ} {ε : ℝ} {U V : Set Ω}
    {x : Ω → ℝ} (h : EpsReconstructsOn P ε U x) (hVU : V ⊆ U) :
    EpsReconstructsOn P ε V x :=
  fun η hη ↦ h η (hVU hη)

/-- Tolerance monotonicity of `EpsReconstructsOn`. -/
theorem EpsReconstructsOn.mono_eps {Ω : Type*} {P : (Ω → ℝ) → Ω → ℝ} {ε₁ ε₂ : ℝ} {U : Set Ω}
    {x : Ω → ℝ} (h : EpsReconstructsOn P ε₁ U x) (hε : ε₁ ≤ ε₂) :
    EpsReconstructsOn P ε₂ U x :=
  fun η hη ↦ (h η hη).trans_le hε

/-- Any tolerance $\varepsilon$ witnessing $\varepsilon$-reconstruction on a nonempty set is
strictly positive. -/
theorem EpsReconstructsOn.eps_pos {Ω : Type*} {P : (Ω → ℝ) → Ω → ℝ} {ε : ℝ} {U : Set Ω}
    {x : Ω → ℝ} (h : EpsReconstructsOn P ε U x) (hU : U.Nonempty) :
    0 < ε := by
  rcases hU with ⟨η, hη⟩
  exact (abs_nonneg _).trans_lt (h η hη)

/-- An operator `P` locally $\varepsilon$-reconstructs `x` near a reference point `η_ref` if there
exists a neighborhood `U ∈ nhds η_ref` on which `P` $\varepsilon$-reconstructs `x`. -/
def LocallyEpsReconstructs {Ω : Type*} [TopologicalSpace Ω] (P : (Ω → ℝ) → Ω → ℝ) (ε : ℝ)
    (η_ref : Ω) (x : Ω → ℝ) : Prop :=
  ∃ U ∈ nhds η_ref, EpsReconstructsOn P ε U x

/-- Definitional expansion of `LocallyEpsReconstructs`. -/
theorem locallyEpsReconstructs_def {Ω : Type*} [TopologicalSpace Ω] (P : (Ω → ℝ) → Ω → ℝ) (ε : ℝ)
    (η_ref : Ω) (x : Ω → ℝ) :
    LocallyEpsReconstructs P ε η_ref x = ∃ U ∈ nhds η_ref, EpsReconstructsOn P ε U x := rfl

/-- Neighborhood characterization of `LocallyEpsReconstructs`. -/
@[simp, grind =]
theorem locallyEpsReconstructs_iff {Ω : Type*} [TopologicalSpace Ω] (P : (Ω → ℝ) → Ω → ℝ) (ε : ℝ)
    (η_ref : Ω) (x : Ω → ℝ) :
    LocallyEpsReconstructs P ε η_ref x ↔ ∃ U ∈ nhds η_ref, ∀ η ∈ U, |P x η - x η| < ε :=
  Iff.rfl

/-- Reconstruction on a given neighborhood `U ∈ nhds η_ref` implies `LocallyEpsReconstructs`. -/
theorem EpsReconstructsOn.locallyEpsReconstructs {Ω : Type*} [TopologicalSpace Ω]
    {P : (Ω → ℝ) → Ω → ℝ} {ε : ℝ} {U : Set Ω} {η_ref : Ω} {x : Ω → ℝ}
    (h : EpsReconstructsOn P ε U x) (hU : U ∈ nhds η_ref) :
    LocallyEpsReconstructs P ε η_ref x :=
  ⟨U, hU, h⟩

/-- Local $\varepsilon$-reconstruction near `η_ref` implies the pointwise error bound
`|P x η_ref - x η_ref| < ε` at the reference point itself. -/
theorem LocallyEpsReconstructs.abs_sub_lt_at_ref {Ω : Type*} [TopologicalSpace Ω]
    {P : (Ω → ℝ) → Ω → ℝ} {ε : ℝ} {η_ref : Ω} {x : Ω → ℝ}
    (h : LocallyEpsReconstructs P ε η_ref x) :
    |P x η_ref - x η_ref| < ε := by
  rcases h with ⟨U, hU, hrec⟩
  exact hrec η_ref (mem_of_mem_nhds hU)

/-- Local $\varepsilon$-reconstruction near `η_ref` forces `0 < ε`. -/
theorem LocallyEpsReconstructs.eps_pos {Ω : Type*} [TopologicalSpace Ω]
    {P : (Ω → ℝ) → Ω → ℝ} {ε : ℝ} {η_ref : Ω} {x : Ω → ℝ}
    (h : LocallyEpsReconstructs P ε η_ref x) :
    0 < ε :=
  (abs_nonneg _).trans_lt h.abs_sub_lt_at_ref

/-- Tolerance monotonicity of `LocallyEpsReconstructs`. -/
theorem LocallyEpsReconstructs.mono_eps {Ω : Type*} [TopologicalSpace Ω]
    {P : (Ω → ℝ) → Ω → ℝ} {ε₁ ε₂ : ℝ} {η_ref : Ω} {x : Ω → ℝ}
    (h : LocallyEpsReconstructs P ε₁ η_ref x) (hε : ε₁ ≤ ε₂) :
    LocallyEpsReconstructs P ε₂ η_ref x := by
  rcases h with ⟨U, hU, hrec⟩
  exact ⟨U, hU, hrec.mono_eps hε⟩

/-- An operator `P` globally $\varepsilon$-reconstructs `x` when `P` $\varepsilon$-reconstructs
`x` across `Set.univ : Set Ω`. -/
def GloballyEpsReconstructs {Ω : Type*} (P : (Ω → ℝ) → Ω → ℝ) (ε : ℝ) (x : Ω → ℝ) : Prop :=
  EpsReconstructsOn P ε Set.univ x

/-- Definitional expansion of `GloballyEpsReconstructs`. -/
theorem globallyEpsReconstructs_def {Ω : Type*} (P : (Ω → ℝ) → Ω → ℝ) (ε : ℝ) (x : Ω → ℝ) :
    GloballyEpsReconstructs P ε x = EpsReconstructsOn P ε Set.univ x := rfl

/-- Uniform pointwise characterization of `GloballyEpsReconstructs`. -/
@[simp, grind =]
theorem globallyEpsReconstructs_iff {Ω : Type*} (P : (Ω → ℝ) → Ω → ℝ) (ε : ℝ) (x : Ω → ℝ) :
    GloballyEpsReconstructs P ε x ↔ ∀ η : Ω, |P x η - x η| < ε := by
  simp [GloballyEpsReconstructs]

/-- Global $\varepsilon$-reconstruction implies $\varepsilon$-reconstruction on every subset
`U ⊆ Ω`. -/
theorem GloballyEpsReconstructs.epsReconstructsOn {Ω : Type*} {P : (Ω → ℝ) → Ω → ℝ} {ε : ℝ}
    {x : Ω → ℝ} (h : GloballyEpsReconstructs P ε x) (U : Set Ω) :
    EpsReconstructsOn P ε U x :=
  h.mono_set (Set.subset_univ U)

/-- Global $\varepsilon$-reconstruction implies local $\varepsilon$-reconstruction near every
reference point `η_ref : Ω`. -/
theorem GloballyEpsReconstructs.locallyEpsReconstructs {Ω : Type*} [TopologicalSpace Ω]
    {P : (Ω → ℝ) → Ω → ℝ} {ε : ℝ} {x : Ω → ℝ} (h : GloballyEpsReconstructs P ε x) (η_ref : Ω) :
    LocallyEpsReconstructs P ε η_ref x :=
  ⟨Set.univ, Filter.univ_mem, h⟩

/-- Global $\varepsilon$-reconstruction on a nonempty domain forces `0 < ε`. -/
theorem GloballyEpsReconstructs.eps_pos {Ω : Type*} [Nonempty Ω] {P : (Ω → ℝ) → Ω → ℝ} {ε : ℝ}
    {x : Ω → ℝ} (h : GloballyEpsReconstructs P ε x) :
    0 < ε :=
  EpsReconstructsOn.eps_pos h Set.univ_nonempty

end EpsReconstruction

/-! ### 2. Local $L^2(\Omega, \mu)$ Projection and Continuous-$L^2$ Signal Space -/

section LocalProjection

/-- Finite-rank $L^2(\Omega, \mu)$ projection operator
`P(x)(η) = ∑ k : Fin r, Φ k η * ∫ ξ, Ψ k ξ * x ξ ∂μ` built from primal modes `Φ` and dual
sensing modes `Ψ`. -/
noncomputable def localProjOp {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) : ℝ :=
  ∑ k : Fin r, Φ k η * ∫ ξ, Ψ k ξ * x ξ ∂μ

/-- Definitional expansion of `localProjOp`. -/
theorem localProjOp_def {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) :
    localProjOp μ Φ Ψ = fun x η ↦ ∑ k : Fin r, Φ k η * ∫ ξ, Ψ k ξ * x ξ ∂μ := rfl

/-- Pointwise evaluation of `localProjOp`. -/
@[simp, grind =]
theorem localProjOp_apply {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) :
    localProjOp μ Φ Ψ x η = ∑ k : Fin r, Φ k η * ∫ ξ, Ψ k ξ * x ξ ∂μ := rfl

/-- The local projection operator maps the zero signal to zero. -/
theorem localProjOp_zero {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (η : Ω) :
    localProjOp μ Φ Ψ 0 η = 0 := by
  simp [localProjOp_apply]

/-- Homogeneous scaling of `localProjOp` with respect to scalar multiples of the input signal. -/
theorem localProjOp_smul {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (c : ℝ) (x : Ω → ℝ) (η : Ω) :
    localProjOp μ Φ Ψ (fun ξ ↦ c * x ξ) η = c * localProjOp μ Φ Ψ x η := by
  rw [localProjOp_apply, localProjOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (fun ξ ↦ Ψ k ξ * (c * x ξ)) = fun ξ ↦ c * (Ψ k ξ * x ξ) := by
    ext ξ; ring
  rw [hmul, MeasureTheory.integral_const_mul]
  ring

/-- Representation of `localProjOp` in terms of the Hilbert-space inner product on
`MeasureTheory.Lp ℝ 2 μ` whenever the dual modes `Ψ k` and signal `x` belong to
$L^2(\Omega, \mu)$. -/
theorem localProjOp_eq_lp_inner {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω)
    (hΨ : ∀ k : Fin r, MeasureTheory.MemLp (Ψ k) 2 μ) (hx : MeasureTheory.MemLp x 2 μ) :
    localProjOp μ Φ Ψ x η =
      ∑ k : Fin r,
        Φ k η * @inner ℝ (MeasureTheory.Lp ℝ 2 μ) _ ((hΨ k).toLp (Ψ k)) (hx.toLp x) := by
  rw [localProjOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (Φ k η * ·) ?_
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [(hΨ k).coeFn_toLp, hx.coeFn_toLp] with ξ hΨξ hxξ
  rw [hΨξ, hxξ, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Space $\mathcal{C}(\Omega) \cap L^2(\Omega, \mu)$ of real-valued signals on $\Omega$ that are
both continuous and square-integrable with respect to $\mu$. -/
def continuousL2Signals (Ω : Type*) [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) : Set (Ω → ℝ) :=
  {x | Continuous x ∧ MeasureTheory.MemLp x 2 μ}

/-- Definitional expansion of `continuousL2Signals`. -/
theorem continuousL2Signals_def (Ω : Type*) [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) :
    continuousL2Signals Ω μ = {x | Continuous x ∧ MeasureTheory.MemLp x 2 μ} := rfl

/-- Membership characterization for `continuousL2Signals`. -/
@[simp, grind =]
theorem mem_continuousL2Signals_iff {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {x : Ω → ℝ} :
    x ∈ continuousL2Signals Ω μ ↔ Continuous x ∧ MeasureTheory.MemLp x 2 μ := Iff.rfl

/-- Closure of $\mathcal{C}(\Omega) \cap L^2(\Omega, \mu)$ under precomposition by a continuous,
measurable, measure-preserving group action `x ↦ (ξ ↦ x (g • ξ))`. -/
theorem continuousL2Signals_smul_mem {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [MulAction G Ω] [ContinuousConstSMul G Ω] [MeasurableConstSMul G Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.SMulInvariantMeasure G Ω μ]
    {x : Ω → ℝ} (hx : x ∈ continuousL2Signals Ω μ) (g : G) :
    (fun ξ ↦ x (g • ξ)) ∈ continuousL2Signals Ω μ :=
  ⟨hx.1.comp (continuous_const_smul g),
    hx.2.comp_measurePreserving (MeasureTheory.measurePreserving_smul g μ)⟩

end LocalProjection

/-! ### 3. Group-Transformed Correlation and Symmetric-Space Reconstruction -/

section GroupReconstruction

/-- Group-transformed correlation `(ψ ⋆_G x)(g) = ∫ η, ψ (g⁻¹ • η) * x η ∂μ` of a filter mode `ψ`
against a signal `x` at group element `g : G`. -/
noncomputable def groupCorrelation {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    (μ : MeasureTheory.Measure Ω) (ψ x : Ω → ℝ) (g : G) : ℝ :=
  ∫ η, ψ (g⁻¹ • η) * x η ∂μ

/-- Definitional expansion of `groupCorrelation`. -/
theorem groupCorrelation_def {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    (μ : MeasureTheory.Measure Ω) (ψ x : Ω → ℝ) :
    groupCorrelation μ ψ x = fun (g : G) ↦ ∫ η, ψ (g⁻¹ • η) * x η ∂μ := rfl

/-- Pointwise evaluation of `groupCorrelation`. -/
@[simp, grind =]
theorem groupCorrelation_apply {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    (μ : MeasureTheory.Measure Ω) (ψ x : Ω → ℝ) (g : G) :
    groupCorrelation μ ψ x g = ∫ η, ψ (g⁻¹ • η) * x η ∂μ := rfl

/-- Evaluating `groupCorrelation` at `1 : G` recovers the unweighted $L^2(\Omega, \mu)$ pairing.
-/
theorem groupCorrelation_one {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    (μ : MeasureTheory.Measure Ω) (ψ x : Ω → ℝ) :
    groupCorrelation μ ψ x (1 : G) = ∫ η, ψ η * x η ∂μ := by
  simp [groupCorrelation_apply]

/-- Vector of group-transformed correlations `(Ψ ⋆_G x)(g) : Fin r → ℝ` across `r` sensing modes.
-/
noncomputable def groupCorrelationVec {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (g : G) :
    Fin r → ℝ :=
  fun k ↦ groupCorrelation μ (Ψ k) x g

/-- Definitional expansion of `groupCorrelationVec`. -/
theorem groupCorrelationVec_def {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Ψ : Fin r → Ω → ℝ) :
    groupCorrelationVec μ Ψ = fun x (g : G) k ↦ groupCorrelation μ (Ψ k) x g := rfl

/-- Componentwise evaluation of `groupCorrelationVec`. -/
@[simp, grind =]
theorem groupCorrelationVec_apply {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (g : G) (k : Fin r) :
    groupCorrelationVec μ Ψ x g k = groupCorrelation μ (Ψ k) x g := rfl

/-- Global symmetric-space signal reconstruction operator
`P_global(x)(η) = Φ(η_ref) · (Ψ ⋆_G x)(g_of η)` using primal modes evaluated solely at the
reference point `η_ref` and a group section `g_of : Ω → G`. -/
noncomputable def globalReconOp {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (η_ref : Ω) (g_of : Ω → G)
    (x : Ω → ℝ) (η : Ω) : ℝ :=
  dotProduct (fun k ↦ Φ k η_ref) (groupCorrelationVec μ Ψ x (g_of η))

/-- Definitional expansion of `globalReconOp`. -/
theorem globalReconOp_def {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (η_ref : Ω) (g_of : Ω → G) :
    globalReconOp μ Φ Ψ η_ref g_of =
      fun x η ↦ dotProduct (fun k ↦ Φ k η_ref) (groupCorrelationVec μ Ψ x (g_of η)) := rfl

/-- Pointwise evaluation of `globalReconOp`. -/
@[simp, grind =]
theorem globalReconOp_apply {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (η_ref : Ω) (g_of : Ω → G)
    (x : Ω → ℝ) (η : Ω) :
    globalReconOp μ Φ Ψ η_ref g_of x η =
      dotProduct (fun k ↦ Φ k η_ref) (groupCorrelationVec μ Ψ x (g_of η)) := rfl

/-- Equivalence between the dot-product form and explicit modal sum of `globalReconOp`. -/
theorem globalReconOp_eq_sum {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (η_ref : Ω) (g_of : Ω → G)
    (x : Ω → ℝ) (η : Ω) :
    globalReconOp μ Φ Ψ η_ref g_of x η =
      ∑ k : Fin r, Φ k η_ref * groupCorrelation μ (Ψ k) x (g_of η) := by
  simp [globalReconOp_apply, dotProduct]

/-- Change-of-variables identity `(ψ ⋆_G x)(g) = ∫ ξ, ψ ξ * x (g • ξ) ∂μ` for a $G$-invariant
measure `μ`, transforming inverse-shifted filter modes into forward-shifted signals. -/
theorem groupCorrelation_eq_integral_smul {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SMulInvariantMeasure G Ω μ] (ψ x : Ω → ℝ) (g : G) :
    groupCorrelation μ ψ x g = ∫ ξ, ψ ξ * x (g • ξ) ∂μ := by
  rw [groupCorrelation_apply,
    ← MeasureTheory.integral_smul_eq_self (μ := μ) (g := g) (fun η ↦ ψ (g⁻¹ • η) * x η)]
  simp [inv_smul_smul]

/-- Left-shift equivariance of `groupCorrelation` under `x ↦ (η ↦ x (h⁻¹ • η))`. -/
theorem groupCorrelation_smul_inv {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SMulInvariantMeasure G Ω μ] (ψ x : Ω → ℝ) (h g : G) :
    groupCorrelation μ ψ (fun η ↦ x (h⁻¹ • η)) g = groupCorrelation μ ψ x (h⁻¹ * g) := by
  rw [groupCorrelation_eq_integral_smul, groupCorrelation_eq_integral_smul]
  simp [mul_smul]

/-- Under a $G$-invariant measure `μ`, evaluating `globalReconOp` at `η` coincides with evaluating
the local projection `localProjOp` of the group-shifted signal `ξ ↦ x (g_of η • ξ)` at `η_ref`. -/
theorem globalReconOp_eq_localProjOp_smul {G Ω : Type*} [Group G] [MeasurableSpace Ω]
    [MulAction G Ω] [MeasurableConstSMul G Ω] {r : ℕ} (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SMulInvariantMeasure G Ω μ] (Φ Ψ : Fin r → Ω → ℝ) (η_ref : Ω) (g_of : Ω → G)
    (x : Ω → ℝ) (η : Ω) :
    globalReconOp μ Φ Ψ η_ref g_of x η =
      localProjOp μ Φ Ψ (fun ξ ↦ x (g_of η • ξ)) η_ref := by
  rw [globalReconOp_eq_sum, localProjOp_apply]
  simp_rw [groupCorrelation_eq_integral_smul]

/-- Global symmetric-space $\varepsilon$-reconstruction from local $\varepsilon$-reconstruction:
if a signal class `𝒳` is closed under `G`-shifts `x ↦ (ξ ↦ x (g • ξ))`, `localProjOp μ Φ Ψ`
locally $\varepsilon$-reconstructs every signal in `𝒳` near `η_ref`, `μ` is $G$-invariant, and
`g_of η • η_ref = η` for all `η : Ω`, then `globalReconOp μ Φ Ψ η_ref g_of` globally
$\varepsilon$-reconstructs every `x ∈ 𝒳`. -/
theorem global_eps_reconstructs_of_locallyEpsReconstructs {G Ω : Type*} [Group G]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) [MeasureTheory.SMulInvariantMeasure G Ω μ]
    (Φ Ψ : Fin r → Ω → ℝ) (η_ref : Ω) (g_of : Ω → G) {𝒳 : Set (Ω → ℝ)} {ε : ℝ}
    (h𝒳_inv : ∀ x ∈ 𝒳, ∀ g : G, (fun ξ ↦ x (g • ξ)) ∈ 𝒳)
    (hg : ∀ η : Ω, g_of η • η_ref = η)
    (hloc : ∀ x ∈ 𝒳, LocallyEpsReconstructs (localProjOp μ Φ Ψ) ε η_ref x)
    {x : Ω → ℝ} (hx : x ∈ 𝒳) :
    GloballyEpsReconstructs (globalReconOp μ Φ Ψ η_ref g_of) ε x := by
  rw [globallyEpsReconstructs_iff]
  intro η
  let y : Ω → ℝ := fun ξ ↦ x (g_of η • ξ)
  have hy_mem : y ∈ 𝒳 := h𝒳_inv x hx (g_of η)
  have hy_at_ref : |localProjOp μ Φ Ψ y η_ref - y η_ref| < ε :=
    (hloc y hy_mem).abs_sub_lt_at_ref
  have hy_eval : y η_ref = x η := by
    dsimp [y]
    rw [hg η]
  rw [globalReconOp_eq_localProjOp_smul, ← hy_eval]
  exact hy_at_ref

/-- Global symmetric-space $\varepsilon$-reconstruction from uniform $\varepsilon$-reconstruction
on a fixed neighborhood `U ∈ nhds η_ref` for all `x ∈ 𝒳`. -/
theorem global_eps_reconstructs_of_local {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.SMulInvariantMeasure G Ω μ]
    (Φ Ψ : Fin r → Ω → ℝ) (η_ref : Ω) (g_of : Ω → G) {𝒳 : Set (Ω → ℝ)} {U : Set Ω} {ε : ℝ}
    (h𝒳_inv : ∀ x ∈ 𝒳, ∀ g : G, (fun ξ ↦ x (g • ξ)) ∈ 𝒳)
    (hU : U ∈ nhds η_ref)
    (hg : ∀ η : Ω, g_of η • η_ref = η)
    (hloc : ∀ x ∈ 𝒳, EpsReconstructsOn (localProjOp μ Φ Ψ) ε U x)
    {x : Ω → ℝ} (hx : x ∈ 𝒳) :
    GloballyEpsReconstructs (globalReconOp μ Φ Ψ η_ref g_of) ε x :=
  global_eps_reconstructs_of_locallyEpsReconstructs μ Φ Ψ η_ref g_of h𝒳_inv hg
    (fun z hz ↦ (hloc z hz).locallyEpsReconstructs hU) hx

/-- On a space with a transitive `G`-action (`MulAction.IsPretransitive G Ω`) and $G$-invariant
measure `μ`, uniform $\varepsilon$-reconstruction on a neighborhood `U ∈ nhds η_ref` across a
$G$-invariant family `𝒳` yields a group section `g_of : Ω → G` sending `η_ref` to each `η` such
that `globalReconOp μ Φ Ψ η_ref g_of` globally $\varepsilon$-reconstructs every `x ∈ 𝒳`. -/
theorem exists_global_eps_reconstructs_of_isPretransitive {G Ω : Type*} [Group G]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω]
    [MulAction.IsPretransitive G Ω] {r : ℕ} (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SMulInvariantMeasure G Ω μ] (Φ Ψ : Fin r → Ω → ℝ) (η_ref : Ω)
    {𝒳 : Set (Ω → ℝ)} {U : Set Ω} {ε : ℝ}
    (h𝒳_inv : ∀ x ∈ 𝒳, ∀ g : G, (fun ξ ↦ x (g • ξ)) ∈ 𝒳)
    (hU : U ∈ nhds η_ref)
    (hloc : ∀ x ∈ 𝒳, EpsReconstructsOn (localProjOp μ Φ Ψ) ε U x) :
    ∃ g_of : Ω → G, (∀ η : Ω, g_of η • η_ref = η) ∧
      ∀ x ∈ 𝒳, GloballyEpsReconstructs (globalReconOp μ Φ Ψ η_ref g_of) ε x := by
  choose g_of hg using fun η : Ω ↦ MulAction.exists_smul_eq G η_ref η
  exact ⟨g_of, hg, fun x hx ↦
    global_eps_reconstructs_of_local μ Φ Ψ η_ref g_of h𝒳_inv hU hg hloc hx⟩

/-- Variant of `exists_global_eps_reconstructs_of_isPretransitive` assuming pointwise-varying
neighborhood witnesses `LocallyEpsReconstructs (localProjOp μ Φ Ψ) ε η_ref x` for `x ∈ 𝒳`. -/
theorem exists_global_eps_reconstructs_of_locallyEpsReconstructs {G Ω : Type*} [Group G]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [MulAction G Ω] [MeasurableConstSMul G Ω]
    [MulAction.IsPretransitive G Ω] {r : ℕ} (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SMulInvariantMeasure G Ω μ] (Φ Ψ : Fin r → Ω → ℝ) (η_ref : Ω)
    {𝒳 : Set (Ω → ℝ)} {ε : ℝ}
    (h𝒳_inv : ∀ x ∈ 𝒳, ∀ g : G, (fun ξ ↦ x (g • ξ)) ∈ 𝒳)
    (hloc : ∀ x ∈ 𝒳, LocallyEpsReconstructs (localProjOp μ Φ Ψ) ε η_ref x) :
    ∃ g_of : Ω → G, (∀ η : Ω, g_of η • η_ref = η) ∧
      ∀ x ∈ 𝒳, GloballyEpsReconstructs (globalReconOp μ Φ Ψ η_ref g_of) ε x := by
  choose g_of hg using fun η : Ω ↦ MulAction.exists_smul_eq G η_ref η
  exact ⟨g_of, hg, fun x hx ↦
    global_eps_reconstructs_of_locallyEpsReconstructs μ Φ Ψ η_ref g_of h𝒳_inv hg hloc hx⟩

end GroupReconstruction

/-! ### 4. Translation Specialization, Nonlinear Filter, and Localized Feedback Control -/

section TranslationSpecialization

/-- Spatial cross-correlation `(ψ ⋆ x)(η) = ∫ ζ, ψ (ζ - η) * x ζ ∂μ` on an additive commutative
group `Ω`. -/
noncomputable def crossCorrelation {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (ψ x : Ω → ℝ) (η : Ω) : ℝ :=
  ∫ ζ, ψ (ζ - η) * x ζ ∂μ

/-- Definitional expansion of `crossCorrelation`. -/
theorem crossCorrelation_def {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (ψ x : Ω → ℝ) :
    crossCorrelation μ ψ x = fun η ↦ ∫ ζ, ψ (ζ - η) * x ζ ∂μ := rfl

/-- Pointwise evaluation of `crossCorrelation`. -/
@[simp, grind =]
theorem crossCorrelation_apply {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (ψ x : Ω → ℝ) (η : Ω) :
    crossCorrelation μ ψ x η = ∫ ζ, ψ (ζ - η) * x ζ ∂μ := rfl

/-- Evaluating `crossCorrelation` at `0 : Ω` recovers the unweighted $L^2(\Omega, \mu)$ pairing.
-/
theorem crossCorrelation_zero {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (ψ x : Ω → ℝ) :
    crossCorrelation μ ψ x 0 = ∫ ζ, ψ ζ * x ζ ∂μ := by
  simp [crossCorrelation_apply]

/-- Sliding feature vector `z(η) = (Ψ ⋆ x)(η) : Fin r → ℝ` extracted by cross-correlating `r`
localized dual modes against `x`. -/
noncomputable def crossCorrelationVec {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) (Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) : Fin r → ℝ :=
  fun k ↦ crossCorrelation μ (Ψ k) x η

/-- Definitional expansion of `crossCorrelationVec`. -/
theorem crossCorrelationVec_def {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) (Ψ : Fin r → Ω → ℝ) :
    crossCorrelationVec μ Ψ = fun x η k ↦ crossCorrelation μ (Ψ k) x η := rfl

/-- Componentwise evaluation of `crossCorrelationVec`. -/
@[simp, grind =]
theorem crossCorrelationVec_apply {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) (Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) (k : Fin r) :
    crossCorrelationVec μ Ψ x η k = crossCorrelation μ (Ψ k) x η := rfl

/-- Translation-invariant global signal reconstruction `Φ(0) · (Ψ ⋆ x)(η)` requiring primal mode
evaluation solely at the origin `0 : Ω`. -/
noncomputable def translationGlobalReconOp {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) : ℝ :=
  dotProduct (fun k ↦ Φ k 0) (crossCorrelationVec μ Ψ x η)

/-- Definitional expansion of `translationGlobalReconOp`. -/
theorem translationGlobalReconOp_def {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) :
    translationGlobalReconOp μ Φ Ψ =
      fun x η ↦ dotProduct (fun k ↦ Φ k 0) (crossCorrelationVec μ Ψ x η) := rfl

/-- Pointwise evaluation of `translationGlobalReconOp`. -/
@[simp, grind =]
theorem translationGlobalReconOp_apply {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) :
    translationGlobalReconOp μ Φ Ψ x η =
      dotProduct (fun k ↦ Φ k 0) (crossCorrelationVec μ Ψ x η) := rfl

/-- Modal-sum expansion of `translationGlobalReconOp`. -/
theorem translationGlobalReconOp_eq_sum {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) :
    translationGlobalReconOp μ Φ Ψ x η =
      ∑ k : Fin r, Φ k 0 * crossCorrelation μ (Ψ k) x η := by
  simp [translationGlobalReconOp_apply, dotProduct]

/-- Translation substitution `(ψ ⋆ x)(η) = ∫ ξ, ψ ξ * x (ξ + η) ∂μ` for a translation-invariant
measure `μ`. -/
theorem crossCorrelation_eq_integral_add {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    [MeasurableAdd Ω] (μ : MeasureTheory.Measure Ω) [μ.IsAddLeftInvariant]
    (ψ x : Ω → ℝ) (η : Ω) :
    crossCorrelation μ ψ x η = ∫ ξ, ψ ξ * x (ξ + η) ∂μ := by
  rw [crossCorrelation_apply,
    ← MeasureTheory.integral_add_left_eq_self (μ := μ) (fun ζ ↦ ψ (ζ - η) * x ζ) η]
  refine congrArg (fun (f : Ω → ℝ) ↦ ∫ ξ, f ξ ∂μ) (funext fun ξ ↦ ?_)
  rw [add_sub_cancel_left, add_comm η ξ]

/-- Under a translation-invariant measure `μ`, `translationGlobalReconOp` at `η` equals the local
origin projection `localProjOp` applied to the shifted signal `ξ ↦ x (ξ + η)`. -/
theorem translationGlobalReconOp_eq_localProjOp_add {Ω : Type*} [AddCommGroup Ω]
    [MeasurableSpace Ω] [MeasurableAdd Ω] {r : ℕ} (μ : MeasureTheory.Measure Ω)
    [μ.IsAddLeftInvariant] (Φ Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) :
    translationGlobalReconOp μ Φ Ψ x η = localProjOp μ Φ Ψ (fun ξ ↦ x (ξ + η)) 0 := by
  rw [translationGlobalReconOp_eq_sum, localProjOp_apply]
  simp_rw [crossCorrelation_eq_integral_add]

/-- Global $\varepsilon$-reconstruction via spatial cross-correlation for translation-invariant
signal families from local $\varepsilon$-reconstruction on a neighborhood `U ∈ nhds 0`. -/
theorem translation_global_eps_reconstructs_of_local {Ω : Type*} [AddCommGroup Ω]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [MeasurableAdd Ω] {r : ℕ}
    (μ : MeasureTheory.Measure Ω) [μ.IsAddLeftInvariant] (Φ Ψ : Fin r → Ω → ℝ)
    {𝒳 : Set (Ω → ℝ)} {U : Set Ω} {ε : ℝ}
    (h𝒳_inv : ∀ x ∈ 𝒳, ∀ g : Ω, (fun ξ ↦ x (ξ + g)) ∈ 𝒳)
    (hU : U ∈ nhds (0 : Ω))
    (hloc : ∀ x ∈ 𝒳, EpsReconstructsOn (localProjOp μ Φ Ψ) ε U x)
    {x : Ω → ℝ} (hx : x ∈ 𝒳) :
    GloballyEpsReconstructs (translationGlobalReconOp μ Φ Ψ) ε x := by
  rw [globallyEpsReconstructs_iff]
  intro η
  have hy_mem : (fun ξ ↦ x (ξ + η)) ∈ 𝒳 := h𝒳_inv x hx η
  have hy_zero : |localProjOp μ Φ Ψ (fun ξ ↦ x (ξ + η)) 0 - x (0 + η)| < ε :=
    hloc _ hy_mem 0 (mem_of_mem_nhds hU)
  rw [translationGlobalReconOp_eq_localProjOp_add]
  simpa [zero_add] using hy_zero

/-- Shift equivariance of `crossCorrelation`: translating the input signal by `δ` shifts the
cross-correlation output by `δ`. -/
theorem crossCorrelation_shift {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    [MeasurableAdd Ω] (μ : MeasureTheory.Measure Ω) [μ.IsAddLeftInvariant]
    (ψ x : Ω → ℝ) (δ η : Ω) :
    crossCorrelation μ ψ (fun ζ ↦ x (ζ - δ)) η = crossCorrelation μ ψ x (η - δ) := by
  rw [crossCorrelation_eq_integral_add, crossCorrelation_eq_integral_add]
  refine congrArg (fun (f : Ω → ℝ) ↦ ∫ ξ, f ξ ∂μ) (funext fun ξ ↦ ?_)
  rw [add_sub_assoc]

/-- Shift equivariance of the localized feature vector `crossCorrelationVec`. -/
theorem crossCorrelationVec_shift {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    [MeasurableAdd Ω] {r : ℕ} (μ : MeasureTheory.Measure Ω) [μ.IsAddLeftInvariant]
    (Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (δ η : Ω) :
    crossCorrelationVec μ Ψ (fun ζ ↦ x (ζ - δ)) η = crossCorrelationVec μ Ψ x (η - δ) := by
  ext k
  exact crossCorrelation_shift μ (Ψ k) x δ η

/-- Shift equivariance of `translationGlobalReconOp`. -/
theorem translationGlobalReconOp_shift {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    [MeasurableAdd Ω] {r : ℕ} (μ : MeasureTheory.Measure Ω) [μ.IsAddLeftInvariant]
    (Φ Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (δ η : Ω) :
    translationGlobalReconOp μ Φ Ψ (fun ζ ↦ x (ζ - δ)) η =
      translationGlobalReconOp μ Φ Ψ x (η - δ) := by
  simp [translationGlobalReconOp_apply, crossCorrelationVec_shift]

/-- Sliding nonlinear filter `d[(Ψ ⋆ x)(η)]` applying a reduced-space decision function `d`
pointwise to the cross-correlated feature field. -/
noncomputable def localizedNonlinearFilter {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (d : (Fin r → ℝ) → ℝ) (μ : MeasureTheory.Measure Ω) (Ψ : Fin r → Ω → ℝ)
    (x : Ω → ℝ) (η : Ω) : ℝ :=
  d (crossCorrelationVec μ Ψ x η)

/-- Definitional expansion of `localizedNonlinearFilter`. -/
theorem localizedNonlinearFilter_def {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (d : (Fin r → ℝ) → ℝ) (μ : MeasureTheory.Measure Ω) (Ψ : Fin r → Ω → ℝ) :
    localizedNonlinearFilter d μ Ψ = fun x η ↦ d (crossCorrelationVec μ Ψ x η) := rfl

/-- Pointwise evaluation of `localizedNonlinearFilter`. -/
@[simp, grind =]
theorem localizedNonlinearFilter_apply {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (d : (Fin r → ℝ) → ℝ) (μ : MeasureTheory.Measure Ω) (Ψ : Fin r → Ω → ℝ)
    (x : Ω → ℝ) (η : Ω) :
    localizedNonlinearFilter d μ Ψ x η = d (crossCorrelationVec μ Ψ x η) := rfl

/-- Spatial shift equivariance of the sliding nonlinear filter `localizedNonlinearFilter`. -/
theorem localizedNonlinearFilter_shift {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    [MeasurableAdd Ω] {r : ℕ} (d : (Fin r → ℝ) → ℝ) (μ : MeasureTheory.Measure Ω)
    [μ.IsAddLeftInvariant] (Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (δ η : Ω) :
    localizedNonlinearFilter d μ Ψ (fun ζ ↦ x (ζ - δ)) η =
      localizedNonlinearFilter d μ Ψ x (η - δ) := by
  rw [localizedNonlinearFilter_apply, crossCorrelationVec_shift, localizedNonlinearFilter_apply]

/-- Localized feedback control law `u(x)(η) = Φ₀ · u_z((Ψ ⋆ x)(η))` lifting a latent-space
controller `u_z` via reference primal evaluations `Φ₀ = Φ(0)`. -/
noncomputable def localizedFeedbackControl {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (Φ₀ : Fin r → ℝ) (u_z : (Fin r → ℝ) → Fin r → ℝ) (μ : MeasureTheory.Measure Ω)
    (Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) : ℝ :=
  dotProduct Φ₀ (u_z (crossCorrelationVec μ Ψ x η))

/-- Definitional expansion of `localizedFeedbackControl`. -/
theorem localizedFeedbackControl_def {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (Φ₀ : Fin r → ℝ) (u_z : (Fin r → ℝ) → Fin r → ℝ) (μ : MeasureTheory.Measure Ω)
    (Ψ : Fin r → Ω → ℝ) :
    localizedFeedbackControl Φ₀ u_z μ Ψ =
      fun x η ↦ dotProduct Φ₀ (u_z (crossCorrelationVec μ Ψ x η)) := rfl

/-- Pointwise evaluation of `localizedFeedbackControl`. -/
@[simp, grind =]
theorem localizedFeedbackControl_apply {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (Φ₀ : Fin r → ℝ) (u_z : (Fin r → ℝ) → Fin r → ℝ) (μ : MeasureTheory.Measure Ω)
    (Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) :
    localizedFeedbackControl Φ₀ u_z μ Ψ x η =
      dotProduct Φ₀ (u_z (crossCorrelationVec μ Ψ x η)) := rfl

/-- With `Φ₀ = fun k ↦ Φ k 0` and the identity latent map `id`, `localizedFeedbackControl`
recovers `translationGlobalReconOp`. -/
theorem localizedFeedbackControl_id {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    {r : ℕ} (μ : MeasureTheory.Measure Ω) (Φ Ψ : Fin r → Ω → ℝ) (x : Ω → ℝ) (η : Ω) :
    localizedFeedbackControl (fun k ↦ Φ k 0) id μ Ψ x η =
      translationGlobalReconOp μ Φ Ψ x η := rfl

/-- Spatial shift equivariance of `localizedFeedbackControl`: translating a state profile by `δ`
translates the resulting localized control actuation by `δ`. -/
theorem localizedFeedbackControl_shift {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω]
    [MeasurableAdd Ω] {r : ℕ} (Φ₀ : Fin r → ℝ) (u_z : (Fin r → ℝ) → Fin r → ℝ)
    (μ : MeasureTheory.Measure Ω) [μ.IsAddLeftInvariant] (Ψ : Fin r → Ω → ℝ)
    (x : Ω → ℝ) (δ η : Ω) :
    localizedFeedbackControl Φ₀ u_z μ Ψ (fun ζ ↦ x (ζ - δ)) η =
      localizedFeedbackControl Φ₀ u_z μ Ψ x (η - δ) := by
  rw [localizedFeedbackControl_apply, crossCorrelationVec_shift, localizedFeedbackControl_apply]

end TranslationSpecialization

/-! ### 5. Moving-Frame Gaussian Localized Wave Energy (MNLS Quantity of Interest) -/

section MovingFrameGaussianQoI

/-- Normalized moving-frame Gaussian bump
`g(η; η₀) = (L √(2π))⁻¹ exp(-(η - η₀ - c t)² / (2 L²))` of spatial width `L` and group velocity
`c`. -/
noncomputable def movingGaussianKernel (L c t η₀ η : ℝ) : ℝ :=
  (L * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(η - η₀ - c * t) ^ 2 / (2 * L ^ 2))

/-- Definitional expansion of `movingGaussianKernel`. -/
theorem movingGaussianKernel_def (L c t η₀ : ℝ) :
    movingGaussianKernel L c t η₀ = fun η ↦
      (L * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(η - η₀ - c * t) ^ 2 / (2 * L ^ 2)) := rfl

/-- Pointwise evaluation of `movingGaussianKernel`. -/
@[simp, grind =]
theorem movingGaussianKernel_apply (L c t η₀ η : ℝ) :
    movingGaussianKernel L c t η₀ η =
      (L * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(η - η₀ - c * t) ^ 2 / (2 * L ^ 2)) := rfl

/-- Strict positivity of `movingGaussianKernel` for positive width `0 < L`. -/
theorem movingGaussianKernel_pos {L : ℝ} (hL : 0 < L) (c t η₀ η : ℝ) :
    0 < movingGaussianKernel L c t η₀ η := by
  rw [movingGaussianKernel_apply]
  positivity

/-- Nonnegativity of `movingGaussianKernel` for `0 ≤ L`. -/
theorem movingGaussianKernel_nonneg {L : ℝ} (hL : 0 ≤ L) (c t η₀ η : ℝ) :
    0 ≤ movingGaussianKernel L c t η₀ η := by
  rw [movingGaussianKernel_apply]
  positivity

/-- Simultaneous spatial shift invariance of `movingGaussianKernel`. -/
theorem movingGaussianKernel_shift (L c t η₀ δ η : ℝ) :
    movingGaussianKernel L c t (η₀ + δ) (η + δ) = movingGaussianKernel L c t η₀ η := by
  rw [movingGaussianKernel_apply, movingGaussianKernel_apply]
  congr 3
  ring

/-- Moving-frame advection symmetry of `movingGaussianKernel` along characteristics of speed `c`.
-/
theorem movingGaussianKernel_advect (L c t τ η₀ η : ℝ) :
    movingGaussianKernel L c (t + τ) η₀ (η + c * τ) = movingGaussianKernel L c t η₀ η := by
  rw [movingGaussianKernel_apply, movingGaussianKernel_apply]
  congr 3
  ring

/-- Unit total mass `∫ η : ℝ, movingGaussianKernel L c t η₀ η = 1` for every width `0 < L`, group
velocity `c`, time `t`, and reference location `η₀`. -/
theorem integral_movingGaussianKernel {L : ℝ} (hL : 0 < L) (c t η₀ : ℝ) :
    (∫ η : ℝ, movingGaussianKernel L c t η₀ η) = 1 := by
  simp_rw [movingGaussianKernel_apply]
  rw [MeasureTheory.integral_const_mul]
  have hexp : (fun η : ℝ ↦ Real.exp (-(η - η₀ - c * t) ^ 2 / (2 * L ^ 2))) =
      fun η : ℝ ↦ Real.exp (-(1 / (2 * L ^ 2)) * (η + (-η₀ - c * t)) ^ 2) := by
    ext η
    congr 1
    ring
  rw [hexp, MeasureTheory.integral_add_right_eq_self
    (fun x : ℝ ↦ Real.exp (-(1 / (2 * L ^ 2)) * x ^ 2)) (-η₀ - c * t),
    integral_gaussian (1 / (2 * L ^ 2))]
  have hpi : Real.pi / (1 / (2 * L ^ 2)) = (2 * Real.pi) * L ^ 2 := by
    field_simp
  rw [hpi, Real.sqrt_mul (mul_nonneg zero_le_two Real.pi_pos.le) (L ^ 2), Real.sqrt_sq hL.le]
  have hne : L * Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [mul_comm (Real.sqrt (2 * Real.pi)) L, inv_mul_cancel₀ hne]

/-- Localized moving-frame wave-energy functional
`q(A; t, η₀) = ∫ η : ℝ, ‖A η‖ ^ 2 * movingGaussianKernel L c t η₀ η` for a complex wave envelope
`A : ℝ → ℂ`. -/
noncomputable def localizedWaveEnergy (L c t η₀ : ℝ) (A : ℝ → ℂ) : ℝ :=
  ∫ η : ℝ, ‖A η‖ ^ 2 * movingGaussianKernel L c t η₀ η

/-- Definitional expansion of `localizedWaveEnergy`. -/
theorem localizedWaveEnergy_def (L c t η₀ : ℝ) :
    localizedWaveEnergy L c t η₀ =
      fun A ↦ ∫ η : ℝ, ‖A η‖ ^ 2 * movingGaussianKernel L c t η₀ η := rfl

/-- Evaluation of `localizedWaveEnergy`. -/
@[simp, grind =]
theorem localizedWaveEnergy_apply (L c t η₀ : ℝ) (A : ℝ → ℂ) :
    localizedWaveEnergy L c t η₀ A =
      ∫ η : ℝ, ‖A η‖ ^ 2 * movingGaussianKernel L c t η₀ η := rfl

/-- Nonnegativity of `localizedWaveEnergy` for `0 < L`. -/
theorem localizedWaveEnergy_nonneg {L : ℝ} (hL : 0 < L) (c t η₀ : ℝ) (A : ℝ → ℂ) :
    0 ≤ localizedWaveEnergy L c t η₀ A := by
  rw [localizedWaveEnergy_apply]
  refine MeasureTheory.integral_nonneg fun η ↦ ?_
  exact mul_nonneg (sq_nonneg _) (movingGaussianKernel_nonneg hL.le c t η₀ η)

/-- Translation invariance of `localizedWaveEnergy`: shifting the complex wave packet by `δ` and
the reference center `η₀` by `δ` preserves the localized energy. -/
theorem localizedWaveEnergy_shift (L c t η₀ δ : ℝ) (A : ℝ → ℂ) :
    localizedWaveEnergy L c t (η₀ + δ) (fun η ↦ A (η - δ)) =
      localizedWaveEnergy L c t η₀ A := by
  rw [localizedWaveEnergy_apply, localizedWaveEnergy_apply]
  have hsub : (fun η : ℝ ↦ ‖A (η - δ)‖ ^ 2 * movingGaussianKernel L c t (η₀ + δ) η) =
      fun η : ℝ ↦ ‖A (η - δ)‖ ^ 2 * movingGaussianKernel L c t η₀ (η - δ) := by
    ext η
    have hk := movingGaussianKernel_shift L c t η₀ δ (η - δ)
    rw [sub_add_cancel] at hk
    rw [hk]
  rw [hsub]
  exact MeasureTheory.integral_sub_right_eq_self
    (fun ξ : ℝ ↦ ‖A ξ‖ ^ 2 * movingGaussianKernel L c t η₀ ξ) δ

/-- On any constant-modulus wave envelope `‖A η‖ = a` (such as a Stokes plane wave), the
normalized localized wave energy equals `a ^ 2` for `0 < L`. -/
theorem localizedWaveEnergy_of_norm_eq {L : ℝ} (hL : 0 < L) (c t η₀ a : ℝ) {A : ℝ → ℂ}
    (hA : ∀ η : ℝ, ‖A η‖ = a) :
    localizedWaveEnergy L c t η₀ A = a ^ 2 := by
  rw [localizedWaveEnergy_apply]
  simp_rw [hA]
  rw [MeasureTheory.integral_const_mul, integral_movingGaussianKernel hL c t η₀, mul_one]

/-- Sampled moving-frame localized wave-energy trajectory
`[q(A; t + k Δt, η₀)]_{k < n} : Fin n → ℝ` tracking localized wave energy across `n` time steps.
-/
noncomputable def localizedWaveQoiTrajectory {n : ℕ} (L c t Δt η₀ : ℝ) (A : ℝ → ℝ → ℂ) :
    Fin n → ℝ :=
  fun k ↦ localizedWaveEnergy L c (t + (k : ℕ) * Δt) η₀ (A (t + (k : ℕ) * Δt))

/-- Componentwise evaluation of `localizedWaveQoiTrajectory`. -/
@[simp, grind =]
theorem localizedWaveQoiTrajectory_apply {n : ℕ} (L c t Δt η₀ : ℝ) (A : ℝ → ℝ → ℂ) (k : Fin n) :
    localizedWaveQoiTrajectory L c t Δt η₀ A k =
      localizedWaveEnergy L c (t + (k : ℕ) * Δt) η₀ (A (t + (k : ℕ) * Δt)) := rfl

/-- Spatial shift invariance of the sampled moving-frame trajectory `localizedWaveQoiTrajectory`.
-/
theorem localizedWaveQoiTrajectory_shift {n : ℕ} (L c t Δt η₀ δ : ℝ) (A : ℝ → ℝ → ℂ) :
    localizedWaveQoiTrajectory (n := n) L c t Δt (η₀ + δ) (fun τ η ↦ A τ (η - δ)) =
      localizedWaveQoiTrajectory (n := n) L c t Δt η₀ A := by
  ext k
  exact localizedWaveEnergy_shift L c (t + (k : ℕ) * Δt) η₀ δ (A (t + (k : ℕ) * Δt))

end MovingFrameGaussianQoI

/-! ### 6. Intended-Domain Non-Vacuity Witnesses on `AddCircle (2 * Real.pi)` and `Circle` -/

section NonVacuityWitnesses

/-- Real cosine first-harmonic mode `η ↦ Re(fourier 1 η)` on the periodic 1-torus `AddCircle T`.
-/
noncomputable def torusCosMode (T : ℝ) (η : AddCircle T) : ℝ :=
  (@fourier T 1 η).re

/-- Real sine first-harmonic mode `η ↦ Im(fourier 1 η)` on the periodic 1-torus `AddCircle T`. -/
noncomputable def torusSinMode (T : ℝ) (η : AddCircle T) : ℝ :=
  (@fourier T 1 η).im

/-- Evaluation of `torusCosMode` at `0 : AddCircle T`. -/
@[simp]
theorem torusCosMode_zero (T : ℝ) : torusCosMode T 0 = 1 := by
  simp [torusCosMode]

/-- Evaluation of `torusSinMode` at `0 : AddCircle T`. -/
@[simp]
theorem torusSinMode_zero (T : ℝ) : torusSinMode T 0 = 0 := by
  simp [torusSinMode]

/-- On `AddCircle (2 * Real.pi)`, `torusCosMode` lifts `Real.cos`. -/
theorem torusCosMode_two_pi_coe (θ : ℝ) :
    torusCosMode (2 * Real.pi) (θ : AddCircle (2 * Real.pi)) = Real.cos θ := by
  rw [torusCosMode, fourier_coe_apply]
  have hexp : 2 * ↑Real.pi * Complex.I * (1 : ℤ) * ↑θ / ↑(2 * Real.pi) =
      (θ : ℂ) * Complex.I := by
    push_cast
    have hne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    field_simp [hne]
  rw [hexp, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
  ring

/-- On `AddCircle (2 * Real.pi)`, `torusSinMode` lifts `Real.sin`. -/
theorem torusSinMode_two_pi_coe (θ : ℝ) :
    torusSinMode (2 * Real.pi) (θ : AddCircle (2 * Real.pi)) = Real.sin θ := by
  rw [torusSinMode, fourier_coe_apply]
  have hexp : 2 * ↑Real.pi * Complex.I * (1 : ℤ) * ↑θ / ↑(2 * Real.pi) =
      (θ : ℂ) * Complex.I := by
    push_cast
    have hne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    field_simp [hne]
  rw [hexp, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
    Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, Complex.sin_ofReal_im, Complex.I_re]
  ring

private theorem fourier_one_add {T : ℝ} (η δ : AddCircle T) :
    @fourier T 1 (η + δ) = @fourier T 1 η * @fourier T 1 δ := by
  rw [fourier_apply, fourier_apply, fourier_apply, one_zsmul, one_zsmul, one_zsmul,
    AddCircle.toCircle_add, Circle.coe_mul]

private theorem torusCosMode_add {T : ℝ} (η δ : AddCircle T) :
    torusCosMode T (η + δ) =
      torusCosMode T η * torusCosMode T δ - torusSinMode T η * torusSinMode T δ := by
  rw [torusCosMode, fourier_one_add, Complex.mul_re]
  rfl

private theorem torusSinMode_add {T : ℝ} (η δ : AddCircle T) :
    torusSinMode T (η + δ) =
      torusSinMode T η * torusCosMode T δ + torusCosMode T η * torusSinMode T δ := by
  rw [torusSinMode, fourier_one_add, Complex.mul_im]
  dsimp [torusCosMode, torusSinMode]
  ring

private theorem torusCosMode_sq_add_sinMode_sq {T : ℝ} (η : AddCircle T) :
    torusCosMode T η ^ 2 + torusSinMode T η ^ 2 = 1 := by
  have hnorm : ‖@fourier T 1 η‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hsq : Complex.normSq (@fourier T 1 η) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  rw [Complex.normSq_apply] at hsq
  simpa [torusCosMode, torusSinMode, sq] using hsq

private theorem continuous_torusCosMode (T : ℝ) : Continuous (torusCosMode T) :=
  show Continuous fun η ↦ (@fourier T 1 η).re from
    Complex.continuous_re.comp (@fourier T 1).continuous

private theorem continuous_torusSinMode (T : ℝ) : Continuous (torusSinMode T) :=
  show Continuous fun η ↦ (@fourier T 1 η).im from
    Complex.continuous_im.comp (@fourier T 1).continuous

private theorem integrable_of_continuous_haar {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] {f : AddCircle T → E} (hf : Continuous f) :
    MeasureTheory.Integrable f (@AddCircle.haarAddCircle T hT) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem memLp_of_continuous_haar {T : ℝ} [hT : Fact (0 < T)]
    {f : AddCircle T → ℝ} (hf : Continuous f) (p : ENNReal) :
    MeasureTheory.MemLp f p (@AddCircle.haarAddCircle T hT) :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integral_fourier_two_eq_zero {T : ℝ} [hT : Fact (0 < T)] :
    (∫ ξ : AddCircle T, @fourier T 2 ξ ∂(@AddCircle.haarAddCircle T hT)) = 0 :=
  MeasureTheory.integral_eq_zero_of_add_right_eq_neg (μ := @AddCircle.haarAddCircle T hT)
    (fourier_add_half_inv_index (by decide : (2 : ℤ) ≠ 0) hT.out)

private theorem fourier_two_eq_sq {T : ℝ} (ξ : AddCircle T) :
    @fourier T 2 ξ = @fourier T 1 ξ * @fourier T 1 ξ := by
  simpa using (@fourier_add T 1 1 ξ)

private theorem integrable_torusCosMode_sq {T : ℝ} [hT : Fact (0 < T)] :
    MeasureTheory.Integrable (fun ξ ↦ torusCosMode T ξ * torusCosMode T ξ)
      (@AddCircle.haarAddCircle T hT) :=
  integrable_of_continuous_haar ((continuous_torusCosMode T).mul (continuous_torusCosMode T))

private theorem integrable_torusSinMode_sq {T : ℝ} [hT : Fact (0 < T)] :
    MeasureTheory.Integrable (fun ξ ↦ torusSinMode T ξ * torusSinMode T ξ)
      (@AddCircle.haarAddCircle T hT) :=
  integrable_of_continuous_haar ((continuous_torusSinMode T).mul (continuous_torusSinMode T))

private theorem integrable_torusCosMode_mul_sinMode {T : ℝ} [hT : Fact (0 < T)] :
    MeasureTheory.Integrable (fun ξ ↦ torusCosMode T ξ * torusSinMode T ξ)
      (@AddCircle.haarAddCircle T hT) :=
  integrable_of_continuous_haar ((continuous_torusCosMode T).mul (continuous_torusSinMode T))

private theorem integral_torusMode_sq_sum {T : ℝ} [hT : Fact (0 < T)] :
    (∫ ξ : AddCircle T, torusCosMode T ξ * torusCosMode T ξ ∂(@AddCircle.haarAddCircle T hT)) +
      (∫ ξ : AddCircle T, torusSinMode T ξ * torusSinMode T ξ
        ∂(@AddCircle.haarAddCircle T hT)) = 1 := by
  rw [← MeasureTheory.integral_add (integrable_torusCosMode_sq (hT := hT))
    (integrable_torusSinMode_sq (hT := hT))]
  have hone : (fun ξ : AddCircle T ↦
      torusCosMode T ξ * torusCosMode T ξ + torusSinMode T ξ * torusSinMode T ξ) =
      fun _ ↦ (1 : ℝ) := by
    ext ξ
    simpa [sq] using torusCosMode_sq_add_sinMode_sq ξ
  rw [hone]
  simp

private theorem integral_torusCosMode_mul_self {T : ℝ} [hT : Fact (0 < T)] :
    (∫ ξ : AddCircle T, torusCosMode T ξ * torusCosMode T ξ
      ∂(@AddCircle.haarAddCircle T hT)) = 1 / 2 := by
  have hf2 := integrable_of_continuous_haar (hT := hT) (@fourier T 2).continuous
  have hre : (∫ ξ : AddCircle T, (@fourier T 2 ξ).re ∂(@AddCircle.haarAddCircle T hT)) = 0 :=
    (Complex.reCLM.integral_comp_comm hf2).trans (by rw [integral_fourier_two_eq_zero]; rfl)
  have hdiff : (∫ ξ : AddCircle T,
      (torusCosMode T ξ * torusCosMode T ξ - torusSinMode T ξ * torusSinMode T ξ)
        ∂(@AddCircle.haarAddCircle T hT)) = 0 := by
    have heq : (fun ξ : AddCircle T ↦
        torusCosMode T ξ * torusCosMode T ξ - torusSinMode T ξ * torusSinMode T ξ) =
        fun ξ ↦ (@fourier T 2 ξ).re := by
      ext ξ; rw [fourier_two_eq_sq, Complex.mul_re]; rfl
    rw [heq, hre]
  rw [MeasureTheory.integral_sub (integrable_torusCosMode_sq (hT := hT))
    (integrable_torusSinMode_sq (hT := hT))] at hdiff
  linarith [integral_torusMode_sq_sum (hT := hT)]

private theorem integral_torusSinMode_mul_self {T : ℝ} [hT : Fact (0 < T)] :
    (∫ ξ : AddCircle T, torusSinMode T ξ * torusSinMode T ξ
      ∂(@AddCircle.haarAddCircle T hT)) = 1 / 2 := by
  linarith [integral_torusMode_sq_sum (hT := hT), integral_torusCosMode_mul_self (hT := hT)]

private theorem integral_torusCosMode_mul_sinMode {T : ℝ} [hT : Fact (0 < T)] :
    (∫ ξ : AddCircle T, torusCosMode T ξ * torusSinMode T ξ
      ∂(@AddCircle.haarAddCircle T hT)) = 0 := by
  have hf2 := integrable_of_continuous_haar (hT := hT) (@fourier T 2).continuous
  have him : (∫ ξ : AddCircle T, (@fourier T 2 ξ).im ∂(@AddCircle.haarAddCircle T hT)) = 0 :=
    (Complex.imCLM.integral_comp_comm hf2).trans (by rw [integral_fourier_two_eq_zero]; rfl)
  have htwo : (∫ ξ : AddCircle T, (2 : ℝ) * (torusCosMode T ξ * torusSinMode T ξ)
      ∂(@AddCircle.haarAddCircle T hT)) = 0 := by
    have heq : (fun ξ : AddCircle T ↦ (2 : ℝ) * (torusCosMode T ξ * torusSinMode T ξ)) =
        fun ξ ↦ (@fourier T 2 ξ).im := by
      ext ξ; rw [fourier_two_eq_sq, Complex.mul_im]; dsimp [torusCosMode, torusSinMode]; ring
    rw [heq, him]
  rw [MeasureTheory.integral_const_mul] at htwo
  linarith

/-- Two-dimensional space of real first-harmonic waves `η ↦ a cos(2π η / T) + b sin(2π η / T)`
on `AddCircle T`. -/
def torusHarmonicSignals (T : ℝ) : Set (AddCircle T → ℝ) :=
  {x | ∃ a b : ℝ, ∀ η : AddCircle T, x η = a * torusCosMode T η + b * torusSinMode T η}

/-- Primal reconstruction modes `Φ = [cos, sin]` on `AddCircle T`. -/
noncomputable def torusPhi (T : ℝ) : Fin 2 → AddCircle T → ℝ :=
  ![torusCosMode T, torusSinMode T]

/-- Dual biorthogonal sensing modes `Ψ = [2 cos, 2 sin]` on `AddCircle T` with respect to
normalized Haar measure. -/
noncomputable def torusPsi (T : ℝ) : Fin 2 → AddCircle T → ℝ :=
  ![fun ξ ↦ 2 * torusCosMode T ξ, fun ξ ↦ 2 * torusSinMode T ξ]

/-- Exact local projection identity on `AddCircle T`: `localProjOp` with
`(torusPhi T, torusPsi T)` reconstructs every wave in `torusHarmonicSignals T` with zero pointwise
error. -/
theorem torusHarmonic_localProjOp_eq_self {T : ℝ} [hT : Fact (0 < T)]
    {x : AddCircle T → ℝ} (hx : x ∈ torusHarmonicSignals T) (η : AddCircle T) :
    localProjOp (@AddCircle.haarAddCircle T hT) (torusPhi T) (torusPsi T) x η = x η := by
  rcases hx with ⟨a, b, hxeq⟩
  rw [funext hxeq, localProjOp_apply, Fin.sum_univ_two]
  dsimp [torusPhi, torusPsi]
  have hc_int := integrable_torusCosMode_sq (hT := hT)
  have hs_int := integrable_torusSinMode_sq (hT := hT)
  have hcs_int := integrable_torusCosMode_mul_sinMode (hT := hT)
  have h0 : (∫ ξ : AddCircle T,
      2 * torusCosMode T ξ * (a * torusCosMode T ξ + b * torusSinMode T ξ)
        ∂(@AddCircle.haarAddCircle T hT)) = a := by
    have hexpand : (fun ξ : AddCircle T ↦
        2 * torusCosMode T ξ * (a * torusCosMode T ξ + b * torusSinMode T ξ)) =
        fun ξ ↦ (2 * a) * (torusCosMode T ξ * torusCosMode T ξ) +
          (2 * b) * (torusCosMode T ξ * torusSinMode T ξ) := by ext ξ; ring
    rw [hexpand, MeasureTheory.integral_add (hc_int.const_mul _) (hcs_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_torusCosMode_mul_self, integral_torusCosMode_mul_sinMode]
    ring
  have h1 : (∫ ξ : AddCircle T,
      2 * torusSinMode T ξ * (a * torusCosMode T ξ + b * torusSinMode T ξ)
        ∂(@AddCircle.haarAddCircle T hT)) = b := by
    have hexpand : (fun ξ : AddCircle T ↦
        2 * torusSinMode T ξ * (a * torusCosMode T ξ + b * torusSinMode T ξ)) =
        fun ξ ↦ (2 * a) * (torusCosMode T ξ * torusSinMode T ξ) +
          (2 * b) * (torusSinMode T ξ * torusSinMode T ξ) := by ext ξ; ring
    rw [hexpand, MeasureTheory.integral_add (hcs_int.const_mul _) (hs_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_torusCosMode_mul_sinMode, integral_torusSinMode_mul_self]
    ring
  rw [h0, h1]
  ring

/-- Genuine continuous-$L^2$ non-vacuity witness on the periodic 1-torus
`AddCircle (2 * Real.pi)` for `translation_global_eps_reconstructs_of_local`:
`torusHarmonicSignals (2 * Real.pi)` is a translation-invariant subset of `continuousL2Signals`,
the second primal mode `torusPhi (2 * Real.pi) 1` vanishes at the origin (`0`) while taking value
`1` at quarter-period `π / 2`, and `translationGlobalReconOp` globally $\varepsilon$-reconstructs
every signal in the family for any `0 < ε` using only origin evaluations `torusPhi · · 0`. -/
theorem torusHarmonic_global_eps_reconstructs :
    let hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let μ := @AddCircle.haarAddCircle (2 * Real.pi) hT
    let T := 2 * Real.pi
    torusHarmonicSignals T ⊆ continuousL2Signals (AddCircle T) μ ∧
      (∀ x ∈ torusHarmonicSignals T, ∀ g : AddCircle T,
        (fun ξ ↦ x (ξ + g)) ∈ torusHarmonicSignals T) ∧
      torusPhi T 0 0 = 1 ∧
      torusPhi T 1 0 = 0 ∧
      torusPhi T 1 ((Real.pi / 2 : ℝ) : AddCircle T) = 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ torusHarmonicSignals T,
        GloballyEpsReconstructs (translationGlobalReconOp μ (torusPhi T) (torusPsi T)) ε x := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let μ := @AddCircle.haarAddCircle (2 * Real.pi) hT
  let T := 2 * Real.pi
  have hinv : ∀ x ∈ torusHarmonicSignals T, ∀ g : AddCircle T,
      (fun ξ ↦ x (ξ + g)) ∈ torusHarmonicSignals T := by
    intro x ⟨a, b, hxeq⟩ g
    refine ⟨a * torusCosMode T g + b * torusSinMode T g,
      b * torusCosMode T g - a * torusSinMode T g, fun ξ ↦ ?_⟩
    dsimp only; rw [hxeq (ξ + g), torusCosMode_add, torusSinMode_add]; ring
  refine ⟨?_, hinv, by simp [torusPhi], by simp [torusPhi], ?_, ?_⟩
  · intro x ⟨a, b, hxeq⟩
    have hcont : Continuous x := by
      rw [funext hxeq]
      exact (continuous_const.mul (continuous_torusCosMode T)).add
        (continuous_const.mul (continuous_torusSinMode T))
    exact ⟨hcont, memLp_of_continuous_haar (hT := hT) hcont 2⟩
  · change torusSinMode (2 * Real.pi) ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) = 1
    rw [torusSinMode_two_pi_coe, Real.sin_pi_div_two]
  · intro ε hε x hx
    refine translation_global_eps_reconstructs_of_local (μ := μ) (torusPhi T) (torusPsi T)
      (U := Set.univ) hinv Filter.univ_mem (fun z hz η _ ↦ ?_) hx
    rw [@torusHarmonic_localProjOp_eq_self T hT z hz η]
    simpa using hε

/-- Normalized rotation-invariant probability measure on the compact Lie group `Circle` pushed
forward from `AddCircle.haarAddCircle` along `AddCircle.toCircle`. -/
noncomputable def circleHaarMeasure : MeasureTheory.Measure Circle :=
  let hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  MeasureTheory.Measure.map (@AddCircle.toCircle (2 * Real.pi))
    (@AddCircle.haarAddCircle (2 * Real.pi) hT)

/-- Left-multiplication invariance of `circleHaarMeasure` on `Circle`. -/
theorem circleHaarMeasure_isMulLeftInvariant :
    circleHaarMeasure.IsMulLeftInvariant where
  map_mul_left_eq_self z := by
    let hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let μ := @AddCircle.haarAddCircle (2 * Real.pi) hT
    obtain ⟨θ, rfl⟩ : ∃ θ : AddCircle (2 * Real.pi), AddCircle.toCircle θ = z :=
      ⟨(AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z, by
        rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne', Homeomorph.apply_symm_apply]⟩
    have hmeas_to : Measurable (@AddCircle.toCircle (2 * Real.pi)) :=
      AddCircle.continuous_toCircle.measurable
    have hmeas_mul : Measurable (AddCircle.toCircle θ * · : Circle → Circle) :=
      (continuous_const.mul continuous_id).measurable
    have hmeas_add : Measurable (θ + · : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
      (continuous_const.add continuous_id).measurable
    change MeasureTheory.Measure.map (AddCircle.toCircle θ * ·) (MeasureTheory.Measure.map
      (@AddCircle.toCircle (2 * Real.pi)) μ) = MeasureTheory.Measure.map
        (@AddCircle.toCircle (2 * Real.pi)) μ
    rw [MeasureTheory.Measure.map_map hmeas_mul hmeas_to]
    have hcomp : ((AddCircle.toCircle θ * ·) ∘ @AddCircle.toCircle (2 * Real.pi)) =
        (@AddCircle.toCircle (2 * Real.pi) ∘ (θ + ·)) := by ext ξ; simp [AddCircle.toCircle_add]
    rw [hcomp, ← MeasureTheory.Measure.map_map hmeas_to hmeas_add,
      MeasureTheory.Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ) θ]

/-- Two-dimensional space of real first-harmonic functions `z ↦ a Re(z) + b Im(z)` on `Circle`. -/
def circleHarmonicSignals : Set (Circle → ℝ) :=
  {x | ∃ a b : ℝ, ∀ z : Circle, x z = a * (z : ℂ).re + b * (z : ℂ).im}

/-- Primal modes `Φ = [Re, Im]` on `Circle`. -/
def circlePhi : Fin 2 → Circle → ℝ :=
  ![fun z ↦ (z : ℂ).re, fun z ↦ (z : ℂ).im]

/-- Dual biorthogonal modes `Ψ = [2 Re, 2 Im]` on `Circle` with respect to `circleHaarMeasure`. -/
def circlePsi : Fin 2 → Circle → ℝ :=
  ![fun z ↦ 2 * (z : ℂ).re, fun z ↦ 2 * (z : ℂ).im]

/-- Genuine continuous-$L^2$ non-vacuity witness on the multiplicative rotation group `Circle`
for `exists_global_eps_reconstructs_of_isPretransitive`: `circleHaarMeasure` is invariant under
left `Circle` rotations, `circleHarmonicSignals ⊆ continuousL2Signals Circle circleHaarMeasure` is
rotation-invariant, `circlePhi 1 1 = 0` while `circlePhi 1 (Circle.exp (Real.pi / 2)) = 1`, and
for every `0 < ε` there exists a group section `g_of : Circle → Circle` sending `1 : Circle` to
each point such that `globalReconOp` globally $\varepsilon$-reconstructs all signals in
`circleHarmonicSignals`. -/
theorem circleHarmonic_exists_global_eps_reconstructs :
    have : circleHaarMeasure.IsMulLeftInvariant := circleHaarMeasure_isMulLeftInvariant
    circleHarmonicSignals ⊆ continuousL2Signals Circle circleHaarMeasure ∧
      (∀ x ∈ circleHarmonicSignals, ∀ g : Circle, (fun z ↦ x (g • z)) ∈ circleHarmonicSignals) ∧
      circlePhi 0 1 = 1 ∧
      circlePhi 1 1 = 0 ∧
      circlePhi 1 (Circle.exp (Real.pi / 2)) = 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ g_of : Circle → Circle, (∀ z : Circle, g_of z • (1 : Circle) = z) ∧
        ∀ x ∈ circleHarmonicSignals,
          GloballyEpsReconstructs
            (globalReconOp circleHaarMeasure circlePhi circlePsi 1 g_of) ε x := by
  have : circleHaarMeasure.IsMulLeftInvariant := circleHaarMeasure_isMulLeftInvariant
  let hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let μT := @AddCircle.haarAddCircle (2 * Real.pi) hT
  have hprob : MeasureTheory.IsProbabilityMeasure circleHaarMeasure :=
    (MeasureTheory.Measure.isProbabilityMeasure_map_iff
      AddCircle.continuous_toCircle.aemeasurable).mpr inferInstance
  have hinv_fam : ∀ x ∈ circleHarmonicSignals, ∀ g : Circle,
      (fun z ↦ x (g • z)) ∈ circleHarmonicSignals := by
    intro x ⟨a, b, hxeq⟩ g
    refine ⟨a * (g : ℂ).re + b * (g : ℂ).im, b * (g : ℂ).re - a * (g : ℂ).im, fun z ↦ ?_⟩
    dsimp only; rw [hxeq (g • z)]
    change a * ((g : ℂ) * (z : ℂ)).re + b * ((g : ℂ) * (z : ℂ)).im = _
    rw [Complex.mul_re, Complex.mul_im]; ring
  refine ⟨?_, hinv_fam, by simp [circlePhi], by simp [circlePhi],
    by simp [circlePhi, Circle.coe_exp], ?_⟩
  · intro x ⟨a, b, hxeq⟩
    have hcont : Continuous x := by rw [funext hxeq]; fun_prop
    exact ⟨hcont, hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace x)⟩
  · intro ε hε
    refine exists_global_eps_reconstructs_of_isPretransitive circleHaarMeasure
      circlePhi circlePsi (1 : Circle) (U := Set.univ) hinv_fam Filter.univ_mem ?_
    intro x ⟨a, b, hxeq⟩ z _
    let xT : AddCircle (2 * Real.pi) → ℝ := fun ξ ↦
      a * torusCosMode (2 * Real.pi) ξ + b * torusSinMode (2 * Real.pi) ξ
    have hx_cont : Continuous x := by rw [funext hxeq]; fun_prop
    have hmap : ∀ k : Fin 2, (∫ w : Circle, circlePsi k w * x w ∂circleHaarMeasure) =
        ∫ ξ : AddCircle (2 * Real.pi), torusPsi (2 * Real.pi) k ξ * xT ξ ∂μT := by
      intro k
      have hk_cont : Continuous fun w : Circle ↦ circlePsi k w * x w :=
        (show Continuous (circlePsi k) by fin_cases k <;> dsimp [circlePsi] <;> fun_prop).mul
          hx_cont
      rw [circleHaarMeasure, MeasureTheory.integral_map
        AddCircle.continuous_toCircle.aemeasurable hk_cont.aestronglyMeasurable]
      refine congrArg (fun (f : AddCircle (2 * Real.pi) → ℝ) ↦ ∫ ξ, f ξ ∂μT) (funext fun ξ ↦ ?_)
      fin_cases k <;> simp [circlePsi, torusPsi, xT, hxeq, torusCosMode, torusSinMode]
    obtain ⟨θz, rfl⟩ : ∃ θ : AddCircle (2 * Real.pi), AddCircle.toCircle θ = z :=
      ⟨(AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z, by
        rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne', Homeomorph.apply_symm_apply]⟩
    have htorus := @torusHarmonic_localProjOp_eq_self (2 * Real.pi) hT xT ⟨a, b, fun _ ↦ rfl⟩ θz
    rw [localProjOp_apply, Fin.sum_univ_two] at htorus ⊢
    rw [hmap 0, hmap 1]
    have hproj : circlePhi 0 (AddCircle.toCircle θz) *
          (∫ ξ, torusPsi (2 * Real.pi) 0 ξ * xT ξ ∂μT) +
        circlePhi 1 (AddCircle.toCircle θz) *
          (∫ ξ, torusPsi (2 * Real.pi) 1 ξ * xT ξ ∂μT) =
        x (AddCircle.toCircle θz) := by
      simpa [circlePhi, torusPhi, xT, hxeq, torusCosMode, torusSinMode] using htorus
    rw [hproj]
    simpa using hε

end NonVacuityWitnesses

end Papers.arxiv_2606_05618
