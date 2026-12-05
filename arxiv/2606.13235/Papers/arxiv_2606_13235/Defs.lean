module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Georgiadis, "Analysis of a
   nonisothermal Maxwell--Stefan system with degenerate thermal conductivity", arXiv:2606.13235,
   https://arxiv.org/abs/2606.13235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.PDE.QuasilinearParabolic.BochnerSobolev
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.Distribution.TestFunction.Prod
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.Compactness.Compact

/-!
# Definitions and Target Statements for `arXiv:2606.13235`

This module formalizes the mathematical setup, standing assumptions `(A1)--(A5)`, constitutive
Maxwell--Stefan--Fourier laws, weak solution definition, existence claim, approximate regularized
problem, and entropy-production defect measure statement from Stefanos Georgiadis, *Analysis of a
nonisothermal Maxwell--Stefan system with degenerate thermal conductivity* (`arXiv:2606.13235`,
submitted 2026-06-11).

## Main declarations

* `Papers.arxiv_2606_13235.Space3`: canonical three-dimensional Euclidean space
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2606_13235.H1Space`, `Papers.arxiv_2606_13235.H1Dual`,
  `Papers.arxiv_2606_13235.ApproxTestSpace`, `Papers.arxiv_2606_13235.ApproxTestDual`:
  canonical Sobolev spaces `W^{1,2}(Ω)` and `W^{1,16/5}(Ω)` and their strong duals
  `(H¹(Ω))*` and `(W^{1,16/5}(Ω))*` (`W^{-1,16/11}(Ω)` under homogeneous Neumann conditions).
* `Papers.arxiv_2606_13235.spaceTimeCylinder`: the open space-time cylinder `(0, T) × Ω`.
* `Papers.arxiv_2606_13235.SystemAssumptions`: assumptions `(A1)--(A5)` together with positive
  symmetric Maxwell--Stefan interaction coefficients `D_{ij} = D_{ji} > 0` (`n ≥ 1`,
  `0 < α ≤ 2`).
* `Papers.arxiv_2606_13235.idealGasEnthalpy`,
  `Papers.arxiv_2606_13235.speciesPartialPressure`,
  `Papers.arxiv_2606_13235.degenerateConductivity`: constitutive quantities with `R_i = c_i = 1`.
* `Papers.arxiv_2606_13235.IsMaxwellStefanLinearSystem`: distributional form of `(1.3)` in
  `𝓓'((0, T) × Ω, ℝ^3)`.
* `Papers.arxiv_2606_13235.WeakSolution`: weak solution of the nonisothermal Maxwell--Stefan
  system (Definition 1, Eqs. (2.1)–(2.2), Eqs. (1.3)–(1.5)) including the initial-datum trace
  pairing for `∂_t ρ_i, ∂_t θ ∈ L²(0, T; (H¹(Ω))*)` and `ρ = ∑_i ρ_i = 1` a.e.
* `Papers.arxiv_2606_13235.diffusiveDissipation`, `Papers.arxiv_2606_13235.entropyFunctional`,
  `Papers.arxiv_2606_13235.SatisfiesExistenceRegularity`,
  `Papers.arxiv_2606_13235.SatisfiesEntropyInequality`: additional regularity and entropy
  inequality of Theorem 2.
* `Papers.arxiv_2606_13235.ApproxSolution`, `Papers.arxiv_2606_13235.Theorem3Statement`:
  Section 3 regularized problem (`κ^ε`, `ρ_i^σ`, `θ^σ`) with
  `∂_t θ^{σ,ε} ∈ L^{16/11}(0, T; W^{-1,16/11}(Ω))` and Theorem 3.
* `Papers.arxiv_2606_13235.Theorem2Statement`: existence claim of Theorem 2.

## Source correspondence

* `main.tex` lines 78--108 (Eqs. (1.1)–(1.5)):
  `IsMaxwellStefanLinearSystem`, `IsZeroFluxSum`, `IsDegenerateHeatFlux`.
* `main.tex` lines 178--186 (`(A1)--(A5)`): `SystemAssumptions`.
* `main.tex` lines 188--199 (Definition 1, Eqs. (2.1)–(2.2)):
  `WeakSolution`, `HasWeakMassEq`, `HasWeakEnergyEq`.
* `main.tex` lines 201--220 (Theorem 2):
  `Theorem2Statement`.
* `main.tex` lines 222--246, 270--297 (Theorem 3, Section 3):
  `ApproxSolution`, `Theorem3Statement`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_13235

/-! ### Ambient Spaces and Measures -/

/-- Canonical three-dimensional Euclidean space `ℝ³`. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Conjugate Sobolev exponent `16 / 5` dual to `16 / 11` in Section 3 (`L282`). -/
def approxTestExp : ℝ≥0∞ := ENNReal.ofReal (16 / 5)

/-- Definitional unfolding of `approxTestExp`. -/
theorem approxTestExp_def : approxTestExp = ENNReal.ofReal (16 / 5) := by
  rw [approxTestExp]

/-- Lower bound `2 ≤ approxTestExp`. -/
theorem two_le_approxTestExp : (2 : ℝ≥0∞) ≤ approxTestExp := by
  rw [approxTestExp_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Time-derivative exponent `16 / 11` for `∂_t θ^{σ,ε}` in Section 3 (`L282`). -/
def approxTimeDerivExp : ℝ≥0∞ := ENNReal.ofReal (16 / 11)

/-- Proof that `1 ≤ approxTestExp`. -/
scoped instance instFactOneLeApproxTestExp : Fact (1 ≤ approxTestExp) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num [approxTestExp])⟩

/-- Proof that `1 ≤ approxTimeDerivExp`. -/
scoped instance instFactOneLeApproxTimeDerivExp : Fact (1 ≤ approxTimeDerivExp) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num [approxTimeDerivExp])⟩

/-- Canonical spatial Sobolev space `W^{1,p}(Ω)`. -/
abbrev W1pSpace (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Type :=
  TauCeti.W1p (volume : Measure Space3) Ω p

/-- Dual space `(W^{1,p}(Ω))*` used for weak time derivatives under Neumann testing. -/
abbrev W1pDual (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Type :=
  StrongDual ℝ (W1pSpace Ω p)

/-- The canonical spatial `H¹(Ω)` Sobolev space `W1p volume Ω 2`. -/
abbrev H1Space (Ω : Opens Space3) : Type := W1pSpace Ω 2

/-- The dual space `(H¹(Ω))*` used for weak time derivatives under Neumann boundary testing. -/
abbrev H1Dual (Ω : Opens Space3) : Type := W1pDual Ω 2

/-- Spatial test space `W^{1,16/5}(Ω)` predual to `W^{-1,16/11}(Ω)` in Section 3 (`L282`). -/
abbrev ApproxTestSpace (Ω : Opens Space3) : Type := W1pSpace Ω approxTestExp

/-- Dual space `(W^{1,16/5}(Ω))*` corresponding to `W^{-1,16/11}(Ω)` under Neumann testing. -/
abbrev ApproxTestDual (Ω : Opens Space3) : Type := W1pDual Ω approxTestExp

/-- The open space-time cylinder `(0, T) × Ω` as an open subset of `ℝ × ℝ³`. -/
def spaceTimeCylinder (T : ℝ) (Ω : Opens Space3) : Opens (ℝ × Space3) :=
  PaperLib.PDE.spaceTimeCylOpens T Ω

/-- Definitional unfolding of `spaceTimeCylinder`. -/
theorem spaceTimeCylinder_def (T : ℝ) (Ω : Opens Space3) :
    spaceTimeCylinder T Ω = PaperLib.PDE.spaceTimeCylOpens T Ω := by
  rw [spaceTimeCylinder]

/-- Membership characterization for `spaceTimeCylinder`. -/
@[simp, grind =]
theorem mem_spaceTimeCylinder (T : ℝ) (Ω : Opens Space3) (p : ℝ × Space3) :
    p ∈ spaceTimeCylinder T Ω ↔ p.1 ∈ Ioo 0 T ∧ p.2 ∈ Ω :=
  PaperLib.PDE.mem_spaceTimeCylOpens T Ω p

/-- Lebesgue product measure restricted to `(0, T) × Ω`. -/
def spaceTimeMeasure (T : ℝ) (Ω : Opens Space3) : Measure (ℝ × Space3) :=
  volume.restrict (spaceTimeCylinder T Ω : Set (ℝ × Space3))

/-- Definitional unfolding of `spaceTimeMeasure`. -/
theorem spaceTimeMeasure_def (T : ℝ) (Ω : Opens Space3) :
    spaceTimeMeasure T Ω = volume.restrict (spaceTimeCylinder T Ω : Set (ℝ × Space3)) := by
  rw [spaceTimeMeasure]

/-- Standard Lebesgue measure restricted to `(0, T)`. -/
def timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) T)

/-- Definitional unfolding of `timeMeasure`. -/
theorem timeMeasure_def (T : ℝ) :
    timeMeasure T = volume.restrict (Ioo (0 : ℝ) T) := by
  rw [timeMeasure]

/-- Standard Lebesgue measure restricted to `Ω`. -/
def spaceMeasure (Ω : Opens Space3) : Measure Space3 :=
  volume.restrict (Ω : Set Space3)

/-- Definitional unfolding of `spaceMeasure`. -/
theorem spaceMeasure_def (Ω : Opens Space3) :
    spaceMeasure Ω = volume.restrict (Ω : Set Space3) := by
  rw [spaceMeasure]

/-! ### Standing Assumptions (A1)--(A5) and Constitutive Laws -/

/-- Standing hypotheses `(A1)--(A5)` together with symmetric positive interaction coefficients
`D_{ij} = D_{ji} > 0` for an `n`-component ideal-gas mixture on a connected bounded Lipschitz
domain `Ω ⊂ ℝ³`. -/
structure SystemAssumptions where
  /-- Number of chemical species `n ≥ 1`. -/
  n : ℕ
  hn_pos : 0 < n
  /-- Spatial domain `Ω ⊂ ℝ³`. -/
  Ω : Opens Space3
  /-- `(A1)`: `Ω` is nonempty, connected, and bounded with Lipschitz boundary. -/
  hΩ_nonempty : (Ω : Set Space3).Nonempty
  hΩ_conn : IsConnected (Ω : Set Space3)
  hΩ_lip : IsBoundedLipschitzDomain (Ω : Set Space3)
  /-- `(A1)`: time horizon `T > 0`. -/
  T : ℝ
  hT_pos : 0 < T
  /-- `(A4)`: conductivity exponent `α ∈ (0, 2]`. -/
  α : ℝ
  hα_pos : 0 < α
  hα_le : α ≤ 2
  /-- Positive symmetric Maxwell--Stefan interaction coefficients `D_{ij}`. -/
  D : Fin n → Fin n → ℝ
  hD_pos : ∀ i j, 0 < D i j
  hD_symm : ∀ i j, D i j = D j i
  /-- `(A2)`: initial species mass densities `ρ_i^0`. -/
  ρ₀ : Fin n → Space3 → ℝ
  hρ₀_meas : ∀ i, AEStronglyMeasurable (ρ₀ i) (spaceMeasure Ω)
  hρ₀_nonneg : ∀ i, ∀ᵐ x ∂spaceMeasure Ω, 0 ≤ ρ₀ i x
  hρ₀_essBdd : ∀ i, MemLp (ρ₀ i) ∞ (spaceMeasure Ω)
  hρ₀_sum : ∀ᵐ x ∂spaceMeasure Ω, ∑ i, ρ₀ i x = 1
  /-- `(A2)`: initial temperature `θ^0`. -/
  θ₀ : Space3 → ℝ
  hθ₀_pos : ∀ᵐ x ∂spaceMeasure Ω, 0 < θ₀ x
  hθ₀_memLp : MemLp θ₀ (ENNReal.ofReal (α + 2)) (spaceMeasure Ω)
  hθ₀_log : Integrable (fun x ↦ Real.log (θ₀ x)) (spaceMeasure Ω)

/-- Degenerate thermal conductivity `κ(θ) = θ^α` for `θ ≥ 0`. -/
def degenerateConductivity (α θ : ℝ) : ℝ :=
  if 0 ≤ θ then θ ^ α else 0

/-- Definitional unfolding of `degenerateConductivity`. -/
theorem degenerateConductivity_def (α θ : ℝ) :
    degenerateConductivity α θ = if 0 ≤ θ then θ ^ α else 0 := by
  rw [degenerateConductivity]

@[simp, grind =]
theorem degenerateConductivity_of_nonneg (α : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    degenerateConductivity α θ = θ ^ α := by
  rw [degenerateConductivity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hθ h)]

/-- Ideal-gas partial enthalpy `h_i = (R_i + c_i) ρ_i θ = 2 ρ_i θ` under `(A5)`
(`R_i = c_i = 1`). -/
def idealGasEnthalpy (ρi θ : ℝ) : ℝ :=
  2 * ρi * θ

/-- Definitional unfolding of `idealGasEnthalpy`. -/
theorem idealGasEnthalpy_def (ρi θ : ℝ) :
    idealGasEnthalpy ρi θ = 2 * ρi * θ := by
  rw [idealGasEnthalpy]

/-- Scalar pressure-temperature product `ρ_i θ` at `(t, x)`. -/
def speciesPartialPressure (ρi θ : ℝ × Space3 → ℝ) (p : ℝ × Space3) : ℝ :=
  ρi p * θ p

/-- Definitional unfolding of `speciesPartialPressure`. -/
theorem speciesPartialPressure_def (ρi θ : ℝ × Space3 → ℝ) (p : ℝ × Space3) :
    speciesPartialPressure ρi θ p = ρi p * θ p := by
  rw [speciesPartialPressure]

/-! ### Distributional Maxwell--Stefan System, Conductive Flux, and Weak Formulation -/

/-- Pairing `⟨∇f, Φ⟩ = -∫_{(0,T)×Ω} f div Φ` of the spatial distributional gradient of a scalar
field `f` against a smooth compactly supported spatial vector test function `Φ ∈ 𝓓(Q_T, ℝ³)`. -/
def spatialGradDistPairing (T : ℝ) (Ω : Opens Space3) (f : ℝ × Space3 → ℝ)
    (Φ : 𝓓(spaceTimeCylinder T Ω, Space3)) : ℝ :=
  -∫ p in (spaceTimeCylinder T Ω : Set (ℝ × Space3)),
    f p * TestFunction.divergenceCLM
      (TestFunction.sliceRight
        (O := Ω) (V := spaceTimeCylinder T Ω)
        (fun p hp ↦ ((mem_spaceTimeCylinder T Ω p).mp hp).2) Φ p.1) p.2

/-- Definitional unfolding of `spatialGradDistPairing`. -/
theorem spatialGradDistPairing_def (T : ℝ) (Ω : Opens Space3) (f : ℝ × Space3 → ℝ)
    (Φ : 𝓓(spaceTimeCylinder T Ω, Space3)) :
    spatialGradDistPairing T Ω f Φ =
      -∫ p in (spaceTimeCylinder T Ω : Set (ℝ × Space3)),
        f p * TestFunction.divergenceCLM
          (TestFunction.sliceRight
            (O := Ω) (V := spaceTimeCylinder T Ω)
            (fun p hp ↦ ((mem_spaceTimeCylinder T Ω p).mp hp).2) Φ p.1) p.2 := by
  rw [spatialGradDistPairing]

/-- Distributional Maxwell--Stefan linear system `\eqref{linearsystem}` in `𝓓'(Q_T)`:
for every species `i` and every vector test function `Φ ∈ 𝓓((0, T) × Ω, ℝ³)`,
`∫ (-∑_{j ≠ i} (ρ_j J_i - J_j ρ_i) / D_{ij}) · Φ = -∫ ρ_i θ div_x Φ`. -/
def IsMaxwellStefanLinearSystem (A : SystemAssumptions)
    (ρ : Fin A.n → ℝ × Space3 → ℝ) (θ : ℝ × Space3 → ℝ)
    (J : Fin A.n → ℝ × Space3 → Space3) : Prop :=
  ∀ (i : Fin A.n) (Φ : 𝓓(spaceTimeCylinder A.T A.Ω, Space3)),
    (∫ p in (spaceTimeCylinder A.T A.Ω : Set (ℝ × Space3)),
      ⟪-∑ j : Fin A.n with j ≠ i,
          (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p),
        Φ p⟫_ℝ) =
      spatialGradDistPairing A.T A.Ω (speciesPartialPressure (ρ i) θ) Φ

/-- Characterization of `IsMaxwellStefanLinearSystem`. -/
@[grind =]
theorem isMaxwellStefanLinearSystem_iff (A : SystemAssumptions)
    (ρ : Fin A.n → ℝ × Space3 → ℝ) (θ : ℝ × Space3 → ℝ)
    (J : Fin A.n → ℝ × Space3 → Space3) :
    IsMaxwellStefanLinearSystem A ρ θ J ↔
      ∀ (i : Fin A.n) (Φ : 𝓓(spaceTimeCylinder A.T A.Ω, Space3)),
        (∫ p in (spaceTimeCylinder A.T A.Ω : Set (ℝ × Space3)),
          ⟪-∑ j : Fin A.n with j ≠ i,
              (A.D i j)⁻¹ • (ρ j p • J i p - ρ i p • J j p),
            Φ p⟫_ℝ) =
          spatialGradDistPairing A.T A.Ω (speciesPartialPressure (ρ i) θ) Φ :=
  Iff.rfl

/-- Flux sum constraint `\eqref{constraint}`: `∑_{i=1}^n J_i = 0` a.e. on `(0, T) × Ω`. -/
def IsZeroFluxSum (A : SystemAssumptions) (J : Fin A.n → ℝ × Space3 → Space3) : Prop :=
  ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, ∑ i : Fin A.n, J i p = 0

/-- Characterization of `IsZeroFluxSum`. -/
@[grind =]
theorem isZeroFluxSum_iff (A : SystemAssumptions) (J : Fin A.n → ℝ × Space3 → Space3) :
    IsZeroFluxSum A J ↔
      ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, ∑ i : Fin A.n, J i p = 0 :=
  Iff.rfl

/-- Conductive energy flux `\eqref{heatflux}` reduced under `(A5)` and `\eqref{constraint}`:
`J_e = -κ(θ) ∇θ = -1/(α+1) ∇(θ^{α+1})` a.e. on `(0, T) × Ω`. -/
def IsDegenerateHeatFlux (A : SystemAssumptions) (θ : ℝ × Space3 → ℝ)
    (Je : ℝ × Space3 → Space3) : Prop :=
  ∃ gPow : ℝ × Space3 → Space3,
    PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω
      (fun p ↦ if 0 ≤ θ p then θ p ^ (A.α + 1) else 0) gPow ∧
    Je =ᵐ[spaceTimeMeasure A.T A.Ω] fun p ↦ -((A.α + 1)⁻¹ • gPow p)

/-- Characterization of `IsDegenerateHeatFlux`. -/
@[grind =]
theorem isDegenerateHeatFlux_iff (A : SystemAssumptions) (θ : ℝ × Space3 → ℝ)
    (Je : ℝ × Space3 → Space3) :
    IsDegenerateHeatFlux A θ Je ↔
      ∃ gPow : ℝ × Space3 → Space3,
        PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω
          (fun p ↦ if 0 ≤ θ p then θ p ^ (A.α + 1) else 0) gPow ∧
        Je =ᵐ[spaceTimeMeasure A.T A.Ω] fun p ↦ -((A.α + 1)⁻¹ • gPow p) :=
  Iff.rfl

/-- Weak spatial `L^p((0, T); W^{1,p}(Ω))` test function family represented at a.e. `t ∈ (0, T)`
as `slice t : W1pSpace Ω p` with space-time `L^p` integrability. -/
structure TestFunctionLpW1p (T : ℝ) (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- Time-indexed family of `W^{1,p}(Ω)` spatial slices. -/
  slice : ℝ → W1pSpace Ω p
  /-- `L^p`-integrability of `‖slice t‖_{L^p(Ω)}` in time. -/
  memLp_val : MemLp (fun t ↦ TauCeti.W1p.value (slice t)) p (timeMeasure T)
  /-- `L^p`-integrability of `‖∇(slice t)‖_{L^p(Ω)}` in time. -/
  memLp_grad : MemLp (fun t ↦ TauCeti.W1p.gradient (slice t)) p (timeMeasure T)

/-- Weak spatial `L²((0, T); H¹(Ω))` test function family. -/
abbrev TestFunctionL2H1 (T : ℝ) (Ω : Opens Space3) : Type :=
  TestFunctionLpW1p T Ω 2

/-- Weak derivative pairing `∫_0^T ⟨∂_t u(t), ψ(t)⟩ dt` for `∂_t u` into `(W^{1,p}(Ω))*` and
`ψ ∈ L^p(0, T; W^{1,p}(Ω))`. -/
def dualTimePairingLp (T : ℝ) (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (dtu : ℝ → W1pDual Ω p) (ψ : TestFunctionLpW1p T Ω p) : ℝ :=
  ∫ t in Ioo (0 : ℝ) T, dtu t (ψ.slice t)

/-- Definitional unfolding of `dualTimePairingLp`. -/
theorem dualTimePairingLp_def (T : ℝ) (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (dtu : ℝ → W1pDual Ω p) (ψ : TestFunctionLpW1p T Ω p) :
    dualTimePairingLp T Ω p dtu ψ = ∫ t in Ioo (0 : ℝ) T, dtu t (ψ.slice t) := by
  rw [dualTimePairingLp]

/-- Weak derivative pairing `∫_0^T ⟨∂_t u(t), ψ(t)⟩ dt` for `∂_t u ∈ L²(0, T; (H¹(Ω))*)` and
`ψ ∈ L²(0, T; H¹(Ω))`. -/
def dualTimePairing (T : ℝ) (Ω : Opens Space3)
    (dtu : ℝ → H1Dual Ω) (ψ : TestFunctionL2H1 T Ω) : ℝ :=
  dualTimePairingLp T Ω 2 dtu ψ

/-- Definitional unfolding of `dualTimePairing`. -/
theorem dualTimePairing_def (T : ℝ) (Ω : Opens Space3)
    (dtu : ℝ → H1Dual Ω) (ψ : TestFunctionL2H1 T Ω) :
    dualTimePairing T Ω dtu ψ = ∫ t in Ioo (0 : ℝ) T, dtu t (ψ.slice t) := by
  rw [dualTimePairing, dualTimePairingLp_def]

/-- Bridge from `dualTimePairing` to `dualTimePairingLp`. -/
theorem dualTimePairing_eq_lp (T : ℝ) (Ω : Opens Space3)
    (dtu : ℝ → H1Dual Ω) (ψ : TestFunctionL2H1 T Ω) :
    dualTimePairing T Ω dtu ψ = dualTimePairingLp T Ω 2 dtu ψ := by
  rw [dualTimePairing]

/-- Space-time weak gradient flux pairing `∫_0^T ∫_Ω J · ∇ψ dx dt` for `ψ` in
`L^p(0, T; W^{1,p}(Ω))`. -/
def fluxGradPairingLp (T : ℝ) (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : ℝ × Space3 → Space3) (ψ : TestFunctionLpW1p T Ω p) : ℝ :=
  ∫ t in Ioo (0 : ℝ) T, ∫ x in (Ω : Set Space3),
    ⟪J (t, x), TauCeti.W1p.gradient (ψ.slice t) x⟫_ℝ

/-- Definitional unfolding of `fluxGradPairingLp`. -/
theorem fluxGradPairingLp_def (T : ℝ) (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : ℝ × Space3 → Space3) (ψ : TestFunctionLpW1p T Ω p) :
    fluxGradPairingLp T Ω p J ψ =
      ∫ t in Ioo (0 : ℝ) T, ∫ x in (Ω : Set Space3),
        ⟪J (t, x), TauCeti.W1p.gradient (ψ.slice t) x⟫_ℝ := by
  rw [fluxGradPairingLp]

/-- Space-time weak gradient flux pairing `∫_0^T ∫_Ω J · ∇ψ dx dt`. -/
def fluxGradPairing (T : ℝ) (Ω : Opens Space3)
    (J : ℝ × Space3 → Space3) (ψ : TestFunctionL2H1 T Ω) : ℝ :=
  fluxGradPairingLp T Ω 2 J ψ

/-- Definitional unfolding of `fluxGradPairing`. -/
theorem fluxGradPairing_def (T : ℝ) (Ω : Opens Space3)
    (J : ℝ × Space3 → Space3) (ψ : TestFunctionL2H1 T Ω) :
    fluxGradPairing T Ω J ψ =
      ∫ t in Ioo (0 : ℝ) T, ∫ x in (Ω : Set Space3),
        ⟪J (t, x), TauCeti.W1p.gradient (ψ.slice t) x⟫_ℝ := by
  rw [fluxGradPairing, fluxGradPairingLp_def]

/-- Bridge from `fluxGradPairing` to `fluxGradPairingLp`. -/
theorem fluxGradPairing_eq_lp (T : ℝ) (Ω : Opens Space3)
    (J : ℝ × Space3 → Space3) (ψ : TestFunctionL2H1 T Ω) :
    fluxGradPairing T Ω J ψ = fluxGradPairingLp T Ω 2 J ψ := by
  rw [fluxGradPairing]

/-- Weak mass balance `\eqref{weakmass}`: for every `ϕ ∈ L²(0, T; H¹(Ω))`,
`∫_0^T ⟨∂_t ρ_i, ϕ⟩ dt - ∫_0^T ∫_Ω J_i · ∇ϕ dx dt = 0`. -/
def HasWeakMassEq (A : SystemAssumptions) (dtρ : Fin A.n → ℝ → H1Dual A.Ω)
    (J : Fin A.n → ℝ × Space3 → Space3) : Prop :=
  ∀ (i : Fin A.n) (ϕ : TestFunctionL2H1 A.T A.Ω),
    dualTimePairing A.T A.Ω (dtρ i) ϕ - fluxGradPairing A.T A.Ω (J i) ϕ = 0

/-- Characterization of `HasWeakMassEq`. -/
@[grind =]
theorem hasWeakMassEq_iff (A : SystemAssumptions) (dtρ : Fin A.n → ℝ → H1Dual A.Ω)
    (J : Fin A.n → ℝ × Space3 → Space3) :
    HasWeakMassEq A dtρ J ↔
      ∀ (i : Fin A.n) (ϕ : TestFunctionL2H1 A.T A.Ω),
        dualTimePairing A.T A.Ω (dtρ i) ϕ - fluxGradPairing A.T A.Ω (J i) ϕ = 0 :=
  Iff.rfl

/-- Weak energy balance `\eqref{weakenergy}` tested against `ψ ∈ L^p(0, T; W^{1,p}(Ω))`. -/
def HasWeakEnergyEqLp (A : SystemAssumptions) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (dtθ : ℝ → W1pDual A.Ω p) (Je : ℝ × Space3 → Space3) : Prop :=
  ∀ ψ : TestFunctionLpW1p A.T A.Ω p,
    dualTimePairingLp A.T A.Ω p dtθ ψ - fluxGradPairingLp A.T A.Ω p Je ψ = 0

/-- Characterization of `HasWeakEnergyEqLp`. -/
@[grind =]
theorem hasWeakEnergyEqLp_iff (A : SystemAssumptions) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (dtθ : ℝ → W1pDual A.Ω p) (Je : ℝ × Space3 → Space3) :
    HasWeakEnergyEqLp A p dtθ Je ↔
      ∀ ψ : TestFunctionLpW1p A.T A.Ω p,
        dualTimePairingLp A.T A.Ω p dtθ ψ - fluxGradPairingLp A.T A.Ω p Je ψ = 0 :=
  Iff.rfl

/-- Weak energy balance `\eqref{weakenergy}`: for every `ψ ∈ L²(0, T; H¹(Ω))`,
`∫_0^T ⟨∂_t θ, ψ⟩ dt - ∫_0^T ∫_Ω J_e · ∇ψ dx dt = 0`. -/
def HasWeakEnergyEq (A : SystemAssumptions) (dtθ : ℝ → H1Dual A.Ω)
    (Je : ℝ × Space3 → Space3) : Prop :=
  HasWeakEnergyEqLp A 2 dtθ Je

/-- Characterization of `HasWeakEnergyEq`. -/
@[grind =]
theorem hasWeakEnergyEq_iff (A : SystemAssumptions) (dtθ : ℝ → H1Dual A.Ω)
    (Je : ℝ × Space3 → Space3) :
    HasWeakEnergyEq A dtθ Je ↔
      ∀ ψ : TestFunctionL2H1 A.T A.Ω,
        dualTimePairing A.T A.Ω dtθ ψ - fluxGradPairing A.T A.Ω Je ψ = 0 :=
  Iff.rfl

/-- Bridge from `HasWeakEnergyEq` to `HasWeakEnergyEqLp`. -/
theorem hasWeakEnergyEq_eq_lp (A : SystemAssumptions) (dtθ : ℝ → H1Dual A.Ω)
    (Je : ℝ × Space3 → Space3) :
    HasWeakEnergyEq A dtθ Je = HasWeakEnergyEqLp A 2 dtθ Je := by
  rw [HasWeakEnergyEq]

/-- Distributional compatibility between `u`, its weak time derivative
`∂_t u ∈ L^q(0, T; (W^{1,p}(Ω))*)`, and initial datum `u₀`: for every `φ ∈ C^1(ℝ)` with `φ T = 0`
and every `v ∈ W^{1,p}(Ω)`,
`-∫_0^T φ'(t) (∫_Ω u(t, x) v(x) dx) dt - ∫_0^T φ(t) ⟨∂_t u(t), v⟩ dt = φ(0) ∫_Ω u₀(x) v(x) dx`. -/
def HasWeakTimeDerivWithInitialLp (T : ℝ) (Ω : Opens Space3) (q p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : ℝ × Space3 → ℝ) (dtu : ℝ → W1pDual Ω p) (u₀ : Space3 → ℝ) : Prop :=
  MemLp dtu q (timeMeasure T) ∧
  (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ T = 0 → ∀ v : W1pSpace Ω p,
    -(∫ t in Ioo (0 : ℝ) T, deriv φ t *
        ∫ x in (Ω : Set Space3), u (t, x) * TauCeti.W1p.value v x) -
      ∫ t in Ioo (0 : ℝ) T, φ t * dtu t v =
    φ 0 * ∫ x in (Ω : Set Space3), u₀ x * TauCeti.W1p.value v x)

/-- Characterization of `HasWeakTimeDerivWithInitialLp`. -/
@[grind =]
theorem hasWeakTimeDerivWithInitialLp_iff (T : ℝ) (Ω : Opens Space3) (q p : ℝ≥0∞)
    [Fact (1 ≤ p)] (u : ℝ × Space3 → ℝ) (dtu : ℝ → W1pDual Ω p) (u₀ : Space3 → ℝ) :
    HasWeakTimeDerivWithInitialLp T Ω q p u dtu u₀ ↔
      MemLp dtu q (timeMeasure T) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ T = 0 → ∀ v : W1pSpace Ω p,
        -(∫ t in Ioo (0 : ℝ) T, deriv φ t *
            ∫ x in (Ω : Set Space3), u (t, x) * TauCeti.W1p.value v x) -
          ∫ t in Ioo (0 : ℝ) T, φ t * dtu t v =
        φ 0 * ∫ x in (Ω : Set Space3), u₀ x * TauCeti.W1p.value v x) :=
  Iff.rfl

/-- Distributional compatibility between `u`, its weak time derivative `∂_t u ∈ L²(0, T; (H¹(Ω))*)`,
and initial datum `u₀`: for every `φ ∈ C^1(ℝ)` with `φ T = 0` and every `v ∈ H¹(Ω)`,
`-∫_0^T φ'(t) (∫_Ω u(t, x) v(x) dx) dt - ∫_0^T φ(t) ⟨∂_t u(t), v⟩ dt = φ(0) ∫_Ω u₀(x) v(x) dx`. -/
def HasWeakTimeDerivWithInitial (T : ℝ) (Ω : Opens Space3)
    (u : ℝ × Space3 → ℝ) (dtu : ℝ → H1Dual Ω) (u₀ : Space3 → ℝ) : Prop :=
  HasWeakTimeDerivWithInitialLp T Ω 2 2 u dtu u₀

/-- Characterization of `HasWeakTimeDerivWithInitial`. -/
@[grind =]
theorem hasWeakTimeDerivWithInitial_iff (T : ℝ) (Ω : Opens Space3)
    (u : ℝ × Space3 → ℝ) (dtu : ℝ → H1Dual Ω) (u₀ : Space3 → ℝ) :
    HasWeakTimeDerivWithInitial T Ω u dtu u₀ ↔
      MemLp dtu 2 (timeMeasure T) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ T = 0 → ∀ v : H1Space Ω,
        -(∫ t in Ioo (0 : ℝ) T, deriv φ t *
            ∫ x in (Ω : Set Space3), u (t, x) * TauCeti.W1p.value v x) -
          ∫ t in Ioo (0 : ℝ) T, φ t * dtu t v =
        φ 0 * ∫ x in (Ω : Set Space3), u₀ x * TauCeti.W1p.value v x) :=
  Iff.rfl

/-- Bridge from `HasWeakTimeDerivWithInitial` to `HasWeakTimeDerivWithInitialLp`. -/
theorem hasWeakTimeDerivWithInitial_eq_lp (T : ℝ) (Ω : Opens Space3)
    (u : ℝ × Space3 → ℝ) (dtu : ℝ → H1Dual Ω) (u₀ : Space3 → ℝ) :
    HasWeakTimeDerivWithInitial T Ω u dtu u₀ =
      HasWeakTimeDerivWithInitialLp T Ω 2 2 u dtu u₀ := by
  rw [HasWeakTimeDerivWithInitial]

/-- Weak solution of the nonisothermal Maxwell--Stefan--Fourier system, including
the total density normalization `∑ ρ_i = 1` (`L106`) and `(A2)` initial traces. -/
structure WeakSolution (A : SystemAssumptions) where
  /-- Species mass fractions `ρ_i` on `(0, T) × Ω`. -/
  ρ : Fin A.n → ℝ × Space3 → ℝ
  /-- Mixture temperature `θ` on `(0, T) × Ω`. -/
  θ : ℝ × Space3 → ℝ
  /-- Species diffusive mass fluxes `J_i` on `(0, T) × Ω`. -/
  J : Fin A.n → ℝ × Space3 → Space3
  /-- Conductive energy flux `J_e` on `(0, T) × Ω`. -/
  Je : ℝ × Space3 → Space3
  /-- Weak time derivatives `∂_t ρ_i ∈ L^2(0, T; (H^1(Ω))*)`. -/
  dtρ : Fin A.n → ℝ → H1Dual A.Ω
  /-- Weak time derivative `∂_t θ ∈ L^2(0, T; (H^1(Ω))*)`. -/
  dtθ : ℝ → H1Dual A.Ω
  /-- Nonnegativity `ρ_i ≥ 0` a.e. -/
  hρ_nonneg : ∀ i, ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, 0 ≤ ρ i p
  /-- Total mass normalization `∑_i ρ_i = 1` a.e. -/
  hρ_sum : ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, ∑ i : Fin A.n, ρ i p = 1
  /-- Temperature positivity `θ > 0` a.e. -/
  hθ_pos : ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, 0 < θ p
  /-- Space-time `L²` integrability of `ρ_i`. -/
  hρ_memLp : ∀ i, MemLp (ρ i) 2 (spaceTimeMeasure A.T A.Ω)
  /-- Space-time `L²` integrability of `θ`. -/
  hθ_memLp : MemLp θ 2 (spaceTimeMeasure A.T A.Ω)
  /-- Space-time `L²` integrability of `J_i`. -/
  hJ_memLp : ∀ i, MemLp (J i) 2 (spaceTimeMeasure A.T A.Ω)
  /-- Space-time `L²` integrability of `J_e`. -/
  hJe_memLp : MemLp Je 2 (spaceTimeMeasure A.T A.Ω)
  /-- Initial trace compatibility for `ρ_i` with `(A2)` datum `ρ_i^0`. -/
  hdtρ_trace : ∀ i, HasWeakTimeDerivWithInitial A.T A.Ω (ρ i) (dtρ i) (A.ρ₀ i)
  /-- Initial trace compatibility for `θ` with `(A2)` datum `θ^0`. -/
  hdtθ_trace : HasWeakTimeDerivWithInitial A.T A.Ω θ dtθ A.θ₀
  /-- Distributional Maxwell--Stefan linear system `\eqref{linearsystem}`. -/
  h_lin : IsMaxwellStefanLinearSystem A ρ θ J
  /-- Zero-sum flux constraint `\eqref{constraint}`. -/
  h_sumJ : IsZeroFluxSum A J
  /-- Degenerate Fourier heat flux relation `\eqref{heatflux}`. -/
  h_heat : IsDegenerateHeatFlux A θ Je
  /-- Weak mass balance `\eqref{weakmass}`. -/
  h_weakMass : HasWeakMassEq A dtρ J
  /-- Weak energy balance `\eqref{weakenergy}`. -/
  h_weakEnergy : HasWeakEnergyEq A dtθ Je

/-! ### Entropy, Dissipation, and Theorem 2 / Theorem 3 Targets -/

/-- Diffusive entropy dissipation `\mathcal{D}_{diff}(ρ, J)` (`L218`). -/
def diffusiveDissipation (A : SystemAssumptions)
    (ρ : Fin A.n → Space3 → ℝ) (J : Fin A.n → Space3 → Space3) (x : Space3) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin A.n, ∑ j : Fin A.n with j ≠ i,
    (A.D i j)⁻¹ *
      ‖Real.sqrt (ρ j x / ρ i x) • J i x - Real.sqrt (ρ i x / ρ j x) • J j x‖ ^ 2

/-- Definitional unfolding of `diffusiveDissipation`. -/
theorem diffusiveDissipation_def (A : SystemAssumptions)
    (ρ : Fin A.n → Space3 → ℝ) (J : Fin A.n → Space3 → Space3) (x : Space3) :
    diffusiveDissipation A ρ J x =
      (1 / 2 : ℝ) * ∑ i : Fin A.n, ∑ j : Fin A.n with j ≠ i,
        (A.D i j)⁻¹ *
          ‖Real.sqrt (ρ j x / ρ i x) • J i x - Real.sqrt (ρ i x / ρ j x) • J j x‖ ^ 2 := by
  rw [diffusiveDissipation]

/-- Ideal-gas entropy functional `H(ρ, θ)` (`L98`) under `(A5)` (`R_i = c_i = 1`). -/
def entropyFunctional (A : SystemAssumptions)
    (ρ : Fin A.n → Space3 → ℝ) (θ : Space3 → ℝ) : ℝ :=
  ∫ x in (A.Ω : Set Space3),
    ∑ i : Fin A.n, (ρ i x * (Real.log (ρ i x) - 1) - ρ i x * Real.log (θ x))

/-- Definitional unfolding of `entropyFunctional`. -/
theorem entropyFunctional_def (A : SystemAssumptions)
    (ρ : Fin A.n → Space3 → ℝ) (θ : Space3 → ℝ) :
    entropyFunctional A ρ θ =
      ∫ x in (A.Ω : Set Space3),
        ∑ i : Fin A.n, (ρ i x * (Real.log (ρ i x) - 1) - ρ i x * Real.log (θ x)) := by
  rw [entropyFunctional]

/-- Additional regularity stated in Theorem 2 (`\label{thmex}`, `L203-211`). -/
def SatisfiesExistenceRegularity (A : SystemAssumptions) (W : WeakSolution A) : Prop :=
  (∀ i, MemLp (fun p ↦ Real.sqrt (W.ρ i p)) ∞ (spaceTimeMeasure A.T A.Ω) ∧
    PaperLib.PDE.MemBochnerL2H1 A.T A.Ω (fun p ↦ Real.sqrt (W.ρ i p))) ∧
  (∃ C : ℝ, ∀ᵐ t ∂timeMeasure A.T,
    IntegrableOn (fun x ↦ |W.θ (t, x)| ^ (A.α + 2)) (A.Ω : Set Space3) volume ∧
    (∫ x in (A.Ω : Set Space3), |W.θ (t, x)| ^ (A.α + 2)) ≤ C ∧
    IntegrableOn (fun x ↦ |Real.log (W.θ (t, x))|) (A.Ω : Set Space3) volume ∧
    (∫ x in (A.Ω : Set Space3), |Real.log (W.θ (t, x))|) ≤ C) ∧
  PaperLib.PDE.MemBochnerL2H1 A.T A.Ω
    (fun p ↦ if 0 ≤ W.θ p then W.θ p ^ (A.α / 2) else 0) ∧
  PaperLib.PDE.MemBochnerL2H1 A.T A.Ω
    (fun p ↦ if 0 ≤ W.θ p then W.θ p ^ (A.α + 1) else 0)

/-- Characterization of `SatisfiesExistenceRegularity`. -/
@[grind =]
theorem satisfiesExistenceRegularity_iff (A : SystemAssumptions) (W : WeakSolution A) :
    SatisfiesExistenceRegularity A W ↔
      (∀ i, MemLp (fun p ↦ Real.sqrt (W.ρ i p)) ∞ (spaceTimeMeasure A.T A.Ω) ∧
        PaperLib.PDE.MemBochnerL2H1 A.T A.Ω (fun p ↦ Real.sqrt (W.ρ i p))) ∧
      (∃ C : ℝ, ∀ᵐ t ∂timeMeasure A.T,
        IntegrableOn (fun x ↦ |W.θ (t, x)| ^ (A.α + 2)) (A.Ω : Set Space3) volume ∧
        (∫ x in (A.Ω : Set Space3), |W.θ (t, x)| ^ (A.α + 2)) ≤ C ∧
        IntegrableOn (fun x ↦ |Real.log (W.θ (t, x))|) (A.Ω : Set Space3) volume ∧
        (∫ x in (A.Ω : Set Space3), |Real.log (W.θ (t, x))|) ≤ C) ∧
      PaperLib.PDE.MemBochnerL2H1 A.T A.Ω
        (fun p ↦ if 0 ≤ W.θ p then W.θ p ^ (A.α / 2) else 0) ∧
      PaperLib.PDE.MemBochnerL2H1 A.T A.Ω
        (fun p ↦ if 0 ≤ W.θ p then W.θ p ^ (A.α + 1) else 0) :=
  Iff.rfl

/-- Entropy inequality of Theorem 2 (`\label{thmex}`, `L214`). -/
def SatisfiesEntropyInequality (A : SystemAssumptions) (W : WeakSolution A) : Prop :=
  ∃ (gHalf : ℝ × Space3 → Space3),
    PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω
      (fun p ↦ if 0 ≤ W.θ p then W.θ p ^ (A.α / 2) else 0) gHalf ∧
    ∀ᵐ τ ∂timeMeasure A.T,
      IntegrableOn (fun x ↦ ∑ i : Fin A.n,
        (W.ρ i (τ, x) * (Real.log (W.ρ i (τ, x)) - 1) -
          W.ρ i (τ, x) * Real.log (W.θ (τ, x)))) (A.Ω : Set Space3) volume ∧
      Integrable (fun t ↦ ∫ x in (A.Ω : Set Space3),
        diffusiveDissipation A (fun i y ↦ W.ρ i (t, y)) (fun i y ↦ W.J i (t, y)) x)
        (volume.restrict (Ioo 0 τ)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 τ),
        IntegrableOn
          (diffusiveDissipation A (fun i y ↦ W.ρ i (t, y)) (fun i y ↦ W.J i (t, y)))
          (A.Ω : Set Space3) volume) ∧
      entropyFunctional A (fun i x ↦ W.ρ i (τ, x)) (fun x ↦ W.θ (τ, x)) +
        (∫ t in Ioo 0 τ, ∫ x in (A.Ω : Set Space3),
          diffusiveDissipation A (fun i y ↦ W.ρ i (t, y)) (fun i y ↦ W.J i (t, y)) x) +
        (4 / A.α ^ 2) *
          (∫ t in Ioo 0 τ, ∫ x in (A.Ω : Set Space3), ‖gHalf (t, x)‖ ^ 2) ≤
      entropyFunctional A A.ρ₀ A.θ₀

/-- Characterization of `SatisfiesEntropyInequality`. -/
@[grind =]
theorem satisfiesEntropyInequality_iff (A : SystemAssumptions) (W : WeakSolution A) :
    SatisfiesEntropyInequality A W ↔
      ∃ (gHalf : ℝ × Space3 → Space3),
        PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω
          (fun p ↦ if 0 ≤ W.θ p then W.θ p ^ (A.α / 2) else 0) gHalf ∧
        ∀ᵐ τ ∂timeMeasure A.T,
          IntegrableOn (fun x ↦ ∑ i : Fin A.n,
            (W.ρ i (τ, x) * (Real.log (W.ρ i (τ, x)) - 1) -
              W.ρ i (τ, x) * Real.log (W.θ (τ, x)))) (A.Ω : Set Space3) volume ∧
          Integrable (fun t ↦ ∫ x in (A.Ω : Set Space3),
            diffusiveDissipation A (fun i y ↦ W.ρ i (t, y)) (fun i y ↦ W.J i (t, y)) x)
            (volume.restrict (Ioo 0 τ)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo 0 τ),
            IntegrableOn
              (diffusiveDissipation A (fun i y ↦ W.ρ i (t, y)) (fun i y ↦ W.J i (t, y)))
              (A.Ω : Set Space3) volume) ∧
          entropyFunctional A (fun i x ↦ W.ρ i (τ, x)) (fun x ↦ W.θ (τ, x)) +
            (∫ t in Ioo 0 τ, ∫ x in (A.Ω : Set Space3),
              diffusiveDissipation A (fun i y ↦ W.ρ i (t, y)) (fun i y ↦ W.J i (t, y)) x) +
            (4 / A.α ^ 2) *
              (∫ t in Ioo 0 τ, ∫ x in (A.Ω : Set Space3), ‖gHalf (t, x)‖ ^ 2) ≤
          entropyFunctional A A.ρ₀ A.θ₀ :=
  Iff.rfl

/-- Target existence statement of Theorem 2 (`\label{thmex}`, `L201-220`). -/
def Theorem2Statement : Prop :=
  ∀ A : SystemAssumptions, ∃ W : WeakSolution A,
    SatisfiesExistenceRegularity A W ∧ SatisfiesEntropyInequality A W

/-- Characterization of `Theorem2Statement`. -/
@[grind =]
theorem theorem2Statement_iff :
    Theorem2Statement ↔
      ∀ A : SystemAssumptions, ∃ W : WeakSolution A,
        SatisfiesExistenceRegularity A W ∧ SatisfiesEntropyInequality A W :=
  Iff.rfl

/-! ### Section 3 Approximate Problem and Theorem 3 (Defect Measure) -/

/-- Regularized conductivity `κ^ε(θ) = θ^α + ε(1 + θ^2)` (`L277`). -/
def approxConductivity (α ε θ : ℝ) : ℝ :=
  (if 0 ≤ θ then θ ^ α else 0) + ε * (1 + θ ^ 2)

/-- Definitional unfolding of `approxConductivity`. -/
theorem approxConductivity_def (α ε θ : ℝ) :
    approxConductivity α ε θ = (if 0 ≤ θ then θ ^ α else 0) + ε * (1 + θ ^ 2) := by
  rw [approxConductivity]

@[simp, grind =]
theorem approxConductivity_of_nonneg (α ε : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    approxConductivity α ε θ = θ ^ α + ε * (1 + θ ^ 2) := by
  rw [approxConductivity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hθ h)]

/-- Regularized initial species density `ρ_i^σ(x, 0) = (ρ_i^0(x) + σ) / (1 + n σ)` (`L273`). -/
def approxInitialDensity (n : ℕ) (ρ₀ : Space3 → ℝ) (σ : ℝ) (x : Space3) : ℝ :=
  (ρ₀ x + σ) / (1 + n * σ)

/-- Definitional unfolding of `approxInitialDensity`. -/
theorem approxInitialDensity_def (n : ℕ) (ρ₀ : Space3 → ℝ) (σ : ℝ) (x : Space3) :
    approxInitialDensity n ρ₀ σ x = (ρ₀ x + σ) / (1 + n * σ) := by
  rw [approxInitialDensity]

/-- Regularized initial temperature `θ^σ(x, 0) = min(max(θ^0(x), σ), 1/σ)` (`L273`). -/
def approxInitialTemp (θ₀ : Space3 → ℝ) (σ : ℝ) (x : Space3) : ℝ :=
  min (max (θ₀ x) σ) σ⁻¹

/-- Definitional unfolding of `approxInitialTemp`. -/
theorem approxInitialTemp_def (θ₀ : Space3 → ℝ) (σ : ℝ) (x : Space3) :
    approxInitialTemp θ₀ σ x = min (max (θ₀ x) σ) σ⁻¹ := by
  rw [approxInitialTemp]

/-- Approximate solution at parameters `σ, ε > 0` (`L270-297`) solving the Maxwell--Stefan linear
system, flux-sum constraint, regularized energy flux, and weak mass/energy equations. -/
structure ApproxSolution (A : SystemAssumptions) (σ ε : ℝ) where
  /-- Positivity of initial-data regularization parameter `σ`. -/
  hσ_pos : 0 < σ
  /-- Positivity of thermal-conductivity regularization parameter `ε`. -/
  hε_pos : 0 < ε
  /-- Approximate species mass densities `ρ_i^{σ,ε}`. -/
  ρ : Fin A.n → ℝ × Space3 → ℝ
  /-- Approximate temperature `θ^{σ,ε}`. -/
  θ : ℝ × Space3 → ℝ
  /-- Approximate species diffusive fluxes `J_i^{σ,ε}`. -/
  J : Fin A.n → ℝ × Space3 → Space3
  /-- Approximate heat flux `J_e^{σ,ε}`. -/
  Je : ℝ × Space3 → Space3
  /-- Approximate mass time derivatives `∂_t ρ_i^{σ,ε} ∈ L^2(0, T; (H^1(Ω))*)`. -/
  dtρ : Fin A.n → ℝ → H1Dual A.Ω
  /-- Approximate temperature time derivative
  `∂_t θ^{σ,ε} ∈ L^{16/11}(0, T; (W^{1,16/5}(Ω))*)` (`L282`). -/
  dtθ : ℝ → ApproxTestDual A.Ω
  /-- Spatial weak gradient `∇(θ^{α/2})`. -/
  gHalf : ℝ × Space3 → Space3
  /-- Spatial weak gradient `∇ log θ`. -/
  gLog : ℝ × Space3 → Space3
  /-- Spatial weak gradient `∇θ`. -/
  gGrad : ℝ × Space3 → Space3
  /-- Nonnegativity of approximate species densities a.e. -/
  hρ_nonneg : ∀ i, ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, 0 ≤ ρ i p
  /-- Total mass density normalization `∑ ρ_i^{σ,ε} = 1` a.e. -/
  hρ_sum : ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, ∑ i : Fin A.n, ρ i p = 1
  /-- Positivity of approximate temperature `θ^{σ,ε} > 0` a.e. -/
  hθ_pos : ∀ᵐ p ∂spaceTimeMeasure A.T A.Ω, 0 < θ p
  /-- Space-time `L²` integrability of `ρ_i^{σ,ε}`. -/
  hρ_memLp : ∀ i, MemLp (ρ i) 2 (spaceTimeMeasure A.T A.Ω)
  /-- Space-time `L²` integrability of `θ^{σ,ε}`. -/
  hθ_memLp : MemLp θ 2 (spaceTimeMeasure A.T A.Ω)
  /-- Space-time `L²` integrability of `J_i^{σ,ε}`. -/
  hJ_memLp : ∀ i, MemLp (J i) 2 (spaceTimeMeasure A.T A.Ω)
  /-- Space-time `L¹` integrability of `J_e^{σ,ε}` (`L474` gives `L^r`, `r = (α+2)/2 > 1`). -/
  hJe_int : Integrable Je (spaceTimeMeasure A.T A.Ω)
  /-- Maxwell--Stefan linear system `\eqref{linearsystem}` in `𝓓'(Q_T)`. -/
  h_lin : IsMaxwellStefanLinearSystem A ρ θ J
  /-- Zero-sum constraint `\eqref{constraint}` a.e. -/
  h_sumJ : IsZeroFluxSum A J
  /-- Space-time weak gradient certificate for `(θ^{σ,ε})^{α/2}`. -/
  hgHalf : PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω
    (fun p ↦ if 0 ≤ θ p then θ p ^ (A.α / 2) else 0) gHalf
  /-- Space-time weak gradient certificate for `log θ^{σ,ε}`. -/
  hgLog : PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω (fun p ↦ Real.log (θ p)) gLog
  /-- Space-time weak gradient certificate for `θ^{σ,ε}`. -/
  hgGrad : PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω θ gGrad
  /-- Weak time derivative and regularized initial datum `ρ_i^σ(·, 0)`. -/
  hdtρ_trace : ∀ i, HasWeakTimeDerivWithInitial A.T A.Ω (ρ i) (dtρ i)
    (approxInitialDensity A.n (A.ρ₀ i) σ)
  /-- Weak time derivative `L^{16/11}(0, T; W^{-1,16/11}(Ω))` and regularized datum `θ^σ(·, 0)`. -/
  hdtθ_trace : HasWeakTimeDerivWithInitialLp A.T A.Ω approxTimeDerivExp approxTestExp θ dtθ
    (approxInitialTemp A.θ₀ σ)
  /-- Weak mass balance `\eqref{weakmass}`. -/
  h_weakMass : HasWeakMassEq A dtρ J
  /-- Weak energy balance `\eqref{weakenergy}` tested against `L^{16/5}(0, T; W^{1,16/5}(Ω))`. -/
  h_weakEnergy : HasWeakEnergyEqLp A approxTestExp dtθ Je
  /-- Regularized Fourier heat flux `J_e^{σ,ε} = -κ^ε(θ^{σ,ε}) ∇θ^{σ,ε}` a.e. -/
  h_approxFlux : Je =ᵐ[spaceTimeMeasure A.T A.Ω]
    fun p ↦ -(approxConductivity A.α ε (θ p) • gGrad p)

/-- Approximate entropy-production density (`L225`). -/
def approxEntropyProductionDensity (A : SystemAssumptions) {σ ε : ℝ}
    (W : ApproxSolution A σ ε) (p : ℝ × Space3) : ℝ :=
  diffusiveDissipation A (fun i x ↦ W.ρ i (p.1, x)) (fun i x ↦ W.J i (p.1, x)) p.2 +
    (4 / A.α ^ 2) * ‖W.gHalf p‖ ^ 2 + ε * ‖W.gLog p‖ ^ 2 + ε * ‖W.gGrad p‖ ^ 2

/-- Definitional unfolding of `approxEntropyProductionDensity`. -/
theorem approxEntropyProductionDensity_def (A : SystemAssumptions) {σ ε : ℝ}
    (W : ApproxSolution A σ ε) (p : ℝ × Space3) :
    approxEntropyProductionDensity A W p =
      diffusiveDissipation A (fun i x ↦ W.ρ i (p.1, x)) (fun i x ↦ W.J i (p.1, x)) p.2 +
        (4 / A.α ^ 2) * ‖W.gHalf p‖ ^ 2 + ε * ‖W.gLog p‖ ^ 2 + ε * ‖W.gGrad p‖ ^ 2 := by
  rw [approxEntropyProductionDensity]

/-- Compact space-time cylinder closure `[0, T] × closure Ω` carrying Radon measures. -/
abbrev ClosedCylinder (T : ℝ) (Ω : Opens Space3) : Type :=
  ↥(Icc (0 : ℝ) T ×ˢ closure (Ω : Set Space3))

/-- Target statement of Theorem 3 (`\label{defmeas}`, `L222-246`) asserting existence of
approximate solutions `W_m`, weak-* convergence `μ_m ⇀* μ` in `RadonSignedMeasure`,
and nonnegative defect measure `m ≥ 0` satisfying the decomposition `L237` and entropy-defect
inequality `L243`. -/
def Theorem3Statement : Prop :=
  ∀ A : SystemAssumptions,
    ∃ (σ ε : ℕ → ℝ) (W : ∀ m, ApproxSolution A (σ m) (ε m))
      (Wlim : WeakSolution A)
      (gHalf : ℝ × Space3 → Space3)
      (μ defect : RadonSignedMeasure (ClosedCylinder A.T A.Ω)),
      PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω
        (fun p ↦ if 0 ≤ Wlim.θ p then Wlim.θ p ^ (A.α / 2) else 0) gHalf ∧
      Filter.Tendsto σ Filter.atTop (nhds 0) ∧
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      0 ≤ μ ∧ 0 ≤ defect ∧
      (∀ φ : ContinuousMap (ℝ × Space3) ℝ,
        Filter.Tendsto (fun m ↦
          ∫ p in (spaceTimeCylinder A.T A.Ω : Set (ℝ × Space3)),
            φ p * approxEntropyProductionDensity A (W m) p)
          Filter.atTop (nhds (∫ x : ClosedCylinder A.T A.Ω,
            φ x.1 ∂μ.toSignedMeasure.toJordanDecomposition.posPart))) ∧
      (∀ φ : ContinuousMap (ℝ × Space3) ℝ, 0 ≤ φ →
        (∫ p in (spaceTimeCylinder A.T A.Ω : Set (ℝ × Space3)),
          φ p * (diffusiveDissipation A (fun i x ↦ Wlim.ρ i (p.1, x))
            (fun i x ↦ Wlim.J i (p.1, x)) p.2 + (4 / A.α ^ 2) * ‖gHalf p‖ ^ 2)) +
          (∫ x : ClosedCylinder A.T A.Ω,
            φ x.1 ∂defect.toSignedMeasure.toJordanDecomposition.posPart) =
          ∫ x : ClosedCylinder A.T A.Ω,
            φ x.1 ∂μ.toSignedMeasure.toJordanDecomposition.posPart) ∧
      (∀ᵐ τ ∂timeMeasure A.T,
        entropyFunctional A (fun i x ↦ Wlim.ρ i (τ, x)) (fun x ↦ Wlim.θ (τ, x)) +
          (∫ t in Ioo 0 τ, ∫ x in (A.Ω : Set Space3),
            diffusiveDissipation A (fun i y ↦ Wlim.ρ i (t, y)) (fun i y ↦ Wlim.J i (t, y)) x) +
          (4 / A.α ^ 2) *
            (∫ t in Ioo 0 τ, ∫ x in (A.Ω : Set Space3), ‖gHalf (t, x)‖ ^ 2) +
          (defect.toSignedMeasure.toJordanDecomposition.posPart
            {x : ClosedCylinder A.T A.Ω | x.1.1 ∈ Ioo 0 τ}).toReal ≤
        entropyFunctional A A.ρ₀ A.θ₀)

/-- Characterization of `Theorem3Statement`. -/
@[grind =]
theorem theorem3Statement_iff :
    Theorem3Statement ↔
      ∀ A : SystemAssumptions,
        ∃ (σ ε : ℕ → ℝ) (W : ∀ m, ApproxSolution A (σ m) (ε m))
          (Wlim : WeakSolution A)
          (gHalf : ℝ × Space3 → Space3)
          (μ defect : RadonSignedMeasure (ClosedCylinder A.T A.Ω)),
          PaperLib.PDE.HasSpaceTimeWeakGrad A.T A.Ω
            (fun p ↦ if 0 ≤ Wlim.θ p then Wlim.θ p ^ (A.α / 2) else 0) gHalf ∧
          Filter.Tendsto σ Filter.atTop (nhds 0) ∧
          Filter.Tendsto ε Filter.atTop (nhds 0) ∧
          0 ≤ μ ∧ 0 ≤ defect ∧
          (∀ φ : ContinuousMap (ℝ × Space3) ℝ,
            Filter.Tendsto (fun m ↦
              ∫ p in (spaceTimeCylinder A.T A.Ω : Set (ℝ × Space3)),
                φ p * approxEntropyProductionDensity A (W m) p)
              Filter.atTop (nhds (∫ x : ClosedCylinder A.T A.Ω,
                φ x.1 ∂μ.toSignedMeasure.toJordanDecomposition.posPart))) ∧
          (∀ φ : ContinuousMap (ℝ × Space3) ℝ, 0 ≤ φ →
            (∫ p in (spaceTimeCylinder A.T A.Ω : Set (ℝ × Space3)),
              φ p * (diffusiveDissipation A (fun i x ↦ Wlim.ρ i (p.1, x))
                (fun i x ↦ Wlim.J i (p.1, x)) p.2 + (4 / A.α ^ 2) * ‖gHalf p‖ ^ 2)) +
              (∫ x : ClosedCylinder A.T A.Ω,
                φ x.1 ∂defect.toSignedMeasure.toJordanDecomposition.posPart) =
              ∫ x : ClosedCylinder A.T A.Ω,
                φ x.1 ∂μ.toSignedMeasure.toJordanDecomposition.posPart) ∧
          (∀ᵐ τ ∂timeMeasure A.T,
            entropyFunctional A (fun i x ↦ Wlim.ρ i (τ, x)) (fun x ↦ Wlim.θ (τ, x)) +
              (∫ t in Ioo 0 τ, ∫ x in (A.Ω : Set Space3),
                diffusiveDissipation A (fun i y ↦ Wlim.ρ i (t, y))
                  (fun i y ↦ Wlim.J i (t, y)) x) +
              (4 / A.α ^ 2) *
                (∫ t in Ioo 0 τ, ∫ x in (A.Ω : Set Space3), ‖gHalf (t, x)‖ ^ 2) +
              (defect.toSignedMeasure.toJordanDecomposition.posPart
                {x : ClosedCylinder A.T A.Ω | x.1.1 ∈ Ioo 0 τ}).toReal ≤
            entropyFunctional A A.ρ₀ A.θ₀) :=
  Iff.rfl

end Papers.arxiv_2606_13235
