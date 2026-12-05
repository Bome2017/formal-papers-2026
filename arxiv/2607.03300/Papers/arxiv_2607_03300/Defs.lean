module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucija Nora Farkaš, Sebastian Morel Balbi,
   Hrvoje Štefančić, István Zoltán Kiss, Vinko Zlatić, "Variance of the $SIS$ Epidemic on
   Networks: A Diffusion Approximation", arXiv:2607.03300 (v1),
   https://arxiv.org/abs/2607.03300v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Definitions for the SIS Epidemic Variance Diffusion Approximation

This module defines the mathematical objects of Farkaš, Morel Balbi, Štefančić, Kiss, and
Zlatić, *Variance of the SIS Epidemic on Networks: A Diffusion Approximation*
(`arXiv:2607.03300v1`):

1. **Exact continuous-time Markov chain (CTMC) SIS observables on a finite simple graph**
   (Section 2.1, `sec:stochastic$SIS`): configurations `SisConfig V`, infected/susceptible neighbor
   counts (`infNeighbors`, `susNeighbors`), compartment and half-edge counts (`infCount`,
   `susCount`, `halfEdgeSI`, `halfEdgeSS`, `halfEdgeII`), susceptible-centered wedge counts
   (`wedgeSSI`, `wedgeISI`), infection/recovery transition rates (`infectRate`, `recoverRate`),
   the Markov generator `sisGenerator`, and 3D event jump vectors (`jumpVecSI`, `jumpVecIS`).
2. **Gleeson's approximate master equation (AME) variables and vector field** (Section 2.2,
   `sec:AME`): degree- and neighborhood-resolved compartment fractions, macroscopic half-edge
   densities (`ameMacroS`, `ameMacroSI`, `ameMacroSS`, `ameMacroI`, `ameMacroII`), effective
   neighbor transition rates (`effBetaS`, `effBetaI`, `effGammaS`, `effGammaI`), and the AME
   ODE right-hand sides (`ameDriftS`, `ameDriftI`).
3. **Star-motif factors, closed drift, Jacobian, diffusion matrices, PGF, and Lyapunov operator**
   (Sections 2.3 & 3.1–3.2): normalized star-motif moments `starFactor` (`κ_S^{(r)}`, `κ_I^{(r)}`),
   reduced 3D drift `closedDrift`, Jacobian `jacobianMatrix` (Table 1), diffusion matrices
   `infectionDiffusionMatrix` (Table 2), `recoveryDiffusionMatrix` (Table 3), and
   `totalDiffusionMatrix`, degree probability generating function `degreePGF`, and the
   continuous-time Lyapunov covariance operator `lyapunovRHS`.

## Main declarations

- `Papers.arxiv_2607_03300.SisConfig`, `Papers.arxiv_2607_03300.infNeighbors`,
  `Papers.arxiv_2607_03300.susNeighbors`, `Papers.arxiv_2607_03300.halfEdgeSI`,
  `Papers.arxiv_2607_03300.halfEdgeSS`, `Papers.arxiv_2607_03300.halfEdgeII`,
  `Papers.arxiv_2607_03300.wedgeSSI`, `Papers.arxiv_2607_03300.wedgeISI`,
  `Papers.arxiv_2607_03300.sisGenerator`, `Papers.arxiv_2607_03300.jumpVecSI`,
  `Papers.arxiv_2607_03300.jumpVecIS`.
- `Papers.arxiv_2607_03300.ameMacroS`, `Papers.arxiv_2607_03300.ameMacroSI`,
  `Papers.arxiv_2607_03300.ameMacroSS`, `Papers.arxiv_2607_03300.ameDriftS`,
  `Papers.arxiv_2607_03300.ameDriftI`.
- `Papers.arxiv_2607_03300.starFactor`, `Papers.arxiv_2607_03300.closedDrift`,
  `Papers.arxiv_2607_03300.jacobianMatrix`,
  `Papers.arxiv_2607_03300.infectionDiffusionMatrix`,
  `Papers.arxiv_2607_03300.recoveryDiffusionMatrix`,
  `Papers.arxiv_2607_03300.totalDiffusionMatrix`, `Papers.arxiv_2607_03300.degreePGF`,
  `Papers.arxiv_2607_03300.lyapunovRHS`.

## Source correspondence

- `MainForSubmission.tex` (`arXiv:2607.03300v1`): Section 2.1
  (`sec:stochastic$SIS`), Section 2.2 (`sec:AME`), Section 2.3 (`sec:VarianceEquations`),
  Section 3.1 (`sec:approx-pm-sk`), and Section 3.2 (`sec:nabla-kappa`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03300

open scoped Matrix

/-! ### Section 2.1: Exact Stochastic SIS on a Finite Graph -/

/-- Binary epidemic configuration on vertex set `V`: `false` denotes susceptible (`S ≡ 0`) and
`true` denotes infected (`I ≡ 1`). -/
abbrev SisConfig (V : Type*) : Type _ := V → Bool

/-- Susceptible indicator `X_{S,i}(χ) ∈ {0, 1}`: `1` if vertex `i` is susceptible, `0` otherwise. -/
def susInd {V : Type*} (χ : SisConfig V) (i : V) : ℝ :=
  if χ i then 0 else 1

@[simp]
theorem susInd_true {V : Type*} {χ : SisConfig V} {i : V} (h : χ i = true) :
    susInd χ i = 0 := by simp [susInd, h]

@[simp]
theorem susInd_false {V : Type*} {χ : SisConfig V} {i : V} (h : χ i = false) :
    susInd χ i = 1 := by simp [susInd, h]

/-- Infected indicator `χ_i ∈ {0, 1}`: `1` if vertex `i` is infected, `0` otherwise. -/
def infInd {V : Type*} (χ : SisConfig V) (i : V) : ℝ :=
  if χ i then 1 else 0

@[simp]
theorem infInd_true {V : Type*} {χ : SisConfig V} {i : V} (h : χ i = true) :
    infInd χ i = 1 := by simp [infInd, h]

@[simp]
theorem infInd_false {V : Type*} {χ : SisConfig V} {i : V} (h : χ i = false) :
    infInd χ i = 0 := by simp [infInd, h]

theorem susInd_add_infInd {V : Type*} (χ : SisConfig V) (i : V) :
    susInd χ i + infInd χ i = 1 := by
  cases h : χ i <;> simp [h]

theorem susInd_def {V : Type*} (χ : SisConfig V) (i : V) :
    susInd χ i = if χ i then 0 else 1 := by simp only [susInd]

theorem infInd_def {V : Type*} (χ : SisConfig V) (i : V) :
    infInd χ i = if χ i then 1 else 0 := by simp only [infInd]

/-- Number `m_i(χ)` of infected neighbors of vertex `i` in a finite simple graph `G`. -/
def infNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) : ℕ :=
  ((G.neighborFinset i).filter (fun j ↦ χ j = true)).card

theorem infNeighbors_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) :
    infNeighbors G χ i = ((G.neighborFinset i).filter (fun j ↦ χ j = true)).card :=
  by simp only [infNeighbors]

/-- Number `\bar{m}_i(χ) = k_i - m_i(χ)` of susceptible neighbors of vertex `i`. -/
def susNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) : ℕ :=
  G.degree i - infNeighbors G χ i

theorem susNeighbors_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) :
    susNeighbors G χ i = G.degree i - infNeighbors G χ i := by simp only [susNeighbors]

/-- Total number `N_I(χ) = X_I(χ)` of infected vertices in `V`. -/
def infCount {V : Type*} [Fintype V] (χ : SisConfig V) : ℕ :=
  (Finset.univ.filter (fun i ↦ χ i = true)).card

theorem infCount_def {V : Type*} [Fintype V] (χ : SisConfig V) :
    infCount χ = (Finset.univ.filter (fun i ↦ χ i = true)).card := by simp only [infCount]

/-- Total number `S(χ) = X_S(χ)` of susceptible vertices in `V`. -/
def susCount {V : Type*} [Fintype V] (χ : SisConfig V) : ℕ :=
  (Finset.univ.filter (fun i ↦ χ i = false)).card

theorem susCount_def {V : Type*} [Fintype V] (χ : SisConfig V) :
    susCount χ = (Finset.univ.filter (fun i ↦ χ i = false)).card := by simp only [susCount]

/-- Fraction `ρ(χ) = N_I(χ) / |V|` of infected vertices. -/
noncomputable def infFraction {V : Type*} [Fintype V] (χ : SisConfig V) : ℝ :=
  (infCount χ : ℝ) / (Fintype.card V : ℝ)

theorem infFraction_def {V : Type*} [Fintype V] (χ : SisConfig V) :
    infFraction χ = (infCount χ : ℝ) / (Fintype.card V : ℝ) := by simp only [infFraction]

/-- Number `X_{S_{k,m}}(χ)` of susceptible vertices of degree `k` with `m` infected neighbors. -/
def compartmentSCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (k m : ℕ) : ℕ :=
  (Finset.univ.filter (fun i ↦ χ i = false ∧ G.degree i = k ∧ infNeighbors G χ i = m)).card

theorem compartmentSCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (k m : ℕ) :
    compartmentSCount G χ k m =
      (Finset.univ.filter (fun i ↦ χ i = false ∧ G.degree i = k ∧ infNeighbors G χ i = m)).card :=
  by simp only [compartmentSCount]

/-- Number `X_{I_{k,m}}(χ)` of infected vertices of degree `k` with `m` infected neighbors. -/
def compartmentICount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (k m : ℕ) : ℕ :=
  (Finset.univ.filter (fun i ↦ χ i = true ∧ G.degree i = k ∧ infNeighbors G χ i = m)).card

theorem compartmentICount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (k m : ℕ) :
    compartmentICount G χ k m =
      (Finset.univ.filter (fun i ↦ χ i = true ∧ G.degree i = k ∧ infNeighbors G χ i = m)).card :=
  by simp only [compartmentICount]

/-- Number `X_{S_k}(χ)` of susceptible vertices of degree `k`. -/
def degreeSCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i ↦ χ i = false ∧ G.degree i = k)).card

theorem degreeSCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (k : ℕ) :
    degreeSCount G χ k = (Finset.univ.filter (fun i ↦ χ i = false ∧ G.degree i = k)).card :=
  by simp only [degreeSCount]

/-- Number `X_{SI}(χ) = [SI]` of susceptible-infected edges (measured as infected neighbors of
susceptible vertices). -/
def halfEdgeSI {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) : ℕ :=
  ∑ i : V, if χ i = false then infNeighbors G χ i else 0

theorem halfEdgeSI_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) :
    halfEdgeSI G χ = ∑ i : V, if χ i = false then infNeighbors G χ i else 0 :=
  by simp only [halfEdgeSI]

/-- Number `X_{SS}(χ) = 2[SS]` of susceptible-susceptible half-edges. -/
def halfEdgeSS {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) : ℕ :=
  ∑ i : V, if χ i = false then susNeighbors G χ i else 0

theorem halfEdgeSS_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) :
    halfEdgeSS G χ = ∑ i : V, if χ i = false then susNeighbors G χ i else 0 :=
  by simp only [halfEdgeSS]

/-- Number `X_{II}(χ) = 2[II]` of infected-infected half-edges. -/
def halfEdgeII {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) : ℕ :=
  ∑ i : V, if χ i = true then infNeighbors G χ i else 0

theorem halfEdgeII_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) :
    halfEdgeII G χ = ∑ i : V, if χ i = true then infNeighbors G χ i else 0 :=
  by simp only [halfEdgeII]

/-- Susceptible-centered `S-S-I` wedge count `[SSI] = ∑_{i ∈ S} m_i \bar{m}_i`. -/
def wedgeSSI {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) : ℕ :=
  ∑ i : V, if χ i = false then infNeighbors G χ i * susNeighbors G χ i else 0

theorem wedgeSSI_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) :
    wedgeSSI G χ = ∑ i : V, if χ i = false then infNeighbors G χ i * susNeighbors G χ i else 0 :=
  by simp only [wedgeSSI]

/-- Susceptible-centered `I-S-I` wedge count `[ISI] = ∑_{i ∈ S} \binom{m_i}{2}`. -/
def wedgeISI {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) : ℕ :=
  ∑ i : V, if χ i = false then (infNeighbors G χ i).choose 2 else 0

theorem wedgeISI_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) :
    wedgeISI G χ = ∑ i : V, if χ i = false then (infNeighbors G χ i).choose 2 else 0 :=
  by simp only [wedgeISI]

/-- Configuration `χ^{i,+}` obtained by infecting vertex `i`. -/
def infectFlip {V : Type*} [DecidableEq V] (χ : SisConfig V) (i : V) : SisConfig V :=
  Function.update χ i true

theorem infectFlip_def {V : Type*} [DecidableEq V] (χ : SisConfig V) (i : V) :
    infectFlip χ i = Function.update χ i true := by simp only [infectFlip]

@[simp]
theorem infectFlip_apply {V : Type*} [DecidableEq V] (χ : SisConfig V) (i j : V) :
    infectFlip χ i j = if j = i then true else χ j := by
  simp only [infectFlip, Function.update_apply]

/-- Configuration `χ^{i,-}` obtained by recovering vertex `i`. -/
def recoverFlip {V : Type*} [DecidableEq V] (χ : SisConfig V) (i : V) : SisConfig V :=
  Function.update χ i false

theorem recoverFlip_def {V : Type*} [DecidableEq V] (χ : SisConfig V) (i : V) :
    recoverFlip χ i = Function.update χ i false := by simp only [recoverFlip]

@[simp]
theorem recoverFlip_apply {V : Type*} [DecidableEq V] (χ : SisConfig V) (i j : V) :
    recoverFlip χ i j = if j = i then false else χ j := by
  simp only [recoverFlip, Function.update_apply]

/-- Instantaneous infection transition rate `t(χ, χ^{i,+}) = β (1 - χ_i) m_i(χ)` at vertex `i`. -/
def infectRate {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (χ : SisConfig V) (i : V) : ℝ :=
  β * susInd χ i * (infNeighbors G χ i : ℝ)

theorem infectRate_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (χ : SisConfig V) (i : V) :
    infectRate G β χ i = β * susInd χ i * (infNeighbors G χ i : ℝ) := by simp only [infectRate]

/-- Instantaneous recovery transition rate `t(χ, χ^{i,-}) = γ χ_i` at vertex `i`. -/
def recoverRate {V : Type*} (γ : ℝ) (χ : SisConfig V) (i : V) : ℝ :=
  γ * infInd χ i

theorem recoverRate_def {V : Type*} (γ : ℝ) (χ : SisConfig V) (i : V) :
    recoverRate γ χ i = γ * infInd χ i := by simp only [recoverRate]

/-- Infinitesimal generator `L f(χ)` of the continuous-time Markovian SIS process on `G`. -/
def sisGenerator {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β γ : ℝ) (f : SisConfig V → ℝ) (χ : SisConfig V) : ℝ :=
  ∑ i : V, infectRate G β χ i * (f (infectFlip χ i) - f χ) +
    ∑ i : V, recoverRate γ χ i * (f (recoverFlip χ i) - f χ)

theorem sisGenerator_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β γ : ℝ) (f : SisConfig V → ℝ) (χ : SisConfig V) :
    sisGenerator G β γ f χ =
      ∑ i : V, infectRate G β χ i * (f (infectFlip χ i) - f χ) +
        ∑ i : V, recoverRate γ χ i * (f (recoverFlip χ i) - f χ) := by simp only [sisGenerator]

/-- Infection jump vector `ΔX_i^{S → I} = X_{S,i} (-1, \bar{m}_i - m_i, -2\bar{m}_i)`. -/
def jumpVecSI {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) : Fin 3 → ℝ :=
  fun a ↦ susInd χ i * match a with
    | 0 => -1
    | 1 => (susNeighbors G χ i : ℝ) - (infNeighbors G χ i : ℝ)
    | 2 => -2 * (susNeighbors G χ i : ℝ)

/-- Vertex-level infection rate factor `A_i^{S → I} = β m_i(χ)`. -/
def jumpRateSI {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (χ : SisConfig V) (i : V) : ℝ :=
  β * (infNeighbors G χ i : ℝ)

theorem jumpRateSI_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (χ : SisConfig V) (i : V) :
    jumpRateSI G β χ i = β * (infNeighbors G χ i : ℝ) := by simp only [jumpRateSI]

/-- Recovery jump vector `ΔX_i^{I → S} = (1 - X_{S,i}) (+1, m_i - \bar{m}_i, 2\bar{m}_i)`. -/
def jumpVecIS {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) : Fin 3 → ℝ :=
  fun a ↦ (1 - susInd χ i) * match a with
    | 0 => 1
    | 1 => (infNeighbors G χ i : ℝ) - (susNeighbors G χ i : ℝ)
    | 2 => 2 * (susNeighbors G χ i : ℝ)

/-- Vertex-level recovery rate factor `A_i^{I → S} = γ`. -/
def jumpRateIS (γ : ℝ) : ℝ := γ

theorem jumpRateIS_def (γ : ℝ) : jumpRateIS γ = γ := by simp only [jumpRateIS]

@[simp]
theorem jumpVecSI_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) :
    jumpVecSI G χ i 0 = susInd χ i * (-1) := by
  simp only [jumpVecSI]

@[simp]
theorem jumpVecSI_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) :
    jumpVecSI G χ i 1 = susInd χ i * ((susNeighbors G χ i : ℝ) - (infNeighbors G χ i : ℝ)) := by
  simp only [jumpVecSI]

@[simp]
theorem jumpVecSI_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) :
    jumpVecSI G χ i 2 = susInd χ i * (-2 * (susNeighbors G χ i : ℝ)) := by
  simp only [jumpVecSI]

@[simp]
theorem jumpVecIS_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) :
    jumpVecIS G χ i 0 = (1 - susInd χ i) * 1 := by
  simp only [jumpVecIS]

@[simp]
theorem jumpVecIS_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) :
    jumpVecIS G χ i 1 =
      (1 - susInd χ i) * ((infNeighbors G χ i : ℝ) - (susNeighbors G χ i : ℝ)) := by
  simp only [jumpVecIS]

@[simp]
theorem jumpVecIS_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : SisConfig V) (i : V) :
    jumpVecIS G χ i 2 = (1 - susInd χ i) * (2 * (susNeighbors G χ i : ℝ)) := by
  simp only [jumpVecIS]

/-! ### Section 2.2: Gleeson's Approximate Master Equation (AME) -/

/-- Mean degree `⟨k⟩ = ∑_{k = kMin}^{kMax} k P(k)` of a degree distribution `P`. -/
def meanDegree (kMin kMax : ℕ) (P : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * P k

theorem meanDegree_def (kMin kMax : ℕ) (P : ℕ → ℝ) :
    meanDegree kMin kMax P = ∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * P k := by simp only [meanDegree]

/-- Degree-resolved infected fraction `ρ_k = ∑_{m=0}^k ϕ(I, m | k)`. -/
def ameInfDegFrac (ϕI : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), ϕI k m

theorem ameInfDegFrac_def (ϕI : ℕ → ℕ → ℝ) (k : ℕ) :
    ameInfDegFrac ϕI k = ∑ m ∈ Finset.range (k + 1), ϕI k m := by simp only [ameInfDegFrac]

/-- Total infected fraction `ρ = ∑_{k = kMin}^{kMax} P(k) ρ_k`. -/
def ameInfFrac (kMin kMax : ℕ) (P : ℕ → ℝ) (ϕI : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc kMin kMax, P k * ameInfDegFrac ϕI k

theorem ameInfFrac_def (kMin kMax : ℕ) (P : ℕ → ℝ) (ϕI : ℕ → ℕ → ℝ) :
    ameInfFrac kMin kMax P ϕI = ∑ k ∈ Finset.Icc kMin kMax, P k * ameInfDegFrac ϕI k :=
  by simp only [ameInfFrac]

/-- Joint susceptible-degree measure `ϕ(S, k) = P(k) ∑_{m=0}^k ϕ(S, m | k)`. -/
def ameJointS (P : ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  P k * ∑ m ∈ Finset.range (k + 1), ϕS k m

theorem ameJointS_def (P : ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) (k : ℕ) :
    ameJointS P ϕS k = P k * ∑ m ∈ Finset.range (k + 1), ϕS k m := by simp only [ameJointS]

/-- Joint infected-degree measure `ϕ(I, k) = P(k) ∑_{m=0}^k ϕ(I, m | k)`. -/
def ameJointI (P : ℕ → ℝ) (ϕI : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  P k * ∑ m ∈ Finset.range (k + 1), ϕI k m

theorem ameJointI_def (P : ℕ → ℝ) (ϕI : ℕ → ℕ → ℝ) (k : ℕ) :
    ameJointI P ϕI k = P k * ∑ m ∈ Finset.range (k + 1), ϕI k m := by simp only [ameJointI]

/-- Macroscopic susceptible fraction `ϕ(S) = ∑_{k = kMin}^{kMax} ϕ(S, k)`. -/
def ameMacroS (kMin kMax : ℕ) (P : ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc kMin kMax, ameJointS P ϕS k

theorem ameMacroS_def (kMin kMax : ℕ) (P : ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) :
    ameMacroS kMin kMax P ϕS = ∑ k ∈ Finset.Icc kMin kMax, ameJointS P ϕS k :=
  by simp only [ameMacroS]

/-- Macroscopic `SI` half-edge density `ϕ([SI]) = ∑_{k} P(k) ∑_{m=0}^k m ϕ(S, m | k)`. -/
def ameMacroSI (kMin kMax : ℕ) (P : ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc kMin kMax, P k * ∑ m ∈ Finset.range (k + 1), (m : ℝ) * ϕS k m

theorem ameMacroSI_def (kMin kMax : ℕ) (P : ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) :
    ameMacroSI kMin kMax P ϕS =
      ∑ k ∈ Finset.Icc kMin kMax, P k * ∑ m ∈ Finset.range (k + 1), (m : ℝ) * ϕS k m :=
  by simp only [ameMacroSI]

/-- Macroscopic `SS` half-edge density `ϕ([SS]) = ∑_{k} P(k) ∑_{m=0}^k (k - m) ϕ(S, m | k)`. -/
def ameMacroSS (kMin kMax : ℕ) (P : ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc kMin kMax, P k * ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * ϕS k m

theorem ameMacroSS_def (kMin kMax : ℕ) (P : ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) :
    ameMacroSS kMin kMax P ϕS =
      ∑ k ∈ Finset.Icc kMin kMax, P k * ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * ϕS k m :=
  by simp only [ameMacroSS]

/-- Macroscopic infected fraction `ϕ(I) = 1 - ϕ(S)`. -/
def ameMacroI (ϕS_macro : ℝ) : ℝ :=
  1 - ϕS_macro

theorem ameMacroI_def (ϕS_macro : ℝ) : ameMacroI ϕS_macro = 1 - ϕS_macro := by simp only [ameMacroI]

/-- Macroscopic `II` half-edge density `ϕ([II]) = ⟨k⟩ - 2 ϕ([SI]) - ϕ([SS])`. -/
def ameMacroII (kAvg ϕSI ϕSS : ℝ) : ℝ :=
  kAvg - 2 * ϕSI - ϕSS

theorem ameMacroII_def (kAvg ϕSI ϕSS : ℝ) : ameMacroII kAvg ϕSI ϕSS = kAvg - 2 * ϕSI - ϕSS :=
  by simp only [ameMacroII]

/-- Effective neighbor infection rate `β_S` around a susceptible vertex. -/
noncomputable def effBetaS (kMin kMax : ℕ) (P : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc kMin kMax, P k *
      ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * F k m * ϕS k m) /
    (∑ k ∈ Finset.Icc kMin kMax, P k *
      ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * ϕS k m)

theorem effBetaS_def (kMin kMax : ℕ) (P : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) :
    effBetaS kMin kMax P F ϕS =
      (∑ k ∈ Finset.Icc kMin kMax, P k *
          ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * F k m * ϕS k m) /
        (∑ k ∈ Finset.Icc kMin kMax, P k *
          ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * ϕS k m) := by simp only [effBetaS]

/-- Effective neighbor infection rate `β_I` around an infected vertex. -/
noncomputable def effBetaI (kMin kMax : ℕ) (P : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc kMin kMax, P k *
      ∑ m ∈ Finset.range (k + 1), (m : ℝ) * F k m * ϕS k m) /
    (∑ k ∈ Finset.Icc kMin kMax, P k *
      ∑ m ∈ Finset.range (k + 1), (m : ℝ) * ϕS k m)

theorem effBetaI_def (kMin kMax : ℕ) (P : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (ϕS : ℕ → ℕ → ℝ) :
    effBetaI kMin kMax P F ϕS =
      (∑ k ∈ Finset.Icc kMin kMax, P k *
          ∑ m ∈ Finset.range (k + 1), (m : ℝ) * F k m * ϕS k m) /
        (∑ k ∈ Finset.Icc kMin kMax, P k *
          ∑ m ∈ Finset.range (k + 1), (m : ℝ) * ϕS k m) := by simp only [effBetaI]

/-- Effective neighbor recovery rate `γ_S` around a susceptible vertex. -/
noncomputable def effGammaS (kMin kMax : ℕ) (P : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (ϕI : ℕ → ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc kMin kMax, P k *
      ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * R k m * ϕI k m) /
    (∑ k ∈ Finset.Icc kMin kMax, P k *
      ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * ϕI k m)

theorem effGammaS_def (kMin kMax : ℕ) (P : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (ϕI : ℕ → ℕ → ℝ) :
    effGammaS kMin kMax P R ϕI =
      (∑ k ∈ Finset.Icc kMin kMax, P k *
          ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * R k m * ϕI k m) /
        (∑ k ∈ Finset.Icc kMin kMax, P k *
          ∑ m ∈ Finset.range (k + 1), ((k - m : ℕ) : ℝ) * ϕI k m) := by simp only [effGammaS]

/-- Effective neighbor recovery rate `γ_I` around an infected vertex. -/
noncomputable def effGammaI (kMin kMax : ℕ) (P : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (ϕI : ℕ → ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc kMin kMax, P k *
      ∑ m ∈ Finset.range (k + 1), (m : ℝ) * R k m * ϕI k m) /
    (∑ k ∈ Finset.Icc kMin kMax, P k *
      ∑ m ∈ Finset.range (k + 1), (m : ℝ) * ϕI k m)

theorem effGammaI_def (kMin kMax : ℕ) (P : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (ϕI : ℕ → ℕ → ℝ) :
    effGammaI kMin kMax P R ϕI =
      (∑ k ∈ Finset.Icc kMin kMax, P k *
          ∑ m ∈ Finset.range (k + 1), (m : ℝ) * R k m * ϕI k m) /
        (∑ k ∈ Finset.Icc kMin kMax, P k *
          ∑ m ∈ Finset.range (k + 1), (m : ℝ) * ϕI k m) := by simp only [effGammaI]

/-- Right-hand side of the AME differential equation for `ϕ(S, m | k)` (`0 ≤ m ≤ k`, zero
outside range). -/
def ameDriftS (F R : ℕ → ℕ → ℝ) (βS γS : ℝ) (ϕS ϕI : ℕ → ℕ → ℝ) (k m : ℕ) : ℝ :=
  if m ≤ k then
    -F k m * ϕS k m + R k m * ϕI k m +
      γS * ((if m + 1 ≤ k then ((m + 1 : ℕ) : ℝ) * ϕS k (m + 1) else 0) -
        (m : ℝ) * ϕS k m) +
      βS * ((if 1 ≤ m then ((k - (m - 1) : ℕ) : ℝ) * ϕS k (m - 1) else 0) -
        ((k - m : ℕ) : ℝ) * ϕS k m)
  else 0

theorem ameDriftS_def (F R : ℕ → ℕ → ℝ) (βS γS : ℝ) (ϕS ϕI : ℕ → ℕ → ℝ) (k m : ℕ) :
    ameDriftS F R βS γS ϕS ϕI k m =
      if m ≤ k then
        -F k m * ϕS k m + R k m * ϕI k m +
          γS * ((if m + 1 ≤ k then ((m + 1 : ℕ) : ℝ) * ϕS k (m + 1) else 0) -
            (m : ℝ) * ϕS k m) +
          βS * ((if 1 ≤ m then ((k - (m - 1) : ℕ) : ℝ) * ϕS k (m - 1) else 0) -
            ((k - m : ℕ) : ℝ) * ϕS k m)
      else 0 := by simp only [ameDriftS]

/-- Right-hand side of the AME differential equation for `ϕ(I, m | k)` (`0 ≤ m ≤ k`, zero
outside range). -/
def ameDriftI (F R : ℕ → ℕ → ℝ) (βI γI : ℝ) (ϕS ϕI : ℕ → ℕ → ℝ) (k m : ℕ) : ℝ :=
  if m ≤ k then
    F k m * ϕS k m - R k m * ϕI k m +
      γI * ((if m + 1 ≤ k then ((m + 1 : ℕ) : ℝ) * ϕI k (m + 1) else 0) -
        (m : ℝ) * ϕI k m) +
      βI * ((if 1 ≤ m then ((k - (m - 1) : ℕ) : ℝ) * ϕI k (m - 1) else 0) -
        ((k - m : ℕ) : ℝ) * ϕI k m)
  else 0

theorem ameDriftI_def (F R : ℕ → ℕ → ℝ) (βI γI : ℝ) (ϕS ϕI : ℕ → ℕ → ℝ) (k m : ℕ) :
    ameDriftI F R βI γI ϕS ϕI k m =
      if m ≤ k then
        F k m * ϕS k m - R k m * ϕI k m +
          γI * ((if m + 1 ≤ k then ((m + 1 : ℕ) : ℝ) * ϕI k (m + 1) else 0) -
            (m : ℝ) * ϕI k m) +
          βI * ((if 1 ≤ m then ((k - (m - 1) : ℕ) : ℝ) * ϕI k (m - 1) else 0) -
            ((k - m : ℕ) : ℝ) * ϕI k m)
      else 0 := by simp only [ameDriftI]

/-! ### Sections 2.3 & 3.1–3.2: Star-Motif Factors, Closed Drift, Jacobian & Diffusion Matrices -/

/-- Normalized `r`-star motif factor `κ^{(r)}` for a joint degree measure `ϕJoint(k)`:
`κ^{(r)} = (∑_k ϕJoint(k))^{r - 1} (∑_k (k)_r ϕJoint(k)) / (∑_k k ϕJoint(k))^r`. -/
noncomputable def starFactor (kMin kMax : ℕ) (ϕJoint : ℕ → ℝ) (r : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc kMin kMax, ϕJoint k) ^ (r - 1) *
    ((∑ k ∈ Finset.Icc kMin kMax, (k.descFactorial r : ℝ) * ϕJoint k) /
      (∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * ϕJoint k) ^ r)

theorem starFactor_def (kMin kMax : ℕ) (ϕJoint : ℕ → ℝ) (r : ℕ) :
    starFactor kMin kMax ϕJoint r =
      (∑ k ∈ Finset.Icc kMin kMax, ϕJoint k) ^ (r - 1) *
        ((∑ k ∈ Finset.Icc kMin kMax, (k.descFactorial r : ℝ) * ϕJoint k) /
          (∑ k ∈ Finset.Icc kMin kMax, (k : ℝ) * ϕJoint k) ^ r) := by simp only [starFactor]

/-- Reduced 3D deterministic drift vector `(dϕ_S/dt, dϕ_{SI}/dt, dϕ_{SS}/dt)` evaluated at
`x = (ϕ_S, ϕ_{SI}, ϕ_{SS})`. -/
noncomputable def closedDrift (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => -β * x 1 + γ * ameMacroI (x 0)
  | 1 => β * κ2S * (x 1 * (x 2 - x 1) / x 0) - β * x 1 + γ * (ameMacroII kAvg (x 1) (x 2) - x 1)
  | 2 => -2 * β * κ2S * (x 1 * x 2 / x 0) + 2 * γ * x 1

@[simp]
theorem closedDrift_zero (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) :
    closedDrift β γ kAvg κ2S x 0 = -β * x 1 + γ * (1 - x 0) := by
  simp only [closedDrift, ameMacroI]

@[simp]
theorem closedDrift_one (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) :
    closedDrift β γ kAvg κ2S x 1 =
      β * κ2S * (x 1 * (x 2 - x 1) / x 0) - β * x 1 + γ * ((kAvg - 2 * x 1 - x 2) - x 1) := by
  simp only [closedDrift, ameMacroII]

@[simp]
theorem closedDrift_two (β γ kAvg κ2S : ℝ) (x : Fin 3 → ℝ) :
    closedDrift β γ kAvg κ2S x 2 = -2 * β * κ2S * (x 1 * x 2 / x 0) + 2 * γ * x 1 := by
  simp only [closedDrift]

/-- Jacobian matrix `J` of the reduced deterministic drift (Table 1 of `arXiv:2607.03300v1`),
with `κ_S^{(2)}` treated as a constant coefficient. -/
noncomputable def jacobianMatrix (β γ κ2S : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | 0, 0 => -γ
    | 0, 1 => -β
    | 0, 2 => 0
    | 1, 0 => -β * κ2S * (x 1 * (x 2 - x 1) / (x 0) ^ 2)
    | 1, 1 => β * κ2S * ((x 2 - 2 * x 1) / x 0) - β - 3 * γ
    | 1, 2 => β * κ2S * (x 1 / x 0) - γ
    | 2, 0 => 2 * β * κ2S * (x 1 * x 2 / (x 0) ^ 2)
    | 2, 1 => -2 * β * κ2S * (x 2 / x 0) + 2 * γ
    | 2, 2 => -2 * β * κ2S * (x 1 / x 0)

@[simp]
theorem jacobianMatrix_apply (β γ κ2S : ℝ) (x : Fin 3 → ℝ) (a b : Fin 3) :
    jacobianMatrix β γ κ2S x a b = match a, b with
      | 0, 0 => -γ
      | 0, 1 => -β
      | 0, 2 => 0
      | 1, 0 => -β * κ2S * (x 1 * (x 2 - x 1) / (x 0) ^ 2)
      | 1, 1 => β * κ2S * ((x 2 - 2 * x 1) / x 0) - β - 3 * γ
      | 1, 2 => β * κ2S * (x 1 / x 0) - γ
      | 2, 0 => 2 * β * κ2S * (x 1 * x 2 / (x 0) ^ 2)
      | 2, 1 => -2 * β * κ2S * (x 2 / x 0) + 2 * γ
      | 2, 2 => -2 * β * κ2S * (x 1 / x 0) := by
  fin_cases a <;> fin_cases b <;> simp only [jacobianMatrix, Matrix.of_apply]

/-- Symmetric infection diffusion matrix `B^{S → I}` (Table 2 of `arXiv:2607.03300v1`). -/
noncomputable def infectionDiffusionMatrix (β κ2S κ3S : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | 0, 0 => β * x 1
    | 0, 1 => -β * κ2S * (x 1 * (x 2 - x 1) / x 0) + β * x 1
    | 0, 2 => 2 * β * κ2S * (x 1 * x 2 / x 0)
    | 1, 0 => -β * κ2S * (x 1 * (x 2 - x 1) / x 0) + β * x 1
    | 1, 1 => β * κ3S * (x 1 * (x 2 - x 1) ^ 2 / (x 0) ^ 2) -
        β * κ2S * (x 1 * (x 2 - 3 * x 1) / x 0) + β * x 1
    | 1, 2 => -2 * β * κ3S * (x 1 * x 2 * (x 2 - x 1) / (x 0) ^ 2)
    | 2, 0 => 2 * β * κ2S * (x 1 * x 2 / x 0)
    | 2, 1 => -2 * β * κ3S * (x 1 * x 2 * (x 2 - x 1) / (x 0) ^ 2)
    | 2, 2 => 4 * β * (x 1 * x 2 / x 0) * (κ3S * (x 2 / x 0) + κ2S)

@[simp]
theorem infectionDiffusionMatrix_apply (β κ2S κ3S : ℝ) (x : Fin 3 → ℝ) (a b : Fin 3) :
    infectionDiffusionMatrix β κ2S κ3S x a b = match a, b with
      | 0, 0 => β * x 1
      | 0, 1 => -β * κ2S * (x 1 * (x 2 - x 1) / x 0) + β * x 1
      | 0, 2 => 2 * β * κ2S * (x 1 * x 2 / x 0)
      | 1, 0 => -β * κ2S * (x 1 * (x 2 - x 1) / x 0) + β * x 1
      | 1, 1 => β * κ3S * (x 1 * (x 2 - x 1) ^ 2 / (x 0) ^ 2) -
          β * κ2S * (x 1 * (x 2 - 3 * x 1) / x 0) + β * x 1
      | 1, 2 => -2 * β * κ3S * (x 1 * x 2 * (x 2 - x 1) / (x 0) ^ 2)
      | 2, 0 => 2 * β * κ2S * (x 1 * x 2 / x 0)
      | 2, 1 => -2 * β * κ3S * (x 1 * x 2 * (x 2 - x 1) / (x 0) ^ 2)
      | 2, 2 => 4 * β * (x 1 * x 2 / x 0) * (κ3S * (x 2 / x 0) + κ2S) := by
  fin_cases a <;> fin_cases b <;> simp only [infectionDiffusionMatrix, Matrix.of_apply]

/-- Symmetric recovery diffusion matrix `B^{I → S}` (Table 3 of `arXiv:2607.03300v1`). -/
noncomputable def recoveryDiffusionMatrix (γ kAvg κ2I : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let ϕI := ameMacroI (x 0)
  let ϕII := ameMacroII kAvg (x 1) (x 2)
  Matrix.of fun a b ↦ match a, b with
    | 0, 0 => γ * ϕI
    | 0, 1 => γ * (ϕII - x 1)
    | 0, 2 => 2 * γ * x 1
    | 1, 0 => γ * (ϕII - x 1)
    | 1, 1 => γ * κ2I * ((ϕII - x 1) ^ 2 / ϕI) + γ * (ϕII + x 1)
    | 1, 2 => 2 * γ * κ2I * (x 1 * (ϕII - x 1) / ϕI) - 2 * γ * x 1
    | 2, 0 => 2 * γ * x 1
    | 2, 1 => 2 * γ * κ2I * (x 1 * (ϕII - x 1) / ϕI) - 2 * γ * x 1
    | 2, 2 => 4 * γ * x 1 * (1 + κ2I * (x 1 / ϕI))

@[simp]
theorem recoveryDiffusionMatrix_apply (γ kAvg κ2I : ℝ) (x : Fin 3 → ℝ) (a b : Fin 3) :
    recoveryDiffusionMatrix γ kAvg κ2I x a b =
      let ϕI := ameMacroI (x 0)
      let ϕII := ameMacroII kAvg (x 1) (x 2)
      match a, b with
      | 0, 0 => γ * ϕI
      | 0, 1 => γ * (ϕII - x 1)
      | 0, 2 => 2 * γ * x 1
      | 1, 0 => γ * (ϕII - x 1)
      | 1, 1 => γ * κ2I * ((ϕII - x 1) ^ 2 / ϕI) + γ * (ϕII + x 1)
      | 1, 2 => 2 * γ * κ2I * (x 1 * (ϕII - x 1) / ϕI) - 2 * γ * x 1
      | 2, 0 => 2 * γ * x 1
      | 2, 1 => 2 * γ * κ2I * (x 1 * (ϕII - x 1) / ϕI) - 2 * γ * x 1
      | 2, 2 => 4 * γ * x 1 * (1 + κ2I * (x 1 / ϕI)) := by
  fin_cases a <;> fin_cases b <;> simp only [recoveryDiffusionMatrix, Matrix.of_apply]

/-- Total diffusion (noise) matrix `B = B^{S → I} + B^{I → S}`. -/
noncomputable def totalDiffusionMatrix (β γ kAvg κ2S κ3S κ2I : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  infectionDiffusionMatrix β κ2S κ3S x + recoveryDiffusionMatrix γ kAvg κ2I x

theorem totalDiffusionMatrix_def (β γ kAvg κ2S κ3S κ2I : ℝ) (x : Fin 3 → ℝ) :
    totalDiffusionMatrix β γ kAvg κ2S κ3S κ2I x =
      infectionDiffusionMatrix β κ2S κ3S x + recoveryDiffusionMatrix γ kAvg κ2I x := by
  simp only [totalDiffusionMatrix]

/-- Degree probability generating function `ψ(ϑ) = ∑_{k = kMin}^{kMax} P(k) ϑ^k`. -/
def degreePGF (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc kMin kMax, P k * ϑ ^ k

theorem degreePGF_def (kMin kMax : ℕ) (P : ℕ → ℝ) (ϑ : ℝ) :
    degreePGF kMin kMax P ϑ = ∑ k ∈ Finset.Icc kMin kMax, P k * ϑ ^ k :=
  by simp only [degreePGF]

/-- Right-hand side `J C + C Jᵀ + B` of the continuous-time Lyapunov/Langevin covariance ODE. -/
def lyapunovRHS (J B C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  J * C + C * Jᵀ + B

theorem lyapunovRHS_def (J B C : Matrix (Fin 3) (Fin 3) ℝ) :
    lyapunovRHS J B C = J * C + C * Jᵀ + B := by simp only [lyapunovRHS]

end Papers.arxiv_2607_03300
