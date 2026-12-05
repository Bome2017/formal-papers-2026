module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanya Li, "Diffeomorphism Invariance of
   the Favre-Filtered Compressible Navier--Stokes System under Spacetime Dilation",
   arXiv:2609.11566, https://arxiv.org/abs/2609.11566. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11566.FrechetManifold
public import Papers.arxiv_2609_11566.SpacetimeDilation
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connection

/-!
# Configuration Bundle, Pullback Action, Chain Rule, and First-Jet Prolongation

Sections 1 and 3 of Yuanya Li, *"Diffeomorphism Invariance of the Favre-Filtered Compressible
Navier--Stokes System under Spacetime Dilation"* (`arXiv:2609.11566`).

This module formalizes:
- the 40-dimensional configuration fibre `ConfigFiber = EuclideanSpace ℝ (Fin 40)` encoding the
  Favre-filtered compressible LES fields
  `(ρ̄, ũ_i, p̄, Ē, τ̄_{ij}, q̄_i, τ^{sgs}_{ij}, H^{sgs}_i, σ^{sgs}_{ij}, Q̇ω)`, the trivial
  configuration bundle `ConfigBundle I Ω`, and the Fréchet configuration manifold
  `ConfigSpace I Ω = SmoothMap (spacetimeDomain I Ω) ConfigFiber` (Definition 1.6, Remark 1.7);
- the pullback action `pullbackField` (`ϕ_L^*`) and `configPullback` (`Φ_L`), proved to be a
  topological linear isomorphism and Bastiani `C^∞` diffeomorphism (Definition 3.1, Remark 3.2,
  Proposition 3.3);
- the chain rule `dtDeriv_pullbackField` and `dxDeriv_pullbackField` for spacetime partial
  derivatives of pulled-back fields, passive coordinate derivatives, and the dilated-coordinate
  partial derivative operators `scaledDtDeriv` and `scaledDxDeriv` (Lemma 3.4, Corollary 3.5);
- the first jet bundle via `TauCeti.FirstJetBundle` and the first-jet prolongation
  `jetProlongation` of `ϕ_L`, proved to be a `C^∞` diffeomorphism intertwining
  `FirstJetBundle.jet` (Definition 3.6, Proposition 3.7).

## Main declarations

- `ConfigFiber`, `barrhoFiber`, `tiluFiber`, `barpFiber`, `barEFiber`, `bartauFiber`,
  `barqFiber`, `tauSgsFiber`, `hSgsFiber`, `sigmaSgsFiber`, `qDotFiber`, `mkConfigFiber`,
  `contDiff_mkConfigFiber`, `contDiffOn_mkConfigFiber`: 40-dimensional LES configuration fibre
  and coordinate projections (Definition 1.6, Remark 1.7).
- `ConfigBundle`, `ConfigSpace`, `configBundle_frechetManifold`, `configSpace_isFrechetSpace`,
  `configSpace_frechetManifold`, `barrhoField`, `tiluField`, `barpField`, `barEField`,
  `bartauField`, `barqField`, `tauSgsField`, `hSgsField`, `sigmaSgsField`, `qDotField`:
  configuration bundle, configuration manifold, and smooth component extractors (Definition 1.6).
- `pullbackField`, `configPullback`, `configPullbackSelf`, `configPullback_isBastianiDiffeomorph`,
  `configPullbackSelf_isBastianiDiffeomorph`: pullback topological linear isomorphisms and
  Fréchet diffeomorphisms (Definition 3.1, Remark 3.2, Proposition 3.3).
- `dtDeriv`, `dxDeriv`, `scaledDtDeriv`, `scaledDxDeriv`, `dtDeriv_pullbackField`,
  `dxDeriv_pullbackField`, `scaledDtDeriv_pullbackField`, `scaledDxDeriv_pullbackField`,
  `dtDeriv_passiveField`, `dxDeriv_passiveField`: chain rule and dilated-coordinate derivatives
  (Lemma 3.4, Corollary 3.5).
- `FirstJetFiber`, `jetProlongation`, `jetProlongationDiffeomorph`, `jetProlongation_jet_eq`:
  first jet bundle and prolonged dilation diffeomorphism (Definition 3.6, Proposition 3.7).

## Source correspondence

- `diffeomorphism_one.tex`:
  - Definition 1.6 & Remark 1.7 (`\label{sec:infdim}`): `ConfigFiber`, `ConfigBundle`,
    `ConfigSpace`, `configBundle_frechetManifold`, `configSpace_isFrechetSpace`,
    `configSpace_frechetManifold`, `mkConfigFiber`, `contDiff_mkConfigFiber`, and the component
    extractors `barrhoField` through `qDotField`.
  - Definition 3.1 & Remark 3.2 (`\label{sec:induced}`): `pullbackField`, `configPullback`,
    `configPullbackSelf`, `pushforwardConfig`.
  - Proposition 3.3 (`\label{prop:frechet-diffeo}`): `configPullback`, `configPullbackSelf`,
    `configPullback_isBastianiDiffeomorph`, `configPullbackSelf_isBastianiDiffeomorph`.
  - Lemma 3.4 (`\label{lem:chain}`): `dtDeriv_pullbackField`, `dxDeriv_pullbackField`.
  - Corollary 3.5 (`\label{cor:scaled-deriv}`): `scaledDtDeriv`, `scaledDxDeriv`,
    `scaledDtDeriv_pullbackField`, `scaledDxDeriv_pullbackField`, `dtDeriv_passiveField`,
    `dxDeriv_passiveField`.
  - Definition 3.6 & Proposition 3.7 (`\label{prop:jet-prolong}`): `FirstJetFiber`,
    `FirstJetSpace`, `jetProlongation`, `jetProlongationDiffeomorph`, `jetProlongation_jet_eq`.
-/

@[expose] public section

noncomputable section

open LocallyConvex Set Filter TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_11566

/-! ### Definition 1.6 & Remark 1.7: 40-Dimensional LES Configuration Fibre and Bundle -/

/-- The 40-dimensional configuration fibre `V = ℝ^{1+3+1+1+9+3+9+3+9+1} ≅ ℝ^{40}` of the
Favre-filtered compressible Navier--Stokes system. -/
abbrev ConfigFiber : Type := EuclideanSpace ℝ (Fin 40)

/-- Fibre index of the filtered density `ρ̄`. -/
def idxRho : Fin 40 := ⟨0, by decide⟩

/-- Fibre index of the Favre-averaged velocity component `ũ_i` (`i ∈ Fin 3`). -/
def idxVel (i : Fin 3) : Fin 40 := ⟨1 + i.1, by omega⟩

/-- Fibre index of the filtered pressure `p̄`. -/
def idxPress : Fin 40 := ⟨4, by decide⟩

/-- Fibre index of the Favre-averaged total energy `Ē`. -/
def idxEnergy : Fin 40 := ⟨5, by decide⟩

/-- Fibre index of the viscous stress tensor component `τ̄_{ij}` (`i, j ∈ Fin 3`). -/
def idxTau (i j : Fin 3) : Fin 40 := ⟨6 + 3 * i.1 + j.1, by omega⟩

/-- Fibre index of the molecular heat flux component `q̄_i` (`i ∈ Fin 3`). -/
def idxHeat (i : Fin 3) : Fin 40 := ⟨15 + i.1, by omega⟩

/-- Fibre index of the subgrid-scale stress component `τ^{sgs}_{ij}` (`i, j ∈ Fin 3`). -/
def idxTauSgs (i j : Fin 3) : Fin 40 := ⟨18 + 3 * i.1 + j.1, by omega⟩

/-- Fibre index of the subgrid-scale enthalpy/energy flux component `H^{sgs}_i` (`i ∈ Fin 3`). -/
def idxHSgs (i : Fin 3) : Fin 40 := ⟨27 + i.1, by omega⟩

/-- Fibre index of the subgrid-scale viscous work tensor component `σ^{sgs}_{ij}`
(`i, j ∈ Fin 3`). -/
def idxSigmaSgs (i j : Fin 3) : Fin 40 := ⟨30 + 3 * i.1 + j.1, by omega⟩

/-- Fibre index of the energy source term `Q̇ω`. -/
def idxQDot : Fin 40 := ⟨39, by decide⟩

/-- Continuous linear projection extracting `ρ̄` from `ConfigFiber`. -/
def barrhoFiber : ConfigFiber →L[ℝ] ℝ := EuclideanSpace.proj idxRho

/-- Continuous linear projection extracting `ũ_i` from `ConfigFiber`. -/
def tiluFiber (i : Fin 3) : ConfigFiber →L[ℝ] ℝ := EuclideanSpace.proj (idxVel i)

/-- Continuous linear projection extracting `p̄` from `ConfigFiber`. -/
def barpFiber : ConfigFiber →L[ℝ] ℝ := EuclideanSpace.proj idxPress

/-- Continuous linear projection extracting `Ē` from `ConfigFiber`. -/
def barEFiber : ConfigFiber →L[ℝ] ℝ := EuclideanSpace.proj idxEnergy

/-- Continuous linear projection extracting `τ̄_{ij}` from `ConfigFiber`. -/
def bartauFiber (i j : Fin 3) : ConfigFiber →L[ℝ] ℝ := EuclideanSpace.proj (idxTau i j)

/-- Continuous linear projection extracting `q̄_i` from `ConfigFiber`. -/
def barqFiber (i : Fin 3) : ConfigFiber →L[ℝ] ℝ := EuclideanSpace.proj (idxHeat i)

/-- Continuous linear projection extracting `τ^{sgs}_{ij}` from `ConfigFiber`. -/
def tauSgsFiber (i j : Fin 3) : ConfigFiber →L[ℝ] ℝ := EuclideanSpace.proj (idxTauSgs i j)

/-- Continuous linear projection extracting `H^{sgs}_i` from `ConfigFiber`. -/
def hSgsFiber (i : Fin 3) : ConfigFiber →L[ℝ] ℝ := EuclideanSpace.proj (idxHSgs i)

/-- Continuous linear projection extracting `σ^{sgs}_{ij}` from `ConfigFiber`. -/
def sigmaSgsFiber (i j : Fin 3) : ConfigFiber →L[ℝ] ℝ := EuclideanSpace.proj (idxSigmaSgs i j)

/-- Continuous linear projection extracting `Q̇ω` from `ConfigFiber`. -/
def qDotFiber : ConfigFiber →L[ℝ] ℝ := EuclideanSpace.proj idxQDot

/-- Assemble a `ConfigFiber` vector from its ten physical tensor field components. -/
def mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ)
    (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) : ConfigFiber :=
  WithLp.toLp 2 fun k : Fin 40 ↦
    if k.1 = 0 then ρ
    else if h1 : k.1 < 4 then u ⟨k.1 - 1, by omega⟩
    else if k.1 = 4 then p
    else if k.1 = 5 then E
    else if h2 : k.1 < 15 then τ ⟨(k.1 - 6) / 3, by omega⟩ ⟨(k.1 - 6) % 3, by omega⟩
    else if h3 : k.1 < 18 then q ⟨k.1 - 15, by omega⟩
    else if h4 : k.1 < 27 then τsgs ⟨(k.1 - 18) / 3, by omega⟩ ⟨(k.1 - 18) % 3, by omega⟩
    else if h5 : k.1 < 30 then hsgs ⟨k.1 - 27, by omega⟩
    else if h6 : k.1 < 39 then σsgs ⟨(k.1 - 30) / 3, by omega⟩ ⟨(k.1 - 30) % 3, by omega⟩
    else qdot

@[simp] theorem barrhoFiber_mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) :
    barrhoFiber (mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot) = ρ := rfl

@[simp] theorem tiluFiber_mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) (i : Fin 3) :
    tiluFiber i (mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot) = u i := by
  fin_cases i <;> rfl

@[simp] theorem barpFiber_mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) :
    barpFiber (mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot) = p := rfl

@[simp] theorem barEFiber_mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) :
    barEFiber (mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot) = E := rfl

@[simp] theorem bartauFiber_mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) (i j : Fin 3) :
    bartauFiber i j (mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot) = τ i j := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem barqFiber_mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) (i : Fin 3) :
    barqFiber i (mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot) = q i := by
  fin_cases i <;> rfl

@[simp] theorem tauSgsFiber_mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) (i j : Fin 3) :
    tauSgsFiber i j (mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot) = τsgs i j := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem hSgsFiber_mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) (i : Fin 3) :
    hSgsFiber i (mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot) = hsgs i := by
  fin_cases i <;> rfl

@[simp] theorem sigmaSgsFiber_mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) (i j : Fin 3) :
    sigmaSgsFiber i j (mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot) = σsgs i j := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem qDotFiber_mkConfigFiber (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) :
    qDotFiber (mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot) = qdot := rfl

theorem mkConfigFiber_def (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) :
    mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot =
      WithLp.toLp 2 fun k : Fin 40 ↦
        if k.1 = 0 then ρ
        else if h1 : k.1 < 4 then u ⟨k.1 - 1, by omega⟩
        else if k.1 = 4 then p
        else if k.1 = 5 then E
        else if h2 : k.1 < 15 then τ ⟨(k.1 - 6) / 3, by omega⟩ ⟨(k.1 - 6) % 3, by omega⟩
        else if h3 : k.1 < 18 then q ⟨k.1 - 15, by omega⟩
        else if h4 : k.1 < 27 then τsgs ⟨(k.1 - 18) / 3, by omega⟩ ⟨(k.1 - 18) % 3, by omega⟩
        else if h5 : k.1 < 30 then hsgs ⟨k.1 - 27, by omega⟩
        else if h6 : k.1 < 39 then σsgs ⟨(k.1 - 30) / 3, by omega⟩ ⟨(k.1 - 30) % 3, by omega⟩
        else qdot :=
  rfl

@[simp]
theorem mkConfigFiber_apply (ρ : ℝ) (u : Fin 3 → ℝ) (p E : ℝ)
    (τ : Fin 3 → Fin 3 → ℝ) (q : Fin 3 → ℝ) (τsgs : Fin 3 → Fin 3 → ℝ) (hsgs : Fin 3 → ℝ)
    (σsgs : Fin 3 → Fin 3 → ℝ) (qdot : ℝ) (k : Fin 40) :
    mkConfigFiber ρ u p E τ q τsgs hsgs σsgs qdot k =
      if k.1 = 0 then ρ
      else if h1 : k.1 < 4 then u ⟨k.1 - 1, by omega⟩
      else if k.1 = 4 then p
      else if k.1 = 5 then E
      else if h2 : k.1 < 15 then τ ⟨(k.1 - 6) / 3, by omega⟩ ⟨(k.1 - 6) % 3, by omega⟩
      else if h3 : k.1 < 18 then q ⟨k.1 - 15, by omega⟩
      else if h4 : k.1 < 27 then τsgs ⟨(k.1 - 18) / 3, by omega⟩ ⟨(k.1 - 18) % 3, by omega⟩
      else if h5 : k.1 < 30 then hsgs ⟨k.1 - 27, by omega⟩
      else if h6 : k.1 < 39 then σsgs ⟨(k.1 - 30) / 3, by omega⟩ ⟨(k.1 - 30) % 3, by omega⟩
      else qdot :=
  rfl

/-- Assembling ten `C^n` scalar component families into `ConfigFiber` via `mkConfigFiber` is
`C^n`. -/
theorem contDiff_mkConfigFiber {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : ℕ∞ω} {ρ : α → ℝ} {u : Fin 3 → α → ℝ} {p E : α → ℝ}
    {τ : Fin 3 → Fin 3 → α → ℝ} {q : Fin 3 → α → ℝ}
    {τsgs : Fin 3 → Fin 3 → α → ℝ} {hsgs : Fin 3 → α → ℝ}
    {σsgs : Fin 3 → Fin 3 → α → ℝ} {qdot : α → ℝ}
    (hρ : ContDiff ℝ n ρ) (hu : ∀ i, ContDiff ℝ n (u i))
    (hp : ContDiff ℝ n p) (hE : ContDiff ℝ n E)
    (hτ : ∀ i j, ContDiff ℝ n (τ i j)) (hq : ∀ i, ContDiff ℝ n (q i))
    (hτsgs : ∀ i j, ContDiff ℝ n (τsgs i j)) (hhsgs : ∀ i, ContDiff ℝ n (hsgs i))
    (hσsgs : ∀ i j, ContDiff ℝ n (σsgs i j)) (hqdot : ContDiff ℝ n qdot) :
    ContDiff ℝ n (fun x ↦ mkConfigFiber (ρ x) (fun i ↦ u i x) (p x) (E x)
      (fun i j ↦ τ i j x) (fun i ↦ q i x) (fun i j ↦ τsgs i j x) (fun i ↦ hsgs i x)
      (fun i j ↦ σsgs i j x) (qdot x)) := by
  change ContDiff ℝ n ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 40 ↦ ℝ)).symm ∘ _)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 40 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun k ↦ ?_)
  dsimp only
  split_ifs
  · exact hρ
  · exact hu _
  · exact hp
  · exact hE
  · exact hτ _ _
  · exact hq _
  · exact hτsgs _ _
  · exact hhsgs _
  · exact hσsgs _ _
  · exact hqdot

/-- Assembling ten `C^n` scalar component families on `s ⊆ α` into `ConfigFiber` via
`mkConfigFiber` is `C^n` on `s`. -/
theorem contDiffOn_mkConfigFiber {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : ℕ∞ω} {s : Set α} {ρ : α → ℝ} {u : Fin 3 → α → ℝ} {p E : α → ℝ}
    {τ : Fin 3 → Fin 3 → α → ℝ} {q : Fin 3 → α → ℝ}
    {τsgs : Fin 3 → Fin 3 → α → ℝ} {hsgs : Fin 3 → α → ℝ}
    {σsgs : Fin 3 → Fin 3 → α → ℝ} {qdot : α → ℝ}
    (hρ : ContDiffOn ℝ n ρ s) (hu : ∀ i, ContDiffOn ℝ n (u i) s)
    (hp : ContDiffOn ℝ n p s) (hE : ContDiffOn ℝ n E s)
    (hτ : ∀ i j, ContDiffOn ℝ n (τ i j) s) (hq : ∀ i, ContDiffOn ℝ n (q i) s)
    (hτsgs : ∀ i j, ContDiffOn ℝ n (τsgs i j) s) (hhsgs : ∀ i, ContDiffOn ℝ n (hsgs i) s)
    (hσsgs : ∀ i j, ContDiffOn ℝ n (σsgs i j) s) (hqdot : ContDiffOn ℝ n qdot s) :
    ContDiffOn ℝ n (fun x ↦ mkConfigFiber (ρ x) (fun i ↦ u i x) (p x) (E x)
      (fun i j ↦ τ i j x) (fun i ↦ q i x) (fun i j ↦ τsgs i j x) (fun i ↦ hsgs i x)
      (fun i j ↦ σsgs i j x) (qdot x)) s := by
  change ContDiffOn ℝ n ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 40 ↦ ℝ)).symm ∘ _) s
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 40 ↦ ℝ)).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun k ↦ ?_)
  dsimp only
  split_ifs
  · exact hρ
  · exact hu _
  · exact hp
  · exact hE
  · exact hτ _ _
  · exact hq _
  · exact hτsgs _ _
  · exact hhsgs _
  · exact hσsgs _ _
  · exact hqdot

/-- The trivial configuration bundle `ℰ = (I × Ω) × V` over `spacetimeDomain I Ω`. -/
abbrev ConfigBundle (I : Opens ℝ) (Ω : Opens Space3) : Type :=
  TrivialFrechetBundle (spacetimeDomain I Ω) ConfigFiber

/-- The configuration manifold `𝒞 = Γ(ℰ) = C^∞(I × Ω, V)` of smooth LES field tuples. -/
abbrev ConfigSpace (I : Opens ℝ) (Ω : Opens Space3) : Type :=
  SmoothMap (spacetimeDomain I Ω) ConfigFiber

/-- `ConfigBundle I Ω` carries a canonical Fréchet manifold structure. -/
@[instance_reducible]
def configBundle_frechetManifold (I : Opens ℝ) (Ω : Opens Space3) :
    FrechetManifold (ConfigBundle I Ω) :=
  @trivialFrechetBundle_frechetManifold Spacetime ConfigFiber _ _ _
    IsFrechetSpace.of_normed _ _ _ IsFrechetSpace.of_normed (spacetimeDomain I Ω)

/-- `ConfigSpace I Ω` is a real Fréchet space. -/
theorem configSpace_isFrechetSpace (I : Opens ℝ) (Ω : Opens Space3) :
    IsFrechetSpace ℝ (ConfigSpace I Ω) :=
  inferInstance

/-- `ConfigSpace I Ω` carries a canonical Fréchet manifold structure modelled on itself. -/
@[instance_reducible]
def configSpace_frechetManifold (I : Opens ℝ) (Ω : Opens Space3) :
    FrechetManifold (ConfigSpace I Ω) :=
  frechetManifoldOfFrechetSpace (ConfigSpace I Ω)

/-- Postcomposition of a smooth map `u : SmoothMap U F₁` with a continuous `ℝ`-linear map
`L : F₁ →L[ℝ] F₂` as a continuous `ℝ`-linear operator `SmoothMap U F₁ →L[ℝ] SmoothMap U F₂`. -/
def postcompSmoothCLM {U : Opens Spacetime} {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L : F₁ →L[ℝ] F₂) : SmoothMap U F₁ →L[ℝ] SmoothMap U F₂ :=
  let T : SmoothMap U F₁ →ₗ[ℝ] SmoothMap U F₂ :=
    { toFun := fun u ↦
        SmoothMap.ofContDiffOn (L ∘ u.extend) (L.contDiff.comp_contDiffOn u.contDiffOn_extend)
      map_add' := fun u v ↦ SmoothMap.ext fun p ↦ by simp [SmoothMap.extend_add]
      map_smul' := fun c u ↦ SmoothMap.ext fun p ↦ by simp [SmoothMap.extend_smul] }
  { toLinearMap := T
    cont := by
      refine SmoothMap.continuous_linearMap_of_seminorm_bound ℝ T fun K n ↦ ?_
      refine ⟨{(K, n)}, ‖L‖, norm_nonneg L, fun u p hp ↦ ?_⟩
      simp only [Finset.sup_singleton, SmoothMap.seminormFamily_apply]
      have hcongr : iteratedFDerivWithin ℝ n (T u).extend U p.1 =
          iteratedFDerivWithin ℝ n (L ∘ u.extend) U p.1 :=
        SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn (T u) (fun _ ↦ rfl) n p.2
      rw [hcongr]
      have hfd : ContDiffWithinAt ℝ n u.extend U p.1 :=
        (u.contDiffOn_extend.contDiffWithinAt p.2).of_le (by simp)
      rw [L.iteratedFDerivWithin_comp_left hfd U.isOpen.uniqueDiffOn p.2 le_rfl]
      exact (L.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left (SmoothMap.le_seminorm ℝ K n u hp) (norm_nonneg L)) }

@[simp]
theorem postcompSmoothCLM_apply {U : Opens Spacetime} {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L : F₁ →L[ℝ] F₂) (u : SmoothMap U F₁) (p : U) :
    postcompSmoothCLM L u p = L (u p) :=
  congrArg L (u.extend_coe p)

/-- Filtered density field `ρ̄ : C^∞(I × Ω, ℝ)` extracted from a configuration `u`. -/
def barrhoField {I : Opens ℝ} {Ω : Opens Space3} :
    ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ :=
  postcompSmoothCLM barrhoFiber

@[simp]
theorem barrhoField_apply {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    barrhoField u p = barrhoFiber (u p) :=
  postcompSmoothCLM_apply barrhoFiber u p

/-- Favre-averaged velocity component `ũ_i : C^∞(I × Ω, ℝ)` (`i ∈ Fin 3`). -/
def tiluField {I : Opens ℝ} {Ω : Opens Space3} (i : Fin 3) :
    ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ :=
  postcompSmoothCLM (tiluFiber i)

@[simp]
theorem tiluField_apply {I : Opens ℝ} {Ω : Opens Space3} (i : Fin 3)
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    tiluField i u p = tiluFiber i (u p) :=
  postcompSmoothCLM_apply (tiluFiber i) u p

/-- Filtered pressure field `p̄ : C^∞(I × Ω, ℝ)`. -/
def barpField {I : Opens ℝ} {Ω : Opens Space3} :
    ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ :=
  postcompSmoothCLM barpFiber

@[simp]
theorem barpField_apply {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    barpField u p = barpFiber (u p) :=
  postcompSmoothCLM_apply barpFiber u p

/-- Favre-averaged total energy field `Ē : C^∞(I × Ω, ℝ)`. -/
def barEField {I : Opens ℝ} {Ω : Opens Space3} :
    ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ :=
  postcompSmoothCLM barEFiber

@[simp]
theorem barEField_apply {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    barEField u p = barEFiber (u p) :=
  postcompSmoothCLM_apply barEFiber u p

/-- Viscous stress tensor component `τ̄_{ij} : C^∞(I × Ω, ℝ)` (`i, j ∈ Fin 3`). -/
def bartauField {I : Opens ℝ} {Ω : Opens Space3} (i j : Fin 3) :
    ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ :=
  postcompSmoothCLM (bartauFiber i j)

@[simp]
theorem bartauField_apply {I : Opens ℝ} {Ω : Opens Space3} (i j : Fin 3)
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    bartauField i j u p = bartauFiber i j (u p) :=
  postcompSmoothCLM_apply (bartauFiber i j) u p

/-- Molecular heat flux component `q̄_i : C^∞(I × Ω, ℝ)` (`i ∈ Fin 3`). -/
def barqField {I : Opens ℝ} {Ω : Opens Space3} (i : Fin 3) :
    ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ :=
  postcompSmoothCLM (barqFiber i)

@[simp]
theorem barqField_apply {I : Opens ℝ} {Ω : Opens Space3} (i : Fin 3)
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    barqField i u p = barqFiber i (u p) :=
  postcompSmoothCLM_apply (barqFiber i) u p

/-- Subgrid-scale stress tensor component `τ^{sgs}_{ij} : C^∞(I × Ω, ℝ)` (`i, j ∈ Fin 3`). -/
def tauSgsField {I : Opens ℝ} {Ω : Opens Space3} (i j : Fin 3) :
    ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ :=
  postcompSmoothCLM (tauSgsFiber i j)

@[simp]
theorem tauSgsField_apply {I : Opens ℝ} {Ω : Opens Space3} (i j : Fin 3)
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    tauSgsField i j u p = tauSgsFiber i j (u p) :=
  postcompSmoothCLM_apply (tauSgsFiber i j) u p

/-- Subgrid-scale enthalpy/energy flux component `H^{sgs}_i : C^∞(I × Ω, ℝ)` (`i ∈ Fin 3`). -/
def hSgsField {I : Opens ℝ} {Ω : Opens Space3} (i : Fin 3) :
    ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ :=
  postcompSmoothCLM (hSgsFiber i)

@[simp]
theorem hSgsField_apply {I : Opens ℝ} {Ω : Opens Space3} (i : Fin 3)
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    hSgsField i u p = hSgsFiber i (u p) :=
  postcompSmoothCLM_apply (hSgsFiber i) u p

/-- Subgrid-scale viscous work tensor component `σ^{sgs}_{ij} : C^∞(I × Ω, ℝ)` (`i, j ∈ Fin 3`). -/
def sigmaSgsField {I : Opens ℝ} {Ω : Opens Space3} (i j : Fin 3) :
    ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ :=
  postcompSmoothCLM (sigmaSgsFiber i j)

@[simp]
theorem sigmaSgsField_apply {I : Opens ℝ} {Ω : Opens Space3} (i j : Fin 3)
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    sigmaSgsField i j u p = sigmaSgsFiber i j (u p) :=
  postcompSmoothCLM_apply (sigmaSgsFiber i j) u p

/-- Energy source field `Q̇ω : C^∞(I × Ω, ℝ)`. -/
def qDotField {I : Opens ℝ} {Ω : Opens Space3} :
    ConfigSpace I Ω →L[ℝ] SmoothMap (spacetimeDomain I Ω) ℝ :=
  postcompSmoothCLM qDotFiber

@[simp]
theorem qDotField_apply {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    qDotField u p = qDotFiber (u p) :=
  postcompSmoothCLM_apply qDotFiber u p

/-! ### Definition 3.1, Remark 3.2 & Proposition 3.3: Pullback Action as a Fréchet Diffeomorphism -/

theorem mapsTo_spacetimeDilationMap (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L) :
    MapsTo (spacetimeDilationMap L) (spacetimeDomain I Ω) (dilatedDomain I Ω L) := by
  intro p hp
  rcases Set.mem_prod.mp hp with ⟨hp1, hp2⟩
  rw [SetLike.mem_coe, mem_dilatedDomain]
  exact ⟨by simpa [inv_smul_smul₀ hL.ne'] using hp1,
    by simpa [inv_smul_smul₀ hL.ne'] using hp2⟩

theorem mapsTo_spacetimeDilationMap_inv (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) :
    MapsTo (spacetimeDilationMap L⁻¹) (dilatedDomain I Ω L) (spacetimeDomain I Ω) :=
  fun _ hq ↦ hq

/-- Pullback operator `ϕ_L^* : C^∞((LI) × (LΩ), F) ≃L[ℝ] C^∞(I × Ω, F)` sending `f` to
`(t, x) ↦ f(L t, L x)` as a topological `ℝ`-linear isomorphism for any Banach codomain `F`. -/
def pullbackField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    SmoothMap (dilatedDomain I Ω L) F ≃L[ℝ] SmoothMap (spacetimeDomain I Ω) F :=
  let fwd := SmoothMap.compCLM ℝ (spacetimeDilationMap L)
    (contDiff_spacetimeDilationMap_real L).contDiffOn (mapsTo_spacetimeDilationMap I Ω L hL)
  let inv := SmoothMap.compCLM ℝ (spacetimeDilationMap L⁻¹)
    (contDiff_spacetimeDilationMap_real L⁻¹).contDiffOn (mapsTo_spacetimeDilationMap_inv I Ω L)
  { toLinearMap := fwd.toLinearMap
    invFun := inv
    left_inv := fun f ↦ SmoothMap.ext fun q ↦ by
      change inv (fwd f) q = f q
      rw [SmoothMap.compCLM_apply, SmoothMap.compCLM_apply]
      congr 1
      exact Subtype.ext (smul_inv_smul₀ hL.ne' q.1)
    right_inv := fun g ↦ SmoothMap.ext fun p ↦ by
      change fwd (inv g) p = g p
      rw [SmoothMap.compCLM_apply, SmoothMap.compCLM_apply]
      congr 1
      exact Subtype.ext (inv_smul_smul₀ hL.ne' p.1)
    continuous_toFun := fwd.continuous
    continuous_invFun := inv.continuous }

/-- Pointwise evaluation `(ϕ_L^* f)(p) = f(L • p)`. -/
@[simp]
theorem pullbackField_apply (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : SmoothMap (dilatedDomain I Ω L) F) (p : spacetimeDomain I Ω) :
    pullbackField I Ω L hL f p =
      f ⟨spacetimeDilationMap L p.1, mapsTo_spacetimeDilationMap I Ω L hL p.2⟩ :=
  SmoothMap.compCLM_apply ℝ (spacetimeDilationMap L)
    (contDiff_spacetimeDilationMap_real L).contDiffOn (mapsTo_spacetimeDilationMap I Ω L hL) f p

/-- Pullback commutes with postcomposition by continuous linear maps. -/
theorem pullbackField_postcompSmoothCLM (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (M : F₁ →L[ℝ] F₂) (u : SmoothMap (dilatedDomain I Ω L) F₁) :
    postcompSmoothCLM M (pullbackField I Ω L hL u) =
      pullbackField I Ω L hL (postcompSmoothCLM M u) :=
  SmoothMap.ext fun p ↦ by simp [pullbackField_apply]

/-- Pullback distributes over pointwise multiplication of smooth scalar fields. -/
theorem pullbackField_mul (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (f g : SmoothMap (dilatedDomain I Ω L) ℝ) :
    pullbackField I Ω L hL (f * g) = pullbackField I Ω L hL f * pullbackField I Ω L hL g :=
  SmoothMap.ext fun p ↦ by simp [pullbackField_apply]

/-- Pullback of a constant scalar field is the same constant scalar field. -/
@[simp]
theorem pullbackField_const (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L) (c : ℝ) :
    pullbackField I Ω L hL (SmoothMap.const c) = SmoothMap.const c :=
  SmoothMap.ext fun p ↦ by simp [pullbackField_apply]

/-- **Pullback action `Φ_L : 𝒞_{(LI) × (LΩ)} ≃L[ℝ] 𝒞_{I × Ω}`** on the configuration manifold as a
topological `ℝ`-linear isomorphism. -/
def configPullback (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L) :
    ConfigSpace (dilatedTime I L) (dilatedSpace Ω L) ≃L[ℝ] ConfigSpace I Ω :=
  pullbackField I Ω L hL

/-- Pointwise evaluation `(Φ_L u)(t, x) = u(L t, L x)`. -/
@[simp]
theorem configPullback_apply (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) (p : spacetimeDomain I Ω) :
    configPullback I Ω L hL u p =
      u ⟨spacetimeDilationMap L p.1, mapsTo_spacetimeDilationMap I Ω L hL p.2⟩ :=
  pullbackField_apply I Ω L hL u p

/-- `Φ_L` is a Bastiani `C^∞` diffeomorphism between configuration manifolds. -/
theorem configPullback_isBastianiDiffeomorph (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) :
    let _ : FrechetManifold (ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :=
      configSpace_frechetManifold _ _
    let _ : FrechetManifold (ConfigSpace I Ω) := configSpace_frechetManifold I Ω
    IsBastianiDiffeomorph (configPullback I Ω L hL :
      ConfigSpace (dilatedTime I L) (dilatedSpace Ω L) → ConfigSpace I Ω) := by
  let _ : FrechetManifold (ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :=
    configSpace_frechetManifold _ _
  let _ : FrechetManifold (ConfigSpace I Ω) := configSpace_frechetManifold I Ω
  exact (frechet_linearEquiv_diffeomorphism (configPullback I Ω L hL)).1

/-- On a dilation-invariant spacetime domain `I × Ω`, `Φ_L` is a topological linear automorphism
`ConfigSpace I Ω ≃L[ℝ] ConfigSpace I Ω`. -/
def configPullbackSelf (I : Opens ℝ) (Ω : Opens Space3) (hInv : IsDilationInvariant I Ω)
    (L : ℝ) (hL : 0 < L) : ConfigSpace I Ω ≃L[ℝ] ConfigSpace I Ω :=
  let hm₁ : MapsTo (spacetimeDilationMap L) (spacetimeDomain I Ω) (spacetimeDomain I Ω) :=
    fun p hp ↦ (isDilationInvariant_def I Ω).mp hInv L hL p hp
  let hm₂ : MapsTo (spacetimeDilationMap L⁻¹) (spacetimeDomain I Ω) (spacetimeDomain I Ω) :=
    fun p hp ↦ (isDilationInvariant_def I Ω).mp hInv L⁻¹ (inv_pos.mpr hL) p hp
  let fwd := SmoothMap.compCLM ℝ (spacetimeDilationMap L)
    (contDiff_spacetimeDilationMap_real L).contDiffOn hm₁
  let inv := SmoothMap.compCLM ℝ (spacetimeDilationMap L⁻¹)
    (contDiff_spacetimeDilationMap_real L⁻¹).contDiffOn hm₂
  { toLinearMap := fwd.toLinearMap
    invFun := inv
    left_inv := fun u ↦ SmoothMap.ext fun p ↦ by
      change inv (fwd u) p = u p
      dsimp only [fwd, inv]
      rw [SmoothMap.compCLM_apply, SmoothMap.compCLM_apply]
      congr 1
      exact Subtype.ext (smul_inv_smul₀ hL.ne' p.1)
    right_inv := fun u ↦ SmoothMap.ext fun p ↦ by
      change fwd (inv u) p = u p
      dsimp only [fwd, inv]
      rw [SmoothMap.compCLM_apply, SmoothMap.compCLM_apply]
      congr 1
      exact Subtype.ext (inv_smul_smul₀ hL.ne' p.1)
    continuous_toFun := fwd.continuous
    continuous_invFun := inv.continuous }

/-- Pointwise evaluation of `configPullbackSelf`. -/
@[simp]
theorem configPullbackSelf_apply (I : Opens ℝ) (Ω : Opens Space3) (hInv : IsDilationInvariant I Ω)
    (L : ℝ) (hL : 0 < L) (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    configPullbackSelf I Ω hInv L hL u p =
      u ⟨spacetimeDilationMap L p.1, (isDilationInvariant_def I Ω).mp hInv L hL p.1 p.2⟩ :=
  SmoothMap.compCLM_apply ℝ (spacetimeDilationMap L)
    (contDiff_spacetimeDilationMap_real L).contDiffOn
    (fun q hq ↦ (isDilationInvariant_def I Ω).mp hInv L hL q hq) u p

/-- On a dilation-invariant spacetime domain `I × Ω`, `Φ_L` is a Bastiani `C^∞` self-diffeomorphism
of `ConfigSpace I Ω`. -/
theorem configPullbackSelf_isBastianiDiffeomorph (I : Opens ℝ) (Ω : Opens Space3)
    (hInv : IsDilationInvariant I Ω) (L : ℝ) (hL : 0 < L) :
    let _ : FrechetManifold (ConfigSpace I Ω) := configSpace_frechetManifold I Ω
    IsBastianiDiffeomorph
      (configPullbackSelf I Ω hInv L hL : ConfigSpace I Ω → ConfigSpace I Ω) := by
  let _ : FrechetManifold (ConfigSpace I Ω) := configSpace_frechetManifold I Ω
  exact (frechet_linearEquiv_diffeomorphism (configPullbackSelf I Ω hInv L hL)).1

/-! ### Lemma 3.4 & Corollary 3.5: Chain Rule and Dilated-Coordinate Derivatives -/

/-- Time partial derivative operator `∂/∂t` on smooth scalar fields `SmoothMap U ℝ`. -/
def dtDeriv {U : Opens Spacetime} : SmoothMap U ℝ →L[ℝ] SmoothMap U ℝ :=
  SmoothMap.lineDerivCLM ℝ dtVec

theorem dtDeriv_def {U : Opens Spacetime} : (@dtDeriv U) = SmoothMap.lineDerivCLM ℝ dtVec := rfl

@[simp]
theorem dtDeriv_const {U : Opens Spacetime} (c : ℝ) : (@dtDeriv U) (SmoothMap.const c) = 0 :=
  SmoothMap.lineDerivCLM_const ℝ dtVec c

/-- Spatial partial derivative operator `∂/∂x_i` (`i ∈ Fin 3`) on smooth scalar fields
`SmoothMap U ℝ`. -/
def dxDeriv {U : Opens Spacetime} (i : Fin 3) : SmoothMap U ℝ →L[ℝ] SmoothMap U ℝ :=
  SmoothMap.lineDerivCLM ℝ (dxVec i)

theorem dxDeriv_def {U : Opens Spacetime} (i : Fin 3) :
    (@dxDeriv U i) = SmoothMap.lineDerivCLM ℝ (dxVec i) := rfl

@[simp]
theorem dxDeriv_const {U : Opens Spacetime} (i : Fin 3) (c : ℝ) :
    (@dxDeriv U i) (SmoothMap.const c) = 0 :=
  SmoothMap.lineDerivCLM_const ℝ (dxVec i) c

/-- Dilated-coordinate time partial derivative operator `∂/∂(L t) := L⁻¹ • ∂/∂t` on smooth scalar
fields `SmoothMap U ℝ`. -/
def scaledDtDeriv {U : Opens Spacetime} (L : ℝ) : SmoothMap U ℝ →L[ℝ] SmoothMap U ℝ :=
  L⁻¹ • dtDeriv

theorem scaledDtDeriv_def {U : Opens Spacetime} (L : ℝ) : (@scaledDtDeriv U L) = L⁻¹ • dtDeriv :=
  rfl

@[simp]
theorem scaledDtDeriv_apply {U : Opens Spacetime} (L : ℝ) (f : SmoothMap U ℝ) :
    scaledDtDeriv L f = L⁻¹ • dtDeriv f :=
  rfl

@[simp]
theorem scaledDtDeriv_one {U : Opens Spacetime} : (@scaledDtDeriv U 1) = dtDeriv := by
  simp [scaledDtDeriv_def]

/-- Dilated-coordinate spatial partial derivative operator `∂/∂(L x_i) := L⁻¹ • ∂/∂x_i`
(`i ∈ Fin 3`) on smooth scalar fields `SmoothMap U ℝ`. -/
def scaledDxDeriv {U : Opens Spacetime} (L : ℝ) (i : Fin 3) : SmoothMap U ℝ →L[ℝ] SmoothMap U ℝ :=
  L⁻¹ • dxDeriv i

theorem scaledDxDeriv_def {U : Opens Spacetime} (L : ℝ) (i : Fin 3) :
    (@scaledDxDeriv U L i) = L⁻¹ • dxDeriv i :=
  rfl

@[simp]
theorem scaledDxDeriv_apply {U : Opens Spacetime} (L : ℝ) (i : Fin 3) (f : SmoothMap U ℝ) :
    scaledDxDeriv L i f = L⁻¹ • dxDeriv i f :=
  rfl

@[simp]
theorem scaledDxDeriv_one {U : Opens Spacetime} (i : Fin 3) :
    (@scaledDxDeriv U 1 i) = dxDeriv i := by
  simp [scaledDxDeriv_def]

/-- **Chain rule for pulled-back sections along `∂/∂t`**:
`∂_t(ϕ_L^* f) = L · ϕ_L^*(∂_T f)`. -/
theorem dtDeriv_pullbackField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (f : SmoothMap (dilatedDomain I Ω L) ℝ) :
    dtDeriv (pullbackField I Ω L hL f) = L • pullbackField I Ω L hL (dtDeriv f) := by
  ext p
  have hmaps := mapsTo_spacetimeDilationMap I Ω L hL
  have hq : spacetimeDilationMap L p.1 ∈ dilatedDomain I Ω L := hmaps p.2
  have hcongr : (pullbackField I Ω L hL f).extend =ᶠ[𝓝 p.1]
      (f.extend ∘ spacetimeDilationMap L) := by
    filter_upwards [(spacetimeDomain I Ω).isOpen.mem_nhds p.2] with y hy
    rw [(pullbackField I Ω L hL f).extend_apply_of_mem hy, pullbackField_apply,
      Function.comp_apply, f.extend_apply_of_mem (hmaps hy)]
  have hf_at : DifferentiableAt ℝ f.extend (spacetimeDilationMap L p.1) :=
    (f.contDiffAt_extend hq).differentiableAt (by simp)
  have hφ_at : HasFDerivAt (spacetimeDilationMap L) (L • ContinuousLinearMap.id ℝ Spacetime) p.1 :=
    hasFDerivAt_spacetimeDilationMap L p.1
  rw [dtDeriv, SmoothMap.lineDerivCLM_apply_eq_fderiv, hcongr.fderiv_eq,
    (hf_at.hasFDerivAt.comp p.1 hφ_at).fderiv]
  simp only [smul_apply, pullbackField_apply, dtDeriv,
    SmoothMap.lineDerivCLM_apply_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

/-- **Chain rule for pulled-back sections along `∂/∂x_i`**:
`∂_{x_i}(ϕ_L^* f) = L · ϕ_L^*(∂_{X_i} f)`. -/
theorem dxDeriv_pullbackField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (i : Fin 3) (f : SmoothMap (dilatedDomain I Ω L) ℝ) :
    dxDeriv i (pullbackField I Ω L hL f) = L • pullbackField I Ω L hL (dxDeriv i f) := by
  ext p
  have hmaps := mapsTo_spacetimeDilationMap I Ω L hL
  have hq : spacetimeDilationMap L p.1 ∈ dilatedDomain I Ω L := hmaps p.2
  have hcongr : (pullbackField I Ω L hL f).extend =ᶠ[𝓝 p.1]
      (f.extend ∘ spacetimeDilationMap L) := by
    filter_upwards [(spacetimeDomain I Ω).isOpen.mem_nhds p.2] with y hy
    rw [(pullbackField I Ω L hL f).extend_apply_of_mem hy, pullbackField_apply,
      Function.comp_apply, f.extend_apply_of_mem (hmaps hy)]
  have hf_at : DifferentiableAt ℝ f.extend (spacetimeDilationMap L p.1) :=
    (f.contDiffAt_extend hq).differentiableAt (by simp)
  have hφ_at : HasFDerivAt (spacetimeDilationMap L) (L • ContinuousLinearMap.id ℝ Spacetime) p.1 :=
    hasFDerivAt_spacetimeDilationMap L p.1
  rw [dxDeriv, SmoothMap.lineDerivCLM_apply_eq_fderiv, hcongr.fderiv_eq,
    (hf_at.hasFDerivAt.comp p.1 hφ_at).fderiv]
  simp only [smul_apply, pullbackField_apply, dxDeriv,
    SmoothMap.lineDerivCLM_apply_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

/-- **Dilated-coordinate time derivative commutes with pullback**:
`∂_{L t}(ϕ_L^* f) = ϕ_L^*(∂_T f)`. -/
theorem scaledDtDeriv_pullbackField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (f : SmoothMap (dilatedDomain I Ω L) ℝ) :
    scaledDtDeriv L (pullbackField I Ω L hL f) = pullbackField I Ω L hL (dtDeriv f) := by
  rw [scaledDtDeriv_apply, dtDeriv_pullbackField, inv_smul_smul₀ hL.ne']

/-- **Dilated-coordinate spatial derivative commutes with pullback**:
`∂_{L x_i}(ϕ_L^* f) = ϕ_L^*(∂_{X_i} f)`. -/
theorem scaledDxDeriv_pullbackField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (i : Fin 3) (f : SmoothMap (dilatedDomain I Ω L) ℝ) :
    scaledDxDeriv L i (pullbackField I Ω L hL f) = pullbackField I Ω L hL (dxDeriv i f) := by
  rw [scaledDxDeriv_apply, dxDeriv_pullbackField, inv_smul_smul₀ hL.ne']

/-- **Passive dilated-coordinate derivative in time**:
for `g(T, X) = f(T/L, X/L)`, `∂_T g = L⁻¹ · (∂_t f)(T/L, X/L)`. -/
theorem dtDeriv_passiveField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (f : SmoothMap (spacetimeDomain I Ω) ℝ) :
    let f' : SmoothMap (dilatedDomain (dilatedTime I L) (dilatedSpace Ω L) L⁻¹) ℝ :=
      SmoothMap.ofContDiffOn f.extend (by
        rw [dilatedDomain_inv I Ω hL.ne']
        exact f.contDiffOn_extend)
    dtDeriv (pullbackField (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ (inv_pos.mpr hL) f') =
      L⁻¹ • pullbackField (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ (inv_pos.mpr hL) (dtDeriv f') :=
  dtDeriv_pullbackField (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ (inv_pos.mpr hL) _

/-- **Passive dilated-coordinate derivative in space**:
for `g(T, X) = f(T/L, X/L)`, `∂_{X_i} g = L⁻¹ · (∂_{x_i} f)(T/L, X/L)`. -/
theorem dxDeriv_passiveField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (i : Fin 3) (f : SmoothMap (spacetimeDomain I Ω) ℝ) :
    let f' : SmoothMap (dilatedDomain (dilatedTime I L) (dilatedSpace Ω L) L⁻¹) ℝ :=
      SmoothMap.ofContDiffOn f.extend (by
        rw [dilatedDomain_inv I Ω hL.ne']
        exact f.contDiffOn_extend)
    dxDeriv i (pullbackField (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ (inv_pos.mpr hL) f') =
      L⁻¹ • pullbackField (dilatedTime I L) (dilatedSpace Ω L) L⁻¹
        (inv_pos.mpr hL) (dxDeriv i f') :=
  dxDeriv_pullbackField (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ (inv_pos.mpr hL) i _

/-! ### Definition 3.6 & Proposition 3.7: First Jet Bundle and Prolongation -/

/-- Fibre `V × (Spacetime →L[ℝ] V)` of the first jet bundle `J^1 ℰ`, matching
`TauCeti.FirstJetBundle 𝓘(ℝ, Spacetime) ConfigFiber (Bundle.Trivial Spacetime ConfigFiber) p`. -/
abbrev FirstJetFiber : Type := ConfigFiber × (Spacetime →L[ℝ] ConfigFiber)

/-- Total space of the first jet bundle `J^1 ℰ` over `Spacetime` built on
`TauCeti.FirstJetBundle`. -/
abbrev FirstJetSpace : Type :=
  Bundle.TotalSpace FirstJetFiber
    (TauCeti.FirstJetBundle 𝓘(ℝ, Spacetime) ConfigFiber (Bundle.Trivial Spacetime ConfigFiber))

/-- First-jet prolongation `j^1 ϕ_L(p, u, Du) = (L • p, u, L⁻¹ • Du)` of the spacetime dilation
`ϕ_L` on `J^1 ℰ`. -/
def jetProlongation (L : ℝ) (z : Spacetime × FirstJetFiber) : Spacetime × FirstJetFiber :=
  (spacetimeDilationMap L z.1, (z.2.1, L⁻¹ • z.2.2))

theorem jetProlongation_def (L : ℝ) (z : Spacetime × FirstJetFiber) :
    jetProlongation L z = (spacetimeDilationMap L z.1, (z.2.1, L⁻¹ • z.2.2)) := rfl

@[simp]
theorem jetProlongation_fst (L : ℝ) (z : Spacetime × FirstJetFiber) :
    (jetProlongation L z).1 = spacetimeDilationMap L z.1 := rfl

@[simp]
theorem jetProlongation_snd_fst (L : ℝ) (z : Spacetime × FirstJetFiber) :
    (jetProlongation L z).2.1 = z.2.1 := rfl

@[simp]
theorem jetProlongation_snd_snd (L : ℝ) (z : Spacetime × FirstJetFiber) :
    (jetProlongation L z).2.2 = L⁻¹ • z.2.2 := rfl

/-- `jetProlongation L` is a `C^∞` diffeomorphism of `J^1 ℰ` for every `L > 0`. -/
def jetProlongationDiffeomorph (L : ℝ) (hL : 0 < L) :
    (Spacetime × FirstJetFiber) ≃ₘ^∞⟮𝓘(ℝ, Spacetime × FirstJetFiber),
      𝓘(ℝ, Spacetime × FirstJetFiber)⟯ (Spacetime × FirstJetFiber) where
  toFun := jetProlongation L
  invFun := jetProlongation L⁻¹
  left_inv z := by
    refine Prod.ext (inv_smul_smul₀ hL.ne' z.1) (Prod.ext rfl ?_)
    dsimp [jetProlongation]
    rw [inv_inv, smul_inv_smul₀ hL.ne']
  right_inv z := by
    refine Prod.ext (smul_inv_smul₀ hL.ne' z.1) (Prod.ext rfl ?_)
    dsimp [jetProlongation]
    rw [inv_inv, inv_smul_smul₀ hL.ne']
  contMDiff_toFun :=
    ((contDiff_spacetimeDilationMap_real L).comp contDiff_fst |>.prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_const (c := L⁻¹)).smul (contDiff_snd.comp contDiff_snd)))).contMDiff
  contMDiff_invFun :=
    ((contDiff_spacetimeDilationMap_real L⁻¹).comp contDiff_fst |>.prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_const (c := L⁻¹⁻¹)).smul (contDiff_snd.comp contDiff_snd)))).contMDiff

/-- Pushed-forward section `v = u ∘ ϕ_L^{-1}` on `(LI) × (LΩ)` for `u : ConfigSpace I Ω`. -/
def pushforwardConfig (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (_hL : 0 < L)
    (u : ConfigSpace I Ω) : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L) :=
  SmoothMap.compCLM ℝ (spacetimeDilationMap L⁻¹)
    (contDiff_spacetimeDilationMap_real L⁻¹).contDiffOn (mapsTo_spacetimeDilationMap_inv I Ω L) u

/-- Pointwise evaluation of `pushforwardConfig`. -/
@[simp]
theorem pushforwardConfig_apply (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (u : ConfigSpace I Ω) (q : dilatedDomain I Ω L) :
    pushforwardConfig I Ω L hL u q =
      u ⟨spacetimeDilationMap L⁻¹ q.1, mapsTo_spacetimeDilationMap_inv I Ω L q.2⟩ :=
  SmoothMap.compCLM_apply ℝ (spacetimeDilationMap L⁻¹)
    (contDiff_spacetimeDilationMap_real L⁻¹).contDiffOn (mapsTo_spacetimeDilationMap_inv I Ω L) u q

/-- **First-jet prolongation identity**:
`j^1 ϕ_L (p, j^1_p u) = (ϕ_L(p), j^1_{ϕ_L(p)}(u ∘ ϕ_L^{-1}))` using `TauCeti.FirstJetBundle.jet`. -/
theorem jetProlongation_jet_eq (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    jetProlongation L (p.1,
      TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
        (u.extend : ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x) p.1) =
      ((spacetimeDilation I Ω L hL p).1,
        TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
          ((pushforwardConfig I Ω L hL u).extend :
            ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x)
          (spacetimeDilation I Ω L hL p).1) := by
  have hmaps := mapsTo_spacetimeDilationMap I Ω L hL
  have hq : spacetimeDilationMap L p.1 ∈ dilatedDomain I Ω L := hmaps p.2
  have hq' : spacetimeDilationMap L p.1 ∈
      spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L) := hq
  have hj1 : (TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
      (u.extend : ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x) p.1 : FirstJetFiber) =
      (u.extend p.1, fderiv ℝ u.extend p.1) :=
    Prod.ext (TauCeti.FirstJetBundle.jet_trivial_fst ConfigFiber _ p.1)
      (TauCeti.FirstJetBundle.jet_trivial_snd ConfigFiber _ p.1)
  have hj2 : (TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
      ((pushforwardConfig I Ω L hL u).extend :
        ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x)
      (spacetimeDilation I Ω L hL p).1 : FirstJetFiber) =
      ((pushforwardConfig I Ω L hL u).extend (spacetimeDilationMap L p.1),
        fderiv ℝ (pushforwardConfig I Ω L hL u).extend (spacetimeDilationMap L p.1)) :=
    Prod.ext (TauCeti.FirstJetBundle.jet_trivial_fst ConfigFiber _ _)
      (TauCeti.FirstJetBundle.jet_trivial_snd ConfigFiber _ _)
  rw [hj1, hj2]
  have hval : (pushforwardConfig I Ω L hL u).extend (spacetimeDilationMap L p.1) =
      u.extend p.1 := by
    rw [(pushforwardConfig I Ω L hL u).extend_apply_of_mem hq', u.extend_apply_of_mem p.2]
    exact (pushforwardConfig_apply I Ω L hL u ⟨_, hq⟩).trans
      (congrArg u (Subtype.ext (inv_smul_smul₀ hL.ne' p.1)))
  have hcongr : (pushforwardConfig I Ω L hL u).extend =ᶠ[𝓝 (spacetimeDilationMap L p.1)]
      (u.extend ∘ spacetimeDilationMap L⁻¹) := by
    filter_upwards [(dilatedDomain I Ω L).isOpen.mem_nhds hq] with y hy
    have hy' : y ∈ spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L) := hy
    rw [(pushforwardConfig I Ω L hL u).extend_apply_of_mem hy', Function.comp_apply,
      u.extend_apply_of_mem hy]
    exact pushforwardConfig_apply I Ω L hL u ⟨y, hy⟩
  have hu_at : DifferentiableAt ℝ u.extend
      (spacetimeDilationMap L⁻¹ (spacetimeDilationMap L p.1)) := by
    simpa [spacetimeDilationMap_apply, inv_smul_smul₀ hL.ne'] using
      (u.contDiffAt_extend p.2).differentiableAt (by simp)
  have hφ_at : HasFDerivAt (spacetimeDilationMap L⁻¹)
      (L⁻¹ • ContinuousLinearMap.id ℝ Spacetime) (spacetimeDilationMap L p.1) :=
    hasFDerivAt_spacetimeDilationMap L⁻¹ (spacetimeDilationMap L p.1)
  have hchain : fderiv ℝ (pushforwardConfig I Ω L hL u).extend (spacetimeDilationMap L p.1) =
      L⁻¹ • fderiv ℝ u.extend p.1 := by
    rw [hcongr.fderiv_eq, (hu_at.hasFDerivAt.comp (spacetimeDilationMap L p.1) hφ_at).fderiv]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [spacetimeDilationMap_apply, inv_smul_smul₀ hL.ne']
  refine Prod.ext rfl (Prod.ext hval.symm hchain.symm)

end Papers.arxiv_2609_11566

end
