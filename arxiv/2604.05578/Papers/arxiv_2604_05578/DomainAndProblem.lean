/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Topology.Semicontinuity.Envelope
public import Papers.arxiv_2604_05578.AmbientOperators

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Standing Hypotheses, Ellipticity Equivalences, and Viscosity Solutions

Formalizes the standing assumptions of `arXiv:2604.05578`, the boundary and global ellipticity
equivalences (`\eqref{b-positive} ↔ \eqref{b-positive*}`,
`\eqref{positive} ↔ \eqref{positive*} ↔ \eqref{all-inf} ↔ \eqref{G-positive}`, and
`\eqref{k.2} ⟹ \eqref{positive}`), the viscosity subsolution and supersolution definitions for
`(D_ε)`, and a non-vacuity witness on the 2D unit ball.

## Main declarations

* `Papers.«arxiv-2604.05578».IsCoeffNonneg`, `Papers.«arxiv-2604.05578».IsExteriorSphereDomain`,
  `Papers.«arxiv-2604.05578».IsContDiffOnClosure`,
  `Papers.«arxiv-2604.05578».IsBoundaryRegularity`, `Papers.«arxiv-2604.05578».h6_implies_h7`,
  `Papers.«arxiv-2604.05578».IsHeightRegularity`, `Papers.«arxiv-2604.05578».IsBoundaryElliptic`,
  `Papers.«arxiv-2604.05578».IsBoundaryEllipticFactor`,
  `Papers.«arxiv-2604.05578».isBoundaryElliptic_iff_factor`,
  `Papers.«arxiv-2604.05578».limitDiffMat`, `Papers.«arxiv-2604.05578».IsGlobalElliptic`,
  `Papers.«arxiv-2604.05578».IsGlobalEllipticQuad`,
  `Papers.«arxiv-2604.05578».IsGlobalEllipticFactor`,
  `Papers.«arxiv-2604.05578».IsGlobalEllipticUniform`,
  `Papers.«arxiv-2604.05578».IsLimitGlobalElliptic`, `Papers.«arxiv-2604.05578».IsLowerBlockBound`,
  `Papers.«arxiv-2604.05578».IsStandingHypotheses`: standing assumptions and Section 5 equivalences.
* `Papers.«arxiv-2604.05578».IsThinViscositySubsolution`,
  `Papers.«arxiv-2604.05578».IsThinViscositySupersolution`,
  `Papers.«arxiv-2604.05578».IsThinViscositySolution`,
  `Papers.«arxiv-2604.05578».isThinViscositySubsolution_iff_strata`,
  `Papers.«arxiv-2604.05578».isThinViscositySupersolution_iff_strata`,
  `Papers.«arxiv-2604.05578».exists_standingHypotheses_unitBall_two`: viscosity solution
  characterizations and 2D unit ball witness.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`:
* Section 2 (`\label{hypo}`, `\label{non-negative}`, `\label{cont}`, `\label{h.3}`–`\label{h.8}`,
  `\label{positive}`, `\label{b-positive}`, `\label{b-positive*}`): standing assumptions.
* Section 4 (`\label{l.2}`): limit diffusion matrix `\tilde A_{\lambda\mu}`.
* Section 5 (`\label{positive*}`, `\label{all-inf}`, `\label{k.2}`, `\label{G-positive}`):
  global ellipticity equivalences.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

section StandingAndEquivalences

/-- Nonnegativity condition `\eqref{non-negative}`: `c_{λμ}(z) ≥ 0` on `closure Ω × [-1, 1]`. -/
def IsCoeffNonneg {N : ℕ} {L M : Type*} (Ω : Set (SpatialVec N)) (c : L → M → ThinVec N → ℝ) :
    Prop :=
  ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M), 0 ≤ c lam mu z

/-- Unfolding equality for `IsCoeffNonneg`. -/
theorem isCoeffNonneg_def {N : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (c : L → M → ThinVec N → ℝ) : IsCoeffNonneg Ω c =
      (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M), 0 ≤ c lam mu z) := by
  rw [IsCoeffNonneg]

@[simp, grind =]
theorem isCoeffNonneg_iff {N : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {c : L → M → ThinVec N → ℝ} : IsCoeffNonneg Ω c ↔
      ∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), ∀ (lam : L) (mu : M), 0 ≤ c lam mu z := by
  rw [IsCoeffNonneg]

/-- Bounded `C¹` domain with uniform exterior sphere condition `\eqref{h.3}`. -/
def IsExteriorSphereDomain {N : ℕ} (hN : 0 < N) (Ω : Set (SpatialVec N)) : Prop :=
  TauCeti.PDE.IsC1Domain hN Ω ∧ ∃ r₀ > 0, ∀ x ∈ frontier Ω,
    Disjoint (Metric.ball (x + r₀ • TauCeti.PDE.c1OutwardNormal hN Ω x) r₀) Ω

/-- Unfolding equality for `IsExteriorSphereDomain`. -/
theorem isExteriorSphereDomain_def {N : ℕ} (hN : 0 < N) (Ω : Set (SpatialVec N)) :
    IsExteriorSphereDomain hN Ω = (TauCeti.PDE.IsC1Domain hN Ω ∧ ∃ r₀ > 0, ∀ x ∈ frontier Ω,
      Disjoint (Metric.ball (x + r₀ • TauCeti.PDE.c1OutwardNormal hN Ω x) r₀) Ω) := by
  rw [IsExteriorSphereDomain]

@[simp, grind =]
theorem isExteriorSphereDomain_iff {N : ℕ} {hN : 0 < N} {Ω : Set (SpatialVec N)} :
    IsExteriorSphereDomain hN Ω ↔ TauCeti.PDE.IsC1Domain hN Ω ∧ ∃ r₀ > 0, ∀ x ∈ frontier Ω,
      Disjoint (Metric.ball (x + r₀ • TauCeti.PDE.c1OutwardNormal hN Ω x) r₀) Ω := by
  rw [IsExteriorSphereDomain]

/-- Paper convention (Section 5, Step 2): `f ∈ C^m(K, F)` means `f` is `C^m` on an open
neighborhood `U ⊇ K`. -/
def IsContDiffOnClosure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : WithTop ℕ∞) (f : E → F) (K : Set E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ m f U

/-- Unfolding equality for `IsContDiffOnClosure`. -/
theorem isContDiffOnClosure_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : WithTop ℕ∞) (f : E → F) (K : Set E) :
    IsContDiffOnClosure m f K = (∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ m f U) := by
  rw [IsContDiffOnClosure]

@[simp, grind =]
theorem isContDiffOnClosure_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WithTop ℕ∞} {f : E → F} {K : Set E} :
    IsContDiffOnClosure m f K ↔ ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ m f U := by
  rw [IsContDiffOnClosure]

theorem IsContDiffOnClosure.continuousOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WithTop ℕ∞} {f : E → F} {K : Set E}
    (h : IsContDiffOnClosure m f K) : ContinuousOn f K := by
  obtain ⟨_, _, hKU, hcd⟩ := h; exact hcd.continuousOn.mono hKU

theorem isContDiffOnClosure_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WithTop ℕ∞} {f : E → F} (hf : ContDiff ℝ m f)
    (K : Set E) : IsContDiffOnClosure m f K := ⟨univ, isOpen_univ, subset_univ K, hf.contDiffOn⟩

/-- Standing regularity and asymptotic expansion assumptions `\eqref{cont}`, `\eqref{h.4}`,
`\eqref{h.5}`, `\eqref{h.6}` on the oblique and Dirichlet boundary data. -/
def IsBoundaryRegularity {N : ℕ} (Ω : Set (SpatialVec N))
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ) : Prop :=
  ContinuousOn β (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
  ContinuousOn γPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
  ContinuousOn γMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
  ContinuousOn βPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
  ContinuousOn βMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
  (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), (γPlus z).snd = 1 ∧ (γMinus z).snd = -1) ∧
  IsContDiffOnClosure 2 γ₀ (closure Ω) ∧ IsContDiffOnClosure 2 β₀ (closure Ω) ∧
  IsContDiffOnClosure 1 kPlus (closure Ω) ∧ IsContDiffOnClosure 1 kMinus (closure Ω) ∧
  ContinuousOn lPlus (closure Ω) ∧ ContinuousOn lMinus (closure Ω) ∧
  (∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1, |y| < δ →
    ‖(γPlus (rowVecToThin x y)).fst - (γ₀ x + y • kPlus x)‖ ≤ ε * |y| ∧
    ‖(γMinus (rowVecToThin x y)).fst - (-γ₀ x + y • kMinus x)‖ ≤ ε * |y| ∧
    |βPlus (rowVecToThin x y) - (β₀ x + y * lPlus x)| ≤ ε * |y| ∧
    |βMinus (rowVecToThin x y) - (-β₀ x + y * lMinus x)| ≤ ε * |y|)

/-- Unfolding equality for `IsBoundaryRegularity`. -/
theorem isBoundaryRegularity_def {N : ℕ} (Ω : Set (SpatialVec N)) (β : ThinVec N → ℝ)
    (γPlus γMinus : ThinVec N → ThinVec N) (βPlus βMinus : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ) :
    IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus =
      (ContinuousOn β (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
        ContinuousOn γPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
        ContinuousOn γMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
        ContinuousOn βPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
        ContinuousOn βMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
        (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), (γPlus z).snd = 1 ∧ (γMinus z).snd = -1) ∧
        IsContDiffOnClosure 2 γ₀ (closure Ω) ∧ IsContDiffOnClosure 2 β₀ (closure Ω) ∧
        IsContDiffOnClosure 1 kPlus (closure Ω) ∧ IsContDiffOnClosure 1 kMinus (closure Ω) ∧
        ContinuousOn lPlus (closure Ω) ∧ ContinuousOn lMinus (closure Ω) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1, |y| < δ →
          ‖(γPlus (rowVecToThin x y)).fst - (γ₀ x + y • kPlus x)‖ ≤ ε * |y| ∧
          ‖(γMinus (rowVecToThin x y)).fst - (-γ₀ x + y • kMinus x)‖ ≤ ε * |y| ∧
          |βPlus (rowVecToThin x y) - (β₀ x + y * lPlus x)| ≤ ε * |y| ∧
          |βMinus (rowVecToThin x y) - (-β₀ x + y * lMinus x)| ≤ ε * |y|)) := by
  rw [IsBoundaryRegularity]

@[simp, grind =]
theorem isBoundaryRegularity_iff {N : ℕ} {Ω : Set (SpatialVec N)} {β : ThinVec N → ℝ}
    {γPlus γMinus : ThinVec N → ThinVec N} {βPlus βMinus : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ} :
    IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus ↔
      ContinuousOn β (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
      ContinuousOn γPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
      ContinuousOn γMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
      ContinuousOn βPlus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
      ContinuousOn βMinus (thinProd (closure Ω) (Icc (-1 : ℝ) 1)) ∧
      (∀ z ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1), (γPlus z).snd = 1 ∧ (γMinus z).snd = -1) ∧
      IsContDiffOnClosure 2 γ₀ (closure Ω) ∧ IsContDiffOnClosure 2 β₀ (closure Ω) ∧
      IsContDiffOnClosure 1 kPlus (closure Ω) ∧ IsContDiffOnClosure 1 kMinus (closure Ω) ∧
      ContinuousOn lPlus (closure Ω) ∧ ContinuousOn lMinus (closure Ω) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure Ω, ∀ y ∈ Icc (-1 : ℝ) 1, |y| < δ →
        ‖(γPlus (rowVecToThin x y)).fst - (γ₀ x + y • kPlus x)‖ ≤ ε * |y| ∧
        ‖(γMinus (rowVecToThin x y)).fst - (-γ₀ x + y • kMinus x)‖ ≤ ε * |y| ∧
        |βPlus (rowVecToThin x y) - (β₀ x + y * lPlus x)| ≤ ε * |y| ∧
        |βMinus (rowVecToThin x y) - (-β₀ x + y * lMinus x)| ≤ ε * |y|) := by
  rw [IsBoundaryRegularity]

/-- Deduction `\eqref{h.6} ⟹ \eqref{h.7}`: evaluating at `y = 0` yields `β⁺(x, 0) = -β⁻(x, 0)
= β₀(x)` and `γ₁⁺(x, 0) = -γ₁⁻(x, 0) = γ₀(x)` on `closure Ω`. -/
theorem h6_implies_h7 {N : ℕ} {Ω : Set (SpatialVec N)} {β : ThinVec N → ℝ}
    {γPlus γMinus : ThinVec N → ThinVec N} {βPlus βMinus : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus) :
    ∀ x ∈ closure Ω, βPlus (rowVecToThin x 0) = β₀ x ∧ βMinus (rowVecToThin x 0) = -β₀ x ∧
      (γPlus (rowVecToThin x 0)).fst = γ₀ x ∧ (γMinus (rowVecToThin x 0)).fst = -γ₀ x := by
  obtain ⟨δ, hδ, hexp⟩ := (isBoundaryRegularity_iff.mp hbdy).2.2.2.2.2.2.2.2.2.2.2.2 1 zero_lt_one
  intro x hx
  have h0 := hexp x hx 0 (by norm_num) (by simpa using hδ)
  simp only [abs_zero, mul_zero, zero_mul, zero_smul, add_zero, norm_le_zero_iff, abs_nonpos_iff,
    sub_eq_zero] at h0
  exact ⟨h0.2.2.1, h0.2.2.2, h0.1, h0.2.1⟩

/-- Standing height-profile regularity `\eqref{h.8}`: `g⁻, g⁺ ∈ C¹(closure Ω)` and `g⁻ < g⁺`. -/
def IsHeightRegularity {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) : Prop :=
  IsContDiffOnClosure 1 gMinus (closure Ω) ∧ IsContDiffOnClosure 1 gPlus (closure Ω) ∧
  ∀ x ∈ closure Ω, gMinus x < gPlus x

/-- Unfolding equality for `IsHeightRegularity`. -/
theorem isHeightRegularity_def {N : ℕ} (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) :
    IsHeightRegularity Ω gMinus gPlus =
      (IsContDiffOnClosure 1 gMinus (closure Ω) ∧ IsContDiffOnClosure 1 gPlus (closure Ω) ∧
        ∀ x ∈ closure Ω, gMinus x < gPlus x) := by
  rw [IsHeightRegularity]

@[simp, grind =]
theorem isHeightRegularity_iff {N : ℕ} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ} :
    IsHeightRegularity Ω gMinus gPlus ↔ IsContDiffOnClosure 1 gMinus (closure Ω) ∧
      IsContDiffOnClosure 1 gPlus (closure Ω) ∧ ∀ x ∈ closure Ω, gMinus x < gPlus x := by
  rw [IsHeightRegularity]

/-- Characterization of positive infimum over a nonempty index type as a uniform positive lower
bound `∃ c₀ > 0, ∀ i, c₀ ≤ f i`. -/
theorem pos_sInf_range_iff_exists_pos {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hnn : ∀ i, 0 ≤ f i) : 0 < sInf (Set.range f) ↔ ∃ c₀ > 0, ∀ i, c₀ ≤ f i := by
  refine ⟨fun h ↦ ⟨sInf (Set.range f), h, fun i ↦ csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact hnn j⟩
    ⟨i, rfl⟩⟩, fun ⟨c₀, hc₀, hle⟩ ↦ lt_of_lt_of_le hc₀ (le_csInf (Set.range_nonempty f)
    fun _ ⟨i, hi⟩ ↦ hi ▸ hle i)⟩

/-- Boundary ellipticity `\eqref{b-positive}`:
`inf_{λ, μ} |(ν(x), -⟨ν(x), γ₀(x)⟩) A_{λμ}(x, 0)| > 0`. -/
def IsBoundaryElliptic {N k : ℕ} {L M : Type*} (hN : 0 < N) (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) : Prop :=
  ∀ x ∈ frontier Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
    let ν := TauCeti.PDE.c1OutwardNormal hN Ω x
    let v := (thinSplitEquiv N).symm (rowVecToThin ν (-⟪ν, γ₀ x⟫_ℝ))
    c₀ ≤ ‖Matrix.toEuclideanLin ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0))ᵀ v‖

/-- Unfolding equality for `IsBoundaryElliptic`. -/
theorem isBoundaryElliptic_def {N k : ℕ} {L M : Type*} (hN : 0 < N) (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) (γ₀ : SpatialVec N → SpatialVec N) :
    IsBoundaryElliptic hN Ω σ γ₀ = (∀ x ∈ frontier Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
      let ν := TauCeti.PDE.c1OutwardNormal hN Ω x
      let v := (thinSplitEquiv N).symm (rowVecToThin ν (-⟪ν, γ₀ x⟫_ℝ))
      c₀ ≤ ‖Matrix.toEuclideanLin
        ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0))ᵀ v‖) := by
  rw [IsBoundaryElliptic]

@[simp, grind =]
theorem isBoundaryElliptic_iff {N k : ℕ} {L M : Type*} {hN : 0 < N} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} :
    IsBoundaryElliptic hN Ω σ γ₀ ↔ ∀ x ∈ frontier Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
      let ν := TauCeti.PDE.c1OutwardNormal hN Ω x
      let v := (thinSplitEquiv N).symm (rowVecToThin ν (-⟪ν, γ₀ x⟫_ℝ))
      c₀ ≤ ‖Matrix.toEuclideanLin
        ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0))ᵀ v‖ := by
  rw [IsBoundaryElliptic]

/-- Factored boundary ellipticity `\eqref{b-positive*}`:
`inf_{λ, μ} |(ν(x), -⟨ν(x), γ₀(x)⟩) σ_{λμ}ᵀ(x, 0)| > 0`. -/
def IsBoundaryEllipticFactor {N k : ℕ} {L M : Type*} (hN : 0 < N) (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) : Prop :=
  ∀ x ∈ frontier Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
    let ν := TauCeti.PDE.c1OutwardNormal hN Ω x
    let v := (thinSplitEquiv N).symm (rowVecToThin ν (-⟪ν, γ₀ x⟫_ℝ))
    c₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) v‖

/-- Unfolding equality for `IsBoundaryEllipticFactor`. -/
theorem isBoundaryEllipticFactor_def {N k : ℕ} {L M : Type*} (hN : 0 < N) (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) (γ₀ : SpatialVec N → SpatialVec N) :
    IsBoundaryEllipticFactor hN Ω σ γ₀ = (∀ x ∈ frontier Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
      let ν := TauCeti.PDE.c1OutwardNormal hN Ω x
      let v := (thinSplitEquiv N).symm (rowVecToThin ν (-⟪ν, γ₀ x⟫_ℝ))
      c₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) v‖) := by
  rw [IsBoundaryEllipticFactor]

@[simp, grind =]
theorem isBoundaryEllipticFactor_iff {N k : ℕ} {L M : Type*} {hN : 0 < N}
    {Ω : Set (SpatialVec N)} {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} :
    IsBoundaryEllipticFactor hN Ω σ γ₀ ↔ ∀ x ∈ frontier Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
      let ν := TauCeti.PDE.c1OutwardNormal hN Ω x
      let v := (thinSplitEquiv N).symm (rowVecToThin ν (-⟪ν, γ₀ x⟫_ℝ))
      c₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) v‖ := by
  rw [IsBoundaryEllipticFactor]

private lemma norm_sq_toEuclideanLin_eq_inner_transpose_mul {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin S v‖ ^ 2 = ⟪Matrix.toEuclideanLin (Sᵀ * S) v, v⟫_ℝ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  have hcomp : Matrix.toEuclideanLin (Sᵀ * S) v =
      Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, hadj, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

private lemma norm_toEuclideanLin_le_frobenius_mul {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin S v‖ ≤ ‖S‖ * ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanLin S v‖ ^ 2 ≤ (‖S‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin m, ‖(Matrix.toEuclideanLin S v) i‖ ^ 2 ≤
        (∑ j : Fin n, |S i j| ^ 2) * ‖v‖ ^ 2 := fun i ↦ by
      have happ : (Matrix.toEuclideanLin S v) i = ∑ j : Fin n, S i j * v j := by
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      rw [Real.norm_eq_abs, happ]
      calc |∑ j : Fin n, S i j * v j| ^ 2
          ≤ (∑ j : Fin n, |S i j * v j|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
        _ ≤ (∑ j : Fin n, |S i j| ^ 2) * (∑ j : Fin n, |v j| ^ 2) := by
            simpa only [abs_mul] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |S i j|) (fun j ↦ |v j|)
        _ = (∑ j : Fin n, |S i j| ^ 2) * ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖S i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hS_sq : ‖S‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, |S i j| ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
      simp [Real.norm_eq_abs]
    calc ∑ i : Fin m, ‖(Matrix.toEuclideanLin S v) i‖ ^ 2
        ≤ ∑ i : Fin m, (∑ j : Fin n, |S i j| ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin m, ∑ j : Fin n, |S i j| ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (‖S‖ * ‖v‖) ^ 2 := by rw [← hS_sq]; ring
  nlinarith [norm_nonneg (Matrix.toEuclideanLin S v), mul_nonneg (norm_nonneg S) (norm_nonneg v)]

private lemma norm_transpose_mul_self_le_frobenius_mul {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (Sᵀ * S)ᵀ v‖ ≤ ‖S‖ * ‖Matrix.toEuclideanLin S v‖ := by
  have hsym : (Sᵀ * S)ᵀ = Sᵀ * S := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcomp : Matrix.toEuclideanLin (Sᵀ * S) v =
      Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hsym, hcomp]
  exact (norm_toEuclideanLin_le_frobenius_mul Sᵀ _).trans_eq
    (by rw [Matrix.frobenius_norm_transpose])

private lemma sq_norm_toEuclideanLin_le_norm_transpose_mul {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin S v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (Sᵀ * S)ᵀ v‖ * ‖v‖ := by
  have hsym : (Sᵀ * S)ᵀ = Sᵀ * S := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [norm_sq_toEuclideanLin_eq_inner_transpose_mul]
  have h : ⟪Matrix.toEuclideanLin (Sᵀ * S) v, v⟫_ℝ ≤ ‖Matrix.toEuclideanLin (Sᵀ * S) v‖ * ‖v‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  simpa only [hsym] using h

/-- Equivalence `\eqref{b-positive} ↔ \eqref{b-positive*}` under `‖σ‖ ≤ C_F` on `∂Ω × {0}`. -/
theorem isBoundaryElliptic_iff_factor {N k : ℕ} {L M : Type*} {hN : 0 < N}
    {Ω : Set (SpatialVec N)} {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {C_F : ℝ} (hCF : 0 < C_F)
    (hσ : ∀ x ∈ frontier Ω, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F) :
    IsBoundaryElliptic hN Ω σ γ₀ ↔ IsBoundaryEllipticFactor hN Ω σ γ₀ := by
  rw [isBoundaryElliptic_iff, isBoundaryEllipticFactor_iff]
  refine forall₂_congr fun x hx ↦ ⟨fun ⟨c₀, hc₀, hb⟩ ↦ ⟨c₀ / C_F, div_pos hc₀ hCF,
    fun lam mu ↦ (div_le_iff₀' hCF).mpr ((hb lam mu).trans
      ((norm_transpose_mul_self_le_frobenius_mul _ _).trans
        (mul_le_mul_of_nonneg_right (hσ x hx lam mu) (norm_nonneg _))))⟩, ?_⟩
  rintro ⟨c₀, hc₀, hb⟩
  let v := (thinSplitEquiv N).symm (rowVecToThin (TauCeti.PDE.c1OutwardNormal hN Ω x)
    (-⟪TauCeti.PDE.c1OutwardNormal hN Ω x, γ₀ x⟫_ℝ))
  have hv_pos : 0 < ‖v‖ + 1 := by positivity
  refine ⟨c₀ ^ 2 / (‖v‖ + 1), div_pos (sq_pos_of_pos hc₀) hv_pos, fun lam mu ↦ ?_⟩
  rw [div_le_iff₀ hv_pos]
  exact (pow_le_pow_left₀ hc₀.le (hb lam mu) 2).trans
    ((sq_norm_toEuclideanLin_le_norm_transpose_mul _ v).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))

/-- The `N × (N + 1)` oblique projection matrix `[I_N  -γ₀(x)ᵀ]` from `\eqref{l.2}`. -/
def obliqueProjMat {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N) (x : SpatialVec N) :
    Matrix (Fin N) (Fin (N + 1)) ℝ :=
  Matrix.of fun (i : Fin N) (j : Fin (N + 1)) ↦
    Fin.lastCases (-(γ₀ x i)) (fun k : Fin N ↦ if i = k then (1 : ℝ) else 0) j

/-- Unfolding equality for `obliqueProjMat`. -/
theorem obliqueProjMat_def {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N) (x : SpatialVec N) :
    obliqueProjMat γ₀ x = Matrix.of fun (i : Fin N) (j : Fin (N + 1)) ↦
      Fin.lastCases (-(γ₀ x i)) (fun k : Fin N ↦ if i = k then (1 : ℝ) else 0) j := by
  rw [obliqueProjMat]

@[simp, grind =]
theorem obliqueProjMat_castSucc {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x : SpatialVec N) (i k : Fin N) :
    obliqueProjMat γ₀ x i k.castSucc = if i = k then 1 else 0 := by
  rw [obliqueProjMat_def, Matrix.of_apply, Fin.lastCases_castSucc]

@[simp, grind =]
theorem obliqueProjMat_last {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x : SpatialVec N) (i : Fin N) :
    obliqueProjMat γ₀ x i (Fin.last N) = -(γ₀ x i) := by
  rw [obliqueProjMat_def, Matrix.of_apply, Fin.lastCases_last]

theorem toEuclideanLin_obliqueProjMat_transpose {N : ℕ} (γ₀ : SpatialVec N → SpatialVec N)
    (x p : SpatialVec N) :
    Matrix.toEuclideanLin (obliqueProjMat γ₀ x)ᵀ p =
      (thinSplitEquiv N).symm (rowVecToThin p (-⟪p, γ₀ x⟫_ℝ)) := by
  apply WithLp.ofLp_injective 2; ext j; rw [thinSplitEquiv_rowVecToThin_symm]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp only [obliqueProjMat_last, Fin.snoc_last, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, neg_mul, Finset.sum_neg_distrib]
  · simp only [obliqueProjMat_castSucc, Fin.snoc_castSucc]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Limit diffusion matrix `\tilde A_{λμ}(x) = [I_N  -γ₀(x)ᵀ] A_{λμ}(x, 0) [I_N  -γ₀(x)ᵀ]ᵀ`. -/
def limitDiffMat {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x : SpatialVec N) :
    Matrix (Fin N) (Fin N) ℝ :=
  obliqueProjMat γ₀ x *
    ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) * (obliqueProjMat γ₀ x)ᵀ

/-- Unfolding equality for `limitDiffMat`. -/
theorem limitDiffMat_def {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x : SpatialVec N) :
    limitDiffMat σ γ₀ lam mu x = obliqueProjMat γ₀ x *
      ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) * (obliqueProjMat γ₀ x)ᵀ := by
  rw [limitDiffMat]

theorem limitDiffMat_quad_eq {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x p : SpatialVec N) :
    ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) p, p⟫_ℝ =
      let v := (thinSplitEquiv N).symm (rowVecToThin p (-⟪p, γ₀ x⟫_ℝ))
      let A := (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)
      ⟪Matrix.toEuclideanLin A v, v⟫_ℝ := by
  rw [limitDiffMat_def]
  have hcomp : Matrix.toEuclideanLin (obliqueProjMat γ₀ x *
      ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) *
      (obliqueProjMat γ₀ x)ᵀ) p = Matrix.toEuclideanLin (obliqueProjMat γ₀ x)
        (Matrix.toEuclideanLin ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0))
          (Matrix.toEuclideanLin (obliqueProjMat γ₀ x)ᵀ p)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (obliqueProjMat γ₀ x)ᵀ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hadj
  rw [hcomp, hadj, LinearMap.adjoint_inner_left, toEuclideanLin_obliqueProjMat_transpose]

/-- Global ellipticity `\eqref{positive}` parameterized by `s : SpatialVec N → ℝ`. -/
def IsGlobalEllipticWith {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (s : SpatialVec N → ℝ) : Prop :=
  IsContDiffOnClosure 2 s (closure Ω) ∧ ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
    let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
    c₀ ≤ ‖Matrix.toEuclideanLin ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0))ᵀ v‖

/-- Unfolding equality for `IsGlobalEllipticWith`. -/
theorem isGlobalEllipticWith_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (s : SpatialVec N → ℝ) :
    IsGlobalEllipticWith Ω σ γ₀ s = (IsContDiffOnClosure 2 s (closure Ω) ∧
      ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
        let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
        c₀ ≤ ‖Matrix.toEuclideanLin
          ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0))ᵀ v‖) := by
  rw [IsGlobalEllipticWith]

@[simp, grind =]
theorem isGlobalEllipticWith_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {s : SpatialVec N → ℝ} :
    IsGlobalEllipticWith Ω σ γ₀ s ↔ IsContDiffOnClosure 2 s (closure Ω) ∧
      ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
        let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
        c₀ ≤ ‖Matrix.toEuclideanLin
          ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0))ᵀ v‖ := by
  rw [IsGlobalEllipticWith]

/-- Existential global ellipticity condition `\eqref{positive}`: `∃ s, IsGlobalEllipticWith`. -/
def IsGlobalElliptic {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) : Prop :=
  ∃ s : SpatialVec N → ℝ, IsGlobalEllipticWith Ω σ γ₀ s

/-- Unfolding equality for `IsGlobalElliptic`. -/
theorem isGlobalElliptic_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) (γ₀ : SpatialVec N → SpatialVec N) :
    IsGlobalElliptic Ω σ γ₀ = ∃ s : SpatialVec N → ℝ, IsGlobalEllipticWith Ω σ γ₀ s := by
  rw [IsGlobalElliptic]

@[simp, grind =]
theorem isGlobalElliptic_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} :
    IsGlobalElliptic Ω σ γ₀ ↔ ∃ s : SpatialVec N → ℝ, IsGlobalEllipticWith Ω σ γ₀ s := by
  rw [IsGlobalElliptic]

/-- Quadratic global ellipticity condition `\eqref{positive*}`. -/
def IsGlobalEllipticQuad {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) : Prop :=
  ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
    ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
      let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
      c₀ ≤ ⟪Matrix.toEuclideanLin ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0))
        v, v⟫_ℝ

/-- Unfolding equality for `IsGlobalEllipticQuad`. -/
theorem isGlobalEllipticQuad_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) (γ₀ : SpatialVec N → SpatialVec N) :
    IsGlobalEllipticQuad Ω σ γ₀ = (∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
      ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
        let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
        c₀ ≤ ⟪Matrix.toEuclideanLin
          ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) v, v⟫_ℝ) := by
  rw [IsGlobalEllipticQuad]

@[simp, grind =]
theorem isGlobalEllipticQuad_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} :
    IsGlobalEllipticQuad Ω σ γ₀ ↔ ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
      ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
        let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
        c₀ ≤ ⟪Matrix.toEuclideanLin
          ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) v, v⟫_ℝ := by
  rw [IsGlobalEllipticQuad]

/-- Factored global ellipticity condition `inf_{λ, μ} |v(x) σ_{λμ}ᵀ(x, 0)| > 0`. -/
def IsGlobalEllipticFactor {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) : Prop :=
  ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
    ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
      let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
      c₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) v‖

/-- Unfolding equality for `IsGlobalEllipticFactor`. -/
theorem isGlobalEllipticFactor_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) (γ₀ : SpatialVec N → SpatialVec N) :
    IsGlobalEllipticFactor Ω σ γ₀ = (∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
      ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
        let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
        c₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) v‖) := by
  rw [IsGlobalEllipticFactor]

@[simp, grind =]
theorem isGlobalEllipticFactor_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} :
    IsGlobalEllipticFactor Ω σ γ₀ ↔ ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
      ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
        let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
        c₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) v‖ := by
  rw [IsGlobalEllipticFactor]

/-- Uniform global ellipticity condition `\eqref{all-inf}`. -/
def IsGlobalEllipticUniform {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) : Prop :=
  ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
    ∃ c₀ > 0, ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
      let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
      c₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) v‖ ^ 2

/-- Unfolding equality for `IsGlobalEllipticUniform`. -/
theorem isGlobalEllipticUniform_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) (γ₀ : SpatialVec N → SpatialVec N) :
    IsGlobalEllipticUniform Ω σ γ₀ = (∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
      ∃ c₀ > 0, ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
        let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
        c₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) v‖ ^ 2) := by
  rw [IsGlobalEllipticUniform]

@[simp, grind =]
theorem isGlobalEllipticUniform_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} :
    IsGlobalEllipticUniform Ω σ γ₀ ↔ ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
      ∃ c₀ > 0, ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
        let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
        c₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) v‖ ^ 2 := by
  rw [IsGlobalEllipticUniform]

/-- Limit-operator global ellipticity condition `\eqref{G-positive}`. -/
def IsLimitGlobalElliptic {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) : Prop :=
  ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
    ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
      c₀ ≤ ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) (∇ s x), ∇ s x⟫_ℝ

/-- Unfolding equality for `IsLimitGlobalElliptic`. -/
theorem isLimitGlobalElliptic_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) (γ₀ : SpatialVec N → SpatialVec N) :
    IsLimitGlobalElliptic Ω σ γ₀ = (∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
      ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
        c₀ ≤ ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) (∇ s x), ∇ s x⟫_ℝ) := by
  rw [IsLimitGlobalElliptic]

@[simp, grind =]
theorem isLimitGlobalElliptic_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} :
    IsLimitGlobalElliptic Ω σ γ₀ ↔ ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
      ∀ x ∈ closure Ω, ∃ c₀ > 0, ∀ (lam : L) (mu : M),
        c₀ ≤ ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) (∇ s x), ∇ s x⟫_ℝ := by
  rw [IsLimitGlobalElliptic]

/-- Block-extension of an `N × N` matrix `A_N` by zeros in the `(N + 1)`-st row and column. -/
def upperLeftBlockMat {N : ℕ} (A_N : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j : Fin (N + 1) ↦
    Fin.lastCases 0 (fun a : Fin N ↦ Fin.lastCases 0 (fun b : Fin N ↦ A_N a b) j) i

/-- Unfolding equality for `upperLeftBlockMat`. -/
theorem upperLeftBlockMat_def {N : ℕ} (A_N : Matrix (Fin N) (Fin N) ℝ) :
    upperLeftBlockMat A_N = Matrix.of fun i j : Fin (N + 1) ↦
      Fin.lastCases 0 (fun a : Fin N ↦ Fin.lastCases 0 (fun b : Fin N ↦ A_N a b) j) i := by
  rw [upperLeftBlockMat]

theorem inner_upperLeftBlockMat_eq {N : ℕ} (A_N : Matrix (Fin N) (Fin N) ℝ)
    (r : SpatialVec N) (t : ℝ) :
    ⟪Matrix.toEuclideanLin (upperLeftBlockMat A_N) ((thinSplitEquiv N).symm (rowVecToThin r t)),
      (thinSplitEquiv N).symm (rowVecToThin r t)⟫_ℝ = ⟪Matrix.toEuclideanLin A_N r, r⟫_ℝ := by
  rw [thinSplitEquiv_rowVecToThin_symm, upperLeftBlockMat_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_castSucc,
    Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_castSucc, zero_mul, mul_zero,
    add_zero, Finset.sum_const_zero]

/-- Constant-block lower bound condition `\eqref{k.2}` on `closure Ω`. -/
def IsLowerBlockBound {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) : Prop :=
  ∃ A_N : Matrix (Fin N) (Fin N) ℝ, A_N.PosSemidef ∧ A_N ≠ 0 ∧
    ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
      upperLeftBlockMat A_N ≤ (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)

/-- Unfolding equality for `IsLowerBlockBound`. -/
theorem isLowerBlockBound_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ) :
    IsLowerBlockBound Ω σ = (∃ A_N : Matrix (Fin N) (Fin N) ℝ, A_N.PosSemidef ∧ A_N ≠ 0 ∧
      ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
        upperLeftBlockMat A_N ≤ (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0)) := by
  rw [IsLowerBlockBound]

@[simp, grind =]
theorem isLowerBlockBound_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ} :
    IsLowerBlockBound Ω σ ↔ ∃ A_N : Matrix (Fin N) (Fin N) ℝ, A_N.PosSemidef ∧ A_N ≠ 0 ∧
      ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
        upperLeftBlockMat A_N ≤ (σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0) := by
  rw [IsLowerBlockBound]

section GlobalEquivs

variable {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
  {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
  {γ₀ : SpatialVec N → SpatialVec N}

/-- Equivalence between `IsGlobalEllipticFactor` and `IsGlobalEllipticQuad`. -/
theorem isGlobalEllipticFactor_iff_quad :
    IsGlobalEllipticFactor Ω σ γ₀ ↔ IsGlobalEllipticQuad Ω σ γ₀ := by
  rw [isGlobalEllipticFactor_iff, isGlobalEllipticQuad_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c₀, hc₀, hb⟩; refine ⟨c₀ ^ 2, sq_pos_of_pos hc₀, fun lam mu ↦ ?_⟩
    dsimp only; rw [← norm_sq_toEuclideanLin_eq_inner_transpose_mul]
    exact pow_le_pow_left₀ hc₀.le (hb lam mu) 2
  · rintro ⟨c₀, hc₀, hb⟩; refine ⟨Real.sqrt c₀, Real.sqrt_pos.mpr hc₀, fun lam mu ↦ ?_⟩
    have h1 := hb lam mu; dsimp only at h1 ⊢
    rw [← norm_sq_toEuclideanLin_eq_inner_transpose_mul] at h1
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h1⟩

/-- Equivalence `\eqref{positive} ↔` factored global ellipticity under `‖σ‖ ≤ C_F`. -/
theorem isGlobalElliptic_iff_factor {C_F : ℝ} (hCF : 0 < C_F)
    (hσ : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F) :
    IsGlobalElliptic Ω σ γ₀ ↔ IsGlobalEllipticFactor Ω σ γ₀ := by
  rw [isGlobalElliptic_iff, isGlobalEllipticFactor_iff]
  refine exists_congr fun s ↦ by
    rw [isGlobalEllipticWith_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ⟨?_, ?_⟩
    · rintro ⟨c₀, hc₀, hb⟩
      exact ⟨c₀ / C_F, div_pos hc₀ hCF, fun lam mu ↦ (div_le_iff₀' hCF).mpr
        ((hb lam mu).trans ((norm_transpose_mul_self_le_frobenius_mul _ _).trans
          (mul_le_mul_of_nonneg_right (hσ x hx lam mu) (norm_nonneg _))))⟩
    · rintro ⟨c₀, hc₀, hb⟩
      let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
      have hv_pos : 0 < ‖v‖ + 1 := by positivity
      refine ⟨c₀ ^ 2 / (‖v‖ + 1), div_pos (sq_pos_of_pos hc₀) hv_pos, fun lam mu ↦ ?_⟩
      rw [div_le_iff₀ hv_pos]
      exact (pow_le_pow_left₀ hc₀.le (hb lam mu) 2).trans
        ((sq_norm_toEuclideanLin_le_norm_transpose_mul _ v).trans
          (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))

/-- Equivalence `\eqref{positive} ↔ \eqref{positive*}` under `‖σ‖ ≤ C_F`. -/
theorem isGlobalElliptic_iff_quad {C_F : ℝ} (hCF : 0 < C_F)
    (hσ : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F) :
    IsGlobalElliptic Ω σ γ₀ ↔ IsGlobalEllipticQuad Ω σ γ₀ :=
  (isGlobalElliptic_iff_factor hCF hσ).trans isGlobalEllipticFactor_iff_quad

/-- Exact equivalence `\eqref{positive*} ↔ \eqref{G-positive}`. -/
theorem isGlobalEllipticQuad_iff_limit :
    IsGlobalEllipticQuad Ω σ γ₀ ↔ IsLimitGlobalElliptic Ω σ γ₀ := by
  rw [isGlobalEllipticQuad_iff, isLimitGlobalElliptic_iff]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦
    exists_congr fun c₀ ↦ and_congr_right fun _ ↦ forall₂_congr fun lam mu ↦ ?_
  rw [limitDiffMat_quad_eq]

/-- Equivalence `\eqref{positive} ↔ \eqref{G-positive}` under `‖σ‖ ≤ C_F`. -/
theorem isGlobalElliptic_iff_limit {C_F : ℝ} (hCF : 0 < C_F)
    (hσ : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F) :
    IsGlobalElliptic Ω σ γ₀ ↔ IsLimitGlobalElliptic Ω σ γ₀ :=
  (isGlobalElliptic_iff_quad hCF hσ).trans isGlobalEllipticQuad_iff_limit

/-- Equivalence `\eqref{positive*} ↔ \eqref{all-inf}` on bounded `Ω`. -/
theorem isGlobalEllipticQuad_iff_uniform (hbdd : Bornology.IsBounded Ω) {C_F : ℝ} (hCF : 0 < C_F)
    (hγ₀ : ContinuousOn γ₀ (closure Ω))
    (hσ_bdd : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F)
    (hσ_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ∀ (lam : L) (mu : M),
      ‖σ lam mu (rowVecToThin x 0) - σ lam mu (rowVecToThin x' 0)‖ ≤ C_F * ‖x - x'‖) :
    IsGlobalEllipticQuad Ω σ γ₀ ↔ IsGlobalEllipticUniform Ω σ γ₀ := by
  rw [isGlobalEllipticQuad_iff, isGlobalEllipticUniform_iff]
  refine ⟨?_, fun ⟨s, hs, c₀, hc₀, h⟩ ↦ ⟨s, hs, fun x hx ↦ ⟨c₀, hc₀, fun lam mu ↦ by
    dsimp only; rw [← norm_sq_toEuclideanLin_eq_inner_transpose_mul]; exact h x hx lam mu⟩⟩⟩
  rintro ⟨s, hs_cd, hpt⟩; refine ⟨s, hs_cd, ?_⟩
  rcases (closure Ω).eq_empty_or_nonempty with hempty | hne
  · exact ⟨1, zero_lt_one, fun x hx ↦ (hempty ▸ hx).elim⟩
  let vFun : SpatialVec N → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun x ↦ (thinSplitEquiv N).symm (rowVecToThin (∇ s x) (-⟪∇ s x, γ₀ x⟫_ℝ))
  have hv_cont : ContinuousOn vFun (closure Ω) := by
    obtain ⟨U, hU_open, hsubU, hsU⟩ := hs_cd
    have hgrad_cont : ContinuousOn (∇ s) (closure Ω) := fun x hx ↦
      ((hsU.contDiffAt (hU_open.mem_nhds (hsubU hx))).gradient_right (m := 1)
        (by norm_num)).continuousAt.continuousWithinAt
    exact (thinSplitEquiv N).symm.continuous.comp_continuousOn
      (continuous_rowVecToThin.comp_continuousOn (hgrad_cont.prodMk (hgrad_cont.inner hγ₀).neg))
  have hopen_cover : ∀ x ∈ closure Ω, ∃ c_x > 0, ∃ r_x > 0,
      ∀ y ∈ closure Ω, dist y x < r_x → ∀ (lam : L) (mu : M),
        c_x ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin y 0)) (vFun y)‖ ^ 2 := by
    intro x hx; obtain ⟨c₀, hc₀, hb⟩ := hpt x hx
    let δ : ℝ := Real.sqrt c₀ / 2
    have hδ : 0 < δ := half_pos (Real.sqrt_pos.mpr hc₀)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousWithinAt_iff.mp (hv_cont x hx)
      (δ / (2 * C_F)) (div_pos hδ (by positivity))
    let r_x : ℝ := min r₁ (δ / (2 * C_F * (‖vFun x‖ + 1)))
    refine ⟨δ ^ 2, sq_pos_of_pos hδ, r_x, lt_min hr₁_pos (by positivity), fun y hy hd lam mu ↦ ?_⟩
    have hd2 : ‖y - x‖ < δ / (2 * C_F * (‖vFun x‖ + 1)) :=
      dist_eq_norm y x ▸ lt_of_lt_of_le hd (min_le_right _ _)
    have hv_diff : ‖vFun y - vFun x‖ < δ / (2 * C_F) :=
      dist_eq_norm (vFun y) (vFun x) ▸ hr₁ hy (lt_of_lt_of_le hd (min_le_left _ _))
    let Sx := σ lam mu (rowVecToThin x 0); let Sy := σ lam mu (rowVecToThin y 0)
    have hlow_x : 2 * δ ≤ ‖Matrix.toEuclideanLin Sx (vFun x)‖ := by
      have h1 := hb lam mu; dsimp only at h1
      rw [← norm_sq_toEuclideanLin_eq_inner_transpose_mul] at h1
      have h2 := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, h1⟩; dsimp [δ]; linarith
    have herr1 : ‖Matrix.toEuclideanLin (Sx - Sy) (vFun x)‖ ≤ δ / 2 := by
      have hlip_xy : ‖Sx - Sy‖ ≤ C_F * ‖y - x‖ :=
        norm_sub_rev Sx Sy ▸ hσ_lip y hy x hx lam mu
      have hp : C_F * (‖vFun x‖ + 1) ≠ 0 := by positivity
      calc ‖Matrix.toEuclideanLin (Sx - Sy) (vFun x)‖
          ≤ ‖Sx - Sy‖ * ‖vFun x‖ := norm_toEuclideanLin_le_frobenius_mul _ _
        _ ≤ (C_F * ‖y - x‖) * (‖vFun x‖ + 1) :=
            mul_le_mul hlip_xy (by linarith) (norm_nonneg _) (by positivity)
        _ = (C_F * (‖vFun x‖ + 1)) * ‖y - x‖ := by ring
        _ ≤ (C_F * (‖vFun x‖ + 1)) * (δ / (2 * C_F * (‖vFun x‖ + 1))) :=
            mul_le_mul_of_nonneg_left hd2.le (by positivity)
        _ = (δ * (C_F * (‖vFun x‖ + 1))) / (2 * (C_F * (‖vFun x‖ + 1))) := by ring
        _ = δ / 2 := by
            calc (δ * (C_F * (‖vFun x‖ + 1))) / (2 * (C_F * (‖vFun x‖ + 1)))
                = (δ * (C_F * (‖vFun x‖ + 1))) / ((C_F * (‖vFun x‖ + 1)) * 2) := by ring_nf
              _ = δ / 2 := by rw [← div_div, mul_div_cancel_right₀ _ hp]
    have herr2 : ‖Matrix.toEuclideanLin Sy (vFun x - vFun y)‖ ≤ δ / 2 := by
      calc ‖Matrix.toEuclideanLin Sy (vFun x - vFun y)‖
          ≤ ‖Sy‖ * ‖vFun x - vFun y‖ := norm_toEuclideanLin_le_frobenius_mul _ _
        _ ≤ C_F * (δ / (2 * C_F)) := by
            rw [norm_sub_rev (vFun x) (vFun y)]
            exact mul_le_mul (hσ_bdd y hy lam mu) hv_diff.le (norm_nonneg _) hCF.le
        _ = δ / 2 := by field_simp [hCF.ne']
    have hsplit : Matrix.toEuclideanLin Sx (vFun x) = Matrix.toEuclideanLin Sy (vFun y) +
        Matrix.toEuclideanLin (Sx - Sy) (vFun x) + Matrix.toEuclideanLin Sy (vFun x - vFun y) := by
      simp only [map_sub, LinearMap.sub_apply]; abel
    have htri : ‖Matrix.toEuclideanLin Sx (vFun x)‖ ≤ ‖Matrix.toEuclideanLin Sy (vFun y)‖ +
        ‖Matrix.toEuclideanLin (Sx - Sy) (vFun x)‖ +
        ‖Matrix.toEuclideanLin Sy (vFun x - vFun y)‖ := by
      have hn1 := norm_add_le (Matrix.toEuclideanLin Sy (vFun y) +
        Matrix.toEuclideanLin (Sx - Sy) (vFun x)) (Matrix.toEuclideanLin Sy (vFun x - vFun y))
      have hn2 := norm_add_le (Matrix.toEuclideanLin Sy (vFun y))
        (Matrix.toEuclideanLin (Sx - Sy) (vFun x))
      rw [hsplit]; linarith
    exact pow_le_pow_left₀ hδ.le (by linarith) 2
  choose! c_x hc_pos r_x hr_pos hball using hopen_cover
  obtain ⟨t, hts, hcov⟩ := hbdd.isCompact_closure.elim_nhds_subcover
    (fun x ↦ Metric.ball x (r_x x)) (fun x hx ↦ Metric.ball_mem_nhds x (hr_pos x hx))
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨x₁, hx₁t, _⟩ := mem_iUnion₂.mp (hcov hx₀); exact ⟨x₁, hx₁t⟩
  refine ⟨t.inf' ht_ne c_x, (Finset.lt_inf'_iff ht_ne).mpr fun x hxt ↦ hc_pos x (hts x hxt),
    fun y hy lam mu ↦ ?_⟩
  obtain ⟨x₁, hx₁t, hy_ball⟩ := mem_iUnion₂.mp (hcov hy)
  exact (Finset.inf'_le c_x hx₁t).trans (hball x₁ (hts x₁ hx₁t) y hy (mem_ball.mp hy_ball) lam mu)

/-- Equivalence `\eqref{positive} ↔ \eqref{all-inf}` under `IsBellmanIsaacsRegular` and
bounded `Ω`. -/
theorem isGlobalElliptic_iff_uniform (hbdd : Bornology.IsBounded Ω) {C_F : ℝ} (hCF : 0 < C_F)
    (hγ₀ : ContinuousOn γ₀ (closure Ω))
    (hσ_bdd : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F)
    (hσ_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ∀ (lam : L) (mu : M),
      ‖σ lam mu (rowVecToThin x 0) - σ lam mu (rowVecToThin x' 0)‖ ≤ C_F * ‖x - x'‖) :
    IsGlobalElliptic Ω σ γ₀ ↔ IsGlobalEllipticUniform Ω σ γ₀ :=
  (isGlobalElliptic_iff_quad hCF hσ_bdd).trans
    (isGlobalEllipticQuad_iff_uniform hbdd hCF hγ₀ hσ_bdd hσ_lip)

/-- Implication `\eqref{k.2} ⟹ \eqref{positive*}`. -/
theorem isLowerBlockBound_implies_quad (hblock : IsLowerBlockBound Ω σ)
    (γ₀ : SpatialVec N → SpatialVec N) : IsGlobalEllipticQuad Ω σ γ₀ := by
  rcases isLowerBlockBound_iff.mp hblock with ⟨A_N, hpsd, hne, hle⟩
  have hpos : ∃ ξ : SpatialVec N, 0 < ⟪Matrix.toEuclideanLin A_N ξ, ξ⟫_ℝ := by
    by_contra! hall
    have h0 : ∀ ξ : SpatialVec N, ⟪Matrix.toEuclideanLin A_N ξ, ξ⟫_ℝ = 0 := fun ξ ↦ le_antisymm
      (hall ξ) (by simpa [RCLike.re_to_real] using
        (Matrix.isPositive_toEuclideanLin_iff.mpr hpsd).re_inner_nonneg_left ξ)
    have hsym : (Matrix.toEuclideanLin A_N).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hpsd.isHermitian
    apply hne; ext i j
    have hp : 4 * ⟪Matrix.toEuclideanLin A_N (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫_ℝ =
        ⟪Matrix.toEuclideanLin A_N (EuclideanSpace.single j 1 + EuclideanSpace.single i 1),
          EuclideanSpace.single j 1 + EuclideanSpace.single i 1⟫_ℝ -
        ⟪Matrix.toEuclideanLin A_N (EuclideanSpace.single j 1 - EuclideanSpace.single i 1),
          EuclideanSpace.single j 1 - EuclideanSpace.single i 1⟫_ℝ := by
      have hs := (hsym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).trans
        (real_inner_comm _ _)
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hs]; ring
    rw [h0, h0, sub_zero] at hp
    have hij : ⟪Matrix.toEuclideanLin A_N (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫_ℝ = A_N i j := by
      rw [EuclideanSpace.inner_single_right]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.single, PiLp.ofLp_single]
      rw [Finset.sum_eq_single j] <;> simp +contextual
    rw [Matrix.zero_apply]; linarith
  obtain ⟨ξ, hξ_pos⟩ := hpos
  let s : SpatialVec N → ℝ := fun x ↦ ⟪ξ, x⟫_ℝ
  have hs_grad : ∀ x : SpatialVec N, ∇ s x = ξ := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (((innerSL ℝ ξ).hasFDerivAt (x := x)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]))).gradient
  rw [isGlobalEllipticQuad_iff]
  refine ⟨s, isContDiffOnClosure_of_contDiff (innerSL ℝ ξ).contDiff _, fun x hx ↦
    ⟨⟪Matrix.toEuclideanLin A_N ξ, ξ⟫_ℝ, hξ_pos, fun lam mu ↦ ?_⟩⟩
  rw [hs_grad x]
  let v := (thinSplitEquiv N).symm (rowVecToThin ξ (-⟪ξ, γ₀ x⟫_ℝ))
  have hdiff_nn : 0 ≤ ⟪Matrix.toEuclideanLin
      ((σ lam mu (rowVecToThin x 0))ᵀ * σ lam mu (rowVecToThin x 0) -
        upperLeftBlockMat A_N) v, v⟫_ℝ := by
    simpa [RCLike.re_to_real] using (Matrix.isPositive_toEuclideanLin_iff.mpr
      (Matrix.le_iff.mp (hle x hx lam mu))).re_inner_nonneg_left v
  rw [map_sub, LinearMap.sub_apply, inner_sub_left, sub_nonneg] at hdiff_nn
  exact (inner_upperLeftBlockMat_eq A_N ξ (-⟪ξ, γ₀ x⟫_ℝ)).symm.trans_le hdiff_nn

/-- Implication `\eqref{k.2} ⟹ \eqref{positive}` under coefficient bound `‖σ‖ ≤ C_F`. -/
theorem isLowerBlockBound_implies_globalElliptic {C_F : ℝ} (hCF : 0 < C_F)
    (hσ : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F)
    (hblock : IsLowerBlockBound Ω σ) (γ₀ : SpatialVec N → SpatialVec N) :
    IsGlobalElliptic Ω σ γ₀ :=
  (isGlobalElliptic_iff_quad hCF hσ).mpr (isLowerBlockBound_implies_quad hblock γ₀)

end GlobalEquivs

/-- Bundled standing hypotheses of Section 2 of `arXiv:2604.05578` as a pure `Prop`. -/
def IsStandingHypotheses {N k : ℕ} {L M : Type*} (hN : 0 < N)
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (C_F : ℝ) (ω_F : ℝ → ℝ) (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ) : Prop :=
  Nonempty L ∧ Nonempty M ∧ IsBellmanIsaacsRegular Ω σ b c f C_F ω_F ∧ IsCoeffNonneg Ω c ∧
  IsExteriorSphereDomain hN Ω ∧
  IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus ∧
  IsGlobalElliptic Ω σ γ₀ ∧ IsBoundaryElliptic hN Ω σ γ₀ ∧ IsHeightRegularity Ω gMinus gPlus

/-- Unfolding equality for `IsStandingHypotheses`. -/
theorem isStandingHypotheses_def {N k : ℕ} {L M : Type*} (hN : 0 < N)
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (C_F : ℝ) (ω_F : ℝ → ℝ) (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ) :
    IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus γ₀ β₀
      kPlus kMinus lPlus lMinus =
      (Nonempty L ∧ Nonempty M ∧ IsBellmanIsaacsRegular Ω σ b c f C_F ω_F ∧ IsCoeffNonneg Ω c ∧
        IsExteriorSphereDomain hN Ω ∧
        IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus ∧
        IsGlobalElliptic Ω σ γ₀ ∧ IsBoundaryElliptic hN Ω σ γ₀ ∧
        IsHeightRegularity Ω gMinus gPlus) := by
  rw [IsStandingHypotheses]

@[simp, grind =]
theorem isStandingHypotheses_iff {N k : ℕ} {L M : Type*} {hN : 0 < N}
    {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ} :
    IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus γ₀ β₀
      kPlus kMinus lPlus lMinus ↔
      Nonempty L ∧ Nonempty M ∧ IsBellmanIsaacsRegular Ω σ b c f C_F ω_F ∧ IsCoeffNonneg Ω c ∧
      IsExteriorSphereDomain hN Ω ∧
      IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus ∧
      IsGlobalElliptic Ω σ γ₀ ∧ IsBoundaryElliptic hN Ω σ γ₀ ∧
      IsHeightRegularity Ω gMinus gPlus := by
  rw [IsStandingHypotheses]

end StandingAndEquivalences

/-! ### Section 4: Viscosity Solutions for `(D_ε)` and Boundary Strata Equivalence -/

section ViscositySolutions

/-- Bounded viscosity subsolution of `(D_ε)` on `closure (thinDomain Ω gMinus gPlus ε)`. -/
def IsThinViscositySubsolution {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (u : ThinVec N → ℝ) : Prop :=
  let K := closure (thinDomain Ω gMinus gPlus ε)
  let uStar := uscEnvelope K u
  BddBelow (u '' K) ∧ BddAbove (u '' K) ∧
    ∀ z ∈ K, ∀ φ : ThinVec N → ℝ, ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromAboveOn K uStar φ z →
      bellmanIsaacsOp σ b c f z (uStar z) (∇ φ z) (TauCeti.hessianOperator φ z) ≤ 0 ∨
      (z ∈ topBoundary Ω gPlus ε ∧ ⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z ≤ 0) ∨
      (z ∈ bottomBoundary Ω gMinus ε ∧ ⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z ≤ 0) ∨
      (z ∈ lateralBoundary Ω gMinus gPlus ε ∧ uStar z - β z ≤ 0)

/-- Unfolding equality for `IsThinViscositySubsolution`. -/
theorem isThinViscositySubsolution_def {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (u : ThinVec N → ℝ) :
    IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u =
      (let K := closure (thinDomain Ω gMinus gPlus ε); let uStar := uscEnvelope K u
      BddBelow (u '' K) ∧ BddAbove (u '' K) ∧ ∀ z ∈ K, ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromAboveOn K uStar φ z →
          bellmanIsaacsOp σ b c f z (uStar z) (∇ φ z) (TauCeti.hessianOperator φ z) ≤ 0 ∨
          (z ∈ topBoundary Ω gPlus ε ∧ ⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z ≤ 0) ∨
          (z ∈ bottomBoundary Ω gMinus ε ∧ ⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z ≤ 0) ∨
          (z ∈ lateralBoundary Ω gMinus gPlus ε ∧ uStar z - β z ≤ 0)) := by
  rw [IsThinViscositySubsolution]

@[simp, grind =]
theorem isThinViscositySubsolution_iff {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {u : ThinVec N → ℝ} :
    IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u ↔
      BddBelow (u '' closure (thinDomain Ω gMinus gPlus ε)) ∧
      BddAbove (u '' closure (thinDomain Ω gMinus gPlus ε)) ∧
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromAboveOn (closure (thinDomain Ω gMinus gPlus ε))
          (uscEnvelope (closure (thinDomain Ω gMinus gPlus ε)) u) φ z →
        bellmanIsaacsOp σ b c f z (uscEnvelope (closure (thinDomain Ω gMinus gPlus ε)) u z)
            (∇ φ z) (TauCeti.hessianOperator φ z) ≤ 0 ∨
          (z ∈ topBoundary Ω gPlus ε ∧ ⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z ≤ 0) ∨
          (z ∈ bottomBoundary Ω gMinus ε ∧ ⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z ≤ 0) ∨
          (z ∈ lateralBoundary Ω gMinus gPlus ε ∧
            uscEnvelope (closure (thinDomain Ω gMinus gPlus ε)) u z - β z ≤ 0) := by
  rw [IsThinViscositySubsolution]

/-- Bounded viscosity supersolution of `(D_ε)` on `closure (thinDomain Ω gMinus gPlus ε)`. -/
def IsThinViscositySupersolution {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (u : ThinVec N → ℝ) : Prop :=
  let K := closure (thinDomain Ω gMinus gPlus ε)
  let uSub := lscEnvelope K u
  BddBelow (u '' K) ∧ BddAbove (u '' K) ∧
    ∀ z ∈ K, ∀ φ : ThinVec N → ℝ, ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromBelowOn K uSub φ z →
      0 ≤ bellmanIsaacsOp σ b c f z (uSub z) (∇ φ z) (TauCeti.hessianOperator φ z) ∨
      (z ∈ topBoundary Ω gPlus ε ∧ 0 ≤ ⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z) ∨
      (z ∈ bottomBoundary Ω gMinus ε ∧ 0 ≤ ⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z) ∨
      (z ∈ lateralBoundary Ω gMinus gPlus ε ∧ 0 ≤ uSub z - β z)

/-- Unfolding equality for `IsThinViscositySupersolution`. -/
theorem isThinViscositySupersolution_def {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (u : ThinVec N → ℝ) :
    IsThinViscositySupersolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u =
      (let K := closure (thinDomain Ω gMinus gPlus ε); let uSub := lscEnvelope K u
      BddBelow (u '' K) ∧ BddAbove (u '' K) ∧ ∀ z ∈ K, ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromBelowOn K uSub φ z →
          0 ≤ bellmanIsaacsOp σ b c f z (uSub z) (∇ φ z) (TauCeti.hessianOperator φ z) ∨
          (z ∈ topBoundary Ω gPlus ε ∧ 0 ≤ ⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z) ∨
          (z ∈ bottomBoundary Ω gMinus ε ∧ 0 ≤ ⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z) ∨
          (z ∈ lateralBoundary Ω gMinus gPlus ε ∧ 0 ≤ uSub z - β z)) := by
  rw [IsThinViscositySupersolution]

@[simp, grind =]
theorem isThinViscositySupersolution_iff {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {u : ThinVec N → ℝ} :
    IsThinViscositySupersolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u ↔
      BddBelow (u '' closure (thinDomain Ω gMinus gPlus ε)) ∧
      BddAbove (u '' closure (thinDomain Ω gMinus gPlus ε)) ∧
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromBelowOn (closure (thinDomain Ω gMinus gPlus ε))
          (lscEnvelope (closure (thinDomain Ω gMinus gPlus ε)) u) φ z →
        0 ≤ bellmanIsaacsOp σ b c f z (lscEnvelope (closure (thinDomain Ω gMinus gPlus ε)) u z)
            (∇ φ z) (TauCeti.hessianOperator φ z) ∨
          (z ∈ topBoundary Ω gPlus ε ∧ 0 ≤ ⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z) ∨
          (z ∈ bottomBoundary Ω gMinus ε ∧ 0 ≤ ⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z) ∨
          (z ∈ lateralBoundary Ω gMinus gPlus ε ∧
            0 ≤ lscEnvelope (closure (thinDomain Ω gMinus gPlus ε)) u z - β z) := by
  rw [IsThinViscositySupersolution]

/-- Bounded viscosity solution of `(D_ε)` on `closure (thinDomain Ω gMinus gPlus ε)`. -/
def IsThinViscositySolution {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (u : ThinVec N → ℝ) : Prop :=
  IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u ∧
  IsThinViscositySupersolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u

/-- Unfolding equality for `IsThinViscositySolution`. -/
theorem isThinViscositySolution_def {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) (u : ThinVec N → ℝ) :
    IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u =
      (IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u ∧
        IsThinViscositySupersolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u) := by
  rw [IsThinViscositySolution]

@[simp, grind =]
theorem isThinViscositySolution_iff {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {u : ThinVec N → ℝ} :
    IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u ↔
      IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u ∧
      IsThinViscositySupersolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u := by
  rw [IsThinViscositySolution]

private lemma thinDomain_strata_partition_iff {N : ℕ} {Ω : Set (SpatialVec N)}
    {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ} (hΩ : IsOpen Ω)
    (hgM : ContinuousOn gMinus (closure Ω)) (hgP : ContinuousOn gPlus (closure Ω))
    (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) (hε : 0 < ε)
    (H P0 P1 P2 P3 : ThinVec N → (ThinVec N → ℝ) → Prop) :
    (∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), ∀ φ : ThinVec N → ℝ, H z φ →
      P0 z φ ∨ (z ∈ topBoundary Ω gPlus ε ∧ P1 z φ) ∨
      (z ∈ bottomBoundary Ω gMinus ε ∧ P2 z φ) ∨
      (z ∈ lateralBoundary Ω gMinus gPlus ε ∧ P3 z φ)) ↔
    (∀ z ∈ thinDomain Ω gMinus gPlus ε, ∀ φ, H z φ → P0 z φ) ∧
    (∀ z ∈ topBoundary Ω gPlus ε \ lateralBoundary Ω gMinus gPlus ε, ∀ φ,
      H z φ → P0 z φ ∨ P1 z φ) ∧
    (∀ z ∈ bottomBoundary Ω gMinus ε \ lateralBoundary Ω gMinus gPlus ε, ∀ φ,
      H z φ → P0 z φ ∨ P2 z φ) ∧
    (∀ z ∈ lateralBoundary Ω gMinus gPlus ε \
        (topBoundary Ω gPlus ε ∪ bottomBoundary Ω gMinus ε), ∀ φ, H z φ → P0 z φ ∨ P3 z φ) ∧
    (∀ z ∈ topBoundary Ω gPlus ε ∩ lateralBoundary Ω gMinus gPlus ε, ∀ φ,
      H z φ → P0 z φ ∨ P1 z φ ∨ P3 z φ) ∧
    (∀ z ∈ bottomBoundary Ω gMinus ε ∩ lateralBoundary Ω gMinus gPlus ε, ∀ φ,
      H z φ → P0 z φ ∨ P2 z φ ∨ P3 z φ) := by
  have hdisj := disjoint_topBoundary_bottomBoundary hlt hε
  have hcl_eq := closure_thinDomain_eq hgM hgP hlt hε
  have hfr_eq := frontier_thinDomain_eq hΩ hgM hgP hlt hε
  have hT_sub : topBoundary Ω gPlus ε ⊆ closure (thinDomain Ω gMinus gPlus ε) := fun z hz ↦ by
    obtain ⟨hx, hy⟩ := mem_topBoundary_iff.mp hz
    rw [hcl_eq]
    exact ⟨hx, by rw [hy]; exact mul_le_mul_of_nonneg_left (hlt z.fst hx).le hε.le, hy.le⟩
  have hB_sub : bottomBoundary Ω gMinus ε ⊆ closure (thinDomain Ω gMinus gPlus ε) := fun z hz ↦ by
    obtain ⟨hx, hy⟩ := mem_bottomBoundary_iff.mp hz
    rw [hcl_eq]
    exact ⟨hx, hy.ge, by rw [hy]; exact mul_le_mul_of_nonneg_left (hlt z.fst hx).le hε.le⟩
  have hL_sub : lateralBoundary Ω gMinus gPlus ε ⊆ closure (thinDomain Ω gMinus gPlus ε) :=
    fun z hz ↦ by
      obtain ⟨hfr, h1, h2⟩ := mem_lateralBoundary_iff.mp hz
      rw [hcl_eq]; exact ⟨frontier_subset_closure hfr, h1, h2⟩
  constructor
  · intro h
    refine ⟨fun z hz φ hH ↦ ?_, fun z ⟨hzT, hL⟩ φ hH ↦ ?_, fun z ⟨hzB, hL⟩ φ hH ↦ ?_,
      fun z ⟨hzL, hTB⟩ φ hH ↦ ?_, fun z ⟨hzT, hzL⟩ φ hH ↦ ?_, fun z ⟨hzB, hzL⟩ φ hH ↦ ?_⟩
    · rcases h z (subset_closure hz) φ hH with h0 | ⟨hzT, _⟩ | ⟨hzB, _⟩ | ⟨hzL, _⟩
      · exact h0
      · rw [mem_thinDomain_iff] at hz; rw [mem_topBoundary_iff] at hzT; linarith [hz.2.2, hzT.2]
      · rw [mem_thinDomain_iff] at hz; rw [mem_bottomBoundary_iff] at hzB; linarith [hz.2.1, hzB.2]
      · rw [mem_thinDomain_iff] at hz; rw [mem_lateralBoundary_iff, hΩ.frontier_eq] at hzL
        exact (hzL.1.2 hz.1).elim
    · rcases h z (hT_sub hzT) φ hH with h0 | ⟨_, h1⟩ | ⟨hzB, _⟩ | ⟨hzL, _⟩
      · exact Or.inl h0
      · exact Or.inr h1
      · exact (Set.disjoint_left.mp hdisj hzT hzB).elim
      · exact (hL hzL).elim
    · rcases h z (hB_sub hzB) φ hH with h0 | ⟨hzT, _⟩ | ⟨_, h2⟩ | ⟨hzL, _⟩
      · exact Or.inl h0
      · exact (Set.disjoint_right.mp hdisj hzB hzT).elim
      · exact Or.inr h2
      · exact (hL hzL).elim
    · rcases h z (hL_sub hzL) φ hH with h0 | ⟨hzT, _⟩ | ⟨hzB, _⟩ | ⟨_, h3⟩
      · exact Or.inl h0
      · exact (hTB (Or.inl hzT)).elim
      · exact (hTB (Or.inr hzB)).elim
      · exact Or.inr h3
    · rcases h z (hL_sub hzL) φ hH with h0 | ⟨_, h1⟩ | ⟨hzB, _⟩ | ⟨_, h3⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact (Set.disjoint_left.mp hdisj hzT hzB).elim
      · exact Or.inr (Or.inr h3)
    · rcases h z (hL_sub hzL) φ hH with h0 | ⟨hzT, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
      · exact Or.inl h0
      · exact (Set.disjoint_right.mp hdisj hzB hzT).elim
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
  · rintro ⟨hInt, hTop, hBot, hLat, hCT, hCB⟩ z hzK φ hH
    by_cases hz_in : z ∈ thinDomain Ω gMinus gPlus ε
    · exact Or.inl (hInt z hz_in φ hH)
    · have hz_fr : z ∈ frontier (thinDomain Ω gMinus gPlus ε) := by
        rw [frontier, (isOpen_thinDomain hΩ hgM hgP).interior_eq]; exact ⟨hzK, hz_in⟩
      rw [hfr_eq] at hz_fr
      by_cases hzL : z ∈ lateralBoundary Ω gMinus gPlus ε
      · by_cases hzT : z ∈ topBoundary Ω gPlus ε
        · rcases hCT z ⟨hzT, hzL⟩ φ hH with h0 | h1 | h3
          · exact Or.inl h0
          · exact Or.inr (Or.inl ⟨hzT, h1⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨hzL, h3⟩))
        · by_cases hzB : z ∈ bottomBoundary Ω gMinus ε
          · rcases hCB z ⟨hzB, hzL⟩ φ hH with h0 | h2 | h3
            · exact Or.inl h0
            · exact Or.inr (Or.inr (Or.inl ⟨hzB, h2⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hzL, h3⟩))
          · rcases hLat z ⟨hzL, fun h ↦ h.elim hzT hzB⟩ φ hH with h0 | h3
            · exact Or.inl h0
            · exact Or.inr (Or.inr (Or.inr ⟨hzL, h3⟩))
      · rcases hz_fr with (hzT | hzB) | hzL'
        · rcases hTop z ⟨hzT, hzL⟩ φ hH with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl ⟨hzT, h1⟩)
        · rcases hBot z ⟨hzB, hzL⟩ φ hH with h0 | h2
          · exact Or.inl h0
          · exact Or.inr (Or.inr (Or.inl ⟨hzB, h2⟩))
        · exact (hzL hzL').elim

/-- Exact equivalence of `IsThinViscositySubsolution` with the six-stratum `min`-formulation. -/
theorem isThinViscositySubsolution_iff_strata {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ}
    (hΩ : IsOpen Ω) (hgM : ContinuousOn gMinus (closure Ω))
    (hgP : ContinuousOn gPlus (closure Ω)) (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) (hε : 0 < ε)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {u : ThinVec N → ℝ} :
    let K := closure (thinDomain Ω gMinus gPlus ε); let uStar := uscEnvelope K u
    IsThinViscositySubsolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u ↔
      BddBelow (u '' K) ∧ BddAbove (u '' K) ∧
      (∀ z ∈ thinDomain Ω gMinus gPlus ε, ∀ φ : ThinVec N → ℝ, ContDiffAt ℝ 2 φ z →
        TauCeti.PDE.TouchesFromAboveOn K uStar φ z →
        bellmanIsaacsOp σ b c f z (uStar z) (∇ φ z) (TauCeti.hessianOperator φ z) ≤ 0) ∧
      (∀ z ∈ topBoundary Ω gPlus ε \ lateralBoundary Ω gMinus gPlus ε, ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromAboveOn K uStar φ z →
        min (bellmanIsaacsOp σ b c f z (uStar z) (∇ φ z) (TauCeti.hessianOperator φ z))
          (⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z) ≤ 0) ∧
      (∀ z ∈ bottomBoundary Ω gMinus ε \ lateralBoundary Ω gMinus gPlus ε, ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromAboveOn K uStar φ z →
        min (bellmanIsaacsOp σ b c f z (uStar z) (∇ φ z) (TauCeti.hessianOperator φ z))
          (⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z) ≤ 0) ∧
      (∀ z ∈ lateralBoundary Ω gMinus gPlus ε \
          (topBoundary Ω gPlus ε ∪ bottomBoundary Ω gMinus ε), ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromAboveOn K uStar φ z →
        min (bellmanIsaacsOp σ b c f z (uStar z) (∇ φ z) (TauCeti.hessianOperator φ z))
          (uStar z - β z) ≤ 0) ∧
      (∀ z ∈ topBoundary Ω gPlus ε ∩ lateralBoundary Ω gMinus gPlus ε, ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromAboveOn K uStar φ z →
        min (bellmanIsaacsOp σ b c f z (uStar z) (∇ φ z) (TauCeti.hessianOperator φ z))
          (min (⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z) (uStar z - β z)) ≤ 0) ∧
      (∀ z ∈ bottomBoundary Ω gMinus ε ∩ lateralBoundary Ω gMinus gPlus ε, ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromAboveOn K uStar φ z →
        min (bellmanIsaacsOp σ b c f z (uStar z) (∇ φ z) (TauCeti.hessianOperator φ z))
          (min (⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z) (uStar z - β z)) ≤ 0) := by
  intro K uStar
  rw [isThinViscositySubsolution_iff]
  simp only [min_le_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simpa only [forall_and_index] using
    (thinDomain_strata_partition_iff hΩ hgM hgP hlt hε
      (fun z φ ↦ ContDiffAt ℝ 2 φ z ∧ TauCeti.PDE.TouchesFromAboveOn K uStar φ z)
      (fun z φ ↦ bellmanIsaacsOp σ b c f z (uStar z) (∇ φ z) (TauCeti.hessianOperator φ z) ≤ 0)
      (fun z φ ↦ ⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z ≤ 0)
      (fun z φ ↦ ⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z ≤ 0)
      (fun z φ ↦ uStar z - β z ≤ 0))

/-- Exact equivalence of `IsThinViscositySupersolution` with the six-stratum `max`-formulation. -/
theorem isThinViscositySupersolution_iff_strata {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ}
    (hΩ : IsOpen Ω) (hgM : ContinuousOn gMinus (closure Ω))
    (hgP : ContinuousOn gPlus (closure Ω)) (hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x) (hε : 0 < ε)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {u : ThinVec N → ℝ} :
    let K := closure (thinDomain Ω gMinus gPlus ε); let uSub := lscEnvelope K u
    IsThinViscositySupersolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u ↔
      BddBelow (u '' K) ∧ BddAbove (u '' K) ∧
      (∀ z ∈ thinDomain Ω gMinus gPlus ε, ∀ φ : ThinVec N → ℝ, ContDiffAt ℝ 2 φ z →
        TauCeti.PDE.TouchesFromBelowOn K uSub φ z →
        0 ≤ bellmanIsaacsOp σ b c f z (uSub z) (∇ φ z) (TauCeti.hessianOperator φ z)) ∧
      (∀ z ∈ topBoundary Ω gPlus ε \ lateralBoundary Ω gMinus gPlus ε, ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromBelowOn K uSub φ z →
        0 ≤ max (bellmanIsaacsOp σ b c f z (uSub z) (∇ φ z) (TauCeti.hessianOperator φ z))
          (⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z)) ∧
      (∀ z ∈ bottomBoundary Ω gMinus ε \ lateralBoundary Ω gMinus gPlus ε, ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromBelowOn K uSub φ z →
        0 ≤ max (bellmanIsaacsOp σ b c f z (uSub z) (∇ φ z) (TauCeti.hessianOperator φ z))
          (⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z)) ∧
      (∀ z ∈ lateralBoundary Ω gMinus gPlus ε \
          (topBoundary Ω gPlus ε ∪ bottomBoundary Ω gMinus ε), ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromBelowOn K uSub φ z →
        0 ≤ max (bellmanIsaacsOp σ b c f z (uSub z) (∇ φ z) (TauCeti.hessianOperator φ z))
          (uSub z - β z)) ∧
      (∀ z ∈ topBoundary Ω gPlus ε ∩ lateralBoundary Ω gMinus gPlus ε, ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromBelowOn K uSub φ z →
        0 ≤ max (bellmanIsaacsOp σ b c f z (uSub z) (∇ φ z) (TauCeti.hessianOperator φ z))
          (max (⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z) (uSub z - β z))) ∧
      (∀ z ∈ bottomBoundary Ω gMinus ε ∩ lateralBoundary Ω gMinus gPlus ε, ∀ φ : ThinVec N → ℝ,
        ContDiffAt ℝ 2 φ z → TauCeti.PDE.TouchesFromBelowOn K uSub φ z →
        0 ≤ max (bellmanIsaacsOp σ b c f z (uSub z) (∇ φ z) (TauCeti.hessianOperator φ z))
          (max (⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z) (uSub z - β z))) := by
  intro K uSub
  rw [isThinViscositySupersolution_iff]
  simp only [le_max_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simpa only [forall_and_index] using
    (thinDomain_strata_partition_iff hΩ hgM hgP hlt hε
      (fun z φ ↦ ContDiffAt ℝ 2 φ z ∧ TauCeti.PDE.TouchesFromBelowOn K uSub φ z)
      (fun z φ ↦ 0 ≤ bellmanIsaacsOp σ b c f z (uSub z) (∇ φ z) (TauCeti.hessianOperator φ z))
      (fun z φ ↦ 0 ≤ ⟪γPlus z, ∇ φ z⟫_ℝ - βPlus z)
      (fun z φ ↦ 0 ≤ ⟪γMinus z, ∇ φ z⟫_ℝ - βMinus z)
      (fun z φ ↦ 0 ≤ uSub z - β z))

end ViscositySolutions

/-! ### Section 5: Non-Vacuity Witness on the 2D Unit Ball -/

section UnitBallWitness

/-- Joint intended-domain non-vacuity witness on the 2D unit ball `Ω = Metric.ball 0 1 ⊆ ℝ²`
(`N = 2`, `k = 3`, `L = Unit`, `M = Unit`), with `σ = 1`, `c = 0`, oblique field `γ₀ = (1, 0)`,
height profiles `gMinus = -1`, `gPlus = 2`, and potential `s(x) = x₀`. -/
theorem exists_standingHypotheses_unitBall_two :
    let hN : 0 < 2 := by omega
    let Ω : Set (SpatialVec 2) := Metric.ball (0 : SpatialVec 2) 1
    let gMinus : SpatialVec 2 → ℝ := fun _ ↦ -1
    let gPlus : SpatialVec 2 → ℝ := fun _ ↦ 2
    let σ : Unit → Unit → ThinVec 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ _ ↦ 1
    let b : Unit → Unit → ThinVec 2 → ThinVec 2 := fun _ _ _ ↦ 0
    let c : Unit → Unit → ThinVec 2 → ℝ := fun _ _ _ ↦ 0
    let f : Unit → Unit → ThinVec 2 → ℝ := fun _ _ _ ↦ 0
    let C_F : ℝ := 3
    let ω_F : ℝ → ℝ := fun t ↦ max t 0
    let β : ThinVec 2 → ℝ := fun _ ↦ 0
    let γ₀ : SpatialVec 2 → SpatialVec 2 := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let β₀ : SpatialVec 2 → ℝ := fun _ ↦ 0
    let γPlus : ThinVec 2 → ThinVec 2 := fun x ↦ rowVecToThin (γ₀ x.fst) 1
    let γMinus : ThinVec 2 → ThinVec 2 := fun x ↦ rowVecToThin (-γ₀ x.fst) (-1)
    let βPlus : ThinVec 2 → ℝ := fun _ ↦ 0
    let βMinus : ThinVec 2 → ℝ := fun _ ↦ 0
    let kPlus : SpatialVec 2 → SpatialVec 2 := fun _ ↦ 0
    let kMinus : SpatialVec 2 → SpatialVec 2 := fun _ ↦ 0
    let lPlus : SpatialVec 2 → ℝ := fun _ ↦ 0
    let lMinus : SpatialVec 2 → ℝ := fun _ ↦ 0
    let s : SpatialVec 2 → ℝ := fun x ↦ x 0
    IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus γ₀ β₀
      kPlus kMinus lPlus lMinus ∧ IsGlobalEllipticWith Ω σ γ₀ s := by
  intro hN Ω gMinus gPlus σ b c f C_F ω_F β γ₀ β₀ γPlus γMinus βPlus βMinus kPlus kMinus lPlus
    lMinus s
  have hnorm_one : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ (3 : ℝ) := by
    have hr : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ = Real.sqrt 3 := by
      have hc := congrArg (fun x : NNReal ↦ (x : ℝ)) (Matrix.frobenius_nnNorm_one (n := Fin 3)
        (α := ℝ))
      simpa [NNReal.coe_mul] using hc
    rw [hr]
    have hsq : (Real.sqrt 3) ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hω : IsUniformModulus ω_F := by
    rw [isUniformModulus_iff]
    refine ⟨by simp [ω_F], fun t _ ↦ le_max_right t 0,
      fun a _ b _ hab ↦ max_le_max_right 0 hab, ?_⟩
    have hlim : Tendsto ω_F (𝓝 0) (𝓝 (ω_F 0)) := (continuous_id.max continuous_const).continuousAt
    simp only [ω_F, max_self] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F := by
    rw [isBellmanIsaacsRegular_iff]
    refine ⟨by norm_num [C_F], hω,
      fun _ _ ↦ ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩,
      fun _ _ _ _ ↦ ⟨hnorm_one, by simp [b, C_F], by simp [c, C_F], by simp [f, C_F]⟩,
      fun z _ z' _ _ _ ↦ ?_⟩
    simp only [σ, b, c, f, sub_self, norm_zero, abs_zero]
    exact ⟨by positivity, by positivity, le_max_right _ _, le_max_right _ _⟩
  have hnonneg : IsCoeffNonneg Ω c := by rw [isCoeffNonneg_iff]; intro _ _ _ _; simp [c]
  have hext : IsExteriorSphereDomain hN Ω := by
    rw [isExteriorSphereDomain_iff]
    refine ⟨TauCeti.PDE.isC1Domain_ball hN 0 zero_lt_one, 1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [Set.disjoint_left]; intro y hy_ext hy_in
    have hν := TauCeti.PDE.c1OutwardNormal_ball hN (0 : SpatialVec 2) zero_lt_one hx
    simp only [inv_one, sub_zero, one_smul] at hν
    dsimp only [Ω] at hx hy_in ⊢
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hx
    rw [hν, one_smul, show x + x = (2 : ℝ) • x from (two_smul ℝ x).symm,
      mem_ball, dist_eq_norm] at hy_ext
    rw [mem_ball_zero_iff] at hy_in
    have htri : ‖(2 : ℝ) • x‖ ≤ ‖y - (2 : ℝ) • x‖ + ‖y‖ := by
      have := norm_add_le ((2 : ℝ) • x - y) y; rwa [sub_add_cancel, norm_sub_rev] at this
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, hx, mul_one] at htri; linarith
  have hbdy :
      IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus := by
    rw [isBoundaryRegularity_iff]
    refine ⟨continuousOn_const, ?_, ?_, continuousOn_const,
      continuousOn_const, fun _ _ ↦ by simp [γPlus, γMinus],
      isContDiffOnClosure_of_contDiff contDiff_const _,
      isContDiffOnClosure_of_contDiff contDiff_const _,
      isContDiffOnClosure_of_contDiff contDiff_const _,
      isContDiffOnClosure_of_contDiff contDiff_const _,
      continuousOn_const, continuousOn_const, fun ε hε ↦ ⟨1, zero_lt_one, fun x _ y _ _ ↦ ?_⟩⟩
    · exact (continuous_const : Continuous (fun _ : ThinVec 2 ↦
        rowVecToThin (WithLp.toLp 2 ![1, 0]) 1)).continuousOn
    · exact (continuous_const : Continuous (fun _ : ThinVec 2 ↦
        rowVecToThin (-(WithLp.toLp 2 ![1, 0])) (-1))).continuousOn
    · have hf : ∀ (r : SpatialVec 2) (t : ℝ), (WithLp.toLp 2 (r, t)).fst = r := fun _ _ ↦ rfl
      simp only [γPlus, γMinus, βPlus, βMinus, γ₀, β₀, kPlus, kMinus, lPlus, lMinus,
        rowVecToThin_apply, hf, smul_zero, mul_zero, add_zero, neg_zero, sub_self, norm_zero,
        abs_zero]
      exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  let e0 : SpatialVec 2 := WithLp.toLp 2 ![1, 0]
  have hs_eq : s = fun x : SpatialVec 2 ↦ ⟪e0, x⟫_ℝ := by
    ext x; simp [s, e0, PiLp.inner_apply, Fin.sum_univ_two]
  have hs_grad : ∀ x : SpatialVec 2, ∇ s x = e0 := fun x ↦ by
    rw [hs_eq]
    have hfd : HasFDerivAt (fun x : SpatialVec 2 ↦ ⟪e0, x⟫_ℝ)
        (InnerProductSpace.toDual ℝ (SpatialVec 2) e0) x :=
      ((innerSL ℝ e0).hasFDerivAt (x := x)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply])
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hglobW : IsGlobalEllipticWith Ω σ γ₀ s := by
    rw [isGlobalEllipticWith_iff, hs_eq]
    refine ⟨isContDiffOnClosure_of_contDiff (innerSL ℝ e0).contDiff _, fun x _ ↦
      ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩⟩
    rw [← hs_eq, hs_grad x]; dsimp only [σ]
    simp only [Matrix.transpose_one, mul_one, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.one_mulVec, LinearIsometryEquiv.norm_map, WithLp.toLp_ofLp]
    have hnorm_sq : ‖rowVecToThin e0 (-⟪e0, γ₀ x⟫_ℝ)‖ ^ 2 = 2 := by
      rw [norm_sq_rowVecToThin]
      have he0 : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [e0]
      have hγ : ⟪e0, γ₀ x⟫_ℝ = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [e0, γ₀]
      rw [he0, hγ]; norm_num
    nlinarith [norm_nonneg (rowVecToThin e0 (-⟪e0, γ₀ x⟫_ℝ))]
  have hbell : IsBoundaryElliptic hN Ω σ γ₀ := by
    rw [isBoundaryElliptic_iff]; intro x hx; refine ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩
    dsimp only [σ]
    simp only [Matrix.transpose_one, mul_one, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.one_mulVec, LinearIsometryEquiv.norm_map, WithLp.toLp_ofLp]
    have hν : ‖TauCeti.PDE.c1OutwardNormal hN Ω x‖ = 1 :=
      TauCeti.PDE.norm_c1OutwardNormal (TauCeti.PDE.isC1Domain_ball hN 0 zero_lt_one) hx
    have hsq : ‖rowVecToThin (TauCeti.PDE.c1OutwardNormal hN Ω x)
        (-⟪TauCeti.PDE.c1OutwardNormal hN Ω x, γ₀ x⟫_ℝ)‖ ^ 2 ≥ 1 := by
      rw [norm_sq_rowVecToThin, hν]
      nlinarith [sq_nonneg (-⟪TauCeti.PDE.c1OutwardNormal hN Ω x, γ₀ x⟫_ℝ)]
    nlinarith [norm_nonneg (rowVecToThin (TauCeti.PDE.c1OutwardNormal hN Ω x)
      (-⟪TauCeti.PDE.c1OutwardNormal hN Ω x, γ₀ x⟫_ℝ))]
  have hheight : IsHeightRegularity Ω gMinus gPlus := by
    rw [isHeightRegularity_iff]
    exact ⟨isContDiffOnClosure_of_contDiff contDiff_const _,
      isContDiffOnClosure_of_contDiff contDiff_const _, fun _ _ ↦ by norm_num [gMinus, gPlus]⟩
  rw [isStandingHypotheses_iff]
  exact ⟨⟨inferInstance, inferInstance, hreg, hnonneg, hext, hbdy, ⟨s, hglobW⟩, hbell, hheight⟩,
    hglobW⟩

end UnitBallWitness

end Papers.arxiv_2604_05578
