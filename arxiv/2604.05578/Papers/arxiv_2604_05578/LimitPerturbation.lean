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

public import Papers.arxiv_2604_05578.LimitOperatorProperties

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# `(D_0)` Viscosity Solution Definitions and Perturbation Lemma

Formalizes the interior, weak, and classical-Dirichlet viscosity subsolution and supersolution
predicates for the limit problem `(D_0)` and proves `Lemma perturbation` (`\label{perturbation}`)
from Section 7.1 of `arXiv:2604.05578`.

## Main declarations

* `Papers.«arxiv-2604.05578».IsLimitInteriorViscositySubsolution`,
  `Papers.«arxiv-2604.05578».IsLimitInteriorViscositySupersolution`,
  `Papers.«arxiv-2604.05578».IsLimitWeakViscositySubsolution`,
  `Papers.«arxiv-2604.05578».IsLimitWeakViscositySupersolution`,
  `Papers.«arxiv-2604.05578».IsLimitClassicalViscositySubsolution`,
  `Papers.«arxiv-2604.05578».IsLimitClassicalViscositySupersolution`: viscosity predicates for
  `(D_0)`.
* `Papers.«arxiv-2604.05578».limitPerturbation_exists`: `Lemma perturbation`
  (`\label{perturbation}`) producing `ψ ∈ C^2(closure Ω)` with `ψ ≤ 0` and
  `G^0_{λμ}(x, 0, ∇ ψ x, D^2 ψ x) ≤ -1`.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`
(`arXiv:2604.05578v1`), Section 7.1 (`\label{perturbation}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

section LimitViscosityDefinitions

/-- Interior viscosity subsolution of `limitBellmanIsaacsOp ≤ 0` on `Ω`. -/
def IsLimitInteriorViscositySubsolution {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ) (v : SpatialVec N → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
    TauCeti.PDE.TouchesFromAboveOn Ω v φ x →
      limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        x (v x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0

/-- Unfolding equality for `IsLimitInteriorViscositySubsolution`. -/
theorem isLimitInteriorViscositySubsolution_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ) (v : SpatialVec N → ℝ) :
    IsLimitInteriorViscositySubsolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus v =
      (∀ x ∈ Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
        TauCeti.PDE.TouchesFromAboveOn Ω v φ x →
          limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
            x (v x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0) := by
  rw [IsLimitInteriorViscositySubsolution]

@[simp, grind =]
theorem isLimitInteriorViscositySubsolution_iff {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ} {v : SpatialVec N → ℝ} :
    IsLimitInteriorViscositySubsolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus v ↔
      ∀ x ∈ Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
        TauCeti.PDE.TouchesFromAboveOn Ω v φ x →
          limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
            x (v x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0 := by
  rw [IsLimitInteriorViscositySubsolution]

/-- Interior viscosity supersolution of `0 ≤ limitBellmanIsaacsOp` on `Ω`. -/
def IsLimitInteriorViscositySupersolution {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ) (w : SpatialVec N → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
    TauCeti.PDE.TouchesFromBelowOn Ω w φ x →
      0 ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        x (w x) (∇ φ x) (TauCeti.hessianOperator φ x)

/-- Unfolding equality for `IsLimitInteriorViscositySupersolution`. -/
theorem isLimitInteriorViscositySupersolution_def {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ : SpatialVec N → SpatialVec N)
    (β₀ : SpatialVec N → ℝ) (kPlus kMinus : SpatialVec N → SpatialVec N)
    (lPlus lMinus : SpatialVec N → ℝ) (w : SpatialVec N → ℝ) :
    IsLimitInteriorViscositySupersolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        w =
      (∀ x ∈ Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
        TauCeti.PDE.TouchesFromBelowOn Ω w φ x →
          0 ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
            x (w x) (∇ φ x) (TauCeti.hessianOperator φ x)) := by
  rw [IsLimitInteriorViscositySupersolution]

@[simp, grind =]
theorem isLimitInteriorViscositySupersolution_iff {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ} {w : SpatialVec N → ℝ} :
    IsLimitInteriorViscositySupersolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
        w ↔
      ∀ x ∈ Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
        TauCeti.PDE.TouchesFromBelowOn Ω w φ x →
          0 ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
            x (w x) (∇ φ x) (TauCeti.hessianOperator φ x) := by
  rw [IsLimitInteriorViscositySupersolution]

/-- Bounded viscosity subsolution of `(D_0)` on `closure Ω` with weak (viscosity) Dirichlet
boundary condition `min(G, u^* - β(·, 0)) ≤ 0` on `frontier Ω`. -/
def IsLimitWeakViscositySubsolution {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (β : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (u : SpatialVec N → ℝ) : Prop :=
  let uStar := uscEnvelope (closure Ω) u
  BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
    ∀ x ∈ closure Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromAboveOn (closure Ω) uStar φ x →
        limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          x (uStar x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0 ∨
        (x ∈ frontier Ω ∧ uStar x - β (rowVecToThin x 0) ≤ 0)

/-- Unfolding equality for `IsLimitWeakViscositySubsolution`. -/
theorem isLimitWeakViscositySubsolution_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (β : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (u : SpatialVec N → ℝ) :
    IsLimitWeakViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus u =
      (let uStar := uscEnvelope (closure Ω) u
      BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
        ∀ x ∈ closure Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
          TauCeti.PDE.TouchesFromAboveOn (closure Ω) uStar φ x →
            limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
              x (uStar x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0 ∨
            (x ∈ frontier Ω ∧ uStar x - β (rowVecToThin x 0) ≤ 0)) := by
  rw [IsLimitWeakViscositySubsolution]

@[simp, grind =]
theorem isLimitWeakViscositySubsolution_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {β : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    {u : SpatialVec N → ℝ} :
    IsLimitWeakViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus u ↔
      BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
        ∀ x ∈ closure Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
          TauCeti.PDE.TouchesFromAboveOn (closure Ω) (uscEnvelope (closure Ω) u) φ x →
            limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
              x (uscEnvelope (closure Ω) u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0 ∨
            (x ∈ frontier Ω ∧ uscEnvelope (closure Ω) u x - β (rowVecToThin x 0) ≤ 0) := by
  rw [IsLimitWeakViscositySubsolution]

/-- Bounded viscosity supersolution of `(D_0)` on `closure Ω` with weak (viscosity) Dirichlet
boundary condition `0 ≤ max(G, u_* - β(·, 0))` on `frontier Ω`. -/
def IsLimitWeakViscositySupersolution {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (β : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (u : SpatialVec N → ℝ) : Prop :=
  let uSub := lscEnvelope (closure Ω) u
  BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
    ∀ x ∈ closure Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
      TauCeti.PDE.TouchesFromBelowOn (closure Ω) uSub φ x →
        0 ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          x (uSub x) (∇ φ x) (TauCeti.hessianOperator φ x) ∨
        (x ∈ frontier Ω ∧ 0 ≤ uSub x - β (rowVecToThin x 0))

/-- Unfolding equality for `IsLimitWeakViscositySupersolution`. -/
theorem isLimitWeakViscositySupersolution_def {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (β : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (u : SpatialVec N → ℝ) :
    IsLimitWeakViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus u =
      (let uSub := lscEnvelope (closure Ω) u
      BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
        ∀ x ∈ closure Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
          TauCeti.PDE.TouchesFromBelowOn (closure Ω) uSub φ x →
            0 ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
              x (uSub x) (∇ φ x) (TauCeti.hessianOperator φ x) ∨
            (x ∈ frontier Ω ∧ 0 ≤ uSub x - β (rowVecToThin x 0))) := by
  rw [IsLimitWeakViscositySupersolution]

@[simp, grind =]
theorem isLimitWeakViscositySupersolution_iff {N k : ℕ} {L M : Type*} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {β : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    {u : SpatialVec N → ℝ} :
    IsLimitWeakViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus u ↔
      BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
        ∀ x ∈ closure Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ x →
          TauCeti.PDE.TouchesFromBelowOn (closure Ω) (lscEnvelope (closure Ω) u) φ x →
            0 ≤ limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
              x (lscEnvelope (closure Ω) u x) (∇ φ x) (TauCeti.hessianOperator φ x) ∨
            (x ∈ frontier Ω ∧ 0 ≤ lscEnvelope (closure Ω) u x - β (rowVecToThin x 0)) := by
  rw [IsLimitWeakViscositySupersolution]

/-- Bounded viscosity subsolution of `(D_0)` with pointwise (classical) Dirichlet condition
`u^* ≤ β(·, 0)` on `frontier Ω`. -/
def IsLimitClassicalViscositySubsolution {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (β : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (u : SpatialVec N → ℝ) : Prop :=
  let uStar := uscEnvelope (closure Ω) u
  BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
    IsLimitInteriorViscositySubsolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      uStar ∧
    ∀ x ∈ frontier Ω, uStar x ≤ β (rowVecToThin x 0)

/-- Unfolding equality for `IsLimitClassicalViscositySubsolution`. -/
theorem isLimitClassicalViscositySubsolution_def {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (β : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (u : SpatialVec N → ℝ) :
    IsLimitClassicalViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
        u =
      (let uStar := uscEnvelope (closure Ω) u
      BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
        IsLimitInteriorViscositySubsolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          uStar ∧
        ∀ x ∈ frontier Ω, uStar x ≤ β (rowVecToThin x 0)) := by
  rw [IsLimitClassicalViscositySubsolution]

@[simp, grind =]
theorem isLimitClassicalViscositySubsolution_iff {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {β : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    {u : SpatialVec N → ℝ} :
    IsLimitClassicalViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
        u ↔
      BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
        IsLimitInteriorViscositySubsolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          (uscEnvelope (closure Ω) u) ∧
        ∀ x ∈ frontier Ω, uscEnvelope (closure Ω) u x ≤ β (rowVecToThin x 0) := by
  rw [IsLimitClassicalViscositySubsolution]

/-- Bounded viscosity supersolution of `(D_0)` with pointwise (classical) Dirichlet condition
`β(·, 0) ≤ u_*` on `frontier Ω`. -/
def IsLimitClassicalViscositySupersolution {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (β : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (u : SpatialVec N → ℝ) : Prop :=
  let uSub := lscEnvelope (closure Ω) u
  BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
    IsLimitInteriorViscositySupersolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      uSub ∧
    ∀ x ∈ frontier Ω, β (rowVecToThin x 0) ≤ uSub x

/-- Unfolding equality for `IsLimitClassicalViscositySupersolution`. -/
theorem isLimitClassicalViscositySupersolution_def {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (β : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (u : SpatialVec N → ℝ) :
    IsLimitClassicalViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
        u =
      (let uSub := lscEnvelope (closure Ω) u
      BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
        IsLimitInteriorViscositySupersolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          uSub ∧
        ∀ x ∈ frontier Ω, β (rowVecToThin x 0) ≤ uSub x) := by
  rw [IsLimitClassicalViscositySupersolution]

@[simp, grind =]
theorem isLimitClassicalViscositySupersolution_iff {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {β : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    {u : SpatialVec N → ℝ} :
    IsLimitClassicalViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
        u ↔
      BddBelow (u '' closure Ω) ∧ BddAbove (u '' closure Ω) ∧
        IsLimitInteriorViscositySupersolution Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          (lscEnvelope (closure Ω) u) ∧
        ∀ x ∈ frontier Ω, β (rowVecToThin x 0) ≤ lscEnvelope (closure Ω) u x := by
  rw [IsLimitClassicalViscositySupersolution]

end LimitViscosityDefinitions

section PerturbationLemma

private lemma exists_uniform_limitGlobalElliptic {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} (hbdd : Bornology.IsBounded Ω)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {C_F : ℝ} (hCF : 0 < C_F)
    (hγ₀ : ContinuousOn γ₀ (closure Ω))
    (hσ_bdd : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F)
    (hσ_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ∀ (lam : L) (mu : M),
      ‖σ lam mu (rowVecToThin x 0) - σ lam mu (rowVecToThin x' 0)‖ ≤ C_F * ‖x - x'‖)
    (hglob : IsGlobalElliptic Ω σ γ₀) :
    ∃ s : SpatialVec N → ℝ, IsContDiffOnClosure 2 s (closure Ω) ∧
      (∀ x ∈ closure Ω, 0 ≤ s x) ∧
      ∃ c₀ > 0, ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
        c₀ ≤ ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) (∇ s x), ∇ s x⟫_ℝ := by
  obtain ⟨s₀, hs₀_cd, c₀, hc₀, hquad⟩ := isGlobalEllipticUniform_iff.mp
    ((isGlobalElliptic_iff_uniform hbdd hCF hγ₀ hσ_bdd hσ_lip).mp hglob)
  rcases (closure Ω).eq_empty_or_nonempty with hempty | _
  · exact ⟨fun _ ↦ 0, isContDiffOnClosure_of_contDiff contDiff_const _,
      fun x hx ↦ (hempty ▸ hx).elim, 1, zero_lt_one, fun x hx ↦ (hempty ▸ hx).elim⟩
  obtain ⟨U, hU, hKU, hs₀U⟩ := isContDiffOnClosure_iff.mp hs₀_cd
  obtain ⟨Ms, hMs⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn
    (hs₀U.continuousOn.mono hKU)
  let s : SpatialVec N → ℝ := fun x ↦ s₀ x + Ms
  have hs_cd : IsContDiffOnClosure 2 s (closure Ω) :=
    isContDiffOnClosure_iff.mpr ⟨U, hU, hKU, hs₀U.add contDiffOn_const⟩
  have hgrad_eq : ∀ x ∈ closure Ω, ∇ s x = ∇ s₀ x := fun x hx ↦ by
    have hdiff : DifferentiableAt ℝ s₀ x :=
      (hs₀U.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by norm_num)
    have hs_fun : s = s₀ + fun _ ↦ Ms := rfl
    rw [hs_fun, TauCeti.gradient_add hdiff (differentiableAt_const _),
      (hasGradientAt_const x Ms).gradient, add_zero]
  refine ⟨s, hs_cd, fun x hx ↦ ?_, c₀, hc₀, fun x hx lam mu ↦ ?_⟩
  · have habs : |s₀ x| ≤ Ms := Real.norm_eq_abs _ ▸ hMs x hx
    dsimp [s]; linarith [(abs_le.mp habs).1]
  · rw [hgrad_eq x hx, limitDiffMat_quad_eq]
    have h1 := hquad x hx lam mu
    dsimp only at h1 ⊢
    set S := σ lam mu (rowVecToThin x 0)
    set v := (thinSplitEquiv N).symm (rowVecToThin (∇ s₀ x) (-⟪∇ s₀ x, γ₀ x⟫_ℝ))
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    have hcomp : Matrix.toEuclideanLin (Sᵀ * S) v =
        Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, hadj, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact h1

private lemma gradient_exp_mul {N : ℕ} {s : SpatialVec N → ℝ} {x : SpatialVec N}
    (hs : DifferentiableAt ℝ s x) (α : ℝ) :
    ∇ (fun y ↦ Real.exp (α * s y)) x = (α * Real.exp (α * s x)) • ∇ s x := by
  have hcomp : HasGradientAt ((fun t : ℝ ↦ Real.exp (α * t)) ∘ s)
      ((Real.exp (α * s x) * α) • ∇ s x) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (α * t)) (Real.exp (α * s x) * α) (s x) := by
      simpa [Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp (α * s x)).comp (s x) ((hasDerivAt_id (s x)).const_mul α)
    exact hd.comp_hasGradientAt hs.hasGradientAt
  simpa [Function.comp_def, mul_comm] using hcomp.gradient

private lemma hessianOperator_exp_mul {N : ℕ} {U : Set (SpatialVec N)} (hU : IsOpen U)
    {s : SpatialVec N → ℝ} (hsU : ContDiffOn ℝ 2 s U) {x : SpatialVec N} (hxU : x ∈ U)
    (α : ℝ) (v : SpatialVec N) :
    ⟪TauCeti.hessianOperator (fun y ↦ Real.exp (α * s y)) x v, v⟫_ℝ =
      Real.exp (α * s x) *
        (α ^ 2 * ⟪∇ s x, v⟫_ℝ ^ 2 + α * ⟪TauCeti.hessianOperator s x v, v⟫_ℝ) := by
  have hev : ∇ (fun y ↦ Real.exp (α * s y)) =ᶠ[𝓝 x]
      fun y ↦ (α * Real.exp (α * s y)) • ∇ s y := by
    filter_upwards [hU.mem_nhds hxU] with y hyU
    exact gradient_exp_mul ((hsU.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by norm_num)) α
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq]
  have hs_at := hsU.contDiffAt (hU.mem_nhds hxU)
  have hd_s : HasFDerivAt s (InnerProductSpace.toDual ℝ (SpatialVec N) (∇ s x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp (hs_at.differentiableAt (by norm_num)).hasGradientAt
  have hd_exp : HasFDerivAt (fun y ↦ α * Real.exp (α * s y))
      ((α * (Real.exp (α * s x) * α)) •
        InnerProductSpace.toDual ℝ (SpatialVec N) (∇ s x)) x := by
    have h1 := (((Real.hasDerivAt_exp (α * s x)).comp (s x)
      ((hasDerivAt_id (s x)).const_mul α)).hasFDerivAt.comp x hd_s).const_mul α
    refine h1.congr_fderiv ?_
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    ring
  have hd_grad : HasFDerivAt (∇ s) (TauCeti.hessianOperator s x) x := by
    rw [← TauCeti.fderiv_gradient]
    exact ((hs_at.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsmul := hd_exp.smul hd_grad
  change HasFDerivAt (fun y ↦ (α * Real.exp (α * s y)) • ∇ s y) _ x at hsmul
  rw [hsmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]
  ring

private lemma sum_inner_grad_sq_eq_limitDiffMat {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (lam : L) (mu : M) (x p : SpatialVec N) :
    ∑ i : Fin k, ⟪p, WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)⟫_ℝ ^ 2 =
      ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) p, p⟫_ℝ := by
  rw [← limitSigma_transpose_mul_self]
  set S := limitSigma σ γ₀ lam mu x
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  have hcomp : Matrix.toEuclideanLin (Sᵀ * S) p =
      Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S p) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, hadj, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hip : ⟪p, WithLp.toLp 2 (S i)⟫_ℝ = (Matrix.toEuclideanLin S p) i := by
    rw [real_inner_comm]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
      mul_comm]
  rw [hip, Real.norm_eq_abs, sq_abs]

/-- **Lemma perturbation** (`\label{perturbation}`, TeX L1536–1568): under `IsBounded Ω`,
`IsBellmanIsaacsRegular`, `IsGlobalElliptic`, and `ContinuousOn γ₀ (closure Ω)`, there exists
`ψ ∈ C^2(closure Ω)` with `ψ ≤ 0` on `closure Ω` and
`G^0_{λμ}(x, 0, ∇ ψ x, hessianOperator ψ x) ≤ -1` for all `x ∈ closure Ω` and `(λ, μ) ∈ L × M`. -/
theorem limitPerturbation_exists {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} (hbdd : Bornology.IsBounded Ω)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {kPlus kMinus : SpatialVec N → SpatialVec N}
    (hγ₀ : ContinuousOn γ₀ (closure Ω))
    (hglob : IsGlobalElliptic Ω σ γ₀)
    (hB_sig : ∃ C_sig ≥ (0 : ℝ), ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x‖ ≤ C_sig)
    (hB_b : ∃ C_b ≥ (0 : ℝ), ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
      ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_b) :
    ∃ ψ : SpatialVec N → ℝ, IsContDiffOnClosure 2 ψ (closure Ω) ∧
      (∀ x ∈ closure Ω, ψ x ≤ 0) ∧
      ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
        limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus lam mu
          x 0 (∇ ψ x) (TauCeti.hessianOperator ψ x) ≤ -1 := by
  rcases (closure Ω).eq_empty_or_nonempty with hempty | _
  · exact ⟨fun _ ↦ 0, isContDiffOnClosure_of_contDiff contDiff_const _,
      fun x hx ↦ (hempty ▸ hx).elim, fun x hx ↦ (hempty ▸ hx).elim⟩
  obtain ⟨hCF, _, _, hbddF, hlipF⟩ := isBellmanIsaacsRegular_iff.mp hreg
  obtain ⟨C_sig, hCsig_nn, hCsig_b⟩ := hB_sig
  obtain ⟨C_b, hCb_nn, hCb_b⟩ := hB_b
  obtain ⟨s, hs_cd, hs_nn, c₀, hc₀, hquad⟩ := exists_uniform_limitGlobalElliptic hbdd hCF hγ₀
    (fun x hx lam mu ↦ (hbddF _ (mem_thinProd_zero hx) lam mu).1)
    (fun x hx x' hx' lam mu ↦ by
      simpa only [norm_rowVecToThin_zero_sub] using
        (hlipF _ (mem_thinProd_zero hx) _ (mem_thinProd_zero hx') lam mu).1) hglob
  obtain ⟨U, hU, hKU, hsU⟩ := isContDiffOnClosure_iff.mp hs_cd
  have hs_cont : ContinuousOn s (closure Ω) := hsU.continuousOn.mono hKU
  have hDs_cont : ContinuousOn (∇ s) (closure Ω) := fun x hx ↦
    ((hsU.contDiffAt (hU.mem_nhds (hKU hx))).gradient_right (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  have hHs_cont : ContinuousOn (TauCeti.hessianOperator s) (closure Ω) := fun x hx ↦
    ((hsU.contDiffAt (hU.mem_nhds (hKU hx))).contDiffAt_hessianOperator (m := 0)
      le_rfl).continuousAt.continuousWithinAt
  obtain ⟨Ms, hMs⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hs_cont
  obtain ⟨MDs, hMDs⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hDs_cont
  obtain ⟨MHs, hMHs⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hHs_cont
  let Ms_pos : ℝ := max Ms 0
  let MDs_pos : ℝ := max MDs 0
  let MHs_pos : ℝ := max MHs 0
  let B_lin : ℝ := C_sig ^ 2 * MHs_pos + C_b * MDs_pos
  let α : ℝ := max 1 ((B_lin + 1) / c₀ + 1)
  have hα_ge : 1 ≤ α := le_max_left _ _
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge
  let M_exp : ℝ := Real.exp (α * Ms_pos)
  let ψ : SpatialVec N → ℝ := fun x ↦ Real.exp (α * s x) - M_exp
  have hψ_cd : IsContDiffOnClosure 2 ψ (closure Ω) :=
    isContDiffOnClosure_iff.mpr
      ⟨U, hU, hKU, (Real.contDiff_exp.comp_contDiffOn (hsU.const_smul α)).sub contDiffOn_const⟩
  refine ⟨ψ, hψ_cd, fun x hx ↦ ?_, fun x hx lam mu ↦ ?_⟩
  · have hle : s x ≤ Ms_pos := (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ hMs x hx).trans (le_max_left _ _))
    dsimp [ψ, M_exp]
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hα_pos.le)]
  · have hgrad_ψ : ∇ ψ x = (α * Real.exp (α * s x)) • ∇ s x := by
      have hdiff : DifferentiableAt ℝ (fun y ↦ Real.exp (α * s y)) x :=
        ((Real.contDiff_exp.comp_contDiffOn (hsU.const_smul α)).contDiffAt
          (hU.mem_nhds (hKU hx))).differentiableAt (by norm_num)
      have hψ_eq : ψ = (fun y ↦ Real.exp (α * s y)) - fun _ ↦ M_exp := rfl
      rw [hψ_eq, TauCeti.gradient_sub hdiff (differentiableAt_const _),
        (hasGradientAt_const x M_exp).gradient, sub_zero]
      exact gradient_exp_mul
        ((hsU.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by norm_num)) α
    have hhess_ψ : TauCeti.hessianOperator ψ x =
        TauCeti.hessianOperator (fun y ↦ Real.exp (α * s y)) x := by
      have hev : ∇ ψ =ᶠ[𝓝 x] ∇ (fun y ↦ Real.exp (α * s y)) := by
        filter_upwards [hU.mem_nhds (hKU hx)] with y hy
        have hd : DifferentiableAt ℝ (fun w ↦ Real.exp (α * s w)) y :=
          ((Real.contDiff_exp.comp_contDiffOn (hsU.const_smul α)).contDiffAt
            (hU.mem_nhds hy)).differentiableAt (by norm_num)
        have hψ_eq : ψ = (fun w ↦ Real.exp (α * s w)) - fun _ ↦ M_exp := rfl
        rw [hψ_eq, TauCeti.gradient_sub hd (differentiableAt_const _),
          (hasGradientAt_const y M_exp).gradient, sub_zero]
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hev.fderiv_eq]
    have htr_eq : matrixTraceSpatialOp
          ((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x)
          (TauCeti.hessianOperator ψ x) =
        Real.exp (α * s x) * (α ^ 2 *
          ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) (∇ s x), ∇ s x⟫_ℝ +
          α * matrixTraceSpatialOp
            ((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x)
            (TauCeti.hessianOperator s x)) := by
      rw [hhess_ψ, matrixTraceSpatialOp_transpose_mul, matrixTraceSpatialOp_transpose_mul,
        ← sum_inner_grad_sq_eq_limitDiffMat]
      calc ∑ i : Fin k, ⟪TauCeti.hessianOperator (fun y ↦ Real.exp (α * s y)) x
              (WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)),
              WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)⟫_ℝ
          = ∑ i : Fin k, Real.exp (α * s x) * (α ^ 2 *
              ⟪∇ s x, WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)⟫_ℝ ^ 2 +
              α * ⟪TauCeti.hessianOperator s x (WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)),
                WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)⟫_ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ hessianOperator_exp_mul hU hsU (hKU hx) α _
        _ = Real.exp (α * s x) * (α ^ 2 *
              (∑ i : Fin k, ⟪∇ s x, WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)⟫_ℝ ^ 2) +
              α * (∑ i : Fin k, ⟪TauCeti.hessianOperator s x
                (WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)),
                WithLp.toLp 2 (limitSigma σ γ₀ lam mu x i)⟫_ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have htr_s : |matrixTraceSpatialOp
          ((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x)
          (TauCeti.hessianOperator s x)| ≤ C_sig ^ 2 * MHs_pos := by
      let zMat : Matrix (Fin k) (Fin N) ℝ := 0
      have h0 := abs_matrixTraceSpatialOp_transpose_mul_sub_le (limitSigma σ γ₀ lam mu x) zMat
        (TauCeti.hessianOperator s x) 0
      have htr0 : matrixTraceSpatialOp (zMatᵀ * zMat) 0 = 0 := by
        simp [zMat, matrixTraceSpatialOp_def]
      rw [htr0, sub_zero] at h0
      simp only [zMat, sub_zero, norm_zero, zero_mul, add_zero] at h0
      calc |matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x)
              (TauCeti.hessianOperator s x)|
          ≤ ‖TauCeti.hessianOperator s x‖ * ‖limitSigma σ γ₀ lam mu x‖ ^ 2 := h0
        _ ≤ MHs_pos * C_sig ^ 2 := mul_le_mul ((hMHs x hx).trans (le_max_left _ _))
            (pow_le_pow_left₀ (norm_nonneg _) (hCsig_b x hx lam mu) 2) (sq_nonneg _)
            (le_max_right _ _)
        _ = C_sig ^ 2 * MHs_pos := mul_comm _ _
    have hbp : |⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x, ∇ ψ x⟫_ℝ| ≤
        Real.exp (α * s x) * α * (C_b * MDs_pos) := by
      rw [hgrad_ψ, real_inner_smul_right, abs_mul, abs_mul, abs_of_pos hα_pos,
        abs_of_pos (Real.exp_pos _)]
      calc α * Real.exp (α * s x) *
            |⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x, ∇ s x⟫_ℝ|
          ≤ α * Real.exp (α * s x) * (C_b * MDs_pos) := by
            gcongr
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hCb_b x hx lam mu) ((hMDs x hx).trans (le_max_left _ _))
                (norm_nonneg _) hCb_nn)
        _ = Real.exp (α * s x) * α * (C_b * MDs_pos) := by ring
    have hexp_ge : 1 ≤ Real.exp (α * s x) :=
      Real.one_le_exp (mul_nonneg hα_pos.le (hs_nn x hx))
    have hα_ineq : α * B_lin + 1 ≤ α ^ 2 * c₀ := by
      have hdiv : (B_lin + 1) / c₀ ≤ α :=
        le_trans (by linarith) (le_max_right 1 ((B_lin + 1) / c₀ + 1))
      have hmul : B_lin + 1 ≤ α * c₀ := (div_le_iff₀ hc₀).mp hdiv
      calc α * B_lin + 1 ≤ α * B_lin + α * 1 := by linarith
        _ = α * (B_lin + 1) := by ring
        _ ≤ α * (α * c₀) := mul_le_mul_of_nonneg_left hmul hα_pos.le
        _ = α ^ 2 * c₀ := by ring
    have hlead : α ^ 2 * c₀ ≤
        α ^ 2 * ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) (∇ s x), ∇ s x⟫_ℝ :=
      mul_le_mul_of_nonneg_left (hquad x hx lam mu) (sq_nonneg α)
    have htr_s1 :
        -(α * matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x)
            (TauCeti.hessianOperator s x)) ≤ α * (C_sig ^ 2 * MHs_pos) := by
      have hneg := (abs_le.mp htr_s).1
      nlinarith [hα_pos]
    have hbp1 : -⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x, ∇ ψ x⟫_ℝ ≤
        Real.exp (α * s x) * α * (C_b * MDs_pos) := by
      linarith [(abs_le.mp hbp).1]
    have hcore : (1 : ℝ) ≤ Real.exp (α * s x) * (α ^ 2 *
          ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) (∇ s x), ∇ s x⟫_ℝ +
          α * matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x)
            (TauCeti.hessianOperator s x) - α * (C_b * MDs_pos)) := by
      have h1 : 1 ≤ α ^ 2 * ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) (∇ s x), ∇ s x⟫_ℝ +
          α * matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x)
            (TauCeti.hessianOperator s x) - α * (C_b * MDs_pos) := by
        dsimp [B_lin] at hα_ineq; linarith
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ Real.exp (α * s x) * (α ^ 2 *
              ⟪Matrix.toEuclideanLin (limitDiffMat σ γ₀ lam mu x) (∇ s x), ∇ s x⟫_ℝ +
              α * matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x)
                (TauCeti.hessianOperator s x) - α * (C_b * MDs_pos)) :=
            mul_le_mul hexp_ge h1 zero_le_one (Real.exp_pos _).le
    rw [limitBellmanIsaacsOpHom_def, limitBellmanIsaacsOpHomTerm_def, mul_zero, add_zero, htr_eq]
    linarith

end PerturbationLemma

end Papers.arxiv_2604_05578
