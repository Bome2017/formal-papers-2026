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

public import Papers.arxiv_2604_05578.LimitComparison
public import Papers.arxiv_2604_05578.PerronExistence
public import Papers.arxiv_2604_05578.PerturbedTestFunction

/-!
# Convergence Theorem for Thin-Domain Oblique-Dirichlet Problems (`Theorem main.thm`)

Formalizes **Theorem `main.thm`** (`\label{main.thm}`, Section 4.2, TeX L652–665 & Section 7.2,
TeX L1607–1629) of `arXiv:2604.05578`:
1. `thinBoundedSolutionSet` (`S_ε`): the collection of all bounded viscosity solutions to `(D_ε)` on
   `closure Ω_ε`.
2. `IsLimitClassicalViscositySolution`: bounded viscosity solution of `(D_0)` on `closure Ω`
   satisfying the Dirichlet boundary condition in the classical (pointwise) sense.
3. `limit_classical_uniqueness`: uniqueness of continuous classical-Dirichlet viscosity solutions to
   `(D_0)` via `limit_comparison` (`\label{comparison}`) and `LimitPointwise` (`\label{pointwise}`).
4. `convergence_of_uniform_solvability`: reduction of all three parts `(i)`, `(ii)`, and `(iii)`
   (both in quantifier form and in the exact `sSup` limit form) of `Theorem main.thm` from the
   uniform solvability and `L^∞` bound of `Proposition main.prop` via the Barles–Perthame
   half-relaxed limits `u^+` and `u^-`.

## Main declarations

* `Papers.«arxiv-2604.05578».thinBoundedSolutionSet`: collection `S_ε` of bounded viscosity
  solutions to `(D_ε)`.
* `Papers.«arxiv-2604.05578».IsLimitClassicalViscositySolution`: classical-Dirichlet viscosity
  solution predicate for `(D_0)`.
* `Papers.«arxiv-2604.05578».limit_classical_uniqueness`: uniqueness of continuous classical
  viscosity solutions to `(D_0)`.
* `Papers.«arxiv-2604.05578».convergence_of_uniform_solvability`: `Theorem main.thm`
  (`\label{main.thm}`) (i)–(iii).

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`
(`arXiv:2604.05578v1`), Section 4.2 (`\label{main.thm}`) and Section 7.2
(`Proof of Theorem \ref{main.thm}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Solution Sets `S_ε` and Classical-Boundary Limit Viscosity Solutions -/

section ConvergenceDefinitions

/-- Collection `S_ε` of all bounded viscosity solutions to `(D_ε)` on `closure Ω_ε`
(`\label{main.thm}` (iii)). -/
def thinBoundedSolutionSet {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) : Set (ThinVec N → ℝ) :=
  {v : ThinVec N → ℝ |
    IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v ∧
      ∃ M_v : ℝ, ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ M_v}

/-- Unfolding equality for `thinBoundedSolutionSet`. -/
theorem thinBoundedSolutionSet_def {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N)) (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ)
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (β : ThinVec N → ℝ) (γPlus γMinus : ThinVec N → ThinVec N)
    (βPlus βMinus : ThinVec N → ℝ) :
    thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus =
      {v : ThinVec N → ℝ |
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v ∧
          ∃ M_v : ℝ, ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ M_v} := by
  rw [thinBoundedSolutionSet]

/-- Membership characterization for `thinBoundedSolutionSet`. -/
@[simp, grind =]
theorem mem_thinBoundedSolutionSet_iff {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ} {ε : ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {v : ThinVec N → ℝ} :
    v ∈ thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus ↔
      IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v ∧
        ∃ M_v : ℝ, ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ M_v := by
  rw [thinBoundedSolutionSet]
  rfl

/-- Bounded viscosity solution of `(D_0)` on `closure Ω` satisfying the Dirichlet boundary
condition in the classical (pointwise) sense (`\label{main.thm}` (ii)). -/
def IsLimitClassicalViscositySolution {N k : ℕ} {L M : Type*} (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (β : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (u : SpatialVec N → ℝ) : Prop :=
  IsLimitClassicalViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
      u ∧
    IsLimitClassicalViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus u

/-- Unfolding equality for `IsLimitClassicalViscositySolution`. -/
theorem isLimitClassicalViscositySolution_def {N k : ℕ} {L M : Type*}
    (Ω : Set (SpatialVec N))
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c f : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (β : ThinVec N → ℝ)
    (γ₀ : SpatialVec N → SpatialVec N) (β₀ : SpatialVec N → ℝ)
    (kPlus kMinus : SpatialVec N → SpatialVec N) (lPlus lMinus : SpatialVec N → ℝ)
    (u : SpatialVec N → ℝ) :
    IsLimitClassicalViscositySolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
        u =
      (IsLimitClassicalViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
          lMinus u ∧
        IsLimitClassicalViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
          lMinus u) := by
  rw [IsLimitClassicalViscositySolution]

/-- Equivalence for `IsLimitClassicalViscositySolution`. -/
@[simp, grind =]
theorem isLimitClassicalViscositySolution_iff {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {β : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    {u : SpatialVec N → ℝ} :
    IsLimitClassicalViscositySolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
        u ↔
      IsLimitClassicalViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
          lMinus u ∧
        IsLimitClassicalViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
          lMinus u := by
  rw [IsLimitClassicalViscositySolution]

end ConvergenceDefinitions

/-! ### Section 2: Uniqueness of Classical-Boundary Viscosity Solutions to `(D_0)` -/

section LimitUniqueness

private lemma lowerSemicontinuousOn_congr {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {s : Set α} (hf : LowerSemicontinuousOn f s) (heq : EqOn g f s) :
    LowerSemicontinuousOn g s := fun x hx a ha ↦ by
  dsimp only at ha ⊢
  rw [heq hx] at ha
  have h1 := hf x hx a ha
  rw [eventually_nhdsWithin_iff] at h1 ⊢
  exact h1.mono fun y hy hy_s ↦ by rw [heq hy_s]; exact hy hy_s

private lemma isLimitClassicalViscositySupersolution_congr {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {gMinus gPlus : SpatialVec N → ℝ} {β : ThinVec N → ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    {u v : SpatialVec N → ℝ} (heq : EqOn u v (closure Ω))
    (hv : IsLimitClassicalViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus v) :
    IsLimitClassicalViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus u := by
  rw [isLimitClassicalViscositySupersolution_iff] at hv ⊢
  rw [heq.image_eq, lscEnvelope_congr heq]
  exact hv

private lemma limit_classical_le_of_continuousOn {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hstand : IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus
      γ₀ β₀ kPlus kMinus lPlus lMinus)
    {v w : SpatialVec N → ℝ} (hv_cont : ContinuousOn v (closure Ω))
    (hw_cont : ContinuousOn w (closure Ω))
    (hv_sub : IsLimitClassicalViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus v)
    (hw_sup : IsLimitClassicalViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus
      lPlus lMinus w) :
    ∀ x ∈ closure Ω, v x ≤ w x := by
  rcases isStandingHypotheses_iff.mp hstand with ⟨hL, hM, hreg, hc_nonneg, hext, hbdy, hglob, _, hh⟩
  have hC1 := (isExteriorSphereDomain_iff.mp hext).1
  obtain ⟨hv_bel, hv_abv, hv_int, hv_bdy⟩ := isLimitClassicalViscositySubsolution_iff.mp hv_sub
  obtain ⟨hw_bel, hw_abv, hw_int, hw_bdy⟩ := isLimitClassicalViscositySupersolution_iff.mp hw_sup
  have hle_env := limit_comparison hC1.isOpen hC1.isBounded hreg hc_nonneg hbdy hglob hh
    (upperSemicontinuousOn_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hv_bel hv_abv))
    (lowerSemicontinuousOn_lscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hw_bel hw_abv))
    hv_int hw_int fun x hx ↦ (hv_bdy x hx).trans (hw_bdy x hx)
  intro x hx
  have hv_eq := uscEnvelope_eqOn_of_continuousOn hv_bel hv_abv hv_cont hx
  have hw_eq := lscEnvelope_eqOn_of_continuousOn hw_bel hw_abv hw_cont hx
  linarith [hle_env x hx]

/-- Uniqueness of continuous classical-Dirichlet viscosity solutions to `(D_0)` on `closure Ω`
(`Theorem main.thm`, `\label{main.thm}` (ii), Section 7.2). -/
theorem limit_classical_uniqueness {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hstand : IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus
      γ₀ β₀ kPlus kMinus lPlus lMinus)
    {v w : SpatialVec N → ℝ} (hv_cont : ContinuousOn v (closure Ω))
    (hw_cont : ContinuousOn w (closure Ω))
    (hv_sol : IsLimitClassicalViscositySolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus v)
    (hw_sol : IsLimitClassicalViscositySolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus w) :
    EqOn v w (closure Ω) := by
  obtain ⟨hv_sub, hv_sup⟩ := isLimitClassicalViscositySolution_iff.mp hv_sol
  obtain ⟨hw_sub, hw_sup⟩ := isLimitClassicalViscositySolution_iff.mp hw_sol
  intro x hx
  exact le_antisymm
    (limit_classical_le_of_continuousOn hstand hv_cont hw_cont hv_sub hw_sup x hx)
    (limit_classical_le_of_continuousOn hstand hw_cont hv_cont hw_sub hv_sup x hx)

end LimitUniqueness

/-! ### Section 3: Half-Relaxed Limit Coincidence and Uniform Convergence Helpers -/

section UniformConvergenceHelpers

private lemma thinBoundedSolutionSet_props_of_uniform_bound {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {ε₁ C₀ : ℝ}
    (hprop : ∀ ε ∈ Ioo 0 ε₁,
      (∃ u : ThinVec N → ℝ,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u) ∧
      (∀ v : ThinVec N → ℝ,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v →
          ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ C₀)) :
    ∀ ε ∈ Ioo 0 ε₁,
      (thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus).Nonempty ∧
      ∀ v ∈ thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v ∧
          ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ C₀ := by
  intro ε hε
  obtain ⟨⟨u, hu⟩, hbound⟩ := hprop ε hε
  refine ⟨⟨u, mem_thinBoundedSolutionSet_iff.mpr ⟨hu, C₀, hbound u hu⟩⟩, fun v hv ↦ ?_⟩
  obtain ⟨hv_sol, _⟩ := mem_thinBoundedSolutionSet_iff.mp hv
  exact ⟨hv_sol, hbound v hv_sol⟩

private lemma barlesHalfLimits_eqOn_of_uniform_bound {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hstand : IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus
      γ₀ β₀ kPlus kMinus lPlus lMinus)
    {ε₁ C₀ : ℝ} (hε₁ : 0 < ε₁)
    (hS : ∀ ε ∈ Ioo 0 ε₁,
      (thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus).Nonempty ∧
      ∀ v ∈ thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v ∧
          ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ C₀) :
    let S := fun ε ↦ thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus
    let uPlus := barlesUpperHalfLimit Ω gMinus gPlus S ε₁
    let uMinus := barlesLowerHalfLimit Ω gMinus gPlus S ε₁
    EqOn uPlus uMinus (closure Ω) ∧
      ContinuousOn uPlus (closure Ω) ∧
      IsLimitClassicalViscositySolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
        lMinus uPlus := by
  intro S uPlus uMinus
  rcases isStandingHypotheses_iff.mp hstand with
    ⟨hL, hM, hreg, hc_nonneg, hext, hbdy, hglob, hbell, hh⟩
  have hlt : ∀ x ∈ closure Ω, gMinus x < gPlus x := (isHeightRegularity_iff.mp hh).2.2
  have hS_bdd : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀ :=
    fun δ hδ ↦ ⟨(hS δ hδ).1, fun v hv ↦ ((hS δ hδ).2 v hv).2⟩
  obtain ⟨huPlus_wsub, huMinus_wsup⟩ :=
    barlesHalfLimits_weakViscosity_of_isStandingHypotheses hstand hε₁ hS
  have hweak_le :=
    limit_weak_comparison hreg hc_nonneg hext hbdy hglob hbell hh huPlus_wsub huMinus_wsup
  have huPlus_usc : UpperSemicontinuousOn uPlus (closure Ω) :=
    upperSemicontinuousOn_barlesUpperHalfLimit hε₁ hlt hS_bdd
  have huMinus_lsc : LowerSemicontinuousOn uMinus (closure Ω) :=
    lowerSemicontinuousOn_barlesLowerHalfLimit hε₁ hlt hS_bdd
  have huPlus_eq_env : EqOn (uscEnvelope (closure Ω) uPlus) uPlus (closure Ω) :=
    uscEnvelope_eqOn_of_upperSemicontinuousOn
      (bddBelow_barlesUpperHalfLimit_image hε₁ hlt hS_bdd)
      (bddAbove_barlesUpperHalfLimit_image hε₁ hlt hS_bdd) huPlus_usc
  have huMinus_eq_env : EqOn (lscEnvelope (closure Ω) uMinus) uMinus (closure Ω) :=
    lscEnvelope_eqOn_of_lowerSemicontinuousOn
      (bddBelow_barlesLowerHalfLimit_image hε₁ hlt hS_bdd)
      (bddAbove_barlesLowerHalfLimit_image hε₁ hlt hS_bdd) huMinus_lsc
  have heq : EqOn uPlus uMinus (closure Ω) := fun x hx ↦ by
    have h1 := hweak_le x hx
    rw [huPlus_eq_env hx, huMinus_eq_env hx] at h1
    exact le_antisymm h1 (barlesLowerHalfLimit_le_barlesUpperHalfLimit hε₁ hlt hS_bdd hx)
  have huPlus_lsc : LowerSemicontinuousOn uPlus (closure Ω) :=
    lowerSemicontinuousOn_congr huMinus_lsc heq
  have huPlus_cont : ContinuousOn uPlus (closure Ω) :=
    continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨huPlus_lsc, huPlus_usc⟩
  have huPlus_csub := isLimitWeakViscositySubsolution_implies_classical
    hreg hc_nonneg hext hbdy hbell hh huPlus_wsub
  have huMinus_csup := isLimitWeakViscositySupersolution_implies_classical
    hreg hc_nonneg hext hbdy hbell hh huMinus_wsup
  have huPlus_csup := isLimitClassicalViscositySupersolution_congr heq huMinus_csup
  exact ⟨heq, huPlus_cont, isLimitClassicalViscositySolution_iff.mpr ⟨huPlus_csub, huPlus_csup⟩⟩

private lemma uniform_convergence_quantifier {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hstand : IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus
      γ₀ β₀ kPlus kMinus lPlus lMinus)
    {ε₁ C₀ : ℝ} (hε₁ : 0 < ε₁)
    (hS : ∀ ε ∈ Ioo 0 ε₁,
      (thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus).Nonempty ∧
      ∀ v ∈ thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v ∧
          ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ C₀)
    (heq : EqOn
      (barlesUpperHalfLimit Ω gMinus gPlus
        (thinBoundedSolutionSet Ω gMinus gPlus · σ b c f β γPlus γMinus βPlus βMinus) ε₁)
      (barlesLowerHalfLimit Ω gMinus gPlus
        (thinBoundedSolutionSet Ω gMinus gPlus · σ b c f β γPlus γMinus βPlus βMinus) ε₁)
      (closure Ω))
    (hu0_cont : ContinuousOn
      (barlesUpperHalfLimit Ω gMinus gPlus
        (thinBoundedSolutionSet Ω gMinus gPlus · σ b c f β γPlus γMinus βPlus βMinus) ε₁)
      (closure Ω)) :
    let S := fun ε ↦ thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus
    let u0 := barlesUpperHalfLimit Ω gMinus gPlus S ε₁
    ∀ η > 0, ∃ ε₂ ∈ Ioo 0 ε₁, ∀ ε ∈ Ioo 0 ε₂, ∀ u ∈ S ε,
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |u z - u0 z.fst| < η := by
  intro S u0
  rcases isStandingHypotheses_iff.mp hstand with ⟨_, _, _, _, hext, _, _, _, hh⟩
  have hbdd : Bornology.IsBounded Ω := (isExteriorSphereDomain_iff.mp hext).1.isBounded
  rcases isHeightRegularity_iff.mp hh with ⟨hgM_cd, hgP_cd, hlt⟩
  have hS_bdd : ∀ δ ∈ Ioo 0 ε₁, (S δ).Nonempty ∧ ∀ v ∈ S δ,
      ∀ z ∈ closure (thinDomain Ω gMinus gPlus δ), |v z| ≤ C₀ :=
    fun δ hδ ↦ ⟨(hS δ hδ).1, fun v hv ↦ ((hS δ hδ).2 v hv).2⟩
  by_contra! hnot
  obtain ⟨η, hη, hbad⟩ := hnot
  have hstep : ∀ n : ℕ, ∃ (ε : ℝ) (u : ThinVec N → ℝ) (z : ThinVec N),
      ε ∈ Ioo 0 (ε₁ / ((n : ℝ) + 2)) ∧ u ∈ S ε ∧
        z ∈ closure (thinDomain Ω gMinus gPlus ε) ∧ η ≤ |u z - u0 z.fst| := fun n ↦ by
    have hb_mem : ε₁ / ((n : ℝ) + 2) ∈ Ioo 0 ε₁ :=
      ⟨by positivity, div_lt_self hε₁ (by linarith)⟩
    obtain ⟨ε, hε, u, hu, z, hz, hgap⟩ := hbad (ε₁ / ((n : ℝ) + 2)) hb_mem
    exact ⟨ε, u, z, hε, hu, hz, hgap⟩
  choose ε_seq u_seq z_seq hε_n hu_n hz_n hgap_n using hstep
  have hε_lim : Tendsto ε_seq atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hε_n n).1.le) (fun n ↦ (hε_n n).2.le)
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hfst_cl : ∀ n : ℕ, (z_seq n).fst ∈ closure Ω := fun n ↦ by
    have hz := hz_n n
    rw [closure_thinDomain_eq hgM_cd.continuousOn hgP_cd.continuousOn hlt (hε_n n).1] at hz
    exact hz.1
  obtain ⟨x₀, hx₀, φ, hφ_mono, hfst_sub⟩ :=
    hbdd.isCompact_closure.tendsto_subseq hfst_cl
  have hε_sub_pos : ∀ j : ℕ, 0 < ε_seq (φ j) := fun j ↦ (hε_n (φ j)).1
  have hε_sub_lim : Tendsto (fun j ↦ ε_seq (φ j)) atTop (𝓝 0) :=
    hε_lim.comp hφ_mono.tendsto_atTop
  have hev_usc := eventually_uscEnvelope_lt_of_gt_barlesUpperHalfLimit hε₁ hlt hS_bdd
    hε_sub_pos hε_sub_lim (fun j ↦ hu_n (φ j)) (fun j ↦ hz_n (φ j)) hx₀ hfst_sub
    (a := u0 x₀ + η / 2) (by dsimp [u0]; linarith)
  have hev_lsc := eventually_lt_lscEnvelope_of_lt_barlesLowerHalfLimit hε₁ hlt hS_bdd
    hε_sub_pos hε_sub_lim (fun j ↦ hu_n (φ j)) (fun j ↦ hz_n (φ j)) hx₀ hfst_sub
    (a := u0 x₀ - η / 2) (by rw [← heq hx₀]; dsimp [u0]; linarith)
  have hu0_sub_lim : Tendsto (fun j ↦ u0 (z_seq (φ j)).fst) atTop (𝓝 (u0 x₀)) :=
    (hu0_cont.continuousWithinAt hx₀).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hfst_sub
        (.of_forall fun j ↦ hfst_cl (φ j)))
  have hev_u0 : ∀ᶠ j in atTop, |u0 (z_seq (φ j)).fst - u0 x₀| < η / 2 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hu0_sub_lim).eventually
      (Iio_mem_nhds (half_pos hη))
  obtain ⟨j, hj_usc, hj_lsc, hj_u0⟩ := (hev_usc.and (hev_lsc.and hev_u0)).exists
  have hεj_lt : ε_seq (φ j) < ε₁ :=
    (hε_n (φ j)).2.trans (div_lt_self hε₁ (by linarith))
  have huj_lb : IsLocallyBoundedOn (u_seq (φ j))
      (closure (thinDomain Ω gMinus gPlus (ε_seq (φ j)))) := by
    have hbd := fun z hz ↦ abs_le.mp
      ((hS_bdd (ε_seq (φ j)) ⟨hε_sub_pos j, hεj_lt⟩).2 _ (hu_n (φ j)) z hz)
    exact isLocallyBoundedOn_of_bddBelow_of_bddAbove
      ⟨-C₀, fun _ ⟨z, hz, h⟩ ↦ h ▸ (hbd z hz).1⟩
      ⟨C₀, fun _ ⟨z, hz, h⟩ ↦ h ▸ (hbd z hz).2⟩
  have hlo : u0 x₀ - η / 2 < u_seq (φ j) (z_seq (φ j)) :=
    hj_lsc.trans_le (lscEnvelope_le huj_lb (hz_n (φ j)))
  have hhi : u_seq (φ j) (z_seq (φ j)) < u0 x₀ + η / 2 :=
    (le_uscEnvelope huj_lb (hz_n (φ j))).trans_lt hj_usc
  have htri : |u_seq (φ j) (z_seq (φ j)) - u0 (z_seq (φ j)).fst| ≤
      |u_seq (φ j) (z_seq (φ j)) - u0 x₀| + |u0 (z_seq (φ j)).fst - u0 x₀| := by
    have := norm_sub_le_norm_sub_add_norm_sub
      (u_seq (φ j) (z_seq (φ j))) (u0 x₀) (u0 (z_seq (φ j)).fst)
    simpa only [Real.norm_eq_abs, abs_sub_comm (u0 (z_seq (φ j)).fst) (u0 x₀)] using this
  have h1 : |u_seq (φ j) (z_seq (φ j)) - u0 x₀| < η / 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith [hgap_n (φ j)]

private lemma uniform_convergence_sSup_tendsto {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {ε₁ : ℝ}
    (hS_ne : ∀ ε ∈ Ioo 0 ε₁,
      (thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus).Nonempty)
    {u0 : SpatialVec N → ℝ}
    (hunif : ∀ η > 0, ∃ ε₂ ∈ Ioo 0 ε₁, ∀ ε ∈ Ioo 0 ε₂,
      ∀ u ∈ thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus,
        ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |u z - u0 z.fst| < η) :
    Tendsto (fun ε : ℝ ↦
      sSup ((fun u : ThinVec N → ℝ ↦
        sSup ((fun z : ThinVec N ↦ |u z - u0 z.fst|) ''
          closure (thinDomain Ω gMinus gPlus ε))) ''
        thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus))
      (𝓝[>] 0) (𝓝 0) := by
  let S := fun ε ↦ thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus
  let F : ℝ → ℝ := fun ε ↦ sSup ((fun u : ThinVec N → ℝ ↦
    sSup ((fun z : ThinVec N ↦ |u z - u0 z.fst|) ''
      closure (thinDomain Ω gMinus gPlus ε))) '' S ε)
  change Tendsto F (𝓝[>] 0) (𝓝 0)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨ε₂, hε₂, hbound⟩ := hunif (η / 2) (half_pos hη)
  refine ⟨ε₂, hε₂.1, fun ε hε_pos hε_dist ↦ ?_⟩
  rw [mem_Ioi] at hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hε_pos.le] at hε_dist
  have hε_mem : ε ∈ Ioo 0 ε₂ := ⟨hε_pos, hε_dist⟩
  have hε_mem₁ : ε ∈ Ioo 0 ε₁ := ⟨hε_pos, hε_dist.trans hε₂.2⟩
  have hF_bounds : 0 ≤ F ε ∧ F ε ≤ η / 2 := by
    let K := closure (thinDomain Ω gMinus gPlus ε)
    rcases K.eq_empty_or_nonempty with hK_empty | ⟨z₀, hz₀⟩
    · have himg_eq : ((fun u : ThinVec N → ℝ ↦
          sSup ((fun z : ThinVec N ↦ |u z - u0 z.fst|) '' K)) '' S ε) = {0} := by
        ext r
        simp only [hK_empty, image_empty, Real.sSup_empty, mem_image, mem_singleton_iff]
        refine ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hr ↦ ?_⟩
        obtain ⟨u₀, hu₀⟩ := hS_ne ε hε_mem₁
        exact ⟨u₀, hu₀, hr.symm⟩
      have hF0 : F ε = 0 := by dsimp [F, K]; rw [himg_eq, csSup_singleton]
      exact ⟨hF0.ge, hF0.le.trans (half_pos hη).le⟩
    · have hinner_bounds : ∀ u ∈ S ε,
          0 ≤ sSup ((fun z : ThinVec N ↦ |u z - u0 z.fst|) '' K) ∧
            sSup ((fun z : ThinVec N ↦ |u z - u0 z.fst|) '' K) ≤ η / 2 := fun u hu ↦ by
        have hne : ((fun z : ThinVec N ↦ |u z - u0 z.fst|) '' K).Nonempty :=
          ⟨|u z₀ - u0 z₀.fst|, z₀, hz₀, rfl⟩
        have habv : BddAbove ((fun z : ThinVec N ↦ |u z - u0 z.fst|) '' K) :=
          ⟨η / 2, fun _ ⟨z, hz, h⟩ ↦ h ▸ (hbound ε hε_mem u hu z hz).le⟩
        exact ⟨(abs_nonneg _).trans (le_csSup habv ⟨z₀, hz₀, rfl⟩),
          csSup_le hne fun _ ⟨z, hz, h⟩ ↦ h ▸ (hbound ε hε_mem u hu z hz).le⟩
      obtain ⟨u₀, hu₀⟩ := hS_ne ε hε_mem₁
      have houter_ne : ((fun u : ThinVec N → ℝ ↦
          sSup ((fun z : ThinVec N ↦ |u z - u0 z.fst|) '' K)) '' S ε).Nonempty :=
        ⟨_, u₀, hu₀, rfl⟩
      have houter_abv : BddAbove ((fun u : ThinVec N → ℝ ↦
          sSup ((fun z : ThinVec N ↦ |u z - u0 z.fst|) '' K)) '' S ε) :=
        ⟨η / 2, fun _ ⟨u, hu, h⟩ ↦ h ▸ (hinner_bounds u hu).2⟩
      exact ⟨(hinner_bounds u₀ hu₀).1.trans (le_csSup houter_abv ⟨u₀, hu₀, rfl⟩),
        csSup_le houter_ne fun _ ⟨u, hu, h⟩ ↦ h ▸ (hinner_bounds u hu).2⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hF_bounds.1]
  linarith [hF_bounds.2]

end UniformConvergenceHelpers

/-! ### Section 4: Main Convergence Theorem (`Theorem main.thm`, `\label{main.thm}`) -/

section MainTheorem

/-- **Theorem `main.thm`** (`\label{main.thm}`, Section 4.2, TeX L652–665 & Section 7.2,
TeX L1607–1629): under the standing hypotheses `IsStandingHypotheses` and the uniform
solvability and `L^∞` bound of `Proposition main.prop`:
- **(i)** For every `ε ∈ (0, ε₁)`, the set `S_ε` (`thinBoundedSolutionSet`) of bounded viscosity
  solutions to `(D_ε)` on `closure Ω_ε` is nonempty.
- **(ii)** There exists a unique continuous viscosity solution `u0 ∈ C(closure Ω)` to `(D_0)`
  satisfying the Dirichlet boundary condition in the classical (pointwise) sense.
- **(iii)** Every family `u ∈ S_ε` converges uniformly on `closure Ω_ε` to `u0(x)` as `ε → 0⁺`,
  both in quantifier form and in the exact `sSup` limit form
  `lim_{ε → 0⁺} sup_{u ∈ S_ε} sup_{(x, y) ∈ closure Ω_ε} |u(x, y) - u0(x)| = 0`. -/
theorem convergence_of_uniform_solvability {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hstand : IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus
      γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hprop : ∃ ε₁ ∈ Ioo (0 : ℝ) 1, ∃ C₀ > 0, ∀ ε ∈ Ioo 0 ε₁,
      (∃ u : ThinVec N → ℝ,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus u) ∧
      (∀ v : ThinVec N → ℝ,
        IsThinViscositySolution Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus v →
          ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |v z| ≤ C₀)) :
    ∃ ε₁ ∈ Ioo (0 : ℝ) 1,
      (∀ ε ∈ Ioo 0 ε₁,
        (thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus).Nonempty) ∧
      ∃ u0 : SpatialVec N → ℝ,
        ContinuousOn u0 (closure Ω) ∧
        IsLimitClassicalViscositySolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
          lMinus u0 ∧
        (∀ w : SpatialVec N → ℝ, ContinuousOn w (closure Ω) →
          IsLimitClassicalViscositySolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
            lMinus w → EqOn w u0 (closure Ω)) ∧
        (∀ η > 0, ∃ ε₂ ∈ Ioo 0 ε₁, ∀ ε ∈ Ioo 0 ε₂,
          ∀ u ∈ thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus,
            ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |u z - u0 z.fst| < η) ∧
        Tendsto (fun ε : ℝ ↦
          sSup ((fun u : ThinVec N → ℝ ↦
            sSup ((fun z : ThinVec N ↦ |u z - u0 z.fst|) ''
              closure (thinDomain Ω gMinus gPlus ε))) ''
            thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus))
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε₁, hε₁_mem, C₀, _, hprop_ε⟩ := hprop
  have hS := thinBoundedSolutionSet_props_of_uniform_bound hprop_ε
  obtain ⟨heq, hu0_cont, hu0_sol⟩ :=
    barlesHalfLimits_eqOn_of_uniform_bound hstand hε₁_mem.1 hS
  have hunif := uniform_convergence_quantifier hstand hε₁_mem.1 hS heq hu0_cont
  have htendsto :=
    uniform_convergence_sSup_tendsto (fun ε hε ↦ (hS ε hε).1) hunif
  exact ⟨ε₁, hε₁_mem, fun ε hε ↦ (hS ε hε).1, _, hu0_cont, hu0_sol,
    fun w hw_cont hw_sol ↦ limit_classical_uniqueness hstand hw_cont hu0_cont hw_sol hu0_sol,
    hunif, htendsto⟩

/-- Unconditional **Theorem `main.thm`** (`\label{main.thm}`, Section 4.2, TeX L652–665 &
Section 7.2, TeX L1607–1629): under the standing hypotheses `IsStandingHypotheses`:
- **(i)** There exists `ε₁ ∈ (0, 1)` such that for every `ε ∈ (0, ε₁)`, the set `S_ε`
  (`thinBoundedSolutionSet`) of bounded viscosity solutions to `(D_ε)` on `closure Ω_ε` is
  nonempty.
- **(ii)** There exists a unique continuous viscosity solution `u0 ∈ C(closure Ω)` to `(D_0)`
  satisfying the Dirichlet boundary condition in the classical (pointwise) sense.
- **(iii)** Every family `u ∈ S_ε` converges uniformly on `closure Ω_ε` to `u0(x)` as `ε → 0⁺`,
  both in quantifier form and in the exact `sSup` limit form
  `lim_{ε → 0⁺} sup_{u ∈ S_ε} sup_{(x, y) ∈ closure Ω_ε} |u(x, y) - u0(x)| = 0`. -/
theorem main_thm {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)} {gMinus gPlus : SpatialVec N → ℝ}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hstand : IsStandingHypotheses hN Ω gMinus gPlus σ b c f C_F ω_F β γPlus γMinus βPlus βMinus
      γ₀ β₀ kPlus kMinus lPlus lMinus) :
    ∃ ε₁ ∈ Ioo (0 : ℝ) 1,
      (∀ ε ∈ Ioo 0 ε₁,
        (thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus).Nonempty) ∧
      ∃ u0 : SpatialVec N → ℝ,
        ContinuousOn u0 (closure Ω) ∧
        IsLimitClassicalViscositySolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
          lMinus u0 ∧
        (∀ w : SpatialVec N → ℝ, ContinuousOn w (closure Ω) →
          IsLimitClassicalViscositySolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
            lMinus w → EqOn w u0 (closure Ω)) ∧
        (∀ η > 0, ∃ ε₂ ∈ Ioo 0 ε₁, ∀ ε ∈ Ioo 0 ε₂,
          ∀ u ∈ thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus,
            ∀ z ∈ closure (thinDomain Ω gMinus gPlus ε), |u z - u0 z.fst| < η) ∧
        Tendsto (fun ε : ℝ ↦
          sSup ((fun u : ThinVec N → ℝ ↦
            sSup ((fun z : ThinVec N ↦ |u z - u0 z.fst|) ''
              closure (thinDomain Ω gMinus gPlus ε))) ''
            thinBoundedSolutionSet Ω gMinus gPlus ε σ b c f β γPlus γMinus βPlus βMinus))
          (𝓝[>] 0) (𝓝 0) :=
  convergence_of_uniform_solvability hstand (proposition_main hstand)

end MainTheorem

end Papers.arxiv_2604_05578
