module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Birken and Niklas Kotarsky, "Dirichlet--Neumann waveform relaxation for heterogeneous heat
equations: fully discrete l^2 analysis", arXiv:2610.01475v1, https://arxiv.org/abs/2610.01475v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_01475/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev

/-!
# Fully Discrete DNWR Model Problem and Single-Step Solvability

This module formalizes the ghost-point elimination at the interface, the reduction of the
inhomogeneous fully discrete Dirichlet--Neumann waveform relaxation (DNWR) scheme to the
homogeneous error equations, and the unique solvability of the Domain 1 and Domain 2 implicit
Euler subproblems.

## Main declarations

* `Papers.arxiv_2610_01475.ghostPointValue`, `Papers.arxiv_2610_01475.ghostPointValue_def`,
  `Papers.arxiv_2610_01475.centeredImplicitEuler_ghostPointValue`,
  `Papers.arxiv_2610_01475.centeredImplicitEuler_eq_zero_iff_eq_ghostPointValue`
* `Papers.arxiv_2610_01475.IsSubproblem1StepSol`,
  `Papers.arxiv_2610_01475.IsSubproblem2StepSol`,
  `Papers.arxiv_2610_01475.IsInhomDNWRSol`, `Papers.arxiv_2610_01475.isSubproblem1StepSol_sub`,
  `Papers.arxiv_2610_01475.isSubproblem2StepSol_sub`,
  `Papers.arxiv_2610_01475.isInhomDNWRSol_sub_fixedPoint`
* `Papers.arxiv_2610_01475.existsUnique_isSubproblem1StepSol`,
  `Papers.arxiv_2610_01475.dnwrSubproblem1Step`,
  `Papers.arxiv_2610_01475.existsUnique_isSubproblem2StepSol`,
  `Papers.arxiv_2610_01475.dnwrSubproblem2Step`

## Source correspondence

* `modelProblem.tex`:
  * Ghost-point elimination (lines 69--72): `ghostPointValue`,
    `centeredImplicitEuler_ghostPointValue`.
  * Fully discrete DNWR iteration `\eqref{eq:DNWRFullyDisc}` (lines 74--85):
    `IsSubproblem1StepSol`, `IsSubproblem2StepSol`, `IsInhomDNWRSol`, `dnwrSubproblem1Step`,
    `dnwrSubproblem2Step`.
* `fullyDiscreteEstimates.tex`:
  * Reduction to homogeneous error equations (line 3): `isSubproblem1StepSol_sub`,
    `isSubproblem2StepSol_sub`, `isInhomDNWRSol_sub_fixedPoint`.
-/

@[expose] public section

namespace Papers.arxiv_2610_01475

/-! ### 1. Ghost-Point Formula and Centered Finite-Difference Stencil -/

section GhostPoint

/-- Ghost-point value `u_{m, n_m + 1}^{n+1}` obtained by enforcing the centered implicit Euler
heat-equation stencil at the interface node `i_m = n_m`. -/
noncomputable def ghostPointValue (αm lamM Δxm Δt uPrev uCurr uInner : ℝ) : ℝ :=
  (αm * Δxm ^ 2) / (lamM * Δt) * (uCurr - uPrev) + 2 * uCurr - uInner

/-- Definitional unfolding of `Papers.arxiv_2610_01475.ghostPointValue`. -/
lemma ghostPointValue_def (αm lamM Δxm Δt uPrev uCurr uInner : ℝ) :
    ghostPointValue αm lamM Δxm Δt uPrev uCurr uInner =
      (αm * Δxm ^ 2) / (lamM * Δt) * (uCurr - uPrev) + 2 * uCurr - uInner :=
  rfl

@[simp]
lemma ghostPointValue_zero (αm lamM Δxm Δt : ℝ) :
    ghostPointValue αm lamM Δxm Δt 0 0 0 = 0 := by
  simp [ghostPointValue]

/-- Substituting `ghostPointValue` into the centered implicit Euler stencil at the interface
node annihilates the residual whenever `lamM ≠ 0`, `Δxm ≠ 0`, and `Δt ≠ 0`. -/
lemma centeredImplicitEuler_ghostPointValue {αm lamM Δxm Δt : ℝ}
    (hlam : lamM ≠ 0) (hΔx : Δxm ≠ 0) (hΔt : Δt ≠ 0) (uPrev uCurr uInner : ℝ) :
    αm * (uCurr - uPrev) / Δt -
      (lamM / Δxm ^ 2) *
        (ghostPointValue αm lamM Δxm Δt uPrev uCurr uInner - 2 * uCurr + uInner) = 0 := by
  rw [ghostPointValue_def]; field_simp; ring

/-- The centered implicit Euler stencil at the interface node vanishes if and only if the ghost
node equals `ghostPointValue` whenever `lamM ≠ 0`, `Δxm ≠ 0`, and `Δt ≠ 0`. -/
lemma centeredImplicitEuler_eq_zero_iff_eq_ghostPointValue {αm lamM Δxm Δt : ℝ}
    (hlam : lamM ≠ 0) (hΔx : Δxm ≠ 0) (hΔt : Δt ≠ 0) (uPrev uCurr uInner uGhost : ℝ) :
    αm * (uCurr - uPrev) / Δt - (lamM / Δxm ^ 2) * (uGhost - 2 * uCurr + uInner) = 0 ↔
      uGhost = ghostPointValue αm lamM Δxm Δt uPrev uCurr uInner := by
  constructor
  · intro hEq
    have hDiff : (lamM / Δxm ^ 2) *
        (uGhost - ghostPointValue αm lamM Δxm Δt uPrev uCurr uInner) = 0 := by
      have hG := centeredImplicitEuler_ghostPointValue (αm := αm) hlam hΔx hΔt uPrev uCurr uInner
      linarith
    have hCoef : lamM / Δxm ^ 2 ≠ 0 := div_ne_zero hlam (pow_ne_zero 2 hΔx)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left hCoef)
  · intro hEq; rw [hEq]; exact centeredImplicitEuler_ghostPointValue hlam hΔx hΔt uPrev uCurr uInner

end GhostPoint

/-! ### 2. Inhomogeneous vs. Homogeneous Error Reduction -/

section ErrorReduction

/-- Predicate characterizing a single implicit Euler step `uCurr` on Domain 1 with `n₁` spatial
intervals, previous time level `uPrev`, interior forcing `f₁`, outer Dirichlet value `gL` at index
`0`, and interface Dirichlet value `hCurr` at index `n₁`. -/
def IsSubproblem1StepSol (α₁ lam₁ Δx₁ Δt : ℝ) (n₁ : ℕ)
    (uPrev : Fin (n₁ + 2) → ℝ) (f₁ : Fin (n₁ + 2) → ℝ)
    (gL hCurr : ℝ) (uCurr : Fin (n₁ + 2) → ℝ) : Prop :=
  uCurr 0 = gL ∧
  uCurr ⟨n₁, by omega⟩ = hCurr ∧
  ∀ i : ℕ, (hi : 1 ≤ i ∧ i ≤ n₁) →
    α₁ * (uCurr ⟨i, by omega⟩ - uPrev ⟨i, by omega⟩) / Δt -
      (lam₁ / Δx₁ ^ 2) *
        (uCurr ⟨i + 1, by omega⟩ - 2 * uCurr ⟨i, by omega⟩ + uCurr ⟨i - 1, by omega⟩) =
      f₁ ⟨i, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2610_01475.IsSubproblem1StepSol`. -/
lemma isSubproblem1StepSol_def (α₁ lam₁ Δx₁ Δt : ℝ) (n₁ : ℕ)
    (uPrev : Fin (n₁ + 2) → ℝ) (f₁ : Fin (n₁ + 2) → ℝ)
    (gL hCurr : ℝ) (uCurr : Fin (n₁ + 2) → ℝ) :
    IsSubproblem1StepSol α₁ lam₁ Δx₁ Δt n₁ uPrev f₁ gL hCurr uCurr ↔
      (uCurr 0 = gL ∧ uCurr ⟨n₁, by omega⟩ = hCurr ∧
      ∀ i : ℕ, (hi : 1 ≤ i ∧ i ≤ n₁) →
        α₁ * (uCurr ⟨i, by omega⟩ - uPrev ⟨i, by omega⟩) / Δt -
          (lam₁ / Δx₁ ^ 2) *
            (uCurr ⟨i + 1, by omega⟩ - 2 * uCurr ⟨i, by omega⟩ + uCurr ⟨i - 1, by omega⟩) =
          f₁ ⟨i, by omega⟩) :=
  Iff.rfl

/-- Predicate characterizing a single implicit Euler step `vCurr` on Domain 2 with `n₂` spatial
intervals, previous time level `uPrev`, interior forcing `f₂`, outer Dirichlet value `gR` at index
`0`, and interface flux right-hand side `fluxRHS`. -/
def IsSubproblem2StepSol (α₂ lam₂ Δx₂ Δt : ℝ) (n₂ : ℕ)
    (uPrev : Fin (n₂ + 2) → ℝ) (f₂ : Fin (n₂ + 2) → ℝ)
    (gR fluxRHS : ℝ) (vCurr : Fin (n₂ + 2) → ℝ) : Prop :=
  vCurr 0 = gR ∧
  (∀ i : ℕ, (hi : 1 ≤ i ∧ i ≤ n₂) →
    α₂ * (vCurr ⟨i, by omega⟩ - uPrev ⟨i, by omega⟩) / Δt -
      (lam₂ / Δx₂ ^ 2) *
        (vCurr ⟨i + 1, by omega⟩ - 2 * vCurr ⟨i, by omega⟩ + vCurr ⟨i - 1, by omega⟩) =
      f₂ ⟨i, by omega⟩) ∧
  lam₂ * (vCurr ⟨n₂ + 1, by omega⟩ - vCurr ⟨n₂ - 1, by omega⟩) / (2 * Δx₂) + fluxRHS = 0

/-- Definitional unfolding of `Papers.arxiv_2610_01475.IsSubproblem2StepSol`. -/
lemma isSubproblem2StepSol_def (α₂ lam₂ Δx₂ Δt : ℝ) (n₂ : ℕ)
    (uPrev : Fin (n₂ + 2) → ℝ) (f₂ : Fin (n₂ + 2) → ℝ)
    (gR fluxRHS : ℝ) (vCurr : Fin (n₂ + 2) → ℝ) :
    IsSubproblem2StepSol α₂ lam₂ Δx₂ Δt n₂ uPrev f₂ gR fluxRHS vCurr ↔
      (vCurr 0 = gR ∧
      (∀ i : ℕ, (hi : 1 ≤ i ∧ i ≤ n₂) →
        α₂ * (vCurr ⟨i, by omega⟩ - uPrev ⟨i, by omega⟩) / Δt -
          (lam₂ / Δx₂ ^ 2) *
            (vCurr ⟨i + 1, by omega⟩ - 2 * vCurr ⟨i, by omega⟩ + vCurr ⟨i - 1, by omega⟩) =
          f₂ ⟨i, by omega⟩) ∧
      lam₂ * (vCurr ⟨n₂ + 1, by omega⟩ - vCurr ⟨n₂ - 1, by omega⟩) / (2 * Δx₂) + fluxRHS = 0) :=
  Iff.rfl

/-- Subtracting two solutions of Domain 1 with identical forcing and outer Dirichlet data yields a
solution of the homogeneous Domain 1 error equation. -/
lemma isSubproblem1StepSol_sub {α₁ lam₁ Δx₁ Δt : ℝ} {n₁ : ℕ}
    {uPrev uStarPrev f₁ uCurr uStarCurr : Fin (n₁ + 2) → ℝ} {gL hCurr hStar : ℝ}
    (hu : IsSubproblem1StepSol α₁ lam₁ Δx₁ Δt n₁ uPrev f₁ gL hCurr uCurr)
    (huStar : IsSubproblem1StepSol α₁ lam₁ Δx₁ Δt n₁ uStarPrev f₁ gL hStar uStarCurr) :
    IsSubproblem1StepSol α₁ lam₁ Δx₁ Δt n₁ (uPrev - uStarPrev) 0 0 (hCurr - hStar)
      (uCurr - uStarCurr) := by
  refine ⟨by simp [hu.1, huStar.1], by simp [hu.2.1, huStar.2.1], ?_⟩
  intro i hi
  have h1 := hu.2.2 i hi; have h2 := huStar.2.2 i hi
  simp only [Pi.sub_apply, Pi.zero_apply]; linear_combination h1 - h2

/-- Subtracting two solutions of Domain 2 with identical forcing and outer Dirichlet data yields a
solution of the homogeneous Domain 2 error equation. -/
lemma isSubproblem2StepSol_sub {α₂ lam₂ Δx₂ Δt : ℝ} {n₂ : ℕ}
    {vPrev vStarPrev f₂ vCurr vStarCurr : Fin (n₂ + 2) → ℝ} {gR fluxRHS fluxStarRHS : ℝ}
    (hv : IsSubproblem2StepSol α₂ lam₂ Δx₂ Δt n₂ vPrev f₂ gR fluxRHS vCurr)
    (hvStar : IsSubproblem2StepSol α₂ lam₂ Δx₂ Δt n₂ vStarPrev f₂ gR fluxStarRHS vStarCurr) :
    IsSubproblem2StepSol α₂ lam₂ Δx₂ Δt n₂ (vPrev - vStarPrev) 0 0 (fluxRHS - fluxStarRHS)
      (vCurr - vStarCurr) := by
  refine ⟨by simp [hv.1, hvStar.1], ?_, ?_⟩
  · intro i hi
    have h1 := hv.2.1 i hi; have h2 := hvStar.2.1 i hi
    simp only [Pi.sub_apply, Pi.zero_apply]; linear_combination h1 - h2
  · have h1 := hv.2.2; have h2 := hvStar.2.2
    simp only [Pi.sub_apply]; linear_combination h1 - h2

/-- Predicate stating that `(u₁, u₂)` over `N + 1` time levels `0, ..., N` is the coupled
inhomogeneous DNWR step update from interface waveform `hCurr` to `hNext`, with initial values
`u₁₀, u₂₀`, forcing `f₁, f₂`, and outer Dirichlet data `gL, gR`. -/
def IsInhomDNWRSol (α₁ α₂ lam₁ lam₂ Δx₁ Δx₂ Δt θ : ℝ) (n₁ n₂ N : ℕ)
    (u₁₀ : Fin (n₁ + 2) → ℝ) (u₂₀ : Fin (n₂ + 2) → ℝ)
    (f₁ : Fin N → Fin (n₁ + 2) → ℝ) (f₂ : Fin N → Fin (n₂ + 2) → ℝ)
    (gL gR hCurr hNext : Fin N → ℝ)
    (u₁ : Fin (N + 1) → Fin (n₁ + 2) → ℝ)
    (u₂ : Fin (N + 1) → Fin (n₂ + 2) → ℝ) : Prop :=
  u₁ 0 = u₁₀ ∧ u₂ 0 = u₂₀ ∧
  ∀ m : Fin N,
    IsSubproblem1StepSol α₁ lam₁ Δx₁ Δt n₁ (u₁ m.castSucc) (f₁ m) (gL m) (hCurr m) (u₁ m.succ) ∧
    IsSubproblem2StepSol α₂ lam₂ Δx₂ Δt n₂ (u₂ m.castSucc) (f₂ m) (gR m)
      (lam₁ * (u₁ m.succ ⟨n₁ + 1, by omega⟩ - u₁ m.succ ⟨n₁ - 1, by omega⟩) / (2 * Δx₁))
      (u₂ m.succ) ∧
    hNext m = (1 - θ) * hCurr m + θ * u₂ m.succ ⟨n₂, by omega⟩

/-- Subtracting a fixed point `(u₁*, u₂*, h*)` of the inhomogeneous discrete system from an
iterate `(u₁, u₂, hCurr, hNext)` with identical forcing, outer boundary data, and initial
conditions produces a solution of the homogeneous error system (`f₁ = 0`, `f₂ = 0`, `gL = 0`,
`gR = 0`, `u₁₀ = 0`, `u₂₀ = 0`). -/
lemma isInhomDNWRSol_sub_fixedPoint
    {α₁ α₂ lam₁ lam₂ Δx₁ Δx₂ Δt θ : ℝ} {n₁ n₂ N : ℕ}
    {u₁₀ : Fin (n₁ + 2) → ℝ} {u₂₀ : Fin (n₂ + 2) → ℝ}
    {f₁ : Fin N → Fin (n₁ + 2) → ℝ} {f₂ : Fin N → Fin (n₂ + 2) → ℝ}
    {gL gR hCurr hNext hStar : Fin N → ℝ}
    {u₁ u₁Star : Fin (N + 1) → Fin (n₁ + 2) → ℝ}
    {u₂ u₂Star : Fin (N + 1) → Fin (n₂ + 2) → ℝ}
    (hIter : IsInhomDNWRSol α₁ α₂ lam₁ lam₂ Δx₁ Δx₂ Δt θ n₁ n₂ N
      u₁₀ u₂₀ f₁ f₂ gL gR hCurr hNext u₁ u₂)
    (hFixed : IsInhomDNWRSol α₁ α₂ lam₁ lam₂ Δx₁ Δx₂ Δt θ n₁ n₂ N
      u₁₀ u₂₀ f₁ f₂ gL gR hStar hStar u₁Star u₂Star) :
    IsInhomDNWRSol α₁ α₂ lam₁ lam₂ Δx₁ Δx₂ Δt θ n₁ n₂ N
      0 0 0 0 0 0 (hCurr - hStar) (hNext - hStar) (u₁ - u₁Star) (u₂ - u₂Star) := by
  refine ⟨by simp [hIter.1, hFixed.1], by simp [hIter.2.1, hFixed.2.1], ?_⟩
  intro m
  have hm1 := hIter.2.2 m; have hm2 := hFixed.2.2 m
  refine ⟨isSubproblem1StepSol_sub hm1.1 hm2.1, ?_, ?_⟩
  · have hsub := isSubproblem2StepSol_sub hm1.2.1 hm2.2.1
    convert hsub using 2; simp only [Pi.sub_apply]; ring
  · simp only [Pi.sub_apply]; linear_combination hm1.2.2 - hm2.2.2

end ErrorReduction

/-! ### 3. Unique Solvability of Domain 1 and Domain 2 Implicit Euler Steps -/

section SubproblemSolvability

private lemma stencil_div_eq {α lam Δx Δt wPrev wCurr wNext : ℝ}
    (hlam : 0 < lam) (hΔx : 0 < Δx) (hΔt : 0 < Δt)
    (hEq : α * wCurr / Δt - (lam / Δx ^ 2) * (wNext - 2 * wCurr + wPrev) = 0) :
    (2 + α * Δx ^ 2 / (lam * Δt)) * wCurr = wNext + wPrev := by
  have hDiv := congr_arg (· / (lam / Δx ^ 2)) hEq
  field_simp [hlam.ne', hΔx.ne', hΔt.ne'] at hDiv ⊢
  linarith

private lemma abs_max_bound {c a b m : ℝ} (hc : 0 < c) (hEq : (2 + c) * a = b + m)
    (hb : |b| ≤ |a|) (hm : |m| ≤ |a|) : |a| = 0 := by
  by_contra hne
  have haPos : 0 < |a| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
  have hcPos : 0 < 2 + c := by linarith
  have hLe : (2 + c) * |a| ≤ 2 * |a| := by
    calc
      (2 + c) * |a| = |(2 + c) * a| := by rw [abs_mul, abs_of_pos hcPos]
      _ = |b + m| := by rw [hEq]
      _ ≤ |b| + |m| := abs_add_le _ _
      _ ≤ |a| + |a| := add_le_add hb hm
      _ = 2 * |a| := by ring
  nlinarith

private def extendSub1Interior (n₁ : ℕ) (y : Fin (n₁ - 1) → ℝ) : Fin (n₁ + 1) → ℝ :=
  fun i ↦ if h1 : 1 ≤ i.1 ∧ i.1 ≤ n₁ - 1 then y ⟨i.1 - 1, by omega⟩ else 0

private lemma extendSub1Interior_zero (n₁ : ℕ) (y : Fin (n₁ - 1) → ℝ) :
    extendSub1Interior n₁ y 0 = 0 := by simp [extendSub1Interior]

private lemma extendSub1Interior_last (n₁ : ℕ) (y : Fin (n₁ - 1) → ℝ) :
    extendSub1Interior n₁ y ⟨n₁, by omega⟩ = 0 := by
  simp [extendSub1Interior, show ¬ (1 ≤ n₁ ∧ n₁ ≤ n₁ - 1) by omega]

private noncomputable def sub1InteriorMap (α₁ lam₁ Δx₁ Δt : ℝ) (n₁ : ℕ) :
    (Fin (n₁ - 1) → ℝ) →ₗ[ℝ] (Fin (n₁ - 1) → ℝ) where
  toFun y j :=
    let w := extendSub1Interior n₁ y
    α₁ * w ⟨j.1 + 1, by omega⟩ / Δt -
      (lam₁ / Δx₁ ^ 2) *
        (w ⟨j.1 + 2, by omega⟩ - 2 * w ⟨j.1 + 1, by omega⟩ + w ⟨j.1, by omega⟩)
  map_add' y₁ y₂ := by ext j; simp only [extendSub1Interior, Pi.add_apply]; split_ifs <;> ring
  map_smul' c y := by
    ext j; simp only [extendSub1Interior, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma sub1InteriorMap_injective {α₁ lam₁ Δx₁ Δt : ℝ} {n₁ : ℕ}
    (hα : 0 < α₁) (hlam : 0 < lam₁) (hΔx : 0 < Δx₁) (hΔt : 0 < Δt) :
    Function.Injective (sub1InteriorMap α₁ lam₁ Δx₁ Δt n₁) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  let w := extendSub1Interior n₁ y
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin (n₁ + 1) ↦ |w i|) Finset.univ_nonempty
  have hMaxZero : |w i₀| = 0 := by
    by_contra hne
    have hMaxPos : 0 < |w i₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have h0 : i₀.1 ≠ 0 := by
      intro hz
      have hEq0 : i₀ = 0 := Fin.ext hz
      have hw0 : w i₀ = 0 := by rw [hEq0]; exact extendSub1Interior_zero n₁ y
      rw [hw0, abs_zero] at hMaxPos; exact lt_irrefl 0 hMaxPos
    have hn : i₀.1 ≠ n₁ := by
      intro hnz
      have hEqN : i₀ = ⟨n₁, by omega⟩ := Fin.ext hnz
      have hwn : w i₀ = 0 := by rw [hEqN]; exact extendSub1Interior_last n₁ y
      rw [hwn, abs_zero] at hMaxPos; exact lt_irrefl 0 hMaxPos
    have h0lt : 0 < i₀.1 := Nat.pos_of_ne_zero h0
    have hltN : i₀.1 < n₁ := lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.2) hn
    have hEq := congr_fun hy ⟨i₀.1 - 1, by omega⟩
    have hIdx1 : (⟨i₀.1 - 1 + 1, by omega⟩ : Fin (n₁ + 1)) = i₀ :=
      Fin.ext (Nat.sub_add_cancel h0lt)
    have hIdx2 : (⟨i₀.1 - 1 + 2, by omega⟩ : Fin (n₁ + 1)) = ⟨i₀.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hEq' : α₁ * w i₀ / Δt -
        (lam₁ / Δx₁ ^ 2) * (w ⟨i₀.1 + 1, by omega⟩ - 2 * w i₀ + w ⟨i₀.1 - 1, by omega⟩) = 0 := by
      simpa [sub1InteriorMap, w, hIdx1, hIdx2] using hEq
    exact hne (abs_max_bound (by positivity) (stencil_div_eq hlam hΔx hΔt hEq')
      (hi₀ ⟨i₀.1 + 1, by omega⟩ (Finset.mem_univ _))
      (hi₀ ⟨i₀.1 - 1, by omega⟩ (Finset.mem_univ _)))
  ext j
  have hj := hi₀ ⟨j.1 + 1, by omega⟩ (Finset.mem_univ _)
  rw [hMaxZero] at hj
  have hw0 : w ⟨j.1 + 1, by omega⟩ = 0 := abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
  simpa [w, extendSub1Interior, show 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n₁ - 1 by omega] using hw0

/-- Existence and uniqueness of a solution to the homogeneous Domain 1 implicit Euler step
given previous time level `uPrev` and interface Dirichlet value `hCurr`. -/
theorem existsUnique_isSubproblem1StepSol {α₁ lam₁ Δx₁ Δt : ℝ} {n₁ : ℕ}
    (hα : 0 < α₁) (hlam : 0 < lam₁) (hΔx : 0 < Δx₁) (hΔt : 0 < Δt) (hn : 0 < n₁)
    (uPrev : Fin (n₁ + 2) → ℝ) (hCurr : ℝ) :
    ∃! u : Fin (n₁ + 2) → ℝ, IsSubproblem1StepSol α₁ lam₁ Δx₁ Δt n₁ uPrev 0 0 hCurr u := by
  have hSurj : Function.Surjective (sub1InteriorMap α₁ lam₁ Δx₁ Δt n₁) :=
    LinearMap.injective_iff_surjective.mp (sub1InteriorMap_injective hα hlam hΔx hΔt)
  let rhs : Fin (n₁ - 1) → ℝ := fun j ↦
    α₁ * uPrev ⟨j.1 + 1, by omega⟩ / Δt +
      if j.1 + 1 = n₁ - 1 then (lam₁ / Δx₁ ^ 2) * hCurr else 0
  obtain ⟨y, hy⟩ := hSurj rhs
  let w : Fin (n₁ + 1) → ℝ := fun i ↦ if i.1 = n₁ then hCurr else extendSub1Interior n₁ y i
  let uInner : ℝ := if h1 : 1 < n₁ then y ⟨n₁ - 2, by omega⟩ else 0
  let u : Fin (n₁ + 2) → ℝ := fun i ↦
    if h : i.1 ≤ n₁ then w ⟨i.1, by omega⟩
    else ghostPointValue α₁ lam₁ Δx₁ Δt (uPrev ⟨n₁, by omega⟩) hCurr uInner
  have huSol : IsSubproblem1StepSol α₁ lam₁ Δx₁ Δt n₁ uPrev 0 0 hCurr u := by
    refine ⟨by simp [u, w, extendSub1Interior, Nat.ne_of_lt hn], by simp [u, w], ?_⟩
    intro i hi
    rcases eq_or_lt_of_le hi.2 with rfl | hlt
    · have hIdxPrev : u ⟨i - 1, by omega⟩ = uInner := by
        by_cases h1 : 1 < i
        · have hIdxY : (⟨i - 1 - 1, by omega⟩ : Fin (i - 1)) = ⟨i - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp [u, w, extendSub1Interior, uInner, h1, show i - 1 ≠ i by omega,
            show 1 ≤ i - 1 ∧ i - 1 ≤ i - 1 by omega, hIdxY]
        · have hn1 : i = 1 := by omega
          simp [u, w, extendSub1Interior, uInner, hn1]
      have hIdxCurr : u ⟨i, by omega⟩ = hCurr := by simp [u, w]
      have hIdxNext : u ⟨i + 1, by omega⟩ =
          ghostPointValue α₁ lam₁ Δx₁ Δt (uPrev ⟨i, by omega⟩) hCurr uInner := by simp [u]
      rw [hIdxPrev, hIdxCurr, hIdxNext]
      simpa using centeredImplicitEuler_ghostPointValue hlam.ne' hΔx.ne' hΔt.ne'
        (uPrev ⟨i, by omega⟩) hCurr uInner
    · have hjRange : i - 1 < n₁ - 1 := by omega
      have hRow := congr_fun hy ⟨i - 1, hjRange⟩
      have huCurrIdx : u ⟨i, by omega⟩ = extendSub1Interior n₁ y ⟨i, by omega⟩ := by
        simp [u, w, show i ≤ n₁ by omega, hlt.ne]
      have huPrevNode : u ⟨i - 1, by omega⟩ = extendSub1Interior n₁ y ⟨i - 1, by omega⟩ := by
        simp [u, w, show i - 1 ≤ n₁ by omega, show i - 1 ≠ n₁ by omega]
      have huNextNode : u ⟨i + 1, by omega⟩ =
          extendSub1Interior n₁ y ⟨i + 1, by omega⟩ + if i = n₁ - 1 then hCurr else 0 := by
        by_cases hEdge : i + 1 = n₁
        · have hEdge' : i = n₁ - 1 := by omega
          have hwEq : w ⟨i + 1, by omega⟩ = hCurr := by simp [w, hEdge]
          have he0 : extendSub1Interior n₁ y ⟨i + 1, by omega⟩ = 0 := by
            rw [show (⟨i + 1, by omega⟩ : Fin (n₁ + 1)) = ⟨n₁, by omega⟩ from Fin.ext hEdge]
            exact extendSub1Interior_last n₁ y
          have huEq : u ⟨i + 1, by omega⟩ = w ⟨i + 1, by omega⟩ := by
            simp [u, show i + 1 ≤ n₁ by omega]
          rw [huEq, hwEq, he0]
          simp [hEdge']
        · have hEdge' : i ≠ n₁ - 1 := by omega
          simp [u, w, hEdge, hEdge', show i + 1 ≤ n₁ by omega]
      have hIdx1 : (⟨i - 1 + 1, by omega⟩ : Fin (n₁ + 1)) = ⟨i, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hIdx2 : (⟨i - 1 + 2, by omega⟩ : Fin (n₁ + 1)) = ⟨i + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hL : (sub1InteriorMap α₁ lam₁ Δx₁ Δt n₁ y) ⟨i - 1, hjRange⟩ =
          α₁ * extendSub1Interior n₁ y ⟨i, by omega⟩ / Δt -
            (lam₁ / Δx₁ ^ 2) *
              (extendSub1Interior n₁ y ⟨i + 1, by omega⟩ -
                2 * extendSub1Interior n₁ y ⟨i, by omega⟩ +
                extendSub1Interior n₁ y ⟨i - 1, by omega⟩) := by
        simp [sub1InteriorMap, hIdx1, hIdx2]
      have hIdxU : (⟨i - 1 + 1, by omega⟩ : Fin (n₁ + 2)) = ⟨i, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hR : rhs ⟨i - 1, hjRange⟩ =
          α₁ * uPrev ⟨i - 1 + 1, by omega⟩ / Δt +
            if i = n₁ - 1 then (lam₁ / Δx₁ ^ 2) * hCurr else 0 := by
        simp [rhs, show i - 1 + 1 = i by omega]
      rw [hL, hR, hIdxU] at hRow
      rw [huCurrIdx, huPrevNode, huNextNode]
      simp only [Pi.zero_apply]
      by_cases hEdge' : i = n₁ - 1
      · simp only [hEdge', ↓reduceIte] at hRow ⊢
        linear_combination hRow
      · simp only [hEdge', ↓reduceIte] at hRow ⊢
        linear_combination hRow
  refine ⟨u, huSol, ?_⟩
  intro u' hu'
  have hDiff := isSubproblem1StepSol_sub hu' huSol
  let yDiff : Fin (n₁ - 1) → ℝ := fun j ↦ (u' - u) ⟨j.1 + 1, by omega⟩
  have hExt : ∀ i : Fin (n₁ + 1), (u' - u) ⟨i.1, by omega⟩ = extendSub1Interior n₁ yDiff i := by
    intro i
    by_cases h1 : 1 ≤ i.1 ∧ i.1 ≤ n₁ - 1
    · simp [extendSub1Interior, yDiff, h1]
    · rcases (by omega : i.1 = 0 ∨ i.1 = n₁) with h0 | hn_eq
      · simp [extendSub1Interior, h1, show (⟨i.1, by omega⟩ : Fin (n₁ + 2)) = 0 from Fin.ext h0,
          hDiff.1]
      · simp [extendSub1Interior, h1,
          show (⟨i.1, by omega⟩ : Fin (n₁ + 2)) = ⟨n₁, by omega⟩ from Fin.ext hn_eq, hDiff.2.1]
  have hMap0 : sub1InteriorMap α₁ lam₁ Δx₁ Δt n₁ yDiff = 0 := by
    ext j
    have hEq := hDiff.2.2 (j.1 + 1) ⟨by omega, by omega⟩
    have h0 := hExt ⟨j.1, by omega⟩; have h1 := hExt ⟨j.1 + 1, by omega⟩
    have h2 := hExt ⟨j.1 + 2, by omega⟩
    have hIdx0 : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n₁ + 2)) = ⟨j.1, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel j.1 1)
    rw [hIdx0] at hEq
    simp only [Pi.zero_apply] at hEq ⊢
    simpa [sub1InteriorMap, ← h0, ← h1, ← h2] using hEq
  have hy0 : yDiff = 0 :=
    (injective_iff_map_eq_zero _).mp (sub1InteriorMap_injective hα hlam hΔx hΔt) yDiff hMap0
  have hLe : ∀ i : ℕ, (hi : i ≤ n₁) → u' ⟨i, by omega⟩ = u ⟨i, by omega⟩ := by
    intro i hi
    have hExt_i := hExt ⟨i, by omega⟩
    have hExt0 : extendSub1Interior n₁ yDiff ⟨i, by omega⟩ = 0 := by
      simp [extendSub1Interior, hy0]
    rw [hExt0] at hExt_i
    exact sub_eq_zero.mp hExt_i
  ext i
  by_cases hi : i.1 ≤ n₁
  · exact hLe i.1 hi
  · have hiEq : i.1 = n₁ + 1 := by omega
    rw [show i = ⟨n₁ + 1, by omega⟩ from Fin.ext hiEq]
    have hLast' :=
      (centeredImplicitEuler_eq_zero_iff_eq_ghostPointValue hlam.ne' hΔx.ne' hΔt.ne'
        (uPrev ⟨n₁, by omega⟩) (u' ⟨n₁, by omega⟩) (u' ⟨n₁ - 1, by omega⟩)
        (u' ⟨n₁ + 1, by omega⟩)).mp (by simpa using hu'.2.2 n₁ ⟨hn, le_rfl⟩)
    have hLast :=
      (centeredImplicitEuler_eq_zero_iff_eq_ghostPointValue hlam.ne' hΔx.ne' hΔt.ne'
        (uPrev ⟨n₁, by omega⟩) (u ⟨n₁, by omega⟩) (u ⟨n₁ - 1, by omega⟩)
        (u ⟨n₁ + 1, by omega⟩)).mp (by simpa using huSol.2.2 n₁ ⟨hn, le_rfl⟩)
    rw [hLast', hLast, hLe n₁ le_rfl, hLe (n₁ - 1) (by omega)]

/-- Canonical unique solution of the homogeneous Domain 1 implicit Euler step when
`0 < α₁`, `0 < lam₁`, `0 < Δx₁`, `0 < Δt`, and `0 < n₁`, and `0` otherwise. -/
noncomputable def dnwrSubproblem1Step (α₁ lam₁ Δx₁ Δt : ℝ) (n₁ : ℕ)
    (uPrev : Fin (n₁ + 2) → ℝ) (hCurr : ℝ) : Fin (n₁ + 2) → ℝ := by
  classical
  exact if h : 0 < α₁ ∧ 0 < lam₁ ∧ 0 < Δx₁ ∧ 0 < Δt ∧ 0 < n₁ then
    Classical.choose
      (existsUnique_isSubproblem1StepSol h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 uPrev hCurr)
  else 0

/-- `dnwrSubproblem1Step` solves the homogeneous Domain 1 implicit Euler step when
`0 < α₁`, `0 < lam₁`, `0 < Δx₁`, `0 < Δt`, and `0 < n₁`. -/
lemma dnwrSubproblem1Step_spec {α₁ lam₁ Δx₁ Δt : ℝ} {n₁ : ℕ}
    (hα : 0 < α₁) (hlam : 0 < lam₁) (hΔx : 0 < Δx₁) (hΔt : 0 < Δt) (hn : 0 < n₁)
    (uPrev : Fin (n₁ + 2) → ℝ) (hCurr : ℝ) :
    IsSubproblem1StepSol α₁ lam₁ Δx₁ Δt n₁ uPrev 0 0 hCurr
      (dnwrSubproblem1Step α₁ lam₁ Δx₁ Δt n₁ uPrev hCurr) := by
  classical
  have hcond : 0 < α₁ ∧ 0 < lam₁ ∧ 0 < Δx₁ ∧ 0 < Δt ∧ 0 < n₁ := ⟨hα, hlam, hΔx, hΔt, hn⟩
  unfold dnwrSubproblem1Step
  split_ifs
  exact (Classical.choose_spec
    (existsUnique_isSubproblem1StepSol hα hlam hΔx hΔt hn uPrev hCurr)).1

/-- Any solution to the homogeneous Domain 1 implicit Euler step equals `dnwrSubproblem1Step`. -/
lemma eq_dnwrSubproblem1Step_of_isSubproblem1StepSol {α₁ lam₁ Δx₁ Δt : ℝ} {n₁ : ℕ}
    (hα : 0 < α₁) (hlam : 0 < lam₁) (hΔx : 0 < Δx₁) (hΔt : 0 < Δt) (hn : 0 < n₁)
    {uPrev u : Fin (n₁ + 2) → ℝ} {hCurr : ℝ}
    (hu : IsSubproblem1StepSol α₁ lam₁ Δx₁ Δt n₁ uPrev 0 0 hCurr u) :
    u = dnwrSubproblem1Step α₁ lam₁ Δx₁ Δt n₁ uPrev hCurr := by
  classical
  have hcond : 0 < α₁ ∧ 0 < lam₁ ∧ 0 < Δx₁ ∧ 0 < Δt ∧ 0 < n₁ := ⟨hα, hlam, hΔx, hΔt, hn⟩
  unfold dnwrSubproblem1Step
  split_ifs
  exact (Classical.choose_spec
    (existsUnique_isSubproblem1StepSol hα hlam hΔx hΔt hn uPrev hCurr)).2 u hu

/-- Outside the positive parameter regime, `dnwrSubproblem1Step` defaults to `0`. -/
lemma dnwrSubproblem1Step_eq_zero_of_not_pos {α₁ lam₁ Δx₁ Δt : ℝ} {n₁ : ℕ}
    (hcond : ¬ (0 < α₁ ∧ 0 < lam₁ ∧ 0 < Δx₁ ∧ 0 < Δt ∧ 0 < n₁))
    (uPrev : Fin (n₁ + 2) → ℝ) (hCurr : ℝ) :
    dnwrSubproblem1Step α₁ lam₁ Δx₁ Δt n₁ uPrev hCurr = 0 := by
  simp [dnwrSubproblem1Step, hcond]

/-- Left outer Dirichlet condition `u 0 = 0` for `dnwrSubproblem1Step`. -/
@[simp]
lemma dnwrSubproblem1Step_zero (α₁ lam₁ Δx₁ Δt : ℝ) (n₁ : ℕ)
    (uPrev : Fin (n₁ + 2) → ℝ) (hCurr : ℝ) :
    dnwrSubproblem1Step α₁ lam₁ Δx₁ Δt n₁ uPrev hCurr 0 = 0 := by
  by_cases hcond : 0 < α₁ ∧ 0 < lam₁ ∧ 0 < Δx₁ ∧ 0 < Δt ∧ 0 < n₁
  · exact (dnwrSubproblem1Step_spec hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
      uPrev hCurr).1
  · rw [dnwrSubproblem1Step_eq_zero_of_not_pos hcond, Pi.zero_apply]

/-- Interface Dirichlet condition `u n₁ = hCurr` for `dnwrSubproblem1Step`. -/
lemma dnwrSubproblem1Step_interface {α₁ lam₁ Δx₁ Δt : ℝ} {n₁ : ℕ}
    (hα : 0 < α₁) (hlam : 0 < lam₁) (hΔx : 0 < Δx₁) (hΔt : 0 < Δt) (hn : 0 < n₁)
    (uPrev : Fin (n₁ + 2) → ℝ) (hCurr : ℝ) :
    dnwrSubproblem1Step α₁ lam₁ Δx₁ Δt n₁ uPrev hCurr ⟨n₁, by omega⟩ = hCurr :=
  (dnwrSubproblem1Step_spec hα hlam hΔx hΔt hn uPrev hCurr).2.1

/-- Centered implicit Euler stencil for `dnwrSubproblem1Step` at nodes `1 ≤ i ≤ n₁`. -/
lemma dnwrSubproblem1Step_stencil {α₁ lam₁ Δx₁ Δt : ℝ} {n₁ : ℕ}
    (hα : 0 < α₁) (hlam : 0 < lam₁) (hΔx : 0 < Δx₁) (hΔt : 0 < Δt) (hn : 0 < n₁)
    (uPrev : Fin (n₁ + 2) → ℝ) (hCurr : ℝ) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₁) :
    let u := dnwrSubproblem1Step α₁ lam₁ Δx₁ Δt n₁ uPrev hCurr
    α₁ * (u ⟨i, by omega⟩ - uPrev ⟨i, by omega⟩) / Δt -
      (lam₁ / Δx₁ ^ 2) *
        (u ⟨i + 1, by omega⟩ - 2 * u ⟨i, by omega⟩ + u ⟨i - 1, by omega⟩) = 0 := by
  simpa using (dnwrSubproblem1Step_spec hα hlam hΔx hΔt hn uPrev hCurr).2.2 i hi

/-- Zero input and zero interface data produce the zero solution in `dnwrSubproblem1Step`. -/
lemma dnwrSubproblem1Step_eq_zero_of_zero (α₁ lam₁ Δx₁ Δt : ℝ) (n₁ : ℕ) :
    dnwrSubproblem1Step α₁ lam₁ Δx₁ Δt n₁ 0 0 = 0 := by
  by_cases hcond : 0 < α₁ ∧ 0 < lam₁ ∧ 0 < Δx₁ ∧ 0 < Δt ∧ 0 < n₁
  · symm
    refine eq_dnwrSubproblem1Step_of_isSubproblem1StepSol
      hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2 ?_
    refine ⟨rfl, rfl, ?_⟩
    intro i _
    simp
  · simp [dnwrSubproblem1Step, hcond]

private def extendSub2Vec (n₂ : ℕ) (y : Fin (n₂ + 1) → ℝ) : Fin (n₂ + 2) → ℝ :=
  fun i ↦ if h : i.1 = 0 then 0 else y ⟨i.1 - 1, by omega⟩

private lemma extendSub2Vec_zero (n₂ : ℕ) (y : Fin (n₂ + 1) → ℝ) :
    extendSub2Vec n₂ y 0 = 0 := by simp [extendSub2Vec]

private noncomputable def sub2Map (α₂ lam₂ Δx₂ Δt : ℝ) (n₂ : ℕ) :
    (Fin (n₂ + 1) → ℝ) →ₗ[ℝ] (Fin (n₂ + 1) → ℝ) where
  toFun y j :=
    let v := extendSub2Vec n₂ y
    if hj : j.1 < n₂ then
      α₂ * v ⟨j.1 + 1, by omega⟩ / Δt -
        (lam₂ / Δx₂ ^ 2) *
          (v ⟨j.1 + 2, by omega⟩ - 2 * v ⟨j.1 + 1, by omega⟩ + v ⟨j.1, by omega⟩)
    else
      lam₂ * (v ⟨n₂ + 1, by omega⟩ - v ⟨n₂ - 1, by omega⟩) / (2 * Δx₂)
  map_add' y₁ y₂ := by ext j; simp only [extendSub2Vec, Pi.add_apply]; split_ifs <;> ring
  map_smul' c y := by
    ext j; simp only [extendSub2Vec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma sub2Map_injective {α₂ lam₂ Δx₂ Δt : ℝ} {n₂ : ℕ}
    (hα : 0 < α₂) (hlam : 0 < lam₂) (hΔx : 0 < Δx₂) (hΔt : 0 < Δt) (hn : 0 < n₂) :
    Function.Injective (sub2Map α₂ lam₂ Δx₂ Δt n₂) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  let v := extendSub2Vec n₂ y
  have hFlux0 : v ⟨n₂ + 1, by omega⟩ = v ⟨n₂ - 1, by omega⟩ := by
    have hRow := congr_fun hy ⟨n₂, by omega⟩
    simp only [sub2Map, LinearMap.coe_mk, AddHom.coe_mk, lt_self_iff_false, ↓reduceDIte,
      Pi.zero_apply] at hRow
    have hMul : lam₂ * (v ⟨n₂ + 1, by omega⟩ - v ⟨n₂ - 1, by omega⟩) = 0 := by
      have hDiv := congr_arg (· * (2 * Δx₂)) hRow
      field_simp [hΔx.ne'] at hDiv
      dsimp only [v]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hlam.ne')
  have hStencil : ∀ i : ℕ, (hi : 1 ≤ i ∧ i ≤ n₂) →
      (2 + α₂ * Δx₂ ^ 2 / (lam₂ * Δt)) * v ⟨i, by omega⟩ =
        v ⟨i + 1, by omega⟩ + v ⟨i - 1, by omega⟩ := by
    intro i hi
    have hRow := congr_fun hy ⟨i - 1, by omega⟩
    have hlt : i - 1 < n₂ := by omega
    have hIdx1 : (⟨i - 1 + 1, by omega⟩ : Fin (n₂ + 2)) = ⟨i, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hIdx2 : (⟨i - 1 + 2, by omega⟩ : Fin (n₂ + 2)) = ⟨i + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hEq' : α₂ * v ⟨i, by omega⟩ / Δt -
        (lam₂ / Δx₂ ^ 2) * (v ⟨i + 1, by omega⟩ - 2 * v ⟨i, by omega⟩ + v ⟨i - 1, by omega⟩) =
        0 := by
      simpa [sub2Map, v, hlt, hIdx1, hIdx2] using hRow
    exact stencil_div_eq hlam hΔx hΔt hEq'
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin (n₂ + 2) ↦ |v i|) Finset.univ_nonempty
  have hMaxZero : |v i₀| = 0 := by
    by_contra hne
    have hMaxPos : 0 < |v i₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have h0 : i₀.1 ≠ 0 := by
      intro hz
      have hiEq : i₀ = 0 := Fin.ext hz
      have hv0 : v i₀ = 0 := by rw [hiEq]; exact extendSub2Vec_zero n₂ y
      rw [hv0, abs_zero] at hMaxPos; exact lt_irrefl 0 hMaxPos
    have hBound : ∀ {k : ℕ} (hk : 1 ≤ k ∧ k ≤ n₂), |v ⟨k, by omega⟩| = |v i₀| → False := by
      intro k hk hEqMax
      have hb1 : |v ⟨k + 1, by omega⟩| ≤ |v ⟨k, by omega⟩| := by
        rw [hEqMax]; exact hi₀ ⟨k + 1, by omega⟩ (Finset.mem_univ _)
      have hb2 : |v ⟨k - 1, by omega⟩| ≤ |v ⟨k, by omega⟩| := by
        rw [hEqMax]; exact hi₀ ⟨k - 1, by omega⟩ (Finset.mem_univ _)
      have h0Abs := abs_max_bound (by positivity) (hStencil k hk) hb1 hb2
      rw [hEqMax] at h0Abs
      exact hne h0Abs
    by_cases hTop : i₀.1 = n₂ + 1
    · have hiTop : i₀ = ⟨n₂ + 1, by omega⟩ := Fin.ext hTop
      have hPrevEq : |v ⟨n₂ - 1, by omega⟩| = |v i₀| := by rw [← hiTop] at hFlux0; rw [← hFlux0]
      by_cases hn1 : n₂ = 1
      · have hvn : v ⟨n₂ - 1, by omega⟩ = 0 := by
          have hZeroIdx : n₂ - 1 = 0 := by omega
          rw [show (⟨n₂ - 1, by omega⟩ : Fin (n₂ + 2)) = 0 from Fin.ext hZeroIdx]
          exact extendSub2Vec_zero n₂ y
        rw [hvn, abs_zero] at hPrevEq
        linarith
      · exact hBound ⟨by omega, by omega⟩ hPrevEq
    · exact hBound ⟨by omega, by omega⟩ rfl
  ext j
  have hj := hi₀ ⟨j.1 + 1, by omega⟩ (Finset.mem_univ _)
  rw [hMaxZero] at hj
  have hv0 : v ⟨j.1 + 1, by omega⟩ = 0 := abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
  simpa [v, extendSub2Vec] using hv0

/-- Existence and uniqueness of a solution to the homogeneous Domain 2 implicit Euler step
given previous time level `uPrev` and interface flux right-hand side `fluxRHS`. -/
theorem existsUnique_isSubproblem2StepSol {α₂ lam₂ Δx₂ Δt : ℝ} {n₂ : ℕ}
    (hα : 0 < α₂) (hlam : 0 < lam₂) (hΔx : 0 < Δx₂) (hΔt : 0 < Δt) (hn : 0 < n₂)
    (uPrev : Fin (n₂ + 2) → ℝ) (fluxRHS : ℝ) :
    ∃! v : Fin (n₂ + 2) → ℝ, IsSubproblem2StepSol α₂ lam₂ Δx₂ Δt n₂ uPrev 0 0 fluxRHS v := by
  have hSurj : Function.Surjective (sub2Map α₂ lam₂ Δx₂ Δt n₂) :=
    LinearMap.injective_iff_surjective.mp (sub2Map_injective hα hlam hΔx hΔt hn)
  let rhs : Fin (n₂ + 1) → ℝ := fun j ↦
    if j.1 < n₂ then α₂ * uPrev ⟨j.1 + 1, by omega⟩ / Δt else -fluxRHS
  obtain ⟨y, hy⟩ := hSurj rhs
  let v := extendSub2Vec n₂ y
  have hvSol : IsSubproblem2StepSol α₂ lam₂ Δx₂ Δt n₂ uPrev 0 0 fluxRHS v := by
    refine ⟨extendSub2Vec_zero n₂ y, ?_, ?_⟩
    · intro i hi
      have hRow := congr_fun hy ⟨i - 1, by omega⟩
      have hlt : i - 1 < n₂ := by omega
      have hIdx1 : (⟨i - 1 + 1, by omega⟩ : Fin (n₂ + 2)) = ⟨i, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hIdx2 : (⟨i - 1 + 2, by omega⟩ : Fin (n₂ + 2)) = ⟨i + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hIdxU : (⟨i - 1 + 1, by omega⟩ : Fin (n₂ + 2)) = ⟨i, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hL : (sub2Map α₂ lam₂ Δx₂ Δt n₂ y) ⟨i - 1, by omega⟩ =
          α₂ * v ⟨i, by omega⟩ / Δt - (lam₂ / Δx₂ ^ 2) *
            (v ⟨i + 1, by omega⟩ - 2 * v ⟨i, by omega⟩ + v ⟨i - 1, by omega⟩) := by
        simp [sub2Map, v, hlt, hIdx1, hIdx2]
      have hR : rhs ⟨i - 1, by omega⟩ = α₂ * uPrev ⟨i, by omega⟩ / Δt := by
        simp [rhs, hlt, hIdxU]
      rw [hL, hR] at hRow
      dsimp only [v] at hRow ⊢
      simp only [Pi.zero_apply]
      linear_combination hRow
    · have hRow := congr_fun hy ⟨n₂, by omega⟩
      have hL : (sub2Map α₂ lam₂ Δx₂ Δt n₂ y) ⟨n₂, by omega⟩ =
          lam₂ * (v ⟨n₂ + 1, by omega⟩ - v ⟨n₂ - 1, by omega⟩) / (2 * Δx₂) := by
        simp [sub2Map, v]
      have hR : rhs ⟨n₂, by omega⟩ = -fluxRHS := by simp [rhs]
      rw [hL, hR] at hRow
      dsimp only [v] at hRow ⊢
      linarith
  refine ⟨v, hvSol, ?_⟩
  intro v' hv'
  have hDiff := isSubproblem2StepSol_sub hv' hvSol
  let yDiff : Fin (n₂ + 1) → ℝ := fun j ↦ (v' - v) ⟨j.1 + 1, by omega⟩
  have hExt : v' - v = extendSub2Vec n₂ yDiff := by
    ext i
    by_cases h0 : i.1 = 0
    · have hi0 : i = 0 := Fin.ext h0
      rw [hi0, extendSub2Vec_zero]; exact hDiff.1
    · have h0pos : 0 < i.1 := Nat.pos_of_ne_zero h0
      have hIdx : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n₂ + 2)) = i := Fin.ext (by dsimp; omega)
      simp [extendSub2Vec, yDiff, h0, hIdx]
  have hMap0 : sub2Map α₂ lam₂ Δx₂ Δt n₂ yDiff = 0 := by
    ext j
    by_cases hj : j.1 < n₂
    · have hEq := hDiff.2.1 (j.1 + 1) ⟨by omega, by omega⟩
      simp only [Pi.zero_apply] at hEq
      have hIdx0 : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n₂ + 2)) = ⟨j.1, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel j.1 1)
      rw [hIdx0] at hEq
      simpa [sub2Map, hj, ← hExt] using hEq
    · have hEq := hDiff.2.2
      simp only [sub2Map, LinearMap.coe_mk, AddHom.coe_mk, hj, ↓reduceDIte, Pi.zero_apply, ← hExt]
      simpa using hEq
  have hy0 : yDiff = 0 :=
    (injective_iff_map_eq_zero _).mp (sub2Map_injective hα hlam hΔx hΔt hn) yDiff hMap0
  have hDiff0 : v' - v = 0 := by rw [hExt, hy0]; ext i; simp [extendSub2Vec]
  exact sub_eq_zero.mp hDiff0

/-- Canonical unique solution of the homogeneous Domain 2 implicit Euler step when
`0 < α₂`, `0 < lam₂`, `0 < Δx₂`, `0 < Δt`, and `0 < n₂`, and `0` otherwise. -/
noncomputable def dnwrSubproblem2Step (α₂ lam₂ Δx₂ Δt : ℝ) (n₂ : ℕ)
    (uPrev : Fin (n₂ + 2) → ℝ) (fluxRHS : ℝ) : Fin (n₂ + 2) → ℝ := by
  classical
  exact if h : 0 < α₂ ∧ 0 < lam₂ ∧ 0 < Δx₂ ∧ 0 < Δt ∧ 0 < n₂ then
    Classical.choose
      (existsUnique_isSubproblem2StepSol h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 uPrev fluxRHS)
  else 0

/-- `dnwrSubproblem2Step` solves the homogeneous Domain 2 implicit Euler step when
`0 < α₂`, `0 < lam₂`, `0 < Δx₂`, `0 < Δt`, and `0 < n₂`. -/
lemma dnwrSubproblem2Step_spec {α₂ lam₂ Δx₂ Δt : ℝ} {n₂ : ℕ}
    (hα : 0 < α₂) (hlam : 0 < lam₂) (hΔx : 0 < Δx₂) (hΔt : 0 < Δt) (hn : 0 < n₂)
    (uPrev : Fin (n₂ + 2) → ℝ) (fluxRHS : ℝ) :
    IsSubproblem2StepSol α₂ lam₂ Δx₂ Δt n₂ uPrev 0 0 fluxRHS
      (dnwrSubproblem2Step α₂ lam₂ Δx₂ Δt n₂ uPrev fluxRHS) := by
  classical
  have hcond : 0 < α₂ ∧ 0 < lam₂ ∧ 0 < Δx₂ ∧ 0 < Δt ∧ 0 < n₂ := ⟨hα, hlam, hΔx, hΔt, hn⟩
  unfold dnwrSubproblem2Step
  split_ifs
  exact (Classical.choose_spec
    (existsUnique_isSubproblem2StepSol hα hlam hΔx hΔt hn uPrev fluxRHS)).1

/-- Any solution to the homogeneous Domain 2 implicit Euler step equals `dnwrSubproblem2Step`. -/
lemma eq_dnwrSubproblem2Step_of_isSubproblem2StepSol {α₂ lam₂ Δx₂ Δt : ℝ} {n₂ : ℕ}
    (hα : 0 < α₂) (hlam : 0 < lam₂) (hΔx : 0 < Δx₂) (hΔt : 0 < Δt) (hn : 0 < n₂)
    {uPrev v : Fin (n₂ + 2) → ℝ} {fluxRHS : ℝ}
    (hv : IsSubproblem2StepSol α₂ lam₂ Δx₂ Δt n₂ uPrev 0 0 fluxRHS v) :
    v = dnwrSubproblem2Step α₂ lam₂ Δx₂ Δt n₂ uPrev fluxRHS := by
  classical
  have hcond : 0 < α₂ ∧ 0 < lam₂ ∧ 0 < Δx₂ ∧ 0 < Δt ∧ 0 < n₂ := ⟨hα, hlam, hΔx, hΔt, hn⟩
  unfold dnwrSubproblem2Step
  split_ifs
  exact (Classical.choose_spec
    (existsUnique_isSubproblem2StepSol hα hlam hΔx hΔt hn uPrev fluxRHS)).2 v hv

/-- Outside the positive parameter regime, `dnwrSubproblem2Step` defaults to `0`. -/
lemma dnwrSubproblem2Step_eq_zero_of_not_pos {α₂ lam₂ Δx₂ Δt : ℝ} {n₂ : ℕ}
    (hcond : ¬ (0 < α₂ ∧ 0 < lam₂ ∧ 0 < Δx₂ ∧ 0 < Δt ∧ 0 < n₂))
    (uPrev : Fin (n₂ + 2) → ℝ) (fluxRHS : ℝ) :
    dnwrSubproblem2Step α₂ lam₂ Δx₂ Δt n₂ uPrev fluxRHS = 0 := by
  simp [dnwrSubproblem2Step, hcond]

/-- Right outer Dirichlet condition `v 0 = 0` for `dnwrSubproblem2Step`. -/
@[simp]
lemma dnwrSubproblem2Step_zero (α₂ lam₂ Δx₂ Δt : ℝ) (n₂ : ℕ)
    (uPrev : Fin (n₂ + 2) → ℝ) (fluxRHS : ℝ) :
    dnwrSubproblem2Step α₂ lam₂ Δx₂ Δt n₂ uPrev fluxRHS 0 = 0 := by
  by_cases hcond : 0 < α₂ ∧ 0 < lam₂ ∧ 0 < Δx₂ ∧ 0 < Δt ∧ 0 < n₂
  · exact (dnwrSubproblem2Step_spec hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
      uPrev fluxRHS).1
  · rw [dnwrSubproblem2Step_eq_zero_of_not_pos hcond, Pi.zero_apply]

/-- Centered implicit Euler stencil for `Papers.arxiv_2610_01475.dnwrSubproblem2Step` at nodes
`1 ≤ i ≤ n₂`. -/
lemma dnwrSubproblem2Step_stencil {α₂ lam₂ Δx₂ Δt : ℝ} {n₂ : ℕ}
    (hα : 0 < α₂) (hlam : 0 < lam₂) (hΔx : 0 < Δx₂) (hΔt : 0 < Δt) (hn : 0 < n₂)
    (uPrev : Fin (n₂ + 2) → ℝ) (fluxRHS : ℝ) (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₂) :
    let v := dnwrSubproblem2Step α₂ lam₂ Δx₂ Δt n₂ uPrev fluxRHS
    α₂ * (v ⟨i, by omega⟩ - uPrev ⟨i, by omega⟩) / Δt -
      (lam₂ / Δx₂ ^ 2) *
        (v ⟨i + 1, by omega⟩ - 2 * v ⟨i, by omega⟩ + v ⟨i - 1, by omega⟩) = 0 := by
  simpa using (dnwrSubproblem2Step_spec hα hlam hΔx hΔt hn uPrev fluxRHS).2.1 i hi

/-- Interface flux condition for `Papers.arxiv_2610_01475.dnwrSubproblem2Step`. -/
lemma dnwrSubproblem2Step_flux {α₂ lam₂ Δx₂ Δt : ℝ} {n₂ : ℕ}
    (hα : 0 < α₂) (hlam : 0 < lam₂) (hΔx : 0 < Δx₂) (hΔt : 0 < Δt) (hn : 0 < n₂)
    (uPrev : Fin (n₂ + 2) → ℝ) (fluxRHS : ℝ) :
    let v := dnwrSubproblem2Step α₂ lam₂ Δx₂ Δt n₂ uPrev fluxRHS
    lam₂ * (v ⟨n₂ + 1, by omega⟩ - v ⟨n₂ - 1, by omega⟩) / (2 * Δx₂) + fluxRHS = 0 :=
  (dnwrSubproblem2Step_spec hα hlam hΔx hΔt hn uPrev fluxRHS).2.2

/-- Zero input and zero flux produce the zero solution in
`Papers.arxiv_2610_01475.dnwrSubproblem2Step`. -/
lemma dnwrSubproblem2Step_eq_zero_of_zero (α₂ lam₂ Δx₂ Δt : ℝ) (n₂ : ℕ) :
    dnwrSubproblem2Step α₂ lam₂ Δx₂ Δt n₂ 0 0 = 0 := by
  by_cases hcond : 0 < α₂ ∧ 0 < lam₂ ∧ 0 < Δx₂ ∧ 0 < Δt ∧ 0 < n₂
  · symm
    refine eq_dnwrSubproblem2Step_of_isSubproblem2StepSol
      hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2 ?_
    refine ⟨rfl, ?_, by simp⟩
    intro i _
    simp
  · simp [dnwrSubproblem2Step, hcond]

end SubproblemSolvability

end Papers.arxiv_2610_01475

end
