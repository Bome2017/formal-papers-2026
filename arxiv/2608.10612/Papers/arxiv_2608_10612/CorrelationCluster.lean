module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.PartitionIntegrals

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Gibbs Ansatz and Spatial Correlation System (`\label{thm:gl}`)

Formalization of the first part of Section 7 (`\label{Sectiongl}`, `(6.1)`, `(7.1)`–`(7.3)`, and
Theorem `\label{thm:gl}`) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A
Modern Exposition* (`arXiv:2608.10612`) under standard Lean axioms. Lemma 7.1 (`\label{lemma7.1}`)
and the Mayer cluster expansion `(7.4)`–`(7.26)` follow in `MayerClusterExpansion.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».extXi`, `Papers.«arxiv-2608.10612».gibbsLocalPhi`,
  `Papers.«arxiv-2608.10612».gibbsLocalPhi_zero`, `Papers.«arxiv-2608.10612».gibbsLocalPhi_one`,
  `Papers.«arxiv-2608.10612».omegaPotential`: extended relative configuration `(0, ξ₁, …, ξₘ)`,
  local Gibbs equilibrium ansatz `(6.1)`, and cross potential `Ω_l` in `(7.3)`.
* `Papers.«arxiv-2608.10612».hierForceB0`, `Papers.«arxiv-2608.10612».hierForceBi`,
  `Papers.«arxiv-2608.10612».limitingHierarchyLHS`,
  `Papers.«arxiv-2608.10612».limitingHierarchyRHS`,
  `Papers.«arxiv-2608.10612».SatisfiesLimitingHierarchy`,
  `Papers.«arxiv-2608.10612».SatisfiesCorrelationSystem`,
  `Papers.«arxiv-2608.10612».gibbsLocalPhi_satisfiesLimitingHierarchy_iff`: limiting hierarchy
  `(7.1)` (repaired to match the `ε → 0` limit of `(2.5)`), spatial correlation system `(7.3)`,
  and Theorem `\label{thm:gl}` (`(7.1) ↔ (7.3)`).

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - `(6.1)`, `(7.1)`–`(7.3)`, Theorem `\label{thm:gl}` (lines 1663–1678, 2529–2594).

## Formalization notes

* Equation `(7.1)` inherits `(2.5)`'s relative-coordinate typos (`u^α` instead of `v_i^α` on
  `φ_{l, ξ_i^α}`, `B_{li}^α` instead of `B_{li}^α - B_{l0}^α` on `φ_{l, v_i^α}`, omitted `K / D`,
  and reversed sign on `(ξ_i^α - ξ_1^α) / |ξ_i - ξ_1|`); see `Papers/arxiv-2608.10612/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteSpace3CC : SigmaFinite (volume : Measure Space3) := inferInstance

local instance instSigmaFiniteConfig3CC (p : ℕ) :
    SigmaFinite (volume : Measure (Fin p → Space3)) := inferInstance

/-! ### 1. Gibbs Ansatz `(6.1)`, Limiting Hierarchy `(7.1)`, and Theorem `\label{thm:gl}` -/

/-- Extended relative configuration `(0, ξ₁, …, ξₘ) : Fin (m + 1) → Space3` with `ξ₀ = 0`. -/
@[expose] def extXi {m : ℕ} (ξ : Fin m → Space3) : Fin (m + 1) → Space3 := Fin.cases 0 ξ

theorem extXi_def {m : ℕ} (ξ : Fin m → Space3) : extXi ξ = Fin.cases 0 ξ := rfl

@[simp] theorem extXi_zero {m : ℕ} (ξ : Fin m → Space3) : extXi ξ 0 = 0 := rfl

@[simp] theorem extXi_succ {m : ℕ} (ξ : Fin m → Space3) (i : Fin m) : extXi ξ i.succ = ξ i := rfl

/-- Local Gibbs equilibrium distribution `φ_{m+1}` in relative coordinates `(u, ξ, v)` from `(6.1)`.
-/
def gibbsLocalPhi (K : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ) (ubar : Space3) {m : ℕ}
    (g : (Fin m → Space3) → ℝ) (u : Space3) (ξ v : Fin m → Space3) : ℝ :=
  (A / Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2) *
    Real.exp (-A * (‖u - ubar‖ ^ 2 + (∑ i : Fin m, ‖u + v i - ubar‖ ^ 2) +
      K * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ j - extXi ξ k‖)) *
    ρ ^ (m + 1) * g ξ

theorem gibbsLocalPhi_def (K : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ) (ubar : Space3) {m : ℕ}
    (g : (Fin m → Space3) → ℝ) (u : Space3) (ξ v : Fin m → Space3) :
    gibbsLocalPhi K Φ ρ A ubar g u ξ v =
      (A / Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2) *
        Real.exp (-A * (‖u - ubar‖ ^ 2 + (∑ i : Fin m, ‖u + v i - ubar‖ ^ 2) +
          K * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ j - extXi ξ k‖)) *
        ρ ^ (m + 1) * g ξ := by
  unfold gibbsLocalPhi; rfl

/-- Single-particle specialization `φ₁` (`m = 0`) of `gibbsLocalPhi`. -/
theorem gibbsLocalPhi_zero (K : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ) (ubar : Space3)
    (g : (Fin 0 → Space3) → ℝ) (u : Space3) (ξ v : Fin 0 → Space3) :
    gibbsLocalPhi K Φ ρ A ubar g u ξ v =
      (A / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-A * ‖u - ubar‖ ^ 2) * ρ * g ξ := by
  rw [gibbsLocalPhi_def]; simp

/-- Two-particle specialization `φ₂` (`m = 1`) of `gibbsLocalPhi`. -/
theorem gibbsLocalPhi_one (K : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ) (ubar : Space3)
    (g : (Fin 1 → Space3) → ℝ) (u : Space3) (ξ v : Fin 1 → Space3) :
    gibbsLocalPhi K Φ ρ A ubar g u ξ v =
      (A / Real.pi) ^ (3 : ℝ) *
        Real.exp (-A * (‖u - ubar‖ ^ 2 + ‖u + v 0 - ubar‖ ^ 2 + 2 * K * Φ ‖ξ 0‖)) *
        ρ ^ 2 * g ξ := by
  rw [gibbsLocalPhi_def, Fin.sum_univ_one, show (3 * ((1 + 1 : ℕ) : ℝ)) / 2 = (3 : ℝ) by norm_num]
  have hsum : (∑ j : Fin 2, ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ j - extXi ξ k‖) =
      2 * Φ ‖ξ 0‖ := by
    rw [Fin.sum_univ_two, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
      show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton,
      Finset.sum_singleton, extXi_zero, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, extXi_succ,
      zero_sub, norm_neg, sub_zero]; ring
  rw [hsum]; ring_nf

/-- Cross interaction potential `Ω_{m+1}(ξ, η) = ∑_{j=0}^m Φ(‖η - ξ_j‖)` in `(7.3)` with `ξ_0 = 0`.
-/
def omegaPotential {m : ℕ} (Φ : ℝ → ℝ) (ξ : Fin m → Space3) (η : Space3) : ℝ :=
  ∑ j : Fin (m + 1), Φ ‖η - extXi ξ j‖

theorem omegaPotential_def {m : ℕ} (Φ : ℝ → ℝ) (ξ : Fin m → Space3) (η : Space3) :
    omegaPotential Φ ξ η = ∑ j : Fin (m + 1), Φ ‖η - extXi ξ j‖ := by
  unfold omegaPotential; rfl

/-- Relative-frame force coefficient `B_{l0}^α(ξ)` on the center particle `0` in `(7.1)`. -/
def hierForceB0 (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3) (α : Fin 3) : ℝ :=
  K * ∑ j : Fin m, Φ' ‖ξ j‖ * (ξ j α / ‖ξ j‖)

theorem hierForceB0_def (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3) (α : Fin 3) :
    hierForceB0 K Φ' ξ α = K * ∑ j : Fin m, Φ' ‖ξ j‖ * (ξ j α / ‖ξ j‖) := by
  unfold hierForceB0; rfl

/-- Relative-frame force coefficient `B_{li}^α(ξ)` on offset particle `i` in `(7.1)`. -/
def hierForceBi (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3) (i : Fin m) (α : Fin 3) : ℝ :=
  -K * (Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) +
    ∑ k ∈ Finset.univ.erase i, Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖))

theorem hierForceBi_def (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ} (ξ : Fin m → Space3)
    (i : Fin m) (α : Fin 3) :
    hierForceBi K Φ' ξ i α = -K * (Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) +
      ∑ k ∈ Finset.univ.erase i, Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖)) := by
  unfold hierForceBi; rfl

/-- Left-hand side transport-force operator of the limiting hierarchy `(7.1)` (repaired to match
the exact `ε → 0` limit of `(2.5)`). -/
def limitingHierarchyLHS (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ}
    (φ_l : Space3 → (Fin m → Space3) → (Fin m → Space3) → ℝ)
    (u : Space3) (ξ v : Fin m → Space3) : ℝ :=
  ∑ α : Fin 3, (hierForceB0 K Φ' ξ α *
      fderiv ℝ (fun u' ↦ φ_l u' ξ v) u (EuclideanSpace.single α (1 : ℝ)) +
    ∑ i : Fin m, (v i α *
        fderiv ℝ (fun ξ' ↦ φ_l u ξ' v) ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) +
      (hierForceBi K Φ' ξ i α - hierForceB0 K Φ' ξ α) *
        fderiv ℝ (fun v' ↦ φ_l u ξ v') v (Pi.single i (EuclideanSpace.single α (1 : ℝ)))))

theorem limitingHierarchyLHS_def (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ}
    (φ_l : Space3 → (Fin m → Space3) → (Fin m → Space3) → ℝ)
    (u : Space3) (ξ v : Fin m → Space3) :
    limitingHierarchyLHS K Φ' φ_l u ξ v =
      ∑ α : Fin 3, (hierForceB0 K Φ' ξ α *
          fderiv ℝ (fun u' ↦ φ_l u' ξ v) u (EuclideanSpace.single α (1 : ℝ)) +
        ∑ i : Fin m, (v i α *
            fderiv ℝ (fun ξ' ↦ φ_l u ξ' v) ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) +
          (hierForceBi K Φ' ξ i α - hierForceB0 K Φ' ξ α) *
            fderiv ℝ (fun v' ↦ φ_l u ξ v') v
              (Pi.single i (EuclideanSpace.single α (1 : ℝ))))) := by
  unfold limitingHierarchyLHS; rfl

/-- Right-hand side collision-force integral of the limiting hierarchy `(7.1)`. -/
def limitingHierarchyRHS (K D : ℝ) (Φ' : ℝ → ℝ) {m : ℕ}
    (φ_succ : Space3 → (Fin (m + 1) → Space3) → (Fin (m + 1) → Space3) → ℝ)
    (u : Space3) (ξ v : Fin m → Space3) : ℝ :=
  -(K / D) * ∫ p : Space3 × Space3, ∑ α : Fin 3,
    (Φ' ‖p.1‖ * (p.1 α / ‖p.1‖) *
        fderiv ℝ (fun u' ↦ φ_succ u' (Fin.snoc ξ p.1) (Fin.snoc v p.2)) u
          (EuclideanSpace.single α (1 : ℝ)) +
      ∑ i : Fin m, (Φ' ‖p.1 - ξ i‖ * ((p.1 α - ξ i α) / ‖p.1 - ξ i‖) -
          Φ' ‖p.1‖ * (p.1 α / ‖p.1‖)) *
        fderiv ℝ (fun v' ↦ φ_succ u (Fin.snoc ξ p.1) (Fin.snoc v' p.2)) v
          (Pi.single i (EuclideanSpace.single α (1 : ℝ))))

theorem limitingHierarchyRHS_def (K D : ℝ) (Φ' : ℝ → ℝ) {m : ℕ}
    (φ_succ : Space3 → (Fin (m + 1) → Space3) → (Fin (m + 1) → Space3) → ℝ)
    (u : Space3) (ξ v : Fin m → Space3) :
    limitingHierarchyRHS K D Φ' φ_succ u ξ v =
      -(K / D) * ∫ p : Space3 × Space3, ∑ α : Fin 3,
        (Φ' ‖p.1‖ * (p.1 α / ‖p.1‖) *
            fderiv ℝ (fun u' ↦ φ_succ u' (Fin.snoc ξ p.1) (Fin.snoc v p.2)) u
              (EuclideanSpace.single α (1 : ℝ)) +
          ∑ i : Fin m, (Φ' ‖p.1 - ξ i‖ * ((p.1 α - ξ i α) / ‖p.1 - ξ i‖) -
              Φ' ‖p.1‖ * (p.1 α / ‖p.1‖)) *
            fderiv ℝ (fun v' ↦ φ_succ u (Fin.snoc ξ p.1) (Fin.snoc v' p.2)) v
              (Pi.single i (EuclideanSpace.single α (1 : ℝ)))) := by
  unfold limitingHierarchyRHS; rfl

/-- Limiting `ε → 0` stationary hierarchy `(7.1)` at `(u, ξ, v)`, repaired to match `(2.5)`. -/
def SatisfiesLimitingHierarchy (K D : ℝ) (Φ' : ℝ → ℝ) {m : ℕ}
    (φ_l : Space3 → (Fin m → Space3) → (Fin m → Space3) → ℝ)
    (φ_succ : Space3 → (Fin (m + 1) → Space3) → (Fin (m + 1) → Space3) → ℝ)
    (u : Space3) (ξ v : Fin m → Space3) : Prop :=
  limitingHierarchyLHS K Φ' φ_l u ξ v = limitingHierarchyRHS K D Φ' φ_succ u ξ v

@[simp, grind =]
theorem satisfiesLimitingHierarchy_iff (K D : ℝ) (Φ' : ℝ → ℝ) {m : ℕ}
    (φ_l : Space3 → (Fin m → Space3) → (Fin m → Space3) → ℝ)
    (φ_succ : Space3 → (Fin (m + 1) → Space3) → (Fin (m + 1) → Space3) → ℝ)
    (u : Space3) (ξ v : Fin m → Space3) :
    SatisfiesLimitingHierarchy K D Φ' φ_l φ_succ u ξ v ↔
      limitingHierarchyLHS K Φ' φ_l u ξ v = limitingHierarchyRHS K D Φ' φ_succ u ξ v := Iff.rfl

/-- Spatial correlation system `(7.3)` at configuration `ξ : Fin m → Space3`. -/
def SatisfiesCorrelationSystem (K ρ D A : ℝ) (Φ : ℝ → ℝ) {m : ℕ}
    (g_l : (Fin m → Space3) → ℝ) (g_succ : (Fin (m + 1) → Space3) → ℝ)
    (ξ : Fin m → Space3) : Prop :=
  (∀ (i : Fin m) (α : Fin 3),
    fderiv ℝ g_l ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      -(ρ / D) * ∫ η : Space3, g_succ (Fin.snoc ξ η) *
        fderiv ℝ (fun ξ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ' η)) ξ
          (Pi.single i (EuclideanSpace.single α (1 : ℝ)))) ∧
  (∀ α : Fin 3,
    ∫ η : Space3, g_succ (Fin.snoc ξ η) *
      fderiv ℝ (fun η' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ η')) η
        (EuclideanSpace.single α (1 : ℝ)) = 0)

@[simp, grind =]
theorem satisfiesCorrelationSystem_iff (K ρ D A : ℝ) (Φ : ℝ → ℝ) {m : ℕ}
    (g_l : (Fin m → Space3) → ℝ) (g_succ : (Fin (m + 1) → Space3) → ℝ)
    (ξ : Fin m → Space3) :
    SatisfiesCorrelationSystem K ρ D A Φ g_l g_succ ξ ↔
      (∀ (i : Fin m) (α : Fin 3),
        fderiv ℝ g_l ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
          -(ρ / D) * ∫ η : Space3, g_succ (Fin.snoc ξ η) *
            fderiv ℝ (fun ξ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ' η)) ξ
              (Pi.single i (EuclideanSpace.single α (1 : ℝ)))) ∧
      (∀ α : Fin 3,
        ∫ η : Space3, g_succ (Fin.snoc ξ η) *
          fderiv ℝ (fun η' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ η')) η
            (EuclideanSpace.single α (1 : ℝ)) = 0) := Iff.rfl

private def gibbsBase (K : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ) (ubar : Space3) {m : ℕ}
    (u : Space3) (ξ v : Fin m → Space3) : ℝ :=
  (A / Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2) *
    Real.exp (-A * (‖u - ubar‖ ^ 2 + (∑ i : Fin m, ‖u + v i - ubar‖ ^ 2) +
      K * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ j - extXi ξ k‖)) *
    ρ ^ (m + 1)

private lemma gibbsLocalPhi_eq_base_mul (K : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ) (ubar : Space3) {m : ℕ}
    (g : (Fin m → Space3) → ℝ) (u : Space3) (ξ v : Fin m → Space3) :
    gibbsLocalPhi K Φ ρ A ubar g u ξ v = gibbsBase K Φ ρ A ubar u ξ v * g ξ := rfl

private lemma hierForceB0_add_sum_hierForceBi (K : ℝ) (Φ' : ℝ → ℝ) {m : ℕ}
    (ξ : Fin m → Space3) (α : Fin 3) :
    hierForceB0 K Φ' ξ α + ∑ i : Fin m, hierForceBi K Φ' ξ i α = 0 := by
  rw [hierForceB0_def]
  simp_rw [hierForceBi_def, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  let f (i k : Fin m) : ℝ := Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖)
  have her (i : Fin m) : ∑ k ∈ Finset.univ.erase i, f i k = ∑ k : Fin m, f i k := by
    have h := Finset.add_sum_erase Finset.univ (f i) (Finset.mem_univ i)
    rwa [show f i i = 0 by dsimp [f]; rw [sub_self, norm_zero, div_zero, mul_zero], zero_add] at h
  have hanti : ∑ i : Fin m, ∑ k ∈ Finset.univ.erase i, f i k = 0 := by
    simp_rw [her]
    have hswap : (∑ i : Fin m, ∑ k : Fin m, f i k) = -(∑ i : Fin m, ∑ k : Fin m, f i k) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [f]; rw [norm_sub_rev (ξ k) (ξ i)]; ring
    linarith
  change K * ∑ j : Fin m, Φ' ‖ξ j‖ * (ξ j α / ‖ξ j‖) +
    -(K * ∑ i : Fin m, (Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) + ∑ k ∈ Finset.univ.erase i, f i k)) = 0
  rw [Finset.sum_add_distrib, mul_add, hanti]; ring

private lemma hasFDerivAt_phi_norm_sub {Φ Φ' : ℝ → ℝ} (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    {y z : Space3} (hyz : y ≠ z) :
    HasFDerivAt (fun v : Space3 ↦ Φ ‖v - z‖)
      ((Φ' ‖y - z‖ / ‖y - z‖) • innerSL ℝ (y - z)) y := by
  have hne : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have hpos : 0 < ‖y - z‖ := norm_pos_iff.mpr hne
  have hnorm : HasFDerivAt (fun v : Space3 ↦ ‖v - z‖) ((‖y - z‖⁻¹) • innerSL ℝ (y - z)) y := by
    have hc := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt y
      ((hasStrictFDerivAt_norm_sq (y - z)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z))
    refine (hc.congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ (Real.sqrt_sq (norm_nonneg (v - z))).symm)).congr_fderiv ?_
    ext w; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, Real.sqrt_sq hpos.le]
    field_simp [hpos.ne']
  refine ((hΦ _ hpos).comp_hasFDerivAt y hnorm).congr_fderiv ?_
  ext w; simp only [smul_apply, smul_eq_mul]; ring

private lemma inner_single_space3 (y : Space3) (α : Fin 3) :
    ⟪y, EuclideanSpace.single α (1 : ℝ)⟫_ℝ = y α := by simp [EuclideanSpace.inner_single_right]

private lemma sum_erase_eq_ite {n : ℕ} (a : Fin n) (h : Fin n → ℝ) :
    ∑ b ∈ Finset.univ.erase a, h b = ∑ b : Fin n, if b = a then 0 else h b := by
  have ha := Finset.add_sum_erase Finset.univ (fun b ↦ if b = a then 0 else h b) (Finset.mem_univ a)
  simp only [↓reduceIte, zero_add] at ha
  rw [← ha]; exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]

private lemma extXi_pair_sum_eq {m : ℕ} (Φ : ℝ → ℝ) (ξ : Fin m → Space3) :
    (∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ j - extXi ξ k‖) =
      2 * (∑ i : Fin m, Φ ‖ξ i‖) + ∑ i : Fin m, ∑ k ∈ Finset.univ.erase i, Φ ‖ξ i - ξ k‖ := by
  simp_rw [sum_erase_eq_ite]; rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj,
    ↓reduceIte, extXi_zero, extXi_succ, zero_sub, norm_neg, sub_zero, zero_add,
    Finset.sum_add_distrib]; ring

private lemma extXi_snoc_eq {m : ℕ} (ξ : Fin m → Space3) (η : Space3) :
    extXi (Fin.snoc ξ η) = Fin.snoc (extXi ξ) η := by
  ext j; refine Fin.cases (by simp [extXi_zero, Fin.snoc]) (fun i ↦ ?_) j
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [extXi_succ, Fin.snoc_last, show (Fin.last m).succ = Fin.last (m + 1) from rfl,
      Fin.snoc_last]
  · rw [extXi_succ, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, extXi_succ]

private lemma extXi_snoc_pair_sum_eq {m : ℕ} (Φ : ℝ → ℝ) (ξ : Fin m → Space3) (η : Space3) :
    (∑ j : Fin (m + 2), ∑ k ∈ Finset.univ.erase j,
        Φ ‖extXi (Fin.snoc ξ η) j - extXi (Fin.snoc ξ η) k‖) =
      (∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ j - extXi ξ k‖) +
        2 * omegaPotential Φ ξ η := by
  simp_rw [extXi_snoc_eq, sum_erase_eq_ite]; rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc (n := m + 1)]
  simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, ↓reduceIte,
    Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_add_distrib, add_zero, omegaPotential_def]
  rw [show (∑ i : Fin (m + 1), Φ ‖extXi ξ i - η‖) = ∑ i : Fin (m + 1), Φ ‖η - extXi ξ i‖ from
    Finset.sum_congr rfl fun _ _ ↦ congrArg Φ (norm_sub_rev _ _)]; ring

private lemma hasFDerivAt_pair_sum_xi {m : ℕ} {K : ℝ} {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r) {ξ : Fin m → Space3}
    (hdist : Function.Injective (extXi ξ)) :
    ∃ L : (Fin m → Space3) →L[ℝ] ℝ,
      HasFDerivAt (fun ξ' : Fin m → Space3 ↦
        K * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ' j - extXi ξ' k‖) L ξ ∧
      ∀ (i : Fin m) (α : Fin 3),
        L (Pi.single i (EuclideanSpace.single α (1 : ℝ))) = -2 * hierForceBi K Φ' ξ i α := by
  have hxi0 : ∀ j : Fin m, ξ j ≠ 0 := fun j h ↦ Fin.succ_ne_zero j (hdist (by simp [h]))
  have hxi_inj : Function.Injective ξ := fun a b h ↦ Fin.succ_inj.mp (hdist (by simp [h]))
  let pr (j : Fin m) : (Fin m → Space3) →L[ℝ] Space3 := ContinuousLinearMap.proj (R := ℝ) j
  have hd1 : HasFDerivAt (fun ξ' : Fin m → Space3 ↦ ∑ j : Fin m, Φ ‖ξ' j‖)
      (∑ j : Fin m, ((Φ' ‖ξ j‖ / ‖ξ j‖) • innerSL ℝ (ξ j)).comp (pr j)) ξ :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (((hasFDerivAt_phi_norm_sub hΦ (z := 0) (hxi0 j)).comp ξ
        (pr j).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [pr, sub_zero])).congr_fderiv (by simp [sub_zero])
  have hd2 : HasFDerivAt (fun ξ' : Fin m → Space3 ↦
        ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, Φ ‖ξ' a - ξ' b‖)
      (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
        ((Φ' ‖ξ a - ξ b‖ / ‖ξ a - ξ b‖) • innerSL ℝ (ξ a - ξ b)).comp (pr a - pr b)) ξ :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ.erase a) fun b hb ↦ by
        have hab : ξ a ≠ ξ b := fun h ↦ (Finset.mem_erase.mp hb).1 (hxi_inj h).symm
        have hsub : HasFDerivAt (fun ξ' : Fin m → Space3 ↦ ξ' a - ξ' b) (pr a - pr b) ξ :=
          (pr a).hasFDerivAt.sub (pr b).hasFDerivAt
        have hcomp := (hasFDerivAt_phi_norm_sub hΦ (z := 0) (sub_ne_zero.mpr hab)).comp ξ hsub
        exact (hcomp.congr_of_eventuallyEq
          (Eventually.of_forall fun ξ' ↦ by simp [sub_zero])).congr_fderiv (by simp [sub_zero])
  refine ⟨_, (((hd1.const_mul 2).fun_add hd2).const_mul K).congr_of_eventuallyEq
    (Eventually.of_forall fun ξ' ↦ congrArg (K * ·) (extXi_pair_sum_eq Φ ξ')), fun i α ↦ ?_⟩
  let eα := EuclideanSpace.single α (1 : ℝ)
  simp only [smul_apply, add_apply, sum_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, pr]
  have hs1 : ∑ j : Fin m, Φ' ‖ξ j‖ / ‖ξ j‖ * ⟪ξ j, (Pi.single i eα : Fin m → Space3) j⟫_ℝ =
      Φ' ‖ξ i‖ * (ξ i α / ‖ξ i‖) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [Pi.single_eq_same, eα, inner_single_space3]; ring
  let c (a b : Fin m) : ℝ := Φ' ‖ξ a - ξ b‖ / ‖ξ a - ξ b‖
  have her (g : Fin m → Fin m → ℝ) (hd : ∀ a, g a a = 0) (a : Fin m) :
      ∑ b ∈ Finset.univ.erase a, g a b = ∑ b : Fin m, g a b := by
    have h := Finset.add_sum_erase Finset.univ (g a) (Finset.mem_univ a); rwa [hd a, zero_add] at h
  have hs2 : (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
      c a b * ⟪ξ a - ξ b, (Pi.single i eα : Fin m → Space3) a -
        (Pi.single i eα : Fin m → Space3) b⟫_ℝ) =
      2 * ∑ k ∈ Finset.univ.erase i, Φ' ‖ξ i - ξ k‖ * ((ξ i α - ξ k α) / ‖ξ i - ξ k‖) := by
    simp_rw [inner_sub_right, mul_sub, Finset.sum_sub_distrib,
      her (fun a b ↦ c a b * ⟪ξ a - ξ b, (Pi.single i eα : Fin m → Space3) a⟫_ℝ)
        (fun _ ↦ by simp [c]),
      her (fun a b ↦ c a b * ⟪ξ a - ξ b, (Pi.single i eα : Fin m → Space3) b⟫_ℝ)
        (fun _ ↦ by simp [c])]
    have hg2 : (∑ a : Fin m, ∑ b : Fin m,
          c a b * ⟪ξ a - ξ b, (Pi.single i eα : Fin m → Space3) b⟫_ℝ) =
        -(∑ a : Fin m, ∑ b : Fin m,
          c a b * ⟪ξ a - ξ b, (Pi.single i eα : Fin m → Space3) a⟫_ℝ) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp [c]; rw [norm_sub_rev (ξ b) (ξ a), ← neg_sub (ξ a) (ξ b), inner_neg_left]; ring
    rw [hg2, sub_neg_eq_add, ← two_mul, Finset.sum_eq_single i
      (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne ha])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
      ← her (fun a b ↦ c a b * ⟪ξ a - ξ b, (Pi.single i eα : Fin m → Space3) a⟫_ℝ)
        (fun _ ↦ by simp) i]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.single_eq_same, eα, inner_single_space3, PiLp.sub_apply, c]; ring
  rw [hs1, hs2, hierForceBi_def]; ring

private lemma integrable_prod_gaussian_fin {A : ℝ} (hA : 0 < A) :
    ∀ d : ℕ, Integrable fun w : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-A * (w i) ^ 2)
  | 0 => by simp
  | d + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm.integrable_comp_emb
      e.symm.measurableEmbedding, show ((fun w : Fin (d + 1) → ℝ ↦
        ∏ i : Fin (d + 1), Real.exp (-A * (w i) ^ 2)) ∘ e.symm) =
      fun p : ℝ × (Fin d → ℝ) ↦ Real.exp (-A * p.1 ^ 2) *
        ∏ j : Fin d, Real.exp (-A * (p.2 j) ^ 2) from by ext ⟨x, y⟩; simp [e, Fin.prod_univ_succ],
      Measure.volume_eq_prod]
    exact (integrable_exp_neg_mul_sq hA).mul_prod (integrable_prod_gaussian_fin hA d)

private lemma integral_gaussian_space3 {A : ℝ} (hA : 0 < A) :
    ∫ w : Space3, Real.exp (-A * ‖w‖ ^ 2) = (Real.pi / A) ^ ((3 : ℝ) / 2) := by
  let e : (Fin 3 → ℝ) ≃ᵐ Space3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  rw [← hmp.integral_comp',
    show (fun w : Fin 3 → ℝ ↦ Real.exp (-A * ‖e w‖ ^ 2)) =
      fun w ↦ ∏ α : Fin 3, (fun t : ℝ ↦ Real.exp (-A * t ^ 2)) (w α) from by
        ext w; rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
        simp [e, MeasurableEquiv.toLp_apply, Finset.mul_sum, Real.norm_eq_abs, sq_abs],
    integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-A * t ^ 2)), Fintype.card_fin,
    integral_gaussian A, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma integrable_gaussian_space3 {A : ℝ} (hA : 0 < A) :
    Integrable fun w : Space3 ↦ Real.exp (-A * ‖w‖ ^ 2) := by
  let e : (Fin 3 → ℝ) ≃ᵐ Space3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  rw [← hmp.integrable_comp_emb e.measurableEmbedding,
    show ((fun w : Space3 ↦ Real.exp (-A * ‖w‖ ^ 2)) ∘ e) =
      fun w : Fin 3 → ℝ ↦ ∏ α : Fin 3, Real.exp (-A * (w α) ^ 2) from by
        ext w; dsimp only [Function.comp_apply]; rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
        simp [e, MeasurableEquiv.toLp_apply, Finset.mul_sum, Real.norm_eq_abs, sq_abs]]
  exact integrable_prod_gaussian_fin hA 3

private lemma integrable_coord_mul_gaussian_space3 {A : ℝ} (hA : 0 < A) (α : Fin 3) :
    Integrable fun w : Space3 ↦ w α * Real.exp (-A * ‖w‖ ^ 2) := by
  refine (((integrable_gaussian_space3 (half_pos hA)).const_mul (2 / A)).add
    (integrable_gaussian_space3 hA)).mono'
    (((continuous_pi_iff.mp (PiLp.continuous_ofLp 2 _) α).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))))
      |>.aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle : |w α| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w α
  rcases le_or_gt ‖w‖ 1 with hw1 | hw1
  · linarith [mul_le_of_le_one_left (Real.exp_pos (-A * ‖w‖ ^ 2)).le (hle.trans hw1),
      mul_nonneg (div_nonneg zero_le_two hA.le) (Real.exp_pos (-(A / 2) * ‖w‖ ^ 2)).le]
  · have hlin : (A / 2) * ‖w‖ ≤ Real.exp ((A / 2) * ‖w‖ ^ 2) := by
      nlinarith [Real.add_one_le_exp ((A / 2) * ‖w‖ ^ 2), sq_nonneg (‖w‖ - 1)]
    have hdiv : ‖w‖ * (Real.exp ((A / 2) * ‖w‖ ^ 2))⁻¹ ≤ 2 / A := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hA]; linarith
    have hexp : ‖w‖ * Real.exp (-A * ‖w‖ ^ 2) ≤ (2 / A) * Real.exp (-(A / 2) * ‖w‖ ^ 2) := by
      rw [show -A * ‖w‖ ^ 2 = -(A / 2) * ‖w‖ ^ 2 + -((A / 2) * ‖w‖ ^ 2) by ring, Real.exp_add,
        Real.exp_neg, show ‖w‖ * (Real.exp (-(A / 2) * ‖w‖ ^ 2) * (Real.exp ((A / 2) * ‖w‖ ^ 2))⁻¹)
          = (‖w‖ * (Real.exp ((A / 2) * ‖w‖ ^ 2))⁻¹) * Real.exp (-(A / 2) * ‖w‖ ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
    linarith [mul_le_mul_of_nonneg_right hle (Real.exp_pos (-A * ‖w‖ ^ 2)).le,
      Real.exp_pos (-A * ‖w‖ ^ 2)]

private lemma integral_shifted_gaussian_eq_one {A : ℝ} (hA : 0 < A) (u ubar : Space3) :
    ∫ w : Space3, (A / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-A * ‖u + w - ubar‖ ^ 2) = 1 := by
  rw [show (fun w : Space3 ↦ (A / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-A * ‖u + w - ubar‖ ^ 2)) =
      fun w ↦ (A / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-A * ‖w - (ubar - u)‖ ^ 2) from by
        ext w; congr 3; abel_nf,
    integral_sub_right_eq_self (fun z : Space3 ↦
      (A / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-A * ‖z‖ ^ 2)),
    integral_const_mul, integral_gaussian_space3 hA,
    ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ Real.pi_pos.ne', div_self hA.ne', Real.one_rpow]

private lemma integral_shifted_coord_gaussian_eq_zero (A : ℝ) (u ubar : Space3) (α : Fin 3) :
    ∫ w : Space3, (u α + w α - ubar α) *
      ((A / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-A * ‖u + w - ubar‖ ^ 2)) = 0 := by
  have hodd0 : ∫ z : Space3, z α * Real.exp (-A * ‖z‖ ^ 2) = 0 := by
    have hneg := integral_neg_eq_self (fun z : Space3 ↦ z α * Real.exp (-A * ‖z‖ ^ 2)) volume
    have h1 : (∫ z : Space3, (-z) α * Real.exp (-A * ‖-z‖ ^ 2)) =
        -(∫ z : Space3, z α * Real.exp (-A * ‖z‖ ^ 2)) := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [PiLp.neg_apply, norm_neg, neg_mul])
    linarith
  rw [show (fun w : Space3 ↦ (u α + w α - ubar α) *
      ((A / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-A * ‖u + w - ubar‖ ^ 2))) =
      fun w ↦ (A / Real.pi) ^ ((3 : ℝ) / 2) *
        ((w - (ubar - u)) α * Real.exp (-A * ‖w - (ubar - u)‖ ^ 2)) from by
        ext w; simp only [PiLp.sub_apply]; rw [show u + w - ubar = w - (ubar - u) by abel_nf]; ring,
    integral_sub_right_eq_self (fun z : Space3 ↦
      (A / Real.pi) ^ ((3 : ℝ) / 2) * (z α * Real.exp (-A * ‖z‖ ^ 2))),
    integral_const_mul, hodd0, mul_zero]

private lemma ae_ne_extXi {m : ℕ} (ξ : Fin m → Space3) :
    ∀ᵐ η : Space3 ∂volume, ∀ j : Fin (m + 1), η ≠ extXi ξ j := by
  rw [ae_iff, show {η : Space3 | ¬ ∀ j : Fin (m + 1), η ≠ extXi ξ j} =
    ⋃ j : Fin (m + 1), {extXi ξ j} by ext η; simp [not_forall, eq_comm]]
  exact measure_iUnion_null fun j ↦ measure_singleton _

private lemma fderiv_one_sub_exp_omega_xi {m : ℕ} {K A : ℝ} {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r) {ξ : Fin m → Space3} {η : Space3}
    (hne : ∀ j : Fin (m + 1), η ≠ extXi ξ j) (i : Fin m) (α : Fin 3) :
    fderiv ℝ (fun ξ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ' η)) ξ
      (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      -2 * A * K * Real.exp (-2 * A * K * omegaPotential Φ ξ η) *
        (Φ' ‖η - ξ i‖ * ((η α - ξ i α) / ‖η - ξ i‖)) := by
  let pr (k : Fin m) : (Fin m → Space3) →L[ℝ] Space3 := ContinuousLinearMap.proj (R := ℝ) k
  have hd_om : HasFDerivAt (fun ξ' : Fin m → Space3 ↦ omegaPotential Φ ξ' η)
      (∑ k : Fin m, ((Φ' ‖ξ k - η‖ / ‖ξ k - η‖) • innerSL ℝ (ξ k - η)).comp (pr k)) ξ := by
    refine ((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (hasFDerivAt_phi_norm_sub hΦ (by simpa [pr, extXi_succ] using (hne k.succ).symm)).comp ξ
        (pr k).hasFDerivAt).const_add (Φ ‖η‖)).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ' ↦ ?_)
    dsimp only [Function.comp_apply, pr, ContinuousLinearMap.proj_apply]
    rw [omegaPotential_def, Fin.sum_univ_succ, extXi_zero, sub_zero]
    exact congrArg (Φ ‖η‖ + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [extXi_succ, norm_sub_rev])
  rw [((hd_om.const_mul (-2 * A * K)).exp.const_sub (1 : ℝ)).fderiv]
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, pr]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp only [Pi.single_eq_same, inner_single_space3, PiLp.sub_apply, norm_sub_rev (ξ i) η]; ring

private lemma fderiv_one_sub_exp_omega_eta {m : ℕ} {K A : ℝ} {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r) {ξ : Fin m → Space3} {η : Space3}
    (hne : ∀ j : Fin (m + 1), η ≠ extXi ξ j) (α : Fin 3) :
    fderiv ℝ (fun η' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ η')) η
      (EuclideanSpace.single α (1 : ℝ)) =
      2 * A * K * Real.exp (-2 * A * K * omegaPotential Φ ξ η) *
        ∑ j : Fin (m + 1), Φ' ‖η - extXi ξ j‖ * ((η α - (extXi ξ j) α) / ‖η - extXi ξ j‖) := by
  have hd_om : HasFDerivAt (omegaPotential Φ ξ)
      (∑ j : Fin (m + 1), (Φ' ‖η - extXi ξ j‖ / ‖η - extXi ξ j‖) • innerSL ℝ (η - extXi ξ j)) η :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hasFDerivAt_phi_norm_sub hΦ (hne j)
  rw [((hd_om.const_mul (-2 * A * K)).exp.const_sub (1 : ℝ)).fderiv]
  simp only [neg_apply, smul_apply, sum_apply, innerSL_apply_apply, inner_single_space3,
    PiLp.sub_apply, smul_eq_mul]
  rw [show (∑ i : Fin (m + 1), Φ' ‖η - extXi ξ i‖ / ‖η - extXi ξ i‖ *
      (η α - (extXi ξ i) α)) =
    ∑ i : Fin (m + 1), Φ' ‖η - extXi ξ i‖ * ((η α - (extXi ξ i) α) / ‖η - extXi ξ i‖) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma fderiv_gibbsLocalPhi_u (K : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ) (ubar : Space3) {m : ℕ}
    (g : (Fin m → Space3) → ℝ) (u : Space3) (ξ v : Fin m → Space3) (α : Fin 3) :
    fderiv ℝ (fun u' ↦ gibbsLocalPhi K Φ ρ A ubar g u' ξ v) u (EuclideanSpace.single α (1 : ℝ)) =
      -2 * A * ((u α - ubar α) + ∑ i : Fin m, (u α + v i α - ubar α)) *
        gibbsLocalPhi K Φ ρ A ubar g u ξ v := by
  let C1 : ℝ := (A / Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2)
  let W : ℝ := K * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ j - extXi ξ k‖
  have hsq (c : Space3) : HasFDerivAt (fun u' : Space3 ↦ ‖u' - c‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (u - c)) u := by
    refine (((hasStrictFDerivAt_norm_sq (u - c)).hasFDerivAt.comp u
      ((hasFDerivAt_id u).sub_const c)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext w; simp
  have hsqi : ∀ i : Fin m, HasFDerivAt (fun u' : Space3 ↦ ‖u' + v i - ubar‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (u + v i - ubar)) u := fun i ↦
    (hsq (ubar - v i)).congr_of_eventuallyEq (Eventually.of_forall fun u' ↦ by
      dsimp only; congr 2; abel_nf) |>.congr_fderiv (by congr 2; abel_nf)
  have hE := (((hsq ubar).fun_add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsqi i)).add_const W).const_mul (-A)
  have htot := (((hE.exp.const_mul C1).mul_const (ρ ^ (m + 1))).mul_const (g ξ))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun u' ↦
      gibbsLocalPhi_def K Φ ρ A ubar g u' ξ v)
  rw [htot.fderiv]
  simp only [smul_apply, add_apply, sum_apply, innerSL_apply_apply, inner_single_space3,
    PiLp.sub_apply, PiLp.add_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, gibbsLocalPhi_def]
  rw [← Finset.mul_sum]; dsimp only [C1, W]; ring

private lemma fderiv_gibbsLocalPhi_v (K : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ) (ubar : Space3) {m : ℕ}
    (g : (Fin m → Space3) → ℝ) (u : Space3) (ξ v : Fin m → Space3) (i : Fin m) (α : Fin 3) :
    fderiv ℝ (fun v' ↦ gibbsLocalPhi K Φ ρ A ubar g u ξ v') v
      (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      -2 * A * (u α + v i α - ubar α) * gibbsLocalPhi K Φ ρ A ubar g u ξ v := by
  let C1 : ℝ := (A / Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2)
  let W : ℝ := K * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ j - extXi ξ k‖
  let pr (j : Fin m) : (Fin m → Space3) →L[ℝ] Space3 := ContinuousLinearMap.proj (R := ℝ) j
  have hsqj : ∀ j : Fin m, HasFDerivAt (fun v' : Fin m → Space3 ↦ ‖u + v' j - ubar‖ ^ 2)
      (((2 : ℕ) • innerSL ℝ (u + v j - ubar)).comp (pr j)) v := fun j ↦
    ((hasStrictFDerivAt_norm_sq (u + v j - ubar)).hasFDerivAt.comp v
      (((pr j).hasFDerivAt.const_add u).sub_const ubar)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hE := (((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hsqj j).const_add
    (‖u - ubar‖ ^ 2)).add_const W).const_mul (-A)
  have htot := (((hE.exp.const_mul C1).mul_const (ρ ^ (m + 1))).mul_const (g ξ))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun v' ↦
      gibbsLocalPhi_def K Φ ρ A ubar g u ξ v')
  rw [htot.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, gibbsLocalPhi_def, pr]
  have hsum : (∑ j : Fin m, (2 : ℝ) * ⟪u + v j - ubar,
      (Pi.single i (EuclideanSpace.single α (1 : ℝ)) : Fin m → Space3) j⟫_ℝ) =
      2 * (u α + v i α - ubar α) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [Pi.single_eq_same, inner_single_space3, PiLp.add_apply, PiLp.sub_apply]
  rw [hsum]; dsimp only [C1, W]; ring

private lemma fderiv_gibbsLocalPhi_snoc_v (K : ℝ) (Φ : ℝ → ℝ) (ρ A : ℝ) (ubar : Space3) {m : ℕ}
    (g_succ : (Fin (m + 1) → Space3) → ℝ) (u : Space3) (ξ v : Fin m → Space3)
    (η w : Space3) (i : Fin m) (α : Fin 3) :
    fderiv ℝ (fun v' ↦ gibbsLocalPhi K Φ ρ A ubar g_succ u (Fin.snoc ξ η) (Fin.snoc v' w)) v
      (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      -2 * A * (u α + v i α - ubar α) *
        gibbsLocalPhi K Φ ρ A ubar g_succ u (Fin.snoc ξ η) (Fin.snoc v w) := by
  let L : (Fin m → Space3) →L[ℝ] (Fin (m + 1) → Space3) :=
    ContinuousLinearMap.pi fun j : Fin (m + 1) ↦
      Fin.lastCases (motive := fun _ ↦ (Fin m → Space3) →L[ℝ] Space3) 0
        (fun k ↦ ContinuousLinearMap.proj (R := ℝ) k) j
  have hsnoc : HasFDerivAt (fun v' : Fin m → Space3 ↦ Fin.snoc v' w) L v :=
    (L.hasFDerivAt.add_const (Fin.snoc 0 w)).congr_of_eventuallyEq (Eventually.of_forall fun v' ↦ by
      ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [L])
  have hdiff : DifferentiableAt ℝ
      (fun v1 : Fin (m + 1) → Space3 ↦ gibbsLocalPhi K Φ ρ A ubar g_succ u (Fin.snoc ξ η) v1)
      (Fin.snoc v w) := by
    rw [show (fun v1 ↦ gibbsLocalPhi K Φ ρ A ubar g_succ u (Fin.snoc ξ η) v1) =
        fun v1 ↦ (A / Real.pi) ^ ((3 * ((m + 1 + 1 : ℕ) : ℝ)) / 2) *
          Real.exp (-A * (‖u - ubar‖ ^ 2 + (∑ j : Fin (m + 1), ‖u + v1 j - ubar‖ ^ 2) +
            K * ∑ j : Fin (m + 2), ∑ k ∈ Finset.univ.erase j,
              Φ ‖extXi (Fin.snoc ξ η) j - extXi (Fin.snoc ξ η) k‖)) *
          ρ ^ (m + 2) * g_succ (Fin.snoc ξ η) from by ext v1; rw [gibbsLocalPhi_def]]
    refine (((Real.differentiable_exp.comp ?_).const_mul _).mul_const _).mul_const _
      |>.differentiableAt
    exact (((differentiable_const _).add (Differentiable.fun_sum fun j _ ↦
      ((differentiable_const u).add (differentiable_apply j)).sub_const ubar |>.norm_sq ℝ))
      |>.add_const _).const_mul _
  change (fderiv ℝ ((fun v1 ↦ gibbsLocalPhi K Φ ρ A ubar g_succ u (Fin.snoc ξ η) v1) ∘
    fun v' ↦ Fin.snoc v' w) v) _ = _
  rw [(hdiff.hasFDerivAt.comp v hsnoc).fderiv, ContinuousLinearMap.comp_apply,
    show L (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      Pi.single i.castSucc (EuclideanSpace.single α (1 : ℝ)) from by
        ext j; refine Fin.lastCases (by simp [L, (Fin.castSucc_ne_last i).symm]) (fun k ↦ ?_) j
        by_cases hk : k = i
        · subst hk; simp [L]
        · simp [L, hk, Fin.castSucc_inj.not.mpr hk],
    fderiv_gibbsLocalPhi_v, Fin.snoc_castSucc]

private lemma gibbsLocalPhi_snoc_eq (K : ℝ) {Φ : ℝ → ℝ} {ρ A : ℝ} (hA : 0 < A)
    (ubar : Space3) {m : ℕ} (g_succ : (Fin (m + 1) → Space3) → ℝ)
    (u : Space3) (ξ v : Fin m → Space3) (η w : Space3) :
    gibbsLocalPhi K Φ ρ A ubar g_succ u (Fin.snoc ξ η) (Fin.snoc v w) =
      gibbsBase K Φ ρ A ubar u ξ v *
        (ρ * Real.exp (-2 * A * K * omegaPotential Φ ξ η) * g_succ (Fin.snoc ξ η)) *
        ((A / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-A * ‖u + w - ubar‖ ^ 2)) := by
  rw [gibbsLocalPhi_def, gibbsBase, extXi_snoc_pair_sum_eq, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [show (A / Real.pi) ^ ((3 * ((m + 1 + 1 : ℕ) : ℝ)) / 2) =
      (A / Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2) * (A / Real.pi) ^ ((3 : ℝ) / 2) from by
        rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring,
    show Real.exp (-A * (‖u - ubar‖ ^ 2 + ((∑ i : Fin m, ‖u + v i - ubar‖ ^ 2) +
          ‖u + w - ubar‖ ^ 2) +
        K * ((∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ j - extXi ξ k‖) +
          2 * omegaPotential Φ ξ η))) =
      Real.exp (-A * (‖u - ubar‖ ^ 2 + (∑ i : Fin m, ‖u + v i - ubar‖ ^ 2) +
        K * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ j - extXi ξ k‖)) *
      Real.exp (-2 * A * K * omegaPotential Φ ξ η) * Real.exp (-A * ‖u + w - ubar‖ ^ 2) from by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring,
    pow_succ ρ (m + 1)]; ring

/-- **Theorem `\label{thm:gl}`** (`(7.1) ↔ (7.3)`): Under the Gibbs equilibrium ansatz `(6.1)` with
`0 < ρ`, `0 < A`, `0 < D`, pairwise-distinct relative positions `(0, ξ₁, …, ξₘ)`, differentiable
`g_l` at `ξ`, and integrable `(l + 1)`-st particle interaction terms, `gibbsLocalPhi` satisfies the
limiting hierarchy `(7.1)` for all velocities `(u, v)` if and only if `(g_l, g_{l+1})` satisfies
both spatial correlation equations of `(7.3)` at `ξ`. -/
theorem gibbsLocalPhi_satisfiesLimitingHierarchy_iff {K ρ D A : ℝ} {Φ Φ' : ℝ → ℝ}
    (hρ : 0 < ρ) (hA : 0 < A) (hD : 0 < D) (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    (ubar : Space3) {m : ℕ} (g_l : (Fin m → Space3) → ℝ)
    (g_succ : (Fin (m + 1) → Space3) → ℝ) {ξ : Fin m → Space3}
    (hdist : Function.Injective (extXi ξ)) (hg_diff : DifferentiableAt ℝ g_l ξ)
    (hint : ∀ (j : Fin (m + 1)) (α : Fin 3),
      Integrable fun η : Space3 ↦ g_succ (Fin.snoc ξ η) *
        Real.exp (-2 * A * K * omegaPotential Φ ξ η) *
        (Φ' ‖η - extXi ξ j‖ * ((η α - (extXi ξ j) α) / ‖η - extXi ξ j‖))) :
    (∀ (u : Space3) (v : Fin m → Space3),
      SatisfiesLimitingHierarchy K D Φ'
        (gibbsLocalPhi K Φ ρ A ubar g_l) (gibbsLocalPhi K Φ ρ A ubar g_succ) u ξ v) ↔
    SatisfiesCorrelationSystem K ρ D A Φ g_l g_succ ξ := by
  have hP_pos : ∀ u v, 0 < gibbsBase K Φ ρ A ubar u ξ v := fun u v ↦ by
    dsimp [gibbsBase]; positivity
  obtain ⟨L_W, hLW, hLW_apply⟩ := hasFDerivAt_pair_sum_xi (K := K) hΦ hdist
  have hlhs : ∀ (u : Space3) (v : Fin m → Space3),
      limitingHierarchyLHS K Φ' (gibbsLocalPhi K Φ ρ A ubar g_l) u ξ v =
        gibbsBase K Φ ρ A ubar u ξ v * ∑ α : Fin 3, ∑ i : Fin m,
          v i α * fderiv ℝ g_l ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) := fun u v ↦ by
    rw [limitingHierarchyLHS_def]
    have hfxi : ∀ (i : Fin m) (α : Fin 3),
        fderiv ℝ (fun ξ' ↦ gibbsLocalPhi K Φ ρ A ubar g_l u ξ' v) ξ
          (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
        2 * A * hierForceBi K Φ' ξ i α * gibbsLocalPhi K Φ ρ A ubar g_l u ξ v +
          gibbsBase K Φ ρ A ubar u ξ v *
            fderiv ℝ g_l ξ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) := fun i α ↦ by
      let C_uv : ℝ := (A / Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ)) / 2) *
        Real.exp (-A * (‖u - ubar‖ ^ 2 + ∑ j : Fin m, ‖u + v j - ubar‖ ^ 2)) * ρ ^ (m + 1)
      have hbase_eq : ∀ ξ', gibbsBase K Φ ρ A ubar u ξ' v = C_uv * Real.exp (-A *
          (K * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ' j - extXi ξ' k‖)) :=
        fun ξ' ↦ by
          dsimp only [gibbsBase, C_uv]
          rw [show -A * (‖u - ubar‖ ^ 2 + (∑ j : Fin m, ‖u + v j - ubar‖ ^ 2) +
              K * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ' j - extXi ξ' k‖) =
            -A * (‖u - ubar‖ ^ 2 + ∑ j : Fin m, ‖u + v j - ubar‖ ^ 2) + -A *
              (K * ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, Φ ‖extXi ξ' j - extXi ξ' k‖)
            by ring, Real.exp_add]; ring
      have hd_base := (((hLW.const_mul (-A)).exp).const_mul C_uv).congr_of_eventuallyEq
        (Eventually.of_forall fun ξ' ↦ hbase_eq ξ')
      rw [((hd_base.mul hg_diff.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun ξ' ↦
          gibbsLocalPhi_eq_base_mul K Φ ρ A ubar g_l u ξ' v)).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hLW_apply i α, gibbsLocalPhi_eq_base_mul]
      rw [hbase_eq ξ]; ring
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [fderiv_gibbsLocalPhi_u, Finset.mul_sum]
    simp_rw [fderiv_gibbsLocalPhi_v, hfxi, gibbsLocalPhi_eq_base_mul]
    set P := gibbsBase K Φ ρ A ubar u ξ v
    rw [show ∑ i : Fin m, (v i α * (2 * A * hierForceBi K Φ' ξ i α * (P * g_l ξ) +
          P * fderiv ℝ g_l ξ (Pi.single i (EuclideanSpace.single α 1))) +
        (hierForceBi K Φ' ξ i α - hierForceB0 K Φ' ξ α) *
          (-2 * A * (u α + v i α - ubar α) * (P * g_l ξ))) =
      ∑ i : Fin m, (-2 * A * (P * g_l ξ) * (u α - ubar α) * hierForceBi K Φ' ξ i α +
        2 * A * (P * g_l ξ) * hierForceB0 K Φ' ξ α * (u α + v i α - ubar α) +
        P * (v i α * fderiv ℝ g_l ξ (Pi.single i (EuclideanSpace.single α 1)))) from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination
      -2 * A * (P * g_l ξ) * (u α - ubar α) * hierForceB0_add_sum_hierForceBi K Φ' ξ α
  have hrhs : ∀ (u : Space3) (v : Fin m → Space3),
      limitingHierarchyRHS K D Φ' (gibbsLocalPhi K Φ ρ A ubar g_succ) u ξ v =
        gibbsBase K Φ ρ A ubar u ξ v * (∑ α : Fin 3,
          ((u α - ubar α) * ((ρ / D) * ∫ η : Space3, g_succ (Fin.snoc ξ η) *
              fderiv ℝ (fun η' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ η')) η
                (EuclideanSpace.single α (1 : ℝ))) +
            ∑ i : Fin m, v i α * (-(ρ / D) * ∫ η : Space3, g_succ (Fin.snoc ξ η) *
              fderiv ℝ (fun ξ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ' η)) ξ
                (Pi.single i (EuclideanSpace.single α (1 : ℝ)))))) := fun u v ↦ by
    rw [limitingHierarchyRHS_def]
    set P := gibbsBase K Φ ρ A ubar u ξ v
    let F_eta (j : Fin (m + 1)) (α : Fin 3) (η : Space3) : ℝ :=
      g_succ (Fin.snoc ξ η) * Real.exp (-2 * A * K * omegaPotential Φ ξ η) *
        (Φ' ‖η - extXi ξ j‖ * ((η α - (extXi ξ j) α) / ‖η - extXi ξ j‖))
    let G_w (w : Space3) : ℝ :=
      (A / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-A * ‖u + w - ubar‖ ^ 2)
    let H_w (α : Fin 3) (w : Space3) : ℝ := (u α + w α - ubar α) * G_w w
    have hGw_int : Integrable G_w := by
      rw [show G_w = fun w ↦ (A / Real.pi) ^ ((3 : ℝ) / 2) *
          Real.exp (-A * ‖w - (ubar - u)‖ ^ 2) from by ext w; dsimp only [G_w]; congr 3; abel_nf]
      exact ((integrable_gaussian_space3 hA).const_mul _).comp_sub_right (ubar - u)
    have hHw_int : ∀ α : Fin 3, Integrable (H_w α) := fun α ↦ by
      rw [show H_w α = fun w ↦ (A / Real.pi) ^ ((3 : ℝ) / 2) *
          ((w - (ubar - u)) α * Real.exp (-A * ‖w - (ubar - u)‖ ^ 2)) from by
            ext w; dsimp only [H_w, G_w]; simp only [PiLp.sub_apply]
            rw [show u + w - ubar = w - (ubar - u) by abel_nf]; ring]
      exact ((integrable_coord_mul_gaussian_space3 hA α).const_mul _).comp_sub_right (ubar - u)
    have hpt : ∀ (p : Space3 × Space3) (α : Fin 3),
        Φ' ‖p.1‖ * (p.1 α / ‖p.1‖) *
            fderiv ℝ (fun u' ↦ gibbsLocalPhi K Φ ρ A ubar g_succ u'
              (Fin.snoc ξ p.1) (Fin.snoc v p.2)) u (EuclideanSpace.single α (1 : ℝ)) +
          ∑ i : Fin m,
            (Φ' ‖p.1 - ξ i‖ * ((p.1 α - ξ i α) / ‖p.1 - ξ i‖) - Φ' ‖p.1‖ * (p.1 α / ‖p.1‖)) *
              fderiv ℝ (fun v' ↦ gibbsLocalPhi K Φ ρ A ubar g_succ u
                (Fin.snoc ξ p.1) (Fin.snoc v' p.2)) v
                (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
        (-2 * A * ρ * P) * (((u α - ubar α) * ∑ j : Fin (m + 1), F_eta j α p.1 +
          ∑ i : Fin m, v i α * F_eta i.succ α p.1) * G_w p.2 + F_eta 0 α p.1 * H_w α p.2) :=
      fun p α ↦ by
        rw [fderiv_gibbsLocalPhi_u, Fin.sum_univ_castSucc]
        simp_rw [fderiv_gibbsLocalPhi_snoc_v, Fin.snoc_castSucc, Fin.snoc_last]
        rw [gibbsLocalPhi_snoc_eq K hA ubar g_succ u ξ v p.1 p.2, Fin.sum_univ_succ]
        set Q := P * (ρ * Real.exp (-2 * A * K * omegaPotential Φ ξ p.1) *
          g_succ (Fin.snoc ξ p.1)) * ((A / Real.pi) ^ ((3 : ℝ) / 2) *
          Real.exp (-A * ‖u + p.2 - ubar‖ ^ 2))
        set c0 := Φ' ‖p.1‖ * (p.1 α / ‖p.1‖)
        let ci (i : Fin m) := Φ' ‖p.1 - ξ i‖ * ((p.1 α - ξ i α) / ‖p.1 - ξ i‖)
        have hcanc : c0 * (-2 * A * ((u α - ubar α) + ((∑ i : Fin m, (u α + v i α - ubar α)) +
              (u α + p.2 α - ubar α))) * Q) +
            ∑ i : Fin m, (ci i - c0) * (-2 * A * (u α + v i α - ubar α) * Q) =
            c0 * (-2 * A * ((u α - ubar α) + (u α + p.2 α - ubar α)) * Q) +
              ∑ i : Fin m, ci i * (-2 * A * (u α + v i α - ubar α) * Q) := by
          have hsub : (∑ i : Fin m, (ci i - c0) * (-2 * A * (u α + v i α - ubar α) * Q)) =
              (∑ i : Fin m, ci i * (-2 * A * (u α + v i α - ubar α) * Q)) -
                c0 * (-2 * A * (∑ i : Fin m, (u α + v i α - ubar α)) * Q) := by
            simp_rw [sub_mul]
            rw [Finset.sum_sub_distrib]
            congr 1
            rw [show c0 * (-2 * A * (∑ i : Fin m, (u α + v i α - ubar α)) * Q) =
              (c0 * (-2 * A) * Q) * ∑ i : Fin m, (u α + v i α - ubar α) from by ring,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsub]; ring
        have hsum_ci : (∑ i : Fin m, ci i * (-2 * A * (u α + v i α - ubar α) * Q)) =
            (-2 * A * ρ * P * G_w p.2) * ((u α - ubar α) * ∑ i : Fin m, F_eta i.succ α p.1) +
              (-2 * A * ρ * P * G_w p.2) * ∑ i : Fin m, v i α * F_eta i.succ α p.1 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [Q, G_w, F_eta, ci]; rw [extXi_succ]; ring
        have hF0 : F_eta 0 α p.1 = g_succ (Fin.snoc ξ p.1) *
            Real.exp (-2 * A * K * omegaPotential Φ ξ p.1) * c0 := by
          dsimp only [F_eta, c0]; rw [extXi_zero, sub_zero, PiLp.zero_apply, sub_zero]
        change c0 * (-2 * A * ((u α - ubar α) + ((∑ i : Fin m, (u α + v i α - ubar α)) +
            (u α + p.2 α - ubar α))) * Q) +
          ∑ i : Fin m, (ci i - c0) * (-2 * A * (u α + v i α - ubar α) * Q) = _
        rw [hcanc, hsum_ci, hF0]
        dsimp only [Q, G_w, H_w, c0]; ring
    simp_rw [hpt]
    have hint_A : ∀ α : Fin 3, Integrable (fun η : Space3 ↦
        (u α - ubar α) * ∑ j : Fin (m + 1), F_eta j α η +
          ∑ i : Fin m, v i α * F_eta i.succ α η) := fun α ↦
      ((integrable_finsetSum _ fun j _ ↦ hint j α).const_mul _).add
        (integrable_finsetSum _ fun i _ ↦ (hint i.succ α).const_mul _)
    have hint_term : ∀ α : Fin 3, Integrable (fun p : Space3 × Space3 ↦
        (-2 * A * ρ * P) * (((u α - ubar α) * ∑ j : Fin (m + 1), F_eta j α p.1 +
          ∑ i : Fin m, v i α * F_eta i.succ α p.1) * G_w p.2 + F_eta 0 α p.1 * H_w α p.2)) :=
      fun α ↦ by
        rw [Measure.volume_eq_prod]
        exact (((hint_A α).mul_prod hGw_int).add ((hint 0 α).mul_prod (hHw_int α))).const_mul _
    rw [integral_finsetSum _ fun α _ ↦ hint_term α, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_const_mul, Measure.volume_eq_prod,
      integral_add ((hint_A α).mul_prod hGw_int) ((hint 0 α).mul_prod (hHw_int α)),
      integral_prod_mul (f := fun η ↦ (u α - ubar α) * ∑ j : Fin (m + 1), F_eta j α η +
        ∑ i : Fin m, v i α * F_eta i.succ α η) (g := G_w),
      integral_prod_mul (f := F_eta 0 α) (g := H_w α),
      show ∫ w : Space3, G_w w = 1 from integral_shifted_gaussian_eq_one hA u ubar,
      show ∫ w : Space3, H_w α w = 0 from integral_shifted_coord_gaussian_eq_zero A u ubar α,
      mul_one, mul_zero, add_zero,
      integral_add ((integrable_finsetSum _ fun j _ ↦ hint j α).const_mul _)
        (integrable_finsetSum _ fun i _ ↦ (hint i.succ α).const_mul _),
      integral_const_mul,
      integral_finsetSum (Finset.univ : Finset (Fin m)) fun i _ ↦ (hint i.succ α).const_mul _]
    simp_rw [integral_const_mul]
    have hae_eta : (∫ η : Space3, g_succ (Fin.snoc ξ η) *
          fderiv ℝ (fun η' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ η')) η
            (EuclideanSpace.single α (1 : ℝ))) =
        2 * A * K * ∫ η : Space3, ∑ j : Fin (m + 1), F_eta j α η := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((ae_ne_extXi ξ).mono fun η hne ↦ ?_)
      dsimp only [F_eta]
      rw [fderiv_one_sub_exp_omega_eta hΦ hne α, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hae_xi : ∀ i : Fin m, (∫ η : Space3, g_succ (Fin.snoc ξ η) *
          fderiv ℝ (fun ξ' ↦ 1 - Real.exp (-2 * A * K * omegaPotential Φ ξ' η)) ξ
            (Pi.single i (EuclideanSpace.single α (1 : ℝ)))) =
        -2 * A * K * ∫ η : Space3, F_eta i.succ α η := fun i ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae ((ae_ne_extXi ξ).mono fun η hne ↦ ?_)
      dsimp only [F_eta]; rw [fderiv_one_sub_exp_omega_xi hΦ hne i α, extXi_succ]; ring
    rw [hae_eta]; simp_rw [hae_xi]
    rw [show ∑ i : Fin m, v i α * (-(ρ / D) * (-2 * A * K * ∫ η : Space3, F_eta i.succ α η)) =
        (2 * A * K * ρ / D) * ∑ i : Fin m, v i α * ∫ η : Space3, F_eta i.succ α η from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring
  simp_rw [satisfiesLimitingHierarchy_iff, hlhs, hrhs, satisfiesCorrelationSystem_iff]
  constructor
  · intro h_all; refine ⟨fun i α ↦ ?_, fun α ↦ ?_⟩
    · have hc := mul_left_cancel₀ (hP_pos ubar _).ne'
        (h_all ubar (Pi.single i (EuclideanSpace.single α (1 : ℝ))))
      have hsingle (F : Fin m → Fin 3 → ℝ) :
          (∑ β : Fin 3, ∑ j : Fin m,
            (Pi.single i (EuclideanSpace.single α (1 : ℝ)) : Fin m → Space3) j β * F j β) =
          F i α := by
        rw [Finset.sum_eq_single α (fun β _ hβ ↦ Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj : j = i
          · subst hj; simp [hβ]
          · simp [Pi.single_eq_of_ne hj])
          (fun hα ↦ absurd (Finset.mem_univ α) hα),
          Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp
      simp only [sub_self, zero_mul, zero_add] at hc; rwa [hsingle, hsingle] at hc
    · have hc := mul_left_cancel₀ (hP_pos _ 0).ne'
        (h_all (ubar + EuclideanSpace.single α (1 : ℝ)) 0)
      simp only [Pi.zero_apply, PiLp.zero_apply, PiLp.add_apply, add_sub_cancel_left, zero_mul,
        Finset.sum_const_zero, add_zero] at hc
      rw [Finset.sum_eq_single α (fun β _ hβ ↦ by simp [hβ])
        (fun hα ↦ absurd (Finset.mem_univ α) hα)] at hc
      simp only [PiLp.single_apply, ↓reduceIte, one_mul] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left (div_pos hρ hD).ne'
  · rintro ⟨h1, h2⟩ u v
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [h2 α, mul_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h1 i α]

end

end Papers.arxiv_2608_10612
