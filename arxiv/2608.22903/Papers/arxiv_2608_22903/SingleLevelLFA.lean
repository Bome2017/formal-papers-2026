module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2608_22903.NedelecBlended
public import Papers.arxiv_2608_22903.ThreeGridCycle

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Single-Level Local Fourier Analysis: Periodic Assembly and Blended Edge Symbols

This module formalizes under standard Lean axioms the translation-invariant periodic Maxwell
assembly on `PeriodicEdgeIdx N₁ N₂ N₃`, the edge-centered Fourier modes `edgeFourierMode`, the
$3 \times 3$ blended edge Fourier symbols $\widehat C_h(\bm\theta)$, $\widehat M_h(\bm\theta)$,
and $\widehat A_h^\sigma(\bm\theta)$, their positivity and Hermitianity properties, and the exact
diagonalization of `periodicMassMatrix`, `periodicCurlCurlMatrix`, `periodicPhysicalMatrix`, and
`periodicShiftedMatrix` on `edgeFourierMode`. The cross-product factorization and Proposition 4.1
Maxwell branches live in `Papers.arxiv_2608_22903.EdgeSymbolBranches`.

## Main declarations

- Periodic assembly: `periodicElemAssemble`, `periodicCurlCurlMatrix`, `periodicMassMatrix`,
  `periodicPhysicalMatrix`, `periodicShiftedMatrix`, `cellOffset`.
- Edge-centered Fourier modes and symbols: `edgeFourierMode`, `IsPeriodicGridFreq`,
  `oneDimMassSymbol`, `curlSymbol`, `curlSymbolVec`, `curlSymbolMatrix`, `faceMassSymbol`,
  `edgeMassSymbolDiag`, `edgeCurlCurlSymbol`, `edgeMassSymbol`, `edgeMaxwellSymbol`,
  `edgeSymbolBranchLambda`, `isPosDef_edgeMassSymbol`, `isHermitian_edgeMassSymbol`,
  `isHermitian_edgeCurlCurlSymbol`, `isPosSemidef_edgeCurlCurlSymbol`.
- Periodic Fourier action: `edgeHalfShift`, `edgePhaseFactor`,
  `periodicElemAssemble_mulVec_edgeFourierMode`, `periodicMassMatrix_mulVec_edgeFourierMode`,
  `periodicCurlCurlMatrix_mulVec_edgeFourierMode`, `periodicPhysicalMatrix_mulVec_edgeFourierMode`,
  `periodicShiftedMatrix_mulVec_edgeFourierMode`.

## Source correspondence

- `maxwell3g.tex`, `\label{sec:lfa-single-level}` (lines
  466--620, `\label{eq:lfa-edge-fourier-mode}` -- `\label{eq:lfa-maxwell-branches}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22903

open Complex Matrix Electromagnetism
open scoped ComplexOrder Matrix

/-! ### 1. Periodic Stencil Assembly of the Blended Element Matrices -/

section PeriodicAssembly

/-- Periodic elementwise assembly of a `12 × 12` local `CubeEdge` matrix on an `N₁ × N₂ × N₃`
periodic Cartesian mesh via `cellEdgeToGlobal`. -/
noncomputable def periodicElemAssemble (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (Kmat : Matrix CubeEdge CubeEdge ℂ) :
    Matrix (PeriodicEdgeIdx N₁ N₂ N₃) (PeriodicEdgeIdx N₁ N₂ N₃) ℂ :=
  ∑ j₁ : ZMod N₁, ∑ j₂ : ZMod N₂, ∑ j₃ : ZMod N₃,
    Matrix.of fun p q ↦
      ∑ ei : CubeEdge, ∑ ej : CubeEdge,
        if cellEdgeToGlobal j₁ j₂ j₃ ei = p ∧ cellEdgeToGlobal j₁ j₂ j₃ ej = q then
          Kmat ei ej
        else 0

lemma periodicElemAssemble_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (Kmat : Matrix CubeEdge CubeEdge ℂ) :
    periodicElemAssemble N₁ N₂ N₃ Kmat =
      ∑ j₁ : ZMod N₁, ∑ j₂ : ZMod N₂, ∑ j₃ : ZMod N₃,
        Matrix.of fun p q ↦
          ∑ ei : CubeEdge, ∑ ej : CubeEdge,
            if cellEdgeToGlobal j₁ j₂ j₃ ei = p ∧ cellEdgeToGlobal j₁ j₂ j₃ ej = q then
              Kmat ei ej
            else 0 := rfl

/-- Assembled periodic curl--curl matrix `C_h` from `elemCurlCurlMatrix τ h`. -/
noncomputable def periodicCurlCurlMatrix (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (τ h : ℝ) : Matrix (PeriodicEdgeIdx N₁ N₂ N₃) (PeriodicEdgeIdx N₁ N₂ N₃) ℂ :=
  periodicElemAssemble N₁ N₂ N₃ (elemCurlCurlMatrix τ h)

lemma periodicCurlCurlMatrix_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (τ h : ℝ) :
    periodicCurlCurlMatrix N₁ N₂ N₃ τ h =
      periodicElemAssemble N₁ N₂ N₃ (elemCurlCurlMatrix τ h) := rfl

/-- Assembled periodic mass matrix `M_h` from `elemMassMatrix τ h`. -/
noncomputable def periodicMassMatrix (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (τ h : ℝ) : Matrix (PeriodicEdgeIdx N₁ N₂ N₃) (PeriodicEdgeIdx N₁ N₂ N₃) ℂ :=
  periodicElemAssemble N₁ N₂ N₃ (elemMassMatrix τ h)

lemma periodicMassMatrix_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (τ h : ℝ) :
    periodicMassMatrix N₁ N₂ N₃ τ h =
      periodicElemAssemble N₁ N₂ N₃ (elemMassMatrix τ h) := rfl

/-- Assembled periodic physical Maxwell operator `A_h = C_h - k₀² M_h`. -/
noncomputable def periodicPhysicalMatrix (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (τ h k₀ : ℝ) : Matrix (PeriodicEdgeIdx N₁ N₂ N₃) (PeriodicEdgeIdx N₁ N₂ N₃) ℂ :=
  physicalLevelMatrix (periodicCurlCurlMatrix N₁ N₂ N₃ τ h)
    (periodicMassMatrix N₁ N₂ N₃ τ h) k₀

lemma periodicPhysicalMatrix_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (τ h k₀ : ℝ) :
    periodicPhysicalMatrix N₁ N₂ N₃ τ h k₀ =
      physicalLevelMatrix (periodicCurlCurlMatrix N₁ N₂ N₃ τ h)
        (periodicMassMatrix N₁ N₂ N₃ τ h) k₀ := rfl

/-- Assembled periodic complex-shifted Maxwell operator `B_h^σ = C_h - (1 + iσ) k₀² M_h`. -/
noncomputable def periodicShiftedMatrix (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (τ h k₀ σ : ℝ) : Matrix (PeriodicEdgeIdx N₁ N₂ N₃) (PeriodicEdgeIdx N₁ N₂ N₃) ℂ :=
  shiftedLevelMatrix (periodicCurlCurlMatrix N₁ N₂ N₃ τ h)
    (periodicMassMatrix N₁ N₂ N₃ τ h) k₀ σ

lemma periodicShiftedMatrix_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (τ h k₀ σ : ℝ) :
    periodicShiftedMatrix N₁ N₂ N₃ τ h k₀ σ =
      shiftedLevelMatrix (periodicCurlCurlMatrix N₁ N₂ N₃ τ h)
        (periodicMassMatrix N₁ N₂ N₃ τ h) k₀ σ := rfl

lemma periodicElemAssemble_mulVec_apply (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (Kmat : Matrix CubeEdge CubeEdge ℂ) (u : PeriodicEdgeIdx N₁ N₂ N₃ → ℂ)
    (p : PeriodicEdgeIdx N₁ N₂ N₃) :
    (periodicElemAssemble N₁ N₂ N₃ Kmat *ᵥ u) p =
      ∑ j₁ : ZMod N₁, ∑ j₂ : ZMod N₂, ∑ j₃ : ZMod N₃,
        ∑ ei : CubeEdge, ∑ ej : CubeEdge,
          if cellEdgeToGlobal j₁ j₂ j₃ ei = p then
            Kmat ei ej * u (cellEdgeToGlobal j₁ j₂ j₃ ej)
          else 0 := by
  simp only [periodicElemAssemble_def, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ei _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ej _ ↦ ?_
  by_cases hi : cellEdgeToGlobal j₁ j₂ j₃ ei = p
  · simp only [hi, true_and, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  · simp only [hi, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

/-- Grid-cell index offset `(Δj₁, Δj₂, Δj₃) ∈ {0, 1}³` of a local cube edge `ei : CubeEdge`. -/
def cellOffset (ei : CubeEdge) : ℕ × ℕ × ℕ :=
  if ei.1 = 0 then (0, ei.2.1.val, ei.2.2.val)
  else if ei.1 = 1 then (ei.2.1.val, 0, ei.2.2.val)
  else (ei.2.1.val, ei.2.2.val, 0)

@[simp] lemma cellOffset_zero (α β : Fin 2) :
    cellOffset (0, α, β) = (0, α.val, β.val) := rfl

@[simp] lemma cellOffset_one (α β : Fin 2) :
    cellOffset (1, α, β) = (α.val, 0, β.val) := rfl

@[simp] lemma cellOffset_two (α β : Fin 2) :
    cellOffset (2, α, β) = (α.val, β.val, 0) := rfl

private lemma cellEdgeToGlobal_eq_iff {N₁ N₂ N₃ : ℕ} (j₁ m₁ : ZMod N₁) (j₂ m₂ : ZMod N₂)
    (j₃ m₃ : ZMod N₃) (ei : CubeEdge) (r : Fin 3) :
    cellEdgeToGlobal j₁ j₂ j₃ ei = (r, m₁, m₂, m₃) ↔
      ei.1 = r ∧
        j₁ = m₁ - ((cellOffset ei).1 : ZMod N₁) ∧
        j₂ = m₂ - ((cellOffset ei).2.1 : ZMod N₂) ∧
        j₃ = m₃ - ((cellOffset ei).2.2 : ZMod N₃) := by
  rcases ei with ⟨r₀, α, β⟩
  have hr₀ : r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 := by fin_cases r₀ <;> simp
  rcases hr₀ with rfl | rfl | rfl
  · rw [cellEdgeToGlobal_zero, cellOffset_zero]
    simp only [Prod.mk.injEq, Nat.cast_zero, sub_zero]
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, eq_sub_of_add_eq h2, eq_sub_of_add_eq h3⟩,
      fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, add_eq_of_eq_sub h2, add_eq_of_eq_sub h3⟩⟩
  · rw [cellEdgeToGlobal_one, cellOffset_one]
    simp only [Prod.mk.injEq, Nat.cast_zero, sub_zero]
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, eq_sub_of_add_eq h1, h2, eq_sub_of_add_eq h3⟩,
      fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, add_eq_of_eq_sub h1, h2, add_eq_of_eq_sub h3⟩⟩
  · rw [cellEdgeToGlobal_two, cellOffset_two]
    simp only [Prod.mk.injEq, Nat.cast_zero, sub_zero]
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, eq_sub_of_add_eq h1, eq_sub_of_add_eq h2, h3⟩,
      fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, add_eq_of_eq_sub h1, add_eq_of_eq_sub h2, h3⟩⟩

lemma periodicElemAssemble_mulVec_edge_sum (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (Kmat : Matrix CubeEdge CubeEdge ℂ) (u : PeriodicEdgeIdx N₁ N₂ N₃ → ℂ)
    (r : Fin 3) (m₁ : ZMod N₁) (m₂ : ZMod N₂) (m₃ : ZMod N₃) :
    (periodicElemAssemble N₁ N₂ N₃ Kmat *ᵥ u) (r, m₁, m₂, m₃) =
      ∑ ei ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = r), ∑ ej : CubeEdge,
        Kmat ei ej * u (cellEdgeToGlobal
          (m₁ - ((cellOffset ei).1 : ZMod N₁))
          (m₂ - ((cellOffset ei).2.1 : ZMod N₂))
          (m₃ - ((cellOffset ei).2.2 : ZMod N₃)) ej) := by
  rw [periodicElemAssemble_mulVec_apply]
  have hswap :
      (∑ x : ZMod N₁, ∑ x₁ : ZMod N₂, ∑ x₂ : ZMod N₃, ∑ ei : CubeEdge, ∑ ej : CubeEdge,
          if cellEdgeToGlobal x x₁ x₂ ei = (r, m₁, m₂, m₃) then
            Kmat ei ej * u (cellEdgeToGlobal x x₁ x₂ ej)
          else 0) =
      ∑ ei : CubeEdge, ∑ j₁ : ZMod N₁, ∑ j₂ : ZMod N₂, ∑ j₃ : ZMod N₃, ∑ ej : CubeEdge,
        if cellEdgeToGlobal j₁ j₂ j₃ ei = (r, m₁, m₂, m₃) then
          Kmat ei ej * u (cellEdgeToGlobal j₁ j₂ j₃ ej)
        else 0 := by
    have hswap1 : ∀ (g : ZMod N₃ → CubeEdge → ℂ),
        (∑ j₃ : ZMod N₃, ∑ ei : CubeEdge, g j₃ ei) = ∑ ei : CubeEdge, ∑ j₃ : ZMod N₃, g j₃ ei :=
      fun _ ↦ Finset.sum_comm
    have hswap2 : ∀ (g : ZMod N₂ → CubeEdge → ℂ),
        (∑ j₂ : ZMod N₂, ∑ ei : CubeEdge, g j₂ ei) = ∑ ei : CubeEdge, ∑ j₂ : ZMod N₂, g j₂ ei :=
      fun _ ↦ Finset.sum_comm
    have hswap3 : ∀ (g : ZMod N₁ → CubeEdge → ℂ),
        (∑ j₁ : ZMod N₁, ∑ ei : CubeEdge, g j₁ ei) = ∑ ei : CubeEdge, ∑ j₁ : ZMod N₁, g j₁ ei :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap1, hswap2, hswap3]
  rw [hswap, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ei _ ↦ ?_
  by_cases hr : ei.1 = r
  · simp only [hr, ↓reduceIte]
    have h1 : ∀ (j₁ : ZMod N₁) (j₂ : ZMod N₂) (j₃ : ZMod N₃),
        (cellEdgeToGlobal j₁ j₂ j₃ ei = (r, m₁, m₂, m₃)) ↔
          (j₁ = m₁ - ((cellOffset ei).1 : ZMod N₁) ∧
            j₂ = m₂ - ((cellOffset ei).2.1 : ZMod N₂) ∧
            j₃ = m₃ - ((cellOffset ei).2.2 : ZMod N₃)) := fun j₁ j₂ j₃ ↦ by
      rw [cellEdgeToGlobal_eq_iff]; simp [hr]
    simp_rw [h1]
    rw [Finset.sum_eq_single (m₁ - ((cellOffset ei).1 : ZMod N₁))]
    · rw [Finset.sum_eq_single (m₂ - ((cellOffset ei).2.1 : ZMod N₂))]
      · rw [Finset.sum_eq_single (m₃ - ((cellOffset ei).2.2 : ZMod N₃))]
        · simp
        · intro j₃ _ hj₃
          exact Finset.sum_eq_zero fun ej _ ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.2 hj₃
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro j₂ _ hj₂
        exact Finset.sum_eq_zero fun j₃ _ ↦ Finset.sum_eq_zero fun ej _ ↦
          ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.1 hj₂
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro j₁ _ hj₁
      exact Finset.sum_eq_zero fun j₂ _ ↦ Finset.sum_eq_zero fun j₃ _ ↦
        Finset.sum_eq_zero fun ej _ ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hj₁
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦
      Finset.sum_eq_zero fun j₃ _ ↦ Finset.sum_eq_zero fun ej _ ↦
        ite_eq_right_iff.mpr fun hc ↦ ?_
    exact (hr ((cellEdgeToGlobal_eq_iff j₁ m₁ j₂ m₂ j₃ m₃ ei r).mp hc).1).elim

end PeriodicAssembly

/-! ### 2. Edge-Average Fourier Modes and Single-Level Blended Symbols -/

section EdgeFourierSymbol

/-- Edge-centered Fourier mode `U_r(j) = Û_r exp(i θ · (j + (1/2) e_r))` on a periodic
`N₁ × N₂ × N₃` grid where `θ_k = 2π m_k / N_k`. -/
noncomputable def edgeFourierMode {N₁ N₂ N₃ : ℕ} (θ : Fin 3 → ℝ) (Uhat : Fin 3 → ℂ)
    (p : PeriodicEdgeIdx N₁ N₂ N₃) : ℂ :=
  let r := p.1
  let j₁ : ℝ := (p.2.1.val : ℝ)
  let j₂ : ℝ := (p.2.2.1.val : ℝ)
  let j₃ : ℝ := (p.2.2.2.val : ℝ)
  let half : ℝ := 1 / 2
  let phase : ℝ :=
    θ 0 * (j₁ + (if r = 0 then half else 0)) +
      θ 1 * (j₂ + (if r = 1 then half else 0)) +
      θ 2 * (j₃ + (if r = 2 then half else 0))
  Uhat r * Complex.exp (Complex.I * (phase : ℂ))

lemma edgeFourierMode_def {N₁ N₂ N₃ : ℕ} (θ : Fin 3 → ℝ) (Uhat : Fin 3 → ℂ)
    (p : PeriodicEdgeIdx N₁ N₂ N₃) :
    edgeFourierMode θ Uhat p =
      let r := p.1
      let j₁ : ℝ := (p.2.1.val : ℝ)
      let j₂ : ℝ := (p.2.2.1.val : ℝ)
      let j₃ : ℝ := (p.2.2.2.val : ℝ)
      let half : ℝ := 1 / 2
      let phase : ℝ :=
        θ 0 * (j₁ + (if r = 0 then half else 0)) +
          θ 1 * (j₂ + (if r = 1 then half else 0)) +
          θ 2 * (j₃ + (if r = 2 then half else 0))
      Uhat r * Complex.exp (Complex.I * (phase : ℂ)) := rfl

lemma edgeFourierMode_linear {N₁ N₂ N₃ : ℕ} (θ : Fin 3 → ℝ) (Uhat Vhat : Fin 3 → ℂ)
    (c : ℂ) (p : PeriodicEdgeIdx N₁ N₂ N₃) :
    edgeFourierMode θ Uhat p - c * edgeFourierMode θ Vhat p =
      edgeFourierMode θ (Uhat - c • Vhat) p := by
  simp only [edgeFourierMode_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Admissible grid-compatible dimensionless Fourier frequencies `(θ₀, θ₁, θ₂)` satisfying
`exp(i N_k θ_k) = 1` (e.g., `θ_k = 2π n_k / N_k`). -/
def IsPeriodicGridFreq (N₁ N₂ N₃ : ℕ) (θ : Fin 3 → ℝ) : Prop :=
  Complex.exp (Complex.I * ((N₁ : ℝ) * θ 0 : ℂ)) = 1 ∧
    Complex.exp (Complex.I * ((N₂ : ℝ) * θ 1 : ℂ)) = 1 ∧
    Complex.exp (Complex.I * ((N₃ : ℝ) * θ 2 : ℂ)) = 1

private lemma exp_periodic_grid_mul (N : ℕ) (n : ℤ) :
    Complex.exp (Complex.I * ((N : ℝ) * (2 * Real.pi * (n : ℝ) / (N : ℝ)) : ℂ)) = 1 := by
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have harg : Complex.I * ((N : ℝ) * (2 * Real.pi * (n : ℝ) / (N : ℝ)) : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hN']
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]

lemma isPeriodicGridFreq_of_int_mul {N₁ N₂ N₃ : ℕ} (n₀ n₁ n₂ : ℤ) :
    IsPeriodicGridFreq N₁ N₂ N₃
      (fun k ↦ match k with
        | 0 => 2 * Real.pi * (n₀ : ℝ) / (N₁ : ℝ)
        | 1 => 2 * Real.pi * (n₁ : ℝ) / (N₂ : ℝ)
        | 2 => 2 * Real.pi * (n₂ : ℝ) / (N₃ : ℝ)) :=
  ⟨by simpa using exp_periodic_grid_mul N₁ n₀,
   by simpa using exp_periodic_grid_mul N₂ n₁,
   by simpa using exp_periodic_grid_mul N₃ n₂⟩

private lemma exp_zmod_add_eq_real {N : ℕ} [NeZero N] {t : ℝ}
    (ht : Complex.exp (Complex.I * ((N : ℝ) * t : ℂ)) = 1) (m : ZMod N) (a b : ℕ) :
    Complex.exp (Complex.I * ((t * (((m - (a : ZMod N)) + (b : ZMod N)).val : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((t * ((b : ℝ) - (a : ℝ)) : ℝ) : ℂ)) := by
  have h1 : Complex.exp (Complex.I * ((t * (a : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((t * (((m - (a : ZMod N)) + (b : ZMod N)).val : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((t * (b : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hm : ((((m - (a : ZMod N)) + (b : ZMod N)).val + a : ℕ) : ZMod N) =
        ((m.val + b : ℕ) : ZMod N) := by
      simp [Nat.cast_add]; ring
    have hmod : (((m - (a : ZMod N)) + (b : ZMod N)).val + a) % N = (m.val + b) % N := by
      have := congr_arg ZMod.val hm
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    set lhs := ((m - (a : ZMod N)) + (b : ZMod N)).val + a
    set rhs := m.val + b
    set q₁ := lhs / N
    set q₂ := rhs / N
    have h1' : lhs = q₁ * N + lhs % N := by
      have hdm := Nat.div_add_mod lhs N
      dsimp only [q₁]; rw [mul_comm]; exact hdm.symm
    have h2' : rhs = q₂ * N + rhs % N := by
      have hdm := Nat.div_add_mod rhs N
      dsimp only [q₂]; rw [mul_comm]; exact hdm.symm
    have hdiff : (lhs : ℝ) - (rhs : ℝ) = ((q₁ : ℤ) - (q₂ : ℤ)) * (N : ℝ) := by
      have hz : (lhs : ℤ) - (rhs : ℤ) = ((q₁ : ℤ) - (q₂ : ℤ)) * (N : ℤ) := by
        have ha : (lhs : ℤ) = (q₁ : ℤ) * (N : ℤ) + (lhs % N : ℤ) := by exact_mod_cast h1'
        have hb : (rhs : ℤ) = (q₂ : ℤ) * (N : ℤ) + (rhs % N : ℤ) := by exact_mod_cast h2'
        have hm' : (lhs % N : ℤ) = (rhs % N : ℤ) := by exact_mod_cast hmod
        linarith
      exact_mod_cast hz
    have hc : (((((m - (a : ZMod N)) + (b : ZMod N)).val : ℝ) + (a : ℝ)) -
        ((m.val : ℝ) + (b : ℝ))) = ((q₁ : ℤ) - (q₂ : ℤ)) * (N : ℝ) := by
      simpa [lhs, rhs] using hdiff
    have hcC : (((((m - (a : ZMod N)) + (b : ZMod N)).val : ℂ) + (a : ℂ)) -
        ((m.val : ℂ) + (b : ℂ))) = (((q₁ : ℤ) - (q₂ : ℤ) : ℤ) : ℂ) * (N : ℂ) := by
      exact_mod_cast hc
    have hcSum : ((((m - (a : ZMod N)) + (b : ZMod N)).val : ℂ) + (a : ℂ)) =
        (((q₁ : ℤ) - (q₂ : ℤ) : ℤ) : ℂ) * (N : ℂ) + ((m.val : ℂ) + (b : ℂ)) :=
      eq_add_of_sub_eq hcC
    have harg : Complex.I * ((t * (a : ℝ) : ℝ) : ℂ) +
        Complex.I * ((t * (((m - (a : ZMod N)) + (b : ZMod N)).val : ℝ) : ℝ) : ℂ) =
        (((q₁ : ℤ) - (q₂ : ℤ) : ℤ) : ℂ) * (Complex.I * ((N : ℝ) * t : ℂ)) +
          (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ) + Complex.I * ((t * (b : ℝ) : ℝ) : ℂ)) := by
      push_cast
      calc Complex.I * ((t : ℂ) * (a : ℂ)) +
            Complex.I * ((t : ℂ) * ↑((m - (a : ZMod N) + (b : ZMod N)).val))
          = Complex.I * (t : ℂ) * (↑((m - (a : ZMod N) + (b : ZMod N)).val) + (a : ℂ)) := by ring
        _ = Complex.I * (t : ℂ) *
              ((((q₁ : ℂ) - (q₂ : ℂ)) * (N : ℂ)) + ((m.val : ℂ) + (b : ℂ))) := by
            simpa using congrArg (fun z ↦ Complex.I * (t : ℂ) * z) hcSum
        _ = ((q₁ : ℂ) - (q₂ : ℂ)) * (Complex.I * ((N : ℂ) * (t : ℂ))) +
              (Complex.I * ((t : ℂ) * (m.val : ℂ)) + Complex.I * ((t : ℂ) * (b : ℂ))) := by ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul, ht, _root_.one_zpow, one_mul]
  calc Complex.exp (Complex.I * ((t * (((m - (a : ZMod N)) + (b : ZMod N)).val : ℝ) : ℝ) : ℂ))
      = Complex.exp (-(Complex.I * ((t * (a : ℝ) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((t * (a : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              ((t * (((m - (a : ZMod N)) + (b : ZMod N)).val : ℝ) : ℝ) : ℂ))) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (-(Complex.I * ((t * (a : ℝ) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((t * (b : ℝ) : ℝ) : ℂ))) := by rw [h1]; ring
    _ = Complex.exp (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t * ((b : ℝ) - (a : ℝ)) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

private lemma exp_zmod_add_eq {N : ℕ} [NeZero N] {t : ℝ}
    (ht : Complex.exp (Complex.I * ((N : ℝ) * t : ℂ)) = 1) (m : ZMod N) (a b : ℕ) :
    Complex.exp (Complex.I * ((t : ℂ) * (((m - (a : ZMod N)) + (b : ZMod N)).val : ℂ))) =
      Complex.exp (Complex.I * ((t : ℂ) * (m.val : ℂ))) *
        Complex.exp (Complex.I * ((t : ℂ) * ((b : ℂ) - (a : ℂ)))) := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast] using
    exp_zmod_add_eq_real ht m a b

/-- One-dimensional blended mass symbol `q_j(θ_j) = a_τ + b_τ cos θ_j`. -/
noncomputable def oneDimMassSymbol (τ θ_j : ℝ) : ℝ :=
  blendCoeffA τ + blendCoeffB τ * Real.cos θ_j

lemma oneDimMassSymbol_def (τ θ_j : ℝ) :
    oneDimMassSymbol τ θ_j = blendCoeffA τ + blendCoeffB τ * Real.cos θ_j := rfl

lemma oneDimMassSymbol_pos {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (θ_j : ℝ) :
    0 < oneDimMassSymbol τ θ_j := by
  have hb : 0 ≤ blendCoeffB τ := by simp only [blendCoeffB_def]; linarith
  have hc : -1 ≤ Real.cos θ_j := Real.neg_one_le_cos θ_j
  have h1 : blendCoeffA τ + blendCoeffB τ * Real.cos θ_j ≥ blendCoeffA τ - blendCoeffB τ := by
    nlinarith
  have h2 : blendCoeffA τ - blendCoeffB τ = (1 + 2 * τ) / 3 := by
    simp only [blendCoeffA_def, blendCoeffB_def]; ring
  rw [oneDimMassSymbol_def]; linarith

/-- One-dimensional blended mass symbol at `τ = 1/2`: `q_j(θ_j) = (5 + cos θ_j) / 6`. -/
theorem oneDimMassSymbol_half (θ_j : ℝ) :
    oneDimMassSymbol (1 / 2) θ_j = (5 + Real.cos θ_j) / 6 := by
  simp only [oneDimMassSymbol_def, blendCoeffA_half, blendCoeffB_half]; ring

/-- One-dimensional phase-centered finite difference symbol `δ_j = 2 i sin(θ_j / 2)`. -/
noncomputable def curlSymbol (θ_j : ℝ) : ℂ :=
  (2 : ℂ) * Complex.I * (Real.sin (θ_j / 2) : ℂ)

lemma curlSymbol_def (θ_j : ℝ) :
    curlSymbol θ_j = (2 : ℂ) * Complex.I * (Real.sin (θ_j / 2) : ℂ) := rfl

@[simp] lemma curlSymbol_zero : curlSymbol 0 = 0 := by simp [curlSymbol_def]

lemma star_curlSymbol (θ_j : ℝ) : star (curlSymbol θ_j) = -curlSymbol θ_j := by
  simp only [curlSymbol_def, star_mul', star_ofNat, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal]
  ring

lemma curlSymbol_eq_exp_sub_exp (θ_j : ℝ) :
    curlSymbol θ_j =
      Complex.exp (Complex.I * ((θ_j / 2 : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((θ_j / 2 : ℝ) : ℂ)) := by
  rw [curlSymbol_def]
  have hp : Complex.exp (Complex.I * ((θ_j / 2 : ℝ) : ℂ)) =
      (Real.cos (θ_j / 2) : ℂ) + (Real.sin (θ_j / 2) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm : Complex.exp (-Complex.I * ((θ_j / 2 : ℝ) : ℂ)) =
      (Real.cos (θ_j / 2) : ℂ) - (Real.sin (θ_j / 2) : ℂ) * Complex.I := by
    rw [show -Complex.I * ((θ_j / 2 : ℝ) : ℂ) = ((-(θ_j / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hp, hm]; ring

/-- Discrete curl gradient symbol vector `δ(θ) = (δ₀, δ₁, δ₂)^T`. -/
noncomputable def curlSymbolVec (θ : Fin 3 → ℝ) : Fin 3 → ℂ :=
  ![curlSymbol (θ 0), curlSymbol (θ 1), curlSymbol (θ 2)]

lemma curlSymbolVec_def (θ : Fin 3 → ℝ) :
    curlSymbolVec θ = ![curlSymbol (θ 0), curlSymbol (θ 1), curlSymbol (θ 2)] := rfl

@[simp] lemma curlSymbolVec_apply (θ : Fin 3 → ℝ) (j : Fin 3) :
    curlSymbolVec θ j = curlSymbol (θ j) := by fin_cases j <;> rfl

@[simp] lemma curlSymbolVec_zero : curlSymbolVec 0 = 0 := by
  ext j; simp [curlSymbolVec_apply]

/-- Discrete curl Fourier symbol `𝒞̂(θ)`. -/
noncomputable def curlSymbolMatrix (θ : Fin 3 → ℝ) : Mat3C :=
  ![![0, -curlSymbol (θ 2), curlSymbol (θ 1)],
    ![curlSymbol (θ 2), 0, -curlSymbol (θ 0)],
    ![-curlSymbol (θ 1), curlSymbol (θ 0), 0]]

lemma curlSymbolMatrix_def (θ : Fin 3 → ℝ) :
    curlSymbolMatrix θ =
      ![![0, -curlSymbol (θ 2), curlSymbol (θ 1)],
        ![curlSymbol (θ 2), 0, -curlSymbol (θ 0)],
        ![-curlSymbol (θ 1), curlSymbol (θ 0), 0]] := rfl

@[simp] lemma curlSymbolMatrix_zero : curlSymbolMatrix 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [curlSymbolMatrix_def]

lemma isHermitian_curlSymbolMatrix (θ : Fin 3 → ℝ) : (curlSymbolMatrix θ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j; rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [curlSymbolMatrix_def, star_curlSymbol]

lemma curlSymbolMatrix_mulVec_curlSymbolVec (θ : Fin 3 → ℝ) :
    curlSymbolMatrix θ *ᵥ curlSymbolVec θ = 0 := by
  ext i
  fin_cases i <;>
    simp [curlSymbolMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Face-mass symbol diagonal matrix `Q_f = diag(q₀, q₁, q₂)`. -/
noncomputable def faceMassSymbol (τ : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  Matrix.diagonal fun d : Fin 3 ↦ (oneDimMassSymbol τ (θ d) : ℂ)

lemma faceMassSymbol_def (τ : ℝ) (θ : Fin 3 → ℝ) :
    faceMassSymbol τ θ = Matrix.diagonal fun d : Fin 3 ↦ (oneDimMassSymbol τ (θ d) : ℂ) := rfl

/-- Edge-mass symbol diagonal matrix `Q_e = diag(q₁ q₂, q₀ q₂, q₀ q₁)`. -/
noncomputable def edgeMassSymbolDiag (τ : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  Matrix.diagonal
    ![(oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2) : ℂ),
      (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2) : ℂ),
      (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1) : ℂ)]

lemma edgeMassSymbolDiag_def (τ : ℝ) (θ : Fin 3 → ℝ) :
    edgeMassSymbolDiag τ θ = Matrix.diagonal
      ![(oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2) : ℂ),
        (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2) : ℂ),
        (oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1) : ℂ)] := rfl

/-- Curl--curl Fourier symbol `Ĉ_h(θ) = h 𝒞̂(θ)ᴴ Q_f 𝒞̂(θ)`. -/
noncomputable def edgeCurlCurlSymbol (τ h : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  (h : ℂ) • ((curlSymbolMatrix θ)ᴴ * faceMassSymbol τ θ * curlSymbolMatrix θ)

lemma edgeCurlCurlSymbol_def (τ h : ℝ) (θ : Fin 3 → ℝ) :
    edgeCurlCurlSymbol τ h θ =
      (h : ℂ) • ((curlSymbolMatrix θ)ᴴ * faceMassSymbol τ θ * curlSymbolMatrix θ) := rfl

/-- Mass Fourier symbol `M̂_h(θ) = h³ Q_e`. -/
noncomputable def edgeMassSymbol (τ h : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  (h ^ 3 : ℂ) • edgeMassSymbolDiag τ θ

lemma edgeMassSymbol_def (τ h : ℝ) (θ : Fin 3 → ℝ) :
    edgeMassSymbol τ h θ = (h ^ 3 : ℂ) • edgeMassSymbolDiag τ θ := rfl

/-- Shifted Maxwell Fourier symbol `Â_h^σ(θ) = Ĉ_h(θ) - (1 + iσ) k₀² M̂_h(θ)`. -/
noncomputable def edgeMaxwellSymbol (τ h k₀ σ : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  edgeCurlCurlSymbol τ h θ - ((1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)) • edgeMassSymbol τ h θ

lemma edgeMaxwellSymbol_def (τ h k₀ σ : ℝ) (θ : Fin 3 → ℝ) :
    edgeMaxwellSymbol τ h k₀ σ θ =
      edgeCurlCurlSymbol τ h θ -
        ((1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)) • edgeMassSymbol τ h θ := rfl

@[simp] lemma edgeMaxwellSymbol_zero_shift (τ h k₀ : ℝ) (θ : Fin 3 → ℝ) :
    edgeMaxwellSymbol τ h k₀ 0 θ =
      edgeCurlCurlSymbol τ h θ - (k₀ ^ 2 : ℂ) • edgeMassSymbol τ h θ := by
  simp [edgeMaxwellSymbol_def]

/-- Generalized curl--curl transverse eigenvalue `λ_h(θ) = h⁻² ∑_j 4 sin²(θ_j / 2) / q_j(θ_j)`. -/
noncomputable def edgeSymbolBranchLambda (τ h : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  (h ^ 2)⁻¹ * ∑ j : Fin 3, 4 * Real.sin (θ j / 2) ^ 2 / oneDimMassSymbol τ (θ j)

lemma edgeSymbolBranchLambda_def (τ h : ℝ) (θ : Fin 3 → ℝ) :
    edgeSymbolBranchLambda τ h θ =
      (h ^ 2)⁻¹ * ∑ j : Fin 3, 4 * Real.sin (θ j / 2) ^ 2 / oneDimMassSymbol τ (θ j) := rfl

@[simp] lemma edgeSymbolBranchLambda_zero (τ h : ℝ) : edgeSymbolBranchLambda τ h 0 = 0 := by
  simp [edgeSymbolBranchLambda_def]

lemma edgeSymbolBranchLambda_eq_anisoDispersion (τ : ℝ) {h : ℝ} (hh : h ≠ 0) (θ : Fin 3 → ℝ) :
    edgeSymbolBranchLambda τ h θ = anisoDispersionBranch τ (fun _ ↦ h) (fun j ↦ θ j / h) := by
  simp only [edgeSymbolBranchLambda_def, anisoDispersionBranch_def, oneDimMassSymbol_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : h * (θ j / h) = θ j := mul_div_cancel₀ _ hh
  rw [harg]; field_simp [hh]

lemma edgeSymbolBranchLambda_nonneg {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (h : ℝ)
    (θ : Fin 3 → ℝ) : 0 ≤ edgeSymbolBranchLambda τ h θ := by
  refine mul_nonneg (inv_nonneg.mpr (sq_nonneg h)) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact div_nonneg (by positivity) (oneDimMassSymbol_pos hτ hτ1 (θ j)).le

lemma isPosDef_edgeMassSymbol {τ h : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 < h)
    (θ : Fin 3 → ℝ) : (edgeMassSymbol τ h θ).PosDef := by
  have h0 := oneDimMassSymbol_pos hτ hτ1 (θ 0)
  have h1 := oneDimMassSymbol_pos hτ hτ1 (θ 1)
  have h2 := oneDimMassSymbol_pos hτ hτ1 (θ 2)
  have hdiag : ∀ r : Fin 3, 0 < ((h ^ 3 : ℝ) *
      (![oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2),
        oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2),
        oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1)] r : ℝ)) := fun r ↦ by
    fin_cases r <;> dsimp <;> positivity
  have heq : edgeMassSymbol τ h θ = Matrix.diagonal fun r : Fin 3 ↦
      (((h ^ 3 : ℝ) *
        ![oneDimMassSymbol τ (θ 1) * oneDimMassSymbol τ (θ 2),
          oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 2),
          oneDimMassSymbol τ (θ 0) * oneDimMassSymbol τ (θ 1)] r : ℝ) : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.diagonal]
  rw [heq]; exact Matrix.posDef_diagonal_iff.mpr fun r ↦ by exact_mod_cast hdiag r

lemma isHermitian_edgeMassSymbol (τ h : ℝ) (θ : Fin 3 → ℝ) :
    (edgeMassSymbol τ h θ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.diagonal]

lemma isHermitian_edgeCurlCurlSymbol (τ h : ℝ) (θ : Fin 3 → ℝ) :
    (edgeCurlCurlSymbol τ h θ).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  have hQf : (faceMassSymbol τ θ)ᴴ = faceMassSymbol τ θ := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [faceMassSymbol_def]
    · simp [faceMassSymbol_def, Matrix.diagonal_apply_ne _ hab,
        Matrix.diagonal_apply_ne _ (Ne.symm hab)]
  calc (edgeCurlCurlSymbol τ h θ)ᴴ i j
      = star ((h : ℂ) *
          ((curlSymbolMatrix θ)ᴴ * faceMassSymbol τ θ * curlSymbolMatrix θ) j i) := by
        simp [edgeCurlCurlSymbol_def]
    _ = (h : ℂ) * (((curlSymbolMatrix θ)ᴴ * faceMassSymbol τ θ * curlSymbolMatrix θ)ᴴ i j) := by
        simp [star_mul']
    _ = (h : ℂ) * ((curlSymbolMatrix θ)ᴴ * (faceMassSymbol τ θ)ᴴ *
          ((curlSymbolMatrix θ)ᴴ)ᴴ) i j := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = edgeCurlCurlSymbol τ h θ i j := by
        rw [hQf, Matrix.conjTranspose_conjTranspose]; simp [edgeCurlCurlSymbol_def]

lemma isPosSemidef_edgeCurlCurlSymbol {τ h : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 ≤ h)
    (θ : Fin 3 → ℝ) : (edgeCurlCurlSymbol τ h θ).PosSemidef := by
  have hQf : (faceMassSymbol τ θ).PosSemidef := by
    rw [faceMassSymbol_def, Matrix.posSemidef_diagonal_iff]
    intro d; exact_mod_cast (oneDimMassSymbol_pos hτ hτ1 (θ d)).le
  have hprod : ((curlSymbolMatrix θ)ᴴ * faceMassSymbol τ θ * curlSymbolMatrix θ).PosSemidef :=
    hQf.conjTranspose_mul_mul_same (curlSymbolMatrix θ)
  exact hprod.smul (Complex.zero_le_real.mpr hh)

end EdgeFourierSymbol

/-! ### 3. Exact Fourier Action of Periodic Assembled Operators -/

section PeriodicFourierAction

private lemma oneDimMassSymbol_eq_blend_cos (τ θ_j : ℝ) :
    (oneDimMassSymbol τ θ_j : ℂ) =
      (blendCoeffA τ : ℂ) +
        (blendCoeffB τ / 2 : ℂ) * (Complex.exp (Complex.I * (θ_j : ℂ)) +
          Complex.exp (-Complex.I * (θ_j : ℂ))) := by
  rw [oneDimMassSymbol_def]
  have hcos : (Real.cos θ_j : ℂ) =
      (Complex.exp (Complex.I * (θ_j : ℂ)) + Complex.exp (-Complex.I * (θ_j : ℂ))) / 2 := by
    have hp : Complex.exp (Complex.I * (θ_j : ℂ)) =
        (Real.cos θ_j : ℂ) + (Real.sin θ_j : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hm : Complex.exp (-Complex.I * (θ_j : ℂ)) =
        (Real.cos θ_j : ℂ) - (Real.sin θ_j : ℂ) * Complex.I := by
      rw [show -Complex.I * (θ_j : ℂ) = ((-θ_j : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hp, hm]; ring
  rw [Complex.ofReal_add, Complex.ofReal_mul, hcos]; ring

/-- Signed half-cell offset of a local `CubeEdge` relative to the center `(1/2, 1/2, 1/2)`. -/
noncomputable def edgeHalfShift (e : CubeEdge) : Fin 3 → ℝ :=
  if e.1 = 0 then ![0, signNode e.2.1 / 2, signNode e.2.2 / 2]
  else if e.1 = 1 then ![signNode e.2.1 / 2, 0, signNode e.2.2 / 2]
  else ![signNode e.2.1 / 2, signNode e.2.2 / 2, 0]

lemma edgeHalfShift_zero (α β : Fin 2) :
    edgeHalfShift (0, α, β) = ![0, signNode α / 2, signNode β / 2] := rfl

lemma edgeHalfShift_one (α β : Fin 2) :
    edgeHalfShift (1, α, β) = ![signNode α / 2, 0, signNode β / 2] := rfl

lemma edgeHalfShift_two (α β : Fin 2) :
    edgeHalfShift (2, α, β) = ![signNode α / 2, signNode β / 2, 0] := rfl

private lemma cellOffset_add_half_eq (e : CubeEdge) :
    ((cellOffset e).1 : ℝ) + (if e.1 = 0 then 1 / 2 else 0) = 1 / 2 + edgeHalfShift e 0 ∧
    ((cellOffset e).2.1 : ℝ) + (if e.1 = 1 then 1 / 2 else 0) = 1 / 2 + edgeHalfShift e 1 ∧
    ((cellOffset e).2.2 : ℝ) + (if e.1 = 2 then 1 / 2 else 0) = 1 / 2 + edgeHalfShift e 2 := by
  rcases e with ⟨r, α, β⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
  rcases hr with rfl | rfl | rfl <;> fin_cases α <;> fin_cases β <;>
    norm_num [cellOffset_zero, cellOffset_one, cellOffset_two, edgeHalfShift_zero,
      edgeHalfShift_one, edgeHalfShift_two, signNode_def]

/-- Reference-cube Fourier phase factor `exp(i θ · edgeHalfShift e)` for a local `CubeEdge`. -/
noncomputable def edgePhaseFactor (θ : Fin 3 → ℝ) (e : CubeEdge) : ℂ :=
  Complex.exp (Complex.I * ((∑ k : Fin 3, θ k * edgeHalfShift e k : ℝ) : ℂ))

lemma edgePhaseFactor_def (θ : Fin 3 → ℝ) (e : CubeEdge) :
    edgePhaseFactor θ e =
      Complex.exp (Complex.I * ((∑ k : Fin 3, θ k * edgeHalfShift e k : ℝ) : ℂ)) := rfl

private lemma star_edgePhaseFactor (θ : Fin 3 → ℝ) (e : CubeEdge) :
    star (edgePhaseFactor θ e) =
      Complex.exp (-Complex.I * ((∑ k : Fin 3, θ k * edgeHalfShift e k : ℝ) : ℂ)) := by
  rw [edgePhaseFactor_def, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp

private lemma edgeFourierMode_cellEdgeToGlobal_shift {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero N₃] {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ θ) (Uhat : Fin 3 → ℂ)
    (r : Fin 3) (m₁ : ZMod N₁) (m₂ : ZMod N₂) (m₃ : ZMod N₃)
    {ei ej : CubeEdge} (hri : ei.1 = r) :
    edgeFourierMode θ Uhat (cellEdgeToGlobal
        (m₁ - ((cellOffset ei).1 : ZMod N₁))
        (m₂ - ((cellOffset ei).2.1 : ZMod N₂))
        (m₃ - ((cellOffset ei).2.2 : ZMod N₃)) ej) =
      Uhat ej.1 * edgeFourierMode θ (fun _ ↦ (1 : ℂ)) (r, m₁, m₂, m₃) *
        star (edgePhaseFactor θ ei) * edgePhaseFactor θ ej := by
  have hcel : cellEdgeToGlobal
      (m₁ - ((cellOffset ei).1 : ZMod N₁))
      (m₂ - ((cellOffset ei).2.1 : ZMod N₂))
      (m₃ - ((cellOffset ei).2.2 : ZMod N₃)) ej =
      (ej.1,
        (m₁ - ((cellOffset ei).1 : ZMod N₁)) + ((cellOffset ej).1 : ZMod N₁),
        (m₂ - ((cellOffset ei).2.1 : ZMod N₂)) + ((cellOffset ej).2.1 : ZMod N₂),
        (m₃ - ((cellOffset ei).2.2 : ZMod N₃)) + ((cellOffset ej).2.2 : ZMod N₃)) := by
    rcases ej with ⟨s, α, β⟩
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
    rcases hs with rfl | rfl | rfl <;>
      simp [cellEdgeToGlobal_zero, cellEdgeToGlobal_one, cellEdgeToGlobal_two,
        cellOffset_zero, cellOffset_one, cellOffset_two]
  have hei := cellOffset_add_half_eq ei
  have hej := cellOffset_add_half_eq ej
  rw [hri] at hei
  have hd0 : ((cellOffset ej).1 : ℂ) - ((cellOffset ei).1 : ℂ) +
      (if ej.1 = 0 then (1 / 2 : ℂ) else 0) =
      (if r = 0 then (1 / 2 : ℂ) else 0) +
        ((edgeHalfShift ej 0 : ℂ) - (edgeHalfShift ei 0 : ℂ)) := by
    have hr' : ((cellOffset ej).1 : ℝ) - ((cellOffset ei).1 : ℝ) +
        (if ej.1 = 0 then 1 / 2 else 0) =
        (if r = 0 then 1 / 2 else 0) + (edgeHalfShift ej 0 - edgeHalfShift ei 0) := by
      linarith [hei.1, hej.1]
    simpa [apply_ite] using congrArg Complex.ofReal hr'
  have hd1 : ((cellOffset ej).2.1 : ℂ) - ((cellOffset ei).2.1 : ℂ) +
      (if ej.1 = 1 then (1 / 2 : ℂ) else 0) =
      (if r = 1 then (1 / 2 : ℂ) else 0) +
        ((edgeHalfShift ej 1 : ℂ) - (edgeHalfShift ei 1 : ℂ)) := by
    have hr' : ((cellOffset ej).2.1 : ℝ) - ((cellOffset ei).2.1 : ℝ) +
        (if ej.1 = 1 then 1 / 2 else 0) =
        (if r = 1 then 1 / 2 else 0) + (edgeHalfShift ej 1 - edgeHalfShift ei 1) := by
      linarith [hei.2.1, hej.2.1]
    simpa [apply_ite] using congrArg Complex.ofReal hr'
  have hd2 : ((cellOffset ej).2.2 : ℂ) - ((cellOffset ei).2.2 : ℂ) +
      (if ej.1 = 2 then (1 / 2 : ℂ) else 0) =
      (if r = 2 then (1 / 2 : ℂ) else 0) +
        ((edgeHalfShift ej 2 : ℂ) - (edgeHalfShift ei 2 : ℂ)) := by
    have hr' : ((cellOffset ej).2.2 : ℝ) - ((cellOffset ei).2.2 : ℝ) +
        (if ej.1 = 2 then 1 / 2 else 0) =
        (if r = 2 then 1 / 2 else 0) + (edgeHalfShift ej 2 - edgeHalfShift ei 2) := by
      linarith [hei.2.2, hej.2.2]
    simpa [apply_ite] using congrArg Complex.ofReal hr'
  rw [hcel, edgeFourierMode_def, edgeFourierMode_def, star_edgePhaseFactor, edgePhaseFactor_def]
  dsimp only
  rw [show (θ 0 * (↑((m₁ - ↑(cellOffset ei).1 + ↑(cellOffset ej).1).val) +
          if ej.1 = 0 then (1 / 2 : ℝ) else 0) +
        θ 1 * (↑((m₂ - ↑(cellOffset ei).2.1 + ↑(cellOffset ej).2.1).val) +
          if ej.1 = 1 then (1 / 2 : ℝ) else 0) +
        θ 2 * (↑((m₃ - ↑(cellOffset ei).2.2 + ↑(cellOffset ej).2.2).val) +
          if ej.1 = 2 then (1 / 2 : ℝ) else 0)) =
        (θ 0 * ↑((m₁ - ↑(cellOffset ei).1 + ↑(cellOffset ej).1).val) +
          θ 1 * ↑((m₂ - ↑(cellOffset ei).2.1 + ↑(cellOffset ej).2.1).val) +
          θ 2 * ↑((m₃ - ↑(cellOffset ei).2.2 + ↑(cellOffset ej).2.2).val)) +
        (θ 0 * (if ej.1 = 0 then (1 / 2 : ℝ) else 0) +
          θ 1 * (if ej.1 = 1 then (1 / 2 : ℝ) else 0) +
          θ 2 * (if ej.1 = 2 then (1 / 2 : ℝ) else 0)) by ring]
  push_cast
  simp only [mul_add, Complex.exp_add]
  rw [exp_zmod_add_eq hθ.1 m₁ (cellOffset ei).1 (cellOffset ej).1,
    exp_zmod_add_eq hθ.2.1 m₂ (cellOffset ei).2.1 (cellOffset ej).2.1,
    exp_zmod_add_eq hθ.2.2 m₃ (cellOffset ei).2.2 (cellOffset ej).2.2]
  rw [one_mul, mul_assoc (Uhat ej.1 * _) _ _, mul_assoc (Uhat ej.1) _ _]
  simp only [← mul_assoc]; simp only [mul_assoc (Uhat ej.1)]
  congr 1
  simp only [← Complex.exp_add]
  congr 1
  simp only [Fin.sum_univ_three, apply_ite Complex.ofReal]
  push_cast
  linear_combination
    Complex.I * (θ 0 : ℂ) * hd0 + Complex.I * (θ 1 : ℂ) * hd1 + Complex.I * (θ 2 : ℂ) * hd2

private lemma sum_cubeEdge_filter_eq (r : Fin 3) (f : CubeEdge → ℂ) :
    (∑ e ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = r), f e) =
      ∑ α : Fin 2, ∑ β : Fin 2, f (r, α, β) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · simp [Fintype.sum_prod_type]
  · intro r₀ _ hr₀
    refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc hr₀
  · intro hm; exact (hm (Finset.mem_univ r)).elim

/-- General Fourier symbol extraction for any periodic `CubeEdge` matrix assembly. -/
theorem periodicElemAssemble_mulVec_edgeFourierMode
    (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (Kmat : Matrix CubeEdge CubeEdge ℂ) {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ θ)
    (Uhat : Fin 3 → ℂ) :
    periodicElemAssemble N₁ N₂ N₃ Kmat *ᵥ edgeFourierMode θ Uhat =
      edgeFourierMode θ (fun s ↦ ∑ t : Fin 3,
        (∑ ei ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = s),
         ∑ ej ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = t),
           star (edgePhaseFactor θ ei) * Kmat ei ej * edgePhaseFactor θ ej) * Uhat t) := by
  ext ⟨r, m₁, m₂, m₃⟩
  rw [periodicElemAssemble_mulVec_edge_sum]
  have hterm : ∀ ei ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = r), ∀ ej : CubeEdge,
      Kmat ei ej * edgeFourierMode θ Uhat (cellEdgeToGlobal
        (m₁ - ((cellOffset ei).1 : ZMod N₁))
        (m₂ - ((cellOffset ei).2.1 : ZMod N₂))
        (m₃ - ((cellOffset ei).2.2 : ZMod N₃)) ej) =
      edgeFourierMode θ (fun _ ↦ (1 : ℂ)) (r, m₁, m₂, m₃) *
        ((star (edgePhaseFactor θ ei) * Kmat ei ej * edgePhaseFactor θ ej) * Uhat ej.1) := by
    intro ei hei ej
    rw [Finset.mem_filter] at hei
    rw [edgeFourierMode_cellEdgeToGlobal_shift hθ Uhat r m₁ m₂ m₃ hei.2]; ring
  calc (∑ ei ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = r), ∑ ej : CubeEdge,
          Kmat ei ej * edgeFourierMode θ Uhat (cellEdgeToGlobal
            (m₁ - ((cellOffset ei).1 : ZMod N₁))
            (m₂ - ((cellOffset ei).2.1 : ZMod N₂))
            (m₃ - ((cellOffset ei).2.2 : ZMod N₃)) ej))
      = edgeFourierMode θ (fun _ ↦ (1 : ℂ)) (r, m₁, m₂, m₃) *
          ∑ ei ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = r), ∑ ej : CubeEdge,
            (star (edgePhaseFactor θ ei) * Kmat ei ej * edgePhaseFactor θ ej) * Uhat ej.1 := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ei hei ↦ ?_
        refine Finset.sum_congr rfl fun ej _ ↦ hterm ei hei ej
    _ = edgeFourierMode θ (fun _ ↦ (1 : ℂ)) (r, m₁, m₂, m₃) *
          ∑ t : Fin 3,
            (∑ ei ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = r),
             ∑ ej ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = t),
               star (edgePhaseFactor θ ei) * Kmat ei ej * edgePhaseFactor θ ej) * Uhat t := by
        congr 1
        rw [Finset.sum_comm]
        have hpart : ∀ g : CubeEdge → ℂ,
            (∑ ej : CubeEdge, g ej) =
              ∑ t : Fin 3, ∑ ej ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = t), g ej :=
          fun g ↦ by
            simp_rw [sum_cubeEdge_filter_eq]
            rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [hpart]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ei _ ↦ Finset.sum_congr rfl fun ej hej ↦ ?_
        rw [(Finset.mem_filter.mp hej).2]
    _ = edgeFourierMode θ (fun s ↦ ∑ t : Fin 3,
          (∑ ei ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = s),
           ∑ ej ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = t),
             star (edgePhaseFactor θ ei) * Kmat ei ej * edgePhaseFactor θ ej) * Uhat t)
          (r, m₁, m₂, m₃) := by
        rw [edgeFourierMode_def, edgeFourierMode_def]; dsimp only; rw [one_mul]; ring

private lemma sum_fin2_unitBlendMassEntry_exp (τ t : ℝ) :
    (∑ α : Fin 2, ∑ β : Fin 2,
      (unitBlendMassEntry τ α β : ℂ) *
        Complex.exp (Complex.I * ((t * ((signNode β - signNode α) / 2) : ℝ) : ℂ))) =
      (oneDimMassSymbol τ t : ℂ) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : unitBlendMassEntry τ 0 0 = blendCoeffA τ / 2 := rfl
  have h01 : unitBlendMassEntry τ 0 1 = blendCoeffB τ / 2 := rfl
  have h10 : unitBlendMassEntry τ 1 0 = blendCoeffB τ / 2 := rfl
  have h11 : unitBlendMassEntry τ 1 1 = blendCoeffA τ / 2 := rfl
  have hs0 : signNode 0 = -1 := rfl
  have hs1 : signNode 1 = 1 := rfl
  rw [h00, h01, h10, h11, hs0, hs1]
  have hneg : Complex.exp (Complex.I * ((t * ((-1 - 1) / 2) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ)) := by congr 1; push_cast; ring
  have hpos : Complex.exp (Complex.I * ((t * ((1 - -1) / 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) := by congr 1; push_cast; ring
  have hz1 : Complex.exp (Complex.I * ((t * ((-1 - -1) / 2) : ℝ) : ℂ)) = 1 := by norm_num
  have hz2 : Complex.exp (Complex.I * ((t * ((1 - 1) / 2) : ℝ) : ℂ)) = 1 := by norm_num
  rw [hz1, hz2, hpos, hneg, oneDimMassSymbol_eq_blend_cos]; push_cast; ring

private lemma sum_fin2_prod_unitBlendMass (τ h t₁ t₂ : ℝ) :
    (∑ α₁ : Fin 2, ∑ β₁ : Fin 2, ∑ α₂ : Fin 2, ∑ β₂ : Fin 2,
      (h ^ 3 : ℂ) *
        ((unitBlendMassEntry τ α₁ α₂ : ℂ) *
          Complex.exp (Complex.I * ((t₁ * ((signNode α₂ - signNode α₁) / 2) : ℝ) : ℂ))) *
        ((unitBlendMassEntry τ β₁ β₂ : ℂ) *
          Complex.exp (Complex.I * ((t₂ * ((signNode β₂ - signNode β₁) / 2) : ℝ) : ℂ)))) =
      (h ^ 3 : ℂ) * (oneDimMassSymbol τ t₁ : ℂ) * (oneDimMassSymbol τ t₂ : ℂ) := by
  have hfactor :
      (∑ α₁ : Fin 2, ∑ β₁ : Fin 2, ∑ α₂ : Fin 2, ∑ β₂ : Fin 2,
        (h ^ 3 : ℂ) *
          ((unitBlendMassEntry τ α₁ α₂ : ℂ) *
            Complex.exp (Complex.I * ((t₁ * ((signNode α₂ - signNode α₁) / 2) : ℝ) : ℂ))) *
          ((unitBlendMassEntry τ β₁ β₂ : ℂ) *
            Complex.exp (Complex.I * ((t₂ * ((signNode β₂ - signNode β₁) / 2) : ℝ) : ℂ)))) =
        (h ^ 3 : ℂ) *
          (∑ α₁ : Fin 2, ∑ α₂ : Fin 2, (unitBlendMassEntry τ α₁ α₂ : ℂ) *
            Complex.exp (Complex.I * ((t₁ * ((signNode α₂ - signNode α₁) / 2) : ℝ) : ℂ))) *
          (∑ β₁ : Fin 2, ∑ β₂ : Fin 2, (unitBlendMassEntry τ β₁ β₂ : ℂ) *
            Complex.exp (Complex.I * ((t₂ * ((signNode β₂ - signNode β₁) / 2) : ℝ) : ℂ))) := by
    simp only [Fin.sum_univ_two]; ring
  rw [hfactor, sum_fin2_unitBlendMassEntry_exp, sum_fin2_unitBlendMassEntry_exp]

private lemma mass_fourier_symbol_entry {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h)
    (θ : Fin 3 → ℝ) (s t : Fin 3) :
    (∑ ei ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = s),
     ∑ ej ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = t),
       star (edgePhaseFactor θ ei) * elemMassMatrix τ h ei ej * edgePhaseFactor θ ej) =
      edgeMassSymbol τ h θ s t := by
  by_cases hst : s = t
  · subst hst
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
    rw [sum_cubeEdge_filter_eq]; simp_rw [sum_cubeEdge_filter_eq]
    have hM : ∀ α₁ β₁ α₂ β₂ : Fin 2,
        elemMassMatrix τ h (s, α₁, β₁) (s, α₂, β₂) =
          (h ^ 3 : ℂ) * (unitBlendMassEntry τ α₁ α₂ : ℂ) *
            (unitBlendMassEntry τ β₁ β₂ : ℂ) := fun α₁ β₁ α₂ β₂ ↦ by
      rw [elemMassMatrix_apply hτ hh]
      simp only [↓reduceIte, unitBlendMassEntry_def]
      split_ifs <;> push_cast <;> ring
    rcases hs with rfl | rfl | rfl
    · have hprod : ∀ α₁ β₁ α₂ β₂ : Fin 2,
          star (edgePhaseFactor θ (0, α₁, β₁)) * elemMassMatrix τ h (0, α₁, β₁) (0, α₂, β₂) *
              edgePhaseFactor θ (0, α₂, β₂) =
            (h ^ 3 : ℂ) * ((unitBlendMassEntry τ α₁ α₂ : ℂ) *
              Complex.exp (Complex.I * ((θ 1 * ((signNode α₂ - signNode α₁) / 2) : ℝ) : ℂ))) *
              ((unitBlendMassEntry τ β₁ β₂ : ℂ) *
              Complex.exp (Complex.I * ((θ 2 * ((signNode β₂ - signNode β₁) / 2) : ℝ) : ℂ))) := by
        intro α₁ β₁ α₂ β₂
        rw [hM, star_edgePhaseFactor, edgePhaseFactor_def]
        simp only [Fin.sum_univ_three, edgeHalfShift_zero, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        calc _ = (h ^ 3 : ℂ) * ↑(unitBlendMassEntry τ α₁ α₂) * ↑(unitBlendMassEntry τ β₁ β₂) *
              (Complex.exp (-Complex.I * ↑(θ 0 * 0 + θ 1 * (signNode α₁ / 2) +
                θ 2 * (signNode β₁ / 2))) *
              Complex.exp (Complex.I * ↑(θ 0 * 0 + θ 1 * (signNode α₂ / 2) +
                θ 2 * (signNode β₂ / 2)))) := by ring
          _ = _ := by
              rw [← Complex.exp_add, show -Complex.I * ↑(θ 0 * 0 + θ 1 * (signNode α₁ / 2) +
                  θ 2 * (signNode β₁ / 2)) + Complex.I * ↑(θ 0 * 0 + θ 1 * (signNode α₂ / 2) +
                  θ 2 * (signNode β₂ / 2)) =
                  Complex.I * ↑(θ 1 * ((signNode α₂ - signNode α₁) / 2)) +
                  Complex.I * ↑(θ 2 * ((signNode β₂ - signNode β₁) / 2)) by push_cast; ring,
                Complex.exp_add]; ring
      simp_rw [hprod, sum_fin2_prod_unitBlendMass]
      simp [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.diagonal, mul_assoc]
    · have hprod : ∀ α₁ β₁ α₂ β₂ : Fin 2,
          star (edgePhaseFactor θ (1, α₁, β₁)) * elemMassMatrix τ h (1, α₁, β₁) (1, α₂, β₂) *
              edgePhaseFactor θ (1, α₂, β₂) =
            (h ^ 3 : ℂ) * ((unitBlendMassEntry τ α₁ α₂ : ℂ) *
              Complex.exp (Complex.I * ((θ 0 * ((signNode α₂ - signNode α₁) / 2) : ℝ) : ℂ))) *
              ((unitBlendMassEntry τ β₁ β₂ : ℂ) *
              Complex.exp (Complex.I * ((θ 2 * ((signNode β₂ - signNode β₁) / 2) : ℝ) : ℂ))) := by
        intro α₁ β₁ α₂ β₂
        rw [hM, star_edgePhaseFactor, edgePhaseFactor_def]
        simp only [Fin.sum_univ_three, edgeHalfShift_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        calc _ = (h ^ 3 : ℂ) * ↑(unitBlendMassEntry τ α₁ α₂) * ↑(unitBlendMassEntry τ β₁ β₂) *
              (Complex.exp (-Complex.I * ↑(θ 0 * (signNode α₁ / 2) + θ 1 * 0 +
                θ 2 * (signNode β₁ / 2))) *
              Complex.exp (Complex.I * ↑(θ 0 * (signNode α₂ / 2) + θ 1 * 0 +
                θ 2 * (signNode β₂ / 2)))) := by ring
          _ = _ := by
              rw [← Complex.exp_add, show -Complex.I * ↑(θ 0 * (signNode α₁ / 2) + θ 1 * 0 +
                  θ 2 * (signNode β₁ / 2)) + Complex.I * ↑(θ 0 * (signNode α₂ / 2) + θ 1 * 0 +
                  θ 2 * (signNode β₂ / 2)) =
                  Complex.I * ↑(θ 0 * ((signNode α₂ - signNode α₁) / 2)) +
                  Complex.I * ↑(θ 2 * ((signNode β₂ - signNode β₁) / 2)) by push_cast; ring,
                Complex.exp_add]; ring
      simp_rw [hprod, sum_fin2_prod_unitBlendMass]
      simp [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.diagonal, mul_assoc]
    · have hprod : ∀ α₁ β₁ α₂ β₂ : Fin 2,
          star (edgePhaseFactor θ (2, α₁, β₁)) * elemMassMatrix τ h (2, α₁, β₁) (2, α₂, β₂) *
              edgePhaseFactor θ (2, α₂, β₂) =
            (h ^ 3 : ℂ) * ((unitBlendMassEntry τ α₁ α₂ : ℂ) *
              Complex.exp (Complex.I * ((θ 0 * ((signNode α₂ - signNode α₁) / 2) : ℝ) : ℂ))) *
              ((unitBlendMassEntry τ β₁ β₂ : ℂ) *
              Complex.exp (Complex.I * ((θ 1 * ((signNode β₂ - signNode β₁) / 2) : ℝ) : ℂ))) := by
        intro α₁ β₁ α₂ β₂
        rw [hM, star_edgePhaseFactor, edgePhaseFactor_def]
        simp only [Fin.sum_univ_three, edgeHalfShift_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        calc _ = (h ^ 3 : ℂ) * ↑(unitBlendMassEntry τ α₁ α₂) * ↑(unitBlendMassEntry τ β₁ β₂) *
              (Complex.exp (-Complex.I * ↑(θ 0 * (signNode α₁ / 2) + θ 1 * (signNode β₁ / 2) +
                θ 2 * 0)) *
              Complex.exp (Complex.I * ↑(θ 0 * (signNode α₂ / 2) + θ 1 * (signNode β₂ / 2) +
                θ 2 * 0))) := by ring
          _ = _ := by
              rw [← Complex.exp_add, show -Complex.I * ↑(θ 0 * (signNode α₁ / 2) +
                  θ 1 * (signNode β₁ / 2) + θ 2 * 0) + Complex.I * ↑(θ 0 * (signNode α₂ / 2) +
                  θ 1 * (signNode β₂ / 2) + θ 2 * 0) =
                  Complex.I * ↑(θ 0 * ((signNode α₂ - signNode α₁) / 2)) +
                  Complex.I * ↑(θ 1 * ((signNode β₂ - signNode β₁) / 2)) by push_cast; ring,
                Complex.exp_add]; ring
      simp_rw [hprod, sum_fin2_prod_unitBlendMass]
      simp [edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.diagonal, mul_assoc]
  · have hlhs : (∑ ei ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = s),
        ∑ ej ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = t),
          star (edgePhaseFactor θ ei) * elemMassMatrix τ h ei ej * edgePhaseFactor θ ej) = 0 := by
      refine Finset.sum_eq_zero fun ei hei ↦ Finset.sum_eq_zero fun ej hej ↦ ?_
      rw [Finset.mem_filter] at hei hej
      rw [elemMassMatrix_apply hτ hh]; simp [hei.2, hej.2, hst]
    rw [hlhs, edgeMassSymbol_def, edgeMassSymbolDiag_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_ne _ hst, mul_zero]

/-- Exact Fourier action of `periodicMassMatrix` on `edgeFourierMode θ Uhat`:
`M_h *ᵥ edgeFourierMode θ Uhat = edgeFourierMode θ (edgeMassSymbol τ h θ *ᵥ Uhat)`. -/
theorem periodicMassMatrix_mulVec_edgeFourierMode (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h)
    {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ θ) (Uhat : Fin 3 → ℂ) :
    periodicMassMatrix N₁ N₂ N₃ τ h *ᵥ edgeFourierMode θ Uhat =
      edgeFourierMode θ (edgeMassSymbol τ h θ *ᵥ Uhat) := by
  rw [periodicMassMatrix_def, periodicElemAssemble_mulVec_edgeFourierMode N₁ N₂ N₃ _ hθ]
  congr 1; ext s; rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mass_fourier_symbol_entry hτ hh θ s t]

private lemma curlSymbol_eq_sum_fin2 (t : ℝ) :
    curlSymbol t =
      ∑ γ : Fin 2, (signNode γ : ℂ) *
        Complex.exp (Complex.I * ((t * (signNode γ / 2) : ℝ) : ℂ)) := by
  rw [Fin.sum_univ_two, curlSymbol_eq_exp_sub_exp]
  have hs0 : signNode 0 = -1 := rfl
  have hs1 : signNode 1 = 1 := rfl
  rw [hs0, hs1]
  have hn : Complex.exp (Complex.I * ((t * (-1 / 2) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  have hp : Complex.exp (Complex.I * ((t * (1 / 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  rw [hn, hp]; push_cast; ring

private lemma sum_cubeEdge_faceSign_edgePhaseFactor (θ : Fin 3 → ℝ) (d s : Fin 3) (γ : Fin 2) :
    (∑ α : Fin 2, ∑ β : Fin 2,
      (if faceBit (s, α, β) d = γ then (faceSign (s, α, β) d : ℂ) else 0) *
        edgePhaseFactor θ (s, α, β)) =
      Complex.exp (Complex.I * ((θ d * (signNode γ / 2) : ℝ) : ℂ)) *
        curlSymbolMatrix θ d s := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
  have hf_00 : ∀ α β : Fin 2, faceSign (0, α, β) 0 = 0 := fun _ _ ↦ rfl
  have hf_11 : ∀ α β : Fin 2, faceSign (1, α, β) 1 = 0 := fun _ _ ↦ rfl
  have hf_22 : ∀ α β : Fin 2, faceSign (2, α, β) 2 = 0 := fun _ _ ↦ rfl
  have hf_01 : ∀ α β : Fin 2, faceSign (1, α, β) 0 = -signNode β := fun _ _ ↦ rfl
  have hb_01 : ∀ α β : Fin 2, faceBit (1, α, β) 0 = α := fun _ _ ↦ rfl
  have hf_02 : ∀ α β : Fin 2, faceSign (2, α, β) 0 = signNode β := fun _ _ ↦ rfl
  have hb_02 : ∀ α β : Fin 2, faceBit (2, α, β) 0 = α := fun _ _ ↦ rfl
  have hf_10 : ∀ α β : Fin 2, faceSign (0, α, β) 1 = signNode β := fun _ _ ↦ rfl
  have hb_10 : ∀ α β : Fin 2, faceBit (0, α, β) 1 = α := fun _ _ ↦ rfl
  have hf_12 : ∀ α β : Fin 2, faceSign (2, α, β) 1 = -signNode α := fun _ _ ↦ rfl
  have hb_12 : ∀ α β : Fin 2, faceBit (2, α, β) 1 = β := fun _ _ ↦ rfl
  have hf_20 : ∀ α β : Fin 2, faceSign (0, α, β) 2 = -signNode α := fun _ _ ↦ rfl
  have hb_20 : ∀ α β : Fin 2, faceBit (0, α, β) 2 = β := fun _ _ ↦ rfl
  have hf_21 : ∀ α β : Fin 2, faceSign (1, α, β) 2 = signNode α := fun _ _ ↦ rfl
  have hb_21 : ∀ α β : Fin 2, faceBit (1, α, β) 2 = β := fun _ _ ↦ rfl
  rcases hd with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
  · simp [hf_00, curlSymbolMatrix_def]
  · simp_rw [hb_01, hf_01]
    rw [Finset.sum_eq_single γ _ (fun hm ↦ (hm (Finset.mem_univ γ)).elim)]
    · simp only [↓reduceIte, curlSymbolMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        curlSymbol_eq_sum_fin2, edgePhaseFactor_def, Fin.sum_univ_three, edgeHalfShift_one,
        Matrix.cons_val, mul_zero, add_zero, Complex.ofReal_add, Complex.ofReal_mul, mul_add,
        Complex.exp_add]
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ by push_cast; ring
    · intro α _ hα; simp [hα]
  · simp_rw [hb_02, hf_02]
    rw [Finset.sum_eq_single γ _ (fun hm ↦ (hm (Finset.mem_univ γ)).elim)]
    · simp only [↓reduceIte, curlSymbolMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, curlSymbol_eq_sum_fin2, edgePhaseFactor_def, Fin.sum_univ_three,
        edgeHalfShift_two, mul_zero, add_zero, Complex.ofReal_add, Complex.ofReal_mul, mul_add,
        Complex.exp_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    · intro α _ hα; simp [hα]
  · simp_rw [hb_10, hf_10]
    rw [Finset.sum_eq_single γ _ (fun hm ↦ (hm (Finset.mem_univ γ)).elim)]
    · simp only [↓reduceIte, curlSymbolMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        curlSymbol_eq_sum_fin2, edgePhaseFactor_def, Fin.sum_univ_three, edgeHalfShift_zero,
        Matrix.cons_val, mul_zero, zero_add, Complex.ofReal_add, Complex.ofReal_mul, mul_add,
        Complex.exp_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    · intro α _ hα; simp [hα]
  · simp [hf_11, curlSymbolMatrix_def]
  · simp_rw [hb_12, hf_12]; rw [Finset.sum_comm]
    rw [Finset.sum_eq_single γ _ (fun hm ↦ (hm (Finset.mem_univ γ)).elim)]
    · simp only [↓reduceIte, curlSymbolMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, curlSymbol_eq_sum_fin2, edgePhaseFactor_def, Fin.sum_univ_three,
        edgeHalfShift_two, mul_zero, add_zero, Complex.ofReal_add, Complex.ofReal_mul, mul_add,
        Complex.exp_add]
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ by push_cast; ring
    · intro β _ hβ; simp [hβ]
  · simp_rw [hb_20, hf_20]; rw [Finset.sum_comm]
    rw [Finset.sum_eq_single γ _ (fun hm ↦ (hm (Finset.mem_univ γ)).elim)]
    · simp only [↓reduceIte, curlSymbolMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, curlSymbol_eq_sum_fin2, edgePhaseFactor_def, Fin.sum_univ_three,
        edgeHalfShift_zero, mul_zero, zero_add, Complex.ofReal_add, Complex.ofReal_mul, mul_add,
        Complex.exp_add]
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ by push_cast; ring
    · intro β _ hβ; simp [hβ]
  · simp_rw [hb_21, hf_21]; rw [Finset.sum_comm]
    rw [Finset.sum_eq_single γ _ (fun hm ↦ (hm (Finset.mem_univ γ)).elim)]
    · simp only [↓reduceIte, curlSymbolMatrix_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, curlSymbol_eq_sum_fin2, edgePhaseFactor_def, Fin.sum_univ_three,
        edgeHalfShift_one, mul_zero, add_zero, Complex.ofReal_add, Complex.ofReal_mul, mul_add,
        Complex.exp_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    · intro β _ hβ; simp [hβ]
  · simp [hf_22, curlSymbolMatrix_def]

private lemma curlCurl_fourier_symbol_entry {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h)
    (θ : Fin 3 → ℝ) (s t : Fin 3) :
    (∑ ei ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = s),
     ∑ ej ∈ Finset.univ.filter (fun e : CubeEdge ↦ e.1 = t),
       star (edgePhaseFactor θ ei) * elemCurlCurlMatrix τ h ei ej * edgePhaseFactor θ ej) =
      edgeCurlCurlSymbol τ h θ s t := by
  have hRHS : edgeCurlCurlSymbol τ h θ s t =
      (h : ℂ) * ∑ d : Fin 3, (curlSymbolMatrix θ)ᴴ s d * (oneDimMassSymbol τ (θ d) : ℂ) *
        curlSymbolMatrix θ d t := by
    rw [edgeCurlCurlSymbol_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc,
      Matrix.mul_apply]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [faceMassSymbol_def, Matrix.diagonal_mul]; dsimp; ring
  rw [hRHS, sum_cubeEdge_filter_eq]
  simp_rw [sum_cubeEdge_filter_eq, elemCurlCurlMatrix_apply hτ hh]
  have hterm : ∀ α₁ β₁ α₂ β₂ : Fin 2,
      star (edgePhaseFactor θ (s, α₁, β₁)) *
          ((h : ℂ) * ∑ d : Fin 3,
            ((faceSign (s, α₁, β₁) d * faceSign (t, α₂, β₂) d *
              unitBlendMassEntry τ (faceBit (s, α₁, β₁) d) (faceBit (t, α₂, β₂) d) : ℝ) : ℂ)) *
          edgePhaseFactor θ (t, α₂, β₂) =
        (h : ℂ) * ∑ d : Fin 3, ∑ γ₁ : Fin 2, ∑ γ₂ : Fin 2,
          ((unitBlendMassEntry τ γ₁ γ₂ : ℂ) *
            ((if faceBit (s, α₁, β₁) d = γ₁ then (faceSign (s, α₁, β₁) d : ℂ) else 0) *
              star (edgePhaseFactor θ (s, α₁, β₁)))) *
            ((if faceBit (t, α₂, β₂) d = γ₂ then (faceSign (t, α₂, β₂) d : ℂ) else 0) *
              edgePhaseFactor θ (t, α₂, β₂)) := by
    intro α₁ β₁ α₂ β₂
    rw [mul_left_comm (star (edgePhaseFactor θ (s, α₁, β₁))) (h : ℂ), mul_assoc (h : ℂ)]
    congr 1; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_eq_single (faceBit (s, α₁, β₁) d)]
    · rw [Finset.sum_eq_single (faceBit (t, α₂, β₂) d)]
      · simp only [↓reduceIte]; push_cast; ring
      · intro γ₂ _ hγ₂; simp [hγ₂.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro γ₁ _ hγ₁; exact Finset.sum_eq_zero fun γ₂ _ ↦ by simp [hγ₁.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hswapD : ∀ f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 3 → ℂ,
      (∑ α₁ : Fin 2, ∑ β₁ : Fin 2, ∑ α₂ : Fin 2, ∑ β₂ : Fin 2, ∑ d : Fin 3, f α₁ β₁ α₂ β₂ d) =
        ∑ d : Fin 3, ∑ α₁ : Fin 2, ∑ β₁ : Fin 2, ∑ α₂ : Fin 2, ∑ β₂ : Fin 2, f α₁ β₁ α₂ β₂ d :=
    fun f ↦ by simp only [Fin.sum_univ_two, Fin.sum_univ_three]; ring
  rw [hswapD]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hswapG : ∀ g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ,
      (∑ α₁ : Fin 2, ∑ β₁ : Fin 2, ∑ α₂ : Fin 2, ∑ β₂ : Fin 2, ∑ γ₁ : Fin 2, ∑ γ₂ : Fin 2,
          g α₁ β₁ α₂ β₂ γ₁ γ₂) =
        ∑ γ₁ : Fin 2, ∑ γ₂ : Fin 2,
          ∑ α₁ : Fin 2, ∑ β₁ : Fin 2, ∑ α₂ : Fin 2, ∑ β₂ : Fin 2, g α₁ β₁ α₂ β₂ γ₁ γ₂ :=
    fun g ↦ by simp only [Fin.sum_univ_two]; ring
  rw [hswapG]
  have hfactorG : ∀ γ₁ γ₂ : Fin 2,
      (∑ α₁ : Fin 2, ∑ β₁ : Fin 2, ∑ α₂ : Fin 2, ∑ β₂ : Fin 2,
        ((unitBlendMassEntry τ γ₁ γ₂ : ℂ) *
          ((if faceBit (s, α₁, β₁) d = γ₁ then (faceSign (s, α₁, β₁) d : ℂ) else 0) *
            star (edgePhaseFactor θ (s, α₁, β₁)))) *
          ((if faceBit (t, α₂, β₂) d = γ₂ then (faceSign (t, α₂, β₂) d : ℂ) else 0) *
            edgePhaseFactor θ (t, α₂, β₂))) =
        (unitBlendMassEntry τ γ₁ γ₂ : ℂ) *
          (∑ α₁ : Fin 2, ∑ β₁ : Fin 2,
            (if faceBit (s, α₁, β₁) d = γ₁ then (faceSign (s, α₁, β₁) d : ℂ) else 0) *
              star (edgePhaseFactor θ (s, α₁, β₁))) *
          (∑ α₂ : Fin 2, ∑ β₂ : Fin 2,
            (if faceBit (t, α₂, β₂) d = γ₂ then (faceSign (t, α₂, β₂) d : ℂ) else 0) *
              edgePhaseFactor θ (t, α₂, β₂)) := fun γ₁ γ₂ ↦ by
    simp only [Fin.sum_univ_two]; ring
  have hstar_sum : ∀ γ₁ : Fin 2,
      (∑ α₁ : Fin 2, ∑ β₁ : Fin 2,
        (if faceBit (s, α₁, β₁) d = γ₁ then (faceSign (s, α₁, β₁) d : ℂ) else 0) *
          star (edgePhaseFactor θ (s, α₁, β₁))) =
      (curlSymbolMatrix θ)ᴴ s d *
        Complex.exp (-Complex.I * ((θ d * (signNode γ₁ / 2) : ℝ) : ℂ)) := by
    intro γ₁
    have hconj : star (∑ α₁ : Fin 2, ∑ β₁ : Fin 2,
        (if faceBit (s, α₁, β₁) d = γ₁ then (faceSign (s, α₁, β₁) d : ℂ) else 0) *
          edgePhaseFactor θ (s, α₁, β₁)) =
        ∑ α₁ : Fin 2, ∑ β₁ : Fin 2,
          (if faceBit (s, α₁, β₁) d = γ₁ then (faceSign (s, α₁, β₁) d : ℂ) else 0) *
            star (edgePhaseFactor θ (s, α₁, β₁)) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [star_sum]; refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
      rw [star_mul']; congr 1; split_ifs <;> simp
    rw [← hconj, sum_cubeEdge_faceSign_edgePhaseFactor θ d s γ₁, star_mul',
      Matrix.conjTranspose_apply, mul_comm (star (curlSymbolMatrix θ d s)),
      Complex.star_def, ← Complex.exp_conj]
    congr 2; rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  simp_rw [hfactorG, hstar_sum, sum_cubeEdge_faceSign_edgePhaseFactor]
  calc (∑ γ₁ : Fin 2, ∑ γ₂ : Fin 2,
          (unitBlendMassEntry τ γ₁ γ₂ : ℂ) *
            ((curlSymbolMatrix θ)ᴴ s d *
              Complex.exp (-Complex.I * ((θ d * (signNode γ₁ / 2) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((θ d * (signNode γ₂ / 2) : ℝ) : ℂ)) *
              curlSymbolMatrix θ d t))
      = (curlSymbolMatrix θ)ᴴ s d *
          (∑ γ₁ : Fin 2, ∑ γ₂ : Fin 2, (unitBlendMassEntry τ γ₁ γ₂ : ℂ) *
            Complex.exp (Complex.I * ((θ d * ((signNode γ₂ - signNode γ₁) / 2) : ℝ) : ℂ))) *
          curlSymbolMatrix θ d t := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
        have hexp :
            Complex.exp (-Complex.I * ((θ d * (signNode γ₁ / 2) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((θ d * (signNode γ₂ / 2) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((θ d * ((signNode γ₂ - signNode γ₁) / 2) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [show (unitBlendMassEntry τ γ₁ γ₂ : ℂ) *
              ((curlSymbolMatrix θ)ᴴ s d *
                Complex.exp (-Complex.I * ((θ d * (signNode γ₁ / 2) : ℝ) : ℂ))) *
              (Complex.exp (Complex.I * ((θ d * (signNode γ₂ / 2) : ℝ) : ℂ)) *
                curlSymbolMatrix θ d t) =
            (curlSymbolMatrix θ)ᴴ s d * ((unitBlendMassEntry τ γ₁ γ₂ : ℂ) *
              (Complex.exp (-Complex.I * ((θ d * (signNode γ₁ / 2) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((θ d * (signNode γ₂ / 2) : ℝ) : ℂ)))) *
              curlSymbolMatrix θ d t by ring, hexp]
    _ = (curlSymbolMatrix θ)ᴴ s d * (oneDimMassSymbol τ (θ d) : ℂ) *
          curlSymbolMatrix θ d t := by rw [sum_fin2_unitBlendMassEntry_exp]

/-- Exact Fourier action of `periodicCurlCurlMatrix` on `edgeFourierMode θ Uhat`:
`C_h *ᵥ edgeFourierMode θ Uhat = edgeFourierMode θ (edgeCurlCurlSymbol τ h θ *ᵥ Uhat)`. -/
theorem periodicCurlCurlMatrix_mulVec_edgeFourierMode (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h)
    {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ θ) (Uhat : Fin 3 → ℂ) :
    periodicCurlCurlMatrix N₁ N₂ N₃ τ h *ᵥ edgeFourierMode θ Uhat =
      edgeFourierMode θ (edgeCurlCurlSymbol τ h θ *ᵥ Uhat) := by
  rw [periodicCurlCurlMatrix_def, periodicElemAssemble_mulVec_edgeFourierMode N₁ N₂ N₃ _ hθ]
  congr 1; ext s; rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [curlCurl_fourier_symbol_entry hτ hh θ s t]

/-- Exact Fourier action of `periodicPhysicalMatrix` on `edgeFourierMode θ Uhat`:
`A_h *ᵥ edgeFourierMode θ Uhat = edgeFourierMode θ (edgeMaxwellSymbol τ h k₀ 0 θ *ᵥ Uhat)`. -/
theorem periodicPhysicalMatrix_mulVec_edgeFourierMode (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (k₀ : ℝ)
    {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ θ) (Uhat : Fin 3 → ℂ) :
    periodicPhysicalMatrix N₁ N₂ N₃ τ h k₀ *ᵥ edgeFourierMode θ Uhat =
      edgeFourierMode θ (edgeMaxwellSymbol τ h k₀ 0 θ *ᵥ Uhat) := by
  ext p
  rw [periodicPhysicalMatrix_def, physicalLevelMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [periodicCurlCurlMatrix_mulVec_edgeFourierMode N₁ N₂ N₃ hτ hh hθ Uhat,
    periodicMassMatrix_mulVec_edgeFourierMode N₁ N₂ N₃ hτ hh hθ Uhat,
    edgeFourierMode_linear]
  congr 1; ext s
  simp [edgeMaxwellSymbol_zero_shift, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- Exact Fourier action of `periodicShiftedMatrix` on `edgeFourierMode θ Uhat`:
`B_h^σ *ᵥ edgeFourierMode θ Uhat = edgeFourierMode θ (edgeMaxwellSymbol τ h k₀ σ θ *ᵥ Uhat)`. -/
theorem periodicShiftedMatrix_mulVec_edgeFourierMode (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (k₀ σ : ℝ)
    {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ θ) (Uhat : Fin 3 → ℂ) :
    periodicShiftedMatrix N₁ N₂ N₃ τ h k₀ σ *ᵥ edgeFourierMode θ Uhat =
      edgeFourierMode θ (edgeMaxwellSymbol τ h k₀ σ θ *ᵥ Uhat) := by
  ext p
  rw [periodicShiftedMatrix_def, shiftedLevelMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [periodicCurlCurlMatrix_mulVec_edgeFourierMode N₁ N₂ N₃ hτ hh hθ Uhat,
    periodicMassMatrix_mulVec_edgeFourierMode N₁ N₂ N₃ hτ hh hθ Uhat,
    edgeFourierMode_linear]
  congr 1; ext s
  simp [edgeMaxwellSymbol_def, Matrix.sub_mulVec, Matrix.smul_mulVec]

end PeriodicFourierAction

end Papers.arxiv_2608_22903
