module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. F. P. ten Eikelder, A. Brunk, "Symmetric
   structure-preserving discretization of N-phase incompressible fluid mixtures with arbitrary
   density ratios", arXiv:2606.12256, https://arxiv.org/abs/2606.12256. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Structure of the N-Phase NSCH Mixture Model

Finite-dimensional constitutive quantities and algebraic identities for the N-phase
Navier--Stokes--Cahn--Hilliard (NSCH) mixture model of ten Eikelder and Brunk
(`arXiv:2606.12256`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Contents

1. Gibbs simplex membership (`mem_gibbsSimplex_iff`), partial/total densities, phase-fraction
   clamping, and regularized density bounds.
2. Mixture-aware mobility matrix and regularized mobility matrix: symmetry, zero row/column sums,
   positive semidefiniteness of the diffusive dissipation form, pure-phase vanishing, and
   merge/face compatibility identities.
3. Symmetric velocity gradient, deviatoric strain, viscous stress tensor, symmetry, and viscous
   dissipation identity and nonnegativity.
4. Cahn--Hilliard gradient energy reformulation, capillarity positivity on the zero-sum subspace,
   repaired symmetric capillarity chemical potential vs. counterexample to the printed
   upper-triangular sum, and Flory--Huggins bulk energy identity.
5. Two-dimensional buoyancy vs. capillary barrier critical penetration radius equivalences.
-/

public noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_12256

/-! ### 1. Gibbs simplex, densities, and phase-fraction clamping -/

/-- A phase-fraction vector belongs to the Gibbs simplex iff its entries are nonnegative and sum
to one. -/
theorem mem_gibbsSimplex_iff {N : ℕ} {φ : Fin N → ℝ} :
    φ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights) ↔
      (∀ α : Fin N, 0 ≤ φ α) ∧ ∑ α : Fin N, φ α = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Every coordinate of a point in the Gibbs simplex is nonnegative. -/
theorem gibbsSimplex_nonneg {N : ℕ} {φ : Fin N → ℝ}
    (hφ : φ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights))
    (α : Fin N) : 0 ≤ φ α :=
  (mem_gibbsSimplex_iff.mp hφ).1 α

/-- The coordinates of a point in the Gibbs simplex sum to one. -/
theorem gibbsSimplex_sum_eq_one {N : ℕ} {φ : Fin N → ℝ}
    (hφ : φ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights)) :
    ∑ α : Fin N, φ α = 1 :=
  (mem_gibbsSimplex_iff.mp hφ).2

/-- Every coordinate of a point in the Gibbs simplex is at most one. -/
theorem gibbsSimplex_le_one {N : ℕ} {φ : Fin N → ℝ}
    (hφ : φ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights))
    (α : Fin N) : φ α ≤ 1 := by
  obtain ⟨h0, h1⟩ := mem_gibbsSimplex_iff.mp hφ
  rw [← h1]
  exact Finset.single_le_sum (fun β _ ↦ h0 β) (Finset.mem_univ α)

/-- Partial mass density `ρ_α φ_α` of phase `α`. -/
def partialDensity {N : ℕ} (ρ φ : Fin N → ℝ) (α : Fin N) : ℝ :=
  ρ α * φ α

theorem partialDensity_def {N : ℕ} (ρ φ : Fin N → ℝ) :
    partialDensity ρ φ = fun α ↦ ρ α * φ α := by rfl

@[simp]
theorem partialDensity_apply {N : ℕ} (ρ φ : Fin N → ℝ) (α : Fin N) :
    partialDensity ρ φ α = ρ α * φ α := by rfl

/-- Total mixture density `∑ α, ρ_α φ_α`. -/
def totalDensity {N : ℕ} (ρ φ : Fin N → ℝ) : ℝ :=
  ∑ α : Fin N, ρ α * φ α

theorem totalDensity_def {N : ℕ} (ρ : Fin N → ℝ) :
    totalDensity ρ = fun φ ↦ ∑ α : Fin N, ρ α * φ α := by rfl

@[simp]
theorem totalDensity_apply {N : ℕ} (ρ φ : Fin N → ℝ) :
    totalDensity ρ φ = ∑ α : Fin N, ρ α * φ α := by rfl

theorem totalDensity_eq_sum_partialDensity {N : ℕ} (ρ φ : Fin N → ℝ) :
    totalDensity ρ φ = ∑ α : Fin N, partialDensity ρ φ α := by rfl

/-- Total mixture density is nonnegative when all phase densities and fractions are
nonnegative. -/
theorem totalDensity_nonneg {N : ℕ} {ρ φ : Fin N → ℝ}
    (hρ : ∀ α, 0 ≤ ρ α) (hφ : ∀ α, 0 ≤ φ α) : 0 ≤ totalDensity ρ φ := by
  rw [totalDensity_apply]
  exact Finset.sum_nonneg fun α _ ↦ mul_nonneg (hρ α) (hφ α)

/-- Total mixture density is strictly positive on the Gibbs simplex for positive phase densities.
-/
theorem totalDensity_pos {N : ℕ} {ρ φ : Fin N → ℝ}
    (hρ : ∀ α, 0 < ρ α)
    (hφ : φ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights)) :
    0 < totalDensity ρ φ := by
  obtain ⟨h0, h1⟩ := mem_gibbsSimplex_iff.mp hφ
  have hex : ∃ α : Fin N, 0 < φ α := by
    by_contra! hle
    have hzero : ∑ α : Fin N, φ α = 0 :=
      Finset.sum_eq_zero fun α _ ↦ le_antisymm (hle α) (h0 α)
    linarith
  obtain ⟨α₀, hα₀⟩ := hex
  rw [totalDensity_apply]
  exact Finset.sum_pos' (fun α _ ↦ mul_nonneg (hρ α).le (h0 α))
    ⟨α₀, Finset.mem_univ α₀, mul_pos (hρ α₀) hα₀⟩

/-- Clamped volume fraction `max δ (min 1 x)` onto `[δ, 1]`. -/
def clampFraction (δ x : ℝ) : ℝ :=
  max δ (min 1 x)

theorem clampFraction_def (δ : ℝ) :
    clampFraction δ = fun x ↦ max δ (min 1 x) := by rfl

@[simp]
theorem clampFraction_apply (δ x : ℝ) :
    clampFraction δ x = max δ (min 1 x) := by rfl

theorem clampFraction_eq_of_mem_Icc {δ x : ℝ} (hlo : δ ≤ x) (hhi : x ≤ 1) :
    clampFraction δ x = x := by
  rw [clampFraction_apply, min_eq_right hhi, max_eq_right hlo]

theorem clampFraction_eq_one_of_one_le {δ x : ℝ} (hδ : δ ≤ 1) (hx : 1 ≤ x) :
    clampFraction δ x = 1 := by
  rw [clampFraction_apply, min_eq_left hx, max_eq_right hδ]

theorem clampFraction_eq_left_of_le {δ x : ℝ} (hx : x ≤ δ) :
    clampFraction δ x = δ := by
  rw [clampFraction_apply]
  exact max_eq_left (le_trans (min_le_right 1 x) hx)

theorem left_le_clampFraction (δ x : ℝ) : δ ≤ clampFraction δ x := by
  rw [clampFraction_apply]
  exact le_max_left δ _

theorem clampFraction_le_one {δ x : ℝ} (hδ : δ ≤ 1) : clampFraction δ x ≤ 1 := by
  rw [clampFraction_apply]
  exact max_le hδ (min_le_left 1 x)

theorem continuous_clampFraction (δ : ℝ) : Continuous (clampFraction δ) := by
  rw [clampFraction_def]
  fun_prop

theorem continuous_clampFraction_uncurry : Continuous (Function.uncurry clampFraction) := by
  change Continuous fun p : ℝ × ℝ ↦ clampFraction p.1 p.2
  simp only [clampFraction_apply]
  fun_prop

theorem abs_clampFraction_sub_le (δ x y : ℝ) :
    |clampFraction δ x - clampFraction δ y| ≤ |x - y| := by
  rw [abs_le]
  constructor <;>
    · simp only [clampFraction_apply, max_def, min_def]
      split_ifs <;> linarith [abs_nonneg (x - y), le_abs_self (x - y), neg_le_abs (x - y)]

/-- Regularized total mixture density `∑ α, ρ_α clampFraction δ (φ_α)`. -/
def regTotalDensity {N : ℕ} (ρ : Fin N → ℝ) (δ : ℝ) (φ : Fin N → ℝ) : ℝ :=
  ∑ α : Fin N, ρ α * clampFraction δ (φ α)

theorem regTotalDensity_def {N : ℕ} (ρ : Fin N → ℝ) (δ : ℝ) :
    regTotalDensity ρ δ = fun φ ↦ ∑ α : Fin N, ρ α * clampFraction δ (φ α) := by rfl

@[simp]
theorem regTotalDensity_apply {N : ℕ} (ρ : Fin N → ℝ) (δ : ℝ) (φ : Fin N → ℝ) :
    regTotalDensity ρ δ φ = ∑ α : Fin N, ρ α * max δ (min 1 (φ α)) := by rfl

theorem regTotalDensity_nonneg {N : ℕ} {ρ : Fin N → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hρ : ∀ α, 0 ≤ ρ α) (φ : Fin N → ℝ) : 0 ≤ regTotalDensity ρ δ φ := by
  rw [regTotalDensity_def]
  exact Finset.sum_nonneg fun α _ ↦
    mul_nonneg (hρ α) (le_trans hδ (left_le_clampFraction δ (φ α)))

theorem regTotalDensity_pos {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hρ : ∀ α, 0 < ρ α) (φ : Fin N → ℝ) : 0 < regTotalDensity ρ δ φ := by
  rw [regTotalDensity_def]
  exact Finset.sum_pos
    (fun α _ ↦ mul_pos (hρ α) (lt_of_lt_of_le hδ (left_le_clampFraction δ (φ α))))
    Finset.univ_nonempty

/-! ### 2. Mixture-aware mobility matrix and diffusive flux -/

/-- Mixture-aware degenerate mobility matrix `M_{αβ}(φ)`. -/
def mobilityMatrix {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) (α β : Fin N) : ℝ :=
  if α = β then φ α * ∑ γ ∈ Finset.univ.erase α, m α γ * φ γ else -m α β * φ α * φ β

theorem mobilityMatrix_def {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) :
    mobilityMatrix m φ = fun α β ↦
      if α = β then φ α * ∑ γ ∈ Finset.univ.erase α, m α γ * φ γ else -m α β * φ α * φ β := by
  rfl

@[simp]
theorem mobilityMatrix_apply {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) (α β : Fin N) :
    mobilityMatrix m φ α β =
      if α = β then φ α * ∑ γ ∈ Finset.univ.erase α, m α γ * φ γ else -m α β * φ α * φ β := by
  rfl

theorem mobilityMatrix_ne {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) {α β : Fin N}
    (h : α ≠ β) : mobilityMatrix m φ α β = -m α β * φ α * φ β := by
  simp [h]

theorem mobilityMatrix_diag {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) {α β : Fin N}
    (h : α = β) : mobilityMatrix m φ α β = φ α * ∑ γ ∈ Finset.univ.erase α, m α γ * φ γ := by
  simp [h]

theorem mobilityMatrix_self {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) (α : Fin N) :
    mobilityMatrix m φ α α = φ α * ∑ γ ∈ Finset.univ.erase α, m α γ * φ γ := by
  simp

/-- Regularized mixture-aware mobility matrix evaluated at clamped phase fractions. -/
def regMobilityMatrix {N : ℕ} (m : Fin N → Fin N → ℝ) (δ : ℝ) (φ : Fin N → ℝ) :
    Fin N → Fin N → ℝ :=
  mobilityMatrix m (fun α ↦ clampFraction δ (φ α))

theorem regMobilityMatrix_def {N : ℕ} (m : Fin N → Fin N → ℝ) (δ : ℝ) (φ : Fin N → ℝ) :
    regMobilityMatrix m δ φ = mobilityMatrix m (fun α ↦ clampFraction δ (φ α)) := by rfl

theorem regMobilityMatrix_eq {N : ℕ} (m : Fin N → Fin N → ℝ) (δ : ℝ) (φ : Fin N → ℝ)
    (α β : Fin N) :
    regMobilityMatrix m δ φ α β = mobilityMatrix m (fun γ ↦ clampFraction δ (φ γ)) α β := by rfl

@[simp]
theorem regMobilityMatrix_apply {N : ℕ} (m : Fin N → Fin N → ℝ) (δ : ℝ) (φ : Fin N → ℝ)
    (α β : Fin N) :
    regMobilityMatrix m δ φ α β =
      if α = β then
        max δ (min 1 (φ α)) * ∑ γ ∈ Finset.univ.erase α, m α γ * max δ (min 1 (φ γ))
      else -m α β * max δ (min 1 (φ α)) * max δ (min 1 (φ β)) := by
  rfl

/-- Diffusive flux `J_α = -∑ β, M_{αβ} ∇g_β`. -/
def diffusiveFlux {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (gradG : Fin N → E) (α : Fin N) : E :=
  -∑ β : Fin N, mobilityMatrix m φ α β • gradG β

theorem diffusiveFlux_def {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (gradG : Fin N → E) :
    diffusiveFlux m φ gradG = fun α ↦ -∑ β : Fin N, mobilityMatrix m φ α β • gradG β := by rfl

theorem diffusiveFlux_eq {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (gradG : Fin N → E) (α : Fin N) :
    diffusiveFlux m φ gradG α = -∑ β : Fin N, mobilityMatrix m φ α β • gradG β := by rfl

@[simp]
theorem diffusiveFlux_apply {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (gradG : Fin N → E) (α : Fin N) :
    diffusiveFlux m φ gradG α =
      -∑ β : Fin N,
        (if α = β then φ α * ∑ γ ∈ Finset.univ.erase α, m α γ * φ γ else -m α β * φ α * φ β) •
          gradG β := by
  rfl

/-- Symmetry of `mobilityMatrix` when the pairwise mobility coefficients are symmetric. -/
theorem mobilityMatrix_symm {N : ℕ} {m : Fin N → Fin N → ℝ}
    (hm : ∀ α β, m α β = m β α) (φ : Fin N → ℝ) (α β : Fin N) :
    mobilityMatrix m φ α β = mobilityMatrix m φ β α := by
  by_cases h : α = β
  · subst h; rfl
  · simp [h, Ne.symm h, hm α β]
    ring

/-- Unconditional zero row sum of the mixture-aware mobility matrix. -/
theorem sum_mobilityMatrix_row {N : ℕ} (m : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) (α : Fin N) :
    ∑ β : Fin N, mobilityMatrix m φ α β = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), mobilityMatrix_self]
  have hsum : ∑ β ∈ Finset.univ.erase α, mobilityMatrix m φ α β =
      -(φ α * ∑ β ∈ Finset.univ.erase α, m α β * φ β) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [mobilityMatrix_ne m φ (Finset.ne_of_mem_erase hβ).symm]
    ring
  rw [hsum, add_neg_cancel]

/-- Zero column sum of `mobilityMatrix` when `m` is symmetric. -/
theorem sum_mobilityMatrix_col {N : ℕ} {m : Fin N → Fin N → ℝ}
    (hm : ∀ α β, m α β = m β α) (φ : Fin N → ℝ) (β : Fin N) :
    ∑ α : Fin N, mobilityMatrix m φ α β = 0 := by
  simpa only [mobilityMatrix_symm hm φ] using sum_mobilityMatrix_row m φ β

/-- Total diffusive flux vanishes when `m` is symmetric. -/
theorem sum_diffusiveFlux {N : ℕ} {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α)
    (φ : Fin N → ℝ) {E : Type*} [AddCommGroup E] [Module ℝ E] (gradG : Fin N → E) :
    ∑ α : Fin N, diffusiveFlux m φ gradG α = 0 := by
  simp only [diffusiveFlux_eq, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have hcol : ∑ β : Fin N, ∑ α : Fin N, mobilityMatrix m φ α β • gradG β = 0 :=
    Finset.sum_eq_zero fun β _ ↦ by
      rw [← Finset.sum_smul, sum_mobilityMatrix_col hm φ β, zero_smul]
  rw [hcol, neg_zero]

/-- Quadratic-form identity rewriting `∑ α β, M_{αβ}(φ) ⟪u_α, u_β⟫_ℝ` as a weighted sum of
squared differences. -/
theorem mobilityQuadratic_eq_sum_norm_sq {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α)
    (φ : Fin N → ℝ) (u : Fin N → E) :
    ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m φ α β * ⟪u α, u β⟫_ℝ =
      (1 / 2 : ℝ) * ∑ α : Fin N, ∑ β : Fin N, m α β * φ α * φ β * ‖u α - u β‖ ^ 2 := by
  have hrow (α : Fin N) :
      ∑ β : Fin N, mobilityMatrix m φ α β * ⟪u α, u β⟫_ℝ =
        ∑ β : Fin N, m α β * φ α * φ β * (⟪u α, u α⟫_ℝ - ⟪u α, u β⟫_ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α), mobilityMatrix_self]
    have h1 : φ α * (∑ γ ∈ Finset.univ.erase α, m α γ * φ γ) * ⟪u α, u α⟫_ℝ =
        ∑ β ∈ Finset.univ.erase α, m α β * φ α * φ β * ⟪u α, u α⟫_ℝ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    have h2 : ∑ β ∈ Finset.univ.erase α, mobilityMatrix m φ α β * ⟪u α, u β⟫_ℝ =
        ∑ β ∈ Finset.univ.erase α, -(m α β * φ α * φ β * ⟪u α, u β⟫_ℝ) := by
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [mobilityMatrix_ne m φ (Finset.ne_of_mem_erase hβ).symm]
      ring
    rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
    have hself : m α α * φ α * φ α * (⟪u α, u α⟫_ℝ - ⟪u α, u α⟫_ℝ) = 0 := by simp
    rw [hself, zero_add]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  have hsum :
      ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m φ α β * ⟪u α, u β⟫_ℝ =
        ∑ α : Fin N, ∑ β : Fin N, m α β * φ α * φ β * (⟪u α, u α⟫_ℝ - ⟪u α, u β⟫_ℝ) :=
    Finset.sum_congr rfl fun α _ ↦ hrow α
  have hswap :
      ∑ α : Fin N, ∑ β : Fin N, m α β * φ α * φ β * (⟪u α, u α⟫_ℝ - ⟪u α, u β⟫_ℝ) =
        ∑ α : Fin N, ∑ β : Fin N, m α β * φ α * φ β * (⟪u β, u β⟫_ℝ - ⟪u α, u β⟫_ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hm β α, real_inner_comm (u β) (u α)]
    ring
  have hdouble :
      2 * ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m φ α β * ⟪u α, u β⟫_ℝ =
        ∑ α : Fin N, ∑ β : Fin N, m α β * φ α * φ β * ‖u α - u β‖ ^ 2 := by
    calc
      2 * ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m φ α β * ⟪u α, u β⟫_ℝ
          = ∑ α : Fin N, ∑ β : Fin N,
              m α β * φ α * φ β * (⟪u α, u α⟫_ℝ - ⟪u α, u β⟫_ℝ) +
            ∑ α : Fin N, ∑ β : Fin N,
              m α β * φ α * φ β * (⟪u β, u β⟫_ℝ - ⟪u α, u β⟫_ℝ) := by
              rw [hsum, two_mul]
              conv_lhs => arg 2; rw [hswap]
      _ = ∑ α : Fin N, ∑ β : Fin N, m α β * φ α * φ β * ‖u α - u β‖ ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
            ring
  linarith

/-- Nonnegativity of the mobility quadratic form for nonnegative symmetric pairwise mobilities and
nonnegative phase fractions. -/
theorem mobilityQuadratic_nonneg {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α)
    (hm_nonneg : ∀ α β, 0 ≤ m α β) {φ : Fin N → ℝ} (hφ : ∀ α, 0 ≤ φ α) (u : Fin N → E) :
    0 ≤ ∑ α : Fin N, ∑ β : Fin N, mobilityMatrix m φ α β * ⟪u α, u β⟫_ℝ := by
  rw [mobilityQuadratic_eq_sum_norm_sq hm]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg (hm_nonneg α β) (hφ α)) (hφ β)) (sq_nonneg _)

theorem regMobilityMatrix_symm {N : ℕ} {m : Fin N → Fin N → ℝ}
    (hm : ∀ α β, m α β = m β α) (δ : ℝ) (φ : Fin N → ℝ) (α β : Fin N) :
    regMobilityMatrix m δ φ α β = regMobilityMatrix m δ φ β α :=
  mobilityMatrix_symm hm (fun γ ↦ clampFraction δ (φ γ)) α β

theorem sum_regMobilityMatrix_row {N : ℕ} (m : Fin N → Fin N → ℝ) (δ : ℝ) (φ : Fin N → ℝ)
    (α : Fin N) : ∑ β : Fin N, regMobilityMatrix m δ φ α β = 0 :=
  sum_mobilityMatrix_row m (fun γ ↦ clampFraction δ (φ γ)) α

theorem sum_regMobilityMatrix_col {N : ℕ} {m : Fin N → Fin N → ℝ}
    (hm : ∀ α β, m α β = m β α) (δ : ℝ) (φ : Fin N → ℝ) (β : Fin N) :
    ∑ α : Fin N, regMobilityMatrix m δ φ α β = 0 :=
  sum_mobilityMatrix_col hm (fun γ ↦ clampFraction δ (φ γ)) β

/-- Positive semidefiniteness of the regularized mobility quadratic form for arbitrary `φ` when
`0 ≤ δ`. -/
theorem regMobilityQuadratic_nonneg {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin N → Fin N → ℝ} (hm : ∀ α β, m α β = m β α)
    (hm_nonneg : ∀ α β, 0 ≤ m α β) {δ : ℝ} (hδ : 0 ≤ δ) (φ : Fin N → ℝ) (u : Fin N → E) :
    0 ≤ ∑ α : Fin N, ∑ β : Fin N, regMobilityMatrix m δ φ α β * ⟪u α, u β⟫_ℝ :=
  mobilityQuadratic_nonneg hm hm_nonneg
    (fun α ↦ le_trans hδ (left_le_clampFraction δ (φ α))) u

private theorem purePhase_eq_zero_of_ne {N : ℕ} {φ : Fin N → ℝ}
    (hφ : φ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights))
    {α₀ γ : Fin N} (hpure : φ α₀ = 1) (hγ : γ ≠ α₀) : φ γ = 0 := by
  obtain ⟨h0, h1⟩ := mem_gibbsSimplex_iff.mp hφ
  have hle : φ α₀ + φ γ ≤ ∑ β : Fin N, φ β := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀)]
    exact add_le_add_right (Finset.single_le_sum (fun β _ ↦ h0 β)
      (Finset.mem_erase.mpr ⟨hγ, Finset.mem_univ γ⟩)) _
  linarith [h0 γ]

/-- In a pure phase (`φ α₀ = 1` on the Gibbs simplex), the entire mobility matrix vanishes. -/
theorem mobilityMatrix_eq_zero_of_purePhase {N : ℕ} (m : Fin N → Fin N → ℝ) {φ : Fin N → ℝ}
    (hφ : φ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights))
    {α₀ : Fin N} (hpure : φ α₀ = 1) : mobilityMatrix m φ = 0 := by
  ext α β
  rw [Pi.zero_apply, Pi.zero_apply, mobilityMatrix_apply]
  split_ifs with h
  · subst h
    by_cases hα : α = α₀
    · subst hα
      have hzero : ∑ γ ∈ Finset.univ.erase α, m α γ * φ γ = 0 :=
        Finset.sum_eq_zero fun γ hγ ↦ by
          rw [purePhase_eq_zero_of_ne hφ hpure (Finset.ne_of_mem_erase hγ), mul_zero]
      rw [hzero, mul_zero]
    · rw [purePhase_eq_zero_of_ne hφ hpure hα, zero_mul]
  · by_cases hα : α = α₀
    · subst hα
      have hβ : β ≠ α := Ne.symm h
      rw [purePhase_eq_zero_of_ne hφ hpure hβ, mul_zero]
    · rw [purePhase_eq_zero_of_ne hφ hpure hα, mul_zero, zero_mul]

/-- In a pure phase (`φ α₀ = 1` on the Gibbs simplex), every diffusive flux vanishes. -/
theorem diffusiveFlux_eq_zero_of_purePhase {N : ℕ} (m : Fin N → Fin N → ℝ) {φ : Fin N → ℝ}
    (hφ : φ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights))
    {α₀ : Fin N} (hpure : φ α₀ = 1) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gradG : Fin N → E) : diffusiveFlux m φ gradG = 0 := by
  ext α
  rw [Pi.zero_apply, diffusiveFlux_eq, mobilityMatrix_eq_zero_of_purePhase m hφ hpure]
  simp

private theorem sum_fin_add_two {n : ℕ} (f : Fin (n + 2) → ℝ) :
    ∑ γ : Fin (n + 2), f γ = f 0 + (∑ k : Fin n, f k.succ.castSucc) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp [Fin.castSucc_zero, add_assoc]

/-- Merging phases `0` and `Fin.last (n + 1)`: entries at non-merged indices `i, j ≠ 0`. -/
theorem mobilityMatrix_merge_other {n : ℕ} (m : Fin (n + 2) → Fin (n + 2) → ℝ)
    (φ : Fin (n + 2) → ℝ)
    (hm_col : ∀ α : Fin (n + 1), α ≠ 0 → m α.castSucc 0 = m α.castSucc (Fin.last (n + 1)))
    {i j : Fin (n + 1)} (hi : i ≠ 0) (hj : j ≠ 0) :
    mobilityMatrix m φ i.castSucc j.castSucc =
      mobilityMatrix (fun a b ↦ m a.castSucc b.castSucc)
        (fun a ↦ if a = 0 then φ 0 + φ (Fin.last (n + 1)) else φ a.castSucc) i j := by
  by_cases hij : i = j
  · subst hij
    rw [mobilityMatrix_self, mobilityMatrix_self]
    simp only [hi, ↓reduceIte]
    congr 1
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i.castSucc),
      Finset.sum_erase_eq_sub (Finset.mem_univ i), sum_fin_add_two, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.succ_ne_zero, hi, ↓reduceIte]
    rw [← hm_col i hi]
    ring
  · have hcast : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective _ h)
    rw [mobilityMatrix_ne _ _ hcast, mobilityMatrix_ne _ _ hij]
    simp only [hi, hj, ↓reduceIte]

/-- Merging phases `0` and `Fin.last (n + 1)`: sum of the `0` and `Fin.last` rows at `j ≠ 0`. -/
theorem mobilityMatrix_merge_sum_endpoints {n : ℕ} (m : Fin (n + 2) → Fin (n + 2) → ℝ)
    (φ : Fin (n + 2) → ℝ)
    (hm_row : ∀ α : Fin (n + 1), α ≠ 0 → m 0 α.castSucc = m (Fin.last (n + 1)) α.castSucc)
    {j : Fin (n + 1)} (hj : j ≠ 0) :
    mobilityMatrix m φ 0 j.castSucc + mobilityMatrix m φ (Fin.last (n + 1)) j.castSucc =
      mobilityMatrix (fun a b ↦ m a.castSucc b.castSucc)
        (fun a ↦ if a = 0 then φ 0 + φ (Fin.last (n + 1)) else φ a.castSucc) 0 j := by
  have h0j : (0 : Fin (n + 2)) ≠ j.castSucc := fun h ↦ hj (Fin.castSucc_injective _ h.symm)
  have hlj : Fin.last (n + 1) ≠ j.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last j)
  rw [mobilityMatrix_ne _ _ h0j, mobilityMatrix_ne _ _ hlj, mobilityMatrix_ne _ _ hj.symm]
  simp only [hj, ↓reduceIte, Fin.castSucc_zero, ← hm_row j hj]
  ring

/-- Merging phases `0` and `Fin.last (n + 1)`: sum of the `0` and `Fin.last` columns at
`i ≠ 0`. -/
theorem mobilityMatrix_merge_row_sum_endpoints {n : ℕ} (m : Fin (n + 2) → Fin (n + 2) → ℝ)
    (φ : Fin (n + 2) → ℝ)
    (hm_col : ∀ α : Fin (n + 1), α ≠ 0 → m α.castSucc 0 = m α.castSucc (Fin.last (n + 1)))
    {i : Fin (n + 1)} (hi : i ≠ 0) :
    mobilityMatrix m φ i.castSucc 0 + mobilityMatrix m φ i.castSucc (Fin.last (n + 1)) =
      mobilityMatrix (fun a b ↦ m a.castSucc b.castSucc)
        (fun a ↦ if a = 0 then φ 0 + φ (Fin.last (n + 1)) else φ a.castSucc) i 0 := by
  have hi0 : i.castSucc ≠ (0 : Fin (n + 2)) := fun h ↦ hi (Fin.castSucc_injective _ h)
  have hil : i.castSucc ≠ Fin.last (n + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last i)
  rw [mobilityMatrix_ne _ _ hi0, mobilityMatrix_ne _ _ hil, mobilityMatrix_ne _ _ hi]
  simp only [hi, ↓reduceIte, Fin.castSucc_zero, ← hm_col i hi]
  ring

/-- Merging phases `0` and `Fin.last (n + 1)`: `2 × 2` corner block sum equals the `(0, 0)`
entry of the reduced mobility matrix. -/
theorem mobilityMatrix_merge_corners {n : ℕ} (m : Fin (n + 2) → Fin (n + 2) → ℝ)
    (φ : Fin (n + 2) → ℝ)
    (hm_row : ∀ α : Fin (n + 1), α ≠ 0 → m 0 α.castSucc = m (Fin.last (n + 1)) α.castSucc) :
    mobilityMatrix m φ 0 0 + mobilityMatrix m φ 0 (Fin.last (n + 1)) +
      mobilityMatrix m φ (Fin.last (n + 1)) 0 +
      mobilityMatrix m φ (Fin.last (n + 1)) (Fin.last (n + 1)) =
      mobilityMatrix (fun a b ↦ m a.castSucc b.castSucc)
        (fun a ↦ if a = 0 then φ 0 + φ (Fin.last (n + 1)) else φ a.castSucc) 0 0 := by
  have h0l : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := Fin.ne_of_lt (Fin.last_pos (n := n))
  rw [mobilityMatrix_self, mobilityMatrix_ne _ _ h0l, mobilityMatrix_ne _ _ h0l.symm,
    mobilityMatrix_self, mobilityMatrix_self]
  simp only [↓reduceIte]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (n + 2))),
    Finset.sum_erase_eq_sub (Finset.mem_univ (Fin.last (n + 1))),
    Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (n + 1)))]
  rw [sum_fin_add_two, sum_fin_add_two, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.succ_ne_zero, ↓reduceIte]
  have htail :
      ∑ k : Fin n, m (Fin.last (n + 1)) k.succ.castSucc * φ k.succ.castSucc =
        ∑ k : Fin n, m 0 k.succ.castSucc * φ k.succ.castSucc :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hm_row k.succ (Fin.succ_ne_zero k)]
  rw [htail]
  ring

/-- On a simplex face `φ p = 0`, row `p` and column `p` of `mobilityMatrix` vanish. -/
theorem mobilityMatrix_face_zero {n : ℕ} (m : Fin (n + 1) → Fin (n + 1) → ℝ)
    (φ : Fin (n + 1) → ℝ) {p : Fin (n + 1)} (hp : φ p = 0) {α β : Fin (n + 1)}
    (h : α = p ∨ β = p) : mobilityMatrix m φ α β = 0 := by
  rw [mobilityMatrix_apply]
  rcases h with rfl | rfl <;> split_ifs with h'
  · simp [hp]
  · simp [hp]
  · subst h'; simp [hp]
  · simp [hp]

/-- On a simplex face `φ p = 0`, deleting phase `p` via `p.succAbove` recovers the reduced
`n`-phase mobility matrix. -/
theorem mobilityMatrix_face_succAbove {n : ℕ} (m : Fin (n + 1) → Fin (n + 1) → ℝ)
    (φ : Fin (n + 1) → ℝ) {p : Fin (n + 1)} (hp : φ p = 0) (i j : Fin n) :
    mobilityMatrix m φ (p.succAbove i) (p.succAbove j) =
      mobilityMatrix (fun a b ↦ m (p.succAbove a) (p.succAbove b))
        (fun a ↦ φ (p.succAbove a)) i j := by
  by_cases hij : i = j
  · subst hij
    rw [mobilityMatrix_self, mobilityMatrix_self]
    congr 1
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (p.succAbove i)),
      Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_succAbove _ p, hp, mul_zero,
      zero_add]
  · have hne : p.succAbove i ≠ p.succAbove j :=
      fun h ↦ hij (Fin.succAbove_right_injective h)
    rw [mobilityMatrix_ne _ _ hne, mobilityMatrix_ne _ _ hij]

/-! ### 3. Viscous stress tensor and dissipation -/

/-- Symmetric part `(G + Gᵀ) / 2` of a velocity gradient matrix `G`. -/
def symmGrad {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (G + Gᵀ)

theorem symmGrad_def {d : ℕ} :
    symmGrad (d := d) = fun G ↦ (1 / 2 : ℝ) • (G + Gᵀ) := by rfl

@[simp]
theorem symmGrad_apply {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    symmGrad G i j = (1 / 2 : ℝ) * (G i j + G j i) := by rfl

theorem symmGrad_transpose_eq {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    (symmGrad G)ᵀ = symmGrad G := by
  ext i j
  simp [add_comm]

/-- Deviatoric symmetric velocity gradient `symmGrad G - (tr G / d) • I`. -/
def devSymmGrad {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  symmGrad G - (Matrix.trace G / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem devSymmGrad_def {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    devSymmGrad G = symmGrad G - (Matrix.trace G / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

@[simp]
theorem devSymmGrad_apply {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    devSymmGrad G i j =
      (1 / 2 : ℝ) * (G i j + G j i) - (Matrix.trace G / (d : ℝ)) * (if i = j then 1 else 0) := by
  simp [devSymmGrad_def, Matrix.one_apply]

/-- Viscous stress tensor `ν * (2 * symmGrad G + barLam * tr(G) * I)`. -/
def viscousStress {d : ℕ} (ν barLam : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ν • ((2 : ℝ) • symmGrad G + barLam • Matrix.trace G • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem viscousStress_def {d : ℕ} (ν barLam : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    viscousStress ν barLam G =
      ν • ((2 : ℝ) • symmGrad G + barLam • Matrix.trace G • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

@[simp]
theorem viscousStress_apply {d : ℕ} (ν barLam : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    viscousStress ν barLam G i j =
      ν * (G i j + G j i + barLam * (Matrix.trace G * (if i = j then 1 else 0))) := by
  simp only [viscousStress_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    symmGrad_apply, Matrix.one_apply]
  ring

/-- Symmetry of the viscous stress tensor. -/
theorem viscousStress_transpose_eq {d : ℕ} (ν barLam : ℝ) (G : Matrix (Fin d) (Fin d) ℝ) :
    (viscousStress ν barLam G)ᵀ = viscousStress ν barLam G := by
  ext i j
  simp [add_comm, eq_comm]

/-- Matrix Frobenius inner product `∑ i j, A i j * B i j`. -/
def frobeniusInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

theorem frobeniusInner_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by rfl

@[simp]
theorem frobeniusInner_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by rfl

private theorem frobeniusInner_self_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusInner A A := by
  rw [frobeniusInner_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

/-- Exact viscous dissipation identity decomposing `viscousStress ν barLam G : G` into deviatoric
shear and bulk divergence squares. -/
theorem frobeniusInner_viscousStress_eq {d : ℕ} (hd : 0 < d) (ν barLam : ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (viscousStress ν barLam G) G =
      2 * ν * frobeniusInner (devSymmGrad G) (devSymmGrad G) +
        ν * (barLam + 2 / (d : ℝ)) * (Matrix.trace G) ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let t : ℝ := Matrix.trace G
  have htr : ∑ i : Fin d, G i i = t := rfl
  have hSG_eq :
      frobeniusInner (symmGrad G) (symmGrad G) = frobeniusInner (symmGrad G) G := by
    rw [← sub_eq_zero]
    simp only [frobeniusInner_apply, symmGrad_apply]
    have hdiff :
        ∑ i : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * (G i j + G j i)) * ((1 / 2 : ℝ) * (G i j + G j i)) -
        ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) * (G i j + G j i) * G i j =
          (1 / 4 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, G j i ^ 2 -
            ∑ i : Fin d, ∑ j : Fin d, G i j ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ G j i ^ 2),
      sub_self, mul_zero]
  have hdev :
      frobeniusInner (devSymmGrad G) (devSymmGrad G) =
        frobeniusInner (symmGrad G) G - t ^ 2 / (d : ℝ) := by
    have h1 :
        ∑ i : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * (G i j + G j i)) * ((1 / 2 : ℝ) * (G i j + G j i)) =
          frobeniusInner (symmGrad G) G := by
      simpa only [frobeniusInner_apply, symmGrad_apply] using hSG_eq
    have h2 :
        ∑ i : Fin d, ∑ j : Fin d,
          (2 : ℝ) * (t / d) * (((1 / 2 : ℝ) * (G i j + G j i)) * (if i = j then 1 else 0)) =
          2 * t ^ 2 / (d : ℝ) := by
      have hdiag :
          ∑ i : Fin d, ∑ j : Fin d,
            ((1 / 2 : ℝ) * (G i j + G j i)) * (if i = j then 1 else 0) = t := by
        calc
          ∑ i : Fin d, ∑ j : Fin d, ((1 / 2 : ℝ) * (G i j + G j i)) * (if i = j then 1 else 0)
              = ∑ i : Fin d, (1 / 2 : ℝ) * (G i i + G i i) := by
                refine Finset.sum_congr rfl fun i _ ↦ by simp
          _ = t := by
                rw [← htr]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [← Finset.mul_sum, hdiag]
      ring
    have h3 :
        ∑ i : Fin d, ∑ j : Fin d,
          (t / d) ^ 2 * ((if i = j then (1 : ℝ) else 0) * (if i = j then 1 else 0)) =
          t ^ 2 / (d : ℝ) := by
      have hcard :
          ∑ i : Fin d, ∑ j : Fin d,
            (if i = j then (1 : ℝ) else 0) * (if i = j then 1 else 0) = (d : ℝ) := by
        simp
      simp only [← Finset.mul_sum, hcard]
      field_simp
    have hpt :
        frobeniusInner (devSymmGrad G) (devSymmGrad G) =
          (∑ i : Fin d, ∑ j : Fin d,
            ((1 / 2 : ℝ) * (G i j + G j i)) * ((1 / 2 : ℝ) * (G i j + G j i))) -
          (∑ i : Fin d, ∑ j : Fin d,
            (2 : ℝ) * (t / d) * (((1 / 2 : ℝ) * (G i j + G j i)) * (if i = j then 1 else 0))) +
          (∑ i : Fin d, ∑ j : Fin d,
            (t / d) ^ 2 * ((if i = j then (1 : ℝ) else 0) * (if i = j then 1 else 0))) := by
      simp only [frobeniusInner_apply, devSymmGrad_apply, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, h1, h2, h3]
    field_simp
    ring
  have hLHS :
      frobeniusInner (viscousStress ν barLam G) G =
        2 * ν * frobeniusInner (symmGrad G) G + ν * barLam * t ^ 2 := by
    have hdiagG : ∑ i : Fin d, ∑ j : Fin d, (if i = j then 1 else 0) * G i j = t := by
      simp [htr]
    have hsplit :
        frobeniusInner (viscousStress ν barLam G) G =
          2 * ν * frobeniusInner (symmGrad G) G +
            ν * barLam * t * ∑ i : Fin d, ∑ j : Fin d, (if i = j then 1 else 0) * G i j := by
      simp only [frobeniusInner_apply, viscousStress_apply, symmGrad_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hdiagG]
    ring
  rw [hLHS, hdev]
  change 2 * ν * frobeniusInner (symmGrad G) G + ν * barLam * t ^ 2 =
    2 * ν * (frobeniusInner (symmGrad G) G - t ^ 2 / (d : ℝ)) + ν * (barLam + 2 / (d : ℝ)) * t ^ 2
  field_simp
  ring

/-- Nonnegativity of viscous dissipation `viscousStress ν barLam G : G` for `d > 0`, `ν ≥ 0`,
and `barLam ≥ -2 / d`. -/
theorem frobeniusInner_viscousStress_nonneg {d : ℕ} (hd : 0 < d) {ν barLam : ℝ}
    (hν : 0 ≤ ν) (hlam : -(2 / (d : ℝ)) ≤ barLam) (G : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusInner (viscousStress ν barLam G) G := by
  rw [frobeniusInner_viscousStress_eq hd]
  have h1 : 0 ≤ 2 * ν * frobeniusInner (devSymmGrad G) (devSymmGrad G) :=
    mul_nonneg (mul_nonneg zero_le_two hν) (frobeniusInner_self_nonneg _)
  have h2 : 0 ≤ ν * (barLam + 2 / (d : ℝ)) * (Matrix.trace G) ^ 2 :=
    mul_nonneg (mul_nonneg hν (by linarith)) (sq_nonneg _)
  exact add_nonneg h1 h2

/-! ### 4. Helmholtz free energy identities and L388 counterexample -/

/-- Cahn--Hilliard gradient energy `(ε₀ / 2) ∑ α β, κ_{αβ} ⟪gφ_α, gφ_β⟫_ℝ`. -/
def gradientEnergy {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (gφ : Fin N → E) : ℝ :=
  (ε₀ / 2) * ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪gφ α, gφ β⟫_ℝ

theorem gradientEnergy_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (gφ : Fin N → E) :
    gradientEnergy ε₀ κ gφ =
      (ε₀ / 2) * ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪gφ α, gφ β⟫_ℝ := by rfl

@[simp]
theorem gradientEnergy_apply {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (gφ : Fin N → E) :
    gradientEnergy ε₀ κ gφ =
      (ε₀ / 2) * ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪gφ α, gφ β⟫_ℝ := by rfl

/-- Reduced capillarity coefficients `σ_{αβ} = κ_{αα} + κ_{ββ} - 2 κ_{αβ}`. -/
def sigmaOfKappa {N : ℕ} (κ : Fin N → Fin N → ℝ) (α β : Fin N) : ℝ :=
  κ α α + κ β β - 2 * κ α β

theorem sigmaOfKappa_def {N : ℕ} (κ : Fin N → Fin N → ℝ) :
    sigmaOfKappa κ = fun α β ↦ κ α α + κ β β - 2 * κ α β := by rfl

@[simp]
theorem sigmaOfKappa_apply {N : ℕ} (κ : Fin N → Fin N → ℝ) (α β : Fin N) :
    sigmaOfKappa κ α β = κ α α + κ β β - 2 * κ α β := by rfl

theorem sigmaOfKappa_symm {N : ℕ} {κ : Fin N → Fin N → ℝ} (hκ : ∀ α β, κ α β = κ β α)
    (α β : Fin N) : sigmaOfKappa κ α β = sigmaOfKappa κ β α := by
  simp only [sigmaOfKappa_apply, hκ α β]
  ring

theorem sigmaOfKappa_self {N : ℕ} (κ : Fin N → Fin N → ℝ) (α : Fin N) :
    sigmaOfKappa κ α α = 0 := by
  simp only [sigmaOfKappa_apply]
  ring

/-- Nonnegativity of `sigmaOfKappa κ` when `κ` is symmetric and positive semidefinite on the
zero-sum tangent subspace. -/
theorem sigmaOfKappa_nonneg {N : ℕ} {κ : Fin N → Fin N → ℝ} (hκ_symm : ∀ α β, κ α β = κ β α)
    (hκ_psd : ∀ u : Fin N → ℝ, ∑ α : Fin N, u α = 0 →
      0 ≤ ∑ α : Fin N, ∑ β : Fin N, κ α β * u α * u β)
    (α β : Fin N) : 0 ≤ sigmaOfKappa κ α β := by
  classical
  by_cases hαβ : α = β
  · subst hαβ; rw [sigmaOfKappa_self]
  · let u : Fin N → ℝ := fun γ ↦ (if γ = α then 1 else 0) - (if γ = β then 1 else 0)
    have hu : ∑ γ : Fin N, u γ = 0 := by
      simp [u, Finset.sum_sub_distrib]
    have hquad := hκ_psd u hu
    have heval : ∑ γ : Fin N, ∑ δ : Fin N, κ γ δ * u γ * u δ = sigmaOfKappa κ α β := by
      have hinner (γ : Fin N) :
          ∑ δ : Fin N, κ γ δ * u γ * u δ = κ γ α * u γ - κ γ β * u γ := by
        simp only [u, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner, Finset.sum_sub_distrib]
      have ha : ∑ γ : Fin N, κ γ α * u γ = κ α α - κ β α := by
        simp only [u, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hb : ∑ γ : Fin N, κ γ β * u γ = κ α β - κ β β := by
        simp only [u, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [ha, hb, hκ_symm β α, sigmaOfKappa_apply]
      ring
    linarith

private theorem sum_eq_two_mul_sum_filter_lt {N : ℕ} (A : Fin N → Fin N → ℝ)
    (hA_symm : ∀ α β, A α β = A β α) (hA_diag : ∀ α, A α α = 0) :
    ∑ α : Fin N, ∑ β : Fin N, A α β =
      2 * ∑ α : Fin N, ∑ β ∈ Finset.univ.filter (fun β ↦ α < β), A α β := by
  have hsplit (α β : Fin N) :
      A α β = (if α < β then A α β else 0) + (if β < α then A α β else 0) := by
    rcases lt_trichotomy α β with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [hA_diag α]
    · simp [h, not_lt.mpr h.le]
  calc
    ∑ α : Fin N, ∑ β : Fin N, A α β
        = ∑ α : Fin N, ∑ β : Fin N,
            ((if α < β then A α β else 0) + (if β < α then A α β else 0)) :=
          Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hsplit α β
    _ = (∑ α : Fin N, ∑ β : Fin N, if α < β then A α β else 0) +
          (∑ α : Fin N, ∑ β : Fin N, if β < α then A α β else 0) := by
          simp only [Finset.sum_add_distrib]
    _ = 2 * ∑ α : Fin N, ∑ β ∈ Finset.univ.filter (fun β ↦ α < β), A α β := by
          have hswap :
              ∑ α : Fin N, ∑ β : Fin N, (if β < α then A α β else 0) =
                ∑ α : Fin N, ∑ β : Fin N, (if α < β then A α β else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
            rw [hA_symm β α]
          rw [hswap, ← two_mul]
          congr 1
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_filter]

/-- Reformulation of the gradient energy in terms of pairwise `sigmaOfKappa` coefficients under
the zero-sum constraint `∑ α, gφ α = 0`. -/
theorem gradientEnergy_eq_sigma {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (gφ : Fin N → E)
    (hκ : ∀ α β, κ α β = κ β α) (hsum : ∑ α : Fin N, gφ α = 0) :
    gradientEnergy ε₀ κ gφ =
      -(ε₀ / 2) * ∑ α : Fin N, ∑ β ∈ Finset.univ.filter (fun β ↦ α < β),
        sigmaOfKappa κ α β * ⟪gφ α, gφ β⟫_ℝ := by
  have h1 : ∑ α : Fin N, ∑ β : Fin N, κ α α * ⟪gφ α, gφ β⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [← Finset.mul_sum, ← inner_sum, hsum, inner_zero_right, mul_zero]
  have h2 : ∑ α : Fin N, ∑ β : Fin N, κ β β * ⟪gφ α, gφ β⟫_ℝ = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [← Finset.mul_sum, ← sum_inner, hsum, inner_zero_left, mul_zero]
  have hσ :
      ∑ α : Fin N, ∑ β : Fin N, sigmaOfKappa κ α β * ⟪gφ α, gφ β⟫_ℝ =
        -2 * ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪gφ α, gφ β⟫_ℝ := by
    have hexp :
        ∑ α : Fin N, ∑ β : Fin N, sigmaOfKappa κ α β * ⟪gφ α, gφ β⟫_ℝ =
          (∑ α, ∑ β, κ α α * ⟪gφ α, gφ β⟫_ℝ) + (∑ α, ∑ β, κ β β * ⟪gφ α, gφ β⟫_ℝ) -
            2 * ∑ α, ∑ β, κ α β * ⟪gφ α, gφ β⟫_ℝ := by
      simp only [sigmaOfKappa_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hexp, h1, h2]
    ring
  have hpair := sum_eq_two_mul_sum_filter_lt (fun α β ↦ sigmaOfKappa κ α β * ⟪gφ α, gφ β⟫_ℝ)
    (fun α β ↦ by rw [sigmaOfKappa_symm hκ α β, real_inner_comm])
    (fun α ↦ by rw [sigmaOfKappa_self, zero_mul])
  have hred :
      ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪gφ α, gφ β⟫_ℝ =
        -(∑ α : Fin N, ∑ β ∈ Finset.univ.filter (fun β ↦ α < β),
          sigmaOfKappa κ α β * ⟪gφ α, gφ β⟫_ℝ) := by
    linarith
  rw [gradientEnergy_apply, hred]
  ring

/-- If `κ_{αβ} = (1 / 2) * (κ_{αα} + κ_{ββ})` and `∑ α, gφ α = 0`, the gradient energy
vanishes identically. -/
theorem gradientEnergy_eq_zero_of_kappa_avg {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (gφ : Fin N → E)
    (hκ : ∀ α β, κ α β = (1 / 2 : ℝ) * (κ α α + κ β β))
    (hsum : ∑ α : Fin N, gφ α = 0) : gradientEnergy ε₀ κ gφ = 0 := by
  have hsymm : ∀ α β, κ α β = κ β α := fun α β ↦ by rw [hκ α β, hκ β α, add_comm]
  rw [gradientEnergy_eq_sigma ε₀ κ gφ hsymm hsum]
  have hzero : ∀ α β, sigmaOfKappa κ α β = 0 := fun α β ↦ by
    rw [sigmaOfKappa_apply, hκ α β]; ring
  simp only [hzero, zero_mul, Finset.sum_const_zero, mul_zero]

/-- Repaired symmetric capillarity chemical potential
`∂_{φ_α} Ψ₀ + (ε₀ / 2) ∑_{β ≠ α} σ_{αβ} Δφ_β`. -/
def repairedSigmaChemPot {N : ℕ} (dPsi0 : Fin N → ℝ) (ε₀ : ℝ) (σ : Fin N → Fin N → ℝ)
    (lapPhi : Fin N → ℝ) (α : Fin N) : ℝ :=
  dPsi0 α + (ε₀ / 2) * ∑ β ∈ Finset.univ.erase α, σ α β * lapPhi β

theorem repairedSigmaChemPot_def {N : ℕ} (dPsi0 : Fin N → ℝ) (ε₀ : ℝ) (σ : Fin N → Fin N → ℝ)
    (lapPhi : Fin N → ℝ) :
    repairedSigmaChemPot dPsi0 ε₀ σ lapPhi = fun α ↦
      dPsi0 α + (ε₀ / 2) * ∑ β ∈ Finset.univ.erase α, σ α β * lapPhi β := by rfl

@[simp]
theorem repairedSigmaChemPot_apply {N : ℕ} (dPsi0 : Fin N → ℝ) (ε₀ : ℝ) (σ : Fin N → Fin N → ℝ)
    (lapPhi : Fin N → ℝ) (α : Fin N) :
    repairedSigmaChemPot dPsi0 ε₀ σ lapPhi α =
      dPsi0 α + (ε₀ / 2) * ∑ β ∈ Finset.univ.erase α, σ α β * lapPhi β := by rfl

/-- Printed L388 upper-triangular capillarity chemical potential formula
`∂_{φ_α} Ψ₀ + ε₀ ∑_{β > α} σ_{αβ} Δφ_β`. -/
def printedL388ChemPot {N : ℕ} (dPsi0 : Fin N → ℝ) (ε₀ : ℝ) (σ : Fin N → Fin N → ℝ)
    (lapPhi : Fin N → ℝ) (α : Fin N) : ℝ :=
  dPsi0 α + ε₀ * Finset.sum (Finset.univ.filter (fun β ↦ α < β)) (fun β ↦ σ α β * lapPhi β)

theorem printedL388ChemPot_def {N : ℕ} (dPsi0 : Fin N → ℝ) (ε₀ : ℝ) (σ : Fin N → Fin N → ℝ)
    (lapPhi : Fin N → ℝ) :
    printedL388ChemPot dPsi0 ε₀ σ lapPhi = fun α ↦
      dPsi0 α +
        ε₀ * Finset.sum (Finset.univ.filter (fun β ↦ α < β)) (fun β ↦ σ α β * lapPhi β) := by
  rfl

@[simp]
theorem printedL388ChemPot_apply {N : ℕ} (dPsi0 : Fin N → ℝ) (ε₀ : ℝ) (σ : Fin N → Fin N → ℝ)
    (lapPhi : Fin N → ℝ) (α : Fin N) :
    printedL388ChemPot dPsi0 ε₀ σ lapPhi α =
      dPsi0 α +
        ε₀ * Finset.sum (Finset.univ.filter (fun β ↦ α < β)) (fun β ↦ σ α β * lapPhi β) := by
  rfl

/-- Under `∑ β, lapPhi β = 0`, the repaired symmetric capillarity chemical potential equals the
`κ`-form chemical potential shifted by an `α`-independent gauge constant. -/
theorem repairedSigmaChemPot_eq_kappaChemPot_add_const {N : ℕ}
    (dPsi0 : Fin N → ℝ) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (lapPhi : Fin N → ℝ)
    (hlap : ∑ β : Fin N, lapPhi β = 0) (α : Fin N) :
    repairedSigmaChemPot dPsi0 ε₀ (sigmaOfKappa κ) lapPhi α =
      (dPsi0 α - ε₀ * ∑ β : Fin N, κ α β * lapPhi β) +
        (ε₀ / 2) * ∑ β : Fin N, κ β β * lapPhi β := by
  rw [repairedSigmaChemPot_apply, Finset.sum_erase_eq_sub (Finset.mem_univ α),
    sigmaOfKappa_self, zero_mul, sub_zero]
  have hsum :
      ∑ β : Fin N, sigmaOfKappa κ α β * lapPhi β =
        κ α α * (∑ β : Fin N, lapPhi β) + (∑ β : Fin N, κ β β * lapPhi β) -
          2 * ∑ β : Fin N, κ α β * lapPhi β := by
    simp only [sigmaOfKappa_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hsum, hlap, mul_zero, zero_add]
  ring

/-- Counterexample showing that for `N = 3` and symmetric PSD `κ = I`, the printed
upper-triangular chemical potential formula need not equal `dPsi0 - ε₀ κ Δφ` up to a
phase-independent constant. -/
theorem erratum_L388_counterexample :
    ∃ (κ : Fin 3 → Fin 3 → ℝ) (lapPhi : Fin 3 → ℝ),
      (∀ α β, κ α β = κ β α) ∧
      (∀ u : Fin 3 → ℝ, 0 ≤ ∑ α, ∑ β, κ α β * u α * u β) ∧
      (∑ β, lapPhi β = 0) ∧
      ¬ ∃ c : ℝ, ∀ α : Fin 3,
        printedL388ChemPot (fun _ ↦ 0) 1 (sigmaOfKappa κ) lapPhi α =
          ((0 : ℝ) - 1 * ∑ β, κ α β * lapPhi β) + c := by
  let κ : Fin 3 → Fin 3 → ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let lapPhi : Fin 3 → ℝ := ![1, -1, 0]
  refine ⟨κ, lapPhi, ?_, ?_, ?_, ?_⟩
  · intro α β
    simp [κ, Matrix.one_apply, eq_comm]
  · intro u
    have hq : ∑ α : Fin 3, ∑ β : Fin 3, κ α β * u α * u β = ∑ α : Fin 3, (u α) ^ 2 := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp [κ, Matrix.one_apply, sq]
    rw [hq]
    exact Finset.sum_nonneg fun α _ ↦ sq_nonneg (u α)
  · simp [lapPhi, Fin.sum_univ_three]
  · rintro ⟨c, hc⟩
    have h1 := hc 1
    have h2 := hc 2
    simp only [printedL388ChemPot_apply, Finset.sum_filter, Fin.sum_univ_three, Fin.isValue]
      at h1 h2
    simp [κ, lapPhi] at h1 h2
    linarith

/-- Bulk Flory--Huggins free energy `W * (∑ α, φ_α log φ_α - ∑ α γ, χ_{αγ} φ_α φ_γ)`. -/
def floryHugginsBar {N : ℕ} (W : ℝ) (χ : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) : ℝ :=
  W * (∑ α : Fin N, φ α * Real.log (φ α) - ∑ α : Fin N, ∑ γ : Fin N, χ α γ * φ α * φ γ)

theorem floryHugginsBar_def {N : ℕ} (W : ℝ) (χ : Fin N → Fin N → ℝ) :
    floryHugginsBar W χ = fun φ ↦
      W * (∑ α : Fin N, φ α * Real.log (φ α) - ∑ α : Fin N, ∑ γ : Fin N, χ α γ * φ α * φ γ) := by
  rfl

@[simp]
theorem floryHugginsBar_apply {N : ℕ} (W : ℝ) (χ : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) :
    floryHugginsBar W χ φ =
      W * (∑ α : Fin N, φ α * Real.log (φ α) - ∑ α : Fin N, ∑ γ : Fin N, χ α γ * φ α * φ γ) := by
  rfl

/-- Flory--Huggins pairwise interaction parameter `χ_{αα} + χ_{γγ} - 2 χ_{αγ}`. -/
def chiFH {N : ℕ} (χ : Fin N → Fin N → ℝ) (α γ : Fin N) : ℝ :=
  χ α α + χ γ γ - 2 * χ α γ

theorem chiFH_def {N : ℕ} (χ : Fin N → Fin N → ℝ) :
    chiFH χ = fun α γ ↦ χ α α + χ γ γ - 2 * χ α γ := by rfl

@[simp]
theorem chiFH_apply {N : ℕ} (χ : Fin N → Fin N → ℝ) (α γ : Fin N) :
    chiFH χ α γ = χ α α + χ γ γ - 2 * χ α γ := by rfl

theorem chiFH_symm {N : ℕ} {χ : Fin N → Fin N → ℝ} (hχ : ∀ α γ, χ α γ = χ γ α)
    (α γ : Fin N) : chiFH χ α γ = chiFH χ γ α := by
  simp only [chiFH_apply, hχ α γ]
  ring

theorem chiFH_self {N : ℕ} (χ : Fin N → Fin N → ℝ) (α : Fin N) : chiFH χ α α = 0 := by
  simp only [chiFH_apply]
  ring

/-- Flory--Huggins bulk energy rearrangement using `∑ α, φ_α = 1` and symmetry of `χ`. -/
theorem floryHugginsBar_eq_FH {N : ℕ} (W : ℝ) (χ : Fin N → Fin N → ℝ) (φ : Fin N → ℝ)
    (hχ : ∀ α γ, χ α γ = χ γ α) (hsum : ∑ α : Fin N, φ α = 1) :
    floryHugginsBar W χ φ =
      W * (∑ α : Fin N, φ α * Real.log (φ α) - ∑ α : Fin N, χ α α * φ α +
        ∑ α : Fin N, ∑ γ ∈ Finset.univ.filter (fun γ ↦ α < γ), chiFH χ α γ * φ α * φ γ) := by
  have h1 : ∑ α : Fin N, ∑ γ : Fin N, χ α α * φ α * φ γ = ∑ α : Fin N, χ α α * φ α := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.mul_sum, hsum, mul_one]
  have h2 : ∑ α : Fin N, ∑ γ : Fin N, χ γ γ * φ α * φ γ = ∑ α : Fin N, χ α α * φ α := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    calc
      ∑ α : Fin N, χ γ γ * φ α * φ γ = (∑ α : Fin N, φ α) * (χ γ γ * φ γ) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ by ring
      _ = χ γ γ * φ γ := by rw [hsum, one_mul]
  have hFH :
      ∑ α : Fin N, ∑ γ : Fin N, chiFH χ α γ * φ α * φ γ =
        2 * (∑ α : Fin N, χ α α * φ α - ∑ α : Fin N, ∑ γ : Fin N, χ α γ * φ α * φ γ) := by
    have hexp :
        ∑ α : Fin N, ∑ γ : Fin N, chiFH χ α γ * φ α * φ γ =
          (∑ α, ∑ γ, χ α α * φ α * φ γ) + (∑ α, ∑ γ, χ γ γ * φ α * φ γ) -
            2 * ∑ α, ∑ γ, χ α γ * φ α * φ γ := by
      simp only [chiFH_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    rw [hexp, h1, h2]
    ring
  have hpair := sum_eq_two_mul_sum_filter_lt (fun α γ ↦ chiFH χ α γ * φ α * φ γ)
    (fun α γ ↦ by rw [chiFH_symm hχ α γ]; ring)
    (fun α ↦ by rw [chiFH_self, zero_mul, zero_mul])
  rw [floryHugginsBar_apply]
  have hid :
      ∑ α : Fin N, χ α α * φ α - ∑ α : Fin N, ∑ γ : Fin N, χ α γ * φ α * φ γ =
        ∑ α : Fin N, ∑ γ ∈ Finset.univ.filter (fun γ ↦ α < γ), chiFH χ α γ * φ α * φ γ := by
    linarith
  rw [← hid]
  ring

/-! ### 5. Critical penetration radius criterion -/

/-- Two-dimensional buoyancy force per unit out-of-plane length for a circular bubble of radius
`r`. -/
def buoyancyForce2D (ρ₁ ρ₃ g r : ℝ) : ℝ :=
  (ρ₃ - ρ₁) * g * (Real.pi * r ^ 2)

theorem buoyancyForce2D_def (ρ₁ ρ₃ g : ℝ) :
    buoyancyForce2D ρ₁ ρ₃ g = fun r ↦ (ρ₃ - ρ₁) * g * (Real.pi * r ^ 2) := by rfl

@[simp]
theorem buoyancyForce2D_apply (ρ₁ ρ₃ g r : ℝ) :
    buoyancyForce2D ρ₁ ρ₃ g r = (ρ₃ - ρ₁) * g * (Real.pi * r ^ 2) := by rfl

/-- Two-dimensional capillary barrier opposing penetration at a liquid--liquid interface. -/
def capillaryBarrier2D (γ₂₃ : ℝ) : ℝ :=
  2 * γ₂₃

theorem capillaryBarrier2D_def : capillaryBarrier2D = fun γ₂₃ ↦ 2 * γ₂₃ := by rfl

@[simp]
theorem capillaryBarrier2D_apply (γ₂₃ : ℝ) : capillaryBarrier2D γ₂₃ = 2 * γ₂₃ := by rfl

/-- Critical bubble radius balancing 2D buoyancy against the capillary barrier. -/
def criticalPenetrationRadius (ρ₁ ρ₃ g γ₂₃ : ℝ) : ℝ :=
  Real.sqrt (2 * γ₂₃ / (Real.pi * (ρ₃ - ρ₁) * g))

theorem criticalPenetrationRadius_def (ρ₁ ρ₃ g : ℝ) :
    criticalPenetrationRadius ρ₁ ρ₃ g =
      fun γ₂₃ ↦ Real.sqrt (2 * γ₂₃ / (Real.pi * (ρ₃ - ρ₁) * g)) := by rfl

@[simp]
theorem criticalPenetrationRadius_apply (ρ₁ ρ₃ g γ₂₃ : ℝ) :
    criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ =
      Real.sqrt (2 * γ₂₃ / (Real.pi * (ρ₃ - ρ₁) * g)) := by rfl

private theorem criticalPenetrationRadius_sq {ρ₁ ρ₃ g γ₂₃ : ℝ} (hρ : ρ₁ < ρ₃) (hg : 0 < g)
    (hγ : 0 < γ₂₃) :
    criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ ^ 2 =
      2 * γ₂₃ / (Real.pi * (ρ₃ - ρ₁) * g) := by
  rw [criticalPenetrationRadius_apply]
  have hden : 0 < Real.pi * (ρ₃ - ρ₁) * g :=
    mul_pos (mul_pos Real.pi_pos (sub_pos.mpr hρ)) hg
  exact Real.sq_sqrt (div_nonneg (by linarith) hden.le)

theorem buoyancyForce2D_eq_capillaryBarrier2D_iff {ρ₁ ρ₃ g γ₂₃ r : ℝ} (hρ : ρ₁ < ρ₃) (hg : 0 < g)
    (hγ : 0 < γ₂₃) (hr : 0 < r) :
    buoyancyForce2D ρ₁ ρ₃ g r = capillaryBarrier2D γ₂₃ ↔
      r = criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ := by
  have hden : 0 < Real.pi * (ρ₃ - ρ₁) * g := mul_pos (mul_pos Real.pi_pos (sub_pos.mpr hρ)) hg
  have hrp : 0 < criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ :=
    Real.sqrt_pos.mpr (div_pos (by linarith) hden)
  have hsq : r = criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ ↔
      r ^ 2 = criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ ^ 2 :=
    ⟨fun h ↦ by rw [h], fun h ↦ by
      nlinarith [sq_nonneg (r - criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃)]⟩
  rw [hsq, criticalPenetrationRadius_sq hρ hg hγ, buoyancyForce2D_apply, capillaryBarrier2D_apply,
    eq_div_iff hden.ne']
  constructor <;> intro h <;> linarith

theorem buoyancyForce2D_lt_capillaryBarrier2D_iff {ρ₁ ρ₃ g γ₂₃ r : ℝ} (hρ : ρ₁ < ρ₃) (hg : 0 < g)
    (hγ : 0 < γ₂₃) (hr : 0 < r) :
    buoyancyForce2D ρ₁ ρ₃ g r < capillaryBarrier2D γ₂₃ ↔
      r < criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ := by
  have hden : 0 < Real.pi * (ρ₃ - ρ₁) * g := mul_pos (mul_pos Real.pi_pos (sub_pos.mpr hρ)) hg
  have hrp : 0 < criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ :=
    Real.sqrt_pos.mpr (div_pos (by linarith) hden)
  have hsq : r < criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ ↔
      r ^ 2 < criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ ^ 2 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hsq, criticalPenetrationRadius_sq hρ hg hγ, buoyancyForce2D_apply, capillaryBarrier2D_apply,
    lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem capillaryBarrier2D_lt_buoyancyForce2D_iff {ρ₁ ρ₃ g γ₂₃ r : ℝ} (hρ : ρ₁ < ρ₃) (hg : 0 < g)
    (hγ : 0 < γ₂₃) (hr : 0 < r) :
    capillaryBarrier2D γ₂₃ < buoyancyForce2D ρ₁ ρ₃ g r ↔
      criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ < r := by
  have hden : 0 < Real.pi * (ρ₃ - ρ₁) * g := mul_pos (mul_pos Real.pi_pos (sub_pos.mpr hρ)) hg
  have hrp : 0 < criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ :=
    Real.sqrt_pos.mpr (div_pos (by linarith) hden)
  have hsq : criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ < r ↔
      criticalPenetrationRadius ρ₁ ρ₃ g γ₂₃ ^ 2 < r ^ 2 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hsq, criticalPenetrationRadius_sq hρ hg hγ, buoyancyForce2D_apply, capillaryBarrier2D_apply,
    div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2606_12256
