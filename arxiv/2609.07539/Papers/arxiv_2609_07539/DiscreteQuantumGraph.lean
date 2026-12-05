module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab Akramov, Carsten Trunk, Davron
   Matrasulov, "Discrete Dirac equation on quantum graphs: A model of a Dirac particle in a
   branched lattice", arXiv:2609.07539 (v1), https://arxiv.org/abs/2609.07539v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07539.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Dirac Equation on General Branched Lattices

Formalization of Section 5.1 ("General branching structure", Eqs. (26)-(32)) of
`arXiv:2609.07539v1`.

## Main declarations

- `discreteGraphPhiAt`, `discreteGraphChiAt`, `discreteGraphPhi`, `discreteGraphChi`
- `discreteGraph_isDiscreteDiracSol`, `discreteGraphPhi_zero`, `discreteGraphPhi_end`
- `DiscreteCurrentConservation`, `DiscreteSecularEqAt`, `discreteSecularMatrix`
- `discreteCurrentConservation_iff_secularEqAt`, `discreteSecularMatrix_mulVec_eq_zero_iff`
- `exists_nonzero_discreteCurrentConservation_iff_det_eq_zero`, `discreteSecularMatrix_isSymm`
- `tendsto_discreteGraphPhiAt`, `tendsto_discreteGraphChiAt`
- `tendsto_discreteGraphPhiAt_div`, `tendsto_discreteGraphChiAt_div`

## Source correspondence

- `main.tex` (`arXiv:2609.07539v1`):
  - Eq. `\label{eq_graph}` (26): `discreteGraph_isDiscreteDiracSol` (`IsDiscreteDiracSol`).
  - Eq. `\label{vbc_1}` (27): `discreteGraphPhi_zero`, `discreteGraphPhi_end`.
  - Eq. `\label{vbc_2}` (28): `DiscreteCurrentConservation`.
  - Eq. `\label{sol_discrete_graph}` (29): `discreteGraphPhi`, `discreteGraphChi`.
  - Eq. `\label{limit_graph}` (30): `discreteGraphPhiAt`, `discreteGraphChiAt`,
    `tendsto_discreteGraphPhiAt`, `tendsto_discreteGraphChiAt`,
    `tendsto_discreteGraphPhiAt_div`, `tendsto_discreteGraphChiAt_div`.
  - Eq. `\label{secular}` (31): `DiscreteSecularEqAt`,
    `discreteCurrentConservation_iff_secularEqAt`.
  - Eq. `\label{seceq}` (32) and unnumbered `m_{i,j}` display: `discreteSecularMatrix`,
    `discreteSecularMatrix_mulVec_eq_zero_iff`,
    `exists_nonzero_discreteCurrentConservation_iff_det_eq_zero`, `discreteSecularMatrix_isSymm`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_07539

open Filter Function Set
open scoped Matrix Topology

public section

/-! ### 1. Trigonometric and Discrete-Dispersion Identities -/

/-- For `a ≠ 0`, `g(a) * a - r(a) = r(a)`. -/
lemma discreteWaveNumber_mul_step_sub_shift {k a : ℝ} (ha : a ≠ 0) :
    discreteWaveNumber k a * a - discreteShift k a = discreteShift k a := by
  rw [discreteWaveNumber_mul_step ha]; ring

/-- For `2 ≤ N` and `a ≠ 0`, `g(a) * x_{N-2} + r(a) = g(a) * x_{N-1} - r(a)`. -/
lemma discreteWaveNumber_mul_latticePoint_sub_two_add_shift {k a : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (ha : a ≠ 0) :
    discreteWaveNumber k a * latticePoint a (N - 2) + discreteShift k a =
      discreteWaveNumber k a * latticePoint a (N - 1) - discreteShift k a := by
  rw [show N - 1 = (N - 2) + 1 from by omega, latticePoint_succ, mul_add,
    discreteWaveNumber_mul_step ha]; ring

/-- For `1 ≤ N` and `a ≠ 0`, `g(a) * x_N - r(a) = g(a) * x_{N-1} + r(a)`. -/
lemma discreteWaveNumber_mul_latticePoint_sub_shift {k a : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (ha : a ≠ 0) :
    discreteWaveNumber k a * latticePoint a N - discreteShift k a =
      discreteWaveNumber k a * latticePoint a (N - 1) + discreteShift k a := by
  conv_lhs => rw [show N = (N - 1) + 1 from by omega]
  rw [latticePoint_succ, mul_add, discreteWaveNumber_mul_step ha]; ring

/-- Cosine identity `cos(g(a) * a - r(a)) = cos(r(a))` for `a ≠ 0`. -/
lemma cos_discreteWaveNumber_step_sub_shift {k a : ℝ} (ha : a ≠ 0) :
    Real.cos (discreteWaveNumber k a * a - discreteShift k a) = Real.cos (discreteShift k a) := by
  rw [discreteWaveNumber_mul_step_sub_shift ha]

/-- Pythagorean product identity `cos^2 r - cos(θ - r) cos(θ + r) = sin^2 θ`. -/
lemma cos_sq_sub_cos_sub_mul_cos_add (θ r : ℝ) :
    Real.cos r ^ 2 - Real.cos (θ - r) * Real.cos (θ + r) = Real.sin θ ^ 2 := by
  rw [Real.cos_sub, Real.cos_add]
  have hθ : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hr : Real.sin r ^ 2 = 1 - Real.cos r ^ 2 := by linarith [Real.sin_sq_add_cos_sq r]
  nlinarith [hθ, hr]

/-- Edge identity `cos(g a - r)^2 - cos(g x_{N-2} + r) cos(g x_N - r) = sin(g x_{N-1})^2`. -/
lemma cos_discreteWaveNumber_sub_mul_cos_add {k a : ℝ} {N : ℕ} (hN : 2 ≤ N) (ha : a ≠ 0) :
    Real.cos (discreteWaveNumber k a * a - discreteShift k a) ^ 2 -
      Real.cos (discreteWaveNumber k a * latticePoint a (N - 2) + discreteShift k a) *
        Real.cos (discreteWaveNumber k a * latticePoint a N - discreteShift k a) =
      Real.sin (discreteWaveNumber k a * latticePoint a (N - 1)) ^ 2 := by
  rw [discreteWaveNumber_mul_step_sub_shift ha,
    discreteWaveNumber_mul_latticePoint_sub_two_add_shift hN ha,
    discreteWaveNumber_mul_latticePoint_sub_shift (N := N) (by omega) ha,
    cos_sq_sub_cos_sub_mul_cos_add]

private lemma cos_add_sub_cos_sub (α r : ℝ) :
    Real.cos (α + r) - Real.cos (α - r) = -2 * Real.sin α * Real.sin r := by
  rw [Real.cos_add, Real.cos_sub]; ring

private lemma sin_add_sub_sin_sub (β r : ℝ) :
    Real.sin (β + r) - Real.sin (β - r) = 2 * Real.cos β * Real.sin r := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma phaseShiftedSpinor_isDiscreteDiracEqAt {m k ε a θ : ℝ}
    (ha : a ≠ 0) (hka : |k * a| ≤ 2) (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    IsDiscreteDiracEqAt m ε a
      (fun j ↦ (Real.sin (discreteWaveNumber k a * latticePoint a j - θ) : ℂ))
      (fun j ↦ (diracGamma m k ε : ℂ) * (Real.cos (discreteWaveNumber k a * latticePoint a j -
        θ - discreteShift k a) : ℂ)) n := by
  rw [isDiscreteDiracEqAt_def]
  refine ⟨hn, ?_, ?_⟩
  · have harg : discreteWaveNumber k a * latticePoint a (n + 1) - θ - discreteShift k a =
        (discreteWaveNumber k a * latticePoint a n - θ) + discreteShift k a := by
      rw [latticePoint_succ, mul_add, discreteWaveNumber_mul_step ha]; ring
    have hdiff : diracGamma m k ε * Real.cos (discreteWaveNumber k a *
          latticePoint a (n + 1) - θ - discreteShift k a) - diracGamma m k ε *
          Real.cos (discreteWaveNumber k a * latticePoint a n - θ - discreteShift k a) =
        -(k * a * diracGamma m k ε *
          Real.sin (discreteWaveNumber k a * latticePoint a n - θ)) := by
      rw [harg, show discreteWaveNumber k a * latticePoint a n - θ - discreteShift k a =
          (discreteWaveNumber k a * latticePoint a n - θ) - discreteShift k a from rfl,
        ← mul_sub, cos_add_sub_cos_sub, sin_discreteShift hka]; ring
    have hreal : m * Real.sin (discreteWaveNumber k a * latticePoint a n - θ) - (1 / a) *
          (diracGamma m k ε * Real.cos (discreteWaveNumber k a * latticePoint a (n + 1) - θ -
            discreteShift k a) - diracGamma m k ε *
            Real.cos (discreteWaveNumber k a * latticePoint a n - θ - discreteShift k a)) =
        ε * Real.sin (discreteWaveNumber k a * latticePoint a n - θ) := by
      rw [hdiff]
      have h1 : m * Real.sin (discreteWaveNumber k a * latticePoint a n - θ) - (1 / a) *
            (-(k * a * diracGamma m k ε * Real.sin (discreteWaveNumber k a *
              latticePoint a n - θ))) = (m + k * diracGamma m k ε) *
            Real.sin (discreteWaveNumber k a * latticePoint a n - θ) := by field_simp; ring
      rw [h1, mass_add_mul_diracGamma m hk]
    exact_mod_cast hreal
  · have harg2 : discreteWaveNumber k a * latticePoint a (n - 1) - θ =
        (discreteWaveNumber k a * latticePoint a n - θ - discreteShift k a) -
          discreteShift k a := by
      conv_rhs => rw [show n = (n - 1) + 1 from by omega, latticePoint_succ]
      rw [mul_add, discreteWaveNumber_mul_step ha]; ring
    have hdiff : Real.sin (discreteWaveNumber k a * latticePoint a n - θ) -
          Real.sin (discreteWaveNumber k a * latticePoint a (n - 1) - θ) =
        k * a * Real.cos (discreteWaveNumber k a * latticePoint a n - θ - discreteShift k a) := by
      have h1 := sin_add_sub_sin_sub
        (discreteWaveNumber k a * latticePoint a n - θ - discreteShift k a) (discreteShift k a)
      rw [sub_add_cancel, ← harg2, sin_discreteShift hka] at h1
      linarith
    have hreal : (1 / a) * (Real.sin (discreteWaveNumber k a * latticePoint a n - θ) -
          Real.sin (discreteWaveNumber k a * latticePoint a (n - 1) - θ)) -
        m * (diracGamma m k ε * Real.cos (discreteWaveNumber k a * latticePoint a n - θ -
          discreteShift k a)) =
        ε * (diracGamma m k ε *
          Real.cos (discreteWaveNumber k a * latticePoint a n - θ - discreteShift k a)) := by
      rw [hdiff]
      have h1 : (1 / a) * (k * a * Real.cos (discreteWaveNumber k a * latticePoint a n - θ -
            discreteShift k a)) - m * (diracGamma m k ε * Real.cos (discreteWaveNumber k a *
            latticePoint a n - θ - discreteShift k a)) = (k - m * diracGamma m k ε) *
            Real.cos (discreteWaveNumber k a * latticePoint a n - θ - discreteShift k a) := by
          field_simp
      rw [h1, sub_mass_mul_diracGamma m hk hε]; ring
    exact_mod_cast hreal

private lemma isDiscreteDiracEqAt_linear {m ε a : ℝ} {φ₁ χ₁ φ₂ χ₂ : ℕ → ℂ} {n : ℕ}
    (c₁ c₂ : ℂ) (h₁ : IsDiscreteDiracEqAt m ε a φ₁ χ₁ n)
    (h₂ : IsDiscreteDiracEqAt m ε a φ₂ χ₂ n) :
    IsDiscreteDiracEqAt m ε a
      (fun j ↦ c₁ * φ₁ j - c₂ * φ₂ j) (fun j ↦ c₁ * χ₁ j - c₂ * χ₂ j) n := by
  rw [isDiscreteDiracEqAt_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨hn, h1a, h1b⟩; rcases h₂ with ⟨_, h2a, h2b⟩
  refine ⟨hn, ?_, ?_⟩ <;> [linear_combination c₁ * h1a - c₂ * h2a;
    linear_combination c₁ * h1b - c₂ * h2b]

/-! ### 2. Branched-Lattice Edge Spinors and Boundary Continuity (Eqs. (26)-(27), (29)) -/

/-- Upper spinor component `φ_{i,j}^{(a_{i,j})}(X)` of the discrete edge ansatz at real `X`. -/
noncomputable def discreteGraphPhiAt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (k : ℝ) (i j : V) (X : ℝ) : ℂ :=
  (G.adjMatrix ℂ i j / (Real.sin (discreteWaveNumber k (a i j) *
      latticePoint (a i j) (N i j - 1)) : ℂ)) *
    (φ j * (Real.sin (discreteWaveNumber k (a i j) * X) : ℂ) -
      φ i * (Real.sin (discreteWaveNumber k (a i j) *
        (X - latticePoint (a i j) (N i j - 1))) : ℂ))

/-- Definitional unfolding of `discreteGraphPhiAt`. -/
lemma discreteGraphPhiAt_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (k : ℝ) (i j : V) :
    discreteGraphPhiAt G N a φ k i j = fun X ↦
      (G.adjMatrix ℂ i j / (Real.sin (discreteWaveNumber k (a i j) *
          latticePoint (a i j) (N i j - 1)) : ℂ)) *
        (φ j * (Real.sin (discreteWaveNumber k (a i j) * X) : ℂ) -
          φ i * (Real.sin (discreteWaveNumber k (a i j) *
            (X - latticePoint (a i j) (N i j - 1))) : ℂ)) := by
  funext X; rw [discreteGraphPhiAt]

/-- Pointwise evaluation of `discreteGraphPhiAt`. -/
@[simp] lemma discreteGraphPhiAt_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (k : ℝ) (i j : V) (X : ℝ) :
    discreteGraphPhiAt G N a φ k i j X =
      (G.adjMatrix ℂ i j / (Real.sin (discreteWaveNumber k (a i j) *
          latticePoint (a i j) (N i j - 1)) : ℂ)) *
        (φ j * (Real.sin (discreteWaveNumber k (a i j) * X) : ℂ) -
          φ i * (Real.sin (discreteWaveNumber k (a i j) *
            (X - latticePoint (a i j) (N i j - 1))) : ℂ)) := by
  rw [discreteGraphPhiAt]

/-- Lower spinor component `χ_{i,j}^{(a_{i,j})}(X)` of the discrete edge ansatz at real `X`. -/
noncomputable def discreteGraphChiAt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (m k ε : ℝ) (i j : V) (X : ℝ) : ℂ :=
  (G.adjMatrix ℂ i j / (Real.sin (discreteWaveNumber k (a i j) *
      latticePoint (a i j) (N i j - 1)) : ℂ)) *
    (φ j * (diracGamma m k ε : ℂ) *
        (Real.cos (discreteWaveNumber k (a i j) * X - discreteShift k (a i j)) : ℂ) -
      φ i * (diracGamma m k ε : ℂ) * (Real.cos (discreteWaveNumber k (a i j) *
        (X - latticePoint (a i j) (N i j - 1)) - discreteShift k (a i j)) : ℂ))

/-- Definitional unfolding of `discreteGraphChiAt`. -/
lemma discreteGraphChiAt_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (m k ε : ℝ) (i j : V) :
    discreteGraphChiAt G N a φ m k ε i j = fun X ↦
      (G.adjMatrix ℂ i j / (Real.sin (discreteWaveNumber k (a i j) *
          latticePoint (a i j) (N i j - 1)) : ℂ)) *
        (φ j * (diracGamma m k ε : ℂ) *
            (Real.cos (discreteWaveNumber k (a i j) * X - discreteShift k (a i j)) : ℂ) -
          φ i * (diracGamma m k ε : ℂ) * (Real.cos (discreteWaveNumber k (a i j) *
            (X - latticePoint (a i j) (N i j - 1)) - discreteShift k (a i j)) : ℂ)) := by
  funext X; rw [discreteGraphChiAt]

/-- Pointwise evaluation of `discreteGraphChiAt`. -/
@[simp] lemma discreteGraphChiAt_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (m k ε : ℝ) (i j : V) (X : ℝ) :
    discreteGraphChiAt G N a φ m k ε i j X =
      (G.adjMatrix ℂ i j / (Real.sin (discreteWaveNumber k (a i j) *
          latticePoint (a i j) (N i j - 1)) : ℂ)) *
        (φ j * (diracGamma m k ε : ℂ) *
            (Real.cos (discreteWaveNumber k (a i j) * X - discreteShift k (a i j)) : ℂ) -
          φ i * (diracGamma m k ε : ℂ) * (Real.cos (discreteWaveNumber k (a i j) *
            (X - latticePoint (a i j) (N i j - 1)) - discreteShift k (a i j)) : ℂ)) := by
  rw [discreteGraphChiAt]

/-- Discrete edge spinor upper component `φ_{i,j}^{(a_{i,j})}(x_n)` on lattice sites. -/
noncomputable def discreteGraphPhi {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (k : ℝ) (i j : V) (n : ℕ) : ℂ :=
  discreteGraphPhiAt G N a φ k i j (latticePoint (a i j) n)

/-- Definitional unfolding of `discreteGraphPhi`. -/
lemma discreteGraphPhi_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (k : ℝ) (i j : V) :
    discreteGraphPhi G N a φ k i j =
      fun n ↦ discreteGraphPhiAt G N a φ k i j (latticePoint (a i j) n) := by
  funext n; rw [discreteGraphPhi]

/-- Pointwise evaluation of `discreteGraphPhi`. -/
@[simp] lemma discreteGraphPhi_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (k : ℝ) (i j : V) (n : ℕ) :
    discreteGraphPhi G N a φ k i j n =
      discreteGraphPhiAt G N a φ k i j (latticePoint (a i j) n) := by
  rw [discreteGraphPhi]

/-- Discrete edge spinor lower component `χ_{i,j}^{(a_{i,j})}(x_n)` on lattice sites. -/
noncomputable def discreteGraphChi {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (m k ε : ℝ) (i j : V) (n : ℕ) : ℂ :=
  discreteGraphChiAt G N a φ m k ε i j (latticePoint (a i j) n)

/-- Definitional unfolding of `discreteGraphChi`. -/
lemma discreteGraphChi_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (m k ε : ℝ) (i j : V) :
    discreteGraphChi G N a φ m k ε i j =
      fun n ↦ discreteGraphChiAt G N a φ m k ε i j (latticePoint (a i j) n) := by
  funext n; rw [discreteGraphChi]

/-- Pointwise evaluation of `discreteGraphChi`. -/
@[simp] lemma discreteGraphChi_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (m k ε : ℝ) (i j : V) (n : ℕ) :
    discreteGraphChi G N a φ m k ε i j n =
      discreteGraphChiAt G N a φ m k ε i j (latticePoint (a i j) n) := by
  rw [discreteGraphChi]

/-- The branched-lattice edge ansatz `(discreteGraphPhi, discreteGraphChi)` satisfies the
discrete Dirac difference system on every edge `(i, j)`. -/
theorem discreteGraph_isDiscreteDiracSol {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) {m k ε : ℝ} {i j : V}
    (ha : a i j ≠ 0) (hka : |k * a i j| ≤ 2) (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2) :
    IsDiscreteDiracSol m ε (a i j) (N i j)
      (discreteGraphPhi G N a φ k i j) (discreteGraphChi G N a φ m k ε i j) := by
  rw [isDiscreteDiracSol_def]
  intro n hn _
  let s : ℂ := G.adjMatrix ℂ i j / (Real.sin (discreteWaveNumber k (a i j) *
    latticePoint (a i j) (N i j - 1)) : ℂ)
  let θ : ℝ := discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j - 1)
  have hlin := isDiscreteDiracEqAt_linear (s * φ j) (s * φ i)
    (phaseShiftedSpinor_isDiscreteDiracEqAt (θ := 0) ha hka hk hε hn)
    (phaseShiftedSpinor_isDiscreteDiracEqAt (θ := θ) ha hka hk hε hn)
  have hphi_eq : discreteGraphPhi G N a φ k i j = fun idx ↦
      (s * φ j) * (Real.sin (discreteWaveNumber k (a i j) *
        latticePoint (a i j) idx - 0) : ℂ) -
      (s * φ i) * (Real.sin (discreteWaveNumber k (a i j) *
        latticePoint (a i j) idx - θ) : ℂ) := by
    ext idx; simp only [discreteGraphPhi_apply, discreteGraphPhiAt_apply, s, θ, sub_zero, mul_sub]
    ring
  have hchi_eq : discreteGraphChi G N a φ m k ε i j = fun idx ↦
      (s * φ j) * ((diracGamma m k ε : ℂ) * (Real.cos (discreteWaveNumber k (a i j) *
        latticePoint (a i j) idx - 0 - discreteShift k (a i j)) : ℂ)) -
      (s * φ i) * ((diracGamma m k ε : ℂ) * (Real.cos (discreteWaveNumber k (a i j) *
        latticePoint (a i j) idx - θ - discreteShift k (a i j)) : ℂ)) := by
    ext idx; simp only [discreteGraphChi_apply, discreteGraphChiAt_apply, s, θ, sub_zero, mul_sub]
    ring
  rwa [hphi_eq, hchi_eq]

/-- Left-endpoint vertex continuity on discrete edges: `discreteGraphPhi G N a φ k i j 0 = φ i`.
-/
theorem discreteGraphPhi_zero {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) {k : ℝ} {i j : V} (hadj : G.Adj i j)
    (hsin : Real.sin (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j - 1)) ≠ 0) :
    discreteGraphPhi G N a φ k i j 0 = φ i := by
  have hsinC : (Real.sin (discreteWaveNumber k (a i j) *
      latticePoint (a i j) (N i j - 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  simp only [discreteGraphPhi_apply, discreteGraphPhiAt_apply, latticePoint_zero, mul_zero,
    Real.sin_zero, Complex.ofReal_zero, zero_sub, mul_neg, Real.sin_neg, Complex.ofReal_neg,
    SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte]
  field_simp

/-- Right-endpoint vertex continuity on discrete edges:
`discreteGraphPhi G N a φ k i j (N i j - 1) = φ j`. -/
theorem discreteGraphPhi_end {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) {k : ℝ} {i j : V} (hadj : G.Adj i j)
    (hsin : Real.sin (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j - 1)) ≠ 0) :
    discreteGraphPhi G N a φ k i j (N i j - 1) = φ j := by
  have hsinC : (Real.sin (discreteWaveNumber k (a i j) *
      latticePoint (a i j) (N i j - 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  simp only [discreteGraphPhi_apply, discreteGraphPhiAt_apply, sub_self, mul_zero,
    Real.sin_zero, Complex.ofReal_zero, sub_zero, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte]
  field_simp

/-! ### 3. Discrete Current Conservation and Secular System (Eqs. (28), (31)-(32)) -/

/-- Discrete vertex current conservation condition:
`∑_{j > i} C_{i,j} χ_{i,j}(x_1) - ∑_{j < i} C_{i,j} χ_{j,i}(x_{N_{j,i}}) = λ_i φ_i`. -/
def DiscreteCurrentConservation {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (lam : V → ℝ)
    (φ : V → ℂ) (χ_edge : V → V → ℕ → ℂ) : Prop :=
  ∀ i : V,
    (∑ j ∈ Finset.univ.filter (fun j : V ↦ i < j), G.adjMatrix ℂ i j * χ_edge i j 1) -
      (∑ j ∈ Finset.univ.filter (fun j : V ↦ j < i),
        G.adjMatrix ℂ i j * χ_edge j i (N j i)) = (lam i : ℂ) * φ i

/-- Definitional unfolding of `DiscreteCurrentConservation`. -/
lemma discreteCurrentConservation_def {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (lam : V → ℝ)
    (φ : V → ℂ) (χ_edge : V → V → ℕ → ℂ) :
    DiscreteCurrentConservation G N lam φ χ_edge = (∀ i : V,
      (∑ j ∈ Finset.univ.filter (fun j : V ↦ i < j), G.adjMatrix ℂ i j * χ_edge i j 1) -
        (∑ j ∈ Finset.univ.filter (fun j : V ↦ j < i),
          G.adjMatrix ℂ i j * χ_edge j i (N j i)) = (lam i : ℂ) * φ i) := by
  rw [DiscreteCurrentConservation]

/-- Equivalence characterization for `DiscreteCurrentConservation`. -/
@[simp] lemma discreteCurrentConservation_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (lam : V → ℝ)
    (φ : V → ℂ) (χ_edge : V → V → ℕ → ℂ) :
    DiscreteCurrentConservation G N lam φ χ_edge ↔ ∀ i : V,
      (∑ j ∈ Finset.univ.filter (fun j : V ↦ i < j), G.adjMatrix ℂ i j * χ_edge i j 1) -
        (∑ j ∈ Finset.univ.filter (fun j : V ↦ j < i),
          G.adjMatrix ℂ i j * χ_edge j i (N j i)) = (lam i : ℂ) * φ i := by
  rw [discreteCurrentConservation_def]

/-- Homogeneous linear discrete secular equation at vertex `i : V`. -/
def DiscreteSecularEqAt {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (a : V → V → ℝ)
    (lam : V → ℝ) (m k ε : ℝ) (φ : V → ℂ) (i : V) : Prop :=
  (∑ j ∈ Finset.univ.filter (fun j : V ↦ i < j), G.adjMatrix ℂ i j * (φ j * (Real.cos
      (discreteWaveNumber k (a i j) * a i j - discreteShift k (a i j)) : ℂ) - φ i * (Real.cos
      (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j - 2) +
        discreteShift k (a i j)) : ℂ)) / (Real.sin (discreteWaveNumber k (a i j) *
      latticePoint (a i j) (N i j - 1)) : ℂ)) -
    (∑ j ∈ Finset.univ.filter (fun j : V ↦ j < i), G.adjMatrix ℂ i j * (φ i * (Real.cos
      (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j) -
        discreteShift k (a i j)) : ℂ) - φ j * (Real.cos (discreteWaveNumber k (a i j) * a i j -
        discreteShift k (a i j)) : ℂ)) / (Real.sin (discreteWaveNumber k (a i j) *
      latticePoint (a i j) (N i j - 1)) : ℂ)) = (lam i / diracGamma m k ε : ℂ) * φ i

/-- Definitional unfolding of `DiscreteSecularEqAt`. -/
lemma discreteSecularEqAt_def {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (a : V → V → ℝ)
    (lam : V → ℝ) (m k ε : ℝ) (φ : V → ℂ) (i : V) :
    DiscreteSecularEqAt G N a lam m k ε φ i =
      ((∑ j ∈ Finset.univ.filter (fun j : V ↦ i < j), G.adjMatrix ℂ i j * (φ j * (Real.cos
        (discreteWaveNumber k (a i j) * a i j - discreteShift k (a i j)) : ℂ) - φ i * (Real.cos
        (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j - 2) +
          discreteShift k (a i j)) : ℂ)) / (Real.sin (discreteWaveNumber k (a i j) *
        latticePoint (a i j) (N i j - 1)) : ℂ)) -
      (∑ j ∈ Finset.univ.filter (fun j : V ↦ j < i), G.adjMatrix ℂ i j * (φ i * (Real.cos
        (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j) -
          discreteShift k (a i j)) : ℂ) - φ j * (Real.cos (discreteWaveNumber k (a i j) * a i j -
          discreteShift k (a i j)) : ℂ)) / (Real.sin (discreteWaveNumber k (a i j) *
        latticePoint (a i j) (N i j - 1)) : ℂ)) = (lam i / diracGamma m k ε : ℂ) * φ i) := by
  rw [DiscreteSecularEqAt]

/-- Equivalence characterization for `DiscreteSecularEqAt`. -/
@[simp] lemma discreteSecularEqAt_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (a : V → V → ℝ)
    (lam : V → ℝ) (m k ε : ℝ) (φ : V → ℂ) (i : V) :
    DiscreteSecularEqAt G N a lam m k ε φ i ↔
      (∑ j ∈ Finset.univ.filter (fun j : V ↦ i < j), G.adjMatrix ℂ i j * (φ j * (Real.cos
        (discreteWaveNumber k (a i j) * a i j - discreteShift k (a i j)) : ℂ) - φ i * (Real.cos
        (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j - 2) +
          discreteShift k (a i j)) : ℂ)) / (Real.sin (discreteWaveNumber k (a i j) *
        latticePoint (a i j) (N i j - 1)) : ℂ)) -
      (∑ j ∈ Finset.univ.filter (fun j : V ↦ j < i), G.adjMatrix ℂ i j * (φ i * (Real.cos
        (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j) -
          discreteShift k (a i j)) : ℂ) - φ j * (Real.cos (discreteWaveNumber k (a i j) * a i j -
          discreteShift k (a i j)) : ℂ)) / (Real.sin (discreteWaveNumber k (a i j) *
        latticePoint (a i j) (N i j - 1)) : ℂ)) = (lam i / diracGamma m k ε : ℂ) * φ i := by
  rw [discreteSecularEqAt_def]

/-- Secular matrix `m(k)` of the discrete branched-lattice Dirac problem. -/
noncomputable def discreteSecularMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (a : V → V → ℝ)
    (lam : V → ℝ) (m k ε : ℝ) : Matrix V V ℂ :=
  Matrix.of fun i j ↦
    if i = j then
      (lam i / diracGamma m k ε : ℂ) +
        (∑ l ∈ Finset.univ.filter (fun l : V ↦ i < l), G.adjMatrix ℂ i l * (Real.cos
          (discreteWaveNumber k (a i l) * latticePoint (a i l) (N i l - 2) +
            discreteShift k (a i l)) / Real.sin (discreteWaveNumber k (a i l) *
            latticePoint (a i l) (N i l - 1)) : ℂ)) +
        (∑ l ∈ Finset.univ.filter (fun l : V ↦ l < i), G.adjMatrix ℂ i l * (Real.cos
          (discreteWaveNumber k (a i l) * latticePoint (a i l) (N i l) -
            discreteShift k (a i l)) / Real.sin (discreteWaveNumber k (a i l) *
            latticePoint (a i l) (N i l - 1)) : ℂ))
    else -G.adjMatrix ℂ i j * (Real.cos (discreteWaveNumber k (a i j) * a i j -
      discreteShift k (a i j)) / Real.sin (discreteWaveNumber k (a i j) *
      latticePoint (a i j) (N i j - 1)) : ℂ)

/-- Definitional unfolding of `discreteSecularMatrix`. -/
lemma discreteSecularMatrix_def {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (a : V → V → ℝ)
    (lam : V → ℝ) (m k ε : ℝ) :
    discreteSecularMatrix G N a lam m k ε = Matrix.of fun i j ↦
      if i = j then
        (lam i / diracGamma m k ε : ℂ) +
          (∑ l ∈ Finset.univ.filter (fun l : V ↦ i < l), G.adjMatrix ℂ i l * (Real.cos
            (discreteWaveNumber k (a i l) * latticePoint (a i l) (N i l - 2) +
              discreteShift k (a i l)) / Real.sin (discreteWaveNumber k (a i l) *
              latticePoint (a i l) (N i l - 1)) : ℂ)) +
          (∑ l ∈ Finset.univ.filter (fun l : V ↦ l < i), G.adjMatrix ℂ i l * (Real.cos
            (discreteWaveNumber k (a i l) * latticePoint (a i l) (N i l) -
              discreteShift k (a i l)) / Real.sin (discreteWaveNumber k (a i l) *
              latticePoint (a i l) (N i l - 1)) : ℂ))
      else -G.adjMatrix ℂ i j * (Real.cos (discreteWaveNumber k (a i j) * a i j -
        discreteShift k (a i j)) / Real.sin (discreteWaveNumber k (a i j) *
        latticePoint (a i j) (N i j - 1)) : ℂ) := by
  rw [discreteSecularMatrix]

/-- Entrywise evaluation of `discreteSecularMatrix`. -/
@[simp] lemma discreteSecularMatrix_apply {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (a : V → V → ℝ)
    (lam : V → ℝ) (m k ε : ℝ) (i j : V) :
    discreteSecularMatrix G N a lam m k ε i j =
      if i = j then
        (lam i / diracGamma m k ε : ℂ) +
          (∑ l ∈ Finset.univ.filter (fun l : V ↦ i < l), G.adjMatrix ℂ i l * (Real.cos
            (discreteWaveNumber k (a i l) * latticePoint (a i l) (N i l - 2) +
              discreteShift k (a i l)) / Real.sin (discreteWaveNumber k (a i l) *
              latticePoint (a i l) (N i l - 1)) : ℂ)) +
          (∑ l ∈ Finset.univ.filter (fun l : V ↦ l < i), G.adjMatrix ℂ i l * (Real.cos
            (discreteWaveNumber k (a i l) * latticePoint (a i l) (N i l) -
              discreteShift k (a i l)) / Real.sin (discreteWaveNumber k (a i l) *
              latticePoint (a i l) (N i l - 1)) : ℂ))
      else -G.adjMatrix ℂ i j * (Real.cos (discreteWaveNumber k (a i j) * a i j -
        discreteShift k (a i j)) / Real.sin (discreteWaveNumber k (a i j) *
        latticePoint (a i j) (N i j - 1)) : ℂ) := by
  rw [discreteSecularMatrix_def, Matrix.of_apply]

private lemma sum_univ_eq_diag_add_lt_add_gt {V : Type*} [Fintype V] [LinearOrder V]
    (i : V) (f : V → ℂ) :
    (∑ j : V, f j) = f i + (∑ j ∈ Finset.univ.filter (fun j : V ↦ i < j), f j) +
      (∑ j ∈ Finset.univ.filter (fun j : V ↦ j < i), f j) := by
  have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V ↦ j = i) f).symm
  have hdiag : (∑ j ∈ Finset.univ.filter (fun j : V ↦ j = i), f j) = f i := by
    rw [Finset.filter_eq' Finset.univ i]; simp
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun j : V ↦ j ≠ i)) (fun j : V ↦ i < j) f).symm
  have hlt : Finset.univ.filter (fun j : V ↦ j ≠ i ∧ i < j) =
      Finset.univ.filter (fun j : V ↦ i < j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
  have hgt : Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ i < j) =
      Finset.univ.filter (fun j : V ↦ j < i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne, fun h ↦ ⟨ne_of_lt h, le_of_lt h⟩⟩
  simp_rw [Finset.filter_filter] at h2
  rw [hlt, hgt] at h2; rw [h1, hdiag, h2, add_assoc]

private lemma sum_adj_sub_div {V : Type*} (s : Finset V) (c a b d : V → ℂ) :
    (∑ j ∈ s, c j * (a j - b j) / d j) =
      (∑ j ∈ s, c j * a j / d j) - (∑ j ∈ s, c j * b j / d j) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma adj_mul_discreteGraphChi_one {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (m k ε : ℝ) {i j : V}
    (hN : ∀ {u v : V}, G.Adj u v → 2 ≤ N u v) :
    G.adjMatrix ℂ i j * discreteGraphChi G N a φ m k ε i j 1 = (diracGamma m k ε : ℂ) *
      (G.adjMatrix ℂ i j * (φ j * (Real.cos (discreteWaveNumber k (a i j) * a i j -
        discreteShift k (a i j)) : ℂ) - φ i * (Real.cos (discreteWaveNumber k (a i j) *
        latticePoint (a i j) (N i j - 2) + discreteShift k (a i j)) : ℂ)) /
      (Real.sin (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j - 1)) : ℂ)) := by
  by_cases hadj : G.Adj i j
  · have hNij : 2 ≤ N i j := hN hadj
    have hx1 : latticePoint (a i j) 1 = a i j := by simp [latticePoint_def]
    have hxdiff : latticePoint (a i j) 1 - latticePoint (a i j) (N i j - 1) =
        -latticePoint (a i j) (N i j - 2) := by
      calc latticePoint (a i j) 1 - latticePoint (a i j) (N i j - 1)
          = -(latticePoint (a i j) (N i j - 1) - latticePoint (a i j) 1) := by ring
        _ = -(((N i j - 1 - 1 : ℕ) : ℝ) * a i j) := by
          rw [latticePoint_sub (a i j) (by omega)]
        _ = -latticePoint (a i j) (N i j - 2) := by
          rw [show N i j - 1 - 1 = N i j - 2 from by omega, latticePoint_def]
    have hcos : Real.cos (discreteWaveNumber k (a i j) * (latticePoint (a i j) 1 -
          latticePoint (a i j) (N i j - 1)) - discreteShift k (a i j)) =
        Real.cos (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j - 2) +
          discreteShift k (a i j)) := by
      rw [hxdiff, mul_neg, ← neg_add', Real.cos_neg]
    simp only [discreteGraphChi_apply, discreteGraphChiAt_apply, SimpleGraph.adjMatrix_apply,
      hadj, ↓reduceIte, one_mul, one_div]
    rw [hcos, hx1]; ring
  · simp [discreteGraphChi_apply, discreteGraphChiAt_apply, SimpleGraph.adjMatrix_apply, hadj]

private lemma adj_mul_discreteGraphChi_end {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : V → V → ℕ) (a : V → V → ℝ) (φ : V → ℂ) (m k ε : ℝ) {i j : V}
    (hN_symm : ∀ {u v : V}, G.Adj u v → N u v = N v u)
    (ha_symm : ∀ {u v : V}, G.Adj u v → a u v = a v u)
    (hN : ∀ {u v : V}, G.Adj u v → 2 ≤ N u v) :
    G.adjMatrix ℂ i j * discreteGraphChi G N a φ m k ε j i (N j i) = (diracGamma m k ε : ℂ) *
      (G.adjMatrix ℂ i j * (φ i * (Real.cos (discreteWaveNumber k (a i j) *
        latticePoint (a i j) (N i j) - discreteShift k (a i j)) : ℂ) - φ j * (Real.cos
        (discreteWaveNumber k (a i j) * a i j - discreteShift k (a i j)) : ℂ)) /
      (Real.sin (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j - 1)) : ℂ)) := by
  by_cases hadj : G.Adj i j
  · have hadj' : G.Adj j i := hadj.symm
    have hNij : 2 ≤ N i j := hN hadj
    have hxdiff : latticePoint (a i j) (N i j) - latticePoint (a i j) (N i j - 1) = a i j := by
      rw [latticePoint_sub (a i j) (Nat.sub_le _ _), show N i j - (N i j - 1) = 1 from by omega]
      simp
    simp only [discreteGraphChi_apply, discreteGraphChiAt_apply, SimpleGraph.adjMatrix_apply,
      hadj, hadj', ↓reduceIte, one_mul, one_div]
    rw [← hN_symm hadj, ← ha_symm hadj, hxdiff]; ring
  · simp [discreteGraphChi_apply, discreteGraphChiAt_apply, SimpleGraph.adjMatrix_apply, hadj]

/-- Equivalence between `DiscreteCurrentConservation` for `(discreteGraphPhi, discreteGraphChi)`
and the homogeneous secular system `DiscreteSecularEqAt`. -/
theorem discreteCurrentConservation_iff_secularEqAt {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (a : V → V → ℝ)
    (lam : V → ℝ) (m k ε : ℝ) (φ : V → ℂ)
    (hN_symm : ∀ {i j : V}, G.Adj i j → N i j = N j i)
    (ha_symm : ∀ {i j : V}, G.Adj i j → a i j = a j i)
    (hN : ∀ {i j : V}, G.Adj i j → 2 ≤ N i j)
    (hγ : diracGamma m k ε ≠ 0) :
    DiscreteCurrentConservation G N lam φ (discreteGraphChi G N a φ m k ε) ↔
      ∀ i : V, DiscreteSecularEqAt G N a lam m k ε φ i := by
  have hγC : (diracGamma m k ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  simp only [discreteCurrentConservation_iff, discreteSecularEqAt_iff]
  refine forall_congr' fun i ↦ ?_
  simp_rw [adj_mul_discreteGraphChi_one G N a φ m k ε hN,
    adj_mul_discreteGraphChi_end G N a φ m k ε hN_symm ha_symm hN,
    ← Finset.mul_sum, ← mul_sub]
  rw [show (lam i : ℂ) * φ i = (diracGamma m k ε : ℂ) * ((lam i / diracGamma m k ε : ℂ) * φ i)
    from by field_simp]
  exact mul_right_inj' hγC

/-- Equivalence between `discreteSecularMatrix *ᵥ φ = 0` and the vertex-wise secular system
`DiscreteSecularEqAt`. -/
theorem discreteSecularMatrix_mulVec_eq_zero_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (a : V → V → ℝ)
    (lam : V → ℝ) (m k ε : ℝ) (φ : V → ℂ) :
    discreteSecularMatrix G N a lam m k ε *ᵥ φ = 0 ↔
      ∀ i : V, DiscreteSecularEqAt G N a lam m k ε φ i := by
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, sum_univ_eq_diag_add_lt_add_gt i]
  have hdiag : discreteSecularMatrix G N a lam m k ε i i * φ i =
      (lam i / diracGamma m k ε : ℂ) * φ i +
        (∑ j ∈ Finset.univ.filter (fun j : V ↦ i < j), G.adjMatrix ℂ i j * (φ i * (Real.cos
          (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j - 2) +
          discreteShift k (a i j)) : ℂ)) / (Real.sin (discreteWaveNumber k (a i j) *
          latticePoint (a i j) (N i j - 1)) : ℂ)) +
        (∑ j ∈ Finset.univ.filter (fun j : V ↦ j < i), G.adjMatrix ℂ i j * (φ i * (Real.cos
          (discreteWaveNumber k (a i j) * latticePoint (a i j) (N i j) -
          discreteShift k (a i j)) : ℂ)) / (Real.sin (discreteWaveNumber k (a i j) *
          latticePoint (a i j) (N i j - 1)) : ℂ)) := by
    simp only [discreteSecularMatrix_apply, ↓reduceIte, add_mul, Finset.sum_mul]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
  have hoff (s : Finset V) (hs : ∀ j ∈ s, i ≠ j) :
      (∑ j ∈ s, discreteSecularMatrix G N a lam m k ε i j * φ j) =
        -(∑ j ∈ s, G.adjMatrix ℂ i j * (φ j * (Real.cos (discreteWaveNumber k (a i j) * a i j -
          discreteShift k (a i j)) : ℂ)) / (Real.sin (discreteWaveNumber k (a i j) *
          latticePoint (a i j) (N i j - 1)) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [discreteSecularMatrix_apply, hs j hj, ↓reduceIte]; push_cast; ring
  have hlt := hoff (Finset.univ.filter (fun j : V ↦ i < j)) fun j hj ↦
    ne_of_lt (Finset.mem_filter.mp hj).2
  have hgt := hoff (Finset.univ.filter (fun j : V ↦ j < i)) fun j hj ↦
    ne_of_gt (Finset.mem_filter.mp hj).2
  rw [hdiag, hlt, hgt, discreteSecularEqAt_iff, sum_adj_sub_div, sum_adj_sub_div]
  constructor <;> intro h <;> linear_combination -h

/-- Discrete current conservation for `discreteGraphChi` admits a nontrivial vertex amplitude
vector `φ ≠ 0` iff `(discreteSecularMatrix G N a lam m k ε).det = 0`. -/
theorem exists_nonzero_discreteCurrentConservation_iff_det_eq_zero
    {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (a : V → V → ℝ)
    (lam : V → ℝ) (m k ε : ℝ)
    (hN_symm : ∀ {i j : V}, G.Adj i j → N i j = N j i)
    (ha_symm : ∀ {i j : V}, G.Adj i j → a i j = a j i)
    (hN : ∀ {i j : V}, G.Adj i j → 2 ≤ N i j)
    (hγ : diracGamma m k ε ≠ 0) :
    (∃ φ ≠ 0, DiscreteCurrentConservation G N lam φ (discreteGraphChi G N a φ m k ε)) ↔
      (discreteSecularMatrix G N a lam m k ε).det = 0 := by
  have h1 :
      (∃ φ ≠ 0, DiscreteCurrentConservation G N lam φ (discreteGraphChi G N a φ m k ε)) ↔
        (∃ φ ≠ 0, discreteSecularMatrix G N a lam m k ε *ᵥ φ = 0) :=
    exists_congr fun φ ↦ and_congr_right fun _ ↦
      (discreteCurrentConservation_iff_secularEqAt G N a lam m k ε φ
        hN_symm ha_symm hN hγ).trans
        (discreteSecularMatrix_mulVec_eq_zero_iff G N a lam m k ε φ).symm
  exact h1.trans Matrix.exists_mulVec_eq_zero_iff

/-- When `N` and `a` are symmetric on edges of `G`, `discreteSecularMatrix` is symmetric. -/
theorem discreteSecularMatrix_isSymm {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : V → V → ℕ) (a : V → V → ℝ)
    (lam : V → ℝ) (m k ε : ℝ)
    (hN_symm : ∀ {i j : V}, G.Adj i j → N i j = N j i)
    (ha_symm : ∀ {i j : V}, G.Adj i j → a i j = a j i) :
    (discreteSecularMatrix G N a lam m k ε).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [discreteSecularMatrix_apply, hij, Ne.symm hij, ↓reduceIte]
    by_cases hadj : G.Adj i j
    · simp only [SimpleGraph.adjMatrix_apply, hadj, hadj.symm, ↓reduceIte,
        hN_symm hadj, ha_symm hadj]
    · simp [SimpleGraph.adjMatrix_apply, hadj, show ¬G.Adj j i from fun h ↦ hadj h.symm]

/-! ### 4. Continuum Limit of the Branched-Lattice Solution (Eq. (30)) -/

private lemma tendsto_latticePoint_pred {V ι : Type*} {l : Filter ι}
    {N : ι → V → V → ℕ} {a : ι → V → V → ℝ} {i j : V} {L : ℝ} (hL : 0 < L)
    (ha : Tendsto (fun t ↦ a t i j) l (𝓝[≠] 0))
    (hNa : Tendsto (fun t ↦ (N t i j : ℝ) * a t i j) l (𝓝 L)) :
    Tendsto (fun t ↦ latticePoint (a t i j) (N t i j - 1)) l (𝓝 L) := by
  have hsub : Tendsto (fun t ↦ (N t i j : ℝ) * a t i j - a t i j) l (𝓝 L) := by
    simpa using hNa.sub (ha.mono_right nhdsWithin_le_nhds)
  refine hsub.congr' ?_
  filter_upwards [hNa.eventually (Ioi_mem_nhds hL)] with t ht
  have hN0 : N t i j ≠ 0 := by intro h0; simp [h0] at ht
  rw [latticePoint_def, Nat.cast_sub (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hN0)), Nat.cast_one]
  ring

private lemma tendsto_adj_div_sin_discrete {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {l : Filter ι} (N : ι → V → V → ℕ) (a : ι → V → V → ℝ) {k L : ℝ} (hL : 0 < L)
    (hsin : Real.sin (k * L) ≠ 0) (i j : V)
    (ha : Tendsto (fun t ↦ a t i j) l (𝓝[≠] 0))
    (hNa : Tendsto (fun t ↦ (N t i j : ℝ) * a t i j) l (𝓝 L)) :
    Tendsto (fun t ↦ G.adjMatrix ℂ i j / (Real.sin (discreteWaveNumber k (a t i j) *
        latticePoint (a t i j) (N t i j - 1)) : ℂ)) l
      (𝓝 (G.adjMatrix ℂ i j / (Real.sin (k * L) : ℂ))) := by
  have hg := (tendsto_discreteWaveNumber k).comp ha
  have hx := tendsto_latticePoint_pred hL ha hNa
  have hden := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_sin.continuousAt.tendsto.comp (hg.mul hx))
  exact tendsto_const_nhds.div hden (Complex.ofReal_ne_zero.mpr hsin)

/-- Continuum limit of the upper component `discreteGraphPhiAt` along any filter with
`a_{i,j} → 0` (`a_{i,j} ≠ 0`) and `N_{i,j} a_{i,j} → L > 0`. -/
theorem tendsto_discreteGraphPhiAt {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {l : Filter ι} (N : ι → V → V → ℕ) (a : ι → V → V → ℝ) (φ : V → ℂ) {k L : ℝ}
    (hL : 0 < L) (hsin : Real.sin (k * L) ≠ 0) (i j : V) (X : ℝ)
    (ha : Tendsto (fun t ↦ a t i j) l (𝓝[≠] 0))
    (hNa : Tendsto (fun t ↦ (N t i j : ℝ) * a t i j) l (𝓝 L)) :
    Tendsto (fun t ↦ discreteGraphPhiAt G (N t) (a t) φ k i j X) l
      (𝓝 ((G.adjMatrix ℂ i j / (Real.sin (k * L) : ℂ)) *
        (φ j * (Real.sin (k * X) : ℂ) - φ i * (Real.sin (k * (X - L)) : ℂ)))) := by
  have hg := (tendsto_discreteWaveNumber k).comp ha
  have hx := tendsto_latticePoint_pred hL ha hNa
  have hfrac := tendsto_adj_div_sin_discrete G N a hL hsin i j ha hNa
  have h1 := (tendsto_const_nhds (x := φ j)).mul
    ((Complex.continuous_ofReal.comp Real.continuous_sin).continuousAt.tendsto.comp
      (hg.mul (tendsto_const_nhds (x := X))))
  have h2 := (tendsto_const_nhds (x := φ i)).mul
    ((Complex.continuous_ofReal.comp Real.continuous_sin).continuousAt.tendsto.comp
      (hg.mul ((tendsto_const_nhds (x := X)).sub hx)))
  simpa only [discreteGraphPhiAt_apply, Function.comp_apply] using hfrac.mul (h1.sub h2)

/-- Continuum limit of the lower component `discreteGraphChiAt` along any filter with
`a_{i,j} → 0` (`a_{i,j} ≠ 0`) and `N_{i,j} a_{i,j} → L > 0`. -/
theorem tendsto_discreteGraphChiAt {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {l : Filter ι} (N : ι → V → V → ℕ) (a : ι → V → V → ℝ) (φ : V → ℂ) {m k ε L : ℝ}
    (hL : 0 < L) (hsin : Real.sin (k * L) ≠ 0) (i j : V) (X : ℝ)
    (ha : Tendsto (fun t ↦ a t i j) l (𝓝[≠] 0))
    (hNa : Tendsto (fun t ↦ (N t i j : ℝ) * a t i j) l (𝓝 L)) :
    Tendsto (fun t ↦ discreteGraphChiAt G (N t) (a t) φ m k ε i j X) l
      (𝓝 ((G.adjMatrix ℂ i j / (Real.sin (k * L) : ℂ)) *
        (φ j * (diracGamma m k ε : ℂ) * (Real.cos (k * X) : ℂ) -
          φ i * (diracGamma m k ε : ℂ) * (Real.cos (k * (X - L)) : ℂ)))) := by
  have hg := (tendsto_discreteWaveNumber k).comp ha
  have hr := (tendsto_discreteShift k).comp (ha.mono_right nhdsWithin_le_nhds)
  have hx := tendsto_latticePoint_pred hL ha hNa
  have hfrac := tendsto_adj_div_sin_discrete G N a hL hsin i j ha hNa
  have hcos1 := (Complex.continuous_ofReal.comp Real.continuous_cos).continuousAt.tendsto.comp
    (by simpa only [sub_zero] using (hg.mul (tendsto_const_nhds (x := X))).sub hr)
  have hcos2 := (Complex.continuous_ofReal.comp Real.continuous_cos).continuousAt.tendsto.comp
    (by simpa only [sub_zero] using (hg.mul ((tendsto_const_nhds (x := X)).sub hx)).sub hr)
  simpa only [discreteGraphChiAt_apply, Function.comp_apply] using
    hfrac.mul (((tendsto_const_nhds (x := φ j * (diracGamma m k ε : ℂ))).mul hcos1).sub
      ((tendsto_const_nhds (x := φ i * (diracGamma m k ε : ℂ))).mul hcos2))

private lemma tendsto_div_nat_nhdsWithin {L : ℝ} (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ L / (N : ℝ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact div_ne_zero hL.ne' (Nat.cast_pos.mpr (by omega)).ne'

private lemma tendsto_nat_mul_div {L : ℝ} :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (L / (N : ℝ))) atTop (𝓝 L) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Continuum limit of `discreteGraphPhiAt` along `a = L / N` as `N → ∞`. -/
theorem tendsto_discreteGraphPhiAt_div {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V → ℂ) {k L : ℝ} (hL : 0 < L) (hsin : Real.sin (k * L) ≠ 0) (i j : V) (X : ℝ) :
    Tendsto (fun N : ℕ ↦
      discreteGraphPhiAt G (fun _ _ ↦ N) (fun _ _ ↦ L / (N : ℝ)) φ k i j X) atTop
      (𝓝 ((G.adjMatrix ℂ i j / (Real.sin (k * L) : ℂ)) *
        (φ j * (Real.sin (k * X) : ℂ) - φ i * (Real.sin (k * (X - L)) : ℂ)))) :=
  tendsto_discreteGraphPhiAt G (fun t _ _ ↦ t) (fun t _ _ ↦ L / (t : ℝ)) φ hL hsin i j X
    (tendsto_div_nat_nhdsWithin hL) tendsto_nat_mul_div

/-- Continuum limit of `discreteGraphChiAt` along `a = L / N` as `N → ∞`. -/
theorem tendsto_discreteGraphChiAt_div {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V → ℂ) {m k ε L : ℝ} (hL : 0 < L) (hsin : Real.sin (k * L) ≠ 0) (i j : V) (X : ℝ) :
    Tendsto (fun N : ℕ ↦
      discreteGraphChiAt G (fun _ _ ↦ N) (fun _ _ ↦ L / (N : ℝ)) φ m k ε i j X) atTop
      (𝓝 ((G.adjMatrix ℂ i j / (Real.sin (k * L) : ℂ)) *
        (φ j * (diracGamma m k ε : ℂ) * (Real.cos (k * X) : ℂ) -
          φ i * (diracGamma m k ε : ℂ) * (Real.cos (k * (X - L)) : ℂ)))) :=
  tendsto_discreteGraphChiAt G (fun t _ _ ↦ t) (fun t _ _ ↦ L / (t : ℝ)) φ hL hsin i j X
    (tendsto_div_nat_nhdsWithin hL) tendsto_nat_mul_div

end

end Papers.arxiv_2609_07539
