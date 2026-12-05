module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Schmidt, Mark Sellke, "On
   Anti-Confinement Estimates for Self-Repelling Random Walks", arXiv:2602.14497,
   https://arxiv.org/abs/2602.14497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.RealSpinGinibre
public import PaperLib.Probability.StatisticalMechanics.WellsInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Self-Repelling Product Random Walks, Correlation Inequalities, and Change of Measure

This module formalizes the self-repelling random walk models from Section 1
(`\eqref{equ:perturbed_rw}`, and `\eqref{equ:long_range_rw}`) and the
correlation-inequality and change-of-measure reductions from Section 2 (`\label{thm:gks}`, and
`\label{thm:wells_inequality}`) of Tobias Schmidt and Mark Sellke, "On Anti-Confinement Estimates
for Self-Repelling Random Walks" (`arXiv:2602.14497`), all proved under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2602_14497.walkPos`, `Papers.arxiv_2602_14497.walkDisp`,
  `Papers.arxiv_2602_14497.walkEndpoint`: trajectory positions `x_k`, increments `x_j - x_i`,
  and endpoint `x_T` in `EuclideanSpace ℝ (Fin d)` built from coordinate step arrays
  `φ : Fin T × Fin d → ℝ`.
- `Papers.arxiv_2602_14497.ShortRangeCoeff`, `Papers.arxiv_2602_14497.shortRangePotential`,
  `Papers.arxiv_2602_14497.shortRangeHamiltonian`,
  `Papers.arxiv_2602_14497.perturbedWalkMeasure`,
  `Papers.arxiv_2602_14497.perturbedWalkMeasure1D`,
  `Papers.arxiv_2602_14497.nnWalkHamiltonian1D`, `Papers.arxiv_2602_14497.nnWalkMeasure1D`:
  the polynomial pair-potential interaction, the perturbed
  product-walk Gibbs measure `\hat{\mathbb{P}}_{\alpha, T}`, its 1D
  counterpart `\hat{\mathbb{P}}^1_{\alpha, T}`, and the nearest-neighbor separation-`2` measure
  `\tilde{\mathbb{P}}_{\alpha, T}`.
- `Papers.arxiv_2602_14497.longRangeHamiltonian`,
  `Papers.arxiv_2602_14497.longRangeWalkMeasure`,
  `Papers.arxiv_2602_14497.longRangeHamiltonian1D`,
  `Papers.arxiv_2602_14497.longRangeWalkMeasure1D`: the long-range temporal power-law Gibbs
  measure `\hat{\mathbb{P}}_{\alpha, T, \gamma, \xi}` and its 1D
  specialization.
- `Papers.arxiv_2602_14497.perturbedWalk_gks_cov`,
  `Papers.arxiv_2602_14497.oneDim_suffices`,
  `Papers.arxiv_2602_14497.omitting_interactions`,
  `Papers.arxiv_2602_14497.perturbedWalk_ge_nnWalk1D`, and
  `Papers.arxiv_2602_14497.wells_inequality_perturbedWalk`.

## Source correspondence

- `main.tex`:
  - `\label{equ:perturbed_rw}`: `perturbedWalkMeasure`, `perturbedWalkMeasure1D`,
    `isProbabilityMeasure_perturbedWalkMeasure`.
  - `\label{ass:short_range}`: `ShortRangeCoeff`, `shortRangePotential`, `shortRangeHamiltonian`,
    `isGKSMonomialConeFun_shortRangeHamiltonian`.
  - `\label{equ:long_range_rw}`: `longRangeHamiltonian`, `longRangeWalkMeasure`,
    `longRangeHamiltonian1D`, `longRangeWalkMeasure1D`,
    `isGKSMonomialConeFun_longRangeHamiltonian_even`.
  - `\label{thm:gks}`: `perturbedWalk_gks_cov` (repaired `[0, ∞)` basic GKS cone `IsGKSConeFun`;
    see `Errata.lean` for the `(0, ∞)` atom-at-zero counterexample).
  - `\label{cor:1d_suffices}`: `oneDim_suffices`.
  - `\label{equ:nn_measure}` and `\label{rem:density_replacement}`: `nnWalkHamiltonian1D`,
    `nnWalkMeasure1D`, `perturbedWalk_ge_nnWalk1D`.
  - `\label{lemma:omitting_interactions}`: `blockSpinSum`, `subsetInteractionHamiltonian`,
    `subsetInteractionMeasure`, `omitting_interactions`.
  - `\label{thm:wells_inequality}`: `wells_inequality_perturbedWalk`.

## Formalization Notes

- `\label{thm:gks}` (`main.tex` line 563): `\mathcal{F}_0` is written with monotonicity and
  nonnegativity on `(0, \infty)` rather than `[0, \infty)`. When the symmetric step law `\nu` has
  an atom at `0`, an even function positive at `0` and zero on `(0, \infty)` violates the claimed
  covariance inequality; the repaired statement uses `ProbabilityTheory.IsGKSConeFun`
  (`[0, \infty)`), and the counterexample to the literal `(0, \infty)` definition is formalized in
  `Papers/arxiv_2602_14497/Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_14497

/-! ### 1. Walk Trajectories and Displacements in `ℝ^d` and `ℝ` -/

/-- Position `x_k ∈ ℝ^d` (`0 ≤ k ≤ T`) of a `d`-dimensional discrete-time walk generated by
one-step coordinate increments `φ : Fin T × Fin d → ℝ`, represented in
`EuclideanSpace ℝ (Fin d)`. -/
def walkPos {T d : ℕ} (φ : Fin T × Fin d → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun p : Fin d ↦ ∑ r : Fin T, if (r : ℕ) < k then φ (r, p) else 0

/-- Coordinate evaluation of `walkPos`. -/
@[simp]
theorem walkPos_apply {T d : ℕ} (φ : Fin T × Fin d → ℝ) (k : ℕ) (p : Fin d) :
    walkPos φ k p = ∑ r : Fin T, if (r : ℕ) < k then φ (r, p) else 0 := by
  rw [walkPos]

/-- At time `0`, the walk starts at the origin `x_0 = 0`. -/
@[simp]
theorem walkPos_zero {T d : ℕ} (φ : Fin T × Fin d → ℝ) :
    walkPos φ 0 = 0 := by
  ext p; simp [walkPos_apply]

/-- Walk displacement `x_j - x_i = ∑_{i ≤ r < j} φ_r` in `EuclideanSpace ℝ (Fin d)`. -/
def walkDisp {T d : ℕ} (φ : Fin T × Fin d → ℝ) (i j : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun p : Fin d ↦ ∑ r : Fin T, if i ≤ (r : ℕ) ∧ (r : ℕ) < j then φ (r, p) else 0

/-- Coordinate evaluation of `walkDisp`. -/
@[simp]
theorem walkDisp_apply {T d : ℕ} (φ : Fin T × Fin d → ℝ) (i j : ℕ) (p : Fin d) :
    walkDisp φ i j p = ∑ r : Fin T, if i ≤ (r : ℕ) ∧ (r : ℕ) < j then φ (r, p) else 0 := by
  rw [walkDisp]

/-- When `i ≤ j`, `walkDisp φ i j` agrees with `walkPos φ j - walkPos φ i`. -/
theorem walkDisp_eq_sub {T d : ℕ} (φ : Fin T × Fin d → ℝ) {i j : ℕ} (hij : i ≤ j) :
    walkDisp φ i j = walkPos φ j - walkPos φ i := by
  ext p
  simp only [walkDisp_apply, PiLp.sub_apply, walkPos_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h1 : (r : ℕ) < i
  · have h2 : (r : ℕ) < j := lt_of_lt_of_le h1 hij
    have h3 : ¬ i ≤ (r : ℕ) := not_le.mpr h1
    simp [h1, h2, h3]
  · have h3 : i ≤ (r : ℕ) := le_of_not_gt h1
    by_cases h2 : (r : ℕ) < j <;> simp [h1, h2, h3]

/-- Endpoint `x_T = ∑_{r < T} φ_r` in `EuclideanSpace ℝ (Fin d)`. -/
def walkEndpoint {T d : ℕ} (φ : Fin T × Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  walkPos φ T

/-- Coordinate evaluation of `walkEndpoint`: sums all `T` increments in coordinate `p`. -/
@[simp]
theorem walkEndpoint_apply {T d : ℕ} (φ : Fin T × Fin d → ℝ) (p : Fin d) :
    walkEndpoint φ p = ∑ r : Fin T, φ (r, p) := by
  simp [walkEndpoint, walkPos_apply]

/-- Squared Euclidean norm of any `z : EuclideanSpace ℝ (Fin d)` as a coordinate sum of squares. -/
private theorem euclidean_norm_sq_eq {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ 2 = ∑ p : Fin d, (z p) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm of `walkEndpoint φ` equals the sum over coordinates `p : Fin d` of the
squared 1D endpoint `(∑ r : Fin T, φ (r, p)) ^ 2`. -/
theorem walkEndpoint_norm_sq {T d : ℕ} (φ : Fin T × Fin d → ℝ) :
    ‖walkEndpoint φ‖ ^ 2 = ∑ p : Fin d, (∑ r : Fin T, φ (r, p)) ^ 2 := by
  rw [euclidean_norm_sq_eq]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [walkEndpoint_apply]

/-- One-dimensional displacement `x_j - x_i = ∑_{i ≤ r < j} φ_r` for `φ : Fin T → ℝ`. -/
def walkDisp1D {T : ℕ} (φ : Fin T → ℝ) (i j : ℕ) : ℝ :=
  ∑ r : Fin T, if i ≤ (r : ℕ) ∧ (r : ℕ) < j then φ r else 0

/-- Unfolding of `walkDisp1D`. -/
@[simp]
theorem walkDisp1D_apply {T : ℕ} (φ : Fin T → ℝ) (i j : ℕ) :
    walkDisp1D φ i j = ∑ r : Fin T, if i ≤ (r : ℕ) ∧ (r : ℕ) < j then φ r else 0 := by
  rw [walkDisp1D]

/-- One-dimensional walk endpoint `x_T = ∑_{r : Fin T} φ r`. -/
def walkEndpoint1D {T : ℕ} (φ : Fin T → ℝ) : ℝ :=
  ∑ r : Fin T, φ r

/-- Unfolding of `walkEndpoint1D`. -/
@[simp]
theorem walkEndpoint1D_apply {T : ℕ} (φ : Fin T → ℝ) :
    walkEndpoint1D φ = ∑ r : Fin T, φ r := by
  rw [walkEndpoint1D]

/-! ### 2. Polynomial Pair Potentials and Perturbed Walk Measures -/

/-- Coefficient data for a nonnegative polynomial spatial-temporal pair potential `W(z, t)`:
for each positive integer time lag `t`, `deg t` specifies the polynomial degree `n(t)`, `q ≥ 1` is
the fixed coordinate exponent, `c i t ≥ 0` for `1 ≤ i ≤ deg t`, and there exists `1 ≤ i ≤ deg 2`
with `c i 2 > 0`. -/
structure ShortRangeCoeff where
  /-- Fixed positive coordinate power `q ∈ ℕ` (`q ≥ 1`). -/
  q : ℕ
  /-- Positivity `1 ≤ q`. -/
  hq : 1 ≤ q
  /-- Polynomial degree `n(t)` at time separation `t`. -/
  deg : ℕ → ℕ
  /-- Coefficients `c_{i, t}` indexed by `(i, t) : ℕ × ℕ`. -/
  c : ℕ → ℕ → ℝ
  /-- Nonnegativity `c_{i, t} ≥ 0` for all `1 ≤ i ≤ deg t` and `t ≥ 1`. -/
  hc_nonneg : ∀ t i, 1 ≤ t → 1 ≤ i → i ≤ deg t → 0 ≤ c i t
  /-- Nontriviality at lag `t = 2`: `c_{i, 2} > 0` for some `1 ≤ i ≤ deg 2`. -/
  hc_two_pos : ∃ i, 1 ≤ i ∧ i ≤ deg 2 ∧ 0 < c i 2

/-- The spatial-temporal polynomial pair potential
`W(z, t) = ∑_{i=1}^{deg(t)} c_{i, t} (∑_{p=1}^d (z^p)^q)^i`. -/
def shortRangePotential {d : ℕ} (P : ShortRangeCoeff) (z : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (P.deg t), P.c i t * (∑ p : Fin d, (z p) ^ P.q) ^ i

/-- Definitional unfolding of `shortRangePotential`. -/
@[simp]
theorem shortRangePotential_apply {d : ℕ} (P : ShortRangeCoeff) (z : EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    shortRangePotential P z t =
      ∑ i ∈ Finset.Icc 1 (P.deg t), P.c i t * (∑ p : Fin d, (z p) ^ P.q) ^ i := by
  rw [shortRangePotential]

/-- One-dimensional specialization `W_1(u, t) = ∑_{i=1}^{deg(t)} c_{i, t} u^{q i}` of
`shortRangePotential`. -/
def shortRangePotential1D (P : ShortRangeCoeff) (u : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (P.deg t), P.c i t * u ^ (P.q * i)

/-- Definitional unfolding of `shortRangePotential1D`. -/
@[simp]
theorem shortRangePotential1D_apply (P : ShortRangeCoeff) (u : ℝ) (t : ℕ) :
    shortRangePotential1D P u t =
      ∑ i ∈ Finset.Icc 1 (P.deg t), P.c i t * u ^ (P.q * i) := by
  rw [shortRangePotential1D]

/-- Index set of ordered pairs `(i, j)` with `0 ≤ i < j ≤ T` (`Fin (T + 1) × Fin (T + 1)` filtered
by `p.1 < p.2`). -/
def timePairs (T : ℕ) : Finset (Fin (T + 1) × Fin (T + 1)) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- Membership characterization for `timePairs T`. -/
@[simp]
theorem mem_timePairs {T : ℕ} {p : Fin (T + 1) × Fin (T + 1)} :
    p ∈ timePairs T ↔ p.1 < p.2 := by
  simp [timePairs]

/-- Full `d`-dimensional short-range Gibbs Hamiltonian
`α ∑_{0 ≤ i < j ≤ T} W(x_j - x_i, j - i)` on step-coordinate space `Fin T × Fin d → ℝ`. -/
def shortRangeHamiltonian (P : ShortRangeCoeff) (α : ℝ) (T d : ℕ)
    (φ : Fin T × Fin d → ℝ) : ℝ :=
  α * ∑ p ∈ timePairs T,
    shortRangePotential P (walkDisp φ p.1 p.2) ((p.2 : ℕ) - (p.1 : ℕ))

/-- Unfolding of `shortRangeHamiltonian`. -/
@[simp]
theorem shortRangeHamiltonian_apply (P : ShortRangeCoeff) (α : ℝ) (T d : ℕ)
    (φ : Fin T × Fin d → ℝ) :
    shortRangeHamiltonian P α T d φ =
      α * ∑ p ∈ timePairs T,
        shortRangePotential P (walkDisp φ p.1 p.2) ((p.2 : ℕ) - (p.1 : ℕ)) := by
  rw [shortRangeHamiltonian]

/-- One-dimensional short-range Gibbs Hamiltonian
`α ∑_{0 ≤ i < j ≤ T} W_1(x_j - x_i, j - i)` on `Fin T → ℝ`. -/
def shortRangeHamiltonian1D (P : ShortRangeCoeff) (α : ℝ) (T : ℕ) (φ : Fin T → ℝ) : ℝ :=
  α * ∑ p ∈ timePairs T,
    shortRangePotential1D P (walkDisp1D φ p.1 p.2) ((p.2 : ℕ) - (p.1 : ℕ))

/-- Unfolding of `shortRangeHamiltonian1D`. -/
@[simp]
theorem shortRangeHamiltonian1D_apply (P : ShortRangeCoeff) (α : ℝ) (T : ℕ) (φ : Fin T → ℝ) :
    shortRangeHamiltonian1D P α T φ =
      α * ∑ p ∈ timePairs T,
        shortRangePotential1D P (walkDisp1D φ p.1 p.2) ((p.2 : ℕ) - (p.1 : ℕ)) := by
  rw [shortRangeHamiltonian1D]

/-- The `d`-dimensional perturbed product random walk measure `\hat{\mathbb{P}}_{\alpha, T}` on
step coordinates `Fin T × Fin d → ℝ`. -/
def perturbedWalkMeasure (ν : Measure ℝ) (P : ShortRangeCoeff) (α : ℝ) (T d : ℕ) :
    Measure (Fin T × Fin d → ℝ) :=
  gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν) (shortRangeHamiltonian P α T d)

/-- Definitional unfolding of `perturbedWalkMeasure`. -/
theorem perturbedWalkMeasure_def (ν : Measure ℝ) (P : ShortRangeCoeff) (α : ℝ) (T d : ℕ) :
    perturbedWalkMeasure ν P α T d =
      gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν) (shortRangeHamiltonian P α T d) := by
  rw [perturbedWalkMeasure]

/-- The 1D perturbed random walk measure `\hat{\mathbb{P}}^1_{\alpha, T}` on `Fin T → ℝ`. -/
def perturbedWalkMeasure1D (ν : Measure ℝ) (P : ShortRangeCoeff) (α : ℝ) (T : ℕ) :
    Measure (Fin T → ℝ) :=
  gksTiltMeasure (fun _ : Fin T ↦ ν) (shortRangeHamiltonian1D P α T)

/-- Definitional unfolding of `perturbedWalkMeasure1D`. -/
theorem perturbedWalkMeasure1D_def (ν : Measure ℝ) (P : ShortRangeCoeff) (α : ℝ) (T : ℕ) :
    perturbedWalkMeasure1D ν P α T =
      gksTiltMeasure (fun _ : Fin T ↦ ν) (shortRangeHamiltonian1D P α T) := by
  rw [perturbedWalkMeasure1D]

/-- One-dimensional nearest-neighbor separation-`2` Hamiltonian
`α ∑_{0 ≤ i < j ≤ T, j - i = 2} W_1(x_j - x_i, 2)` retaining only adjacent-step pairs
`φ_k + φ_{k+1}`. -/
def nnWalkHamiltonian1D (P : ShortRangeCoeff) (α : ℝ) (T : ℕ) (φ : Fin T → ℝ) : ℝ :=
  α * ∑ p ∈ (timePairs T).filter (fun p ↦ (p.2 : ℕ) - (p.1 : ℕ) = 2),
    shortRangePotential1D P (walkDisp1D φ p.1 p.2) 2

/-- Unfolding of `nnWalkHamiltonian1D`. -/
@[simp]
theorem nnWalkHamiltonian1D_apply (P : ShortRangeCoeff) (α : ℝ) (T : ℕ) (φ : Fin T → ℝ) :
    nnWalkHamiltonian1D P α T φ =
      α * ∑ p ∈ (timePairs T).filter (fun p ↦ (p.2 : ℕ) - (p.1 : ℕ) = 2),
        shortRangePotential1D P (walkDisp1D φ p.1 p.2) 2 := by
  rw [nnWalkHamiltonian1D]

/-- The 1D separation-`2` Gibbs measure `\tilde{\mathbb{P}}_{\alpha, T}`. -/
def nnWalkMeasure1D (ν : Measure ℝ) (P : ShortRangeCoeff) (α : ℝ) (T : ℕ) :
    Measure (Fin T → ℝ) :=
  gksTiltMeasure (fun _ : Fin T ↦ ν) (nnWalkHamiltonian1D P α T)

/-- Definitional unfolding of `nnWalkMeasure1D`. -/
theorem nnWalkMeasure1D_def (ν : Measure ℝ) (P : ShortRangeCoeff) (α : ℝ) (T : ℕ) :
    nnWalkMeasure1D ν P α T =
      gksTiltMeasure (fun _ : Fin T ↦ ν) (nnWalkHamiltonian1D P α T) := by
  rw [nnWalkMeasure1D]

/-! ### 3. Long-Range Power-Law Walk Measures -/

/-- Long-range `d`-dimensional Gibbs Hamiltonian
`α ∑_{0 ≤ i < j ≤ T} ‖x_j - x_i‖^γ / |j - i|^ξ`. -/
def longRangeHamiltonian (α γ ξ : ℝ) (T d : ℕ) (φ : Fin T × Fin d → ℝ) : ℝ :=
  α * ∑ p ∈ timePairs T,
    ‖walkDisp φ p.1 p.2‖ ^ γ / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ

/-- Unfolding of `longRangeHamiltonian`. -/
@[simp]
theorem longRangeHamiltonian_apply (α γ ξ : ℝ) (T d : ℕ) (φ : Fin T × Fin d → ℝ) :
    longRangeHamiltonian α γ ξ T d φ =
      α * ∑ p ∈ timePairs T,
        ‖walkDisp φ p.1 p.2‖ ^ γ / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ := by
  rw [longRangeHamiltonian]

/-- Long-range `d`-dimensional perturbed product random walk measure
`\hat{\mathbb{P}}_{\alpha, T, \gamma, \xi}`. -/
def longRangeWalkMeasure (ν : Measure ℝ) (α γ ξ : ℝ) (T d : ℕ) :
    Measure (Fin T × Fin d → ℝ) :=
  gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν) (longRangeHamiltonian α γ ξ T d)

/-- Definitional unfolding of `longRangeWalkMeasure`. -/
theorem longRangeWalkMeasure_def (ν : Measure ℝ) (α γ ξ : ℝ) (T d : ℕ) :
    longRangeWalkMeasure ν α γ ξ T d =
      gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν) (longRangeHamiltonian α γ ξ T d) := by
  rw [longRangeWalkMeasure]

/-- One-dimensional long-range Gibbs Hamiltonian
`α ∑_{0 ≤ i < j ≤ T} |x_j - x_i|^γ / |j - i|^ξ` on `Fin T → ℝ`. -/
def longRangeHamiltonian1D (α γ ξ : ℝ) (T : ℕ) (φ : Fin T → ℝ) : ℝ :=
  α * ∑ p ∈ timePairs T,
    |walkDisp1D φ p.1 p.2| ^ γ / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ

/-- Unfolding of `longRangeHamiltonian1D`. -/
@[simp]
theorem longRangeHamiltonian1D_apply (α γ ξ : ℝ) (T : ℕ) (φ : Fin T → ℝ) :
    longRangeHamiltonian1D α γ ξ T φ =
      α * ∑ p ∈ timePairs T,
        |walkDisp1D φ p.1 p.2| ^ γ / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ := by
  rw [longRangeHamiltonian1D]

/-- One-dimensional long-range perturbed walk measure
`\hat{\mathbb{P}}^1_{\alpha, T, \gamma, \xi}`. -/
def longRangeWalkMeasure1D (ν : Measure ℝ) (α γ ξ : ℝ) (T : ℕ) :
    Measure (Fin T → ℝ) :=
  gksTiltMeasure (fun _ : Fin T ↦ ν) (longRangeHamiltonian1D α γ ξ T)

/-- Definitional unfolding of `longRangeWalkMeasure1D`. -/
theorem longRangeWalkMeasure1D_def (ν : Measure ℝ) (α γ ξ : ℝ) (T : ℕ) :
    longRangeWalkMeasure1D ν α γ ξ T =
      gksTiltMeasure (fun _ : Fin T ↦ ν) (longRangeHamiltonian1D α γ ξ T) := by
  rw [longRangeWalkMeasure1D]

/-! ### 4. Monomial-Cone Membership of Walk Displacements and Hamiltonians -/

/-- Any conditional sum of step coordinates belongs to `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_walkDisp_coord {T d : ℕ} (i j : ℕ) (p : Fin d) :
    IsGKSMonomialConeFun (fun φ : Fin T × Fin d → ℝ ↦ walkDisp φ i j p) := by
  simp_rw [walkDisp_apply]
  refine isGKSMonomialConeFun_sum Finset.univ fun r _ ↦ ?_
  split_ifs with h
  · exact isGKSMonomialConeFun_proj (r, p)
  · exact isGKSMonomialConeFun_zero

/-- One-dimensional displacement `walkDisp1D · i j` belongs to `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_walkDisp1D {T : ℕ} (i j : ℕ) :
    IsGKSMonomialConeFun (fun φ : Fin T → ℝ ↦ walkDisp1D φ i j) := by
  simp_rw [walkDisp1D_apply]
  refine isGKSMonomialConeFun_sum Finset.univ fun r _ ↦ ?_
  split_ifs with h
  · exact isGKSMonomialConeFun_proj r
  · exact isGKSMonomialConeFun_zero

/-- One-dimensional endpoint `walkEndpoint1D` belongs to `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_walkEndpoint1D {T : ℕ} :
    IsGKSMonomialConeFun (fun φ : Fin T → ℝ ↦ walkEndpoint1D φ) := by
  simp_rw [walkEndpoint1D_apply]
  exact isGKSMonomialConeFun_sum Finset.univ fun r _ ↦ isGKSMonomialConeFun_proj r

/-- Squared `d`-dimensional endpoint `φ ↦ ‖walkEndpoint φ‖ ^ 2` belongs to
`IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_walkEndpoint_norm_sq {T d : ℕ} :
    IsGKSMonomialConeFun (fun φ : Fin T × Fin d → ℝ ↦ ‖walkEndpoint φ‖ ^ 2) := by
  simp_rw [walkEndpoint_norm_sq]
  refine isGKSMonomialConeFun_sum Finset.univ fun p _ ↦ ?_
  exact isGKSMonomialConeFun_pow
    (isGKSMonomialConeFun_sum Finset.univ fun r _ ↦ isGKSMonomialConeFun_proj (r, p)) 2

/-- For `0 ≤ α` and any polynomial pair potential `P : ShortRangeCoeff`,
`shortRangeHamiltonian P α T d` belongs to the monomial GKS cone `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_shortRangeHamiltonian (P : ShortRangeCoeff) {α : ℝ} (hα : 0 ≤ α)
    (T d : ℕ) :
    IsGKSMonomialConeFun (shortRangeHamiltonian P α T d) := by
  rw [show shortRangeHamiltonian P α T d = fun φ ↦ α * ∑ p ∈ timePairs T,
      shortRangePotential P (walkDisp φ p.1 p.2) ((p.2 : ℕ) - (p.1 : ℕ)) from rfl]
  refine isGKSMonomialConeFun_smul hα (isGKSMonomialConeFun_sum (timePairs T) fun p hp ↦ ?_)
  have hlt : (p.1 : ℕ) < (p.2 : ℕ) := Fin.lt_def.mp (mem_timePairs.mp hp)
  have ht : 1 ≤ (p.2 : ℕ) - (p.1 : ℕ) := Nat.le_sub_of_add_le' hlt
  simp_rw [shortRangePotential_apply]
  refine isGKSMonomialConeFun_sum (Finset.Icc 1 (P.deg ((p.2 : ℕ) - (p.1 : ℕ)))) fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
  refine isGKSMonomialConeFun_smul (P.hc_nonneg _ _ ht hi1 hi2) ?_
  refine isGKSMonomialConeFun_pow (isGKSMonomialConeFun_sum Finset.univ fun q_idx _ ↦ ?_) i
  exact isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp_coord p.1 p.2 q_idx) P.q

/-- For `0 ≤ α` and any polynomial pair potential `P : ShortRangeCoeff`,
`shortRangeHamiltonian1D P α T` belongs to `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_shortRangeHamiltonian1D (P : ShortRangeCoeff) {α : ℝ} (hα : 0 ≤ α)
    (T : ℕ) :
    IsGKSMonomialConeFun (shortRangeHamiltonian1D P α T) := by
  rw [show shortRangeHamiltonian1D P α T = fun φ ↦ α * ∑ p ∈ timePairs T,
      shortRangePotential1D P (walkDisp1D φ p.1 p.2) ((p.2 : ℕ) - (p.1 : ℕ)) from rfl]
  refine isGKSMonomialConeFun_smul hα (isGKSMonomialConeFun_sum (timePairs T) fun p hp ↦ ?_)
  have hlt : (p.1 : ℕ) < (p.2 : ℕ) := Fin.lt_def.mp (mem_timePairs.mp hp)
  have ht : 1 ≤ (p.2 : ℕ) - (p.1 : ℕ) := Nat.le_sub_of_add_le' hlt
  simp_rw [shortRangePotential1D_apply]
  refine isGKSMonomialConeFun_sum (Finset.Icc 1 (P.deg ((p.2 : ℕ) - (p.1 : ℕ)))) fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
  exact isGKSMonomialConeFun_smul (P.hc_nonneg _ _ ht hi1 hi2)
    (isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp1D p.1 p.2) (P.q * i))

/-- For `0 ≤ α` and any polynomial pair potential `P : ShortRangeCoeff`,
`nnWalkHamiltonian1D P α T` belongs to `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_nnWalkHamiltonian1D (P : ShortRangeCoeff) {α : ℝ} (hα : 0 ≤ α)
    (T : ℕ) :
    IsGKSMonomialConeFun (nnWalkHamiltonian1D P α T) := by
  rw [show nnWalkHamiltonian1D P α T = fun φ ↦
      α * ∑ p ∈ (timePairs T).filter (fun p ↦ (p.2 : ℕ) - (p.1 : ℕ) = 2),
        shortRangePotential1D P (walkDisp1D φ p.1 p.2) 2 from rfl]
  refine isGKSMonomialConeFun_smul hα (isGKSMonomialConeFun_sum _ fun p _ ↦ ?_)
  simp_rw [shortRangePotential1D_apply]
  refine isGKSMonomialConeFun_sum (Finset.Icc 1 (P.deg 2)) fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
  exact isGKSMonomialConeFun_smul (P.hc_nonneg 2 i (by omega) hi1 hi2)
    (isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp1D p.1 p.2) (P.q * i))

private lemma euclidean_norm_rpow_two_mul {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖z‖ ^ ((2 * k : ℕ) : ℝ) = (∑ p : Fin d, (z p) ^ 2) ^ k := by
  rw [Real.rpow_natCast, pow_mul, euclidean_norm_sq_eq]

/-- For even `γ = 2 * k` and `0 ≤ α`, `longRangeHamiltonian α (2 * k) ξ T d` belongs to
`IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_longRangeHamiltonian_even {α : ℝ} (hα : 0 ≤ α) (k : ℕ) (ξ : ℝ)
    (T d : ℕ) :
    IsGKSMonomialConeFun (longRangeHamiltonian α ((2 * k : ℕ) : ℝ) ξ T d) := by
  have heq : longRangeHamiltonian α ((2 * k : ℕ) : ℝ) ξ T d = fun φ ↦
      α * ∑ p ∈ timePairs T,
        ((((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ)⁻¹ *
          (∑ q_idx : Fin d, (walkDisp φ p.1 p.2 q_idx) ^ 2) ^ k := by
    ext φ
    rw [longRangeHamiltonian_apply]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [euclidean_norm_rpow_two_mul, div_eq_inv_mul]
  rw [heq]
  refine isGKSMonomialConeFun_smul hα (isGKSMonomialConeFun_sum (timePairs T) fun p _ ↦ ?_)
  refine isGKSMonomialConeFun_smul (by positivity) ?_
  refine isGKSMonomialConeFun_pow (isGKSMonomialConeFun_sum Finset.univ fun q_idx _ ↦ ?_) k
  exact isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp_coord p.1 p.2 q_idx) 2

/-- For even `γ = 2 * k` and `0 ≤ α`, `longRangeHamiltonian1D α (2 * k) ξ T` belongs to
`IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_longRangeHamiltonian1D_even {α : ℝ} (hα : 0 ≤ α) (k : ℕ) (ξ : ℝ)
    (T : ℕ) :
    IsGKSMonomialConeFun (longRangeHamiltonian1D α ((2 * k : ℕ) : ℝ) ξ T) := by
  have heq : longRangeHamiltonian1D α ((2 * k : ℕ) : ℝ) ξ T = fun φ ↦
      α * ∑ p ∈ timePairs T,
        ((((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ)⁻¹ *
          (walkDisp1D φ p.1 p.2) ^ (2 * k) := by
    ext φ
    rw [longRangeHamiltonian1D_apply]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.rpow_natCast, (even_two_mul k).pow_abs, div_eq_inv_mul]
  rw [heq]
  refine isGKSMonomialConeFun_smul hα (isGKSMonomialConeFun_sum (timePairs T) fun p _ ↦ ?_)
  exact isGKSMonomialConeFun_smul (by positivity)
    (isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp1D p.1 p.2) (2 * k))

/-- When `ν` is a compactly supported probability measure and `0 ≤ α`, `perturbedWalkMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_perturbedWalkMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : IsCompact ν.support) (P : ShortRangeCoeff) {α : ℝ} (hα : 0 ≤ α) (T d : ℕ) :
    IsProbabilityMeasure (perturbedWalkMeasure ν P α T d) := by
  rw [perturbedWalkMeasure_def]
  exact isProbabilityMeasure_gksTiltMeasure (fun _ ↦ hsupp)
    (isGKSMonomialConeFun_shortRangeHamiltonian P hα T d).isGKSConeFun

/-- When `ν` is a compactly supported probability measure and `0 ≤ α`, `perturbedWalkMeasure1D` is
a probability measure. -/
theorem isProbabilityMeasure_perturbedWalkMeasure1D {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : IsCompact ν.support) (P : ShortRangeCoeff) {α : ℝ} (hα : 0 ≤ α) (T : ℕ) :
    IsProbabilityMeasure (perturbedWalkMeasure1D ν P α T) := by
  rw [perturbedWalkMeasure1D_def]
  exact isProbabilityMeasure_gksTiltMeasure (fun _ ↦ hsupp)
    (isGKSMonomialConeFun_shortRangeHamiltonian1D P hα T).isGKSConeFun

/-- When `ν` is a compactly supported probability measure and `0 ≤ α`, `nnWalkMeasure1D` is a
probability measure. -/
theorem isProbabilityMeasure_nnWalkMeasure1D {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : IsCompact ν.support) (P : ShortRangeCoeff) {α : ℝ} (hα : 0 ≤ α) (T : ℕ) :
    IsProbabilityMeasure (nnWalkMeasure1D ν P α T) := by
  rw [nnWalkMeasure1D_def]
  exact isProbabilityMeasure_gksTiltMeasure (fun _ ↦ hsupp)
    (isGKSMonomialConeFun_nnWalkHamiltonian1D P hα T).isGKSConeFun

/-- When `ν` is a compactly supported probability measure and `0 ≤ α`, `longRangeWalkMeasure` with
even exponent `γ = 2 * k` is a probability measure. -/
theorem isProbabilityMeasure_longRangeWalkMeasure_even {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : IsCompact ν.support) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) (ξ : ℝ) (T d : ℕ) :
    IsProbabilityMeasure (longRangeWalkMeasure ν α ((2 * k : ℕ) : ℝ) ξ T d) := by
  rw [longRangeWalkMeasure_def]
  exact isProbabilityMeasure_gksTiltMeasure (fun _ ↦ hsupp)
    (isGKSMonomialConeFun_longRangeHamiltonian_even hα k ξ T d).isGKSConeFun

/-! ### 5. Correlation Inequalities and Dimension / Measure Reductions -/

/-- **GKS positive correlation for perturbed product random walks**: for any symmetric, compactly
supported step probability measure `ν`, polynomial pair potential `P` with `0 ≤ α`, and GKS cone
observables `f, g` of the step coordinates (`IsGKSConeFun`, whose basic 1D factors are monotone and
nonnegative on `[0, ∞)` and even or odd), `f` and `g` are positively correlated under
`perturbedWalkMeasure ν P α T d`. -/
theorem perturbedWalk_gks_cov {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hsupp : IsCompact ν.support) (P : ShortRangeCoeff) {α : ℝ} (hα : 0 ≤ α) {T d : ℕ}
    {f g : (Fin T × Fin d → ℝ) → ℝ} (hf : IsGKSConeFun f) (hg : IsGKSConeFun g) :
    (∫ φ, f φ ∂perturbedWalkMeasure ν P α T d) *
      (∫ φ, g φ ∂perturbedWalkMeasure ν P α T d) ≤
        ∫ φ, f φ * g φ ∂perturbedWalkMeasure ν P α T d := by
  rw [perturbedWalkMeasure_def]
  exact gksTiltMeasure_expect_mul_ge (fun _ ↦ hsupp)
    (isGKSMonomialConeFun_shortRangeHamiltonian P hα T d).isGKSConeFun hf hg

private lemma isGKSMonomialConeFun_pow_sum_sub_sum_pow {ι : Type*} {d : ℕ}
    {g : Fin d → (ι → ℝ) → ℝ} (hg : ∀ p, IsGKSMonomialConeFun (g p)) :
    ∀ {i : ℕ}, 1 ≤ i →
      IsGKSMonomialConeFun (fun x : ι → ℝ ↦ (∑ p : Fin d, g p x) ^ i - ∑ p : Fin d, g p x ^ i) := by
  intro i hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction m with
  | zero =>
    have hzero : (fun x : ι → ℝ ↦
        (∑ p : Fin d, g p x) ^ (1 + 0) - ∑ p : Fin d, g p x ^ (1 + 0)) = fun _ ↦ 0 := by
      ext x; simp
    rw [hzero]; exact isGKSMonomialConeFun_zero
  | succ m ih =>
    have hsplit : (fun x : ι → ℝ ↦
        (∑ p : Fin d, g p x) ^ (1 + (m + 1)) - ∑ p : Fin d, g p x ^ (1 + (m + 1))) =
        fun x ↦ ((∑ p : Fin d, g p x) ^ (1 + m) - ∑ p : Fin d, g p x ^ (1 + m)) *
            (∑ q : Fin d, g q x) +
          ∑ p : Fin d, ∑ q ∈ Finset.univ.erase p, g p x ^ (1 + m) * g q x := by
      ext x
      have hinner : ∀ p : Fin d,
          g p x ^ (1 + m) * ∑ q : Fin d, g q x =
            g p x ^ (1 + (m + 1)) + ∑ q ∈ Finset.univ.erase p, g p x ^ (1 + m) * g q x := by
        intro p
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← pow_succ,
          show 1 + (m + 1) = (1 + m) + 1 from by omega]
      have hsum : (∑ p : Fin d, g p x ^ (1 + m)) * (∑ q : Fin d, g q x) =
          (∑ p : Fin d, g p x ^ (1 + (m + 1))) +
            ∑ p : Fin d, ∑ q ∈ Finset.univ.erase p, g p x ^ (1 + m) * g q x := by
        rw [Finset.sum_mul, Finset.sum_congr rfl fun p _ ↦ hinner p, Finset.sum_add_distrib]
      rw [show 1 + (m + 1) = (1 + m) + 1 from by omega, pow_succ, sub_mul,
        show (1 + m) + 1 = 1 + (m + 1) from by omega] at *
      linarith
    rw [hsplit]
    refine isGKSMonomialConeFun_add
      (isGKSMonomialConeFun_mul (ih (by omega))
        (isGKSMonomialConeFun_sum Finset.univ fun q _ ↦ hg q))
      (isGKSMonomialConeFun_sum Finset.univ fun p _ ↦
        isGKSMonomialConeFun_sum (Finset.univ.erase p) fun q _ ↦
          isGKSMonomialConeFun_mul (isGKSMonomialConeFun_pow (hg p) (1 + m)) (hg q))

private lemma measurePreserving_curry_steps (T d : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (φ : Fin T × Fin d → ℝ) (p : Fin d) (r : Fin T) ↦ φ (r, p))
      (Measure.pi fun _ : Fin T × Fin d ↦ ν)
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin T ↦ ν) := by
  let f : (Fin T × Fin d → ℝ) → (Fin d → Fin T → ℝ) := fun φ p r ↦ φ (r, p)
  let g : (Fin d → Fin T → ℝ) → (Fin T × Fin d → ℝ) := fun ψ q ↦ ψ q.2 q.1
  have hfm : Measurable f :=
    Measurable.of_eval fun p ↦ Measurable.of_eval fun r ↦ measurable_pi_apply (r, p)
  have hgm : Measurable g :=
    Measurable.of_eval fun q ↦ (measurable_pi_apply q.1).comp (measurable_pi_apply q.2)
  refine ⟨hfm, ?_⟩
  suffices hback : (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin T ↦ ν).map g =
      Measure.pi fun _ : Fin T × Fin d ↦ ν by
    rw [← hback, Measure.map_map hfm hgm, show f ∘ g = id from rfl, Measure.map_id]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hgm (MeasurableSet.univ_pi hs)]
  have hpre : g ⁻¹' Set.univ.pi s =
      Set.univ.pi fun p : Fin d ↦ Set.univ.pi fun r : Fin T ↦ s (r, p) := by
    ext ψ
    simp only [g, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h p r ↦ h (r, p), fun h ⟨r, p⟩ ↦ h p r⟩
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type_right]

private lemma decoupled_coord_sum_expect_eq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : IsCompact ν.support) {T d : ℕ} {H1 F1 : (Fin T → ℝ) → ℝ}
    (hH1 : IsGKSMonomialConeFun H1) (hF1 : IsGKSMonomialConeFun F1) :
    ∫ φ, (∑ p : Fin d, F1 (fun r ↦ φ (r, p)))
        ∂gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν)
          (fun φ ↦ ∑ p : Fin d, H1 (fun r ↦ φ (r, p))) =
      (d : ℝ) * ∫ ψ, F1 ψ ∂gksTiltMeasure (fun _ : Fin T ↦ ν) H1 := by
  let P_flat := Measure.pi (fun _ : Fin T × Fin d ↦ ν)
  let P1 := Measure.pi (fun _ : Fin T ↦ ν)
  let P_cur := Measure.pi (fun _ : Fin d ↦ P1)
  have hmp := measurePreserving_curry_steps T d ν
  have hZ1_int : Integrable (fun ψ ↦ Real.exp (H1 ψ)) P1 :=
    hH1.integrable_exp_of_isCompact_support fun _ ↦ hsupp
  have hZ1_pos : 0 < ∫ ψ, Real.exp (H1 ψ) ∂P1 := integral_exp_pos hZ1_int
  have hF1_exp_int : Integrable (fun ψ ↦ F1 ψ * Real.exp (H1 ψ)) P1 := by
    have hexp_meas : Measurable (fun ψ ↦ F1 ψ * Real.exp (H1 ψ)) :=
      hF1.measurable.mul hH1.measurable.exp
    obtain ⟨R, _, hR_null⟩ := (show ∃ R : ℝ, 0 ≤ R ∧ ν (Set.Icc (-R) R)ᶜ = 0 from by
      obtain ⟨r₀, hr₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hsupp.isBounded
      refine ⟨max r₀ 0, le_max_right _ _, ?_⟩
      refine measure_mono_null (fun y (hy : y ∈ (Set.Icc (-max r₀ 0) (max r₀ 0))ᶜ) ↦ ?_)
        ν.measure_compl_support
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le] at hy
      intro hsy
      have hb := (hr₀ hsy).trans (le_max_left r₀ 0)
      rw [Real.dist_eq, sub_zero] at hb
      exact not_le_of_gt (hy (abs_le.mp hb).1) (abs_le.mp hb).2)
    have hbox : ∀ᵐ ψ ∂P1, ψ ∈ Set.univ.pi (fun _ : Fin T ↦ Set.Icc (-R) R) := by
      rw [ae_iff]
      have hsub : {ψ : Fin T → ℝ | ¬ ψ ∈ Set.univ.pi (fun _ ↦ Set.Icc (-R) R)} ⊆
          ⋃ r : Fin T, Set.univ.pi (fun s ↦ if s = r then (Set.Icc (-R) R)ᶜ else Set.univ) := by
        intro ψ hψ
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hψ
        rcases hψ with ⟨r, hr⟩
        refine Set.mem_iUnion.mpr ⟨r, ?_⟩
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
        intro s; split_ifs with hsr; · subst hsr; exact hr
        · trivial
      refine measure_mono_null hsub (measure_iUnion_null fun r ↦ ?_)
      rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hR_null])
    obtain ⟨CF, hCF⟩ := hF1.bddOn_pi_Icc (fun _ ↦ -R) (fun _ ↦ R)
    obtain ⟨CH, hCH⟩ := hH1.bddOn_pi_Icc (fun _ ↦ -R) (fun _ ↦ R)
    refine Integrable.of_mem_Icc (-(max CF 0 * Real.exp (max CH 0)))
      (max CF 0 * Real.exp (max CH 0)) hexp_meas.aemeasurable ?_
    filter_upwards [hbox] with ψ hψ
    refine abs_le.mp ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((hCF ψ hψ).trans (le_max_left _ _))
      (Real.exp_le_exp.mpr ((le_abs_self _).trans ((hCH ψ hψ).trans (le_max_left _ _))))
      (Real.exp_pos _).le (le_max_right _ _)
  have hden : (∫ φ, Real.exp (∑ p : Fin d, H1 (fun r ↦ φ (r, p))) ∂P_flat) =
      (∫ ψ, Real.exp (H1 ψ) ∂P1) ^ d := by
    have hmap : P_flat.map (fun (φ : Fin T × Fin d → ℝ) (p : Fin d) (r : Fin T) ↦ φ (r, p)) =
        P_cur := hmp.map_eq
    have hg_meas : Measurable
        (fun Ψ : Fin d → Fin T → ℝ ↦ ∏ p : Fin d, Real.exp (H1 (Ψ p))) :=
      Finset.measurable_prod Finset.univ fun p _ ↦
        hH1.measurable.exp.comp (measurable_pi_apply p)
    have h_eq : (∫ φ, Real.exp (∑ p : Fin d, H1 (fun r ↦ φ (r, p))) ∂P_flat) =
        ∫ Ψ, ∏ p : Fin d, Real.exp (H1 (Ψ p)) ∂P_cur := by
      rw [← hmap, integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun φ ↦ by simp [Real.exp_sum])
    rw [h_eq, integral_fintype_prod_eq_prod fun _ ψ ↦ Real.exp (H1 ψ)]
    simp
  have hnum : (∫ φ, (∑ p : Fin d, F1 (fun r ↦ φ (r, p))) *
        Real.exp (∑ p : Fin d, H1 (fun r ↦ φ (r, p))) ∂P_flat) =
      (d : ℝ) * (∫ ψ, F1 ψ * Real.exp (H1 ψ) ∂P1) * (∫ ψ, Real.exp (H1 ψ) ∂P1) ^ (d - 1) := by
    let G_cur : (Fin d → Fin T → ℝ) → ℝ := fun Ψ ↦
      ∑ p : Fin d, ∏ q : Fin d,
        (if q = p then F1 (Ψ q) * Real.exp (H1 (Ψ q)) else Real.exp (H1 (Ψ q)))
    have hmap : P_flat.map (fun (φ : Fin T × Fin d → ℝ) (p : Fin d) (r : Fin T) ↦ φ (r, p)) =
        P_cur := hmp.map_eq
    have hG_meas : Measurable G_cur := by
      refine Finset.measurable_sum Finset.univ fun p _ ↦
        Finset.measurable_prod Finset.univ fun q _ ↦ ?_
      split_ifs
      · exact (hF1.measurable.mul hH1.measurable.exp).comp (measurable_pi_apply q)
      · exact hH1.measurable.exp.comp (measurable_pi_apply q)
    have h_eq : (∫ φ, (∑ p : Fin d, F1 (fun r ↦ φ (r, p))) *
          Real.exp (∑ p : Fin d, H1 (fun r ↦ φ (r, p))) ∂P_flat) =
        ∫ Ψ, G_cur Ψ ∂P_cur := by
      rw [← hmap, integral_map hmp.measurable.aemeasurable hG_meas.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun φ ↦ ?_)
      dsimp only [G_cur]
      rw [Real.exp_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun q ↦ Real.exp (H1 fun r ↦ φ (r, q)))
          (Finset.mem_univ p),
        ← Finset.mul_prod_erase Finset.univ
          (fun q ↦ if q = p then F1 (fun r ↦ φ (r, q)) * Real.exp (H1 fun r ↦ φ (r, q))
            else Real.exp (H1 fun r ↦ φ (r, q)))
          (Finset.mem_univ p)]
      simp only [↓reduceIte]
      have herase : (∏ q ∈ Finset.univ.erase p,
          (if q = p then F1 (fun r ↦ φ (r, q)) * Real.exp (H1 fun r ↦ φ (r, q))
            else Real.exp (H1 fun r ↦ φ (r, q)))) =
          ∏ q ∈ Finset.univ.erase p, Real.exp (H1 fun r ↦ φ (r, q)) :=
        Finset.prod_congr rfl fun q hq ↦ by simp [Finset.ne_of_mem_erase hq]
      rw [herase, mul_assoc]
    rw [h_eq]
    dsimp only [G_cur]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun p _ ↦
      Integrable.fintype_prod (f := fun q ψ ↦
        if q = p then F1 ψ * Real.exp (H1 ψ) else Real.exp (H1 ψ)) fun q ↦ by
        split_ifs; exacts [hF1_exp_int, hZ1_int]]
    have hterm : ∀ p : Fin d,
        (∫ Ψ : Fin d → Fin T → ℝ, ∏ q : Fin d,
            (if q = p then F1 (Ψ q) * Real.exp (H1 (Ψ q)) else Real.exp (H1 (Ψ q))) ∂P_cur) =
          (∫ ψ, F1 ψ * Real.exp (H1 ψ) ∂P1) * (∫ ψ, Real.exp (H1 ψ) ∂P1) ^ (d - 1) := by
      intro p
      rw [integral_fintype_prod_eq_prod fun q ψ ↦
        if q = p then F1 ψ * Real.exp (H1 ψ) else Real.exp (H1 ψ)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      simp only [↓reduceIte]
      congr 1
      have herase : (∏ q ∈ Finset.univ.erase p,
          ∫ ψ, (if q = p then F1 ψ * Real.exp (H1 ψ) else Real.exp (H1 ψ)) ∂P1) =
          ∏ _ ∈ Finset.univ.erase p, ∫ ψ, Real.exp (H1 ψ) ∂P1 :=
        Finset.prod_congr rfl fun q hq ↦ by simp [Finset.ne_of_mem_erase hq]
      rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ p),
        Finset.card_univ, Fintype.card_fin]
    dsimp only [P_cur] at hterm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_assoc]
  rw [integral_gksTiltMeasure, integral_gksTiltMeasure, hnum, hden]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · have hpow : (∫ ψ, Real.exp (H1 ψ) ∂P1) ^ d =
        (∫ ψ, Real.exp (H1 ψ) ∂P1) * (∫ ψ, Real.exp (H1 ψ) ∂P1) ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ, mul_comm]
    rw [hpow]
    have hne1 : (∫ ψ, Real.exp (H1 ψ) ∂P1) ≠ 0 := hZ1_pos.ne'
    have hne2 : (∫ ψ, Real.exp (H1 ψ) ∂P1) ^ (d - 1) ≠ 0 := pow_ne_zero _ hne1
    dsimp only [P1] at hne1 hne2 ⊢
    field_simp

/-- **One-dimensional reduction for short-range product walks**: for any symmetric, compactly
supported single-coordinate step law `ν`, polynomial pair potential `P : ShortRangeCoeff`, and
`0 ≤ α`, the `d`-dimensional mean-square displacement
`∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂perturbedWalkMeasure ν P α T d` dominates `d` times the 1D
mean-square displacement `∫ ψ, (walkEndpoint1D ψ) ^ 2 ∂perturbedWalkMeasure1D ν P α T`. -/
theorem oneDim_suffices {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hsupp : IsCompact ν.support) (P : ShortRangeCoeff) {α : ℝ} (hα : 0 ≤ α) (T d : ℕ) :
    (d : ℝ) * (∫ ψ, (walkEndpoint1D ψ) ^ 2 ∂perturbedWalkMeasure1D ν P α T) ≤
      ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂perturbedWalkMeasure ν P α T d := by
  let H_dec : (Fin T × Fin d → ℝ) → ℝ := fun φ ↦
    ∑ q_idx : Fin d, shortRangeHamiltonian1D P α T (fun r ↦ φ (r, q_idx))
  let e_proj : Fin d → (Fin T ↪ Fin T × Fin d) := fun q_idx ↦
    ⟨fun r ↦ (r, q_idx), fun r₁ r₂ h ↦ (Prod.mk.inj h).1⟩
  have hH1_cone : IsGKSMonomialConeFun (shortRangeHamiltonian1D P α T) :=
    isGKSMonomialConeFun_shortRangeHamiltonian1D P hα T
  have hH_dec_cone : IsGKSMonomialConeFun H_dec := by
    refine isGKSMonomialConeFun_sum Finset.univ fun q_idx _ ↦ ?_
    rcases isGKSMonomialConeFun_iff.mp hH1_cone with ⟨n, w, s, p, hw, hrepr⟩
    refine isGKSMonomialConeFun_iff.mpr ⟨n, w, fun k ↦ (s k).map (e_proj q_idx),
      fun k idx ↦ p k idx.1, hw, fun φ ↦ ?_⟩
    dsimp only
    rw [hrepr (fun r ↦ φ (r, q_idx))]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.prod_map]
      exact congrArg (w k * ·) (Finset.prod_congr rfl fun r _ ↦ rfl)
  have hdiff_cone : IsGKSMonomialConeFun
      (fun φ ↦ shortRangeHamiltonian P α T d φ - H_dec φ) := by
    have hdiff_eq : (fun φ ↦ shortRangeHamiltonian P α T d φ - H_dec φ) = fun φ ↦
        α * ∑ p ∈ timePairs T,
          ∑ i ∈ Finset.Icc 1 (P.deg ((p.2 : ℕ) - (p.1 : ℕ))),
            P.c i ((p.2 : ℕ) - (p.1 : ℕ)) *
              ((∑ q_idx : Fin d, (walkDisp φ p.1 p.2 q_idx) ^ P.q) ^ i -
                ∑ q_idx : Fin d, ((walkDisp φ p.1 p.2 q_idx) ^ P.q) ^ i) := by
      ext φ
      simp only [shortRangeHamiltonian_apply, shortRangePotential_apply, H_dec,
        shortRangeHamiltonian1D_apply, shortRangePotential1D_apply]
      have hswap : (∑ q_idx : Fin d, α * ∑ p ∈ timePairs T,
            ∑ i ∈ Finset.Icc 1 (P.deg ((p.2 : ℕ) - (p.1 : ℕ))),
              P.c i ((p.2 : ℕ) - (p.1 : ℕ)) * (walkDisp1D (fun r ↦ φ (r, q_idx)) p.1 p.2) ^
                (P.q * i)) =
          α * ∑ p ∈ timePairs T,
            ∑ i ∈ Finset.Icc 1 (P.deg ((p.2 : ℕ) - (p.1 : ℕ))),
              P.c i ((p.2 : ℕ) - (p.1 : ℕ)) *
                ∑ q_idx : Fin d, ((walkDisp φ p.1 p.2 q_idx) ^ P.q) ^ i := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun q_idx _ ↦ ?_
        rw [pow_mul, walkDisp_apply, walkDisp1D_apply]
      rw [hswap, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff_eq]
    refine isGKSMonomialConeFun_smul hα (isGKSMonomialConeFun_sum (timePairs T) fun p hp ↦ ?_)
    have hlt : (p.1 : ℕ) < (p.2 : ℕ) := Fin.lt_def.mp (mem_timePairs.mp hp)
    have ht : 1 ≤ (p.2 : ℕ) - (p.1 : ℕ) := Nat.le_sub_of_add_le' hlt
    refine isGKSMonomialConeFun_sum (Finset.Icc 1 (P.deg ((p.2 : ℕ) - (p.1 : ℕ)))) fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    refine isGKSMonomialConeFun_smul (P.hc_nonneg _ _ ht hi1 hi2) ?_
    exact isGKSMonomialConeFun_pow_sum_sub_sum_pow
      (fun q_idx ↦ isGKSMonomialConeFun_pow
        (isGKSMonomialConeFun_walkDisp_coord p.1 p.2 q_idx) P.q) hi1
  have hF1_cone : IsGKSMonomialConeFun (fun ψ : Fin T → ℝ ↦ (walkEndpoint1D ψ) ^ 2) :=
    isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2
  have hmono := gksTiltMeasure_expect_mono (μ := fun _ : Fin T × Fin d ↦ ν)
    (fun _ ↦ hsupp) hH_dec_cone.isGKSConeFun hdiff_cone.isGKSConeFun
    (isGKSMonomialConeFun_walkEndpoint_norm_sq (T := T) (d := d)).isGKSConeFun
  have hdec_eq := decoupled_coord_sum_expect_eq (ν := ν) hsupp hH1_cone hF1_cone (d := d)
  rw [perturbedWalkMeasure_def, perturbedWalkMeasure1D_def]
  calc (d : ℝ) * ∫ ψ, (walkEndpoint1D ψ) ^ 2 ∂gksTiltMeasure (fun _ : Fin T ↦ ν)
          (shortRangeHamiltonian1D P α T)
      = ∫ φ, (∑ q_idx : Fin d, (walkEndpoint1D (fun r ↦ φ (r, q_idx))) ^ 2)
          ∂gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν) H_dec := hdec_eq.symm
    _ = ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν) H_dec := by
        refine integral_congr_ae (ae_of_all _ fun φ ↦ ?_)
        dsimp only
        rw [walkEndpoint_norm_sq]
        simp only [walkEndpoint1D_apply]
    _ ≤ ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν)
          (shortRangeHamiltonian P α T d) := hmono

/-- **One-dimensional reduction for long-range product walks**: for even `γ = 2 * k` and `0 ≤ α`,
the `d`-dimensional long-range mean-square displacement dominates `d` times the 1D long-range
mean-square displacement. -/
theorem oneDim_suffices_longRange {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hsupp : IsCompact ν.support) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) (ξ : ℝ) (T d : ℕ) :
    (d : ℝ) * (∫ ψ, (walkEndpoint1D ψ) ^ 2
        ∂longRangeWalkMeasure1D ν α ((2 * k : ℕ) : ℝ) ξ T) ≤
      ∫ φ, ‖walkEndpoint φ‖ ^ 2
        ∂longRangeWalkMeasure ν α ((2 * k : ℕ) : ℝ) ξ T d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · let c0 : ℝ := α * ∑ p ∈ timePairs T, (1 : ℝ) / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ
    have hH_flat : longRangeHamiltonian α ((2 * 0 : ℕ) : ℝ) ξ T d = fun _ ↦ c0 := by
      ext φ; simp [longRangeHamiltonian_apply, c0]
    have hH_1d : longRangeHamiltonian1D α ((2 * 0 : ℕ) : ℝ) ξ T = fun _ ↦ c0 := by
      ext ψ; simp [longRangeHamiltonian1D_apply, c0]
    have hconst_tilt : ∀ {ι : Type} [Fintype ι] (μ : ι → Measure ℝ)
        [∀ i, IsProbabilityMeasure (μ i)] (F : (ι → ℝ) → ℝ),
        ∫ x, F x ∂gksTiltMeasure μ (fun _ ↦ c0) = ∫ x, F x ∂Measure.pi μ := by
      intro ι _ μ _ F
      rw [integral_gksTiltMeasure]
      simp_rw [mul_comm (F _) (Real.exp c0), integral_const_mul, MeasureTheory.integral_const,
        probReal_univ, one_smul]
      exact mul_div_cancel_left₀ _ (Real.exp_pos c0).ne'
    rw [longRangeWalkMeasure_def, longRangeWalkMeasure1D_def, hH_flat, hH_1d,
      hconst_tilt (fun _ : Fin T ↦ ν) (fun ψ : Fin T → ℝ ↦ (walkEndpoint1D ψ) ^ 2),
      hconst_tilt (fun _ : Fin T × Fin d ↦ ν) (fun φ : Fin T × Fin d → ℝ ↦ ‖walkEndpoint φ‖ ^ 2)]
    have hdec := decoupled_coord_sum_expect_eq (ν := ν) hsupp (T := T) (d := d)
      (H1 := fun _ ↦ 0) (F1 := fun ψ ↦ (walkEndpoint1D ψ) ^ 2)
      isGKSMonomialConeFun_zero (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2)
    have h0_flat : (fun φ : Fin T × Fin d → ℝ ↦ ∑ _ : Fin d, (0 : ℝ)) = fun _ ↦ 0 := by
      ext; simp
    rw [h0_flat] at hdec
    have htilt0_1d : ∫ ψ, (walkEndpoint1D ψ) ^ 2 ∂gksTiltMeasure (fun _ : Fin T ↦ ν) (fun _ ↦ 0) =
        ∫ ψ, (walkEndpoint1D ψ) ^ 2 ∂Measure.pi (fun _ : Fin T ↦ ν) := by
      rw [integral_gksTiltMeasure]; simp
    have htilt0_flat : ∫ φ, (∑ p : Fin d, (walkEndpoint1D fun r ↦ φ (r, p)) ^ 2)
          ∂gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν) (fun _ ↦ 0) =
        ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂Measure.pi (fun _ : Fin T × Fin d ↦ ν) := by
      rw [integral_gksTiltMeasure]
      simp only [Real.exp_zero, mul_one, MeasureTheory.integral_const, probReal_univ, one_smul,
        div_one]
      refine integral_congr_ae (ae_of_all _ fun φ ↦ ?_)
      dsimp only
      rw [walkEndpoint_norm_sq]
      simp only [walkEndpoint1D_apply]
    rw [← htilt0_flat, hdec, htilt0_1d]
  · let H_dec : (Fin T × Fin d → ℝ) → ℝ := fun φ ↦
      ∑ q_idx : Fin d, longRangeHamiltonian1D α ((2 * k : ℕ) : ℝ) ξ T (fun r ↦ φ (r, q_idx))
    let e_proj : Fin d → (Fin T ↪ Fin T × Fin d) := fun q_idx ↦
      ⟨fun r ↦ (r, q_idx), fun r₁ r₂ h ↦ (Prod.mk.inj h).1⟩
    have hH1_cone := isGKSMonomialConeFun_longRangeHamiltonian1D_even hα k ξ T
    have hH_dec_cone : IsGKSMonomialConeFun H_dec := by
      refine isGKSMonomialConeFun_sum Finset.univ fun q_idx _ ↦ ?_
      rcases isGKSMonomialConeFun_iff.mp hH1_cone with ⟨n, w, s, p, hw, hrepr⟩
      refine isGKSMonomialConeFun_iff.mpr ⟨n, w, fun m ↦ (s m).map (e_proj q_idx),
        fun m idx ↦ p m idx.1, hw, fun φ ↦ ?_⟩
      dsimp only
      rw [hrepr (fun r ↦ φ (r, q_idx))]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.prod_map]
        exact congrArg (w m * ·) (Finset.prod_congr rfl fun r _ ↦ rfl)
    have hdiff_cone : IsGKSMonomialConeFun
        (fun φ ↦ longRangeHamiltonian α ((2 * k : ℕ) : ℝ) ξ T d φ - H_dec φ) := by
      have hdiff_eq : (fun φ ↦ longRangeHamiltonian α ((2 * k : ℕ) : ℝ) ξ T d φ - H_dec φ) =
          fun φ ↦ α * ∑ p ∈ timePairs T,
            ((((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ)⁻¹ *
              ((∑ q_idx : Fin d, (walkDisp φ p.1 p.2 q_idx) ^ 2) ^ k -
                ∑ q_idx : Fin d, ((walkDisp φ p.1 p.2 q_idx) ^ 2) ^ k) := by
        ext φ
        simp only [longRangeHamiltonian_apply, H_dec, longRangeHamiltonian1D_apply]
        have h1 : ∀ p ∈ timePairs T,
            ‖walkDisp φ p.1 p.2‖ ^ ((2 * k : ℕ) : ℝ) / (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ =
              ((((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ)⁻¹ *
                (∑ q_idx : Fin d, (walkDisp φ p.1 p.2 q_idx) ^ 2) ^ k := fun p _ ↦ by
          rw [euclidean_norm_rpow_two_mul, div_eq_inv_mul]
        have h2 : (∑ q_idx : Fin d, α * ∑ p ∈ timePairs T,
              |walkDisp1D (fun r ↦ φ (r, q_idx)) p.1 p.2| ^ ((2 * k : ℕ) : ℝ) /
                (((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ) =
            α * ∑ p ∈ timePairs T,
              ((((p.2 : ℕ) - (p.1 : ℕ) : ℕ) : ℝ) ^ ξ)⁻¹ *
                ∑ q_idx : Fin d, ((walkDisp φ p.1 p.2 q_idx) ^ 2) ^ k := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q_idx _ ↦ ?_
          rw [Real.rpow_natCast, (even_two_mul k).pow_abs, pow_mul, walkDisp_apply,
            walkDisp1D_apply, div_eq_inv_mul]
        rw [Finset.sum_congr rfl h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hdiff_eq]
      refine isGKSMonomialConeFun_smul hα (isGKSMonomialConeFun_sum (timePairs T) fun p _ ↦ ?_)
      refine isGKSMonomialConeFun_smul (by positivity) ?_
      exact isGKSMonomialConeFun_pow_sum_sub_sum_pow
        (fun q_idx ↦ isGKSMonomialConeFun_pow
          (isGKSMonomialConeFun_walkDisp_coord p.1 p.2 q_idx) 2) hk_pos
    have hF1_cone : IsGKSMonomialConeFun (fun ψ : Fin T → ℝ ↦ (walkEndpoint1D ψ) ^ 2) :=
      isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2
    have hmono := gksTiltMeasure_expect_mono (μ := fun _ : Fin T × Fin d ↦ ν)
      (fun _ ↦ hsupp) hH_dec_cone.isGKSConeFun hdiff_cone.isGKSConeFun
      (isGKSMonomialConeFun_walkEndpoint_norm_sq (T := T) (d := d)).isGKSConeFun
    have hdec_eq := decoupled_coord_sum_expect_eq (ν := ν) hsupp hH1_cone hF1_cone (d := d)
    rw [longRangeWalkMeasure_def, longRangeWalkMeasure1D_def]
    calc (d : ℝ) * ∫ ψ, (walkEndpoint1D ψ) ^ 2 ∂gksTiltMeasure (fun _ : Fin T ↦ ν)
            (longRangeHamiltonian1D α ((2 * k : ℕ) : ℝ) ξ T)
        = ∫ φ, (∑ q_idx : Fin d, (walkEndpoint1D (fun r ↦ φ (r, q_idx))) ^ 2)
            ∂gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν) H_dec := hdec_eq.symm
      _ = ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν) H_dec := by
          refine integral_congr_ae (ae_of_all _ fun φ ↦ ?_)
          dsimp only
          rw [walkEndpoint_norm_sq]
          simp only [walkEndpoint1D_apply]
      _ ≤ ∫ φ, ‖walkEndpoint φ‖ ^ 2 ∂gksTiltMeasure (fun _ : Fin T × Fin d ↦ ν)
            (longRangeHamiltonian α ((2 * k : ℕ) : ℝ) ξ T d) := hmono

/-- Sum of coordinates `φ_I = ∑_{i ∈ I} φ_i` on a subset `I ⊆ Fin N`. -/
def blockSpinSum {N : ℕ} (I : Finset (Fin N)) (φ : Fin N → ℝ) : ℝ :=
  ∑ i ∈ I, φ i

/-- Unfolding of `blockSpinSum`. -/
@[simp]
theorem blockSpinSum_apply {N : ℕ} (I : Finset (Fin N)) (φ : Fin N → ℝ) :
    blockSpinSum I φ = ∑ i ∈ I, φ i := by
  rw [blockSpinSum]

/-- Subset-indexed interaction Hamiltonian `∑_{I ∈ M} H_I(φ_I)`. -/
def subsetInteractionHamiltonian {N : ℕ} (H : Finset (Fin N) → ℝ → ℝ)
    (M : Finset (Finset (Fin N))) (φ : Fin N → ℝ) : ℝ :=
  ∑ I ∈ M, H I (blockSpinSum I φ)

/-- Unfolding of `subsetInteractionHamiltonian`. -/
@[simp]
theorem subsetInteractionHamiltonian_apply {N : ℕ} (H : Finset (Fin N) → ℝ → ℝ)
    (M : Finset (Finset (Fin N))) (φ : Fin N → ℝ) :
    subsetInteractionHamiltonian H M φ = ∑ I ∈ M, H I (blockSpinSum I φ) := by
  rw [subsetInteractionHamiltonian]

/-- Subset-indexed Gibbs measure
`\mathbb{P}_M(dφ) ∝ \exp(∑_{I ∈ M} H_I(φ_I)) \prod_{i=1}^N ν(dφ_i)`. -/
def subsetInteractionMeasure (ν : Measure ℝ) {N : ℕ} (H : Finset (Fin N) → ℝ → ℝ)
    (M : Finset (Finset (Fin N))) : Measure (Fin N → ℝ) :=
  gksTiltMeasure (fun _ : Fin N ↦ ν) (subsetInteractionHamiltonian H M)

/-- Definitional unfolding of `subsetInteractionMeasure`. -/
theorem subsetInteractionMeasure_def (ν : Measure ℝ) {N : ℕ} (H : Finset (Fin N) → ℝ → ℝ)
    (M : Finset (Finset (Fin N))) :
    subsetInteractionMeasure ν H M =
      gksTiltMeasure (fun _ : Fin N ↦ ν) (subsetInteractionHamiltonian H M) := by
  rw [subsetInteractionMeasure]

/-- A 1D polynomial `h : ℝ → ℝ` with nonnegative coefficients (`h u = ∑_{k < m} w_k u^{d_k}`,
`w_k ≥ 0`) composed with `blockSpinSum I` belongs to `IsGKSMonomialConeFun`. -/
theorem isGKSMonomialConeFun_poly_blockSpinSum {N : ℕ} (I : Finset (Fin N)) {h : ℝ → ℝ}
    (hh : ∃ (m : ℕ) (w : Fin m → ℝ) (deg : Fin m → ℕ),
      (∀ k, 0 ≤ w k) ∧ ∀ u : ℝ, h u = ∑ k, w k * u ^ deg k) :
    IsGKSMonomialConeFun (fun φ : Fin N → ℝ ↦ h (blockSpinSum I φ)) := by
  rcases hh with ⟨m, w, deg, hw, hrepr⟩
  have hsum_cone : IsGKSMonomialConeFun (blockSpinSum I) := by
    rw [show blockSpinSum I = fun φ : Fin N → ℝ ↦ ∑ i ∈ I, φ i from rfl]
    exact isGKSMonomialConeFun_sum I fun i _ ↦ isGKSMonomialConeFun_proj i
  rw [show (fun φ : Fin N → ℝ ↦ h (blockSpinSum I φ)) =
      fun φ ↦ ∑ k : Fin m, w k * (blockSpinSum I φ) ^ deg k from funext fun φ ↦ hrepr _]
  exact isGKSMonomialConeFun_linearComb Finset.univ (fun k _ ↦ hw k)
    fun k _ ↦ isGKSMonomialConeFun_pow hsum_cone (deg k)

/-- **Monotonicity under omitting subset interactions**: for `N` i.i.d. spins with symmetric,
compactly supported law `ν`, nonnegative-coefficient polynomials `H_I` for every `I ⊆ Fin N`,
interaction families `M' ⊆ M`, and any GKS cone observable `f : (Fin N → ℝ) → ℝ`,
`∫ φ, f φ ∂subsetInteractionMeasure ν H M' ≤ ∫ φ, f φ ∂subsetInteractionMeasure ν H M`. -/
theorem omitting_interactions {ν : Measure ℝ} [IsFiniteMeasure ν] [ν.IsNegInvariant]
    (hsupp : IsCompact ν.support) {N : ℕ} {H : Finset (Fin N) → ℝ → ℝ}
    (hH : ∀ I, ∃ (m : ℕ) (w : Fin m → ℝ) (deg : Fin m → ℕ),
      (∀ k, 0 ≤ w k) ∧ ∀ u : ℝ, H I u = ∑ k, w k * u ^ deg k)
    {M' M : Finset (Finset (Fin N))} (hsub : M' ⊆ M)
    {f : (Fin N → ℝ) → ℝ} (hf : IsGKSConeFun f) :
    ∫ φ, f φ ∂subsetInteractionMeasure ν H M' ≤
      ∫ φ, f φ ∂subsetInteractionMeasure ν H M := by
  rw [subsetInteractionMeasure_def, subsetInteractionMeasure_def]
  have hM'_cone : IsGKSConeFun (subsetInteractionHamiltonian H M') :=
    (isGKSMonomialConeFun_sum M' fun I _ ↦
      isGKSMonomialConeFun_poly_blockSpinSum I (hH I)).isGKSConeFun
  have hdiff_cone : IsGKSConeFun
      (fun φ ↦ subsetInteractionHamiltonian H M φ - subsetInteractionHamiltonian H M' φ) := by
    have hdiff_eq : (fun φ ↦
        subsetInteractionHamiltonian H M φ - subsetInteractionHamiltonian H M' φ) =
        fun φ ↦ ∑ I ∈ M \ M', H I (blockSpinSum I φ) := by
      ext φ
      simp only [subsetInteractionHamiltonian_apply]
      rw [← Finset.sum_sdiff hsub]
      ring
    rw [hdiff_eq]
    exact (isGKSMonomialConeFun_sum (M \ M') fun I _ ↦
      isGKSMonomialConeFun_poly_blockSpinSum I (hH I)).isGKSConeFun
  exact gksTiltMeasure_expect_mono (fun _ ↦ hsupp) hM'_cone hdiff_cone hf

/-- **Monotonicity under restricting to lag-`2` interactions**: omitting all pair interactions
with temporal lag `j - i ≠ 2` decreases the expectation of every GKS cone observable
`f : (Fin T → ℝ) → ℝ` from `perturbedWalkMeasure1D` to `nnWalkMeasure1D`. -/
theorem perturbedWalk_ge_nnWalk1D {ν : Measure ℝ} [IsFiniteMeasure ν] [ν.IsNegInvariant]
    (hsupp : IsCompact ν.support) (P : ShortRangeCoeff) {α : ℝ} (hα : 0 ≤ α) {T : ℕ}
    {f : (Fin T → ℝ) → ℝ} (hf : IsGKSConeFun f) :
    ∫ φ, f φ ∂nnWalkMeasure1D ν P α T ≤
      ∫ φ, f φ ∂perturbedWalkMeasure1D ν P α T := by
  rw [nnWalkMeasure1D_def, perturbedWalkMeasure1D_def]
  refine gksTiltMeasure_expect_mono (fun _ ↦ hsupp)
    (isGKSMonomialConeFun_nnWalkHamiltonian1D P hα T).isGKSConeFun ?_ hf
  have hdiff : (fun φ ↦ shortRangeHamiltonian1D P α T φ - nnWalkHamiltonian1D P α T φ) =
      fun φ ↦ α * ∑ p ∈ (timePairs T).filter (fun p ↦ (p.2 : ℕ) - (p.1 : ℕ) ≠ 2),
        shortRangePotential1D P (walkDisp1D φ p.1 p.2) ((p.2 : ℕ) - (p.1 : ℕ)) := by
    ext φ
    simp only [shortRangeHamiltonian1D_apply, nnWalkHamiltonian1D_apply]
    have hpart := Finset.filter_union_filter_not_eq (fun p : Fin (T + 1) × Fin (T + 1) ↦
      (p.2 : ℕ) - (p.1 : ℕ) = 2) (timePairs T)
    have hdisj := Finset.disjoint_filter_filter_not (timePairs T) (timePairs T)
      (fun p : Fin (T + 1) × Fin (T + 1) ↦ (p.2 : ℕ) - (p.1 : ℕ) = 2)
    nth_rw 1 [← hpart]
    rw [Finset.sum_union hdisj]
    have heq2 : (∑ p ∈ (timePairs T).filter (fun p ↦ (p.2 : ℕ) - (p.1 : ℕ) = 2),
          shortRangePotential1D P (walkDisp1D φ p.1 p.2) ((p.2 : ℕ) - (p.1 : ℕ))) =
        ∑ p ∈ (timePairs T).filter (fun p ↦ (p.2 : ℕ) - (p.1 : ℕ) = 2),
          shortRangePotential1D P (walkDisp1D φ p.1 p.2) 2 :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [heq2]; ring
  rw [hdiff]
  refine (isGKSMonomialConeFun_smul hα (isGKSMonomialConeFun_sum _ fun p hp ↦ ?_)).isGKSConeFun
  have hlt : (p.1 : ℕ) < (p.2 : ℕ) :=
    Fin.lt_def.mp (mem_timePairs.mp (Finset.mem_filter.mp hp).1)
  have ht : 1 ≤ (p.2 : ℕ) - (p.1 : ℕ) := Nat.le_sub_of_add_le' hlt
  simp_rw [shortRangePotential1D_apply]
  refine isGKSMonomialConeFun_sum (Finset.Icc 1 (P.deg ((p.2 : ℕ) - (p.1 : ℕ)))) fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
  exact isGKSMonomialConeFun_smul (P.hc_nonneg _ _ ht hi1 hi2)
    (isGKSMonomialConeFun_pow (isGKSMonomialConeFun_walkDisp1D p.1 p.2) (P.q * i))

/-- **Wells' inequality for self-repelling random walks**: for every symmetric, compactly
supported single-site step probability measure `ν ≠ Measure.dirac 0`, there exists a scale
`a > 0` (depending only on `ν`) such that uniformly in `T`, `P`, and `α ≥ 0`, the 1D mean-square
displacement under `perturbedWalkMeasure1D ν P α T` dominates that under
`perturbedWalkMeasure1D (scaledRademacherMeasure a) P α T`. -/
theorem wells_inequality_perturbedWalk {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [ν.IsNegInvariant] (hsupp : IsCompact ν.support) (hne : ν ≠ Measure.dirac 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ (P : ShortRangeCoeff) {α : ℝ}, 0 ≤ α → ∀ T : ℕ,
      ∫ ψ, (walkEndpoint1D ψ) ^ 2 ∂perturbedWalkMeasure1D (scaledRademacherMeasure a) P α T ≤
        ∫ φ, (walkEndpoint1D φ) ^ 2 ∂perturbedWalkMeasure1D ν P α T := by
  obtain ⟨a, ha, hwells⟩ := wells_gksTiltMeasure_ge hsupp hne
  refine ⟨a, ha, fun P {α} hα T ↦ ?_⟩
  rw [perturbedWalkMeasure1D_def, perturbedWalkMeasure1D_def]
  exact hwells (isGKSMonomialConeFun_shortRangeHamiltonian1D P hα T)
    (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2)

/-- **Wells' inequality for long-range self-repelling walks**: for every symmetric, compactly
supported `ν ≠ Measure.dirac 0`, there exists `a > 0` such that uniformly in `k, ξ, T`, and
`α ≥ 0`, the 1D long-range mean-square displacement under `ν` dominates that under
`scaledRademacherMeasure a`. -/
theorem wells_inequality_longRangeWalk {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [ν.IsNegInvariant] (hsupp : IsCompact ν.support) (hne : ν ≠ Measure.dirac 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ {α : ℝ}, 0 ≤ α → ∀ (k : ℕ) (ξ : ℝ) (T : ℕ),
      ∫ ψ, (walkEndpoint1D ψ) ^ 2
          ∂longRangeWalkMeasure1D (scaledRademacherMeasure a) α ((2 * k : ℕ) : ℝ) ξ T ≤
        ∫ φ, (walkEndpoint1D φ) ^ 2
          ∂longRangeWalkMeasure1D ν α ((2 * k : ℕ) : ℝ) ξ T := by
  obtain ⟨a, ha, hwells⟩ := wells_gksTiltMeasure_ge hsupp hne
  refine ⟨a, ha, fun {α} hα k ξ T ↦ ?_⟩
  rw [longRangeWalkMeasure1D_def, longRangeWalkMeasure1D_def]
  exact hwells (isGKSMonomialConeFun_longRangeHamiltonian1D_even hα k ξ T)
    (isGKSMonomialConeFun_pow isGKSMonomialConeFun_walkEndpoint1D 2)

end Papers.arxiv_2602_14497
