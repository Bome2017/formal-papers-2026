module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Hudoba de Badyn, Tyler Summers,
   "Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes", arXiv:2602.03763 (v1),
   https://arxiv.org/abs/2602.03763, DOI: https://doi.org/10.1109/CDC57313.2025.11312795.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2602_03763.SpectralHodge

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous-Time Weighted Hodge Laplacian Flows and Flow Decomposition

Formalization of Section IV.A (and the weighted consensus equivalence in Section II.C) of
Hudoba de Badyn and Summers (2026), *Optimizing Weighted Hodge Laplacian Flows on Simplicial
Complexes* (`arXiv:2602.03763v1`).

## Main declarations

- `Papers.arxiv_2602_03763.hodgeFlowMatrix`, `hodgeFlow`, `hodgeFlow_zero`: matrix exponential
  propagator `exp(-t L_k)` and solution `x^k(t) = exp(-t L_k) x_0`.
- `Papers.arxiv_2602_03763.hasDerivAt_hodgeFlow`, `eq_hodgeFlow_of_hasDerivAt`: existence and
  uniqueness for the continuous-time Hodge Laplacian flow `ẋ^k(t) = -L_k x^k(t)`.
- `Papers.arxiv_2602_03763.weightedConsensus_iff_hodgeFlow_zero`: equivalence of the degree-`0`
  flow `ẋ^0 = -L_0 x^0` with weighted graph consensus `W_0 ẋ^0 = -B_1 W_1 B_1^T x^0`
  (Section II.C.1, equations for `x^0`).
- `Papers.arxiv_2602_03763.hodgeFlow_harmonic`, `hodgeFlowMatrix_mul_coboundary`,
  `hodgeFlowMatrix_mul_weightedBoundary`, `hodgeFlow_decomposition_succ`: **Corollary 7**
  (Hodge Laplacian Flow Decomposition, repaired signs and operators), showing that harmonic
  components are stationary while down- and up-components decouple into `L_{k-1}^u`- and
  `L_{k+1}^d`-driven flows.
- `Papers.arxiv_2602_03763.hasDerivAt_weightedNormSq_hodgeFlow`,
  `weightedNormSq_hodgeFlow_antitone`: monotonic dissipation of weighted energy `‖x(t)‖_{W_k}^2`.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped BigOperators

namespace Papers.arxiv_2602_03763

universe u

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Matrix exponential propagator `exp((-t) • L_k)` for the `k`-th weighted Hodge Laplacian flow
(Section IV.A, `Hodgeflows`). -/
def hodgeFlowMatrix (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) (t : ℝ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  exp ((-t) • hodgeLaplacianMatrix K w k)

/-- Definitional formula for `hodgeFlowMatrix`. -/
theorem hodgeFlowMatrix_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) (t : ℝ) :
    hodgeFlowMatrix K w k t = exp ((-t) • hodgeLaplacianMatrix K w k) := rfl

/-- At `t = 0`, the flow propagator is the identity matrix. -/
@[simp, grind =]
theorem hodgeFlowMatrix_zero (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) :
    hodgeFlowMatrix K w k 0 = 1 := by
  simp [hodgeFlowMatrix_def]

/-- Semigroup property of the flow propagator: `exp(-(s + t) L_k) = exp(-s L_k) * exp(-t L_k)`. -/
theorem hodgeFlowMatrix_add (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ) (s t : ℝ) :
    hodgeFlowMatrix K w k (s + t) =
      hodgeFlowMatrix K w k s * hodgeFlowMatrix K w k t := by
  rw [hodgeFlowMatrix_def, hodgeFlowMatrix_def, hodgeFlowMatrix_def, neg_add, add_smul]
  exact Matrix.exp_add_of_commute _ _
    (Commute.smul_left (Commute.smul_right (Commute.refl _) _) _)

/-- Solution `x^k(t) = exp(-t L_k) x_0` of the weighted Hodge Laplacian flow `ẋ^k = -L_k x^k`. -/
def hodgeFlow (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (x₀ : K.RealizationCell k → ℝ) (t : ℝ) : K.RealizationCell k → ℝ :=
  hodgeFlowMatrix K w k t *ᵥ x₀

/-- Definitional formula for `hodgeFlow`. -/
theorem hodgeFlow_def (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (x₀ : K.RealizationCell k → ℝ) (t : ℝ) :
    hodgeFlow K w k x₀ t = hodgeFlowMatrix K w k t *ᵥ x₀ := rfl

/-- Initial condition: `hodgeFlow K w k x₀ 0 = x₀`. -/
@[simp, grind =]
theorem hodgeFlow_zero (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (x₀ : K.RealizationCell k → ℝ) :
    hodgeFlow K w k x₀ 0 = x₀ := by
  simp [hodgeFlow_def]

private lemma hasDerivAt_exp_neg_smul_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (x₀ : m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp ((-s) • A) *ᵥ x₀) (-(A *ᵥ (exp ((-t) • A) *ᵥ x₀))) t := by
  rw [hasDerivAt_pi]
  intro i
  open scoped Matrix.Norms.Operator in
  exact (by
    have h1 : HasDerivAt (fun u : ℝ ↦ exp (u • A)) (A * exp ((-t) • A)) (-t) :=
      hasDerivAt_exp_smul_const' A (-t)
    have h2 : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) t := (hasDerivAt_id t).neg
    have hE := h1.scomp t h2
    let Lc : Matrix m m ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (M *ᵥ x₀) i
          map_add' := fun M N ↦ by simp [Matrix.add_mulVec]
          map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec] }
    have h := Lc.hasFDerivAt.comp_hasDerivAt t hE
    convert h using 1
    · funext s
      simp [Lc, Function.comp_def]
    · simp only [neg_smul, one_smul]
      change -((A *ᵥ (exp (-(t • A)) *ᵥ x₀)) i) = ((-(A * exp (-(t • A)))) *ᵥ x₀) i
      simp [Matrix.neg_mulVec, Matrix.mulVec_mulVec])

/-- The weighted Hodge Laplacian flow `x^k(t) = exp(-t L_k) x_0` solves `ẋ^k(t) = -L_k x^k(t)`
for every `t : ℝ` (Section IV.A, `Hodgeflows`). -/
theorem hasDerivAt_hodgeFlow (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (x₀ : K.RealizationCell k → ℝ) (t : ℝ) :
    HasDerivAt (hodgeFlow K w k x₀)
      (-(hodgeLaplacianMatrix K w k *ᵥ hodgeFlow K w k x₀ t)) t := by
  exact hasDerivAt_exp_neg_smul_mulVec (hodgeLaplacianMatrix K w k) x₀ t

/-- Uniqueness of solutions to the weighted Hodge Laplacian flow `ẋ^k(t) = -L_k x^k(t)` with
initial state `x(0) = x₀`. -/
theorem eq_hodgeFlow_of_hasDerivAt (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (x : ℝ → K.RealizationCell k → ℝ) (x₀ : K.RealizationCell k → ℝ)
    (h0 : x 0 = x₀)
    (hderiv : ∀ t : ℝ, HasDerivAt x (-(hodgeLaplacianMatrix K w k *ᵥ x t)) t) (t : ℝ) :
    x t = hodgeFlow K w k x₀ t := by
  let A := hodgeLaplacianMatrix K w k
  let y : ℝ → K.RealizationCell k → ℝ := fun s ↦ exp (s • A) *ᵥ x s
  have hy_deriv : ∀ s : ℝ, HasDerivAt y 0 s := by
    intro s
    open scoped Matrix.Norms.Operator in
    let B : Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ →L[ℝ]
        (K.RealizationCell k → ℝ) →L[ℝ] (K.RealizationCell k → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
          map_add' := fun M N ↦ by ext v i; simp
          map_smul' := fun r M ↦ by ext v i; simp }
    open scoped Matrix.Norms.Operator in
    have hE : HasDerivAt (fun u : ℝ ↦ exp (u • A)) (exp (s • A) * A) s :=
      hasDerivAt_exp_smul_const A s
    open scoped Matrix.Norms.Operator in
    have hBE : HasDerivAt (fun u : ℝ ↦ B (exp (u • A))) (B (exp (s • A) * A)) s :=
      B.hasFDerivAt.comp_hasDerivAt s hE
    have hprod := hBE.clm_apply (hderiv s)
    have hzero :
        ((exp (s • A) * A) *ᵥ x s) + (exp (s • A) *ᵥ -(A *ᵥ x s)) = 0 := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, add_neg_cancel]
    have hprod' :
        HasDerivAt y (((exp (s • A) * A) *ᵥ x s) + (exp (s • A) *ᵥ -(A *ᵥ x s))) s := by
      simpa [y, B] using hprod
    rwa [hzero] at hprod'
  have hy_const : y t = y 0 := is_const_of_deriv_eq_zero (fun s ↦ (hy_deriv s).differentiableAt)
    (fun s ↦ (hy_deriv s).deriv) t 0
  have hy0 : y 0 = x₀ := by simp [y, h0]
  rw [hy0] at hy_const
  calc
    x t = (exp ((-t) • A) * exp (t • A)) *ᵥ x t := by
      rw [← Matrix.exp_add_of_commute _ _
        (Commute.smul_left (Commute.smul_right (Commute.refl _) _) _),
        ← add_smul, neg_add_cancel, zero_smul, exp_zero, Matrix.one_mulVec]
    _ = exp ((-t) • A) *ᵥ y t := by rw [← Matrix.mulVec_mulVec]
    _ = hodgeFlow K w k x₀ t := by rw [hy_const, hodgeFlow_def, hodgeFlowMatrix_def]

/-- Weighted graph consensus equivalence (Section II.C.1, equations for `x^0`):
`ẋ^0(t) = -L_0 x^0(t)` holds if and only if `W_0 ẋ^0(t) = -B_1 W_1 B_1^T x^0(t)`. -/
theorem weightedConsensus_iff_hodgeFlow_zero {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w)
    (x : ℝ → K.RealizationCell 0 → ℝ) (t : ℝ) :
    HasDerivAt x (-(hodgeLaplacianMatrix K w 0 *ᵥ x t)) t ↔
      HasDerivAt (fun s ↦ weightMatrix K w 0 *ᵥ x s)
        (-((incidenceMatrix K 0 * weightMatrix K w 1 * (incidenceMatrix K 0)ᵀ) *ᵥ x t)) t := by
  let W : (K.RealizationCell 0 → ℝ) →L[ℝ] (K.RealizationCell 0 → ℝ) :=
    (weightMatrix K w 0).mulVecLin.toContinuousLinearMap
  let Winv : (K.RealizationCell 0 → ℝ) →L[ℝ] (K.RealizationCell 0 → ℝ) :=
    (invWeightMatrix K w 0).mulVecLin.toContinuousLinearMap
  constructor
  · intro hx
    have h := W.hasFDerivAt.comp_hasDerivAt t hx
    have hval :
        W (-(hodgeLaplacianMatrix K w 0 *ᵥ x t)) =
          -((incidenceMatrix K 0 * weightMatrix K w 1 * (incidenceMatrix K 0)ᵀ) *ᵥ x t) := by
      dsimp [W]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hodgeLaplacianMatrix_zero]
      congr 2
      simp only [← Matrix.mul_assoc, weightMatrix_mul_invWeightMatrix K hw 0, Matrix.one_mul]
    simpa [Function.comp_def, W, hval] using h
  · intro hWx
    have h := Winv.hasFDerivAt.comp_hasDerivAt t hWx
    have hcomp : (fun s ↦ Winv (weightMatrix K w 0 *ᵥ x s)) = x := by
      ext s c
      dsimp [Winv]
      rw [Matrix.mulVec_mulVec, invWeightMatrix_mul_weightMatrix K hw 0, Matrix.one_mulVec]
    have hval :
        Winv (-((incidenceMatrix K 0 * weightMatrix K w 1 * (incidenceMatrix K 0)ᵀ) *ᵥ x t)) =
          -(hodgeLaplacianMatrix K w 0 *ᵥ x t) := by
      dsimp [Winv]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hodgeLaplacianMatrix_zero]
      congr 2
      simp only [Matrix.mul_assoc]
    simpa [Function.comp_def, hcomp, hval] using h

private lemma exp_intertwine {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (P : Matrix m n ℝ)
    (h : A * P = P * B) :
    exp A * P = P * exp B := by
  have hpow : ∀ k : ℕ, A ^ k * P = P * B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        A ^ (k + 1) * P = A ^ k * (A * P) := by rw [pow_succ, Matrix.mul_assoc]
        _ = A ^ k * (P * B) := by rw [h]
        _ = (A ^ k * P) * B := by rw [Matrix.mul_assoc]
        _ = (P * B ^ k) * B := by rw [ih]
        _ = P * B ^ (k + 1) := by rw [Matrix.mul_assoc, ← pow_succ]
  rw [exp_eq_tsum (𝕂 := ℝ), exp_eq_tsum (𝕂 := ℝ)]
  open scoped Matrix.Norms.Operator in
  have hsA : Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • A ^ k) :=
    expSeries_summable' A
  open scoped Matrix.Norms.Operator in
  have hsB : Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • B ^ k) :=
    expSeries_summable' B
  let Lleft : Matrix m m ℝ →L[ℝ] Matrix m n ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M * P
        map_add' := fun M N ↦ Matrix.add_mul M N P
        map_smul' := fun r M ↦ Matrix.smul_mul r M P }
  let Lright : Matrix n n ℝ →L[ℝ] Matrix m n ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun N ↦ P * N
        map_add' := fun M N ↦ Matrix.mul_add P M N
        map_smul' := fun r M ↦ Matrix.mul_smul P r M }
  change Lleft (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • A ^ k) =
    Lright (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • B ^ k)
  rw [Lleft.map_tsum hsA, Lright.map_tsum hsB]
  congr 1
  ext k i j
  change (((k.factorial : ℝ)⁻¹ • A ^ k) * P) i j = (P * ((k.factorial : ℝ)⁻¹ • B ^ k)) i j
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow k]

/-- Harmonic modes are invariant under the weighted Hodge Laplacian flow:
if `L_k x_H = 0`, then `x_H(t) = x_H` for all `t`. -/
theorem hodgeFlow_harmonic (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    {x_H : K.RealizationCell k → ℝ} (hh : hodgeLaplacianMatrix K w k *ᵥ x_H = 0) (t : ℝ) :
    hodgeFlow K w k x_H t = x_H := by
  symm
  refine eq_hodgeFlow_of_hasDerivAt K w k (fun _ ↦ x_H) x_H rfl (fun s ↦ ?_) t
  rw [hh, neg_zero]
  exact hasDerivAt_const s x_H

/-- Intertwining of the Hodge flow with the coboundary operator:
`exp(-t L_{n+1}) B_{n+1}^T = B_{n+1}^T exp(-t L_n^u)`. -/
theorem hodgeFlowMatrix_mul_coboundary (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (n : ℕ) (t : ℝ) :
    hodgeFlowMatrix K w (n + 1) t * coboundaryMatrix K n =
      coboundaryMatrix K n * exp ((-t) • upLaplacian K w n) := by
  rw [hodgeFlowMatrix_def]
  apply exp_intertwine
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [hodgeLaplacianMatrix_def, Matrix.add_mul, upLaplacian_def, downLaplacian_succ_def,
    Matrix.mul_assoc, coboundaryMatrix_succ_mul, Matrix.mul_zero, zero_add,
    Matrix.mul_assoc, ← upLaplacian_def]

/-- Intertwining of the Hodge flow with the weighted boundary operator:
`exp(-t L_k) ∂_{k+1} = ∂_{k+1} exp(-t L_{k+1}^d)`. -/
theorem hodgeFlowMatrix_mul_weightedBoundary {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (t : ℝ) :
    hodgeFlowMatrix K w k t * weightedBoundaryMatrix K w k =
      weightedBoundaryMatrix K w k * exp ((-t) • downLaplacian K w (k + 1)) := by
  rw [hodgeFlowMatrix_def]
  apply exp_intertwine
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  cases k with
  | zero =>
    rw [hodgeLaplacianMatrix_def, downLaplacian_zero, add_zero, upLaplacian_def,
      downLaplacian_succ_def, Matrix.mul_assoc]
  | succ n =>
    rw [hodgeLaplacianMatrix_def, Matrix.add_mul, upLaplacian_def, downLaplacian_succ_def,
      Matrix.mul_assoc (coboundaryMatrix K n), weightedBoundaryMatrix_mul_succ K hw n,
      Matrix.mul_zero, add_zero, Matrix.mul_assoc, ← downLaplacian_succ_def]

/-- **Corollary 7** (Hodge Laplacian Flow Decomposition, repaired signs and operators):
given an initial Hodge decomposition `x_0 = B_{n+1}^T α_0 + x_H + ∂_{n+2} β_0` with
`L_{n+1} x_H = 0`, the decoupled potential flows `α(t) = exp(-t L_n^u) α_0` and
`β(t) = exp(-t L_{n+2}^d) β_0` satisfy:
1. `x(t) = B_{n+1}^T α(t) + x_H + ∂_{n+2} β(t)` for all `t`,
2. `ẋ(t) = -L_{n+1}^d (B_{n+1}^T α(t)) - L_{n+1}^u (∂_{n+2} β(t))`,
3. `ẋ(t) = -B_{n+1}^T (L_n^u α(t)) - ∂_{n+2} (L_{n+2}^d β(t))`. -/
theorem hodgeFlow_decomposition_succ {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (α₀ : K.RealizationCell n → ℝ) (x_H : K.RealizationCell (n + 1) → ℝ)
    (β₀ : K.RealizationCell (n + 2) → ℝ)
    (hh : hodgeLaplacianMatrix K w (n + 1) *ᵥ x_H = 0) :
    let x₀ := coboundaryMatrix K n *ᵥ α₀ + x_H + weightedBoundaryMatrix K w (n + 1) *ᵥ β₀
    let α : ℝ → K.RealizationCell n → ℝ := fun t ↦ exp ((-t) • upLaplacian K w n) *ᵥ α₀
    let β : ℝ → K.RealizationCell (n + 2) → ℝ :=
      fun t ↦ exp ((-t) • downLaplacian K w (n + 2)) *ᵥ β₀
    (∀ t : ℝ,
      hodgeFlow K w (n + 1) x₀ t =
        coboundaryMatrix K n *ᵥ α t + x_H + weightedBoundaryMatrix K w (n + 1) *ᵥ β t) ∧
    (∀ t : ℝ,
      HasDerivAt (hodgeFlow K w (n + 1) x₀)
        (-(downLaplacian K w (n + 1) *ᵥ (coboundaryMatrix K n *ᵥ α t)) -
          upLaplacian K w (n + 1) *ᵥ (weightedBoundaryMatrix K w (n + 1) *ᵥ β t)) t) ∧
    (∀ t : ℝ,
      HasDerivAt (hodgeFlow K w (n + 1) x₀)
        (-(coboundaryMatrix K n *ᵥ (upLaplacian K w n *ᵥ α t)) -
          weightedBoundaryMatrix K w (n + 1) *ᵥ (downLaplacian K w (n + 2) *ᵥ β t)) t) := by
  intro x₀ α β
  have h1 : ∀ t : ℝ,
      hodgeFlow K w (n + 1) x₀ t =
        coboundaryMatrix K n *ᵥ α t + x_H + weightedBoundaryMatrix K w (n + 1) *ᵥ β t := by
    intro t
    have hH : hodgeFlowMatrix K w (n + 1) t *ᵥ x_H = x_H :=
      hodgeFlow_harmonic K w (n + 1) hh t
    dsimp [x₀, α, β]
    rw [hodgeFlow_def, Matrix.mulVec_add, Matrix.mulVec_add, hH,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hodgeFlowMatrix_mul_coboundary K w n t,
      hodgeFlowMatrix_mul_weightedBoundary K hw (n + 1) t,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h2 : ∀ t : ℝ,
      HasDerivAt (hodgeFlow K w (n + 1) x₀)
        (-(downLaplacian K w (n + 1) *ᵥ (coboundaryMatrix K n *ᵥ α t)) -
          upLaplacian K w (n + 1) *ᵥ (weightedBoundaryMatrix K w (n + 1) *ᵥ β t)) t := by
    intro t
    have hd := hasDerivAt_hodgeFlow K w (n + 1) x₀ t
    rw [h1 t] at hd
    have hL :
        hodgeLaplacianMatrix K w (n + 1) *ᵥ
            (coboundaryMatrix K n *ᵥ α t + x_H + weightedBoundaryMatrix K w (n + 1) *ᵥ β t) =
          downLaplacian K w (n + 1) *ᵥ (coboundaryMatrix K n *ᵥ α t) +
            upLaplacian K w (n + 1) *ᵥ (weightedBoundaryMatrix K w (n + 1) *ᵥ β t) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hh, add_zero]
      have hcb_up : upLaplacian K w (n + 1) *ᵥ (coboundaryMatrix K n *ᵥ α t) = 0 := by
        rw [upLaplacian_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, coboundaryMatrix_succ_mul,
          Matrix.mul_zero, Matrix.zero_mulVec]
      have hbd_dn : downLaplacian K w (n + 1) *ᵥ
          (weightedBoundaryMatrix K w (n + 1) *ᵥ β t) = 0 := by
        rw [downLaplacian_succ_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          weightedBoundaryMatrix_mul_succ K hw n, Matrix.mul_zero, Matrix.zero_mulVec]
      rw [hodgeLaplacianMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, hcb_up, hbd_dn,
        zero_add, add_zero]
    rw [hL, neg_add, ← sub_eq_add_neg] at hd
    exact hd
  refine ⟨h1, h2, fun t ↦ ?_⟩
  have h3 := h2 t
  have hdn :
      downLaplacian K w (n + 1) *ᵥ (coboundaryMatrix K n *ᵥ α t) =
        coboundaryMatrix K n *ᵥ (upLaplacian K w n *ᵥ α t) := by
    calc
      downLaplacian K w (n + 1) *ᵥ (coboundaryMatrix K n *ᵥ α t)
        = (downLaplacian K w (n + 1) * coboundaryMatrix K n) *ᵥ α t := by
            rw [Matrix.mulVec_mulVec]
      _ = (coboundaryMatrix K n * upLaplacian K w n) *ᵥ α t := by
            rw [downLaplacian_succ_def, upLaplacian_def, Matrix.mul_assoc]
      _ = coboundaryMatrix K n *ᵥ (upLaplacian K w n *ᵥ α t) := by
            rw [← Matrix.mulVec_mulVec]
  have hup :
      upLaplacian K w (n + 1) *ᵥ (weightedBoundaryMatrix K w (n + 1) *ᵥ β t) =
        weightedBoundaryMatrix K w (n + 1) *ᵥ (downLaplacian K w (n + 2) *ᵥ β t) := by
    calc
      upLaplacian K w (n + 1) *ᵥ (weightedBoundaryMatrix K w (n + 1) *ᵥ β t)
        = (upLaplacian K w (n + 1) * weightedBoundaryMatrix K w (n + 1)) *ᵥ β t := by
            rw [Matrix.mulVec_mulVec]
      _ = (weightedBoundaryMatrix K w (n + 1) * downLaplacian K w (n + 2)) *ᵥ β t := by
            rw [upLaplacian_def, downLaplacian_succ_def, Matrix.mul_assoc]
      _ = weightedBoundaryMatrix K w (n + 1) *ᵥ (downLaplacian K w (n + 2) *ᵥ β t) := by
            rw [← Matrix.mulVec_mulVec]
  rw [hdn, hup] at h3
  exact h3

/-- Derivative of the weighted energy along a Hodge Laplacian flow:
`d/dt ‖x(t)‖_{W_k}^2 = -2 (L_k x(t), x(t))_{W_k}`. -/
theorem hasDerivAt_weightedNormSq_hodgeFlow (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    (x₀ : K.RealizationCell k → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ weightedNormSq K w k (hodgeFlow K w k x₀ s))
      (-(2 * weightedInner K w k
        (hodgeLaplacianMatrix K w k *ᵥ hodgeFlow K w k x₀ t) (hodgeFlow K w k x₀ t))) t := by
  have hterm : ∀ c : K.RealizationCell k,
      HasDerivAt (fun s ↦ w k c * hodgeFlow K w k x₀ s c * hodgeFlow K w k x₀ s c)
        (-(2 * (w k c * (hodgeLaplacianMatrix K w k *ᵥ hodgeFlow K w k x₀ t) c *
          hodgeFlow K w k x₀ t c))) t := by
    intro c
    have hc : HasDerivAt (fun s ↦ hodgeFlow K w k x₀ s c)
        (-((hodgeLaplacianMatrix K w k *ᵥ hodgeFlow K w k x₀ t) c)) t := by
      have h := (hasDerivAt_pi.mp (hasDerivAt_hodgeFlow K w k x₀ t)) c
      simpa using h
    have hmul := (hc.const_mul (w k c)).mul hc
    convert hmul using 1
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦ hterm c
  convert hsum using 1
  · ext s
    simp [weightedNormSq_def, weightedInner_def]
  · rw [weightedInner_def, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- Monotonicity of the weighted energy along any Hodge Laplacian flow:
`s ≤ t → ‖x(t)‖_{W_k}^2 ≤ ‖x(s)‖_{W_k}^2`. -/
theorem weightedNormSq_hodgeFlow_antitone {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) (x₀ : K.RealizationCell k → ℝ) :
    Antitone (fun t ↦ weightedNormSq K w k (hodgeFlow K w k x₀ t)) := by
  refine antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_weightedNormSq_hodgeFlow K w k x₀ t).differentiableAt)
    (fun t ↦ ?_)
  rw [(hasDerivAt_weightedNormSq_hodgeFlow K w k x₀ t).deriv]
  have hnn : 0 ≤ weightedInner K w k
      (hodgeLaplacianMatrix K w k *ᵥ hodgeFlow K w k x₀ t) (hodgeFlow K w k x₀ t) := by
    cases k with
    | zero =>
      rw [weightedInner_hodgeLaplacian_zero_self K hw]
      exact weightedNormSq_nonneg K hw 1 _
    | succ n =>
      rw [weightedInner_hodgeLaplacian_succ_self K hw n]
      exact add_nonneg (weightedNormSq_nonneg K hw (n + 2) _) (weightedNormSq_nonneg K hw n _)
  linarith

end Papers.arxiv_2602_03763
