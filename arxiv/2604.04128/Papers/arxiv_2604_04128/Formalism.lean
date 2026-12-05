module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Jiménez-López, V. J.
   García-Garrido, "Quantization of Lagrangian Descriptors", arXiv:2604.04128,
   https://arxiv.org/abs/2604.04128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2604_04128.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# General Formalism for Classical and Quantum Lagrangian Descriptors

Foundational properties of Hamiltonian vector fields, classical Lagrangian descriptors, natural
mechanical Hamiltonians, Legendre transforms, action differences, normalized Lefschetz thimble
expectations, product Gaussian moments, and normalized transverse invariant-manifold coordinates.

## Main declarations

* `Papers.arxiv_2604_04128.hamiltonianFlowField_euclidean_apply`,
  `Papers.arxiv_2604_04128.hamiltonianFlowField_euclidean_partial_apply`, and
  `Papers.arxiv_2604_04128.hamiltonianFlowField_real_apply`: Symplectic characterization,
  partial-derivative form, and 1-DoF coordinate form of Hamilton's equations `ẋ = J ∇H(x)`
  (Eq. (1)).
* `Papers.arxiv_2604_04128.lagrangianDescriptor_nonneg`,
  `Papers.arxiv_2604_04128.lagrangianDescriptor_zero_center`,
  `Papers.arxiv_2604_04128.ldHalfNormIntegrand_nonneg`, and
  `Papers.arxiv_2604_04128.lagrangianDescriptor_ldHalfNormIntegrand_nonneg`: Basic properties of
  classical Lagrangian descriptors and the `M_{1/2}` integrand (Eqs. (2)–(3)).
* `Papers.arxiv_2604_04128.legendre_naturalHamiltonian`,
  `Papers.arxiv_2604_04128.actionDifference_kinetic_expand`, and
  `Papers.arxiv_2604_04128.actionDifference_configAction_eq`: Legendre identity and kinetic
  expansion of the action difference `ΔS[η; q_cl]` (Eqs. (4)–(7)).
* `Papers.arxiv_2604_04128.thimbleExpectation_single_real`,
  `Papers.arxiv_2604_04128.thimbleExpectation_probMeasure`,
  `Papers.arxiv_2604_04128.pi_gaussianReal_integral_coord`,
  `Papers.arxiv_2604_04128.pi_gaussianReal_integral_sq`,
  `Papers.arxiv_2604_04128.pi_gaussianReal_integral_mul`, and
  `Papers.arxiv_2604_04128.pi_gaussianReal_integral_linear_sq`: Normalized thimble expectation
  reductions and product centered Gaussian moment identities (Eqs. (8)–(10)).
* `Papers.arxiv_2604_04128.transverseCoord_linear_plane`,
  `Papers.arxiv_2604_04128.transverseCoord_linear_plane_mul_norm`,
  `Papers.arxiv_2604_04128.transverseCoord_unstableManifold`, and
  `Papers.arxiv_2604_04128.transverseCoord_stableManifold`: Normalization of linear transverse
  coordinates on Euclidean phase space (Eqs. (11)–(12)).

## Source correspondence

* `final_version.tex` (`arXiv:2604.04128`):
  * Section 2, Eqs. (1)–(3).
  * Section 3, Eqs. (4)–(14) (`\label{eq:hamiltonian}` = Eq. (4),
    `\label{eq:deltaS}` = Eq. (7), `\label{eq:thimble_decomposition}` = Eq. (9),
    `\label{eq:quantum_expec}` = Eq. (10)).
-/

public section

namespace Papers.arxiv_2604_04128

open MeasureTheory ProbabilityTheory TauCeti
open scoped InnerProductSpace

section HamiltonianEquations

/-- Direct symplectic characterization of Hamilton's equations `ẋ = J ∇H(x)` on `n`-DoF
canonical phase space `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` (Eq. (1)). -/
theorem hamiltonianFlowField_euclidean_apply {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) :
    ∀ dq dp : EuclideanSpace ℝ (Fin n),
      ⟪(hamiltonianFlowField H (q, p)).1, dp⟫_ℝ -
        ⟪(hamiltonianFlowField H (q, p)).2, dq⟫_ℝ =
        fderiv ℝ H (q, p) (dq, dp) := by
  intro dq dp
  rw [hamiltonianFlowField_def, ← stdSymplecticForm.apply_hamiltonianVectorField H (q, p) (dq, dp),
    stdSymplecticForm_apply]

/-- Partial-derivative form of Hamilton's equations on `n`-DoF canonical phase space
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` for `H` differentiable at `(q, p)`
(Eq. (1)). -/
theorem hamiltonianFlowField_euclidean_partial_apply {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) (hH : DifferentiableAt ℝ H (q, p))
    (dq dp : EuclideanSpace ℝ (Fin n)) :
    ⟪(hamiltonianFlowField H (q, p)).1, dp⟫_ℝ -
        ⟪(hamiltonianFlowField H (q, p)).2, dq⟫_ℝ =
      fderiv ℝ (fun z ↦ H (z, p)) q dq + fderiv ℝ (fun z ↦ H (q, z)) p dp := by
  rw [hamiltonianFlowField_euclidean_apply H q p dq dp]
  have h1 : fderiv ℝ (fun z ↦ H (z, p)) q dq = fderiv ℝ H (q, p) (dq, 0) := by
    have hcomp : fderiv ℝ (H ∘ fun z ↦ (z, p)) q =
        (fderiv ℝ H (q, p)).comp (fderiv ℝ (fun z ↦ (z, p)) q) :=
      fderiv_comp q hH (hasFDerivAt_prodMk_left q p).differentiableAt
    have h1' := DFunLike.congr_fun hcomp dq
    rw [(hasFDerivAt_prodMk_left q p).fderiv] at h1'
    exact h1'
  have h2 : fderiv ℝ (fun z ↦ H (q, z)) p dp = fderiv ℝ H (q, p) (0, dp) := by
    have hcomp : fderiv ℝ (H ∘ fun z ↦ (q, z)) p =
        (fderiv ℝ H (q, p)).comp (fderiv ℝ (fun z ↦ (q, z)) p) :=
      fderiv_comp p hH (hasFDerivAt_prodMk_right q p).differentiableAt
    have h2' := DFunLike.congr_fun hcomp dp
    rw [(hasFDerivAt_prodMk_right q p).fderiv] at h2'
    exact h2'
  have hsplit : (dq, dp) =
      (dq, (0 : EuclideanSpace ℝ (Fin n))) + ((0 : EuclideanSpace ℝ (Fin n)), dp) := by
    ext <;> simp
  rw [h1, h2, ← map_add, ← hsplit]

/-- Coordinate form of Hamilton's equations `(q̇, ṗ) = (∂H/∂p, -∂H/∂q)` for a 1-DoF
differentiable Hamiltonian `H : ℝ × ℝ → ℝ` with respect to `TauCeti.stdSymplecticForm`
(Eq. (1)). -/
theorem hamiltonianFlowField_real_apply (H : ℝ × ℝ → ℝ) (q p : ℝ)
    (hH : DifferentiableAt ℝ H (q, p)) :
    hamiltonianFlowField H (q, p) =
      (fderiv ℝ (fun z ↦ H (q, z)) p 1, -fderiv ℝ (fun z ↦ H (z, p)) q 1) := by
  symm
  rw [hamiltonianFlowField_def, SymplecticForm.eq_hamiltonianVectorField_iff]
  rintro ⟨dq, dp⟩
  rw [stdSymplecticForm_apply, RCLike.inner_apply, RCLike.inner_apply]
  simp only [conj_trivial]
  have h1 : fderiv ℝ (fun z ↦ H (z, p)) q 1 = fderiv ℝ H (q, p) (1, 0) := by
    have hcomp : fderiv ℝ (H ∘ fun z : ℝ ↦ (z, p)) q =
        (fderiv ℝ H (q, p)).comp (fderiv ℝ (fun z : ℝ ↦ (z, p)) q) :=
      fderiv_comp q hH (hasFDerivAt_prodMk_left q p).differentiableAt
    have h1' := DFunLike.congr_fun hcomp 1
    rw [(hasFDerivAt_prodMk_left q p).fderiv] at h1'
    exact h1'
  have h2 : fderiv ℝ (fun z ↦ H (q, z)) p 1 = fderiv ℝ H (q, p) (0, 1) := by
    have hcomp : fderiv ℝ (H ∘ fun z : ℝ ↦ (q, z)) p =
        (fderiv ℝ H (q, p)).comp (fderiv ℝ (fun z : ℝ ↦ (q, z)) p) :=
      fderiv_comp p hH (hasFDerivAt_prodMk_right q p).differentiableAt
    have h2' := DFunLike.congr_fun hcomp 1
    rw [(hasFDerivAt_prodMk_right q p).fderiv] at h2'
    exact h2'
  have hsplit : (dq, dp) = dq • ((1 : ℝ), (0 : ℝ)) + dp • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  calc
    dp * fderiv ℝ (fun z ↦ H (q, z)) p 1 - dq * -fderiv ℝ (fun z ↦ H (z, p)) q 1
        = dq * fderiv ℝ H (q, p) (1, 0) + dp * fderiv ℝ H (q, p) (0, 1) := by
          rw [h1, h2]
          ring
    _ = fderiv ℝ H (q, p) (dq • ((1 : ℝ), (0 : ℝ))) +
          fderiv ℝ H (q, p) (dp • ((0 : ℝ), (1 : ℝ))) := by
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = fderiv ℝ H (q, p) (dq, dp) := by
          rw [← map_add, ← hsplit]

end HamiltonianEquations

section ClassicalLD

/-- Non-negativity of the classical Lagrangian descriptor `ℒ(x, t₀, T) ≥ 0` when `T ≥ 0` and
the integrand `F(x(t), t)` is non-negative on `[t₀ - T, t₀ + T]` (Eq. (2)). -/
theorem lagrangianDescriptor_nonneg {S : Type*} {F : S → ℝ → ℝ} {x : ℝ → S} {t₀ T : ℝ}
    (hT : 0 ≤ T) (hF : ∀ t ∈ Set.Icc (t₀ - T) (t₀ + T), 0 ≤ F (x t) t) :
    0 ≤ lagrangianDescriptor F x t₀ T := by
  rw [lagrangianDescriptor_def]
  exact intervalIntegral.integral_nonneg (by linarith) hF

/-- Symmetric integration window `[-T, T]` for the Lagrangian descriptor centered at `t₀ = 0`
(Eq. (2)). -/
theorem lagrangianDescriptor_zero_center {S : Type*} (F : S → ℝ → ℝ) (x : ℝ → S) (T : ℝ) :
    lagrangianDescriptor F x 0 T = ∫ t in (-T)..T, F (x t) t := by
  rw [lagrangianDescriptor_def, zero_sub, zero_add]

/-- Non-negativity of the `M_{1/2}` velocity-norm integrand `ℱ(x, t) = ∑ i, |f_i(x, t)|^{1/2}`
(Eq. (3)). -/
theorem ldHalfNormIntegrand_nonneg {ι : Type*} [Fintype ι] {X : Type*}
    (f : X → ι → ℝ) (x : X) : 0 ≤ ldHalfNormIntegrand f x := by
  rw [ldHalfNormIntegrand_def]
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Non-negativity of the `M_{1/2}` Lagrangian descriptor `ℒ(x, t₀, T) ≥ 0` for `T ≥ 0`
(Eqs. (2)–(3)). -/
theorem lagrangianDescriptor_ldHalfNormIntegrand_nonneg {ι S : Type*} [Fintype ι]
    (f : S × ℝ → ι → ℝ) (x : ℝ → S) {t₀ T : ℝ} (hT : 0 ≤ T) :
    0 ≤ lagrangianDescriptor (fun s t ↦ ldHalfNormIntegrand f (s, t)) x t₀ T :=
  lagrangianDescriptor_nonneg hT fun t _ ↦ ldHalfNormIntegrand_nonneg f (x t, t)

end ClassicalLD

section PathIntegralAction

/-- Legendre transform identity `pᵀ q̇ - H(q, p) = (1 / 2) q̇ᵀ M q̇ - V(q)` at `p = M q̇` for a
positive-definite mass matrix `M` (Eqs. (4)–(5)). -/
theorem legendre_naturalHamiltonian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (V : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) :
    dotProduct (M.mulVec v) v - naturalHamiltonian M V (q, M.mulVec v) =
      (1 / 2 : ℝ) * dotProduct v (M.mulVec v) - V q := by
  rw [naturalHamiltonian_def]
  have hDet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hInv : M⁻¹.mulVec (M.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hDet, Matrix.one_mulVec]
  rw [hInv, dotProduct_comm (M.mulVec v) v]
  ring

/-- Quadratic expansion
`(1/2)(q̇_cl + η̇)ᵀ M (q̇_cl + η̇) - (1/2) q̇_clᵀ M q̇_cl = q̇_clᵀ M η̇ + (1/2) η̇ᵀ M η̇`
of the kinetic energy difference for a symmetric mass matrix `M` (Eqs. (5)–(7)). -/
theorem actionDifference_kinetic_expand {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (qClDot etaDot : Fin n → ℝ) :
    (1 / 2 : ℝ) * dotProduct (qClDot + etaDot) (M.mulVec (qClDot + etaDot)) -
        (1 / 2 : ℝ) * dotProduct qClDot (M.mulVec qClDot) =
      dotProduct qClDot (M.mulVec etaDot) + (1 / 2 : ℝ) * dotProduct etaDot (M.mulVec etaDot) := by
  have hCross : dotProduct etaDot (M.mulVec qClDot) = dotProduct qClDot (M.mulVec etaDot) := by
    rw [Matrix.dotProduct_mulVec]
    have hVec : M.vecMul etaDot = M.mulVec etaDot := by
      rw [← Matrix.mulVec_transpose, hM.eq]
    rw [hVec, dotProduct_comm]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hCross]
  ring

/-- Action difference `ΔS[η; q_cl] = S[q_cl + η] - S[q_cl]` for the configuration-space action
with symmetric mass matrix `M` over `[-T, T]` (Eq. (7)). -/
theorem actionDifference_configAction_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (V : (Fin n → ℝ) → ℝ)
    (qCl qClDot eta etaDot : ℝ → Fin n → ℝ) (T : ℝ)
    (hInt1 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * dotProduct ((qClDot + etaDot) t) (M.mulVec ((qClDot + etaDot) t)) -
        V ((qCl + eta) t)) MeasureTheory.volume (-T) T)
    (hInt2 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * dotProduct (qClDot t) (M.mulVec (qClDot t)) - V (qCl t))
      MeasureTheory.volume (-T) T) :
    actionDifference (fun p : (ℝ → Fin n → ℝ) × (ℝ → Fin n → ℝ) ↦ configAction M V p.1 p.2 T)
        (qCl, qClDot) (eta, etaDot) =
      ∫ t in (-T)..T, (dotProduct (qClDot t) (M.mulVec (etaDot t)) +
        (1 / 2 : ℝ) * dotProduct (etaDot t) (M.mulVec (etaDot t)) -
        (V (qCl t + eta t) - V (qCl t))) := by
  rw [actionDifference_apply]
  change configAction M V (qCl + eta) (qClDot + etaDot) T - configAction M V qCl qClDot T = _
  rw [configAction_def, configAction_def, ← intervalIntegral.integral_sub hInt1 hInt2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [Pi.add_apply]
  have hKin := actionDifference_kinetic_expand hM (qClDot t) (etaDot t)
  linarith

end PathIntegralAction

section ThimbleExpectation

/-- Single-thimble real reduction of the normalized path-integral expectation (Eq. (10)): when a
single dominant thimble `σ = ()` with `n_σ = 1`, real weight `w(y)`, and real observable `O(y)`
contributes, `⟨O⟩ = (∫ O(y) w(y) dμ) / (∫ w(y) dμ)`. -/
theorem thimbleExpectation_single_real {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (w : Y → ℝ) (obs : Y → ℝ) :
    thimbleExpectation ({()} : Finset Unit) μ (fun _ ↦ 1)
        (fun _ y ↦ (w y : ℂ)) (fun _ y ↦ (obs y : ℂ)) =
      ((∫ y, obs y * w y ∂μ) / (∫ y, w y ∂μ) : ℝ) := by
  rw [thimbleExpectation_def, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Int.cast_one, one_mul, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_div]

/-- Normalized thimble expectation with respect to a single normalized probability thimble measure
`μ` (`w ≡ 1`, `n = 1`) reduces to the standard expectation `∫ O(y) dμ(y)` (Eq. (10)). -/
theorem thimbleExpectation_probMeasure {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (obs : Y → ℂ) :
    thimbleExpectation ({()} : Finset Unit) μ (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ obs) =
      ∫ y, obs y ∂μ := by
  rw [thimbleExpectation_def, Finset.sum_singleton, Finset.sum_singleton]
  simp

/-- First coordinate moment `𝔼[y_i] = 0` under a product centered Gaussian measure
`⨂_j 𝒩(0, v_j)` on `Fin N → ℝ`. -/
theorem pi_gaussianReal_integral_coord {N : ℕ} (v : Fin N → NNReal) (i : Fin N) :
    ∫ y : Fin N → ℝ, y i ∂(Measure.pi fun j ↦ gaussianReal 0 (v j)) = 0 := by
  have hmp : MeasurePreserving (Function.eval i)
      (Measure.pi fun j ↦ gaussianReal 0 (v j)) (gaussianReal 0 (v i)) :=
    measurePreserving_eval (fun j ↦ gaussianReal 0 (v j)) i
  have hmap : ∫ x : ℝ, x ∂((Measure.pi fun j ↦ gaussianReal 0 (v j)).map (Function.eval i)) =
      ∫ y : Fin N → ℝ, y i ∂(Measure.pi fun j ↦ gaussianReal 0 (v j)) :=
    integral_map (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
  rw [← hmap, hmp.map_eq]
  exact integral_id_gaussianReal

/-- Second coordinate moment `𝔼[y_i²] = v_i` under a product centered Gaussian measure
`⨂_j 𝒩(0, v_j)` on `Fin N → ℝ`. -/
theorem pi_gaussianReal_integral_sq {N : ℕ} (v : Fin N → NNReal) (i : Fin N) :
    ∫ y : Fin N → ℝ, (y i) ^ 2 ∂(Measure.pi fun j ↦ gaussianReal 0 (v j)) = (v i : ℝ) := by
  have hmp : MeasurePreserving (Function.eval i)
      (Measure.pi fun j ↦ gaussianReal 0 (v j)) (gaussianReal 0 (v i)) :=
    measurePreserving_eval (fun j ↦ gaussianReal 0 (v j)) i
  have hmap :
      ∫ x : ℝ, x ^ 2 ∂((Measure.pi fun j ↦ gaussianReal 0 (v j)).map (Function.eval i)) =
        ∫ y : Fin N → ℝ, (y i) ^ 2 ∂(Measure.pi fun j ↦ gaussianReal 0 (v j)) :=
    integral_map (measurable_pi_apply i).aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable
  rw [← hmap, hmp.map_eq, TauCeti.Probability.integral_sq_gaussianReal]
  ring

/-- Off-diagonal covariance `𝔼[y_i y_j] = 0` (`i ≠ j`) under a product centered Gaussian
measure `⨂_k 𝒩(0, v_k)` on `Fin N → ℝ`. -/
theorem pi_gaussianReal_integral_mul {N : ℕ} (v : Fin N → NNReal) {i j : Fin N} (hij : i ≠ j) :
    ∫ y : Fin N → ℝ, y i * y j ∂(Measure.pi fun k ↦ gaussianReal 0 (v k)) = 0 := by
  have hmp := TauCeti.measurePreserving_eval_pair (fun k ↦ gaussianReal 0 (v k)) hij
  have hmap :
      ∫ p : ℝ × ℝ, p.1 * p.2 ∂
          ((Measure.pi fun k ↦ gaussianReal 0 (v k)).map fun y : Fin N → ℝ ↦ (y i, y j)) =
        ∫ y : Fin N → ℝ, y i * y j ∂(Measure.pi fun k ↦ gaussianReal 0 (v k)) :=
    integral_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
      (measurable_fst.mul measurable_snd).aestronglyMeasurable
  rw [← hmap, hmp.map_eq, MeasureTheory.integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
    integral_id_gaussianReal, integral_id_gaussianReal, mul_zero]

private lemma memLp_eval_pi_gaussianReal {N : ℕ} (v : Fin N → NNReal) (i : Fin N) :
    MemLp (fun y : Fin N → ℝ ↦ y i) 2 (Measure.pi fun j ↦ gaussianReal 0 (v j)) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun j ↦ gaussianReal 0 (v j)) i)

private lemma integrable_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun y ↦ ∑ i ∈ s, f i y) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y
      exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

/-- Variance of a linear combination `𝔼[(∑_i y_i a_i)²] = ∑_i v_i a_i²` under a product centered
Gaussian measure `⨂_j 𝒩(0, v_j)` on `Fin N → ℝ`. -/
theorem pi_gaussianReal_integral_linear_sq {N : ℕ} (v : Fin N → NNReal) (a : Fin N → ℝ) :
    ∫ y : Fin N → ℝ, (∑ i : Fin N, y i * a i) ^ 2 ∂(Measure.pi fun j ↦ gaussianReal 0 (v j)) =
      ∑ i : Fin N, (v i : ℝ) * (a i) ^ 2 := by
  let μ := Measure.pi fun j ↦ gaussianReal 0 (v j)
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun y : Fin N → ℝ ↦ ∑ j : Fin N, (y i * a i) * (y j * a j)) μ := by
    intro i _
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hmul : Integrable (fun y : Fin N → ℝ ↦ y i * y j) μ :=
      (memLp_eval_pi_gaussianReal v i).integrable_mul (memLp_eval_pi_gaussianReal v j)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul.mul_const (a i * a j)
  have hexpand :
      (fun y : Fin N → ℝ ↦ (∑ i : Fin N, y i * a i) ^ 2) =
        fun y : Fin N → ℝ ↦ ∑ i : Fin N, ∑ j : Fin N, (y i * a i) * (y j * a j) := by
    ext y
    rw [sq, Finset.sum_mul_sum]
  rw [hexpand, integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hintj : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun y : Fin N → ℝ ↦ (y i * a i) * (y j * a j)) μ := by
    intro j _
    have hmul : Integrable (fun y : Fin N → ℝ ↦ y i * y j) μ :=
      (memLp_eval_pi_gaussianReal v i).integrable_mul (memLp_eval_pi_gaussianReal v j)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul.mul_const (a i * a j)
  rw [integral_finsetSum Finset.univ hintj, Finset.sum_eq_single i]
  · have hrew : (fun y : Fin N → ℝ ↦ (y i * a i) * (y i * a i)) =
        fun y : Fin N → ℝ ↦ (y i) ^ 2 * (a i) ^ 2 := by
      ext y
      ring
    rw [hrew, integral_mul_const, pi_gaussianReal_integral_sq v i]
  · intro j _ hji
    have hrew : (fun y : Fin N → ℝ ↦ (y i * a i) * (y j * a j)) =
        fun y : Fin N → ℝ ↦ (y i * y j) * (a i * a j) := by
      ext y
      ring
    rw [hrew, integral_mul_const, pi_gaussianReal_integral_mul v (Ne.symm hji), zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end ThimbleExpectation

section TransverseCoordinate

private noncomputable def linearPlaneCLM (c₁ c₂ : ℝ) : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  c₁ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap) +
    c₂ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).toContinuousLinearMap)

private lemma linearPlaneCLM_apply (c₁ c₂ : ℝ) (qp : WithLp 2 (ℝ × ℝ)) :
    linearPlaneCLM c₁ c₂ qp = c₁ * (WithLp.ofLp qp).1 + c₂ * (WithLp.ofLp qp).2 := by
  simp [linearPlaneCLM, smul_eq_mul]

private lemma linearPlaneCLM_eq_inner (c₁ c₂ : ℝ) (qp : WithLp 2 (ℝ × ℝ)) :
    linearPlaneCLM c₁ c₂ qp = ⟪WithLp.toLp 2 (c₁, c₂), qp⟫_ℝ := by
  rw [linearPlaneCLM_apply, WithLp.prod_inner_apply, RCLike.inner_apply, RCLike.inner_apply]
  simp only [conj_trivial]
  ring

private lemma norm_toLp_pair (c₁ c₂ : ℝ) :
    ‖WithLp.toLp 2 (c₁, c₂)‖ = Real.sqrt (c₁ ^ 2 + c₂ ^ 2) := by
  have hsq : ‖WithLp.toLp 2 (c₁, c₂)‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, RCLike.inner_apply,
      RCLike.inner_apply]
    simp only [conj_trivial]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_linearPlaneCLM (c₁ c₂ : ℝ) :
    ‖linearPlaneCLM c₁ c₂‖ = Real.sqrt (c₁ ^ 2 + c₂ ^ 2) := by
  let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (c₁, c₂)
  have hle : ‖linearPlaneCLM c₁ c₂‖ ≤ ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun qp ↦ ?_
    rw [linearPlaneCLM_eq_inner, Real.norm_eq_abs]
    exact abs_real_inner_le_norm w qp
  have hge : ‖w‖ ≤ ‖linearPlaneCLM c₁ c₂‖ := by
    by_cases hw : w = 0
    · simp [hw]
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have h1 : ‖w‖ * ‖w‖ ≤ ‖linearPlaneCLM c₁ c₂‖ * ‖w‖ := by
        calc
          ‖w‖ * ‖w‖ = ⟪w, w⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq, sq]
          _ = linearPlaneCLM c₁ c₂ w := (linearPlaneCLM_eq_inner c₁ c₂ w).symm
          _ ≤ ‖linearPlaneCLM c₁ c₂ w‖ := Real.le_norm_self _
          _ ≤ ‖linearPlaneCLM c₁ c₂‖ * ‖w‖ := (linearPlaneCLM c₁ c₂).le_opNorm w
      exact le_of_mul_le_mul_right h1 hwpos
  rw [le_antisymm hle hge, norm_toLp_pair]

/-- Normalized transverse coordinate `u(q, p, t) = (c₁ q + c₂ p) / √(c₁² + c₂²)` for a linear
level-set function `g(q, p, t) = c₁ q + c₂ p` on Euclidean phase space `WithLp 2 (ℝ × ℝ)`
(Eq. (12)). -/
theorem transverseCoord_linear_plane (c₁ c₂ q p t : ℝ) :
    transverseCoord
        (fun (qp : WithLp 2 (ℝ × ℝ)) _ ↦ c₁ * (WithLp.ofLp qp).1 + c₂ * (WithLp.ofLp qp).2)
        (WithLp.toLp 2 (q, p)) t =
      (c₁ * q + c₂ * p) / Real.sqrt (c₁ ^ 2 + c₂ ^ 2) := by
  rw [transverseCoord_def]
  have hf :
      (fun z : WithLp 2 (ℝ × ℝ) ↦ c₁ * (WithLp.ofLp z).1 + c₂ * (WithLp.ofLp z).2) =
        linearPlaneCLM c₁ c₂ := by
    ext z
    exact (linearPlaneCLM_apply c₁ c₂ z).symm
  rw [hf, ContinuousLinearMap.fderiv, norm_linearPlaneCLM]

/-- Level-set recovery `u(q, p, t) √(c₁² + c₂²) = c₁ q + c₂ p` when `c₁² + c₂² ≠ 0` (Eq. (12)). -/
theorem transverseCoord_linear_plane_mul_norm (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) (q p t : ℝ) :
    transverseCoord
        (fun (qp : WithLp 2 (ℝ × ℝ)) _ ↦ c₁ * (WithLp.ofLp qp).1 + c₂ * (WithLp.ofLp qp).2)
        (WithLp.toLp 2 (q, p)) t * Real.sqrt (c₁ ^ 2 + c₂ ^ 2) =
      c₁ * q + c₂ * p := by
  have hpos : 0 < c₁ ^ 2 + c₂ ^ 2 := lt_of_le_of_ne (by positivity) hc.symm
  rw [transverseCoord_linear_plane, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hpos)]

/-- Normalized transverse coordinate `u(q, p, t) = (p - q) / √2` orthogonal to the unstable
manifold `𝒲^u = {p = q}` (Eqs. (12), (29)). -/
theorem transverseCoord_unstableManifold (q p t : ℝ) :
    transverseCoord
        (fun (qp : WithLp 2 (ℝ × ℝ)) _ ↦ (WithLp.ofLp qp).2 - (WithLp.ofLp qp).1)
        (WithLp.toLp 2 (q, p)) t =
      (p - q) / Real.sqrt 2 := by
  have hg :
      (fun (qp : WithLp 2 (ℝ × ℝ)) (_ : ℝ) ↦ (WithLp.ofLp qp).2 - (WithLp.ofLp qp).1) =
        fun (qp : WithLp 2 (ℝ × ℝ)) _ ↦ (-1 : ℝ) * (WithLp.ofLp qp).1 + 1 * (WithLp.ofLp qp).2 := by
    ext qp _
    ring
  rw [hg, transverseCoord_linear_plane (-1) 1]
  congr 1 <;> ring

/-- Normalized transverse coordinate `u(q, p, t) = (p + q) / √2` orthogonal to the stable
manifold `𝒲^s = {p = -q}` (Eqs. (12), (16), (29)). -/
theorem transverseCoord_stableManifold (q p t : ℝ) :
    transverseCoord
        (fun (qp : WithLp 2 (ℝ × ℝ)) _ ↦ (WithLp.ofLp qp).1 + (WithLp.ofLp qp).2)
        (WithLp.toLp 2 (q, p)) t =
      (p + q) / Real.sqrt 2 := by
  have hg :
      (fun (qp : WithLp 2 (ℝ × ℝ)) (_ : ℝ) ↦ (WithLp.ofLp qp).1 + (WithLp.ofLp qp).2) =
        fun (qp : WithLp 2 (ℝ × ℝ)) _ ↦ (1 : ℝ) * (WithLp.ofLp qp).1 + 1 * (WithLp.ofLp qp).2 := by
    ext qp _
    ring
  rw [hg, transverseCoord_linear_plane 1 1]
  congr 1
  · ring
  · norm_num

end TransverseCoordinate

end Papers.arxiv_2604_04128
