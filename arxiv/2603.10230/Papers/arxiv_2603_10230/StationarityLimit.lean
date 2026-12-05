module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10230.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Barrier Stationarity Projection Identities, Operator-Norm Bounds, and LICQ KKT Limits

Deterministic stationarity-measure comparison and subsequence Karush–Kuhn–Tucker limit theory for
the TR-IP-SSQP method of Fang, Kim, Na, Demmel, and Lavaei (`arXiv:2603.10230v1`, Section 4.3):

1. **Null-space projection identity for the barrier Lagrangian gradient**: under
   `BarrierRegularity`, the primal gradient block `∇ f_k + G_kᵀ λ_k + J_kᵀ τ_k` equals both
   `P_{G,k} ψ_{k,1} - P_{G,k} J_kᵀ S_k⁻¹ ψ_{k,2}` and its evaluation on the projected vector
   `P_k ψ_k` (`barrierLagrangianGrad_eq_proj`), as well as on `Z_k Z_kᵀ ψ_k` for any orthonormal
   null-space basis `Z_k` of `A_k` (`barrierLagrangianGrad_eq_nullSpaceBasis`).
2. **Sharp operator-norm comparison between `barrierKKTResidual` and `Q_k`**:
   `‖barrierKKTResidual ...‖ ≤ (1 + √κ_{2,A} ‖S_k⁻¹‖) ‖Q_k‖` (`norm_barrierKKTResidual_le_norm_Q`),
   its uniform slack-inverse specialization (`norm_barrierKKTResidual_le_of_slackDiagInv_le`), and
   the trajectory upper bound `‖Q_k‖ ≤ (κ_{∇f} + θ_0 √n) + (κ_c + κ_h + Υ_s)` (`norm_Q_bdd_above`,
   `isBoundedUnder_norm_Q`, `isBoundedUnder_norm_barrierKKTResidual_of_slackDiagInv_le`).
3. **Unconditional subsequence LICQ to KKT limit theorem**: along any subsequence `φ` with
   `‖barrierKKTResidual ... (φ l)‖ → 0`, every cluster point `x_*` of `x_{φ(l)}` satisfying LICQ
   admits a further subsequence along which `(x, λ, τ)` converges to `(x_*, λ_*, τ_*)` satisfying
   both `IsKKTTriple` and `Optimization.NonlinearProgram.IsKKTPoint`
   (`exists_subseq_tendsto_kkt_of_barrierKKTResidual_tendsto_zero`,
   `isKKTTriple_of_subseq_barrierKKTResidual_tendsto_zero`,
   `isKKTPoint_of_subseq_barrierKKTResidual_tendsto_zero`).

## Main declarations

- `Papers.arxiv_2603_10230.barrierLagrangianGrad_eq_proj`,
  `barrierLagrangianGrad_eq_nullSpaceBasis`
- `Papers.arxiv_2603_10230.norm_barrierLagrangianGrad_le_proj`,
  `norm_barrierKKTResidual_le_norm_Q`, `norm_barrierKKTResidual_le_of_slackDiagInv_le`,
  `norm_Q_bdd_above`, `isBoundedUnder_norm_Q`,
  `isBoundedUnder_norm_barrierKKTResidual_of_slackDiagInv_le`
- `Papers.arxiv_2603_10230.exists_subseq_tendsto_kkt_of_barrierKKTResidual_tendsto_zero`,
  `isKKTTriple_of_subseq_barrierKKTResidual_tendsto_zero`,
  `isKKTPoint_of_subseq_barrierKKTResidual_tendsto_zero`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec4_global_convergence.tex`):

- `sec4_global_convergence.tex:27-48` (`\label{thm:liminf_result}` proof, stationarity comparison):
  `barrierLagrangianGrad_eq_proj`, `barrierLagrangianGrad_eq_nullSpaceBasis`,
  `norm_barrierLagrangianGrad_le_proj`, `norm_barrierKKTResidual_le_norm_Q`,
  `norm_barrierKKTResidual_le_of_slackDiagInv_le`, `norm_Q_bdd_above`.
- `sec4_global_convergence.tex:8-9`, `50` (`\label{thm:liminf_result}`, KKT limit point under LICQ):
  `exists_subseq_tendsto_kkt_of_barrierKKTResidual_tendsto_zero`,
  `isKKTTriple_of_subseq_barrierKKTResidual_tendsto_zero`,
  `isKKTPoint_of_subseq_barrierKKTResidual_tendsto_zero`.

## Formalization notes

In `sec4_global_convergence.tex:46`, the step bounding `‖P_{G,k} J_kᵀ S_k⁻¹‖` invokes
`‖S_k⁻¹‖ ≤ 1 / √κ_{1,A}` from `sec4.tex:14`. Because
`(A_k A_kᵀ)_{22} = J_k J_kᵀ + S_k²` does not bound `‖S_k⁻¹‖` by `1 / √κ_{1,A}` alone, we record
the sharp inequality `‖barrierKKTResidual ...‖ ≤ (1 + √κ_{2,A} ‖S_k⁻¹‖) ‖Q_k‖` together with its
uniform-bound specialization under `‖S_k⁻¹‖ ≤ κ_S`. Meanwhile, the subsequence LICQ to KKT limit
implication (`sec4_global_convergence.tex:8-9, 50`) holds unconditionally without any bound on
`‖S_k⁻¹‖`. See `Papers/arxiv_2603_10230/Counterexamples.lean` and
`Papers/arxiv_2603_10230/README.md`.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Null-Space Projection Identity for the Barrier Lagrangian Gradient -/

private lemma toEuclideanLin_mul_apply {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (M₁ : Matrix ι₁ ι₂ ℝ) (M₂ : Matrix ι₂ ι₃ ℝ) (v : EuclideanSpace ℝ ι₃) :
    (M₁ * M₂).toEuclideanLin v = M₁.toEuclideanLin (M₂.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec v.ofLp M₁ M₂).symm

private lemma vfst_sub {ι₁ ι₂ : Type*} (w₁ w₂ : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
    vfst (w₁ - w₂) = vfst w₁ - vfst w₂ := by
  ext i; simp

private lemma vsnd_sub {ι₁ ι₂ : Type*} (w₁ w₂ : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
    vsnd (w₁ - w₂) = vsnd w₁ - vsnd w₂ := by
  ext j; simp

private lemma transpose_augmentedJacobian_blocks {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    vfst ((augmentedJacobian c h x s)ᵀ.toEuclideanLin u) =
        (jacobianMatrix c x)ᵀ.toEuclideanLin (vfst u) +
          (jacobianMatrix h x)ᵀ.toEuclideanLin (vsnd u) ∧
      vsnd ((augmentedJacobian c h x s)ᵀ.toEuclideanLin u) =
        (slackDiag s).toEuclideanLin (vsnd u) := by
  have hu : u.ofLp = Sum.elim (vfst u).ofLp (vsnd u).ofLp := by
    ext q; cases q <;> simp
  have hS : (slackDiag s)ᵀ = slackDiag s := (isSymm_slackDiag s).eq
  refine ⟨?_, ?_⟩
  · ext i
    rw [vfst_apply, PiLp.add_apply]
    change (((augmentedJacobian c h x s)ᵀ *ᵥ u.ofLp) (Sum.inl i)) =
      (((jacobianMatrix c x)ᵀ *ᵥ (vfst u).ofLp) i +
        ((jacobianMatrix h x)ᵀ *ᵥ (vsnd u).ofLp) i)
    rw [augmentedJacobian_def, Matrix.fromBlocks_transpose, hu]
    simp [Matrix.fromBlocks_mulVec]
  · ext j
    rw [vsnd_apply]
    change (((augmentedJacobian c h x s)ᵀ *ᵥ u.ofLp) (Sum.inr j)) =
      ((slackDiag s *ᵥ (vsnd u).ofLp) j)
    rw [augmentedJacobian_def, Matrix.fromBlocks_transpose, hS, hu]
    simp [Matrix.fromBlocks_mulVec]

private lemma proj_annihilates_transpose_augmentedJacobian {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) {s : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s)
    (u : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    let G := jacobianMatrix c x
    let J := jacobianMatrix h x
    let P_G := Optimization.kerProjector G
    let S_inv := slackDiagInv s
    let z := (augmentedJacobian c h x s)ᵀ.toEuclideanLin u
    P_G.toEuclideanLin (vfst z) - (P_G * Jᵀ * S_inv).toEuclideanLin (vsnd z) = 0 := by
  intro G J P_G S_inv z
  obtain ⟨hz1, hz2⟩ := transpose_augmentedJacobian_blocks c h x s u
  have hPG_Gt : P_G.toEuclideanLin (Gᵀ.toEuclideanLin (vfst u)) = 0 := by
    rw [← toEuclideanLin_mul_apply, Optimization.kerProjector_mul_transpose G]
    simp
  have hS_cancel :
      (P_G * Jᵀ * S_inv).toEuclideanLin ((slackDiag s).toEuclideanLin (vsnd u)) =
        P_G.toEuclideanLin (Jᵀ.toEuclideanLin (vsnd u)) := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc (P_G * Jᵀ) S_inv (slackDiag s),
      slackDiagInv_mul_slackDiag hs, Matrix.mul_one, toEuclideanLin_mul_apply]
  change P_G.toEuclideanLin (vfst z) - (P_G * Jᵀ * S_inv).toEuclideanLin (vsnd z) = 0
  rw [hz1, hz2, map_add, hPG_Gt, zero_add, hS_cancel, sub_self]

/-- Exact null-space projection representation of the barrier Lagrangian primal gradient:
under `BarrierRegularity`, `∇ f_k + G_kᵀ λ_k + J_kᵀ τ_k` equals `(P_{G,k}, -P_{G,k} J_kᵀ S_k⁻¹)`
applied both to `ψ_k` and to the projected vector `P_k ψ_k`. -/
theorem barrierLagrangianGrad_eq_proj {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    let G := jacobianMatrix run.c (run.x k ω)
    let J := jacobianMatrix run.h (run.x k ω)
    let P_G := Optimization.kerProjector G
    let S_inv := slackDiagInv (run.s k ω)
    let P_A := nullProjector run.c run.h (run.x k ω) (run.s k ω)
    let ψ := truePsi run.f (run.inp.theta k) (run.x k ω)
    let lam := trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
    let tau := trueTau (run.inp.theta k) (run.s k ω)
    gradient run.f (run.x k ω) + Gᵀ.toEuclideanLin lam + Jᵀ.toEuclideanLin tau =
        P_G.toEuclideanLin (vfst ψ) - (P_G * Jᵀ * S_inv).toEuclideanLin (vsnd ψ) ∧
      P_G.toEuclideanLin (vfst ψ) - (P_G * Jᵀ * S_inv).toEuclideanLin (vsnd ψ) =
        P_G.toEuclideanLin (vfst (P_A.toEuclideanLin ψ)) -
          (P_G * Jᵀ * S_inv).toEuclideanLin (vsnd (P_A.toEuclideanLin ψ)) := by
  intro G J P_G S_inv P_A ψ lam tau
  have hPG_eq : P_G = 1 - Gᵀ * (G * Gᵀ)⁻¹ * G :=
    Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul
      (reg.injective_transpose_jacobianC k ω)
  have hpsi1 : vfst ψ = gradient run.f (run.x k ω) := by
    dsimp only [ψ]
    rw [truePsi_def, vfst_vcat]
  have hpsi2 : (P_G * Jᵀ * S_inv).toEuclideanLin (vsnd ψ) =
      -(P_G.toEuclideanLin (Jᵀ.toEuclideanLin tau)) := by
    dsimp only [ψ, tau, S_inv]
    rw [truePsi_def, vsnd_vcat, trueTau_def, map_neg, map_smul, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply, ← map_smul, ← map_smul]
  have h1 :
      gradient run.f (run.x k ω) + Gᵀ.toEuclideanLin lam + Jᵀ.toEuclideanLin tau =
        P_G.toEuclideanLin (vfst ψ) - (P_G * Jᵀ * S_inv).toEuclideanLin (vsnd ψ) := by
    let g := gradient run.f (run.x k ω) + Jᵀ.toEuclideanLin tau
    have hlam : Gᵀ.toEuclideanLin lam = -((Gᵀ * (G * Gᵀ)⁻¹ * G).toEuclideanLin g) := by
      dsimp only [lam, G, J, tau, g]
      rw [trueLambda_def, map_neg, ← toEuclideanLin_mul_apply]
      simp only [Matrix.mul_assoc]
    have hlhs : gradient run.f (run.x k ω) + Gᵀ.toEuclideanLin lam + Jᵀ.toEuclideanLin tau =
        P_G.toEuclideanLin g := by
      calc gradient run.f (run.x k ω) + Gᵀ.toEuclideanLin lam + Jᵀ.toEuclideanLin tau
          = g + Gᵀ.toEuclideanLin lam := by dsimp only [g]; abel
        _ = (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin g -
              (Gᵀ * (G * Gᵀ)⁻¹ * G).toEuclideanLin g := by
              rw [hlam, sub_eq_add_neg]; simp
        _ = (1 - Gᵀ * (G * Gᵀ)⁻¹ * G).toEuclideanLin g := by rw [map_sub, LinearMap.sub_apply]
        _ = P_G.toEuclideanLin g := by rw [← hPG_eq]
    rw [hlhs, hpsi1, hpsi2, sub_neg_eq_add, ← map_add]
  refine ⟨h1, ?_⟩
  let u : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    ((run.A k ω * (run.A k ω)ᵀ)⁻¹ * run.A k ω).toEuclideanLin ψ
  have hdiff : ψ - P_A.toEuclideanLin ψ = (run.A k ω)ᵀ.toEuclideanLin u := by
    have hPA := reg.nullProjector_eq k ω
    have hp : P_A.toEuclideanLin ψ = ψ - (run.A k ω)ᵀ.toEuclideanLin u := by
      change (nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin ψ = _
      rw [hPA, map_sub, LinearMap.sub_apply]
      congr 1
      · simp
      · rw [Matrix.mul_assoc, toEuclideanLin_mul_apply]
    rw [hp, sub_sub_cancel]
  have hann :
      P_G.toEuclideanLin (vfst (ψ - P_A.toEuclideanLin ψ)) -
          (P_G * Jᵀ * S_inv).toEuclideanLin (vsnd (ψ - P_A.toEuclideanLin ψ)) = 0 := by
    rw [hdiff, TRIPSQPRun.A_def]
    exact proj_annihilates_transpose_augmentedJacobian run.c run.h (run.x k ω)
      (run.slack_pos_and_fraction_to_boundary k ω).1 u
  rw [vfst_sub, vsnd_sub, map_sub, map_sub] at hann
  exact sub_eq_zero.mp (by abel_nf at hann ⊢; exact hann)

/-- Orthonormal null-space basis representation of the barrier Lagrangian primal gradient: for any
matrix `Z` satisfying `Z * Zᵀ = P_k` and `Zᵀ * Z = 1`, `∇ f_k + G_kᵀ λ_k + J_kᵀ τ_k` equals
`(P_{G,k}, -P_{G,k} J_kᵀ S_k⁻¹) Z Zᵀ ψ_k` and `‖Zᵀ ψ_k‖ = ‖P_k ψ_k‖`. -/
theorem barrierLagrangianGrad_eq_nullSpaceBasis {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) (ω : Ω)
    (Z : Matrix (Fin d ⊕ Fin n) κ ℝ)
    (hZZt : Z * Zᵀ = nullProjector run.c run.h (run.x k ω) (run.s k ω))
    (hZtZ : Zᵀ * Z = 1) :
    let G := jacobianMatrix run.c (run.x k ω)
    let J := jacobianMatrix run.h (run.x k ω)
    let P_G := Optimization.kerProjector G
    let S_inv := slackDiagInv (run.s k ω)
    let P_A := nullProjector run.c run.h (run.x k ω) (run.s k ω)
    let ψ := truePsi run.f (run.inp.theta k) (run.x k ω)
    let lam := trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
    let tau := trueTau (run.inp.theta k) (run.s k ω)
    gradient run.f (run.x k ω) + Gᵀ.toEuclideanLin lam + Jᵀ.toEuclideanLin tau =
        P_G.toEuclideanLin (vfst (Z.toEuclideanLin (Zᵀ.toEuclideanLin ψ))) -
          (P_G * Jᵀ * S_inv).toEuclideanLin (vsnd (Z.toEuclideanLin (Zᵀ.toEuclideanLin ψ))) ∧
      ‖Zᵀ.toEuclideanLin ψ‖ = ‖P_A.toEuclideanLin ψ‖ := by
  intro G J P_G S_inv P_A ψ lam tau
  obtain ⟨h1, h2⟩ := barrierLagrangianGrad_eq_proj reg k ω
  have hZ : Z.toEuclideanLin (Zᵀ.toEuclideanLin ψ) = P_A.toEuclideanLin ψ := by
    rw [← toEuclideanLin_mul_apply, hZZt]
  refine ⟨(h1.trans h2).trans (by rw [hZ]), ?_⟩
  exact (norm_nullSpaceBasis_eq P_A 0 Z hZZt hZtZ).1 ψ

/-! ### 2. Sharp Operator-Norm Bounds Comparing `barrierKKTResidual` and `Q_k` -/

/-- Sharp operator-norm bound on the primal barrier Lagrangian gradient block in terms of
`‖P_k ψ_k‖` and `‖S_k⁻¹‖`. -/
theorem norm_barrierLagrangianGrad_le_proj {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    ‖gradient run.f (run.x k ω) +
        (jacobianMatrix run.c (run.x k ω))ᵀ.toEuclideanLin
          (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)) +
        (jacobianMatrix run.h (run.x k ω))ᵀ.toEuclideanLin
          (trueTau (run.inp.theta k) (run.s k ω))‖ ≤
      (1 + Real.sqrt reg.kappa2A * ‖slackDiagInv (run.s k ω)‖) *
        ‖(nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin
          (truePsi run.f (run.inp.theta k) (run.x k ω))‖ := by
  let G := jacobianMatrix run.c (run.x k ω)
  let J := jacobianMatrix run.h (run.x k ω)
  let P_G := Optimization.kerProjector G
  let S_inv := slackDiagInv (run.s k ω)
  let pPsi := (nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin
    (truePsi run.f (run.inp.theta k) (run.x k ω))
  obtain ⟨h1, h2⟩ := barrierLagrangianGrad_eq_proj reg k ω
  rw [h1.trans h2]
  have hPG : ‖P_G‖ ≤ 1 := Optimization.l2_opNorm_kerProjector_le_one G
  have hJt : ‖Jᵀ‖ ≤ Real.sqrt reg.kappa2A := by
    have htr : ‖Jᵀ‖ = ‖J‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose J
    rw [htr]
    exact reg.opNorm_jacobianH_le k ω
  have hprod : ‖P_G * Jᵀ * S_inv‖ ≤ Real.sqrt reg.kappa2A * ‖S_inv‖ := by
    have hPJ : ‖P_G * Jᵀ‖ ≤ Real.sqrt reg.kappa2A := by
      calc ‖P_G * Jᵀ‖ ≤ ‖P_G‖ * ‖Jᵀ‖ := Matrix.l2_opNorm_mul P_G Jᵀ
        _ ≤ 1 * Real.sqrt reg.kappa2A :=
            mul_le_mul hPG hJt (norm_nonneg _) zero_le_one
        _ = Real.sqrt reg.kappa2A := one_mul _
    calc ‖P_G * Jᵀ * S_inv‖
        ≤ ‖P_G * Jᵀ‖ * ‖S_inv‖ := Matrix.l2_opNorm_mul (P_G * Jᵀ) S_inv
      _ ≤ Real.sqrt reg.kappa2A * ‖S_inv‖ :=
          mul_le_mul_of_nonneg_right hPJ (norm_nonneg _)
  have ht1 : ‖P_G.toEuclideanLin (vfst pPsi)‖ ≤ 1 * ‖pPsi‖ := by
    calc ‖P_G.toEuclideanLin (vfst pPsi)‖
        ≤ ‖P_G‖ * ‖vfst pPsi‖ := norm_toEuclideanLin_le P_G (vfst pPsi)
      _ ≤ 1 * ‖pPsi‖ := mul_le_mul hPG (norm_vfst_le pPsi) (norm_nonneg _) zero_le_one
  have ht2 : ‖(P_G * Jᵀ * S_inv).toEuclideanLin (vsnd pPsi)‖ ≤
      (Real.sqrt reg.kappa2A * ‖S_inv‖) * ‖pPsi‖ := by
    calc ‖(P_G * Jᵀ * S_inv).toEuclideanLin (vsnd pPsi)‖
        ≤ ‖P_G * Jᵀ * S_inv‖ * ‖vsnd pPsi‖ := norm_toEuclideanLin_le _ (vsnd pPsi)
      _ ≤ (Real.sqrt reg.kappa2A * ‖S_inv‖) * ‖pPsi‖ :=
          mul_le_mul hprod (norm_vsnd_le pPsi) (norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  calc ‖P_G.toEuclideanLin (vfst pPsi) - (P_G * Jᵀ * S_inv).toEuclideanLin (vsnd pPsi)‖
      ≤ ‖P_G.toEuclideanLin (vfst pPsi)‖ +
          ‖(P_G * Jᵀ * S_inv).toEuclideanLin (vsnd pPsi)‖ := norm_sub_le _ _
    _ ≤ 1 * ‖pPsi‖ + (Real.sqrt reg.kappa2A * ‖S_inv‖) * ‖pPsi‖ := add_le_add ht1 ht2
    _ = (1 + Real.sqrt reg.kappa2A * ‖S_inv‖) * ‖pPsi‖ := by ring

/-- Sharp 4-block operator-norm bound comparing `barrierKKTResidual` at the closed-form multipliers
`(trueLambda, trueTau)` against the stationarity measure `Q_k`. -/
theorem norm_barrierKKTResidual_le_norm_Q {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
        (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω))
        (trueTau (run.inp.theta k) (run.s k ω))‖ ≤
      (1 + Real.sqrt reg.kappa2A * ‖slackDiagInv (run.s k ω)‖) * ‖run.Q k ω‖ := by
  let C : ℝ := 1 + Real.sqrt reg.kappa2A * ‖slackDiagInv (run.s k ω)‖
  let pPsi := (nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin
    (truePsi run.f (run.inp.theta k) (run.x k ω))
  let gLag := gradient run.f (run.x k ω) +
    (jacobianMatrix run.c (run.x k ω))ᵀ.toEuclideanLin
      (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)) +
    (jacobianMatrix run.h (run.x k ω))ᵀ.toEuclideanLin
      (trueTau (run.inp.theta k) (run.s k ω))
  have hC_ge_one : 1 ≤ C :=
    le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hC_nonneg : 0 ≤ C := zero_le_one.trans hC_ge_one
  have hgLag_le : ‖gLag‖ ≤ C * ‖pPsi‖ := norm_barrierLagrangianGrad_le_proj reg k ω
  have hgLag_sq : ‖gLag‖ ^ 2 ≤ C ^ 2 * ‖pPsi‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg _))).mpr hgLag_le
    rwa [mul_pow] at h
  have hC_sq_ge_one : 1 ≤ C ^ 2 := by nlinarith
  have hQ_sq : ‖run.Q k ω‖ ^ 2 =
      ‖pPsi‖ ^ 2 + (‖run.c (run.x k ω)‖ ^ 2 + ‖run.h (run.x k ω) + run.s k ω‖ ^ 2) := by
    rw [TRIPSQPRun.Q_def, trueStationarity_def, constraintResidual_def, norm_vcat_sq, norm_vcat_sq]
  have hsq :
      ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
          (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω))
          (trueTau (run.inp.theta k) (run.s k ω))‖ ^ 2 ≤
        (C * ‖run.Q k ω‖) ^ 2 := by
    rw [norm_barrierKKTResidual_trueMultipliers_sq, mul_pow, hQ_sq]
    have hrem : 0 ≤ ‖run.c (run.x k ω)‖ ^ 2 + ‖run.h (run.x k ω) + run.s k ω‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nonneg (norm_nonneg _))).mp hsq

/-- Uniform-bound specialization of `norm_barrierKKTResidual_le_norm_Q` under `‖S_k⁻¹‖ ≤ κS`. -/
theorem norm_barrierKKTResidual_le_of_slackDiagInv_le {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) {k : ℕ} {ω : Ω} {κS : ℝ}
    (hS : ‖slackDiagInv (run.s k ω)‖ ≤ κS) :
    ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
        (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω))
        (trueTau (run.inp.theta k) (run.s k ω))‖ ≤
      (1 + Real.sqrt reg.kappa2A * κS) * ‖run.Q k ω‖ := by
  refine (norm_barrierKKTResidual_le_norm_Q reg k ω).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg reg.kappa2A))

/-- Uniform trajectory upper bound on `‖Q_k‖` under `BarrierRegularity`. -/
theorem norm_Q_bdd_above {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    ‖run.Q k ω‖ ≤
      (reg.kappaGradF + run.inp.theta 0 * Real.sqrt n) +
        (reg.kappaC + reg.kappaH + reg.upsilonS) := by
  have hθ_pos : 0 ≤ run.inp.theta k := (run.inp.htheta_pos k).le
  have hpsi_le : ‖truePsi (n := n) run.f (run.inp.theta k) (run.x k ω)‖ ≤
      reg.kappaGradF + run.inp.theta 0 * Real.sqrt n := by
    calc ‖truePsi (n := n) run.f (run.inp.theta k) (run.x k ω)‖
        = ‖vcat (gradient run.f (run.x k ω)) (-(run.inp.theta k • onesVec n))‖ := by
          rw [truePsi_def]
      _ ≤ ‖gradient run.f (run.x k ω)‖ + ‖-(run.inp.theta k • onesVec n)‖ :=
          norm_vcat_le_add _ _
      _ = ‖gradient run.f (run.x k ω)‖ + run.inp.theta k * Real.sqrt n := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hθ_pos, norm_onesVec]
      _ ≤ reg.kappaGradF + run.inp.theta 0 * Real.sqrt n :=
          add_le_add (reg.hgradF_bdd k ω)
            (mul_le_mul_of_nonneg_right (run.inp.theta_le_theta_zero k) (Real.sqrt_nonneg _))
  have hpPsi_le :
      ‖(nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin
          (truePsi (n := n) run.f (run.inp.theta k) (run.x k ω))‖ ≤
        reg.kappaGradF + run.inp.theta 0 * Real.sqrt n := by
    calc ‖(nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin
            (truePsi (n := n) run.f (run.inp.theta k) (run.x k ω))‖
        ≤ ‖nullProjector run.c run.h (run.x k ω) (run.s k ω)‖ *
            ‖truePsi (n := n) run.f (run.inp.theta k) (run.x k ω)‖ := norm_toEuclideanLin_le _ _
      _ ≤ 1 * ‖truePsi (n := n) run.f (run.inp.theta k) (run.x k ω)‖ :=
          mul_le_mul_of_nonneg_right
            (by rw [nullProjector_def]; exact Optimization.l2_opNorm_kerProjector_le_one _)
            (norm_nonneg _)
      _ ≤ reg.kappaGradF + run.inp.theta 0 * Real.sqrt n := by rwa [one_mul]
  calc ‖run.Q k ω‖
      = ‖vcat ((nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin
          (truePsi (n := n) run.f (run.inp.theta k) (run.x k ω))) (run.vartheta k ω)‖ := by
        rw [TRIPSQPRun.Q_def, trueStationarity_def, TRIPSQPRun.vartheta_def]
    _ ≤ ‖(nullProjector run.c run.h (run.x k ω) (run.s k ω)).toEuclideanLin
          (truePsi (n := n) run.f (run.inp.theta k) (run.x k ω))‖ + ‖run.vartheta k ω‖ :=
        norm_vcat_le_add _ _
    _ ≤ (reg.kappaGradF + run.inp.theta 0 * Real.sqrt n) +
          (reg.kappaC + reg.kappaH + reg.upsilonS) :=
        add_le_add hpPsi_le (reg.norm_vartheta_le k ω)

private lemma bounded_and_cobounded_of_nonneg_le {u : ℕ → ℝ} (B : ℝ)
    (h0 : ∀ k, 0 ≤ u k) (hB : ∀ k, u k ≤ B) :
    IsBoundedUnder (· ≤ ·) atTop u ∧ IsCoboundedUnder (· ≤ ·) atTop u ∧
      IsBoundedUnder (· ≥ ·) atTop u ∧ IsCoboundedUnder (· ≥ ·) atTop u := by
  have hb_le : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨B, hB⟩
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, h0⟩
  exact ⟨hb_le, hb_ge.isCoboundedUnder_le, hb_ge, hb_le.isCoboundedUnder_flip⟩

/-- Non-vacuity filter-boundedness certificates (`IsBoundedUnder` and `IsCoboundedUnder` for both
`≤` and `≥`) for `fun k ↦ ‖run.Q k ω‖` along `atTop`. -/
theorem isBoundedUnder_norm_Q {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (ω : Ω) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖run.Q k ω‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖run.Q k ω‖) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖run.Q k ω‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖run.Q k ω‖) :=
  bounded_and_cobounded_of_nonneg_le _ (fun _ ↦ norm_nonneg _) (fun k ↦ norm_Q_bdd_above reg k ω)

/-- Non-vacuity filter-boundedness certificates (`IsBoundedUnder` and `IsCoboundedUnder` for both
`≤` and `≥`) for `fun k ↦ ‖barrierKKTResidual ...‖` under a pathwise uniform bound on
`‖S_k⁻¹‖`. -/
theorem isBoundedUnder_norm_barrierKKTResidual_of_slackDiagInv_le
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (ω : Ω) {κS : ℝ}
    (hS : ∀ k : ℕ, ‖slackDiagInv (run.s k ω)‖ ≤ κS) :
    let u := fun k ↦
      ‖barrierKKTResidual run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω)
        (trueLambda run.f run.c run.h (run.inp.theta k) (run.x k ω) (run.s k ω))
        (trueTau (run.inp.theta k) (run.s k ω))‖
    IsBoundedUnder (· ≤ ·) atTop u ∧ IsCoboundedUnder (· ≤ ·) atTop u ∧
      IsBoundedUnder (· ≥ ·) atTop u ∧ IsCoboundedUnder (· ≥ ·) atTop u := by
  intro u
  have hκS : 0 ≤ κS := (norm_nonneg _).trans (hS 0)
  have hC : 0 ≤ 1 + Real.sqrt reg.kappa2A * κS := by positivity
  let B : ℝ := (1 + Real.sqrt reg.kappa2A * κS) *
    ((reg.kappaGradF + run.inp.theta 0 * Real.sqrt n) +
      (reg.kappaC + reg.kappaH + reg.upsilonS))
  refine bounded_and_cobounded_of_nonneg_le B (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  exact (norm_barrierKKTResidual_le_of_slackDiagInv_le reg (hS k)).trans
    (mul_le_mul_of_nonneg_left (norm_Q_bdd_above reg k ω) hC)

/-! ### 3. Unconditional Subsequence LICQ to KKT Limit Theorem -/

private lemma continuous_gradient_of_contDiff_one {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (gradient g) := by
  have heq : gradient g =
      fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ g x) :=
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (hg.continuous_fderiv one_ne_zero)

private lemma continuous_coord_gradient {d k : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    (hc : ContDiff ℝ 1 c) (i : Fin k) :
    Continuous (gradient fun y ↦ c y i) :=
  continuous_gradient_of_contDiff_one ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hc)

private lemma tendsto_blocks_of_barrierKKTResidual_tendsto_zero {d m n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (θ : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ → EuclideanSpace ℝ (Fin n))
    (hRes : Tendsto (fun j ↦
      ‖barrierKKTResidual f c h (θ j) (x j) (s j)
        (trueLambda f c h (θ j) (x j) (s j)) (trueTau (θ j) (s j))‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ gradient f (x j) +
        (jacobianMatrix c (x j))ᵀ.toEuclideanLin (trueLambda f c h (θ j) (x j) (s j)) +
        (jacobianMatrix h (x j))ᵀ.toEuclideanLin (trueTau (θ j) (s j))) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ c (x j)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ h (x j) + s j) atTop (𝓝 0) := by
  let R := fun j ↦ barrierKKTResidual f c h (θ j) (x j) (s j)
    (trueLambda f c h (θ j) (x j) (s j)) (trueTau (θ j) (s j))
  refine ⟨?_, ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hRes
    have heq : gradient f (x j) +
        (jacobianMatrix c (x j))ᵀ.toEuclideanLin (trueLambda f c h (θ j) (x j) (s j)) +
        (jacobianMatrix h (x j))ᵀ.toEuclideanLin (trueTau (θ j) (s j)) =
        vfst (vfst (R j)) := by
      dsimp only [R]; rw [barrierKKTResidual_def, vfst_vcat, vfst_vcat]
    rw [heq]
    exact (norm_vfst_le _).trans (norm_vfst_le _)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hRes
    have heq : c (x j) = vfst (vsnd (R j)) := by
      dsimp only [R]; rw [barrierKKTResidual_def, vsnd_vcat, vfst_vcat]
    rw [heq]
    exact (norm_vfst_le _).trans (norm_vsnd_le _)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hRes
    have heq : h (x j) + s j = vsnd (vsnd (R j)) := by
      dsimp only [R]; rw [barrierKKTResidual_def, vsnd_vcat, vsnd_vcat]
    rw [heq]
    exact (norm_vsnd_le _).trans (norm_vsnd_le _)

private lemma tendsto_of_injective_clm_limit {κ : Type*} [Finite κ] {d : ℕ}
    {Tseq : ℕ → (κ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {TStar : (κ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hT_lim : Tendsto Tseq atTop (𝓝 TStar))
    (hT_inj : Function.Injective TStar)
    {u : ℕ → κ → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hTu_lim : Tendsto (fun j ↦ Tseq j (u j)) atTop (𝓝 y)) :
    ∃ uStar : κ → ℝ, Tendsto u atTop (𝓝 uStar) ∧ TStar uStar = y := by
  cases nonempty_fintype κ
  have hker : LinearMap.ker TStar.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hT_inj
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective TStar.toLinearMap hker
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] (κ → ℝ) := L₀.toContinuousLinearMap
  have hL_left : ∀ v : κ → ℝ, L (TStar v) = v := fun v ↦
    congrArg (fun f : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) ↦ f v) hL₀
  let M : ℝ := max ‖L‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h_coercive : ∀ v : κ → ℝ, M⁻¹ * ‖v‖ ≤ ‖TStar v‖ := by
    intro v
    have hv : ‖v‖ ≤ M * ‖TStar v‖ := calc
      ‖v‖ = ‖L (TStar v)‖ := by rw [hL_left v]
      _ ≤ ‖L‖ * ‖TStar v‖ := L.le_opNorm (TStar v)
      _ ≤ M * ‖TStar v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact (inv_mul_le_iff₀ hM_pos).mpr hv
  have hdiff_norm : Tendsto (fun j ↦ ‖Tseq j - TStar‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hT_lim)
  have hev_op : ∀ᶠ j in atTop, ‖Tseq j - TStar‖ ≤ (2 * M)⁻¹ :=
    hdiff_norm.eventually (Iic_mem_nhds (inv_pos.mpr (by positivity)))
  have hev_rhs : ∀ᶠ j in atTop, ‖Tseq j (u j)‖ ≤ ‖y‖ + 1 :=
    (hTu_lim.norm).eventually (Iic_mem_nhds (by linarith))
  let B : ℝ := 2 * M * (‖y‖ + 1)
  have hev_u_bdd : ∀ᶠ j in atTop, ‖u j‖ ≤ B := by
    filter_upwards [hev_op, hev_rhs] with j hop hrhs
    have htri : ‖TStar (u j)‖ ≤ ‖Tseq j (u j)‖ + ‖(Tseq j - TStar) (u j)‖ := by
      have heq : TStar (u j) = Tseq j (u j) - (Tseq j - TStar) (u j) := by simp
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    have hstep : M⁻¹ * ‖u j‖ ≤ (‖y‖ + 1) + (2 * M)⁻¹ * ‖u j‖ := calc
      M⁻¹ * ‖u j‖ ≤ ‖TStar (u j)‖ := h_coercive (u j)
      _ ≤ ‖Tseq j (u j)‖ + ‖(Tseq j - TStar) (u j)‖ := htri
      _ ≤ (‖y‖ + 1) + ‖Tseq j - TStar‖ * ‖u j‖ :=
          add_le_add hrhs ((Tseq j - TStar).le_opNorm (u j))
      _ ≤ (‖y‖ + 1) + (2 * M)⁻¹ * ‖u j‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    have hhalf : (2 * M)⁻¹ * ‖u j‖ ≤ ‖y‖ + 1 := by
      have hsub_eq : M⁻¹ * ‖u j‖ - (2 * M)⁻¹ * ‖u j‖ = (2 * M)⁻¹ * ‖u j‖ := by
        field_simp [hM_pos.ne']; ring
      linarith
    exact (inv_mul_le_iff₀ (by positivity : 0 < 2 * M)).mp hhalf
  have hpert_zero : Tendsto (fun j ↦ (Tseq j - TStar) (u j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hB_zero : Tendsto (fun j ↦ ‖Tseq j - TStar‖ * B) atTop (𝓝 0) := by
      simpa using hdiff_norm.mul_const B
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB_zero
    filter_upwards [hev_u_bdd] with j hub
    exact ((Tseq j - TStar).le_opNorm (u j)).trans
      (mul_le_mul_of_nonneg_left hub (norm_nonneg _))
  have hTStar_u : Tendsto (fun j ↦ TStar (u j)) atTop (𝓝 y) := by
    have heq : (fun j ↦ TStar (u j)) = fun j ↦ Tseq j (u j) - (Tseq j - TStar) (u j) := by
      ext j; simp
    rw [heq]
    simpa using hTu_lim.sub hpert_zero
  let uStar : κ → ℝ := L y
  have hu_lim : Tendsto u atTop (𝓝 uStar) := by
    have hcomp := (L.continuous.tendsto y).comp hTStar_u
    simpa only [Function.comp_def, hL_left] using hcomp
  have hTuStar : TStar uStar = y :=
    tendsto_nhds_unique ((TStar.continuous.tendsto uStar).comp hu_lim) hTStar_u
  exact ⟨uStar, hu_lim, hTuStar⟩

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j t hjt ih =>
      rw [show (fun a ↦ ∑ i ∈ insert j t, f i a) =
        fun a ↦ f j a + ∑ i ∈ t, f i a by ext a; exact Finset.sum_insert hjt]
      exact (hf j (Finset.mem_insert_self j t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset_zero {α β ι : Type*} {l : Filter α}
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j t hjt ih =>
      rw [show (fun a ↦ ∑ i ∈ insert j t, f i a) =
        fun a ↦ f j a + ∑ i ∈ t, f i a by ext a; exact Finset.sum_insert hjt]
      have hsum := (hf j (Finset.mem_insert_self j t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      rwa [add_zero] at hsum

private noncomputable def activeConstraintMap {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin d))
    [DecidablePred fun i : Fin n ↦ h xStar i = 0]
    (x : EuclideanSpace ℝ (Fin d)) :
    ((Fin m ⊕ {i : Fin n // h xStar i = 0}) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ q : Fin m ⊕ {i : Fin n // h xStar i = 0},
    (ContinuousLinearMap.proj q).smulRight
      (Sum.elim (fun i : Fin m ↦ gradient (fun y ↦ c y i) x)
        (fun r : {i : Fin n // h xStar i = 0} ↦ gradient (fun y ↦ h y r.1) x) q)

private lemma activeConstraintMap_apply {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (xStar x : EuclideanSpace ℝ (Fin d))
    [DecidablePred fun i : Fin n ↦ h xStar i = 0]
    (u : (Fin m ⊕ {i : Fin n // h xStar i = 0}) → ℝ) :
    activeConstraintMap c h xStar x u =
      ∑ q : Fin m ⊕ {i : Fin n // h xStar i = 0},
        u q • Sum.elim (fun i : Fin m ↦ gradient (fun y ↦ c y i) x)
          (fun r : {i : Fin n // h xStar i = 0} ↦ gradient (fun y ↦ h y r.1) x) q := by
  simp [activeConstraintMap]

private lemma continuous_activeConstraintMap {d m n : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hc : ContDiff ℝ 1 c) (hh : ContDiff ℝ 1 h)
    (xStar : EuclideanSpace ℝ (Fin d))
    [DecidablePred fun i : Fin n ↦ h xStar i = 0] :
    Continuous (activeConstraintMap c h xStar) := by
  refine continuous_sum_finset Finset.univ fun q _ ↦ ?_
  let S := ContinuousLinearMap.smulRightL ℝ
    ((Fin m ⊕ {i : Fin n // h xStar i = 0}) → ℝ) (EuclideanSpace ℝ (Fin d))
    (ContinuousLinearMap.proj q)
  refine S.continuous.comp ?_
  cases q with
  | inl i => exact continuous_coord_gradient hc i
  | inr r => exact continuous_coord_gradient hh r.1

private lemma injective_activeConstraintMap_of_hasActiveLICQ {d m n : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin d)}
    [DecidablePred fun i : Fin n ↦ h xStar i = 0]
    (hLICQ : HasActiveLICQ c h xStar) :
    Function.Injective (activeConstraintMap c h xStar xStar) := by
  rw [hasActiveLICQ_def] at hLICQ
  intro u₁ u₂ heq
  have hsub : activeConstraintMap c h xStar xStar (u₁ - u₂) = 0 := by
    rw [map_sub, heq, sub_self]
  rw [activeConstraintMap_apply] at hsub
  have hli := (Fintype.linearIndependent_iff.mp hLICQ) (u₁ - u₂) hsub
  ext q
  exact sub_eq_zero.mp (hli q)

private lemma transpose_jacobian_eq_activeConstraintMap_add_inactive {d m n : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hc : ContDiff ℝ 1 c) (hh : ContDiff ℝ 1 h)
    (xStar x : EuclideanSpace ℝ (Fin d))
    [DecidablePred fun i : Fin n ↦ h xStar i = 0]
    (lam : EuclideanSpace ℝ (Fin m)) (tau : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix c x)ᵀ.toEuclideanLin lam + (jacobianMatrix h x)ᵀ.toEuclideanLin tau =
      activeConstraintMap c h xStar x
        (Sum.elim lam.ofLp (fun r : {i : Fin n // h xStar i = 0} ↦ tau r.1)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ h xStar i = 0),
          tau i • gradient (fun y ↦ h y i) x := by
  rw [toEuclideanLin_transpose_jacobianMatrix_apply (hc.differentiable one_ne_zero x),
    toEuclideanLin_transpose_jacobianMatrix_apply (hh.differentiable one_ne_zero x),
    activeConstraintMap_apply, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hsplit :
      (∑ i : Fin n, tau i • gradient (fun y ↦ h y i) x) =
        (∑ r : {i : Fin n // h xStar i = 0}, tau r.1 • gradient (fun y ↦ h y r.1) x) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ h xStar i = 0),
            tau i • gradient (fun y ↦ h y i) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ h xStar i = 0)]
    congr 1
    exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin n ↦ h xStar i = 0))
      (p := fun i : Fin n ↦ h xStar i = 0) (fun _ ↦ by simp)
      (fun i ↦ tau i • gradient (fun y ↦ h y i) x)
  rw [hsplit, add_assoc]

/-- Subsequence convergence to primal-dual KKT multipliers under LICQ: along any subsequence `φ`
with `‖barrierKKTResidual ... (φ l)‖ → 0`, any cluster point `xStar` of `x_{φ(l)}` satisfying
`HasActiveLICQ` admits a further subsequence `φ ∘ ψ` along which `(x, trueLambda, trueTau)`
converges to `(xStar, lamStar, tauStar)` satisfying both `IsKKTTriple` and
`Optimization.NonlinearProgram.IsKKTPoint`. -/
theorem exists_subseq_tendsto_kkt_of_barrierKKTResidual_tendsto_zero
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (ω : Ω)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hRes : Tendsto (fun l ↦
      ‖barrierKKTResidual run.f run.c run.h (run.inp.theta (φ l)) (run.x (φ l) ω) (run.s (φ l) ω)
        (trueLambda run.f run.c run.h (run.inp.theta (φ l)) (run.x (φ l) ω) (run.s (φ l) ω))
        (trueTau (run.inp.theta (φ l)) (run.s (φ l) ω))‖) atTop (𝓝 0))
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : MapClusterPt xStar atTop (fun l ↦ run.x (φ l) ω))
    (hLICQ : HasActiveLICQ run.c run.h xStar) :
    ∃ (ψ : ℕ → ℕ) (lamStar : EuclideanSpace ℝ (Fin m)) (tauStar : EuclideanSpace ℝ (Fin n)),
      StrictMono ψ ∧
        Tendsto (fun j ↦ run.x (φ (ψ j)) ω) atTop (𝓝 xStar) ∧
        Tendsto (fun j ↦ trueLambda run.f run.c run.h (run.inp.theta (φ (ψ j)))
          (run.x (φ (ψ j)) ω) (run.s (φ (ψ j)) ω)) atTop (𝓝 lamStar) ∧
        Tendsto (fun j ↦ trueTau (run.inp.theta (φ (ψ j))) (run.s (φ (ψ j)) ω))
          atTop (𝓝 tauStar) ∧
        IsKKTTriple run.f run.c run.h xStar lamStar tauStar ∧
        (toNonlinearProgram run.f run.c run.h).IsKKTPoint xStar lamStar.ofLp tauStar.ofLp := by
  classical
  obtain ⟨ψ, hψ, hx_lim⟩ := subseq_tendsto_of_neBot hxStar
  let k : ℕ → ℕ := fun j ↦ φ (ψ j)
  have hk_mono : StrictMono k := hφ.comp hψ
  have hx_k : Tendsto (fun j ↦ run.x (k j) ω) atTop (𝓝 xStar) := hx_lim
  have hθ_k : Tendsto (fun j ↦ run.inp.theta (k j)) atTop (𝓝 0) :=
    run.inp.htheta_tendsto.comp hk_mono.tendsto_atTop
  obtain ⟨hgrad_lim, hc_lim, hhs_lim⟩ :=
    tendsto_blocks_of_barrierKKTResidual_tendsto_zero run.f run.c run.h
      (fun j ↦ run.inp.theta (k j)) (fun j ↦ run.x (k j) ω) (fun j ↦ run.s (k j) ω)
      (hRes.comp hψ.tendsto_atTop)
  have hc_star : run.c xStar = 0 :=
    tendsto_nhds_unique ((reg.hc_c1.continuous.tendsto xStar).comp hx_k) hc_lim
  have hs_lim : Tendsto (fun j ↦ run.s (k j) ω) atTop (𝓝 (-run.h xStar)) := by
    have heq : (fun j ↦ run.s (k j) ω) =
        fun j ↦ (run.h (run.x (k j) ω) + run.s (k j) ω) - run.h (run.x (k j) ω) := by
      ext j; abel_nf
    rw [heq]
    simpa using hhs_lim.sub ((reg.hh_c1.continuous.tendsto xStar).comp hx_k)
  have hs_coord_lim : ∀ i : Fin n,
      Tendsto (fun j ↦ run.s (k j) ω i) atTop (𝓝 (-run.h xStar i)) := fun i ↦
    ((EuclideanSpace.proj i).continuous.tendsto (-run.h xStar)).comp hs_lim
  have hh_star : ∀ i : Fin n, run.h xStar i ≤ 0 := by
    intro i
    have hneg : 0 ≤ -run.h xStar i :=
      ge_of_tendsto' (hs_coord_lim i) fun j ↦
        ((run.slack_pos_and_fraction_to_boundary (k j) ω).1.pos i).le
    linarith
  have htau_inact : ∀ i : Fin n, run.h xStar i ≠ 0 →
      Tendsto (fun j ↦ trueTau (run.inp.theta (k j)) (run.s (k j) ω) i) atTop (𝓝 0) := by
    intro i hi
    have heq : (fun j ↦ trueTau (run.inp.theta (k j)) (run.s (k j) ω) i) =
        fun j ↦ run.inp.theta (k j) * (run.s (k j) ω i)⁻¹ := by
      ext j; exact trueTau_apply _ _ i
    rw [heq]
    simpa using hθ_k.mul ((hs_coord_lim i).inv₀ (neg_ne_zero.mpr hi))
  let A := {i : Fin n // run.h xStar i = 0}
  let κ := Fin m ⊕ A
  let T := activeConstraintMap run.c run.h xStar
  let lamSeq := fun j ↦ trueLambda run.f run.c run.h (run.inp.theta (k j))
    (run.x (k j) ω) (run.s (k j) ω)
  let tauSeq := fun j ↦ trueTau (run.inp.theta (k j)) (run.s (k j) ω)
  let uSeq : ℕ → κ → ℝ := fun j ↦ Sum.elim (lamSeq j).ofLp (fun r : A ↦ tauSeq j r.1)
  let inactSet : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ ¬ run.h xStar i = 0)
  let inactSum : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦
    ∑ i ∈ inactSet, tauSeq j i • gradient (fun y ↦ run.h y i) (run.x (k j) ω)
  have hinact_lim : Tendsto inactSum atTop (𝓝 0) := by
    refine tendsto_sum_finset_zero inactSet fun i hi ↦ ?_
    have hi_ne : run.h xStar i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hg_i := ((continuous_coord_gradient reg.hh_c1 i).tendsto xStar).comp hx_k
    have hsmul := (htau_inact i hi_ne).smul hg_i
    rwa [zero_smul] at hsmul
  have hTu_lim : Tendsto (fun j ↦ T (run.x (k j) ω) (uSeq j)) atTop
      (𝓝 (-gradient run.f xStar)) := by
    have hf_lim := ((continuous_gradient_of_contDiff_one reg.hf_c1).tendsto xStar).comp hx_k
    have heq : (fun j ↦ T (run.x (k j) ω) (uSeq j)) = fun j ↦
        (gradient run.f (run.x (k j) ω) +
          (jacobianMatrix run.c (run.x (k j) ω))ᵀ.toEuclideanLin (lamSeq j) +
          (jacobianMatrix run.h (run.x (k j) ω))ᵀ.toEuclideanLin (tauSeq j)) -
          gradient run.f (run.x (k j) ω) - inactSum j := by
      funext j
      rw [add_assoc (gradient run.f (run.x (k j) ω)),
        transpose_jacobian_eq_activeConstraintMap_add_inactive reg.hc_c1 reg.hh_c1 xStar]
      dsimp only [A, κ, T, uSeq, inactSet, inactSum]
      abel_nf
    rw [heq]
    simpa using (hgrad_lim.sub hf_lim).sub hinact_lim
  obtain ⟨uStar, hu_lim, hTuStar⟩ :=
    tendsto_of_injective_clm_limit
      (((continuous_activeConstraintMap reg.hc_c1 reg.hh_c1 xStar).tendsto xStar).comp hx_k)
      (injective_activeConstraintMap_of_hasActiveLICQ hLICQ) hTu_lim
  let lamStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ uStar (Sum.inl i))
  let tauStar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ if hi : run.h xStar i = 0 then uStar (Sum.inr ⟨i, hi⟩) else 0)
  have hu_coord : ∀ q : κ, Tendsto (fun j ↦ uSeq j q) atTop (𝓝 (uStar q)) :=
    tendsto_pi_nhds.mp hu_lim
  have hlam_lim : Tendsto lamSeq atTop (𝓝 lamStar) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.tendsto lamStar.ofLp).comp
      (tendsto_pi_nhds.mpr fun i ↦ hu_coord (Sum.inl i))
  have htau_coord_lim : ∀ i : Fin n, Tendsto (fun j ↦ tauSeq j i) atTop (𝓝 (tauStar i)) := by
    intro i
    by_cases hi : run.h xStar i = 0
    · simpa [uSeq, tauStar, hi] using hu_coord (Sum.inr ⟨i, hi⟩)
    · simpa [tauSeq, tauStar, hi] using htau_inact i hi
  have htau_lim : Tendsto tauSeq atTop (𝓝 tauStar) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto tauStar.ofLp).comp
      (tendsto_pi_nhds.mpr htau_coord_lim)
  have htau_nonneg : ∀ i : Fin n, 0 ≤ tauStar i := fun i ↦
    ge_of_tendsto' (htau_coord_lim i) fun j ↦ by
      rw [show tauSeq j i = run.inp.theta (k j) * (run.s (k j) ω i)⁻¹ from trueTau_apply _ _ i]
      exact mul_nonneg (run.inp.htheta_pos (k j)).le
        (inv_nonneg.mpr ((run.slack_pos_and_fraction_to_boundary (k j) ω).1.pos i).le)
  have hcompl : ∀ i : Fin n, tauStar i * run.h xStar i = 0 := fun i ↦ by
    change (if hi : run.h xStar i = 0 then uStar (Sum.inr ⟨i, hi⟩) else 0) * run.h xStar i = 0
    split_ifs with hi <;> simp [hi]
  have hstat :
      gradient run.f xStar + (jacobianMatrix run.c xStar)ᵀ.toEuclideanLin lamStar +
        (jacobianMatrix run.h xStar)ᵀ.toEuclideanLin tauStar = 0 := by
    have hu_eq : Sum.elim lamStar.ofLp (fun r : A ↦ tauStar r.1) = uStar := by
      ext q; cases q with
      | inl _ => rfl
      | inr r => simp [tauStar, r.2]
    have hinact_zero : ∑ i ∈ inactSet, tauStar i • gradient (fun y ↦ run.h y i) xStar = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi_ne : ¬ run.h xStar i = 0 := (Finset.mem_filter.mp hi).2
        simp [tauStar, hi_ne]
    rw [add_assoc,
      transpose_jacobian_eq_activeConstraintMap_add_inactive reg.hc_c1 reg.hh_c1 xStar,
      hu_eq, hinact_zero, add_zero, show activeConstraintMap run.c run.h xStar xStar uStar =
        -gradient run.f xStar from hTuStar, add_neg_cancel]
  have hkkt_triple : IsKKTTriple run.f run.c run.h xStar lamStar tauStar := by
    rw [isKKTTriple_def]
    exact ⟨hstat, hc_star, hh_star, htau_nonneg, hcompl⟩
  have hkkt_point :
      (toNonlinearProgram run.f run.c run.h).IsKKTPoint xStar lamStar.ofLp tauStar.ofLp :=
    (isKKTTriple_iff_isKKTPoint run.f (reg.hc_c1.differentiable one_ne_zero xStar)
      (reg.hh_c1.differentiable one_ne_zero xStar) lamStar tauStar).mp hkkt_triple
  exact ⟨ψ, lamStar, tauStar, hψ, hx_k, hlam_lim, htau_lim, hkkt_triple, hkkt_point⟩

/-- Unconditional subsequence LICQ to KKT limit theorem: along any subsequence `φ` with
`‖barrierKKTResidual ... (φ l)‖ → 0`, any cluster point `xStar` of `x_{φ(l)}` satisfying
`HasActiveLICQ` is a KKT point of `toNonlinearProgram run.f run.c run.h` with primal-dual
multipliers `(lamStar, tauStar)` satisfying `IsKKTTriple`. -/
theorem isKKTTriple_of_subseq_barrierKKTResidual_tendsto_zero
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (ω : Ω)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hRes : Tendsto (fun l ↦
      ‖barrierKKTResidual run.f run.c run.h (run.inp.theta (φ l)) (run.x (φ l) ω) (run.s (φ l) ω)
        (trueLambda run.f run.c run.h (run.inp.theta (φ l)) (run.x (φ l) ω) (run.s (φ l) ω))
        (trueTau (run.inp.theta (φ l)) (run.s (φ l) ω))‖) atTop (𝓝 0))
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : MapClusterPt xStar atTop (fun l ↦ run.x (φ l) ω))
    (hLICQ : HasActiveLICQ run.c run.h xStar) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (tauStar : EuclideanSpace ℝ (Fin n)),
      IsKKTTriple run.f run.c run.h xStar lamStar tauStar ∧
        (toNonlinearProgram run.f run.c run.h).IsKKTPoint xStar lamStar.ofLp tauStar.ofLp := by
  obtain ⟨_, lamStar, tauStar, _, _, _, _, hkkt_triple, hkkt_point⟩ :=
    exists_subseq_tendsto_kkt_of_barrierKKTResidual_tendsto_zero reg ω hφ hRes hxStar hLICQ
  exact ⟨lamStar, tauStar, hkkt_triple, hkkt_point⟩

/-- Variant of `isKKTTriple_of_subseq_barrierKKTResidual_tendsto_zero` formulated directly with
`Optimization.NonlinearProgram.HasLICQ`. -/
theorem isKKTPoint_of_subseq_barrierKKTResidual_tendsto_zero
    {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) (ω : Ω)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hRes : Tendsto (fun l ↦
      ‖barrierKKTResidual run.f run.c run.h (run.inp.theta (φ l)) (run.x (φ l) ω) (run.s (φ l) ω)
        (trueLambda run.f run.c run.h (run.inp.theta (φ l)) (run.x (φ l) ω) (run.s (φ l) ω))
        (trueTau (run.inp.theta (φ l)) (run.s (φ l) ω))‖) atTop (𝓝 0))
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : MapClusterPt xStar atTop (fun l ↦ run.x (φ l) ω))
    (hLICQ : (toNonlinearProgram run.f run.c run.h).HasLICQ xStar) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (tauStar : EuclideanSpace ℝ (Fin n)),
      IsKKTTriple run.f run.c run.h xStar lamStar tauStar ∧
        (toNonlinearProgram run.f run.c run.h).IsKKTPoint xStar lamStar.ofLp tauStar.ofLp :=
  isKKTTriple_of_subseq_barrierKKTResidual_tendsto_zero reg ω hφ hRes hxStar
    ((hasActiveLICQ_iff_hasLICQ run.f run.c run.h xStar).mpr hLICQ)

end Papers.arxiv_2603_10230
