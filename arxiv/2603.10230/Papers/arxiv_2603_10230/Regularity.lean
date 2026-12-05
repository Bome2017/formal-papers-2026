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

public import Papers.arxiv_2603_10230.Algorithm

import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm

/-!
# Standing Regularity Assumptions, Operator Bounds, and Trial-Step Identities

Convergence-analysis assumptions, matrix/slack operator-norm consequences, and normal-tangential
trial-step identities for the TR-IP-SSQP method of Fang, Kim, Na, Demmel, and Lavaei
(`arXiv:2603.10230v1`, Section 4):

1. **Standing assumptions**: `BarrierRegularity`, `MeritStabilizes`, and `HasBoundedGradError`.
2. **Operator-norm and slack bounds**: valid consequences of `κ_{1,A} I ≼ A_k A_kᵀ ≼ κ_{2,A} I`
   (`gramBounds_jacobianC`, `injective_transpose_jacobianC`, `opNorm_jacobianC_le`,
   `opNorm_jacobianH_le`, `opNorm_slackDiag_le`, `opNorm_transpose_inv_jacobianC_le`,
   `norm_slack_le_upsilonS`, `norm_vartheta_le`, `norm_vDir_le`, `opNorm_barW_le`).
3. **Normal-tangential step identities**: closed-form null-space projector `nullProjector_eq`,
   linearized constraint decrease `vartheta_add_mul_dTilde`, and Pythagorean trial-step bound
   `norm_dTilde_le_delta`.

## Main declarations

- `Papers.arxiv_2603_10230.BarrierRegularity`, `MeritStabilizes`, `HasBoundedGradError`
- `Papers.arxiv_2603_10230.BarrierRegularity.gramBounds_jacobianC`,
  `injective_transpose_jacobianC`, `opNorm_jacobianC_le`, `opNorm_jacobianH_le`,
  `opNorm_slackDiag_le`, `opNorm_transpose_inv_jacobianC_le`, `norm_slack_le_upsilonS`,
  `norm_vartheta_le`, `norm_vDir_le`, `vartheta_add_mul_dTilde`
- `Papers.arxiv_2603_10230.TRIPSQPRun.norm_dTilde_le_delta`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec4.tex`, `sec4_merit_parameter.tex`):

- `sec4.tex:6-9`: `BarrierRegularity`.
- `sec4.tex:12-16`: `gramBounds_jacobianC` through
  `norm_slack_le_upsilonS`.
- `sec4.tex:21-23`: `MeritStabilizes`.
- `sec4_merit_parameter.tex:8-10`: `HasBoundedGradError`.

## Formalization notes

In `sec4.tex:14`, `κ_{1,A} I ≼ A_k A_kᵀ ≼ κ_{2,A} I` implies all stated
bounds on `‖G_k‖`, `‖J_k‖`, `‖S_k‖`, `‖G_kᵀ (G_k G_kᵀ)⁻¹‖`, and `‖s_k‖`, whereas
`‖S_k⁻¹‖ ≤ 1 / √κ_{1,A}` does not follow because `(A_k A_kᵀ)_{22} = J_k J_kᵀ + S_k²`; see
`Papers/arxiv_2603_10230/Counterexamples.lean` and `Papers/arxiv_2603_10230/README.md`.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Standing Assumptions of Section 4 -/

/-- Standing regularity and boundedness conditions for a TR-IP-SSQP trajectory. -/
structure BarrierRegularity {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) where
  /-- Open convex primal domain containing all iterates `x_k` and trial points `x_{s_k}`. -/
  domX : Set (EuclideanSpace ℝ (Fin d))
  /-- Openness of `domX`. -/
  hdomX_open : IsOpen domX
  /-- Convexity of `domX`. -/
  hdomX_convex : Convex ℝ domX
  /-- Iterates and trial points remain in `domX`. -/
  hx_mem : ∀ (k : ℕ) (ω : Ω), run.x k ω ∈ domX ∧ run.xTrial k ω ∈ domX
  /-- Continuous differentiability of `f`. -/
  hf_c1 : ContDiff ℝ 1 run.f
  /-- Continuous differentiability of `c`. -/
  hc_c1 : ContDiff ℝ 1 run.c
  /-- Continuous differentiability of `h`. -/
  hh_c1 : ContDiff ℝ 1 run.h
  /-- Lower bound `f_inf` on `f` over `domX`. -/
  fInf : ℝ
  /-- Objective lower bound `f_inf ≤ f(x)` for `x ∈ domX`. -/
  hf_lower : ∀ x ∈ domX, fInf ≤ run.f x
  /-- Lipschitz constant `L_{∇f} ≥ 0` of `∇f` on `domX`. -/
  LGradF : ℝ
  /-- Lipschitz constant `L_G ≥ 0` of `G` on `domX`. -/
  LG : ℝ
  /-- Lipschitz constant `L_J ≥ 0` of `J` on `domX`. -/
  LJ : ℝ
  /-- Nonnegativity `0 ≤ L_{∇f}`. -/
  hLGradF_nonneg : 0 ≤ LGradF
  /-- Nonnegativity `0 ≤ L_G`. -/
  hLG_nonneg : 0 ≤ LG
  /-- Nonnegativity `0 ≤ L_J`. -/
  hLJ_nonneg : 0 ≤ LJ
  /-- Lipschitz continuity of `∇f` on `domX`. -/
  hlip_gradF : ∀ y ∈ domX, ∀ z ∈ domX, ‖gradient run.f y - gradient run.f z‖ ≤ LGradF * ‖y - z‖
  /-- Lipschitz continuity of `G(x) = jacobianMatrix c x` on `domX`. -/
  hlip_G : ∀ y ∈ domX, ∀ z ∈ domX,
    ‖jacobianMatrix run.c y - jacobianMatrix run.c z‖ ≤ LG * ‖y - z‖
  /-- Lipschitz continuity of `J(x) = jacobianMatrix h x` on `domX`. -/
  hlip_J : ∀ y ∈ domX, ∀ z ∈ domX,
    ‖jacobianMatrix run.h y - jacobianMatrix run.h z‖ ≤ LJ * ‖y - z‖
  /-- Uniform bound `κ_c` on `‖c_k‖`. -/
  kappaC : ℝ
  /-- Uniform bound `κ_h` on `‖h_k‖`. -/
  kappaH : ℝ
  /-- Uniform bound `κ_{∇f}` on `‖∇f_k‖`. -/
  kappaGradF : ℝ
  /-- Nonnegativity `0 ≤ κ_c`. -/
  hkappaC_nonneg : 0 ≤ kappaC
  /-- Nonnegativity `0 ≤ κ_h`. -/
  hkappaH_nonneg : 0 ≤ kappaH
  /-- Nonnegativity `0 ≤ κ_{∇f}`. -/
  hkappaGradF_nonneg : 0 ≤ kappaGradF
  /-- Uniform equality-constraint bound `‖c_k‖ ≤ κ_c`. -/
  hc_bdd : ∀ (k : ℕ) (ω : Ω), ‖run.c (run.x k ω)‖ ≤ kappaC
  /-- Uniform inequality-constraint bound `‖h_k‖ ≤ κ_h`. -/
  hh_bdd : ∀ (k : ℕ) (ω : Ω), ‖run.h (run.x k ω)‖ ≤ kappaH
  /-- Uniform objective-gradient bound `‖∇f_k‖ ≤ κ_{∇f}`. -/
  hgradF_bdd : ∀ (k : ℕ) (ω : Ω), ‖gradient run.f (run.x k ω)‖ ≤ kappaGradF
  /-- Lower singular-value-squared constant `κ_{1,A} > 0` for `A_k A_kᵀ`. -/
  kappa1A : ℝ
  /-- Upper singular-value-squared constant `κ_{2,A} > 0` for `A_k A_kᵀ`. -/
  kappa2A : ℝ
  /-- Positivity `0 < κ_{1,A}`. -/
  hkappa1A_pos : 0 < kappa1A
  /-- Positivity `0 < κ_{2,A}`. -/
  hkappa2A_pos : 0 < kappa2A
  /-- Uniform Gram bounds `κ_{1,A} I ≼ A_k A_kᵀ ≼ κ_{2,A} I`. -/
  hgram_A : ∀ (k : ℕ) (ω : Ω), Optimization.HasGramBounds (run.A k ω) kappa1A kappa2A
  /-- Uniform Hessian bound `κ_B ≥ 1`. -/
  kappaB : ℝ
  /-- Lower bound `1 ≤ κ_B`. -/
  hkappaB_ge_one : 1 ≤ kappaB
  /-- Uniform Hessian norm bound `‖H̄_k‖ ≤ κ_B`. -/
  hbarH_bdd : ∀ (k : ℕ) (ω : Ω), ‖run.barH k ω‖ ≤ kappaB

/-- Merit-parameter stabilization: pathwise finite index `KBar ω` and deterministic
upper bound `muHat > 0` such that for all `k ≥ KBar ω`, `μ̄_k(ω) = μ̄_{KBar(ω)}(ω) ≤ muHat` with
the merit-parameter threshold condition holding without further updates. -/
def MeritStabilizes {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (KBar : Ω → ℕ) (muHat : ℝ) : Prop :=
  0 < muHat ∧
    ∀ (ω : Ω) (k : ℕ), KBar ω ≤ k →
      run.barMu k ω = run.barMu (KBar ω) ω ∧
        run.barMu (KBar ω) ω ≤ muHat ∧
        (run.acc1At k ω → run.predVal k ω ≤ run.predThreshAt k ω)

theorem meritStabilizes_def {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (KBar : Ω → ℕ) (muHat : ℝ) :
    MeritStabilizes run KBar muHat =
      (0 < muHat ∧
        ∀ (ω : Ω) (k : ℕ), KBar ω ≤ k →
          run.barMu k ω = run.barMu (KBar ω) ω ∧
            run.barMu (KBar ω) ω ≤ muHat ∧
            (run.acc1At k ω → run.predVal k ω ≤ run.predThreshAt k ω)) := by rfl

/-- Uniformly bounded stochastic gradient error `‖∇f_k - ḡ_k‖ ≤ M` with `M > 0`. -/
def HasBoundedGradError {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (M : ℝ) : Prop :=
  0 < M ∧ ∀ (k : ℕ) (ω : Ω), ‖gradient run.f (run.x k ω) - run.barG k ω‖ ≤ M

theorem hasBoundedGradError_def {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) (M : ℝ) :
    HasBoundedGradError run M =
      (0 < M ∧ ∀ (k : ℕ) (ω : Ω), ‖gradient run.f (run.x k ω) - run.barG k ω‖ ≤ M) := by rfl

/-! ### 2. Valid Operator-Norm, Slack, and Trial-Step Consequences of `BarrierRegularity` -/

namespace BarrierRegularity

variable {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {run : TRIPSQPRun d m n Ω}
  (reg : BarrierRegularity run)

/-- Slack norm bound constant `Υ_s = √(n κ_{2,A})`. -/
noncomputable def upsilonS : ℝ := Real.sqrt (n * reg.kappa2A)

theorem upsilonS_def : reg.upsilonS = Real.sqrt (n * reg.kappa2A) := by rfl

theorem upsilonS_nonneg : 0 ≤ reg.upsilonS := Real.sqrt_nonneg _

/-- Segment containment `x_k + t • Δx_k ∈ domX` for all `t ∈ [0, 1]`. -/
theorem segment_mem_domX (k : ℕ) (ω : Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    run.x k ω + t • run.deltaX k ω ∈ reg.domX := by
  have hmem := reg.hx_mem k ω
  have hconv : (1 - t) • run.x k ω + t • run.xTrial k ω ∈ reg.domX :=
    reg.hdomX_convex hmem.1 hmem.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have heq : (1 - t) • run.x k ω + t • run.xTrial k ω = run.x k ω + t • run.deltaX k ω := by
    simp only [TRIPSQPRun.xTrial_def, smul_add, sub_smul, one_smul]; abel
  rwa [heq] at hconv

/-- Upper block restriction of `κ_{1,A} I ≼ A_k A_kᵀ ≼ κ_{2,A} I` yields
`HasGramBounds G_k κ_{1,A} κ_{2,A}`. -/
theorem gramBounds_jacobianC (k : ℕ) (ω : Ω) :
    Optimization.HasGramBounds (jacobianMatrix run.c (run.x k ω)) reg.kappa1A reg.kappa2A := by
  rw [Optimization.hasGramBounds_iff]
  refine ⟨reg.hkappa1A_pos, reg.hkappa2A_pos, fun u ↦ ?_⟩
  have hA := (Optimization.hasGramBounds_iff _ _ _).mp (reg.hgram_A k ω)
  have hu := hA.2.2 (Sum.elim u 0)
  have hdot1 : (Sum.elim u (0 : Fin n → ℝ)) ⬝ᵥ (Sum.elim u (0 : Fin n → ℝ)) = u ⬝ᵥ u := by
    simp [dotProduct]
  have hdot2 :
      (Sum.elim u (0 : Fin n → ℝ)) ⬝ᵥ (((run.A k ω) * (run.A k ω)ᵀ) *ᵥ Sum.elim u 0) =
        u ⬝ᵥ (((jacobianMatrix run.c (run.x k ω)) * (jacobianMatrix run.c (run.x k ω))ᵀ) *ᵥ u) := by
    rw [TRIPSQPRun.A_def, augmentedJacobian_def, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_mulVec, dotProduct]
  rwa [hdot1, hdot2] at hu

/-- `G_k` has full row rank (`G_kᵀ` is injective). -/
theorem injective_transpose_jacobianC (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    Function.Injective (jacobianMatrix run.c (run.x k ω))ᵀ.mulVec :=
  Optimization.injective_transpose_mulVec_of_hasGramBounds (reg.gramBounds_jacobianC k ω)

/-- Operator-norm bound `‖A_k‖ ≤ √κ_{2,A}`. -/
theorem opNorm_A_le (k : ℕ) (ω : Ω) : ‖run.A k ω‖ ≤ Real.sqrt reg.kappa2A :=
  (Optimization.l2_opNorm_le_sqrt_of_hasGramBounds (reg.hgram_A k ω)).1

/-- Operator-norm bound `‖G_k‖ ≤ √κ_{2,A}`. -/
theorem opNorm_jacobianC_le (k : ℕ) (ω : Ω) :
    ‖jacobianMatrix run.c (run.x k ω)‖ ≤ Real.sqrt reg.kappa2A :=
  (Optimization.l2_opNorm_le_sqrt_of_hasGramBounds (reg.gramBounds_jacobianC k ω)).1

/-- Operator-norm bound `‖J_k‖ ≤ √κ_{2,A}`. -/
theorem opNorm_jacobianH_le (k : ℕ) (ω : Ω) :
    ‖jacobianMatrix run.h (run.x k ω)‖ ≤ Real.sqrt reg.kappa2A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun dx ↦ ?_
  change ‖(jacobianMatrix run.h (run.x k ω)).toEuclideanLin dx‖ ≤ Real.sqrt reg.kappa2A * ‖dx‖
  have h1 :
      ‖(jacobianMatrix run.h (run.x k ω)).toEuclideanLin dx‖ ≤
        ‖(run.A k ω).toEuclideanLin (vcat dx 0)‖ := by
    have heq := toEuclideanLin_augmentedJacobian_vcat run.c run.h (run.x k ω) dx (run.s k ω) 0
    rw [map_zero, add_zero] at heq
    calc ‖(jacobianMatrix run.h (run.x k ω)).toEuclideanLin dx‖
        = ‖vsnd ((run.A k ω).toEuclideanLin (vcat dx 0))‖ := by
          rw [TRIPSQPRun.A_def, heq, vsnd_vcat]
      _ ≤ ‖(run.A k ω).toEuclideanLin (vcat dx 0)‖ := norm_vsnd_le _
  have hnorm_vcat : ‖vcat dx (0 : EuclideanSpace ℝ (Fin n))‖ = ‖dx‖ := by
    have hsq := norm_vcat_sq dx (0 : EuclideanSpace ℝ (Fin n))
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  calc ‖(jacobianMatrix run.h (run.x k ω)).toEuclideanLin dx‖
      ≤ ‖(run.A k ω).toEuclideanLin (vcat dx 0)‖ := h1
    _ ≤ ‖run.A k ω‖ * ‖vcat dx (0 : EuclideanSpace ℝ (Fin n))‖ := norm_toEuclideanLin_le _ _
    _ = ‖run.A k ω‖ * ‖dx‖ := by rw [hnorm_vcat]
    _ ≤ Real.sqrt reg.kappa2A * ‖dx‖ :=
        mul_le_mul_of_nonneg_right (reg.opNorm_A_le k ω) (norm_nonneg _)

/-- Operator-norm bound `‖S_k‖ ≤ √κ_{2,A}`. -/
theorem opNorm_slackDiag_le (k : ℕ) (ω : Ω) :
    ‖slackDiag (run.s k ω)‖ ≤ Real.sqrt reg.kappa2A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ds ↦ ?_
  change ‖(slackDiag (run.s k ω)).toEuclideanLin ds‖ ≤ Real.sqrt reg.kappa2A * ‖ds‖
  have h1 :
      ‖(slackDiag (run.s k ω)).toEuclideanLin ds‖ ≤
        ‖(run.A k ω).toEuclideanLin (vcat 0 ds)‖ := by
    have heq := toEuclideanLin_augmentedJacobian_vcat run.c run.h (run.x k ω) 0 (run.s k ω) ds
    rw [map_zero, map_zero, zero_add] at heq
    calc ‖(slackDiag (run.s k ω)).toEuclideanLin ds‖
        = ‖vsnd ((run.A k ω).toEuclideanLin (vcat 0 ds))‖ := by
          rw [TRIPSQPRun.A_def, heq, vsnd_vcat]
      _ ≤ ‖(run.A k ω).toEuclideanLin (vcat 0 ds)‖ := norm_vsnd_le _
  have hnorm_vcat : ‖vcat (0 : EuclideanSpace ℝ (Fin d)) ds‖ = ‖ds‖ := by
    have hsq := norm_vcat_sq (0 : EuclideanSpace ℝ (Fin d)) ds
    rw [norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  calc ‖(slackDiag (run.s k ω)).toEuclideanLin ds‖
      ≤ ‖(run.A k ω).toEuclideanLin (vcat 0 ds)‖ := h1
    _ ≤ ‖run.A k ω‖ * ‖vcat (0 : EuclideanSpace ℝ (Fin d)) ds‖ := norm_toEuclideanLin_le _ _
    _ = ‖run.A k ω‖ * ‖ds‖ := by rw [hnorm_vcat]
    _ ≤ Real.sqrt reg.kappa2A * ‖ds‖ :=
        mul_le_mul_of_nonneg_right (reg.opNorm_A_le k ω) (norm_nonneg _)

/-- Operator-norm bound `‖G_kᵀ (G_k G_kᵀ)⁻¹‖ ≤ 1 / √κ_{1,A}`. -/
theorem opNorm_transpose_inv_jacobianC_le (k : ℕ) (ω : Ω) :
    let G := jacobianMatrix run.c (run.x k ω)
    ‖Gᵀ * (G * Gᵀ)⁻¹‖ ≤ (Real.sqrt reg.kappa1A)⁻¹ := by
  intro G
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun y ↦ ?_
  exact Optimization.norm_transpose_mul_inv_mul_toLp_le (reg.gramBounds_jacobianC k ω) y

/-- Slack iterate norm bound `‖s_k‖ ≤ Υ_s = √(n κ_{2,A})`. -/
theorem norm_slack_le_upsilonS (k : ℕ) (ω : Ω) : ‖run.s k ω‖ ≤ reg.upsilonS := by
  have hs_eq : run.s k ω = (slackDiag (run.s k ω)).toEuclideanLin (onesVec n) := by
    ext i; simp
  calc ‖run.s k ω‖
      = ‖(slackDiag (run.s k ω)).toEuclideanLin (onesVec n)‖ := by conv_lhs => rw [hs_eq]
    _ ≤ ‖slackDiag (run.s k ω)‖ * ‖onesVec n‖ := norm_toEuclideanLin_le _ _
    _ = ‖slackDiag (run.s k ω)‖ * Real.sqrt n := by rw [norm_onesVec]
    _ ≤ Real.sqrt reg.kappa2A * Real.sqrt n :=
        mul_le_mul_of_nonneg_right (reg.opNorm_slackDiag_le k ω) (Real.sqrt_nonneg _)
    _ = reg.upsilonS := by
        rw [upsilonS_def, mul_comm, Real.sqrt_mul (Nat.cast_nonneg n)]

/-- Uniform constraint-violation bound `‖ϑ_k‖ ≤ κ_c + κ_h + Υ_s`. -/
theorem norm_vartheta_le (k : ℕ) (ω : Ω) :
    ‖run.vartheta k ω‖ ≤ reg.kappaC + reg.kappaH + reg.upsilonS := by
  calc ‖run.vartheta k ω‖
      = ‖vcat (run.c (run.x k ω)) (run.h (run.x k ω) + run.s k ω)‖ := by
        rw [TRIPSQPRun.vartheta_def, constraintResidual_def]
    _ ≤ ‖run.c (run.x k ω)‖ + ‖run.h (run.x k ω) + run.s k ω‖ := norm_vcat_le_add _ _
    _ ≤ ‖run.c (run.x k ω)‖ + (‖run.h (run.x k ω)‖ + ‖run.s k ω‖) :=
        add_le_add_right (norm_add_le _ _) _
    _ ≤ reg.kappaC + (reg.kappaH + reg.upsilonS) :=
        add_le_add (reg.hc_bdd k ω)
          (add_le_add (reg.hh_bdd k ω) (reg.norm_slack_le_upsilonS k ω))
    _ = reg.kappaC + reg.kappaH + reg.upsilonS := by ring

/-- Normal-direction norm bound `‖v_k‖ ≤ (1 / √κ_{1,A}) ‖ϑ_k‖`. -/
theorem norm_vDir_le (k : ℕ) (ω : Ω) :
    ‖run.vDir k ω‖ ≤ (Real.sqrt reg.kappa1A)⁻¹ * ‖run.vartheta k ω‖ := by
  rw [TRIPSQPRun.vDir_def, unscaledNormalDir_def, norm_neg]
  exact Optimization.norm_transpose_mul_inv_mul_toLp_le (reg.hgram_A k ω) (run.vartheta k ω)

/-- Augmented Hessian bound `‖W̄_k‖ ≤ κ_B + θ_0` and `max(1, ‖W̄_k‖) ≤ κ_B + θ_0`. -/
theorem opNorm_barW_le (k : ℕ) (ω : Ω) :
    ‖run.barW k ω‖ ≤ reg.kappaB + run.inp.theta 0 ∧
      max 1 ‖run.barW k ω‖ ≤ reg.kappaB + run.inp.theta 0 := by
  have hκB0 : 0 ≤ reg.kappaB := zero_le_one.trans reg.hkappaB_ge_one
  have hW : ‖run.barW k ω‖ ≤ reg.kappaB + run.inp.theta 0 := by
    rw [TRIPSQPRun.barW_def]
    exact l2_opNorm_augmentedHessian_le (run.barH k ω) (reg.hbarH_bdd k ω)
      (run.inp.htheta_pos k).le (run.inp.theta_le_theta_zero k) hκB0
  exact ⟨hW, max_le (by linarith [reg.hkappaB_ge_one, run.inp.htheta_pos 0]) hW⟩

/-- Closed-form orthogonal null-space projector formula `P_k = I - A_kᵀ (A_k A_kᵀ)⁻¹ A_k`. -/
theorem nullProjector_eq (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    nullProjector run.c run.h (run.x k ω) (run.s k ω) =
      1 - (run.A k ω)ᵀ * (run.A k ω * (run.A k ω)ᵀ)⁻¹ * run.A k ω := by
  rw [nullProjector_def, ← run.A_def k ω]
  exact Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul
    (Optimization.injective_transpose_mulVec_of_hasGramBounds (reg.hgram_A k ω))

private lemma gram_mul_inv_eq_one {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {G : Matrix κ ι ℝ} {κ₁ κ₂ : ℝ} (hG : Optimization.HasGramBounds G κ₁ κ₂) :
    (G * Gᵀ) * (G * Gᵀ)⁻¹ = 1 := by
  have hunit : IsUnit (G * Gᵀ) :=
    Optimization.isUnit_mul_transpose_of_injective
      (Optimization.injective_transpose_mulVec_of_hasGramBounds hG)
  exact Matrix.mul_nonsing_inv (G * Gᵀ) ((Matrix.isUnit_iff_isUnit_det (G * Gᵀ)).mp hunit)

/-- Exact linearized constraint action `A_k v_k = -ϑ_k`. -/
theorem mul_vDir_eq_neg_vartheta (reg : BarrierRegularity run) (k : ℕ) (ω : Ω) :
    (run.A k ω).toEuclideanLin (run.vDir k ω) = -run.vartheta k ω := by
  rw [TRIPSQPRun.vDir_def, unscaledNormalDir_def, map_neg]
  congr 1
  apply WithLp.ofLp_injective 2
  change (run.A k ω) *ᵥ (((run.A k ω)ᵀ * ((run.A k ω) * (run.A k ω)ᵀ)⁻¹) *ᵥ
    (run.vartheta k ω).ofLp) = (run.vartheta k ω).ofLp
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, gram_mul_inv_eq_one (reg.hgram_A k ω),
    Matrix.one_mulVec]

/-- When Line 4 is not triggered, `ϑ_k + A_k d̃_k = (1 - γ̄_k) ϑ_k` and
`‖ϑ_k + A_k d̃_k‖ - ‖ϑ_k‖ = -γ̄_k ‖ϑ_k‖`. -/
theorem vartheta_add_mul_dTilde (reg : BarrierRegularity run) {k : ℕ} {ω : Ω}
    (hacc : run.acc1At k ω) :
    run.vartheta k ω + (run.A k ω).toEuclideanLin (run.dTilde k ω) =
        (1 - run.barGamma k ω) • run.vartheta k ω ∧
      ‖run.vartheta k ω + (run.A k ω).toEuclideanLin (run.dTilde k ω)‖ - ‖run.vartheta k ω‖ =
        -run.barGamma k ω * ‖run.vartheta k ω‖ := by
  have hv := run.tangentialStep_valid hacc
  rw [isTangentialStep_def] at hv
  have hAt : (run.A k ω).toEuclideanLin (run.tangentialStep k ω) = 0 := hv.1
  have hw : run.wStep k ω = run.barGamma k ω • run.vDir k ω := by
    rw [TRIPSQPRun.wStep_def, rescaledNormalStep_def, ← run.vDir_def, ← run.barGamma_def]
  have h1 :
      run.vartheta k ω + (run.A k ω).toEuclideanLin (run.dTilde k ω) =
        (1 - run.barGamma k ω) • run.vartheta k ω := by
    rw [TRIPSQPRun.dTilde_def, map_add, hAt, add_zero, hw, map_smul, reg.mul_vDir_eq_neg_vartheta,
      sub_smul, one_smul, smul_neg, sub_eq_add_neg]
  have hγ : 0 < run.barGamma k ω ∧ run.barGamma k ω ≤ 1 := by
    rw [TRIPSQPRun.barGamma_def]
    exact normalStepScale_pos_and_le_one run.inp.hzeta.1 run.inp.hepsS.1
      (run.delta_bounds k ω).1 (run.vDir k ω)
  have h1mγ : 0 ≤ 1 - run.barGamma k ω := sub_nonneg.mpr hγ.2
  refine ⟨h1, ?_⟩
  rw [h1, norm_smul, Real.norm_of_nonneg h1mγ]
  ring

end BarrierRegularity

/-- Orthogonal Pythagorean bound `‖d̃_k‖ ≤ Δ_k` and `‖Δx_k‖ ≤ Δ_k` when `acc1At k ω` holds. -/
theorem TRIPSQPRun.norm_dTilde_le_delta {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (run : TRIPSQPRun d m n Ω) {k : ℕ} {ω : Ω} (hacc : run.acc1At k ω) :
    ‖run.dTilde k ω‖ ≤ run.delta k ω ∧ ‖run.deltaX k ω‖ ≤ run.delta k ω := by
  have hv := run.tangentialStep_valid hacc
  rw [isTangentialStep_def] at hv
  have hAt : (run.A k ω).toEuclideanLin (run.tangentialStep k ω) = 0 := hv.1
  have ht_le : ‖run.tangentialStep k ω‖ ≤ tangentialRadius (run.delta k ω) (run.wStep k ω) :=
    hv.2.1
  have hw_le : ‖run.wStep k ω‖ ≤ run.inp.zeta * run.delta k ω := by
    rw [TRIPSQPRun.wStep_def, rescaledNormalStep_def, ← run.vDir_def, norm_smul]
    have hγ := normalStepScale_pos_and_le_one run.inp.hzeta.1 run.inp.hepsS.1
      (run.delta_bounds k ω).1 (run.vDir k ω)
    rw [Real.norm_of_nonneg hγ.1.le]
    exact (normalStepScale_mul_norm_le run.inp.hzeta.1.le run.inp.hepsS.1.le
      (run.delta_bounds k ω).1.le (run.vDir k ω)).1
  have hw_le_delta : ‖run.wStep k ω‖ ≤ run.delta k ω :=
    hw_le.trans (mul_le_of_le_one_left (run.delta_bounds k ω).1.le run.inp.hzeta.2.le)
  have horth : ⟪run.wStep k ω, run.tangentialStep k ω⟫_ℝ = 0 := by
    have hw : run.wStep k ω =
        -(run.barGamma k ω • ((run.A k ω)ᵀ.toEuclideanLin
          (((run.A k ω * (run.A k ω)ᵀ)⁻¹).toEuclideanLin (run.vartheta k ω)))) := by
      rw [TRIPSQPRun.wStep_def, rescaledNormalStep_def, ← run.vDir_def, ← run.barGamma_def,
        TRIPSQPRun.vDir_def, unscaledNormalDir_def, smul_neg]
      congr 2
      apply WithLp.ofLp_injective 2
      change ((run.A k ω)ᵀ * (run.A k ω * (run.A k ω)ᵀ)⁻¹) *ᵥ (run.vartheta k ω).ofLp =
        (run.A k ω)ᵀ *ᵥ (((run.A k ω * (run.A k ω)ᵀ)⁻¹) *ᵥ (run.vartheta k ω).ofLp)
      rw [Matrix.mulVec_mulVec]
    rw [hw, inner_neg_left, real_inner_smul_left]
    have hadj :
        ⟪(run.A k ω)ᵀ.toEuclideanLin
          (((run.A k ω * (run.A k ω)ᵀ)⁻¹).toEuclideanLin (run.vartheta k ω)),
          run.tangentialStep k ω⟫_ℝ =
        ⟪((run.A k ω * (run.A k ω)ᵀ)⁻¹).toEuclideanLin (run.vartheta k ω),
          (run.A k ω).toEuclideanLin (run.tangentialStep k ω)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial]
      change (run.tangentialStep k ω).ofLp ⬝ᵥ
          ((run.A k ω)ᵀ *ᵥ (((run.A k ω * (run.A k ω)ᵀ)⁻¹) *ᵥ (run.vartheta k ω).ofLp)) =
        ((run.A k ω) *ᵥ (run.tangentialStep k ω).ofLp) ⬝ᵥ
          (((run.A k ω * (run.A k ω)ᵀ)⁻¹) *ᵥ (run.vartheta k ω).ofLp)
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hadj, hAt, inner_zero_right, mul_zero, neg_zero]
  have hsq : ‖run.dTilde k ω‖ ^ 2 ≤ (run.delta k ω) ^ 2 := by
    have hpyth :
        ‖run.dTilde k ω‖ ^ 2 = ‖run.wStep k ω‖ ^ 2 + ‖run.tangentialStep k ω‖ ^ 2 := by
      rw [TRIPSQPRun.dTilde_def, norm_add_sq_real, horth]; ring
    have hsub_nonneg : 0 ≤ (run.delta k ω) ^ 2 - ‖run.wStep k ω‖ ^ 2 :=
      sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (run.delta_bounds k ω).1.le).mpr hw_le_delta)
    have ht_sq : ‖run.tangentialStep k ω‖ ^ 2 ≤ (run.delta k ω) ^ 2 - ‖run.wStep k ω‖ ^ 2 := by
      rw [tangentialRadius_def] at ht_le
      have h := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr ht_le
      rwa [Real.sq_sqrt hsub_nonneg] at h
    linarith
  have hd_le : ‖run.dTilde k ω‖ ≤ run.delta k ω :=
    (sq_le_sq₀ (norm_nonneg _) (run.delta_bounds k ω).1.le).mp hsq
  refine ⟨hd_le, ?_⟩
  rw [TRIPSQPRun.deltaX_def]
  simp only [hacc, ↓reduceIte]
  exact (norm_vfst_le _).trans hd_le

/-! ### 3. Rescaled Merit Function and Lyapunov Potential -/

/-- Rescaled $\ell_2$ log-barrier merit function
`L̂_{μ̄, θ}(x, s) = f(x) - θ ∑ᵢ ln(s⁽ⁱ⁾ / Υ_s) + μ̄ ‖(c(x) ; h(x) + s)‖`. -/
noncomputable def rescaledMerit {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (upsilonS barMu θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x - θ * (∑ i : Fin n, Real.log (s i / upsilonS)) + barMu * ‖constraintResidual c h x s‖

theorem rescaledMerit_def {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (upsilonS barMu θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    rescaledMerit f c h upsilonS barMu θ x s =
      f x - θ * (∑ i : Fin n, Real.log (s i / upsilonS)) +
        barMu * ‖constraintResidual c h x s‖ := by rfl

/-- Constant-shift identity `L̂_{μ̄, θ}(x, s) = L_{μ̄, θ}(x, s) + n θ ln(Υ_s)` for `s > 0` and
`(n = 0 ∨ 0 < Υ_s)`. -/
theorem rescaledMerit_eq_meritFunc_add {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    {upsilonS : ℝ} (hups : n = 0 ∨ 0 < upsilonS) (barMu θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {s : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s) :
    rescaledMerit f c h upsilonS barMu θ x s =
      meritFunc f c h barMu θ x s + (n : ℝ) * θ * Real.log upsilonS := by
  rcases hups with rfl | hups_pos
  · simp [rescaledMerit, meritFunc_def]
  · have hsum :
        (∑ i : Fin n, Real.log (s i / upsilonS)) =
          (∑ i : Fin n, Real.log (s i)) - (n : ℝ) * Real.log upsilonS := by
      have hdiv : ∀ i : Fin n, Real.log (s i / upsilonS) = Real.log (s i) - Real.log upsilonS :=
        fun i ↦ Real.log_div (hs.pos i).ne' hups_pos.ne'
      simp [hdiv, Finset.sum_sub_distrib]
    rw [rescaledMerit, meritFunc_def, hsum]; ring

/-- Shift invariance of merit differences. -/
theorem rescaledMerit_sub_eq {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    {upsilonS : ℝ} (hups : n = 0 ∨ 0 < upsilonS) (barMu θ : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) {s s' : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s) (hs' : IsStrictlyPositiveSlack s') :
    rescaledMerit f c h upsilonS barMu θ x s - rescaledMerit f c h upsilonS barMu θ x' s' =
      meritFunc f c h barMu θ x s - meritFunc f c h barMu θ x' s' := by
  rw [rescaledMerit_eq_meritFunc_add f c h hups barMu θ x hs,
    rescaledMerit_eq_meritFunc_add f c h hups barMu θ x' hs']; ring

/-- Monotonicity of `rescaledMerit` in `θ` when `0 < s⁽ⁱ⁾ ≤ Υ_s`. -/
theorem rescaledMerit_mono_theta {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    {upsilonS barMu θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (x : EuclideanSpace ℝ (Fin d)) {s : EuclideanSpace ℝ (Fin n)}
    (hs_pos : IsStrictlyPositiveSlack s) (hs_le : ∀ i : Fin n, s i ≤ upsilonS) :
    rescaledMerit f c h upsilonS barMu θ₁ x s ≤ rescaledMerit f c h upsilonS barMu θ₂ x s := by
  have hsum_nonpos : (∑ i : Fin n, Real.log (s i / upsilonS)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hups_pos : 0 < upsilonS := (hs_pos.pos i).trans_le (hs_le i)
    exact Real.log_nonpos (div_pos (hs_pos.pos i) hups_pos).le
      ((div_le_one hups_pos).mpr (hs_le i))
  simp only [rescaledMerit]
  nlinarith

/-- Uniform lower bound `f_inf ≤ L̂_{μ̄, θ}(x_k, s_k)` along iterates of `run`. -/
theorem BarrierRegularity.fInf_le_rescaledMerit {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    {barMu θ : ℝ} (hmu : 0 ≤ barMu) (hθ : 0 ≤ θ) (k : ℕ) (ω : Ω) :
    reg.fInf ≤ rescaledMerit run.f run.c run.h reg.upsilonS barMu θ (run.x k ω) (run.s k ω) := by
  have hs_pos := (run.slack_pos_and_fraction_to_boundary k ω).1
  have hs_le : ∀ i : Fin n, run.s k ω i ≤ reg.upsilonS := fun i ↦
    (le_abs_self _).trans ((abs_apply_le_norm (run.s k ω) i).trans (reg.norm_slack_le_upsilonS k ω))
  have h0 := rescaledMerit_mono_theta run.f run.c run.h hθ (barMu := barMu)
    (run.x k ω) hs_pos hs_le
  have hf := reg.hf_lower (run.x k ω) (reg.hx_mem k ω).1
  have hviol : 0 ≤ barMu * ‖constraintResidual run.c run.h (run.x k ω) (run.s k ω)‖ :=
    mul_nonneg hmu (norm_nonneg _)
  simp only [rescaledMerit, zero_mul, sub_zero] at h0 ⊢
  linarith

theorem BarrierRegularity.upsilonS_zero_or_pos {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run) :
    n = 0 ∨ 0 < reg.upsilonS := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl rfl
  · refine Or.inr ?_
    rw [BarrierRegularity.upsilonS_def]
    exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) reg.hkappa2A_pos)

/-- Lyapunov potential `Φ^k_{μ̄, θ_k} = ν L̂^k_{μ̄, θ_k} + ((1 - ν) / 2) Δ_k² + ((1 - ν) / 2) ε̄_k`
(`sec4_fundamental_lemmas.tex:159`). -/
noncomputable def lyapunovPhi {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (ν barMu : ℝ) (thetaIdx iterIdx : ℕ) (ω : Ω) : ℝ :=
  ν * rescaledMerit run.f run.c run.h reg.upsilonS barMu (run.inp.theta thetaIdx)
      (run.x iterIdx ω) (run.s iterIdx ω) +
    ((1 - ν) / 2) * (run.delta iterIdx ω) ^ 2 + ((1 - ν) / 2) * run.barEps iterIdx ω

theorem lyapunovPhi_def {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {run : TRIPSQPRun d m n Ω} (reg : BarrierRegularity run)
    (ν barMu : ℝ) (thetaIdx iterIdx : ℕ) (ω : Ω) :
    lyapunovPhi reg ν barMu thetaIdx iterIdx ω =
      ν * rescaledMerit run.f run.c run.h reg.upsilonS barMu (run.inp.theta thetaIdx)
          (run.x iterIdx ω) (run.s iterIdx ω) +
        ((1 - ν) / 2) * (run.delta iterIdx ω) ^ 2 +
        ((1 - ν) / 2) * run.barEps iterIdx ω := by rfl

/-- Admissibility condition `\label{eq:nu_and_1-nu}` on the Lyapunov weight `ν ∈ (0, 1)`. -/
def IsLyapunovWeight (inp : TRIPSQPInput) (ν : ℝ) : Prop :=
  0 < ν ∧ ν < 1 ∧
    max (2 * (inp.gamma - 1) / inp.eta)
        (4 * inp.gamma ^ 2 / (inp.kappaFcd * inp.eta ^ 3 * min 1 (inp.epsS / inp.deltaMax))) ≤
      ν / (1 - ν)

theorem isLyapunovWeight_def (inp : TRIPSQPInput) (ν : ℝ) :
    IsLyapunovWeight inp ν =
      (0 < ν ∧ ν < 1 ∧
        max (2 * (inp.gamma - 1) / inp.eta)
            (4 * inp.gamma ^ 2 / (inp.kappaFcd * inp.eta ^ 3 * min 1 (inp.epsS / inp.deltaMax))) ≤
          ν / (1 - ν)) := by rfl

end Papers.arxiv_2603_10230
