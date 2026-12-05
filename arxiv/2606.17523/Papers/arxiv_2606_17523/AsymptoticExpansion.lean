module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Kimura, Youhei Akimoto, "Beyond
   IGO-Flow: Toward Convergence Analysis of IGO in Continuous Spaces", arXiv:2606.17523,
   https://arxiv.org/abs/2606.17523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2606_17523.CovarianceConvergence

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Asymptotic Expansion of Truncated Moments and Covariance Updates

This module formalizes the standardized linearization of the quadratic selection region, the
asymptotic evaluation of the truncated first and second Gaussian moments, the asymptotic expansion
of the $\sqrt{A}$-scaled covariance update when the limiting objective value is strictly positive
and the condition number $\mathrm{Cond}(A C_t)$ is bounded by $R$, and the resulting strict
multiplicative growth factor $\rho > 1$ for the trace $\mathrm{Tr}(A C_t)$ below the critical
learning rate $\tau_{\mathrm{crit}}(q)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_17523.igoU`, `igoV`, `igoDir`, `igoNormThreshold`: auxiliary vectors
  $u_t = \sqrt{A} C_t A m_t$, $v_t = \sqrt{C_t} A m_t$, unit linear direction $e_t = v_t / \|v_t\|$,
  and normalized selection threshold $\alpha_t = (\kappa_t^q - m_t^\top A m_t) / (2 \|v_t\|)$.
* `Papers.arxiv_2606_17523.igoSelectionEvent`, `igoStdFirstMoment`, `igoStdSecondMoment`,
  `condFilter`: standardized selection region $S_t$, standardized truncated moments $\psi_t$ and
  $\Psi_t$, and condition-number-restricted asymptotic filter.
* `Papers.arxiv_2606_17523.lambdaMin_mul_quadObj_le_norm_igoV_sq`,
  `lambdaMin_mul_norm_igoV_sq_le_norm_igoU_sq`, `toEuclideanLin_sqrt_mul_sqrt_igoDir`,
  `measureReal_igoSelectionEvent`, `weightedMean_igo_eq`, `weightedCov_igo_eq`,
  `igoCov_succ_sub_eq`: Rayleigh bounds on `‖v_t‖²` and `‖u_t‖² / ‖v_t‖²`, exact selection mass `q`,
  and representations of $m_t^\star$, $C_t^\star$, and $C_{t+1} - C_t$ via $\psi_t$ and $\Psi_t$.
* `Papers.arxiv_2606_17523.eventually_igoV_ne_zero`, `eventually_norm_igoDir`,
  `igoSelectionEvent_eq_perturbedHalfSpace`, `tendsto_whitenedObj_div_igoV`,
  `tendsto_igoNormThreshold`, `tendsto_measureReal_igoSelection_symmDiff`,
  `tendsto_igoStdFirstMoment`, `tendsto_igoStdSecondMoment`: asymptotic linearization of $S_t$ and
  convergence of $\alpha_t$, indicator symmetric difference, $\psi_t$, and $\Psi_t$ along
  `condFilter`.
* `Papers.arxiv_2606_17523.isLittleO_sqrt_weightedMean_sub`,
  `isLittleO_scaledCov_igoCov_succ`, `eventually_norm_scaledCov_igoCov_succ_le`: asymptotic
  one-step expansions of $\sqrt{A}(m_t^\star - m_t)$ and $\sqrt{A} C_{t+1} \sqrt{A}$ along
  `condFilter`.
* `Papers.arxiv_2606_17523.rhoFactor`, `one_lt_rhoFactor`,
  `eventually_trace_igoCov_succ_ge_rhoFactor`, `exists_rho_trace_igoCov_succ_ge`: explicit growth
  factor $\rho = 1 + \beta_q(\tau) / (2 R d) > 1$ and eventual trace expansion
  $\mathrm{Tr}(A C_{t+1}) \ge \rho \, \mathrm{Tr}(A C_t)$ whenever $\mathrm{Cond}(A C_t) \le R$.

## Source correspondence

* `camera_ready/convergence_m.tex`: definitions of $u_t$ and $v_t$, asymptotic $\sqrt{A} C_{t+1}
  \sqrt{A}$ update, Rayleigh lower bound on $\|u_t\|^2 / \|v_t\|^2$, and existence of $\rho > 1$
  for $\tau \in (0, \tau_{\mathrm{crit}}(q))$.
* `camera_ready/lemma4_sketch.tex`,
  `camera_ready/tikz/linearization.tex`, and
  `camera_ready/tikz/quantile.tex`: geometric linearization of the selection boundary and
  convergence of $\alpha_t$ to $\alpha_q = \Phi^{-1}(q)$.
* `camera_ready/appendix.tex`: four-step proof of the asymptotic moment and covariance expansions.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  Nat NNReal ENNReal Topology

namespace Papers.arxiv_2606_17523

/-! ### Auxiliary directions, thresholds, standardized moments, and conditioned filter -/

section Definitions
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scaled gradient-covariance vector `u_t = √A C_t A m_t` along the Gaussian IGO trajectory. -/
def igoU (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    EuclideanSpace ℝ ι :=
  (CFC.sqrt A * igoCov A q τ m₀ C₀ t * A).toEuclideanLin (igoMean A q τ m₀ C₀ t)

/-- Defining formula for `igoU`. -/
theorem igoU_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) :
    igoU A q τ m₀ C₀ t =
      (CFC.sqrt A * igoCov A q τ m₀ C₀ t * A).toEuclideanLin (igoMean A q τ m₀ C₀ t) := by rfl

/-- Whitened gradient vector `v_t = √C_t A m_t` along the Gaussian IGO trajectory. -/
def igoV (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    EuclideanSpace ℝ ι :=
  (CFC.sqrt (igoCov A q τ m₀ C₀ t) * A).toEuclideanLin (igoMean A q τ m₀ C₀ t)

/-- Defining formula for `igoV`. -/
theorem igoV_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) :
    igoV A q τ m₀ C₀ t =
      (CFC.sqrt (igoCov A q τ m₀ C₀ t) * A).toEuclideanLin (igoMean A q τ m₀ C₀ t) := by rfl

/-- Normalized linear truncation direction `e_t = ‖v_t‖⁻¹ • v_t` in standardized coordinates. -/
def igoDir (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    EuclideanSpace ℝ ι :=
  ‖igoV A q τ m₀ C₀ t‖⁻¹ • igoV A q τ m₀ C₀ t

/-- Defining formula for `igoDir`. -/
theorem igoDir_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) :
    igoDir A q τ m₀ C₀ t = ‖igoV A q τ m₀ C₀ t‖⁻¹ • igoV A q τ m₀ C₀ t := by rfl

/-- Normalized selection threshold `α_t = (κ_t^q - m_tᵀ A m_t) / (2 ‖v_t‖)` in standardized
coordinates. -/
def igoNormThreshold (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) : ℝ :=
  (quantileThreshold (igoDist A q τ m₀ C₀ t) (quadObj A) q -
    quadObj A (igoMean A q τ m₀ C₀ t)) / (2 * ‖igoV A q τ m₀ C₀ t‖)

/-- Defining formula for `igoNormThreshold`. -/
theorem igoNormThreshold_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    igoNormThreshold A q τ m₀ C₀ t =
      (quantileThreshold (igoDist A q τ m₀ C₀ t) (quadObj A) q -
        quadObj A (igoMean A q τ m₀ C₀ t)) / (2 * ‖igoV A q τ m₀ C₀ t‖) := by rfl

/-- Standardized selection event `S_t = {z | f(m_t + √C_t z) ≤ κ_t^q}` at iteration `t`. -/
def igoSelectionEvent (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) : Set (EuclideanSpace ℝ ι) :=
  {z | quadObj A (igoMean A q τ m₀ C₀ t +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (igoCov A q τ m₀ C₀ t)) z) ≤
    quantileThreshold (igoDist A q τ m₀ C₀ t) (quadObj A) q}

/-- Defining formula for `igoSelectionEvent`. -/
theorem igoSelectionEvent_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    igoSelectionEvent A q τ m₀ C₀ t =
      {z | quadObj A (igoMean A q τ m₀ C₀ t +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (igoCov A q τ m₀ C₀ t)) z) ≤
        quantileThreshold (igoDist A q τ m₀ C₀ t) (quadObj A) q} := by rfl

/-- Membership characterization for `igoSelectionEvent`. -/
@[simp, grind =]
theorem mem_igoSelectionEvent {A : Matrix ι ι ℝ} {q τ : ℝ} {m₀ : EuclideanSpace ℝ ι}
    {C₀ : Matrix ι ι ℝ} {t : ℕ} {z : EuclideanSpace ℝ ι} :
    z ∈ igoSelectionEvent A q τ m₀ C₀ t ↔
      quadObj A (igoMean A q τ m₀ C₀ t +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (igoCov A q τ m₀ C₀ t)) z) ≤
        quantileThreshold (igoDist A q τ m₀ C₀ t) (quadObj A) q := by rfl

/-- Standardized truncated first moment `ψ_t = E_{Z ∼ N(0, I)}[q⁻¹ 1_{S_t}(Z) Z]`. -/
def igoStdFirstMoment (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) : EuclideanSpace ℝ ι :=
  ∫ z, (q⁻¹ * (igoSelectionEvent A q τ m₀ C₀ t).indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • z
    ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))

/-- Defining formula for `igoStdFirstMoment`. -/
theorem igoStdFirstMoment_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    igoStdFirstMoment A q τ m₀ C₀ t =
      ∫ z, (q⁻¹ * (igoSelectionEvent A q τ m₀ C₀ t).indicator (1 : EuclideanSpace ℝ ι → ℝ) z) • z
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by rfl

/-- Standardized truncated second-moment matrix `Ψ_t = E_{Z ∼ N(0, I)}[q⁻¹ 1_{S_t}(Z) Z Zᵀ]`. -/
def igoStdSecondMoment (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (t : ℕ) : Matrix ι ι ℝ :=
  ∫ z, (q⁻¹ * (igoSelectionEvent A q τ m₀ C₀ t).indicator (1 : EuclideanSpace ℝ ι → ℝ) z) •
      Matrix.vecMulVec z.ofLp z.ofLp
    ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))

/-- Defining formula for `igoStdSecondMoment`. -/
theorem igoStdSecondMoment_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    igoStdSecondMoment A q τ m₀ C₀ t =
      ∫ z, (q⁻¹ * (igoSelectionEvent A q τ m₀ C₀ t).indicator (1 : EuclideanSpace ℝ ι → ℝ) z) •
          Matrix.vecMulVec z.ofLp z.ofLp
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by rfl

/-- Asymptotic filter `atTop ⊓ 𝓟 {t | condNum A C_t ≤ R}` restricting to iterations with bounded
scaled covariance condition number. -/
def condFilter (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (R : ℝ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}

/-- Defining formula for `condFilter`. -/
theorem condFilter_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (R : ℝ) :
    condFilter A q τ m₀ C₀ R =
      Filter.atTop ⊓ Filter.principal {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R} := by rfl

end Definitions

/-! ### Standardized moment identities and Rayleigh quotient bounds -/

section StandardizedIdentities
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_sqrt_toEuclideanLin_sq {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (m : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt A).toEuclideanLin m‖ ^ 2 = quadObj A m := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
  rw [← real_inner_self_eq_norm_sq, hsym]
  have hcomp : (CFC.sqrt A).toEuclideanLin ((CFC.sqrt A).toEuclideanLin m) =
      A.toEuclideanLin m := by
    conv_rhs => rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, ← quadObj_def]

private lemma norm_igoV_sq_eq_quadObj_scaledCov {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {q τ : ℝ} {m₀ : EuclideanSpace ℝ ι} {C₀ : Matrix ι ι ℝ} {t : ℕ}
    (hC : (igoCov A q τ m₀ C₀ t).PosSemidef) :
    ‖igoV A q τ m₀ C₀ t‖ ^ 2 =
      quadObj (scaledCov A (igoCov A q τ m₀ C₀ t))
        ((CFC.sqrt A).toEuclideanLin (igoMean A q τ m₀ C₀ t)) := by
  set C := igoCov A q τ m₀ C₀ t
  set m := igoMean A q τ m₀ C₀ t
  set M := (CFC.sqrt A).toEuclideanLin m
  have hv_eq : igoV A q τ m₀ C₀ t = (CFC.sqrt C * CFC.sqrt A).toEuclideanLin M := by
    rw [igoV_def]
    have hmul : CFC.sqrt C * A = (CFC.sqrt C * CFC.sqrt A) * CFC.sqrt A := by
      rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg]
    simp [M, C, m, hmul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  have hAsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
  rw [← real_inner_self_eq_norm_sq, hv_eq]
  have hstep : ⟪(CFC.sqrt C * CFC.sqrt A).toEuclideanLin M,
      (CFC.sqrt C * CFC.sqrt A).toEuclideanLin M⟫_ℝ =
      ⟪M, (scaledCov A C).toEuclideanLin M⟫_ℝ := by
    have hlin : ∀ x, (CFC.sqrt C * CFC.sqrt A).toEuclideanLin x =
        (CFC.sqrt C).toEuclideanLin ((CFC.sqrt A).toEuclideanLin x) := fun x ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hCC : ∀ y, (CFC.sqrt C).toEuclideanLin ((CFC.sqrt C).toEuclideanLin y) =
        C.toEuclideanLin y := fun y ↦ by
      conv_rhs => rw [← CFC.sqrt_mul_sqrt_self C hC.nonneg]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hlin M, hsym, hCC, hAsym]
    simp [scaledCov_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
  rw [hstep, ← quadObj_def]

private lemma igoU_eq_scaledCov_toEuclideanLin {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    igoU A q τ m₀ C₀ t =
      (scaledCov A (igoCov A q τ m₀ C₀ t)).toEuclideanLin
        ((CFC.sqrt A).toEuclideanLin (igoMean A q τ m₀ C₀ t)) := by
  rw [igoU_def, scaledCov_def]
  have hmul : CFC.sqrt A * igoCov A q τ m₀ C₀ t * A =
      (CFC.sqrt A * igoCov A q τ m₀ C₀ t * CFC.sqrt A) * CFC.sqrt A := by
    rw [Matrix.mul_assoc _ _ (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.nonneg]
  simp [hmul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Lower Rayleigh bound `λ_min(A C_t) * (m_tᵀ A m_t) ≤ ‖v_t‖²` along the trajectory. -/
theorem lambdaMin_mul_quadObj_le_norm_igoV_sq {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {q τ : ℝ} {m₀ : EuclideanSpace ℝ ι} {C₀ : Matrix ι ι ℝ} {t : ℕ}
    (hC : (igoCov A q τ m₀ C₀ t).PosSemidef) :
    lambdaMin A (igoCov A q τ m₀ C₀ t) * quadObj A (igoMean A q τ m₀ C₀ t) ≤
      ‖igoV A q τ m₀ C₀ t‖ ^ 2 := by
  rw [norm_igoV_sq_eq_quadObj_scaledCov hA hC,
    ← norm_sqrt_toEuclideanLin_sq hA (igoMean A q τ m₀ C₀ t)]
  exact lambdaMin_mul_norm_sq_le_quadObj_scaledCov hA hC _

/-- Spectral lower bound `λ_min(A C_t) ‖v_t‖² ≤ ‖u_t‖²` relating `igoU` and `igoV`. -/
theorem lambdaMin_mul_norm_igoV_sq_le_norm_igoU_sq {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {q τ : ℝ} {m₀ : EuclideanSpace ℝ ι} {C₀ : Matrix ι ι ℝ} {t : ℕ}
    (hC : (igoCov A q τ m₀ C₀ t).PosSemidef) :
    lambdaMin A (igoCov A q τ m₀ C₀ t) * ‖igoV A q τ m₀ C₀ t‖ ^ 2 ≤
      ‖igoU A q τ m₀ C₀ t‖ ^ 2 := by
  rw [norm_igoV_sq_eq_quadObj_scaledCov hA hC, igoU_eq_scaledCov_toEuclideanLin hA]
  exact lambdaMin_mul_quadObj_scaledCov_le_norm_sq hA hC _

/-- Action of `√A √C_t` on the normalized direction `e_t = igoDir`:
`(√A √C_t) e_t = ‖v_t‖⁻¹ • u_t`. -/
theorem toEuclideanLin_sqrt_mul_sqrt_igoDir {A : Matrix ι ι ℝ} {q τ : ℝ}
    {m₀ : EuclideanSpace ℝ ι} {C₀ : Matrix ι ι ℝ} {t : ℕ}
    (hC : (igoCov A q τ m₀ C₀ t).PosSemidef) :
    (CFC.sqrt A * CFC.sqrt (igoCov A q τ m₀ C₀ t)).toEuclideanLin (igoDir A q τ m₀ C₀ t) =
      ‖igoV A q τ m₀ C₀ t‖⁻¹ • igoU A q τ m₀ C₀ t := by
  rw [igoDir_def, map_smul, igoV_def, igoU_def]
  congr 1
  have hmul : (CFC.sqrt A * CFC.sqrt (igoCov A q τ m₀ C₀ t)) *
      (CFC.sqrt (igoCov A q τ m₀ C₀ t) * A) =
      CFC.sqrt A * igoCov A q τ m₀ C₀ t * A := by
    rw [Matrix.mul_assoc (CFC.sqrt A), ← Matrix.mul_assoc (CFC.sqrt (igoCov A q τ m₀ C₀ t)),
      CFC.sqrt_mul_sqrt_self _ hC.nonneg, ← Matrix.mul_assoc]
  simp [← hmul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma mul_vecMulVec_mul_transpose (L : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    L * Matrix.vecMulVec x.ofLp y.ofLp * Lᵀ =
      Matrix.vecMulVec (L.toEuclideanLin x).ofLp (L.toEuclideanLin y).ofLp := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma vecMulVec_smul_smul (a b : ℝ) (x y : EuclideanSpace ℝ ι) :
    Matrix.vecMulVec (a • x).ofLp (b • y).ofLp =
      (a * b) • Matrix.vecMulVec x.ofLp y.ofLp := by
  ext i j
  simp only [Matrix.vecMulVec_apply, WithLp.ofLp_smul, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

private lemma opNorm_vecMulVec_le_mul (x y : EuclideanSpace ℝ ι) :
    ‖Matrix.vecMulVec x.ofLp y.ofLp‖ ≤ ‖x‖ * ‖y‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg y))
    fun w ↦ ?_
  have hact : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.vecMulVec x.ofLp y.ofLp) w =
      ⟪y, w⟫_ℝ • x := by
    ext r
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hact, norm_smul, Real.norm_eq_abs]
  calc |⟪y, w⟫_ℝ| * ‖x‖ ≤ (‖y‖ * ‖w‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y w) (norm_nonneg x)
    _ = (‖x‖ * ‖y‖) * ‖w‖ := by ring

omit [DecidableEq ι] in
private lemma trace_vecMulVec_self (x : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec x.ofLp x.ofLp).trace = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial]

private lemma measurableSet_igoSelectionEvent (A : Matrix ι ι ℝ) (q τ : ℝ)
    (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    MeasurableSet (igoSelectionEvent A q τ m₀ C₀ t) := by
  rw [igoSelectionEvent_def]
  have hΦ : Measurable (fun z : EuclideanSpace ℝ ι ↦
      igoMean A q τ m₀ C₀ t +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (igoCov A q τ m₀ C₀ t)) z) := by fun_prop
  exact ((measurable_quadObj A).comp hΦ) measurableSet_Iic

private lemma integrable_igoStdWeight (A : Matrix ι ι ℝ) (q τ : ℝ)
    (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    let w : EuclideanSpace ℝ ι → ℝ :=
      fun z ↦ q⁻¹ * (igoSelectionEvent A q τ m₀ C₀ t).indicator (1 : EuclideanSpace ℝ ι → ℝ) z
    Integrable w (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) ∧
      Integrable (fun z ↦ w z • z) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) ∧
      Integrable (fun z ↦ w z • Matrix.vecMulVec z.ofLp z.ofLp)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  intro w
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  have hS := measurableSet_igoSelectionEvent A q τ m₀ C₀ t
  have hw_meas : Measurable w :=
    measurable_const.mul ((measurable_const : Measurable (1 : EuclideanSpace ℝ ι → ℝ)).indicator hS)
  have hw_bound : ∀ z, |w z| ≤ |q⁻¹| := fun z ↦ by
    dsimp only [w]
    rw [abs_mul]
    by_cases hz : z ∈ igoSelectionEvent A q τ m₀ C₀ t
    · simp [hz]
    · simp only [indicator_of_notMem hz, abs_zero, mul_zero]; exact abs_nonneg _
  have hw_int : Integrable w γ :=
    (integrable_const |q⁻¹|).mono' hw_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hw_bound z)
  have hwz_int : Integrable (fun z ↦ w z • z) γ := by
    refine (IsGaussian.integrable_fun_id.norm.const_mul |q⁻¹|).mono'
      (hw_meas.smul measurable_id).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw_bound z) (norm_nonneg z)
  have hnorm2 : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) γ := by
    simpa using (IsGaussian.memLp_id γ 2 (by simp)).integrable_norm_pow' (p := 2)
  have hcont_vv : Continuous (fun z : EuclideanSpace ℝ ι ↦ Matrix.vecMulVec z.ofLp z.ofLp) := by
    refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
    simp only [Matrix.vecMulVec_apply]; fun_prop
  have hwzz_int : Integrable (fun z ↦ w z • Matrix.vecMulVec z.ofLp z.ofLp) γ := by
    refine (hnorm2.const_mul |q⁻¹|).mono'
      (hw_meas.aestronglyMeasurable.smul hcont_vv.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (hw_bound z) ?_ (norm_nonneg _) (abs_nonneg _)
    simpa only [sq] using opNorm_vecMulVec_le_mul z z
  exact ⟨hw_int, hwz_int, hwzz_int⟩

section NonemptyStandardized
variable [Nonempty ι]

/-- Along the Gaussian IGO trajectory, the standard Gaussian probability of `igoSelectionEvent`
equals `q`. -/
theorem measureReal_igoSelectionEvent {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) (t : ℕ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real
      (igoSelectionEvent A q τ m₀ C₀ t) = q := by
  let m := igoMean A q τ m₀ C₀ t
  let C := igoCov A q τ m₀ C₀ t
  have hC : C.PosDef := posDef_igoCov hA hC₀ m₀ hq hτ t
  let Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun z ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z
  have hΦ_meas : Measurable Φ := by fun_prop
  have hset : MeasurableSet {x : EuclideanSpace ℝ ι |
      quadObj A x ≤ quantileThreshold (igoDist A q τ m₀ C₀ t) (quadObj A) q} :=
    measurable_quadObj A measurableSet_Iic
  have hpre : igoSelectionEvent A q τ m₀ C₀ t =
      Φ ⁻¹' {x | quadObj A x ≤ quantileThreshold (igoDist A q τ m₀ C₀ t) (quadObj A) q} := rfl
  rw [hpre, ← map_measureReal_apply hΦ_meas hset, ← ProbabilityTheory.multivariateGaussian,
    ← igoDist_def, igoDist_def]
  exact measureReal_quadObj_le_quantileThreshold hA hC m hq

private lemma integral_igoStdWeight_eq_one {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) (t : ℕ) :
    ∫ z, q⁻¹ * (igoSelectionEvent A q τ m₀ C₀ t).indicator (1 : EuclideanSpace ℝ ι → ℝ) z
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  rw [integral_const_mul, integral_indicator_one (measurableSet_igoSelectionEvent A q τ m₀ C₀ t),
    measureReal_igoSelectionEvent hA hC₀ m₀ hq hτ t, inv_mul_cancel₀ hq.1.ne']

/-- Standardized representation of the weighted mean along the Gaussian IGO trajectory:
`m_t⋆ = m_t + √C_t ψ_t`. -/
theorem weightedMean_igo_eq {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) (t : ℕ) :
    weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) =
      igoMean A q τ m₀ C₀ t +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (igoCov A q τ m₀ C₀ t))
          (igoStdFirstMoment A q τ m₀ C₀ t) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  let m := igoMean A q τ m₀ C₀ t
  let C := igoCov A q τ m₀ C₀ t
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)
  let Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ m + L z
  let w : EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ q⁻¹ * (igoSelectionEvent A q τ m₀ C₀ t).indicator (1 : EuclideanSpace ℝ ι → ℝ) z
  have hΦ_meas : Measurable Φ := by fun_prop
  have hset : MeasurableSet {x : EuclideanSpace ℝ ι |
      quadObj A x ≤ quantileThreshold (multivariateGaussian m C) (quadObj A) q} :=
    measurable_quadObj A measurableSet_Iic
  have hg_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦
      truncWeight (multivariateGaussian m C) (quadObj A) q x • x) := by
    have hW : truncWeight (multivariateGaussian m C) (quadObj A) q =
        fun x ↦ q⁻¹ * {y | quadObj A y ≤
          quantileThreshold (multivariateGaussian m C) (quadObj A) q}.indicator
          (1 : EuclideanSpace ℝ ι → ℝ) x := by ext x; rw [truncWeight_def, truncInd_def]
    rw [hW]
    exact (measurable_const.mul
      ((measurable_const : Measurable (1 : EuclideanSpace ℝ ι → ℝ)).indicator hset)).smul
      measurable_id
  obtain ⟨hw_int, hwz_int, _⟩ := integrable_igoStdWeight A q τ m₀ C₀ t
  have hcomp_w : ∀ z, truncWeight (multivariateGaussian m C) (quadObj A) q (Φ z) = w z := fun z ↦ by
    rw [truncWeight_def, truncInd_def]
    congr 1
    by_cases hz : z ∈ igoSelectionEvent A q τ m₀ C₀ t
    · have hz' : quadObj A (Φ z) ≤ quantileThreshold (multivariateGaussian m C) (quadObj A) q := by
        simpa [Φ, L, m, C, igoDist_def] using hz
      rw [indicator_of_mem hz', indicator_of_mem hz]; rfl
    · have hz' : ¬ quadObj A (Φ z) ≤ quantileThreshold (multivariateGaussian m C) (quadObj A) q :=
        fun h ↦ hz (by simpa [Φ, L, m, C, igoDist_def] using h)
      rw [indicator_of_notMem hz', indicator_of_notMem hz]
  have hP_eq : multivariateGaussian m C = γ.map Φ := rfl
  change weightedMean A q m C = m + L (igoStdFirstMoment A q τ m₀ C₀ t)
  rw [weightedMean_def]
  nth_rw 1 [hP_eq]
  rw [integral_map hΦ_meas.aemeasurable hg_meas.aestronglyMeasurable]
  have hfun : (fun z ↦ truncWeight (multivariateGaussian m C) (quadObj A) q (Φ z) • Φ z) =
      fun z ↦ w z • m + L (w z • z) := by
    ext z
    rw [hcomp_w z]
    dsimp only [Φ]
    rw [smul_add, map_smul]
  rw [hfun, integral_add (hw_int.smul_const m) (L.integrable_comp hwz_int), integral_smul_const,
    integral_igoStdWeight_eq_one hA hC₀ m₀ hq hτ t, one_smul, L.integral_comp_comm hwz_int,
    ← igoStdFirstMoment_def]

/-- Standardized representation of the weighted covariance along the Gaussian IGO trajectory:
`C_t⋆ = √C_t (Ψ_t - ψ_t ψ_tᵀ) √C_t`. -/
theorem weightedCov_igo_eq {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) (t : ℕ) :
    weightedCov A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) =
      CFC.sqrt (igoCov A q τ m₀ C₀ t) *
        (igoStdSecondMoment A q τ m₀ C₀ t -
          Matrix.vecMulVec (igoStdFirstMoment A q τ m₀ C₀ t).ofLp
            (igoStdFirstMoment A q τ m₀ C₀ t).ofLp) *
        CFC.sqrt (igoCov A q τ m₀ C₀ t) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  let m := igoMean A q τ m₀ C₀ t
  let C := igoCov A q τ m₀ C₀ t
  let S := CFC.sqrt C
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  let Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ m + L z
  let ψ := igoStdFirstMoment A q τ m₀ C₀ t
  let mStar := weightedMean A q m C
  let w : EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ q⁻¹ * (igoSelectionEvent A q τ m₀ C₀ t).indicator (1 : EuclideanSpace ℝ ι → ℝ) z
  have hΦ_meas : Measurable Φ := by fun_prop
  have hset : MeasurableSet {x : EuclideanSpace ℝ ι |
      quadObj A x ≤ quantileThreshold (multivariateGaussian m C) (quadObj A) q} :=
    measurable_quadObj A measurableSet_Iic
  have hcont_sub : Continuous (fun x : EuclideanSpace ℝ ι ↦
      Matrix.vecMulVec (x - mStar).ofLp (x - mStar).ofLp) := by
    refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
    simp only [Matrix.vecMulVec_apply, WithLp.ofLp_sub, Pi.sub_apply]; fun_prop
  have hg_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦
      truncWeight (multivariateGaussian m C) (quadObj A) q x •
        Matrix.vecMulVec (x - mStar).ofLp (x - mStar).ofLp) := by
    have hW : truncWeight (multivariateGaussian m C) (quadObj A) q =
        fun x ↦ q⁻¹ * {y | quadObj A y ≤
          quantileThreshold (multivariateGaussian m C) (quadObj A) q}.indicator
          (1 : EuclideanSpace ℝ ι → ℝ) x := by ext x; rw [truncWeight_def, truncInd_def]
    rw [hW]
    exact (measurable_const.mul
      ((measurable_const : Measurable (1 : EuclideanSpace ℝ ι → ℝ)).indicator hset)).smul
      hcont_sub.measurable
  have hcomp_w : ∀ z, truncWeight (multivariateGaussian m C) (quadObj A) q (Φ z) = w z := fun z ↦ by
    rw [truncWeight_def, truncInd_def]
    congr 1
    by_cases hz : z ∈ igoSelectionEvent A q τ m₀ C₀ t
    · have hz' : quadObj A (Φ z) ≤ quantileThreshold (multivariateGaussian m C) (quadObj A) q := by
        simpa [Φ, L, S, m, C, igoDist_def] using hz
      rw [indicator_of_mem hz', indicator_of_mem hz]; rfl
    · have hz' : ¬ quadObj A (Φ z) ≤ quantileThreshold (multivariateGaussian m C) (quadObj A) q :=
        fun h ↦ hz (by simpa [Φ, L, S, m, C, igoDist_def] using h)
      rw [indicator_of_notMem hz', indicator_of_notMem hz]
  have hmStar : mStar = m + L ψ := weightedMean_igo_eq hA hC₀ m₀ hq hτ t
  have hS_sym : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq
  let conjCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ S * M * S
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let leftCLM : EuclideanSpace ℝ ι →L[ℝ] Matrix ι ι ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ Matrix.vecMulVec z.ofLp ψ.ofLp
        map_add' := fun z₁ z₂ ↦ by ext i j; simp [Matrix.vecMulVec_apply, add_mul]
        map_smul' := fun r z ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_assoc] }
  let rightCLM : EuclideanSpace ℝ ι →L[ℝ] Matrix ι ι ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ Matrix.vecMulVec ψ.ofLp z.ofLp
        map_add' := fun z₁ z₂ ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_add]
        map_smul' := fun r z ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_left_comm] }
  obtain ⟨hw_int, hwz_int, hwzz_int⟩ := integrable_igoStdWeight A q τ m₀ C₀ t
  have hinner_eq : (fun z ↦ w z • Matrix.vecMulVec (z - ψ).ofLp (z - ψ).ofLp) =
      fun z ↦ (w z • Matrix.vecMulVec z.ofLp z.ofLp - leftCLM (w z • z)) -
        (rightCLM (w z • z) - w z • Matrix.vecMulVec ψ.ofLp ψ.ofLp) := by
    ext z i j
    change w z * ((z - ψ).ofLp i * (z - ψ).ofLp j) =
      (w z * (z.ofLp i * z.ofLp j) - (w z • z).ofLp i * ψ.ofLp j) -
        (ψ.ofLp i * (w z • z).ofLp j - w z * (ψ.ofLp i * ψ.ofLp j))
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hint1 : Integrable
      (fun z ↦ w z • Matrix.vecMulVec z.ofLp z.ofLp - leftCLM (w z • z)) γ :=
    hwzz_int.sub (leftCLM.integrable_comp hwz_int)
  have hint2 : Integrable
      (fun z ↦ rightCLM (w z • z) - w z • Matrix.vecMulVec ψ.ofLp ψ.ofLp) γ :=
    (rightCLM.integrable_comp hwz_int).sub (hw_int.smul_const _)
  have hinner_int : Integrable (fun z ↦ w z • Matrix.vecMulVec (z - ψ).ofLp (z - ψ).ofLp) γ := by
    rw [hinner_eq]; exact hint1.sub hint2
  have hP_eq : multivariateGaussian m C = γ.map Φ := rfl
  change weightedCov A q m C = S * (igoStdSecondMoment A q τ m₀ C₀ t -
    Matrix.vecMulVec ψ.ofLp ψ.ofLp) * S
  rw [weightedCov_def]
  change (∫ x, truncWeight (multivariateGaussian m C) (quadObj A) q x •
    Matrix.vecMulVec (x - mStar).ofLp (x - mStar).ofLp ∂(multivariateGaussian m C)) = _
  nth_rw 1 [hP_eq]
  rw [integral_map hΦ_meas.aemeasurable hg_meas.aestronglyMeasurable]
  have hfun : (fun z ↦ truncWeight (multivariateGaussian m C) (quadObj A) q (Φ z) •
      Matrix.vecMulVec (Φ z - mStar).ofLp (Φ z - mStar).ofLp) =
      fun z ↦ conjCLM (w z • Matrix.vecMulVec (z - ψ).ofLp (z - ψ).ofLp) := by
    ext z : 1
    have hdiff : Φ z - mStar = S.toEuclideanLin (z - ψ) := by
      rw [hmStar]
      change (m + L z) - (m + L ψ) = _
      rw [add_sub_add_left_eq_sub, ← map_sub, Matrix.toEuclideanCLM_apply]
    rw [hcomp_w z, hdiff, ← mul_vecMulVec_mul_transpose S, hS_sym]
    change w z • (S * Matrix.vecMulVec (z - ψ).ofLp (z - ψ).ofLp * S) =
      S * (w z • Matrix.vecMulVec (z - ψ).ofLp (z - ψ).ofLp) * S
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hfun, conjCLM.integral_comp_comm hinner_int]
  change S * (∫ z, w z • Matrix.vecMulVec (z - ψ).ofLp (z - ψ).ofLp ∂γ) * S = _
  congr 2
  rw [hinner_eq, integral_sub hint1 hint2,
    integral_sub hwzz_int (leftCLM.integrable_comp hwz_int),
    integral_sub (rightCLM.integrable_comp hwz_int) (hw_int.smul_const _),
    leftCLM.integral_comp_comm hwz_int, rightCLM.integral_comp_comm hwz_int,
    integral_smul_const, integral_igoStdWeight_eq_one hA hC₀ m₀ hq hτ t, one_smul,
    ← igoStdSecondMoment_def, ← igoStdFirstMoment_def]
  change (igoStdSecondMoment A q τ m₀ C₀ t - Matrix.vecMulVec ψ.ofLp ψ.ofLp) -
      (Matrix.vecMulVec ψ.ofLp ψ.ofLp - Matrix.vecMulVec ψ.ofLp ψ.ofLp) = _
  rw [sub_self, sub_zero]

/-- Exact one-step covariance increment factored through `√C_t`:
`C_{t+1} - C_t = √C_t (τ (Ψ_t - I) - τ² ψ_t ψ_tᵀ) √C_t`. -/
theorem igoCov_succ_sub_eq {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) (t : ℕ) :
    igoCov A q τ m₀ C₀ (t + 1) - igoCov A q τ m₀ C₀ t =
      CFC.sqrt (igoCov A q τ m₀ C₀ t) *
        (τ • (igoStdSecondMoment A q τ m₀ C₀ t - 1) -
          (τ ^ 2) • Matrix.vecMulVec (igoStdFirstMoment A q τ m₀ C₀ t).ofLp
            (igoStdFirstMoment A q τ m₀ C₀ t).ofLp) *
        CFC.sqrt (igoCov A q τ m₀ C₀ t) := by
  let C := igoCov A q τ m₀ C₀ t
  let S := CFC.sqrt C
  let ψ := igoStdFirstMoment A q τ m₀ C₀ t
  let Ψ := igoStdSecondMoment A q τ m₀ C₀ t
  have hC : C.PosDef := posDef_igoCov hA hC₀ m₀ hq hτ t
  have hC_sq : S * 1 * S = C := by
    rw [Matrix.mul_one]
    exact CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hS_sym : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq
  have hm_diff : weightedMean A q (igoMean A q τ m₀ C₀ t) C - igoMean A q τ m₀ C₀ t =
      S.toEuclideanLin ψ := by
    rw [weightedMean_igo_eq hA hC₀ m₀ hq hτ t, add_sub_cancel_left, Matrix.toEuclideanCLM_apply]
  have hvv : Matrix.vecMulVec
      (weightedMean A q (igoMean A q τ m₀ C₀ t) C - igoMean A q τ m₀ C₀ t).ofLp
      (weightedMean A q (igoMean A q τ m₀ C₀ t) C - igoMean A q τ m₀ C₀ t).ofLp =
      S * Matrix.vecMulVec ψ.ofLp ψ.ofLp * S := by
    rw [hm_diff, ← mul_vecMulVec_mul_transpose S, hS_sym]
  rw [igoCov_succ, weightedCov_igo_eq hA hC₀ m₀ hq hτ t]
  change (1 - τ) • C + τ • (S * (Ψ - Matrix.vecMulVec ψ.ofLp ψ.ofLp) * S) +
      (τ * (1 - τ)) • Matrix.vecMulVec
        (weightedMean A q (igoMean A q τ m₀ C₀ t) C - igoMean A q τ m₀ C₀ t).ofLp
        (weightedMean A q (igoMean A q τ m₀ C₀ t) C - igoMean A q τ m₀ C₀ t).ofLp - C =
    S * (τ • (Ψ - 1) - (τ ^ 2) • Matrix.vecMulVec ψ.ofLp ψ.ofLp) * S
  rw [hvv]
  nth_rw 1 [← hC_sq]
  nth_rw 1 [← hC_sq]
  have hcomb : (1 - τ) • (S * 1 * S) + τ • (S * (Ψ - Matrix.vecMulVec ψ.ofLp ψ.ofLp) * S) +
      (τ * (1 - τ)) • (S * Matrix.vecMulVec ψ.ofLp ψ.ofLp * S) - S * 1 * S =
      S * ((1 - τ) • (1 : Matrix ι ι ℝ) + τ • (Ψ - Matrix.vecMulVec ψ.ofLp ψ.ofLp) +
        (τ * (1 - τ)) • Matrix.vecMulVec ψ.ofLp ψ.ofLp - 1) * S := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hcomb]
  congr 2
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end NonemptyStandardized

end StandardizedIdentities

/-! ### Linearization of the selection event and asymptotic truncated moments -/

section LinearizationAndMoments
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Whenever `v_t ≠ 0` and `A` is symmetric, the standardized selection event `igoSelectionEvent`
equals the quadratically perturbed half-space with direction `igoDir`, quadratic matrix
`(2 ‖v_t‖)⁻¹ • whitenedObj A C_t`, and threshold `igoNormThreshold`. -/
theorem igoSelectionEvent_eq_perturbedHalfSpace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {q τ : ℝ} {m₀ : EuclideanSpace ℝ ι} {C₀ : Matrix ι ι ℝ} {t : ℕ}
    (hv : igoV A q τ m₀ C₀ t ≠ 0) :
    igoSelectionEvent A q τ m₀ C₀ t =
      perturbedHalfSpace (igoDir A q τ m₀ C₀ t)
        ((2 * ‖igoV A q τ m₀ C₀ t‖)⁻¹ • whitenedObj A (igoCov A q τ m₀ C₀ t))
        (igoNormThreshold A q τ m₀ C₀ t) := by
  have h2v : 0 < 2 * ‖igoV A q τ m₀ C₀ t‖ := mul_pos two_pos (norm_pos_iff.mpr hv)
  ext z
  rw [mem_igoSelectionEvent, mem_perturbedHalfSpace, quadObj_add_sqrt hA, ← igoV_def,
    igoDir_def, igoNormThreshold_def, quadObj_def (whitenedObj A (igoCov A q τ m₀ C₀ t)),
    le_div_iff₀ h2v]
  have hsmul_lin : (((2 * ‖igoV A q τ m₀ C₀ t‖)⁻¹ •
      whitenedObj A (igoCov A q τ m₀ C₀ t)).toEuclideanLin z) =
      (2 * ‖igoV A q τ m₀ C₀ t‖)⁻¹ •
        (whitenedObj A (igoCov A q τ m₀ C₀ t)).toEuclideanLin z := by
    simp [Matrix.toEuclideanLin]
  rw [real_inner_smul_left, hsmul_lin, real_inner_smul_right]
  have hmul : (‖igoV A q τ m₀ C₀ t‖⁻¹ * ⟪igoV A q τ m₀ C₀ t, z⟫_ℝ +
      (2 * ‖igoV A q τ m₀ C₀ t‖)⁻¹ *
        ⟪z, (whitenedObj A (igoCov A q τ m₀ C₀ t)).toEuclideanLin z⟫_ℝ) *
      (2 * ‖igoV A q τ m₀ C₀ t‖) =
      2 * ⟪igoV A q τ m₀ C₀ t, z⟫_ℝ +
        ⟪z, (whitenedObj A (igoCov A q τ m₀ C₀ t)).toEuclideanLin z⟫_ℝ := by
    have hne : ‖igoV A q τ m₀ C₀ t‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
    field_simp [hne]
  rw [hmul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

section NonemptyLinearization
variable [Nonempty ι]

private lemma tendsto_lambdaMax_igoCov_zero {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) :
    Filter.Tendsto (fun t ↦ lambdaMax A (igoCov A q τ m₀ C₀ t)) Filter.atTop (nhds 0) := by
  have htr_cont : Continuous (fun M : Matrix ι ι ℝ ↦ M.trace) := by
    unfold Matrix.trace Matrix.diag; fun_prop
  have htr_zero : Tendsto (fun t ↦ (A * igoCov A q τ m₀ C₀ t).trace) atTop (nhds 0) :=
    (htr_cont.tendsto' 0 0 (Matrix.trace_zero ι ℝ)).comp
      (tendsto_mul_igoCov_zero hA hC₀ m₀ hq hτ)
  refine squeeze_zero
    (fun t ↦ (lambdaMax_pos hA (posDef_igoCov hA hC₀ m₀ hq hτ t)).le)
    (fun t ↦ lambdaMax_le_trace_mul hA.posSemidef (posDef_igoCov hA hC₀ m₀ hq hτ t).posSemidef)
    htr_zero

private lemma eventually_half_limitObjValue_le_quadObj {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) (hV : 0 < limitObjValue A q τ m₀ C₀) :
    ∀ᶠ t in Filter.atTop, limitObjValue A q τ m₀ C₀ / 2 ≤ quadObj A (igoMean A q τ m₀ C₀ t) := by
  have hlt : limitObjValue A q τ m₀ C₀ / 2 < limitObjValue A q τ m₀ C₀ := half_lt_self hV
  exact ((tendsto_quadObj_igoMean_limitObjValue hA hC₀ m₀ hq hτ).eventually
    (eventually_gt_nhds hlt)).mono fun _ ht ↦ ht.le

/-- When `0 < limitObjValue A q τ m₀ C₀`, the whitened gradient vector `igoV` is eventually
nonzero. -/
theorem eventually_igoV_ne_zero {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1)
    (hV : 0 < limitObjValue A q τ m₀ C₀) :
    ∀ᶠ t in Filter.atTop, igoV A q τ m₀ C₀ t ≠ 0 := by
  filter_upwards [eventually_half_limitObjValue_le_quadObj hA hC₀ m₀ hq hτ hV] with t ht h0
  have hC := posDef_igoCov hA hC₀ m₀ hq hτ t
  have hpos : 0 < lambdaMin A (igoCov A q τ m₀ C₀ t) * quadObj A (igoMean A q τ m₀ C₀ t) :=
    mul_pos (lambdaMin_pos hA hC) (by linarith)
  have hle := lambdaMin_mul_quadObj_le_norm_igoV_sq hA.posSemidef hC.posSemidef
  rw [h0, norm_zero, zero_pow two_ne_zero] at hle
  linarith

/-- When `0 < limitObjValue A q τ m₀ C₀`, the normalized direction `igoDir` eventually has unit
Euclidean norm. -/
theorem eventually_norm_igoDir {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1)
    (hV : 0 < limitObjValue A q τ m₀ C₀) :
    ∀ᶠ t in Filter.atTop, ‖igoDir A q τ m₀ C₀ t‖ = 1 := by
  filter_upwards [eventually_igoV_ne_zero hA hC₀ m₀ hq hτ hV] with t hv
  rw [igoDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Along `condFilter`, the Euclidean operator norm of the quadratic perturbation matrix
`(2 ‖v_t‖)⁻¹ • whitenedObj A C_t` converges to `0`. -/
theorem tendsto_whitenedObj_div_igoV {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1)
    (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    Filter.Tendsto
      (fun t ↦ ‖(2 * ‖igoV A q τ m₀ C₀ t‖)⁻¹ • whitenedObj A (igoCov A q τ m₀ C₀ t)‖)
      (condFilter A q τ m₀ C₀ R) (nhds 0) := by
  rcases le_or_gt R 0 with hR | hR
  · have hemp : {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hR.trans_lt (by linarith [one_le_condNum hA (posDef_igoCov hA hC₀ m₀ hq hτ t)])
    rw [condFilter_def, hemp, Filter.principal_empty, inf_bot_eq]
    exact tendsto_bot
  · let c : ℝ := R / (2 * limitObjValue A q τ m₀ C₀)
    have hc_pos : 0 < c := div_pos hR (mul_pos two_pos hV)
    have hupper_tendsto : Filter.Tendsto
        (fun t ↦ Real.sqrt (c * lambdaMax A (igoCov A q τ m₀ C₀ t)))
        (condFilter A q τ m₀ C₀ R) (nhds 0) := by
      have hle : condFilter A q τ m₀ C₀ R ≤ Filter.atTop := by
        rw [condFilter_def]; exact inf_le_left
      have h1 := ((tendsto_lambdaMax_igoCov_zero hA hC₀ m₀ hq hτ).const_mul c).mono_left hle
      rw [mul_zero] at h1
      exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp h1
    have hev_cond : ∀ᶠ t in condFilter A q τ m₀ C₀ R, condNum A (igoCov A q τ m₀ C₀ t) ≤ R :=
      Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)
    have hev_quad := (eventually_half_limitObjValue_le_quadObj hA hC₀ m₀ hq hτ hV).filter_mono
      (inf_le_left : condFilter A q τ m₀ C₀ R ≤ Filter.atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hev_cond, hev_quad] with t hcond hquad
    let C := igoCov A q τ m₀ C₀ t
    let v := igoV A q τ m₀ C₀ t
    have hC : C.PosDef := posDef_igoCov hA hC₀ m₀ hq hτ t
    have hmin_pos : 0 < lambdaMin A C := lambdaMin_pos hA hC
    have hmax_pos : 0 < lambdaMax A C := lambdaMax_pos hA hC
    have hmin_ge : lambdaMax A C / R ≤ lambdaMin A C := by
      rw [condNum_def, div_le_iff₀ hmin_pos] at hcond
      exact (div_le_iff₀ hR).mpr (by linarith)
    have hv_sq : (limitObjValue A q τ m₀ C₀ / (2 * R)) * lambdaMax A C ≤ ‖v‖ ^ 2 := by
      calc (limitObjValue A q τ m₀ C₀ / (2 * R)) * lambdaMax A C
          = (lambdaMax A C / R) * (limitObjValue A q τ m₀ C₀ / 2) := by ring
        _ ≤ lambdaMin A C * quadObj A (igoMean A q τ m₀ C₀ t) :=
            mul_le_mul hmin_ge hquad (by positivity) hmin_pos.le
        _ ≤ ‖v‖ ^ 2 := lambdaMin_mul_quadObj_le_norm_igoV_sq hA.posSemidef hC.posSemidef
    have hv_pos : 0 < ‖v‖ := by
      have hpos : 0 < (limitObjValue A q τ m₀ C₀ / (2 * R)) * lambdaMax A C := by positivity
      by_contra! hle
      have h0 : ‖v‖ = 0 := le_antisymm hle (norm_nonneg v)
      rw [h0, zero_pow two_ne_zero] at hv_sq
      linarith
    have hnorm_eq : ‖(2 * ‖v‖)⁻¹ • whitenedObj A C‖ = lambdaMax A C / (2 * ‖v‖) := by
      have hsmul : ‖(2 * ‖v‖)⁻¹ • whitenedObj A C‖ = (2 * ‖v‖)⁻¹ * ‖whitenedObj A C‖ := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℝ), norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr (mul_pos two_pos hv_pos))]
      rw [hsmul, ← lambdaMax_eq_opNorm_whitenedObj hA.posSemidef hC.posSemidef, div_eq_inv_mul]
    rw [hnorm_eq]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h4 : 4 * ((limitObjValue A q τ m₀ C₀ / (2 * R)) * lambdaMax A C) ≤
        (2 * ‖v‖) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h4 (mul_nonneg hc_pos.le hmax_pos.le)
    have hcancel : c * lambdaMax A C *
        (4 * ((limitObjValue A q τ m₀ C₀ / (2 * R)) * lambdaMax A C)) =
        lambdaMax A C ^ 2 := by
      dsimp only [c]
      field_simp [hR.ne', hV.ne']
      ring
    linarith

private lemma eventually_mass_perturbedHalfSpace {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    ∀ᶠ t in condFilter A q τ m₀ C₀ R,
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real
        (perturbedHalfSpace (igoDir A q τ m₀ C₀ t)
          ((2 * ‖igoV A q τ m₀ C₀ t‖)⁻¹ • whitenedObj A (igoCov A q τ m₀ C₀ t))
          (igoNormThreshold A q τ m₀ C₀ t)) = q := by
  filter_upwards [(eventually_igoV_ne_zero hA hC₀ m₀ hq hτ hV).filter_mono
    (inf_le_left : condFilter A q τ m₀ C₀ R ≤ Filter.atTop)] with t hvt
  rw [← igoSelectionEvent_eq_perturbedHalfSpace hA.isHermitian hvt]
  exact measureReal_igoSelectionEvent hA hC₀ m₀ hq hτ t

/-- Along `condFilter`, the normalized threshold `igoNormThreshold` converges to the standard
normal quantile `alphaQuantile q`. -/
theorem tendsto_igoNormThreshold {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1)
    (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    Filter.Tendsto (igoNormThreshold A q τ m₀ C₀)
      (condFilter A q τ m₀ C₀ R) (nhds (alphaQuantile q)) :=
  tendsto_perturbed_threshold hq
    ((eventually_norm_igoDir hA hC₀ m₀ hq hτ hV).filter_mono inf_le_left)
    (tendsto_whitenedObj_div_igoV hA hC₀ m₀ hq hτ hV R)
    (eventually_mass_perturbedHalfSpace hA hC₀ m₀ hq hτ hV R)

/-- Along `condFilter`, the standard Gaussian probability that the indicator of `igoSelectionEvent`
differs from the indicator of `halfSpaceEvent (igoDir ... t) q` converges to `0`. -/
theorem tendsto_measureReal_igoSelection_symmDiff {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    Filter.Tendsto
      (fun t ↦ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).real
        {z | (igoSelectionEvent A q τ m₀ C₀ t).indicator (1 : EuclideanSpace ℝ ι → ℝ) z ≠
          (halfSpaceEvent (igoDir A q τ m₀ C₀ t) q).indicator (1 : EuclideanSpace ℝ ι → ℝ) z})
      (condFilter A q τ m₀ C₀ R) (nhds 0) := by
  refine (tendsto_measureReal_perturbed_symmDiff hq
    ((eventually_norm_igoDir hA hC₀ m₀ hq hτ hV).filter_mono inf_le_left)
    (tendsto_whitenedObj_div_igoV hA hC₀ m₀ hq hτ hV R)
    (eventually_mass_perturbedHalfSpace hA hC₀ m₀ hq hτ hV R)).congr' ?_
  filter_upwards [(eventually_igoV_ne_zero hA hC₀ m₀ hq hτ hV).filter_mono inf_le_left] with t hvt
  rw [← igoSelectionEvent_eq_perturbedHalfSpace hA.isHermitian hvt]

/-- Along `condFilter`, the standardized truncated first moment `ψ_t` satisfies
`ψ_t - (-λ_q) • e_t → 0`. -/
theorem tendsto_igoStdFirstMoment {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1)
    (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    Filter.Tendsto
      (fun t ↦ igoStdFirstMoment A q τ m₀ C₀ t - (-lambdaScore q) • igoDir A q τ m₀ C₀ t)
      (condFilter A q τ m₀ C₀ R) (nhds 0) := by
  refine (tendsto_perturbed_first_moment hq
    ((eventually_norm_igoDir hA hC₀ m₀ hq hτ hV).filter_mono inf_le_left)
    (tendsto_whitenedObj_div_igoV hA hC₀ m₀ hq hτ hV R)
    (eventually_mass_perturbedHalfSpace hA hC₀ m₀ hq hτ hV R)).congr' ?_
  filter_upwards [(eventually_igoV_ne_zero hA hC₀ m₀ hq hτ hV).filter_mono inf_le_left] with t hvt
  rw [← igoSelectionEvent_eq_perturbedHalfSpace hA.isHermitian hvt, ← igoStdFirstMoment_def]

/-- Along `condFilter`, the standardized truncated second-moment matrix `Ψ_t` satisfies
`Ψ_t - (I - α_q λ_q e_t e_tᵀ) → 0`. -/
theorem tendsto_igoStdSecondMoment {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1)
    (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    Filter.Tendsto
      (fun t ↦ igoStdSecondMoment A q τ m₀ C₀ t -
        (1 - (alphaQuantile q * lambdaScore q) •
          Matrix.vecMulVec (igoDir A q τ m₀ C₀ t).ofLp (igoDir A q τ m₀ C₀ t).ofLp))
      (condFilter A q τ m₀ C₀ R) (nhds 0) := by
  refine (tendsto_perturbed_second_moment hq
    ((eventually_norm_igoDir hA hC₀ m₀ hq hτ hV).filter_mono inf_le_left)
    (tendsto_whitenedObj_div_igoV hA hC₀ m₀ hq hτ hV R)
    (eventually_mass_perturbedHalfSpace hA hC₀ m₀ hq hτ hV R)).congr' ?_
  filter_upwards [(eventually_igoV_ne_zero hA hC₀ m₀ hq hτ hV).filter_mono inf_le_left] with t hvt
  rw [← igoSelectionEvent_eq_perturbedHalfSpace hA.isHermitian hvt, ← igoStdSecondMoment_def]

end NonemptyLinearization

end LinearizationAndMoments

/-! ### Asymptotic expansion of the one-step IGO updates -/

section AsymptoticUpdates
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma tendsto_norm_vecMulVec_igoStdFirstMoment {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    Filter.Tendsto
      (fun t ↦ ‖Matrix.vecMulVec (igoStdFirstMoment A q τ m₀ C₀ t).ofLp
          (igoStdFirstMoment A q τ m₀ C₀ t).ofLp -
        (lambdaScore q ^ 2) •
          Matrix.vecMulVec (igoDir A q τ m₀ C₀ t).ofLp (igoDir A q τ m₀ C₀ t).ofLp‖)
      (condFilter A q τ m₀ C₀ R) (nhds 0) := by
  let r : ℕ → EuclideanSpace ℝ ι :=
    fun t ↦ igoStdFirstMoment A q τ m₀ C₀ t - (-lambdaScore q) • igoDir A q τ m₀ C₀ t
  have hr : Filter.Tendsto (fun t ↦ ‖r t‖) (condFilter A q τ m₀ C₀ R) (nhds 0) := by
    simpa only [norm_zero] using (tendsto_igoStdFirstMoment hA hC₀ m₀ hq hτ hV R).norm
  have he := (eventually_norm_igoDir hA hC₀ m₀ hq hτ hV).filter_mono
    (inf_le_left : condFilter A q τ m₀ C₀ R ≤ Filter.atTop)
  have hupper : Filter.Tendsto (fun t ↦ (2 * |lambdaScore q| + ‖r t‖) * ‖r t‖)
      (condFilter A q τ m₀ C₀ R) (nhds 0) := by
    simpa using ((tendsto_const_nhds.add hr).mul hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [he] with t het
  let a := (-lambdaScore q) • igoDir A q τ m₀ C₀ t
  have ha_norm : ‖a‖ = |lambdaScore q| := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, het, mul_one]
  have hpsi : igoStdFirstMoment A q τ m₀ C₀ t = a + r t := by dsimp only [a, r]; abel
  have haa : Matrix.vecMulVec a.ofLp a.ofLp =
      (lambdaScore q ^ 2) •
        Matrix.vecMulVec (igoDir A q τ m₀ C₀ t).ofLp (igoDir A q τ m₀ C₀ t).ofLp := by
    dsimp only [a]
    rw [vecMulVec_smul_smul]
    congr 1; ring
  have hsplit : Matrix.vecMulVec (a + r t).ofLp (a + r t).ofLp -
      Matrix.vecMulVec a.ofLp a.ofLp =
      Matrix.vecMulVec a.ofLp (r t).ofLp + Matrix.vecMulVec (r t).ofLp a.ofLp +
        Matrix.vecMulVec (r t).ofLp (r t).ofLp := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, WithLp.ofLp_add,
      Pi.add_apply]
    ring
  rw [hpsi, ← haa, hsplit]
  calc ‖Matrix.vecMulVec a.ofLp (r t).ofLp + Matrix.vecMulVec (r t).ofLp a.ofLp +
          Matrix.vecMulVec (r t).ofLp (r t).ofLp‖
      ≤ ‖Matrix.vecMulVec a.ofLp (r t).ofLp + Matrix.vecMulVec (r t).ofLp a.ofLp‖ +
          ‖Matrix.vecMulVec (r t).ofLp (r t).ofLp‖ := norm_add_le _ _
    _ ≤ (‖Matrix.vecMulVec a.ofLp (r t).ofLp‖ + ‖Matrix.vecMulVec (r t).ofLp a.ofLp‖) +
          ‖Matrix.vecMulVec (r t).ofLp (r t).ofLp‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (‖a‖ * ‖r t‖ + ‖r t‖ * ‖a‖) + ‖r t‖ * ‖r t‖ := by
          gcongr
          · exact opNorm_vecMulVec_le_mul a (r t)
          · exact opNorm_vecMulVec_le_mul (r t) a
          · exact opNorm_vecMulVec_le_mul (r t) (r t)
    _ = (2 * |lambdaScore q| + ‖r t‖) * ‖r t‖ := by rw [ha_norm]; ring

private lemma isLittleO_scaledCov_igoCov_succ_of_mem_Ioo {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    Asymptotics.IsLittleO (condFilter A q τ m₀ C₀ R)
      (fun t ↦ scaledCov A (igoCov A q τ m₀ C₀ (t + 1)) -
        (scaledCov A (igoCov A q τ m₀ C₀ t) -
          ((τ * alphaQuantile q * lambdaScore q + τ ^ 2 * lambdaScore q ^ 2) /
            ‖igoV A q τ m₀ C₀ t‖ ^ 2) •
            Matrix.vecMulVec (igoU A q τ m₀ C₀ t).ofLp (igoU A q τ m₀ C₀ t).ofLp))
      (fun t ↦ lambdaMax A (igoCov A q τ m₀ C₀ t)) := by
  let E₂ : ℕ → Matrix ι ι ℝ := fun t ↦ igoStdSecondMoment A q τ m₀ C₀ t -
    (1 - (alphaQuantile q * lambdaScore q) •
      Matrix.vecMulVec (igoDir A q τ m₀ C₀ t).ofLp (igoDir A q τ m₀ C₀ t).ofLp)
  let E₁ : ℕ → Matrix ι ι ℝ := fun t ↦
    Matrix.vecMulVec (igoStdFirstMoment A q τ m₀ C₀ t).ofLp
      (igoStdFirstMoment A q τ m₀ C₀ t).ofLp -
    (lambdaScore q ^ 2) •
      Matrix.vecMulVec (igoDir A q τ m₀ C₀ t).ofLp (igoDir A q τ m₀ C₀ t).ofLp
  let D : ℕ → Matrix ι ι ℝ := fun t ↦ τ • E₂ t - (τ ^ 2) • E₁ t
  have hE₂ : Filter.Tendsto (fun t ↦ ‖E₂ t‖) (condFilter A q τ m₀ C₀ R) (nhds 0) := by
    simpa only [norm_zero] using (tendsto_igoStdSecondMoment hA hC₀ m₀ hq hτ hV R).norm
  have hE₁ : Filter.Tendsto (fun t ↦ ‖E₁ t‖) (condFilter A q τ m₀ C₀ R) (nhds 0) :=
    tendsto_norm_vecMulVec_igoStdFirstMoment hA hC₀ m₀ hq hτ hV R
  have hD_bound : ∀ t : ℕ, ‖D t‖ ≤ |τ| * ‖E₂ t‖ + |τ ^ 2| * ‖E₁ t‖ := fun t ↦ by
    have hsmul : ∀ (r : ℝ) (M : Matrix ι ι ℝ), ‖r • M‖ = |r| * ‖M‖ := fun r M ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := ℝ), norm_smul, RCLike.norm_ofReal]
    calc ‖τ • E₂ t - (τ ^ 2) • E₁ t‖
        ≤ ‖τ • E₂ t‖ + ‖(τ ^ 2) • E₁ t‖ := norm_sub_le _ _
      _ = |τ| * ‖E₂ t‖ + |τ ^ 2| * ‖E₁ t‖ := by rw [hsmul, hsmul]
  have hD_zero : Filter.Tendsto (fun t ↦ ‖D t‖) (condFilter A q τ m₀ C₀ R) (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hD_bound
      (by simpa only [mul_zero, add_zero] using (hE₂.const_mul |τ|).add (hE₁.const_mul |τ ^ 2|))
  have herr_eq : ∀ t : ℕ,
      scaledCov A (igoCov A q τ m₀ C₀ (t + 1)) -
        (scaledCov A (igoCov A q τ m₀ C₀ t) -
          ((τ * alphaQuantile q * lambdaScore q + τ ^ 2 * lambdaScore q ^ 2) /
            ‖igoV A q τ m₀ C₀ t‖ ^ 2) •
            Matrix.vecMulVec (igoU A q τ m₀ C₀ t).ofLp (igoU A q τ m₀ C₀ t).ofLp) =
      (CFC.sqrt A * CFC.sqrt (igoCov A q τ m₀ C₀ t)) * D t *
        (CFC.sqrt A * CFC.sqrt (igoCov A q τ m₀ C₀ t))ᴴ := fun t ↦ by
    let C := igoCov A q τ m₀ C₀ t
    have hC : C.PosDef := posDef_igoCov hA hC₀ m₀ hq hτ t
    let L := CFC.sqrt A * CFC.sqrt C
    have hL_star : Lᴴ = CFC.sqrt C * CFC.sqrt A := by
      rw [Matrix.conjTranspose_mul,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq]
    have hL_tr : Lᵀ = Lᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial L).symm
    have hstep_sc : scaledCov A (igoCov A q τ m₀ C₀ (t + 1)) - scaledCov A C =
        L * (τ • (igoStdSecondMoment A q τ m₀ C₀ t - 1) -
          (τ ^ 2) • Matrix.vecMulVec (igoStdFirstMoment A q τ m₀ C₀ t).ofLp
            (igoStdFirstMoment A q τ m₀ C₀ t).ofLp) * Lᴴ := by
      calc scaledCov A (igoCov A q τ m₀ C₀ (t + 1)) - scaledCov A C
          = CFC.sqrt A * (igoCov A q τ m₀ C₀ (t + 1) - C) * CFC.sqrt A := by
              rw [scaledCov_def, scaledCov_def, Matrix.mul_sub, Matrix.sub_mul]
        _ = L * (τ • (igoStdSecondMoment A q τ m₀ C₀ t - 1) -
              (τ ^ 2) • Matrix.vecMulVec (igoStdFirstMoment A q τ m₀ C₀ t).ofLp
                (igoStdFirstMoment A q τ m₀ C₀ t).ofLp) * Lᴴ := by
              rw [igoCov_succ_sub_eq hA hC₀ m₀ hq hτ t, hL_star]
              simp only [L, C, Matrix.mul_assoc]
    have hinner_D : τ • (igoStdSecondMoment A q τ m₀ C₀ t - 1) -
        (τ ^ 2) • Matrix.vecMulVec (igoStdFirstMoment A q τ m₀ C₀ t).ofLp
          (igoStdFirstMoment A q τ m₀ C₀ t).ofLp =
        D t - (τ * alphaQuantile q * lambdaScore q + τ ^ 2 * lambdaScore q ^ 2) •
          Matrix.vecMulVec (igoDir A q τ m₀ C₀ t).ofLp (igoDir A q τ m₀ C₀ t).ofLp := by
      ext i j
      simp only [D, E₂, E₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hrank1 : L * Matrix.vecMulVec (igoDir A q τ m₀ C₀ t).ofLp
          (igoDir A q τ m₀ C₀ t).ofLp * Lᴴ =
        (‖igoV A q τ m₀ C₀ t‖ ^ 2)⁻¹ •
          Matrix.vecMulVec (igoU A q τ m₀ C₀ t).ofLp (igoU A q τ m₀ C₀ t).ofLp := by
      rw [← hL_tr, mul_vecMulVec_mul_transpose L,
        toEuclideanLin_sqrt_mul_sqrt_igoDir hC.posSemidef, vecMulVec_smul_smul,
        ← mul_inv, ← sq]
    calc scaledCov A (igoCov A q τ m₀ C₀ (t + 1)) -
          (scaledCov A C -
            ((τ * alphaQuantile q * lambdaScore q + τ ^ 2 * lambdaScore q ^ 2) /
              ‖igoV A q τ m₀ C₀ t‖ ^ 2) •
              Matrix.vecMulVec (igoU A q τ m₀ C₀ t).ofLp (igoU A q τ m₀ C₀ t).ofLp)
        = (scaledCov A (igoCov A q τ m₀ C₀ (t + 1)) - scaledCov A C) +
            ((τ * alphaQuantile q * lambdaScore q + τ ^ 2 * lambdaScore q ^ 2) /
              ‖igoV A q τ m₀ C₀ t‖ ^ 2) •
              Matrix.vecMulVec (igoU A q τ m₀ C₀ t).ofLp (igoU A q τ m₀ C₀ t).ofLp := by abel
      _ = L * D t * Lᴴ := by
            rw [hstep_sc, hinner_D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
              Matrix.smul_mul, hrank1, smul_smul, ← div_eq_mul_inv, sub_add_cancel]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(hD_zero.eventually (eventually_lt_nhds hc))] with t ht
  have hC := posDef_igoCov hA hC₀ m₀ hq hτ t
  let L := CFC.sqrt A * CFC.sqrt (igoCov A q τ m₀ C₀ t)
  have hL_sq : ‖L‖ ^ 2 = lambdaMax A (igoCov A q τ m₀ C₀ t) :=
    opNorm_sqrt_mul_sqrt_sq hA.posSemidef hC.posSemidef
  have hL_adj : ‖Lᴴ‖ = ‖L‖ := by
    change ‖star L‖ = ‖L‖
    exact norm_star L
  have hmax_nonneg : 0 ≤ lambdaMax A (igoCov A q τ m₀ C₀ t) := (lambdaMax_pos hA hC).le
  rw [herr_eq t, Real.norm_of_nonneg hmax_nonneg]
  calc ‖L * D t * Lᴴ‖
      ≤ ‖L * D t‖ * ‖Lᴴ‖ := norm_mul_le _ _
    _ ≤ (‖L‖ * ‖D t‖) * ‖L‖ := by
        rw [hL_adj]; exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖D t‖ * ‖L‖ ^ 2 := by ring
    _ = ‖D t‖ * lambdaMax A (igoCov A q τ m₀ C₀ t) := by rw [hL_sq]
    _ ≤ c * lambdaMax A (igoCov A q τ m₀ C₀ t) :=
        mul_le_mul_of_nonneg_right ht.le hmax_nonneg

/-- Asymptotic expansion of the `√A`-scaled weighted mean increment along `condFilter`:
`√A (m_t⋆ - m_t) = (-λ_q / ‖v_t‖) • u_t + o(√(λ_max(A C_t)))`. -/
theorem isLittleO_sqrt_weightedMean_sub {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1)
    (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    Asymptotics.IsLittleO (condFilter A q τ m₀ C₀ R)
      (fun t ↦ (CFC.sqrt A).toEuclideanLin
          (weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) -
            igoMean A q τ m₀ C₀ t) -
        (-lambdaScore q / ‖igoV A q τ m₀ C₀ t‖) • igoU A q τ m₀ C₀ t)
      (fun t ↦ Real.sqrt (lambdaMax A (igoCov A q τ m₀ C₀ t))) := by
  let r : ℕ → EuclideanSpace ℝ ι :=
    fun t ↦ igoStdFirstMoment A q τ m₀ C₀ t - (-lambdaScore q) • igoDir A q τ m₀ C₀ t
  have hr : Filter.Tendsto (fun t ↦ ‖r t‖) (condFilter A q τ m₀ C₀ R) (nhds 0) := by
    simpa only [norm_zero] using (tendsto_igoStdFirstMoment hA hC₀ m₀ hq hτ hV R).norm
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hr.eventually (eventually_lt_nhds hc)] with t ht
  have hC := posDef_igoCov hA hC₀ m₀ hq hτ t
  let L := CFC.sqrt A * CFC.sqrt (igoCov A q τ m₀ C₀ t)
  have hvec : (CFC.sqrt A).toEuclideanLin
      (weightedMean A q (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) -
        igoMean A q τ m₀ C₀ t) -
      (-lambdaScore q / ‖igoV A q τ m₀ C₀ t‖) • igoU A q τ m₀ C₀ t =
      Matrix.toEuclideanCLM (𝕜 := ℝ) L (r t) := by
    rw [weightedMean_igo_eq hA hC₀ m₀ hq hτ t, add_sub_cancel_left,
      Matrix.toEuclideanCLM_apply]
    have hcomp : (CFC.sqrt A).toEuclideanLin
        ((CFC.sqrt (igoCov A q τ m₀ C₀ t)).toEuclideanLin (igoStdFirstMoment A q τ m₀ C₀ t)) =
        L.toEuclideanLin (igoStdFirstMoment A q τ m₀ C₀ t) := by
      simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hdir : (-lambdaScore q / ‖igoV A q τ m₀ C₀ t‖) • igoU A q τ m₀ C₀ t =
        L.toEuclideanLin ((-lambdaScore q) • igoDir A q τ m₀ C₀ t) := by
      rw [map_smul, toEuclideanLin_sqrt_mul_sqrt_igoDir hC.posSemidef, smul_smul,
        ← div_eq_mul_inv]
    rw [hcomp, hdir, ← map_sub, Matrix.toEuclideanCLM_apply]
  have hL_norm : ‖L‖ = Real.sqrt (lambdaMax A (igoCov A q τ m₀ C₀ t)) := by
    rw [← opNorm_sqrt_mul_sqrt_sq hA.posSemidef hC.posSemidef, Real.sqrt_sq (norm_nonneg L)]
  rw [hvec, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) L (r t)‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) L‖ * ‖r t‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) L).le_opNorm (r t)
    _ = ‖r t‖ * Real.sqrt (lambdaMax A (igoCov A q τ m₀ C₀ t)) := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, hL_norm, mul_comm]
    _ ≤ c * Real.sqrt (lambdaMax A (igoCov A q τ m₀ C₀ t)) :=
        mul_le_mul_of_nonneg_right ht.le (Real.sqrt_nonneg _)

/-- Asymptotic expansion of the `√A`-scaled covariance update along `condFilter` when `q ∈ (0, 1/2)`
and `0 < limitObjValue A q τ m₀ C₀`:
`√A C_{t+1} √A = √A C_t √A - (τ α_q λ_q + τ² λ_q²) (u_t u_tᵀ / ‖v_t‖²) + o(λ_max(A C_t))`. -/
theorem isLittleO_scaledCov_igoCov_succ {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioc 0 1)
    (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    Asymptotics.IsLittleO (condFilter A q τ m₀ C₀ R)
      (fun t ↦ scaledCov A (igoCov A q τ m₀ C₀ (t + 1)) -
        (scaledCov A (igoCov A q τ m₀ C₀ t) -
          ((τ * alphaQuantile q * lambdaScore q + τ ^ 2 * lambdaScore q ^ 2) /
            ‖igoV A q τ m₀ C₀ t‖ ^ 2) •
            Matrix.vecMulVec (igoU A q τ m₀ C₀ t).ofLp (igoU A q τ m₀ C₀ t).ofLp))
      (fun t ↦ lambdaMax A (igoCov A q τ m₀ C₀ t)) :=
  isLittleO_scaledCov_igoCov_succ_of_mem_Ioo hA hC₀ m₀ ⟨hq.1, by linarith [hq.2]⟩ hτ hV R

/-- Unfolded eventual operator-norm bound for the `√A`-scaled covariance update whenever
`condNum A C_t ≤ R`. -/
theorem eventually_norm_scaledCov_igoCov_succ_le {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2))
    (hτ : τ ∈ Set.Ioc 0 1) (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, condNum A (igoCov A q τ m₀ C₀ t) ≤ R →
      ‖scaledCov A (igoCov A q τ m₀ C₀ (t + 1)) -
        (scaledCov A (igoCov A q τ m₀ C₀ t) -
          ((τ * alphaQuantile q * lambdaScore q + τ ^ 2 * lambdaScore q ^ 2) /
            ‖igoV A q τ m₀ C₀ t‖ ^ 2) •
            Matrix.vecMulVec (igoU A q τ m₀ C₀ t).ofLp (igoU A q τ m₀ C₀ t).ofLp)‖ ≤
        ε * lambdaMax A (igoCov A q τ m₀ C₀ t) := by
  have ho := (isLittleO_scaledCov_igoCov_succ hA hC₀ m₀ hq hτ hV R).bound hε
  rw [condFilter_def, Filter.eventually_inf_principal] at ho
  filter_upwards [ho] with t ht hcond
  have hC := posDef_igoCov hA hC₀ m₀ ⟨hq.1, by linarith [hq.2]⟩ hτ t
  simpa only [Real.norm_of_nonneg (lambdaMax_pos hA hC).le] using ht hcond

end AsymptoticUpdates

/-! ### Multiplicative trace expansion below the critical learning rate -/

section TraceGrowth

/-- Asymptotic trace-growth factor `ρ = 1 + β_q(τ) / (2 R d)` in dimension `d` under condition
number bound `R`. -/
def rhoFactor (q τ : ℝ) (d : ℕ) (R : ℝ) : ℝ :=
  1 + betaCoeff q τ / (2 * R * (d : ℝ))

/-- Defining formula for `rhoFactor`. -/
theorem rhoFactor_def (q τ : ℝ) (d : ℕ) (R : ℝ) :
    rhoFactor q τ d R = 1 + betaCoeff q τ / (2 * R * (d : ℝ)) := by rfl

/-- For `q ∈ (0, 1/2)`, `τ ∈ (0, τ_crit(q))`, `0 < d`, and `0 < R`, the growth factor `rhoFactor`
strictly exceeds `1`. -/
theorem one_lt_rhoFactor {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2))
    (hτ : τ ∈ Set.Ioo 0 (tauCrit q)) {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    1 < rhoFactor q τ d R := by
  rw [rhoFactor_def]
  have hβ : 0 < betaCoeff q τ := betaCoeff_pos hq hτ
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdiv : 0 < betaCoeff q τ / (2 * R * (d : ℝ)) := div_pos hβ (by positivity)
  linarith

section NonemptyTraceGrowth
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Below the critical learning rate `τ_crit(q)` and assuming `0 < limitObjValue A q τ m₀ C₀` and
`0 < R`, the covariance trace `Tr(A C_t)` eventually grows by at least `rhoFactor q τ |ι| R`
whenever `condNum A C_t ≤ R`. -/
theorem eventually_trace_igoCov_succ_ge_rhoFactor {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2))
    (hτ : τ ∈ Set.Ioo 0 (tauCrit q)) (hV : 0 < limitObjValue A q τ m₀ C₀) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ t in Filter.atTop, condNum A (igoCov A q τ m₀ C₀ t) ≤ R →
      rhoFactor q τ (Fintype.card ι) R * (A * igoCov A q τ m₀ C₀ t).trace ≤
        (A * igoCov A q τ m₀ C₀ (t + 1)).trace := by
  have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hτ_Ioc : τ ∈ Set.Ioc 0 1 := ⟨hτ.1, (tau_lt_one_of_lt_tauCrit hq hτ.2).le⟩
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let β : ℝ := betaCoeff q τ
  have hβ_pos : 0 < β := betaCoeff_pos hq hτ
  let ε : ℝ := β / (2 * R * d ^ 2)
  have hε_pos : 0 < ε := div_pos hβ_pos (by positivity)
  filter_upwards [eventually_igoV_ne_zero hA hC₀ m₀ hq1 hτ_Ioc hV,
    eventually_norm_scaledCov_igoCov_succ_le hA hC₀ m₀ hq hτ_Ioc hV R hε_pos] with t hv hnorm hcond
  have hC_t : (igoCov A q τ m₀ C₀ t).PosDef := posDef_igoCov hA hC₀ m₀ hq1 hτ_Ioc t
  let Err : Matrix ι ι ℝ :=
    scaledCov A (igoCov A q τ m₀ C₀ (t + 1)) -
      (scaledCov A (igoCov A q τ m₀ C₀ t) -
        ((τ * alphaQuantile q * lambdaScore q + τ ^ 2 * lambdaScore q ^ 2) /
          ‖igoV A q τ m₀ C₀ t‖ ^ 2) •
          Matrix.vecMulVec (igoU A q τ m₀ C₀ t).ofLp (igoU A q τ m₀ C₀ t).ofLp)
  have hErr_norm : ‖Err‖ ≤ ε * lambdaMax A (igoCov A q τ m₀ C₀ t) := hnorm hcond
  have htr_err : -(β / (2 * R * d)) * (A * igoCov A q τ m₀ C₀ t).trace ≤ Err.trace := by
    have htr_abs : |Err.trace| ≤ d * ‖Err‖ := by
      simpa only [Real.norm_eq_abs, d] using Matrix.norm_trace_le_card_mul_l2_opNorm Err
    have hd_err : d * ‖Err‖ ≤ (β / (2 * R * d)) * lambdaMax A (igoCov A q τ m₀ C₀ t) := by
      calc d * ‖Err‖ ≤ d * (ε * lambdaMax A (igoCov A q τ m₀ C₀ t)) :=
            mul_le_mul_of_nonneg_left hErr_norm hd_pos.le
        _ = (β / (2 * R * d)) * lambdaMax A (igoCov A q τ m₀ C₀ t) := by
            dsimp only [ε]; field_simp [hR.ne', hd_pos.ne']
    have hmax_le : lambdaMax A (igoCov A q τ m₀ C₀ t) ≤ (A * igoCov A q τ m₀ C₀ t).trace :=
      lambdaMax_le_trace_mul hA.posSemidef hC_t.posSemidef
    have habs_le : |Err.trace| ≤ (β / (2 * R * d)) * (A * igoCov A q τ m₀ C₀ t).trace :=
      (htr_abs.trans hd_err).trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
    linarith [(abs_le.mp habs_le).1]
  have htr_id : (A * igoCov A q τ m₀ C₀ (t + 1)).trace =
      (A * igoCov A q τ m₀ C₀ t).trace +
        (β / ‖igoV A q τ m₀ C₀ t‖ ^ 2) * ‖igoU A q τ m₀ C₀ t‖ ^ 2 + Err.trace := by
    have hdecomp : scaledCov A (igoCov A q τ m₀ C₀ (t + 1)) =
        scaledCov A (igoCov A q τ m₀ C₀ t) +
          (β / ‖igoV A q τ m₀ C₀ t‖ ^ 2) •
            Matrix.vecMulVec (igoU A q τ m₀ C₀ t).ofLp (igoU A q τ m₀ C₀ t).ofLp + Err := by
      dsimp only [Err, β]
      rw [betaCoeff_def, neg_div]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have htr := congrArg Matrix.trace hdecomp
    rw [trace_scaledCov hA.posSemidef, Matrix.trace_add, Matrix.trace_add,
      trace_scaledCov hA.posSemidef, Matrix.trace_smul, smul_eq_mul, trace_vecMulVec_self] at htr
    exact htr
  have huv_ge : β * lambdaMin A (igoCov A q τ m₀ C₀ t) ≤
      (β / ‖igoV A q τ m₀ C₀ t‖ ^ 2) * ‖igoU A q τ m₀ C₀ t‖ ^ 2 := by
    have hv_sq : 0 < ‖igoV A q τ m₀ C₀ t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hray : lambdaMin A (igoCov A q τ m₀ C₀ t) ≤
        ‖igoU A q τ m₀ C₀ t‖ ^ 2 / ‖igoV A q τ m₀ C₀ t‖ ^ 2 :=
      (le_div_iff₀ hv_sq).mpr
        (lambdaMin_mul_norm_igoV_sq_le_norm_igoU_sq hA.posSemidef hC_t.posSemidef)
    have hmul := mul_le_mul_of_nonneg_left hray hβ_pos.le
    linarith [show β * (‖igoU A q τ m₀ C₀ t‖ ^ 2 / ‖igoV A q τ m₀ C₀ t‖ ^ 2) =
      (β / ‖igoV A q τ m₀ C₀ t‖ ^ 2) * ‖igoU A q τ m₀ C₀ t‖ ^ 2 by ring]
  have hmin_ge : (1 / (R * d)) * (A * igoCov A q τ m₀ C₀ t).trace ≤
      lambdaMin A (igoCov A q τ m₀ C₀ t) := by
    have hmin_pos : 0 < lambdaMin A (igoCov A q τ m₀ C₀ t) := lambdaMin_pos hA hC_t
    have hcond' : lambdaMax A (igoCov A q τ m₀ C₀ t) ≤ R * lambdaMin A (igoCov A q τ m₀ C₀ t) := by
      rwa [condNum_def, div_le_iff₀ hmin_pos] at hcond
    have htr_card : (A * igoCov A q τ m₀ C₀ t).trace ≤
        d * lambdaMax A (igoCov A q τ m₀ C₀ t) :=
      trace_mul_le_card_mul_lambdaMax hA.posSemidef hC_t.posSemidef
    rw [one_div_mul_eq_div, div_le_iff₀ (mul_pos hR hd_pos)]
    calc (A * igoCov A q τ m₀ C₀ t).trace
        ≤ d * lambdaMax A (igoCov A q τ m₀ C₀ t) := htr_card
      _ ≤ d * (R * lambdaMin A (igoCov A q τ m₀ C₀ t)) :=
          mul_le_mul_of_nonneg_left hcond' hd_pos.le
      _ = lambdaMin A (igoCov A q τ m₀ C₀ t) * (R * d) := by ring
  have hmain_ge : (β / (R * d)) * (A * igoCov A q τ m₀ C₀ t).trace ≤
      (β / ‖igoV A q τ m₀ C₀ t‖ ^ 2) * ‖igoU A q τ m₀ C₀ t‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hmin_ge hβ_pos.le
    have h2 : β * ((1 / (R * d)) * (A * igoCov A q τ m₀ C₀ t).trace) =
        (β / (R * d)) * (A * igoCov A q τ m₀ C₀ t).trace := by ring
    linarith [huv_ge, h1, h2]
  have hrho_alg : rhoFactor q τ (Fintype.card ι) R * (A * igoCov A q τ m₀ C₀ t).trace =
      (A * igoCov A q τ m₀ C₀ t).trace +
        (β / (R * d)) * (A * igoCov A q τ m₀ C₀ t).trace +
        (-(β / (2 * R * d)) * (A * igoCov A q τ m₀ C₀ t).trace) := by
    rw [rhoFactor_def]
    dsimp only [β, d]
    field_simp [hR.ne', hd_pos.ne']
    ring
  linarith [htr_id, hmain_ge, htr_err, hrho_alg]

/-- Below the critical learning rate `τ_crit(q)` and assuming `0 < limitObjValue A q τ m₀ C₀`, for
every constant `R` there exists `ρ > 1` such that eventually `ρ * Tr(A C_t) ≤ Tr(A C_{t+1})`
whenever `condNum A C_t ≤ R`. -/
theorem exists_rho_trace_igoCov_succ_ge {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2))
    (hτ : τ ∈ Set.Ioo 0 (tauCrit q)) (hV : 0 < limitObjValue A q τ m₀ C₀) (R : ℝ) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ᶠ t in Filter.atTop, condNum A (igoCov A q τ m₀ C₀ t) ≤ R →
      ρ * (A * igoCov A q τ m₀ C₀ t).trace ≤ (A * igoCov A q τ m₀ C₀ (t + 1)).trace := by
  rcases lt_or_ge 0 R with hR | hR
  · exact ⟨rhoFactor q τ (Fintype.card ι) R, one_lt_rhoFactor hq hτ Fintype.card_pos hR,
      eventually_trace_igoCov_succ_ge_rhoFactor hA hC₀ m₀ hq hτ hV hR⟩
  · refine ⟨2, one_lt_two, Eventually.of_forall fun t hcond ↦ ?_⟩
    have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
    have hτ_Ioc : τ ∈ Set.Ioc 0 1 := ⟨hτ.1, (tau_lt_one_of_lt_tauCrit hq hτ.2).le⟩
    have h1 := one_le_condNum hA (posDef_igoCov hA hC₀ m₀ hq1 hτ_Ioc t)
    linarith

end NonemptyTraceGrowth

end TraceGrowth

end Papers.arxiv_2606_17523
