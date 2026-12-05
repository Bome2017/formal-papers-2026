module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Silano, Martin Saska, "Tilt as a
   Certified Resource: Preserving Motor Wrench-Rate Authority on Articulated Multirotors",
   arXiv:2609.21580 (v1), https://arxiv.org/abs/2609.21580v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2609_21580.ReadinessGradients
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Fold

/-!
# Zero-Sum Motor Authority Degeneracy and Certified Articulated Ascent

Formalization of Sections IV-A and IV-B ("The zero-sum degeneracy" and "Restoring the ascent
through articulation") of Silano and Saska (`arXiv:2609.21580v1`) in Lean 4 under standard Lean
axioms.

We establish rank and positive-definiteness equivalences for the wrench matrix $A(\alpha)$, spin
Jacobian $J_v(v,\alpha)$, and motor-only readiness co-metric $D(v,\alpha)$; prove Lagrange
multiplier existence and uniqueness together with the zero-sum constant-wrench motor authority
degeneracy $\gamma = 0$ at regular constrained readiness maximizers; construct the Moore--Penrose
pseudoinverse reduced tilt gradient $\tilde{g}$ and feasibility scaling $\beta$ certifying the
constant-wrench articulated ascent lower bound $\gamma_{\mathrm{art}} \ge \beta \|\tilde{g}\|_1
\bar{u}$; derive the purely geometric formula for $\tilde{g}$ at $v^\star$ on uniform platforms;
and prove bidirectionality of constant-wrench articulated perturbations.

## Main declarations

- `Papers.arxiv_2609_21580.ArticulatedMultirotor.surjective_mulVec_wrenchMat_iff_rank_eq`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.rank_jacV_eq_rank_wrenchMat_of_ne_zero`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.rank_jacV_eq_of_coMetric_posDef`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.rank_wrenchMat_eq_of_coMetric_posDef`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.coMetric_posDef_of_abs_lt_vSat_of_rank_jacV`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.isOpen_posDef_coMetric_left`: rank and
  positive-definiteness regularity of $A(\alpha)$, $J_v(v,\alpha)$, and $D(v,\alpha)$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.IsRegularConstrainedMax`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.motorConstWrenchSet`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.motorAscentGamma`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.existsUnique_lagrangeMultiplier`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.zero_sum_authority_degeneracy`: constrained
  regularity, KKT multiplier existence and uniqueness, and zero-sum constant-wrench motor ascent
  $\gamma = 0$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.artConstWrenchSet`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.artAscentGamma`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.jacVPseudoInv`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.reducedTiltGrad`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.motorCorrectionDir`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.artFeasibilityBeta`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.certified_articulated_ascent`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.certified_articulated_ascent_readiness`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.reducedTiltGrad_vStarVec_eq_two_mul_inv`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.bidirectional_articulated_perturbation`:
  Moore--Penrose reduced tilt gradient, feasibility factor $\beta$, certified articulated ascent
  bound $\gamma_{\mathrm{art}} \ge \beta \|\tilde{g}\|_1 \bar{u}$, uniform-rotor geometric
  simplification at $v^\star$, and bidirectionality.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21580v1`):

- `\label{sec:art}`,
  `\label{eq:zerosum}`: constrained regularity, KKT multiplier uniqueness, and zero-sum motor-only
  authority degeneracy.
- `\label{eq:gart}`, `\label{rem:bidirectional}`:
  servo-augmented constant-wrench ascent, Moore--Penrose lower bound, geometric formula for
  $\tilde{g}$ at $v^\star$, and bidirectionality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21580

open scoped Matrix Topology

namespace ArticulatedMultirotor

variable {m n : ℕ}

section RankAndCoMetricRegularity

private lemma vecMul_injective_of_mulVec_surjective {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : Function.Surjective M.mulVec) : Function.Injective M.vecMul := by
  intro x y hxy
  have hxy' : x ᵥ* M = y ᵥ* M := hxy
  obtain ⟨z, hz⟩ := hM (x - y)
  have hdot : (x - y) ⬝ᵥ (x - y) = 0 := by
    calc
      (x - y) ⬝ᵥ (x - y) = (x - y) ⬝ᵥ (M *ᵥ z) := by rw [hz]
      _ = ((x - y) ᵥ* M) ⬝ᵥ z := Matrix.dotProduct_mulVec (x - y) M z
      _ = 0 := by rw [Matrix.sub_vecMul, hxy', sub_self, zero_dotProduct]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)

/-- `wrenchMat` has surjective `mulVec` if and only if it has full row rank $m$. -/
theorem surjective_mulVec_wrenchMat_iff_rank_eq (V : ArticulatedMultirotor m n)
    (α : Fin n → ℝ) :
    Function.Surjective (V.wrenchMat α).mulVec ↔ (V.wrenchMat α).rank = m := by
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

/-- `jacV` has surjective `mulVec` if and only if it has full row rank $m$. -/
theorem surjective_mulVec_jacV_iff_rank_eq (V : ArticulatedMultirotor m n)
    (v α : Fin n → ℝ) :
    Function.Surjective (V.jacV v α).mulVec ↔ (V.jacV v α).rank = m := by
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

/-- `jacAlpha` has surjective `mulVec` if and only if it has full row rank $m$. -/
theorem surjective_mulVec_jacAlpha_iff_rank_eq (V : ArticulatedMultirotor m n)
    (v α : Fin n → ℝ) :
    Function.Surjective (V.jacAlpha v α).mulVec ↔ (V.jacAlpha v α).rank = m := by
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

/-- When all rotor spin speeds are nonzero, $J_v(v,\alpha)$ and $A(\alpha)$ have equal rank. -/
theorem rank_jacV_eq_rank_wrenchMat_of_ne_zero {V : ArticulatedMultirotor m n}
    {v α : Fin n → ℝ} (hv : ∀ i, v i ≠ 0) :
    (V.jacV v α).rank = (V.wrenchMat α).rank := by
  have hle₁ : (V.jacV v α).rank ≤ (V.wrenchMat α).rank := by
    rw [V.jacV_def]
    calc
      ((2 : ℝ) • (V.wrenchMat α * Matrix.diagonal fun i ↦ |v i|)).rank =
          ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) *
            (V.wrenchMat α * Matrix.diagonal fun i ↦ |v i|)).rank := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      _ ≤ (V.wrenchMat α * Matrix.diagonal fun i ↦ |v i|).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (V.wrenchMat α).rank := Matrix.rank_mul_le_left _ _
  have hrecover :
      V.wrenchMat α = V.jacV v α * Matrix.diagonal (fun i ↦ (2 * |v i|)⁻¹) := by
    ext j i
    rw [V.jacV_def, Matrix.smul_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
    have hpos : (2 : ℝ) * |v i| ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.mpr (hv i))
    calc
      V.wrenchMat α j i = V.wrenchMat α j i * ((2 * |v i|) * (2 * |v i|)⁻¹) := by
        rw [mul_inv_cancel₀ hpos, mul_one]
      _ = 2 * (V.wrenchMat α j i * (|v i| * (2 * |v i|)⁻¹)) := by ring
  have hle₂ : (V.wrenchMat α).rank ≤ (V.jacV v α).rank := by
    conv_lhs => rw [hrecover]
    exact Matrix.rank_mul_le_left _ _
  exact le_antisymm hle₁ hle₂

/-- Positive definiteness of $D(v,\alpha)$ implies full row rank $\mathrm{rank}\,J_v(v,\alpha)=m$.
-/
theorem rank_jacV_eq_of_coMetric_posDef {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) :
    (V.jacV v α).rank = m := by
  have hrD : (V.coMetric v α).rank = m := by
    rw [Matrix.rank_of_isUnit (V.coMetric v α) hD.isUnit, Fintype.card_fin]
  have hle : m ≤ (V.jacV v α).rank := by
    calc
      m = (V.coMetric v α).rank := hrD.symm
      _ = (V.jacV v α * V.motorWeightMat v * (V.jacV v α)ᵀ).rank := by rw [V.coMetric_def]
      _ ≤ (V.jacV v α).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
  exact le_antisymm (Matrix.rank_le_height _) hle

/-- Positive definiteness of $D(v,\alpha)$ implies surjectivity of $J_v(v,\alpha)$. -/
theorem surjective_mulVec_jacV_of_coMetric_posDef {V : ArticulatedMultirotor m n}
    {v α : Fin n → ℝ} (hD : (V.coMetric v α).PosDef) :
    Function.Surjective (V.jacV v α).mulVec :=
  (V.surjective_mulVec_jacV_iff_rank_eq v α).mpr (V.rank_jacV_eq_of_coMetric_posDef hD)

/-- Positive definiteness of $D(v,\alpha)$ implies full row rank $\mathrm{rank}\,A(\alpha) = m$. -/
theorem rank_wrenchMat_eq_of_coMetric_posDef {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) :
    (V.wrenchMat α).rank = m := by
  have hrD : (V.coMetric v α).rank = m := by
    rw [Matrix.rank_of_isUnit (V.coMetric v α) hD.isUnit, Fintype.card_fin]
  have hle : m ≤ (V.wrenchMat α).rank := by
    calc
      m = (V.coMetric v α).rank := hrD.symm
      _ = (((4 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *
            (V.wrenchMat α * V.psiDiag v * (V.wrenchMat α)ᵀ)).rank := by
        rw [V.coMetric_eq_four_mul_psi, Matrix.smul_mul, Matrix.one_mul]
      _ ≤ (V.wrenchMat α * V.psiDiag v * (V.wrenchMat α)ᵀ).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (V.wrenchMat α).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
  exact le_antisymm (Matrix.rank_le_height _) hle

/-- Strictly sub-saturated spin speeds and full row rank of $J_v(v,\alpha)$ imply
$D(v,\alpha) \succ 0$. -/
theorem coMetric_posDef_of_abs_lt_vSat_of_rank_jacV {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {v α : Fin n → ℝ} (hv : ∀ i, |v i| < V.vSat i)
    (hrank : (V.jacV v α).rank = m) :
    (V.coMetric v α).PosDef := by
  have hsurj : Function.Surjective (V.jacV v α).mulVec :=
    (V.surjective_mulVec_jacV_iff_rank_eq v α).mpr hrank
  have hinj : Function.Injective (V.jacV v α).vecMul :=
    vecMul_injective_of_mulVec_surjective hsurj
  have hdiag : (V.motorWeightMat v).PosDef := by
    rw [V.motorWeightMat_def]
    exact Matrix.PosDef.diagonal fun i ↦
      sq_pos_of_pos (V.aBar_pos_of_abs_lt_vSat (hV.jm_pos i) (hV.drag_pos i) (hv i))
  rw [V.coMetric_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same hinj

/-- On $\{v : 0 < |v| < v^{\mathrm{sat}}\}$, full row rank of $A(\alpha)$ implies
$D(v,\alpha) \succ 0$. -/
theorem coMetric_posDef_of_ne_zero_of_abs_lt_vSat_of_rank_wrenchMat
    {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators) {v α : Fin n → ℝ}
    (hne : ∀ i, v i ≠ 0) (hv : ∀ i, |v i| < V.vSat i) (hrank : (V.wrenchMat α).rank = m) :
    (V.coMetric v α).PosDef :=
  V.coMetric_posDef_of_abs_lt_vSat_of_rank_jacV hV hv
    ((V.rank_jacV_eq_rank_wrenchMat_of_ne_zero hne).trans hrank)

/-- Smoothness (differentiability) of $v \mapsto D(v,\alpha)$ for fixed tilt $\alpha$. -/
theorem differentiable_coMetric_left (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    Differentiable ℝ (fun v : Fin n → ℝ ↦ V.coMetric v α) := by
  intro v
  change DifferentiableAt ℝ (fun w (j : Fin m) (k : Fin m) ↦ V.coMetric w α j k) v
  rw [differentiableAt_pi]
  intro j
  rw [differentiableAt_pi]
  intro k
  have hfun :
      (fun w : Fin n → ℝ ↦ V.coMetric w α j k) =
        fun w ↦ ∑ i : Fin n,
          (4 * V.psi i (w i)) * (V.wrenchMat α j i * V.wrenchMat α k i) := by
    ext w
    simp [V.coMetric_eq_sum_vecMulVec, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [hfun]
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  have hpsi : DifferentiableAt ℝ (V.psi i) (v i) :=
    (V.hasDerivAt_psi i (v i)).differentiableAt
  fun_prop

/-- Continuity of $v \mapsto D(v,\alpha)$ for fixed tilt $\alpha$. -/
theorem continuous_coMetric_left (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    Continuous (fun v : Fin n → ℝ ↦ V.coMetric v α) :=
  (V.differentiable_coMetric_left α).continuous

/-- For fixed tilt $\alpha$, the domain $\{v \mid D(v,\alpha) \succ 0\}$ is open in $\mathbb{R}^n$.
-/
theorem isOpen_posDef_coMetric_left (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    IsOpen {v : Fin n → ℝ | (V.coMetric v α).PosDef} := by
  have heq :
      {v : Fin n → ℝ | (V.coMetric v α).PosDef} =
        {v : Fin n → ℝ | 0 < (V.coMetric v α).det} := by
    ext v
    exact ⟨fun h ↦ h.det_pos, fun h ↦
      (V.coMetric_posSemidef v α).posDef_iff_det_ne_zero.mpr h.ne'⟩
  rw [heq]
  exact isOpen_lt continuous_const (continuous_id.matrix_det.comp (V.continuous_coMetric_left α))

end RankAndCoMetricRegularity

section ZeroSumDegeneracy

/-- At any strictly positive spin vector $v_0 > 0$, each component of $v \mapsto w(v,\alpha)$ is
$C^1$ at $v_0$. -/
theorem contDiffAt_wrench_left_of_pos {V : ArticulatedMultirotor m n} {v₀ α : Fin n → ℝ}
    (hv : ∀ i, 0 < v₀ i) (j : Fin m) :
    ContDiffAt ℝ 1 (fun v ↦ V.wrench v α j) v₀ := by
  let q : (Fin n → ℝ) → ℝ := fun v ↦ ∑ i : Fin n, V.col i (α i) j * (v i) ^ 2
  have hq : ContDiffAt ℝ 1 q v₀ := by
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hp : ContDiff ℝ 1
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) i) :=
      ContinuousLinearMap.contDiff _
    exact contDiffAt_const.mul ((hp.pow 2).contDiffAt (n := 1))
  have hopen : IsOpen {v : Fin n → ℝ | ∀ i, 0 < v i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hev : (fun v ↦ V.wrench v α j) =ᶠ[𝓝 v₀] q := by
    filter_upwards [hopen.mem_nhds hv] with v hv'
    rw [V.wrench_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [phi_of_nonneg (hv' i).le]
  exact hq.congr_of_eventuallyEq hev

/-- At any strictly positive spin vector $v_0 > 0$, the Fréchet derivative of component $j$ of
$v \mapsto w(v,\alpha)$ at $v_0$ evaluates on $\xi$ to $(J_v(v_0,\alpha)\xi)_j$. -/
theorem fderiv_wrench_left_apply_of_pos {V : ArticulatedMultirotor m n} {v₀ α : Fin n → ℝ}
    (hv : ∀ i, 0 < v₀ i) (j : Fin m) (ξ : Fin n → ℝ) :
    fderiv ℝ (fun v ↦ V.wrench v α j) v₀ ξ = (V.jacV v₀ α *ᵥ ξ) j := by
  let q : (Fin n → ℝ) → ℝ := fun v ↦ ∑ i : Fin n, V.col i (α i) j * (v i) ^ 2
  have hopen : IsOpen {v : Fin n → ℝ | ∀ i, 0 < v i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hev : (fun v ↦ V.wrench v α j) =ᶠ[𝓝 v₀] q := by
    filter_upwards [hopen.mem_nhds hv] with v hv'
    rw [V.wrench_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [phi_of_nonneg (hv' i).le]
  let projI : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) i
  have hq_deriv :
      HasFDerivAt q
        (∑ i : Fin n, ((2 * V.col i (α i) j * v₀ i : ℝ) • projI i)) v₀ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hp : HasFDerivAt (fun v : Fin n → ℝ ↦ v i) (projI i) v₀ :=
      (projI i).hasFDerivAt (x := v₀)
    have hsq : HasFDerivAt (fun v : Fin n → ℝ ↦ (v i) ^ 2)
        (((2 * v₀ i : ℝ) • projI i)) v₀ := by
      refine ((hp.fun_mul hp).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ sq (v i))).congr_fderiv ?_
      ext u
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    convert hsq.const_mul (V.col i (α i) j) using 1
    ext u
    simp only [smul_apply, projI, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hfderiv : HasFDerivAt (fun v ↦ V.wrench v α j)
      (∑ i : Fin n, (2 * V.col i (α i) j * v₀ i) • projI i) v₀ :=
    hq_deriv.congr_of_eventuallyEq hev
  rw [hfderiv.fderiv, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, projI, ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, V.jacV_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_of_pos (hv i)]

/-- Regularity conditions for a constant-wrench local maximizer $v_0$ of $L(\cdot,\alpha)$:
strict interiority $0 < v_0 < v^{\mathrm{sat}}$, full row rank $\mathrm{rank}\,J_v(v_0,\alpha)=m$,
and constrained local optimality on $\{v \mid w(v,\alpha) = w(v_0,\alpha)\}$. -/
def IsRegularConstrainedMax (V : ArticulatedMultirotor m n) (α v₀ : Fin n → ℝ) : Prop :=
  (∀ i, 0 < v₀ i ∧ v₀ i < V.vSat i) ∧
    (V.jacV v₀ α).rank = m ∧
    IsLocalMaxOn (fun v ↦ V.readinessLevel v α) {v | V.wrench v α = V.wrench v₀ α} v₀

/-- Defining equation for `IsRegularConstrainedMax`. -/
theorem isRegularConstrainedMax_def (V : ArticulatedMultirotor m n) (α v₀ : Fin n → ℝ) :
    V.IsRegularConstrainedMax α v₀ =
      ((∀ i, 0 < v₀ i ∧ v₀ i < V.vSat i) ∧
        (V.jacV v₀ α).rank = m ∧
        IsLocalMaxOn (fun v ↦ V.readinessLevel v α) {v | V.wrench v α = V.wrench v₀ α} v₀) :=
  Eq.refl _

@[simp, grind =]
theorem isRegularConstrainedMax_iff (V : ArticulatedMultirotor m n) (α v₀ : Fin n → ℝ) :
    V.IsRegularConstrainedMax α v₀ ↔
      (∀ i, 0 < v₀ i ∧ v₀ i < V.vSat i) ∧
        (V.jacV v₀ α).rank = m ∧
        IsLocalMaxOn (fun v ↦ V.readinessLevel v α) {v | V.wrench v α = V.wrench v₀ α} v₀ :=
  Iff.rfl

/-- Under `PositiveActuators`, any `IsRegularConstrainedMax` point satisfies
$D(v_0,\alpha)\succ 0$. -/
theorem IsRegularConstrainedMax.coMetric_posDef {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {α v₀ : Fin n → ℝ} (hreg : V.IsRegularConstrainedMax α v₀) :
    (V.coMetric v₀ α).PosDef := by
  refine V.coMetric_posDef_of_abs_lt_vSat_of_rank_jacV hV (fun i ↦ ?_) hreg.2.1
  rw [abs_of_pos (hreg.1 i).1]
  exact (hreg.1 i).2

/-- For $0 < v_0 < v^{\mathrm{sat}}$, constrained local optimality on
$\{w(v,\alpha)=w(v_0,\alpha)\}$ is equivalent to constrained local optimality restricted to
$\{0 < v < v^{\mathrm{sat}}\}$. -/
theorem isLocalMaxOn_wrench_iff_inter_interior (V : ArticulatedMultirotor m n)
    {α v₀ : Fin n → ℝ} (hv : ∀ i, 0 < v₀ i ∧ v₀ i < V.vSat i) :
    IsLocalMaxOn (fun v ↦ V.readinessLevel v α) {v | V.wrench v α = V.wrench v₀ α} v₀ ↔
      IsLocalMaxOn (fun v ↦ V.readinessLevel v α)
        {v | (∀ i, 0 < v i ∧ v i < V.vSat i) ∧ V.wrench v α = V.wrench v₀ α} v₀ := by
  have hopen : IsOpen {v : Fin n → ℝ | ∀ i, 0 < v i ∧ v i < V.vSat i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
  constructor
  · intro h
    exact h.mono fun v hv' ↦ hv'.2
  · intro h
    rw [IsLocalMaxOn, nhdsWithin_eq_iff_eventuallyEqSet.mpr]
    · exact h
    filter_upwards [hopen.mem_nhds hv] with v hv'
    simp [hv']

/-- Motor-only constant-wrench admissible rate set
$\{\xi \in \mathbb{R}^n : J_v(v,\alpha)\xi = 0,\; |\xi_i| \le \bar{a}_i(v_i)\}$. -/
noncomputable def motorConstWrenchSet (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {ξ | V.jacV v α *ᵥ ξ = 0 ∧ ξ ∈ V.motorRateBox v}

/-- Defining equation for `motorConstWrenchSet`. -/
theorem motorConstWrenchSet_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.motorConstWrenchSet v α = {ξ | V.jacV v α *ᵥ ξ = 0 ∧ ξ ∈ V.motorRateBox v} :=
  Eq.refl _

@[simp, grind =]
theorem mem_motorConstWrenchSet_iff (V : ArticulatedMultirotor m n) (v α ξ : Fin n → ℝ) :
    ξ ∈ V.motorConstWrenchSet v α ↔
      V.jacV v α *ᵥ ξ = 0 ∧ ∀ i, |ξ i| ≤ V.aBar i (v i) := by
  rw [motorConstWrenchSet_def, Set.mem_ofPred_eq, V.mem_motorRateBox_iff]

/-- Whenever $\bar{a}_i(v_i) \ge 0$ for all $i$, $\xi = 0$ is admissible for constant wrench. -/
theorem zero_mem_motorConstWrenchSet {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ V.aBar i (v i)) :
    (0 : Fin n → ℝ) ∈ V.motorConstWrenchSet v α := by
  rw [V.mem_motorConstWrenchSet_iff]
  exact ⟨Matrix.mulVec_zero _, fun i ↦ by simpa using ha i⟩

/-- Motor-only constant-wrench authority ascent
$\gamma = \sup\{\nabla_v L^{\!\top}\xi : J_v\xi = 0,\; |\xi| \le \bar{a}\}$. -/
noncomputable def motorAscentGamma (V : ArticulatedMultirotor m n) (gV v α : Fin n → ℝ) : ℝ :=
  sSup ((fun ξ ↦ gV ⬝ᵥ ξ) '' V.motorConstWrenchSet v α)

/-- Defining equation for `motorAscentGamma`. -/
theorem motorAscentGamma_def (V : ArticulatedMultirotor m n) (gV v α : Fin n → ℝ) :
    V.motorAscentGamma gV v α = sSup ((fun ξ ↦ gV ⬝ᵥ ξ) '' V.motorConstWrenchSet v α) :=
  Eq.refl _

/-- Existence and uniqueness of the Lagrange multiplier $\lambda \in \mathbb{R}^m$ satisfying
$\nabla_v L(v_0,\alpha) = J_v(v_0,\alpha)^{\!\top}\lambda$ at any regular constrained maximizer. -/
theorem existsUnique_lagrangeMultiplier {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {α v₀ : Fin n → ℝ} (hreg : V.IsRegularConstrainedMax α v₀) :
    ∃! lam : Fin m → ℝ, V.gradVReadiness v₀ α = (V.jacV v₀ α)ᵀ *ᵥ lam := by
  let P : Optimization.NonlinearProgram (Fin n → ℝ) (Fin m) Empty :=
    { obj := fun v ↦ -V.readinessLevel v α
      eqCon := fun j v ↦ V.wrench v α j - V.wrench v₀ α j
      ineqCon := Empty.elim }
  have hvpos : ∀ i, 0 < v₀ i := fun i ↦ (hreg.1 i).1
  have hD : (V.coMetric v₀ α).PosDef := hreg.coMetric_posDef hV
  have hsurj : Function.Surjective (V.jacV v₀ α).mulVec :=
    (V.surjective_mulVec_jacV_iff_rank_eq v₀ α).mpr hreg.2.1
  have hfeas : P.IsFeasible v₀ := ⟨fun j ↦ sub_self _, fun j ↦ Empty.elim j⟩
  have hfeasset : P.feasibleSet = {v | V.wrench v α = V.wrench v₀ α} := by
    ext v
    simp only [P.mem_feasibleSet_iff, P.isFeasible_iff, Set.mem_ofPred_eq, IsEmpty.forall_iff,
      and_true, P, sub_eq_zero, funext_iff]
  have hmin : IsLocalMinOn P.obj P.feasibleSet v₀ := by
    rw [hfeasset]
    exact hreg.2.2.neg
  have hObj : DifferentiableAt ℝ P.obj v₀ :=
    (V.hasFDerivAt_readinessLevel_v hD).differentiableAt.neg
  have hEq : ∀ j : Fin m, ContDiffAt ℝ 1 (P.eqCon j) v₀ := fun j ↦
    (V.contDiffAt_wrench_left_of_pos hvpos j).sub contDiffAt_const
  have hIneq : ∀ j : Empty, ContDiffAt ℝ 1 (P.ineqCon j) v₀ := fun j ↦ Empty.elim j
  have hfderivEq : ∀ (j : Fin m) (ξ : Fin n → ℝ),
      fderiv ℝ (P.eqCon j) v₀ ξ = (V.jacV v₀ α *ᵥ ξ) j := by
    intro j ξ
    change fderiv ℝ (fun v ↦ V.wrench v α j - V.wrench v₀ α j) v₀ ξ = _
    rw [fderiv_sub_const, V.fderiv_wrench_left_apply_of_pos hvpos j ξ]
  have hlicq : P.HasLICQ v₀ := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero]
    intro μ lam _ hsum
    refine ⟨?_, funext fun j ↦ Empty.elim j⟩
    obtain ⟨ξ, hξ⟩ := hsurj μ
    have heval := ContinuousLinearMap.ext_iff.mp hsum ξ
    simp only [Fintype.univ_ofIsEmpty, Finset.sum_empty, add_zero, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply, hfderivEq] at heval
    rw [show (∑ i : Fin m, μ i * (V.jacV v₀ α *ᵥ ξ) i) = μ ⬝ᵥ (V.jacV v₀ α *ᵥ ξ) from rfl,
      hξ] at heval
    exact dotProduct_self_eq_zero.mp heval
  have hkkt_iff : ∀ lam : Fin m → ℝ,
      P.IsKKTPoint v₀ (-lam) Empty.elim ↔
        V.gradVReadiness v₀ α = (V.jacV v₀ α)ᵀ *ᵥ lam := by
    intro lam
    rw [P.isKKTPoint_iff]
    simp only [hfeas, IsEmpty.forall_iff, Fintype.univ_ofIsEmpty, Finset.sum_empty, sub_zero,
      true_and, ContinuousLinearMap.ext_iff, sub_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, Pi.neg_apply, smul_eq_mul, zero_apply, hfderivEq]
    have hfderivObj : ∀ ξ : Fin n → ℝ,
        fderiv ℝ P.obj v₀ ξ = -(V.gradVReadiness v₀ α ⬝ᵥ ξ) := by
      intro ξ
      change fderiv ℝ (-fun v ↦ V.readinessLevel v α) v₀ ξ = _
      rw [fderiv_neg, neg_apply, V.fderiv_readinessLevel_v_apply hD ξ]
    constructor
    · intro h
      ext i
      have hi := h (Pi.single i 1)
      rw [hfderivObj] at hi
      have hdot₁ : V.gradVReadiness v₀ α ⬝ᵥ Pi.single i 1 = V.gradVReadiness v₀ α i := by
        simp [dotProduct, Pi.single_apply]
      have hdot₂ :
          (∑ j : Fin m, -lam j * (V.jacV v₀ α *ᵥ Pi.single i 1) j) =
            -((V.jacV v₀ α)ᵀ *ᵥ lam) i := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
      rw [hdot₁, hdot₂] at hi
      linarith
    · intro h ξ
      rw [hfderivObj, h]
      have hsum :
          (∑ j : Fin m, -lam j * (V.jacV v₀ α *ᵥ ξ) j) = -(lam ⬝ᵥ (V.jacV v₀ α *ᵥ ξ)) := by
        simp [dotProduct, neg_mul]
      rw [hsum, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.transpose_transpose]
      ring
  obtain ⟨⟨μ₀, e₀⟩, hp₀, huniq⟩ :=
    P.existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hfeas hmin hObj hEq hIneq hlicq
  have he₀ : e₀ = Empty.elim := funext fun j ↦ Empty.elim j
  rw [he₀] at hp₀
  refine ⟨-μ₀, (hkkt_iff (-μ₀)).mp (by simpa using hp₀), fun lam hlam ↦ ?_⟩
  have hp_lam : P.IsKKTPoint v₀ (-lam) Empty.elim := (hkkt_iff lam).mpr hlam
  have heq_pair := huniq (-lam, Empty.elim) hp_lam
  have hneg : -lam = μ₀ := congrArg Prod.fst heq_pair
  exact neg_eq_iff_eq_neg.mp hneg

/-- Zero-sum motor-only authority degeneracy: at any regular constant-wrench local maximizer $v_0$,
the feasible set is nonempty, a unique Lagrange multiplier $\lambda$ satisfies
$\nabla_v L(v_0,\alpha) = J_v(v_0,\alpha)^{\!\top}\lambda$, every constant-wrench motor-rate
perturbation $\xi$ satisfies $\nabla_v L(v_0,\alpha)^{\!\top}\xi = 0$, and the maximum motor-only
constant-wrench readiness ascent is $\gamma = 0$. -/
theorem zero_sum_authority_degeneracy {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {α v₀ : Fin n → ℝ} (hreg : V.IsRegularConstrainedMax α v₀) :
    (0 : Fin n → ℝ) ∈ V.motorConstWrenchSet v₀ α ∧
      (∃! lam : Fin m → ℝ, V.gradVReadiness v₀ α = (V.jacV v₀ α)ᵀ *ᵥ lam) ∧
      (∀ ξ ∈ V.motorConstWrenchSet v₀ α, V.gradVReadiness v₀ α ⬝ᵥ ξ = 0) ∧
      IsMaxOn (fun ξ ↦ V.gradVReadiness v₀ α ⬝ᵥ ξ) (V.motorConstWrenchSet v₀ α) 0 ∧
      V.motorAscentGamma (V.gradVReadiness v₀ α) v₀ α = 0 := by
  have ha : ∀ i, 0 ≤ V.aBar i (v₀ i) := fun i ↦
    (V.aBar_pos_of_abs_lt_vSat (hV.jm_pos i) (hV.drag_pos i)
      (by rw [abs_of_pos (hreg.1 i).1]; exact (hreg.1 i).2)).le
  have h0 : (0 : Fin n → ℝ) ∈ V.motorConstWrenchSet v₀ α := V.zero_mem_motorConstWrenchSet ha
  obtain ⟨lam, hlam, huniq⟩ := V.existsUnique_lagrangeMultiplier hV hreg
  have horth : ∀ ξ ∈ V.motorConstWrenchSet v₀ α, V.gradVReadiness v₀ α ⬝ᵥ ξ = 0 := by
    intro ξ hξ
    rw [V.mem_motorConstWrenchSet_iff] at hξ
    rw [hlam, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.transpose_transpose,
      hξ.1, dotProduct_zero]
  have hmax : IsMaxOn (fun ξ ↦ V.gradVReadiness v₀ α ⬝ᵥ ξ) (V.motorConstWrenchSet v₀ α) 0 := by
    intro ξ hξ
    simp [horth ξ hξ]
  have himg :
      (fun ξ ↦ V.gradVReadiness v₀ α ⬝ᵥ ξ) '' V.motorConstWrenchSet v₀ α = {(0 : ℝ)} := by
    ext r
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact Set.mem_singleton_iff.mpr (horth ξ hξ)
    · rintro rfl
      exact ⟨0, h0, dotProduct_zero _⟩
  refine ⟨h0, ⟨lam, hlam, huniq⟩, horth, hmax, ?_⟩
  rw [V.motorAscentGamma_def, himg, csSup_singleton]

end ZeroSumDegeneracy

section CertifiedArticulatedAscent

/-- Coordinatewise real sign vector $\mathrm{sign}(x) \in \{-1,0,1\}^n$. -/
noncomputable def signVec (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.sign (x i)

/-- Defining equation for `signVec`. -/
theorem signVec_def (x : Fin n → ℝ) : signVec x = fun i ↦ Real.sign (x i) :=
  Eq.refl _

@[simp, grind =]
theorem signVec_apply (x : Fin n → ℝ) (i : Fin n) : signVec x i = Real.sign (x i) :=
  Eq.refl _

/-- Coordinate $\ell_1$ norm $\|x\|_1 = \sum_i |x_i|$ on $\mathbb{R}^n$. -/
def l1Norm (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |x i|

/-- Defining equation for `l1Norm`. -/
theorem l1Norm_def (x : Fin n → ℝ) : l1Norm x = ∑ i : Fin n, |x i| :=
  Eq.refl _

/-- Nonnegativity of the $\ell_1$ norm. -/
theorem l1Norm_nonneg (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

/-- Identity $\mathrm{sign}(x)^{\!\top} x = \|x\|_1$ for every $x \in \mathbb{R}^n$. -/
theorem signVec_dotProduct_self (x : Fin n → ℝ) : signVec x ⬝ᵥ x = l1Norm x := by
  rw [dotProduct, l1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signVec_apply]
  rcases lt_trichotomy (x i) 0 with hn | hz | hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn]
    ring
  · rw [hz]
    simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

/-- Admissible servo tilt-rate box $\{\mu \in \mathbb{R}^n : |\mu_i| \le \bar{u}\}$. -/
def servoRateBox (V : ArticulatedMultirotor m n) : Set (Fin n → ℝ) :=
  {μ | ∀ i, |μ i| ≤ V.uBar}

/-- Defining equation for `servoRateBox`. -/
theorem servoRateBox_def (V : ArticulatedMultirotor m n) :
    V.servoRateBox = {μ | ∀ i, |μ i| ≤ V.uBar} :=
  Eq.refl _

@[simp, grind =]
theorem mem_servoRateBox_iff (V : ArticulatedMultirotor m n) (μ : Fin n → ℝ) :
    μ ∈ V.servoRateBox ↔ ∀ i, |μ i| ≤ V.uBar :=
  Iff.rfl

/-- Constant-wrench articulated actuator-rate set
$\{(\xi,\mu) : J_v\xi + J_\alpha\mu = 0,\; |\xi| \le \bar{a},\; |\mu| \le \bar{u}\}$. -/
noncomputable def artConstWrenchSet (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | V.jacV v α *ᵥ p.1 + V.jacAlpha v α *ᵥ p.2 = 0 ∧
    p.1 ∈ V.motorRateBox v ∧ p.2 ∈ V.servoRateBox}

/-- Defining equation for `artConstWrenchSet`. -/
theorem artConstWrenchSet_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.artConstWrenchSet v α =
      {p | V.jacV v α *ᵥ p.1 + V.jacAlpha v α *ᵥ p.2 = 0 ∧
        p.1 ∈ V.motorRateBox v ∧ p.2 ∈ V.servoRateBox} :=
  Eq.refl _

@[simp, grind =]
theorem mem_artConstWrenchSet_iff (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ V.artConstWrenchSet v α ↔
      V.jacV v α *ᵥ p.1 + V.jacAlpha v α *ᵥ p.2 = 0 ∧
        (∀ i, |p.1 i| ≤ V.aBar i (v i)) ∧ (∀ i, |p.2 i| ≤ V.uBar) := by
  rw [artConstWrenchSet_def, Set.mem_ofPred_eq, V.mem_motorRateBox_iff, V.mem_servoRateBox_iff]

/-- Whenever $\bar{a}_i(v_i) \ge 0$ and $\bar{u} \ge 0$, $(0,0)$ is an admissible constant-wrench
articulated rate pair. -/
theorem zero_mem_artConstWrenchSet {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ V.aBar i (v i)) (hu : 0 ≤ V.uBar) :
    ((0 : Fin n → ℝ), (0 : Fin n → ℝ)) ∈ V.artConstWrenchSet v α := by
  rw [V.mem_artConstWrenchSet_iff]
  exact ⟨by simp, fun i ↦ by simpa using ha i, fun i ↦ by simpa using hu⟩

/-- Compactness of the constant-wrench articulated actuator-rate feasible set. -/
theorem isCompact_artConstWrenchSet (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    IsCompact (V.artConstWrenchSet v α) := by
  have hbox₁ : IsCompact (V.motorRateBox v) := by
    have heq : V.motorRateBox v =
        Set.pi Set.univ fun i ↦ Set.Icc (-V.aBar i (v i)) (V.aBar i (v i)) := by
      ext ξ
      simp [V.mem_motorRateBox_iff, abs_le, Pi.le_def, forall_and]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox₂ : IsCompact V.servoRateBox := by
    have heq : V.servoRateBox = Set.pi Set.univ fun _ ↦ Set.Icc (-V.uBar) V.uBar := by
      ext μ
      simp [V.mem_servoRateBox_iff, abs_le, Pi.le_def, forall_and]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) |
      V.jacV v α *ᵥ p.1 + V.jacAlpha v α *ᵥ p.2 = 0} := by
    have hcont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        V.jacV v α *ᵥ p.1 + V.jacAlpha v α *ᵥ p.2) :=
      continuous_pi fun j ↦ by
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        fun_prop
    exact isClosed_eq hcont continuous_const
  have heq : V.artConstWrenchSet v α =
      (V.motorRateBox v ×ˢ V.servoRateBox) ∩
        {p | V.jacV v α *ᵥ p.1 + V.jacAlpha v α *ᵥ p.2 = 0} := by
    ext p
    rw [Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, V.artConstWrenchSet_def,
      Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (hbox₁.prod hbox₂).inter_right hclosed

/-- Servo-augmented constant-wrench authority ascent
$\gamma_{\mathrm{art}} = \sup\{\nabla_v L^{\!\top}\xi + \nabla_\alpha L^{\!\top}\mu :
J_v\xi + J_\alpha\mu = 0,\; |\xi| \le \bar{a},\; |\mu| \le \bar{u}\}$. -/
noncomputable def artAscentGamma (V : ArticulatedMultirotor m n)
    (gV gAlpha v α : Fin n → ℝ) : ℝ :=
  sSup ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ gV ⬝ᵥ p.1 + gAlpha ⬝ᵥ p.2) ''
    V.artConstWrenchSet v α)

/-- Defining equation for `artAscentGamma`. -/
theorem artAscentGamma_def (V : ArticulatedMultirotor m n) (gV gAlpha v α : Fin n → ℝ) :
    V.artAscentGamma gV gAlpha v α =
      sSup ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ gV ⬝ᵥ p.1 + gAlpha ⬝ᵥ p.2) ''
        V.artConstWrenchSet v α) :=
  Eq.refl _

private lemma continuous_artLinearObj (gV gAlpha : Fin n → ℝ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ gV ⬝ᵥ p.1 + gAlpha ⬝ᵥ p.2) := by
  simp only [dotProduct]
  fun_prop

private lemma bddAbove_image_artConstWrenchSet {V : ArticulatedMultirotor m n}
    (gV gAlpha : Fin n → ℝ) {v α : Fin n → ℝ} :
    BddAbove ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ gV ⬝ᵥ p.1 + gAlpha ⬝ᵥ p.2) ''
      V.artConstWrenchSet v α) :=
  ((V.isCompact_artConstWrenchSet v α).image (continuous_artLinearObj gV gAlpha)).bddAbove

/-- Attainment of the maximum in $\gamma_{\mathrm{art}}$ over the compact feasible set. -/
theorem exists_isMaxOn_artConstWrenchSet {V : ArticulatedMultirotor m n}
    (gV gAlpha : Fin n → ℝ) {v α : Fin n → ℝ} (ha : ∀ i, 0 ≤ V.aBar i (v i))
    (hu : 0 ≤ V.uBar) :
    ∃ p ∈ V.artConstWrenchSet v α,
      IsMaxOn (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ gV ⬝ᵥ q.1 + gAlpha ⬝ᵥ q.2)
        (V.artConstWrenchSet v α) p ∧
        gV ⬝ᵥ p.1 + gAlpha ⬝ᵥ p.2 = V.artAscentGamma gV gAlpha v α := by
  obtain ⟨p, hp, hmax⟩ := (V.isCompact_artConstWrenchSet v α).exists_isMaxOn
    ⟨(0, 0), V.zero_mem_artConstWrenchSet ha hu⟩ (continuous_artLinearObj gV gAlpha).continuousOn
  refine ⟨p, hp, hmax, ?_⟩
  rw [V.artAscentGamma_def]
  exact le_antisymm
    (le_csSup (bddAbove_image_artConstWrenchSet gV gAlpha) ⟨p, hp, rfl⟩)
    (csSup_le ⟨gV ⬝ᵥ p.1 + gAlpha ⬝ᵥ p.2, ⟨p, hp, rfl⟩⟩
      (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq))

/-- Enlarging motor redistribution with tilt rates cannot decrease constant-wrench ascent:
$\gamma \le \gamma_{\mathrm{art}}$. -/
theorem motorAscentGamma_le_artAscentGamma {V : ArticulatedMultirotor m n}
    (gV gAlpha : Fin n → ℝ) {v α : Fin n → ℝ} (ha : ∀ i, 0 ≤ V.aBar i (v i))
    (hu : 0 ≤ V.uBar) :
    V.motorAscentGamma gV v α ≤ V.artAscentGamma gV gAlpha v α := by
  rw [V.motorAscentGamma_def, V.artAscentGamma_def]
  refine csSup_le ⟨0, ⟨0, V.zero_mem_motorConstWrenchSet ha, dotProduct_zero _⟩⟩ ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have hmem : (ξ, (0 : Fin n → ℝ)) ∈ V.artConstWrenchSet v α := by
    rw [V.mem_motorConstWrenchSet_iff] at hξ
    rw [V.mem_artConstWrenchSet_iff]
    exact ⟨by simp [hξ.1], hξ.2, fun i ↦ by simpa using hu⟩
  refine le_csSup (bddAbove_image_artConstWrenchSet gV gAlpha) ⟨(ξ, 0), hmem, ?_⟩
  simp

/-- Moore--Penrose pseudoinverse $J_v(v,\alpha)^{+} \in \mathbb{R}^{n \times m}$ of the spin-rate
wrench Jacobian, constructed from `LinearMap.moorePenroseInverse` on Euclidean space. -/
noncomputable def jacVPseudoInv (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.toEuclideanLin.symm (Matrix.toEuclideanLin (V.jacV v α)).moorePenroseInverse

/-- Defining equation for `jacVPseudoInv`. -/
theorem jacVPseudoInv_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.jacVPseudoInv v α =
      Matrix.toEuclideanLin.symm (Matrix.toEuclideanLin (V.jacV v α)).moorePenroseInverse :=
  Eq.refl _

/-- `jacVPseudoInv` represents the Euclidean Moore--Penrose inverse of `jacV`. -/
theorem isMoorePenroseInverse_jacVPseudoInv (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    (Matrix.toEuclideanLin (V.jacV v α)).IsMoorePenroseInverse
      (Matrix.toEuclideanLin (V.jacVPseudoInv v α)) := by
  simp [V.jacVPseudoInv_def, LinearMap.isMoorePenroseInverse_moorePenroseInverse]

/-- Right-inverse property $J_v(v,\alpha) J_v(v,\alpha)^{+} = I_m$ when $J_v(v,\alpha)$ has
surjective `mulVec`. -/
theorem jacV_mul_jacVPseudoInv_of_surjective {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hsurj : Function.Surjective (V.jacV v α).mulVec) :
    V.jacV v α * V.jacVPseudoInv v α = 1 := by
  have hsurjE : Function.Surjective (Matrix.toEuclideanLin (V.jacV v α)) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj (WithLp.ofLp y)
    refine ⟨WithLp.toLp 2 x, ?_⟩
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hx, WithLp.toLp_ofLp]
  have hcomp :=
    LinearMap.comp_moorePenroseInverse_of_surjective (Matrix.toEuclideanLin (V.jacV v α)) hsurjE
  have hmat := congrArg Matrix.toEuclideanLin.symm hcomp
  rw [Matrix.toLpLin_symm_comp (R := ℝ) 2 2 2, LinearEquiv.symm_apply_apply,
    Matrix.toLpLin_symm_id, ← V.jacVPseudoInv_def] at hmat
  exact hmat

/-- Right-inverse property $J_v(v,\alpha) J_v(v,\alpha)^{+} = I_m$ under full row rank $m$. -/
theorem jacV_mul_jacVPseudoInv_of_rank_eq {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hrank : (V.jacV v α).rank = m) :
    V.jacV v α * V.jacVPseudoInv v α = 1 :=
  V.jacV_mul_jacVPseudoInv_of_surjective ((V.surjective_mulVec_jacV_iff_rank_eq v α).mpr hrank)

/-- Reduced tilt gradient $\tilde{g} = g_\alpha - J_\alpha^{\!\top}(J_v^{+})^{\!\top} g_v$. -/
noncomputable def reducedTiltGrad (V : ArticulatedMultirotor m n)
    (gV gAlpha v α : Fin n → ℝ) : Fin n → ℝ :=
  gAlpha - (V.jacAlpha v α)ᵀ *ᵥ ((V.jacVPseudoInv v α)ᵀ *ᵥ gV)

/-- Defining equation for `reducedTiltGrad`. -/
theorem reducedTiltGrad_def (V : ArticulatedMultirotor m n) (gV gAlpha v α : Fin n → ℝ) :
    V.reducedTiltGrad gV gAlpha v α =
      gAlpha - (V.jacAlpha v α)ᵀ *ᵥ ((V.jacVPseudoInv v α)ᵀ *ᵥ gV) :=
  Eq.refl _

@[simp]
theorem reducedTiltGrad_zero_left (V : ArticulatedMultirotor m n) (gAlpha v α : Fin n → ℝ) :
    V.reducedTiltGrad 0 gAlpha v α = gAlpha := by
  simp [reducedTiltGrad_def]

/-- At any constrained stationarity point where $g_v = J_v^{\!\top}\lambda$ and
$\mathrm{rank}\,J_v = m$, the reduced tilt gradient equals the Lagrangian tilt gradient
$g_\alpha - J_\alpha^{\!\top}\lambda$. -/
theorem reducedTiltGrad_transpose_mulVec_of_rank_eq {V : ArticulatedMultirotor m n}
    {v α : Fin n → ℝ} (hrank : (V.jacV v α).rank = m) (lam : Fin m → ℝ) (gAlpha : Fin n → ℝ) :
    V.reducedTiltGrad ((V.jacV v α)ᵀ *ᵥ lam) gAlpha v α =
      gAlpha - (V.jacAlpha v α)ᵀ *ᵥ lam := by
  have hright : (V.jacVPseudoInv v α)ᵀ * (V.jacV v α)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, V.jacV_mul_jacVPseudoInv_of_rank_eq hrank, Matrix.transpose_one]
  rw [V.reducedTiltGrad_def, Matrix.mulVec_mulVec lam, hright, Matrix.one_mulVec]

/-- Induced motor-correction direction $z = J_v^{+} J_\alpha \mathrm{sign}(\tilde{g})$. -/
noncomputable def motorCorrectionDir (V : ArticulatedMultirotor m n)
    (gV gAlpha v α : Fin n → ℝ) : Fin n → ℝ :=
  V.jacVPseudoInv v α *ᵥ (V.jacAlpha v α *ᵥ signVec (V.reducedTiltGrad gV gAlpha v α))

/-- Defining equation for `motorCorrectionDir`. -/
theorem motorCorrectionDir_def (V : ArticulatedMultirotor m n) (gV gAlpha v α : Fin n → ℝ) :
    V.motorCorrectionDir gV gAlpha v α =
      V.jacVPseudoInv v α *ᵥ (V.jacAlpha v α *ᵥ signVec (V.reducedTiltGrad gV gAlpha v α)) :=
  Eq.refl _

/-- Per-rotor motor-headroom ratio $\bar{a}_i(v_i) / (\bar{u}|z_i|)$, taking value $1$ when
$\bar{u}|z_i| = 0$ so unconstrained coordinates impose no spurious cap in $\min\{1, \dots\}$. -/
noncomputable def rotorHeadroomRatio (V : ArticulatedMultirotor m n) (v z : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  if V.uBar * |z i| = 0 then 1 else V.aBar i (v i) / (V.uBar * |z i|)

/-- Defining equation for `rotorHeadroomRatio`. -/
theorem rotorHeadroomRatio_def (V : ArticulatedMultirotor m n) (v z : Fin n → ℝ) (i : Fin n) :
    V.rotorHeadroomRatio v z i =
      if V.uBar * |z i| = 0 then 1 else V.aBar i (v i) / (V.uBar * |z i|) :=
  Eq.refl _

/-- On active motor-correction coordinates with $\bar{u} \neq 0$ and $z_i \neq 0$,
`rotorHeadroomRatio` equals $\bar{a}_i(v_i) / (\bar{u}|z_i|)$. -/
theorem rotorHeadroomRatio_of_ne_zero {V : ArticulatedMultirotor m n} (v z : Fin n → ℝ)
    {i : Fin n} (hu : V.uBar ≠ 0) (hz : z i ≠ 0) :
    V.rotorHeadroomRatio v z i = V.aBar i (v i) / (V.uBar * |z i|) := by
  rw [V.rotorHeadroomRatio_def, ite_eq_right_iff.mpr]
  intro h0
  exact absurd h0 (mul_ne_zero hu (abs_ne_zero.mpr hz))

/-- Dimensionless motor-box feasibility factor
$\beta = \min\{1, \min_{i : \bar{u}|z_i| \neq 0} \bar{a}_i(v_i) / (\bar{u}|z_i|)\}$. -/
noncomputable def artFeasibilityBeta (V : ArticulatedMultirotor m n)
    (gV gAlpha v α : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).fold min (1 : ℝ)
    (fun i ↦ V.rotorHeadroomRatio v (V.motorCorrectionDir gV gAlpha v α) i)

/-- Defining equation for `artFeasibilityBeta`. -/
theorem artFeasibilityBeta_def (V : ArticulatedMultirotor m n) (gV gAlpha v α : Fin n → ℝ) :
    V.artFeasibilityBeta gV gAlpha v α =
      (Finset.univ : Finset (Fin n)).fold min (1 : ℝ)
        (fun i ↦ V.rotorHeadroomRatio v (V.motorCorrectionDir gV gAlpha v α) i) :=
  Eq.refl _

/-- Upper bound $\beta \le 1$ on the articulated feasibility factor. -/
theorem artFeasibilityBeta_le_one (V : ArticulatedMultirotor m n)
    (gV gAlpha v α : Fin n → ℝ) :
    V.artFeasibilityBeta gV gAlpha v α ≤ 1 := by
  rw [V.artFeasibilityBeta_def, Finset.fold_min_le]
  exact Or.inl le_rfl

/-- Nonnegativity $0 \le \beta$ when $\bar{a}_i(v_i) \ge 0$ and $\bar{u} \ge 0$. -/
theorem artFeasibilityBeta_nonneg {V : ArticulatedMultirotor m n} (gV gAlpha : Fin n → ℝ)
    {v α : Fin n → ℝ} (ha : ∀ i, 0 ≤ V.aBar i (v i)) (hu : 0 ≤ V.uBar) :
    0 ≤ V.artFeasibilityBeta gV gAlpha v α := by
  rw [V.artFeasibilityBeta_def, Finset.le_fold_min]
  refine ⟨zero_le_one, fun i _ ↦ ?_⟩
  rw [V.rotorHeadroomRatio_def]
  split_ifs with h0
  · exact zero_le_one
  · exact div_nonneg (ha i) (mul_nonneg hu (abs_nonneg _))

/-- Strict positivity $0 < \beta$ when $\bar{a}_i(v_i) > 0$ for all $i$ and $\bar{u} \ge 0$. -/
theorem artFeasibilityBeta_pos_of_pos {V : ArticulatedMultirotor m n} (gV gAlpha : Fin n → ℝ)
    {v α : Fin n → ℝ} (ha : ∀ i, 0 < V.aBar i (v i)) (hu : 0 ≤ V.uBar) :
    0 < V.artFeasibilityBeta gV gAlpha v α := by
  rw [V.artFeasibilityBeta_def, Finset.lt_fold_min]
  refine ⟨zero_lt_one, fun i _ ↦ ?_⟩
  rw [V.rotorHeadroomRatio_def]
  split_ifs with h0
  · exact zero_lt_one
  · have hden : 0 < V.uBar * |V.motorCorrectionDir gV gAlpha v α i| :=
      lt_of_le_of_ne (mul_nonneg hu (abs_nonneg _)) (Ne.symm h0)
    exact div_pos (ha i) hden

/-- Exact universal characterization of $\beta$: $c \le \beta$ holds if and only if $c \le 1$ and
$c \bar{u} |z_i| \le \bar{a}_i(v_i)$ for every rotor $i$. -/
theorem le_artFeasibilityBeta_iff {V : ArticulatedMultirotor m n} (gV gAlpha : Fin n → ℝ)
    {v α : Fin n → ℝ} (ha : ∀ i, 0 ≤ V.aBar i (v i)) (hu : 0 ≤ V.uBar) (c : ℝ) :
    c ≤ V.artFeasibilityBeta gV gAlpha v α ↔
      c ≤ 1 ∧ ∀ i, c * (V.uBar * |V.motorCorrectionDir gV gAlpha v α i|) ≤ V.aBar i (v i) := by
  set z := V.motorCorrectionDir gV gAlpha v α
  rw [V.artFeasibilityBeta_def, Finset.le_fold_min]
  refine and_congr_right fun hc1 ↦ ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · specialize h i (Finset.mem_univ i)
    rw [V.rotorHeadroomRatio_def] at h
    split_ifs at h with h0
    · rw [h0, mul_zero]
      exact ha i
    · have hpos : 0 < V.uBar * |z i| :=
        lt_of_le_of_ne (mul_nonneg hu (abs_nonneg _)) (Ne.symm h0)
      exact (le_div_iff₀ hpos).mp h
  · rw [V.rotorHeadroomRatio_def]
    split_ifs with h0
    · exact hc1
    · have hpos : 0 < V.uBar * |z i| :=
        lt_of_le_of_ne (mul_nonneg hu (abs_nonneg _)) (Ne.symm h0)
      exact (le_div_iff₀ hpos).mpr (h i)

/-- Certified articulated ascent bound: when $J_v(v,\alpha)$ has full row rank $m$,
$\bar{a}_i(v_i) \ge 0$, and $\bar{u} \ge 0$, the scaled Moore--Penrose motor-compensated tilt-rate
pair $(\beta\xi^\star, \beta\mu^\star)$ is feasible for constant wrench and certifies
$\gamma_{\mathrm{art}} \ge \beta \|\tilde{g}\|_1 \bar{u}$. -/
theorem certified_articulated_ascent {V : ArticulatedMultirotor m n}
    (gV gAlpha : Fin n → ℝ) {v α : Fin n → ℝ} (hrank : (V.jacV v α).rank = m)
    (ha : ∀ i, 0 ≤ V.aBar i (v i)) (hu : 0 ≤ V.uBar) :
    let gTilde := V.reducedTiltGrad gV gAlpha v α
    let z := V.motorCorrectionDir gV gAlpha v α
    let β := V.artFeasibilityBeta gV gAlpha v α
    let ξStar : Fin n → ℝ := -(V.uBar • z)
    let μStar : Fin n → ℝ := V.uBar • signVec gTilde
    (β • ξStar, β • μStar) ∈ V.artConstWrenchSet v α ∧
      gV ⬝ᵥ (β • ξStar) + gAlpha ⬝ᵥ (β • μStar) = β * l1Norm gTilde * V.uBar ∧
      β * l1Norm gTilde * V.uBar ≤ V.artAscentGamma gV gAlpha v α := by
  intro gTilde z β ξStar μStar
  have hβ0 : 0 ≤ β := V.artFeasibilityBeta_nonneg gV gAlpha ha hu
  have hβ1 : β ≤ 1 := V.artFeasibilityBeta_le_one gV gAlpha v α
  have hβz : ∀ i, β * (V.uBar * |z i|) ≤ V.aBar i (v i) :=
    ((V.le_artFeasibilityBeta_iff gV gAlpha ha hu β).mp le_rfl).2
  have hright : V.jacV v α * V.jacVPseudoInv v α = 1 :=
    V.jacV_mul_jacVPseudoInv_of_rank_eq hrank
  have heq_unscaled : V.jacV v α *ᵥ ξStar + V.jacAlpha v α *ᵥ μStar = 0 := by
    have hzμ : V.uBar • z = V.jacVPseudoInv v α *ᵥ (V.jacAlpha v α *ᵥ μStar) := by
      dsimp only [z, μStar]
      rw [V.motorCorrectionDir_def, Matrix.mulVec_smul, Matrix.mulVec_smul]
    calc
      V.jacV v α *ᵥ ξStar + V.jacAlpha v α *ᵥ μStar =
          -(V.jacV v α *ᵥ (V.uBar • z)) + V.jacAlpha v α *ᵥ μStar := by
        dsimp only [ξStar]
        rw [Matrix.mulVec_neg]
      _ = -((V.jacV v α * V.jacVPseudoInv v α) *ᵥ (V.jacAlpha v α *ᵥ μStar)) +
            V.jacAlpha v α *ᵥ μStar := by
        rw [hzμ, Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [hright, Matrix.one_mulVec, neg_add_cancel]
  have hfeas : (β • ξStar, β • μStar) ∈ V.artConstWrenchSet v α := by
    rw [V.mem_artConstWrenchSet_iff]
    refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, heq_unscaled, smul_zero]
    · dsimp only [ξStar]
      rw [Pi.smul_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_neg,
        abs_mul, abs_of_nonneg hβ0, abs_of_nonneg hu]
      exact hβz i
    · dsimp only [μStar]
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
        abs_of_nonneg hβ0, abs_of_nonneg hu, signVec_apply]
      have hsign : |Real.sign (gTilde i)| ≤ 1 := by
        rcases Real.sign_apply_eq (gTilde i) with h | h | h <;> simp [h]
      calc
        β * (V.uBar * |Real.sign (gTilde i)|) ≤ 1 * (V.uBar * 1) :=
          mul_le_mul hβ1 (mul_le_mul_of_nonneg_left hsign hu)
            (mul_nonneg hu (abs_nonneg _)) zero_le_one
        _ = V.uBar := by ring
  have hobj_unscaled : gV ⬝ᵥ ξStar + gAlpha ⬝ᵥ μStar = l1Norm gTilde * V.uBar := by
    have hξ_dot :
        gV ⬝ᵥ ξStar =
          -(((V.jacAlpha v α)ᵀ *ᵥ ((V.jacVPseudoInv v α)ᵀ *ᵥ gV)) ⬝ᵥ μStar) := by
      dsimp only [ξStar, z, μStar]
      rw [V.motorCorrectionDir_def, dotProduct_neg, neg_inj, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      congr 1
      calc
        gV ⬝ᵥ (V.jacVPseudoInv v α *ᵥ (V.jacAlpha v α *ᵥ signVec gTilde))
            = (gV ᵥ* V.jacVPseudoInv v α) ⬝ᵥ (V.jacAlpha v α *ᵥ signVec gTilde) :=
          Matrix.dotProduct_mulVec gV _ _
        _ = ((gV ᵥ* V.jacVPseudoInv v α) ᵥ* V.jacAlpha v α) ⬝ᵥ signVec gTilde :=
          Matrix.dotProduct_mulVec _ _ _
        _ = ((V.jacAlpha v α)ᵀ *ᵥ ((V.jacVPseudoInv v α)ᵀ *ᵥ gV)) ⬝ᵥ signVec gTilde := by
          rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose]
    calc
      gV ⬝ᵥ ξStar + gAlpha ⬝ᵥ μStar =
          (gAlpha - (V.jacAlpha v α)ᵀ *ᵥ ((V.jacVPseudoInv v α)ᵀ *ᵥ gV)) ⬝ᵥ μStar := by
        rw [hξ_dot, sub_dotProduct, neg_add_eq_sub]
      _ = gTilde ⬝ᵥ (V.uBar • signVec gTilde) := rfl
      _ = V.uBar * (signVec gTilde ⬝ᵥ gTilde) := by
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      _ = l1Norm gTilde * V.uBar := by
        rw [signVec_dotProduct_self, mul_comm]
  have hobj : gV ⬝ᵥ (β • ξStar) + gAlpha ⬝ᵥ (β • μStar) = β * l1Norm gTilde * V.uBar := by
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add,
      hobj_unscaled, mul_assoc]
  refine ⟨hfeas, hobj, ?_⟩
  rw [V.artAscentGamma_def]
  exact le_csSup (bddAbove_image_artConstWrenchSet gV gAlpha) ⟨(β • ξStar, β • μStar), hfeas, hobj⟩

/-- Specialization of `certified_articulated_ascent` to the analytical readiness gradients
$\nabla_v L(v,\alpha)$ and $\nabla_\alpha L(v,\alpha)$ on the certified domain $D(v,\alpha)\succ0$
inside the sub-saturation speed envelope $|v_i| \le v_i^{\mathrm{sat}}$. -/
theorem certified_articulated_ascent_readiness {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {v α : Fin n → ℝ} (hD : (V.coMetric v α).PosDef)
    (hv : ∀ i, |v i| ≤ V.vSat i) :
    let gV := V.gradVReadiness v α
    let gAlpha := V.gradAlphaReadiness v α
    V.artFeasibilityBeta gV gAlpha v α *
        l1Norm (V.reducedTiltGrad gV gAlpha v α) * V.uBar ≤
      V.artAscentGamma gV gAlpha v α :=
  (V.certified_articulated_ascent (V.gradVReadiness v α) (V.gradAlphaReadiness v α)
    (V.rank_jacV_eq_of_coMetric_posDef hD)
    (fun i ↦ V.aBar_nonneg_of_abs_le_vSat (hV.jm_pos i) (hV.drag_pos i)
      (hV.tauBar_pos i).le (hv i))
    hV.uBar_pos.le).2.2

/-- Geometric simplification of the reduced tilt gradient at $v^\star$: when
$\mathrm{rank}\,A(\alpha) = m$ and all rotors share the same optimal-spin weight
$\psi_i(v_i^\star) = \psi_0$, the spin gradient $\nabla_v L(v^\star,\alpha)$ vanishes and
$\tilde{g}_i = 2 A_{\bullet i}^{\!\top} (A(\alpha)A(\alpha)^{\!\top})^{-1} A'_{\bullet i}$,
independent of spin and motor parameters. -/
theorem reducedTiltGrad_vStarVec_eq_two_mul_inv_of_uniform_psi {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {α : Fin n → ℝ} (hrank : (V.wrenchMat α).rank = m)
    {ψ₀ : ℝ} (hpsi : ∀ i, V.psi i (V.vStar i) = ψ₀) (i : Fin n) :
    V.reducedTiltGrad (V.gradVReadiness V.vStarVec α) (V.gradAlphaReadiness V.vStarVec α)
        V.vStarVec α i =
      2 * ((fun j ↦ V.wrenchMat α j i) ⬝ᵥ
        ((V.wrenchMat α * (V.wrenchMat α)ᵀ)⁻¹ *ᵥ fun j ↦ V.wrenchMatDeriv α j i)) := by
  have hψ₀_pos : 0 < ψ₀ := by
    rw [← hpsi i, V.psi_pos_iff]
    have hv_pos : 0 < V.vStar i := V.vStar_pos (hV.tauBar_pos i) (hV.drag_pos i)
    have ha_pos : 0 < V.aBar i (V.vStar i) :=
      V.aBar_pos_of_abs_lt_vSat (hV.jm_pos i) (hV.drag_pos i)
        (by rw [abs_of_pos hv_pos]; exact V.vStar_lt_vSat (hV.tauBar_pos i) (hV.drag_pos i))
    exact ⟨hv_pos.ne', ha_pos.ne'⟩
  have hdiag : V.psiDiag V.vStarVec = ψ₀ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext a b
    rw [V.psiDiag_def, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp [hpsi a]
    · simp [hab]
  have hD_eq : V.coMetric V.vStarVec α = (4 * ψ₀) • (V.wrenchMat α * (V.wrenchMat α)ᵀ) := by
    rw [V.coMetric_eq_four_mul_psi, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_smul]
  have hG_pd : (V.wrenchMat α * (V.wrenchMat α)ᵀ).PosDef := by
    have hsurj : Function.Surjective (V.wrenchMat α).mulVec :=
      (V.surjective_mulVec_wrenchMat_iff_rank_eq α).mpr hrank
    have hinj : Function.Injective (V.wrenchMat α).vecMul :=
      vecMul_injective_of_mulVec_surjective hsurj
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self (V.wrenchMat α) hinj
  have hinv_eq :
      (V.coMetric V.vStarVec α)⁻¹ = (4 * ψ₀)⁻¹ • (V.wrenchMat α * (V.wrenchMat α)ᵀ)⁻¹ := by
    rw [hD_eq]
    refine Matrix.inv_eq_right_inv ?_
    have hc_ne : 4 * ψ₀ ≠ 0 := by positivity
    have hG_unit : IsUnit (V.wrenchMat α * (V.wrenchMat α)ᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul,
      Matrix.mul_nonsing_inv _ hG_unit]
  rw [V.gradVReadiness_vStarVec hV α, V.reducedTiltGrad_zero_left, V.gradAlphaReadiness_apply,
    V.tiltCrossLeverage_def, V.vStarVec_apply, hpsi i, hinv_eq, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← mul_assoc]
  have hcoeff : 8 * ψ₀ * (4 * ψ₀)⁻¹ = 2 := by
    have hne : ψ₀ ≠ 0 := hψ₀_pos.ne'
    field_simp
    ring
  rw [hcoeff]

/-- Geometric simplification of the reduced tilt gradient at $v^\star$ on a platform with uniform
rotor inertia, drag, and torque limits:
$\tilde{g}_i = 2 A_{\bullet i}^{\!\top} (A(\alpha)A(\alpha)^{\!\top})^{-1} A'_{\bullet i}$. -/
theorem reducedTiltGrad_vStarVec_eq_two_mul_inv {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators)
    (hjm : ∀ a b, V.jm a = V.jm b) (hb : ∀ a b, V.drag a = V.drag b)
    (hτ : ∀ a b, V.tauBar a = V.tauBar b)
    {α : Fin n → ℝ} (hrank : (V.wrenchMat α).rank = m) (i : Fin n) :
    V.reducedTiltGrad (V.gradVReadiness V.vStarVec α) (V.gradAlphaReadiness V.vStarVec α)
        V.vStarVec α i =
      2 * ((fun j ↦ V.wrenchMat α j i) ⬝ᵥ
        ((V.wrenchMat α * (V.wrenchMat α)ᵀ)⁻¹ *ᵥ fun j ↦ V.wrenchMatDeriv α j i)) := by
  refine V.reducedTiltGrad_vStarVec_eq_two_mul_inv_of_uniform_psi hV hrank
    (ψ₀ := V.psi i (V.vStar i)) (fun k ↦ ?_) i
  have hv_eq : V.vStar k = V.vStar i := by
    rw [V.vStar_def, V.vStar_def, V.vSat_def, V.vSat_def, hτ k i, hb k i]
  rw [hv_eq, V.psi_def, V.psi_def, V.aBar_def, V.aBar_def, hjm k i, hb k i, hτ k i]

/-- Central symmetry of the constant-wrench articulated actuator-rate set. -/
theorem neg_mem_artConstWrenchSet_iff (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    -p ∈ V.artConstWrenchSet v α ↔ p ∈ V.artConstWrenchSet v α := by
  simp only [V.mem_artConstWrenchSet_iff, Prod.fst_neg, Prod.snd_neg, Matrix.mulVec_neg,
    Pi.neg_apply, abs_neg, ← neg_add, neg_eq_zero]

/-- Bidirectionality of constant-wrench articulated perturbations: every admissible pair $(\xi,\mu)$
increasing readiness at positive first-order rate has admissible negation $(-\xi,-\mu)$ decreasing
readiness at the opposite rate. -/
theorem bidirectional_articulated_perturbation {V : ArticulatedMultirotor m n}
    (gV gAlpha : Fin n → ℝ) {v α : Fin n → ℝ} {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ V.artConstWrenchSet v α) (hpos : 0 < gV ⬝ᵥ p.1 + gAlpha ⬝ᵥ p.2) :
    -p ∈ V.artConstWrenchSet v α ∧
      gV ⬝ᵥ (-p).1 + gAlpha ⬝ᵥ (-p).2 = -(gV ⬝ᵥ p.1 + gAlpha ⬝ᵥ p.2) ∧
      gV ⬝ᵥ (-p).1 + gAlpha ⬝ᵥ (-p).2 < 0 := by
  refine ⟨(V.neg_mem_artConstWrenchSet_iff v α p).mpr hp, ?_, ?_⟩
  · simp [dotProduct_neg, neg_add_rev, add_comm]
  · simp only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg]
    linarith

end CertifiedArticulatedAscent

end ArticulatedMultirotor

end Papers.arxiv_2609_21580
