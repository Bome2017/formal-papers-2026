module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_20935.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finsler–Lyapunov Functions, Quadratic Contraction Bridge, Path Metric, and Corollary 2

Section 3 (`\label{sec_results}`, Corollary 2 `\label{cor2}`, incremental asymptotic stability
`\eqref{IAS}`–`\eqref{IAS_conv}`, and Remark 3 `\label{rem3}`) of `arXiv:2603.20935v3`.
All proofs use only standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2603_20935

noncomputable section

/-! ### 1. Finsler–Lyapunov Framework -/

section FinslerLyapunov

section
variable {E : Type*} [NormedAddCommGroup E] (D : Set E) (V : E × E → ℝ) (b₁ b₂ p : ℝ)

/-- Candidate Finsler–Lyapunov function `V : E × E → ℝ` on `D` satisfying
`b₁ * ‖δx‖ ^ p ≤ V (x, δx) ≤ b₂ * ‖δx‖ ^ p` with `0 < b₁`, `0 < b₂`, `1 ≤ p` (`\eqref{Vfun}`). -/
def IsFinslerLyapunov : Prop :=
  0 < b₁ ∧ 0 < b₂ ∧ 1 ≤ p ∧
    ∀ x ∈ D, ∀ δx : E, b₁ * ‖δx‖ ^ p ≤ V (x, δx) ∧ V (x, δx) ≤ b₂ * ‖δx‖ ^ p

/-- Definitional unfolding of `IsFinslerLyapunov`. -/
theorem isFinslerLyapunov_def : IsFinslerLyapunov D V b₁ b₂ p = (0 < b₁ ∧ 0 < b₂ ∧ 1 ≤ p ∧
    ∀ x ∈ D, ∀ δx : E, b₁ * ‖δx‖ ^ p ≤ V (x, δx) ∧ V (x, δx) ≤ b₂ * ‖δx‖ ^ p) := by rfl

/-- Characterization of `IsFinslerLyapunov`. -/
@[simp]
theorem isFinslerLyapunov_iff : IsFinslerLyapunov D V b₁ b₂ p ↔ 0 < b₁ ∧ 0 < b₂ ∧ 1 ≤ p ∧
    ∀ x ∈ D, ∀ δx : E, b₁ * ‖δx‖ ^ p ≤ V (x, δx) ∧ V (x, δx) ≤ b₂ * ‖δx‖ ^ p := by rfl

end

/-- Nonnegativity of a Finsler–Lyapunov function on `D × E`. -/
theorem IsFinslerLyapunov.nonneg {E : Type*} [NormedAddCommGroup E] {D : Set E} {V : E × E → ℝ}
    {b₁ b₂ p : ℝ} (hV : IsFinslerLyapunov D V b₁ b₂ p) {x : E} (hx : x ∈ D) (δx : E) :
    0 ≤ V (x, δx) :=
  (mul_nonneg hV.1.le (Real.rpow_nonneg (norm_nonneg δx) p)).trans (hV.2.2.2 x hx δx).1

/-- A Finsler–Lyapunov function vanishes at `(x, δx)` (`x ∈ D`) iff `δx = 0`. -/
theorem IsFinslerLyapunov.eq_zero_iff {E : Type*} [NormedAddCommGroup E] {D : Set E} {V : E × E → ℝ}
    {b₁ b₂ p : ℝ} (hV : IsFinslerLyapunov D V b₁ b₂ p) {x : E} (hx : x ∈ D) (δx : E) :
    V (x, δx) = 0 ↔ δx = 0 := by
  obtain ⟨hb₁, _, hp, hbounds⟩ := hV; have hp_ne : p ≠ 0 := by linarith
  refine ⟨fun h0 ↦ norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg δx) hp_ne).mp
      (le_antisymm (nonpos_of_mul_nonpos_right (h0 ▸ (hbounds x hx δx).1) hb₁)
        (Real.rpow_nonneg (norm_nonneg δx) p))),
    fun h ↦ by subst h; have ⟨h1, h2⟩ := hbounds x hx 0
               simp only [norm_zero, Real.zero_rpow hp_ne,
                 mul_zero] at h1 h2; exact le_antisymm h2 h1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Variational Lie derivative `\dot{V}_F(x, δx) = D V(x, δx)(F(x), DF(x) δx)` along the
prolonged autonomous system `\eqref{xFx}`–`\eqref{eq:prolonged}`. -/
def finslerLyapunovDeriv (V : E × E → ℝ) (F : E → E) (x δx : E) : ℝ :=
  fderiv ℝ V (x, δx) (F x, fderiv ℝ F x δx)

/-- Definitional expansion of `finslerLyapunovDeriv`. -/
theorem finslerLyapunovDeriv_def (V : E × E → ℝ) (F : E → E) (x δx : E) :
    finslerLyapunovDeriv V F x δx = fderiv ℝ V (x, δx) (F x, fderiv ℝ F x δx) := by rfl

/-- Splitting `finslerLyapunovDeriv` into horizontal and vertical partial derivatives when `V` is
differentiable at `(x, δx)`. -/
theorem finslerLyapunovDeriv_eq_add {V : E × E → ℝ} {F : E → E} {x δx : E}
    (hV : DifferentiableAt ℝ V (x, δx)) :
    finslerLyapunovDeriv V F x δx =
      fderiv ℝ (fun y ↦ V (y, δx)) x (F x) + fderiv ℝ (fun v ↦ V (x, v)) δx (fderiv ℝ F x δx) := by
  have h1 : HasFDerivAt (fun y ↦ V (y, δx))
      ((fderiv ℝ V (x, δx)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
    hV.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const δx x))
  have h2 : HasFDerivAt (fun v ↦ V (x, v))
      ((fderiv ℝ V (x, δx)).comp (ContinuousLinearMap.inr ℝ E E)) δx :=
    hV.hasFDerivAt.comp δx ((hasFDerivAt_const x δx).prodMk (hasFDerivAt_id δx))
  rw [finslerLyapunovDeriv_def, h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Chain rule along a prolonged curve `(x(t), δx(t))` within a set `s`. -/
theorem hasDerivWithinAt_comp_finslerLyapunov {V : E × E → ℝ} {F : E → E} {x δx : ℝ → E}
    {s : Set ℝ} {t : ℝ} (hV : DifferentiableAt ℝ V (x t, δx t))
    (hx : HasDerivWithinAt x (F (x t)) s t)
      (hδx : HasDerivWithinAt δx (fderiv ℝ F (x t) (δx t)) s t) :
    HasDerivWithinAt (fun r ↦ V (x r, δx r)) (finslerLyapunovDeriv V F (x t) (δx t)) s t :=
  hV.hasFDerivAt.comp_hasDerivWithinAt t (hx.prodMk hδx)

/-- Chain rule along a prolonged curve `(x(t), δx(t))` at `t`. -/
theorem hasDerivAt_comp_finslerLyapunov {V : E × E → ℝ} {F : E → E} {x δx : ℝ → E} {t : ℝ}
    (hV : DifferentiableAt ℝ V (x t, δx t)) (hx : HasDerivAt x (F (x t)) t)
    (hδx : HasDerivAt δx (fderiv ℝ F (x t) (δx t)) t) :
    HasDerivAt (fun r ↦ V (x r, δx r)) (finslerLyapunovDeriv V F (x t) (δx t)) t :=
  hV.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hδx)

section
variable (D₀ : Set E) (V : E × E → ℝ) (F : E → E) (θ : ℝ → ℝ)

/-- Autonomous Finsler–Lyapunov decay condition `\eqref{V-decay}` on `D₀`. -/
def IsFinslerLyapunovDecay : Prop :=
  ODE.IsClassK θ ∧ ∀ x ∈ D₀, ∀ δx : E, finslerLyapunovDeriv V F x δx ≤ -θ (V (x, δx))

/-- Definitional unfolding of `IsFinslerLyapunovDecay`. -/
theorem isFinslerLyapunovDecay_def : IsFinslerLyapunovDecay D₀ V F θ =
    (ODE.IsClassK θ ∧ ∀ x ∈ D₀, ∀ δx : E, finslerLyapunovDeriv V F x δx ≤ -θ (V (x, δx))) := by rfl

/-- Characterization of `IsFinslerLyapunovDecay`. -/
@[simp]
theorem isFinslerLyapunovDecay_iff : IsFinslerLyapunovDecay D₀ V F θ ↔
    ODE.IsClassK θ ∧ ∀ x ∈ D₀, ∀ δx : E, finslerLyapunovDeriv V F x δx ≤ -θ (V (x, δx)) := by rfl

end

section
variable {m : ℕ} (D : Set E) (V : E × E → ℝ) (f₀ : E → E) (g : Fin m → E → E)
  (u : ℝ → Fin m → ℝ) (θ : ℝ → ℝ)

/-- Non-autonomous control-affine Finsler–Lyapunov decay condition `\eqref{Vdot}` on `D`. -/
def IsFinslerLyapunovControlDecay : Prop :=
  ODE.IsClassK θ ∧ ∀ t ≥ 0, ∀ x ∈ D, ∀ δx : E,
    finslerLyapunovDeriv V (ODE.controlAffineField f₀ g (u t)) x δx ≤ -θ (V (x, δx))

/-- Definitional unfolding of `IsFinslerLyapunovControlDecay`. -/
theorem isFinslerLyapunovControlDecay_def : IsFinslerLyapunovControlDecay D V f₀ g u θ =
    (ODE.IsClassK θ ∧ ∀ t ≥ 0, ∀ x ∈ D, ∀ δx : E,
      finslerLyapunovDeriv V (ODE.controlAffineField f₀ g (u t)) x δx ≤ -θ (V (x, δx))) := by rfl

/-- Characterization of `IsFinslerLyapunovControlDecay`. -/
@[simp]
theorem isFinslerLyapunovControlDecay_iff : IsFinslerLyapunovControlDecay D V f₀ g u θ ↔
    ODE.IsClassK θ ∧ ∀ t ≥ 0, ∀ x ∈ D, ∀ δx : E,
      finslerLyapunovDeriv V (ODE.controlAffineField f₀ g (u t)) x δx ≤ -θ (V (x, δx)) := by rfl

end

end FinslerLyapunov

/-! ### 2. Remark 3 Quadratic Finsler–Lyapunov Bridge -/

section QuadraticBridge

open scoped Matrix.Norms.L2Operator

/-- Quadratic Finsler–Lyapunov function `V(x, δx) = δxᵀ Q δx` (`\eqref{Vquad}`). -/
def quadFinslerLyapunov {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪p.2, Q.toEuclideanLin p.2⟫_ℝ

/-- Definitional expansion of `quadFinslerLyapunov`. -/
theorem quadFinslerLyapunov_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    quadFinslerLyapunov Q p = ⟪p.2, Q.toEuclideanLin p.2⟫_ℝ := by rfl

/-- Evaluation of `quadFinslerLyapunov` on `(x, δx)`. -/
@[simp]
theorem quadFinslerLyapunov_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x δx : EuclideanSpace ℝ (Fin n)) :
    quadFinslerLyapunov Q (x, δx) = ⟪δx, Q.toEuclideanLin δx⟫_ℝ := by rfl

/-- Smoothness (`C^∞`) of `quadFinslerLyapunov Q`. -/
theorem quadFinslerLyapunov_contDiff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (quadFinslerLyapunov Q) := by
  rw [show quadFinslerLyapunov Q = fun p ↦ ⟪p.2, (Matrix.toEuclideanCLM (𝕜 := ℝ) Q) p.2⟫_ℝ from
    funext fun _ ↦ rfl]
  exact contDiff_snd.inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ) Q).contDiff.comp contDiff_snd)

/-- Fréchet derivative of `quadFinslerLyapunov Q` for symmetric `Q`, sending `(dx, dδx)` to
`2 * ⟪dδx, Q.toEuclideanLin δx⟫_ℝ`. -/
theorem hasFDerivAt_quadFinslerLyapunov {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (x δx : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (quadFinslerLyapunov Q)
      ((2 : ℝ) • ((innerSL ℝ (Q.toEuclideanLin δx)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))))
      (x, δx) := by
  let Qclm := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (x, δx) :=
    hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ Qclm p.2)
      (Qclm.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)))) (x, δx) :=
    Qclm.hasFDerivAt.comp (x, δx) h1
  rw [show quadFinslerLyapunov Q = fun p ↦ ⟪p.2, Qclm p.2⟫_ℝ from funext fun _ ↦ rfl]
  convert h1.inner ℝ h2 using 1
  refine ContinuousLinearMap.ext fun ⟨_, dδx⟩ ↦ ?_
  change 2 * ⟪Q.toEuclideanLin δx, dδx⟫_ℝ =
    ⟪δx, Q.toEuclideanLin dδx⟫_ℝ + ⟪dδx, Q.toEuclideanLin δx⟫_ℝ
  rw [Matrix.inner_toEuclideanLin_comm hQ δx dδx, real_inner_comm (Q.toEuclideanLin δx) dδx]; ring

private lemma l2_opNorm_pos_of_posDef {n : ℕ} (hn : 0 < n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) : 0 < ‖Q‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hmin := Matrix.minEig_pos hQ
  have hcond := Matrix.one_le_condNum hQ; rw [Matrix.condNum_def, one_le_div hmin] at hcond
  exact hmin.trans_le hcond

private lemma finslerLyapunovDeriv_quadFinslerLyapunov {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x δx : EuclideanSpace ℝ (Fin n)) :
    finslerLyapunovDeriv (quadFinslerLyapunov Q) F x δx =
      2 * ⟪δx, Q.toEuclideanLin (fderiv ℝ F x δx)⟫_ℝ := by
  rw [finslerLyapunovDeriv_def, (hasFDerivAt_quadFinslerLyapunov hQ x δx).fderiv]
  change 2 * ⟪Q.toEuclideanLin δx, fderiv ℝ F x δx⟫_ℝ = _
  rw [Matrix.inner_toEuclideanLin_comm hQ δx (fderiv ℝ F x δx)]

private lemma two_mul_inner_toEuclideanLin_lmi_nonpos {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ}
    {β : ℝ} (hQ : Q.IsHermitian) (x δx : EuclideanSpace ℝ (Fin n))
    (hLMI : let J := jacobianMatrix F x; Q * J + Jᵀ * Q + β • 1 ≤ 0) :
    2 * ⟪δx, Q.toEuclideanLin (fderiv ℝ F x δx)⟫_ℝ + β * ‖δx‖ ^ 2 ≤ 0 := by
  let J := jacobianMatrix F x
  have hJv : J.toEuclideanLin δx = fderiv ℝ F x δx := by
    rw [show J = jacobianMatrix F x from rfl, jacobianMatrix_def,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]; rfl
  have hJQ : ⟪δx, (Jᵀ * Q).toEuclideanLin δx⟫_ℝ = ⟪δx, Q.toEuclideanLin (fderiv ℝ F x δx)⟫_ℝ := by
    rw [Matrix.mul_toEuclideanLin_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      Matrix.transpose_transpose, hJv, real_inner_comm, Matrix.inner_toEuclideanLin_comm hQ]
  have hq := (show (-(Q * J + Jᵀ * Q + β • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef by
    simpa [Matrix.le_iff] using hLMI).dotProduct_mulVec_nonneg δx.ofLp
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg,
    show δx.ofLp ⬝ᵥ (Q * J + Jᵀ * Q + β • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ δx.ofLp =
      ⟪δx, (Q * J + Jᵀ * Q + β • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin δx⟫_ℝ by
      simpa only [Matrix.toEuclideanCLM_apply] using (Matrix.inner_toEuclideanCLM _ δx δx).symm,
    map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_right, inner_add_right,
    Matrix.mul_toEuclideanLin_apply, hJv, hJQ] at hq
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, map_smul, LinearMap.smul_apply,
    LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq] at hq; linarith

/-- Positive-definite quadratic forms yield Finsler–Lyapunov functions with constants
`b₁ = Matrix.minEig Q`, `b₂ = ‖Q‖`, and exponent `p = 2` (`\eqref{Vquad}`). -/
theorem quadFinslerLyapunov_isFinslerLyapunov {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (D : Set (EuclideanSpace ℝ (Fin n))) :
    IsFinslerLyapunov D (quadFinslerLyapunov Q) (Matrix.minEig Q) ‖Q‖ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨Matrix.minEig_pos hQ, l2_opNorm_pos_of_posDef hn hQ, by norm_num, fun _ _ δx ↦ ?_⟩
  rw [quadFinslerLyapunov_apply, Real.rpow_two]
  exact ⟨Matrix.minEig_mul_norm_sq_le_inner hQ.isHermitian δx, by
    simpa only [Matrix.weightedNorm_sq_of_posSemidef hQ.posSemidef] using
      Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hQ.posSemidef δx⟩

/-- Remark 3 bridge: a uniform Lyapunov LMI `\eqref{Lyapunov_LMI}` implies Finsler–Lyapunov decay
with linear class-`\mathcal{K}` rate `r ↦ (β / ‖Q‖) * r`. -/
theorem quadFinslerLyapunov_decay_of_isLyapunovLMI {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} {D₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hlmi : IsLyapunovLMI Q β D₀ F) :
    IsFinslerLyapunovDecay D₀ (quadFinslerLyapunov Q) F (fun r ↦ (β / ‖Q‖) * r) := by
  obtain ⟨hQ, hβ, hmat⟩ := (isLyapunovLMI_iff Q β D₀ F).mp hlmi
  have hQn := l2_opNorm_pos_of_posDef hn hQ
  refine ⟨ODE.isClassK_mul_left (div_pos hβ hQn), fun x hx δx ↦ ?_⟩
  rw [finslerLyapunovDeriv_quadFinslerLyapunov hQ.isHermitian F x δx, quadFinslerLyapunov_apply]
  have hneg := two_mul_inner_toEuclideanLin_lmi_nonpos hQ.isHermitian x δx
    (le_neg_iff_add_nonpos_right.mp (hmat x hx))
  have hup : ⟪δx, Q.toEuclideanLin δx⟫_ℝ ≤ ‖Q‖ * ‖δx‖ ^ 2 := by
    simpa only [Matrix.weightedNorm_sq_of_posSemidef hQ.posSemidef] using
      Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hQ.posSemidef δx
  have hmul : (β / ‖Q‖) * ⟪δx, Q.toEuclideanLin δx⟫_ℝ ≤ β * ‖δx‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hup (div_pos hβ hQn).le).trans_eq
      (by rw [← mul_assoc, div_mul_cancel₀ _ hQn.ne'])
  linarith

/-- Remark 3 bridge (`\label{rem3}`, `L432` of `BCHD_periodic_preprint_revised.tex`,
`arXiv:2603.20935v3`): if `IsLyapunovLMI Q β D (ODE.controlAffineField f₀ g (u t))` holds for
all `t ≥ 0` (`0 < n`), then `quadFinslerLyapunov Q` satisfies control-affine Finsler–Lyapunov
decay `\eqref{Vdot}` on `D` with linear class-`\mathcal{K}` rate `r ↦ (β / ‖Q‖) * r`. -/
theorem quadFinslerLyapunov_controlDecay_of_timeLMI {n m : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ}
    (hlmi : ∀ t ≥ 0, IsLyapunovLMI Q β D (ODE.controlAffineField f₀ g (u t))) :
    IsFinslerLyapunovControlDecay D (quadFinslerLyapunov Q) f₀ g u
      (fun r ↦ (β / ‖Q‖) * r) := by
  obtain ⟨hQ, hβ, -⟩ := (isLyapunovLMI_iff Q β D _).mp (hlmi 0 le_rfl)
  refine ⟨ODE.isClassK_mul_left (div_pos hβ (l2_opNorm_pos_of_posDef hn hQ)), fun t ht x hx δx ↦ ?_⟩
  exact (quadFinslerLyapunov_decay_of_isLyapunovLMI hn (hlmi t ht)).2 x hx δx

/-- Remark 3 constant-control bridge (`\eqref{LMI_f0}`): for constant control vector fields `g j`
and `IsLyapunovLMI Q β D f₀`, quadratic decay `\eqref{Vdot}` holds for any `u : ℝ → Fin m → ℝ`. -/
theorem quadFinslerLyapunov_controlDecay_of_const_lmi {n m : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} (hg : ∀ j x, g j x = c j)
    (hlmi : IsLyapunovLMI Q β D f₀) (u : ℝ → Fin m → ℝ) :
    IsFinslerLyapunovControlDecay D (quadFinslerLyapunov Q) f₀ g u (fun r ↦ (β / ‖Q‖) * r) := by
  obtain ⟨hQ, hβ, hmat⟩ := (isLyapunovLMI_iff Q β D f₀).mp hlmi
  refine ⟨ODE.isClassK_mul_left (div_pos hβ (l2_opNorm_pos_of_posDef hn hQ)), fun t _ x hx δx ↦ ?_⟩
  exact (quadFinslerLyapunov_decay_of_isLyapunovLMI hn ((isLyapunovLMI_iff Q β D _).mpr
    ⟨hQ, hβ, fun z hz ↦ by
      simpa only [jacobianMatrix_controlAffineField_of_const hg] using hmat z hz⟩)).2 x hx δx

end QuadraticBridge

/-! ### 3. Path Metric and Incremental Asymptotic Stability -/

section PathMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable (D : Set E) (x₁ x₂ : E) (γ : ℝ → E)
/-- Admissible `C¹` curve `γ ∈ Γ(x₁, x₂)` in `D` joining `x₁` to `x₂` (`L326–327`). -/
def AdmissibleCurve : Prop :=
  ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) ∧ MapsTo γ (Icc (0 : ℝ) 1) D ∧ γ 0 = x₁ ∧ γ 1 = x₂
/-- Definitional unfolding of `AdmissibleCurve`. -/
theorem admissibleCurve_def : AdmissibleCurve D x₁ x₂ γ =
    (ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) ∧ MapsTo γ (Icc (0 : ℝ) 1) D ∧ γ 0 = x₁ ∧ γ 1 = x₂) := by rfl
/-- Characterization of `AdmissibleCurve`. -/
@[simp] theorem admissibleCurve_iff : AdmissibleCurve D x₁ x₂ γ ↔
    ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) ∧ MapsTo γ (Icc (0 : ℝ) 1) D ∧ γ 0 = x₁ ∧ γ 1 = x₂ := by rfl
end

/-- Arc length `∫₀¹ ‖γ'(s)‖ ds` of a curve `γ : ℝ → E` on `[0, 1]`. -/
def curveLength (γ : ℝ → E) : ℝ := ∫ s in (0 : ℝ)..1, ‖derivWithin γ (Icc (0 : ℝ) 1) s‖
/-- Definitional expansion of `curveLength`. -/
theorem curveLength_def (γ : ℝ → E) :
    curveLength γ = ∫ s in (0 : ℝ)..1, ‖derivWithin γ (Icc (0 : ℝ) 1) s‖ := by rfl

/-- `curveLength γ` equals `∫ s in 0..1, ‖deriv γ s‖`. -/
theorem curveLength_eq_integral_deriv (γ : ℝ → E) :
    curveLength γ = ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ := by
  rw [curveLength_def]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ s : ℝ, s ≠ 1 by simp [ae_iff, measure_singleton]] with s hs1 hs
  rw [uIoc_of_le zero_le_one] at hs
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (lt_of_le_of_ne hs.2 hs1))]

/-- Nonnegativity of `curveLength`. -/
theorem curveLength_nonneg (γ : ℝ → E) : 0 ≤ curveLength γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _

/-- Any admissible `C¹` curve joining `x₁` to `x₂` has length at least `‖x₂ - x₁‖`. -/
theorem norm_sub_le_curveLength {D : Set E} {x₁ x₂ : E} {γ : ℝ → E}
    (hγ : AdmissibleCurve D x₁ x₂ γ) : ‖x₂ - x₁‖ ≤ curveLength γ := by
  by_cases h0 : x₂ - x₁ = 0
  · rw [h0, norm_zero]; exact curveLength_nonneg γ
  · obtain ⟨hcd, _, hγ0, hγ1⟩ := hγ
    obtain ⟨L, hL_norm, hL_val⟩ := exists_dual_vector ℝ (x₂ - x₁) (norm_ne_zero_iff.mpr h0)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hL_val
    have hcd_d := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp hcd).2
    have hintL : IntervalIntegrable (fun s ↦ L (derivWithin γ (Icc 0 1) s)) volume 0 1 :=
      (L.continuous.comp_continuousOn hcd_d).intervalIntegrable_of_Icc zero_le_one
    have hftc : (∫ s in (0 : ℝ)..1, L (derivWithin γ (Icc 0 1) s)) = L (γ 1) - L (γ 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (L.continuous.comp_continuousOn hcd.continuousOn)
          (fun s hs ↦ L.hasFDerivAt.comp_hasDerivAt s
          ((hcd.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt
            (Icc_mem_nhds hs.1 hs.2))) hintL
    rw [← hL_val, map_sub, ← hγ1, ← hγ0, ← hftc, curveLength_def]
    refine intervalIntegral.integral_mono_on zero_le_one hintL
      (hcd_d.norm.intervalIntegrable_of_Icc zero_le_one) fun s _ ↦ ?_
    exact (le_abs_self _).trans ((L.le_opNorm _).trans_eq (by rw [hL_norm, one_mul]))

/-- Path distance `d(x₁, x₂) = inf_{γ ∈ Γ(x₁, x₂)} ∫₀¹ ‖γ'(s)‖ ds` on `D` (`L325–328`). -/
def pathMetric (D : Set E) (x₁ x₂ : E) : ℝ :=
  sInf (curveLength '' {γ | AdmissibleCurve D x₁ x₂ γ})
/-- Definitional expansion of `pathMetric`. -/
theorem pathMetric_def (D : Set E) (x₁ x₂ : E) :
    pathMetric D x₁ x₂ = sInf (curveLength '' {γ | AdmissibleCurve D x₁ x₂ γ}) := by rfl

/-- Upper bound on `pathMetric` by any admissible curve joining `x₁` to `x₂`. -/
theorem pathMetric_le_curveLength {D : Set E} {x₁ x₂ : E} {γ : ℝ → E}
    (hγ : AdmissibleCurve D x₁ x₂ γ) : pathMetric D x₁ x₂ ≤ curveLength γ :=
  csInf_le ⟨0, fun _ ⟨η, _, hη⟩ ↦ hη ▸ curveLength_nonneg η⟩ (mem_image_of_mem curveLength hγ)

/-- Lower bound `‖x₁ - x₂‖ ≤ pathMetric D x₁ x₂` when an admissible curve joins `x₁` to `x₂`. -/
theorem norm_sub_le_pathMetric {D : Set E} {x₁ x₂ : E}
    (hne : {γ | AdmissibleCurve D x₁ x₂ γ}.Nonempty) : ‖x₁ - x₂‖ ≤ pathMetric D x₁ x₂ := by
  rw [norm_sub_rev]
  exact le_csInf (hne.image curveLength) fun _ ⟨γ, hγ, h⟩ ↦ h ▸ norm_sub_le_curveLength hγ

/-- Nonnegativity of `pathMetric`. -/
theorem pathMetric_nonneg (D : Set E) (x₁ x₂ : E) : 0 ≤ pathMetric D x₁ x₂ :=
  Real.sInf_nonneg fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ curveLength_nonneg γ

/-- Zero self-distance `pathMetric D x x = 0` for `x ∈ D`. -/
theorem pathMetric_self {D : Set E} {x : E} (hx : x ∈ D) : pathMetric D x x = 0 :=
  le_antisymm ((pathMetric_le_curveLength ⟨contDiffOn_const, fun _ _ ↦ hx, rfl, rfl⟩).trans_eq
    (by rw [curveLength_eq_integral_deriv]; simp)) (pathMetric_nonneg D x x)

/-- On any convex set `D`, the path metric coincides with `‖x₁ - x₂‖` (`L328`). -/
theorem pathMetric_eq_norm_sub_of_convex {D : Set E} (hD : Convex ℝ D) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) : pathMetric D x₁ x₂ = ‖x₁ - x₂‖ := by
  let γ : ℝ → E := fun s ↦ x₁ + s • (x₂ - x₁)
  have hγ : AdmissibleCurve D x₁ x₂ γ :=
    ⟨(contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn,
      fun _ hs ↦ hD.add_smul_sub_mem hx₁ hx₂ hs, by simp [γ], by simp [γ]⟩
  refine le_antisymm ((pathMetric_le_curveLength hγ).trans_eq ?_) (norm_sub_le_pathMetric ⟨γ, hγ⟩)
  have hderiv : ∀ s : ℝ, deriv γ s = x₂ - x₁ := fun s ↦
    (((hasDerivAt_id' s).smul_const (x₂ - x₁)).const_add x₁ |>.congr_deriv (by simp)).deriv
  rw [curveLength_eq_integral_deriv]; simp [hderiv, norm_sub_rev]

private lemma admissibleCurve_symm {D : Set E} {x₁ x₂ : E} {γ : ℝ → E}
    (hγ : AdmissibleCurve D x₁ x₂ γ) : AdmissibleCurve D x₂ x₁ (fun s ↦ γ (1 - s)) :=
  have hm : MapsTo (fun s : ℝ ↦ 1 - s) (Icc 0 1) (Icc 0 1) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  ⟨hγ.1.comp (contDiff_const.sub contDiff_id).contDiffOn hm, fun _ hs ↦ hγ.2.1 (hm hs),
    by simpa using hγ.2.2.2, by simpa using hγ.2.2.1⟩

private lemma cubicSmooth_mapsTo :
    MapsTo (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (Icc 0 1) (Icc 0 1) :=
  fun s hs ↦ ⟨by nlinarith [hs.1, hs.2, sq_nonneg s], by nlinarith [hs.1, hs.2, sq_nonneg (1 - s)]⟩

private lemma admissibleCurve_trans {D : Set E} {x₁ x₂ x₃ : E} {γ₁ γ₂ : ℝ → E}
    (h₁ : AdmissibleCurve D x₁ x₂ γ₁) (h₂ : AdmissibleCurve D x₂ x₃ γ₂) :
    ∃ γ : ℝ → E, AdmissibleCurve D x₁ x₃ γ := by
  let φ : ℝ → ℝ := fun s ↦ 3 * s ^ 2 - 2 * s ^ 3; let φ' : ℝ → ℝ := fun s ↦ 6 * s * (1 - s)
  have hφd : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦
    (((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2)).congr_deriv
      (by dsimp [φ']; ring)
  let m : ℝ := 1 / 2
  have hm2 : 2 * m = 1 := by norm_num [m]
  have hm0 : 0 ≤ m := by norm_num [m]
  have hm1 : m ≤ 1 := by norm_num [m]
  let η₁ : ℝ → E := fun s ↦ γ₁ (φ (2 * s)); let η₂ : ℝ → E := fun s ↦ γ₂ (φ (2 * s - 1))
  let γ : ℝ → E := fun s ↦ if s ≤ m then η₁ s else η₂ s
  let v₁ : ℝ → E := fun s ↦ (2 * φ' (2 * s)) • derivWithin γ₁ (Icc 0 1) (φ (2 * s))
  let v₂ : ℝ → E := fun s ↦ (2 * φ' (2 * s - 1)) • derivWithin γ₂ (Icc 0 1) (φ (2 * s - 1))
  let v : ℝ → E := fun s ↦ if s ≤ m then v₁ s else v₂ s
  have hm₁ : MapsTo (fun s : ℝ ↦ φ (2 * s)) (Icc 0 m) (Icc 0 1) :=
    fun _ hs ↦ cubicSmooth_mapsTo ⟨by linarith [hs.1], by linarith [hs.2, hm2]⟩
  have hm₂ : MapsTo (fun s : ℝ ↦ φ (2 * s - 1)) (Icc m 1) (Icc 0 1) :=
    fun _ hs ↦ cubicSmooth_mapsTo ⟨by linarith [hs.1, hm2], by linarith [hs.2]⟩
  have hη_mid : η₁ m = η₂ m := by
    dsimp only [η₁, η₂]; rw [show φ (2 * m) = 1 by norm_num [φ, m],
      show φ (2 * m - 1) = 0 by norm_num [φ, m], h₁.2.2.2, h₂.2.2.1]
  have hv_mid : v₁ m = v₂ m := by
    dsimp only [v₁, v₂]; rw [show φ' (2 * m) = 0 by norm_num [φ', m],
      show φ' (2 * m - 1) = 0 by norm_num [φ', m]]; simp
  have hU : Icc (0 : ℝ) 1 = Icc 0 m ∪ Icc m 1 := by
    ext s; simp only [mem_Icc, mem_union]
    exact ⟨fun ⟨h0, h1⟩ ↦ (le_total s m).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, h1⟩),
      fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, h1.trans hm1⟩) (fun ⟨h0, h1⟩ ↦ ⟨hm0.trans h0, h1⟩)⟩
  have hγ₁ : EqOn γ η₁ (Icc 0 m) := fun _ hs ↦ by
    dsimp only [γ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
  have hγ₂ : EqOn γ η₂ (Icc m 1) := fun s hs ↦ by
    dsimp only [γ]; by_cases h : s ≤ m
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, le_antisymm h hs.1]; exact hη_mid
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
  have hv₁ : EqOn v v₁ (Icc 0 m) := fun _ hs ↦ by
    dsimp only [v]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
  have hv₂ : EqOn v v₂ (Icc m 1) := fun s hs ↦ by
    dsimp only [v]; by_cases h : s ≤ m
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, le_antisymm h hs.1]; exact hv_mid
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
  have hη₁d : ∀ s ∈ Icc 0 m, HasDerivWithinAt η₁ (v s) (Icc 0 m) s := fun s hs ↦ by
    rw [hv₁ hs]
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by simpa using (hasDerivAt_id' s).const_mul 2
    exact ((h₁.1.differentiableOn one_ne_zero _ (hm₁ hs)).hasDerivWithinAt).scomp s
      (((hφd (2 * s)).comp s hlin).congr_deriv (mul_comm _ _)).hasDerivWithinAt hm₁
  have hη₂d : ∀ s ∈ Icc m 1, HasDerivWithinAt η₂ (v s) (Icc m 1) s := fun s hs ↦ by
    rw [hv₂ hs]
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r - 1) 2 s := by
      simpa using ((hasDerivAt_id' s).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hcomp : HasDerivAt (fun r ↦ φ (2 * r - 1)) (φ' (2 * s - 1) * 2) s :=
      HasDerivAt.comp (h₂ := φ) s (hφd (2 * s - 1)) hlin
    exact ((h₂.1.differentiableOn one_ne_zero _ (hm₂ hs)).hasDerivWithinAt).scomp s
      (hcomp.congr_deriv (mul_comm _ _)).hasDerivWithinAt hm₂
  have hγd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (v s) (Icc 0 1) s := fun s hs ↦ by
    rcases lt_trichotomy s m with hlt | rfl | hgt
    · exact ((hη₁d s ⟨hs.1, hlt.le⟩).congr_of_mem hγ₁ ⟨hs.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
          fun _ hr ↦ ⟨hr.1.1, hr.2.le⟩)
    · rw [hU]
      exact ((hη₁d m ⟨hm0, le_rfl⟩).congr_of_mem hγ₁ ⟨hm0, le_rfl⟩).union
        ((hη₂d m ⟨le_rfl, hm1⟩).congr_of_mem hγ₂ ⟨le_rfl, hm1⟩)
    · exact ((hη₂d s ⟨hgt.le, hs.2⟩).congr_of_mem hγ₂ ⟨hgt.le, hs.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt))
          fun _ hr ↦ ⟨hr.2.le, hr.1.2⟩)
  have hv_cont : ContinuousOn v (Icc 0 1) := by
    have hd₁ := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp h₁.1).2
    have hd₂ := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp h₂.1).2
    have hφc : Continuous φ := by fun_prop
    have hφ'c : Continuous φ' := by fun_prop
    have hc₁ : ContinuousOn v₁ (Icc 0 m) :=
      (continuous_const.mul (hφ'c.comp (continuous_const.mul continuous_id))).continuousOn.smul
        (hd₁.comp (hφc.comp (continuous_const.mul continuous_id)).continuousOn hm₁)
    have hc₂ : ContinuousOn v₂ (Icc m 1) :=
      (continuous_const.mul (hφ'c.comp ((continuous_const.mul continuous_id).sub
        continuous_const))).continuousOn.smul (hd₂.comp (hφc.comp ((continuous_const.mul
        continuous_id).sub continuous_const)).continuousOn hm₂)
    rw [hU]; exact (hc₁.congr hv₁).union_of_isClosed (hc₂.congr hv₂) isClosed_Icc isClosed_Icc
  refine ⟨γ, (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mpr
      ⟨fun s hs ↦ (hγd s hs).differentiableWithinAt,
        hv_cont.congr fun s hs ↦ (hγd s hs).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)⟩,
    fun s hs ↦ by by_cases hle : s ≤ m
                  · rw [hγ₁ ⟨hs.1, hle⟩]; exact h₁.2.1 (hm₁ ⟨hs.1, hle⟩)
                  · rw [hγ₂ ⟨le_of_not_ge hle, hs.2⟩]; exact h₂.2.1 (hm₂ ⟨le_of_not_ge hle, hs.2⟩),
    by rw [hγ₁ ⟨le_rfl, hm0⟩]; simp [η₁, φ, h₁.2.2.1],
    by rw [hγ₂ ⟨hm1, le_rfl⟩]; dsimp only [η₂]; rw [show φ (2 * 1 - 1) = 1 by norm_num [φ],
      h₂.2.2.2]⟩

/-- Any two points in an open connected set `D` can be joined by an admissible `C¹` curve in `D`.
-/
theorem exists_admissibleCurve_of_isOpen_isConnected {D : Set E} (hD_open : IsOpen D)
    (hD_conn : IsConnected D) {x₁ x₂ : E} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) :
    ∃ γ : ℝ → E, AdmissibleCurve D x₁ x₂ γ := by
  let S : Set E := {y ∈ D | ∃ γ, AdmissibleCurve D x₁ y γ}
  have hloc : ∀ y ∈ D, ∃ r > 0, Metric.ball y r ⊆ D ∧
      ∀ z ∈ Metric.ball y r, ∃ γ, AdmissibleCurve D y z γ := fun y hy ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD_open y hy
    exact ⟨r, hr, hball, fun z hz ↦ ⟨fun s ↦ y + s • (z - y),
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn,
      fun _ hs ↦ hball ((convex_ball y r).add_smul_sub_mem (Metric.mem_ball_self hr) hz hs),
      by simp, by simp⟩⟩
  have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun y ⟨hyD, γ₁, hγ₁⟩ ↦ by
    obtain ⟨r, hr, hball, hjoin⟩ := hloc y hyD
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz, let ⟨γ₂, hγ₂⟩ := hjoin z hz; admissibleCurve_trans hγ₁ hγ₂⟩⟩
  have hC_open : IsOpen (D \ S) := Metric.isOpen_iff.mpr fun y ⟨hyD, hyS⟩ ↦ by
    obtain ⟨r, hr, hball, hjoin⟩ := hloc y hyD
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz, fun ⟨_, γ₁, hγ₁⟩ ↦ hyS ⟨hyD,
      let ⟨γ₂, hγ₂⟩ := hjoin z hz; admissibleCurve_trans hγ₁ (admissibleCurve_symm hγ₂)⟩⟩⟩
  have hsub : D ⊆ S := by
    by_contra hnot; obtain ⟨y, hyD, hyS⟩ := not_subset.mp hnot
    obtain ⟨_, _, hzS, hzC⟩ := hD_conn.isPreconnected S (D \ S) hS_open hC_open
      (fun z hz ↦ by by_cases hzS : z ∈ S <;> [exact Or.inl hzS; exact Or.inr ⟨hz, hzS⟩])
      ⟨x₁, hx₁, hx₁, fun _ ↦ x₁, contDiffOn_const, fun _ _ ↦ hx₁, rfl, rfl⟩ ⟨y, hyD, hyD, hyS⟩
    exact hzC.2 hzS
  exact (hsub hx₂).2

end PathMetric

section IncrementalStability

variable {n m : ℕ} (D D₀ : Set (EuclideanSpace ℝ (Fin n))) (U : Set (Fin m → ℝ))
  (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (u : ℝ → Fin m → ℝ) (t₀ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))

/-- Carathéodory solution of `\eqref{sys_discontinuous}` from time `t₀` in `D₀` on `[t₀, ∞)`. -/
def IsCaratheodoryControlSolutionFrom : Prop :=
  (∀ t ≥ t₀, x t ∈ D₀) ∧ (∀ᵐ t ∂volume.restrict (Ici t₀), u t ∈ U) ∧
    (∀ b ≥ t₀, AbsolutelyContinuousOnInterval x t₀ b) ∧
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (ODE.controlAffineField f₀ g (u t) (x t)) t
/-- Definitional unfolding of `IsCaratheodoryControlSolutionFrom`. -/
theorem isCaratheodoryControlSolutionFrom_def : IsCaratheodoryControlSolutionFrom D₀ U f₀ g u t₀ x =
    ((∀ t ≥ t₀, x t ∈ D₀) ∧ (∀ᵐ t ∂volume.restrict (Ici t₀), u t ∈ U) ∧
      (∀ b ≥ t₀, AbsolutelyContinuousOnInterval x t₀ b) ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
        HasDerivAt x (ODE.controlAffineField f₀ g (u t) (x t)) t) := by rfl
/-- Characterization of `IsCaratheodoryControlSolutionFrom`. -/
@[simp] theorem isCaratheodoryControlSolutionFrom_iff :
    IsCaratheodoryControlSolutionFrom D₀ U f₀ g u t₀ x ↔
      (∀ t ≥ t₀, x t ∈ D₀) ∧ (∀ᵐ t ∂volume.restrict (Ici t₀), u t ∈ U) ∧
        (∀ b ≥ t₀, AbsolutelyContinuousOnInterval x t₀ b) ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt x (ODE.controlAffineField f₀ g (u t) (x t)) t := by rfl

/-- Forward invariance of `D` for `\eqref{sys_discontinuous}`. -/
def IsForwardInvariantControl : Prop :=
  ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∃ x, x t₀ = x₀ ∧ IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ x
/-- Definitional unfolding of `IsForwardInvariantControl`. -/
theorem isForwardInvariantControl_def : IsForwardInvariantControl D U f₀ g u =
    (∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∃ x, x t₀ = x₀ ∧ IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ x) := by
  rfl
/-- Characterization of `IsForwardInvariantControl`. -/
@[simp] theorem isForwardInvariantControl_iff : IsForwardInvariantControl D U f₀ g u ↔
    ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∃ x, x t₀ = x₀ ∧ IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ x := by
  rfl

/-- Incremental asymptotic stability (IAS) of `\eqref{sys_discontinuous}` on `D₀ ⊆ D` with respect
to `pathMetric D` (`\eqref{IAS}`–`\eqref{IAS_conv}`). -/
def IsIncrementallyAsymptoticallyStable : Prop :=
  ∃ c : ℝ → ℝ, ODE.IsClassK c ∧ ∀ t₀ ≥ 0, ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n),
    IsCaratheodoryControlSolutionFrom D₀ U f₀ g u t₀ x₁ →
    IsCaratheodoryControlSolutionFrom D₀ U f₀ g u t₀ x₂ →
    (∀ t ≥ t₀, pathMetric D (x₁ t) (x₂ t) ≤ c (pathMetric D (x₁ t₀) (x₂ t₀))) ∧
      Tendsto (fun t ↦ pathMetric D (x₁ t) (x₂ t)) atTop (𝓝 0)
/-- Definitional unfolding of `IsIncrementallyAsymptoticallyStable`. -/
theorem isIncrementallyAsymptoticallyStable_def :
    IsIncrementallyAsymptoticallyStable D D₀ U f₀ g u =
      (∃ c : ℝ → ℝ, ODE.IsClassK c ∧ ∀ t₀ ≥ 0, ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n),
        IsCaratheodoryControlSolutionFrom D₀ U f₀ g u t₀ x₁ →
        IsCaratheodoryControlSolutionFrom D₀ U f₀ g u t₀ x₂ →
        (∀ t ≥ t₀, pathMetric D (x₁ t) (x₂ t) ≤ c (pathMetric D (x₁ t₀) (x₂ t₀))) ∧
          Tendsto (fun t ↦ pathMetric D (x₁ t) (x₂ t)) atTop (𝓝 0)) := by rfl
/-- Characterization of `IsIncrementallyAsymptoticallyStable`. -/
@[simp] theorem isIncrementallyAsymptoticallyStable_iff :
    IsIncrementallyAsymptoticallyStable D D₀ U f₀ g u ↔
      ∃ c : ℝ → ℝ, ODE.IsClassK c ∧ ∀ t₀ ≥ 0, ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n),
        IsCaratheodoryControlSolutionFrom D₀ U f₀ g u t₀ x₁ →
        IsCaratheodoryControlSolutionFrom D₀ U f₀ g u t₀ x₂ →
        (∀ t ≥ t₀, pathMetric D (x₁ t) (x₂ t) ≤ c (pathMetric D (x₁ t₀) (x₂ t₀))) ∧
          Tendsto (fun t ↦ pathMetric D (x₁ t) (x₂ t)) atTop (𝓝 0) := by rfl

end IncrementalStability

/-! ### 4. Autonomous Forni–Sepulchre Proposition 2 and Corollary 2 -/

section Corollary2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable (D D₀ : Set E) (F : E → E)
/-- Forward invariance of `D₀ ⊆ D` for `\dot x = F(x)` (`\eqref{xFx}`). -/
def IsForwardInvariantAutonomous : Prop :=
  ∀ (T : ℝ), 0 ≤ T → ∀ γ : ℝ → E, γ 0 ∈ D₀ → (∀ t ∈ Icc (0 : ℝ) T, γ t ∈ D) →
    (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (F (γ t)) (Icc (0 : ℝ) T) t) →
    ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ D₀
/-- Definitional unfolding of `IsForwardInvariantAutonomous`. -/
theorem isForwardInvariantAutonomous_def : IsForwardInvariantAutonomous D D₀ F =
    (∀ (T : ℝ), 0 ≤ T → ∀ γ : ℝ → E, γ 0 ∈ D₀ → (∀ t ∈ Icc (0 : ℝ) T, γ t ∈ D) →
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (F (γ t)) (Icc (0 : ℝ) T) t) →
      ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ D₀) := by rfl
/-- Characterization of `IsForwardInvariantAutonomous`. -/
@[simp] theorem isForwardInvariantAutonomous_iff : IsForwardInvariantAutonomous D D₀ F ↔
    ∀ (T : ℝ), 0 ≤ T → ∀ γ : ℝ → E, γ 0 ∈ D₀ → (∀ t ∈ Icc (0 : ℝ) T, γ t ∈ D) →
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (F (γ t)) (Icc (0 : ℝ) T) t) →
      ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ D₀ := by rfl
end

/-- Every domain `D` is trivially forward invariant inside itself. -/
theorem isForwardInvariantAutonomous_self (D : Set E) (F : E → E) :
    IsForwardInvariantAutonomous D D F := fun _ _ _ _ hD _ t ht ↦ hD t ht

/-- **Forni–Sepulchre Proposition 2 (`L292–304`)**: if `D₀ ⊆ D` is forward invariant for
`\dot x = F(x)` and admits a `C¹` Finsler–Lyapunov function `(V, θ)` satisfying
`\eqref{Vfun}`–`\eqref{V-decay}`, then every unit-time fixed point `x₀ ∈ D₀` satisfies `F x₀ = 0`.
-/
theorem eq_zero_of_hasFlowValue_fixed_of_finslerLyapunov {D D₀ : Set E} {V : E × E → ℝ}
    {F : E → E} {b₁ b₂ p : ℝ} {θ : ℝ → ℝ} {x₀ : E} (hD : IsOpen D) (hD₀D : D₀ ⊆ D)
    (hinv : IsForwardInvariantAutonomous D D₀ F) (hF : ContDiffOn ℝ 1 F D)
    (hV_cd : ContDiffOn ℝ 1 V (D ×ˢ univ)) (hV_fl : IsFinslerLyapunov D V b₁ b₂ p)
    (hV_dec : IsFinslerLyapunovDecay D₀ V F θ) (hx₀ : x₀ ∈ D₀)
    (hfix : HasFlowValue D F 1 x₀ x₀) : F x₀ = 0 := by
  obtain ⟨_, γ, hγ0, hγ1, _, hγD, hγderiv⟩ := (hasFlowValue_def D F 1 x₀ x₀).mp hfix
  have hγD₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D₀ := hinv 1 zero_le_one γ (hγ0.symm ▸ hx₀) hγD hγderiv
  let δx : ℝ → E := fun t ↦ F (γ t); let w : ℝ → ℝ := fun t ↦ V (γ t, δx t)
  obtain ⟨hθK, hdec⟩ := hV_dec
  have hw_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w (finslerLyapunovDeriv V F (γ t) (δx t)) (Icc 0 1) t ∧
        finslerLyapunovDeriv V F (γ t) (δx t) ≤ 0 := fun t ht ↦ by
    have hFd := (hF.differentiableOn one_ne_zero (γ t) (hγD t ht)).differentiableAt
      (hD.mem_nhds (hγD t ht))
    have hVd := (hV_cd.differentiableOn one_ne_zero (γ t, δx t)
      ⟨hγD t ht, mem_univ _⟩).differentiableAt ((hD.prod isOpen_univ).mem_nhds ⟨hγD t ht,
        mem_univ _⟩)
    have hwnn : 0 ≤ w t := hV_fl.nonneg (hγD t ht) (δx t)
    have hθnn : 0 ≤ θ (w t) := (eq_or_lt_of_le hwnn).elim (fun h ↦ by rw [← h, hθK.2.1])
      (fun hpos ↦ (hθK.2.1 ▸ hθK.2.2 le_rfl hwnn hpos).le)
    exact ⟨hasDerivWithinAt_comp_finslerLyapunov hVd (hγderiv t ht)
        (hFd.hasFDerivAt.comp_hasDerivWithinAt t (hγderiv t ht)),
      (hdec (γ t) (hγD₀ t ht) (δx t)).trans (by linarith)⟩
  have hw_anti : AntitoneOn w (Icc 0 1) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun t ht ↦ (hw_deriv t ht).1.continuousWithinAt)
    (fun t ht ↦ (hw_deriv t (interior_subset ht)).1.mono interior_subset)
    (fun t ht ↦ (hw_deriv t (interior_subset ht)).2)
  have hw10 : w 1 = w 0 := by simp only [w, δx, hγ0, hγ1]
  have hw_const : EqOn w (fun _ ↦ w 0) (Icc 0 1) := fun t ht ↦
    le_antisymm (hw_anti ⟨le_rfl, zero_le_one⟩ ht ht.1) (hw10 ▸ hw_anti ht ⟨zero_le_one,
      le_rfl⟩ ht.2)
  have hderiv0 : finslerLyapunovDeriv V F (γ 0) (δx 0) = 0 := by
    have hu := uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
    exact ((hw_deriv 0 ⟨le_rfl, zero_le_one⟩).1.derivWithin hu).symm.trans
      (((hasDerivWithinAt_const (0 : ℝ) (Icc 0 1) (w 0)).congr_of_mem hw_const
        ⟨le_rfl, zero_le_one⟩).derivWithin hu)
  have hθ0_le : θ (w 0) ≤ 0 := by linarith [hdec (γ 0) (hγD₀ 0 ⟨le_rfl, zero_le_one⟩) (δx 0)]
  have hw0_nn : 0 ≤ w 0 := hV_fl.nonneg (hγD 0 ⟨le_rfl, zero_le_one⟩) (δx 0)
  have hw0_eq : w 0 = 0 := by
    by_contra hne; have hlt := hθK.2.2 le_rfl hw0_nn (lt_of_le_of_ne hw0_nn (Ne.symm hne))
    rw [hθK.2.1] at hlt; linarith
  exact (hV_fl.eq_zero_iff (hD₀D hx₀) (F x₀)).mp (by simpa only [w, δx, hγ0] using hw0_eq)

/-- **Corollary 2 (equivalence form)**: under a flow equivalence between
`\eqref{cs_driftless}` and `\dot x = F(x)` with a Finsler–Lyapunov function on forward-invariant
`D₀ ⊆ D`, existence of a `τ`-periodic switched solution at `x₀ ∈ D₀` is equivalent to `F x₀ = 0`.
-/
theorem cor2_of_flowEquiv_iff {N : ℕ} (hN : 0 < N) {D D₀ : Set E} {α : Fin N → ℝ}
    (hα : ∀ j, 0 < α j) (hsum : ∑ j, α j = 1) {τ : ℝ} (hτ : 0 < τ) {f : Fin N → E → E}
    {V : E × E → ℝ} {F : E → E} {b₁ b₂ p : ℝ} {θ : ℝ → ℝ} {x₀ : E}
    (hD : IsOpen D) (hD₀D : D₀ ⊆ D) (hinv : IsForwardInvariantAutonomous D D₀ F)
    (hF : ContDiffOn ℝ 1 F D) (hV_cd : ContDiffOn ℝ 1 V (D ×ˢ univ))
    (hV_fl : IsFinslerLyapunov D V b₁ b₂ p) (hV_dec : IsFinslerLyapunovDecay D₀ V F θ)
    (hx₀ : x₀ ∈ D₀) (heq : HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀) :
    (∃ x : ℝ → E, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0 := by
  rw [exists_isSwitchedSolution_iff_hasSwitchedFlow hN hα hsum hτ f x₀ x₀, heq]
  exact ⟨eq_zero_of_hasFlowValue_fixed_of_finslerLyapunov hD hD₀D hinv hF hV_cd hV_fl hV_dec hx₀,
    fun hFx₀ ↦ (hasFlowValue_def D F 1 x₀ x₀).mpr ⟨zero_le_one, fun _ ↦ x₀, rfl, rfl,
      continuousOn_const, fun _ _ ↦ hD₀D hx₀,
      fun s _ ↦ hFx₀.symm ▸ hasDerivWithinAt_const s (Icc 0 1) x₀⟩⟩

/-- **Corollary 2 (`\label{cor2}`, `\eqref{equil}`)**: under a flow equivalence between
`\eqref{cs_driftless}` and `\dot x = F(x)` with a Finsler–Lyapunov function on forward-invariant
`D₀ ⊆ D`, every `τ`-periodic switched solution `x` with `x 0 = x₀ ∈ D₀` satisfies `F x₀ = 0`. -/
theorem cor2_of_flowEquiv {N : ℕ} (hN : 0 < N) {D D₀ : Set E} {α : Fin N → ℝ}
    (hα : ∀ j, 0 < α j) (hsum : ∑ j, α j = 1) {τ : ℝ} (hτ : 0 < τ) {f : Fin N → E → E}
    {V : E × E → ℝ} {F : E → E} {b₁ b₂ p : ℝ} {θ : ℝ → ℝ} {x₀ : E} {x : ℝ → E}
    (hD : IsOpen D) (hD₀D : D₀ ⊆ D) (hinv : IsForwardInvariantAutonomous D D₀ F)
    (hF : ContDiffOn ℝ 1 F D) (hV_cd : ContDiffOn ℝ 1 V (D ×ˢ univ))
    (hV_fl : IsFinslerLyapunov D V b₁ b₂ p) (hV_dec : IsFinslerLyapunovDecay D₀ V F θ)
    (hx₀ : x₀ ∈ D₀) (heq : HasSwitchedFlow D α τ f x₀ x₀ ↔ HasFlowValue D F 1 x₀ x₀)
    (hx : IsSwitchedSolution D α τ f x) (hx0 : x 0 = x₀) (hxτ : x τ = x₀) : F x₀ = 0 :=
  (cor2_of_flowEquiv_iff hN hα hsum hτ hD hD₀D hinv hF hV_cd hV_fl hV_dec hx₀ heq).mp
    ⟨x, hx, hx0, hxτ⟩

end Corollary2

end
end Papers.arxiv_2603_20935
