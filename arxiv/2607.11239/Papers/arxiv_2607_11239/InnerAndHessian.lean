module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Borie, Fabian Bastin, Stéphane
   Dellacherie, "An augmented Lagrangian algorithm for constrained nonlinear least-squares",
   arXiv:2607.11239, https://arxiv.org/abs/2607.11239. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_11239.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Inner Minimization, Projected CG, Cauchy Search, and Structured Hessians

Formalization of Sections 2.2--2.5 and Appendix A of Borie,
Bastin, and Dellacherie (`arXiv:2607.11239`): quadratic models, projected gradient path, minor
iterates, projected CG (`Algorithm 3`), Cauchy search (`Algorithm 4`), structured Hessians, and
Case 1 erratum at line 483 (`B^{GN}_k s_k + \tilde{y}_k = y_k`; see also
`README.md#formalization-notes`).
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2607_11239

/-! ### Quadratic Models and Trust-Region Subproblem -/

section
variable {n : ℕ} (φk : ℝ) (gk : EuclideanSpace ℝ (Fin n)) (Hk : Matrix (Fin n) (Fin n) ℝ)
  (xk : EuclideanSpace ℝ (Fin n))
/-- Quadratic model of the augmented Lagrangian around `xk` (eq:al_quadratic_model). -/
@[expose] noncomputable def innerQuadModel (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.quadraticModel φk gk Hk.toEuclideanLin.toContinuousLinearMap xk x
lemma innerQuadModel_def (x : EuclideanSpace ℝ (Fin n)) : innerQuadModel φk gk Hk xk x =
    Optimization.quadraticModel φk gk Hk.toEuclideanLin.toContinuousLinearMap xk x := rfl
@[simp] lemma innerQuadModel_apply (x : EuclideanSpace ℝ (Fin n)) : innerQuadModel φk gk Hk xk x =
    φk + ⟪gk, x - xk⟫_ℝ + (1 / 2 : ℝ) * ⟪x - xk, Hk.toEuclideanLin (x - xk)⟫_ℝ := rfl
lemma innerQuadModel_self :
    innerQuadModel φk gk Hk xk xk = φk := Optimization.quadraticModel_self φk gk _ xk
end

section
variable {n : ℕ} (gk : EuclideanSpace ℝ (Fin n)) (Hk : Matrix (Fin n) (Fin n) ℝ)
/-- Step-centered quadratic model `q_k(s) = ⟪g_k, s⟫ + (1/2) ⟪s, H_k s⟫`. -/
@[expose] noncomputable def stepQuadModel (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.quadraticModel 0 gk Hk.toEuclideanLin.toContinuousLinearMap 0 s
lemma stepQuadModel_def (s : EuclideanSpace ℝ (Fin n)) : stepQuadModel gk Hk s =
    Optimization.quadraticModel 0 gk Hk.toEuclideanLin.toContinuousLinearMap 0 s := rfl
@[simp] lemma stepQuadModel_apply (s : EuclideanSpace ℝ (Fin n)) :
    stepQuadModel gk Hk s = ⟪gk, s⟫_ℝ + (1 / 2 : ℝ) * ⟪s, Hk.toEuclideanLin s⟫_ℝ := by
  simp [stepQuadModel_def, Optimization.quadraticModel_def]
lemma stepQuadModel_zero : stepQuadModel gk Hk 0 = 0 := by simp
end

/-- Relation `q_k(x - x_k) = m_k(x) - m_k(x_k)`. -/
theorem stepQuadModel_sub_eq {n : ℕ} (φk : ℝ) (gk : EuclideanSpace ℝ (Fin n))
    (Hk : Matrix (Fin n) (Fin n) ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    stepQuadModel gk Hk (x - xk) =
      innerQuadModel φk gk Hk xk x - innerQuadModel φk gk Hk xk xk := by
  rw [stepQuadModel_apply, innerQuadModel_apply, innerQuadModel_self]; ring
lemma innerQuadModel_add_eq {n : ℕ} (φk : ℝ) (gk : EuclideanSpace ℝ (Fin n))
    (Hk : Matrix (Fin n) (Fin n) ℝ) (xk s : EuclideanSpace ℝ (Fin n)) :
    innerQuadModel φk gk Hk xk (xk + s) = φk + stepQuadModel gk Hk s := by
  simp [innerQuadModel_apply, stepQuadModel_apply, add_assoc]

section
variable {n : ℕ} (l : Fin n → EReal) (xk : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
/-- Shifted TR lower bound `(l_k)_i = max(-Δ_k, l_i - (x_k)_i)` (pb:quadratic_subproblem). -/
@[expose] noncomputable def trLowerBound : Fin n → EReal :=
  fun i ↦ max ((-Δ : ℝ) : EReal) (l i - (xk i : EReal))
lemma trLowerBound_def :
    trLowerBound l xk Δ = fun i ↦ max ((-Δ : ℝ) : EReal) (l i - (xk i : EReal)) := rfl
@[simp] lemma trLowerBound_apply (i : Fin n) :
    trLowerBound l xk Δ i = max ((-Δ : ℝ) : EReal) (l i - (xk i : EReal)) := rfl
end

section
variable {n : ℕ} (u : Fin n → EReal) (xk : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
/-- Shifted TR upper bound `(u_k)_i = min(Δ_k, u_i - (x_k)_i)` (pb:quadratic_subproblem). -/
@[expose] noncomputable def trUpperBound : Fin n → EReal :=
  fun i ↦ min (Δ : EReal) (u i - (xk i : EReal))
lemma trUpperBound_def :
    trUpperBound u xk Δ = fun i ↦ min (Δ : EReal) (u i - (xk i : EReal)) := rfl
@[simp] lemma trUpperBound_apply (i : Fin n) :
    trUpperBound u xk Δ i = min (Δ : EReal) (u i - (xk i : EReal)) := rfl
end

private lemma ereal_sub_coe_le_coe_iff (a : EReal) (b c : ℝ) :
    a - (b : EReal) ≤ (c : EReal) ↔ a ≤ ((b + c : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => simp | top => simp
  | coe r => rw [← EReal.coe_sub]; simp only [EReal.coe_le_coe_iff]; exact sub_le_iff_le_add'
private lemma coe_le_ereal_sub_coe_iff (a : EReal) (b c : ℝ) :
    (c : EReal) ≤ a - (b : EReal) ↔ ((b + c : ℝ) : EReal) ≤ a := by
  induction a using EReal.rec with
  | bot => simp | top => simp
  | coe r => rw [← EReal.coe_sub]; simp only [EReal.coe_le_coe_iff]; exact le_sub_iff_add_le'
private lemma norm_ofLp_le_iff {n : ℕ} {s : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖s.ofLp‖ ≤ Δ ↔ ∀ i : Fin n, |s i| ≤ Δ := by
  simpa only [← Real.norm_eq_abs] using pi_norm_le_iff_of_nonneg hΔ
/-- Polyhedral equivalence for the trust-region subproblem (pb:quadratic_subproblem). -/
theorem mem_trSubproblem_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal} {xk s : EuclideanSpace ℝ (Fin n)}
    {Δ : ℝ} (hxk : xk ∈ linearPolyhedron A b l u) (hΔ : 0 < Δ) :
    (xk + s ∈ linearPolyhedron A b l u ∧ ‖s.ofLp‖ ≤ Δ) ↔ A *ᵥ s.ofLp = 0 ∧
      ∀ i : Fin n, trLowerBound l xk Δ i ≤ (s i : EReal) ∧
        (s i : EReal) ≤ trUpperBound u xk Δ i := by
  simp only [mem_linearPolyhedron_iff] at hxk ⊢
  rw [norm_ofLp_le_iff hΔ.le, show A *ᵥ (xk + s).ofLp = b.ofLp ↔ A *ᵥ s.ofLp = 0 by
    rw [WithLp.ofLp_add, mulVec_add, hxk.1, add_eq_left], and_assoc]
  refine and_congr_right fun _ ↦ ?_
  simp only [trLowerBound_apply, trUpperBound_apply, max_le_iff, le_min_iff,
    ereal_sub_coe_le_coe_iff, coe_le_ereal_sub_coe_iff, EReal.coe_le_coe_iff, abs_le]
  exact ⟨fun ⟨hlu, hΔs⟩ i ↦ ⟨⟨(hΔs i).1, (hlu i).1⟩, ⟨(hΔs i).2, (hlu i).2⟩⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h i).1.2, (h i).2.2⟩, fun i ↦ ⟨(h i).1.1, (h i).2.1⟩⟩⟩
/-- Trust-region intersection with `linearPolyhedron A b l u` is itself a `linearPolyhedron`. -/
theorem trSubproblemSet_eq_linearPolyhedron {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal} {xk : EuclideanSpace ℝ (Fin n)}
    {Δ : ℝ} (hxk : xk ∈ linearPolyhedron A b l u) (hΔ : 0 < Δ) :
    {s : EuclideanSpace ℝ (Fin n) | xk + s ∈ linearPolyhedron A b l u ∧ ‖s.ofLp‖ ≤ Δ} =
      linearPolyhedron A 0 (trLowerBound l xk Δ) (trUpperBound u xk Δ) := by
  ext s; simpa [mem_linearPolyhedron_iff, WithLp.ofLp_zero] using mem_trSubproblem_iff hxk hΔ

section
variable {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (gk : EuclideanSpace ℝ (Fin n))
  (Hk : Matrix (Fin n) (Fin n) ℝ) (xk sk : EuclideanSpace ℝ (Fin n))
/-- Trust-region ratio `ρ_k = (φ(x_k + s_k) - φ_k) / q_k(s_k)` (eq:tr_ratio). -/
@[expose] noncomputable def trRatio : ℝ := (φ (xk + sk) - φ xk) / stepQuadModel gk Hk sk
lemma trRatio_def : trRatio φ gk Hk xk sk = (φ (xk + sk) - φ xk) / stepQuadModel gk Hk sk := rfl
lemma trRatio_mul_stepQuadModel (hq : stepQuadModel gk Hk sk ≠ 0) :
    trRatio φ gk Hk xk sk * stepQuadModel gk Hk sk = φ (xk + sk) - φ xk := div_mul_cancel₀ _ hq
end

/-- Trust-region step-acceptance and radius constants (eq:cond_constants_step_acceptance). -/
structure TRConstants where
  /-- Acceptance threshold `η_1 ∈ (0, 1)`. -/
  eta1 : ℝ
  /-- Very-successful threshold `η_2 ∈ [η_1, 1)`. -/
  eta2 : ℝ
  /-- Minimum contraction factor `γ_1 ∈ (0, 1)`. -/
  gamma1 : ℝ
  /-- Maximum contraction factor `γ_2 ∈ [γ_1, 1)`. -/
  gamma2 : ℝ
  eta1_pos : 0 < eta1
  eta1_le_eta2 : eta1 ≤ eta2
  eta2_lt_one : eta2 < 1
  gamma1_pos : 0 < gamma1
  gamma1_le_gamma2 : gamma1 ≤ gamma2
  gamma2_lt_one : gamma2 < 1
/-- Generic trust-region radius update inclusion (eq:tr_basic_update). -/
def IsValidBasicTRUpdate (c : TRConstants) (Δk ρk Δnext : ℝ) : Prop :=
  if c.eta2 ≤ ρk then Δk ≤ Δnext
  else if c.eta1 ≤ ρk then c.gamma2 * Δk ≤ Δnext ∧ Δnext ≤ Δk
  else c.gamma1 * Δk ≤ Δnext ∧ Δnext ≤ c.gamma2 * Δk
lemma IsValidBasicTRUpdate.pos {c : TRConstants} {Δk ρk Δnext : ℝ} (hΔ : 0 < Δk)
    (h : IsValidBasicTRUpdate c Δk ρk Δnext) : 0 < Δnext := by
  dsimp only [IsValidBasicTRUpdate] at h; split_ifs at h
  · exact lt_of_lt_of_le hΔ h
  · exact lt_of_lt_of_le (mul_pos (c.gamma1_pos.trans_le c.gamma1_le_gamma2) hΔ) h.1
  · exact lt_of_lt_of_le (mul_pos c.gamma1_pos hΔ) h.1
/-- Parameters for the refined trust-region update rule of Section 2.5. -/
structure RefinedTRConstants extends TRConstants where
  /-- Radius contraction multiplier `α_1 ∈ (0, 1)` applied to `‖s_k‖_∞`. -/
  alpha1 : ℝ
  /-- Radius expansion multiplier `α_2 > 1` applied to `‖s_k‖_∞`. -/
  alpha2 : ℝ
  alpha1_pos : 0 < alpha1
  alpha1_lt_one : alpha1 < 1
  one_lt_alpha2 : 1 < alpha2
/-- Refined trust-region radius update rule (Section 2.5, line 620). -/
noncomputable def refinedTRUpdate (rc : RefinedTRConstants) (Δk ρk stepInfNorm : ℝ) : ℝ :=
  if rc.eta2 ≤ ρk then max (rc.alpha2 * stepInfNorm) Δk else if rc.eta1 ≤ ρk then Δk
  else if 0 ≤ ρk then rc.alpha1 * stepInfNorm else min (rc.alpha1 * stepInfNorm) (rc.gamma1 * Δk)
/-- Refined update satisfies `IsValidBasicTRUpdate` when `γ₁ Δ_k ≤ α₁ ‖s_k‖_∞ ≤ γ₂ Δ_k`. -/
theorem isValidBasicTRUpdate_refinedTRUpdate (rc : RefinedTRConstants) {Δk ρk stepInfNorm : ℝ}
    (hΔ : 0 ≤ Δk) (hlo : rc.gamma1 * Δk ≤ rc.alpha1 * stepInfNorm)
    (hhi : rc.alpha1 * stepInfNorm ≤ rc.gamma2 * Δk) :
    IsValidBasicTRUpdate rc.toTRConstants Δk ρk (refinedTRUpdate rc Δk ρk stepInfNorm) := by
  dsimp only [IsValidBasicTRUpdate, refinedTRUpdate]; split_ifs
  · exact le_max_right _ _
  · exact ⟨mul_le_of_le_one_left hΔ rc.gamma2_lt_one.le, le_rfl⟩
  · exact ⟨hlo, hhi⟩
  · rw [min_eq_right hlo]; exact ⟨le_rfl, mul_le_mul_of_nonneg_right rc.gamma1_le_gamma2 hΔ⟩
/-- Small steps (`α₁ ‖s_k‖_∞ < γ₁ Δ_k`) cause `refinedTRUpdate` to fall below `γ₁ Δ_k`. -/
theorem refinedTRUpdate_not_isValidBasicTRUpdate_counterexample :
    ∃ (rc : RefinedTRConstants) (Δk ρk s : ℝ), 0 < Δk ∧ s ≤ Δk ∧ 0 ≤ s ∧
      ¬ IsValidBasicTRUpdate rc.toTRConstants Δk ρk (refinedTRUpdate rc Δk ρk s) :=
  ⟨⟨⟨1 / 4, 3 / 4, 1 / 16, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, 1 / 4, 5 / 2, by norm_num, by norm_num, by norm_num⟩,
    1, 0, 1 / 8, one_pos, by norm_num, by norm_num,
    by simp [IsValidBasicTRUpdate, refinedTRUpdate]; norm_num⟩

/-- Trace of the inner trust-region iteration (algo:trinner_iteration). -/
structure InnerTRTrace (n nR nC m : ℕ) (P : CNLSProblem n nR nC m)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (consts : TRConstants) where
  /-- Sequence of inner iterates `x_k`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of trust-region radii `Δ_k`. -/
  Δ : ℕ → ℝ
  /-- Sequence of symmetric model Hessian approximations `H_k`. -/
  H : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Sequence of trial steps `s_k`. -/
  s : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of Cauchy steps `s_k^C`. -/
  sCauchy : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Fraction-of-Cauchy-decrease constant `κ_fcd ∈ (0, 1]`. -/
  κfcd : ℝ
  κfcd_pos : 0 < κfcd
  κfcd_le_one : κfcd ≤ 1
  x0_mem : x 0 ∈ linearPolyhedron P.A P.b P.l P.u
  Δ0_pos : 0 < Δ 0
  H_symm : ∀ k, (H k).IsSymm
  s_feasible : ∀ k, x k + s k ∈ linearPolyhedron P.A P.b P.l P.u ∧ ‖(s k).ofLp‖ ≤ Δ k
  sCauchy_feasible :
    ∀ k, x k + sCauchy k ∈ linearPolyhedron P.A P.b P.l P.u ∧ ‖(sCauchy k).ofLp‖ ≤ Δ k
  step_decrease : ∀ k, stepQuadModel (gradient φ (x k)) (H k) (s k) ≤
    κfcd * stepQuadModel (gradient φ (x k)) (H k) (sCauchy k)
  x_succ : ∀ k, x (k + 1) =
    if consts.eta1 < trRatio φ (gradient φ (x k)) (H k) (x k) (s k) then x k + s k else x k
  Δ_succ : ∀ k, IsValidBasicTRUpdate consts (Δ k)
    (trRatio φ (gradient φ (x k)) (H k) (x k) (s k)) (Δ (k + 1))
lemma InnerTRTrace.x_mem {n nR nC m : ℕ} {P : CNLSProblem n nR nC m}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {consts : TRConstants}
    (tr : InnerTRTrace n nR nC m P φ consts) :
    ∀ k, tr.x k ∈ linearPolyhedron P.A P.b P.l P.u := by
  intro k; induction k with
  | zero => exact tr.x0_mem
  | succ k ih => rw [tr.x_succ k]; split_ifs; exacts [(tr.s_feasible k).1, ih]
lemma InnerTRTrace.Δ_pos {n nR nC m : ℕ} {P : CNLSProblem n nR nC m}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {consts : TRConstants}
    (tr : InnerTRTrace n nR nC m P φ consts) : ∀ k, 0 < tr.Δ k := by
  intro k; induction k with | zero => exact tr.Δ0_pos | succ k ih => exact (tr.Δ_succ k).pos ih

/-! ### Projected Gradient Path, Minor Iterates, and Projected CG -/

/-- Projected gradient path `s_k(t) = P_Ω[x_k - t g_k] - x_k` (eq:projected_gradient_path). -/
@[expose] noncomputable def projGradPath {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (xk gk : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj Ω (xk - t • gk) - xk
lemma projGradPath_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (xk gk : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    projGradPath Ω xk gk t = Optimization.metricProj Ω (xk - t • gk) - xk := rfl
@[simp] lemma projGradPath_zero {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {xk gk : EuclideanSpace ℝ (Fin n)} (hx : xk ∈ Ω) : projGradPath Ω xk gk 0 = 0 := by
  simp [projGradPath, hx]
lemma add_projGradPath_mem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsClosed Ω) (hv : Convex ℝ Ω) {xk : EuclideanSpace ℝ (Fin n)} (hx : xk ∈ Ω)
    (gk : EuclideanSpace ℝ (Fin n)) (t : ℝ) : xk + projGradPath Ω xk gk t ∈ Ω := by
  simpa [projGradPath] using Optimization.metricProj_mem ⟨xk, hx⟩ hc hv (xk - t • gk)
lemma norm_projGradPath_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {xk : EuclideanSpace ℝ (Fin n)} (hx : xk ∈ Ω) (gk : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) : ‖projGradPath Ω xk gk t‖ ≤ t * ‖gk‖ := by
  have h := (Optimization.lipschitzWith_one_metricProj Ω).dist_le_mul (xk - t • gk) xk
  rw [Optimization.metricProj_eq_self hx] at h
  simpa [projGradPath, dist_eq_norm, norm_neg, norm_smul, Real.norm_of_nonneg ht] using h
/-- Trust-region-aware active bound index set at step `s = x - x_k`. -/
@[expose] noncomputable def trActiveBounds {n : ℕ} (l u : Fin n → EReal)
    (xk : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) (s : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  activeBounds (trLowerBound l xk Δ) (trUpperBound u xk Δ) s
lemma trActiveBounds_def {n : ℕ} (l u : Fin n → EReal) (xk : EuclideanSpace ℝ (Fin n))
    (Δ : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    trActiveBounds l u xk Δ s = activeBounds (trLowerBound l xk Δ) (trUpperBound u xk Δ) s := rfl
/-- Minor-iterate shifted lower bounds `l^{(k,j)} = l_k - s_{k,j}` (subeq:minor_subpb_bounds). -/
noncomputable def minorLowerBound {n : ℕ} (l : Fin n → EReal) (xk : EuclideanSpace ℝ (Fin n))
    (Δ : ℝ) (skj : EuclideanSpace ℝ (Fin n)) : Fin n → EReal :=
  fun i ↦ trLowerBound l xk Δ i - (skj i : EReal)
/-- Minor-iterate shifted upper bounds `u^{(k,j)} = u_k - s_{k,j}` (subeq:minor_subpb_bounds). -/
noncomputable def minorUpperBound {n : ℕ} (u : Fin n → EReal) (xk : EuclideanSpace ℝ (Fin n))
    (Δ : ℝ) (skj : EuclideanSpace ℝ (Fin n)) : Fin n → EReal :=
  fun i ↦ trUpperBound u xk Δ i - (skj i : EReal)
/-- Feasibility and active-bound monotonicity for minor iterates (eq:minor_iterate_feasible). -/
def IsMinorFeasible {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal)
    (xk sCauchy xkj : EuclideanSpace ℝ (Fin n)) (Δk : ℝ) : Prop :=
  xkj ∈ linearPolyhedron A b l u ∧ ‖(xkj - xk).ofLp‖ ≤ Δk ∧
    trActiveBounds l u xk Δk sCauchy ⊆ trActiveBounds l u xk Δk (xkj - xk)
/-- Finite minor iterate sequence `x_{k,1}, ..., x_{k,M+1}` (eq:minor_iterate_feasible--19). -/
structure IsMinorIterateSequence {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (l u : Fin n → EReal) (φk : ℝ)
    (gk : EuclideanSpace ℝ (Fin n)) (Hk : Matrix (Fin n) (Fin n) ℝ)
    (xk sCauchy sTotal : EuclideanSpace ℝ (Fin n)) (Δk : ℝ)
    (M : ℕ) (xkj : Fin (M + 1) → EuclideanSpace ℝ (Fin n)) : Prop where
  start_eq : xkj 0 = xk + sCauchy
  end_eq : xkj (Fin.last M) = xk + sTotal
  feasible : ∀ j, IsMinorFeasible A b l u xk sCauchy (xkj j) Δk
  decrease : ∀ j : Fin M,
    innerQuadModel φk gk Hk xk (xkj j.succ) ≤ innerQuadModel φk gk Hk xk (xkj j.castSucc)
theorem IsMinorIterateSequence.stepQuadModel_le {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {l u : Fin n → EReal} {φk : ℝ}
    {gk : EuclideanSpace ℝ (Fin n)} {Hk : Matrix (Fin n) (Fin n) ℝ}
    {xk sCauchy sTotal : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} {M : ℕ}
    {xkj : Fin (M + 1) → EuclideanSpace ℝ (Fin n)}
    (hseq : IsMinorIterateSequence A b l u φk gk Hk xk sCauchy sTotal Δk M xkj) :
    stepQuadModel gk Hk sTotal ≤ stepQuadModel gk Hk sCauchy := by
  have hmono (j : ℕ) (hj : j ≤ M) : innerQuadModel φk gk Hk xk
      (xkj ⟨j, Nat.lt_succ_of_le hj⟩) ≤ innerQuadModel φk gk Hk xk (xkj 0) := by
    induction j with
    | zero => rfl | succ j ih => exact (hseq.decrease ⟨j, hj⟩).trans (ih (Nat.le_of_lt hj))
  have hlast : innerQuadModel φk gk Hk xk (xkj (Fin.last M)) ≤
      innerQuadModel φk gk Hk xk (xkj 0) := hmono M le_rfl
  rw [hseq.start_eq, hseq.end_eq, innerQuadModel_add_eq, innerQuadModel_add_eq] at hlast; linarith
/-- Minor subproblem equality constraint predicate (`pb:minor_subpb`). -/
@[expose] def InMinorSubproblem {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (act : Finset (Fin n)) (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  w ∈ tangentSubspaceOfAct A act
lemma inMinorSubproblem_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {act : Finset (Fin n)}
    {w : EuclideanSpace ℝ (Fin n)} :
    InMinorSubproblem A act w ↔ A *ᵥ w.ofLp = 0 ∧ ∀ i ∈ act, w i = 0 := Iff.rfl

/-- Projected conjugate gradient termination mode (algo:projected_cg_method). -/
inductive PCGStatus | running | negativeCurvature | boundHit | converged
  deriving DecidableEq, Repr
/-- State of the projected conjugate gradient algorithm (algo:projected_cg_method). -/
structure PCGState (n : ℕ) where
  /-- Current minor-iteration step `w_j`. -/
  w : EuclideanSpace ℝ (Fin n)
  /-- Current residual `r_j = H_k w_j + g_k`. -/
  r : EuclideanSpace ℝ (Fin n)
  /-- Projected residual `v_j = P̃ r_j`. -/
  v : EuclideanSpace ℝ (Fin n)
  /-- Current conjugate search direction `p_j`. -/
  p : EuclideanSpace ℝ (Fin n)
  /-- Relative CG stopping tolerance `ε_CG`. -/
  epsCG : ℝ
  /-- Minor iteration counter `j`. -/
  iter : ℕ
  /-- Current termination status of Algorithm 3. -/
  status : PCGStatus

section
variable {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (act : Finset (Fin n))
/-- Tangent-space orthogonal projector `P̃` onto `tangentSubspaceOfAct A act`. -/
noncomputable def tangentActProj : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (tangentSubspaceOfAct A act).starProjection
@[simp] lemma tangentActProj_idem (x : EuclideanSpace ℝ (Fin n)) :
    tangentActProj A act (tangentActProj A act x) = tangentActProj A act x :=
  (tangentSubspaceOfAct A act).starProjection_eq_self_iff.mpr
    ((tangentSubspaceOfAct A act).starProjection_apply_mem x)
lemma tangentActProj_mem (x : EuclideanSpace ℝ (Fin n)) :
    tangentActProj A act x ∈ tangentSubspaceOfAct A act :=
  (tangentSubspaceOfAct A act).starProjection_apply_mem x
lemma inner_tangentActProj_comm (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, tangentActProj A act y⟫_ℝ = ⟪tangentActProj A act x, y⟫_ℝ :=
  ((tangentSubspaceOfAct A act).inner_starProjection_left_eq_right x y).symm
lemma inner_self_tangentActProj_eq_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, tangentActProj A act x⟫_ℝ = ‖tangentActProj A act x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,
    ← inner_tangentActProj_comm A act x (tangentActProj A act x), tangentActProj_idem]
end
lemma tangentActProj_eq_self_of_mem {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {act : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tangentSubspaceOfAct A act) :
    tangentActProj A act x = x := (tangentSubspaceOfAct A act).starProjection_eq_self_iff.mpr hx

/-- Smallest nonnegative step `γ` from `w` along `p` hitting a bound in `(lb, ub)`. -/
noncomputable def pcgBoundStep {n : ℕ} (lb ub : Fin n → EReal) (act : Finset (Fin n))
    (w p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let cand : WithTop ℝ := (Finset.univ.filter fun i : Fin n ↦ i ∉ act ∧ p i ≠ 0).inf fun i ↦
    if 0 < p i then if ub i = ⊤ then ⊤ else (((ub i).toReal - w i) / p i : ℝ)
    else if lb i = ⊥ then ⊤ else (((lb i).toReal - w i) / p i : ℝ)
  match cand with | ⊤ => 0 | (r : ℝ) => r
/-- Initialize Algorithm 3 (`algo:projected_cg_method`, lines 1--2). -/
noncomputable def pcgInit {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (act : Finset (Fin n))
    (Hk : Matrix (Fin n) (Fin n) ℝ) (gk skj : EuclideanSpace ℝ (Fin n)) (κcg : ℝ) : PCGState n :=
  let r₀ := Hk.toEuclideanLin skj + gk; let v₀ := tangentActProj A act r₀
  { w := 0, r := r₀, v := v₀, p := -v₀, epsCG := κcg * ‖v₀‖, iter := 0, status := .running }
/-- Single iteration of Algorithm 3 (`algo:projected_cg_method`, lines 4--21). -/
noncomputable def pcgStep {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (act : Finset (Fin n))
    (lb ub : Fin n → EReal) (Hk : Matrix (Fin n) (Fin n) ℝ) (st : PCGState n) : PCGState n :=
  if st.status ≠ .running then st else
    let Hp := Hk.toEuclideanLin st.p; let curv := ⟪st.p, Hp⟫_ℝ
    if curv ≤ 0 then { st with w := st.w + pcgBoundStep lb ub act st.w st.p • st.p
                               iter := st.iter + 1, status := .negativeCurvature }
    else
      let α := ⟪st.r, st.v⟫_ℝ / curv; let wNext := st.w + α • st.p
      if ∃ i : Fin n, ¬ (lb i ≤ (wNext i : EReal) ∧ (wNext i : EReal) ≤ ub i) then
        { st with w := st.w + pcgBoundStep lb ub act st.w st.p • st.p
                  iter := st.iter + 1, status := .boundHit }
      else
        let rNext := st.r + α • Hp; let vNext := tangentActProj A act rNext
        if Real.sqrt ⟪rNext, vNext⟫_ℝ < st.epsCG then { st with
          w := wNext, r := rNext, v := vNext, iter := st.iter + 1, status := .converged }
        else { w := wNext, r := rNext, v := vNext, epsCG := st.epsCG, iter := st.iter + 1,
               p := -vNext + (⟪rNext, vNext⟫_ℝ / ⟪st.r, st.v⟫_ℝ) • st.p, status := .running }
/-- Bounded run of Algorithm 3 for at most `2 * (n - m - |act|)` iterations. -/
noncomputable def pcgRun {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (act : Finset (Fin n))
    (lb ub : Fin n → EReal) (Hk : Matrix (Fin n) (Fin n) ℝ)
    (gk skj : EuclideanSpace ℝ (Fin n)) (κcg : ℝ) : PCGState n :=
  Nat.iterate (pcgStep A act lb ub Hk) (2 * (n - m - act.card)) (pcgInit A act Hk gk skj κcg)
private lemma inner_toEuclideanLin_comm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪H.toEuclideanLin x, y⟫_ℝ = ⟪x, H.toEuclideanLin y⟫_ℝ := by
  have hHerm : H.IsHermitian := by ext i j; simpa using congrFun (congrFun hH i) j
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm) x y

/-- Invariant of `PCGState`: `w, v, p ∈ T`, `P̃ r = v`, and `⟪r, p⟫ = -⟪r, v⟫` while running. -/
def PCGInvariant {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (act : Finset (Fin n)) (st : PCGState n) : Prop :=
  st.w ∈ tangentSubspaceOfAct A act ∧ st.v = tangentActProj A act st.r ∧
    st.p ∈ tangentSubspaceOfAct A act ∧ (st.status = .running → ⟪st.r, st.p⟫_ℝ = -⟪st.r, st.v⟫_ℝ)
lemma pcgInvariant_pcgInit {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (act : Finset (Fin n))
    (Hk : Matrix (Fin n) (Fin n) ℝ) (gk skj : EuclideanSpace ℝ (Fin n)) (κcg : ℝ) :
    PCGInvariant A act (pcgInit A act Hk gk skj κcg) :=
  ⟨(tangentSubspaceOfAct A act).zero_mem, rfl,
    (tangentSubspaceOfAct A act).neg_mem (tangentActProj_mem A act _),
    fun _ ↦ by dsimp [pcgInit]; rw [inner_neg_right]⟩
/-- In an interior PCG step (`0 < ⟪p, H_k p⟫`), `r⁺ = r + α H_k p` is orthogonal to `p`. -/
theorem pcg_orthogonality_interior_step {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (act : Finset (Fin n)) {Hk : Matrix (Fin n) (Fin n) ℝ} (hH : Hk.IsSymm)
    {st : PCGState n} (hinv : PCGInvariant A act st) (hrun : st.status = .running)
    (hcurv : 0 < ⟪st.p, Hk.toEuclideanLin st.p⟫_ℝ) :
    let α := ⟪st.r, st.v⟫_ℝ / ⟪st.p, Hk.toEuclideanLin st.p⟫_ℝ
    let rNext := st.r + α • Hk.toEuclideanLin st.p; let vNext := tangentActProj A act rNext
    tangentActProj A act st.v = st.v ∧ ⟪rNext, st.p⟫_ℝ = 0 ∧ ⟪vNext, st.p⟫_ℝ = 0 := by
  have hr : ⟪st.r + (⟪st.r, st.v⟫_ℝ / ⟪st.p, Hk.toEuclideanLin st.p⟫_ℝ) •
      Hk.toEuclideanLin st.p, st.p⟫_ℝ = 0 := by
    rw [inner_add_left, real_inner_smul_left, hinv.2.2.2 hrun, inner_toEuclideanLin_comm hH]
    field_simp [hcurv.ne']; ring
  refine ⟨by rw [hinv.2.1, tangentActProj_idem], hr, ?_⟩
  rw [← inner_tangentActProj_comm, tangentActProj_eq_self_of_mem hinv.2.2.1, hr]
/-- `pcgStep` preserves `PCGInvariant` whenever `Hk` is symmetric. -/
theorem pcgInvariant_pcgStep {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (act : Finset (Fin n))
    (lb ub : Fin n → EReal) {Hk : Matrix (Fin n) (Fin n) ℝ} (hH : Hk.IsSymm)
    {st : PCGState n} (hinv : PCGInvariant A act st) :
    PCGInvariant A act (pcgStep A act lb ub Hk st) := by
  let T := tangentSubspaceOfAct A act; dsimp only [pcgStep]; split_ifs with hrun hcurv _ _
  · exact hinv
  · exact ⟨T.add_mem hinv.1 (T.smul_mem _ hinv.2.2.1), hinv.2.1, hinv.2.2.1, by simp⟩
  · exact ⟨T.add_mem hinv.1 (T.smul_mem _ hinv.2.2.1), hinv.2.1, hinv.2.2.1, by simp⟩
  · exact ⟨T.add_mem hinv.1 (T.smul_mem _ hinv.2.2.1), rfl, hinv.2.2.1, by simp⟩
  · have ho := pcg_orthogonality_interior_step A act hH hinv (not_ne_iff.mp hrun)
      (lt_of_not_ge hcurv)
    exact ⟨T.add_mem hinv.1 (T.smul_mem _ hinv.2.2.1), rfl, T.add_mem
      (T.neg_mem (tangentActProj_mem A act _)) (T.smul_mem _ hinv.2.2.1),
      fun _ ↦ by dsimp only; rw [inner_add_right, inner_neg_right, real_inner_smul_right,
        ho.2.1]; ring⟩
/-- `H_k`-conjugacy of `p⁺ = -v⁺ + β p` when `⟪r⁺, v⟫ = 0`. -/
theorem pcg_conjugacy_interior_step {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (act : Finset (Fin n)) {Hk : Matrix (Fin n) (Fin n) ℝ} {st : PCGState n}
    (hinv : PCGInvariant A act st) (hv : st.v ≠ 0) (hcurv : 0 < ⟪st.p, Hk.toEuclideanLin st.p⟫_ℝ)
    (hrv : ⟪st.r + (⟪st.r, st.v⟫_ℝ / ⟪st.p, Hk.toEuclideanLin st.p⟫_ℝ) •
        Hk.toEuclideanLin st.p, st.v⟫_ℝ = 0) :
    let α := ⟪st.r, st.v⟫_ℝ / ⟪st.p, Hk.toEuclideanLin st.p⟫_ℝ
    let rNext := st.r + α • Hk.toEuclideanLin st.p; let vNext := tangentActProj A act rNext
    let β := ⟪rNext, vNext⟫_ℝ / ⟪st.r, st.v⟫_ℝ
    ⟪-vNext + β • st.p, Hk.toEuclideanLin st.p⟫_ℝ = 0 := by
  have hrv_pos : 0 < ⟪st.r, st.v⟫_ℝ := by
    rw [hinv.2.1, inner_self_tangentActProj_eq_norm_sq, ← hinv.2.1]; positivity
  set α := ⟪st.r, st.v⟫_ℝ / ⟪st.p, Hk.toEuclideanLin st.p⟫_ℝ
  set rNext := st.r + α • Hk.toEuclideanLin st.p; set vNext := tangentActProj A act rNext
  have hα_in : α * ⟪vNext, Hk.toEuclideanLin st.p⟫_ℝ = ⟪rNext, vNext⟫_ℝ := by
    have h0 : ⟪vNext, st.r⟫_ℝ = 0 := by
      rw [show vNext = tangentActProj A act rNext from rfl, ← inner_tangentActProj_comm,
        ← hinv.2.1, hrv]
    rw [← real_inner_smul_right, show α • Hk.toEuclideanLin st.p = rNext - st.r by simp [rNext],
      inner_sub_right, h0, sub_zero, real_inner_comm]
  have hmul : α * ⟪-vNext + (⟪rNext, vNext⟫_ℝ / ⟪st.r, st.v⟫_ℝ) • st.p,
      Hk.toEuclideanLin st.p⟫_ℝ = 0 := by
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, mul_add, mul_neg, hα_in,
      show α * ((⟪rNext, vNext⟫_ℝ / ⟪st.r, st.v⟫_ℝ) * ⟪st.p, Hk.toEuclideanLin st.p⟫_ℝ) =
        ⟪rNext, vNext⟫_ℝ by dsimp only [α]; field_simp [hrv_pos.ne', hcurv.ne'],
      neg_add_cancel]
  exact (mul_eq_zero.mp hmul).resolve_left (div_ne_zero hrv_pos.ne' hcurv.ne')
/-- Minor-iteration reduced-gradient stopping criterion (Section 2.3). -/
noncomputable def minorStoppingCond {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → EReal) (Hk : Matrix (Fin n) (Fin n) ℝ)
    (gk xk xkj xkjNext : EuclideanSpace ℝ (Fin n)) (κmlt : ℝ) : Prop :=
  let P := tangentActProj A (activeBounds l u xkj)
  ‖P (gk + Hk.toEuclideanLin (xkjNext - xk))‖ ≤ κmlt * ‖P gk‖

/-! ### Appendix A: Cauchy Point Computation (Algorithm 4) -/

/-- Directional slope `ψ_i' = -⟪s^(i), H z_i⟫ - ⟪g, z_i⟫` along the Cauchy ray (Appendix A). -/
noncomputable def cauchySlope {n : ℕ} (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (s z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪s, H.toEuclideanLin z⟫_ℝ - ⟪g, z⟫_ℝ
/-- Directional curvature `ψ_i'' = ⟪z_i, H z_i⟫` along the Cauchy ray (Appendix A). -/
noncomputable def cauchyCurvature {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪z, H.toEuclideanLin z⟫_ℝ
private lemma stepQuadModel_cauchyRay_eq {n : ℕ} (g : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (s z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    stepQuadModel g H (s - t • z) = stepQuadModel g H s +
      t * (cauchySlope g H s z + (1 / 2 : ℝ) * t * cauchyCurvature H z) := by
  have hsym : ⟪z, H.toEuclideanLin s⟫_ℝ = ⟪s, H.toEuclideanLin z⟫_ℝ := by
    rw [← inner_toEuclideanLin_comm hH z s, real_inner_comm]
  simp only [stepQuadModel_apply, cauchySlope, cauchyCurvature, sub_eq_add_neg, inner_add_right,
    inner_neg_right, real_inner_smul_right, map_add, map_neg, map_smul, inner_add_left,
    inner_neg_left, real_inner_smul_left, hsym]; ring
/-- Derivative of `τ ↦ stepQuadModel g H (s - τ • z)` equals `ψ_i' + τ * ψ_i''`. -/
theorem hasDerivAt_stepQuadModel_cauchyRay {n : ℕ} (g : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (s z : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ stepQuadModel g H (s - t • z))
      (cauchySlope g H s z + τ * cauchyCurvature H z) τ := by
  rw [show (fun t : ℝ ↦ stepQuadModel g H (s - t • z)) = fun t : ℝ ↦ (stepQuadModel g H s +
      t * cauchySlope g H s z) + (1 / 2 : ℝ) * (t ^ 2 * cauchyCurvature H z) by
      ext t; rw [stepQuadModel_cauchyRay_eq g hH s z t]; ring]
  refine HasDerivAt.add (by simpa only [id_eq, one_mul] using
      (HasDerivAt.mul_const (hasDerivAt_id τ) (cauchySlope g H s z)).const_add _) ?_
  convert HasDerivAt.const_mul (1 / 2 : ℝ)
    (HasDerivAt.mul_const (hasDerivAt_pow 2 τ) (cauchyCurvature H z)) using 1; ring

/-- Step size `δ_i^-` to the first active lower bound along `-z_i` (eq:next_breakpoint). -/
noncomputable def cauchyDeltaMinus {n : ℕ} (sl : Fin n → EReal)
    (s z : EuclideanSpace ℝ (Fin n)) : WithTop ℝ :=
  (Finset.univ.filter fun j : Fin n ↦ 0 < z j).inf fun j ↦
    if sl j = ⊥ ∨ sl j = ⊤ then (⊤ : WithTop ℝ)
    else (((s j - (sl j).toReal) / z j : ℝ) : WithTop ℝ)
/-- Step size `δ_i^+` to the first active upper bound along `-z_i` (eq:next_breakpoint). -/
noncomputable def cauchyDeltaPlus {n : ℕ} (su : Fin n → EReal)
    (s z : EuclideanSpace ℝ (Fin n)) : WithTop ℝ :=
  (Finset.univ.filter fun j : Fin n ↦ z j < 0).inf fun j ↦
    if su j = ⊥ ∨ su j = ⊤ then (⊤ : WithTop ℝ)
    else (((s j - (su j).toReal) / z j : ℝ) : WithTop ℝ)
/-- Next breakpoint step `δ_i = min(δ_i^-, δ_i^+)` (eq:next_breakpoint). -/
noncomputable def cauchyDelta {n : ℕ} (sl su : Fin n → EReal)
    (s z : EuclideanSpace ℝ (Fin n)) : WithTop ℝ :=
  min (cauchyDeltaMinus sl s z) (cauchyDeltaPlus su s z)
theorem cauchyDelta_nonneg {n : ℕ} {sl su : Fin n → EReal} {s z : EuclideanSpace ℝ (Fin n)}
    (hs : ∀ j : Fin n, sl j ≤ (s j : EReal) ∧ (s j : EReal) ≤ su j) :
    (0 : WithTop ℝ) ≤ cauchyDelta sl su s z := by
  refine le_min (Finset.le_inf fun j hj ↦ ?_) (Finset.le_inf fun j hj ↦ ?_)
  · split_ifs with h; · exact le_top
    · push Not at h; exact WithTop.coe_le_coe.mpr (div_nonneg (sub_nonneg.mpr
        (EReal.coe_le_coe_iff.mp ((EReal.coe_toReal h.2 h.1).symm ▸ (hs j).1)))
        (Finset.mem_filter.mp hj).2.le)
  · split_ifs with h; · exact le_top
    · push Not at h; exact WithTop.coe_le_coe.mpr (div_nonneg_of_nonpos (sub_nonpos.mpr
        (EReal.coe_le_coe_iff.mp ((EReal.coe_toReal h.2 h.1).symm ▸ (hs j).2)))
        (Finset.mem_filter.mp hj).2.le)
/-- Feasibility of `s - Δt • z` along the ray up to `cauchyDelta`. -/
theorem step_bounds_of_le_cauchyDelta {n : ℕ} {sl su : Fin n → EReal}
    {s z : EuclideanSpace ℝ (Fin n)} (hs : ∀ j, sl j ≤ (s j : EReal) ∧ (s j : EReal) ≤ su j)
    {Δt : ℝ} (h0 : 0 ≤ Δt) (hΔt : (Δt : WithTop ℝ) ≤ cauchyDelta sl su s z) :
    ∀ j : Fin n, sl j ≤ ((s - Δt • z) j : EReal) ∧ ((s - Δt • z) j : EReal) ≤ su j := by
  intro j; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rcases lt_trichotomy (z j) 0 with hneg | hzero | hpos
  · refine ⟨(hs j).1.trans (EReal.coe_le_coe_iff.mpr (by nlinarith)), ?_⟩
    by_cases htop : su j = ⊤; · simp [htop]
    have hnb : su j ≠ ⊥ := fun hb ↦ not_le_of_gt (EReal.bot_lt_coe (s j)) (hb ▸ (hs j).2)
    have hinf := (hΔt.trans (min_le_right _ _)).trans
      (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩))
    simp only [hnb, htop, or_self, ↓reduceIte, WithTop.coe_le_coe, le_div_iff_of_neg hneg] at hinf
    rw [← EReal.coe_toReal htop hnb, EReal.coe_le_coe_iff]; linarith
  · simp [hzero, hs j]
  · refine ⟨?_, (EReal.coe_le_coe_iff.mpr (by nlinarith)).trans (hs j).2⟩
    by_cases hbot : sl j = ⊥; · simp [hbot]
    have hnt : sl j ≠ ⊤ := fun ht ↦ not_le_of_gt (EReal.coe_lt_top (s j)) (ht ▸ (hs j).1)
    have hinf := (hΔt.trans (min_le_left _ _)).trans
      (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
    simp only [hbot, hnt, or_self, ↓reduceIte, WithTop.coe_le_coe, le_div_iff₀ hpos] at hinf
    rw [← EReal.coe_toReal hnt hbot, EReal.coe_le_coe_iff]; linarith

/-- State of Algorithm 4 (`algo:cauchy_point`) for piecewise-quadratic Cauchy search. -/
structure CauchyState (n : ℕ) where
  /-- Accumulated path parameter `t_i`. -/
  t : ℝ
  /-- Current piecewise-linear Cauchy path step `s_i`. -/
  s : EuclideanSpace ℝ (Fin n)
  /-- Current projected gradient direction `z_i = P̃_i g_k`. -/
  z : EuclideanSpace ℝ (Fin n)
  /-- Active bound set `𝒜_i` at `s_i`. -/
  act : Finset (Fin n)
  /-- Interval counter `i`. -/
  iter : ℕ
  /-- Termination flag indicating whether a Cauchy point has been found. -/
  found : Bool
/-- Initialization of Algorithm 4 (`algo:cauchy_point`, lines 1--3). -/
noncomputable def cauchyInit {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (sl su : Fin n → EReal) : CauchyState n :=
  let act₀ := activeBounds sl su 0
  { t := 0, s := 0, act := act₀, z := tangentActProj A act₀ g, iter := 0, found := false }
/-- Single interval iteration of Algorithm 4 (`algo:cauchy_point`, lines 4--22). -/
noncomputable def cauchyStepAlgo4 {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n))
    (sl su : Fin n → EReal) (st : CauchyState n) : CauchyState n :=
  if st.found then st else
    let ψ' := cauchySlope g H st.s st.z; let ψ'' := cauchyCurvature H st.z; let i' := st.iter + 1
    if 0 < ψ' ∨ (ψ' = 0 ∧ 0 < ψ'') then { st with iter := i', found := true }
    else match cauchyDelta sl su st.s st.z with
      | ⊤ => if ψ' < 0 ∧ 0 < ψ'' then { st with
          t := st.t + (-ψ' / ψ''), s := st.s - (-ψ' / ψ'') • st.z, iter := i', found := true }
        else { st with iter := i', found := true }
      | (δr : ℝ) => if ψ' < 0 ∧ 0 < ψ'' ∧ (-ψ' / ψ'') < δr then { st with
          t := st.t + (-ψ' / ψ''), s := st.s - (-ψ' / ψ'') • st.z, iter := i', found := true }
        else
          let sNext := st.s - δr • st.z; let actNext := activeBounds sl su sNext
          { t := st.t + δr, s := sNext, act := actNext, z := tangentActProj A actNext g,
            iter := i', found := decide (actNext.card = n - m) }
/-- Full Cauchy step computation running Algorithm 4 up to `n - m + 1` steps. -/
noncomputable def cauchyPointAlgo4 {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n))
    (sl su : Fin n → EReal) : EuclideanSpace ℝ (Fin n) :=
  (Nat.iterate (cauchyStepAlgo4 A H g sl su) (n - m + 1) (cauchyInit A g sl su)).s
private lemma cauchy_interior_min_le {n : ℕ} (g : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (s z : EuclideanSpace ℝ (Fin n))
    (h1 : cauchySlope g H s z < 0) (h2 : 0 < cauchyCurvature H z) :
    stepQuadModel g H (s - (-cauchySlope g H s z / cauchyCurvature H z) • z) ≤
      stepQuadModel g H s := by
  rw [stepQuadModel_cauchyRay_eq g hH, show cauchySlope g H s z + (1 / 2 : ℝ) *
      (-cauchySlope g H s z / cauchyCurvature H z) * cauchyCurvature H z =
      (1 / 2 : ℝ) * cauchySlope g H s z by field_simp [h2.ne']; ring]
  nlinarith [div_pos (neg_pos.mpr h1) h2]
/-- Every step of `cauchyStepAlgo4` decreases (non-strictly) the step quadratic model `q(s)`. -/
theorem cauchyStepAlgo4_stepQuadModel_le {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (g : EuclideanSpace ℝ (Fin n))
    (sl su : Fin n → EReal) {st : CauchyState n}
    (hs : ∀ j : Fin n, sl j ≤ (st.s j : EReal) ∧ (st.s j : EReal) ≤ su j) :
    stepQuadModel g H (cauchyStepAlgo4 A H g sl su st).s ≤ stepQuadModel g H st.s := by
  dsimp only [cauchyStepAlgo4]; by_cases hf : st.found; · simp [hf]
  by_cases hstop : 0 < cauchySlope g H st.s st.z ∨
      (cauchySlope g H st.s st.z = 0 ∧ 0 < cauchyCurvature H st.z)
  · simp [hf, hstop]
  simp only [hf, Bool.false_eq_true, ↓reduceIte, hstop]
  rcases hδ : cauchyDelta sl su st.s st.z with _ | δr
  · dsimp only; split_ifs with hmin
    · exact cauchy_interior_min_le g hH st.s st.z hmin.1 hmin.2
    · exact le_rfl
  · dsimp only; have hle := cauchyDelta_nonneg (z := st.z) hs; rw [hδ] at hle
    have hδ0 : 0 ≤ δr := WithTop.coe_le_coe.mp hle
    split_ifs with hmin
    · exact cauchy_interior_min_le g hH st.s st.z hmin.1 hmin.2.1
    · rw [stepQuadModel_cauchyRay_eq g hH]; push Not at hstop hmin
      have hterm : cauchySlope g H st.s st.z +
          (1 / 2 : ℝ) * δr * cauchyCurvature H st.z ≤ 0 := by
        rcases lt_or_eq_of_le hstop.1 with hlt | heq
        · rcases le_or_gt (cauchyCurvature H st.z) 0 with hc | hc
          · nlinarith
          · have := (le_div_iff₀ hc).mp (hmin hlt hc); linarith
        · nlinarith [hstop.2 heq]
      nlinarith

/-! ### Structured Hessian Approximation and Case 1 Erratum -/

section
variable {n nR nC : ℕ} (J : Matrix (Fin nR) (Fin n) ℝ) (C : Matrix (Fin nC) (Fin n) ℝ)
/-- Gauss--Newton matrix `B^{GN}_k = J_k^\top J_k + \mu C_k^\top C_k` (eq:hessian_gn_approx). -/
@[expose] def gaussNewtonMatrix (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ := Jᵀ * J + μ • (Cᵀ * C)
lemma gaussNewtonMatrix_def (μ : ℝ) :
    gaussNewtonMatrix J C μ = Jᵀ * J + μ • (Cᵀ * C) := rfl
lemma isSymm_gaussNewtonMatrix (μ : ℝ) : (gaussNewtonMatrix J C μ).IsSymm := by
  simp [gaussNewtonMatrix, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul]
lemma dotProduct_gaussNewtonMatrix_mulVec (μ : ℝ) (d : Fin n → ℝ) :
    d ⬝ᵥ (gaussNewtonMatrix J C μ) *ᵥ d =
      (J *ᵥ d) ⬝ᵥ (J *ᵥ d) + μ * ((C *ᵥ d) ⬝ᵥ (C *ᵥ d)) := by
  simp only [gaussNewtonMatrix, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
/-- For `μ ≥ 0`, `gaussNewtonMatrix J C μ` is positive semidefinite (Section 2.4). -/
theorem posSemidef_gaussNewtonMatrix {μ : ℝ} (hμ : 0 ≤ μ) :
    (gaussNewtonMatrix J C μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext i j; simpa using congrFun (congrFun (isSymm_gaussNewtonMatrix J C μ) i) j) fun d ↦ ?_
  rw [star_trivial, dotProduct_gaussNewtonMatrix_mulVec]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (mul_nonneg hμ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
/-- For `μ > 0`, `gaussNewtonMatrix J C μ` is positive definite iff `ker J ∩ ker C = {0}`. -/
theorem posDef_gaussNewtonMatrix_iff {μ : ℝ} (hμ : 0 < μ) :
    (gaussNewtonMatrix J C μ).PosDef ↔ ∀ d : Fin n → ℝ, J *ᵥ d = 0 → C *ᵥ d = 0 → d = 0 := by
  have hpsd := posSemidef_gaussNewtonMatrix J C hμ.le; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ d hJd hCd ↦ ?_, fun hker ↦ ⟨hpsd.isHermitian, fun d hd ↦ ?_⟩⟩
  · by_contra hd0; have hlt := hpos hd0
    rw [star_trivial, dotProduct_gaussNewtonMatrix_mulVec, hJd, hCd] at hlt; simp at hlt
  · rw [star_trivial, dotProduct_gaussNewtonMatrix_mulVec]
    have hJnn : 0 ≤ (J *ᵥ d) ⬝ᵥ (J *ᵥ d) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hCnn : 0 ≤ (C *ᵥ d) ⬝ᵥ (C *ᵥ d) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    refine lt_of_le_of_ne (add_nonneg hJnn (mul_nonneg hμ.le hCnn)) fun heq ↦ ?_
    exact hd (hker d (dotProduct_self_eq_zero.mp (by nlinarith))
      (dotProduct_self_eq_zero.mp (by nlinarith)))
end

/-- Structured secant vector `\tilde{y}_k` (eq:structured_secant_eq). -/
@[expose] noncomputable def structuredSecantY {n nR nC : ℕ}
    (J₀ J₁ : Matrix (Fin nR) (Fin n) ℝ) (r₁ : EuclideanSpace ℝ (Fin nR))
    (C₀ C₁ : Matrix (Fin nC) (Fin n) ℝ) (lamBar₁ : EuclideanSpace ℝ (Fin nC)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((J₁ - J₀)ᵀ *ᵥ r₁.ofLp + (C₁ - C₀)ᵀ *ᵥ lamBar₁.ofLp)
lemma structuredSecantY_def {n nR nC : ℕ} (J₀ J₁ : Matrix (Fin nR) (Fin n) ℝ)
    (r₁ : EuclideanSpace ℝ (Fin nR)) (C₀ C₁ : Matrix (Fin nC) (Fin n) ℝ)
    (lamBar₁ : EuclideanSpace ℝ (Fin nC)) : structuredSecantY J₀ J₁ r₁ C₀ C₁ lamBar₁ =
    WithLp.toLp 2 ((J₁ - J₀)ᵀ *ᵥ r₁.ofLp + (C₁ - C₀)ᵀ *ᵥ lamBar₁.ofLp) := rfl
/-- Symmetric rank-one (SR1) second-order matrix update (eq:structured_sr1_update). -/
noncomputable def sr1Update {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (s yTilde : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let u := yTilde - B.toEuclideanLin s; let denom := ⟪u, s⟫_ℝ
  if denom = 0 then B else B + denom⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp
/-- SR1 safeguard `|⟪yTilde - B s, s⟫| ≥ κ_sds ‖s‖ ‖yTilde - B s‖`
(eq:structured_sr1_safeguard). -/
def sr1Safeguard {n : ℕ} (κsds : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (s yTilde : EuclideanSpace ℝ (Fin n)) : Prop :=
  κsds * ‖s‖ * ‖yTilde - B.toEuclideanLin s‖ ≤ |⟪yTilde - B.toEuclideanLin s, s⟫_ℝ|
theorem isSymm_sr1Update {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (s yTilde : EuclideanSpace ℝ (Fin n)) : (sr1Update B s yTilde).IsSymm := by
  dsimp only [sr1Update]; split_ifs
  · exact hB
  · ext i j; have hij : B j i = B i j := congrFun (congrFun hB i) j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]; rw [hij]; ring
theorem sr1Update_mulVec_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {s yTilde : EuclideanSpace ℝ (Fin n)} (hden : ⟪yTilde - B.toEuclideanLin s, s⟫_ℝ ≠ 0) :
    (sr1Update B s yTilde).toEuclideanLin s = yTilde := by
  set u := yTilde - B.toEuclideanLin s
  have hif : sr1Update B s yTilde = B + (⟪u, s⟫_ℝ)⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp := by
    dsimp only [sr1Update]; split_ifs with h0
    · exact absurd h0 hden
    · rfl
  have hvec : (Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin s = ⟪u, s⟫_ℝ • u := by
    rw [← show u.ofLp ⬝ᵥ s.ofLp = ⟪u, s⟫_ℝ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
    ext i; simp [Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
  rw [hif, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hvec, smul_smul,
    inv_mul_cancel₀ hden, one_smul]; exact add_sub_cancel _ _
theorem sr1Safeguard_denom_ne_zero {n : ℕ} {κsds : ℝ} (hκ : 0 < κsds)
    (B : Matrix (Fin n) (Fin n) ℝ) {s yTilde : EuclideanSpace ℝ (Fin n)}
    (hs : s ≠ 0) (hu : yTilde ≠ B.toEuclideanLin s) (hsafe : sr1Safeguard κsds B s yTilde) :
    ⟪yTilde - B.toEuclideanLin s, s⟫_ℝ ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (mul_pos (mul_pos hκ (norm_pos_iff.mpr hs))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hu))) hsafe)

/-- Relative objective decrease ratio `ζ_k = (φ(x_k) - φ(x_{k+1})) / φ(x_k)`. -/
noncomputable def hybridRatio (φk φnext : ℝ) : ℝ := (φk - φnext) / φk
/-- Hybrid Hessian switching rule (eq:hybrid_update_strategy). -/
noncomputable def hybridHessian {n : ℕ} (κhyb ζk : ℝ)
    (BGNnext Bnext : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if ζk ≤ κhyb then BGNnext + Bnext else BGNnext
theorem isSymm_hybridHessian {n : ℕ} (κhyb ζk : ℝ) {BGNnext Bnext : Matrix (Fin n) (Fin n) ℝ}
    (hGN : BGNnext.IsSymm) (hB : Bnext.IsSymm) :
    (hybridHessian κhyb ζk BGNnext Bnext).IsSymm := by
  dsimp only [hybridHessian]; split_ifs; exacts [hGN.add hB, hGN]

/-- Exact algebraic difference between `y_k = g_1 - g_0` and `\tilde{y}_k`
(Case 1 erratum at Section 2.4, line 483). -/
theorem secantDiff_sub_structuredSecantY {n nR nC : ℕ}
    (J₀ J₁ : Matrix (Fin nR) (Fin n) ℝ) (r₀ r₁ : EuclideanSpace ℝ (Fin nR))
    (C₀ C₁ : Matrix (Fin nC) (Fin n) ℝ) (c₀ c₁ lam : EuclideanSpace ℝ (Fin nC)) (μ : ℝ) :
    let lamBar₀ := lam + μ • c₀; let lamBar₁ := lam + μ • c₁
    let g₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (J₀ᵀ *ᵥ r₀.ofLp + C₀ᵀ *ᵥ lamBar₀.ofLp)
    let g₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (J₁ᵀ *ᵥ r₁.ofLp + C₁ᵀ *ᵥ lamBar₁.ofLp)
    (g₁ - g₀) - structuredSecantY J₀ J₁ r₁ C₀ C₁ lamBar₁ =
      WithLp.toLp 2 (J₀ᵀ *ᵥ (r₁ - r₀).ofLp + μ • (C₀ᵀ *ᵥ (c₁ - c₀).ofLp)) := by
  ext i; simp only [structuredSecantY, PiLp.sub_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
    WithLp.ofLp_smul, transpose_sub, sub_mulVec, mulVec_sub, mulVec_add, mulVec_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- When `r` and `c` are affine along `s`, `B^{GN}_0 s + \tilde{y} = y` holds identically. -/
theorem gaussNewtonMatrix_mulVec_add_structuredSecantY_of_affine {n nR nC : ℕ}
    (J₀ J₁ : Matrix (Fin nR) (Fin n) ℝ) (r₀ r₁ : EuclideanSpace ℝ (Fin nR))
    (C₀ C₁ : Matrix (Fin nC) (Fin n) ℝ) (c₀ c₁ lam : EuclideanSpace ℝ (Fin nC))
    (μ : ℝ) (s : EuclideanSpace ℝ (Fin n))
    (hr : (r₁ - r₀).ofLp = J₀ *ᵥ s.ofLp) (hc : (c₁ - c₀).ofLp = C₀ *ᵥ s.ofLp) :
    let lamBar₀ := lam + μ • c₀; let lamBar₁ := lam + μ • c₁
    let g₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (J₀ᵀ *ᵥ r₀.ofLp + C₀ᵀ *ᵥ lamBar₀.ofLp)
    let g₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (J₁ᵀ *ᵥ r₁.ofLp + C₁ᵀ *ᵥ lamBar₁.ofLp)
    (gaussNewtonMatrix J₀ C₀ μ).toEuclideanLin s +
      structuredSecantY J₀ J₁ r₁ C₀ C₁ lamBar₁ = g₁ - g₀ := by
  have hdiff := secantDiff_sub_structuredSecantY J₀ J₁ r₀ r₁ C₀ C₁ c₀ c₁ lam μ
  dsimp only at hdiff ⊢; rw [hr, hc] at hdiff
  rw [show (gaussNewtonMatrix J₀ C₀ μ).toEuclideanLin s =
      WithLp.toLp 2 (J₀ᵀ *ᵥ (J₀ *ᵥ s.ofLp) + μ • (C₀ᵀ *ᵥ (C₀ *ᵥ s.ofLp))) by
      ext i; simp [gaussNewtonMatrix, mulVec_mulVec], ← hdiff]; abel

/-- Case 1 counterexample to `B^{GN}_k s_k + \tilde{y}_k = y_k` (Section 2.4, line 483):
on `n = 1, n_r = 1, n_c = 0`, `r(x) = x^2`, all standing assumptions hold, yet for
`x₀ = 1, x₁ = 2`, both `B^{GN}_0 s + \tilde{y} ≠ y` and `B^{GN}_1 s + \tilde{y} ≠ y`. -/
theorem line483_secant_counterexample :
    ∃ (P : CNLSProblem 1 1 0 0) (x₀ x₁ : EuclideanSpace ℝ (Fin 1))
      (J₀ J₁ : Matrix (Fin 1) (Fin 1) ℝ) (lam : EuclideanSpace ℝ (Fin 0)) (μ : ℝ),
      FunctionsC2 P.r P.c ∧ FullRowRankA P.A ∧ FeasibleLinearCons P.A P.b P.l P.u ∧
        FullRankActive P.A P.b P.l P.u ∧
        HasFDerivAt P.r J₀.toEuclideanLin.toContinuousLinearMap x₀ ∧
        HasFDerivAt P.r J₁.toEuclideanLin.toContinuousLinearMap x₁ ∧
        let φ := fun x ↦ augLagrangian P.r P.c x lam μ
        let y := gradient φ x₁ - gradient φ x₀; let s := x₁ - x₀
        let yT := structuredSecantY J₀ J₁ (P.r x₁) 0 0 (firstOrderMult P.c x₁ lam μ)
        (gaussNewtonMatrix J₀ (0 : Matrix (Fin 0) (Fin 1) ℝ) μ).toEuclideanLin s + yT ≠ y ∧
        (gaussNewtonMatrix J₁ (0 : Matrix (Fin 0) (Fin 1) ℝ) μ).toEuclideanLin s + yT ≠ y := by
  let rQ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 (fun _ ↦ (x 0) ^ 2)
  let cE : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  let P : CNLSProblem 1 1 0 0 := ⟨rQ, cE, 0, 0, fun _ ↦ ⊥, fun _ ↦ ⊤⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 2)
  let J₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 2)
  let J₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 4)
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let u1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hr_eq : rQ = fun x ↦ (p0 x ^ 2) • u1 := by ext x i; fin_cases i; simp [rQ, p0, u1]
  have hr_c2 : ContDiff ℝ 2 rQ :=
    hr_eq ▸ (ContDiff.pow (p0.contDiff (n := 2)) 2).smul_const u1
  have hact : FullRankActive P.A P.b P.l P.u := fun x _ u₁ u₂ _ ↦ by
    ext r; rcases r with i | i; · exact Fin.elim0 i
    · exact absurd i.2 (by simp [P, activeBounds_def])
  have hfd (x : EuclideanSpace ℝ (Fin 1)) (a : ℝ) (ha : a = 2 * x 0) :
      HasFDerivAt rQ (Matrix.of (fun _ _ ↦ a)).toEuclideanLin.toContinuousLinearMap x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p0 x) (p0 x) := by
      simpa using hasDerivAt_pow 2 _
    have hpow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ p0 z ^ 2) ((2 * p0 x) • p0) x :=
      HasDerivAt.comp_hasFDerivAt x h1 p0.hasFDerivAt
    refine (hr_eq ▸ hpow.smul_const u1).congr_fderiv ?_
    ext dx i; fin_cases i; simp [p0, u1, ha, mulVec, dotProduct]
  have hgrad (x : EuclideanSpace ℝ (Fin 1)) : gradient (fun z ↦ augLagrangian P.r P.c z 0 1) x =
      WithLp.toLp 2 (fun _ ↦ 2 * (x 0) ^ 3) := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 4) (2 * (x 0) ^ 3) (p0 x) := by
      convert HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_pow 4 (p0 x)) using 1; simp [p0]; ring
    have hfd_φ : HasFDerivAt (fun z ↦ augLagrangian P.r P.c z 0 1) ((2 * (x 0) ^ 3) • p0) x := by
      rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ augLagrangian P.r P.c z 0 1) =
          fun z ↦ (1 / 2 : ℝ) * (p0 z) ^ 4 by
        ext z; have hn : ‖rQ z‖ ^ 2 = (p0 z) ^ 4 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [rQ, p0, pow_succ]; ring
        simp [P, cE, hn]]
      exact HasDerivAt.comp_hasFDerivAt x
        (h₂ := fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 4) hd p0.hasFDerivAt
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hfd_φ.congr_fderiv ?_))
    ext dx; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      p0, dotProduct]; ring
  have hne (a : ℝ) (ha : a = 2 ∨ a = 4) :
      (gaussNewtonMatrix (Matrix.of (fun (_ _ : Fin 1) ↦ a))
          (0 : Matrix (Fin 0) (Fin 1) ℝ) 1).toEuclideanLin (x₁ - x₀) +
          structuredSecantY J₀ J₁ (P.r x₁) 0 0 (firstOrderMult P.c x₁ 0 1) ≠
        gradient (fun x ↦ augLagrangian P.r P.c x 0 1) x₁ -
          gradient (fun x ↦ augLagrangian P.r P.c x 0 1) x₀ := by
    intro heq; have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    simp only [hgrad x₀, hgrad x₁, structuredSecantY, gaussNewtonMatrix, firstOrderMult_apply,
      Matrix.transpose_zero, Matrix.zero_mul, smul_zero, add_zero, cE, P, rQ,
      Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
      mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_one, x₀, x₁, J₀, J₁] at h0
    rcases ha with rfl | rfl <;> norm_num at h0
  refine ⟨P, x₀, x₁, J₀, J₁, 0, 1, ⟨hr_c2, contDiff_const⟩,
    (fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i), ⟨0, by simp [P, mem_linearPolyhedron_iff]⟩,
    hact, hfd x₀ 2 (by simp [x₀]), hfd x₁ 4 (by simp [x₁]; norm_num),
    hne 2 (Or.inl rfl), hne 4 (Or.inr rfl)⟩

end Papers.arxiv_2607_11239
