module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Siqi Na, "Differentiable
   Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks",
   arXiv:2606.22301 (v1), https://arxiv.org/abs/2606.22301v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2606_22301.ConditionalMI
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Conditional-MI Objectives, Projected Gradient Optimization, and Rate Regions

Formalization of Section IV (`sec:objectives`, equations `(9)`--`(14)`, Remark 4 `rem:p2p`,
including `kkt_complementary_slackness`), Section V-A Footnote 2, and Appendix A
(`app:rate_region_examples`, equations `(15)`--`(17)`, Example 1 `ex:mac`) of Wadayama and Na
(`arXiv:2606.22301v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22301

open scoped Matrix ComplexOrder Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### Section IV-A & IV-B: Conditional-MI Objectives and Constraints -/
section CmiObjectives
variable {P : Type*} {M K : ℕ} {d : Fin M → ℕ} {N : ℕ} {α β γ : Fin N → Type*}
  [∀ n, Fintype (α n)] [∀ n, Fintype (β n)] [∀ n, Fintype (γ n)]
  [∀ n, DecidableEq (α n)] [∀ n, DecidableEq (β n)] [∀ n, DecidableEq (γ n)]
/-- General scalar conditional-MI objective `U(η) = Φ(I_1(η), ..., I_N(η))` (`(9)`). -/
noncomputable def cmiObjective (G : P → LinearGaussianDAG M K d) (eA : ∀ n, α n → Fin M)
    (eB : ∀ n, β n → Fin M) (eC : ∀ n, γ n → Fin M) (Φ : (Fin N → ℝ) → ℝ) (η : P) : ℝ :=
  Φ (fun n => (G η).condMutualInfo (eA n) (eB n) (eC n))
@[simp] theorem cmiObjective_apply (G : P → LinearGaussianDAG M K d) (eA : ∀ n, α n → Fin M)
    (eB : ∀ n, β n → Fin M) (eC : ∀ n, γ n → Fin M) (Φ : (Fin N → ℝ) → ℝ) (η : P) :
    cmiObjective G eA eB eC Φ η = Φ (fun n => (G η).condMutualInfo (eA n) (eB n) (eC n)) := (rfl)
theorem differentiableAt_cmiObjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → LinearGaussianDAG M K d} {eA : ∀ n, α n → Fin M} {eB : ∀ n, β n → Fin M}
    {eC : ∀ n, γ n → Fin M} {Φ : (Fin N → ℝ) → ℝ} {η : E}
    (hΦ : DifferentiableAt ℝ Φ (fun n => (G η).condMutualInfo (eA n) (eB n) (eC n)))
    (hI : ∀ n, DifferentiableAt ℝ (fun θ => (G θ).condMutualInfo (eA n) (eB n) (eC n)) η) :
    DifferentiableAt ℝ (cmiObjective G eA eB eC Φ) η := hΦ.comp η (differentiableAt_pi.mpr hI)
/-- Linear conditional-MI objective `U(η) = ∑ n, w_n I(V_{A_n}; V_{B_n} | V_{C_n})` (`(10)`). -/
noncomputable def linearCmiObjective (G : P → LinearGaussianDAG M K d) (eA : ∀ n, α n → Fin M)
    (eB : ∀ n, β n → Fin M) (eC : ∀ n, γ n → Fin M) (w : Fin N → ℝ) (η : P) : ℝ :=
  ∑ n : Fin N, w n * (G η).condMutualInfo (eA n) (eB n) (eC n)
@[simp] theorem linearCmiObjective_apply (G : P → LinearGaussianDAG M K d) (eA : ∀ n, α n → Fin M)
    (eB : ∀ n, β n → Fin M) (eC : ∀ n, γ n → Fin M) (w : Fin N → ℝ) (η : P) :
    linearCmiObjective G eA eB eC w η =
      ∑ n : Fin N, w n * (G η).condMutualInfo (eA n) (eB n) (eC n) := (rfl)
theorem linearCmiObjective_eq_cmiObjective (G : P → LinearGaussianDAG M K d)
    (eA : ∀ n, α n → Fin M) (eB : ∀ n, β n → Fin M) (eC : ∀ n, γ n → Fin M) (w : Fin N → ℝ)
    (η : P) : linearCmiObjective G eA eB eC w η =
      cmiObjective G eA eB eC (fun x => ∑ n : Fin N, w n * x n) η := (rfl)
/-- Regularized proportional-fairness objective `U(η) = ∑ n, log(I_n(η) + δ)` (Section IV-A). -/
noncomputable def propFairnessObjective (G : P → LinearGaussianDAG M K d) (eA : ∀ n, α n → Fin M)
    (eB : ∀ n, β n → Fin M) (eC : ∀ n, γ n → Fin M) (δ : ℝ) (η : P) : ℝ :=
  ∑ n : Fin N, Real.log ((G η).condMutualInfo (eA n) (eB n) (eC n) + δ)
@[simp] theorem propFairnessObjective_apply (G : P → LinearGaussianDAG M K d)
    (eA : ∀ n, α n → Fin M) (eB : ∀ n, β n → Fin M) (eC : ∀ n, γ n → Fin M) (δ : ℝ) (η : P) :
    propFairnessObjective G eA eB eC δ η =
      ∑ n : Fin N, Real.log ((G η).condMutualInfo (eA n) (eB n) (eC n) + δ) := (rfl)
theorem propFairnessObjective_eq_cmiObjective (G : P → LinearGaussianDAG M K d)
    (eA : ∀ n, α n → Fin M) (eB : ∀ n, β n → Fin M) (eC : ∀ n, γ n → Fin M) (δ : ℝ) (η : P) :
    propFairnessObjective G eA eB eC δ η =
      cmiObjective G eA eB eC (fun x => ∑ n : Fin N, Real.log (x n + δ)) η := (rfl)
theorem differentiableAt_propFairnessObjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → LinearGaussianDAG M K d} {eA : ∀ n, α n → Fin M} {eB : ∀ n, β n → Fin M}
    {eC : ∀ n, γ n → Fin M} {δ : ℝ} {η : E}
    (hpos : ∀ n, 0 < (G η).condMutualInfo (eA n) (eB n) (eC n) + δ)
    (hI : ∀ n, DifferentiableAt ℝ (fun θ => (G θ).condMutualInfo (eA n) (eB n) (eC n)) η) :
    DifferentiableAt ℝ (propFairnessObjective G eA eB eC δ) η :=
  DifferentiableAt.fun_sum fun n _ => ((hI n).add (differentiableAt_const δ)).log (hpos n).ne'
end CmiObjectives

section CmiConstraints
variable {P : Type*} {Nc : ℕ}
/-- Feasibility predicate `η ∈ F ∧ ∀ n, g_n(η) ≤ R_n` (Section IV-B, `(11)`). -/
def cmiConstrainedFeasible (F : Set P) (g : Fin Nc → P → ℝ) (R : Fin Nc → ℝ) (η : P) : Prop :=
  η ∈ F ∧ ∀ n : Fin Nc, g n η ≤ R n
@[simp] theorem cmiConstrainedFeasible_iff (F : Set P) (g : Fin Nc → P → ℝ) (R : Fin Nc → ℝ)
    (η : P) : cmiConstrainedFeasible F g R η ↔ η ∈ F ∧ ∀ n : Fin Nc, g n η ≤ R n := Iff.rfl
/-- Parameter-dependent Lagrangian `U_λ(η) = U(η) - ∑ n, λ_n g_n(η)` (Section IV-B, `(12)`). -/
def cmiLagrangian (U : P → ℝ) (g : Fin Nc → P → ℝ) (lam : Fin Nc → ℝ) (η : P) : ℝ :=
  U η - ∑ n : Fin Nc, lam n * g n η
@[simp] theorem cmiLagrangian_apply (U : P → ℝ) (g : Fin Nc → P → ℝ) (lam : Fin Nc → ℝ) (η : P) :
    cmiLagrangian U g lam η = U η - ∑ n : Fin Nc, lam n * g n η := (rfl)
theorem cmiLagrangian_ge_of_feasible {F : Set P} {U : P → ℝ} {g : Fin Nc → P → ℝ}
    {R lam : Fin Nc → ℝ} {η : P} (hlam : ∀ n, 0 ≤ lam n) (hfeas : cmiConstrainedFeasible F g R η) :
    U η ≤ cmiLagrangian U g lam η + ∑ n : Fin Nc, lam n * R n := by
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hfeas.2 n) (hlam n)
  rw [cmiLagrangian_apply]; linarith
/-- KKT complementary slackness (Section IV-D2, `(13)`): `λ_n > 0` forces `g_n(η) = R_n`. -/
theorem kkt_complementary_slackness {g : Fin Nc → P → ℝ} {R lam : Fin Nc → ℝ} {η : P} (n : Fin Nc)
    (hcs : lam n * (g n η - R n) = 0) (hpos : 0 < lam n) : g n η = R n := by
  linarith [(mul_eq_zero.mp hcs).resolve_left hpos.ne']
end CmiConstraints

universe u₁ u₂ u₃
/-- When `U` is linear in conditional MIs and each `g_j` is a linear combination of conditional MIs,
`U_λ` is itself a linear conditional-MI objective over `Fin N ⊕ Σ j : Fin Nc, Fin (Mc j)`. -/
theorem cmiLagrangian_linear_combo_eq {P : Type*} {M K : ℕ} {d : Fin M → ℕ} {N Nc : ℕ}
    {Mc : Fin Nc → ℕ} {α : (Fin N ⊕ Σ j : Fin Nc, Fin (Mc j)) → Type u₁}
    {β : (Fin N ⊕ Σ j : Fin Nc, Fin (Mc j)) → Type u₂}
    {γ : (Fin N ⊕ Σ j : Fin Nc, Fin (Mc j)) → Type u₃} [∀ k, Fintype (α k)]
    [∀ k, Fintype (β k)] [∀ k, Fintype (γ k)] [∀ k, DecidableEq (α k)] [∀ k, DecidableEq (β k)]
    [∀ k, DecidableEq (γ k)] (G : P → LinearGaussianDAG M K d) (eA : ∀ k, α k → Fin M)
    (eB : ∀ k, β k → Fin M) (eC : ∀ k, γ k → Fin M) (w : Fin N → ℝ)
    (wc : ∀ j : Fin Nc, Fin (Mc j) → ℝ) (lam : Fin Nc → ℝ) (η : P) :
    let eIdx := (Fintype.equivFin (Fin N ⊕ Σ j : Fin Nc, Fin (Mc j))).symm
    cmiLagrangian (linearCmiObjective (N := N) G (fun i => eA (Sum.inl i))
        (fun i => eB (Sum.inl i)) (fun i => eC (Sum.inl i)) w)
        (fun j θ => ∑ s : Fin (Mc j), wc j s * (G θ).condMutualInfo (eA (Sum.inr ⟨j, s⟩))
          (eB (Sum.inr ⟨j, s⟩)) (eC (Sum.inr ⟨j, s⟩))) lam η =
      linearCmiObjective (N := Fintype.card (Fin N ⊕ Σ j : Fin Nc, Fin (Mc j))) G
        (fun k => eA (eIdx k)) (fun k => eB (eIdx k)) (fun k => eC (eIdx k))
        (fun k => Sum.elim w (fun p : Σ j : Fin Nc, Fin (Mc j) => -(lam p.1 * wc p.1 p.2))
          (eIdx k)) η := by
  intro eIdx; let term : (Fin N ⊕ Σ j : Fin Nc, Fin (Mc j)) → ℝ := fun u => Sum.elim w
    (fun p : Σ j : Fin Nc, Fin (Mc j) => -(lam p.1 * wc p.1 p.2)) u *
      (G η).condMutualInfo (eA u) (eB u) (eC u)
  rw [linearCmiObjective_apply]; change cmiLagrangian _ _ lam η = ∑ k, term (eIdx k)
  rw [Equiv.sum_comp eIdx term, Fintype.sum_sum_type, Fintype.sum_sigma, cmiLagrangian_apply,
    linearCmiObjective_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => by simp only [term, Sum.elim_inr]; ring

/-- Single-CMI specialization of `cmiLagrangian_linear_combo_eq` (Section IV-B). -/
theorem cmiLagrangian_linear_eq {P : Type*} {M K : ℕ} {d : Fin M → ℕ} {N Nc : ℕ}
    {α : Fin (N + Nc) → Type u₁} {β : Fin (N + Nc) → Type u₂} {γ : Fin (N + Nc) → Type u₃}
    [∀ k, Fintype (α k)] [∀ k, Fintype (β k)] [∀ k, Fintype (γ k)] [∀ k, DecidableEq (α k)]
    [∀ k, DecidableEq (β k)] [∀ k, DecidableEq (γ k)] (G : P → LinearGaussianDAG M K d)
    (eA : ∀ k, α k → Fin M) (eB : ∀ k, β k → Fin M) (eC : ∀ k, γ k → Fin M) (w : Fin N → ℝ)
    (lam : Fin Nc → ℝ) (η : P) :
    cmiLagrangian (linearCmiObjective (N := N) G (fun i => eA (Fin.castAdd Nc i))
        (fun i => eB (Fin.castAdd Nc i)) (fun i => eC (Fin.castAdd Nc i)) w)
        (fun j θ => (G θ).condMutualInfo (eA (Fin.natAdd N j))
          (eB (Fin.natAdd N j)) (eC (Fin.natAdd N j))) lam η =
      linearCmiObjective (N := N + Nc) G eA eB eC (Fin.addCases w (fun j => -lam j)) η := by
  rw [cmiLagrangian_apply, linearCmiObjective_apply, linearCmiObjective_apply, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib]
  exact sub_eq_add_neg _ _

/-! ### Section IV-D: Hilbert Power-Ball Projections, PGD Stationarity, and Local KKT -/
section PowerBallProjection
/-- Euclidean power-budget ball `{x : H | ‖x‖ ^ 2 ≤ P}`. -/
def powerBall (H : Type*) [NormedAddCommGroup H] (P : ℝ) : Set H := {x | ‖x‖ ^ 2 ≤ P}
variable {H : Type*} [NormedAddCommGroup H]
@[simp] theorem mem_powerBall_iff {P : ℝ} {x : H} : x ∈ powerBall H P ↔ ‖x‖ ^ 2 ≤ P := Iff.rfl
theorem powerBall_eq_closedBall {P : ℝ} (hP : 0 ≤ P) :
    powerBall H P = Metric.closedBall (0 : H) (Real.sqrt P) := by
  ext x; simp only [mem_powerBall_iff, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun hx => (Real.le_sqrt_of_sq_le hx).trans_eq (by simp),
    fun hx => (pow_le_pow_left₀ (norm_nonneg x) hx 2).trans_eq (Real.sq_sqrt hP)⟩
variable [InnerProductSpace ℝ H]
/-- Closed-form Euclidean projection onto `powerBall H P` by uniform rescaling (`(14)`). -/
noncomputable def powerBallProj (P : ℝ) (x : H) : H :=
  if P < ‖x‖ ^ 2 then (Real.sqrt P / ‖x‖) • x else x
theorem powerBallProj_apply (P : ℝ) (x : H) :
    powerBallProj P x = if P < ‖x‖ ^ 2 then (Real.sqrt P / ‖x‖) • x else x := (rfl)
theorem powerBallProj_mem {P : ℝ} (hP : 0 ≤ P) (x : H) : powerBallProj P x ∈ powerBall H P := by
  rw [mem_powerBall_iff, powerBallProj_apply]; split_ifs with hlt
  · have hx : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 => by simp [h0, not_lt_of_ge hP] at hlt
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg P) hx.le), mul_pow, div_pow,
      Real.sq_sqrt hP, div_mul_cancel₀ _ (pow_ne_zero 2 hx.ne')]
  · exact le_of_not_gt hlt
theorem powerBallProj_of_mem {P : ℝ} {x : H} (hx : x ∈ powerBall H P) : powerBallProj P x = x :=
  ite_eq_right_iff.mpr fun h => absurd hx (not_le.mpr h)
theorem powerBallProj_variational {P : ℝ} (hP : 0 < P) (x : H) {y : H} (hy : y ∈ powerBall H P) :
    ⟪x - powerBallProj P x, y - powerBallProj P x⟫_ℝ ≤ 0 := by
  rw [powerBallProj_apply]; split_ifs with hlt
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 => by simp [h0, not_lt_of_ge hP.le] at hlt
    let r := Real.sqrt P / ‖x‖
    rw [show x - r • x = (1 - r) • x by rw [sub_smul, one_smul], real_inner_smul_left,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    refine mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ((div_le_one hnx).mpr ((Real.sqrt_lt' hnx).mpr hlt).le)) ?_
    have hrn : r * ‖x‖ ^ 2 = Real.sqrt P * ‖x‖ := by dsimp [r]; field_simp [hnx.ne']
    have hinner := (real_inner_le_norm x y).trans ((mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le hy) (norm_nonneg x)).trans_eq (mul_comm _ _))
    linarith
  · rw [sub_self, inner_zero_left]
theorem powerBallProj_eq_metricProj [CompleteSpace H] {P : ℝ} (hP : 0 < P) (x : H) :
    powerBallProj P x = Optimization.metricProj (powerBall H P) x := by
  have hball : powerBall H P = Metric.closedBall (0 : H) (Real.sqrt P) :=
    powerBall_eq_closedBall hP.le
  exact (Optimization.eq_metricProj_iff ⟨0, by simp [powerBall, hP.le]⟩
    (hball ▸ Metric.isClosed_closedBall) (hball ▸ convex_closedBall 0 (Real.sqrt P))).mpr
    ⟨powerBallProj_mem hP.le x, fun _ hy => powerBallProj_variational hP x hy⟩
end PowerBallProjection
/-- Single projected-gradient iteration `Θ^{(t+1)} = Π_F(Θ^{(t)} + α · dir)` (`(14)`). -/
def projectedGradientStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (proj : E → E) (α : ℝ) (dir : E) (Θ : E) : E := proj (Θ + α • dir)
@[simp] theorem projectedGradientStep_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (proj : E → E) (α : ℝ) (dir : E) (Θ : E) :
    projectedGradientStep proj α dir Θ = proj (Θ + α • dir) := (rfl)
theorem projectedGradientStep_powerBall_stationary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P α : ℝ} (hP : 0 < P) (hα : 0 < α) {Θ grad : H}
    (hfixed : projectedGradientStep (powerBallProj P) α grad Θ = Θ) :
    ∀ Y ∈ powerBall H P, ⟪grad, Y - Θ⟫_ℝ ≤ 0 := by
  intro Y hY; have hvar := powerBallProj_variational hP (Θ + α • grad) hY
  rw [projectedGradientStep_apply] at hfixed; rw [hfixed, add_sub_cancel_left,
    real_inner_smul_left] at hvar; exact nonpos_of_mul_nonpos_right hvar hα
section MatrixAndTotalPowerBalls
variable {p q : Type*} [Fintype p] [Fintype q]
/-- Complex Frobenius power-budget ball `{Θ : Matrix p q ℂ | ‖Θ‖^2 ≤ P}`. -/
noncomputable def frobeniusBall (P : ℝ) : Set (Matrix p q ℂ) := powerBall (Matrix p q ℂ) P
@[simp] theorem mem_frobeniusBall_iff {P : ℝ} {Θ : Matrix p q ℂ} :
    Θ ∈ frobeniusBall P ↔ ∑ i : p, ∑ j : q, Complex.normSq (Θ i j) ≤ P := by
  rw [frobeniusBall, mem_powerBall_iff, Matrix.frobenius_norm_sq_eq_sum_normSq]
/-- Euclidean projection onto the complex Frobenius power-budget ball `frobeniusBall P`. -/
noncomputable def frobeniusBallProj (P : ℝ) (Θ : Matrix p q ℂ) : Matrix p q ℂ := powerBallProj P Θ
theorem frobeniusBallProj_apply (P : ℝ) (Θ : Matrix p q ℂ) :
    frobeniusBallProj P Θ = powerBallProj P Θ := (rfl)
theorem frobeniusBallProj_mem {P : ℝ} (hP : 0 ≤ P) (Θ : Matrix p q ℂ) :
    frobeniusBallProj P Θ ∈ frobeniusBall P := powerBallProj_mem hP Θ
theorem frobeniusBallProj_of_mem {P : ℝ} {Θ : Matrix p q ℂ} (hΘ : Θ ∈ frobeniusBall P) :
    frobeniusBallProj P Θ = Θ := powerBallProj_of_mem hΘ
theorem frobeniusBallProj_variational {P : ℝ} (hP : 0 < P) (Θ : Matrix p q ℂ)
    {Y : Matrix p q ℂ} (hY : Y ∈ frobeniusBall P) :
    ⟪Θ - frobeniusBallProj P Θ, Y - frobeniusBallProj P Θ⟫_ℝ ≤ 0 :=
  powerBallProj_variational hP Θ hY
theorem frobeniusBallProj_eq_metricProj {P : ℝ} (hP : 0 < P) (Θ : Matrix p q ℂ) :
    frobeniusBallProj P Θ = Optimization.metricProj (frobeniusBall P) Θ :=
  powerBallProj_eq_metricProj hP Θ
theorem projectedGradientStep_frobeniusBall_stationary {P α : ℝ} (hP : 0 < P) (hα : 0 < α)
    {Θ grad : Matrix p q ℂ} (hfixed : projectedGradientStep (frobeniusBallProj P) α grad Θ = Θ) :
    ∀ Y ∈ frobeniusBall P, ⟪grad, Y - Θ⟫_ℝ ≤ 0 :=
  projectedGradientStep_powerBall_stationary hP hα hfixed
variable {ι : Type*} [Fintype ι] {rowDim colDim : ι → ℕ}
/-- Total-power ball `{Θ : PiLp 2 ... | ∑ k, ‖Θ k‖^2 ≤ P}` (`sec02_prelim.tex:80-83`). -/
noncomputable def totalPowerBall (rowDim colDim : ι → ℕ) (P : ℝ) :
    Set (PiLp 2 (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ)) :=
  powerBall (PiLp 2 (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ)) P
@[simp] theorem mem_totalPowerBall_iff {P : ℝ}
    {Θ : PiLp 2 (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ)} :
    Θ ∈ totalPowerBall rowDim colDim P ↔
      ∑ k : ι, ∑ i : Fin (rowDim k), ∑ j : Fin (colDim k), Complex.normSq (Θ k i j) ≤ P := by
  rw [totalPowerBall, mem_powerBall_iff, PiLp.norm_sq_eq_of_L2]
  exact iff_of_eq (congrArg (· ≤ P)
    (Finset.sum_congr rfl fun k _ => Matrix.frobenius_norm_sq_eq_sum_normSq (Θ k)))
/-- Euclidean projection onto the total-power Frobenius ball `totalPowerBall rowDim colDim P`. -/
noncomputable def totalPowerBallProj (P : ℝ)
    (Θ : PiLp 2 (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ)) :
    PiLp 2 (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ) := powerBallProj P Θ
theorem totalPowerBallProj_apply (P : ℝ)
    (Θ : PiLp 2 (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ)) :
    totalPowerBallProj P Θ = powerBallProj P Θ := (rfl)
theorem totalPowerBallProj_mem {P : ℝ} (hP : 0 ≤ P)
    (Θ : PiLp 2 (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ)) :
    totalPowerBallProj P Θ ∈ totalPowerBall rowDim colDim P := powerBallProj_mem hP Θ
theorem totalPowerBallProj_eq_metricProj {P : ℝ} (hP : 0 < P)
    (Θ : PiLp 2 (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ)) :
    totalPowerBallProj P Θ = Optimization.metricProj (totalPowerBall rowDim colDim P) Θ :=
  powerBallProj_eq_metricProj hP Θ
theorem projectedGradientStep_totalPowerBall_stationary {P α : ℝ} (hP : 0 < P) (hα : 0 < α)
    {Θ grad : PiLp 2 (fun k : ι => Matrix (Fin (rowDim k)) (Fin (colDim k)) ℂ)}
    (hfixed : projectedGradientStep (totalPowerBallProj P) α grad Θ = Θ) :
    ∀ Y ∈ totalPowerBall rowDim colDim P, ⟪grad, Y - Θ⟫_ℝ ≤ 0 :=
  projectedGradientStep_powerBall_stationary hP hα hfixed
end MatrixAndTotalPowerBalls
section LocalKKT
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- First-order local KKT stationarity for constrained maximization of `U` over `F` subject to
`g_n(η) ≤ R_n` (`n : Fin Nc`) with multipliers `λ : Fin Nc → ℝ` (Section IV-D2, `(12)-(13)`). -/
def IsLocalKKTPoint {Nc : ℕ} (F : Set E) (U : E → ℝ) (g : Fin Nc → E → ℝ)
    (R lam : Fin Nc → ℝ) (η : E) : Prop :=
  cmiConstrainedFeasible F g R η ∧ DifferentiableAt ℝ (cmiLagrangian U g lam) η ∧
    (∀ n : Fin Nc, 0 ≤ lam n) ∧ (∀ n : Fin Nc, lam n * (g n η - R n) = 0) ∧
    ∀ Y ∈ F, fderiv ℝ (cmiLagrangian U g lam) η (Y - η) ≤ 0
theorem isLocalKKTPoint_iff {Nc : ℕ} (F : Set E) (U : E → ℝ) (g : Fin Nc → E → ℝ)
    (R lam : Fin Nc → ℝ) (η : E) : IsLocalKKTPoint F U g R lam η ↔
      cmiConstrainedFeasible F g R η ∧ DifferentiableAt ℝ (cmiLagrangian U g lam) η ∧
        (∀ n : Fin Nc, 0 ≤ lam n) ∧ (∀ n : Fin Nc, lam n * (g n η - R n) = 0) ∧
        ∀ Y ∈ F, fderiv ℝ (cmiLagrangian U g lam) η (Y - η) ≤ 0 := Iff.rfl
/-- Projected-gradient fixed-point stationarity implies `IsLocalKKTPoint` for scaled dual
derivative `c • toDual grad` (`c > 0`, e.g. `c = 2` for Wirtinger gradients). -/
theorem isLocalKKTPoint_of_projected_stationary_scaled [CompleteSpace E] {Nc : ℕ} {F : Set E}
    (hclosed : IsClosed F) (hconv : Convex ℝ F) {U : E → ℝ} {g : Fin Nc → E → ℝ}
    {R lam : Fin Nc → ℝ} {η grad : E} {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (hη_mem : η ∈ F)
    (hfeas : ∀ n, g n η ≤ R n) (hlam : ∀ n, 0 ≤ lam n) (hcs : ∀ n, lam n * (g n η - R n) = 0)
    (hf : HasFDerivAt (cmiLagrangian U g lam) (c • (InnerProductSpace.toDual ℝ E) grad) η)
    (hfixed : Optimization.metricProj F (η + α • grad) = η) : IsLocalKKTPoint F U g R lam η := by
  refine ⟨⟨hη_mem, hfeas⟩, hf.differentiableAt, hlam, hcs, fun Y hY => ?_⟩
  have h12 : Optimization.metricProj F (η - -(α • grad)) = η ↔
      ∀ y ∈ F, 0 ≤ ⟪-(α • grad), y - η⟫_ℝ :=
    (Optimization.criticality_tfae hclosed hconv hη_mem (-(α • grad))).out 1 2
  have h2 := h12.mp (by simpa [sub_neg_eq_add] using hfixed) Y hY
  rw [inner_neg_left, real_inner_smul_left, neg_nonneg] at h2
  rw [hf.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  exact mul_nonpos_of_nonneg_of_nonpos hc.le (nonpos_of_mul_nonpos_right h2 hα)
/-- Projected-gradient fixed-point stationarity implies `IsLocalKKTPoint` (Section IV-D2). -/
theorem isLocalKKTPoint_of_projected_stationary [CompleteSpace E] {Nc : ℕ} {F : Set E}
    (hclosed : IsClosed F) (hconv : Convex ℝ F) {U : E → ℝ} {g : Fin Nc → E → ℝ}
    {R lam : Fin Nc → ℝ} {η grad : E} {α : ℝ} (hα : 0 < α) (hη_mem : η ∈ F)
    (hfeas : ∀ n, g n η ≤ R n) (hlam : ∀ n, 0 ≤ lam n) (hcs : ∀ n, lam n * (g n η - R n) = 0)
    (hf : HasFDerivAt (cmiLagrangian U g lam) ((InnerProductSpace.toDual ℝ E) grad) η)
    (hfixed : Optimization.metricProj F (η + α • grad) = η) : IsLocalKKTPoint F U g R lam η :=
  isLocalKKTPoint_of_projected_stationary_scaled hclosed hconv hα one_pos hη_mem hfeas hlam hcs
    (by rwa [one_smul]) hfixed
end LocalKKT
private lemma metricProj_powerBall_boundary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : ℝ} (hP : 0 < P) {η : H} (hη : ‖η‖ ^ 2 = P) :
    Optimization.metricProj (powerBall H P) (η + (1 : ℝ) • η) = η := by
  rw [← powerBallProj_eq_metricProj hP, powerBallProj_apply, one_smul, ← two_smul ℝ η]
  have hnorm_η : ‖η‖ = Real.sqrt P := by rw [← Real.sqrt_sq (norm_nonneg η), hη]
  have hnorm2 : ‖(2 : ℝ) • η‖ = 2 * Real.sqrt P := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_η]
  have hlt : P < ‖(2 : ℝ) • η‖ ^ 2 := by rw [hnorm2, mul_pow, Real.sq_sqrt hP.le]; linarith
  rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), hnorm2]
  have hsq : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  rw [show Real.sqrt P / (2 * Real.sqrt P) = (1 / 2 : ℝ) by field_simp [hsq], smul_smul]
  norm_num
private lemma isLocalKKTPoint_powerBall_normSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Nc : ℕ} {P : ℝ} (hP : 0 < P)
    {U : E → ℝ} {g : Fin Nc → E → ℝ} {R lam : Fin Nc → ℝ} {η : E}
    (hη : ‖η‖ ^ 2 = P) (hfeas : ∀ n, g n η ≤ R n) (hlam : ∀ n, 0 ≤ lam n)
    (hcs : ∀ n, lam n * (g n η - R n) = 0) (hlag : cmiLagrangian U g lam = fun x => ‖x‖ ^ 2) :
    IsLocalKKTPoint (powerBall E P) U g R lam η := by
  have hball : powerBall E P = Metric.closedBall (0 : E) (Real.sqrt P) :=
    powerBall_eq_closedBall hP.le
  refine isLocalKKTPoint_of_projected_stationary_scaled (hball ▸ Metric.isClosed_closedBall)
    (hball ▸ convex_closedBall 0 (Real.sqrt P)) (α := 1) (c := 2) one_pos (by norm_num)
    (mem_powerBall_iff.mpr hη.le) hfeas hlam hcs ?_ (metricProj_powerBall_boundary hP hη)
  rw [hlag]
  exact (hasFDerivAt_id (𝕜 := ℝ) η).norm_sq.congr_fderiv
    (ContinuousLinearMap.ext fun _ => by simp [two_smul])
/-- Non-degenerate active-multiplier KKT witness on `Matrix (Fin 2) (Fin 2) ℂ` over
`frobeniusBall 2` at `η = 1 ≠ 0`, with `lam 0 = 2 > 0` and tight constraint `g 0 η = R 0 = 1`. -/
theorem isLocalKKTPoint_frobeniusBall_active_witness :
    let F : Set (Matrix (Fin 2) (Fin 2) ℂ) := frobeniusBall 2
    let U : Matrix (Fin 2) (Fin 2) ℂ → ℝ :=
      fun Θ => ‖Θ‖ ^ 2 + 2 * ∑ j : Fin 2, Complex.normSq (Θ 0 j)
    let g : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ → ℝ :=
      fun _ Θ => ∑ j : Fin 2, Complex.normSq (Θ 0 j)
    let R : Fin 1 → ℝ := fun _ => 1
    let lam : Fin 1 → ℝ := fun _ => 2
    let η : Matrix (Fin 2) (Fin 2) ℂ := 1
    η ≠ 0 ∧ ‖η‖ ^ 2 = 2 ∧ 0 < lam 0 ∧ g 0 η = R 0 ∧ IsLocalKKTPoint F U g R lam η := by
  intro F U g R lam η
  have hne : η ≠ 0 := fun h => by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp only [η, Matrix.one_apply_eq, Matrix.zero_apply, one_ne_zero] at h00
  have hnorm_sq : ‖η‖ ^ 2 = 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [η, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero,
      Complex.normSq_one, Complex.normSq_zero, add_zero, zero_add]
    norm_num
  have hlam_pos : 0 < lam 0 := by norm_num [lam]
  have hg_tight : g 0 η = R 0 := by
    simp only [g, R, η, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, not_false_eq_true, Complex.normSq_one, Complex.normSq_zero, add_zero]
  have hlag_eq : cmiLagrangian U g lam = fun Θ => ‖Θ‖ ^ 2 := by
    funext Θ; simp only [cmiLagrangian_apply, Fin.sum_univ_one]; dsimp [U, g, lam]; ring
  have hkkt : IsLocalKKTPoint F U g R lam η :=
    isLocalKKTPoint_powerBall_normSq (by norm_num) hnorm_sq
      (fun n => by obtain rfl : n = 0 := Fin.eq_zero n; exact hg_tight.le)
      (fun _ => by norm_num [lam])
      (fun n => by obtain rfl : n = 0 := Fin.eq_zero n; rw [hg_tight, sub_self, mul_zero])
      hlag_eq
  exact ⟨hne, hnorm_sq, hlam_pos, hg_tight, hkkt⟩
/-- Point-to-point (`K = 1`) specialization: `I(V_X; V_Y) = log det Σ_{X,X} - log det Σ_{X|Y}`
(Section IV-D, Remark 4 `rem:p2p`). -/
theorem p2pSingleUserRate {M : ℕ} {d : Fin M → ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : LinearGaussianDAG M 1 d) (eX : α → Fin M)
    (eY : β → Fin M) : G.condMutualInfo eX eY Empty.elim =
      logDetHPD (G.blockExtract eX eX) - logDetHPD (G.condCov eX eY) :=
  G.condMutualInfo_empty eX eY

/-! ### Appendix A: Achievable Rate Regions, Composite Sigmoid Outage, and Fading DCT -/
/-- Achievable rate region `R^{ach}(η) = {R ∈ ℝ_+^K : ∀ S ∈ S_fam, ∑_{k ∈ S} R_k ≤ f_S(η)}`
(Appendix A, `eq:rate_region`). -/
def achievableRateRegion {P : Type*} {K : ℕ} (S_fam : Finset (Finset (Fin K)))
    (f : Finset (Fin K) → P → ℝ) (η : P) : Set (Fin K → ℝ) :=
  {R | (∀ k : Fin K, 0 ≤ R k) ∧ ∀ S ∈ S_fam, ∑ k ∈ S, R k ≤ f S η}
@[simp] theorem mem_achievableRateRegion_iff {P : Type*} {K : ℕ}
    {S_fam : Finset (Finset (Fin K))} {f : Finset (Fin K) → P → ℝ} {η : P} {R : Fin K → ℝ} :
    R ∈ achievableRateRegion S_fam f η ↔
      (∀ k : Fin K, 0 ≤ R k) ∧ ∀ S ∈ S_fam, ∑ k ∈ S, R k ≤ f S η := Iff.rfl
theorem achievableRateRegion_convex {P : Type*} {K : ℕ} (S_fam : Finset (Finset (Fin K)))
    (f : Finset (Fin K) → P → ℝ) (η : P) : Convex ℝ (achievableRateRegion S_fam f η) := by
  rw [convex_iff_forall_pos]; intro R₁ hR₁ R₂ hR₂ a b ha hb hab
  refine ⟨fun k => add_nonneg (mul_nonneg ha.le (hR₁.1 k)) (mul_nonneg hb.le (hR₂.1 k)),
    fun S hS => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a * ∑ k ∈ S, R₁ k + b * ∑ k ∈ S, R₂ k ≤ a * f S η + b * f S η := add_le_add
        (mul_le_mul_of_nonneg_left (hR₁.2 S hS) ha.le)
        (mul_le_mul_of_nonneg_left (hR₂.2 S hS) hb.le)
    _ = f S η := by linear_combination f S η * hab

/-- Temperature-`τ` logistic sigmoid `σ_τ(z) = (1 + exp(-z / τ))⁻¹` (Appendix A). -/
noncomputable def tempSigmoid (τ z : ℝ) : ℝ := (1 + Real.exp (-z / τ))⁻¹
@[simp] theorem tempSigmoid_apply (τ z : ℝ) : tempSigmoid τ z = (1 + Real.exp (-z / τ))⁻¹ := (rfl)
theorem tempSigmoid_mem_Ioo (τ z : ℝ) : 0 < tempSigmoid τ z ∧ tempSigmoid τ z < 1 := by
  have hexp := Real.exp_pos (-z / τ)
  exact ⟨inv_pos.mpr (by linarith), by rw [tempSigmoid_apply, inv_lt_one_iff₀]; right; linarith⟩

/-- Composite sigmoid surrogate `ρ̂_τ(η) = 1 - ∏_{S ∈ S_fam} σ_τ(f_S(η) - ∑_{k ∈ S} R_k)`. -/
noncomputable def compositeOutageSurrogate {P : Type*} {K : ℕ} (S_fam : Finset (Finset (Fin K)))
    (f : Finset (Fin K) → P → ℝ) (R : Fin K → ℝ) (τ : ℝ) (η : P) : ℝ :=
  1 - ∏ S ∈ S_fam, tempSigmoid τ (f S η - ∑ k ∈ S, R k)
@[simp] theorem compositeOutageSurrogate_apply {P : Type*} {K : ℕ}
    (S_fam : Finset (Finset (Fin K))) (f : Finset (Fin K) → P → ℝ) (R : Fin K → ℝ) (τ : ℝ)
    (η : P) : compositeOutageSurrogate S_fam f R τ η =
      1 - ∏ S ∈ S_fam, tempSigmoid τ (f S η - ∑ k ∈ S, R k) := (rfl)
theorem differentiableAt_compositeOutageSurrogate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℕ} (S_fam : Finset (Finset (Fin K))) (f : Finset (Fin K) → E → ℝ)
    (R : Fin K → ℝ) (τ : ℝ) {η : E} (hf : ∀ S ∈ S_fam, DifferentiableAt ℝ (f S) η) :
    DifferentiableAt ℝ (compositeOutageSurrogate S_fam f R τ) η := by
  have hprod : ∀ s : Finset (Finset (Fin K)), (∀ S ∈ s, DifferentiableAt ℝ (f S) η) →
      DifferentiableAt ℝ (fun x => ∏ S ∈ s, tempSigmoid τ (f S x - ∑ k ∈ S, R k)) η := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp [differentiableAt_const]
    | @insert a s ha ih =>
      intro hs; simp_rw [Finset.prod_insert ha, tempSigmoid_apply, div_eq_mul_inv]
      refine (((differentiableAt_const 1).add (Real.differentiableAt_exp.comp η
        (((hs a (Finset.mem_insert_self a s)).sub (differentiableAt_const _)).neg.mul_const
          τ⁻¹))).inv (by dsimp; linarith [Real.exp_pos (-(f a η - ∑ k ∈ a, R k) * τ⁻¹)])).mul
        (ih fun S hS => hs S (Finset.mem_insert_of_mem hS))
  exact (differentiableAt_const 1).sub (hprod S_fam hf)
theorem compositeOutageSurrogate_mem_Ioo {P : Type*} {K : ℕ} {S_fam : Finset (Finset (Fin K))}
    (hS : S_fam.Nonempty) (f : Finset (Fin K) → P → ℝ) (R : Fin K → ℝ) (τ : ℝ) (η : P) :
    0 < compositeOutageSurrogate S_fam f R τ η ∧ compositeOutageSurrogate S_fam f R τ η < 1 := by
  rcases hS with ⟨S₀, hS₀⟩; rw [compositeOutageSurrogate_apply]
  refine ⟨sub_pos.mpr ?_, sub_lt_self 1 (Finset.prod_pos fun S _ => (tempSigmoid_mem_Ioo _ _).1)⟩
  rw [← Finset.mul_prod_erase S_fam _ hS₀]
  exact (mul_le_of_le_one_right (tempSigmoid_mem_Ioo _ _).1.le (Finset.prod_le_one₀
    (fun S _ => (tempSigmoid_mem_Ioo _ _).1.le)
    (fun S _ => (tempSigmoid_mem_Ioo _ _).2.le))).trans_lt (tempSigmoid_mem_Ioo _ _).2

theorem tendsto_compositeOutageSurrogate_zero_of_interior {P : Type*} {K : ℕ}
    (S_fam : Finset (Finset (Fin K))) (f : Finset (Fin K) → P → ℝ) (R : Fin K → ℝ) (η : P)
    (hint : ∀ S ∈ S_fam, ∑ k ∈ S, R k < f S η) : Filter.Tendsto
      (fun τ : ℝ => compositeOutageSurrogate S_fam f R τ η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  have hp : Filter.Tendsto (fun τ : ℝ => ∏ S ∈ S_fam, tempSigmoid τ (f S η - ∑ k ∈ S, R k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    (tendsto_finsetProd (a := fun _ => (1 : ℝ)) S_fam fun S hS => by
      have hdiv : Filter.Tendsto (fun τ : ℝ => -(f S η - ∑ k ∈ S, R k) / τ)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
        simp_rw [div_eq_mul_inv]; exact Filter.Tendsto.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (sub_pos.mpr (hint S hS))) tendsto_inv_nhdsGT_zero
      simpa [tempSigmoid] using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (Real.tendsto_exp_atBot.comp hdiv)).inv₀ (by norm_num)).trans_eq (by simp)
  by simpa [compositeOutageSurrogate] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
theorem tendsto_compositeOutageSurrogate_one_of_outside {P : Type*} {K : ℕ}
    (S_fam : Finset (Finset (Fin K))) (f : Finset (Fin K) → P → ℝ) (R : Fin K → ℝ) (η : P)
    (hout : ∃ S₀ ∈ S_fam, f S₀ η < ∑ k ∈ S₀, R k) : Filter.Tendsto
      (fun τ : ℝ => compositeOutageSurrogate S_fam f R τ η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  let ⟨S₀, hS₀, hlt⟩ := hout
  have hz : Filter.Tendsto (fun τ : ℝ => tempSigmoid τ (f S₀ η - ∑ k ∈ S₀, R k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hdiv : Filter.Tendsto (fun τ : ℝ => -(f S₀ η - ∑ k ∈ S₀, R k) / τ)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simp_rw [div_eq_mul_inv]
      exact Filter.Tendsto.const_mul_atTop (neg_pos.mpr (sub_neg.mpr hlt)) tendsto_inv_nhdsGT_zero
    exact tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp hdiv))
  have hp : Filter.Tendsto (fun τ : ℝ => ∏ S ∈ S_fam, tempSigmoid τ (f S η - ∑ k ∈ S, R k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => Finset.prod_nonneg fun S _ => (tempSigmoid_mem_Ioo _ _).1.le) fun τ => ?_
    rw [← Finset.mul_prod_erase S_fam _ hS₀]
    exact mul_le_of_le_one_right (tempSigmoid_mem_Ioo _ _).1.le (Finset.prod_le_one₀
      (fun S _ => (tempSigmoid_mem_Ioo _ _).1.le) (fun S _ => (tempSigmoid_mem_Ioo _ _).2.le))
  by simpa [compositeOutageSurrogate] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
/-- Expected composite sigmoid outage surrogate `E_H[ρ̂_τ(η, H)]` (`main.tex:235-239`). -/
noncomputable def fadingOutageSurrogate {P Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {K : ℕ} (S_fam : Finset (Finset (Fin K)))
    (f : Finset (Fin K) → P → Ω → ℝ) (R : Fin K → ℝ) (τ : ℝ) (η : P) : ℝ :=
  ∫ h, compositeOutageSurrogate S_fam (fun S p => f S p.1 p.2) R τ (η, h) ∂μ
@[simp] theorem fadingOutageSurrogate_apply {P Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {K : ℕ} (S_fam : Finset (Finset (Fin K)))
    (f : Finset (Fin K) → P → Ω → ℝ) (R : Fin K → ℝ) (τ : ℝ) (η : P) :
    fadingOutageSurrogate μ S_fam f R τ η =
      ∫ h, compositeOutageSurrogate S_fam (fun S p => f S p.1 p.2) R τ (η, h) ∂μ := (rfl)
/-- Dominated-convergence zero-temperature limit (`τ → 0⁺`) in fading channels:
`E_H[ρ̂_τ(η, H)] → P_H[R ∉ R^{ach}(η, H)]` when the boundary has `μ`-measure zero. -/
theorem tendsto_fadingOutageSurrogate_of_ae_zero_boundary {P Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] {K : ℕ}
    {S_fam : Finset (Finset (Fin K))} (f : Finset (Fin K) → P → Ω → ℝ) {R : Fin K → ℝ}
    (hR_nonneg : ∀ k, 0 ≤ R k) (η : P) (hmeas : ∀ S ∈ S_fam, Measurable (fun h => f S η h))
    (hae : ∀ᵐ h ∂μ, ∀ S ∈ S_fam, f S η h ≠ ∑ k ∈ S, R k) :
    Filter.Tendsto (fun τ : ℝ => fadingOutageSurrogate μ S_fam f R τ η)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (μ.real {h | R ∉ achievableRateRegion S_fam (fun S (ω : Ω) => f S η ω) h})) := by
  let outSet : Set Ω := {h | R ∉ achievableRateRegion S_fam (fun S (ω : Ω) => f S η ω) h}
  have hout_eq : outSet = ⋃ S ∈ S_fam, {h : Ω | f S η h < ∑ k ∈ S, R k} := by
    ext h; simp only [outSet, Set.mem_ofPred_eq, mem_achievableRateRegion_iff, Set.mem_iUnion,
      exists_prop, not_and, not_forall, not_le]
    exact ⟨fun hnot => hnot hR_nonneg, fun h _ => h⟩
  have hmeas_out : MeasurableSet outSet := hout_eq ▸ Finset.measurableSet_biUnion S_fam
    fun S hS => measurableSet_lt (hmeas S hS) measurable_const
  let F : ℝ → Ω → ℝ := fun τ h =>
    compositeOutageSurrogate S_fam (fun S p => f S p.1 p.2) R τ (η, h)
  have hF_meas : ∀ τ : ℝ, Measurable (F τ) := fun τ => by
    simp only [F, compositeOutageSurrogate_apply]
    exact measurable_const.sub (Finset.measurable_prod S_fam fun S hS =>
      (measurable_const.add (((hmeas S hS).sub measurable_const).neg.div_const τ).exp).inv)
  have hF_bound : ∀ τ : ℝ, ∀ h : Ω, ‖F τ h‖ ≤ (1 : ℝ) := fun τ h => by
    have h0 := Finset.prod_nonneg (s := S_fam) fun S _ =>
      (tempSigmoid_mem_Ioo τ (f S η h - ∑ k ∈ S, R k)).1.le
    have h1 := Finset.prod_le_one₀ (s := S_fam)
      (fun S _ => (tempSigmoid_mem_Ioo τ (f S η h - ∑ k ∈ S, R k)).1.le)
      (fun S _ => (tempSigmoid_mem_Ioo τ (f S η h - ∑ k ∈ S, R k)).2.le)
    simp only [F, compositeOutageSurrogate_apply]; rw [Real.norm_of_nonneg (sub_nonneg.mpr h1)]
    exact sub_le_self 1 h0
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := nhdsWithin 0 (Set.Ioi 0)) (F := F) (f := outSet.indicator 1) (fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun τ => (hF_meas τ).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ => Filter.Eventually.of_forall (hF_bound τ))
    (MeasureTheory.integrable_const (1 : ℝ)) (by
      filter_upwards [hae] with h hne
      let fAtH : Finset (Fin K) → Unit → ℝ := fun S _ => f S η h
      change Filter.Tendsto (fun τ => compositeOutageSurrogate S_fam fAtH R τ ()) _ _
      by_cases hout : ∃ S₀ ∈ S_fam, f S₀ η h < ∑ k ∈ S₀, R k
      · rw [Set.indicator_of_mem (by rw [hout_eq]; simpa using hout), Pi.one_apply]
        exact tendsto_compositeOutageSurrogate_one_of_outside S_fam fAtH R () hout
      · rw [Set.indicator_of_notMem (by rw [hout_eq]; simpa using hout)]
        exact tendsto_compositeOutageSurrogate_zero_of_interior S_fam fAtH R () fun S hS =>
          lt_of_le_of_ne (le_of_not_gt fun hlt => hout ⟨S, hS, hlt⟩) (hne S hS).symm)
  exact (MeasureTheory.integral_indicator_one (μ := μ) hmeas_out) ▸ hdct
/-! ### Example 1 (`ex:mac`) & Section V-A Footnote 2: Two-User MAC Pentagon -/
/-- Two-user MAC rate-region pentagon (`Example 1` & `Footnote 2`). -/
def macPentagon (I1 I2 I12 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ I1 ∧ p.2 ≤ I2 ∧ p.1 + p.2 ≤ I12}
@[simp] theorem mem_macPentagon_iff {I1 I2 I12 : ℝ} {p : ℝ × ℝ} : p ∈ macPentagon I1 I2 I12 ↔
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ I1 ∧ p.2 ≤ I2 ∧ p.1 + p.2 ≤ I12 := Iff.rfl
/-- Area of the two-user MAC pentagon: `I_1 I_2 - (1/2)(I_1 + I_2 - I_{12})^2` (Footnote 2). -/
theorem macPentagon_volume {I1 I2 I12 : ℝ} (h1 : 0 ≤ I1) (h2 : 0 ≤ I2) (hmax : max I1 I2 ≤ I12)
    (hsum : I12 ≤ I1 + I2) : (MeasureTheory.volume (macPentagon I1 I2 I12)).toReal =
      I1 * I2 - (1 / 2 : ℝ) * (I1 + I2 - I12) ^ 2 := by
  have h1_le := le_trans (le_max_left _ _) hmax; have h2_le := le_trans (le_max_right _ _) hmax
  have hmeas : MeasurableSet (macPentagon I1 I2 I12) := by
    rw [show macPentagon I1 I2 I12 = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | 0 ≤ p.2} ∩ {p | p.1 ≤ I1} ∩
        {p | p.2 ≤ I2} ∩ {p | p.1 + p.2 ≤ I12} by ext p; simp [macPentagon]; tauto]
    exact ((((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)).inter (measurableSet_le measurable_fst
      measurable_const)).inter (measurableSet_le measurable_snd measurable_const)).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
  have hslice : ∀ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' macPentagon I1 I2 I12) =
      (Set.Icc (0 : ℝ) I1).indicator (fun t => ENNReal.ofReal (min I2 (I12 - t))) x := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) I1
    · rw [Set.indicator_of_mem hx, show Prod.mk x ⁻¹' macPentagon I1 I2 I12 =
          Set.Icc 0 (min I2 (I12 - x)) by
        ext y; simp only [Set.mem_preimage, mem_macPentagon_iff, Set.mem_Icc, le_min_iff]
        exact ⟨fun h => ⟨h.2.1, h.2.2.2.1, by linarith [h.2.2.2.2]⟩,
          fun h => ⟨hx.1, h.1, hx.2, h.2.1, by linarith [h.2.2]⟩⟩, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' macPentagon I1 I2 I12 = ∅ by
        ext y; simp only [Set.mem_preimage, mem_macPentagon_iff, Set.mem_empty_iff_false, iff_false]
        exact fun h => hx ⟨h.1, h.2.2.1⟩, MeasureTheory.measure_empty]
  have hcont : Continuous (fun x : ℝ => min I2 (I12 - x)) :=
    continuous_const.min (continuous_const.sub continuous_id)
  have hnn : ∀ x ∈ Set.Icc (0 : ℝ) I1, 0 ≤ min I2 (I12 - x) :=
    fun _ hx => le_min h2 (by linarith [hx.2, h1_le])
  rw [show MeasureTheory.volume (macPentagon I1 I2 I12) =
        ∫⁻ x in Set.Icc (0 : ℝ) I1, ENNReal.ofReal (min I2 (I12 - x)) by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hmeas]
      simp_rw [hslice]; rw [MeasureTheory.lintegral_indicator measurableSet_Icc],
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hnn)),
    ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Icc hnn),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1]
  set c : ℝ := I12 - I2
  have hc0 : 0 ≤ c := sub_nonneg.mpr h2_le; have hc1 : c ≤ I1 := by dsimp [c]; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c I1),
    intervalIntegral.integral_congr (a := 0) (b := c) (g := fun _ => I2) fun x hx =>
      min_eq_left (by rw [Set.uIcc_of_le hc0] at hx; dsimp [c] at hx; linarith [hx.2]),
    intervalIntegral.integral_congr (a := c) (b := I1) (g := fun x => I12 - x) fun x hx =>
      min_eq_right (by rw [Set.uIcc_of_le hc1] at hx; dsimp [c] at hx; linarith [hx.1]),
    intervalIntegral.integral_sub (f := fun _ => I12) (g := fun x => x)
      (continuous_const.intervalIntegrable c I1) (continuous_id.intervalIntegrable c I1),
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    integral_id, smul_eq_mul, smul_eq_mul]; dsimp [c]; ring

private theorem blockExtract_posDef_of_relabel {M K : ℕ} {d : Fin M → ℕ} {ι κ : Type*}
    (G : LinearGaussianDAG M K d) (eA : ι → Fin M) {eB : κ → Fin M}
    (hB : (G.blockExtract eB eB).PosDef) {f : ι → κ} (hf : Function.Injective f)
    (heq : eA = eB ∘ f) : (G.blockExtract eA eA).PosDef := by
  subst heq
  exact (show G.blockExtract (eB ∘ f) (eB ∘ f) = (G.blockExtract eB eB).submatrix
      (fun u => ⟨f u.1, u.2⟩) (fun u => ⟨f u.1, u.2⟩) by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [LinearGaussianDAG.blockExtract_apply, Matrix.submatrix_apply]) ▸
    hB.submatrix fun u v huv => by
      cases u; cases v; cases hf (congrArg Sigma.fst huv); cases huv; rfl
private theorem blockExtract_posDef_elim_empty {M K : ℕ} {d : Fin M → ℕ} {ι₁ ι₂ κ : Type*}
    (G : LinearGaussianDAG M K d) (e₁ : ι₁ → Fin M) (e₂ : ι₂ → Fin M) {eB : κ → Fin M}
    (hB : (G.blockExtract eB eB).PosDef) {f₁ : ι₁ → κ} {f₂ : ι₂ → κ} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) (hdisj : ∀ a b, f₁ a ≠ f₂ b) (h1 : e₁ = eB ∘ f₁)
    (h2 : e₂ = eB ∘ f₂) : (G.blockExtract (Sum.elim e₁ (Sum.elim e₂ Empty.elim))
      (Sum.elim e₁ (Sum.elim e₂ Empty.elim))).PosDef :=
  blockExtract_posDef_of_relabel G _ hB (f := Sum.elim f₁ (Sum.elim f₂ Empty.elim))
    (fun u v h => by rcases u with a | (a | e) <;> rcases v with b | (b | e') <;>
      first | exact e.elim | exact e'.elim | exact congrArg Sum.inl (hf₁ h) |
        exact congrArg (Sum.inr ∘ Sum.inl) (hf₂ h) | exact absurd h (hdisj a b) |
        exact absurd h.symm (hdisj b a))
    (by ext (a | (a | e)); exacts [congrArg Fin.val (congrFun h1 a),
      congrArg Fin.val (congrFun h2 a), e.elim])
private theorem schurComplement_submatrix_right {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] {S_AA : Matrix m m ℂ} {S_AX : Matrix m n₁ ℂ}
    {S_XX : Matrix n₁ n₁ ℂ} {S_AX' : Matrix m n₂ ℂ} {S_XX' : Matrix n₂ n₂ ℂ}
    (e : n₁ ≃ n₂) (hXX : S_XX = S_XX'.submatrix e e) (hAX : S_AX = S_AX'.submatrix id e) :
    Matrix.schurComplement S_AA S_AX S_XX = Matrix.schurComplement S_AA S_AX' S_XX' := by
  ext u v; simp only [Matrix.schurComplement_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hXX, hAX, Matrix.inv_submatrix_equiv, Matrix.submatrix_apply, id_eq]
  congr 1; refine (Equiv.sum_comp e fun k =>
    (∑ j, S_AX' u (e j) * S_XX'⁻¹ (e j) k) * star (S_AX' v k)).trans ?_
  congr 1 with k; congr 1; exact Equiv.sum_comp e fun j => S_AX' u j * S_XX'⁻¹ j k

/-- Two-user MAC polymatroid inequalities `I_1 ≤ I_{12}`, `I_2 ≤ I_{12}`, and
`I_{12} ≤ I_1 + I_2` on a `LinearGaussianDAG` (Example 1 `ex:mac`). -/
theorem mac_polymatroid_ineqs {M K : ℕ} {d : Fin M → ℕ} {α₁ α₂ β : Type*} [Fintype α₁]
    [Fintype α₂] [Fintype β] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β]
    (G : LinearGaussianDAG M K d) (eX1 : α₁ → Fin M) (eX2 : α₂ → Fin M) (eY : β → Fin M)
    (hX1X2Y : (G.blockExtract (Sum.elim eY (Sum.elim eX1 eX2))
      (Sum.elim eY (Sum.elim eX1 eX2))).PosDef) (hindep : G.blockExtract eX1 eX2 = 0) :
    let I1 := G.condMutualInfo eX1 eY eX2; let I2 := G.condMutualInfo eX2 eY eX1
    let I12 := G.condMutualInfo (Sum.elim eX1 eX2) eY Empty.elim
    I1 ≤ I12 ∧ I2 ≤ I12 ∧ I12 ≤ I1 + I2 := by
  intro I1 I2 I12
  have h1Y2 := blockExtract_posDef_of_relabel G (Sum.elim eX1 (Sum.elim eY eX2)) hX1X2Y
    (f := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)))
    (fun u v h => by rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> cases h <;> rfl)
    (by ext (_ | (_ | _)) <;> rfl)
  have h2Y1 := blockExtract_posDef_of_relabel G (Sum.elim eX2 (Sum.elim eY eX1)) hX1X2Y
    (f := Sum.elim (Sum.inr ∘ Sum.inr) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)))
    (fun u v h => by rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> cases h <;> rfl)
    (by ext (_ | (_ | _)) <;> rfl)
  have h12Y0 := blockExtract_posDef_elim_empty G (Sum.elim eX1 eX2) eY hX1X2Y Sum.inr_injective
    Sum.inl_injective (fun _ _ h => nomatch h) rfl rfl
  have hY2 := blockExtract_posDef_elim_empty G eY eX2 hX1X2Y Sum.inl_injective
    (Sum.inr_injective.comp Sum.inr_injective) (fun _ _ h => nomatch h) rfl rfl
  have hY1 := blockExtract_posDef_elim_empty G eY eX1 hX1X2Y Sum.inl_injective
    (Sum.inr_injective.comp Sum.inl_injective) (fun _ _ h => nomatch h) rfl rfl
  have hI1_eq : I1 = logDetHPD (G.condCov eY eX2) -
      logDetHPD (G.condCov eY (Sum.elim eX1 eX2)) := by
    dsimp [I1]; rw [G.condMutualInfo_comm h1Y2, G.condMutualInfo_def]
  have hI2_eq : I2 = logDetHPD (G.condCov eY eX1) -
      logDetHPD (G.condCov eY (Sum.elim eX1 eX2)) := by
    dsimp [I2]; rw [G.condMutualInfo_comm h2Y1, G.condMutualInfo_def]
    have hdet : (G.condCov eY (Sum.elim eX2 eX1)).det = (G.condCov eY (Sum.elim eX1 eX2)).det := by
      rw [show Sum.elim eX2 eX1 = Sum.elim eX1 eX2 ∘ Equiv.sumComm α₂ α₁ by ext (_ | _) <;> rfl]
      exact (congrArg Matrix.det (G.condCov_reindex eY _ (Equiv.refl _) _)).trans
        (Matrix.det_submatrix_equiv_self _ _)
    simp only [logDetHPD_def, hdet]
  have hI12_eq : I12 = logDetHPD (G.blockExtract eY eY) -
      logDetHPD (G.condCov eY (Sum.elim eX1 eX2)) := by
    dsimp [I12]; rw [G.condMutualInfo_comm h12Y0, G.condMutualInfo_empty]
  refine ⟨by have h := G.condMutualInfo_nonneg hY2; rw [G.condMutualInfo_empty] at h; linarith,
    by have h := G.condMutualInfo_nonneg hY1; rw [G.condMutualInfo_empty] at h; linarith, ?_⟩
  let S_Y := G.blockExtract eY eY; let S_YX1 := G.blockExtract eY eX1
  let S_YX2 := G.blockExtract eY eX2; let S_X1 := G.blockExtract eX1 eX1
  let S_X1X2 := G.blockExtract eX1 eX2; let S_X2 := G.blockExtract eX2 eX2
  let M3 := Matrix.fromBlocks S_Y (Matrix.fromCols S_YX1 S_YX2)
    (Matrix.fromCols S_YX1 S_YX2)ᴴ (Matrix.fromBlocks S_X1 S_X1X2 S_X1X2ᴴ S_X2)
  let σ := LinearGaussianDAG.sigmaSumEquiv (d := d) eX1 eX2
  let e3 := (LinearGaussianDAG.sigmaSumEquiv (d := d) eY (Sum.elim eX1 eX2)).trans
    (Equiv.sumCongr (Equiv.refl _) σ)
  have hYB :
      G.blockExtract eY (Sum.elim eX1 eX2) = (Matrix.fromCols S_YX1 S_YX2).submatrix id σ := by
    ext u ⟨x | x, i⟩
    · rw [Matrix.submatrix_apply, id_eq, LinearGaussianDAG.sigmaSumEquiv_apply_inl eX1 eX2 x i,
        Matrix.fromCols_apply_inl]; dsimp [S_YX1]
      rw [LinearGaussianDAG.blockExtract_apply, LinearGaussianDAG.blockExtract_apply]; rfl
    · rw [Matrix.submatrix_apply, id_eq, LinearGaussianDAG.sigmaSumEquiv_apply_inr eX1 eX2 x i,
        Matrix.fromCols_apply_inr]; dsimp [S_YX2]
      rw [LinearGaussianDAG.blockExtract_apply, LinearGaussianDAG.blockExtract_apply]; rfl
  have hXX : G.blockExtract (Sum.elim eX1 eX2) (Sum.elim eX1 eX2) =
      (Matrix.fromBlocks S_X1 S_X1X2 S_X1X2ᴴ S_X2).submatrix σ σ := by
    have hfrom := G.blockExtract_sum_eq_fromBlocks eX1 eX2
    rw [← G.blockExtract_conjTranspose eX1 eX2] at hfrom
    simpa [σ, Equiv.symm_comp_self] using congrArg (fun M => M.submatrix σ σ) hfrom
  have hM3_pd : M3.PosDef := by
    have h1 (u) : e3.symm (Sum.inl u) = ⟨Sum.inl u.1, u.2⟩ := by
      simp [e3, Equiv.sumCongr_symm, LinearGaussianDAG.sigmaSumEquiv_symm_inl]
    have h2 (u) : e3.symm (Sum.inr (Sum.inl u)) = ⟨Sum.inr (Sum.inl u.1), u.2⟩ := by
      simp [e3, Equiv.sumCongr_symm, σ,
        LinearGaussianDAG.sigmaSumEquiv_symm_inl, LinearGaussianDAG.sigmaSumEquiv_symm_inr]
    have h3 (u) : e3.symm (Sum.inr (Sum.inr u)) = ⟨Sum.inr (Sum.inr u.1), u.2⟩ := by
      simp [e3, Equiv.sumCongr_symm, σ, LinearGaussianDAG.sigmaSumEquiv_symm_inr]
    exact (show M3 = (G.blockExtract (Sum.elim eY (Sum.elim eX1 eX2))
        (Sum.elim eY (Sum.elim eX1 eX2))).submatrix e3.symm e3.symm by
      ext (u | (u | u)) (v | (v | v)) <;> simp only [M3, S_Y, S_YX1, S_YX2, S_X1, S_X1X2, S_X2,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.submatrix_apply, Matrix.conjTranspose_apply, h1, h2, h3,
        LinearGaussianDAG.blockExtract_apply, Sum.elim_inl, Sum.elim_inr]
      · exact congrFun (congrFun (G.kBlock_conjTranspose (eY v.1) (eX1 u.1)) u.2) v.2
      · exact congrFun (congrFun (G.kBlock_conjTranspose (eY v.1) (eX2 u.1)) u.2) v.2
      · exact congrFun (congrFun (G.kBlock_conjTranspose (eX1 v.1) (eX2 u.1)) u.2) v.2) ▸
      hX1X2Y.submatrix e3.symm.injective
  have h1pd : (Matrix.fromBlocks S_Y S_YX1 S_YX1ᴴ S_X1).PosDef :=
    (show Matrix.fromBlocks S_Y S_YX1 S_YX1ᴴ S_X1 = M3.submatrix (Sum.elim Sum.inl
      (Sum.inr ∘ Sum.inl)) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) by ext (_ | _) (_ | _) <;> rfl) ▸
      hM3_pd.submatrix fun u v h => by
        rcases u with _ | _ <;> rcases v with _ | _ <;> cases h <;> rfl
  have h2pd : (Matrix.fromBlocks S_Y S_YX2 S_YX2ᴴ S_X2).PosDef :=
    (show Matrix.fromBlocks S_Y S_YX2 S_YX2ᴴ S_X2 = M3.submatrix (Sum.elim Sum.inl
      (Sum.inr ∘ Sum.inr)) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) by ext (_ | _) (_ | _) <;> rfl) ▸
      hM3_pd.submatrix fun u v h => by
        rcases u with _ | _ <;> rcases v with _ | _ <;> cases h <;> rfl
  have hYpd : S_Y.PosDef := (show S_Y = M3.submatrix Sum.inl Sum.inl by rfl) ▸
    hM3_pd.submatrix Sum.inl_injective
  have hX1pd : S_X1.PosDef := (show S_X1 = (Matrix.fromBlocks S_Y S_YX1 S_YX1ᴴ S_X1).submatrix
    Sum.inr Sum.inr by rfl) ▸ h1pd.submatrix Sum.inr_injective
  have hX2pd : S_X2.PosDef := (show S_X2 = (Matrix.fromBlocks S_Y S_YX2 S_YX2ᴴ S_X2).submatrix
    Sum.inr Sum.inr by rfl) ▸ h2pd.submatrix Sum.inr_injective
  have hkot := hM3_pd.posSemidef.det_mul_det_fromBlocks_le
  rw [← ofReal_re_det_of_posDef hYpd, ← ofReal_re_det_of_posDef hM3_pd, ← ofReal_re_det_of_posDef
    h1pd, ← ofReal_re_det_of_posDef h2pd, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hkot
  have hlog_kot : logDetHPD S_Y + logDetHPD M3 ≤ logDetHPD (Matrix.fromBlocks S_Y S_YX1 S_YX1ᴴ S_X1)
      + logDetHPD (Matrix.fromBlocks S_Y S_YX2 S_YX2ᴴ S_X2) := by
    simp only [logDetHPD_def]
    rw [← Real.log_mul (re_det_pos_of_posDef hYpd).ne' (re_det_pos_of_posDef hM3_pd).ne',
      ← Real.log_mul (re_det_pos_of_posDef h1pd).ne' (re_det_pos_of_posDef h2pd).ne']
    exact Real.log_le_log (mul_pos (re_det_pos_of_posDef hYpd) (re_det_pos_of_posDef hM3_pd))
      (by exact_mod_cast hkot)
  have hschur1 := (logDetHPD_fromBlocks₂₂ h1pd).trans
    (congrArg (logDetHPD S_X1 + logDetHPD ·) (G.condCov_eq_schurComplement eY eX1).symm)
  have hschur2 := (logDetHPD_fromBlocks₂₂ h2pd).trans
    (congrArg (logDetHPD S_X2 + logDetHPD ·) (G.condCov_eq_schurComplement eY eX2).symm)
  have hM3_schur := (logDetHPD_fromBlocks₂₂ hM3_pd).trans
    (congrArg (logDetHPD (Matrix.fromBlocks S_X1 S_X1X2 S_X1X2ᴴ S_X2) + logDetHPD ·)
      ((schurComplement_submatrix_right σ hXX hYB).symm.trans
        (G.condCov_eq_schurComplement eY (Sum.elim eX1 eX2)).symm))
  have hX1X2_indep : logDetHPD (Matrix.fromBlocks S_X1 S_X1X2 S_X1X2ᴴ S_X2) =
      logDetHPD S_X1 + logDetHPD S_X2 := by
    simp only [logDetHPD_def]; rw [show S_X1X2 = 0 from hindep, Matrix.det_fromBlocks_zero₁₂,
      ← ofReal_re_det_of_posDef hX1pd, ← ofReal_re_det_of_posDef hX2pd, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
      Real.log_mul (re_det_pos_of_posDef hX1pd).ne' (re_det_pos_of_posDef hX2pd).ne']
  linarith
end Papers.arxiv_2606_22301
