module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Trede, Charlotte Ricarda Doll, Elias
   Weber, Daniel Durstewitz, "Topological Out-of-Domain Generalization in Dynamical Systems
   Reconstruction", arXiv:2606.22969 (v1), https://arxiv.org/abs/2606.22969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2606_22969.Benchmarks
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.ODE.DysonSeries

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Nonlinear Scaling Constraints in Continuous-to-Discrete Time Mapping
Formalizes Section 4.3 (`\label{sec:nonlin_scaling}`, Theorem 2 and Corollary 2.1) and Appendix
I.5 of `arXiv:2606.22969v1`, including `discreteFlowJacobian`,
`peanoBakerTwo`, `discreteFlowJacobian_secondOrder_param_expansion`, Theorem 2, Corollary 2.1, and
the two errata counterexamples (`README.md#formalization-notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2606_22969
open Asymptotics Filter Function Matrix Set Topology WithLp
open scoped ContDiff Matrix

section InternalHelpers
private lemma smul_sq_eq {A : Type*} [Semiring A] [Algebra ℝ A] (s : ℝ) (M : A) :
    (s • M) ^ 2 = (s ^ 2) • M ^ 2 := by rw [sq, sq, sq, smul_mul_smul_comm]
private lemma taylorWithinEval_two_zero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) :
    taylorWithinEval f 2 univ 0 x = f 0 + x • deriv f 0 + (x ^ 2 / 2) • deriv (deriv f) 0 := by
  rw [taylorWithinEval_succ f 1 univ 0 x, taylorWithinEval_succ f 0 univ 0 x,
    taylor_within_zero_eval]
  simp only [iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_zero, Nat.cast_one, zero_add, mul_one, inv_one, sub_zero, pow_one,
    one_mul]; rw [show ((1 + 1 : ℝ)⁻¹ * x ^ (1 + 1)) = x ^ 2 / 2 by ring]
private lemma secondOrder_taylor_isLittleO_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) :
    (fun x : ℝ ↦ f x - (f 0 + x • deriv f 0 + (x ^ 2 / 2) • deriv (deriv f) 0)) =o[𝓝 0]
      (fun x : ℝ ↦ x ^ 2) := by
  simpa only [taylorWithinEval_two_zero_eq, sub_zero] using taylor_isLittleO_univ (x₀ := (0 : ℝ)) hf
private lemma secondOrder_taylor_isBigO_cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) :
    (fun x : ℝ ↦ f x - (f 0 + x • deriv f 0 + (x ^ 2 / 2) • deriv (deriv f) 0)) =O[𝓝 0]
      (fun x : ℝ ↦ x ^ 3) := by
  have ho3 : (fun x : ℝ ↦ f x - taylorWithinEval f 3 univ 0 x) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
    simpa only [sub_zero] using (taylor_isLittleO_univ (x₀ := (0 : ℝ)) hf).isBigO
  have hcubic : (fun x : ℝ ↦ (((2 + 1 : ℝ) * (Nat.factorial 2 : ℝ))⁻¹ * (x - 0) ^ (2 + 1)) •
      iteratedDerivWithin (2 + 1) f univ 0) =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
    refine isBigO_iff.mpr ⟨‖iteratedDerivWithin 3 f univ 0‖ / 6, Eventually.of_forall fun x ↦ ?_⟩
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; norm_num [Nat.factorial]; linarith
  refine (ho3.add hcubic).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [taylorWithinEval_succ f 2 univ 0 x, taylorWithinEval_two_zero_eq]
  simp only [Nat.cast_ofNat]; abel
private lemma isTheta_nhds_zero_of_isLittleO_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {K : E} (hK : K ≠ 0)
    (ho : (fun p : ℝ ↦ f p - (p ^ 2 / 2) • K) =o[𝓝 0] (fun p : ℝ ↦ p ^ 2)) :
    (fun p : ℝ ↦ ‖f p‖) =Θ[𝓝 0] (fun p : ℝ ↦ p ^ 2) := by
  have hc : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have hq (p : ℝ) : ‖(p ^ 2 / 2) • K‖ = (‖K‖ / 2) * p ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hev := ho.bound (show (0 : ℝ) < ‖K‖ / 4 by positivity)
  refine ⟨isBigO_iff.mpr ⟨3 * ‖K‖ / 4, ?_⟩, isBigO_iff.mpr ⟨4 / ‖K‖, ?_⟩⟩
  · filter_upwards [hev] with p hp; rw [Real.norm_of_nonneg (sq_nonneg p)] at hp ⊢; rw [norm_norm]
    linarith [hq p, norm_sub_norm_le (f p) ((p ^ 2 / 2) • K)]
  · filter_upwards [hev] with p hp; rw [Real.norm_of_nonneg (sq_nonneg p)] at hp ⊢; rw [norm_norm]
    have htri := norm_sub_norm_le ((p ^ 2 / 2) • K) (f p); rw [norm_sub_rev] at htri
    have hlow : (‖K‖ / 4) * p ^ 2 ≤ ‖f p‖ := by linarith [hq p]
    calc p ^ 2 = (4 / ‖K‖) * ((‖K‖ / 4) * p ^ 2) := by field_simp [hc.ne']
      _ ≤ (4 / ‖K‖) * ‖f p‖ := mul_le_mul_of_nonneg_left hlow (by positivity)
private lemma contDiff_succ_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {f : ℝ → E} (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1 : ℕ) (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, f s) := by
  rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
  refine ⟨intervalIntegral.differentiable_integral_of_continuous hf.continuous, by simp, ?_⟩
  rwa [funext (Continuous.deriv_integral f hf.continuous 0)]
private lemma quad_poly_norm_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₀ C₁ : E) {C₂ : E} (hC₂ : C₂ ≠ 0) {t : ℝ} (ht1 : 1 ≤ |t|)
    (htM : 2 * (‖C₀‖ + ‖C₁‖) / ‖C₂‖ ≤ |t|) :
    ‖C₂‖ / 2 * t ^ 2 ≤ ‖C₀ + t • C₁ + (t ^ 2) • C₂‖ ∧
      ‖C₀ + t • C₁ + (t ^ 2) • C₂‖ ≤ (3 * ‖C₂‖ / 2) * t ^ 2 := by
  have h2M : 2 * (‖C₀‖ + ‖C₁‖) ≤ |t| * ‖C₂‖ := (div_le_iff₀ (norm_pos_iff.mpr hC₂)).mp htM
  have hlin : ‖C₀ + t • C₁‖ ≤ (‖C₂‖ / 2) * t ^ 2 := by
    have h1 : ‖C₀ + t • C₁‖ ≤ ‖C₀‖ + |t| * ‖C₁‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le C₀ (t • C₁)
    have h3 : (‖C₀‖ + ‖C₁‖) * |t| ≤ (‖C₂‖ / 2) * |t| ^ 2 := by nlinarith
    rw [sq_abs] at h3; nlinarith [norm_nonneg C₀]
  have hq : ‖(t ^ 2) • C₂‖ = ‖C₂‖ * t ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]; ring
  have htri1 := norm_sub_norm_le ((t ^ 2) • C₂) (-(C₀ + t • C₁))
  rw [sub_neg_eq_add, norm_neg, add_comm ((t ^ 2) • C₂)] at htri1
  exact ⟨by linarith, by linarith [norm_add_le (C₀ + t • C₁) ((t ^ 2) • C₂)]⟩
private lemma norm_quad_poly_isTheta_atTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₀ C₁ : E) {C₂ : E} (hC₂ : C₂ ≠ 0) :
    (fun t : ℝ ↦ ‖C₀ + t • C₁ + (t ^ 2) • C₂‖) =Θ[atTop] (fun t : ℝ ↦ t ^ 2) := by
  have hc : 0 < ‖C₂‖ := norm_pos_iff.mpr hC₂; set T : ℝ := max 1 (2 * (‖C₀‖ + ‖C₁‖) / ‖C₂‖)
  have hbd {t : ℝ} (ht : T ≤ t) := quad_poly_norm_bounds C₀ C₁ hC₂
    (le_trans (le_max_left _ _) (le_trans ht (le_abs_self t)))
    (le_trans (le_max_right _ _) (le_trans ht (le_abs_self t)))
  refine ⟨isBigO_iff.mpr ⟨3 * ‖C₂‖ / 2, ?_⟩, isBigO_iff.mpr ⟨2 / ‖C₂‖, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop T] with t ht
    rw [norm_norm, Real.norm_of_nonneg (sq_nonneg t)]; exact (hbd ht).2
  · filter_upwards [eventually_ge_atTop T] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg t), norm_norm]
    calc t ^ 2 = (2 / ‖C₂‖) * (‖C₂‖ / 2 * t ^ 2) := by field_simp [hc.ne']
      _ ≤ (2 / ‖C₂‖) * ‖C₀ + t • C₁ + (t ^ 2) • C₂‖ :=
        mul_le_mul_of_nonneg_left (hbd ht).1 (by positivity)
private lemma norm_quad_poly_isTheta_atBot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₀ C₁ : E) {C₂ : E} (hC₂ : C₂ ≠ 0) :
    (fun t : ℝ ↦ ‖C₀ + t • C₁ + (t ^ 2) • C₂‖) =Θ[atBot] (fun t : ℝ ↦ t ^ 2) := by
  simpa only [Function.comp_def, neg_smul, smul_neg, neg_neg, neg_sq] using
    (norm_quad_poly_isTheta_atTop C₀ (-C₁) hC₂).comp_tendsto tendsto_neg_atBot_atTop
private lemma isCompact_sublevel_quad_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₀ C₁ : E) {C₂ : E} (hC₂ : C₂ ≠ 0) (ε : ℝ) :
    IsCompact {t : ℝ | ‖C₀ + t • C₁ + (t ^ 2) • C₂‖ ≤ ε} := by
  have hc : 0 < ‖C₂‖ := norm_pos_iff.mpr hC₂
  set R : ℝ := max (max 1 (2 * (‖C₀‖ + ‖C₁‖) / ‖C₂‖)) (Real.sqrt (2 * (max ε 0 + 1) / ‖C₂‖))
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_le (by fun_prop) continuous_const, (Metric.isBounded_Icc (-R) R).subset fun t ht ↦ ?_⟩
  rw [mem_Icc, ← abs_le]; by_contra! hgt
  have hlow := (quad_poly_norm_bounds C₀ C₁ hC₂
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hgt.le))
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hgt.le))).1
  have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) (abs_nonneg t)).mpr
    (lt_of_le_of_lt (le_max_right _ _) hgt)
  rw [Real.sq_sqrt (by positivity), sq_abs] at hsq; have ht_le : _ ≤ ε := ht
  linarith [(div_lt_iff₀ hc).mp hsq, le_max_left ε 0]
end InternalHelpers

/-! ### 1. Exact Discrete-Time Flow Jacobian & Chronological Peano–Baker Expansion -/

section TimeOrderedFlowJacobian
open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal
/-- Exact discrete-time flow Jacobian `𝒯 exp(∫₀^Δt J(s) ds)` as the left Dyson series (Eq. (31)). -/
def discreteFlowJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℝ → Matrix ι ι ℝ) (Δt : ℝ) : Matrix ι ι ℝ := TauCeti.dysonSeriesLeft J Δt
theorem discreteFlowJacobian_def {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℝ → Matrix ι ι ℝ)
    (Δt : ℝ) : discreteFlowJacobian J Δt = TauCeti.dysonSeriesLeft J Δt := by rfl
@[simp, grind =] theorem discreteFlowJacobian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℝ → Matrix ι ι ℝ) : discreteFlowJacobian J 0 = 1 := TauCeti.dysonSeriesLeft_zero J
/-- For a constant Jacobian `J₀`, `discreteFlowJacobian` equals `exp(Δt • J₀)`. -/
theorem discreteFlowJacobian_const {ι : Type*} [Fintype ι] [DecidableEq ι] (J₀ : Matrix ι ι ℝ)
    (Δt : ℝ) : discreteFlowJacobian (fun _ ↦ J₀) Δt = NormedSpace.exp (Δt • J₀) :=
  TauCeti.dysonSeriesLeft_const J₀ Δt
/-- Time derivative `∂_Δt discreteFlowJacobian J Δt = J(Δt) * discreteFlowJacobian J Δt`. -/
theorem hasDerivAt_discreteFlowJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ℝ → Matrix ι ι ℝ} (hJ : Continuous J) (Δt : ℝ) :
    HasDerivAt (discreteFlowJacobian J) (J Δt * discreteFlowJacobian J Δt) Δt :=
  TauCeti.hasDerivAt_dysonSeriesLeft hJ Δt
/-- Variational IVP uniqueness (`\label{appx:proof_thm2}`, Eq. (31)). -/
theorem eq_discreteFlowJacobian_of_variational_ode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J ΦJ : ℝ → Matrix ι ι ℝ} (hJ : Continuous J) (h0 : ΦJ 0 = 1)
    (hode : ∀ s : ℝ, HasDerivAt ΦJ (J s * ΦJ s) s) (Δt : ℝ) :
    ΦJ Δt = discreteFlowJacobian J Δt := by
  rw [TauCeti.eq_dysonSeriesLeft_mul hJ hode Δt, h0, mul_one, discreteFlowJacobian_def]
/-- Truncated second-order Peano–Baker integral (`\label{appx:proof_thm2}`, Eq. (32)). -/
def peanoBakerTwo {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℝ → Matrix ι ι ℝ) (Δt : ℝ) :
    Matrix ι ι ℝ :=
  1 + (∫ s in (0 : ℝ)..Δt, J s) + ∫ s₁ in (0 : ℝ)..Δt, J s₁ * ∫ s₂ in (0 : ℝ)..s₁, J s₂
theorem peanoBakerTwo_def {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℝ → Matrix ι ι ℝ) (Δt : ℝ) :
    peanoBakerTwo J Δt = 1 + (∫ s in (0 : ℝ)..Δt, J s) +
      ∫ s₁ in (0 : ℝ)..Δt, J s₁ * ∫ s₂ in (0 : ℝ)..s₁, J s₂ := by rfl
@[simp, grind =] theorem peanoBakerTwo_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℝ → Matrix ι ι ℝ) : peanoBakerTwo J 0 = 1 := by simp [peanoBakerTwo]
/-- **Chronological Peano–Baker expansion (`\label{appx:proof_thm2}`, Eqs. (32)–(34))**. -/
theorem discreteFlowJacobian_peano_baker_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ℝ → Matrix ι ι ℝ} (hJ : ContDiff ℝ 2 J) :
    ContDiff ℝ 3 (discreteFlowJacobian J) ∧ HasDerivAt (discreteFlowJacobian J) (J 0) 0 ∧
      deriv (deriv (discreteFlowJacobian J)) 0 = J 0 ^ 2 + deriv J 0 ∧
      (fun Δt : ℝ ↦ discreteFlowJacobian J Δt - peanoBakerTwo J Δt) =O[𝓝 0]
        (fun Δt : ℝ ↦ Δt ^ 3) ∧
      (fun Δt : ℝ ↦ discreteFlowJacobian J Δt -
        (1 + Δt • J 0 + (Δt ^ 2 / 2) • (J 0 ^ 2 + deriv J 0))) =O[𝓝 0] (fun Δt : ℝ ↦ Δt ^ 3) := by
  have hcd_flow : ContDiff ℝ 3 (discreteFlowJacobian J) := TauCeti.contDiff_dysonSeriesLeft hJ
  have hd1_all := hasDerivAt_discreteFlowJacobian hJ.continuous
  have hd1_zero : HasDerivAt (discreteFlowJacobian J) (J 0) 0 := by simpa using hd1_all 0
  have hJ_diff0 : DifferentiableAt ℝ J 0 := (hJ.differentiable (by decide)).differentiableAt
  have hd2_zero : deriv (deriv (discreteFlowJacobian J)) 0 = J 0 ^ 2 + deriv J 0 := by
    rw [show deriv (discreteFlowJacobian J) = fun s ↦ J s * discreteFlowJacobian J s from
      funext fun s ↦ (hd1_all s).deriv]
    have hprod := hJ_diff0.hasDerivAt.mul hd1_zero
    rw [discreteFlowJacobian_zero, mul_one, ← sq, add_comm] at hprod; exact hprod.deriv
  have htaylor_flow : (fun Δt : ℝ ↦ discreteFlowJacobian J Δt -
      (1 + Δt • J 0 + (Δt ^ 2 / 2) • (J 0 ^ 2 + deriv J 0))) =O[𝓝 0] (fun Δt : ℝ ↦ Δt ^ 3) := by
    simpa only [discreteFlowJacobian_zero, hd1_zero.deriv, hd2_zero] using
      secondOrder_taylor_isBigO_cube hcd_flow
  let I₁ (t : ℝ) : Matrix ι ι ℝ := ∫ s in (0 : ℝ)..t, J s
  have hcd_I₁ : ContDiff ℝ 3 I₁ := contDiff_succ_intervalIntegral (n := 2) hJ
  have hcd_K : ContDiff ℝ 2 (fun s₁ ↦ J s₁ * I₁ s₁) := hJ.mul (hcd_I₁.of_le (by decide))
  have hcd_pb : ContDiff ℝ 3 (peanoBakerTwo J) :=
    (contDiff_const.add hcd_I₁).add (contDiff_succ_intervalIntegral (n := 2) hcd_K)
  have hpb_d1 (t : ℝ) : HasDerivAt (peanoBakerTwo J) (J t + J t * I₁ t) t :=
    ((((hasDerivAt_const t (1 : Matrix ι ι ℝ)).add
      (hJ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).add
      (hcd_K.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hI₁_zero : I₁ 0 = 0 := by simp [I₁]
  have hpb_d2_0 : deriv (deriv (peanoBakerTwo J)) 0 = J 0 ^ 2 + deriv J 0 := by
    rw [show deriv (peanoBakerTwo J) = fun t ↦ J t + J t * I₁ t from
      funext fun t ↦ (hpb_d1 t).deriv]
    have hsum : HasDerivAt (fun t ↦ J t + J t * I₁ t)
        (deriv J 0 + (deriv J 0 * I₁ 0 + J 0 * J 0)) 0 :=
      (hJ_diff0.hasDerivAt.add (hJ_diff0.hasDerivAt.mul
        (hJ.continuous.integral_hasStrictDerivAt 0 0).hasDerivAt)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hI₁_zero, mul_zero, zero_add, ← sq, add_comm] at hsum; exact hsum.deriv
  have htaylor_pb : (fun Δt : ℝ ↦ peanoBakerTwo J Δt -
      (1 + Δt • J 0 + (Δt ^ 2 / 2) • (J 0 ^ 2 + deriv J 0))) =O[𝓝 0] (fun Δt : ℝ ↦ Δt ^ 3) := by
    have hpb_d1_0 : deriv (peanoBakerTwo J) 0 = J 0 := by simpa [hI₁_zero] using (hpb_d1 0).deriv
    simpa only [peanoBakerTwo_zero, hpb_d1_0, hpb_d2_0] using secondOrder_taylor_isBigO_cube hcd_pb
  exact ⟨hcd_flow, hd1_zero, hd2_zero, (htaylor_flow.sub htaylor_pb).congr'
    (Eventually.of_forall fun _ ↦ by abel_nf) EventuallyEq.rfl, htaylor_flow⟩

/-! ### 2. Parameter Expansion of `J_disc(x, p)` & Nonlinear-`f₁` Errata Counterexample -/

/-- Baseline (`p⁰`) discrete-time Jacobian `M₀ = I + Δt • J₀ + (Δt² / 2) • (J₀² + dJ₀)`. -/
def discreteJacobianM0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J₀ dJ₀ : Matrix ι ι ℝ) (Δt : ℝ) : Matrix ι ι ℝ := 1 + Δt • J₀ + (Δt ^ 2 / 2) • (J₀ ^ 2 + dJ₀)
theorem discreteJacobianM0_def {ι : Type*} [Fintype ι] [DecidableEq ι] (J₀ dJ₀ : Matrix ι ι ℝ)
    (Δt : ℝ) : discreteJacobianM0 J₀ dJ₀ Δt = 1 + Δt • J₀ + (Δt ^ 2 / 2) • (J₀ ^ 2 + dJ₀) := by rfl
/-- Linear-in-`p` (`p¹`) discrete-time Jacobian `M₁ = Δt • J₁ + (Δt²/2) • (J₀ J₁ + J₁ J₀ + dJ₁)`. -/
def discreteJacobianM1 {ι : Type*} [Fintype ι] (J₀ J₁ dJ₁ : Matrix ι ι ℝ) (Δt : ℝ) : Matrix ι ι ℝ :=
  Δt • J₁ + (Δt ^ 2 / 2) • (J₀ * J₁ + J₁ * J₀ + dJ₁)
theorem discreteJacobianM1_def {ι : Type*} [Fintype ι] (J₀ J₁ dJ₁ : Matrix ι ι ℝ) (Δt : ℝ) :
    discreteJacobianM1 J₀ J₁ dJ₁ Δt = Δt • J₁ + (Δt ^ 2 / 2) • (J₀ * J₁ + J₁ * J₀ + dJ₁) := by rfl
/-- Second-order discrete-time Jacobian polynomial `M₀ + p • M₁ + p² • ((Δt² / 2) • Q₂)`. -/
def secondOrderDiscreteJacobian {ι : Type*} (M₀ M₁ Q₂ : Matrix ι ι ℝ) (p Δt : ℝ) : Matrix ι ι ℝ :=
  M₀ + p • M₁ + (p ^ 2) • ((Δt ^ 2 / 2) • Q₂)
theorem secondOrderDiscreteJacobian_def {ι : Type*} (M₀ M₁ Q₂ : Matrix ι ι ℝ) (p Δt : ℝ) :
    secondOrderDiscreteJacobian M₀ M₁ Q₂ p Δt =
      M₀ + p • M₁ + (p ^ 2) • ((Δt ^ 2 / 2) • Q₂) := by rfl
/-- **Exact second-order `p`-expansion of `discreteFlowJacobian`**. -/
theorem discreteFlowJacobian_secondOrder_param_expansion
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {f₀ f₁ : E → E} {J₀ J₁ : E → Matrix ι ι ℝ} {DJ₀ DJ₁ : E →L[ℝ] Matrix ι ι ℝ} {Φ : ℝ → E} {x : E}
    (p : ℝ) (hΦ0 : Φ 0 = x) (hΦ' : HasDerivAt Φ (affineParamField f₀ f₁ p x) 0)
    (hJ₀ : HasFDerivAt J₀ DJ₀ x) (hJ₁ : HasFDerivAt J₁ DJ₁ x)
    (hcd : ContDiff ℝ 2 (fun s ↦ affineParamJacobian J₀ J₁ p (Φ s))) :
    deriv (fun s ↦ affineParamJacobian J₀ J₁ p (Φ s)) 0 =
        DJ₀ (f₀ x) + p • (DJ₀ (f₁ x) + DJ₁ (f₀ x)) + (p ^ 2) • DJ₁ (f₁ x) ∧
      (fun Δt : ℝ ↦ discreteFlowJacobian (fun s ↦ affineParamJacobian J₀ J₁ p (Φ s)) Δt -
        secondOrderDiscreteJacobian (discreteJacobianM0 (J₀ x) (DJ₀ (f₀ x)) Δt)
          (discreteJacobianM1 (J₀ x) (J₁ x) (DJ₀ (f₁ x) + DJ₁ (f₀ x)) Δt)
          (J₁ x ^ 2 + DJ₁ (f₁ x)) p Δt) =O[𝓝 0] (fun Δt : ℝ ↦ Δt ^ 3) := by
  have hd0 := (hΦ0.symm ▸ hJ₀).comp_hasDerivAt 0 hΦ'
  have hd1 := (hΦ0.symm ▸ hJ₁).comp_hasDerivAt 0 hΦ'
  have hdJ : HasDerivAt (fun s ↦ affineParamJacobian J₀ J₁ p (Φ s))
      (DJ₀ (f₀ x) + p • (DJ₀ (f₁ x) + DJ₁ (f₀ x)) + (p ^ 2) • DJ₁ (f₁ x)) 0 := by
    refine ((hd0.add (hd1.const_smul p)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ affineParamJacobian_apply J₀ J₁ p (Φ s))).congr_deriv ?_
    simp only [affineParamField_apply, map_add, map_smul, smul_add, smul_smul, sq]; abel
  refine ⟨hdJ.deriv, (discreteFlowJacobian_peano_baker_two hcd).2.2.2.2.congr'
    (Eventually.of_forall fun Δt ↦ ?_) EventuallyEq.rfl⟩
  dsimp only; rw [hdJ.deriv, hΦ0]
  simp only [affineParamJacobian_apply, secondOrderDiscreteJacobian_def, discreteJacobianM0_def,
    discreteJacobianM1_def, sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  ext i j; simp; ring
/-- When `DJ₁ (f₁ x) = 0`, the `p²` matrix term reduces to `(Δt² / 2) • J₁(x)²` (Eq. (37)). -/
theorem discreteFlowJacobian_secondOrder_of_dJ1_f1_zero
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {f₀ f₁ : E → E} {J₀ J₁ : E → Matrix ι ι ℝ} {DJ₀ DJ₁ : E →L[ℝ] Matrix ι ι ℝ} {Φ : ℝ → E} {x : E}
    (p : ℝ) (hΦ0 : Φ 0 = x) (hΦ' : HasDerivAt Φ (affineParamField f₀ f₁ p x) 0)
    (hJ₀ : HasFDerivAt J₀ DJ₀ x) (hJ₁ : HasFDerivAt J₁ DJ₁ x) (hdJ₁ : DJ₁ (f₁ x) = 0)
    (hcd : ContDiff ℝ 2 (fun s ↦ affineParamJacobian J₀ J₁ p (Φ s))) :
    (fun Δt : ℝ ↦ discreteFlowJacobian (fun s ↦ affineParamJacobian J₀ J₁ p (Φ s)) Δt -
      secondOrderDiscreteJacobian (discreteJacobianM0 (J₀ x) (DJ₀ (f₀ x)) Δt)
        (discreteJacobianM1 (J₀ x) (J₁ x) (DJ₀ (f₁ x) + DJ₁ (f₀ x)) Δt)
        (J₁ x ^ 2) p Δt) =O[𝓝 0] (fun Δt : ℝ ↦ Δt ^ 3) := by
  simpa [hdJ₁] using (discreteFlowJacobian_secondOrder_param_expansion p hΦ0 hΦ' hJ₀ hJ₁ hcd).2
/-- **Errata Counterexample 1 (`\label{eq:disc_jac}`, `main.tex:270, 697–700`)**: for `1D`
`ẋ = p x²` at `x₀ = 1`, `J_disc` has `p² Δt²` coefficient `3`, whereas Eq. (37) gives `2 ≠ 3`. -/
theorem counterexample_eq_disc_jac_nonlinear_f1 :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let f₁ (x : EuclideanSpace ℝ (Fin 1)) := (x.ofLp 0 ^ 2) • e₀
    let J₀ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let J₁ (x : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ := (2 * x.ofLp 0) • 1
    let Φ (p s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) := (x.ofLp 0 / (1 - p * s * x.ofLp 0)) • e₀
    (∀ p x, HasFDerivAt (affineParamField f₀ f₁ p)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (affineParamJacobian J₀ J₁ p x)) x) ∧
      (∀ p s x, 1 - p * s * x.ofLp 0 ≠ 0 →
        Φ p 0 x = x ∧ HasDerivAt (fun t ↦ Φ p t x) (affineParamField f₀ f₁ p (Φ p s x)) s) ∧
      (∀ p Δt, 1 - p * Δt ≠ 0 → HasFDerivAt (fun x ↦ Φ p Δt x)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (((1 - p * Δt) ^ 2)⁻¹ • 1)) e₀) ∧
      (∀ p : ℝ, (fun Δt : ℝ ↦ ((1 - p * Δt) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 + (2 * p * Δt) • 1 + (3 * p ^ 2 * Δt ^ 2) • 1)) =O[𝓝 0] (fun Δt : ℝ ↦ Δt ^ 3)) ∧
      (∀ p : ℝ, p ≠ 0 → (p ^ 2) • (((1 : ℝ) ^ 2 / 2) • (J₁ e₀ ^ 2)) ≠ (3 * p ^ 2) • 1 ∧
        ¬ ((fun Δt : ℝ ↦ ((1 - p * Δt) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
          (1 + (2 * p * Δt) • 1 + (p ^ 2) • ((Δt ^ 2 / 2) • (J₁ e₀ ^ 2)))) =O[𝓝 0]
            (fun Δt : ℝ ↦ Δt ^ 3))) := by
  intro e₀ f₀ f₁ J₀ J₁ Φ; let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have hgood (p : ℝ) : (fun Δt : ℝ ↦ ((1 - p * Δt) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (1 + (2 * p * Δt) • 1 + (3 * p ^ 2 * Δt ^ 2) • 1)) =O[𝓝 0] (fun Δt : ℝ ↦ Δt ^ 3) := by
    refine isBigO_iff.mpr ⟨24 * |p| ^ 3, ?_⟩
    filter_upwards [(by fun_prop : Continuous fun Δt : ℝ ↦ |p * Δt|).isOpen_preimage _ isOpen_Iio
      |>.mem_nhds (by simp : |p * (0 : ℝ)| < 1 / 2)] with Δt hlt
    have hden_pos : 1 / 2 < 1 - p * Δt := by linarith [(abs_lt.mp hlt).2]
    have hmat : ((1 - p * Δt) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 + (2 * p * Δt) • 1 + (3 * p ^ 2 * Δt ^ 2) • 1) =
        ((p * Δt) ^ 3 * (4 - 3 * p * Δt) / (1 - p * Δt) ^ 2) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp; field_simp [hden_pos.ne']; ring
    rw [hmat, Matrix.l2_opNorm_smul_one]; simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_pos (by linarith : 0 < 1 - p * Δt)]
    have h43 : |4 - 3 * p * Δt| ≤ 6 :=
      abs_le.mpr ⟨by linarith [(abs_lt.mp hlt).2], by linarith [(abs_lt.mp hlt).1]⟩
    have hden_sq : (1 / 4 : ℝ) ≤ (1 - p * Δt) ^ 2 := by nlinarith
    have hdiv_le : (|p| * |Δt|) ^ 3 * |4 - 3 * p * Δt| / (1 - p * Δt) ^ 2 ≤
        (|p| * |Δt|) ^ 3 * 6 / (1 / 4) := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left h43 (by positivity)) (by norm_num) hden_sq
    linarith [show (|p| * |Δt|) ^ 3 * 6 / (1 / 4) = 24 * |p| ^ 3 * |Δt| ^ 3 by ring]
  refine ⟨fun p x ↦ ?_, fun p s x hden ↦ ?_, fun p Δt hden ↦ ?_, hgood, fun p hp ↦ ?_⟩
  · have hf₀ : HasFDerivAt f₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1) (J₀ x)) x := by
      simpa [f₀, J₀] using hasFDerivAt_const _ x
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x.ofLp 0) (x.ofLp 0) := by
      simpa using hasDerivAt_pow 2 (x.ofLp 0)
    refine hasFDerivAt_affineParamField p hf₀
      ((((hsq.hasFDerivAt.comp x proj0.hasFDerivAt).smul_const e₀).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_)
    ext v i; fin_cases i; simp [proj0, e₀, J₁, mul_comm]
  · refine ⟨by ext i; fin_cases i; simp [Φ, e₀], ?_⟩
    have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - p * t * x.ofLp 0) (-p * x.ofLp 0) s := by
      simpa [neg_mul] using (((hasDerivAt_id s).const_mul p).mul_const (x.ofLp 0)).const_sub 1
    refine ((((hasDerivAt_const s (x.ofLp 0)).div hd_den hden).smul_const e₀).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ext i; fin_cases i; simp only [f₀, f₁, Φ, affineParamField_apply, zero_add, PiLp.smul_apply,
      smul_eq_mul, Fin.zero_eta, he0]; field_simp [hden]; ring
  · have hx0 : 1 - p * Δt * e₀.ofLp 0 ≠ 0 := by simpa [he0] using hden
    have hd_den : HasDerivAt (fun u : ℝ ↦ 1 - p * Δt * u) (-(p * Δt)) (e₀.ofLp 0) := by
      simpa [id, mul_one] using ((hasDerivAt_id (e₀.ofLp 0)).const_mul (p * Δt)).const_sub (1 : ℝ)
    refine (((((hasDerivAt_id (e₀.ofLp 0)).div hd_den hx0).hasFDerivAt.comp e₀
      proj0.hasFDerivAt).smul_const e₀).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v i; fin_cases i; rw [map_smul, map_one]
    simp only [proj0, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, PiLp.smul_apply, smul_apply,
      one_apply_eq_self, smul_eq_mul, id, Fin.zero_eta, he0]; field_simp [hden]; ring
  · have hJ1_sq : J₁ e₀ ^ 2 = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [J₁, he0, sq]; norm_num
    refine ⟨fun heq ↦ ?_, fun hbad ↦ ?_⟩
    · have h := congr_arg (fun M ↦ M 0 0) heq; simp [hJ1_sq] at h; nlinarith [sq_pos_of_ne_zero hp]
    · obtain ⟨C, hC⟩ := isBigO_iff.mp (hbad.sub (hgood p))
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hC
      have hC_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      set t : ℝ := min (r / 2) (p ^ 2 / (2 * max C 1))
      have ht_pos : 0 < t := lt_min (half_pos hr_pos)
        (div_pos (sq_pos_of_ne_zero hp) (by positivity))
      have ht_bound := hr (y := t) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
      have hsub_eq : (((1 - p * t) ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
          (1 + (2 * p * t) • 1 + (p ^ 2) • ((t ^ 2 / 2) • (J₁ e₀ ^ 2)))) -
          (((1 - p * t) ^ 2)⁻¹ • 1 - (1 + (2 * p * t) • 1 + (3 * p ^ 2 * t ^ 2) • 1)) =
          (p ^ 2 * t ^ 2) • 1 := by rw [hJ1_sq]; ext i j; fin_cases i; fin_cases j; simp; ring
      rw [hsub_eq, Matrix.l2_opNorm_smul_one, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), show C * t ^ 3 = (C * t) * t ^ 2 by ring] at ht_bound
      have hpC : p ^ 2 ≤ C * t := le_of_mul_le_mul_right ht_bound (sq_pos_of_pos ht_pos)
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (r / 2) (p ^ 2 / (2 * max C 1))) hC_pos.le
      rw [show max C 1 * (p ^ 2 / (2 * max C 1)) = p ^ 2 / 2 by field_simp [hC_pos.ne']] at h2
      nlinarith [le_max_left C 1]

/-! ### 3. Theorem 2: Geometric Mismatch in Discrete-Time Affine Models -/

/-- **One-dimensional affine subspace confinement (`\label{theorem:theorem_2}`, line 277)**. -/
theorem range_scalarAffineMap_subset_affineSpan {P : Type*} [AddCommGroup P] [Module ℝ P]
    (Jh₀ Jh₁ : P) (g : ℝ → ℝ) :
    Set.range (fun p : ℝ ↦ scalarAffineMap Jh₀ Jh₁ (g p)) ⊆
        (AffineSubspace.mk' Jh₀ (Submodule.span ℝ ({Jh₁} : Set P)) : Set P) ∧
      affineSpan ℝ ({Jh₀, Jh₀ + Jh₁} : Set P) =
        AffineSubspace.mk' Jh₀ (Submodule.span ℝ ({Jh₁} : Set P)) ∧
      Module.finrank ℝ (Submodule.span ℝ ({Jh₁} : Set P)) ≤ 1 := by
  refine ⟨?_, ?_, by simpa using finrank_span_le_card (R := ℝ) ({Jh₁} : Set P)⟩
  · rintro _ ⟨p, rfl⟩; dsimp only
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, scalarAffineMap_apply,
      add_sub_cancel_left]; exact Submodule.smul_mem _ (g p) (Submodule.subset_span rfl)
  · apply AffineSubspace.ext_of_direction_eq
    · rw [direction_affineSpan, AffineSubspace.direction_mk']
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rw [vectorSpan_def]; refine Submodule.span_le.mpr fun v ⟨a, ha, b, hb, hv⟩ ↦ ?_
        subst hv; rcases mem_insert_iff.mp ha with rfl | ha <;>
          rcases mem_insert_iff.mp hb with rfl | hb <;> simp_all [vsub_eq_sub]
      · rintro x hx; rw [mem_singleton_iff.mp hx, SetLike.mem_coe]
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ
          (mem_insert_of_mem Jh₀ (rfl : Jh₀ + Jh₁ ∈ _)) (mem_insert Jh₀ _)
    · exact ⟨Jh₀, subset_affineSpan ℝ _ (mem_insert Jh₀ _), AffineSubspace.self_mem_mk' Jh₀ _⟩
/-- **Theorem 2 for linear feature maps `g(p) = α * p` (`\label{theorem:theorem_2}`, Eq. (40))**. -/
theorem theorem_2_linear_feature_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Jh₀ Jh₁ M₀ M₁ J₁ : Matrix ι ι ℝ} {α Δt : ℝ} (h0 : Jh₀ = M₀) (h1 : α • Jh₁ = M₁) :
    (∀ p : ℝ, scalarAffineMap Jh₀ Jh₁ (α * p) - secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p Δt =
      -(p ^ 2 * Δt ^ 2 / 2) • (J₁ ^ 2)) ∧
      (Δt ≠ 0 → J₁ ^ 2 ≠ 0 → (fun p : ℝ ↦ ‖scalarAffineMap Jh₀ Jh₁ (α * p) -
        secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p Δt‖) =Θ[atTop] (fun p : ℝ ↦ p ^ 2)) ∧
      (M₀ = 1 → M₁ = Δt • J₁ → (fun p : ℝ ↦ (scalarAffineMap Jh₀ Jh₁ (α * p) -
        discreteFlowJacobian (fun _ ↦ p • J₁) Δt) - (-(p ^ 2 * Δt ^ 2 / 2) • (J₁ ^ 2))) =O[𝓝 0]
        (fun p : ℝ ↦ p ^ 3)) := by
  have hid (p : ℝ) : scalarAffineMap Jh₀ Jh₁ (α * p) -
      secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p Δt = -(p ^ 2 * Δt ^ 2 / 2) • (J₁ ^ 2) := by
    rw [scalarAffineMap_apply, h0, mul_comm α p, mul_smul, h1, secondOrderDiscreteJacobian_def,
      neg_smul, smul_smul, show p ^ 2 * (Δt ^ 2 / 2) = p ^ 2 * Δt ^ 2 / 2 by ring]; abel
  refine ⟨hid, fun hΔt hJ1 ↦ ?_, fun hM0 hM1 ↦ ?_⟩
  · have hC2 : -((Δt ^ 2 / 2) • (J₁ ^ 2)) ≠ 0 :=
      neg_ne_zero.mpr (smul_ne_zero (div_ne_zero (pow_ne_zero 2 hΔt) two_ne_zero) hJ1)
    have hfun : (fun p : ℝ ↦ ‖scalarAffineMap Jh₀ Jh₁ (α * p) -
        secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p Δt‖) =
        fun p : ℝ ↦ ‖(0 : Matrix ι ι ℝ) + p • 0 + (p ^ 2) • (-((Δt ^ 2 / 2) • (J₁ ^ 2)))‖ := by
      ext p; simp only [hid, zero_add, smul_zero, smul_neg, smul_smul, neg_smul]
      rw [show p ^ 2 * (Δt ^ 2 / 2) = p ^ 2 * Δt ^ 2 / 2 by ring]
    rw [hfun]; exact norm_quad_poly_isTheta_atTop 0 0 hC2
  · have hpb := (discreteFlowJacobian_peano_baker_two
      (contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ Δt • J₁)).2.2.2.2
    rw [deriv_const] at hpb
    refine hpb.neg_left.congr' (Eventually.of_forall fun p ↦ ?_) EventuallyEq.rfl; dsimp only
    have hexp : discreteFlowJacobian (fun _ : ℝ ↦ p • J₁) Δt =
        discreteFlowJacobian (fun _ : ℝ ↦ Δt • J₁) p := by
      rw [discreteFlowJacobian_const, discreteFlowJacobian_const, smul_smul, mul_comm, ← smul_smul]
    rw [← hexp, add_zero, scalarAffineMap_apply, h0, hM0, mul_comm α p, mul_smul, h1, hM1,
      smul_sq_eq Δt J₁, smul_smul, smul_smul,
      show (p ^ 2 / 2) * Δt ^ 2 = p ^ 2 * Δt ^ 2 / 2 by ring, neg_smul]; abel
/-- **Theorem 2 for nonlinear `C²`/`C³` feature maps `l = g(p)`**. -/
theorem theorem_2_nonlinear_feature_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Jh₀ Jh₁ M₀ M₁ J₁ : Matrix ι ι ℝ} {g : ℝ → ℝ} {Δt : ℝ} (hg : ContDiff ℝ 2 g)
    (hg' : deriv g 0 ≠ 0) (h0 : scalarAffineMap Jh₀ Jh₁ (g 0) = M₀) (h1 : deriv g 0 • Jh₁ = M₁) :
    (fun p : ℝ ↦ (scalarAffineMap Jh₀ Jh₁ (g p) - secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p Δt) -
      (p ^ 2 / 2) • ((deriv (deriv g) 0 / deriv g 0) • M₁ - (Δt ^ 2) • (J₁ ^ 2))) =o[𝓝 0]
      (fun p : ℝ ↦ p ^ 2) ∧
      (ContDiff ℝ 3 g → (fun p : ℝ ↦
        (scalarAffineMap Jh₀ Jh₁ (g p) - secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p Δt) -
          (p ^ 2 / 2) • ((deriv (deriv g) 0 / deriv g 0) • M₁ - (Δt ^ 2) • (J₁ ^ 2))) =O[𝓝 0]
        (fun p : ℝ ↦ p ^ 3)) := by
  let L : ℝ →L[ℝ] Matrix ι ι ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight Jh₁
  have halg (p : ℝ) :
      (scalarAffineMap Jh₀ Jh₁ (g p) - secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p Δt) -
          (p ^ 2 / 2) • ((deriv (deriv g) 0 / deriv g 0) • M₁ - (Δt ^ 2) • (J₁ ^ 2)) =
        L (g p - (g 0 + p * deriv g 0 + (p ^ 2 / 2) * deriv (deriv g) 0)) := by
    have hd2 : (deriv (deriv g) 0 / deriv g 0) • M₁ = deriv (deriv g) 0 • Jh₁ := by
      rw [← h1, smul_smul, div_mul_cancel₀ _ hg']
    rw [hd2, scalarAffineMap_apply, ← h0, scalarAffineMap_apply, secondOrderDiscreteJacobian_def,
      ← h1]; ext i j; simp [L]; ring
  refine ⟨((L.isBigO_comp _ (𝓝 0)).trans_isLittleO (secondOrder_taylor_isLittleO_sq hg)).congr'
    (Eventually.of_forall fun p ↦ (halg p).symm) EventuallyEq.rfl, fun hg3 ↦
    ((L.isBigO_comp _ (𝓝 0)).trans (secondOrder_taylor_isBigO_cube hg3)).congr'
      (Eventually.of_forall fun p ↦ (halg p).symm) EventuallyEq.rfl⟩
/-- **Theorem 2: Sharp Irreducible Mismatch under Non-Collinearity**
when `(Δt ^ 2) • (J₁ ^ 2) ∉ Submodule.span ℝ {M₁}`. -/
theorem theorem_2_irreducible_mismatch_of_not_collinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ M₁ J₁ : Matrix ι ι ℝ} {Δt : ℝ}
    (hnot_mem : (Δt ^ 2) • (J₁ ^ 2) ∉ Submodule.span ℝ {M₁}) :
    (M₁ ≠ 0 → ∀ (Jh₀ Jh₁ : Matrix ι ι ℝ) (g : ℝ → ℝ) {p₁ p₂ p₃ : ℝ},
      p₁ ≠ p₂ → p₂ ≠ p₃ → p₁ ≠ p₃ →
        ¬ (scalarAffineMap Jh₀ Jh₁ (g p₁) = secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p₁ Δt ∧
          scalarAffineMap Jh₀ Jh₁ (g p₂) = secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p₂ Δt ∧
          scalarAffineMap Jh₀ Jh₁ (g p₃) = secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p₃ Δt)) ∧
      (∀ {Jh₀ Jh₁ : Matrix ι ι ℝ} {g : ℝ → ℝ}, ContDiff ℝ 2 g → deriv g 0 ≠ 0 →
        scalarAffineMap Jh₀ Jh₁ (g 0) = M₀ → deriv g 0 • Jh₁ = M₁ →
        (fun p : ℝ ↦ ‖scalarAffineMap Jh₀ Jh₁ (g p) -
          secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p Δt‖) =Θ[𝓝 0] (fun p : ℝ ↦ p ^ 2)) ∧
      (∀ (Jh₀ Jh₁ : Matrix ι ι ℝ) (α β : ℝ), (fun p : ℝ ↦ ‖scalarAffineMap Jh₀ Jh₁ (α * p + β) -
        secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p Δt‖) =Θ[atTop] (fun p : ℝ ↦ p ^ 2)) := by
  set B : Matrix ι ι ℝ := (Δt ^ 2) • (J₁ ^ 2)
  have hB_ne : B ≠ 0 := fun h0 ↦ hnot_mem (h0 ▸ Submodule.zero_mem _); refine ⟨?_, ?_, ?_⟩
  · intro hM₁ Jh₀ Jh₁ g p₁ p₂ p₃ hp12 hp23 hp13 ⟨heq1, heq2, heq3⟩
    set δ : ℝ := (p₂ - p₁) * (p₃ - p₂) * (p₃ - p₁) / 2
    have hδ : δ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp12.symm)
      (sub_ne_zero.mpr hp23.symm)) (sub_ne_zero.mpr hp13.symm)) two_ne_zero
    set c : ℝ := (p₃ - p₂) * g p₁ + (p₁ - p₃) * g p₂ + (p₂ - p₁) * g p₃
    have hlag : δ • B = c • Jh₁ := by
      have hcomb : (p₃ - p₂) • scalarAffineMap Jh₀ Jh₁ (g p₁) +
          (p₁ - p₃) • scalarAffineMap Jh₀ Jh₁ (g p₂) +
          (p₂ - p₁) • scalarAffineMap Jh₀ Jh₁ (g p₃) =
          (p₃ - p₂) • secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p₁ Δt +
          (p₁ - p₃) • secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p₂ Δt +
          (p₂ - p₁) • secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p₃ Δt := by rw [heq1, heq2, heq3]
      ext i j; have h := congr_fun (congr_fun hcomb i) j; dsimp only [B, c, δ] at h ⊢
      simp [scalarAffineMap_apply, secondOrderDiscreteJacobian_def] at h ⊢; linear_combination -h
    set κ : ℝ := δ⁻¹ * c; have h21 : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr hp12.symm
    have hB_eq : B = κ • Jh₁ := by
      simpa [κ, smul_smul, inv_mul_cancel₀ hδ] using congr_arg (δ⁻¹ • ·) hlag
    have hκ : κ ≠ 0 := fun h0 ↦ hB_ne (by simpa [h0] using hB_eq)
    set r : ℝ := (g p₂ - g p₁) * κ⁻¹ - (p₂ ^ 2 - p₁ ^ 2) / 2
    have hM1_smul : (p₂ - p₁) • M₁ = r • B := by
      have hsub := congr_arg₂ (· - ·) heq2 heq1
      rw [show Jh₁ = κ⁻¹ • B by rw [hB_eq, inv_smul_smul₀ hκ]] at hsub
      ext i j; have h := congr_fun (congr_fun hsub i) j; dsimp only [r, B] at h ⊢
      simp [scalarAffineMap_apply, secondOrderDiscreteJacobian_def] at h ⊢; linear_combination -h
    have hr : r ≠ 0 := fun hr0 ↦ hM₁
      ((smul_eq_zero.mp (by simpa [hr0] using hM1_smul)).resolve_left h21)
    have hB_span : B = (r⁻¹ * (p₂ - p₁)) • M₁ := by
      simpa [smul_smul, inv_mul_cancel₀ hr] using congr_arg (r⁻¹ • ·) hM1_smul.symm
    exact hnot_mem (hB_span ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · intro Jh₀ Jh₁ g hg hg' h0 h1
    refine isTheta_nhds_zero_of_isLittleO_sq (fun hK0 ↦ hnot_mem ?_)
      (theorem_2_nonlinear_feature_expansion hg hg' h0 h1).1
    have hB_eq : B = (deriv (deriv g) 0 / deriv g 0) • M₁ := (sub_eq_zero.mp hK0).symm
    exact hB_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro Jh₀ Jh₁ α β
    have hC2 : -((1 / 2 : ℝ) • B) ≠ 0 := neg_ne_zero.mpr (smul_ne_zero (by norm_num) hB_ne)
    have hfun : (fun p : ℝ ↦ ‖scalarAffineMap Jh₀ Jh₁ (α * p + β) -
        secondOrderDiscreteJacobian M₀ M₁ (J₁ ^ 2) p Δt‖) = fun p : ℝ ↦
        ‖(Jh₀ + β • Jh₁ - M₀) + p • (α • Jh₁ - M₁) + (p ^ 2) • (-((1 / 2 : ℝ) • B))‖ := by
      ext p; congr 1; dsimp only [B]; ext i j
      simp [scalarAffineMap_apply, secondOrderDiscreteJacobian_def]; ring
    rw [hfun]; exact norm_quad_poly_isTheta_atTop _ _ hC2
/-- **Concrete `2 × 2` Exact-Flow Instantiation of Theorem 2**: on `ι = Fin 2` with
`J₁ = diagonal ![1, 2]` and `Δt > 0`, no `Jh₀, Jh₁, g` matches at `p = 0, 1, 2` and error `→ +∞`. -/
theorem theorem_2_two_by_two_instantiation {Δt : ℝ} (hΔt : 0 < Δt) :
    let J₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Δt • J₁
    (∀ p : ℝ, discreteFlowJacobian (fun _ ↦ p • J₁) Δt =
      Matrix.diagonal ![Real.exp (p * Δt), Real.exp (2 * p * Δt)]) ∧
      M₁ ≠ 0 ∧ (Δt ^ 2) • (J₁ ^ 2) ∉ Submodule.span ℝ {M₁} ∧
      (∀ (Jh₀ Jh₁ : Matrix (Fin 2) (Fin 2) ℝ) (g : ℝ → ℝ),
        ¬ (scalarAffineMap Jh₀ Jh₁ (g 0) = discreteFlowJacobian (fun _ ↦ (0 : ℝ) • J₁) Δt ∧
          scalarAffineMap Jh₀ Jh₁ (g 1) = discreteFlowJacobian (fun _ ↦ (1 : ℝ) • J₁) Δt ∧
          scalarAffineMap Jh₀ Jh₁ (g 2) = discreteFlowJacobian (fun _ ↦ (2 : ℝ) • J₁) Δt)) ∧
      (∀ (Jh₀ Jh₁ : Matrix (Fin 2) (Fin 2) ℝ) (g : ℝ → ℝ), Tendsto (fun p : ℝ ↦
        ‖scalarAffineMap Jh₀ Jh₁ (g p) - discreteFlowJacobian (fun _ ↦ p • J₁) Δt‖)
        atTop atTop) := by
  intro J₁ M₁
  have hexact (p : ℝ) : discreteFlowJacobian (fun _ ↦ p • J₁) Δt =
      Matrix.diagonal ![Real.exp (p * Δt), Real.exp (2 * p * Δt)] := by
    let E (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single k k 1
    let ΦJ (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Real.exp (p * s) • E 0 + Real.exp (2 * p * s) • E 1
    have hdiag (s : ℝ) : ΦJ s = Matrix.diagonal ![Real.exp (p * s), Real.exp (2 * p * s)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ΦJ, E]
    rw [← hdiag Δt]; symm; refine eq_discreteFlowJacobian_of_variational_ode continuous_const
      (by rw [hdiag 0]; ext i j; fin_cases i <;> fin_cases j <;> simp) (fun s ↦ ?_) Δt
    have hd1 := ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul p)).smul_const (E 0)
    have hd2 := (Real.hasDerivAt_exp (2 * p * s) |>.comp s
      ((hasDerivAt_id s).const_mul (2 * p))).smul_const (E 1)
    refine ((hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [ΦJ, E, J₁] <;> ring
  refine ⟨hexact, fun h0 ↦ ?_, fun hmem ↦ ?_, fun Jh₀ Jh₁ g ⟨h0, h1, h2⟩ ↦ ?_, fun Jh₀ Jh₁ g ↦ ?_⟩
  · have h00 := congr_arg (fun M ↦ M 0 0) h0; simp [M₁, J₁, hΔt.ne'] at h00
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h00 := congr_arg (fun M ↦ M 0 0) hc; have h11 := congr_arg (fun M ↦ M 1 1) hc
    simp [M₁, J₁, sq, hΔt.ne'] at h00 h11; nlinarith [hΔt]
  · rw [hexact 0] at h0; rw [hexact 1] at h1; rw [hexact 2] at h2
    set r : ℝ := Real.exp Δt; have hr_gt1 : 1 < r := Real.one_lt_exp_iff.mpr hΔt
    have d {M N : Matrix (Fin 2) (Fin 2) ℝ} (i : Fin 2) (h : M = N) :=
      congr_arg (fun A ↦ A i i) (congr_arg₂ (· - ·) h h0)
    have hd1_0 := d 0 h1; have hd1_1 := d 1 h1; have hd2_0 := d 0 h2; have hd2_1 := d 1 h2
    simp only [scalarAffineMap_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, add_sub_add_left_eq_sub, ← sub_mul,
      zero_mul, mul_zero, one_mul, mul_one, Real.exp_zero]
      at hd1_0 hd1_1 hd2_0 hd2_1
    have hr2 : Real.exp (2 * Δt) = r ^ 2 := by dsimp only [r]; rw [two_mul, Real.exp_add]; ring
    have hr4 : Real.exp (2 * (2 * Δt)) = r ^ 4 := by
      dsimp only [r]; rw [two_mul, Real.exp_add, two_mul, Real.exp_add]; ring
    have e10 : (g 1 - g 0) * Jh₁ 0 0 = r - 1 := by linear_combination hd1_0
    have e11 : (g 1 - g 0) * Jh₁ 1 1 = r ^ 2 - 1 := by rw [hr2] at hd1_1; linear_combination hd1_1
    have e20 : (g 2 - g 0) * Jh₁ 0 0 = r ^ 2 - 1 := by rw [hr2] at hd2_0; linear_combination hd2_0
    have e21 : (g 2 - g 0) * Jh₁ 1 1 = r ^ 4 - 1 := by
      rw [show 2 * 2 * Δt = 2 * (2 * Δt) by ring, hr4] at hd2_1; linear_combination hd2_1
    have hpoly : (r - 1) * (r ^ 4 - 1) = (r ^ 2 - 1) * (r ^ 2 - 1) := by
      rw [← e10, ← e21, show (r ^ 2 - 1) * (r ^ 2 - 1) =
        ((g 2 - g 0) * Jh₁ 0 0) * ((g 1 - g 0) * Jh₁ 1 1) by rw [e20, e11]]; ring
    have hcontra : r * (r - 1) ^ 3 * (r + 1) = 0 := by linear_combination hpoly
    linarith [mul_pos (mul_pos (by linarith : 0 < r) (pow_pos (by linarith : 0 < r - 1) 3))
      (by linarith : 0 < r + 1)]
  · have hexp_top : Tendsto (fun p : ℝ ↦ Real.exp (p * Δt)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hΔt)
    rcases eq_or_ne (Jh₁ 0 0) 0 with hJ00 | hJ00
    · refine tendsto_atTop_mono (fun p ↦ ?_)
        (hexp_top.atTop_add (tendsto_const_nhds (x := -Jh₀ 0 0)))
      set E := scalarAffineMap Jh₀ Jh₁ (g p) - discreteFlowJacobian (fun _ ↦ p • J₁) Δt
      have h00 : |E 0 0| ≤ ‖E‖ := by simpa [Real.norm_eq_abs] using norm_apply_le_l2_opNorm E 0 0
      have hE : E 0 0 = Jh₀ 0 0 - Real.exp (p * Δt) := by simp [E, hexact p, hJ00]
      rw [hE, abs_sub_comm] at h00; linarith [le_abs_self (Real.exp (p * Δt) - Jh₀ 0 0)]
    · set c₀ : ℝ := Jh₁ 0 0 * Jh₀ 1 1 - Jh₁ 1 1 * Jh₀ 0 0
      have hS : 0 < |Jh₁ 0 0| + |Jh₁ 1 1| := by positivity [abs_pos.mpr hJ00]
      obtain ⟨C, hC_pos, hC⟩ :=
        (norm_quad_poly_isTheta_atTop c₀ (Jh₁ 1 1) (neg_ne_zero.mpr hJ00)).2.exists_pos
      rw [Asymptotics.isBigOWith_iff] at hC
      have hdiv_top : Tendsto (fun u : ℝ ↦ ‖c₀ + u • Jh₁ 1 1 + (u ^ 2) • (-Jh₁ 0 0)‖)
          atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (inv_pos.mpr hC_pos))
        filter_upwards [hC] with u hu; rw [Real.norm_of_nonneg (sq_nonneg u), norm_norm] at hu
        exact (inv_mul_le_iff₀ hC_pos).mpr (by linarith)
      refine tendsto_atTop_mono (fun p ↦ ?_)
        ((hdiv_top.comp hexp_top).atTop_mul_const (inv_pos.mpr hS))
      set E := scalarAffineMap Jh₀ Jh₁ (g p) - discreteFlowJacobian (fun _ ↦ p • J₁) Δt
      set u : ℝ := Real.exp (p * Δt)
      have he0 : |E 0 0| ≤ ‖E‖ := by simpa [Real.norm_eq_abs] using norm_apply_le_l2_opNorm E 0 0
      have he1 : |E 1 1| ≤ ‖E‖ := by simpa [Real.norm_eq_abs] using norm_apply_le_l2_opNorm E 1 1
      have hcomb : c₀ + u • Jh₁ 1 1 + (u ^ 2) • (-Jh₁ 0 0) = Jh₁ 0 0 * E 1 1 - Jh₁ 1 1 * E 0 0 := by
        have hu2 : Real.exp (2 * p * Δt) = u ^ 2 := by
          dsimp only [u]; rw [show 2 * p * Δt = p * Δt + p * Δt by ring, Real.exp_add]; ring
        have hE0 : E 0 0 = Jh₀ 0 0 + g p * Jh₁ 0 0 - u := by simp [E, hexact p, u]
        have hE1 : E 1 1 = Jh₀ 1 1 + g p * Jh₁ 1 1 - u ^ 2 := by simp [E, hexact p, hu2]
        dsimp only [c₀, smul_eq_mul]; rw [hE0, hE1]; ring
      have hup : ‖c₀ + u • Jh₁ 1 1 + (u ^ 2) • (-Jh₁ 0 0)‖ ≤ (|Jh₁ 0 0| + |Jh₁ 1 1|) * ‖E‖ := by
        rw [hcomb, Real.norm_eq_abs]
        have habs : |Jh₁ 0 0 * E 1 1 - Jh₁ 1 1 * E 0 0| ≤
            |Jh₁ 0 0| * |E 1 1| + |Jh₁ 1 1| * |E 0 0| := by
          simpa only [abs_mul] using abs_sub (Jh₁ 0 0 * E 1 1) (Jh₁ 1 1 * E 0 0)
        nlinarith [abs_nonneg (Jh₁ 0 0), abs_nonneg (Jh₁ 1 1)]
      dsimp only [Function.comp_def]; exact (mul_inv_le_iff₀ hS).mpr (by linarith)
/-- **Errata Counterexample 2 (`\label{theorem:theorem_2}`, `main.tex:277, 725`)**: on `1D` for
`ẋ = p x` with `Δt > 0`, `g(p) = exp(p Δt) - 1` gives zero error everywhere. -/
theorem counterexample_thm2_collinear_1d {Δt : ℝ} (hΔt : 0 < Δt) :
    let J₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let M₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M₁ : Matrix (Fin 1) (Fin 1) ℝ := Δt • J₁; let g (p : ℝ) := Real.exp (p * Δt) - 1
    ContDiff ℝ ∞ g ∧ StrictMono g ∧ Injective g ∧ g 0 = 0 ∧ deriv g 0 = Δt ∧ J₁ ^ 2 ≠ 0 ∧
      scalarAffineMap M₀ J₁ (g 0) = M₀ ∧ deriv g 0 • J₁ = M₁ ∧
      (∀ p : ℝ, discreteFlowJacobian (fun _ ↦ p • J₁) Δt = Real.exp (p * Δt) • 1 ∧
        scalarAffineMap M₀ J₁ (g p) = discreteFlowJacobian (fun _ ↦ p • J₁) Δt) ∧
      (deriv (deriv g) 0 / deriv g 0) • M₁ - (Δt ^ 2) • (J₁ ^ 2) = 0 := by
  intro J₁ M₀ M₁ g
  have hd1_all (p : ℝ) : HasDerivAt g (Real.exp (p * Δt) * Δt) p := by
    simpa [g, one_mul] using
      (Real.hasDerivAt_exp (p * Δt) |>.comp p ((hasDerivAt_id p).mul_const Δt)).sub_const (1 : ℝ)
  have hmono : StrictMono g := fun a b hab ↦ by
    dsimp only [g]; linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab hΔt)]
  have hg0 : g 0 = 0 := by simp [g]
  have hd1_0 : deriv g 0 = Δt := by simpa using (hd1_all 0).deriv
  have hd2_0 : deriv (deriv g) 0 = Δt ^ 2 := by
    rw [show deriv g = fun p ↦ Real.exp (p * Δt) * Δt from funext fun p ↦ (hd1_all p).deriv]
    have hexp : HasDerivAt (fun p : ℝ ↦ Real.exp (p * Δt)) Δt 0 := by
      simpa [g] using (hd1_all 0).add_const (1 : ℝ)
    rw [sq]; exact (hexp.mul_const Δt).deriv
  have hexact (p : ℝ) : discreteFlowJacobian (fun _ ↦ p • J₁) Δt = Real.exp (p * Δt) • 1 := by
    symm; refine eq_discreteFlowJacobian_of_variational_ode
      (ΦJ := fun s ↦ Real.exp (p * s) • 1) continuous_const (by simp) (fun s ↦ ?_) Δt
    refine ((Real.hasDerivAt_exp (p * s) |>.comp s
      ((hasDerivAt_id s).const_mul p)).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).congr_deriv ?_
    ext i j; fin_cases i; fin_cases j; simp [J₁]
  have hJ1_ne : J₁ ^ 2 ≠ 0 := fun h0 ↦ by have h := congr_arg (fun M ↦ M 0 0) h0; simp [J₁] at h
  refine ⟨by dsimp only [g]; fun_prop, hmono, hmono.injective, hg0, hd1_0, hJ1_ne, by simp [hg0],
    by dsimp only [M₁]; rw [hd1_0], fun p ↦ ⟨hexact p, ?_⟩, ?_⟩
  · rw [hexact p, scalarAffineMap_apply]; ext i j; fin_cases i; fin_cases j; simp [M₀, J₁, g]
  · rw [hd1_0, hd2_0]; ext i j; fin_cases i; fin_cases j; simp [M₁, J₁]; field_simp [hΔt.ne']; ring

/-! ### 4. Corollary 2.1: Second-Order Residual & Reliable Extrapolation Range -/

/-- Estimated second-order residual `R_est(l) = (1 / 2) • (Jh₀ - I + l • Jh₁) ^ 2` (Eq. (10)). -/
def secondOrderResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jh₀ Jh₁ : Matrix ι ι ℝ) (l : ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (Jh₀ - 1 + l • Jh₁) ^ 2
theorem secondOrderResidual_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Jh₀ Jh₁ : Matrix ι ι ℝ)
    (l : ℝ) : secondOrderResidual Jh₀ Jh₁ l = (1 / 2 : ℝ) • (Jh₀ - 1 + l • Jh₁) ^ 2 := by rfl
@[simp, grind =] theorem secondOrderResidual_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jh₀ Jh₁ : Matrix ι ι ℝ) (l : ℝ) :
    secondOrderResidual Jh₀ Jh₁ l = (2 : ℝ)⁻¹ • (Jh₀ - 1 + l • Jh₁) ^ 2 := by
  rw [secondOrderResidual_def, one_div]
/-- Expansion of `secondOrderResidual` as a degree-`2` matrix polynomial in `l`. -/
theorem secondOrderResidual_eq_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jh₀ Jh₁ : Matrix ι ι ℝ) (l : ℝ) :
    secondOrderResidual Jh₀ Jh₁ l =
      (1 / 2 : ℝ) • (Jh₀ - 1) ^ 2 + l • ((1 / 2 : ℝ) • ((Jh₀ - 1) * Jh₁ + Jh₁ * (Jh₀ - 1))) +
        (l ^ 2) • ((1 / 2 : ℝ) • Jh₁ ^ 2) := by
  rw [secondOrderResidual_def]
  simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  ext i j; simp; ring
/-- Spectral-norm reliable extrapolation set `I_ε = {l : ℝ | ‖R_est(l)‖₂ ≤ ε}` (Eq. (10)). -/
def reliableExtrapolationSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jh₀ Jh₁ : Matrix ι ι ℝ) (ε : ℝ) : Set ℝ := {l : ℝ | ‖secondOrderResidual Jh₀ Jh₁ l‖ ≤ ε}
theorem reliableExtrapolationSet_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jh₀ Jh₁ : Matrix ι ι ℝ) (ε : ℝ) :
    reliableExtrapolationSet Jh₀ Jh₁ ε = {l : ℝ | ‖secondOrderResidual Jh₀ Jh₁ l‖ ≤ ε} := by rfl
@[simp, grind =] theorem mem_reliableExtrapolationSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Jh₀ Jh₁ : Matrix ι ι ℝ} {ε l : ℝ} :
    l ∈ reliableExtrapolationSet Jh₀ Jh₁ ε ↔ ‖secondOrderResidual Jh₀ Jh₁ l‖ ≤ ε := by rfl
/-- **Corollary 2.1: First-order generator recovery equivalence**. -/
theorem secondOrderResidual_eq_half_cont_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Jh₀ Jh₁ J₀ J₁ : Matrix ι ι ℝ} {l p Δt ε : ℝ}
    (h0 : Jh₀ - 1 = Δt • J₀) (h1 : l • Jh₁ = (p * Δt) • J₁) :
    secondOrderResidual Jh₀ Jh₁ l = (Δt ^ 2 / 2) • (J₀ + p • J₁) ^ 2 ∧
      (l ∈ reliableExtrapolationSet Jh₀ Jh₁ ε ↔ ‖(Δt ^ 2 / 2) • (J₀ + p • J₁) ^ 2‖ ≤ ε) ∧
      (l ∉ reliableExtrapolationSet Jh₀ Jh₁ ε ↔ ε < ‖(Δt ^ 2 / 2) • (J₀ + p • J₁) ^ 2‖) := by
  have heq : secondOrderResidual Jh₀ Jh₁ l = (Δt ^ 2 / 2) • (J₀ + p • J₁) ^ 2 := by
    rw [secondOrderResidual_def, h0, h1,
      show Δt • J₀ + (p * Δt) • J₁ = Δt • (J₀ + p • J₁) by rw [smul_add, smul_smul, mul_comm],
      smul_sq_eq Δt (J₀ + p • J₁), smul_smul]; congr 1; ring
  exact ⟨heq, by rw [mem_reliableExtrapolationSet_iff, heq],
    by rw [mem_reliableExtrapolationSet_iff, heq, not_le]⟩
/-- Closedness, `Θ(l²)` growth at `±∞`, and compactness of `reliableExtrapolationSet`. -/
theorem isCompact_reliableExtrapolationSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jh₀ Jh₁ : Matrix ι ι ℝ) (ε : ℝ) :
    IsClosed (reliableExtrapolationSet Jh₀ Jh₁ ε) ∧
      (Jh₁ ^ 2 ≠ 0 →
        (fun l : ℝ ↦ ‖secondOrderResidual Jh₀ Jh₁ l‖) =Θ[atTop] (fun l : ℝ ↦ l ^ 2) ∧
        (fun l : ℝ ↦ ‖secondOrderResidual Jh₀ Jh₁ l‖) =Θ[atBot] (fun l : ℝ ↦ l ^ 2) ∧
        IsCompact (reliableExtrapolationSet Jh₀ Jh₁ ε)) := by
  have hcont : Continuous (fun l : ℝ ↦ ‖secondOrderResidual Jh₀ Jh₁ l‖) := by
    simp_rw [secondOrderResidual_eq_quad]; fun_prop
  refine ⟨isClosed_le hcont continuous_const, fun hJ1 ↦ ?_⟩
  have hC2 : (1 / 2 : ℝ) • Jh₁ ^ 2 ≠ 0 := smul_ne_zero (by norm_num) hJ1
  let C₀ := (1 / 2 : ℝ) • (Jh₀ - 1) ^ 2; let C₁ := (1 / 2 : ℝ) • ((Jh₀ - 1) * Jh₁ + Jh₁ * (Jh₀ - 1))
  have htop := norm_quad_poly_isTheta_atTop C₀ C₁ hC2
  have hbot := norm_quad_poly_isTheta_atBot C₀ C₁ hC2
  have hcomp := isCompact_sublevel_quad_poly C₀ C₁ hC2 ε
  dsimp only [C₀, C₁] at htop hbot hcomp
  simp_rw [← secondOrderResidual_eq_quad] at htop hbot hcomp; exact ⟨htop, hbot, hcomp⟩
/-- Nonempty explicit scalar quadratic inner interval for `reliableExtrapolationSet` (line 295). -/
theorem icc_subset_reliableExtrapolationSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Jh₀ Jh₁ : Matrix ι ι ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hJ₁ : Jh₁ ≠ 0)
    (hJ₀ : ‖Jh₀ - 1‖ ≤ Real.sqrt (2 * ε)) :
    let b := (Real.sqrt (2 * ε) - ‖Jh₀ - 1‖) / ‖Jh₁‖
    (Icc (-b) b).Nonempty ∧ Icc (-b) b ⊆ reliableExtrapolationSet Jh₀ Jh₁ ε := by
  intro b; have hb_nonneg : 0 ≤ b := div_nonneg (sub_nonneg.mpr hJ₀) (norm_nonneg _)
  refine ⟨nonempty_Icc.mpr (by linarith), fun l hl ↦ ?_⟩
  rw [mem_reliableExtrapolationSet_iff, secondOrderResidual_def, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hmul := (le_div_iff₀ (norm_pos_iff.mpr hJ₁)).mp (abs_le.mpr hl)
  have htri : ‖Jh₀ - 1 + l • Jh₁‖ ≤ ‖Jh₀ - 1‖ + |l| * ‖Jh₁‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le (Jh₀ - 1) (l • Jh₁)
  have hsq : ‖(Jh₀ - 1 + l • Jh₁) ^ 2‖ ≤ 2 * ε :=
    calc ‖(Jh₀ - 1 + l • Jh₁) ^ 2‖ ≤ ‖Jh₀ - 1 + l • Jh₁‖ ^ 2 := norm_pow_le' _ two_pos
      _ ≤ (Real.sqrt (2 * ε)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr (by linarith)
      _ = 2 * ε := Real.sq_sqrt (by positivity)
  linarith
/-- Exact closed interval `[l_min, l_max]` with boundary attainment when `Jh₀ - I = c • Jh₁`. -/
theorem reliableExtrapolationSet_eq_Icc_of_sub_one_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Jh₀ Jh₁ : Matrix ι ι ℝ} {c ε : ℝ} (hcol : Jh₀ - 1 = c • Jh₁) (hJ1 : Jh₁ ^ 2 ≠ 0)
    (hε : 0 ≤ ε) :
    let r := Real.sqrt (2 * ε / ‖Jh₁ ^ 2‖)
    reliableExtrapolationSet Jh₀ Jh₁ ε = Icc (-c - r) (-c + r) ∧
      ‖secondOrderResidual Jh₀ Jh₁ (-c - r)‖ = ε ∧ ‖secondOrderResidual Jh₀ Jh₁ (-c + r)‖ = ε := by
  intro r; have hnorm_pos := norm_pos_iff.mpr hJ1; have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 * ‖Jh₁ ^ 2‖ = 2 * ε := by
    dsimp only [r]; rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hnorm_pos.ne']
  have hnorm_eq (l : ℝ) : ‖secondOrderResidual Jh₀ Jh₁ l‖ = ((c + l) ^ 2 / 2) * ‖Jh₁ ^ 2‖ := by
    have hmat : secondOrderResidual Jh₀ Jh₁ l = ((c + l) ^ 2 / 2) • (Jh₁ ^ 2) := by
      rw [secondOrderResidual_def, hcol, ← add_smul, smul_sq_eq (c + l) Jh₁, smul_smul]
      congr 1; ring
    rw [hmat, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine ⟨Set.ext fun l ↦ ?_, ?_, ?_⟩
  · rw [mem_reliableExtrapolationSet_iff, hnorm_eq l, mem_Icc]
    refine ⟨fun hle ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have h2 : (c + l) ^ 2 ≤ r ^ 2 := le_of_mul_le_mul_right (by linarith) hnorm_pos
      have habs : |c + l| ≤ r := by simpa [abs_of_nonneg hr_nonneg] using sq_le_sq.mp h2
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    · have hsq : (c + l) ^ 2 ≤ r ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hr_nonneg]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      linarith [mul_le_mul_of_nonneg_right hsq hnorm_pos.le]
  · rw [hnorm_eq (-c - r), show (c + (-c - r)) ^ 2 = r ^ 2 by ring]; linarith
  · rw [hnorm_eq (-c + r), show (c + (-c + r)) ^ 2 = r ^ 2 by ring]; linarith
end TimeOrderedFlowJacobian

section FrobeniusExtrapolation
open scoped Matrix.Norms.Frobenius
/-- Frobenius-norm companion extrapolation set `I_{ε,F} = {l : ℝ | ‖R_est(l)‖_F ≤ ε}`. -/
def reliableExtrapolationSetFrob {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jh₀ Jh₁ : Matrix ι ι ℝ) (ε : ℝ) : Set ℝ := {l : ℝ | ‖secondOrderResidual Jh₀ Jh₁ l‖ ≤ ε}
theorem reliableExtrapolationSetFrob_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jh₀ Jh₁ : Matrix ι ι ℝ) (ε : ℝ) :
    reliableExtrapolationSetFrob Jh₀ Jh₁ ε = {l : ℝ | ‖secondOrderResidual Jh₀ Jh₁ l‖ ≤ ε} := by rfl
@[simp, grind =] theorem mem_reliableExtrapolationSetFrob_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Jh₀ Jh₁ : Matrix ι ι ℝ} {ε l : ℝ} :
    l ∈ reliableExtrapolationSetFrob Jh₀ Jh₁ ε ↔ ‖secondOrderResidual Jh₀ Jh₁ l‖ ≤ ε := by rfl
/-- Compactness of `reliableExtrapolationSetFrob` and `‖R‖₂ ≤ ‖R‖_F ≤ √N ‖R‖₂` set sandwich. -/
theorem reliableExtrapolationSetFrob_subset_and_superset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Jh₀ Jh₁ : Matrix ι ι ℝ) (ε : ℝ) :
    reliableExtrapolationSetFrob Jh₀ Jh₁ ε ⊆ reliableExtrapolationSet Jh₀ Jh₁ ε ∧
      reliableExtrapolationSet Jh₀ Jh₁ ε ⊆
        reliableExtrapolationSetFrob Jh₀ Jh₁ (Real.sqrt (Fintype.card ι : ℝ) * ε) ∧
      (Jh₁ ^ 2 ≠ 0 → IsCompact (reliableExtrapolationSetFrob Jh₀ Jh₁ ε)) := by
  have hsub : reliableExtrapolationSetFrob Jh₀ Jh₁ ε ⊆ reliableExtrapolationSet Jh₀ Jh₁ ε :=
    fun l hl ↦ le_trans (Matrix.l2_opNorm_le_frobeniusNorm (secondOrderResidual Jh₀ Jh₁ l)) hl
  refine ⟨hsub, fun l hl ↦ le_trans
    (Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm (secondOrderResidual Jh₀ Jh₁ l))
    (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)), fun hJ1 ↦ ?_⟩
  have hcont : Continuous (fun l : ℝ ↦ ‖secondOrderResidual Jh₀ Jh₁ l‖) := by
    simp_rw [secondOrderResidual_eq_quad]; fun_prop
  exact ((isCompact_reliableExtrapolationSet Jh₀ Jh₁ ε).2 hJ1).2.2.of_isClosed_subset
    (isClosed_le hcont continuous_const) hsub
end FrobeniusExtrapolation
end Papers.arxiv_2606_22969
