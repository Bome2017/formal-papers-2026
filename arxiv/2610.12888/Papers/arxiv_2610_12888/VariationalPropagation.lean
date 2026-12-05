module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Sun, "Numerical Smoothness and Error
   Analysis for Evolution Equations", arXiv:2610.12888v1, https://arxiv.org/abs/2610.12888v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Variational Error Propagation and Short-Time Global Error Bounds

Formalization of Chapter 3, Sections 3.3–3.4 of Tong Sun, *Numerical Smoothness and Error Analysis
for Evolution Equations* (`arXiv:2610.12888`), covering the line-averaged Jacobian, exact two-
solution Dyson propagator, commuting matrix exponential reduction, explicit two-solution
counterexample to `(\ref{Propag})`, commutator obstruction for `P_n` in `(\ref{PnPropag})`, discrete
Duhamel global error bound, and tangential/transverse orthonormal frame.

## Main declarations

- `avgJacobian`, `sub_eq_avgJacobian_mulVec`, `continuous_avgJacobian`,
  `sub_eq_linearPropagator_mulVec`: line-averaged Jacobian
  `∫_0^1 f'(θ u(t) + (1 - θ) v(t)) dθ` and exact two-solution variational propagator.
- `linearPropagator_eq_exp_integral_of_commute`, `propag_matrix_exp_ne_sub_actual_sol`,
  `vdp_pnPropag_commutator_obstruction`, `norm_vdp_pnPropag_commutator_mulVec_le`: commuting
  matrix exponential vs. genuine two-solution non-commuting failure of `(\ref{Propag})` and
  `O(τ^3)` commutator discrepancy `(τ^3 / 12) • (A₁ * A₀ - A₀ * A₁)` (`O(τ^6)` on `e₀ = O(τ^3)`).
- `stepPropagationGenMatrix`, `errorPropagationMatrix`: step generator matrix `M` and third-order
  error propagation matrix `P_n = I + M + (1/2) M^2 + (1/6) M^3`.
- `stepPropagatorProd`, `globalError_succ_eq`, `globalError_eq_sum_stepPropagatorProd`,
  `norm_globalError_le_cube`: exact one-step recurrence, discrete Duhamel sum, and `O(τ^3)` bound.
- `euclidNorm2`, `unitTangent`, `unitNormal`, `tangentialError`, `transverseError`,
  `euclidNorm2_sq_eq_tangentialError_sq_add_transverseError_sq`: orthonormal tangential/transverse
  frame and Pythagorean error decomposition.

## Source correspondence

- `chapter03.tex` (lines 242–375): Sections 3.3 and 3.4.

-/

namespace Papers.arxiv_2610_12888

open Set intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

public section
noncomputable section

section VariationalPropagation

private lemma norm_mulVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    ‖M *ᵥ v‖ ≤ (d : ℝ) * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc ‖(M *ᵥ v) i‖ = ‖∑ j : Fin d, M i j * v j‖ := rfl
    _ ≤ ∑ j : Fin d, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hM : ‖M i j‖ ≤ ‖M‖ := by
          rw [Matrix.linfty_opNorm_def]; exact_mod_cast
            (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans
              (Finset.le_sup (f := fun i' ↦ ∑ k : Fin d, ‖M i' k‖₊) (Finset.mem_univ i))
        exact mul_le_mul hM (norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg M)
    _ = (d : ℝ) * ‖M‖ * ‖v‖ := by simp [mul_assoc]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, g i θ) = ∑ i ∈ s, ∫ θ in a..b, g i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    have hsum : IntervalIntegrable (fun x ↦ ∑ i ∈ t, g i x) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum t fun j hj ↦ hg j (Finset.mem_insert_of_mem hj) using 1
      ext x; exact (Finset.sum_apply x t g).symm
    rw [intervalIntegral.integral_add (hg k (Finset.mem_insert_self k t)) hsum,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Line-averaged Jacobian matrix `∫_0^1 f'(θ u(t) + (1 - θ) v(t)) dθ` connecting two trajectories
`u, v : ℝ → Fin d → ℝ` (`chapter03.tex:258`). -/
@[expose] def avgJacobian {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (u v : ℝ → Fin d → ℝ)
    (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ θ in (0 : ℝ)..1, fderiv ℝ f (θ • u t + (1 - θ) • v t) (Pi.single j 1) i

/-- Unfolded matrix definition of `avgJacobian`. -/
theorem avgJacobian_def {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (u v : ℝ → Fin d → ℝ)
    (t : ℝ) :
    avgJacobian f u v t =
      Matrix.of fun i j ↦
        ∫ θ in (0 : ℝ)..1, fderiv ℝ f (θ • u t + (1 - θ) • v t) (Pi.single j 1) i := rfl

/-- Entrywise evaluation of `avgJacobian`. -/
@[simp]
theorem avgJacobian_apply {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (u v : ℝ → Fin d → ℝ)
    (t : ℝ) (i j : Fin d) :
    avgJacobian f u v t i j =
      ∫ θ in (0 : ℝ)..1, fderiv ℝ f (θ • u t + (1 - θ) • v t) (Pi.single j 1) i := rfl

private lemma fderiv_apply_fin_eq_sum {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (w : Fin d → ℝ) (i : Fin d) :
    L w i = ∑ j : Fin d, L (Pi.single j 1) i * w j := by
  have hw : w = ∑ j : Fin d, w j • Pi.single j 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma hasDerivAt_segment_coord {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf : ContDiff ℝ 1 f) (a b : Fin d → ℝ) (i : Fin d) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (s • a + (1 - s) • b) i)
      (fderiv ℝ f (θ • a + (1 - θ) • b) (a - b) i) θ := by
  have h1 := ((hasDerivAt_id θ).smul_const a).add
    (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).smul_const b)
  have hseg : HasDerivAt (fun s : ℝ ↦ s • a + (1 - s) • b) (a - b) θ :=
    h1.congr_deriv (by simp; module)
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (s • a + (1 - s) • b))
      (fderiv ℝ f (θ • a + (1 - θ) • b) (a - b)) θ :=
    ((hf.differentiable one_ne_zero (θ • a + (1 - θ) • b)).hasFDerivAt).comp_hasDerivAt θ hseg
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt).comp_hasDerivAt
    θ hcomp

/-- Fundamental theorem of calculus secant identity
`f(u(t)) - f(v(t)) = avgJacobian f u v t *ᵥ (u(t) - v(t))` (`chapter03.tex:257-258`). -/
theorem sub_eq_avgJacobian_mulVec {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf : ContDiff ℝ 1 f) (u v : ℝ → Fin d → ℝ) (t : ℝ) :
    f (u t) - f (v t) = avgJacobian f u v t *ᵥ (u t - v t) := by
  ext i
  have hcont_fderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hseg_cont : Continuous (fun θ : ℝ ↦ θ • u t + (1 - θ) • v t) :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (s • u t + (1 - s) • v t) i)
        (fderiv ℝ f (θ • u t + (1 - θ) • v t) (u t - v t) i) θ :=
    fun θ _ ↦ hasDerivAt_segment_coord hf (u t) (v t) i θ
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ fderiv ℝ f (θ • u t + (1 - θ) • v t) (u t - v t) i)
      MeasureTheory.volume 0 1 :=
    ((continuous_apply i).comp
      ((hcont_fderiv.comp hseg_cont).clm_apply continuous_const)).intervalIntegrable 0 1
  have hftc : ∫ θ in (0 : ℝ)..1,
      fderiv ℝ f (θ • u t + (1 - θ) • v t) (u t - v t) i = f (u t) i - f (v t) i := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      IntervalIntegrable
        (fun θ : ℝ ↦ fderiv ℝ f (θ • u t + (1 - θ) • v t) (Pi.single j 1) i * (u t - v t) j)
        MeasureTheory.volume 0 1 := fun j _ ↦
    (((continuous_apply i).comp
      ((hcont_fderiv.comp hseg_cont).clm_apply continuous_const)).mul
      continuous_const).intervalIntegrable 0 1
  rw [Pi.sub_apply, ← hftc]
  simp_rw [fun θ ↦ fderiv_apply_fin_eq_sum _ (u t - v t) i]
  rw [intervalIntegral_finset_sum Finset.univ _ 0 1 hint_j]
  simp [Matrix.mulVec, dotProduct, avgJacobian_apply, intervalIntegral.integral_mul_const]

/-- Joint continuity of `t ↦ avgJacobian f u v t` for `C^1` vector fields and continuous
trajectories `u, v`. -/
theorem continuous_avgJacobian {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf : ContDiff ℝ 1 f) {u v : ℝ → Fin d → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (avgJacobian f u v) := by
  refine continuous_matrix fun i j ↦ ?_
  have hcont_fderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hseg : Continuous (fun q : ℝ × ℝ ↦ q.2 • u q.1 + (1 - q.2) • v q.1) :=
    (continuous_snd.smul (hu.comp continuous_fst)).add
      ((continuous_const.sub continuous_snd).smul (hv.comp continuous_fst))
  have hg : Continuous
      (Function.uncurry fun t θ : ℝ ↦ fderiv ℝ f (θ • u t + (1 - θ) • v t) (Pi.single j 1) i) :=
    (continuous_apply i).comp ((hcont_fderiv.comp hseg).clm_apply continuous_const)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1

/-- Exact two-solution variational propagator identity
`u(t) - v(t) = TauCeti.linearPropagator (avgJacobian f u v) t a *ᵥ (u(a) - v(a))`
(`chapter03.tex:256-263`). -/
theorem sub_eq_linearPropagator_mulVec {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hf : ContDiff ℝ 1 f) {u v : ℝ → Fin d → ℝ}
    (hu : ∀ t, HasDerivAt u (f (u t)) t) (hv : ∀ t, HasDerivAt v (f (v t)) t)
    (t a : ℝ) :
    u t - v t = TauCeti.linearPropagator (avgJacobian f u v) t a *ᵥ (u a - v a) := by
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (hu s).continuousAt
  have hcont_v : Continuous v := continuous_iff_continuousAt.mpr fun s ↦ (hv s).continuousAt
  have hA : Continuous (avgJacobian f u v) := continuous_avgJacobian hf hcont_u hcont_v
  have hw : ∀ s, HasDerivAt (fun r ↦ u r - v r) (avgJacobian f u v s *ᵥ (u s - v s)) s := fun s ↦ by
    rw [← sub_eq_avgJacobian_mulVec hf u v s]; exact (hu s).sub (hv s)
  have hwt := TauCeti.eq_dysonSeriesLeft_mulVec hA hw t
  have hwa := TauCeti.eq_dysonSeriesLeft_mulVec hA hw a
  calc u t - v t
      = (TauCeti.dysonSeriesLeft (avgJacobian f u v) t * 1) *ᵥ (u 0 - v 0) := by
          rw [Matrix.mul_one, hwt]
    _ = (TauCeti.dysonSeriesLeft (avgJacobian f u v) t *
          TauCeti.dysonSeries (-avgJacobian f u v) a) *ᵥ
          (TauCeti.dysonSeriesLeft (avgJacobian f u v) a *ᵥ (u 0 - v 0)) := by
          conv_lhs => rw [← TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA a]
          rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = TauCeti.linearPropagator (avgJacobian f u v) t a *ᵥ (u a - v a) := by
          rw [TauCeti.linearPropagator_def, ← hwa]

private lemma commute_integral_left {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {A : ℝ → B} (hA : Continuous A) (x : B)
    (hcomm : ∀ s, Commute x (A s)) (a b : ℝ) :
    Commute x (∫ s in a..b, A s) := by
  unfold Commute SemiconjBy
  let L₁ : B →L[ℝ] B := ContinuousLinearMap.mul ℝ B x
  let L₂ : B →L[ℝ] B := (ContinuousLinearMap.mul ℝ B).flip x
  have h1 : x * (∫ s in a..b, A s) = ∫ s in a..b, x * A s := by
    simpa [L₁] using (L₁.intervalIntegral_comp_comm (hA.intervalIntegrable a b)).symm
  have h2 : (∫ s in a..b, A s) * x = ∫ s in a..b, A s * x := by
    simpa [L₂] using (L₂.intervalIntegral_comp_comm (hA.intervalIntegrable a b)).symm
  rw [h1, h2]
  exact intervalIntegral.integral_congr fun s _ ↦ hcomm s

private lemma hasDerivAt_exp_of_commute {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {F : ℝ → B} {F' : B} {t : ℝ}
    (hF : HasDerivAt F F' t) (hcomm : ∀ s, Commute (F s - F t) (F t)) :
    HasDerivAt (fun s ↦ NormedSpace.exp (F s)) (F' * NormedSpace.exp (F t)) t := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have h0 : HasFDerivAt (NormedSpace.exp : B → B) (ContinuousLinearMap.id ℝ B) 0 := by
    rw [hasFDerivAt_iff_isLittleO]
    have hquad : (fun x : B ↦ (2⁻¹ : ℝ) • x ^ 2) =o[𝓝 (0 : B)] fun x ↦ x := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : B) (mul_pos (by norm_num : (0 : ℝ) < 2) hc)]
        with x hx
      simp only [Metric.mem_ball, dist_zero_right] at hx
      calc ‖(2⁻¹ : ℝ) • x ^ 2‖ = 2⁻¹ * ‖x * x‖ := by simp [norm_smul, sq]
        _ ≤ 2⁻¹ * (‖x‖ * ‖x‖) := by gcongr; exact norm_mul_le x x
        _ ≤ 2⁻¹ * ((2 * c) * ‖x‖) := by gcongr
        _ = c * ‖x‖ := by ring
    have hcube : (fun x : B ↦ ‖x‖ ^ 3) =o[𝓝 (0 : B)] fun x ↦ x := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : B) (lt_min zero_lt_one hc)] with x hx
      simp only [Metric.mem_ball, dist_zero_right, lt_min_iff] at hx
      calc ‖‖x‖ ^ 3‖ = ‖x‖ ^ 2 * ‖x‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]; ring
        _ ≤ 1 * c * ‖x‖ := by gcongr; nlinarith [norm_nonneg x]
        _ = c * ‖x‖ := by ring
    have hcubic : (fun x : B ↦ NormedSpace.exp x - (1 + x + (2⁻¹ : ℝ) • x ^ 2)) =o[𝓝 (0 : B)]
        fun x ↦ x :=
      (NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℝ) (A := B)).trans_isLittleO hcube
    refine (hcubic.add hquad).congr (fun x ↦ ?_) (fun x ↦ (sub_zero x).symm)
    simp only [NormedSpace.exp_zero, ContinuousLinearMap.id_apply]
    abel_nf
  have hcomp : HasDerivAt (fun s ↦ NormedSpace.exp (F s - F t)) F' t := by
    have hsub : HasDerivAt (fun s ↦ F s - F t) F' t := by simpa using hF.sub_const (F t)
    have hsub0 : F t - F t = 0 := sub_self (F t)
    rw [← hsub0] at h0
    exact h0.comp_hasDerivAt t hsub
  have heq : (fun s ↦ NormedSpace.exp (F s)) =
      (fun s ↦ NormedSpace.exp (F s - F t) * NormedSpace.exp (F t)) := by
    ext s; rw [← NormedSpace.exp_add_of_commute (hcomm s), sub_add_cancel]
  rw [heq]
  simpa using hcomp.mul_const (NormedSpace.exp (F t))

/-- **Commuting propagator formula**: when the generator family `A : ℝ → B` is continuous and
pairwise commuting (`∀ s₁ s₂, Commute (A s₁) (A s₂)`), the two-parameter linear propagator
reduces to the exponential of the integral `NormedSpace.exp (∫ χ in a..t, A χ)`
(`chapter03.tex:262`). -/
theorem linearPropagator_eq_exp_integral_of_commute {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {A : ℝ → B} (hA : Continuous A)
    (hcomm : ∀ s₁ s₂, Commute (A s₁) (A s₂)) (t a : ℝ) :
    TauCeti.linearPropagator A t a = NormedSpace.exp (∫ χ in a..t, A χ) := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have hdyson : ∀ r : ℝ,
      TauCeti.dysonSeriesLeft A r = NormedSpace.exp (∫ χ in (0 : ℝ)..r, A χ) := by
    intro r
    let F : ℝ → B := fun s ↦ ∫ χ in (0 : ℝ)..s, A χ
    have hF_deriv : ∀ s : ℝ, HasDerivAt F (A s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 s)
        (hA.stronglyMeasurableAtFilter _ _) hA.continuousAt
    have hF_comm : ∀ s₁ s₂ : ℝ, Commute (F s₁) (F s₂) := fun s₁ s₂ ↦
      commute_integral_left hA (F s₁)
        (fun χ ↦ (commute_integral_left hA (A χ) (fun χ' ↦ hcomm χ χ') 0 s₁).symm) 0 s₂
    have hexp_deriv : ∀ s : ℝ,
        HasDerivAt (fun u ↦ NormedSpace.exp (F u)) (A s * NormedSpace.exp (F s)) s :=
      fun s ↦ hasDerivAt_exp_of_commute (hF_deriv s) (fun u ↦ (hF_comm u s).sub_left (hF_comm s s))
    have h0 : NormedSpace.exp (F 0) = 1 := by simp [F]
    simpa [F, h0] using (TauCeti.eq_dysonSeriesLeft_mul hA hexp_deriv r).symm
  have hneg_comm : Commute (∫ χ in (0 : ℝ)..t, A χ) (-(∫ χ in (0 : ℝ)..a, A χ)) :=
    (commute_integral_left hA (∫ χ in (0 : ℝ)..t, A χ)
      (fun χ ↦ (commute_integral_left hA (A χ) (fun χ' ↦ hcomm χ χ') 0 t).symm) 0 a).neg_right
  have hdyson_neg :
      TauCeti.dysonSeries (-A) a = NormedSpace.exp (-(∫ χ in (0 : ℝ)..a, A χ)) := by
    have hinv : TauCeti.dysonSeriesLeft A a * TauCeti.dysonSeries (-A) a = 1 :=
      TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA a
    rw [hdyson a] at hinv
    have hexp_inv : NormedSpace.exp (-(∫ χ in (0 : ℝ)..a, A χ)) *
        NormedSpace.exp (∫ χ in (0 : ℝ)..a, A χ) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
        NormedSpace.exp_zero]
    calc TauCeti.dysonSeries (-A) a
        = (NormedSpace.exp (-(∫ χ in (0 : ℝ)..a, A χ)) *
            NormedSpace.exp (∫ χ in (0 : ℝ)..a, A χ)) * TauCeti.dysonSeries (-A) a := by
          rw [hexp_inv, one_mul]
      _ = NormedSpace.exp (-(∫ χ in (0 : ℝ)..a, A χ)) := by rw [mul_assoc, hinv, mul_one]
  rw [TauCeti.linearPropagator_def, hdyson t, hdyson_neg,
    ← NormedSpace.exp_add_of_commute hneg_comm, ← sub_eq_add_neg,
    intervalIntegral.integral_interval_sub_left (hA.intervalIntegrable 0 t)
      (hA.intervalIntegrable 0 a)]

private lemma integral_lin_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (X₀ X₁ : E) (t : ℝ) :
    (∫ χ in (0 : ℝ)..t, (X₀ + χ • X₁)) = t • X₀ + (t ^ 2 / 2 : ℝ) • X₁ := by
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ X₀) MeasureTheory.volume 0 t :=
    continuous_const.intervalIntegrable 0 t
  have hi1 : IntervalIntegrable (fun χ : ℝ ↦ χ • X₁) MeasureTheory.volume 0 t :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const, sub_zero,
    intervalIntegral.integral_smul_const, integral_id]
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]

/-- **Explicit two-solution counterexample to `(\ref{Propag})` (`chapter03.tex:261-263`)**:
there exist a `C^⊤` autonomous vector field `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` and two global
classical solutions `u, v : ℝ → Fin 2 → ℝ` of `w' = f(w)` such that at `t = 1`,
`u 1 - v 1 ≠ NormedSpace.exp (∫ χ in (0 : ℝ)..1, avgJacobian f u v χ) *ᵥ (u 0 - v 0)`.
Hence the naive matrix exponential formula `(\ref{Propag})` fails in dimension `≥ 2` when
`avgJacobian` does not commute across times, whereas `sub_eq_linearPropagator_mulVec` holds
unconditionally. -/
theorem propag_matrix_exp_ne_sub_actual_sol :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u v : ℝ → Fin 2 → ℝ),
      ContDiff ℝ ⊤ f ∧
      (∀ t : ℝ, HasDerivAt u (f (u t)) t) ∧
      (∀ t : ℝ, HasDerivAt v (f (v t)) t) ∧
      u 1 - v 1 ≠
        NormedSpace.exp (∫ χ in (0 : ℝ)..1, avgJacobian f u v χ) *ᵥ (u 0 - v 0) := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w ↦ ![1, 3 * (w 0) ^ 2 + w 1]
  let u : ℝ → Fin 2 → ℝ := fun t ↦ ![t, -3 * t ^ 2 - 6 * t - 6]
  let v : ℝ → Fin 2 → ℝ := fun t ↦ ![t + 1, -3 * (t + 1) ^ 2 - 6 * (t + 1) - 6]
  have h0 : ContDiff ℝ ⊤ (fun w : Fin 2 → ℝ ↦ w 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have h1 : ContDiff ℝ ⊤ (fun w : Fin 2 → ℝ ↦ w 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hf_smooth : ContDiff ℝ ⊤ f := by
    rw [contDiff_pi]; intro i; fin_cases i
    · simpa [f] using contDiff_const
    · simpa [f] using ((contDiff_const.mul (h0.pow 2)).add h1)
  have hu : ∀ t : ℝ, HasDerivAt u (f (u t)) t := fun t ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_id' t
    · have hsq := ((hasDerivAt_id' t).pow 2).const_mul (-3 : ℝ)
      have hlin := (hasDerivAt_id' t).const_mul (6 : ℝ)
      exact ((hsq.sub hlin).sub (hasDerivAt_const t (6 : ℝ))).congr_deriv
        (by dsimp [f]; simp [u]; ring)
  have hv : ∀ t : ℝ, HasDerivAt v (f (v t)) t := fun t ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact (hasDerivAt_id' t).add_const (1 : ℝ)
    · have hsq := (((hasDerivAt_id' t).add_const (1 : ℝ)).pow 2).const_mul (-3 : ℝ)
      have hlin := ((hasDerivAt_id' t).add_const (1 : ℝ)).const_mul (6 : ℝ)
      exact ((hsq.sub hlin).sub (hasDerivAt_const t (6 : ℝ))).congr_deriv
        (by dsimp [f]; simp [v]; ring)
  have hfderiv : ∀ w z : Fin 2 → ℝ, fderiv ℝ f w z = ![0, 6 * w 0 * z 0 + z 1] := by
    intro w z
    have hw0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) w :=
      hasFDerivAt_apply 0 w
    have hw1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) w :=
      hasFDerivAt_apply 1 w
    have hf0 : HasFDerivAt (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) w :=
      hasFDerivAt_const (1 : ℝ) w
    have hf1 := ((hw0.pow 2).const_mul (3 : ℝ)).add hw1
    have hfd : HasFDerivAt f
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)
          else (3 : ℝ) • (((2 : ℕ) • w 0 ^ (2 - 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) w := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · simpa [f] using hf0
      · dsimp; exact hf1
    rw [hfd.fderiv]; ext i; fin_cases i
    · simp
    · simp; ring
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![3, 1]]
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![6, 0]]
  have hA : ∀ χ : ℝ, avgJacobian f u v χ = B₀ + χ • B₁ := by
    intro χ; ext i j; rw [avgJacobian_apply]
    simp_rw [hfderiv]
    fin_cases i <;> fin_cases j <;> dsimp
    · simp [B₀, B₁]
    · simp [B₀, B₁]
    · have hcongr : (∫ θ in (0 : ℝ)..1,
            6 * (θ * u χ 0 + (1 - θ) * v χ 0) * (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0 +
              (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1) =
          ∫ θ in (0 : ℝ)..1, 6 * (χ + 1 - θ) :=
        intervalIntegral.integral_congr fun θ _ ↦ by simp [u, v]; ring
      rw [hcongr]
      have hderiv_θ : ∀ θ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ 6 * (χ + 1) * s - 3 * s ^ 2) (6 * (χ + 1 - θ)) θ := by
        intro θ _
        exact (((hasDerivAt_id' θ).const_mul (6 * (χ + 1))).sub
          (((hasDerivAt_id' θ).pow 2).const_mul (3 : ℝ))).congr_deriv (by simp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_θ
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      simp [B₀, B₁]; ring
    · have hcongr : (∫ θ in (0 : ℝ)..1,
            6 * (θ * u χ 0 + (1 - θ) * v χ 0) * (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0 +
              (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 1) =
          ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_congr fun θ _ ↦ by simp
      rw [hcongr, intervalIntegral.integral_const]; simp [B₀, B₁]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![6, 1]]
  have hInt : (∫ χ in (0 : ℝ)..1, avgJacobian f u v χ) = B := by
    simp_rw [hA]
    rw [integral_lin_poly B₀ B₁ 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, B₀, B₁]; norm_num
  have hB_idem : B * B = B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_pow : ∀ k : ℕ, B ^ (k + 1) = B := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hB_idem]
  have hexpB : NormedSpace.exp B = (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.exp 1 - 1) • B := by
    let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
    have hsumm : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • B ^ n) :=
      NormedSpace.expSeries_summable' B
    have hsumm_real : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹) := by
      simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial (1 : ℝ)
    have hexp1 : Real.exp 1 = 1 + ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      simpa [Nat.factorial] using hsumm_real.tsum_eq_zero_add
    have htail_coeff : ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ = Real.exp 1 - 1 := by linarith
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [hsumm.tsum_eq_zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
    congr 1
    have hfun : (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ • B ^ (k + 1)) =
        fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ • B := funext fun k ↦ by rw [hB_pow k]
    have hsm := ((hsumm_real.comp_injective Nat.succ_injective).hasSum.smul_const B).tsum_eq
    simp only [Function.comp_def] at hsm
    rw [hfun, hsm, htail_coeff]
  refine ⟨f, u, v, hf_smooth, hu, hv, fun heq ↦ ?_⟩
  rw [hInt, hexpB] at heq
  have hcoord1 := congr_fun heq 1
  have h1_u : (u 1 - v 1) 1 = 15 := by simp [u, v]; ring
  have h1_exp : (((1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.exp 1 - 1) • B) *ᵥ (u 0 - v 0)) 1 =
      3 * Real.exp 1 + 6 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, B, u, v]
    ring
  rw [h1_u, h1_exp] at hcoord1
  linarith [Real.exp_one_lt_d9]

/-- **Commutator obstruction for `P_n` (`\ref{PnPropag}`)**: for a linear matrix path
`A(s) = A₀ + s • A₁` on `[0, τ]`, the exact second-order Dyson/Picard term
`(τ^2 / 2) • A₀^2 + (τ^3 / 6) • (A₀ * A₁) + (τ^3 / 3) • (A₁ * A₀) + (τ^4 / 8) • A₁^2` differs
from `(1 / 2 : ℝ) • M^2` (where `M = τ • A₀ + (τ^2 / 2) • A₁`) by the `O(τ^3)` commutator
`(τ^3 / 12) • (A₁ * A₀ - A₀ * A₁)`, which vanishes iff `Commute A₁ A₀` and has `O(τ^6)` norm
when acting on an `O(τ^3)` initial error `e₀`. -/
theorem vdp_pnPropag_commutator_obstruction {B : Type*} [Ring B] [Module ℝ B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] (A₀ A₁ : B) (τ : ℝ) :
    ((τ ^ 2 / 2 : ℝ) • A₀ ^ 2 + (τ ^ 3 / 6 : ℝ) • (A₀ * A₁) +
        (τ ^ 3 / 3 : ℝ) • (A₁ * A₀) + (τ ^ 4 / 8 : ℝ) • A₁ ^ 2) -
      (1 / 2 : ℝ) • (τ • A₀ + (τ ^ 2 / 2 : ℝ) • A₁) ^ 2 =
      (τ ^ 3 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁) := by
  simp only [sq, add_mul, mul_add, smul_add, smul_sub, smul_mul_smul_comm, smul_smul]; module

/-- **Order-`τ^6` error bound against an `O(τ^3)` initial error**: multiplying the `O(τ^3)`
commutator discrepancy `(τ^3 / 12) • (A₁ * A₀ - A₀ * A₁)` by an initial error vector `e₀` with
`‖e₀‖ ≤ C * |τ| ^ 3` yields an `O(|τ|^6)` remainder (`chapter03.tex:318-319`). -/
theorem norm_vdp_pnPropag_commutator_mulVec_le {d : ℕ}
    (A₀ A₁ : Matrix (Fin d) (Fin d) ℝ) {e₀ : Fin d → ℝ} {C τ : ℝ}
    (he₀ : ‖e₀‖ ≤ C * |τ| ^ 3) :
    ‖((τ ^ 3 / 12 : ℝ) • (A₁ * A₀ - A₀ * A₁)) *ᵥ e₀‖ ≤
      ((d : ℝ) * C / 12) * ‖A₁ * A₀ - A₀ * A₁‖ * |τ| ^ 6 := by
  rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
    show |(12 : ℝ)| = 12 by norm_num]
  calc (|τ| ^ 3 / 12) * ‖(A₁ * A₀ - A₀ * A₁) *ᵥ e₀‖
      ≤ (|τ| ^ 3 / 12) * ((d : ℝ) * ‖A₁ * A₀ - A₀ * A₁‖ * ‖e₀‖) := by
        gcongr; exact norm_mulVec_le _ _
    _ ≤ (|τ| ^ 3 / 12) * ((d : ℝ) * ‖A₁ * A₀ - A₀ * A₁‖ * (C * |τ| ^ 3)) := by gcongr
    _ = ((d : ℝ) * C / 12) * ‖A₁ * A₀ - A₀ * A₁‖ * |τ| ^ 6 := by ring

/-- Step generator matrix `M = τ f'(u) + (τ^2 / 2) f''(u) f(u) + (τ^3 / 6) [f'''(u)(f(u), f(u)) +
f''(u)(f'(u) f(u))]` (`chapter03.tex:296-298`). -/
@[expose] def stepPropagationGenMatrix {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (τ : ℝ)
    (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let J : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x ↦
    Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single j 1) i
  let J1 : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x ↦
    Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ J y i j) x (f x)
  let J2 : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x ↦
    Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ J1 y i j) x (f x)
  τ • J u + (τ ^ 2 / 2 : ℝ) • J1 u + (τ ^ 3 / 6 : ℝ) • J2 u

/-- Unfolded definition of `stepPropagationGenMatrix`. -/
theorem stepPropagationGenMatrix_def {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (τ : ℝ)
    (u : Fin d → ℝ) : stepPropagationGenMatrix f τ u =
      let J : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x ↦
        Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single j 1) i
      let J1 : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x ↦
        Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ J y i j) x (f x)
      let J2 : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x ↦
        Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ J1 y i j) x (f x)
      τ • J u + (τ ^ 2 / 2 : ℝ) • J1 u + (τ ^ 3 / 6 : ℝ) • J2 u := rfl

/-- Third-order error propagation matrix `P_n = I + M + (1 / 2) M^2 + (1 / 6) M^3`
(`chapter03.tex:306`, `\ref{PnPropag}`). -/
@[expose] def errorPropagationMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := 1 + M + (1 / 2 : ℝ) • M ^ 2 + (1 / 6 : ℝ) • M ^ 3

/-- Unfolded definition of `errorPropagationMatrix`. -/
theorem errorPropagationMatrix_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    errorPropagationMatrix M = 1 + M + (1 / 2 : ℝ) • M ^ 2 + (1 / 6 : ℝ) • M ^ 3 := rfl

/-- At zero generator `M = 0`, `errorPropagationMatrix 0 = 1`. -/
@[simp] theorem errorPropagationMatrix_zero {d : ℕ} :
    errorPropagationMatrix (0 : Matrix (Fin d) (Fin d) ℝ) = 1 := by simp [errorPropagationMatrix]

end VariationalPropagation

/-! ### Short-Time Global Error Recurrence and Tangential/Transverse Projections -/

section ShortTimeGlobalError

/-- Consecutive product `∏_{i=k}^n P_i = P_n * P_{n-1} * ... * P_k` of step propagation matrices
(`1` when `n < k`) (`chapter03.tex:339, 343`). -/
@[expose] def stepPropagatorProd {d : ℕ} (P : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0, k => if k = 0 then P 0 else 1
  | n + 1, k => if k ≤ n + 1 then P (n + 1) * stepPropagatorProd P n k else 1

/-- Unfolded definition of `stepPropagatorProd` at `n = 0`. -/
@[simp] theorem stepPropagatorProd_zero {d : ℕ} (P : ℕ → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    stepPropagatorProd P 0 k = if k = 0 then P 0 else 1 := rfl

/-- Unfolded definition of `stepPropagatorProd` at `n + 1`. -/
@[simp] theorem stepPropagatorProd_succ {d : ℕ} (P : ℕ → Matrix (Fin d) (Fin d) ℝ) (n k : ℕ) :
    stepPropagatorProd P (n + 1) k =
      if k ≤ n + 1 then P (n + 1) * stepPropagatorProd P n k else 1 := rfl

/-- When `n < k`, the empty step-matrix product `stepPropagatorProd P n k` equals `1`. -/
theorem stepPropagatorProd_of_gt {d : ℕ} (P : ℕ → Matrix (Fin d) (Fin d) ℝ) {n k : ℕ}
    (hk : n < k) : stepPropagatorProd P n k = 1 := by
  cases n with | zero => simp [Nat.ne_of_gt hk] | succ m => simp [Nat.not_le_of_gt hk]

/-- Single-step product `stepPropagatorProd P n n = P n`. -/
@[simp] theorem stepPropagatorProd_self {d : ℕ} (P : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    stepPropagatorProd P n n = P n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [stepPropagatorProd_succ, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      stepPropagatorProd_of_gt P (Nat.lt_succ_self m), Matrix.mul_one]

/-- Exact one-step global error decomposition
`e_{n+1} = P_n *ᵥ e_n + ξ_{n+1} + r_{n+1}` (`chapter03.tex:329-336`, `\ref{globalErrorEndStep}`),
where `e_n = u(t_n) - u_N(n)`, `ξ_{n+1} = ũ_{n+1} - u_N(n+1)`, and
`r_{n+1} = (u(t_{n+1}) - ũ_{n+1}) - P_n *ᵥ e_n`. -/
theorem globalError_succ_eq {d : ℕ} (u_exact u_tilde u_num : ℕ → Fin d → ℝ)
    (P : ℕ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    u_exact (n + 1) - u_num (n + 1) =
      P n *ᵥ (u_exact n - u_num n) + (u_tilde (n + 1) - u_num (n + 1)) +
        ((u_exact (n + 1) - u_tilde (n + 1)) - P n *ᵥ (u_exact n - u_num n)) := by abel

/-- Unrolled finite-sum discrete Duhamel formula (`\ref{propagation}`, `chapter03.tex:339`):
`e_{n+1} = (∑ k ∈ Icc 1 (n + 1), (∏_{i=k}^n P_i) *ᵥ (ξ_k + r_k)) + (∏_{i=0}^n P_i) *ᵥ e_0`. -/
theorem globalError_eq_sum_stepPropagatorProd {d : ℕ}
    (e ξ r : ℕ → Fin d → ℝ) (P : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hrec : ∀ m : ℕ, e (m + 1) = P m *ᵥ e m + ξ (m + 1) + r (m + 1)) (n : ℕ) :
    e (n + 1) = (∑ k ∈ Finset.Icc 1 (n + 1), stepPropagatorProd P n k *ᵥ (ξ k + r k)) +
      stepPropagatorProd P n 0 *ᵥ e 0 := by
  induction n with
  | zero =>
    rw [Finset.Icc_self, Finset.sum_singleton, stepPropagatorProd_of_gt P Nat.zero_lt_one,
      Matrix.one_mulVec, stepPropagatorProd_self, hrec 0]; abel
  | succ m ih =>
    rw [hrec (m + 1), ih, Matrix.mulVec_add, Matrix.mulVec_sum]
    have he0 : P (m + 1) *ᵥ (stepPropagatorProd P m 0 *ᵥ e 0) =
        stepPropagatorProd P (m + 1) 0 *ᵥ e 0 := by
      rw [Matrix.mulVec_mulVec, stepPropagatorProd_succ,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h)]
    have hsum :
        ∑ k ∈ Finset.Icc 1 (m + 1), P (m + 1) *ᵥ (stepPropagatorProd P m k *ᵥ (ξ k + r k)) =
          ∑ k ∈ Finset.Icc 1 (m + 1), stepPropagatorProd P (m + 1) k *ᵥ (ξ k + r k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Matrix.mulVec_mulVec, stepPropagatorProd_succ,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp hk).2 h)]
    rw [he0, hsum, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
      stepPropagatorProd_of_gt P (Nat.lt_succ_self (m + 1)), Matrix.one_mulVec]; abel

/-- Uniform `O(τ^3)` short-time global error bound (`chapter03.tex:343`): if the products
`∏_{i=k}^n P_i` are uniformly bounded by `M_P`, `‖e_0‖ ≤ C₀ * τ^3`, and
`‖ξ_k + r_k‖ ≤ C₁ * τ^4` on `1 ≤ k ≤ n + 1` with `(n + 1) * τ ≤ T`, then
`‖e_{n+1}‖ ≤ d * M_P * (C₁ * T + C₀) * τ^3`. -/
theorem norm_globalError_le_cube {d : ℕ}
    (e ξ r : ℕ → Fin d → ℝ) (P : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hrec : ∀ m : ℕ, e (m + 1) = P m *ᵥ e m + ξ (m + 1) + r (m + 1))
    {M_P C₀ C₁ τ T : ℝ} {n : ℕ} (hτ : 0 ≤ τ) (hC₁ : 0 ≤ C₁) (hMP : 0 ≤ M_P)
    (hT : ((n + 1 : ℕ) : ℝ) * τ ≤ T)
    (hprod : ∀ k ≤ n + 1, ‖stepPropagatorProd P n k‖ ≤ M_P)
    (he₀ : ‖e 0‖ ≤ C₀ * τ ^ 3)
    (hloc : ∀ k ∈ Finset.Icc 1 (n + 1), ‖ξ k + r k‖ ≤ C₁ * τ ^ 4) :
    ‖e (n + 1)‖ ≤ (d : ℝ) * M_P * (C₁ * T + C₀) * τ ^ 3 := by
  rw [globalError_eq_sum_stepPropagatorProd e ξ r P hrec n]
  have hsum_le :
      ‖∑ k ∈ Finset.Icc 1 (n + 1), stepPropagatorProd P n k *ᵥ (ξ k + r k)‖ ≤
        ((n + 1 : ℕ) : ℝ) * ((d : ℝ) * M_P * (C₁ * τ ^ 4)) := by
    calc ‖∑ k ∈ Finset.Icc 1 (n + 1), stepPropagatorProd P n k *ᵥ (ξ k + r k)‖
        ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ‖stepPropagatorProd P n k *ᵥ (ξ k + r k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 (n + 1), (d : ℝ) * M_P * (C₁ * τ ^ 4) := by
          refine Finset.sum_le_sum fun k hk ↦ (norm_mulVec_le _ _).trans ?_
          simp only [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hprod k (Finset.mem_Icc.mp hk).2) (hloc k hk) (norm_nonneg _) hMP)
            (Nat.cast_nonneg d)
      _ = ((n + 1 : ℕ) : ℝ) * ((d : ℝ) * M_P * (C₁ * τ ^ 4)) := by simp [Nat.card_Icc]
  have he₀_le : ‖stepPropagatorProd P n 0 *ᵥ e 0‖ ≤ (d : ℝ) * M_P * (C₀ * τ ^ 3) := by
    refine (norm_mulVec_le _ _).trans ?_
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hprod 0 (Nat.zero_le _)) he₀ (norm_nonneg _) hMP) (Nat.cast_nonneg d)
  calc ‖_ + _‖ ≤ ‖∑ k ∈ Finset.Icc 1 (n + 1), stepPropagatorProd P n k *ᵥ (ξ k + r k)‖ +
          ‖stepPropagatorProd P n 0 *ᵥ e 0‖ := norm_add_le _ _
    _ ≤ ((n + 1 : ℕ) : ℝ) * ((d : ℝ) * M_P * (C₁ * τ ^ 4)) + (d : ℝ) * M_P * (C₀ * τ ^ 3) :=
        add_le_add hsum_le he₀_le
    _ = (d : ℝ) * M_P * C₁ * (((n + 1 : ℕ) : ℝ) * τ) * τ ^ 3 + (d : ℝ) * M_P * C₀ * τ ^ 3 := by ring
    _ ≤ (d : ℝ) * M_P * C₁ * T * τ ^ 3 + (d : ℝ) * M_P * C₀ * τ ^ 3 := by gcongr
    _ = (d : ℝ) * M_P * (C₁ * T + C₀) * τ ^ 3 := by ring

/-- Euclidean `ℓ^2` norm `√(v_0^2 + v_1^2)` on `Fin 2 → ℝ` (`chapter03.tex:367`). -/
@[expose] def euclidNorm2 (v : Fin 2 → ℝ) : ℝ := Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2)

/-- Unfolded definition of `euclidNorm2`. -/
theorem euclidNorm2_def (v : Fin 2 → ℝ) : euclidNorm2 v = Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2) := rfl

/-- Square of `euclidNorm2`. -/
@[simp] theorem euclidNorm2_sq (v : Fin 2 → ℝ) : (euclidNorm2 v) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Positivity of `euclidNorm2 v` for `v ≠ 0`. -/
theorem euclidNorm2_pos {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < euclidNorm2 v := by
  refine Real.sqrt_pos.mpr ?_
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h; exact hv (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  rcases hne with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
  · linarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1]

/-- Unit tangent vector `[f₁, f₂] = ‖v‖⁻¹ • v` at `v ∈ Fin 2 → ℝ` (`chapter03.tex:367`). -/
@[expose] def unitTangent (v : Fin 2 → ℝ) : Fin 2 → ℝ := (euclidNorm2 v)⁻¹ • v

/-- Unfolded definition of `unitTangent`. -/
theorem unitTangent_def (v : Fin 2 → ℝ) : unitTangent v = (euclidNorm2 v)⁻¹ • v := rfl

/-- Unit transverse normal vector `[f₂, -f₁]` orthogonal to `unitTangent v`
(`chapter03.tex:369`). -/
@[expose] def unitNormal (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![unitTangent v 1, -unitTangent v 0]

/-- Unfolded definition of `unitNormal`. -/
theorem unitNormal_def (v : Fin 2 → ℝ) : unitNormal v = ![unitTangent v 1, -unitTangent v 0] := rfl

/-- Tangential error component `e_n^T = [f₁, f₂] · e` (`chapter03.tex:367`). -/
@[expose] def tangentialError (v e : Fin 2 → ℝ) : ℝ := dotProduct (unitTangent v) e

/-- Unfolded definition of `tangentialError`. -/
theorem tangentialError_def (v e : Fin 2 → ℝ) :
    tangentialError v e = dotProduct (unitTangent v) e := rfl

/-- Transverse error component `e_n^P = [f₂, -f₁] · e` (`chapter03.tex:369`). -/
@[expose] def transverseError (v e : Fin 2 → ℝ) : ℝ := dotProduct (unitNormal v) e

/-- Unfolded definition of `transverseError`. -/
theorem transverseError_def (v e : Fin 2 → ℝ) :
    transverseError v e = dotProduct (unitNormal v) e := rfl

/-- Orthogonality `unitTangent v · unitNormal v = 0` (`chapter03.tex:369`). -/
theorem unitTangent_dot_unitNormal (v : Fin 2 → ℝ) :
    dotProduct (unitTangent v) (unitNormal v) = 0 := by
  simp [dotProduct, Fin.sum_univ_two, unitNormal]; ring

/-- Euclidean unit norm of `unitTangent v` for `v ≠ 0`. -/
theorem euclidNorm2_unitTangent {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    euclidNorm2 (unitTangent v) = 1 := by
  have hn : euclidNorm2 v ≠ 0 := ne_of_gt (euclidNorm2_pos hv)
  rw [euclidNorm2_def, unitTangent_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hsq : ((euclidNorm2 v)⁻¹ * v 0) ^ 2 + ((euclidNorm2 v)⁻¹ * v 1) ^ 2 = 1 := by
    calc ((euclidNorm2 v)⁻¹ * v 0) ^ 2 + ((euclidNorm2 v)⁻¹ * v 1) ^ 2
        = ((euclidNorm2 v) ^ 2)⁻¹ * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
      _ = ((v 0) ^ 2 + (v 1) ^ 2)⁻¹ * ((v 0) ^ 2 + (v 1) ^ 2) := by rw [euclidNorm2_sq]
      _ = 1 := inv_mul_cancel₀ (by rw [← euclidNorm2_sq]; exact pow_ne_zero 2 hn)
  rw [hsq, Real.sqrt_one]

/-- Euclidean unit norm of `unitNormal v` for `v ≠ 0`. -/
theorem euclidNorm2_unitNormal {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    euclidNorm2 (unitNormal v) = 1 := by
  have ht : Real.sqrt ((unitTangent v 0) ^ 2 + (unitTangent v 1) ^ 2) = 1 :=
    euclidNorm2_unitTangent hv
  rw [euclidNorm2_def]
  have hsum : (unitNormal v 0) ^ 2 + (unitNormal v 1) ^ 2 =
      (unitTangent v 0) ^ 2 + (unitTangent v 1) ^ 2 := by
    simp only [unitNormal, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]; ring
  rwa [hsum]

/-- Orthogonal basis expansion `e = tangentialError v e • unitTangent v + transverseError v e •
unitNormal v` at any nonzero velocity `v ≠ 0`. -/
theorem eq_tangentialError_smul_add_transverseError_smul {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (e : Fin 2 → ℝ) :
    e = tangentialError v e • unitTangent v + transverseError v e • unitNormal v := by
  have hn : euclidNorm2 v ≠ 0 := ne_of_gt (euclidNorm2_pos hv)
  have hsq : (v 0) ^ 2 + (v 1) ^ 2 = (euclidNorm2 v) ^ 2 := (euclidNorm2_sq v).symm
  ext i; fin_cases i <;>
    (simp [tangentialError, transverseError, unitTangent, unitNormal, dotProduct,
      Fin.sum_univ_two]; field_simp [hn]; rw [← hsq]; ring)

/-- Pythagorean decomposition `(euclidNorm2 e)^2 = (tangentialError v e)^2 +
(transverseError v e)^2` (`chapter03.tex:367-369`). -/
theorem euclidNorm2_sq_eq_tangentialError_sq_add_transverseError_sq {v : Fin 2 → ℝ}
    (hv : v ≠ 0) (e : Fin 2 → ℝ) :
    (euclidNorm2 e) ^ 2 = (tangentialError v e) ^ 2 + (transverseError v e) ^ 2 := by
  have hn : euclidNorm2 v ≠ 0 := ne_of_gt (euclidNorm2_pos hv)
  have hsq : (v 0) ^ 2 + (v 1) ^ 2 = (euclidNorm2 v) ^ 2 := (euclidNorm2_sq v).symm
  rw [euclidNorm2_sq]
  simp only [tangentialError, transverseError, unitTangent, unitNormal, dotProduct,
    Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hn]; nlinarith

end ShortTimeGlobalError

end
end
end Papers.arxiv_2610_12888
