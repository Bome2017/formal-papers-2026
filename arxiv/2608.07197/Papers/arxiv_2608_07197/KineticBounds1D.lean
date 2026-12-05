module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.KineticCommutators1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Weighted Integral, Derivative, and Source Estimates in 1D-1V

Supporting weighted derivative, Leibniz, transport, and source-derivative bounds for the two-pass
bootstrap proof of Lemma `lem:ge_estimate_1d` (Appendix A of `arXiv:2608.07197`).

## Main declarations

- `contDiff_deriv_of_succ`, `abs_le_norm_iteratedFDeriv0`, `abs_deriv_le_norm_iteratedFDeriv1`.
- `abs_integral_pow_mul_le_pi`, `hasDerivAt_integral_pow_mul_of_weighted`,
  `integral_pow_mul_eq_zero_of_deriv`.
- `abs_intervalIntegral_sq_mul_le`, `hasDerivAt_intervalIntegral_sq_mul`.
- `weightedTransportOp1D_le`, `microSigma1D_derivs_weighted`, `o_M_sq_of_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport MeasureTheory Filter Real Topology
open scoped ContDiff Interval

section Bounds1D

/-- Directional derivative of a `C^{m+1}` function stays `C^m`. -/
theorem contDiff_fderiv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {m : ℕ} (hF : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F) (e : E) :
    ContDiff ℝ (m : WithTop ℕ∞) (fun q ↦ fderiv ℝ F q e) :=
  (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp (hF.fderiv_right (by norm_cast))

/-- Norm bound on iterated directional derivative. -/
theorem norm_iteratedFDeriv_dir_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {k : ℕ} (hF : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F) (e p : E) :
    ‖iteratedFDeriv ℝ k (fun q ↦ fderiv ℝ F q e) p‖ ≤ ‖e‖ * ‖iteratedFDeriv ℝ (k + 1) F p‖ :=
  ((ContinuousLinearMap.apply ℝ ℝ e).norm_iteratedFDeriv_comp_left
    ((hF.fderiv_right (m := k) (by norm_cast)).contDiffAt (x := p))
    (le_rfl : (k : WithTop ℕ∞) ≤ k)).trans <| by
      rw [norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e)
        fun L ↦ by simpa [mul_comm] using L.le_opNorm e) (norm_nonneg _)

/-- Directional Fréchet derivative bound `|Df(p)e| ≤ ‖e‖ * ‖D^1 f(p)‖`. -/
theorem abs_fderiv_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (e p : E) : |fderiv ℝ F p e| ≤ ‖e‖ * ‖iteratedFDeriv ℝ 1 F p‖ := by
  rw [norm_iteratedFDeriv_one, ← Real.norm_eq_abs]
  simpa [mul_comm] using (fderiv ℝ F p).le_opNorm e

private lemma deriv_eq_fd1 (f : ℝ → ℝ) : deriv f = fun y ↦ fderiv ℝ f y 1 :=
  funext fun y ↦ by rw [fderiv_eq_smul_deriv]; simp

/-- `HasDerivAt` from `ContDiff ℝ 1`. -/
theorem hasDerivAt_of_contDiff1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiable (by decide) x).hasDerivAt

/-- `ContDiff` regularity of `deriv f` from `ContDiff ℝ (m + 1) f`. -/
theorem contDiff_deriv_of_succ {f : ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f) : ContDiff ℝ (m : WithTop ℕ∞) (deriv f) := by
  rw [deriv_eq_fd1]; exact contDiff_fderiv_dir hf 1

/-- Zeroth-order iterated derivative norm bound. -/
theorem abs_le_norm_iteratedFDeriv0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : |f x| ≤ ‖iteratedFDeriv ℝ 0 f x‖ := by
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]

/-- First-order derivative bound `|deriv f x| ≤ ‖D^1 f(x)‖`. -/
theorem abs_deriv_le_norm_iteratedFDeriv1 (f : ℝ → ℝ) (x : ℝ) :
    |deriv f x| ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [deriv_eq_fd1]; simpa using abs_fderiv_apply_le (F := f) 1 x

/-- Second-order derivative bound `|deriv (deriv f) x| ≤ ‖D^2 f(x)‖`. -/
theorem abs_deriv2_le_norm_iteratedFDeriv2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    |deriv (deriv f) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ :=
  (abs_deriv_le_norm_iteratedFDeriv1 (deriv f) x).trans <| by
    rw [deriv_eq_fd1]; simpa using norm_iteratedFDeriv_dir_le (k := 1) hf 1 x

/-- Third-order derivative bound `|deriv (deriv (deriv f)) x| ≤ ‖D^3 f(x)‖`. -/
theorem abs_deriv3_le_norm_iteratedFDeriv3 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    |deriv (deriv (deriv f)) x| ≤ ‖iteratedFDeriv ℝ 3 f x‖ :=
  (abs_deriv2_le_norm_iteratedFDeriv2 (contDiff_deriv_of_succ (m := 2) hf) x).trans <| by
    rw [deriv_eq_fd1]; simpa using norm_iteratedFDeriv_dir_le (k := 2) hf 1 x

/-- First directional derivative `fderiv ℝ F p e₁` on `ℝ × ℝ`. -/
noncomputable abbrev dirDeriv1 (F : ℝ × ℝ → ℝ) (e₁ p : ℝ × ℝ) : ℝ := fderiv ℝ F p e₁

/-- Second directional derivative `fderiv ℝ (dirDeriv1 F e₁) p e₂` on `ℝ × ℝ`. -/
noncomputable abbrev dirDeriv2 (F : ℝ × ℝ → ℝ) (e₁ e₂ p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (dirDeriv1 F e₁) p e₂

/-- `HasDerivAt` in `x` for `H : ℝ × ℝ → ℝ`. -/
theorem hasDerivAt_prod_x {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H) (x v : ℝ) :
    HasDerivAt (fun y ↦ H (y, v)) (dirDeriv1 H (1, 0) (x, v)) x :=
  (((hH.differentiable (by decide) (x, v)).hasFDerivAt).comp x ((hasDerivAt_id x).hasFDerivAt.prodMk
    (hasDerivAt_const x v).hasFDerivAt)).hasDerivAt.congr_deriv (by simp)

/-- `HasDerivAt` in `v` for `H : ℝ × ℝ → ℝ`. -/
theorem hasDerivAt_prod_v {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 1 H) (x v : ℝ) :
    HasDerivAt (fun w ↦ H (x, w)) (dirDeriv1 H (0, 1) (x, v)) v :=
  (((hH.differentiable (by decide) (x, v)).hasFDerivAt).comp v
    ((hasDerivAt_const v x).hasFDerivAt.prodMk
      (hasDerivAt_id v).hasFDerivAt)).hasDerivAt.congr_deriv (by simp)

/-- Symmetry of mixed second directional derivatives on `ℝ × ℝ`. -/
theorem dirDeriv2_symm {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) (e₁ e₂ p : ℝ × ℝ) :
    dirDeriv2 H e₁ e₂ p = dirDeriv2 H e₂ e₁ p := by
  have hf1 : ∀ q, HasFDerivAt H (fderiv ℝ H q) q :=
    fun q ↦ (hH.differentiable (by decide) q).hasFDerivAt
  have hf2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) p) p :=
    ((hH.fderiv_right (m := 1) (by decide)).differentiable (by decide) p).hasFDerivAt
  have hL : ∀ a b, dirDeriv2 H a b p = fderiv ℝ (fderiv ℝ H) p b a := fun a b ↦ by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ a) ∘ (fderiv ℝ H)) p b = _
    rw [fderiv_comp p (ContinuousLinearMap.apply ℝ ℝ a).differentiableAt hf2.differentiableAt]
    simp [ContinuousLinearMap.fderiv]
  rw [hL e₁ e₂, hL e₂ e₁, second_derivative_symmetric hf1 hf2 e₂ e₁]

/-- Bound on `dirDeriv1 F e₁ p` for unit `e₁`. -/
theorem abs_dirDeriv1_le {F : ℝ × ℝ → ℝ} {e₁ : ℝ × ℝ} (he1 : ‖e₁‖ = 1) (p : ℝ × ℝ) :
    |dirDeriv1 F e₁ p| ≤ ‖iteratedFDeriv ℝ 1 F p‖ := by
  simpa [he1] using abs_fderiv_apply_le e₁ p

/-- Bound on `dirDeriv2 F e₁ e₂ p` for unit `e₁, e₂`. -/
theorem abs_dirDeriv2_le {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {e₁ e₂ : ℝ × ℝ}
    (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1) (p : ℝ × ℝ) :
    |dirDeriv2 F e₁ e₂ p| ≤ ‖iteratedFDeriv ℝ 2 F p‖ := (abs_fderiv_apply_le e₂ p).trans <| by
  simpa [he1, he2] using
    mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_dir_le (k := 1) hF e₁ p) (norm_nonneg e₂)

private lemma amul {a b A B : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA

private lemma asub {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

private lemma adiv {a b A B : ℝ} (hB : 0 < B) (hb : B ≤ b) (ha : |a| ≤ A) : |a / b| ≤ A / B := by
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hB hb)]
  exact div_le_div₀ ((abs_nonneg a).trans ha) ha hB hb

/-- Weight monotonicity `(1 + v^2)^p * |y| ≤ B` from exponent `q ≥ p`. -/
theorem weighted_pow_down {p q : ℕ} (hpq : p ≤ q) {v y B : ℝ} (h : (1 + v ^ 2) ^ q * |y| ≤ B) :
    (1 + v ^ 2) ^ p * |y| ≤ B :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [sq_nonneg v]) hpq)
    (abs_nonneg _)).trans h

private lemma abs_pow_le_one_add_sq {k : ℕ} (hk : k ≤ 2) (w : ℝ) : |w ^ k| ≤ 1 + w ^ 2 := by
  rcases k with _ | _ | m
  · simp only [pow_zero, abs_one]; linarith [sq_nonneg w]
  · rw [pow_one]; nlinarith [sq_nonneg (|w| - 1), abs_nonneg w, sq_abs w]
  · have hm : m = 0 := by omega
    subst hm; rw [abs_of_nonneg (sq_nonneg w)]; linarith

/-- Moment integrability and `π`-scaled bound for `w^k * φ w` (`k ≤ 2`). -/
theorem abs_integral_pow_mul_le_pi {φ : ℝ → ℝ} {B : ℝ} (hmeas : AEStronglyMeasurable φ volume)
    (hbound : ∀ w : ℝ, (1 + w ^ 2) ^ 2 * |φ w| ≤ B) {k : ℕ} (hk : k ≤ 2) :
    Integrable (fun w : ℝ ↦ w ^ k * φ w) volume ∧ |∫ w : ℝ, w ^ k * φ w| ≤ Real.pi * B := by
  have hpt : ∀ w, ‖w ^ k * φ w‖ ≤ B * (1 + w ^ 2)⁻¹ := fun w ↦ by
    have hw : 0 < 1 + w ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, le_mul_inv_iff₀ hw]
    calc _ ≤ (1 + w ^ 2) * |φ w| * (1 + w ^ 2) := by gcongr; exact abs_pow_le_one_add_sq hk w
      _ = (1 + w ^ 2) ^ 2 * |φ w| := by ring
      _ ≤ B := hbound w
  have hint_b := integrable_inv_one_add_sq.const_mul B
  have hint := hint_b.mono' ((continuous_pow k).aestronglyMeasurable.mul hmeas)
    (Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  have hnorm : |∫ w : ℝ, w ^ k * φ w| ≤ ∫ w : ℝ, B * (1 + w ^ 2)⁻¹ := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono hint.norm hint_b hpt)
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hnorm; linarith

/-- Leibniz differentiation under `∫_ℝ` for `y ↦ ∫ w, w^k * h y w` (`k ≤ 2`). -/
theorem hasDerivAt_integral_pow_mul_of_weighted {h dh : ℝ → ℝ → ℝ} {B x₀ : ℝ}
    (hh_meas : ∀ y, AEStronglyMeasurable (h y) volume)
    (hdh_meas : AEStronglyMeasurable (dh x₀) volume)
    (hdiff : ∀ y w, HasDerivAt (fun z ↦ h z w) (dh y w) y)
    (hbound : ∀ y w, (1 + w ^ 2) ^ 2 * |dh y w| ≤ B) {k : ℕ} (hk : k ≤ 2)
    (hh_int : Integrable (fun w : ℝ ↦ w ^ k * h x₀ w) volume) :
    HasDerivAt (fun y ↦ ∫ w : ℝ, w ^ k * h y w) (∫ w : ℝ, w ^ k * dh x₀ w) x₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun y ↦ (continuous_pow k).aestronglyMeasurable.mul (hh_meas y))
    hh_int ((continuous_pow k).aestronglyMeasurable.mul hdh_meas)
    (bound := fun w ↦ B * (1 + w ^ 2)⁻¹) (Eventually.of_forall fun w y _ ↦ by
      have hw : 0 < 1 + w ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_mul, le_mul_inv_iff₀ hw]
      calc _ ≤ (1 + w ^ 2) * |dh y w| * (1 + w ^ 2) := by gcongr; exact abs_pow_le_one_add_sq hk w
        _ = (1 + w ^ 2) ^ 2 * |dh y w| := by ring
        _ ≤ B := hbound y w)
    (integrable_inv_one_add_sq.const_mul B)
    (Eventually.of_forall fun w y _ ↦ (hdiff y w).const_mul (w ^ k))).2

/-- Differentiating `∀ y, (∫ w, w^k * h y w) = 0` gives `(∫ w, w^k * dh x₀ w) = 0`. -/
theorem integral_pow_mul_eq_zero_of_deriv {h dh : ℝ → ℝ → ℝ} {B x₀ : ℝ}
    (hh_meas : ∀ y, AEStronglyMeasurable (h y) volume)
    (hdh_meas : AEStronglyMeasurable (dh x₀) volume)
    (hdiff : ∀ y w, HasDerivAt (fun z ↦ h z w) (dh y w) y)
    (hbound : ∀ y w, (1 + w ^ 2) ^ 2 * |dh y w| ≤ B) {k : ℕ} (hk : k ≤ 2)
    (hh_int : Integrable (fun w : ℝ ↦ w ^ k * h x₀ w) volume)
    (hmom : ∀ y, (∫ w : ℝ, w ^ k * h y w) = 0) : (∫ w : ℝ, w ^ k * dh x₀ w) = 0 := by
  have hd := (hasDerivAt_integral_pow_mul_of_weighted hh_meas hdh_meas hdiff hbound hk
    hh_int).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hmom y).symm)
  simpa using hd.deriv.symm.trans (deriv_const x₀ (0 : ℝ))

/-- Bounded-velocity-domain moment bound `|∫_{-V}^{V} w^2 φ(w) dw| ≤ 2 V^3 B`. -/
theorem abs_intervalIntegral_sq_mul_le {φ : ℝ → ℝ} {Vmax B : ℝ} (hV : 0 ≤ Vmax)
    (hbound : ∀ w ∈ Set.Icc (-Vmax) Vmax, |φ w| ≤ B) :
    |∫ w in (-Vmax)..Vmax, w ^ 2 * φ w| ≤ 2 * Vmax ^ 3 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbound 0 ⟨by linarith, hV⟩)
  have hle : ‖∫ w in (-Vmax)..Vmax, w ^ 2 * φ w‖ ≤ (Vmax ^ 2 * B) * |Vmax - (-Vmax)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const; intro w hw
    rw [Set.uIoc_of_le (by linarith)] at hw
    have hw_icc : w ∈ Set.Icc (-Vmax) Vmax := ⟨hw.1.le, hw.2⟩
    have hw2 : w ^ 2 ≤ Vmax ^ 2 := by
      have ha : |w| ≤ Vmax := abs_le.mpr hw_icc; nlinarith [sq_abs w, abs_nonneg w]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg w)]
    exact mul_le_mul hw2 (hbound w hw_icc) (abs_nonneg _) (by positivity)
  rw [Real.norm_eq_abs, show |Vmax - (-Vmax)| = 2 * Vmax from by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring] at hle; linarith

/-- Leibniz differentiation under `∫_{-V}^{V} w^2 h(y, w) dw`. -/
theorem hasDerivAt_intervalIntegral_sq_mul {h dh : ℝ → ℝ → ℝ} {Vmax x₀ : ℝ}
    (hh_cont : Continuous (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hdh_cont : Continuous (fun p : ℝ × ℝ ↦ dh p.1 p.2))
    (hdiff : ∀ y w, HasDerivAt (fun z ↦ h z w) (dh y w) y) :
    HasDerivAt (fun y ↦ ∫ w in (-Vmax)..Vmax, w ^ 2 * h y w)
      (∫ w in (-Vmax)..Vmax, w ^ 2 * dh x₀ w) x₀ := by
  have hpk : Continuous (fun q : ℝ × ℝ ↦ q.2 ^ 2 * dh q.1 q.2) :=
    (continuous_snd.pow 2).mul (hdh_cont.comp (continuous_fst.prodMk continuous_snd))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.uIcc (-Vmax) Vmax) hpk.continuousOn
  have hFm : ∀ y, AEStronglyMeasurable (fun w ↦ w ^ 2 * h y w) volume := fun y ↦
    ((continuous_pow 2).mul
      (hh_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := -Vmax) (b := Vmax) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y ↦ (hFm y).restrict)
    (((continuous_pow 2).mul
      (hh_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-Vmax) Vmax)
    ((continuous_pow 2).mul
      (hdh_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable.restrict
    (bound := fun _ ↦ max C 0) (Eventually.of_forall fun w hw y hy ↦
      (hC (y, w) ⟨hy, Set.Ioc_subset_Icc_self hw⟩).trans (le_max_left C 0))
    intervalIntegrable_const (Eventually.of_forall fun w _ y _ ↦ (hdiff y w).const_mul (w ^ 2))).2

/-- Weighted estimate on `microTransportOp1D M T0 eta n u E h x v`. -/
theorem weightedTransportOp1D_le {p : ℕ} (hp1 : 1 ≤ p) (hp3 : p ≤ 3)
    {M T0 eta : ℝ} {n u E : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {nStar Bn Bc BE Bx Bv x v : ℝ}
    (hT : 0 < T0) (hn_pos : 0 < nStar) (hn_lo : nStar ≤ n x) (hn_hi : |n x| ≤ Bn)
    (hc : |M * u x| ≤ Bc) (hE : |E x| ≤ BE) (hBx : 0 ≤ Bx)
    (hmeas : AEStronglyMeasurable (spatialDeriv1D h x) volume)
    (hdx : ∀ w : ℝ, (1 + w ^ 2) ^ (p + 1) * |spatialDeriv1D h x w| ≤ Bx)
    (hdv : (1 + v ^ 2) ^ p * |velDeriv1D h x v| ≤ Bv) :
    (1 + v ^ 2) ^ p * |microTransportOp1D M T0 eta n u E h x v| ≤
      (1 + (gaussianWeightedBound1D T0 Bn Bc 0 +
        gaussianWeightedBound1D T0 Bn Bc 1 * (1 + Bc) / T0) * Real.pi / nStar) * Bx +
        |eta| * BE * Bv := by
  have hdx2 : ∀ w, (1 + w ^ 2) ^ 2 * |spatialDeriv1D h x w| ≤ Bx :=
    fun w ↦ weighted_pow_down (by omega) (hdx w)
  have hm1 := abs_integral_pow_mul_le_pi hmeas hdx2 (k := 1) (by omega); simp only [pow_one] at hm1
  have hm2 := abs_integral_pow_mul_le_pi hmeas hdx2 (k := 2) (by omega)
  have hBn : 0 ≤ Bn := (abs_nonneg _).trans hn_hi; have hBc : 0 ≤ Bc := (abs_nonneg _).trans hc
  have hBE : 0 ≤ BE := (abs_nonneg _).trans hE
  have hm_sub : |∫ w : ℝ, (w - M * u x) * (w * spatialDeriv1D h x w)| ≤
      (1 + Bc) * Real.pi * Bx := by
    rw [show (fun w ↦ (w - M * u x) * (w * spatialDeriv1D h x w)) =
        fun w ↦ w ^ 2 * spatialDeriv1D h x w - (M * u x) * (w * spatialDeriv1D h x w) from
      funext fun _ ↦ by ring, integral_sub hm2.1 (hm1.1.const_mul _), integral_const_mul]
    exact (asub hm2.2 (amul hBc hc hm1.2)).trans_eq (by ring)
  have hg0 := gaussianWeightedBound1D_nonneg (Bc := Bc) hT hBn 0
  have hg1 := gaussianWeightedBound1D_nonneg (Bc := Bc) hT hBn 1
  have hG0 := weighted_pow_down hp3 (abs_weighted_sub_pow_mul_maxwellian1D_le 0 hT hn_hi hc v)
  have hG1 := weighted_pow_down hp3 (abs_weighted_sub_pow_mul_maxwellian1D_le 1 hT hn_hi hc v)
  simp only [pow_zero, one_mul, pow_one] at hG0 hG1
  have hnx_pos : 0 < n x := lt_of_lt_of_le hn_pos hn_lo
  have h_proj : (1 + v ^ 2) ^ p *
      |maxwellianProj1D (n x) (M * u x) T0 (fun w ↦ w * spatialDeriv1D h x w) v| ≤
      (gaussianWeightedBound1D T0 Bn Bc 0 +
        gaussianWeightedBound1D T0 Bn Bc 1 * (1 + Bc) / T0) * Real.pi / nStar * Bx := by
    rw [maxwellianProj1D_apply]
    have h1 := hm1.2
    have hsp : (1 + v ^ 2) ^ p * |1 / n x * ((∫ w, w * spatialDeriv1D h x w) +
          (v - M * u x) / T0 * ∫ w, (w - M * u x) * (w * spatialDeriv1D h x w)) *
          maxwellian1D (n x) (M * u x) T0 v| ≤
        (1 / n x) * ((Real.pi * Bx) * gaussianWeightedBound1D T0 Bn Bc 0 +
          ((1 + Bc) * Real.pi * Bx) / T0 * gaussianWeightedBound1D T0 Bn Bc 1) := by
      calc _ = (1 / n x) * ((1 + v ^ 2) ^ p * (|(∫ w, w * spatialDeriv1D h x w) +
                (v - M * u x) / T0 * ∫ w, (w - M * u x) * (w * spatialDeriv1D h x w)| *
                |maxwellian1D (n x) (M * u x) T0 v|)) := by
            rw [abs_mul, abs_mul, abs_div, abs_one, abs_of_pos hnx_pos]; ring
        _ ≤ (1 / n x) * ((1 + v ^ 2) ^ p * ((|∫ w, w * spatialDeriv1D h x w| +
                |v - M * u x| / T0 * |∫ w, (w - M * u x) * (w * spatialDeriv1D h x w)|) *
                |maxwellian1D (n x) (M * u x) T0 v|)) := by
            gcongr; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_div, abs_of_pos hT]
        _ = (1 / n x) * (|∫ w, w * spatialDeriv1D h x w| *
              ((1 + v ^ 2) ^ p * |maxwellian1D (n x) (M * u x) T0 v|) +
            |∫ w, (w - M * u x) * (w * spatialDeriv1D h x w)| / T0 *
              ((1 + v ^ 2) ^ p * |(v - M * u x) * maxwellian1D (n x) (M * u x) T0 v|)) := by
            rw [abs_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    exact (hsp.trans (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hn_pos hn_lo)
      (by positivity))).trans_eq (by ring)
  have hv_le : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (|v| - 1), abs_nonneg v, sq_abs v]
  have h_adv : (1 + v ^ 2) ^ p * |v * spatialDeriv1D h x v| ≤ Bx := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv_le (abs_nonneg _))
      (by positivity)).trans ((by rw [pow_succ]; ring : _ = _).trans_le (hdx v))
  have h_force : (1 + v ^ 2) ^ p * (|eta| * |E x| * |velDeriv1D h x v|) ≤ |eta| * BE * Bv :=
    (by ring : _ = |eta| * |E x| * ((1 + v ^ 2) ^ p * |velDeriv1D h x v|)).trans_le (by gcongr)
  rw [microTransportOp1D_apply, microTransport1D_apply, maxwellianProjPerp1D_apply]
  have htri : |-(v * spatialDeriv1D h x v -
        maxwellianProj1D (n x) (M * u x) T0 (fun w ↦ w * spatialDeriv1D h x w) v) +
        eta * E x * velDeriv1D h x v| ≤
      |v * spatialDeriv1D h x v| + |maxwellianProj1D (n x) (M * u x) T0
        (fun w ↦ w * spatialDeriv1D h x w) v| + |eta| * |E x| * |velDeriv1D h x v| := by
    refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_mul, abs_mul]
    exact add_le_add (abs_sub _ _) le_rfl
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans (by linarith)

private noncomputable def gSum (T0 Bn Bc : ℝ) : ℝ :=
  gaussianWeightedBound1D T0 Bn Bc 0 + gaussianWeightedBound1D T0 Bn Bc 1 +
    gaussianWeightedBound1D T0 Bn Bc 2 + gaussianWeightedBound1D T0 Bn Bc 3 +
    gaussianWeightedBound1D T0 Bn Bc 4

private lemma abs_w_poly4 {p : ℕ} (hp : p ≤ 3)
    {n c T0 Bn Bc a0 a1 a2 a3 a4 A : ℝ} (hT : 0 < T0) (hn : |n| ≤ Bn) (hc : |c| ≤ Bc) (hA : 0 ≤ A)
    (h0 : |a0| ≤ A) (h1 : |a1| ≤ A) (h2 : |a2| ≤ A) (h3 : |a3| ≤ A) (h4 : |a4| ≤ A) (v : ℝ) :
    (1 + v ^ 2) ^ p * |((a0 + a1 * (v - c) + a2 * (v - c) ^ 2 + a3 * (v - c) ^ 3 +
          a4 * (v - c) ^ 4) * maxwellian1D n c T0 v)| ≤ A * gSum T0 Bn Bc := by
  have hm : ∀ k {a : ℝ}, |a| ≤ A → |a| * ((1 + v ^ 2) ^ p *
      |((v - c) ^ k) * maxwellian1D n c T0 v|) ≤ A * gaussianWeightedBound1D T0 Bn Bc k :=
    fun k {_} ha ↦ mul_le_mul ha
      (weighted_pow_down hp (abs_weighted_sub_pow_mul_maxwellian1D_le k hT hn hc v))
      (by positivity) hA
  let t := fun k : ℕ ↦ (v - c) ^ k * maxwellian1D n c T0 v
  rw [show (a0 + a1 * (v - c) + a2 * (v - c) ^ 2 + a3 * (v - c) ^ 3 + a4 * (v - c) ^ 4) *
      maxwellian1D n c T0 v = a0 * t 0 + a1 * t 1 + a2 * t 2 + a3 * t 3 + a4 * t 4 from by
    dsimp only [t]; ring]
  have htri : |a0 * t 0 + a1 * t 1 + a2 * t 2 + a3 * t 3 + a4 * t 4| ≤
      |a0| * |t 0| + |a1| * |t 1| + |a2| * |t 2| + |a3| * |t 3| + |a4| * |t 4| := by
    simp only [← abs_mul]
    linarith [abs_add_le (a0 * t 0 + a1 * t 1 + a2 * t 2 + a3 * t 3) (a4 * t 4),
      abs_add_le (a0 * t 0 + a1 * t 1 + a2 * t 2) (a3 * t 3),
      abs_add_le (a0 * t 0 + a1 * t 1) (a2 * t 2), abs_add_le (a0 * t 0) (a1 * t 1)]
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans
    (by unfold gSum; linarith [hm 0 h0, hm 1 h1, hm 2 h2, hm 3 h3, hm 4 h4])

private noncomputable def poly3Maxw (n c T0 a0 a1 a2 a3 v : ℝ) : ℝ :=
  (a0 + a1 * (v - c) + a2 * (v - c) ^ 2 + a3 * (v - c) ^ 3) * maxwellian1D n c T0 v

private lemma hd_poly3_v (n c : ℝ) {T0 : ℝ} (hT : T0 ≠ 0) (a0 a1 a2 a3 v : ℝ) :
    HasDerivAt (poly3Maxw n c T0 a0 a1 a2 a3)
      ((a1 + (2 * a2 - a0 / T0) * (v - c) + (3 * a3 - a1 / T0) * (v - c) ^ 2 +
        (-a2 / T0) * (v - c) ^ 3 + (-a3 / T0) * (v - c) ^ 4) * maxwellian1D n c T0 v) v := by
  have hvc : HasDerivAt (fun w ↦ w - c) 1 v := (hasDerivAt_id v).sub_const c
  have hp := (((hvc.const_mul a1).const_add a0).fun_add
    (by simpa [pow_one] using (hvc.fun_pow 2).const_mul a2)).fun_add
    (by simpa using (hvc.fun_pow 3).const_mul a3)
  rw [show poly3Maxw n c T0 a0 a1 a2 a3 = fun w ↦
    (a0 + a1 * (w - c) + a2 * (w - c) ^ 2 + a3 * (w - c) ^ 3) * maxwellian1D n c T0 w from rfl]
  convert hp.fun_mul (hasDerivAt_maxwellian1D_vel n c hT v) using 1; field_simp [hT]; ring

private lemma hd_poly3_x {n c a0 a1 a2 a3 : ℝ → ℝ}
    {n' c' a0' a1' a2' a3' x T0 : ℝ} (hn : HasDerivAt n n' x) (hc : HasDerivAt c c' x)
    (ha0 : HasDerivAt a0 a0' x) (ha1 : HasDerivAt a1 a1' x) (ha2 : HasDerivAt a2 a2' x)
    (ha3 : HasDerivAt a3 a3' x) (hnx : n x ≠ 0) (hT : T0 ≠ 0) (v : ℝ) :
    HasDerivAt (fun y ↦ poly3Maxw (n y) (c y) T0 (a0 y) (a1 y) (a2 y) (a3 y) v)
      (((a0' - a1 x * c' + a0 x * (n' / n x)) +
        (a1' - 2 * a2 x * c' + a1 x * (n' / n x) + a0 x * (c' / T0)) * (v - c x) +
        (a2' - 3 * a3 x * c' + a2 x * (n' / n x) + a1 x * (c' / T0)) * (v - c x) ^ 2 +
        (a3' + a3 x * (n' / n x) + a2 x * (c' / T0)) * (v - c x) ^ 3 +
        (a3 x * (c' / T0)) * (v - c x) ^ 4) * maxwellian1D (n x) (c x) T0 v) x := by
  have hvc : HasDerivAt (fun y ↦ v - c y) (-c') x := by simpa using hc.const_sub v
  have hp := ((ha0.fun_add (ha1.fun_mul hvc)).fun_add
    (by simpa [pow_one] using ha2.fun_mul (hvc.fun_pow 2))).fun_add
    (by simpa using ha3.fun_mul (hvc.fun_pow 3))
  rw [show (fun y ↦ poly3Maxw (n y) (c y) T0 (a0 y) (a1 y) (a2 y) (a3 y) v) = fun y ↦
    (a0 y + a1 y * (v - c y) + a2 y * (v - c y) ^ 2 + a3 y * (v - c y) ^ 3) *
      maxwellian1D (n y) (c y) T0 v from rfl]
  convert hp.fun_mul (hasDerivAt_maxwellian1D_param_mul hn hc hnx hT v) using 1; ring

/-- Uniform weighted derivative bounds on `microSigma1D` and its `∂_x`, `∂_v∂_x`, `∂_{xx}` derivs.
-/
theorem microSigma1D_derivs_weighted {T0 nStar Mmax Bn Bu : ℝ}
    (hT : 0 < T0) (hnStar : 0 < nStar) (hMmax : 0 ≤ Mmax) (hBn : 0 ≤ Bn) :
    ∃ BSig ≥ 0, ∀ {M : ℝ} {n u : ℝ → ℝ}, |M| ≤ Mmax →
      ContDiff ℝ 2 n → (∀ x, nStar ≤ n x) → (∀ x, ∀ m ≤ 2, ‖iteratedFDeriv ℝ m n x‖ ≤ Bn) →
      ContDiff ℝ 3 u → (∀ x, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m u x‖ ≤ Bu) →
      ∃ dxSig dvxSig dxxSig : ℝ → ℝ → ℝ,
        (∀ x v, HasDerivAt (fun y ↦ microSigma1D M T0 (n y) (u y) (deriv u y) v)
          (dxSig x v) x) ∧
        (∀ x v, HasDerivAt (fun w ↦ dxSig x w) (dvxSig x v) v) ∧
        (∀ x v, HasDerivAt (fun y ↦ dxSig y v) (dxxSig x v) x) ∧
        (∀ p, p ≤ 3 → ∀ x v,
          (1 + v ^ 2) ^ p * |microSigma1D M T0 (n x) (u x) (deriv u x) v| ≤ BSig ∧
          (1 + v ^ 2) ^ p * |(deriv u x / T0) * (3 * (v - M * u x) -
            (v - M * u x) ^ 3 / T0) * maxwellian1D (n x) (M * u x) T0 v| ≤ BSig ∧
          (1 + v ^ 2) ^ p * |dxSig x v| ≤ BSig ∧
          (1 + v ^ 2) ^ p * |dvxSig x v| ≤ BSig ∧ (1 + v ^ 2) ^ p * |dxxSig x v| ≤ BSig) := by
  let D : ℝ := max 1 (max Bn (max Bu (max Mmax (max (1 / T0) (1 / nStar)))))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDn : Bn ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDu : Bu ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDM : Mmax ≤ D := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hDs : 1 / nStar ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hDT : 1 / T0 ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  let A : ℝ := 30 * D ^ 8; let Mc := Mmax * Bu
  refine ⟨A * gSum T0 Bn Mc, ?_, ?_⟩
  · have hg := fun k ↦ gaussianWeightedBound1D_nonneg (Bc := Mc) hT hBn k
    unfold gSum; have := hg 0; have := hg 1; have := hg 2; have := hg 3; have := hg 4; positivity
  intro M n u hM hn_cd hn_lo hn_bd hu_cd hu_bd
  let n' := deriv n; let n'' := deriv n'; let u' := deriv u; let u'' := deriv u'
  let u''' := deriv u''; let q : ℝ → ℝ := fun y ↦ n' y / n y
  let r : ℝ → ℝ := fun y ↦ u'' y + u' y * q y
  let A0 : ℝ → ℝ := fun y ↦ -r y; let A1 : ℝ → ℝ := fun y ↦ -(3 * M * u' y ^ 2 / T0)
  let A2 : ℝ → ℝ := fun y ↦ r y / T0; let A3 : ℝ → ℝ := fun y ↦ M * u' y ^ 2 / T0 ^ 2
  let q' : ℝ → ℝ := fun y ↦ (n'' y * n y - n' y ^ 2) / n y ^ 2
  let r' : ℝ → ℝ := fun y ↦ u''' y + (u'' y * q y + u' y * q' y)
  let A0' : ℝ → ℝ := fun y ↦ -r' y; let A1' : ℝ → ℝ := fun y ↦ -(6 * M * u' y * u'' y / T0)
  let A2' : ℝ → ℝ := fun y ↦ r' y / T0; let A3' : ℝ → ℝ := fun y ↦ 2 * M * u' y * u'' y / T0 ^ 2
  let dxSig : ℝ → ℝ → ℝ := fun x v ↦ poly3Maxw (n x) (M * u x) T0 (A0 x) (A1 x) (A2 x) (A3 x) v
  let dvxSig : ℝ → ℝ → ℝ := fun x v ↦
    (A1 x + (2 * A2 x - A0 x / T0) * (v - M * u x) + (3 * A3 x - A1 x / T0) * (v - M * u x) ^ 2 +
      (-A2 x / T0) * (v - M * u x) ^ 3 + (-A3 x / T0) * (v - M * u x) ^ 4) *
      maxwellian1D (n x) (M * u x) T0 v
  let dxxSig : ℝ → ℝ → ℝ := fun x v ↦
    ((A0' x - A1 x * (M * u' x) + A0 x * q x) +
      (A1' x - 2 * A2 x * (M * u' x) + A1 x * q x + A0 x * (M * u' x / T0)) * (v - M * u x) +
      (A2' x - 3 * A3 x * (M * u' x) + A2 x * q x + A1 x * (M * u' x / T0)) * (v - M * u x) ^ 2 +
      (A3' x + A3 x * q x + A2 x * (M * u' x / T0)) * (v - M * u x) ^ 3 +
      (A3 x * (M * u' x / T0)) * (v - M * u x) ^ 4) * maxwellian1D (n x) (M * u x) T0 v
  have hn1 := hn_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hu1 := hu_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)
  have hu2 := hu_cd.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have hdn' := contDiff_deriv_of_succ (m := 1) hn_cd
  have hdu' := contDiff_deriv_of_succ (m := 2) hu_cd
  have hdu'' := contDiff_deriv_of_succ (m := 1) hdu'
  have hnx : ∀ x, n x ≠ 0 := fun x ↦ (lt_of_lt_of_le hnStar (hn_lo x)).ne'
  refine ⟨dxSig, dvxSig, dxxSig, ?_, fun x v ↦ hd_poly3_v _ _ hT.ne' _ _ _ _ v, ?_, ?_⟩
  · intro x v
    convert hasDerivAt_microSigma1D_x (M := M) (hasDerivAt_of_contDiff1 hn1 x)
      (hasDerivAt_of_contDiff1 hu1 x) (hasDerivAt_of_contDiff1 (hdu'.of_le (by decide)) x)
      (hnx x) hT.ne' v using 1
    dsimp only [dxSig, poly3Maxw, A0, A1, A2, A3, r, q, u', u'', n']
    field_simp [hnx x, hT.ne']; ring
  · intro x v
    have hq : HasDerivAt q (q' x) x := by
      convert (hasDerivAt_of_contDiff1 hdn' x).div (hasDerivAt_of_contDiff1 hn1 x) (hnx x) using 1
      dsimp only [q', n'', n']; ring
    have hr := (hasDerivAt_of_contDiff1 hdu'' x).fun_add
      ((hasDerivAt_of_contDiff1 (hdu'.of_le (by decide)) x).fun_mul hq)
    have hu2d : HasDerivAt (fun y ↦ u' y ^ 2) (2 * u' x * u'' x) x := by
      simpa [pow_one] using (hasDerivAt_of_contDiff1 (hdu'.of_le (by decide)) x).fun_pow 2
    have hA1 : HasDerivAt A1 (A1' x) x := by
      rw [show A1 = fun y ↦ (-(3 * M / T0)) * u' y ^ 2 from funext fun _ ↦ by dsimp only [A1]; ring]
      convert hu2d.const_mul (-(3 * M / T0)) using 1; dsimp only [A1']; ring
    have hA3 : HasDerivAt A3 (A3' x) x := by
      rw [show A3 = fun y ↦ (M / T0 ^ 2) * u' y ^ 2 from funext fun _ ↦ by dsimp only [A3]; ring]
      convert hu2d.const_mul (M / T0 ^ 2) using 1; dsimp only [A3']; ring
    exact hd_poly3_x (hasDerivAt_of_contDiff1 hn1 x) ((hasDerivAt_of_contDiff1 hu1 x).const_mul M)
      hr.neg hA1 (hr.div_const T0) hA3 (hnx x) hT.ne' v
  · intro p hp x v
    have hD0 : 0 ≤ D := by positivity
    have hpw : ∀ {i j : ℕ}, i ≤ j → D ^ i ≤ D ^ j := fun hij ↦ pow_le_pow_right₀ hD1 hij
    have hA_le : ∀ (c : ℝ) (i : ℕ) {y : ℝ}, 0 ≤ c → c ≤ 30 → i ≤ 8 → |y| ≤ c * D ^ i → |y| ≤ A :=
      fun c i {y} _ hc2 hi hy ↦ hy.trans (mul_le_mul hc2 (hpw hi) (by positivity) (by norm_num))
    have hnb := (abs_le_norm_iteratedFDeriv0 n x).trans (hn_bd x 0 (by decide))
    have hcb : |M * u x| ≤ Mc := amul hMmax hM ((abs_le_norm_iteratedFDeriv0 u x).trans
      (hu_bd x 0 (by decide)))
    have hMD := hM.trans hDM; have hn0 := hnb.trans hDn
    have hn1b := ((abs_deriv_le_norm_iteratedFDeriv1 n x).trans (hn_bd x 1 (by decide))).trans hDn
    have hn2b := ((abs_deriv2_le_norm_iteratedFDeriv2 hn_cd x).trans
      (hn_bd x 2 (by decide))).trans hDn
    have hu1b := ((abs_deriv_le_norm_iteratedFDeriv1 u x).trans (hu_bd x 1 (by decide))).trans hDu
    have hu2b := ((abs_deriv2_le_norm_iteratedFDeriv2 hu2 x).trans
      (hu_bd x 2 (by decide))).trans hDu
    have hu3b := ((abs_deriv3_le_norm_iteratedFDeriv3 hu_cd x).trans
      (hu_bd x 3 (by decide))).trans hDu
    have hdivT : ∀ (B : ℝ) {y : ℝ}, 0 ≤ B → |y| ≤ B → |y / T0| ≤ B * D := fun B {y} _ hy ↦
      (adiv hT le_rfl hy).trans (by rw [div_eq_mul_one_div]; gcongr)
    have hqb : |q x| ≤ D ^ 2 :=
      (adiv hnStar (hn_lo x) hn1b).trans (by rw [div_eq_mul_one_div, sq]; gcongr)
    have hq'b : |q' x| ≤ 2 * D ^ 4 := by
      have hsq : |n' x ^ 2| ≤ D ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hn1b 2
      have hnum := (asub (amul hD0 hn2b hn0) hsq).trans_eq (by ring : D * D + D ^ 2 = 2 * D ^ 2)
      refine (adiv (sq_pos_of_pos hnStar) (by nlinarith [hn_lo x]) hnum).trans ?_
      rw [div_eq_mul_inv, ← inv_pow, ← one_div]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDs 2)
        (by positivity)).trans_eq (by ring)
    have hr0 : |r x| ≤ 2 * D ^ 3 := by
      have hu2p : |u'' x| ≤ D ^ 3 := hu2b.trans (by simpa using hpw (i := 1) (j := 3) (by decide))
      exact ((abs_add_le _ _).trans (add_le_add hu2p (amul hD0 hu1b hqb))).trans_eq (by ring)
    have hr1 : |r' x| ≤ 4 * D ^ 5 := by
      have h1 : |u''' x| ≤ D ^ 5 := hu3b.trans (by simpa using hpw (i := 1) (j := 5) (by decide))
      have h2 : |u'' x * q x| ≤ D ^ 5 :=
        (amul hD0 hu2b hqb).trans (by rw [← pow_succ']; exact hpw (by decide))
      have h3 : |u' x * q' x| ≤ 2 * D ^ 5 := (amul hD0 hu1b hq'b).trans_eq (by ring)
      exact ((abs_add_le _ _).trans (add_le_add h1 (abs_add_le _ _))).trans (by linarith)
    have hu1sq : |u' x ^ 2| ≤ D ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu1b 2
    have hMu2 : |M * u' x ^ 2| ≤ D ^ 3 := (amul hD0 hMD hu1sq).trans_eq (by ring)
    have hMuu : |M * u' x * u'' x| ≤ D ^ 3 :=
      (amul (by positivity) (amul hD0 hMD hu1b) hu2b).trans_eq (by ring)
    have hcmul : ∀ (c : ℝ) {y : ℝ} (hc : 0 < c), |y| ≤ D ^ 3 → |c * y| ≤ c * D ^ 3 :=
      fun c {y} hc hy ↦ by rw [abs_mul, abs_of_pos hc]; exact mul_le_mul_of_nonneg_left hy hc.le
    have hA0b : |A0 x| ≤ 3 * D ^ 5 := by
      simpa [A0, abs_neg] using
        hr0.trans (mul_le_mul (by norm_num) (hpw (by decide)) (by positivity) (by norm_num))
    have hA1b : |A1 x| ≤ 3 * D ^ 5 := by
      rw [show A1 x = -(3 * (M * u' x ^ 2)) / T0 from by dsimp only [A1]; ring]
      exact (hdivT (3 * D ^ 3) (by positivity)
        (by rw [abs_neg]; exact hcmul 3 (by norm_num) hMu2)).trans <| by
          rw [mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_left (hpw (i := 4) (j := 5) (by decide)) (by norm_num)
    have hA2b : |A2 x| ≤ 3 * D ^ 5 := (hdivT (2 * D ^ 3) (by positivity) hr0).trans <| by
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul (by norm_num) (hpw (by decide)) (by positivity) (by norm_num)
    have hA3b : |A3 x| ≤ 3 * D ^ 5 := by
      rw [show A3 x = (M * u' x ^ 2 / T0) / T0 from by dsimp only [A3]; ring]
      exact (hdivT (D ^ 3 * D) (by positivity) (hdivT (D ^ 3) (by positivity) hMu2)).trans <| by
        rw [show D ^ 3 * D * D = 1 * D ^ 5 from by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hA0'b : |A0' x| ≤ 6 * D ^ 6 := by
      simpa [A0', abs_neg] using
        hr1.trans (mul_le_mul (by norm_num) (hpw (by decide)) (by positivity) (by norm_num))
    have hA1'b : |A1' x| ≤ 6 * D ^ 6 := by
      rw [show A1' x = -(6 * (M * u' x * u'' x)) / T0 from by dsimp only [A1']; ring]
      exact (hdivT (6 * D ^ 3) (by positivity)
        (by rw [abs_neg]; exact hcmul 6 (by norm_num) hMuu)).trans <| by
          rw [mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_left (hpw (i := 4) (j := 6) (by decide)) (by norm_num)
    have hA2'b : |A2' x| ≤ 6 * D ^ 6 := (hdivT (4 * D ^ 5) (by positivity) hr1).trans <| by
      rw [mul_assoc, ← pow_succ]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hA3'b : |A3' x| ≤ 6 * D ^ 6 := by
      rw [show A3' x = (2 * (M * u' x * u'' x) / T0) / T0 from by dsimp only [A3']; ring]
      exact (hdivT (2 * D ^ 3 * D) (by positivity)
        (hdivT (2 * D ^ 3) (by positivity) (hcmul 2 (by norm_num) hMuu))).trans <| by
        rw [show 2 * D ^ 3 * D * D = 2 * D ^ 5 from by ring]
        exact mul_le_mul (by norm_num) (hpw (by decide)) (by positivity) (by norm_num)
    have hMc : |M * u' x| ≤ D ^ 2 := (amul hD0 hMD hu1b).trans_eq (by ring)
    have hMct : |M * u' x / T0| ≤ D ^ 3 := (hdivT (D ^ 2) (by positivity) hMc).trans_eq (by ring)
    have hA0 : 0 ≤ A := by positivity
    have hz : |(0 : ℝ)| ≤ A := by simpa using hA0
    have hB1A : ∀ {y : ℝ}, |y| ≤ 3 * D ^ 5 → |y| ≤ A :=
      fun hy ↦ hA_le 3 5 (by norm_num) (by norm_num) (by decide) hy
    have hB1T : ∀ {y : ℝ}, |y| ≤ 3 * D ^ 5 → |y / T0| ≤ 3 * D ^ 6 :=
      fun hy ↦ (hdivT (3 * D ^ 5) (by positivity) hy).trans_eq (by ring)
    have hcomb : ∀ (c : ℝ) {a b d e : ℝ}, 0 ≤ c → c ≤ 3 → |a| ≤ 6 * D ^ 6 → |b| ≤ 3 * D ^ 5 →
        |d| ≤ 3 * D ^ 5 → |e| ≤ 3 * D ^ 5 →
        |a - c * b * (M * u' x) + d * q x + e * (M * u' x / T0)| ≤ A :=
      fun c {a b d e} hc0 hc3 ha hb hd he ↦ by
        have hcbm : |c * b| ≤ 9 * D ^ 5 := by
          rw [abs_mul, abs_of_nonneg hc0]
          exact (mul_le_mul hc3 hb (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        have h1 : |c * b * (M * u' x)| ≤ 9 * D ^ 7 :=
          (amul (by positivity) hcbm hMc).trans_eq (by ring)
        have h2 : |d * q x| ≤ 3 * D ^ 7 := (amul (by positivity) hd hqb).trans_eq (by ring)
        have h3 : |e * (M * u' x / T0)| ≤ 3 * D ^ 8 :=
          (amul (by positivity) he hMct).trans_eq (by ring)
        have hD6 : D ^ 6 ≤ D ^ 8 := hpw (by decide); have hD7 : D ^ 7 ≤ D ^ 8 := hpw (by decide)
        have hD8 : 0 ≤ D ^ 8 := by positivity
        dsimp only [A]
        calc _ ≤ |a| + |c * b * (M * u' x)| + |d * q x| + |e * (M * u' x / T0)| := by
              linarith only [abs_add_le (a - c * b * (M * u' x) + d * q x) (e * (M * u' x / T0)),
                abs_add_le (a - c * b * (M * u' x)) (d * q x), abs_sub a (c * b * (M * u' x))]
          _ ≤ 6 * D ^ 6 + 9 * D ^ 7 + 3 * D ^ 7 + 3 * D ^ 8 := by gcongr
          _ ≤ 6 * D ^ 8 + 9 * D ^ 8 + 3 * D ^ 8 + 3 * D ^ 8 := by gcongr
          _ ≤ 30 * D ^ 8 := by linarith only [hD8]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show microSigma1D M T0 (n x) (u x) (u' x) v = (-u' x + 0 * (v - M * u x) +
        (u' x / T0) * (v - M * u x) ^ 2 + 0 * (v - M * u x) ^ 3 + 0 * (v - M * u x) ^ 4) *
        maxwellian1D (n x) (M * u x) T0 v from by
        rw [microSigma1D_apply]; field_simp [hT.ne']; ring]
      exact abs_w_poly4 hp hT hnb hcb hA0
        (hA_le 1 1 (by norm_num) (by norm_num) (by decide) (by simpa using hu1b)) hz
        (hA_le 1 2 (by norm_num) (by norm_num) (by decide) ((hdivT D hD0 hu1b).trans_eq (by ring)))
        hz hz v
    · rw [show (u' x / T0) * (3 * (v - M * u x) - (v - M * u x) ^ 3 / T0) *
        maxwellian1D (n x) (M * u x) T0 v = (0 + (3 * u' x / T0) * (v - M * u x) +
        0 * (v - M * u x) ^ 2 + (-(u' x / T0) / T0) * (v - M * u x) ^ 3 +
        0 * (v - M * u x) ^ 4) * maxwellian1D (n x) (M * u x) T0 v from by ring]
      have h3u : |3 * u' x| ≤ 3 * D := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul_of_nonneg_left hu1b (by norm_num)
      have huT : |-(u' x / T0)| ≤ D ^ 2 := by
        rw [abs_neg]; exact (hdivT D hD0 hu1b).trans_eq (by ring)
      exact abs_w_poly4 hp hT hnb hcb hA0 hz
        (hA_le 3 2 (by norm_num) (by norm_num) (by decide)
          ((hdivT (3 * D) (by positivity) h3u).trans_eq (by ring))) hz
        (hA_le 1 3 (by norm_num) (by norm_num) (by decide)
          ((hdivT (D ^ 2) (by positivity) huT).trans_eq (by ring))) hz v
    · rw [show dxSig x v = (A0 x + A1 x * (v - M * u x) + A2 x * (v - M * u x) ^ 2 +
        A3 x * (v - M * u x) ^ 3 + 0 * (v - M * u x) ^ 4) *
        maxwellian1D (n x) (M * u x) T0 v from by dsimp only [dxSig, poly3Maxw]; ring]
      exact abs_w_poly4 hp hT hnb hcb hA0 (hB1A hA0b) (hB1A hA1b) (hB1A hA2b) (hB1A hA3b) hz v
    · have hv1 : ∀ {k a b : ℝ}, 0 ≤ k → k ≤ 3 → |a| ≤ 3 * D ^ 5 → |b| ≤ 3 * D ^ 5 →
          |k * a - b / T0| ≤ A := fun {k a b} hk0 hk3 ha hb ↦ by
        have h1 : |k * a| ≤ 9 * D ^ 5 := by
          rw [abs_mul, abs_of_nonneg hk0]
          exact (mul_le_mul hk3 ha (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        have hD5 : D ^ 5 ≤ D ^ 8 := hpw (by decide); have hD6 : D ^ 6 ≤ D ^ 8 := hpw (by decide)
        have hD8 : 0 ≤ D ^ 8 := by positivity
        dsimp only [A]
        calc |k * a - b / T0| ≤ 9 * D ^ 5 + 3 * D ^ 6 := asub h1 (hB1T hb)
          _ ≤ 9 * D ^ 8 + 3 * D ^ 8 := by gcongr
          _ ≤ 30 * D ^ 8 := by linarith only [hD8]
      exact abs_w_poly4 hp hT hnb hcb hA0 (hB1A hA1b) (hv1 (by norm_num) (by norm_num) hA2b hA0b)
        (hv1 (by norm_num) (by norm_num) hA3b hA1b)
        (hA_le 3 6 (by norm_num) (by norm_num) (by decide) (hB1T (by simpa using hA2b)))
        (hA_le 3 6 (by norm_num) (by norm_num) (by decide) (hB1T (by simpa using hA3b))) v
    · have hz5 : |(0 : ℝ)| ≤ 3 * D ^ 5 := by simp only [abs_zero]; positivity
      have hz6 : |(0 : ℝ)| ≤ 6 * D ^ 6 := by simp only [abs_zero]; positivity
      exact abs_w_poly4 hp hT hnb hcb hA0
        (by simpa [one_mul, zero_mul, add_zero] using
          hcomb 1 (by norm_num) (by norm_num) hA0'b hA1b hA0b hz5)
        (hcomb 2 (by norm_num) (by norm_num) hA1'b hA2b hA1b hA0b)
        (hcomb 3 (by norm_num) (by norm_num) hA2'b hA3b hA2b hA1b)
        (by simpa [zero_mul, sub_zero] using hcomb 0 le_rfl (by norm_num) hA3'b hz5 hA3b hA2b)
        (by simpa [zero_mul, sub_zero, zero_add] using
          hcomb 0 le_rfl (by norm_num) hz6 hz5 hz5 hA3b) v

/-- Under `κ / M^2 → 0`, any `O(|κ| + (|κ|/|M|)^2)` bound is `O(|κ|)` and `o(M^2)`. -/
theorem o_M_sq_of_bound {M kappa : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hM : ∀ k, M k ≠ 0)
    (hkm : Tendsto (fun k ↦ kappa k / (M k) ^ 2) atTop (𝓝 0)) :
    (∀ᶠ k in atTop, C * (|kappa k| + (|kappa k| / |M k|) ^ 2) ≤ (2 * C) * |kappa k|) ∧
    (∀ ε > 0, ∀ᶠ k in atTop, C * (|kappa k| + (|kappa k| / |M k|) ^ 2) ≤ ε * (M k) ^ 2) := by
  have hsmall : ∀ δ > 0, ∀ᶠ k in atTop, |kappa k / (M k) ^ 2| ≤ δ := fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hkm δ hδ
    exact eventually_atTop.mpr ⟨N, fun k hk ↦ by
      simpa only [Real.dist_eq, sub_zero] using (hN k hk).le⟩
  have h1 : ∀ᶠ k in atTop, C * (|kappa k| + (|kappa k| / |M k|) ^ 2) ≤ (2 * C) * |kappa k| := by
    filter_upwards [hsmall 1 zero_lt_one] with k hk
    have hsq : (|kappa k| / |M k|) ^ 2 ≤ |kappa k| := by
      rw [show (|kappa k| / |M k|) ^ 2 = |kappa k| * |kappa k / (M k) ^ 2| from (by
        rw [div_pow, abs_div, abs_pow, sq_abs, ← sq_abs (kappa k)]; field_simp [hM k])]
      exact mul_le_of_le_one_right (abs_nonneg _) hk
    nlinarith
  refine ⟨h1, fun ε hε ↦ ?_⟩
  let δ := ε / (2 * C + 1)
  filter_upwards [h1, hsmall δ (by positivity)] with k hk1 hk2
  have hkap : |kappa k| = |kappa k / (M k) ^ 2| * (M k) ^ 2 := by
    rw [abs_div, abs_pow, sq_abs]; field_simp [hM k]
  calc C * (|kappa k| + (|kappa k| / |M k|) ^ 2) ≤ (2 * C) * |kappa k| := hk1
    _ = (2 * C) * |kappa k / (M k) ^ 2| * (M k) ^ 2 := by rw [hkap]; ring
    _ ≤ (2 * C) * δ * (M k) ^ 2 := by gcongr
    _ ≤ ε * (M k) ^ 2 := by
      have hle : (2 * C) * δ ≤ ε := by
        dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      gcongr

/-- Identification of first and second partial derivatives of a `C^2` function `H : ℝ × ℝ → ℝ`
with `spatialDeriv1D` and `velDeriv1D`. -/
theorem prod_partials_eq_dirDeriv {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ 2 H) :
    (∀ x v, spatialDeriv1D (fun y w ↦ H (y, w)) x v = dirDeriv1 H (1, 0) (x, v)) ∧
    (∀ x v, velDeriv1D (fun y w ↦ H (y, w)) x v = dirDeriv1 H (0, 1) (x, v)) ∧
    (∀ x v, spatialDeriv1D (spatialDeriv1D (fun y w ↦ H (y, w))) x v =
      dirDeriv2 H (1, 0) (1, 0) (x, v)) ∧
    (∀ x v, velDeriv1D (spatialDeriv1D (fun y w ↦ H (y, w))) x v =
      dirDeriv2 H (1, 0) (0, 1) (x, v)) ∧
    (∀ x v, spatialDeriv1D (velDeriv1D (fun y w ↦ H (y, w))) x v =
      dirDeriv2 H (1, 0) (0, 1) (x, v)) ∧
    (∀ x v, velDeriv1D (velDeriv1D (fun y w ↦ H (y, w))) x v =
      dirDeriv2 H (0, 1) (0, 1) (x, v)) := by
  have h1 := hH.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hx : ∀ x v, spatialDeriv1D (fun y w ↦ H (y, w)) x v = dirDeriv1 H (1, 0) (x, v) :=
    fun x v ↦ by rw [spatialDeriv1D_apply]; exact (hasDerivAt_prod_x h1 x v).deriv
  have hv : ∀ x v, velDeriv1D (fun y w ↦ H (y, w)) x v = dirDeriv1 H (0, 1) (x, v) :=
    fun x v ↦ by rw [velDeriv1D_apply]; exact (hasDerivAt_prod_v h1 x v).deriv
  have hcx := contDiff_fderiv_dir (m := 1) hH (1, 0)
  have hcv := contDiff_fderiv_dir (m := 1) hH (0, 1)
  refine ⟨hx, hv, fun x v ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_⟩
  · rw [spatialDeriv1D_apply, show (fun y ↦ spatialDeriv1D (fun z w ↦ H (z, w)) y v) =
      fun y ↦ dirDeriv1 H (1, 0) (y, v) from funext fun y ↦ hx y v]
    exact (hasDerivAt_prod_x hcx x v).deriv
  · rw [velDeriv1D_apply, show (fun w ↦ spatialDeriv1D (fun y ξ ↦ H (y, ξ)) x w) =
      fun w ↦ dirDeriv1 H (1, 0) (x, w) from funext fun w ↦ hx x w]
    exact (hasDerivAt_prod_v hcx x v).deriv
  · rw [spatialDeriv1D_apply, show (fun y ↦ velDeriv1D (fun z w ↦ H (z, w)) y v) =
      fun y ↦ dirDeriv1 H (0, 1) (y, v) from funext fun y ↦ hv y v,
      (hasDerivAt_prod_x hcv x v).deriv]
    exact dirDeriv2_symm hH (0, 1) (1, 0) (x, v)
  · rw [velDeriv1D_apply, show (fun w ↦ velDeriv1D (fun y ξ ↦ H (y, ξ)) x w) =
      fun w ↦ dirDeriv1 H (0, 1) (x, w) from funext fun w ↦ hv x w]
    exact (hasDerivAt_prod_v hcv x v).deriv

/-- Spatial moment integrability and Leibniz differentiation for a weighted `x`-differentiable
pair `(h, dh)`. -/
theorem weighted_step_x_moments {h dh : ℝ → ℝ → ℝ} {B : ℝ}
    (hh_c : Continuous (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hdh_c : Continuous (fun p : ℝ × ℝ ↦ dh p.1 p.2))
    (hdiff : ∀ y w, HasDerivAt (fun z ↦ h z w) (dh y w) y)
    (hh_b : ∀ y w, (1 + w ^ 2) ^ 2 * |h y w| ≤ B) (hdh_b : ∀ y w, (1 + w ^ 2) ^ 2 * |dh y w| ≤ B)
    (x : ℝ) :
    (∀ᶠ y in 𝓝 x, Integrable (fun w ↦ w * h y w) volume ∧
      Integrable (fun w ↦ w ^ 2 * h y w) volume) ∧
    HasDerivAt (fun y ↦ ∫ w : ℝ, w * h y w) (∫ w : ℝ, w * dh x w) x ∧
    HasDerivAt (fun y ↦ ∫ w : ℝ, w ^ 2 * h y w) (∫ w : ℝ, w ^ 2 * dh x w) x ∧
    Integrable (fun w ↦ w * dh x w) volume ∧ Integrable (fun w ↦ w ^ 2 * dh x w) volume := by
  have hm : ∀ y, AEStronglyMeasurable (h y) volume :=
    fun y ↦ (hh_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hdm : AEStronglyMeasurable (dh x) volume :=
    (hdh_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h1 : ∀ y, Integrable (fun w ↦ w * h y w) volume := fun y ↦ by
    simpa [pow_one] using (abs_integral_pow_mul_le_pi (hm y) (hh_b y) (k := 1) (by decide)).1
  have h2 : ∀ y, Integrable (fun w ↦ w ^ 2 * h y w) volume := fun y ↦
    (abs_integral_pow_mul_le_pi (hm y) (hh_b y) (k := 2) (by decide)).1
  refine ⟨Eventually.of_forall fun y ↦ ⟨h1 y, h2 y⟩, ?_, ?_, ?_, ?_⟩
  · simpa [pow_one] using hasDerivAt_integral_pow_mul_of_weighted hm hdm hdiff hdh_b (k := 1)
      (by decide) (by simpa [pow_one] using h1 x)
  · exact hasDerivAt_integral_pow_mul_of_weighted hm hdm hdiff hdh_b (k := 2) (by decide) (h2 x)
  · simpa [pow_one] using (abs_integral_pow_mul_le_pi hdm (hdh_b x) (k := 1) (by decide)).1
  · exact (abs_integral_pow_mul_le_pi hdm (hdh_b x) (k := 2) (by decide)).1

end Bounds1D

end Papers.arxiv_2608_07197
