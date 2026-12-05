module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Tung Quoc Le, "On the
   Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization",
   arXiv:2608.00482 (v1), https://arxiv.org/abs/2608.00482v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2608_00482.Defs
public import Papers.arxiv_2608_00482.Smoothness

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2608_00482.UnifiedFramework
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Sequential Convergence of AdaGrad under Generalized and Polynomially Modifiable Smoothness

Iterate convergence to global minimizers for `adaNorm`, `adaDiag`, and `adaFull` under `(L₀, L₁)`
generalized smoothness, `(L₀, L₁)` polynomially modifiable smoothness, and global `L`-smoothness
under standard Lean axioms:

1. **`adaNorm` under `(L₀, L₁)`-smoothness** (`tendsto_adaNorm_of_isL0L1GenSmooth`): convergence
   for all `δ > 0` and `0 < η ≤ 1 / (2 * L₁)`.
2. **Forbidden-interval barrier and compact-set convergence of `adaDiag` and `adaFull`**
   (`tendsto_adaDiag_of_barrier_sep`, `tendsto_adaFull_of_barrier_sep`,
   `exists_eta_tendsto_adaDiag_of_isL0L1GenSmooth`,
   `exists_eta_tendsto_adaFull_of_isL0L1GenSmooth`): unified `(s₁, s₂)` barrier summability and
   step-size threshold `η_star > 0` on compact initial sets `𝒞 ⊆ ℝⁿ`.
3. **Polynomially modifiable and `L`-smooth convergence for arbitrary `η > 0`**
   (`tendsto_adaGradIter_of_isPolyModifiableSmooth`, `tendsto_adaGradIter_of_isLSmooth`,
   `tendsto_adaFull_of_isLSmooth`).

## Main declarations

- **`AdaNorm` `(L₀, L₁)` convergence**: `tendsto_adaNorm_of_isL0L1GenSmooth`.
- **`AdaDiag` / `AdaFull` `(L₀, L₁)` barrier & compact-set convergence**:
  `tendsto_adaDiag_of_barrier_sep`, `tendsto_adaFull_of_barrier_sep`,
  `exists_eta_tendsto_adaDiag_of_isL0L1GenSmooth`, `exists_eta_tendsto_adaFull_of_isL0L1GenSmooth`.
- **Polynomially modifiable & `L`-smooth convergence**:
  `tendsto_adaGradIter_of_isPolyModifiableSmooth`, `tendsto_adaGradIter_of_isLSmooth`,
  `tendsto_adaFull_of_isLSmooth`.

## Source correspondence

Anchored to `{adagrad_sequence_convergence,appendix}.tex`
(`arXiv:2608.00482v1`):
- `\label{thm:adanorm-main}`,
  `\label{eq:telescope-L-smooth-alike-1}`: `tendsto_adaNorm_of_isL0L1GenSmooth`.
- `\label{theorem:adagrad-l0-l1-convergence}`,
  `\label{eq:s1-s2-construction-adafull}`: `tendsto_adaDiag_of_barrier_sep`,
  `tendsto_adaFull_of_barrier_sep`, `exists_eta_tendsto_adaDiag_of_isL0L1GenSmooth`,
  `exists_eta_tendsto_adaFull_of_isL0L1GenSmooth`.
- `\label{theorem:adagrad-l0-l1-modifiable-convergence}`, `\label{cor:adafull-L-smooth}`:
  `tendsto_adaGradIter_of_isPolyModifiableSmooth`, `tendsto_adaGradIter_of_isLSmooth`,
  `tendsto_adaFull_of_isLSmooth`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset Matrix Set Topology
open scoped Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2608_00482

/-! ### 1. Automatic Nonnegativity of `L₀`, Generalized Descent, and Telescoping Helpers -/

private theorem nonneg_L0_of_isL0L1GenSmooth_of_argMin_nonempty {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsmooth : IsL0L1GenSmooth L₀ L₁ f)
    (hmin : (argMinSet f).Nonempty) : 0 ≤ L₀ := by
  obtain ⟨x_star, hx_star⟩ := hmin
  have hmin_on : IsMinOn f Set.univ x_star := fun y _ ↦ mem_argMinSet_iff.mp hx_star y
  have hg0 : gradient f x_star = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr (hmin_on.isLocalMin univ_mem).fderiv_eq_zero
  have hH := (isL0L1GenSmooth_iff.mp hsmooth).2 x_star
  rw [hg0, norm_zero, mul_zero, add_zero] at hH
  exact (norm_nonneg _).trans hH

private theorem sub_inner_gradient_le_half_sq_mul_exp {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsmooth : IsL0L1GenSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (x y : EuclideanSpace ℝ (Fin n)) :
    f y - f x - ⟪gradient f x, y - x⟫_ℝ ≤
      ((L₀ + L₁ * ‖gradient f x‖) / 2) * ‖y - x‖ ^ 2 * Real.exp (L₁ * ‖y - x‖) := by
  have h1 := (le_abs_self _).trans (hsmooth.abs_sub_inner_gradient_le hL₁ x y)
  have hphi := genDescentPhi_le_half_sq_mul_exp (mul_nonneg hL₁.le (norm_nonneg (y - x)))
  refine h1.trans ((mul_le_mul_of_nonneg_left hphi (by positivity)).trans_eq ?_)
  field_simp [hL₁.ne']

private theorem adaGrad_step_inner_eq {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let x := adaGradIter variant f δ η x₀
    ⟪gradient f (x k), x (k + 1) - x k⟫_ℝ =
      -η * ⟪gradient f (x k), (adaGradPrecond variant f δ η x₀ k).toEuclideanLin
        (gradient f (x k))⟫_ℝ := by
  intro x
  rw [show x (k + 1) - x k =
      -(η • (adaGradPrecond variant f δ η x₀ k).toEuclideanLin (gradient f (x k))) by
      dsimp only [x]; rw [adaGradIter_succ, sub_sub_cancel_left],
    inner_neg_right, inner_smul_right]; ring

private theorem sum_range_telescope_adaGrad {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    let x := adaGradIter variant f δ η x₀
    ∑ k ∈ Finset.range (T + 1), (f (x k) - f (x (k + 1))) = f x₀ - f (x (T + 1)) := by
  intro x; have hx0 : x 0 = x₀ := adaGradIter_zero variant f δ η x₀
  rw [← hx0]; induction T with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private theorem toEuclideanLin_one_apply' {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by
  rw [← Matrix.toEuclideanCLM_apply, map_one]; rfl

/-! ### 2. Sequential Convergence of `AdaNorm` under `(L₀, L₁)`-Smoothness -/

/-- **Sequential convergence of `adaNorm` under `(L₀, L₁)` generalized smoothness**: for any
convex `(L₀, L₁)`-smooth objective `f : EuclideanSpace ℝ (Fin n) → ℝ` with `L₁ > 0` and nonempty
`argMinSet f`, the `adaNorm` iterate sequence converges to a global minimizer whenever `δ > 0` and
`0 < η ≤ 1 / (2 * L₁)`. -/
theorem tendsto_adaNorm_of_isL0L1GenSmooth {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsL0L1GenSmooth L₀ L₁ f) (hL₁ : 0 < L₁) (hmin : (argMinSet f).Nonempty)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη_le : η ≤ 1 / (2 * L₁))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x_star ∈ argMinSet f, Tendsto (adaGradIter .adaNorm f δ η x₀) atTop (𝓝 x_star) := by
  have hL₀ : 0 ≤ L₀ := nonneg_L0_of_isL0L1GenSmooth_of_argMin_nonempty hsmooth hmin
  rw [tendsto_adaGradIter_iff_summable_grad_sq hconv hsmooth.hasLocallyLipschitzGrad hmin
    .adaNorm hδ hη x₀]
  set x := adaGradIter .adaNorm f δ η x₀; obtain ⟨x_star, hx_star⟩ := hmin
  set E := Real.exp (1 / 2 : ℝ)
  have hE_lt : E < 2 := by
    have he1 : E * E = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
  have hηL : η * L₁ ≤ 1 / 2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * L₁)).mp hη_le]
  have hc_pos : 0 < η * (1 - E * η * L₁ / 2) :=
    mul_pos hη (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
  have hgk_le_S : ∀ k, ‖gradient f (x k)‖ ^ 2 ≤ gradNormSqSum f x k := fun k ↦ by
    cases k with
    | zero => rw [gradNormSqSum_zero]
    | succ k => rw [gradNormSqSum_succ]; linarith [gradNormSqSum_nonneg f x k]
  have hpsi_eq : ∀ k, ⟪gradient f (x k), (adaGradPrecond .adaNorm f δ η x₀ k).toEuclideanLin
      (gradient f (x k))⟫_ℝ =
      ‖gradient f (x k)‖ ^ 2 / Real.sqrt (δ ^ 2 + gradNormSqSum f x k) := fun k ↦ by
    rw [adaGradPrecond_adaNorm f hδ η x₀ k, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_apply', inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hphi_eq : ∀ k, ⟪gradient f (x k), (adaGradAccumulator .adaNorm f δ η x₀ k)⁻¹.toEuclideanLin
      (gradient f (x k))⟫_ℝ = ‖gradient f (x k)‖ ^ 2 / (δ ^ 2 + gradNormSqSum f x k) := fun k ↦ by
    have hd : 0 < δ ^ 2 + gradNormSqSum f x k :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (gradNormSqSum_nonneg f x k)
    rw [← norm_adaGradPrecond_toEuclideanLin_sq .adaNorm f hδ η x₀ k,
      adaGradPrecond_adaNorm f hδ η x₀ k, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_apply', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, one_pow,
      Real.sq_sqrt hd.le]; ring
  have hstep : ∀ k, η * (1 - E * η * L₁ / 2) *
      ⟪gradient f (x k), (adaGradPrecond .adaNorm f δ η x₀ k).toEuclideanLin
        (gradient f (x k))⟫_ℝ ≤
      (f (x k) - f (x (k + 1))) + (E * η ^ 2 * L₀ / 2) *
        ⟪gradient f (x k), (adaGradAccumulator .adaNorm f δ η x₀ k)⁻¹.toEuclideanLin
          (gradient f (x k))⟫_ℝ := fun k ↦ by
    set g := gradient f (x k); set d := δ ^ 2 + gradNormSqSum f x k
    have hd : 0 < d := add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (gradNormSqSum_nonneg f x k)
    have hphi_le : ‖g‖ ^ 2 / d ≤ 1 :=
      div_le_one_of_le₀ (by linarith [hgk_le_S k, sq_nonneg δ]) hd.le
    have hdx_sq : ‖x (k + 1) - x k‖ ^ 2 ≤ η ^ 2 := by
      rw [norm_adaGradIter_succ_sub_sq .adaNorm f hδ η x₀ k, hphi_eq k]; nlinarith [sq_nonneg η]
    have hdx : ‖x (k + 1) - x k‖ ≤ η := by nlinarith [norm_nonneg (x (k + 1) - x k), hη.le]
    have hexp : Real.exp (L₁ * ‖x (k + 1) - x k‖) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
    have hdesc := sub_inner_gradient_le_half_sq_mul_exp hsmooth hL₀ hL₁ (x k) (x (k + 1))
    rw [adaGrad_step_inner_eq .adaNorm f δ η x₀ k, hpsi_eq k] at hdesc
    have hrhs_le : ((L₀ + L₁ * ‖g‖) / 2) * ‖x (k + 1) - x k‖ ^ 2 *
        Real.exp (L₁ * ‖x (k + 1) - x k‖) ≤
        ((L₀ + L₁ * ‖g‖) / 2) * (η ^ 2 * (‖g‖ ^ 2 / d)) * E := by
      rw [norm_adaGradIter_succ_sub_sq .adaNorm f hδ η x₀ k, hphi_eq k]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have hcubic : ‖g‖ * (‖g‖ ^ 2 / d) ≤ ‖g‖ ^ 2 / Real.sqrt d := by
      have hg_le : ‖g‖ ≤ Real.sqrt d := by
        rw [← Real.sqrt_sq (norm_nonneg g)]
        exact Real.sqrt_le_sqrt (by linarith [hgk_le_S k, sq_nonneg δ])
      refine (mul_le_mul_of_nonneg_right hg_le (by positivity)).trans_eq ?_
      have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
      field_simp [hd.ne', (Real.sqrt_pos.mpr hd).ne']; rw [sq, hsd]; ring
    have hcomb : f (x (k + 1)) - f (x k) - -η * (‖g‖ ^ 2 / Real.sqrt d) ≤
        (E * η ^ 2 * L₀ / 2) * (‖g‖ ^ 2 / d) +
          (E * η ^ 2 * L₁ / 2) * (‖g‖ ^ 2 / Real.sqrt d) := by
      have h1 := hdesc.trans hrhs_le
      have h2 := mul_le_mul_of_nonneg_left hcubic (by positivity : 0 ≤ E * η ^ 2 * L₁ / 2)
      linarith
    rw [hpsi_eq k, hphi_eq k]; dsimp only [g, d] at hcomb ⊢; linarith
  refine summable_grad_sq_of_div_sqrt_le_add_log hδ hc_pos (C₀ := f x₀ - f x_star)
    (C₁ := E * η ^ 2 * L₀ / 2) (by positivity) fun T ↦ ?_
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (T + 1)) ↦ hstep k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_range_telescope_adaGrad .adaNorm f δ η x₀ T] at hsum
  have hf_min : f x_star ≤ f (x (T + 1)) := mem_argMinSet_iff.mp hx_star (x (T + 1))
  have hlhs := mul_le_mul_of_nonneg_left
    (gradNormSqSum_div_sqrt_le_sum_inner_adaGradPrecond .adaNorm f hδ η x₀ T) hc_pos.le
  have hrhs := mul_le_mul_of_nonneg_left
    (sum_inner_adaGradAccumulator_inv_le_adaNorm f hδ η x₀ T)
    (by positivity : 0 ≤ E * η ^ 2 * L₀ / 2)
  linarith

/-! ### 3. Unified Forbidden-Interval Barrier Argument for `AdaDiag` and `AdaFull` -/

private theorem barrier_func_pos_on_Icc {n : ℕ} {δ Δ B L₀ L₁ η α u : ℝ}
    (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hη : 0 < η) (hα : 0 < α)
    (hu_ge : (8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) +
      (10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2) ≤ u)
    (hu_le : u ≤ δ ^ 2 * (Real.exp (1 / (4 * η * L₁ * α) ^ 2) - 1)) :
    Δ / η + η * (n : ℝ) * L₀ * Real.log (1 + u / δ ^ 2) +
      η * α * L₁ * Real.sqrt (u * Real.log (1 + u / δ ^ 2)) < Real.sqrt u / 2 := by
  have hsmin_pos : 0 < 10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2 := by positivity
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hv_pos : 0 < 1 + u / δ ^ 2 := by positivity
  have hterm1 : Δ / η < Real.sqrt u / 8 := by
    have hsq : (8 * Δ / η) ^ 2 < u := by
      have : 0 < ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) +
          (10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2) := by positivity
      linarith
    have hlt : 8 * Δ / η < Real.sqrt u := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * Δ / η)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rw [mul_div_assoc] at hlt; linarith
  have hterm2 : η * (n : ℝ) * L₀ * Real.log (1 + u / δ ^ 2) ≤ Real.sqrt u / 8 := by
    set q := Real.sqrt (Real.sqrt (1 + u / δ ^ 2))
    have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hv_pos)
    have hq4_eq : q ^ 4 = 1 + u / δ ^ 2 := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = 1 + u / δ ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hv_pos.le]
    have hq4 : q ^ 4 = (u + δ ^ 2) / δ ^ 2 := by rw [hq4_eq]; field_simp [hδ.ne']; ring
    have hlog_le : Real.log (1 + u / δ ^ 2) ≤ 4 * q := by
      rw [← hq4_eq, Real.log_pow]; have := Real.log_le_sub_one_of_pos hq_pos; norm_num; linarith
    have hu_sub : (32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 ≤ u - δ ^ 2 := by
      linarith [sq_nonneg (8 * Δ / η)]
    have hpow4 : (32 * (n : ℝ) * η * L₀ * q) ^ 4 ≤ u ^ 2 := by
      calc (32 * (n : ℝ) * η * L₀ * q) ^ 4
          = ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2) * (u + δ ^ 2) := by rw [mul_pow, hq4]; ring
        _ ≤ (u - δ ^ 2) * (u + δ ^ 2) := mul_le_mul_of_nonneg_right hu_sub (by positivity)
        _ ≤ u ^ 2 := by linarith [pow_nonneg hδ.le 4]
    have hsu4 : (Real.sqrt u) ^ 4 = u ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hu_pos.le]
    have h32 : 32 * (n : ℝ) * η * L₀ * q ≤ Real.sqrt u := by
      by_contra hgt; push Not at hgt
      linarith [pow_lt_pow_left₀ hgt hsu_pos.le (by decide : 4 ≠ 0)]
    linarith [mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ η * (n : ℝ) * L₀)]
  have hterm3 : η * α * L₁ * Real.sqrt (u * Real.log (1 + u / δ ^ 2)) ≤ Real.sqrt u / 4 := by
    have hexp_le : 1 + u / δ ^ 2 ≤ Real.exp (1 / (4 * η * L₁ * α) ^ 2) := by
      linarith [(div_le_iff₀ (sq_pos_of_pos hδ)).mpr
        (by linarith : u ≤ (Real.exp (1 / (4 * η * L₁ * α) ^ 2) - 1) * δ ^ 2)]
    have hlog_bound : Real.log (1 + u / δ ^ 2) ≤ (1 / (4 * η * L₁ * α)) ^ 2 := by
      rw [div_pow, one_pow, ← Real.log_exp (1 / (4 * η * L₁ * α) ^ 2)]
      exact Real.log_le_log hv_pos hexp_le
    have hsqrt_log : Real.sqrt (Real.log (1 + u / δ ^ 2)) ≤ 1 / (4 * η * L₁ * α) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (4 * η * L₁ * α))]
      exact Real.sqrt_le_sqrt hlog_bound
    rw [Real.sqrt_mul hu_pos.le]
    calc η * α * L₁ * (Real.sqrt u * Real.sqrt (Real.log (1 + u / δ ^ 2)))
        = (η * α * L₁ * Real.sqrt (Real.log (1 + u / δ ^ 2))) * Real.sqrt u := by ring
      _ ≤ (η * α * L₁ * (1 / (4 * η * L₁ * α))) * Real.sqrt u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_log (by positivity)) hsu_pos.le
      _ = Real.sqrt u / 4 := by field_simp [hη.ne', hα.ne', hL₁.ne']
  linarith

private theorem summable_of_barrier_sep_core {n : ℕ} {variant : AdaGradVariant} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsmooth : IsL0L1GenSmooth L₀ L₁ f)
    {x_star x₀ : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ argMinSet f)
    {δ Δ B η M α : ℝ} (_hn : 0 < n) (hδ : 0 < δ) (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hη : 0 < η) (hM : 0 < M) (hα : 0 < α)
    (hα_sq : α ^ 2 = (n : ℝ) * M)
    (hf0 : f x₀ - f x_star ≤ Δ) (hg0 : ‖gradient f x₀‖ ^ 2 ≤ B)
    (hphi_le_M : ∀ k, ⟪gradient f (adaGradIter variant f δ η x₀ k),
      (adaGradAccumulator variant f δ η x₀ k)⁻¹.toEuclideanLin
        (gradient f (adaGradIter variant f δ η x₀ k))⟫_ℝ ≤ M)
    (hstep_log2 : η * L₁ * Real.sqrt M ≤ Real.log 2)
    (hsep : 10 * ((8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) +
        (10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2)) + 2 * L₀ ^ 2 / L₁ ^ 2 <
      δ ^ 2 * (Real.exp (1 / (4 * η * L₁ * α) ^ 2) - 1)) :
    Summable (fun k ↦ ‖gradient f (adaGradIter variant f δ η x₀ k)‖ ^ 2) := by
  set x := adaGradIter variant f δ η x₀
  set s₁ := (8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) +
    (10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2)
  set s₂ := δ ^ 2 * (Real.exp (1 / (4 * η * L₁ * α) ^ 2) - 1)
  have hs₁_pos : 0 < s₁ := by positivity
  have hL₁_dx : ∀ k, L₁ * ‖x (k + 1) - x k‖ ≤ Real.log 2 := fun k ↦ by
    have hsq : ‖x (k + 1) - x k‖ ^ 2 ≤ (η * Real.sqrt M) ^ 2 := by
      rw [norm_adaGradIter_succ_sub_sq variant f hδ η x₀ k, mul_pow, Real.sq_sqrt hM.le]
      exact mul_le_mul_of_nonneg_left (hphi_le_M k) (sq_nonneg η)
    have hdx : ‖x (k + 1) - x k‖ ≤ η * Real.sqrt M := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ η * Real.sqrt M)]
      exact Real.sqrt_le_sqrt hsq
    exact (mul_le_mul_of_nonneg_left hdx hL₁.le).trans ((by ring_nf :
      L₁ * (η * Real.sqrt M) = η * L₁ * Real.sqrt M).le.trans hstep_log2)
  have hkey : ∀ T : ℕ, gradNormSqSum f x T / Real.sqrt (δ ^ 2 + gradNormSqSum f x T) ≤
      Δ / η + η * (n : ℝ) * L₀ * Real.log (1 + gradNormSqSum f x T / δ ^ 2) +
        η * α * L₁ * Real.sqrt (gradNormSqSum f x T *
          Real.log (1 + gradNormSqSum f x T / δ ^ 2)) := fun T ↦ by
    set Φ : ℕ → ℝ := fun k ↦ ⟪gradient f (x k),
      (adaGradAccumulator variant f δ η x₀ k)⁻¹.toEuclideanLin (gradient f (x k))⟫_ℝ
    have hΦ_nn : ∀ k, 0 ≤ Φ k := fun k ↦
      inner_adaGradAccumulator_inv_nonneg variant f hδ η x₀ k _
    have hstep_desc : ∀ k, η * ⟪gradient f (x k),
        (adaGradPrecond variant f δ η x₀ k).toEuclideanLin (gradient f (x k))⟫_ℝ ≤
        (f (x k) - f (x (k + 1))) + η ^ 2 * (L₀ + L₁ * ‖gradient f (x k)‖) * Φ k := fun k ↦ by
      have hd := sub_inner_gradient_le_half_sq_mul_exp hsmooth hL₀ hL₁ (x k) (x (k + 1))
      have hexp2 : Real.exp (L₁ * ‖x (k + 1) - x k‖) ≤ 2 := by
        rw [← Real.exp_log two_pos]; exact Real.exp_le_exp.mpr (hL₁_dx k)
      rw [adaGrad_step_inner_eq variant f δ η x₀ k,
        norm_adaGradIter_succ_sub_sq variant f hδ η x₀ k] at hd
      have hmul := mul_le_mul_of_nonneg_left hexp2
        (mul_nonneg (by positivity : 0 ≤ (L₀ + L₁ * ‖gradient f (x k)‖) / 2)
          (mul_nonneg (sq_nonneg η) (hΦ_nn k)))
      dsimp only [Φ]; linarith
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (T + 1)) ↦ hstep_desc k
    have hsplit : ∑ k ∈ Finset.range (T + 1), η ^ 2 * (L₀ + L₁ * ‖gradient f (x k)‖) * Φ k =
        η ^ 2 * L₀ * (∑ k ∈ Finset.range (T + 1), Φ k) +
          η ^ 2 * L₁ * (∑ k ∈ Finset.range (T + 1), ‖gradient f (x k)‖ * Φ k) := by
      simp_rw [show ∀ k, η ^ 2 * (L₀ + L₁ * ‖gradient f (x k)‖) * Φ k =
        η ^ 2 * L₀ * Φ k + η ^ 2 * L₁ * (‖gradient f (x k)‖ * Φ k) from fun _ ↦ by ring]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      sum_range_telescope_adaGrad variant f δ η x₀ T, hsplit] at hsum
    have hsum_Φ : ∑ k ∈ Finset.range (T + 1), Φ k ≤
        (n : ℝ) * Real.log (1 + gradNormSqSum f x T / δ ^ 2) :=
      sum_inner_adaGradAccumulator_inv_le variant f hδ η x₀ T
    have hcs : ∑ k ∈ Finset.range (T + 1), ‖gradient f (x k)‖ * Φ k ≤
        α * Real.sqrt (gradNormSqSum f x T *
          Real.log (1 + gradNormSqSum f x T / δ ^ 2)) := by
      have hrewrite : ∑ k ∈ Finset.range (T + 1), ‖gradient f (x k)‖ * Φ k =
          ∑ k ∈ Finset.range (T + 1), Real.sqrt (Φ k) * (‖gradient f (x k)‖ * Real.sqrt (Φ k)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          conv_lhs => rw [← Real.mul_self_sqrt (hΦ_nn k)]
          ring
      have hcs0 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (T + 1))
        (fun k ↦ Real.sqrt (Φ k)) (fun k ↦ ‖gradient f (x k)‖ * Real.sqrt (Φ k))
      have hsq1 : ∑ k ∈ Finset.range (T + 1), Real.sqrt (Φ k) ^ 2 ≤
          (n : ℝ) * Real.log (1 + gradNormSqSum f x T / δ ^ 2) := by
        simpa only [Real.sq_sqrt (hΦ_nn _)] using hsum_Φ
      have hsq2 : ∑ k ∈ Finset.range (T + 1), (‖gradient f (x k)‖ * Real.sqrt (Φ k)) ^ 2 ≤
          M * gradNormSqSum f x T := by
        rw [gradNormSqSum_def, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hΦ_nn k), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hphi_le_M k) (sq_nonneg _)
      rw [hrewrite]
      refine hcs0.trans ((mul_le_mul (Real.sqrt_le_sqrt hsq1) (Real.sqrt_le_sqrt hsq2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
      have hlog_nn : 0 ≤ Real.log (1 + gradNormSqSum f x T / δ ^ 2) :=
        Real.log_nonneg (by linarith [div_nonneg (gradNormSqSum_nonneg f x T) (sq_nonneg δ)])
      rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg n) hlog_nn),
        show (n : ℝ) * Real.log (1 + gradNormSqSum f x T / δ ^ 2) * (M * gradNormSqSum f x T) =
          α ^ 2 * (gradNormSqSum f x T * Real.log (1 + gradNormSqSum f x T / δ ^ 2)) by
          rw [hα_sq]; ring,
        Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
    have hf_min : f x_star ≤ f (x (T + 1)) := mem_argMinSet_iff.mp hx_star (x (T + 1))
    have hlhs := mul_le_mul_of_nonneg_left
      (gradNormSqSum_div_sqrt_le_sum_inner_adaGradPrecond variant f hδ η x₀ T) hη.le
    have hmul_sum : η * (gradNormSqSum f x T / Real.sqrt (δ ^ 2 + gradNormSqSum f x T)) ≤
        η * (Δ / η + η * (n : ℝ) * L₀ * Real.log (1 + gradNormSqSum f x T / δ ^ 2) +
          η * α * L₁ * Real.sqrt (gradNormSqSum f x T *
            Real.log (1 + gradNormSqSum f x T / δ ^ 2))) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_Φ (by positivity : 0 ≤ η ^ 2 * L₀)
      have h2 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ η ^ 2 * L₁)
      have heq : Δ + η ^ 2 * L₀ * ((n : ℝ) * Real.log (1 + gradNormSqSum f x T / δ ^ 2)) +
          η ^ 2 * L₁ * (α * Real.sqrt (gradNormSqSum f x T *
            Real.log (1 + gradNormSqSum f x T / δ ^ 2))) =
          η * (Δ / η + η * (n : ℝ) * L₀ * Real.log (1 + gradNormSqSum f x T / δ ^ 2) +
            η * α * L₁ * Real.sqrt (gradNormSqSum f x T *
              Real.log (1 + gradNormSqSum f x T / δ ^ 2))) := by field_simp [hη.ne']
      linarith
    exact le_of_mul_le_mul_left hmul_sum hη
  have hjump : ∀ k,
      gradNormSqSum f x (k + 1) ≤ 9 * gradNormSqSum f x k + 2 * L₀ ^ 2 / L₁ ^ 2 := fun k ↦ by
    have hexp2 : Real.exp (L₁ * ‖x (k + 1) - x k‖) ≤ 2 := by
      rw [← Real.exp_log two_pos]; exact Real.exp_le_exp.mpr (hL₁_dx k)
    have hexp_sub : (Real.exp (L₁ * ‖x (k + 1) - x k‖) - 1) / L₁ ≤ 1 / L₁ :=
      div_le_div_of_nonneg_right (by linarith) hL₁.le
    have hinc := (hsmooth.norm_gradient_sub_le hL₁ (x k) (x (k + 1))).trans
      (mul_le_mul_of_nonneg_left hexp_sub (by positivity))
    have htri : ‖gradient f (x (k + 1))‖ ≤ 2 * ‖gradient f (x k)‖ + L₀ / L₁ := by
      have hna := norm_add_le (gradient f (x k)) (gradient f (x (k + 1)) - gradient f (x k))
      rw [add_sub_cancel] at hna
      have hsimp : (L₀ + L₁ * ‖gradient f (x k)‖) * (1 / L₁) =
          L₀ / L₁ + ‖gradient f (x k)‖ := by field_simp [hL₁.ne']
      linarith
    have hsq_next : ‖gradient f (x (k + 1))‖ ^ 2 ≤
        8 * ‖gradient f (x k)‖ ^ 2 + 2 * L₀ ^ 2 / L₁ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (2 * ‖gradient f (x k)‖ + L₀ / L₁) ^ 2 ≤
          8 * ‖gradient f (x k)‖ ^ 2 + 2 * (L₀ / L₁) ^ 2 := by
        nlinarith [sq_nonneg (2 * ‖gradient f (x k)‖ - L₀ / L₁)]
      rw [div_pow, ← mul_div_assoc] at h2; linarith
    have hgk_S : ‖gradient f (x k)‖ ^ 2 ≤ gradNormSqSum f x k := by
      cases k with
      | zero => rw [gradNormSqSum_zero]
      | succ m => rw [gradNormSqSum_succ]; linarith [gradNormSqSum_nonneg f x m]
    rw [gradNormSqSum_succ]; linarith
  have hS_le : ∀ k, gradNormSqSum f x k ≤ s₁ := fun k ↦ by
    induction k with
    | zero =>
      rw [gradNormSqSum_zero, show x 0 = x₀ from adaGradIter_zero variant f δ η x₀]
      have ha1 : 0 ≤ (8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) := by
        positivity
      dsimp only [s₁]; linarith [sq_nonneg δ, show 0 ≤ 2 * L₀ ^ 2 / L₁ ^ 2 by positivity]
    | succ k ih =>
      by_contra hgt; push Not at hgt
      have hle_s₂ : gradNormSqSum f x (k + 1) ≤ s₂ := by linarith [hjump k]
      have hδ_le_S : δ ^ 2 ≤ gradNormSqSum f x (k + 1) := by
        have ha1 : 0 ≤ (8 * Δ / η) ^ 2 + (32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 := by positivity
        have ha2 : 0 ≤ 10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2 := by positivity
        dsimp only [s₁] at hgt; linarith
      have hlhs_half : Real.sqrt (gradNormSqSum f x (k + 1)) / 2 ≤
          gradNormSqSum f x (k + 1) / Real.sqrt (δ ^ 2 + gradNormSqSum f x (k + 1)) := by
        set u := gradNormSqSum f x (k + 1)
        have hu_pos : 0 < u := lt_of_lt_of_le (sq_pos_of_pos hδ) hδ_le_S
        have hden : Real.sqrt (δ ^ 2 + u) ≤ 2 * Real.sqrt u := by
          rw [show (2 : ℝ) * Real.sqrt u = Real.sqrt (4 * u) by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
          exact Real.sqrt_le_sqrt (by linarith)
        rw [div_le_div_iff₀ two_pos (Real.sqrt_pos.mpr (by positivity))]
        nlinarith [Real.mul_self_sqrt hu_pos.le, Real.sqrt_nonneg u]
      linarith [barrier_func_pos_on_Icc (n := n) hδ hΔ hB hL₀ hL₁ hη hα hgt.le hle_s₂,
        hkey (k + 1)]
  refine summable_of_sum_range_le (c := s₁) (fun k ↦ sq_nonneg ‖gradient f (x k)‖) fun m ↦ ?_
  cases m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact hs₁_pos.le
  | succ m => rw [← gradNormSqSum_def]; exact hS_le m

/-- **Barrier-separation convergence theorem for `adaDiag` under `(L₀, L₁)`-smoothness**: whenever
`0 < n`, `0 < L₁`, `0 < δ`, `0 < η ≤ log 2 / (L₁ * √n)`, `f x₀ - f x_star ≤ Δ`,
`‖∇ f x₀‖² ≤ B`, and the forbidden-interval separation `10 * s₁ + 2 * L₀² / L₁² < s₂` holds for
`s₂ = δ² * (exp (1 / (4 * η * L₁ * n)²) - 1)`, the `adaDiag` iterates converge to a minimizer. -/
theorem tendsto_adaDiag_of_barrier_sep {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsL0L1GenSmooth L₀ L₁ f) {x_star x₀ : EuclideanSpace ℝ (Fin n)}
    (hx_star : x_star ∈ argMinSet f) {δ Δ B η : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hL₁ : 0 < L₁) (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hη : 0 < η)
    (hf0 : f x₀ - f x_star ≤ Δ) (hg0 : ‖gradient f x₀‖ ^ 2 ≤ B)
    (hη_log : η ≤ Real.log 2 / (L₁ * Real.sqrt n))
    (hsep : 10 * ((8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) +
        (10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2)) + 2 * L₀ ^ 2 / L₁ ^ 2 <
      δ ^ 2 * (Real.exp (1 / (4 * η * L₁ * (n : ℝ)) ^ 2) - 1)) :
    ∃ z ∈ argMinSet f, Tendsto (adaGradIter .adaDiag f δ η x₀) atTop (𝓝 z) := by
  have hmin : (argMinSet f).Nonempty := ⟨x_star, hx_star⟩
  have hL₀ : 0 ≤ L₀ := nonneg_L0_of_isL0L1GenSmooth_of_argMin_nonempty hsmooth hmin
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstep_log2 : η * L₁ * Real.sqrt n ≤ Real.log 2 := by
    have := (le_div_iff₀ (mul_pos hL₁ (Real.sqrt_pos.mpr hn'))).mp hη_log; linarith
  rw [tendsto_adaGradIter_iff_summable_grad_sq hconv hsmooth.hasLocallyLipschitzGrad hmin
    .adaDiag hδ hη x₀]
  exact summable_of_barrier_sep_core hsmooth hx_star hn hδ hL₀ hL₁ hΔ hB hη hn' hn'
    (by ring) hf0 hg0 (inner_adaGradAccumulator_inv_adaDiag_le f hδ η x₀) hstep_log2 hsep

/-- **Barrier-separation convergence theorem for `adaFull` under `(L₀, L₁)`-smoothness**: whenever
`0 < n`, `0 < L₁`, `0 < δ`, `0 < η ≤ log 2 / L₁`, `f x₀ - f x_star ≤ Δ`, `‖∇ f x₀‖² ≤ B`, and
the forbidden-interval separation `10 * s₁ + 2 * L₀² / L₁² < s₂` holds for
`s₂ = δ² * (exp (1 / ((4 * η * L₁)² * n)) - 1)`, `adaFull` converges to a global minimizer. -/
theorem tendsto_adaFull_of_barrier_sep {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsL0L1GenSmooth L₀ L₁ f) {x_star x₀ : EuclideanSpace ℝ (Fin n)}
    (hx_star : x_star ∈ argMinSet f) {δ Δ B η : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hL₁ : 0 < L₁) (hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hη : 0 < η)
    (hf0 : f x₀ - f x_star ≤ Δ) (hg0 : ‖gradient f x₀‖ ^ 2 ≤ B)
    (hη_log : η ≤ Real.log 2 / L₁)
    (hsep : 10 * ((8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) +
        (10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2)) + 2 * L₀ ^ 2 / L₁ ^ 2 <
      δ ^ 2 * (Real.exp (1 / ((4 * η * L₁) ^ 2 * (n : ℝ))) - 1)) :
    ∃ z ∈ argMinSet f, Tendsto (adaGradIter .adaFull f δ η x₀) atTop (𝓝 z) := by
  have hmin : (argMinSet f).Nonempty := ⟨x_star, hx_star⟩
  have hL₀ : 0 ≤ L₀ := nonneg_L0_of_isL0L1GenSmooth_of_argMin_nonempty hsmooth hmin
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have hstep_log2 : η * L₁ * Real.sqrt 1 ≤ Real.log 2 := by
    rw [Real.sqrt_one, mul_one]; exact (le_div_iff₀ hL₁).mp hη_log
  rw [← show (4 * η * L₁ * Real.sqrt n) ^ 2 = (4 * η * L₁) ^ 2 * (n : ℝ) by
    rw [mul_pow, Real.sq_sqrt hn'.le]] at hsep
  rw [tendsto_adaGradIter_iff_summable_grad_sq hconv hsmooth.hasLocallyLipschitzGrad hmin
    .adaFull hδ hη x₀]
  exact summable_of_barrier_sep_core hsmooth hx_star hn hδ hL₀ hL₁ hΔ hB hη zero_lt_one hsn
    (by rw [Real.sq_sqrt hn'.le, mul_one]) hf0 hg0
    (inner_adaGradAccumulator_inv_adaFull_le_one f hδ η x₀) hstep_log2 hsep

/-! ### 4. Compact-Initialization Convergence of `AdaDiag` and `AdaFull` -/

private theorem mul_pow_lt_mul_exp {δ a R u : ℝ} {m : ℕ} (hδ : 0 < δ) (ha : 0 < a) (_hR : 0 < R)
    (hu : max 1 ((R / δ ^ 2) * ((m + 1).factorial : ℝ) / a ^ (m + 1) + 1) ≤ u) :
    R * u ^ (2 * m) < δ ^ 2 * Real.exp (a * u ^ 2) := by
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hpow := Real.pow_div_factorial_le_exp (a * u ^ 2) (by positivity) (m + 1)
  have hfac : 0 < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hgt1 : (R / δ ^ 2) * ((m + 1).factorial : ℝ) / a ^ (m + 1) < u := by
    linarith [(le_max_right 1 _).trans hu]
  have hu2_gt : (R / δ ^ 2) * ((m + 1).factorial : ℝ) / a ^ (m + 1) < u ^ 2 :=
    lt_of_lt_of_le hgt1 (by nlinarith)
  have hcoef : R / δ ^ 2 < (a ^ (m + 1) / ((m + 1).factorial : ℝ)) * u ^ 2 := by
    have h1 := (div_lt_iff₀ (pow_pos ha (m + 1))).mp hu2_gt
    rw [div_mul_eq_mul_div, lt_div_iff₀ hfac]; linarith
  have hmul := mul_lt_mul_of_pos_right hcoef (by positivity : 0 < u ^ (2 * m))
  have hring : (a ^ (m + 1) / ((m + 1).factorial : ℝ)) * u ^ 2 * u ^ (2 * m) =
      (a * u ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ) := by rw [mul_pow, ← pow_mul]; ring_nf
  have hlt : (R / δ ^ 2) * u ^ (2 * m) < Real.exp (a * u ^ 2) := by linarith
  linarith [(div_lt_iff₀ (sq_pos_of_pos hδ)).mp (by rwa [div_mul_eq_mul_div] at hlt)]

private theorem exists_eta_barrier_sep {n : ℕ} {δ Δ B L₀ L₁ α β : ℝ}
    (hδ : 0 < δ) (_hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (_hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hα : 0 < α) (hβ : 0 < β) :
    ∃ η_star > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η_star →
      η ≤ Real.log 2 / β ∧
      10 * ((8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) +
          (10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2)) + 2 * L₀ ^ 2 / L₁ ^ 2 <
        δ ^ 2 * (Real.exp (1 / (4 * η * L₁ * α) ^ 2) - 1) := by
  let a : ℝ := 1 / (4 * L₁ * α) ^ 2; have ha : 0 < a := by positivity
  let R : ℝ := 640 * Δ ^ 2 + 10 * ((32 * (n : ℝ) * L₀) ^ 4 / δ ^ 2) + 11 * δ ^ 2 +
    100 * (B + δ ^ 2 / 3) + 22 * (L₀ ^ 2 / L₁ ^ 2)
  have hR : 0 < R := by positivity
  let X : ℝ := max 1 ((R / δ ^ 2) * ((1 + 1).factorial : ℝ) / a ^ (1 + 1) + 1)
  have hX : 1 ≤ X := le_max_left _ _
  refine ⟨min (Real.log 2 / β) (1 / X),
    lt_min (div_pos (Real.log_pos one_lt_two) hβ) (div_pos one_pos (by linarith)),
    fun η hη hη_le ↦ ⟨hη_le.trans (min_le_left _ _), ?_⟩⟩
  set x := 1 / η
  have hx_ge : X ≤ x := (le_div_iff₀ hη).mpr <| by
    linarith [(le_div_iff₀ (by linarith : 0 < X)).mp (hη_le.trans (min_le_right _ _))]
  have hη1 : η ≤ 1 := by linarith [(le_div_iff₀ hη).mp (hX.trans hx_ge)]
  have hbase : 32 * (n : ℝ) * η * L₀ ≤ 32 * (n : ℝ) * L₀ := by
    nlinarith [show 0 ≤ 32 * (n : ℝ) * L₀ by positivity]
  have hη4 : (32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 ≤ (32 * (n : ℝ) * L₀) ^ 4 / δ ^ 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase 4) (sq_nonneg δ)
  have h8 : (8 * Δ / η) ^ 2 = 64 * Δ ^ 2 * x ^ 2 := by dsimp only [x]; field_simp [hη.ne']; ring
  have hlhs : 10 * ((8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * L₀) ^ 4 / δ ^ 2 + δ ^ 2) +
        (10 * (B + δ ^ 2 / 3) + 2 * L₀ ^ 2 / L₁ ^ 2)) + 2 * L₀ ^ 2 / L₁ ^ 2 + δ ^ 2 ≤
      R * x ^ 2 := by
    have hr : 2 * L₀ ^ 2 / L₁ ^ 2 = 2 * (L₀ ^ 2 / L₁ ^ 2) := by ring
    rw [h8, hr]; dsimp only [R]; have hx2 : 1 ≤ x ^ 2 := by nlinarith [hX.trans hx_ge]
    have hc : 0 ≤ 10 * ((32 * (n : ℝ) * L₀) ^ 4 / δ ^ 2) + 11 * δ ^ 2 +
        100 * (B + δ ^ 2 / 3) + 22 * (L₀ ^ 2 / L₁ ^ 2) := by positivity
    nlinarith
  have hexp := mul_pow_lt_mul_exp (m := 1) hδ ha hR hx_ge
  rw [show 2 * 1 = 2 by rfl, show a * x ^ 2 = 1 / (4 * η * L₁ * α) ^ 2 by
    dsimp only [a, x]; field_simp [hη.ne', hL₁.ne', hα.ne']] at hexp
  linarith

private theorem isL0L1GenSmooth_max_one {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsmooth : IsL0L1GenSmooth L₀ L₁ f) :
    IsL0L1GenSmooth L₀ (max L₁ 1) f := by
  rw [isL0L1GenSmooth_iff] at hsmooth ⊢
  refine ⟨hsmooth.1, fun x ↦ (hsmooth.2 x).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right (le_max_left L₁ 1) (norm_nonneg (gradient f x))]

private theorem exists_compact_bounds {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsmooth : IsL0L1GenSmooth L₀ L₁ f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ argMinSet f)
    {𝒞 : Set (EuclideanSpace ℝ (Fin n))} (h𝒞 : IsCompact 𝒞) (hne : 𝒞.Nonempty) :
    ∃ Δ B : ℝ, 0 ≤ Δ ∧ 0 ≤ B ∧
      (∀ x₀ ∈ 𝒞, f x₀ - f x_star ≤ Δ) ∧ (∀ x₀ ∈ 𝒞, ‖gradient f x₀‖ ^ 2 ≤ B) := by
  have hloc := hsmooth.hasLocallyLipschitzGrad; rw [hasLocallyLipschitzGrad_iff] at hloc
  obtain ⟨z₁, _, hmax₁⟩ := h𝒞.exists_isMaxOn hne
    (hloc.1.continuous.sub continuous_const).continuousOn
  obtain ⟨z₂, _, hmax₂⟩ := h𝒞.exists_isMaxOn hne
    ((continuous_norm.pow 2).comp hloc.2.continuous).continuousOn
  exact ⟨f z₁ - f x_star, ‖gradient f z₂‖ ^ 2, by linarith [mem_argMinSet_iff.mp hx_star z₁],
    sq_nonneg _, fun x₀ hx₀ ↦ hmax₁ hx₀, fun x₀ hx₀ ↦ hmax₂ hx₀⟩

/-- **Sequential convergence of `adaDiag` under `(L₀, L₁)` generalized smoothness on compact
initial sets**: for any convex `(L₀, L₁)`-smooth `f : EuclideanSpace ℝ (Fin n) → ℝ` with nonempty
`argMinSet f`, `δ > 0`, and compact `𝒞 ⊆ ℝⁿ`, there exists `η_star > 0` such that for every
`0 < η ≤ η_star` and `x₀ ∈ 𝒞`, the `adaDiag` iterates converge to a point of `argMinSet f`. -/
theorem exists_eta_tendsto_adaDiag_of_isL0L1GenSmooth {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsL0L1GenSmooth L₀ L₁ f) (hmin : (argMinSet f).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) {𝒞 : Set (EuclideanSpace ℝ (Fin n))} (h𝒞 : IsCompact 𝒞) :
    ∃ η_star > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η_star → ∀ x₀ ∈ 𝒞,
      ∃ x_star ∈ argMinSet f, Tendsto (adaGradIter .adaDiag f δ η x₀) atTop (𝓝 x_star) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x_star, hx_star⟩ := hmin
    exact ⟨1, one_pos, fun η _ _ x₀ _ ↦
      ⟨x_star, hx_star, tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _⟩⟩
  rcases 𝒞.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ _ _ hx₀ ↦ False.elim hx₀⟩
  obtain ⟨x_star, hx_star⟩ := hmin; set L₁' := max L₁ 1
  have hL₁' : 0 < L₁' := lt_of_lt_of_le one_pos (le_max_right L₁ 1)
  have hsmooth' : IsL0L1GenSmooth L₀ L₁' f := isL0L1GenSmooth_max_one hsmooth
  have hL₀ : 0 ≤ L₀ := nonneg_L0_of_isL0L1GenSmooth_of_argMin_nonempty hsmooth' ⟨x_star, hx_star⟩
  obtain ⟨Δ, B, hΔ, hB, hf_le, hg_le⟩ := exists_compact_bounds hsmooth' hx_star h𝒞 hne
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨η_star, hη_pos, hη_sep⟩ := exists_eta_barrier_sep (n := n) hδ hΔ hB hL₀ hL₁' hn'
    (mul_pos hL₁' (Real.sqrt_pos.mpr hn'))
  refine ⟨η_star, hη_pos, fun η hη hη_le x₀ hx₀ ↦ ?_⟩
  obtain ⟨hlog, hsep⟩ := hη_sep hη hη_le
  exact tendsto_adaDiag_of_barrier_sep hconv hsmooth' hx_star hn hδ hL₁' hΔ hB hη
    (hf_le x₀ hx₀) (hg_le x₀ hx₀) hlog hsep

/-- **Sequential convergence of `adaFull` under `(L₀, L₁)` generalized smoothness on compact
initial sets**: for any convex `(L₀, L₁)`-smooth `f : EuclideanSpace ℝ (Fin n) → ℝ` with nonempty
`argMinSet f`, `δ > 0`, and compact `𝒞 ⊆ ℝⁿ`, there exists `η_star > 0` such that for every
`0 < η ≤ η_star` and `x₀ ∈ 𝒞`, the `adaFull` iterates converge to a point of `argMinSet f`. -/
theorem exists_eta_tendsto_adaFull_of_isL0L1GenSmooth {n : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsL0L1GenSmooth L₀ L₁ f) (hmin : (argMinSet f).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) {𝒞 : Set (EuclideanSpace ℝ (Fin n))} (h𝒞 : IsCompact 𝒞) :
    ∃ η_star > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η_star → ∀ x₀ ∈ 𝒞,
      ∃ x_star ∈ argMinSet f, Tendsto (adaGradIter .adaFull f δ η x₀) atTop (𝓝 x_star) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x_star, hx_star⟩ := hmin
    exact ⟨1, one_pos, fun η _ _ x₀ _ ↦
      ⟨x_star, hx_star, tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _⟩⟩
  rcases 𝒞.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ _ _ hx₀ ↦ False.elim hx₀⟩
  obtain ⟨x_star, hx_star⟩ := hmin; set L₁' := max L₁ 1
  have hL₁' : 0 < L₁' := lt_of_lt_of_le one_pos (le_max_right L₁ 1)
  have hsmooth' : IsL0L1GenSmooth L₀ L₁' f := isL0L1GenSmooth_max_one hsmooth
  have hL₀ : 0 ≤ L₀ := nonneg_L0_of_isL0L1GenSmooth_of_argMin_nonempty hsmooth' ⟨x_star, hx_star⟩
  obtain ⟨Δ, B, hΔ, hB, hf_le, hg_le⟩ := exists_compact_bounds hsmooth' hx_star h𝒞 hne
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  obtain ⟨η_star, hη_pos, hη_sep⟩ := exists_eta_barrier_sep (n := n) hδ hΔ hB hL₀ hL₁' hsn hL₁'
  refine ⟨η_star, hη_pos, fun η hη hη_le x₀ hx₀ ↦ ?_⟩
  obtain ⟨hlog, hsep⟩ := hη_sep hη hη_le
  rw [show (4 * η * L₁' * Real.sqrt n) ^ 2 = (4 * η * L₁') ^ 2 * (n : ℝ) by
    rw [mul_pow, Real.sq_sqrt hn'.le]] at hsep
  exact tendsto_adaFull_of_barrier_sep hconv hsmooth' hx_star hn hδ hL₁' hΔ hB hη
    (hf_le x₀ hx₀) (hg_le x₀ hx₀) hlog hsep

/-! ### 5. Convergence under Polynomially Modifiable Smoothness and Global `L`-Smoothness -/

private theorem eval_le_sum_abs_coeff_mul_pow (P : Polynomial ℝ) {u : ℝ} (hu : 1 ≤ u) :
    P.eval u ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * u ^ P.natDegree := by
  have hu0 : 0 ≤ u := by linarith
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi ↦ ?_))
  rw [abs_mul, abs_pow, abs_of_nonneg hu0]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hu (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (abs_nonneg _)

private theorem exists_index_poly_modifiable_sep {n : ℕ} {ℓ : ℕ → ℝ} (hℓ_pos : ∀ j, 0 < ℓ j)
    (hℓ_lim : Tendsto ℓ atTop (𝓝 0)) (P : Polynomial ℝ) (hP_nn : ∀ t, 0 ≤ t → 0 ≤ P.eval t)
    {δ Δ B η α β₀ : ℝ} (hδ : 0 < δ) (_hΔ : 0 ≤ Δ) (hB : 0 ≤ B) (hη : 0 < η)
    (hα : 0 < α) (hβ₀ : 0 < β₀) :
    ∃ j : ℕ, η ≤ Real.log 2 / (ℓ j * β₀) ∧
      10 * ((8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * P.eval (1 / ℓ j)) ^ 4 / δ ^ 2 + δ ^ 2) +
          (10 * (B + δ ^ 2 / 3) + 2 * (P.eval (1 / ℓ j)) ^ 2 / (ℓ j) ^ 2)) +
        2 * (P.eval (1 / ℓ j)) ^ 2 / (ℓ j) ^ 2 <
      δ ^ 2 * (Real.exp (1 / (4 * η * ℓ j * α) ^ 2) - 1) := by
  let d := P.natDegree; let m := 2 * d + 1
  let MP : ℝ := ∑ i ∈ Finset.range (d + 1), |P.coeff i|
  have hMP_nn : 0 ≤ MP := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let a₀ : ℝ := 1 / (4 * η * α) ^ 2; have ha₀ : 0 < a₀ := by positivity
  let R : ℝ := 10 * (8 * Δ / η) ^ 2 + 10 * ((32 * (n : ℝ) * η * MP) ^ 4 / δ ^ 2) +
    11 * δ ^ 2 + 100 * (B + δ ^ 2 / 3) + 22 * MP ^ 2
  have hR : 0 < R := by positivity
  let U : ℝ := max 1 ((R / δ ^ 2) * ((m + 1).factorial : ℝ) / a₀ ^ (m + 1) + 1)
  have hU1 : 1 ≤ U := le_max_left _ _
  let τ : ℝ := min (Real.log 2 / (η * β₀)) (1 / U)
  have hτ_pos : 0 < τ :=
    lt_min (div_pos (Real.log_pos one_lt_two) (mul_pos hη hβ₀)) (div_pos one_pos (by linarith))
  obtain ⟨j, hj⟩ := (hℓ_lim.eventually (gt_mem_nhds hτ_pos)).exists
  have hℓj := hℓ_pos j; refine ⟨j, ?_, ?_⟩
  · have hmul := (le_div_iff₀ (mul_pos hη hβ₀)).mp (hj.le.trans (min_le_left _ _))
    exact (le_div_iff₀ (mul_pos hℓj hβ₀)).mpr (by linarith)
  · set u := 1 / ℓ j
    have hu_ge : U ≤ u := (le_div_iff₀ hℓj).mpr <| by
      linarith [(le_div_iff₀ (by linarith : 0 < U)).mp (hj.le.trans (min_le_right _ _))]
    have hu1 : 1 ≤ u := hU1.trans hu_ge
    have hL₀_nn : 0 ≤ P.eval u := hP_nn u (by positivity)
    have hL₀_le : P.eval u ≤ MP * u ^ d := eval_le_sum_abs_coeff_mul_pow P hu1
    have hu_0 : 1 ≤ u ^ (2 * m) := one_le_pow₀ hu1
    have hterm_L0_4 : (32 * (n : ℝ) * η * P.eval u) ^ 4 / δ ^ 2 ≤
        ((32 * (n : ℝ) * η * MP) ^ 4 / δ ^ 2) * u ^ (2 * m) := by
      have hp : (32 * (n : ℝ) * η * P.eval u) ^ 4 ≤
          (32 * (n : ℝ) * η * MP) ^ 4 * u ^ (2 * m) :=
        calc (32 * (n : ℝ) * η * P.eval u) ^ 4
            ≤ (32 * (n : ℝ) * η * (MP * u ^ d)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (by gcongr) 4
          _ = (32 * (n : ℝ) * η * MP) ^ 4 * u ^ (4 * d) := by ring
          _ ≤ (32 * (n : ℝ) * η * MP) ^ 4 * u ^ (2 * m) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega)) (by positivity)
      exact (div_le_div_of_nonneg_right hp (sq_nonneg δ)).trans_eq (by ring)
    have hterm_ratio : (P.eval u) ^ 2 / (ℓ j) ^ 2 ≤ MP ^ 2 * u ^ (2 * m) := by
      rw [show (P.eval u) ^ 2 / (ℓ j) ^ 2 = (P.eval u) ^ 2 * u ^ 2 by
        dsimp only [u]; field_simp [hℓj.ne']]
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hL₀_nn hL₀_le 2) (sq_nonneg u)).trans ?_
      rw [show (MP * u ^ d) ^ 2 * u ^ 2 = MP ^ 2 * u ^ (2 * d + 2) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega)) (sq_nonneg MP)
    have hlhs : 10 * ((8 * Δ / η) ^ 2 + ((32 * (n : ℝ) * η * P.eval u) ^ 4 / δ ^ 2 + δ ^ 2) +
          (10 * (B + δ ^ 2 / 3) + 2 * (P.eval u) ^ 2 / (ℓ j) ^ 2)) +
        2 * (P.eval u) ^ 2 / (ℓ j) ^ 2 + δ ^ 2 ≤ R * u ^ (2 * m) := by
      have hc : 0 ≤ 10 * (8 * Δ / η) ^ 2 + 11 * δ ^ 2 + 100 * (B + δ ^ 2 / 3) := by positivity
      have hr : 2 * (P.eval u) ^ 2 / (ℓ j) ^ 2 = 2 * ((P.eval u) ^ 2 / (ℓ j) ^ 2) := by ring
      rw [hr]; dsimp only [R]; nlinarith
    have hexp := mul_pow_lt_mul_exp (m := m) hδ ha₀ hR hu_ge
    rw [show a₀ * u ^ 2 = 1 / (4 * η * ℓ j * α) ^ 2 by
      dsimp only [a₀, u]; field_simp [hη.ne', hℓj.ne', hα.ne']] at hexp
    linarith

/-- **Sequential convergence of AdaGrad for arbitrary step size under `(L₀, L₁)` polynomially
modifiable smoothness**: for any convex objective `f : EuclideanSpace ℝ (Fin n) → ℝ` satisfying
`IsPolyModifiableSmooth f` with nonempty `argMinSet f`, all three AdaGrad variants converge to a
global minimizer for any `δ > 0`, `η > 0`, and initial point `x₀`. -/
theorem tendsto_adaGradIter_of_isPolyModifiableSmooth {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsPolyModifiableSmooth f) (hmin : (argMinSet f).Nonempty)
    (variant : AdaGradVariant) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x_star ∈ argMinSet f, Tendsto (adaGradIter variant f δ η x₀) atTop (𝓝 x_star) := by
  rw [isPolyModifiableSmooth_iff] at hsmooth
  obtain ⟨_, ℓ, P, hℓ_pos, hℓ_lim, hP_nn, hgen⟩ := hsmooth
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x_star, hx_star⟩ := hmin
    exact ⟨x_star, hx_star, tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨x_star, hx_star⟩ := hmin
  have hΔ : 0 ≤ f x₀ - f x_star := by linarith [mem_argMinSet_iff.mp hx_star x₀]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  cases variant with
  | adaNorm =>
    obtain ⟨j, hj⟩ := (hℓ_lim.eventually (gt_mem_nhds (by positivity : 0 < 1 / (2 * η)))).exists
    have hη_le : η ≤ 1 / (2 * ℓ j) := (le_div_iff₀ (mul_pos two_pos (hℓ_pos j))).mpr
      (by linarith [(lt_div_iff₀ (by positivity : 0 < 2 * η)).mp hj])
    exact tendsto_adaNorm_of_isL0L1GenSmooth hconv (hgen j) (hℓ_pos j) ⟨x_star, hx_star⟩ hδ hη
      hη_le x₀
  | adaDiag =>
    obtain ⟨j, hlog, hsep⟩ := exists_index_poly_modifiable_sep (n := n) hℓ_pos hℓ_lim P hP_nn
      hδ hΔ (sq_nonneg ‖gradient f x₀‖) hη hn' hsn
    exact tendsto_adaDiag_of_barrier_sep hconv (hgen j) hx_star hn hδ (hℓ_pos j) hΔ
      (sq_nonneg _) hη le_rfl le_rfl hlog hsep
  | adaFull =>
    obtain ⟨j, hlog, hsep⟩ := exists_index_poly_modifiable_sep (n := n) hℓ_pos hℓ_lim P hP_nn
      hδ hΔ (sq_nonneg ‖gradient f x₀‖) hη hsn one_pos
    rw [mul_one] at hlog
    rw [show (4 * η * ℓ j * Real.sqrt n) ^ 2 = (4 * η * ℓ j) ^ 2 * (n : ℝ) by
      rw [mul_pow, Real.sq_sqrt hn'.le]] at hsep
    exact tendsto_adaFull_of_barrier_sep hconv (hgen j) hx_star hn hδ (hℓ_pos j) hΔ
      (sq_nonneg _) hη le_rfl le_rfl hlog hsep

/-- **Sequential convergence of all AdaGrad variants under global `L`-smoothness**: for any convex
`L`-smooth objective `f : EuclideanSpace ℝ (Fin n) → ℝ` with nonempty `argMinSet f` (requiring no
`C²` regularity), all three AdaGrad variants converge to a global minimizer for any `δ > 0`,
`η > 0`, and initial point `x₀`. -/
theorem tendsto_adaGradIter_of_isLSmooth {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsLSmooth L f) (hmin : (argMinSet f).Nonempty)
    (variant : AdaGradVariant) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x_star ∈ argMinSet f, Tendsto (adaGradIter variant f δ η x₀) atTop (𝓝 x_star) := by
  rw [tendsto_adaGradIter_iff_summable_grad_sq hconv hsmooth.hasLocallyLipschitzGrad hmin
    variant hδ hη x₀]
  set x := adaGradIter variant f δ η x₀; obtain ⟨x_star, hx_star⟩ := hmin
  let L' : ℝ := max L 0; have hL'_nn : 0 ≤ L' := le_max_right L 0
  have hsmooth' : IsLSmooth L' f := by
    rw [isLSmooth_iff] at hsmooth ⊢
    exact ⟨hsmooth.1, fun u v ↦ (hsmooth.2 u v).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))⟩
  have hstep : ∀ k, η * ⟪gradient f (x k),
      (adaGradPrecond variant f δ η x₀ k).toEuclideanLin (gradient f (x k))⟫_ℝ ≤
      (f (x k) - f (x (k + 1))) + (η ^ 2 * L' / 2) *
        ⟪gradient f (x k), (adaGradAccumulator variant f δ η x₀ k)⁻¹.toEuclideanLin
          (gradient f (x k))⟫_ℝ := fun k ↦ by
    have hd := (le_abs_self _).trans (hsmooth'.abs_sub_inner_gradient_le (x k) (x (k + 1)))
    rw [adaGrad_step_inner_eq variant f δ η x₀ k,
      norm_adaGradIter_succ_sub_sq variant f hδ η x₀ k] at hd; linarith
  refine summable_grad_sq_of_div_sqrt_le_add_log hδ hη (C₀ := f x₀ - f x_star)
    (C₁ := (η ^ 2 * L' / 2) * (n : ℝ)) (by positivity) fun T ↦ ?_
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (T + 1)) ↦ hstep k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_range_telescope_adaGrad variant f δ η x₀ T] at hsum
  have hf_min : f x_star ≤ f (x (T + 1)) := mem_argMinSet_iff.mp hx_star (x (T + 1))
  have hlhs := mul_le_mul_of_nonneg_left
    (gradNormSqSum_div_sqrt_le_sum_inner_adaGradPrecond variant f hδ η x₀ T) hη.le
  have hrhs := mul_le_mul_of_nonneg_left
    (sum_inner_adaGradAccumulator_inv_le variant f hδ η x₀ T) (by positivity : 0 ≤ η ^ 2 * L' / 2)
  linarith

/-- **Sequential convergence of full-matrix AdaGrad (`adaFull`) under global `L`-smoothness**: for
any convex `L`-smooth objective `f : EuclideanSpace ℝ (Fin n) → ℝ` with nonempty `argMinSet f`,
`adaFull` converges to a global minimizer for arbitrary `δ > 0`, `η > 0`, and `x₀ : ℝⁿ`. -/
theorem tendsto_adaFull_of_isLSmooth {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsmooth : IsLSmooth L f) (hmin : (argMinSet f).Nonempty)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x_star ∈ argMinSet f, Tendsto (adaGradIter .adaFull f δ η x₀) atTop (𝓝 x_star) :=
  tendsto_adaGradIter_of_isLSmooth hconv hsmooth hmin .adaFull hδ hη x₀

end Papers.arxiv_2608_00482

end
