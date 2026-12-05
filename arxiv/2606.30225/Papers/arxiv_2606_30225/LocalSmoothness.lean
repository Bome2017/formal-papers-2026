module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadok Jerad, "Fast Adaptive Tensor Methods
   Under Local Smoothness", arXiv:2606.30225 (v1), https://arxiv.org/abs/2606.30225v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30225.Basic

import PaperLib.Optimization.HighOrder.Taylor
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Local Smoothness Characterization, Taylor Error Bounds, and Step-Size Estimates

Core analytical estimates for the `ARp-LS` adaptive $p$-th order regularization algorithm under
local gradient-dependent smoothness, proved strictly under standard Lean axioms.

## Main declarations

- `exp_sub_one_le_two_mul`, `gronwall_gradient_sub_le`: exponential convexity and Grönwall-type
  gradient variation bound along a segment under `(G₀, G₁)`-smoothness of the Hessian.
- `hasLocalSmoothIteratedFDeriv_of_norm_iteratedFDeriv_le`: sufficient condition for
  `HasLocalSmoothIteratedFDeriv` from `(M₀, M₁)` and `(G₀, G₁)` derivative growth bounds.
- `abs_sub_taylorModel_le`, `norm_gradient_sub_gradient_taylorModel_le`: local Taylor
  function-value and gradient error estimates on balls of radius `δ`.
- `le_card_succFinset_mul_add_log`: bound on total iterations in terms of successful iterations
  and `log (σMaxVal / σ 0)`.
- `lagrange_poly_root_bound`, `norm_step_le_muConst_div`: Lagrange polynomial root bound and
  step-norm upper bound `‖s k‖ ≤ μ / σ k ^ (1 / p)`.
- `sub_taylorModel_ge`, `norm_gradient_add_le`, `IsARpLSRunUpTo.norm_gradient_add_le`:
  model decrease lower bound and trial-step gradient upper bound.

## Source correspondence

`document.tex` (`arXiv:2606.30225v1`):
- `\label{caractAS3}`: `gronwall_gradient_sub_le`,
  `hasLocalSmoothIteratedFDeriv_of_norm_iteratedFDeriv_le`.
- `\label{approxfungrad}`: `abs_sub_taylorModel_le`, `norm_gradient_sub_gradient_taylorModel_le`.
- `\label{SvsU}`: `le_card_succFinset_mul_add_log`.
- `\label{skbound}`: `lagrange_poly_root_bound`, `norm_step_le_muConst_div`.
- `\label{lowdecr}`: `sub_taylorModel_ge`.
- `\label{gkplusonebound}`: `norm_gradient_add_le`, `IsARpLSRunUpTo.norm_gradient_add_le`.

## Formalization Notes

In `\label{skbound}`, the proof uses `σ_k ≥ σ_min` at all steps `k ≥ 0`, which requires the
initialization bound `σ_min ≤ σ_0` (`hσ0 : σMin ≤ σ 0`) since `\label{sigmakupdate}` only enforces
`σ_{j+1} ≥ σ_min` for `j + 1 ≥ 1`. In `\label{gkplusonebound}`, the proof invokes the gradient
stopping condition with the regularization factor `σ_k` restored. See
`README.md#formalization-notes`.
-/

public section

open Filter Set Topology Optimization
open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_30225

section ScalarHelpers

/-- Convexity bound `exp u ≤ 1 + 2 * u` for `u ∈ [0, 1]`. -/
theorem exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + 2 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have h3 : u * Real.exp 1 ≤ 3 * u := by nlinarith [Real.exp_one_lt_d9]
  linarith

/-- Lagrange's upper bound on real roots of a polynomial inequality
`A * x ^ (p + 1) ≤ ∑ i ∈ Icc 1 p, C i * x ^ i`. -/
theorem lagrange_poly_root_bound {p : ℕ} (hp : 1 ≤ p) {A : ℝ} (hA : 0 < A) {C : ℕ → ℝ}
    (hC : ∀ i ∈ Finset.Icc 1 p, 0 ≤ C i) {x : ℝ}
    (hineq : A * x ^ (p + 1) ≤ ∑ i ∈ Finset.Icc 1 p, C i * x ^ i)
    {B : ℝ} (hB : ∀ i ∈ Finset.Icc 1 p,
      (C i / A) ^ ((1 : ℝ) / ((p : ℝ) + 1 - (i : ℝ))) ≤ B) :
    x ≤ 2 * B := by
  by_contra hlt
  push Not at hlt
  have h1mem : 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨le_rfl, hp⟩
  have hB0 : 0 ≤ B := le_trans
    (Real.rpow_nonneg (div_nonneg (hC 1 h1mem) hA.le) _) (hB 1 h1mem)
  have hx_pos : 0 < x := by linarith
  have hBx : B < x / 2 := by linarith
  have hx2_pos : 0 < x / 2 := by linarith
  have hterm : ∀ i ∈ Finset.Icc 1 p,
      (C i / A) * x ^ i < x ^ (p + 1) * (1 / 2 : ℝ) ^ (p + 1 - i) := by
    intro i hi
    have hi_le := Finset.mem_Icc.mp hi
    have hCiA : 0 ≤ C i / A := div_nonneg (hC i hi) hA.le
    let e : ℝ := (p : ℝ) + 1 - (i : ℝ)
    have he_pos : 0 < e := by
      have : (i : ℝ) ≤ (p : ℝ) := by exact_mod_cast hi_le.2
      dsimp [e]; linarith
    have he_nat : ((p + 1 - i : ℕ) : ℝ) = e := by
      have hle : i ≤ p + 1 := by omega
      dsimp [e]; rw [Nat.cast_sub hle]; push_cast; ring
    have hpow_lt : ((C i / A) ^ ((1 : ℝ) / e)) ^ e < (x / 2) ^ e :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hCiA _) ((hB i hi).trans_lt hBx) he_pos
    rw [← Real.rpow_mul hCiA, one_div_mul_cancel he_pos.ne', Real.rpow_one,
      ← he_nat, Real.rpow_natCast] at hpow_lt
    have hmul := mul_lt_mul_of_pos_right hpow_lt (pow_pos hx_pos i)
    refine hmul.trans_eq ?_
    rw [div_pow, div_mul_eq_mul_div, mul_comm (x ^ (p + 1 - i)), ← pow_add,
      show i + (p + 1 - i) = p + 1 by omega, div_eq_mul_inv, one_div, inv_pow]
  have hsum_lt : ∑ i ∈ Finset.Icc 1 p, (C i / A) * x ^ i <
      ∑ i ∈ Finset.Icc 1 p, x ^ (p + 1) * (1 / 2 : ℝ) ^ (p + 1 - i) :=
    Finset.sum_lt_sum_of_nonempty ⟨1, h1mem⟩ hterm
  have hLHS : x ^ (p + 1) ≤ ∑ i ∈ Finset.Icc 1 p, (C i / A) * x ^ i := by
    have hdiv := div_le_div_of_nonneg_right hineq hA.le
    rw [mul_div_cancel_left₀ _ hA.ne', Finset.sum_div] at hdiv
    refine hdiv.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring
  have hhalf_sum : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (n + 1 - i) ≤ 1 := by
    intro n
    have hbij : ∑ i ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (n + 1 - i) =
        ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ j := by
      refine Finset.sum_bij (fun i _ ↦ n + 1 - i)
        (fun i hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun a ha b hb hab ↦ by
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
        (fun j hj ↦ ⟨n + 1 - j, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hgeo : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ j = 1 - (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) from by
          ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), ih, pow_succ]
        ring
    rw [hgeo n]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have hRHS : ∑ i ∈ Finset.Icc 1 p, x ^ (p + 1) * (1 / 2 : ℝ) ^ (p + 1 - i) ≤ x ^ (p + 1) := by
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (pow_nonneg hx_pos.le _) (hhalf_sum p)
  linarith

end ScalarHelpers

section LocalSmoothnessBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Grönwall gradient difference bound along `[x, y]` under `‖∇²f(z)‖ ≤ G₀ + G₁ ‖∇f(z)‖`. -/
theorem gronwall_gradient_sub_le {f : E → ℝ} {G₀ G₁ : ℝ} (hf : ContDiff ℝ 2 f) (hG₁ : 0 < G₁)
    (hbound : ∀ z : E, ‖iteratedFDeriv ℝ 2 f z‖ ≤ G₀ + G₁ * ‖gradient f z‖)
    (x y : E) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ‖gradient f (x + t • (y - x)) - gradient f x‖ ≤
      (G₀ + G₁ * ‖gradient f x‖) * ((Real.exp (G₁ * t * ‖y - x‖) - 1) / G₁) := by
  by_cases hyx : y = x
  · subst hyx
    simp
  · have hd_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    have hf1 : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
    let dualSymm : StrongDual ℝ E →L[ℝ] E :=
      (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
    have hgrad_eq : gradient f = fun z ↦ dualSymm (fderiv ℝ f z) := by
      ext z; rfl
    let L : E → (E →L[ℝ] E) := fun z ↦ dualSymm.comp (fderiv ℝ (fderiv ℝ f) z)
    have hgrad_deriv : ∀ z : E, HasFDerivAt (gradient f) (L z) z := fun z ↦ by
      rw [hgrad_eq]
      exact dualSymm.hasFDerivAt.comp z (hf1 z).hasFDerivAt
    let φ : ℝ → E := fun s ↦ gradient f (x + s • (y - x)) - gradient f x
    let φ' : ℝ → E := fun s ↦ L (x + s • (y - x)) (y - x)
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
      have h1 := ((hgrad_deriv (x + s • (y - x))).comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const (y - x)).const_add x)).sub_const (gradient f x)
      simpa [φ, φ', Function.comp_def] using h1
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt
    have hφ_right : ∀ s ∈ Set.Ico 0 1, HasDerivWithinAt φ (φ' s) (Set.Ici s) s :=
      fun s _ ↦ (hφ_deriv s).hasDerivWithinAt
    have hφ0 : ‖φ 0‖ ≤ 0 := by simp [φ]
    let K : ℝ := G₁ * ‖y - x‖
    let ε : ℝ := (G₀ + G₁ * ‖gradient f x‖) * ‖y - x‖
    have hφ_bound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖φ' s‖ ≤ K * ‖φ s‖ + ε := by
      intro s _
      let z := x + s • (y - x)
      have hLnorm : ‖L z‖ = ‖iteratedFDeriv ℝ 2 f z‖ := by
        have h1 : ‖L z‖ = ‖fderiv ℝ (fderiv ℝ f) z‖ := by
          refine le_antisymm ?_ ?_
          · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
            have hv : L z v = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) z v) :=
              rfl
            rw [hv, LinearIsometryEquiv.norm_map]
            exact (fderiv ℝ (fderiv ℝ f) z).le_opNorm v
          · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
            have h := (L z).le_opNorm v
            have hv : L z v = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) z v) :=
              rfl
            rwa [hv, LinearIsometryEquiv.norm_map] at h
        rw [h1, ← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]
      have hstep1 : ‖φ' s‖ ≤ ‖iteratedFDeriv ℝ 2 f z‖ * ‖y - x‖ := by
        simpa [φ', z, hLnorm] using (L z).le_opNorm (y - x)
      have htri : ‖gradient f z‖ ≤ ‖φ s‖ + ‖gradient f x‖ := by
        simpa [φ, z, sub_add_cancel] using norm_add_le (φ s) (gradient f x)
      have hstep2 : ‖iteratedFDeriv ℝ 2 f z‖ ≤ G₀ + G₁ * (‖φ s‖ + ‖gradient f x‖) :=
        (hbound z).trans (by gcongr)
      calc ‖φ' s‖
          ≤ ‖iteratedFDeriv ℝ 2 f z‖ * ‖y - x‖ := hstep1
        _ ≤ (G₀ + G₁ * (‖φ s‖ + ‖gradient f x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right hstep2 (norm_nonneg _)
        _ = K * ‖φ s‖ + ε := by dsimp [K, ε]; ring
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hφ_cont hφ_right hφ0 hφ_bound t ht
    have hK_ne : K ≠ 0 := mul_ne_zero hG₁.ne' hd_pos.ne'
    rw [gronwallBound_of_K_ne_0 hK_ne] at hgron
    refine hgron.trans_eq ?_
    simp only [sub_zero, zero_mul, zero_add]
    have hK_eq : ε / K = (G₀ + G₁ * ‖gradient f x‖) / G₁ := by
      dsimp [K, ε]; field_simp [hG₁.ne', hd_pos.ne']
    rw [hK_eq, show K * t = G₁ * t * ‖y - x‖ from by dsimp [K]; ring]
    ring

/-- Sufficient condition for `HasLocalSmoothIteratedFDeriv` from `(M₀, M₁)` growth of `∇^{p+1} f`
and `(G₀, G₁)` growth of `∇² f`. -/
theorem hasLocalSmoothIteratedFDeriv_of_norm_iteratedFDeriv_le
    {f : E → ℝ} {p : ℕ} {M₀ G₀ M₁ G₁ : ℝ} (hp : 2 ≤ p)
    (hf : ∀ m : ℕ, m ≤ p → Differentiable ℝ (iteratedFDeriv ℝ m f))
    (hM₀ : 0 ≤ M₀) (hG₀ : 0 ≤ G₀) (hM₁ : 0 < M₁) (hG₁ : 0 < G₁)
    (hp1 : ∀ z : E, ‖iteratedFDeriv ℝ (p + 1) f z‖ ≤ M₀ + M₁ * ‖gradient f z‖)
    (hp2 : ∀ z : E, ‖iteratedFDeriv ℝ 2 f z‖ ≤ G₀ + G₁ * ‖gradient f z‖) :
    HasLocalSmoothIteratedFDeriv f p (M₀ + G₀ * M₁ / G₁) (2 * M₁) (1 / G₁) := by
  rw [hasLocalSmoothIteratedFDeriv_iff]
  refine ⟨by positivity, by positivity, by positivity, fun x y hxy ↦ ?_⟩
  have hf_cd : ContDiff ℝ p f := contDiff_of_differentiable_iteratedFDeriv (n := (p : ℕ∞))
    fun m hm ↦ hf m (Nat.cast_le.mp hm)
  have hf2 : ContDiff ℝ 2 f := hf_cd.of_le (by exact_mod_cast hp)
  have hyx : ‖y - x‖ ≤ 1 / G₁ := by simpa [norm_sub_rev] using hxy
  have hnonneg : 0 ≤ ((M₀ + G₀ * M₁ / G₁) + (2 * M₁) * ‖gradient f x‖) * ‖x - y‖ := by
    positivity
  refine ContinuousMultilinearMap.opNorm_le_bound hnonneg fun m ↦ ?_
  let P : ℝ := ∏ i : Fin p, ‖m i‖
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  let ψ : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ p f (x + t • (y - x)) m
  let ψ' : ℝ → ℝ := fun t ↦ fderiv ℝ (iteratedFDeriv ℝ p f) (x + t • (y - x)) (y - x) m
  have hp_diff : Differentiable ℝ (iteratedFDeriv ℝ p f) := hf p le_rfl
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin p ↦ E) ℝ m).hasFDerivAt.comp
      (x + t • (y - x)) (hp_diff (x + t • (y - x))).hasFDerivAt).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const (y - x)).const_add x)
    simpa [ψ, ψ', Function.comp_def] using h1
  let Φ : ℝ → ℝ := fun t ↦
    (M₀ * t + M₁ * ‖gradient f x‖ * (t + t ^ 2) + M₁ * (G₀ / G₁) * t ^ 2) * ‖y - x‖ * P
  let Φ' : ℝ → ℝ := fun t ↦
    (M₀ + M₁ * ‖gradient f x‖ * (1 + 2 * t) + M₁ * (G₀ / G₁) * (2 * t)) * ‖y - x‖ * P
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t := fun t ↦ by
    have hid := hasDerivAt_id t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hlin : HasDerivAt (fun s : ℝ ↦ M₀ * s + M₁ * ‖gradient f x‖ * (s + s ^ 2) +
        M₁ * (G₀ / G₁) * s ^ 2)
        (M₀ * 1 + M₁ * ‖gradient f x‖ * (1 + 2 * t) + M₁ * (G₀ / G₁) * (2 * t)) t :=
      ((hid.const_mul M₀).add ((hid.add hsq).const_mul (M₁ * ‖gradient f x‖))).add
        (hsq.const_mul (M₁ * (G₀ / G₁)))
    convert hlin.mul_const (‖y - x‖ * P) using 1
    · ext s; ring
    · ring
  have hderiv_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ψ' t| ≤ Φ' t := by
    intro t ht
    let z := x + t • (y - x)
    have h1 : |ψ' t| ≤ ‖iteratedFDeriv ℝ (p + 1) f z‖ * ‖y - x‖ * P := by
      rw [← Real.norm_eq_abs]
      calc ‖ψ' t‖
          ≤ ‖fderiv ℝ (iteratedFDeriv ℝ p f) z (y - x)‖ * P :=
            (fderiv ℝ (iteratedFDeriv ℝ p f) z (y - x)).le_opNorm m
        _ ≤ (‖fderiv ℝ (iteratedFDeriv ℝ p f) z‖ * ‖y - x‖) * P :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (iteratedFDeriv ℝ p f) z).le_opNorm (y - x)) hP
        _ = ‖iteratedFDeriv ℝ (p + 1) f z‖ * ‖y - x‖ * P := by
            rw [norm_fderiv_iteratedFDeriv]
    have hgron := gronwall_gradient_sub_le hf2 hG₁ hp2 x y ht
    have hu0 : 0 ≤ G₁ * t * ‖y - x‖ := by positivity [ht.1]
    have hu1 : G₁ * t * ‖y - x‖ ≤ 1 := by
      calc G₁ * t * ‖y - x‖ ≤ G₁ * t * (1 / G₁) := by
            gcongr; exact mul_nonneg hG₁.le ht.1
        _ = t := by field_simp [hG₁.ne']
        _ ≤ 1 := ht.2
    have hexp := exp_sub_one_le_two_mul hu0 hu1
    have hfrac : (Real.exp (G₁ * t * ‖y - x‖) - 1) / G₁ ≤ 2 * t / G₁ := by
      have h2t : 2 * (G₁ * t * ‖y - x‖) ≤ 2 * (G₁ * t * (1 / G₁)) := by
        gcongr; exact mul_nonneg (by positivity) ht.1
      have h2t' : 2 * (G₁ * t * (1 / G₁)) = 2 * t := by field_simp [hG₁.ne']
      rw [div_le_div_iff_of_pos_right hG₁]
      linarith
    have hdiff_grad : ‖gradient f z - gradient f x‖ ≤
        (G₀ + G₁ * ‖gradient f x‖) * (2 * t / G₁) :=
      hgron.trans (mul_le_mul_of_nonneg_left hfrac (by positivity))
    have hgrad_z : ‖gradient f z‖ ≤ ‖gradient f x‖ * (1 + 2 * t) + (G₀ / G₁) * (2 * t) := by
      have htri : ‖gradient f z‖ ≤ ‖gradient f x‖ + ‖gradient f z - gradient f x‖ := by
        simpa [add_sub_cancel] using norm_add_le (gradient f x) (gradient f z - gradient f x)
      have hsimp : ‖gradient f x‖ + (G₀ + G₁ * ‖gradient f x‖) * (2 * t / G₁) =
          ‖gradient f x‖ * (1 + 2 * t) + (G₀ / G₁) * (2 * t) := by
        field_simp [hG₁.ne']; ring
      linarith
    have hp1_z : ‖iteratedFDeriv ℝ (p + 1) f z‖ ≤
        M₀ + M₁ * ‖gradient f x‖ * (1 + 2 * t) + M₁ * (G₀ / G₁) * (2 * t) := by
      have h2 := hp1 z
      have h3 := mul_le_mul_of_nonneg_left hgrad_z hM₁.le
      linarith
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp1_z (norm_nonneg _)) hP
  have hanti1 : AntitoneOn (fun t ↦ ψ t - Φ t) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ ((hψ_deriv t).sub (hΦ_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hψ_deriv t).sub (hΦ_deriv t)).hasDerivWithinAt)
      fun t ht ↦ ?_
    have hle := (abs_le.mp (hderiv_abs t (interior_subset ht))).2
    linarith
  have hanti2 : AntitoneOn (fun t ↦ -ψ t - Φ t) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (((hψ_deriv t).neg).sub (hΦ_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ (((hψ_deriv t).neg).sub (hΦ_deriv t)).hasDerivWithinAt)
      fun t ht ↦ ?_
    have hle := (abs_le.mp (hderiv_abs t (interior_subset ht))).1
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdec1 := hanti1 h0_mem h1_mem zero_le_one
  have hdec2 := hanti2 h0_mem h1_mem zero_le_one
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hψ0 : ψ 0 = iteratedFDeriv ℝ p f x m := by simp [ψ]
  have hψ1 : ψ 1 = iteratedFDeriv ℝ p f y m := by simp [ψ]
  have habs : |ψ 0 - ψ 1| ≤ Φ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change ‖iteratedFDeriv ℝ p f x m - iteratedFDeriv ℝ p f y m‖ ≤ _
  rw [Real.norm_eq_abs, ← hψ0, ← hψ1]
  refine habs.trans_eq ?_
  dsimp [Φ, P]
  rw [norm_sub_rev y x]
  ring

omit [CompleteSpace E] in
private lemma abs_sub_highOrderTaylorPoly_le_of_local_bound {g : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hcd : ContDiff ℝ p g) {C : ℝ} (z x : E)
    (hlocal : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDirectionalDeriv g p (z + t • (x - z)) (x - z) -
        iteratedDirectionalDeriv g p z (x - z)| ≤ C * (t * ‖x - z‖) * ‖x - z‖ ^ p) :
    |g x - highOrderTaylorPoly g p z x| ≤
      (C / ((p + 1).factorial : ℝ)) * ‖x - z‖ ^ (p + 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := g) (n := q) (x := z) (y := x - z)
    (fun _ _ ↦ hcd.contDiffAt)
  rw [add_sub_cancel] at htay
  have hpoly : highOrderTaylorPoly g (q + 1) z x =
      (∑ k ∈ Finset.range (q + 1),
          ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g z (fun _ ↦ x - z))) +
        ((q + 1).factorial : ℝ)⁻¹ * iteratedDirectionalDeriv g (q + 1) z (x - z) := by
    rw [highOrderTaylorPoly_succ, highOrderTaylorPoly_eq_sum_range]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by
      simp [iteratedDirectionalDeriv_def, one_div]) (by simp [one_div])
  have hint_one : ∫ t in (0 : ℝ)..1, (1 - t) ^ q = 1 / ((q : ℝ) + 1) := by
    have hcomp :=
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ q) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, integral_pow]
    simp
  have hint_const : ((q.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) g z (fun _ ↦ x - z)) =
      ((q + 1).factorial : ℝ)⁻¹ * iteratedDirectionalDeriv g (q + 1) z (x - z) := by
    rw [intervalIntegral.integral_smul_const, smul_eq_mul, smul_eq_mul, hint_one,
      iteratedDirectionalDeriv_def, Nat.factorial_succ]
    push_cast
    field_simp
  have hdiff : g x - highOrderTaylorPoly g (q + 1) z x =
      (q.factorial : ℝ)⁻¹ *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ q *
          (iteratedDirectionalDeriv g (q + 1) (z + t • (x - z)) (x - z) -
            iteratedDirectionalDeriv g (q + 1) z (x - z)) := by
    rw [htay, hpoly, ← hint_const]
    have hc1 : Continuous (fun t : ℝ ↦
        (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) g (z + t • (x - z)) (fun _ ↦ x - z)) :=
      ((continuous_const.sub continuous_id).pow q).smul
        (((hcd.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).eval_const _)
    rw [add_sub_add_left_eq_sub, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    exact congrArg _ (intervalIntegral.integral_congr fun t _ ↦ by
      simp [iteratedDirectionalDeriv_def, smul_eq_mul, mul_sub])
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hbound :
      |∫ t in (0 : ℝ)..1, (1 - t) ^ q *
          (iteratedDirectionalDeriv g (q + 1) (z + t • (x - z)) (x - z) -
            iteratedDirectionalDeriv g (q + 1) z (x - z))| ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ q * (C * (t * ‖x - z‖) * ‖x - z‖ ^ (q + 1)) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ ?_)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) q)]
    exact mul_le_mul_of_nonneg_left (hlocal t ⟨ht.1.le, ht.2⟩)
      (pow_nonneg (sub_nonneg.mpr ht.2) q)
  have hint_t : ∫ t in (0 : ℝ)..1, (1 - t) ^ q * t =
      1 / (((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) + 1)) := by
    simp_rw [show ∀ t : ℝ, (1 - t) ^ q * t = (1 - t) ^ q - (1 - t) ^ (q + 1) from fun t ↦ by ring]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hcomp1 :=
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (q + 1)) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hcomp1
    rw [hint_one, hcomp1, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero (q + 1)), one_pow, sub_zero]
    push_cast
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    have hq2 : (q : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hq1, hq2]
    ring
  have hRHS :
      ∫ t in (0 : ℝ)..1, (1 - t) ^ q * (C * (t * ‖x - z‖) * ‖x - z‖ ^ (q + 1)) =
        (C * ‖x - z‖ ^ (q + 2)) * (1 / (((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) + 1))) := by
    rw [show (fun t : ℝ ↦ (1 - t) ^ q * (C * (t * ‖x - z‖) * ‖x - z‖ ^ (q + 1))) =
        fun t : ℝ ↦ (C * ‖x - z‖ ^ (q + 2)) * ((1 - t) ^ q * t) from by
      ext t; rw [pow_succ]; ring, intervalIntegral.integral_const_mul, hint_t]
  refine (mul_le_mul_of_nonneg_left (hbound.trans_eq hRHS)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Nat.factorial_succ (q + 1), Nat.factorial_succ q]
  push_cast
  have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  have hq2 : ((q : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp [hq0, hq1, hq2]

/-- Local $p$-th order Taylor function-value remainder bound under
`HasLocalSmoothIteratedFDeriv`. -/
theorem abs_sub_taylorModel_le {f : E → ℝ} {p : ℕ} {L₀ L₁ δ : ℝ}
    (hp : 1 ≤ p) (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (x s : E) (hs : ‖s‖ ≤ δ) :
    |f (x + s) - taylorModel f p x s| ≤
      ((L₀ + L₁ * ‖gradient f x‖) / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) := by
  rw [taylorModel_def]
  have hlocal : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDirectionalDeriv f p (x + t • (x + s - x)) (x + s - x) -
        iteratedDirectionalDeriv f p x (x + s - x)| ≤
        (L₀ + L₁ * ‖gradient f x‖) * (t * ‖x + s - x‖) * ‖x + s - x‖ ^ p := by
    intro t ht
    rw [add_sub_cancel_left]
    have hdist : ‖x - (x + t • s)‖ ≤ δ := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg s) ht.2).trans hs
    have hdiff := hsmooth.norm_sub_le hdist
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at hdiff
    calc |iteratedDirectionalDeriv f p (x + t • s) s - iteratedDirectionalDeriv f p x s|
        = ‖(iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f (x + t • s)) (fun _ ↦ s)‖ := by
          rw [Real.norm_eq_abs, abs_sub_comm]; rfl
      _ ≤ ‖iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f (x + t • s)‖ *
            ∏ _ : Fin p, ‖s‖ :=
          (iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f (x + t • s)).le_opNorm _
      _ ≤ ((L₀ + L₁ * ‖gradient f x‖) * (t * ‖s‖)) * ‖s‖ ^ p := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_right hdiff (pow_nonneg (norm_nonneg s) p)
  simpa [add_sub_cancel_left] using
    abs_sub_highOrderTaylorPoly_le_of_local_bound hp hf x (x + s) hlocal

/-- Local $p$-th order Taylor gradient remainder bound under
`HasLocalSmoothIteratedFDeriv`. -/
theorem norm_gradient_sub_gradient_taylorModel_le {f : E → ℝ} {p : ℕ} {L₀ L₁ δ : ℝ}
    (hp : 1 ≤ p) (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (x s : E) (hs : ‖s‖ ≤ δ) :
    ‖gradient f (x + s) - gradient (taylorModel f p x) s‖ ≤
      ((L₀ + L₁ * ‖gradient f x‖) / (p.factorial : ℝ)) * ‖s‖ ^ p := by
  rw [norm_gradient_sub_gradient_taylorModel_eq hf.contDiffAt s]
  have hC : 0 ≤ L₀ + L₁ * ‖gradient f x‖ := by
    have := hsmooth.L₀_nonneg
    have := hsmooth.L₁_nonneg
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  change |fderiv ℝ f (x + s) u - fderiv ℝ (fun y ↦ highOrderTaylorPoly f p x y) (x + s) u| ≤ _
  rw [fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv hp hf (x + s) u]
  rcases eq_or_lt_of_le hp with rfl | hgt
  · simp only [Nat.sub_self, highOrderTaylorPoly_zero, Nat.factorial_one, Nat.cast_one, div_one,
      pow_one]
    have hdist : ‖x - (x + s)‖ ≤ δ := by simpa [sub_add_cancel_left] using hs
    have hdiff := hsmooth.norm_sub_le hdist
    rw [sub_add_cancel_left, norm_neg] at hdiff
    have h1 : |fderiv ℝ f (x + s) u - fderiv ℝ f x u| =
        ‖(iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f (x + s)) (fun _ : Fin 1 ↦ u)‖ := by
      rw [Real.norm_eq_abs, abs_sub_comm]
      simp [iteratedFDeriv_one_apply]
    rw [h1]
    calc ‖(iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f (x + s)) (fun _ : Fin 1 ↦ u)‖
        ≤ ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f (x + s)‖ * ∏ _ : Fin 1, ‖u‖ :=
          (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f (x + s)).le_opNorm _
      _ ≤ ((L₀ + L₁ * ‖gradient f x‖) * ‖s‖) * ‖u‖ := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
          exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg u)
      _ = (L₀ + L₁ * ‖gradient f x‖) * ‖s‖ * ‖u‖ := by ring
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    let g_u : E → ℝ := fun y ↦ fderiv ℝ f y u
    have hcd_u : ContDiff ℝ (q + 1) g_u :=
      (hf.fderiv_right (m := (q + 1 : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
    have hlocal : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDirectionalDeriv g_u (q + 1) (x + t • (x + s - x)) (x + s - x) -
          iteratedDirectionalDeriv g_u (q + 1) x (x + s - x)| ≤
          ((L₀ + L₁ * ‖gradient f x‖) * ‖u‖) * (t * ‖x + s - x‖) * ‖x + s - x‖ ^ (q + 1) := by
      intro t ht
      rw [add_sub_cancel_left]
      have hdist : ‖x - (x + t • s)‖ ≤ δ := by
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg s) ht.2).trans hs
      have hdiff := hsmooth.norm_sub_le hdist
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at hdiff
      let m : Fin (q + 2) → E := Fin.cons u (fun _ : Fin (q + 1) ↦ s)
      have heq_m : ∀ z : E, iteratedDirectionalDeriv g_u (q + 1) z s =
          iteratedFDeriv ℝ (q + 2) f z m := fun z ↦ by
        rw [iteratedDirectionalDeriv_def,
          hf.iteratedFDeriv_fderiv_apply (by simp [add_assoc, one_add_one_eq_two]) u z,
          show iteratedFDeriv ℝ (q + 2) f z m =
            fderiv ℝ (iteratedFDeriv ℝ (q + 1) f) z u (fun _ ↦ s) from by
            rw [iteratedFDeriv_succ_apply_left]; rfl]
      rw [heq_m (x + t • s), heq_m x]
      calc |iteratedFDeriv ℝ (q + 2) f (x + t • s) m - iteratedFDeriv ℝ (q + 2) f x m|
          = ‖(iteratedFDeriv ℝ (q + 2) f x - iteratedFDeriv ℝ (q + 2) f (x + t • s)) m‖ := by
            rw [Real.norm_eq_abs, abs_sub_comm]; rfl
        _ ≤ ‖iteratedFDeriv ℝ (q + 2) f x - iteratedFDeriv ℝ (q + 2) f (x + t • s)‖ *
              ∏ i : Fin (q + 2), ‖m i‖ :=
            (iteratedFDeriv ℝ (q + 2) f x - iteratedFDeriv ℝ (q + 2) f (x + t • s)).le_opNorm m
        _ ≤ ((L₀ + L₁ * ‖gradient f x‖) * (t * ‖s‖)) * (‖u‖ * ‖s‖ ^ (q + 1)) := by
            rw [Fin.prod_univ_succ]
            simp only [m, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]
            exact mul_le_mul_of_nonneg_right hdiff (by positivity)
        _ = ((L₀ + L₁ * ‖gradient f x‖) * ‖u‖) * (t * ‖s‖) * ‖s‖ ^ (q + 1) := by ring
    have hres := abs_sub_highOrderTaylorPoly_le_of_local_bound (Nat.succ_pos q) hcd_u
      x (x + s) hlocal
    rw [add_sub_cancel_left] at hres
    dsimp only [g_u] at hres
    rw [show q + 2 - 1 = q + 1 by omega]
    refine hres.trans_eq ?_
    rw [show q + 1 + 1 = q + 2 by omega]
    ring

end LocalSmoothnessBounds

section IterationAndStepBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Iteration count bound in terms of successful iterations `|(succFinset x s k)|` and
`log (σMaxVal / σ 0)`. -/
theorem le_card_succFinset_mul_add_log
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε σMaxVal : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k)
    (hσMax_pos : 0 < σMaxVal) (hσk : σ k ≤ σMaxVal) :
    (k : ℝ) ≤ ((succFinset x s k).card : ℝ) * (1 + |Real.log γ₁| / Real.log γ₂) +
      (1 / Real.log γ₂) * Real.log (σMaxVal / σ 0) := by
  classical
  let S' : ℕ → Finset ℕ := fun n ↦ (Finset.range n).filter (fun i ↦ x (i + 1) = x i + s i)
  have hS'_ind : ∀ n ≤ k, (S' n).card ≤ n ∧
      σ 0 * γ₁ ^ (S' n).card * γ₂ ^ (n - (S' n).card) ≤ σ n := by
    intro n hn
    induction n with
    | zero => simp [S']
    | succ n ih =>
      obtain ⟨hcard_n, hσ_n⟩ := ih (Nat.le_of_succ_le hn)
      have hnk : n < k := hn
      have hstep := ((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).2 n hnk
      have hpos_n : 0 < σ n := hrun.sigma_pos hparam n (Nat.le_of_succ_le hn)
      have hS'_succ : S' (n + 1) =
          if x (n + 1) = x n + s n then insert n (S' n) else S' n := by
        ext i
        split_ifs with hx
        · simp only [S', Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hi, heq⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact Or.inr ⟨hlt, heq⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hlt, heq⟩)
            · exact ⟨Nat.lt_succ_self _, hx⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, heq⟩
        · simp only [S', Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hi, heq⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact ⟨hlt, heq⟩
            · exact absurd heq hx
          · rintro ⟨hlt, heq⟩
            exact ⟨Nat.lt_succ_of_lt hlt, heq⟩
      have hnot_in : n ∉ S' n := by
        intro h
        exact lt_irrefl n (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
      by_cases hx : x (n + 1) = x n + s n
      · have hnotrej := hstep.x_succ_eq_add_iff_not_reject.mp hx
        have hup := ((isARpLSStepAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep).2.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotrej] at hup
        have hγ₁_step : γ₁ * σ n ≤ σ (n + 1) := by
          by_cases hη₂ : η₂ ≤ acceptanceRatio f p (x n) (s n)
          · exact (le_max_right _ _).trans (hup.2.1 hη₂).1
          · push Not at hη₂
            have hle : γ₁ * σ n ≤ σ n := by nlinarith [hparam.γ₁_lt_one, hpos_n]
            exact hle.trans (hup.2.2 hη₂).1
        rw [hS'_succ, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
          Finset.card_insert_of_notMem hnot_in]
        refine ⟨Nat.succ_le_succ hcard_n, ?_⟩
        rw [Nat.succ_sub_succ, pow_succ]
        calc σ 0 * (γ₁ ^ (S' n).card * γ₁) * γ₂ ^ (n - (S' n).card)
            = γ₁ * (σ 0 * γ₁ ^ (S' n).card * γ₂ ^ (n - (S' n).card)) := by ring
          _ ≤ γ₁ * σ n := mul_le_mul_of_nonneg_left hσ_n hparam.γ₁_pos.le
          _ ≤ σ (n + 1) := hγ₁_step
      · have hrej : ARpLSReject f p ϑ ς κθ θ₁ η₁ (x n) (s n) (σ n) := by
          by_contra hnot
          exact hx (hstep.x_succ_eq_add_iff_not_reject.mpr hnot)
        have hup := ((isARpLSStepAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep).2.2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrej h] at hup
        rw [hS'_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        refine ⟨Nat.le_succ_of_le hcard_n, ?_⟩
        rw [Nat.succ_sub hcard_n, pow_succ]
        calc σ 0 * γ₁ ^ (S' n).card * (γ₂ ^ (n - (S' n).card) * γ₂)
            = γ₂ * (σ 0 * γ₁ ^ (S' n).card * γ₂ ^ (n - (S' n).card)) := by ring
          _ ≤ γ₂ * σ n := mul_le_mul_of_nonneg_left hσ_n (by linarith [hparam.γ₂_gt_one])
          _ ≤ σ (n + 1) := hup.2.1
  obtain ⟨hcard_le, hσk_lower⟩ := hS'_ind k le_rfl
  have hσ0_pos : 0 < σ 0 := ((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).1
  have hγ₁_pos : 0 < γ₁ := hparam.γ₁_pos
  have hγ₂_pos : 0 < γ₂ := by linarith [hparam.γ₂_gt_one]
  have hprod_pos : 0 < γ₁ ^ (S' k).card * γ₂ ^ (k - (S' k).card) :=
    mul_pos (pow_pos hγ₁_pos _) (pow_pos hγ₂_pos _)
  have hprod_le : σ 0 * γ₁ ^ (S' k).card * γ₂ ^ (k - (S' k).card) ≤ σMaxVal :=
    hσk_lower.trans hσk
  have hlog : Real.log (σ 0 * γ₁ ^ (S' k).card * γ₂ ^ (k - (S' k).card)) ≤
      Real.log σMaxVal := by
    refine Real.log_le_log ?_ hprod_le
    rw [mul_assoc]
    exact mul_pos hσ0_pos hprod_pos
  rw [mul_assoc, Real.log_mul hσ0_pos.ne' hprod_pos.ne',
    Real.log_mul (pow_pos hγ₁_pos _).ne' (pow_pos hγ₂_pos _).ne',
    Real.log_pow, Real.log_pow] at hlog
  have hlog_γ₁_neg : Real.log γ₁ < 0 := Real.log_neg hγ₁_pos hparam.γ₁_lt_one
  have hlog_γ₂_pos : 0 < Real.log γ₂ := Real.log_pos hparam.γ₂_gt_one
  have habs_γ₁ : Real.log γ₁ = -|Real.log γ₁| := by rw [abs_of_neg hlog_γ₁_neg, neg_neg]
  have hcast_sub : ((k - (S' k).card : ℕ) : ℝ) = (k : ℝ) - ((S' k).card : ℝ) :=
    Nat.cast_sub hcard_le
  rw [habs_γ₁, hcast_sub] at hlog
  have hlog_div : Real.log σMaxVal - Real.log (σ 0) = Real.log (σMaxVal / σ 0) :=
    (Real.log_div hσMax_pos.ne' hσ0_pos.ne').symm
  have hrear : (k : ℝ) * Real.log γ₂ ≤
      ((S' k).card : ℝ) * (Real.log γ₂ + |Real.log γ₁|) + Real.log (σMaxVal / σ 0) := by
    linarith
  have hk_S' : (k : ℝ) ≤ ((S' k).card : ℝ) * (1 + |Real.log γ₁| / Real.log γ₂) +
      (1 / Real.log γ₂) * Real.log (σMaxVal / σ 0) := by
    have hdiv2 := div_le_div_of_nonneg_right hrear hlog_γ₂_pos.le
    rw [mul_div_cancel_right₀ _ hlog_γ₂_pos.ne'] at hdiv2
    refine hdiv2.trans_eq ?_
    rw [add_div, mul_div_assoc, add_div, div_self hlog_γ₂_pos.ne', one_div]
    ring
  have hsub : S' k ⊆ succFinset x s k := by
    intro i hi
    simp only [S', Finset.mem_filter, Finset.mem_range] at hi
    exact (mem_succFinset x s k i).mpr ⟨hi.1.le, hi.2⟩
  have hcard_mono : ((S' k).card : ℝ) ≤ ((succFinset x s k).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcoeff_nonneg : 0 ≤ 1 + |Real.log γ₁| / Real.log γ₂ := by positivity
  exact hk_S'.trans (by gcongr)

/-- Upper bound `‖s k‖ ≤ muConst / σ k ^ (1 / p)` on the subproblem step. -/
theorem norm_step_le_muConst_div
    {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ} {M₀ M₁ : ℕ → ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {K k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (htens : HasLowerBoundedDirectionalTensors f p M₀ M₁)
    (hσ0 : σMin ≤ σ 0)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K) (hk : k < K) :
    ‖s k‖ ≤ muConst p σMin ς M₀ M₁ / (σ k) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hp : 1 ≤ p := hparam.p_ge_one
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hς : 0 < ς := hparam.ς_pos
  have hσMin : 0 < σMin := hparam.σMin_pos
  have hσk_ge : σMin ≤ σ k := hrun.sigma_ge_sigmaMin hparam hσ0 k hk.le
  have hσk_pos : 0 < σ k := lt_of_lt_of_le hσMin hσk_ge
  have hstep : IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k :=
    ((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).2 k hk
  let gk : ℝ := ‖gradient f (x k)‖
  let mk : ℝ := max ς gk
  have hmk_pos : 0 < mk := lt_of_lt_of_le hς (le_max_left _ _)
  have hgk_le_mk : gk ≤ mk := le_max_right _ _
  have hς_le_mk : ς ≤ mk := le_max_left _ _
  let A : ℝ := (σ k * mk) / ((p + 1).factorial : ℝ)
  have hA : 0 < A := by positivity
  have hm_lt : regModel f p ς (σ k) (x k) (s k) < regModel f p ς (σ k) (x k) 0 :=
    ((isARpLSStepAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep).1
  rw [regModel_def, regModel_zero, taylorModel_eq_sum_Icc] at hm_lt
  have hsum_neg : A * ‖s k‖ ^ (p + 1) ≤ ∑ i ∈ Finset.Icc 1 p,
      (1 / (i.factorial : ℝ)) * (-iteratedDirectionalDeriv f i (x k) (s k)) := by
    have hA_eq : A * ‖s k‖ ^ (p + 1) =
        σ k * max ς ‖gradient f (x k)‖ * ‖s k‖ ^ (p + 1) / ((p + 1).factorial : ℝ) := by
      dsimp [A, mk, gk]; ring
    have h1 : A * ‖s k‖ ^ (p + 1) <
        -∑ i ∈ Finset.Icc 1 p,
          (1 / (i.factorial : ℝ)) * iteratedDirectionalDeriv f i (x k) (s k) := by
      linarith
    rw [← Finset.sum_neg_distrib] at h1
    exact h1.le.trans_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
  let C : ℕ → ℝ := fun i ↦ if i = 1 then gk else (M₀ i + M₁ i * gk) / (i.factorial : ℝ)
  have hC : ∀ i ∈ Finset.Icc 1 p, 0 ≤ C i := by
    intro i hi
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with rfl | hi2
    · simp [C, gk]
    · have hi2' : i ∈ Finset.Icc 2 p := Finset.mem_Icc.mpr ⟨hi2, (Finset.mem_Icc.mp hi).2⟩
      have hne1 : i ≠ 1 := by omega
      dsimp only [C]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
      have hM₀ := htens.M₀_nonneg hi2'
      have hM₁ := htens.M₁_nonneg hi2'
      positivity
  have hineq : A * ‖s k‖ ^ (p + 1) ≤ ∑ i ∈ Finset.Icc 1 p, C i * ‖s k‖ ^ i := by
    refine hsum_neg.trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with rfl | hi2
    · dsimp only [C]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul, pow_one]
      have hf_diff : DifferentiableAt ℝ f (x k) :=
        (hf.differentiable (by exact_mod_cast (by omega : p ≠ 0))) (x k)
      have hgrad : iteratedDirectionalDeriv f 1 (x k) (s k) = ⟪gradient f (x k), s k⟫ := by
        rw [iteratedDirectionalDeriv_one, hf_diff.hasGradientAt.hasFDerivAt.fderiv]
        rfl
      rw [hgrad]
      exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    · have hi2' : i ∈ Finset.Icc 2 p := Finset.mem_Icc.mpr ⟨hi2, (Finset.mem_Icc.mp hi).2⟩
      have hne1 : i ≠ 1 := by omega
      dsimp only [C]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
      have hbound := htens.neg_iteratedDirectionalDeriv_scale_le hi2' (x k) (s k)
      exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)
  let B : ℝ := (muConst p σMin ς M₀ M₁ / 2) / (σ k) ^ ((1 : ℝ) / (p : ℝ))
  have hB : ∀ i ∈ Finset.Icc 1 p,
      (C i / A) ^ ((1 : ℝ) / ((p : ℝ) + 1 - (i : ℝ))) ≤ B := by
    intro i hi
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with rfl | hi2
    · have hexp : (p : ℝ) + 1 - ((1 : ℕ) : ℝ) = (p : ℝ) := by simp
      rw [hexp]
      have hCA : C 1 / A ≤ ((p + 1).factorial : ℝ) / σ k := by
        dsimp only [C, A]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hfac_pos : (0 : ℝ) < ((p + 1).factorial : ℝ) := by positivity
        rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hσk_pos]
        calc gk * ((p + 1).factorial : ℝ) * σ k
            ≤ mk * ((p + 1).factorial : ℝ) * σ k := by gcongr
          _ = ((p + 1).factorial : ℝ) * (σ k * mk) := by ring
      have hrpow : (C 1 / A) ^ ((1 : ℝ) / (p : ℝ)) ≤
          (((p + 1).factorial : ℝ) / σ k) ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow (div_nonneg (hC 1 hi) hA.le) hCA (by positivity)
      rw [Real.div_rpow (by positivity) hσk_pos.le] at hrpow
      refine hrpow.trans ?_
      have hbase := two_mul_factorial_rpow_le_muConst p σMin ς M₀ M₁
      exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hσk_pos.le _)
    · have hi2' : i ∈ Finset.Icc 2 p := Finset.mem_Icc.mpr ⟨hi2, (Finset.mem_Icc.mp hi).2⟩
      have hne1 : i ≠ 1 := by omega
      have hM₀ := htens.M₀_nonneg hi2'
      have hM₁ := htens.M₁_nonneg hi2'
      let e : ℝ := (p : ℝ) + 1 - (i : ℝ)
      have he_pos : 0 < e := by
        have : (i : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
        dsimp [e]; linarith
      let Q : ℝ := ((M₀ i / ς + M₁ i) * ((p + 1).factorial : ℝ)) / (i.factorial : ℝ)
      have hQ_nonneg : 0 ≤ Q := by positivity
      have hCA : C i / A ≤ Q / σ k := by
        have hmk_num : (M₀ i + M₁ i * gk) / mk ≤ M₀ i / ς + M₁ i := by
          rw [add_div]
          refine add_le_add ?_ ?_
          · exact div_le_div_of_nonneg_left hM₀ hς hς_le_mk
          · rw [mul_div_assoc]
            exact mul_le_of_le_one_right hM₁ ((div_le_one hmk_pos).mpr hgk_le_mk)
        have h1 : C i / A = ((M₀ i + M₁ i * gk) / mk * ((p + 1).factorial : ℝ) /
            (i.factorial : ℝ)) / σ k := by
          dsimp only [C, A]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
          have hfi : (i.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hmk_pos.ne', hσk_pos.ne', hfi]
        rw [h1]
        dsimp only [Q]
        gcongr
      have hrpow : (C i / A) ^ ((1 : ℝ) / e) ≤ (Q / σ k) ^ ((1 : ℝ) / e) :=
        Real.rpow_le_rpow (div_nonneg (hC i hi) hA.le) hCA (by positivity)
      rw [Real.div_rpow hQ_nonneg hσk_pos.le] at hrpow
      have hsplit : (σ k) ^ (-(1 / e)) =
          (σ k) ^ ((-(i : ℝ) + 1) / ((p : ℝ) * e)) * (σ k) ^ (-(1 / (p : ℝ))) := by
        rw [← Real.rpow_add hσk_pos]
        congr 1
        dsimp [e]
        have hi_le : (i : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
        have hpe : (p : ℝ) + 1 - (i : ℝ) ≠ 0 := by linarith
        field_simp [hp_pos.ne', hpe]
        ring
      have hexp_nonpos : (-(i : ℝ) + 1) / ((p : ℝ) * e) ≤ 0 := by
        have hi_ge2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hp_pos.le he_pos.le)
      have hσ_mono : (σ k) ^ ((-(i : ℝ) + 1) / ((p : ℝ) * e)) ≤
          σMin ^ ((-(i : ℝ) + 1) / ((p : ℝ) * e)) :=
        Real.rpow_le_rpow_of_nonpos hσMin hσk_ge hexp_nonpos
      have hrpow' : Q ^ ((1 : ℝ) / e) / (σ k) ^ ((1 : ℝ) / e) ≤
          muTerm p σMin ς M₀ M₁ i / (σ k) ^ ((1 : ℝ) / (p : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hσk_pos.le, hsplit,
          Real.rpow_neg hσk_pos.le, ← div_eq_mul_inv, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hσk_pos.le _)
        have hmu_eq : muTerm p σMin ς M₀ M₁ i =
            Q ^ ((1 : ℝ) / e) * σMin ^ ((-(i : ℝ) + 1) / ((p : ℝ) * e)) := by
          rw [muTerm_def]
          dsimp [Q, e]
          rw [show (p : ℝ) - (i : ℝ) + 1 = (p : ℝ) + 1 - (i : ℝ) by ring]
          ring
        rw [hmu_eq]
        exact mul_le_mul_of_nonneg_left hσ_mono (Real.rpow_nonneg hQ_nonneg _)
      have hmu_le : muTerm p σMin ς M₀ M₁ i ≤ muConst p σMin ς M₀ M₁ / 2 := by
        linarith [two_mul_muTerm_le_muConst p σMin ς M₀ M₁ hi2']
      exact hrpow.trans (hrpow'.trans (div_le_div_of_nonneg_right hmu_le
        (Real.rpow_nonneg hσk_pos.le _)))
  have hroot := lagrange_poly_root_bound hp hA hC hineq hB
  refine hroot.trans_eq ?_
  dsimp [B]
  ring

/-- Model decrease lower bound from `regModel f p ς (σ k) (x k) (s k) < regModel ... 0`. -/
theorem sub_taylorModel_ge {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hstep : IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k) :
    (σ k * max ς ‖gradient f (x k)‖ * ‖s k‖ ^ (p + 1)) / ((p + 1).factorial : ℝ) ≤
      f (x k) - taylorModel f p (x k) (s k) := by
  rw [isARpLSStepAt_iff] at hstep
  have hlt := hstep.1
  rw [regModel_def, regModel_zero] at hlt
  linarith

/-- Trial-step gradient upper bound under local smoothness when `‖s k‖ ≤ δ`. -/
theorem norm_gradient_add_le
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hσk : 0 < σ k)
    (hstep : IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k)
    (hs : ‖s k‖ ≤ δ) :
    ‖gradient f (x k + s k)‖ ≤
      (max ς ‖gradient f (x k)‖ * σ k * ‖s k‖ ^ p / (p.factorial : ℝ)) *
        ((L₀ + L₁ * ‖gradient f (x k)‖) / (σ k * max ς ‖gradient f (x k)‖) + θ₁) := by
  have htri : ‖gradient f (x k + s k)‖ ≤
      ‖gradient f (x k + s k) - gradient (taylorModel f p (x k)) (s k)‖ +
        ‖gradient (taylorModel f p (x k)) (s k)‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (gradient f (x k + s k) - gradient (taylorModel f p (x k)) (s k))
      (gradient (taylorModel f p (x k)) (s k))
  have hrem := norm_gradient_sub_gradient_taylorModel_le hparam.p_ge_one hf hsmooth (x k) (s k) hs
  have hopt := ((isARpLSStepAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hstep).2.1
  have hmk_pos : 0 < max ς ‖gradient f (x k)‖ := lt_of_lt_of_le hparam.ς_pos (le_max_left _ _)
  have hfac_ne : (p.factorial : ℝ) ≠ 0 := by positivity
  have hcomb : ((L₀ + L₁ * ‖gradient f (x k)‖) / (p.factorial : ℝ)) * ‖s k‖ ^ p +
      θ₁ * σ k * (max ς ‖gradient f (x k)‖ * ‖s k‖ ^ p / (p.factorial : ℝ)) =
      (max ς ‖gradient f (x k)‖ * σ k * ‖s k‖ ^ p / (p.factorial : ℝ)) *
        ((L₀ + L₁ * ‖gradient f (x k)‖) / (σ k * max ς ‖gradient f (x k)‖) + θ₁) := by
    field_simp [hσk.ne', hmk_pos.ne', hfac_ne]
  linarith

/-- Corollary of `norm_gradient_add_le` along an active `ARp-LS` run, discharging `0 < σ k`
automatically from `IsARpLSRunUpTo.sigma_pos`. -/
theorem IsARpLSRunUpTo.norm_gradient_add_le
    {f : E → ℝ} {p : ℕ} {L₀ L₁ δ σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {K k : ℕ}
    (hparam : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hf : ContDiff ℝ p f) (hsmooth : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K)
    (hk : k < K) (hs : ‖s k‖ ≤ δ) :
    ‖gradient f (x k + s k)‖ ≤
      (max ς ‖gradient f (x k)‖ * σ k * ‖s k‖ ^ p / (p.factorial : ℝ)) *
        ((L₀ + L₁ * ‖gradient f (x k)‖) / (σ k * max ς ‖gradient f (x k)‖) + θ₁) :=
  Papers.arxiv_2606_30225.norm_gradient_add_le hparam hf hsmooth
    (hrun.sigma_pos hparam k hk.le)
    (((isARpLSRunUpTo_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hrun).2 k hk) hs

end IterationAndStepBounds

end Papers.arxiv_2606_30225
