module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Structural Properties of `(H₀, H₁)` Non-Uniformly Smooth Functions

Smooth calculus, functional domination, multiplicative Lipschitzness, local gradient
Lipschitzness, quadratic descent inequalities, and optimal-value shift invariance for
non-negative `C²` objectives under `(H₀, H₁)` non-uniform smoothness in `arXiv:2605.30648v1`.

## Main declarations

- `one_dim_domination_gen`, `abs_one_dim_domination_gen`: 1D differential domination.
- `nus_grad_norm_le`, `nus_grad_norm_sq_le`, `nus_grad_norm_le_of_zero`: gradient norm bounds.
- `nus_func_multi_lip`, `nus_func_multi_lip_shifted`, `nus_func_multi_lip_gen`,
  `nus_func_multi_lip_gen_le`, `nus_hessian_rhs_le_exp`: multiplicative Lipschitzness.
- `nus_grad_lip_gen`, `nus_grad_lip_gen_div`: local gradient Lipschitzness.
- `nus_descent_ineq_gen`, `nus_descent_ineq_gen_div`: local quadratic descent inequality.
- `isNonnegC2_sub_optVal`, `optVal_sub_optVal`, `isNUS_sub_optVal`,
  `isNonUniformLojasiewicz_sub_optVal`, `isUniformLojasiewicz_sub_optVal`, `nus_shift_optVal`:
  optimal-value shift reduction.

## Source correspondence

- `Sections/NUS-Properties.tex` (`\label{sec:nus-structure}`, `\label{eq:grad-f}`,
  `\label{eq:f-multi-lip}`, `\label{eq:grad-lip}`, `\label{eq:descent-ineq}`).
- `Appendix/Properties.tex` (`\label{lemma:1d-domination-gen}`, `\label{lemma:nus-grad-gen}`,
  `\label{lemma:func-multi-lip}`, `\label{lemma:func-multi-lip-gen}`, `\label{lemma:grad-lip-gen}`,
  `\label{lemma:descent-ineq-gen}`, `\label{lemma:shift-nus}`).
- `Sections/SD.tex` (optimal-value shift remark following `\label{thm:nsd-pl}`).
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace
open Set

section OneDimDomination

private lemma hasDerivAt_exp_const_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) (a * 1) t := (hasDerivAt_id' t).const_mul a
  rw [mul_one] at hlin; exact hlin.exp

private lemma hasDerivAt_exp_neg_const_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(a * s))) (Real.exp (-(a * t)) * (-a)) t := by
  have hlin := ((hasDerivAt_id' t).const_mul a).fun_neg
  rw [mul_one] at hlin; exact hlin.exp

private lemma deriv_comp_neg {g : ℝ → ℝ} (hg : Differentiable ℝ g) (t : ℝ) :
    deriv (fun s : ℝ ↦ g (-s)) t = -deriv g (-t) := by
  have hd : HasDerivAt (fun s : ℝ ↦ g (-s)) (deriv g (-t) * (-1)) t :=
    (hg (-t)).hasDerivAt.comp t (hasDerivAt_id' t).fun_neg
  rw [hd.deriv]; ring

private lemma second_deriv_comp_neg {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ g (-s))) t = deriv (deriv g) (-t) := by
  have hfun : deriv (fun s : ℝ ↦ g (-s)) = fun s : ℝ ↦ -deriv g (-s) :=
    funext (deriv_comp_neg (hg.differentiable (by decide)))
  have hd : HasDerivAt (fun s : ℝ ↦ -deriv g (-s)) (-(deriv (deriv g) (-t) * (-1))) t :=
    ((hg.differentiable_deriv_two (-t)).hasDerivAt.comp t (hasDerivAt_id' t).fun_neg).fun_neg
  rw [hfun, hd.deriv]; ring

private lemma nonneg_of_second_deriv_ge_nonneg {Δ : ℝ → ℝ} (lam : ℝ)
    (hΔ : Differentiable ℝ Δ) (hΔ' : Differentiable ℝ (deriv Δ)) (hΔ0 : Δ 0 = 0)
    (hΔ'0 : deriv Δ 0 = 0) (hΔ'' : ∀ t : ℝ, 0 ≤ t → lam ^ 2 * Δ t ≤ deriv (deriv Δ) t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ Δ t := by
  let H : ℝ → ℝ := fun s ↦ Real.exp (-(lam * s)) * (deriv Δ s + lam * Δ s)
  have hH_deriv : ∀ s : ℝ,
      HasDerivAt H (Real.exp (-(lam * s)) * (deriv (deriv Δ) s - lam ^ 2 * Δ s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ deriv Δ u + lam * Δ u)
        (deriv (deriv Δ) s + lam * deriv Δ s) s :=
      (hΔ' s).hasDerivAt.fun_add ((hΔ s).hasDerivAt.const_mul lam)
    convert (hasDerivAt_exp_neg_const_mul lam s).mul hlin using 1; ring
  have hH_diff : Differentiable ℝ H := fun s ↦ (hH_deriv s).differentiableAt
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hH_mono : MonotoneOn H (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hH_diff.continuous.continuousOn
      hH_diff.differentiableOn fun s hs ↦ by
        rw [(hH_deriv s).deriv]
        exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hΔ'' s (interior_subset hs)))
  have hH_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ deriv Δ s + lam * Δ s := fun s hs ↦ by
    have h0s : H 0 ≤ H s := hH_mono h0_mem hs hs
    simp only [H, mul_zero, neg_zero, Real.exp_zero, hΔ0, hΔ'0, add_zero] at h0s
    exact nonneg_of_mul_nonneg_right h0s (Real.exp_pos _)
  let h : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * Δ s
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (Real.exp (lam * s) * (deriv Δ s + lam * Δ s)) s :=
    fun s ↦ by convert (hasDerivAt_exp_const_mul lam s).mul (hΔ s).hasDerivAt using 1; ring
  have hh_diff : Differentiable ℝ h := fun s ↦ (hh_deriv s).differentiableAt
  have hh_mono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hh_diff.continuous.continuousOn
      hh_diff.differentiableOn fun s hs ↦ by
        rw [(hh_deriv s).deriv]
        exact mul_nonneg (Real.exp_nonneg _) (hH_nonneg s (interior_subset hs))
  intro t ht
  have h0t : h 0 ≤ h t := hh_mono h0_mem ht ht
  simp only [h, mul_zero, Real.exp_zero, hΔ0] at h0t
  exact nonneg_of_mul_nonneg_right h0t (Real.exp_pos _)

private lemma nonneg_of_second_deriv_ge {Δ : ℝ → ℝ} (lam : ℝ) (hΔ : Differentiable ℝ Δ)
    (hΔ' : Differentiable ℝ (deriv Δ)) (hΔ0 : Δ 0 = 0) (hΔ'0 : deriv Δ 0 = 0)
    (hΔ'' : ∀ t : ℝ, lam ^ 2 * Δ t ≤ deriv (deriv Δ) t) (t : ℝ) : 0 ≤ Δ t := by
  rcases le_or_gt 0 t with ht | ht
  · exact nonneg_of_second_deriv_ge_nonneg lam hΔ hΔ' hΔ0 hΔ'0 (fun s _ ↦ hΔ'' s) t ht
  · let Δneg : ℝ → ℝ := fun s ↦ Δ (-s)
    have hderiv_Δneg : deriv Δneg = fun s ↦ -deriv Δ (-s) := funext (deriv_comp_neg hΔ)
    have hΔneg'' : ∀ s : ℝ, 0 ≤ s → lam ^ 2 * Δneg s ≤ deriv (deriv Δneg) s := fun s _ ↦ by
      have hd2 : HasDerivAt (fun u : ℝ ↦ -deriv Δ (-u)) (-(deriv (deriv Δ) (-s) * (-1))) s :=
        ((hΔ' (-s)).hasDerivAt.comp s (hasDerivAt_id' s).fun_neg).fun_neg
      rw [hderiv_Δneg, hd2.deriv]; dsimp [Δneg]; linarith [hΔ'' (-s)]
    have h0a : Δneg 0 = 0 := by simp [Δneg, hΔ0]
    have h0b : deriv Δneg 0 = 0 := by simp [hderiv_Δneg, hΔ'0]
    have hres := nonneg_of_second_deriv_ge_nonneg lam (hΔ.comp differentiable_neg)
      (hderiv_Δneg ▸ (hΔ'.comp differentiable_neg).neg) h0a h0b hΔneg'' (-t) (by linarith)
    dsimp [Δneg] at hres; rwa [neg_neg] at hres

private lemma sq_le_four_mul_of_forall_le_exp_comb {lam c A B : ℝ} (hlam : 0 < lam)
    (hc : 0 ≤ c) (hA : 0 < A)
    (hsum : ∀ t : ℝ, c ≤ A * Real.exp (lam * t) + B * Real.exp (-(lam * t))) :
    c ^ 2 ≤ 4 * A * B := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hB_nonneg : 0 ≤ B := by
    by_contra! hB_neg
    let y : ℝ := A / (-B)
    have hy_pos : 0 < y := div_pos hA (neg_pos.mpr hB_neg)
    let t₀ : ℝ := -(y / lam)
    have hlt₀ : lam * t₀ = -y := by dsimp [t₀]; field_simp [hlam_ne]
    have h_exp1 : Real.exp (lam * t₀) ≤ 1 := by rw [hlt₀, Real.exp_le_one_iff]; linarith
    have h_exp2 : y + 1 ≤ Real.exp (-(lam * t₀)) := by
      rw [hlt₀, neg_neg]; exact Real.add_one_le_exp y
    have hmul1 : A * Real.exp (lam * t₀) ≤ A :=
      (mul_le_mul_of_nonneg_left h_exp1 hA.le).trans_eq (mul_one A)
    have hmul2 : (-B) * (y + 1) ≤ (-B) * Real.exp (-(lam * t₀)) :=
      mul_le_mul_of_nonneg_left h_exp2 (neg_nonneg.mpr hB_neg.le)
    have hy_cancel : (-B) * (y + 1) = A - B := by
      have hne : -B ≠ 0 := (neg_pos.mpr hB_neg).ne'
      calc (-B) * (y + 1) = (-B) * (A / (-B)) - B := by dsimp [y]; ring
        _ = A - B := by rw [mul_div_cancel₀ A hne]
    linarith [hsum t₀]
  by_contra! hlt
  let ε : ℝ := (c ^ 2 - 4 * A * B) / (8 * A)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hBε : 0 < B + ε := add_pos_of_nonneg_of_pos hB_nonneg hε
  let r : ℝ := Real.sqrt ((B + ε) / A)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hBε hA)
  have hr_sq : r ^ 2 = (B + ε) / A := Real.sq_sqrt (div_pos hBε hA).le
  let t_star : ℝ := Real.log r / lam
  have hlt_star : lam * t_star = Real.log r := mul_div_cancel₀ (Real.log r) hlam_ne
  have hc_le : c ≤ A * r + (B + ε) * r⁻¹ := by
    have h1 := hsum t_star
    rw [hlt_star, Real.exp_neg, Real.exp_log hr_pos] at h1
    linarith [mul_nonneg hε.le (inv_nonneg.mpr hr_pos.le)]
  have hc_sq : c ^ 2 ≤ 4 * A * (B + ε) := by
    calc c ^ 2 ≤ (A * r + (B + ε) * r⁻¹) ^ 2 := pow_le_pow_left₀ hc hc_le 2
      _ = A ^ 2 * r ^ 2 + 2 * A * (B + ε) * (r * r⁻¹) + (B + ε) ^ 2 * (r ^ 2)⁻¹ := by ring
      _ = 4 * A * (B + ε) := by
          rw [hr_sq, mul_inv_cancel₀ hr_pos.ne']; field_simp [hA.ne', hBε.ne']; ring
  have h4Aε : 4 * A * ε = (c ^ 2 - 4 * A * B) / 2 := by dsimp [ε]; field_simp [hA.ne']; ring
  linarith

/-- If `g : ℝ → ℝ` is `C²`, non-negative, and satisfies `g''(t) ≤ H₀ + H₁ g(t)` (`H₀ ≥ 0`,
`H₁ > 0`), then `g'(0) ≤ √(2 H₀ g(0) + H₁ g(0)²)` (`\label{lemma:1d-domination-gen}`). -/
theorem one_dim_domination_gen {g : ℝ → ℝ} {H₀ H₁ : ℝ} (hg : ContDiff ℝ 2 g)
    (hg_nonneg : ∀ t : ℝ, 0 ≤ g t) (hH₀ : 0 ≤ H₀) (hH₁ : 0 < H₁)
    (hg'' : ∀ t : ℝ, deriv (deriv g) t ≤ H₀ + H₁ * g t) :
    deriv g 0 ≤ Real.sqrt (2 * H₀ * g 0 + H₁ * (g 0) ^ 2) := by
  rcases le_or_gt (deriv g 0) 0 with hg'0_nonpos | hg'0_pos
  · exact hg'0_nonpos.trans (Real.sqrt_nonneg _)
  let lam : ℝ := Real.sqrt H₁
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hH₁
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hlam_sq : lam ^ 2 = H₁ := Real.sq_sqrt hH₁.le
  let c : ℝ := H₀ / H₁
  have hc_nonneg : 0 ≤ c := div_nonneg hH₀ hH₁.le
  have hc_mul : H₁ * c = H₀ := mul_div_cancel₀ H₀ hH₁.ne'
  let A : ℝ := (g 0 + c + deriv g 0 / lam) / 2
  let B : ℝ := (g 0 + c - deriv g 0 / lam) / 2
  let φ : ℝ → ℝ := fun t ↦ A * Real.exp (lam * t) + B * Real.exp (-(lam * t)) - c
  let φ' : ℝ → ℝ := fun t ↦ A * lam * Real.exp (lam * t) - B * lam * Real.exp (-(lam * t))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    convert (((hasDerivAt_exp_const_mul lam t).const_mul A).add
      ((hasDerivAt_exp_neg_const_mul lam t).const_mul B)).sub_const c using 1
    dsimp [φ']; ring
  have hderiv_φ : deriv φ = φ' := funext fun t ↦ (hφ_deriv t).deriv
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (H₀ + H₁ * φ t) t := fun t ↦ by
    convert ((hasDerivAt_exp_const_mul lam t).const_mul (A * lam)).sub
      ((hasDerivAt_exp_neg_const_mul lam t).const_mul (B * lam)) using 1
    calc H₀ + H₁ * φ t =
          H₁ * c + H₁ * (A * Real.exp (lam * t) + B * Real.exp (-(lam * t)) - c) := by rw [hc_mul]
      _ = lam ^ 2 * (A * Real.exp (lam * t) + B * Real.exp (-(lam * t))) := by rw [hlam_sq]; ring
      _ = A * lam * (Real.exp (lam * t) * lam) - B * lam * (Real.exp (-(lam * t)) * (-lam)) := by
          ring
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_deriv t).differentiableAt
  have hφ'_diff : Differentiable ℝ (deriv φ) := hderiv_φ ▸ fun t ↦ (hφ'_deriv t).differentiableAt
  have hg_diff : Differentiable ℝ g := hg.differentiable (by decide)
  have hg'_diff : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  let Δ : ℝ → ℝ := fun t ↦ φ t - g t
  have hderiv_Δ : deriv Δ = fun t ↦ deriv φ t - deriv g t :=
    funext fun t ↦ ((hφ_diff t).hasDerivAt.sub (hg_diff t).hasDerivAt).deriv
  have hΔ0 : Δ 0 = 0 := by simp [Δ, φ, A, B]; ring
  have hΔ'0 : deriv Δ 0 = 0 := by
    rw [hderiv_Δ, hderiv_φ]; simp [φ', A, B]; field_simp [hlam_ne]; ring
  have hΔ''_bound : ∀ t : ℝ, lam ^ 2 * Δ t ≤ deriv (deriv Δ) t := fun t ↦ by
    have hdd : deriv (deriv Δ) t = (H₀ + H₁ * φ t) - deriv (deriv g) t := by
      rw [hderiv_Δ]; exact ((hderiv_φ ▸ hφ'_deriv t).sub (hg'_diff t).hasDerivAt).deriv
    rw [hdd, hlam_sq]; dsimp [Δ]; linarith [hg'' t]
  have hsum_ge : ∀ t : ℝ, c ≤ A * Real.exp (lam * t) + B * Real.exp (-(lam * t)) := fun t ↦ by
    have hΔ_t := nonneg_of_second_deriv_ge lam (hφ_diff.sub hg_diff)
      (hderiv_Δ ▸ hφ'_diff.sub hg'_diff) hΔ0 hΔ'0 hΔ''_bound t
    dsimp [Δ, φ] at hΔ_t; linarith [hg_nonneg t]
  have hA_pos : 0 < A := by dsimp [A]; linarith [div_pos hg'0_pos hlam_pos, hg_nonneg 0]
  have hc_sq_le := sq_le_four_mul_of_forall_le_exp_comb hlam_pos hc_nonneg hA_pos hsum_ge
  have h4AB : 4 * A * B = (g 0 + c) ^ 2 - (deriv g 0 / lam) ^ 2 := by dsimp [A, B]; ring
  have hquot_sq : (deriv g 0 / lam) ^ 2 ≤ 2 * c * g 0 + (g 0) ^ 2 := by linarith
  refine Real.le_sqrt_of_sq_le ?_
  calc (deriv g 0) ^ 2 = (deriv g 0 / lam) ^ 2 * lam ^ 2 := by field_simp [hlam_ne]
    _ ≤ (2 * c * g 0 + (g 0) ^ 2) * lam ^ 2 := mul_le_mul_of_nonneg_right hquot_sq (sq_nonneg lam)
    _ = 2 * (H₁ * c) * g 0 + H₁ * (g 0) ^ 2 := by rw [hlam_sq]; ring
    _ = 2 * H₀ * g 0 + H₁ * (g 0) ^ 2 := by rw [hc_mul]

/-- Symmetric two-sided form of `one_dim_domination_gen`: `|g'(0)| ≤ √(2 H₀ g(0) + H₁ g(0)²)`. -/
theorem abs_one_dim_domination_gen {g : ℝ → ℝ} {H₀ H₁ : ℝ} (hg : ContDiff ℝ 2 g)
    (hg_nonneg : ∀ t : ℝ, 0 ≤ g t) (hH₀ : 0 ≤ H₀) (hH₁ : 0 < H₁)
    (hg'' : ∀ t : ℝ, deriv (deriv g) t ≤ H₀ + H₁ * g t) :
    |deriv g 0| ≤ Real.sqrt (2 * H₀ * g 0 + H₁ * (g 0) ^ 2) := by
  refine abs_le.mpr ⟨?_, one_dim_domination_gen hg hg_nonneg hH₀ hH₁ hg''⟩
  let g_neg : ℝ → ℝ := fun t ↦ g (-t)
  have hg_neg : ContDiff ℝ 2 g_neg := hg.comp contDiff_neg
  have h_upper := one_dim_domination_gen hg_neg (fun t ↦ hg_nonneg (-t)) hH₀ hH₁ fun t ↦ by
    rw [second_deriv_comp_neg hg t]; exact hg'' (-t)
  have hd0 : deriv g_neg 0 = -deriv g 0 := by
    simpa [g_neg] using deriv_comp_neg (hg.differentiable (by decide)) 0
  rw [hd0, show g_neg 0 = g 0 by simp [g_neg]] at h_upper; linarith

private lemma one_dim_domination_of_nonneg {g : ℝ → ℝ} {H₀ H₁ : ℝ} (hg : ContDiff ℝ 2 g)
    (hg_nonneg : ∀ t : ℝ, 0 ≤ g t) (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    (hg'' : ∀ t : ℝ, deriv (deriv g) t ≤ H₀ + H₁ * g t) :
    deriv g 0 ≤ Real.sqrt (2 * H₀ * g 0 + H₁ * (g 0) ^ 2) := by
  rcases eq_or_lt_of_le hH₁ with rfl | hH₁_pos
  · rcases le_or_gt (deriv g 0) 0 with hle | hpos
    · exact hle.trans (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le ?_
      simp only [zero_mul, add_zero]; by_contra! hlt
      let δ : ℝ := (deriv g 0) ^ 2 - 2 * H₀ * g 0
      have hδ : 0 < δ := sub_pos.mpr hlt
      let ε : ℝ := δ / (2 * ((g 0) ^ 2 + 1))
      have hε : 0 < ε := by positivity
      have hbound := one_dim_domination_gen hg hg_nonneg hH₀ hε fun t ↦ by
        linarith [hg'' t, mul_nonneg hε.le (hg_nonneg t)]
      have hrad : 0 ≤ 2 * H₀ * g 0 + ε * (g 0) ^ 2 := by have hg0 := hg_nonneg 0; positivity
      have hsq : (deriv g 0) ^ 2 ≤ 2 * H₀ * g 0 + ε * (g 0) ^ 2 :=
        (pow_le_pow_left₀ hpos.le hbound 2).trans_eq (Real.sq_sqrt hrad)
      have hε_lt : ε * (g 0) ^ 2 < δ := by
        calc ε * (g 0) ^ 2 < ε * ((g 0) ^ 2 + 1) := by gcongr; linarith
          _ = δ / 2 := by
              dsimp [ε]; have hden : (g 0) ^ 2 + 1 ≠ 0 := by positivity
              field_simp [hden]
          _ < δ := half_lt_self hδ
      linarith
  · exact one_dim_domination_gen hg hg_nonneg hH₀ hH₁_pos hg''

end OneDimDomination

section NUSCalculus

variable {ι : Type*} [Fintype ι]

private lemma gradient_add_const_eq (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ ι) : gradient (fun x ↦ f x + c) θ = gradient f θ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective <| by
    rw [toDual_gradient, toDual_gradient, fderiv_add_const]

private lemma gradient_sub_const_eq (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ ι) : gradient (fun x ↦ f x - c) θ = gradient f θ := by
  simpa only [sub_eq_add_neg] using gradient_add_const_eq f (-c) θ

private lemma hessianCLM_add_const_eq (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ ι) : hessianCLM (fun x ↦ f x + c) θ = hessianCLM f θ := by
  rw [hessianCLM_def, hessianCLM_def,
    show gradient (fun x ↦ f x + c) = gradient f from funext (gradient_add_const_eq f c)]

private lemma hessianCLM_sub_const_eq (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ ι) : hessianCLM (fun x ↦ f x - c) θ = hessianCLM f θ := by
  simpa only [sub_eq_add_neg] using hessianCLM_add_const_eq f (-c) θ

private lemma contDiff_comp_affine_line {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (θ u : EuclideanSpace ℝ ι) : ContDiff ℝ 2 (fun t : ℝ ↦ f (θ + t • u)) :=
  hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private lemma hasDerivAt_comp_affine_line {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (θ u : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (θ + s • u)) ⟪gradient f (θ + t • u), u⟫ t := by
  have hdf := (hf.differentiable (by decide) (θ + t • u)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ θ + s • u) u t := by
    have h := ((hasDerivAt_id' t).smul_const u).const_add θ; rwa [one_smul] at h
  rw [inner_gradient_left]; exact hdf.comp_hasDerivAt t hline

private lemma hasDerivAt_inner_gradient_comp_line {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (θ u v : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪v, gradient f (θ + s • u)⟫) ⟪v, hessianCLM f (θ + t • u) u⟫ t := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right (by decide)
  have hdgrad : HasFDerivAt (gradient f) (hessianCLM f (θ + t • u)) (θ + t • u) := by
    rw [hessianCLM_def]; exact (hgrad_c1.differentiable one_ne_zero (θ + t • u)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ θ + s • u) u t := by
    have h := ((hasDerivAt_id' t).smul_const u).const_add θ; rwa [one_smul] at h
  have hgrad_line :
      HasDerivAt (fun s : ℝ ↦ gradient f (θ + s • u)) (hessianCLM f (θ + t • u) u) t := by
    exact hdgrad.comp_hasDerivAt t hline
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v :
    StrongDual ℝ (EuclideanSpace ℝ ι)).hasFDerivAt.comp_hasDerivAt t hgrad_line

private lemma second_deriv_comp_line {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (θ u : EuclideanSpace ℝ ι) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ f (θ + s • u))) t = ⟪hessianCLM f (θ + t • u) u, u⟫ := by
  have hd1 : deriv (fun s : ℝ ↦ f (θ + s • u)) = fun s : ℝ ↦ ⟪u, gradient f (θ + s • u)⟫ := by
    ext s; rw [(hasDerivAt_comp_affine_line hf θ u s).deriv, real_inner_comm]
  rw [hd1, (hasDerivAt_inner_gradient_comp_line hf θ u u t).deriv, real_inner_comm]

private lemma continuous_hessianCLM {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (hessianCLM f) := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right (by decide)
  rw [show hessianCLM f = fderiv ℝ (gradient f) from funext (hessianCLM_def f)]
  exact (hgrad_c1.fderiv_right (m := 0) (by decide)).continuous

private lemma inner_hessianCLM_le_hessianOpNorm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (f : EuclideanSpace ℝ ι → ℝ) (θ u v : EuclideanSpace ℝ ι) :
    ⟪u, hessianCLM f θ v⟫ ≤ hessianOpNorm p q f θ * lpNorm p u * lpNorm p v := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  calc ⟪u, hessianCLM f θ v⟫
      ≤ lpNorm p u * lpNorm q (hessianCLM f θ v) :=
        inner_le_lpNorm_mul_lpNorm hpq u (hessianCLM f θ v)
    _ ≤ lpNorm p u * (clmLpOpNorm p q (hessianCLM f θ) * lpNorm p v) :=
        mul_le_mul_of_nonneg_left (lpNorm_apply_le_clmLpOpNorm hp1 hq1 (hessianCLM f θ) v)
          (lpNorm_nonneg hp1 u)
    _ = hessianOpNorm p q f θ * lpNorm p u * lpNorm p v := by rw [hessianOpNorm_def]; ring

/-- Under `IsNonnegC2 f` and `IsNUS p q H₀ H₁ f`, `‖∇ f(θ)‖_q ≤ √(2 H₀ f(θ) + H₁ f(θ)²)`
(`\label{lemma:nus-grad-gen}`). -/
theorem nus_grad_norm_le {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (θ : EuclideanSpace ℝ ι) :
    lpNorm q (gradient f θ) ≤ Real.sqrt (2 * H₀ * f θ + H₁ * (f θ) ^ 2) := by
  obtain ⟨hpq, hH₀, hH₁, hhess⟩ := isNUS_iff.mp hnus
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  refine lpNorm_le_of_forall_inner_le hpq fun u hu ↦ ?_
  let g : ℝ → ℝ := fun t ↦ f (θ + t • u)
  have hg_c2 : ContDiff ℝ 2 g := contDiff_comp_affine_line hf.contDiff θ u
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ hf.nonneg (θ + t • u)
  have hg'' : ∀ t : ℝ, deriv (deriv g) t ≤ H₀ + H₁ * g t := fun t ↦ by
    rw [second_deriv_comp_line hf.contDiff θ u t, real_inner_comm]
    have hnorm_sq : lpNorm p u * lpNorm p u ≤ 1 := by
      simpa using mul_le_mul hu hu (lpNorm_nonneg hp1 u) zero_le_one
    calc ⟪u, hessianCLM f (θ + t • u) u⟫
        ≤ hessianOpNorm p q f (θ + t • u) * (lpNorm p u * lpNorm p u) := by
          linarith [inner_hessianCLM_le_hessianOpNorm hpq f (θ + t • u) u u]
      _ ≤ (H₀ + H₁ * g t) * (lpNorm p u * lpNorm p u) :=
          mul_le_mul_of_nonneg_right (hhess (θ + t • u))
            (mul_nonneg (lpNorm_nonneg hp1 u) (lpNorm_nonneg hp1 u))
      _ ≤ (H₀ + H₁ * g t) * 1 :=
          mul_le_mul_of_nonneg_left hnorm_sq (add_nonneg hH₀ (mul_nonneg hH₁ (hg_nonneg t)))
      _ = H₀ + H₁ * g t := mul_one _
  have hg'0 : deriv g 0 = ⟪u, gradient f θ⟫ := by
    have hd := (hasDerivAt_comp_affine_line hf.contDiff θ u 0).deriv
    simp only [zero_smul, add_zero] at hd; rwa [real_inner_comm]
  simpa [hg'0, g] using one_dim_domination_of_nonneg hg_c2 hg_nonneg hH₀ hH₁ hg''

/-- Squared form of `nus_grad_norm_le`: `‖∇ f(θ)‖_q² ≤ 2 H₀ f(θ) + H₁ f(θ)²`. -/
theorem nus_grad_norm_sq_le {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (θ : EuclideanSpace ℝ ι) :
    (lpNorm q (gradient f θ)) ^ 2 ≤ 2 * H₀ * f θ + H₁ * (f θ) ^ 2 := by
  obtain ⟨hpq, hH₀, hH₁, _⟩ := isNUS_iff.mp hnus
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hrad : 0 ≤ 2 * H₀ * f θ + H₁ * (f θ) ^ 2 := by have hfθ := hf.nonneg θ; positivity
  exact (pow_le_pow_left₀ (lpNorm_nonneg hq1 (gradient f θ))
    (nus_grad_norm_le hf hnus θ) 2).trans_eq (Real.sq_sqrt hrad)

/-- Homogeneous (`H₀ = 0`) specialization of `nus_grad_norm_le`: `‖∇ f(θ)‖_q ≤ √H₁ f(θ)`. -/
theorem nus_grad_norm_le_of_zero {p q : ℝ≥0∞} {H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q 0 H₁ f) (θ : EuclideanSpace ℝ ι) :
    lpNorm q (gradient f θ) ≤ Real.sqrt H₁ * f θ := by
  obtain ⟨_, _, hH₁, _⟩ := isNUS_iff.mp hnus
  calc lpNorm q (gradient f θ)
      ≤ Real.sqrt (2 * 0 * f θ + H₁ * (f θ) ^ 2) := nus_grad_norm_le hf hnus θ
    _ = Real.sqrt (H₁ * (f θ) ^ 2) := by ring_nf
    _ = Real.sqrt H₁ * f θ := by rw [Real.sqrt_mul hH₁, Real.sqrt_sq (hf.nonneg θ)]

/-- Multiplicative Lipschitzness for `(0, H₁)` non-uniformly smooth non-negative `C²`
functions: `f(y) ≤ f(x) exp(√H₁ ‖y - x‖_p)` (`\label{lemma:func-multi-lip}`). -/
theorem nus_func_multi_lip {p q : ℝ≥0∞} {H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q 0 H₁ f) (x y : EuclideanSpace ℝ ι) :
    f y ≤ f x * Real.exp (Real.sqrt H₁ * lpNorm p (y - x)) := by
  obtain ⟨hpq, _, _, _⟩ := isNUS_iff.mp hnus
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  let K : ℝ := Real.sqrt H₁ * lpNorm p (y - x)
  let h : ℝ → ℝ := fun t ↦ Real.exp (-(K * t)) * f (x + t • (y - x))
  have hh_deriv : ∀ t : ℝ, HasDerivAt h
      (Real.exp (-(K * t)) * (⟪gradient f (x + t • (y - x)), y - x⟫ -
        K * f (x + t • (y - x)))) t := fun t ↦ by
    convert (hasDerivAt_exp_neg_const_mul K t).mul
      (hasDerivAt_comp_affine_line hf.contDiff x (y - x) t) using 1
    ring
  have hh_diff : Differentiable ℝ h := fun t ↦ (hh_deriv t).differentiableAt
  have hh_anti : AntitoneOn h (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hh_diff.continuous.continuousOn
      hh_diff.differentiableOn fun t _ ↦ by
        rw [(hh_deriv t).deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr ?_)
        calc ⟪gradient f (x + t • (y - x)), y - x⟫
            = ⟪y - x, gradient f (x + t • (y - x))⟫ := real_inner_comm _ _
          _ ≤ lpNorm p (y - x) * lpNorm q (gradient f (x + t • (y - x))) :=
              inner_le_lpNorm_mul_lpNorm hpq (y - x) _
          _ ≤ lpNorm p (y - x) * (Real.sqrt H₁ * f (x + t • (y - x))) :=
              mul_le_mul_of_nonneg_left (nus_grad_norm_le_of_zero hf hnus (x + t • (y - x)))
                (lpNorm_nonneg hp1 (y - x))
          _ = K * f (x + t • (y - x)) := by dsimp [K]; ring
  have h10 : Real.exp (-K) * f y ≤ f x := by
    simpa [h] using hh_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_le_one
  calc f y = Real.exp K * (Real.exp (-K) * f y) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp K * f x := mul_le_mul_of_nonneg_left h10 (Real.exp_nonneg K)
    _ = f x * Real.exp K := mul_comm _ _

/-- Shifted multiplicative Lipschitzness for `(H₀, H₁)` non-uniformly smooth functions (`H₁ > 0`):
`f(y) + H₀ / H₁ ≤ (f(x) + H₀ / H₁) exp(√H₁ ‖y - x‖_p)` (`\label{eq:f-multi-lip}`). -/
theorem nus_func_multi_lip_shifted {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hH₁ : 0 < H₁)
    (x y : EuclideanSpace ℝ ι) :
    f y + H₀ / H₁ ≤ (f x + H₀ / H₁) * Real.exp (Real.sqrt H₁ * lpNorm p (y - x)) := by
  obtain ⟨hpq, hH₀, _, hhess⟩ := isNUS_iff.mp hnus
  let f_shift : EuclideanSpace ℝ ι → ℝ := fun θ ↦ f θ + H₀ / H₁
  have hf_shift_c2 : IsNonnegC2 f_shift := isNonnegC2_iff.mpr
    ⟨hf.contDiff.add contDiff_const, fun θ ↦ add_nonneg (hf.nonneg θ) (div_nonneg hH₀ hH₁.le)⟩
  have hnus_shift : IsNUS p q 0 H₁ f_shift := isNUS_iff.mpr ⟨hpq, le_rfl, hH₁.le, fun θ ↦ by
    rw [hessianOpNorm_def, hessianCLM_add_const_eq, ← hessianOpNorm_def]
    calc hessianOpNorm p q f θ ≤ H₀ + H₁ * f θ := hhess θ
      _ = 0 + H₁ * (f θ + H₀ / H₁) := by rw [zero_add, mul_add, mul_div_cancel₀ H₀ hH₁.ne']; ring⟩
  exact nus_func_multi_lip hf_shift_c2 hnus_shift x y

/-- Multiplicative Lipschitz upper bound (`H₁ > 0`):
`f(y) ≤ (f(x) + H₀ / H₁) exp(√H₁ ‖y - x‖_p) - H₀ / H₁` (`\label{lemma:func-multi-lip-gen}`). -/
theorem nus_func_multi_lip_gen {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hH₁ : 0 < H₁)
    (x y : EuclideanSpace ℝ ι) :
    f y ≤ (f x + H₀ / H₁) * Real.exp (Real.sqrt H₁ * lpNorm p (y - x)) - H₀ / H₁ :=
  le_sub_iff_add_le.mpr (nus_func_multi_lip_shifted hf hnus hH₁ x y)

/-- Unshifted corollary of `nus_func_multi_lip_gen`:
`f(y) ≤ (f(x) + H₀ / H₁) exp(√H₁ ‖y - x‖_p)` (`\label{lemma:func-multi-lip-gen}`). -/
theorem nus_func_multi_lip_gen_le {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hH₁ : 0 < H₁)
    (x y : EuclideanSpace ℝ ι) :
    f y ≤ (f x + H₀ / H₁) * Real.exp (Real.sqrt H₁ * lpNorm p (y - x)) :=
  (nus_func_multi_lip_gen hf hnus hH₁ x y).trans
    (sub_le_self _ (div_nonneg (isNUS_iff.mp hnus).2.1 hH₁.le))

/-- Multiplicative growth of `H₀ + H₁ f(y)` valid for all `H₀ ≥ 0, H₁ ≥ 0`. -/
theorem nus_hessian_rhs_le_exp {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (x y : EuclideanSpace ℝ ι) :
    H₀ + H₁ * f y ≤ (H₀ + H₁ * f x) * Real.exp (Real.sqrt H₁ * lpNorm p (y - x)) := by
  rcases eq_or_lt_of_le (isNUS_iff.mp hnus).2.2.1 with rfl | hH₁_pos
  · simp
  · have hmul := mul_le_mul_of_nonneg_left
      (nus_func_multi_lip_shifted hf hnus hH₁_pos x y) hH₁_pos.le
    calc H₀ + H₁ * f y = H₁ * (f y + H₀ / H₁) := by
          rw [mul_add, mul_div_cancel₀ H₀ hH₁_pos.ne']; ring
      _ ≤ H₁ * ((f x + H₀ / H₁) * Real.exp (Real.sqrt H₁ * lpNorm p (y - x))) := hmul
      _ = (H₀ + H₁ * f x) * Real.exp (Real.sqrt H₁ * lpNorm p (y - x)) := by
          rw [← mul_assoc, mul_add, mul_div_cancel₀ H₀ hH₁_pos.ne']; ring

private lemma nus_segment_rhs_le_exp {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) {x y : EuclideanSpace ℝ ι}
    (hxy : Real.sqrt H₁ * lpNorm p (y - x) ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    H₀ + H₁ * f (x + t • (y - x)) ≤ (H₀ + H₁ * f x) * Real.exp t := by
  obtain ⟨hpq, hH₀, hH₁, _⟩ := isNUS_iff.mp hnus
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hdist : Real.sqrt H₁ * lpNorm p ((x + t • (y - x)) - x) ≤ t := by
    rw [add_sub_cancel_left, lpNorm_smul hp1, abs_of_nonneg ht.1]
    calc Real.sqrt H₁ * (t * lpNorm p (y - x)) = t * (Real.sqrt H₁ * lpNorm p (y - x)) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hxy ht.1
      _ = t := mul_one t
  exact (nus_hessian_rhs_le_exp hf hnus x (x + t • (y - x))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdist)
      (add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg x))))

/-- Local gradient Lipschitzness under `(H₀, H₁)` non-uniform smoothness: whenever
`√H₁ ‖y - x‖_p ≤ 1`, `‖∇ f(y) - ∇ f(x)‖_q ≤ (H₀ + H₁ f(x)) e ‖y - x‖_p`
(`\label{lemma:grad-lip-gen}`, `\label{eq:grad-lip}`). -/
theorem nus_grad_lip_gen {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) {x y : EuclideanSpace ℝ ι}
    (hxy : Real.sqrt H₁ * lpNorm p (y - x) ≤ 1) :
    lpNorm q (gradient f y - gradient f x) ≤
      (H₀ + H₁ * f x) * Real.exp 1 * lpNorm p (y - x) := by
  obtain ⟨hpq, hH₀, hH₁, hhess⟩ := isNUS_iff.mp hnus
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  refine lpNorm_le_of_forall_inner_le hpq fun u hu ↦ ?_
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ x + t • (y - x)
  let ψ' : ℝ → ℝ := fun t ↦ ⟪u, hessianCLM f (γ t) (y - x)⟫
  have hψ'_cont : Continuous ψ' := by
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) u : StrongDual ℝ (EuclideanSpace ℝ ι))
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact L.continuous.comp (((continuous_hessianCLM hf.contDiff).comp hγ_cont).clm_apply
      continuous_const)
  have hftc : ∫ t in (0 : ℝ)..1, ψ' t = ⟪u, gradient f y - gradient f x⟫ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_inner_gradient_comp_line hf.contDiff x (y - x) u t)
      (hψ'_cont.intervalIntegrable 0 1)]
    simp [inner_sub_right]
  let C : ℝ := (H₀ + H₁ * f x) * lpNorm p (y - x)
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg x))) (lpNorm_nonneg hp1 (y - x))
  have hpointwise : ∀ t ∈ Icc (0 : ℝ) 1, ψ' t ≤ C * Real.exp t := fun t ht ↦ by
    calc ⟪u, hessianCLM f (γ t) (y - x)⟫
        ≤ hessianOpNorm p q f (γ t) * lpNorm p u * lpNorm p (y - x) :=
          inner_hessianCLM_le_hessianOpNorm hpq f (γ t) u (y - x)
      _ ≤ hessianOpNorm p q f (γ t) * lpNorm p (y - x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (hessianOpNorm_nonneg hp1 hq1 f (γ t)) hu)
            (lpNorm_nonneg hp1 (y - x))
      _ ≤ (H₀ + H₁ * f (γ t)) * lpNorm p (y - x) :=
          mul_le_mul_of_nonneg_right (hhess (γ t)) (lpNorm_nonneg hp1 (y - x))
      _ ≤ ((H₀ + H₁ * f x) * Real.exp t) * lpNorm p (y - x) :=
          mul_le_mul_of_nonneg_right (nus_segment_rhs_le_exp hf hnus hxy ht)
            (lpNorm_nonneg hp1 (y - x))
      _ = C * Real.exp t := by dsimp [C]; ring
  have hint_exp : ∫ t in (0 : ℝ)..1, C * Real.exp t = C * Real.exp 1 - C := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (Real.hasDerivAt_exp t).const_mul C)
      ((continuous_const.mul Real.continuous_exp).intervalIntegrable 0 1)]; simp
  rw [← hftc]
  calc ∫ t in (0 : ℝ)..1, ψ' t
      ≤ ∫ t in (0 : ℝ)..1, C * Real.exp t :=
        intervalIntegral.integral_mono_on zero_le_one (hψ'_cont.intervalIntegrable 0 1)
          ((continuous_const.mul Real.continuous_exp).intervalIntegrable 0 1) hpointwise
    _ = C * Real.exp 1 - C := hint_exp
    _ ≤ C * Real.exp 1 := sub_le_self _ hC_nonneg
    _ = (H₀ + H₁ * f x) * Real.exp 1 * lpNorm p (y - x) := by dsimp [C]; ring

/-- Division-form specialization of `nus_grad_lip_gen` for `H₁ > 0` and `‖y - x‖_p ≤ 1 / √H₁`
(`\label{lemma:grad-lip-gen}`). -/
theorem nus_grad_lip_gen_div {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hH₁ : 0 < H₁)
    {x y : EuclideanSpace ℝ ι} (hxy : lpNorm p (y - x) ≤ 1 / Real.sqrt H₁) :
    lpNorm q (gradient f y - gradient f x) ≤
      (H₀ + H₁ * f x) * Real.exp 1 * lpNorm p (y - x) := by
  have hsqrt_pos : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁
  exact nus_grad_lip_gen hf hnus <|
    (mul_le_mul_of_nonneg_left hxy hsqrt_pos.le).trans_eq (mul_one_div_cancel hsqrt_pos.ne')

/-- Quadratic descent inequality under `(H₀, H₁)` non-uniform smoothness: whenever
`√H₁ ‖y - x‖_p ≤ 1`, `f(y) ≤ f(x) + ⟪∇ f(x), y - x⟫ + (H₀ + H₁ f(x)) ‖y - x‖_p²`
(`\label{lemma:descent-ineq-gen}`, `\label{eq:descent-ineq}`). -/
theorem nus_descent_ineq_gen {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) {x y : EuclideanSpace ℝ ι}
    (hxy : Real.sqrt H₁ * lpNorm p (y - x) ≤ 1) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (H₀ + H₁ * f x) * (lpNorm p (y - x)) ^ 2 := by
  obtain ⟨hpq, hH₀, hH₁, hhess⟩ := isNUS_iff.mp hnus
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hg_c2 : ContDiff ℝ 2 g := contDiff_comp_affine_line hf.contDiff x (y - x)
  have hg_diff : Differentiable ℝ g := hg_c2.differentiable (by decide)
  have hg'_diff : Differentiable ℝ (deriv g) := hg_c2.differentiable_deriv_two
  have hg''_cont : Continuous (deriv (deriv g)) :=
    (hg_c2.deriv' (n := 1)).continuous_deriv le_rfl
  let Φ : ℝ → ℝ := fun t ↦ g t + (1 - t) * deriv g t
  have hΦ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ ((1 - t) * deriv (deriv g) t) t :=
    fun t _ ↦ by
      have h1mt := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      convert (hg_diff t).hasDerivAt.add (h1mt.mul (hg'_diff t).hasDerivAt) using 1; ring
  have htaylor : ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv g) t =
      f y - (f x + ⟪gradient f x, y - x⟫) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
      (((continuous_const.sub continuous_id).mul hg''_cont).intervalIntegrable 0 1)]
    have hg'0 : deriv g 0 = ⟪gradient f x, y - x⟫ := by
      simpa using (hasDerivAt_comp_affine_line hf.contDiff x (y - x) 0).deriv
    simp [Φ, g, hg'0]
  let M : ℝ := (H₀ + H₁ * f x) * (lpNorm p (y - x)) ^ 2
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg x))) (sq_nonneg _)
  have hpointwise : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) * deriv (deriv g) t ≤ M * ((1 - t) * Real.exp t) := fun t ht ↦ by
    have hdd : deriv (deriv g) t ≤ M * Real.exp t := by
      rw [second_deriv_comp_line hf.contDiff x (y - x) t, real_inner_comm]
      calc ⟪y - x, hessianCLM f (x + t • (y - x)) (y - x)⟫
          ≤ hessianOpNorm p q f (x + t • (y - x)) * (lpNorm p (y - x)) ^ 2 := by
            linarith [inner_hessianCLM_le_hessianOpNorm hpq f (x + t • (y - x)) (y - x) (y - x)]
        _ ≤ (H₀ + H₁ * f (x + t • (y - x))) * (lpNorm p (y - x)) ^ 2 :=
            mul_le_mul_of_nonneg_right (hhess (x + t • (y - x))) (sq_nonneg _)
        _ ≤ ((H₀ + H₁ * f x) * Real.exp t) * (lpNorm p (y - x)) ^ 2 :=
            mul_le_mul_of_nonneg_right (nus_segment_rhs_le_exp hf hnus hxy ht) (sq_nonneg _)
        _ = M * Real.exp t := by dsimp [M]; ring
    calc (1 - t) * deriv (deriv g) t ≤ (1 - t) * (M * Real.exp t) :=
          mul_le_mul_of_nonneg_left hdd (sub_nonneg.mpr ht.2)
      _ = M * ((1 - t) * Real.exp t) := by ring
  have hint_weight : ∫ t in (0 : ℝ)..1, M * ((1 - t) * Real.exp t) = M * (Real.exp 1 - 2) := by
    let E : ℝ → ℝ := fun s ↦ M * ((2 - s) * Real.exp s)
    have hE_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt E (M * ((1 - t) * Real.exp t)) t :=
      fun t _ ↦ by
        have h2mt := (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id' t)
        convert (h2mt.mul (Real.hasDerivAt_exp t)).const_mul M using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hE_deriv
      ((continuous_const.mul ((continuous_const.sub continuous_id).mul
        Real.continuous_exp)).intervalIntegrable 0 1)]
    dsimp [E]; norm_num; ring
  have hrem_le : f y - (f x + ⟪gradient f x, y - x⟫) ≤ M := by
    rw [← htaylor]
    calc ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv g) t
        ≤ ∫ t in (0 : ℝ)..1, M * ((1 - t) * Real.exp t) :=
          intervalIntegral.integral_mono_on zero_le_one
            (((continuous_const.sub continuous_id).mul hg''_cont).intervalIntegrable 0 1)
            ((continuous_const.mul ((continuous_const.sub continuous_id).mul
              Real.continuous_exp)).intervalIntegrable 0 1) hpointwise
      _ = M * (Real.exp 1 - 2) := hint_weight
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_three]) hM_nonneg
      _ = M := mul_one M
  linarith

/-- Division-form specialization of `nus_descent_ineq_gen` for `H₁ > 0` and
`‖y - x‖_p ≤ 1 / √H₁` (`\label{lemma:descent-ineq-gen}`). -/
theorem nus_descent_ineq_gen_div {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hH₁ : 0 < H₁)
    {x y : EuclideanSpace ℝ ι} (hxy : lpNorm p (y - x) ≤ 1 / Real.sqrt H₁) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (H₀ + H₁ * f x) * (lpNorm p (y - x)) ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁
  exact nus_descent_ineq_gen hf hnus <|
    (mul_le_mul_of_nonneg_left hxy hsqrt_pos.le).trans_eq (mul_one_div_cancel hsqrt_pos.ne')

/-- Subtracting `optVal f` from a non-negative `C²` function preserves `IsNonnegC2`. -/
theorem isNonnegC2_sub_optVal {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) :
    IsNonnegC2 (fun θ ↦ f θ - optVal f) :=
  isNonnegC2_iff.mpr ⟨hf.contDiff.sub contDiff_const, hf.sub_optVal_nonneg⟩

/-- Subtracting `optVal f` shifts the optimal value to `0`. -/
theorem optVal_sub_optVal {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) :
    optVal (fun θ ↦ f θ - optVal f) = 0 := by
  apply le_antisymm
  · have hbdd := (isNonnegC2_sub_optVal hf).bddBelow_range
    have hall : ∀ θ : EuclideanSpace ℝ ι,
        optVal (fun x ↦ f x - optVal f) + optVal f ≤ f θ := fun θ ↦ by
      have hle : optVal (fun x ↦ f x - optVal f) ≤ f θ - optVal f := by
        rw [optVal_def (fun x ↦ f x - optVal f)]; exact ciInf_le hbdd θ
      linarith
    have hle : optVal (fun x ↦ f x - optVal f) + optVal f ≤ optVal f := by
      conv_rhs => rw [optVal_def f]
      exact le_ciInf hall
    linarith
  · rw [optVal_def]; exact le_ciInf hf.sub_optVal_nonneg

/-- Subtracting `optVal f` maps an `(H₀, H₁)` non-uniformly smooth function to an
`(H₀ + H₁ f*, H₁)` non-uniformly smooth function (`\label{lemma:shift-nus}`). -/
theorem isNUS_sub_optVal {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) :
    IsNUS p q (H₀ + H₁ * optVal f) H₁ (fun θ ↦ f θ - optVal f) := by
  obtain ⟨hpq, hH₀, hH₁, hhess⟩ := isNUS_iff.mp hnus
  refine isNUS_iff.mpr ⟨hpq, add_nonneg hH₀ (mul_nonneg hH₁ hf.optVal_nonneg), hH₁, fun θ ↦ ?_⟩
  rw [hessianOpNorm_def, hessianCLM_sub_const_eq, ← hessianOpNorm_def]
  calc hessianOpNorm p q f θ ≤ H₀ + H₁ * f θ := hhess θ
    _ = (H₀ + H₁ * optVal f) + H₁ * (f θ - optVal f) := by ring

/-- Subtracting `optVal f` preserves `IsNonUniformLojasiewicz`. -/
theorem isNonUniformLojasiewicz_sub_optVal {q : ℝ≥0∞} {τ : ℝ}
    {μ : EuclideanSpace ℝ ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hpl : IsNonUniformLojasiewicz q τ μ f) :
    IsNonUniformLojasiewicz q τ μ (fun θ ↦ f θ - optVal f) := by
  obtain ⟨hτ, hμ, hbound⟩ := isNonUniformLojasiewicz_iff.mp hpl
  refine isNonUniformLojasiewicz_iff.mpr ⟨hτ, hμ, fun θ ↦ ?_⟩
  rw [optVal_sub_optVal hf, sub_zero, gradient_sub_const_eq]; exact hbound θ

/-- Subtracting `optVal f` preserves `IsUniformLojasiewicz`. -/
theorem isUniformLojasiewicz_sub_optVal {q : ℝ≥0∞} {τ μ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hpl : IsUniformLojasiewicz q τ μ f) :
    IsUniformLojasiewicz q τ μ (fun θ ↦ f θ - optVal f) := by
  rw [isUniformLojasiewicz_iff] at hpl ⊢
  obtain ⟨hτ, hμ, hbound⟩ := hpl
  refine ⟨hτ, hμ, fun θ ↦ ?_⟩
  rw [optVal_sub_optVal hf, sub_zero, gradient_sub_const_eq]; exact hbound θ

/-- Combined optimal-value shift reduction (`\label{lemma:shift-nus}`, `Sections/SD.tex`):
`h(θ) = f(θ) - f*` is non-negative `C²` with `optVal h = 0`, identical gradients and Hessians,
and `(H₀ + H₁ f*, H₁)` non-uniform smoothness. -/
theorem nus_shift_optVal {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) :
    IsNonnegC2 (fun θ ↦ f θ - optVal f) ∧
      optVal (fun θ ↦ f θ - optVal f) = 0 ∧
      (∀ θ : EuclideanSpace ℝ ι, gradient (fun x ↦ f x - optVal f) θ = gradient f θ) ∧
      (∀ θ : EuclideanSpace ℝ ι, hessianCLM (fun x ↦ f x - optVal f) θ = hessianCLM f θ) ∧
      IsNUS p q (H₀ + H₁ * optVal f) H₁ (fun θ ↦ f θ - optVal f) :=
  ⟨isNonnegC2_sub_optVal hf, optVal_sub_optVal hf, gradient_sub_const_eq f (optVal f),
    hessianCLM_sub_const_eq f (optVal f), isNUS_sub_optVal hf hnus⟩

end NUSCalculus

end Papers.arxiv_2605_30648
