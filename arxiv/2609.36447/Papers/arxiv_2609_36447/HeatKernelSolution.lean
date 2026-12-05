module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ByoungSeon Choi, M. Y. Choi, "Derivation of
   the General Solution of the Black-Scholes Boundary-Value Problem", arXiv:2609.36447 (v1),
   https://arxiv.org/abs/2609.36447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36447.Basic
public import Papers.arxiv_2609_36447.Hermite

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Generalized Heat Kernel and Integral Solutions to the KFP Equation

This module formalizes the Hermite-perturbed heat kernel `qEta`, its unit mass property, the
integral modes `integralI`, the generalized heat solution `yEta`, and the differentiation under the
integral sign argument of Section 2 and Appendix A of ByoungSeon Choi and M. Y. Choi,
*Derivation of the General Solution of the Black-Scholes Boundary-Value Problem*
(`arXiv:2609.36447v1`). All results are proved under standard Lean axioms.

## Main declarations

- `qEta`: generalized Gaussian–Hermite kernel `q^{\pmb{\eta}}(u; h, v^2 \tau)` (Eq. (10)).
- `integral_qEta_eq_one`: unit total mass `\int_{-\infty}^{\infty} q^{\pmb{\eta}} du = 1`
  (Eq. (12)).
- `qEta_isHeatSolution`: heat PDE satisfied by `qEta` in `(h, \tau)` (Appendix A, Eq. (A.1)).
- `integralI`: `l`-th Hermite heat-kernel integral `I_l(h, \tau)` (Eq. (15)).
- `yEta`: generalized heat-equation integral `y^{\pmb{\eta}}(h, \tau)` (Eq. (9)).
- `integralI_isHeatSolution`, `yEta_isHeatSolution`, `yFund_isHeatSolution`: differentiation
  under the integral sign establishing the Kolmogorov–Fokker–Planck PDE
  (Eq. (13) and Appendix A, Eqs. (A.3)–(A.4)).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2609_36447

/-! ### Generalized Hermite heat kernel `q^{\pmb{\eta}}` -/

/-- Generalized heat kernel `q^{\pmb{\eta}}(u; h, v^2 \tau)` with parameter vector
`\pmb{\eta} = (\eta_1, \dots, \eta_{M+1}) \in \mathbb{R}^{M+1}` (Eq. (10)). -/
noncomputable def qEta (M : ℕ) (η : Fin (M + 1) → ℝ) (v u h τ : ℝ) : ℝ :=
  kernelMode 0 v u h τ + ∑ m : Fin (M + 1), η m * kernelMode (m.1 + 1) v u h τ

/-- Unfolding lemma for `qEta`. -/
theorem qEta_def (M : ℕ) (η : Fin (M + 1) → ℝ) (v u h τ : ℝ) :
    qEta M η v u h τ =
      kernelMode 0 v u h τ + ∑ m : Fin (M + 1), η m * kernelMode (m.1 + 1) v u h τ :=
  rfl

/-- Explicit expansion of `qEta` in terms of `normalPDF` and `He` (Eq. (10)). -/
theorem qEta_eq (M : ℕ) (η : Fin (M + 1) → ℝ) (v u h τ : ℝ) :
    qEta M η v u h τ =
      normalPDF h (v ^ 2 * τ) u +
        ∑ m : Fin (M + 1),
          η m * (1 / (v * Real.sqrt τ) ^ (m.1 + 1)) *
            He (m.1 + 1) ((u - h) / (v * Real.sqrt τ)) * normalPDF h (v ^ 2 * τ) u := by
  rw [qEta_def, kernelMode_zero, normalPDF_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [kernelMode_def]
  ring

/-- Every `kernelMode l` is integrable with respect to `u` for `v > 0` and `τ > 0`. -/
theorem integrable_kernelMode {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) (l : ℕ) (h : ℝ) :
    Integrable (fun u : ℝ ↦ kernelMode l v u h τ) := by
  obtain ⟨C, _, c, hc, hbound⟩ := exists_bound_kernelMode_local hv hτ h l
  have hdom : Integrable (fun u : ℝ ↦ C * ((1 + |u|) ^ l * Real.exp (0 * |u| - c * u ^ 2))) :=
    (integrable_one_add_abs_pow_mul_exp_sub_mul_sq hc l 0).const_mul C
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · simp_rw [kernelMode_def, He_def]
    fun_prop
  · rw [Real.norm_eq_abs]
    have hb := hbound h ⟨by linarith, by linarith⟩ τ ⟨by linarith, by linarith⟩ u
    simpa only [zero_mul, zero_sub, neg_mul, mul_assoc] using hb

/-- The generalized kernel `qEta` integrates to `1` over `ℝ` (Eq. (12)). -/
theorem integral_qEta_eq_one (M : ℕ) (η : Fin (M + 1) → ℝ) {v τ : ℝ}
    (hv : 0 < v) (hτ : 0 < τ) (h : ℝ) :
    ∫ u : ℝ, qEta M η v u h τ = 1 := by
  have hint0 : Integrable (fun u : ℝ ↦ kernelMode 0 v u h τ) :=
    integrable_kernelMode hv hτ 0 h
  have hintm : ∀ m : Fin (M + 1),
      Integrable (fun u : ℝ ↦ η m * kernelMode (m.1 + 1) v u h τ) := fun m ↦
    (integrable_kernelMode hv hτ (m.1 + 1) h).const_mul (η m)
  have hsum_int :
      Integrable (fun u : ℝ ↦ ∑ m : Fin (M + 1), η m * kernelMode (m.1 + 1) v u h τ) ∧
        (∫ u : ℝ, ∑ m : Fin (M + 1), η m * kernelMode (m.1 + 1) v u h τ) =
          ∑ m : Fin (M + 1), ∫ u : ℝ, η m * kernelMode (m.1 + 1) v u h τ := by
    classical
    induction (Finset.univ : Finset (Fin (M + 1))) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hintm a).add ih.1, (integral_add (hintm a) ih.1).trans (by rw [ih.2])⟩
  have hfn :
      (fun u : ℝ ↦ qEta M η v u h τ) =
        fun u : ℝ ↦ kernelMode 0 v u h τ + ∑ m : Fin (M + 1), η m * kernelMode (m.1 + 1) v u h τ :=
    rfl
  rw [hfn, integral_add hint0 hsum_int.1, hsum_int.2]
  simp_rw [integral_const_mul]
  rw [integral_kernelMode_zero hv hτ h]
  have hsum0 : (∑ m : Fin (M + 1), η m * ∫ u : ℝ, kernelMode (m.1 + 1) v u h τ) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_kernelMode_of_pos (Nat.succ_pos m.1) hv hτ h, mul_zero]
  rw [hsum0, add_zero]

/-- For fixed `u`, `qEta` solves the Kolmogorov–Fokker–Planck heat PDE in `(h, τ)`
(Appendix A, Eq. (A.1)). -/
theorem qEta_isHeatSolution (M : ℕ) (η : Fin (M + 1) → ℝ) {v : ℝ} (hv : 0 < v) (u : ℝ) :
    IsHeatSolution v (fun h τ ↦ qEta M η v u h τ) := by
  have hk : ∀ l : ℕ, IsHeatSolution v (fun h τ ↦ kernelMode l v u h τ) := by
    intro l h τ ⟨_, hτ⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hasDerivAt_kernelMode_tau hv hτ l u h).differentiableAt
    · exact (hasDerivAt_kernelMode_h hv hτ l u h).differentiableAt
    · have heq : (deriv fun h' ↦ kernelMode l v u h' τ) =
          fun h' ↦ kernelMode (l + 1) v u h' τ :=
        funext fun h' ↦ (hasDerivAt_kernelMode_h hv hτ l u h').deriv
      rw [heq]
      exact (hasDerivAt_kernelMode_h_two hv hτ l u h).differentiableAt
    · rw [kfpPdeResidual_def, kernelMode_heat_pde hv hτ l u h, sub_self]
  exact (hk 0).add (IsHeatSolution.sum fun m _ ↦ (hk (m.1 + 1)).const_mul (η m))

/-! ### Integral modes `I_l` and generalized heat solution `y^{\pmb{\eta}}` -/

/-- The `l`-th Hermite heat-kernel integral mode `I_l(h, \tau)` (Eq. (15)). -/
noncomputable def integralI (l : ℕ) (r v h τ : ℝ) : ℝ :=
  ∫ u : ℝ, yInit r v u * kernelMode l v u h τ

/-- Unfolding lemma for `integralI`. -/
theorem integralI_def (l : ℕ) (r v h τ : ℝ) :
    integralI l r v h τ = ∫ u : ℝ, yInit r v u * kernelMode l v u h τ :=
  rfl

/-- At `l = 0`, `integralI 0` coincides with the fundamental heat solution `yFund`. -/
theorem integralI_zero_eq_yFund (r v h τ : ℝ) :
    integralI 0 r v h τ = yFund r v h τ := by
  simp only [integralI_def, yFund_def, kernelMode_zero, normalPDF_def]

private lemma aestronglyMeasurable_yInit_mul_kernelMode (l : ℕ) (r v h τ : ℝ) :
    AEStronglyMeasurable (fun u : ℝ ↦ yInit r v u * kernelMode l v u h τ) := by
  have hm : Measurable (fun u : ℝ ↦ yInit r v u * kernelMode l v u h τ) := by
    simp_rw [yInit_def, kernelMode_def, He_def, posPart_def]
    fun_prop
  exact hm.aestronglyMeasurable

private lemma abs_yInit_mul_kernelMode_le (l : ℕ) (r v u h τ : ℝ) :
    |yInit r v u * kernelMode l v u h τ| ≤
      Real.exp (|(kParam r v + 1) / 2| * |u|) * |kernelMode l v u h τ| := by
  rw [abs_mul]
  gcongr
  refine (yInit_abs_le r v u).trans ?_
  rw [Real.exp_le_exp, ← abs_mul]
  exact le_abs_self _

/-- For `v > 0` and `τ > 0`, `u ↦ yInit r v u * kernelMode l v u h τ` is integrable on `ℝ`. -/
theorem integrable_yInit_mul_kernelMode {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (l : ℕ) (r h : ℝ) :
    Integrable (fun u : ℝ ↦ yInit r v u * kernelMode l v u h τ) := by
  let M : ℝ := |(kParam r v + 1) / 2|
  obtain ⟨C, hC, c, hc, hbound⟩ := exists_bound_kernelMode_local hv hτ h l
  have hdom : Integrable (fun u : ℝ ↦ C * ((1 + |u|) ^ l * Real.exp (M * |u| - c * u ^ 2))) :=
    (integrable_one_add_abs_pow_mul_exp_sub_mul_sq hc l M).const_mul C
  refine hdom.mono' (aestronglyMeasurable_yInit_mul_kernelMode l r v h τ)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  have hb := hbound h ⟨by linarith, by linarith⟩ τ ⟨by linarith, by linarith⟩ u
  calc
    |yInit r v u * kernelMode l v u h τ|
        ≤ Real.exp (M * |u|) * |kernelMode l v u h τ| := abs_yInit_mul_kernelMode_le l r v u h τ
    _ ≤ Real.exp (M * |u|) * (C * (1 + |u|) ^ l * Real.exp (-c * u ^ 2)) := by gcongr
    _ = C * ((1 + |u|) ^ l * Real.exp (M * |u| - c * u ^ 2)) := by
          dsimp [M]
          rw [sub_eq_add_neg, Real.exp_add, neg_mul]
          ring

/-- Generalized heat-equation integral solution `y^{\pmb{\eta}}(h, \tau)` (Eq. (9)). -/
noncomputable def yEta (M : ℕ) (η : Fin (M + 1) → ℝ) (r v h τ : ℝ) : ℝ :=
  ∫ u : ℝ, yInit r v u * qEta M η v u h τ

/-- Unfolding lemma for `yEta`. -/
theorem yEta_def (M : ℕ) (η : Fin (M + 1) → ℝ) (r v h τ : ℝ) :
    yEta M η r v h τ = ∫ u : ℝ, yInit r v u * qEta M η v u h τ :=
  rfl

/-- Decomposition of `yEta` into `I_0 + \sum_{l=1}^{M+1} \eta_l I_l` (Eq. (14)). -/
theorem yEta_eq_sum (M : ℕ) (η : Fin (M + 1) → ℝ) {v τ : ℝ}
    (hv : 0 < v) (hτ : 0 < τ) (r h : ℝ) :
    yEta M η r v h τ =
      integralI 0 r v h τ + ∑ m : Fin (M + 1), η m * integralI (m.1 + 1) r v h τ := by
  have hint0 : Integrable (fun u : ℝ ↦ yInit r v u * kernelMode 0 v u h τ) :=
    integrable_yInit_mul_kernelMode hv hτ 0 r h
  have hintm : ∀ m : Fin (M + 1),
      Integrable (fun u : ℝ ↦ η m * (yInit r v u * kernelMode (m.1 + 1) v u h τ)) := fun m ↦
    (integrable_yInit_mul_kernelMode hv hτ (m.1 + 1) r h).const_mul (η m)
  have hsum_int :
      Integrable (fun u : ℝ ↦
        ∑ m : Fin (M + 1), η m * (yInit r v u * kernelMode (m.1 + 1) v u h τ)) ∧
        (∫ u : ℝ, ∑ m : Fin (M + 1), η m * (yInit r v u * kernelMode (m.1 + 1) v u h τ)) =
          ∑ m : Fin (M + 1), ∫ u : ℝ, η m * (yInit r v u * kernelMode (m.1 + 1) v u h τ) := by
    classical
    induction (Finset.univ : Finset (Fin (M + 1))) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hintm a).add ih.1, (integral_add (hintm a) ih.1).trans (by rw [ih.2])⟩
  have hfn :
      (fun u : ℝ ↦ yInit r v u * qEta M η v u h τ) =
        fun u : ℝ ↦ yInit r v u * kernelMode 0 v u h τ +
          ∑ m : Fin (M + 1), η m * (yInit r v u * kernelMode (m.1 + 1) v u h τ) := by
    ext u
    simp only [qEta_def, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [yEta_def, hfn, integral_add hint0 hsum_int.1, hsum_int.2]
  simp_rw [integral_const_mul]
  rfl

/-! ### Appendix A: Differentiation under the integral sign and KFP PDE -/

/-- First spatial derivative of `integralI l` with respect to `h` equals `integralI (l + 1)`
(Appendix A, Eq. (A.3)). -/
theorem hasDerivAt_integralI_h {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (l : ℕ) (r h₀ : ℝ) :
    HasDerivAt (fun h ↦ integralI l r v h τ) (integralI (l + 1) r v h₀ τ) h₀ := by
  let M : ℝ := |(kParam r v + 1) / 2|
  obtain ⟨C, hC, c, hc, hbound⟩ := exists_bound_kernelMode_local hv hτ h₀ (l + 1)
  let bound : ℝ → ℝ := fun u ↦ C * ((1 + |u|) ^ (l + 1) * Real.exp (M * |u| - c * u ^ 2))
  have hdom : Integrable bound :=
    (integrable_one_add_abs_pow_mul_exp_sub_mul_sq hc (l + 1) M).const_mul C
  have hs : Ioo (h₀ - 1) (h₀ + 1) ∈ 𝓝 h₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun h u ↦ yInit r v u * kernelMode l v u h τ)
    (F' := fun h u ↦ yInit r v u * kernelMode (l + 1) v u h τ)
    (bound := bound) hs
    (Filter.Eventually.of_forall fun h ↦ aestronglyMeasurable_yInit_mul_kernelMode l r v h τ)
    (integrable_yInit_mul_kernelMode hv hτ l r h₀)
    (aestronglyMeasurable_yInit_mul_kernelMode (l + 1) r v h₀ τ)
    (Filter.Eventually.of_forall fun u h hh ↦ ?_)
    hdom
    (Filter.Eventually.of_forall fun u h _ ↦
      (hasDerivAt_kernelMode_h hv hτ l u h).const_mul (yInit r v u))
  · exact hres.2
  · rw [Real.norm_eq_abs]
    have hb := hbound h hh τ ⟨by linarith, by linarith⟩ u
    calc
      |yInit r v u * kernelMode (l + 1) v u h τ|
          ≤ Real.exp (M * |u|) * |kernelMode (l + 1) v u h τ| :=
            abs_yInit_mul_kernelMode_le (l + 1) r v u h τ
      _ ≤ Real.exp (M * |u|) * (C * (1 + |u|) ^ (l + 1) * Real.exp (-c * u ^ 2)) := by gcongr
      _ = bound u := by
            dsimp [bound, M]
            rw [sub_eq_add_neg, Real.exp_add, neg_mul]
            ring

/-- Second spatial derivative of `integralI l` with respect to `h` equals `integralI (l + 2)`
(Appendix A, Eq. (A.3)). -/
theorem hasDerivAt_integralI_h_two {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (l : ℕ) (r h₀ : ℝ) :
    HasDerivAt (deriv fun h ↦ integralI l r v h τ) (integralI (l + 2) r v h₀ τ) h₀ := by
  have heq : (deriv fun h ↦ integralI l r v h τ) = fun h ↦ integralI (l + 1) r v h τ :=
    funext fun h ↦ (hasDerivAt_integralI_h hv hτ l r h).deriv
  rw [heq]
  exact hasDerivAt_integralI_h hv hτ (l + 1) r h₀

/-- Time derivative of `integralI l` with respect to `τ` equals
`(1 / 2) * v ^ 2 * integralI (l + 2)` (Appendix A, Eq. (A.3)). -/
theorem hasDerivAt_integralI_tau {v τ₀ : ℝ} (hv : 0 < v) (hτ₀ : 0 < τ₀)
    (l : ℕ) (r h : ℝ) :
    HasDerivAt (fun τ ↦ integralI l r v h τ)
      (1 / 2 * v ^ 2 * integralI (l + 2) r v h τ₀) τ₀ := by
  let M : ℝ := |(kParam r v + 1) / 2|
  obtain ⟨C, hC, c, hc, hbound⟩ := exists_bound_kernelMode_local hv hτ₀ h (l + 2)
  let bound : ℝ → ℝ :=
    fun u ↦ (1 / 2 * v ^ 2 * C) * ((1 + |u|) ^ (l + 2) * Real.exp (M * |u| - c * u ^ 2))
  have hdom : Integrable bound :=
    (integrable_one_add_abs_pow_mul_exp_sub_mul_sq hc (l + 2) M).const_mul (1 / 2 * v ^ 2 * C)
  have hs : Ioo (τ₀ / 2) (2 * τ₀) ∈ 𝓝 τ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ u ↦ yInit r v u * kernelMode l v u h τ)
    (F' := fun τ u ↦ yInit r v u * (1 / 2 * v ^ 2 * kernelMode (l + 2) v u h τ))
    (bound := bound) hs
    (Filter.Eventually.of_forall fun τ ↦ aestronglyMeasurable_yInit_mul_kernelMode l r v h τ)
    (integrable_yInit_mul_kernelMode hv hτ₀ l r h)
    ((aestronglyMeasurable_yInit_mul_kernelMode (l + 2) r v h τ₀).const_mul (1 / 2 * v ^ 2) |>.congr
      (Filter.Eventually.of_forall fun u ↦ by ring))
    (Filter.Eventually.of_forall fun u τ hτ ↦ ?_)
    hdom
    (Filter.Eventually.of_forall fun u τ hτ ↦ ?_)
  · refine hres.2.congr_deriv ?_
    have hmul :
        (fun u : ℝ ↦ yInit r v u * (1 / 2 * v ^ 2 * kernelMode (l + 2) v u h τ₀)) =
          fun u : ℝ ↦ (1 / 2 * v ^ 2) * (yInit r v u * kernelMode (l + 2) v u h τ₀) := by
      ext u
      ring
    rw [hmul, integral_const_mul, integralI_def]
  · rw [Real.norm_eq_abs]
    have hb := hbound h ⟨by linarith, by linarith⟩ τ hτ u
    have hfac :
        |yInit r v u * (1 / 2 * v ^ 2 * kernelMode (l + 2) v u h τ)| =
          (1 / 2 * v ^ 2) * |yInit r v u * kernelMode (l + 2) v u h τ| := by
      rw [show yInit r v u * (1 / 2 * v ^ 2 * kernelMode (l + 2) v u h τ) =
        (1 / 2 * v ^ 2) * (yInit r v u * kernelMode (l + 2) v u h τ) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 1 / 2 * v ^ 2)]
    rw [hfac]
    calc
      (1 / 2 * v ^ 2) * |yInit r v u * kernelMode (l + 2) v u h τ|
          ≤ (1 / 2 * v ^ 2) * (Real.exp (M * |u|) * |kernelMode (l + 2) v u h τ|) := by
            gcongr
            exact abs_yInit_mul_kernelMode_le (l + 2) r v u h τ
      _ ≤ (1 / 2 * v ^ 2) * (Real.exp (M * |u|) *
            (C * (1 + |u|) ^ (l + 2) * Real.exp (-c * u ^ 2))) := by gcongr
      _ = bound u := by
            dsimp [bound, M]
            rw [sub_eq_add_neg, Real.exp_add, neg_mul]
            ring
  · have hτpos : 0 < τ := lt_trans (by positivity) hτ.1
    exact (hasDerivAt_kernelMode_tau hv hτpos l u h).const_mul (yInit r v u)

/-- Every integral mode `integralI l r v` solves the Kolmogorov–Fokker–Planck (heat) PDE on
`ℝ × (0, ∞)` (Section 2, Eq. (15)). -/
theorem integralI_isHeatSolution {v : ℝ} (hv : 0 < v) (l : ℕ) (r : ℝ) :
    IsHeatSolution v (integralI l r v) := by
  intro h τ ⟨_, hτ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hasDerivAt_integralI_tau hv hτ l r h).differentiableAt
  · exact (hasDerivAt_integralI_h hv hτ l r h).differentiableAt
  · exact (hasDerivAt_integralI_h_two hv hτ l r h).differentiableAt
  · rw [kfpPdeResidual_def, (hasDerivAt_integralI_tau hv hτ l r h).deriv,
      (hasDerivAt_integralI_h_two hv hτ l r h).deriv, sub_self]

/-- The generalized integral `y^{\pmb{\eta}}` solves the Kolmogorov–Fokker–Planck (heat) PDE on
`ℝ × (0, ∞)` for every `M` and `\pmb{\eta}` (Eq. (13) and Appendix A, Eq. (A.4)). -/
theorem yEta_isHeatSolution (M : ℕ) (η : Fin (M + 1) → ℝ) {v : ℝ} (hv : 0 < v) (r : ℝ) :
    IsHeatSolution v (yEta M η r v) := by
  intro h τ ⟨_, hτ⟩
  have hsum_fn :
      ∀ h' : ℝ, yEta M η r v h' τ =
        integralI 0 r v h' τ + ∑ m : Fin (M + 1), η m * integralI (m.1 + 1) r v h' τ :=
    fun h' ↦ yEta_eq_sum M η hv hτ r h'
  have hd_h :
      HasDerivAt (fun h' ↦ yEta M η r v h' τ)
        (integralI 1 r v h τ + ∑ m : Fin (M + 1), η m * integralI (m.1 + 2) r v h τ) h := by
    have h1 := (hasDerivAt_integralI_h hv hτ 0 r h).add
      (HasDerivAt.sum (u := Finset.univ) fun m _ ↦
        (hasDerivAt_integralI_h hv hτ (m.1 + 1) r h).const_mul (η m))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h' ↦ ?_)
    simp only [Pi.add_apply, Finset.sum_apply]
    exact hsum_fn h'
  have hd_hh :
      HasDerivAt (deriv fun h' ↦ yEta M η r v h' τ)
        (integralI 2 r v h τ + ∑ m : Fin (M + 1), η m * integralI (m.1 + 3) r v h τ) h := by
    have heq : (deriv fun h' ↦ yEta M η r v h' τ) =
        fun h' ↦ integralI 1 r v h' τ + ∑ m : Fin (M + 1), η m * integralI (m.1 + 2) r v h' τ := by
      ext h'
      have h1 := (hasDerivAt_integralI_h hv hτ 0 r h').add
        (HasDerivAt.sum (u := Finset.univ) fun m _ ↦
          (hasDerivAt_integralI_h hv hτ (m.1 + 1) r h').const_mul (η m))
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h'' ↦ by
        simp only [Pi.add_apply, Finset.sum_apply]
        exact hsum_fn h'')).deriv
    rw [heq]
    have h2 := (hasDerivAt_integralI_h hv hτ 1 r h).add
      (HasDerivAt.sum (u := Finset.univ) fun m _ ↦
        (hasDerivAt_integralI_h hv hτ (m.1 + 2) r h).const_mul (η m))
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h' ↦ ?_)
    simp only [Pi.add_apply, Finset.sum_apply]
  have hd_tau :
      HasDerivAt (fun τ' ↦ yEta M η r v h τ')
        (1 / 2 * v ^ 2 *
          (integralI 2 r v h τ + ∑ m : Fin (M + 1), η m * integralI (m.1 + 3) r v h τ)) τ := by
    have ht1 := (hasDerivAt_integralI_tau hv hτ 0 r h).add
      (HasDerivAt.sum (u := Finset.univ) fun m _ ↦
        (hasDerivAt_integralI_tau hv hτ (m.1 + 1) r h).const_mul (η m))
    refine (ht1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioi.mem_nhds hτ] with τ' hτ'
      simp only [Pi.add_apply, Finset.sum_apply]
      exact yEta_eq_sum M η hv hτ' r h
    · simp only [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
  refine ⟨hd_tau.differentiableAt, hd_h.differentiableAt, hd_hh.differentiableAt, ?_⟩
  rw [kfpPdeResidual_def, hd_tau.deriv, hd_hh.deriv, sub_self]

/-- The fundamental heat solution `yFund r v` solves the Kolmogorov–Fokker–Planck (heat) PDE on
`ℝ × (0, ∞)`. -/
theorem yFund_isHeatSolution {v : ℝ} (hv : 0 < v) (r : ℝ) :
    IsHeatSolution v (yFund r v) := by
  have heq : yFund r v = integralI 0 r v := by
    ext h τ
    exact (integralI_zero_eq_yFund r v h τ).symm
  rw [heq]
  exact integralI_isHeatSolution hv 0 r

end Papers.arxiv_2609_36447
