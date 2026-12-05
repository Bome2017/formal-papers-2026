module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, John Harlim, Senwei Liang,
   "Learning Closure of Dynamical Systems with Kernel Ridge Regression", arXiv:2610.02564,
   https://arxiv.org/abs/2610.02564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02564.ClosureErrorTheory

import PaperLib.NumericalAnalysis.Approximation.Lagrange
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.ODE.Gronwall

/-!
# Concrete Non-Vacuity Witness for the Closure Rollout Error Bound

This module provides a concrete non-vacuity witness invoking
`Papers.arxiv_2610_02564.closure_rollout_error_bound` on the coupled Lipschitz linear ODE
$x'(t) = -2x(t) + y(t)$, $y'(t) = -y(t)$ with degree-1 endpoint Lagrange interpolation
(`Lagrange.nodalProjector`), explicit Euler time stepping, and a 1-center RBF closure predictor
on `EuclideanSpace ℝ (Fin 2)` over `N_T = 4`, `Δt = 1 / 4`.

## Main declarations

* `Papers.arxiv_2610_02564.witnessF`, `witnessG`, `witnessXSol`, `witnessYSol`, `witnessI`,
  `witnessPhiX`, `witnessPhiTildeY`, `witnessYHist`, `witness_closure_rollout_error_bound`.

## Source correspondence

* `02_sections.tex` (`thm1`), `03_appendix.tex`
  (Appendix "Proof of Theorem").

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set intervalIntegral
open scoped Nat NNReal Topology

namespace Papers.arxiv_2610_02564

/-! ### Concrete non-vacuity witness on a coupled Lipschitz ODE -/

section NonVacuityWitness

private lemma step_interval_lt (n : ℕ) {Δt : ℝ} (hΔt : 0 < Δt) :
    (n : ℝ) * Δt < ((n + 1 : ℕ) : ℝ) * Δt :=
  mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self n) hΔt

private lemma step_interval_le_witness (n : ℕ) {Δt : ℝ} (hΔt : 0 < Δt) :
    (n : ℝ) * Δt ≤ ((n + 1 : ℕ) : ℝ) * Δt :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt.le

private def endpointNodes (a b : ℝ) : Fin 2 → ℝ := ![a, b]

private lemma endpointNodes_mem {a b : ℝ} (hab : a ≤ b) (j : Fin 2) :
    endpointNodes a b j ∈ Icc a b := by
  fin_cases j <;> simp [endpointNodes, hab]

private lemma endpointNodes_inj {a b : ℝ} (hab : a < b) :
    Function.Injective (endpointNodes a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [endpointNodes] at hij ⊢ <;> linarith

private lemma endpoint_basis_zero {a b : ℝ} (hab : a < b) (t : ℝ) :
    (Lagrange.basis Finset.univ (endpointNodes a b) 0).eval t = (b - t) / (b - a) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Lagrange.basis_pair_left (by decide : (0 : Fin 2) ≠ 1), Lagrange.basisDivisor]
  simp only [endpointNodes, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab.ne
  field_simp; ring

private lemma endpoint_basis_one {a b : ℝ} (hab : a < b) (t : ℝ) :
    (Lagrange.basis Finset.univ (endpointNodes a b) 1).eval t = (t - a) / (b - a) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Lagrange.basis_pair_right (by decide : (0 : Fin 2) ≠ 1), Lagrange.basisDivisor]
  simp only [endpointNodes, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  field_simp

private lemma lebesgueConstant_Icc_endpoints_general {a b : ℝ} (hab : a < b) :
    Lagrange.lebesgueConstant a b (endpointNodes a b) = 1 := by
  have hinj := endpointNodes_inj hab
  refine le_antisymm ?_ (Lagrange.one_le_lebesgueConstant (endpointNodes_mem hab.le) hinj)
  rw [Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun t ↦ ?_
  have h0 : 0 ≤ (Lagrange.basis Finset.univ (endpointNodes a b) 0).eval t.1 := by
    rw [endpoint_basis_zero hab]; exact div_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 hab.le)
  have h1 : 0 ≤ (Lagrange.basis Finset.univ (endpointNodes a b) 1).eval t.1 := by
    rw [endpoint_basis_one hab]; exact div_nonneg (sub_nonneg.2 t.2.1) (sub_nonneg.2 hab.le)
  have hsum : ∑ j : Fin 2, (Lagrange.basis Finset.univ (endpointNodes a b) j).eval t.1 = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hinj.injOn Finset.univ_nonempty,
      Polynomial.eval_one]
  rw [Lagrange.lebesgueFunction_apply, Real.norm_eq_abs]
  have habs : ∑ j : Fin 2, |(Lagrange.basis Finset.univ (endpointNodes a b) j).eval t.1| = 1 := by
    calc ∑ j : Fin 2, |(Lagrange.basis Finset.univ (endpointNodes a b) j).eval t.1|
        = ∑ j : Fin 2, (Lagrange.basis Finset.univ (endpointNodes a b) j).eval t.1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            fin_cases j <;> simp [abs_of_nonneg, h0, h1]
      _ = 1 := hsum
  rw [habs, abs_one]

private noncomputable def endpointAffine (a b : ℝ) (u : Fin 2 → ℝ) : C(Icc a b, ℝ) :=
  ⟨fun t ↦ u 0 * ((b - t.1) / (b - a)) + u 1 * ((t.1 - a) / (b - a)), by fun_prop⟩

private noncomputable def endpointInterp (a b : ℝ) (hab : a < b) (u : Fin 2 → ℝ) :
    C(Icc a b, ℝ) :=
  Lagrange.nodalProjector a b (endpointNodes a b) (endpointNodes_mem hab.le) (endpointAffine a b u)

private lemma endpointInterp_apply {a b : ℝ} (hab : a < b) (u : Fin 2 → ℝ) (t : Icc a b) :
    endpointInterp a b hab u t =
      u 0 * ((b - t.1) / (b - a)) + u 1 * ((t.1 - a) / (b - a)) := by
  rw [endpointInterp, Lagrange.nodalProjector_apply, Fin.sum_univ_two,
    endpoint_basis_zero hab, endpoint_basis_one hab]
  simp only [endpointAffine, ContinuousMap.coe_mk, endpointNodes, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  field_simp; ring

private lemma endpointInterp_norm_sub_le {a b : ℝ} (hab : a < b) (u v : Fin 2 → ℝ)
    (t : Icc a b) :
    ‖endpointInterp a b hab u t - endpointInterp a b hab v t‖ ≤ 1 * ‖u - v‖ := by
  have hinj := endpointNodes_inj hab
  have hnorm_proj :
      ‖Lagrange.nodalProjector a b (endpointNodes a b) (endpointNodes_mem hab.le)‖ = 1 := by
    rw [Lagrange.norm_nodalProjector_eq_lebesgueConstant (endpointNodes_mem hab.le) hinj,
      lebesgueConstant_Icc_endpoints_general hab]
  have hdiff_aff : endpointAffine a b u - endpointAffine a b v = endpointAffine a b (u - v) := by
    ext s; simp [endpointAffine]; ring
  have haff_le : ‖endpointAffine a b (u - v)‖ ≤ ‖u - v‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s ↦ ?_
    have hw0 : 0 ≤ (b - s.1) / (b - a) := div_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 hab.le)
    have hw1 : 0 ≤ (s.1 - a) / (b - a) := div_nonneg (sub_nonneg.2 s.2.1) (sub_nonneg.2 hab.le)
    have hsum : (b - s.1) / (b - a) + (s.1 - a) / (b - a) = 1 := by
      have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'; field_simp; ring
    have h0 : |(u - v) 0| ≤ ‖u - v‖ := norm_le_pi_norm (u - v) 0
    have h1 : |(u - v) 1| ≤ ‖u - v‖ := norm_le_pi_norm (u - v) 1
    calc ‖endpointAffine a b (u - v) s‖
        = |(u - v) 0 * ((b - s.1) / (b - a)) + (u - v) 1 * ((s.1 - a) / (b - a))| := rfl
      _ ≤ |(u - v) 0 * ((b - s.1) / (b - a))| + |(u - v) 1 * ((s.1 - a) / (b - a))| :=
            abs_add_le _ _
      _ = |(u - v) 0| * ((b - s.1) / (b - a)) + |(u - v) 1| * ((s.1 - a) / (b - a)) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1]
      _ ≤ ‖u - v‖ * ((b - s.1) / (b - a)) + ‖u - v‖ * ((s.1 - a) / (b - a)) := by gcongr
      _ = ‖u - v‖ := by rw [← mul_add, hsum, mul_one]
  calc ‖endpointInterp a b hab u t - endpointInterp a b hab v t‖
      = ‖(Lagrange.nodalProjector a b (endpointNodes a b) (endpointNodes_mem hab.le)
          (endpointAffine a b (u - v))) t‖ := by
          simp only [endpointInterp, ← ContinuousMap.sub_apply, ← map_sub, hdiff_aff]
    _ ≤ ‖Lagrange.nodalProjector a b (endpointNodes a b) (endpointNodes_mem hab.le)
          (endpointAffine a b (u - v))‖ := ContinuousMap.norm_coe_le_norm _ t
    _ ≤ ‖Lagrange.nodalProjector a b (endpointNodes a b) (endpointNodes_mem hab.le)‖ *
          ‖endpointAffine a b (u - v)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖u - v‖ := by rw [hnorm_proj]; exact mul_le_mul_of_nonneg_left haff_le zero_le_one

private lemma linear_interp_error_le {phi dphi ddphi : ℝ → ℝ} {a b M₂ : ℝ} (hab : a < b)
    (hM₂_nonneg : 0 ≤ M₂)
    (hphi' : ∀ s, HasDerivAt phi (dphi s) s) (hphi'' : ∀ s, HasDerivAt dphi (ddphi s) s)
    (hM₂ : ∀ s ∈ Ioo a b, |ddphi s| ≤ M₂) (t : Icc a b) :
    ‖endpointInterp a b hab (fun j ↦ phi (endpointNodes a b j)) t - phi t.1‖ ≤
      M₂ / 8 * (b - a) ^ 2 := by
  rw [endpointInterp_apply hab]
  simp only [endpointNodes, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  let L : ℝ → ℝ := fun s ↦ phi a * ((b - s) / (b - a)) + phi b * ((s - a) / (b - a))
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  rcases eq_or_lt_of_le t.2.1 with hta | hta
  · have hL : L t.1 = phi t.1 := by dsimp [L]; rw [← hta]; field_simp; ring
    change |L t.1 - phi t.1| ≤ _; rw [hL, sub_self, abs_zero]; positivity
  rcases eq_or_lt_of_le t.2.2 with htb | htb
  · have hL : L t.1 = phi t.1 := by dsimp [L]; rw [htb]; field_simp; ring
    change |L t.1 - phi t.1| ≤ _; rw [hL, sub_self, abs_zero]; positivity
  let c : ℝ := (phi t.1 - L t.1) / ((t.1 - a) * (t.1 - b))
  let ψ : ℝ → ℝ := fun s ↦ phi s - L s - c * ((s - a) * (s - b))
  let ψ' : ℝ → ℝ := fun s ↦ dphi s - (phi b - phi a) / (b - a) - c * ((s - a) + (s - b))
  have hL_deriv : ∀ s, HasDerivAt L ((phi b - phi a) / (b - a)) s := fun s ↦ by
    have h1 : HasDerivAt (fun s ↦ phi a * ((b - s) / (b - a))) (-phi a / (b - a)) s := by
      have h0 : HasDerivAt (fun s ↦ (b - s) / (b - a)) (-1 / (b - a)) s := by
        simpa using ((hasDerivAt_const s b).sub (hasDerivAt_id s)).div_const (b - a)
      convert h0.const_mul (phi a) using 1; ring
    have h2 : HasDerivAt (fun s ↦ phi b * ((s - a) / (b - a))) (phi b / (b - a)) s := by
      have h0 : HasDerivAt (fun s ↦ (s - a) / (b - a)) (1 / (b - a)) s := by
        simpa using ((hasDerivAt_id s).sub_const a).div_const (b - a)
      convert h0.const_mul (phi b) using 1; ring
    convert h1.add h2 using 1; ring
  have hψ_deriv : ∀ s, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have hq : HasDerivAt (fun s ↦ c * ((s - a) * (s - b))) (c * ((s - a) + (s - b))) s := by
      have hprod := ((hasDerivAt_id' s).sub_const a).mul ((hasDerivAt_id' s).sub_const b)
      exact (hprod.const_mul c).congr_deriv (by ring)
    exact ((hphi' s).sub (hL_deriv s)).sub hq
  have hψ'_deriv : ∀ s, HasDerivAt ψ' (ddphi s - 2 * c) s := fun s ↦ by
    have hq' : HasDerivAt (fun s ↦ c * ((s - a) + (s - b))) (2 * c) s := by
      have hs1 := ((hasDerivAt_id' s).sub_const a).add ((hasDerivAt_id' s).sub_const b)
      exact (hs1.const_mul c).congr_deriv (by ring)
    exact ((hphi'' s).sub_const _).sub hq'
  have hψa : ψ a = 0 := by dsimp [ψ, L]; field_simp; ring
  have hψb : ψ b = 0 := by dsimp [ψ, L]; field_simp; ring
  have hψt : ψ t.1 = 0 := by
    dsimp [ψ, c]
    have hne : (t.1 - a) * (t.1 - b) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 hta.ne') (sub_ne_zero.2 htb.ne)
    rw [div_mul_cancel₀ _ hne]; ring
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.2 fun s ↦ (hψ_deriv s).continuousAt
  have hψ'_cont : Continuous ψ' := continuous_iff_continuousAt.2 fun s ↦ (hψ'_deriv s).continuousAt
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := exists_hasDerivAt_eq_zero hta hψ_cont.continuousOn
    (hψa.trans hψt.symm) (fun s _ ↦ hψ_deriv s)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := exists_hasDerivAt_eq_zero htb hψ_cont.continuousOn
    (hψt.trans hψb.symm) (fun s _ ↦ hψ_deriv s)
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_zero (hξ₁_mem.2.trans hξ₂_mem.1)
    hψ'_cont.continuousOn (hξ₁.trans hξ₂.symm) (fun s _ ↦ hψ'_deriv s)
  have hξ_ab : ξ ∈ Ioo a b := ⟨hξ₁_mem.1.trans hξ_mem.1, hξ_mem.2.trans hξ₂_mem.2⟩
  have hc_eq : c = ddphi ξ / 2 := by linarith
  have hquad : (t.1 - a) * (b - t.1) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((t.1 - a) - (b - t.1))]
  have hdiff_eq : L t.1 - phi t.1 = c * ((t.1 - a) * (b - t.1)) := by
    dsimp [c]
    have hne : (t.1 - a) * (t.1 - b) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 hta.ne') (sub_ne_zero.2 htb.ne)
    rw [div_mul_eq_mul_div, eq_div_iff hne]; ring
  change |L t.1 - phi t.1| ≤ M₂ / 8 * (b - a) ^ 2
  rw [hdiff_eq, abs_mul, abs_of_pos (mul_pos (sub_pos.2 hta) (sub_pos.2 htb)), hc_eq, abs_div,
    abs_two]
  calc |ddphi ξ| / 2 * ((t.1 - a) * (b - t.1))
      ≤ M₂ / 2 * ((b - a) ^ 2 / 4) := by gcongr; exact hM₂ ξ hξ_ab
    _ = M₂ / 8 * (b - a) ^ 2 := by ring

private lemma explicitEuler_localError_le
    {E_x E_y : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x] [CompleteSpace E_x]
    [NormedAddCommGroup E_y]
    {f : E_x → E_y → E_x} {L_x L_y Δt M_f M_y' : ℝ}
    (hΔt : 0 < Δt) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y) (hMf : 0 ≤ M_f)
    (hf_lip : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ ≤ L_x * ‖x₁ - x₂‖ + L_y * ‖y₁ - y₂‖)
    (n : ℕ) (x_init : E_x) (y_curve : C(Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), E_y))
    (hf_bdd : ∀ s : Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), ‖f x_init (y_curve s)‖ ≤ M_f)
    (hy_lip : ∀ s : Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      ‖y_curve s - y_curve ⟨(n : ℝ) * Δt, left_mem_Icc.2 (step_interval_le_witness n hΔt)⟩‖ ≤
        M_y' * (s.1 - (n : ℝ) * Δt)) :
    ‖(x_init + Δt • f x_init
        (y_curve ⟨(n : ℝ) * Δt, left_mem_Icc.2 (step_interval_le_witness n hΔt)⟩)) -
        localExactSol hLx hf_lip hΔt n x_init y_curve (((n + 1 : ℕ) : ℝ) * Δt)‖ ≤
      (L_x * M_f * Real.exp (L_x * Δt) + L_y * M_y') / 2 * Δt ^ 2 := by
  let a := (n : ℝ) * Δt; let b := ((n + 1 : ℕ) : ℝ) * Δt
  have hab : a ≤ b := step_interval_le_witness n hΔt
  have hba : b - a = Δt := by dsimp [a, b]; push_cast; ring
  let xTilde := localExactSol hLx hf_lip hΔt n x_init y_curve
  let y0 := y_curve ⟨a, left_mem_Icc.2 hab⟩
  have hxTilde_cont : Continuous xTilde := localExactSol_continuous hLx hf_lip hΔt n x_init y_curve
  have hxTilde_diff_bound : ∀ s ∈ Icc a b, ‖xTilde s - x_init‖ ≤
      M_f * Real.exp (L_x * Δt) * (s - a) := by
    intro s hs; let c := M_f * (s - a)
    have hsub_s : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have hgron_hyp : ∀ u ∈ Icc a s, ‖xTilde u - x_init‖ ≤
        c + L_x * ∫ r in a..u, ‖xTilde r - x_init‖ := by
      intro u hu
      have hu_int := localExactSol_eq_integral hLx hf_lip hΔt n x_init y_curve (hsub_s hu)
      have hdiff_eq : xTilde u - x_init =
          ∫ r in a..u, f (xTilde r) (IccExtend hab y_curve r) := by
        dsimp [xTilde, a]; rw [hu_int, add_sub_cancel_left]
      have hnorm_le : ‖xTilde u - x_init‖ ≤ ∫ r in a..u, (L_x * ‖xTilde r - x_init‖ + M_f) := by
        rw [hdiff_eq]
        refine intervalIntegral.norm_integral_le_of_norm_le hu.1
          (Eventually.of_forall fun r hr ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
        have hr_ab : r ∈ Icc a b := ⟨hr.1.le, hr.2.trans (hu.2.trans hs.2)⟩
        rw [IccExtend_of_mem hab y_curve hr_ab]
        calc ‖f (xTilde r) (y_curve ⟨r, hr_ab⟩)‖
            ≤ ‖f (xTilde r) (y_curve ⟨r, hr_ab⟩) - f x_init (y_curve ⟨r, hr_ab⟩)‖ +
                ‖f x_init (y_curve ⟨r, hr_ab⟩)‖ := norm_le_norm_sub_add _ _
          _ ≤ L_x * ‖xTilde r - x_init‖ + M_f := by
              have hlip := hf_lip (xTilde r) x_init (y_curve ⟨r, hr_ab⟩) (y_curve ⟨r, hr_ab⟩)
              simp only [sub_self, norm_zero, mul_zero, add_zero] at hlip
              exact add_le_add hlip (hf_bdd ⟨r, hr_ab⟩)
      have hint_norm : IntervalIntegrable (fun r ↦ ‖xTilde r - x_init‖) volume a u :=
        (hxTilde_cont.sub continuous_const).norm.intervalIntegrable a u
      have hsplit : ∫ r in a..u, (L_x * ‖xTilde r - x_init‖ + M_f) =
          L_x * (∫ r in a..u, ‖xTilde r - x_init‖) + (u - a) * M_f := by
        rw [intervalIntegral.integral_add (hint_norm.const_mul L_x) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have hua : u - a ≤ s - a := sub_le_sub_right hu.2 a
      calc ‖xTilde u - x_init‖
          ≤ L_x * (∫ r in a..u, ‖xTilde r - x_init‖) + (u - a) * M_f := by rwa [← hsplit]
        _ ≤ L_x * (∫ r in a..u, ‖xTilde r - x_init‖) + (s - a) * M_f := by gcongr
        _ = c + L_x * ∫ r in a..u, ‖xTilde r - x_init‖ := by dsimp [c]; ring
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral
      ((hxTilde_cont.sub continuous_const).norm.continuousOn) hLx hgron_hyp s
      (right_mem_Icc.2 hs.1)
    have hexp_le : Real.exp (L_x * (s - a)) ≤ Real.exp (L_x * Δt) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2, hba]) hLx)
    calc ‖xTilde s - x_init‖ ≤ M_f * (s - a) * Real.exp (L_x * (s - a)) := hgron
      _ ≤ M_f * (s - a) * Real.exp (L_x * Δt) := by gcongr; exact mul_nonneg hMf (sub_nonneg.2 hs.1)
      _ = M_f * Real.exp (L_x * Δt) * (s - a) := by ring
  have hb_int := localExactSol_eq_integral hLx hf_lip hΔt n x_init y_curve (right_mem_Icc.2 hab)
  have hconst_int : Δt • f x_init y0 = ∫ _s in a..b, f x_init y0 := by
    rw [intervalIntegral.integral_const, hba]
  have hf_cont : Continuous (fun s ↦ f (xTilde s) (IccExtend hab y_curve s)) := by
    have hlip_cont : Continuous (fun p : E_x × E_y ↦ f p.1 p.2) := by
      rw [Metric.continuous_iff]
      intro ⟨x₀, y₀⟩ ε hε
      let L : ℝ := max L_x 0 + max L_y 0 + 1
      have hL : 0 < L := by positivity
      refine ⟨ε / L, div_pos hε hL, fun ⟨x, y⟩ hxy ↦ ?_⟩
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hxy
      rw [dist_eq_norm]
      have hx : ‖x - x₀‖ < ε / L := (le_max_left _ _).trans_lt hxy
      have hy : ‖y - y₀‖ < ε / L := (le_max_right _ _).trans_lt hxy
      calc ‖f x y - f x₀ y₀‖ ≤ L_x * ‖x - x₀‖ + L_y * ‖y - y₀‖ := hf_lip x x₀ y y₀
        _ ≤ max L_x 0 * ‖x - x₀‖ + max L_y 0 * ‖y - y₀‖ := by gcongr <;> exact le_max_left _ _
        _ ≤ max L_x 0 * (ε / L) + max L_y 0 * (ε / L) := by gcongr
        _ = (max L_x 0 + max L_y 0) * (ε / L) := by ring
        _ < L * (ε / L) := mul_lt_mul_of_pos_right (by simp [L]) (div_pos hε hL)
        _ = ε := mul_div_cancel₀ ε hL.ne'
    exact hlip_cont.comp (hxTilde_cont.prodMk y_curve.continuous.Icc_extend')
  have hsub_eq : (x_init + Δt • f x_init y0) - xTilde b =
      ∫ s in a..b, (f x_init y0 - f (xTilde s) (IccExtend hab y_curve s)) := by
    dsimp [xTilde, a, b] at hb_int ⊢
    rw [hb_int, hconst_int, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub intervalIntegrable_const (hf_cont.intervalIntegrable a b)]
  have hlin_int : ∫ s in a..b, (L_x * M_f * Real.exp (L_x * Δt) + L_y * M_y') * (s - a) =
      (L_x * M_f * Real.exp (L_x * Δt) + L_y * M_y') / 2 * Δt ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun s ↦ s),
      integral_id, sub_self, zero_pow two_ne_zero, sub_zero, hba]; ring
  rw [hsub_eq]
  calc ‖∫ s in a..b, (f x_init y0 - f (xTilde s) (IccExtend hab y_curve s))‖
      ≤ ∫ s in a..b, (L_x * M_f * Real.exp (L_x * Δt) + L_y * M_y') * (s - a) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hab
            (Eventually.of_forall fun s hs ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
          have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
          rw [IccExtend_of_mem hab y_curve hs']
          calc ‖f x_init y0 - f (xTilde s) (y_curve ⟨s, hs'⟩)‖
              ≤ L_x * ‖x_init - xTilde s‖ + L_y * ‖y0 - y_curve ⟨s, hs'⟩‖ :=
                hf_lip x_init (xTilde s) y0 (y_curve ⟨s, hs'⟩)
            _ = L_x * ‖xTilde s - x_init‖ + L_y * ‖y_curve ⟨s, hs'⟩ - y0‖ := by
                rw [norm_sub_rev x_init, norm_sub_rev y0]
            _ ≤ L_x * (M_f * Real.exp (L_x * Δt) * (s - a)) + L_y * (M_y' * (s - a)) :=
                add_le_add (mul_le_mul_of_nonneg_left (hxTilde_diff_bound s hs') hLx)
                  (mul_le_mul_of_nonneg_left (hy_lip ⟨s, hs'⟩) hLy)
            _ = (L_x * M_f * Real.exp (L_x * Δt) + L_y * M_y') * (s - a) := by ring
    _ = (L_x * M_f * Real.exp (L_x * Δt) + L_y * M_y') / 2 * Δt ^ 2 := hlin_int

/-- Coupled linear ODE vector field `f(x, y) = -2x + y` for the non-vacuity witness. -/
def witnessF (x y : ℝ) : ℝ := -2 * x + y

/-- Unfolding formula for `witnessF`. -/
theorem witnessF_def (x y : ℝ) : witnessF x y = -2 * x + y := by rfl

/-- Unresolved component ODE vector field `g(x, y) = -y` for the non-vacuity witness. -/
def witnessG (_ y : ℝ) : ℝ := -y

/-- Unfolding formula for `witnessG`. -/
theorem witnessG_def (x y : ℝ) : witnessG x y = -y := by rfl

/-- Exact resolved solution `x(t) = exp(-t)` for the non-vacuity witness. -/
noncomputable def witnessXSol (t : ℝ) : ℝ := Real.exp (-t)

/-- Unfolding formula for `witnessXSol`. -/
theorem witnessXSol_def (t : ℝ) : witnessXSol t = Real.exp (-t) := by rfl

/-- Exact unresolved solution `y(t) = exp(-t)` for the non-vacuity witness. -/
noncomputable def witnessYSol (t : ℝ) : ℝ := Real.exp (-t)

/-- Unfolding formula for `witnessYSol`. -/
theorem witnessYSol_def (t : ℝ) : witnessYSol t = Real.exp (-t) := by rfl

/-- Degree-1 endpoint Lagrange interpolation operator `I_n` for step size `1 / 4`. -/
noncomputable def witnessI (n : ℕ) (u : Fin 2 → ℝ) :
    C(Icc ((n : ℝ) * (1 / 4 : ℝ)) (((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ)), ℝ) :=
  endpointInterp ((n : ℝ) * (1 / 4)) (((n + 1 : ℕ) : ℝ) * (1 / 4))
    (step_interval_lt n (by norm_num)) u

/-- Pointwise evaluation formula for `witnessI`. -/
theorem witnessI_apply (n : ℕ) (u : Fin 2 → ℝ)
    (t : Icc ((n : ℝ) * (1 / 4 : ℝ)) (((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ))) :
    witnessI n u t =
      u 0 * ((((n + 1 : ℕ) : ℝ) * (1 / 4) - t.1) / (1 / 4)) +
        u 1 * ((t.1 - (n : ℝ) * (1 / 4)) / (1 / 4)) := by
  dsimp [witnessI]
  rw [endpointInterp_apply (step_interval_lt n (by norm_num))]
  rw [show (((n + 1 : ℕ) : ℝ) * (1 / 4) - (n : ℝ) * (1 / 4)) = 1 / 4 by push_cast; ring]

/-- Explicit Euler resolved solver `Φ_x` for step size `1 / 4`. -/
noncomputable def witnessPhiX (n : ℕ) (x_init : ℝ)
    (y_curve : C(Icc ((n : ℝ) * (1 / 4 : ℝ)) (((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ)), ℝ)) : ℝ :=
  x_init + (1 / 4 : ℝ) * witnessF x_init
    (y_curve ⟨(n : ℝ) * (1 / 4), left_mem_Icc.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (by norm_num))⟩)

/-- Unfolding formula for `witnessPhiX`. -/
theorem witnessPhiX_def (n : ℕ) (x_init : ℝ)
    (y_curve : C(Icc ((n : ℝ) * (1 / 4 : ℝ)) (((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ)), ℝ)) :
    witnessPhiX n x_init y_curve =
      x_init + (1 / 4 : ℝ) * witnessF x_init
        (y_curve ⟨(n : ℝ) * (1 / 4), left_mem_Icc.2
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (by norm_num))⟩) := by
  rfl

/-- Concrete 1-center RBF kernel predictor
`Φ̃_y(x, y) = exp(-‖(x, y) - (1, 1)‖₂² / 4)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessPhiTildeY (x y : ℝ) : ℝ :=
  (1 : ℝ) * Real.exp
    (-(‖WithLp.toLp 2 ![x, y] - WithLp.toLp 2 ![(1 : ℝ), 1]‖ ^ 2 / (4 * 1)))

/-- Unfolding formula for `witnessPhiTildeY`. -/
theorem witnessPhiTildeY_def (x y : ℝ) :
    witnessPhiTildeY x y =
      (1 : ℝ) * Real.exp
        (-(‖WithLp.toLp 2 ![x, y] - WithLp.toLp 2 ![(1 : ℝ), 1]‖ ^ 2 / (4 * 1))) := by rfl

/-- Constant initial history `y₀_hist k = 1` for the non-vacuity witness. -/
def witnessYHist (_ : ℤ) : ℝ := 1

/-- Unfolding formula for `witnessYHist`. -/
theorem witnessYHist_def (k : ℤ) : witnessYHist k = 1 := by rfl

private lemma witnessPhiTildeY_mem_Icc (x y : ℝ) :
    0 ≤ witnessPhiTildeY x y ∧ witnessPhiTildeY x y ≤ 1 := by
  dsimp [witnessPhiTildeY]; refine ⟨by positivity, ?_⟩
  rw [one_mul, Real.exp_le_one_iff]
  exact neg_nonpos.2 (div_nonneg (sq_nonneg _) (by norm_num))

private lemma witness_rollout_bounds (n : ℕ) :
    |hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist n| ≤ 1 ∧
      0 ≤ hybridY 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist n ∧
      hybridY 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist n ≤ 1 := by
  induction n with
  | zero => simp [witnessYHist]
  | succ m ih =>
    have hx_step :
        hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist (m + 1) =
          (1 / 2 : ℝ) * hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m +
            (1 / 4 : ℝ) *
              hybridY 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m := by
      have hlt := step_interval_lt m (by norm_num : (0 : ℝ) < 1 / 4)
      rw [hybridX_succ]; dsimp [witnessPhiX, witnessF, witnessI]
      rw [endpointInterp_apply hlt, div_self (sub_ne_zero.2 hlt.ne'), sub_self, zero_div,
        mul_one, mul_zero, add_zero]
      have hidx : (m : ℤ) - (1 : ℤ) + 1 + ((0 : Fin 2).1 : ℤ) = (m : ℤ) := by norm_num
      rw [hidx, hybridYExt_natCast]; ring
    have hy_step :
        0 ≤ hybridY 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist (m + 1) ∧
        hybridY 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist (m + 1) ≤ 1 := by
      rw [hybridY_succ]; exact witnessPhiTildeY_mem_Icc _ _
    refine ⟨?_, hy_step⟩
    rw [hx_step]
    have hx_abs := ih.1
    have hy_abs : |hybridY 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m| ≤ 1 :=
      abs_le.2 ⟨by linarith [ih.2.1], ih.2.2⟩
    calc |(1 / 2 : ℝ) * hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m +
          (1 / 4 : ℝ) * hybridY 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m|
        ≤ (1 / 2 : ℝ) * |hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m| +
            (1 / 4 : ℝ) *
              |hybridY 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ (1 / 2 : ℝ) * 1 + (1 / 4 : ℝ) * 1 := by gcongr
      _ ≤ 1 := by norm_num

/-- Non-vacuity witness theorem invoking `closure_rollout_error_bound` on the coupled ODE
`x' = -2x + y, y' = -y` with endpoint Lagrange interpolation (`p = 1`, `C_I = 1`, `C_3 = 1/8`),
explicit Euler (`q = 1`, `C_0 = 10`), and a 1-center RBF closure (`δ = 1`) over `N_T = 4`,
`Δt = 1 / 4`. -/
theorem witness_closure_rollout_error_bound {n : ℕ} (hn : n ≤ 4) :
    ‖witnessXSol ((n : ℝ) * (1 / 4)) -
        hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist n‖ ≤
      errorConst (4 * (1 / 4)) 2 1 10 1 (1 / 8) *
        (1 + (1 / 4 : ℝ) ^ (1 + 1) + (1 / 4 : ℝ) ^ 1) := by
  have hΔt : (0 : ℝ) < 1 / 4 := by norm_num
  have hf_lip : ∀ x₁ x₂ y₁ y₂ : ℝ,
      ‖witnessF x₁ y₁ - witnessF x₂ y₂‖ ≤ 2 * ‖x₁ - x₂‖ + 1 * ‖y₁ - y₂‖ := fun x₁ x₂ y₁ y₂ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsplit : witnessF x₁ y₁ - witnessF x₂ y₂ = -2 * (x₁ - x₂) + (y₁ - y₂) := by
      dsimp [witnessF]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]; ring)
  have hx_sol : ∀ t ∈ Icc (0 : ℝ) (4 * (1 / 4)),
      HasDerivWithinAt witnessXSol (witnessF (witnessXSol t) (witnessYSol t))
        (Icc 0 (4 * (1 / 4))) t := fun t _ ↦ by
    have hd : HasDerivAt witnessXSol (-Real.exp (-t)) t :=
      ((hasDerivAt_neg t).exp).congr_deriv (by ring)
    exact (show witnessF (witnessXSol t) (witnessYSol t) = -Real.exp (-t) by
      dsimp [witnessF, witnessXSol, witnessYSol]; ring) ▸ hd.hasDerivWithinAt
  have hy_sol : ∀ t ∈ Icc (0 : ℝ) (4 * (1 / 4)),
      HasDerivWithinAt witnessYSol (witnessG (witnessXSol t) (witnessYSol t))
        (Icc 0 (4 * (1 / 4))) t := fun t _ ↦ by
    have hd : HasDerivAt witnessYSol (-Real.exp (-t)) t :=
      ((hasDerivAt_neg t).exp).congr_deriv (by ring)
    exact (show witnessG (witnessXSol t) (witnessYSol t) = -Real.exp (-t) from rfl) ▸
      hd.hasDerivWithinAt
  have hI_stab : ∀ m < (4 : ℕ), ∀ (u v : Fin 2 → ℝ)
      (t : Icc ((m : ℝ) * (1 / 4)) (((m + 1 : ℕ) : ℝ) * (1 / 4))),
      ‖witnessI m u t - witnessI m v t‖ ≤ 1 * ‖u - v‖ := fun m _ u v t ↦
    endpointInterp_norm_sub_le (step_interval_lt m hΔt) u v t
  have hI_acc : ∀ m < (4 : ℕ),
      ∀ t : Icc ((m : ℝ) * (1 / 4)) (((m + 1 : ℕ) : ℝ) * (1 / 4)),
      ‖witnessI m (fun j ↦ witnessYSol ((((m : ℤ) - (1 : ℤ) + 1 + j.1 : ℤ) : ℝ) * (1 / 4))) t -
          witnessYSol t.1‖ ≤
        (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ (1 + 1) := fun m _ t ↦ by
    have hlt := step_interval_lt m hΔt
    have hphi' : ∀ s : ℝ, HasDerivAt witnessYSol (-Real.exp (-s)) s := fun s ↦
      ((hasDerivAt_neg s).exp).congr_deriv (by ring)
    have hphi'' : ∀ s : ℝ, HasDerivAt (fun r ↦ -Real.exp (-r)) (Real.exp (-s)) s := fun s ↦
      (((hasDerivAt_neg s).exp).neg).congr_deriv (by ring)
    have hM₂ : ∀ s ∈ Ioo ((m : ℝ) * (1 / 4)) (((m + 1 : ℕ) : ℝ) * (1 / 4)),
        |Real.exp (-s)| ≤ (1 : ℝ) := fun s hs ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hm0 : 0 ≤ (m : ℝ) * (1 / 4) := by positivity
      linarith [hs.1]
    have herr := linear_interp_error_le hlt zero_le_one hphi' hphi'' hM₂ t
    have hnodes : (fun j : Fin 2 ↦
        witnessYSol ((((m : ℤ) - (1 : ℤ) + 1 + j.1 : ℤ) : ℝ) * (1 / 4))) =
        fun j : Fin 2 ↦ witnessYSol (endpointNodes ((m : ℝ) * (1 / 4))
          (((m + 1 : ℕ) : ℝ) * (1 / 4)) j) := by
      ext j; fin_cases j <;> simp [endpointNodes]
    have hlen : (((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4)) = (1 / 4 : ℝ) := by
      push_cast; ring
    dsimp [witnessI]; rw [hnodes]; rw [hlen] at herr; simpa using herr
  have hy_err : ∀ k ∈ Icc (-(1 : ℤ) + 1) (4 : ℤ),
      ‖hybridYExt 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist k -
          witnessYSol ((k : ℝ) * (1 / 4))‖ ≤ 1 := fun k hk ↦ by
    have hk0 : 0 ≤ k := by linarith [hk.1]
    rw [hybridYExt_of_nonneg _ _ _ _ _ _ _ hk0, Real.norm_eq_abs]
    have hyb := (witness_rollout_bounds k.toNat).2
    have hsol_pos : 0 ≤ witnessYSol ((k : ℝ) * (1 / 4)) := (Real.exp_pos _).le
    have hsol_le : witnessYSol ((k : ℝ) * (1 / 4)) ≤ 1 := by
      dsimp [witnessYSol]; rw [Real.exp_le_one_iff]
      have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      nlinarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hΦ_x : ∀ m < (4 : ℕ),
      ‖witnessPhiX m (hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m)
          (witnessI m fun j ↦ hybridYExt 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1
            witnessYHist ((m : ℤ) - (1 : ℤ) + 1 + j.1)) -
        localExactSol zero_le_two hf_lip hΔt m
          (hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m)
          (witnessI m fun j ↦ hybridYExt 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1
            witnessYHist ((m : ℤ) - (1 : ℤ) + 1 + j.1))
          (((m + 1 : ℕ) : ℝ) * (1 / 4))‖ ≤ 10 * (1 / 4 : ℝ) ^ (1 + 1) := fun m _ ↦ by
    let x_init := hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m
    let u : Fin 2 → ℝ := fun j ↦ hybridYExt 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1
      witnessYHist ((m : ℤ) - (1 : ℤ) + 1 + j.1)
    let y_curve := witnessI m u
    have hlt := step_interval_lt m hΔt
    have hu0 : 0 ≤ u 0 ∧ u 0 ≤ 1 := by
      dsimp [u]; rw [show (m : ℤ) - 1 + 1 + 0 = (m : ℤ) by ring, hybridYExt_natCast]
      exact (witness_rollout_bounds m).2
    have hu1 : 0 ≤ u 1 ∧ u 1 ≤ 1 := by
      dsimp [u]; rw [show (m : ℤ) - 1 + 1 + 1 = ((m + 1 : ℕ) : ℤ) by omega, hybridYExt_natCast]
      exact (witness_rollout_bounds (m + 1)).2
    have hy_range : ∀ s : Icc ((m : ℝ) * (1 / 4)) (((m + 1 : ℕ) : ℝ) * (1 / 4)),
        0 ≤ y_curve s ∧ y_curve s ≤ 1 := fun s ↦ by
      dsimp [y_curve, witnessI]; rw [endpointInterp_apply hlt]
      have hw0 : 0 ≤ (((m + 1 : ℕ) : ℝ) * (1 / 4) - s.1) /
          (((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4)) :=
        div_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 hlt.le)
      have hw1 : 0 ≤ (s.1 - (m : ℝ) * (1 / 4)) /
          (((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4)) :=
        div_nonneg (sub_nonneg.2 s.2.1) (sub_nonneg.2 hlt.le)
      have hsum : (((m + 1 : ℕ) : ℝ) * (1 / 4) - s.1) /
          (((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4)) +
          (s.1 - (m : ℝ) * (1 / 4)) /
          (((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4)) = 1 := by
        have hne := sub_ne_zero.2 hlt.ne'; field_simp; ring
      exact ⟨by nlinarith [hu0.1, hu1.1], by nlinarith [hu0.2, hu1.2]⟩
    have hf_bdd : ∀ s : Icc ((m : ℝ) * (1 / 4)) (((m + 1 : ℕ) : ℝ) * (1 / 4)),
        ‖witnessF x_init (y_curve s)‖ ≤ (3 : ℝ) := fun s ↦ by
      rw [Real.norm_eq_abs]; have hx_b := (witness_rollout_bounds m).1; have hy_b := hy_range s
      dsimp [witnessF, x_init] at *
      calc |-2 * hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m +
            y_curve s|
          ≤ 2 * |hybridX 1 (1 / 4) witnessI witnessPhiX witnessPhiTildeY 1 witnessYHist m| +
              |y_curve s| := (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]; ring)
        _ ≤ 2 * 1 + 1 := by rw [abs_of_nonneg hy_b.1]; exact add_le_add (by gcongr) hy_b.2
        _ = 3 := by norm_num
    have hy_lip : ∀ s : Icc ((m : ℝ) * (1 / 4)) (((m + 1 : ℕ) : ℝ) * (1 / 4)),
        ‖y_curve s -
            y_curve ⟨(m : ℝ) * (1 / 4), left_mem_Icc.2 (step_interval_le_witness m hΔt)⟩‖ ≤
          (4 : ℝ) * (s.1 - (m : ℝ) * (1 / 4)) := fun s ↦ by
      rw [Real.norm_eq_abs]; dsimp [y_curve, witnessI]
      rw [endpointInterp_apply hlt, endpointInterp_apply hlt]
      have hdiff_len : (((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4)) = (1 / 4 : ℝ) := by
        push_cast; ring
      have hlin : (u 0 * ((((m + 1 : ℕ) : ℝ) * (1 / 4) - s.1) /
            (((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4))) +
            u 1 * ((s.1 - (m : ℝ) * (1 / 4)) /
            (((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4)))) -
          (u 0 * ((((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4)) /
            (((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4))) +
            u 1 * (((m : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4)) /
            (((m + 1 : ℕ) : ℝ) * (1 / 4) - (m : ℝ) * (1 / 4)))) =
          (u 1 - u 0) * ((s.1 - (m : ℝ) * (1 / 4)) * 4) := by rw [hdiff_len]; push_cast; ring
      rw [hlin, abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 s.2.1) (by norm_num))]
      have hu_diff : |u 1 - u 0| ≤ 1 :=
        abs_le.2 ⟨by linarith [hu0.2, hu1.1], by linarith [hu0.1, hu1.2]⟩
      calc |u 1 - u 0| * ((s.1 - (m : ℝ) * (1 / 4)) * 4)
          ≤ 1 * ((s.1 - (m : ℝ) * (1 / 4)) * 4) :=
            mul_le_mul_of_nonneg_right hu_diff (mul_nonneg (sub_nonneg.2 s.2.1) (by norm_num))
        _ = 4 * (s.1 - (m : ℝ) * (1 / 4)) := by ring
    have heuler := explicitEuler_localError_le hΔt zero_le_two zero_le_one
      (by norm_num : (0 : ℝ) ≤ 3) hf_lip m x_init y_curve hf_bdd hy_lip
    have hexp_half : Real.exp (2 * (1 / 4 : ℝ)) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
        calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
            ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [show (2 : ℝ) * (1 / 4) = 1 / 2 from by norm_num]
    refine heuler.trans ?_
    rw [show (1 / 4 : ℝ) ^ 2 = (1 / 4 : ℝ) ^ (1 + 1) from rfl]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hx₀ : (1 : ℝ) = witnessXSol 0 := by simp [witnessXSol]
  exact closure_rollout_error_bound hΔt (by norm_num) zero_le_two zero_le_one
    (by norm_num) zero_le_one (by norm_num) hf_lip hx_sol hy_sol hΦ_x hI_stab hI_acc hy_err hx₀ hn

end NonVacuityWitness

end Papers.arxiv_2610_02564

end
