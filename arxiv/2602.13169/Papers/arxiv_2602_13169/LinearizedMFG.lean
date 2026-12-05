module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.LinearizedFields

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linearized Finite-State MFG BVP: Stability, Well-Posedness, and Linear Theory

Global forced stability, finite-dimensional shooting well-posedness
(`existsUnique_linearizedMFGSolutionOn`), canonical operators (`linValueSolOn`, `linMeasureSolOn`),
linearity, zero-sum invariance, uniform bounds, and time-Lipschitz regularity
(`arXiv:2602.13169v1`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace intervalIntegral ContDiff

namespace Papers.arxiv_2602_13169

/-- **Forced linearized MFG stability estimate**: along `(u, μ) = (M.valueSolOn a η, M.measureSolOn
a η)` on `[a, M.horizon]`, any solution `(v, ρ)` to the inhomogeneous linearized forward–backward
system with `ρ a ∈ zeroSumSubspace d` and `R_μ s ∈ zeroSumSubspace d` satisfies uniform linear
bounds in `E_init + E_T + E_u + E_μ`. -/
theorem FiniteStateMFG.forced_linearized_stability {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C_forced > 0, ∀ a ∈ Icc 0 M.horizon, ∀ η : ProbSimplex d,
      ∀ v ρ R_u R_μ : ℝ → EuclideanSpace ℝ (Fin d), ∀ E_init E_T E_u E_μ : ℝ,
      0 ≤ E_init → 0 ≤ E_T → 0 ≤ E_u → 0 ≤ E_μ →
      ContinuousOn v (Icc a M.horizon) → ContinuousOn ρ (Icc a M.horizon) →
      ContinuousOn R_u (Icc a M.horizon) → ContinuousOn R_μ (Icc a M.horizon) →
      ρ a ∈ zeroSumSubspace d → (∀ s ∈ Ioo a M.horizon, R_μ s ∈ zeroSumSubspace d) →
      (∀ s ∈ Ioo a M.horizon, HasDerivAt v
        (linHJBField M (M.valueSolOn a η) (M.measureSolOn a η) s (v s) (ρ s) + R_u s) s) →
      (∀ s ∈ Ioo a M.horizon, HasDerivAt ρ
        (linKFPField M (M.valueSolOn a η) (M.measureSolOn a η) s (v s) (ρ s) + R_μ s) s) →
      ‖ρ a‖ ≤ E_init →
      ‖v M.horizon - linTerminalVal M (M.measureSolOn a η M.horizon) (ρ M.horizon)‖ ≤ E_T →
      (∀ s ∈ Icc a M.horizon, ‖R_u s‖ ≤ E_u) → (∀ s ∈ Icc a M.horizon, ‖R_μ s‖ ≤ E_μ) →
      ∀ t ∈ Icc a M.horizon, ‖v t‖ ≤ C_forced * (E_init + E_T + E_u + E_μ) ∧
        ‖ρ t‖ ≤ C_forced * (E_init + E_T + E_u + E_μ) := by
  obtain ⟨W, _, C2H, R_A, B_dF, B_dg, B_dγ, _, L_F, L_g, _, _, hC2H, _, hRA_nn, hBdF_nn, hBdg_nn,
    _, _, hbox, hRA, _, _, hcoerc, _, hBdγ, _, hF_lip, hg_lip, hBdF, hBdg⟩ :=
    extract_mfg_reg_bounds hreg
  have hreg_c := hreg
  obtain ⟨hT_pos, _, _, _, _, hγ, hF_diff, hg_diff, _, _, hF_mono, hg_mono, _⟩ := hreg_c
  let T := M.horizon; let K_v : ℝ := 2 * (d : ℝ) * R_A + 1
  have hKv_pos : 0 < K_v := by positivity
  let C_v : ℝ := (max 1 (Real.sqrt (d : ℝ) * B_dg) +
    max 1 (Real.sqrt (d : ℝ) * B_dF) / K_v) * Real.exp (K_v * T) + 1
  have hCv_pos : 0 < C_v := by positivity
  let K_m : ℝ := (d : ℝ) * R_A; let K_2 : ℝ := 2 * K_m + 2; let exp2 : ℝ := Real.exp (K_2 * T)
  let C_ρ2 : ℝ := max 1 (max T (B_dγ ^ 2)) * exp2
  have hCρ2_pos : 0 < C_ρ2 := by positivity
  let B_lin : ℝ := C_ρ2 * ((C_v + 1 + T + T * C_v) / (2 * C2H))
  let A_quad : ℝ := C_ρ2 * (2 + C_v * (1 + T) / (2 * C2H))
  let K_ρ : ℝ := Real.sqrt (2 * A_quad + B_lin ^ 2) + 1
  let C_forced : ℝ := max K_ρ (C_v * (K_ρ + 1))
  refine ⟨C_forced, by positivity, fun a ha η v ρ R_u R_μ E_init E_T E_u E_μ hEi hET hEu hEμ
    hv_cont hρ_cont hRu_cont hRμ_cont hρa_zero hRμ_zero hv_deriv hρ_deriv
    hρa_bd hvT_bd hRu_bd hRμ_bd t ht ↦ ?_⟩
  let u := M.valueSolOn a η; let μ := M.measureSolOn a η
  have hsol := M.isMFGSystemSolutionOn_sol hreg ha η
  have hρ_zero : ∀ s ∈ Icc a T, ρ s ∈ zeroSumSubspace d := fun s hs ↦ by
    rw [mem_zeroSumSubspace_iff]
    refine (ODE.sum_eq_const_of_sum_deriv_eq_zero hρ_cont hρ_deriv (fun r hr ↦ ?_) s hs).trans
      (mem_zeroSumSubspace_iff.mp hρa_zero)
    exact (zeroSumSubspace d).add_mem (linKFPField_mem_zeroSumSubspace hγ u μ r (v r) (ρ r))
      (hRμ_zero r hr)
  let M_ρ : ℝ := sSup ((fun s ↦ ‖ρ s‖) '' Icc a T)
  have hbdd_ρ := (isCompact_Icc.image_of_continuousOn hρ_cont.norm).bddAbove
  have hMρ_nn : 0 ≤ M_ρ := (norm_nonneg (ρ t)).trans (le_csSup hbdd_ρ ⟨t, ht, rfl⟩)
  have hρ_le_M : ∀ s ∈ Icc a T, ‖ρ s‖ ≤ M_ρ := fun s hs ↦ le_csSup hbdd_ρ ⟨s, hs, rfl⟩
  have hv_le_all : ∀ s ∈ Icc a T, ‖v s‖ ≤ C_v * (M_ρ + E_T + E_u) := fun s hs ↦ by
    have hT_mem : T ∈ Icc a T := ⟨ha.2, le_rfl⟩
    have hvT_norm : ‖v T‖ ≤ E_T + Real.sqrt (d : ℝ) * B_dg * M_ρ := by
      have hterm_norm : ‖linTerminalVal M (μ T) (ρ T)‖ ≤ Real.sqrt (d : ℝ) * B_dg * M_ρ := by
        rw [mul_assoc]; refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
        rw [linTerminalVal_ofLp, ← Real.norm_eq_abs]
        exact ((fderiv ℝ (M.terminalCost x) (μ T)).le_opNorm (ρ T)).trans
          (mul_le_mul (hBdg x (μ T) (hsol.2.2.2.1 T hT_mem)) (hρ_le_M T hT_mem)
            (norm_nonneg _) hBdg_nn)
      have htri : ‖v T‖ ≤ ‖v T - linTerminalVal M (μ T) (ρ T)‖ + ‖linTerminalVal M (μ T) (ρ T)‖ :=
        by simpa using norm_sub_le_norm_sub_add_norm_sub (v T) (linTerminalVal M (μ T) (ρ T)) 0
      linarith only [htri, hvT_bd, hterm_norm]
    have hv'_bd : ∀ r ∈ Ioo a T, ‖linHJBField M u μ r (v r) (ρ r) + R_u r‖ ≤
        K_v * ‖v r‖ + (Real.sqrt (d : ℝ) * B_dF * M_ρ + E_u) := fun r hr ↦ by
      have hr_m := Ioo_subset_Icc_self hr
      have hlin_bd := (norm_linHJBField_le (u := u) (μ := μ) hRA_nn hBdF_nn
        (fun x ↦ hRA x _ (hγ x _).1) (fun x ↦ hBdF x _ (hsol.2.2.2.1 r hr_m)) (v r) (ρ r)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hρ_le_M r hr_m) (by positivity)))
      have htri := norm_add_le (linHJBField M u μ r (v r) (ρ r)) (R_u r)
      have hRu_r := hRu_bd r hr_m; dsimp only [K_v]
      nlinarith only [htri, hlin_bd, hRu_r, norm_nonneg (v r)]
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le hT_mem hv_cont hv_deriv
      hvT_norm hv'_bd s hs
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hgr
    have hexp := gronwallBound_le_mul_exp (x := T - s) (T := T)
      (by positivity : 0 ≤ E_T + Real.sqrt (d : ℝ) * B_dg * M_ρ) hKv_pos
      (by positivity : 0 ≤ Real.sqrt (d : ℝ) * B_dF * M_ρ + E_u) (by linarith [hs.1, ha.1])
    have hpre : E_T + Real.sqrt (d : ℝ) * B_dg * M_ρ +
        (Real.sqrt (d : ℝ) * B_dF * M_ρ + E_u) / K_v ≤
        (max 1 (Real.sqrt (d : ℝ) * B_dg) + max 1 (Real.sqrt (d : ℝ) * B_dF) / K_v) *
          (M_ρ + E_T + E_u) := by
      have hm1 : E_T + Real.sqrt (d : ℝ) * B_dg * M_ρ ≤
          max 1 (Real.sqrt (d : ℝ) * B_dg) * (M_ρ + E_T + E_u) := by
        nlinarith only [le_max_left 1 (Real.sqrt (d : ℝ) * B_dg),
          le_max_right 1 (Real.sqrt (d : ℝ) * B_dg), hMρ_nn, hET, hEu]
      have hm2 : (Real.sqrt (d : ℝ) * B_dF * M_ρ + E_u) / K_v ≤
          (max 1 (Real.sqrt (d : ℝ) * B_dF) / K_v) * (M_ρ + E_T + E_u) := by
        rw [div_le_iff₀ hKv_pos]
        exact (show Real.sqrt (d : ℝ) * B_dF * M_ρ + E_u ≤
            max 1 (Real.sqrt (d : ℝ) * B_dF) * (M_ρ + E_T + E_u) by
          nlinarith only [le_max_left 1 (Real.sqrt (d : ℝ) * B_dF),
            le_max_right 1 (Real.sqrt (d : ℝ) * B_dF), hMρ_nn, hET, hEu]).trans_eq (by field_simp)
      linarith only [hm1, hm2, show max 1 (Real.sqrt (d : ℝ) * B_dg) * (M_ρ + E_T + E_u) +
        max 1 (Real.sqrt (d : ℝ) * B_dF) / K_v * (M_ρ + E_T + E_u) =
        (max 1 (Real.sqrt (d : ℝ) * B_dg) + max 1 (Real.sqrt (d : ℝ) * B_dF) / K_v) *
          (M_ρ + E_T + E_u) by ring]
    refine (hgr.trans hexp).trans ((mul_le_mul_of_nonneg_right hpre
      (Real.exp_pos (K_v * T)).le).trans ?_)
    dsimp only [C_v]; nlinarith only [hMρ_nn, hET, hEu]
  let gSq := fun s ↦ ∑ y : Fin d, (μ s).ofLp y * ‖discreteGrad (v s) y‖ ^ 2
  have hgSq_cont : ContinuousOn gSq (Icc a T) := continuousOn_finsetSum _ fun y _ ↦
    ((EuclideanSpace.proj y).continuous.comp_continuousOn hsol.2.2.1).mul
      (((continuous_discreteGrad y).comp_continuousOn hv_cont).norm.pow 2)
  let I_grad : ℝ := ∫ s in a..T, gSq s
  have hI_nn : 0 ≤ I_grad := intervalIntegral.integral_nonneg ha.2 fun s hs ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ((hsol.2.2.2.1 s hs).1 y) (sq_nonneg _)
  let f_v := fun s ↦ linHJBField M u μ s (v s) (ρ s) + R_u s
  let f_ρ := fun s ↦ linKFPField M u μ s (v s) (ρ s) + R_μ s
  have hfv_cont := (continuousOn_linHJBField hreg ha η hv_cont hρ_cont).add hRu_cont
  have hfρ_cont := (continuousOn_linKFPField hreg ha η hv_cont hρ_cont).add hRμ_cont
  have hMρ_sq : M_ρ ^ 2 ≤ C_ρ2 * (E_init ^ 2 + E_μ ^ 2 + I_grad) := by
    let φ := fun s ↦ ‖ρ s‖ ^ 2; let dφ := fun s ↦ 2 * ⟪ρ s, f_ρ s⟫
    have hφ_cont : ContinuousOn φ (Icc a T) := hρ_cont.norm.pow 2
    have hdφ_cont : ContinuousOn dφ (Icc a T) := continuousOn_const.mul (hρ_cont.inner hfρ_cont)
    have hφ_deriv : ∀ s ∈ Ioo a T, HasDerivAt φ (dφ s) s := fun s hs ↦ by
      rw [show φ = fun r ↦ ∑ x : Fin d, ((ρ r).ofLp x) ^ 2 by
        ext r; dsimp only [φ]; rw [EuclideanSpace.real_norm_sq_eq]]
      convert HasDerivAt.fun_sum (fun x (_ : x ∈ Finset.univ) ↦
        ((hasDerivAt_ofLp (hρ_deriv s hs) x).pow 2).congr_deriv
          (show 2 * (ρ s).ofLp x ^ (2 - 1) * (f_ρ s).ofLp x =
            2 * (ρ s).ofLp x * (f_ρ s).ofLp x by ring)) using 1
      simp only [dφ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdφ_le : ∀ s ∈ Icc a T, dφ s ≤ K_2 * φ s + B_dγ ^ 2 * gSq s + E_μ ^ 2 := fun s hs ↦ by
      have hμ_sim := hsol.2.2.2.1 s hs
      let α_u : ℝ → Matrix (Fin d) (Fin d) ℝ :=
        fun r y x ↦ (M.rateSelector y (discreteGrad (u r) y)).ofLp x
      let w_s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun x : Fin d ↦ ∑ y : Fin d,
        (μ s).ofLp y *
          (fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad (v s) y)).ofLp x
      have hsplit_kfp : linKFPField M u μ s (v s) (ρ s) = kfpField α_u s (ρ s) + w_s := by
        ext x; rw [PiLp.add_apply, linKFPField_ofLp, kfpField_ofLp]
        simp [α_u, w_s, Finset.sum_add_distrib]
      have hkfp1 : ‖kfpField α_u s (ρ s)‖ ≤ K_m * ‖ρ s‖ := by
        have hk0 : kfpField α_u s 0 = 0 := by ext x; rw [kfpField_ofLp]; simp
        simpa [hk0, sub_zero] using norm_kfpField_sub_le (s := s) hRA_nn (fun y x ↦
          (by simpa [α_u, Real.norm_eq_abs] using
            PiLp.norm_apply_le (M.rateSelector y (discreteGrad (u s) y)) x :
              |α_u s y x| ≤ _).trans (hRA y _ (hγ y _).1)) (ρ s) 0
      have hw_sq : ‖w_s‖ ^ 2 ≤ B_dγ ^ 2 * gSq s := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ x : Fin d, (w_s.ofLp x) ^ 2
          _ ≤ ∑ x : Fin d, ∑ y : Fin d, (μ s).ofLp y * ((fderiv ℝ (M.rateApprox y)
                (discreteGrad (u s) y) (discreteGrad (v s) y)).ofLp x) ^ 2 :=
              Finset.sum_le_sum fun x _ ↦ by
                have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
                  (fun y ↦ Real.sqrt ((μ s).ofLp y)) (fun y ↦ Real.sqrt ((μ s).ofLp y) *
                    (fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y)
                      (discreteGrad (v s) y)).ofLp x)
                have h1' : ∑ y : Fin d, Real.sqrt ((μ s).ofLp y) * (Real.sqrt ((μ s).ofLp y) *
                    (fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y)
                      (discreteGrad (v s) y)).ofLp x) = w_s.ofLp x :=
                  Finset.sum_congr rfl fun y _ ↦ by
                    rw [← mul_assoc, Real.mul_self_sqrt (hμ_sim.1 y)]
                have h2' : ∑ y : Fin d, (Real.sqrt ((μ s).ofLp y)) ^ 2 = 1 :=
                  (Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hμ_sim.1 y)).trans hμ_sim.2
                have h3' : ∑ y : Fin d, (Real.sqrt ((μ s).ofLp y) * (fderiv ℝ (M.rateApprox y)
                      (discreteGrad (u s) y) (discreteGrad (v s) y)).ofLp x) ^ 2 =
                    ∑ y : Fin d, (μ s).ofLp y * ((fderiv ℝ (M.rateApprox y)
                      (discreteGrad (u s) y) (discreteGrad (v s) y)).ofLp x) ^ 2 :=
                  Finset.sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (hμ_sim.1 y)]
                simpa only [h1', h2', h3', one_mul] using hcs
          _ = ∑ y : Fin d, (μ s).ofLp y *
                ‖fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad (v s) y)‖ ^ 2 := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
          _ ≤ ∑ y : Fin d, (μ s).ofLp y * (B_dγ ^ 2 * ‖discreteGrad (v s) y‖ ^ 2) :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (by
                rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
                  (((fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y)).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (hBdγ y _ (hbox a ha η s hs y))
                      (norm_nonneg _))) 2) (hμ_sim.1 y)
          _ = B_dγ ^ 2 * gSq s := by
              dsimp only [gSq]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hdφ_split : dφ s = 2 * ⟪ρ s, kfpField α_u s (ρ s)⟫ + 2 * ⟪ρ s, w_s⟫ +
          2 * ⟪ρ s, R_μ s⟫ := by
        dsimp only [dφ, f_ρ]; rw [hsplit_kfp, inner_add_right, inner_add_right]; ring
      have hi1 : 2 * ⟪ρ s, kfpField α_u s (ρ s)⟫ ≤ 2 * K_m * φ s := by
        dsimp only [φ]; nlinarith only [real_inner_le_norm (ρ s) (kfpField α_u s (ρ s)),
          mul_le_mul_of_nonneg_left hkfp1 (norm_nonneg (ρ s))]
      have hi2 : 2 * ⟪ρ s, w_s⟫ ≤ φ s + B_dγ ^ 2 * gSq s := by
        dsimp only [φ]
        nlinarith only [real_inner_le_norm (ρ s) w_s, sq_nonneg (‖ρ s‖ - ‖w_s‖), hw_sq]
      have hi3 : 2 * ⟪ρ s, R_μ s⟫ ≤ φ s + E_μ ^ 2 := by
        dsimp only [φ]; nlinarith only [real_inner_le_norm (ρ s) (R_μ s),
          sq_nonneg (‖ρ s‖ - ‖R_μ s‖), pow_le_pow_left₀ (norm_nonneg _) (hRμ_bd s hs) 2]
      dsimp only [K_2]; linarith only [hdφ_split, hi1, hi2, hi3]
    have hgr_int : ∀ r ∈ Icc a T,
        φ r ≤ (E_init ^ 2 + B_dγ ^ 2 * I_grad + T * E_μ ^ 2) + K_2 * ∫ s in a..r, φ s :=
      fun r hr ↦ by
        have hsub : Icc a r ⊆ Icc a T := Icc_subset_Icc_right hr.2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hφ_cont.mono hsub)
          (fun s hs ↦ hφ_deriv s ⟨hs.1, hs.2.trans_le hr.2⟩)
          ((hdφ_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hr.1)
        have hi1 := ((hφ_cont.mono hsub).const_mul K_2).intervalIntegrable_of_Icc (μ := volume) hr.1
        have hi2 :=
          ((hgSq_cont.mono hsub).const_mul (B_dγ ^ 2)).intervalIntegrable_of_Icc (μ := volume) hr.1
        have hi3 : IntervalIntegrable (fun _ : ℝ ↦ E_μ ^ 2) volume a r := intervalIntegrable_const
        have hmono := intervalIntegral.integral_mono_on hr.1
          ((hdφ_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hr.1)
          ((hi1.add hi2).add hi3) fun s hs ↦ hdφ_le s (hsub hs)
        rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul K_2, intervalIntegral.integral_const_mul (B_dγ ^ 2),
          intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((hgSq_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hr.1)
          ((hgSq_cont.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc (μ := volume) hr.2)
        have hrem_nn : 0 ≤ ∫ s in r..T, gSq s :=
          intervalIntegral.integral_nonneg hr.2 fun s hs ↦ Finset.sum_nonneg fun y _ ↦
            mul_nonneg ((hsol.2.2.2.1 s ⟨hr.1.trans hs.1, hs.2⟩).1 y) (sq_nonneg _)
        linarith only [hftc, hmono,
          mul_le_mul_of_nonneg_left (by linarith only [hadj, hrem_nn] : ∫ s in a..r, gSq s ≤ I_grad)
            (sq_nonneg B_dγ), pow_le_pow_left₀ (norm_nonneg _) hρa_bd 2,
          mul_le_mul_of_nonneg_right (by linarith [hr.2, ha.1] : r - a ≤ T) (sq_nonneg E_μ)]
    have hgr_φ := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (by positivity : 0 ≤ K_2)
      hgr_int
    let B_rhs : ℝ := C_ρ2 * (E_init ^ 2 + E_μ ^ 2 + I_grad)
    have hM_le_sqrt : M_ρ ≤ Real.sqrt B_rhs := csSup_le ⟨_, ⟨t, ht, rfl⟩⟩ fun _ ⟨s, hs, heq⟩ ↦ by
      rw [← heq]; dsimp only; rw [← Real.sqrt_sq (norm_nonneg (ρ s))]
      have hexp_le : Real.exp (K_2 * (s - a)) ≤ exp2 :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2, ha.1]) (by positivity))
      refine Real.sqrt_le_sqrt ((hgr_φ s hs).trans ((mul_le_mul_of_nonneg_left
        hexp_le (by positivity)).trans ?_))
      have hcoef : E_init ^ 2 + B_dγ ^ 2 * I_grad + T * E_μ ^ 2 ≤
          max 1 (max T (B_dγ ^ 2)) * (E_init ^ 2 + E_μ ^ 2 + I_grad) := by
        nlinarith only [le_max_left 1 (max T (B_dγ ^ 2)),
          (le_max_left T (B_dγ ^ 2)).trans (le_max_right 1 (max T (B_dγ ^ 2))),
          (le_max_right T (B_dγ ^ 2)).trans (le_max_right 1 (max T (B_dγ ^ 2))),
          sq_nonneg E_init, sq_nonneg E_μ, hI_nn]
      exact (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le).trans_eq
        (by dsimp only [B_rhs, C_ρ2]; ring)
    exact (pow_le_pow_left₀ hMρ_nn hM_le_sqrt 2).trans_eq (Real.sq_sqrt (by positivity))
  let ψ := fun s ↦ ∑ x : Fin d, (v s).ofLp x * (ρ s).ofLp x
  let dψ := fun s ↦ ∑ x : Fin d, ((f_v s).ofLp x * (ρ s).ofLp x + (v s).ofLp x * (f_ρ s).ofLp x)
  have hψ_cont : ContinuousOn ψ (Icc a T) := continuousOn_finsetSum _ fun x _ ↦
    ((EuclideanSpace.proj x).continuous.comp_continuousOn hv_cont).mul
      ((EuclideanSpace.proj x).continuous.comp_continuousOn hρ_cont)
  have hdψ_cont : ContinuousOn dψ (Icc a T) := continuousOn_finsetSum _ fun x _ ↦
    (((EuclideanSpace.proj x).continuous.comp_continuousOn hfv_cont).mul
      ((EuclideanSpace.proj x).continuous.comp_continuousOn hρ_cont)).add
      (((EuclideanSpace.proj x).continuous.comp_continuousOn hv_cont).mul
        ((EuclideanSpace.proj x).continuous.comp_continuousOn hfρ_cont))
  have hψ_deriv : ∀ s ∈ Ioo a T, HasDerivAt ψ (dψ s) s := fun s hs ↦ HasDerivAt.fun_sum fun x _ ↦
    (hasDerivAt_ofLp (hv_deriv s hs) x).mul (hasDerivAt_ofLp (hρ_deriv s hs) x)
  let F_err : ℝ := E_u * M_ρ + C_v * (M_ρ + E_T + E_u) * E_μ
  have hFerr_nn : 0 ≤ F_err := by positivity
  have hdψ_le : ∀ s ∈ Icc a T, dψ s ≤ -2 * C2H * gSq s + F_err := fun s hs ↦ by
    have hkfp_v : ∑ x : Fin d, (v s).ofLp x * (linKFPField M u μ s (v s) (ρ s)).ofLp x =
        ∑ y : Fin d, ((ρ s).ofLp y * ⟪M.rateSelector y (discreteGrad (u s) y), discreteGrad (v s) y⟫
          + (μ s).ofLp y * ⟪fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad (v s) y),
              discreteGrad (v s) y⟫) := by
      simp_rw [linKFPField_ofLp, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hrw : ∀ a_vec : EuclideanSpace ℝ (Fin d), ∀ m : ℝ,
          ∑ x : Fin d, (v s).ofLp x * (m * a_vec.ofLp x) =
            m * ∑ x : Fin d, (v s).ofLp x * a_vec.ofLp x := fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrw _ ((ρ s).ofLp y), hrw _ ((μ s).ofLp y),
        sum_mul_eq_inner_discreteGrad
          (sum_ofLp_eq_zero_of_mem_admissibleRateVec (hγ y _).1) (v s) y,
        sum_mul_eq_inner_discreteGrad
          (mem_zeroSumSubspace_iff.mp (M.fderiv_rateApprox_mem_zeroSumSubspace y _ _)) (v s) y]
    have hdψ_split : dψ s = ∑ y : Fin d, (μ s).ofLp y *
        ⟪fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad (v s) y),
          discreteGrad (v s) y⟫ -
        ∑ x : Fin d, fderiv ℝ (M.runningMeanFieldCost x) (μ s) (ρ s) * (ρ s).ofLp x +
        ⟪R_u s, ρ s⟫ + ⟪v s, R_μ s⟫ := by
      have h1 : dψ s = ∑ x : Fin d, (linHJBField M u μ s (v s) (ρ s)).ofLp x * (ρ s).ofLp x +
          ∑ x : Fin d, (v s).ofLp x * (linKFPField M u μ s (v s) (ρ s)).ofLp x +
          ⟪R_u s, ρ s⟫ + ⟪v s, R_μ s⟫ := by
        dsimp only [dψ, f_v, f_ρ]; rw [PiLp.inner_apply, PiLp.inner_apply]
        simp only [PiLp.add_apply, RCLike.inner_apply, conj_trivial]
        simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
        have hc1 := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦
          mul_comm ((ρ s).ofLp x) ((R_u s).ofLp x)
        have hc2 := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦
          mul_comm ((R_μ s).ofLp x) ((v s).ofLp x)
        linarith only [hc1, hc2]
      have h2 : ∑ x : Fin d, ((linHJBField M u μ s (v s) (ρ s)).ofLp x * (ρ s).ofLp x +
          ((ρ s).ofLp x * ⟪M.rateSelector x (discreteGrad (u s) x), discreteGrad (v s) x⟫ +
            (μ s).ofLp x * ⟪fderiv ℝ (M.rateApprox x) (discreteGrad (u s) x) (discreteGrad (v s) x),
              discreteGrad (v s) x⟫)) =
          ∑ x : Fin d, ((μ s).ofLp x * ⟪fderiv ℝ (M.rateApprox x) (discreteGrad (u s) x)
            (discreteGrad (v s) x), discreteGrad (v s) x⟫ -
            fderiv ℝ (M.runningMeanFieldCost x) (μ s) (ρ s) * (ρ s).ofLp x) :=
        Finset.sum_congr rfl fun x _ ↦ by simp only [linHJBField_ofLp]; ring
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
      linarith only [h1, hkfp_v, h2]
    have hcoerc_sum : ∑ y : Fin d, (μ s).ofLp y *
        ⟪fderiv ℝ (M.rateApprox y) (discreteGrad (u s) y) (discreteGrad (v s) y),
          discreteGrad (v s) y⟫ ≤ -2 * C2H * gSq s :=
      (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (hcoerc y _ (hbox a ha η s hs y).1 _ (discreteGrad_mem_gradSubspace (v s) y))
        ((hsol.2.2.2.1 s hs).1 y)).trans_eq (by
          dsimp only [gSq]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hF_ll := linearized_lasryLions_monotone hF_diff (fun x ↦ (hF_lip x).continuousOn)
      hF_mono (hsol.2.2.2.1 s hs) (hρ_zero s hs)
    have hRu_in := (real_inner_le_norm (R_u s) (ρ s)).trans
      (mul_le_mul (hRu_bd s hs) (hρ_le_M s hs) (norm_nonneg _) hEu)
    have hRμ_in := (real_inner_le_norm (v s) (R_μ s)).trans
      (mul_le_mul (hv_le_all s hs) (hRμ_bd s hs) (norm_nonneg _) (by positivity))
    dsimp only [F_err]; linarith only [hdψ_split, hcoerc_sum, hF_ll, hRu_in, hRμ_in]
  have hftc_ψ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2 hψ_cont hψ_deriv
    (hdψ_cont.intervalIntegrable_of_Icc (μ := volume) ha.2)
  have hi_g := (hgSq_cont.const_mul (-2 * C2H)).intervalIntegrable_of_Icc (μ := volume) ha.2
  have hi_c : IntervalIntegrable (fun _ : ℝ ↦ F_err) volume a T := intervalIntegrable_const
  have hmono_ψ := intervalIntegral.integral_mono_on ha.2
    (hdψ_cont.intervalIntegrable_of_Icc (μ := volume) ha.2) (hi_g.add hi_c) hdψ_le
  rw [intervalIntegral.integral_add hi_g hi_c, intervalIntegral.integral_const_mul (-2 * C2H),
    intervalIntegral.integral_const, smul_eq_mul] at hmono_ψ
  have hψ_a : ψ a ≤ C_v * (M_ρ + E_T + E_u) * E_init := by
    have hψa_eq : ψ a = ⟪v a, ρ a⟫ := by
      dsimp only [ψ]; rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hψa_eq]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul (hv_le_all a ⟨le_rfl, ha.2⟩) hρa_bd (norm_nonneg _) (by positivity))
  have hψ_T : -E_T * M_ρ ≤ ψ T := by
    have hT_mem : T ∈ Icc a T := ⟨ha.2, le_rfl⟩
    have hsplit_T : ψ T = ∑ x : Fin d, fderiv ℝ (M.terminalCost x) (μ T) (ρ T) * (ρ T).ofLp x +
        ⟪v T - linTerminalVal M (μ T) (ρ T), ρ T⟫ := by
      dsimp only [ψ]; rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        simp only [PiLp.sub_apply, linTerminalVal_ofLp, RCLike.inner_apply, conj_trivial]; ring
    have hg_ll := linearized_lasryLions_monotone hg_diff (fun x ↦ (hg_lip x).continuousOn)
      hg_mono (hsol.2.2.2.1 T hT_mem) (hρ_zero T hT_mem)
    have habs := (abs_real_inner_le_norm (v T - linTerminalVal M (μ T) (ρ T)) (ρ T)).trans
      (mul_le_mul hvT_bd (hρ_le_M T hT_mem) (norm_nonneg _) hET)
    linarith only [hsplit_T, hg_ll, (neg_le_abs _).trans habs]
  let E_tot : ℝ := E_init + E_T + E_u + E_μ
  have hEtot_nn : 0 ≤ E_tot := by positivity
  have hI_bd : I_grad ≤ ((C_v + 1 + T + T * C_v) * M_ρ * E_tot +
      C_v * (1 + T) * E_tot ^ 2) / (2 * C2H) := by
    change ∫ s in a..T, dψ s ≤ -2 * C2H * I_grad + (T - a) * F_err at hmono_ψ
    have hraw : I_grad * (2 * C2H) ≤
        C_v * (M_ρ + E_T + E_u) * E_init + E_T * M_ρ + T * F_err := by
      linarith only [hftc_ψ, hmono_ψ, hψ_a, hψ_T,
        mul_le_mul_of_nonneg_right (by linarith [ha.1] : T - a ≤ T) hFerr_nn]
    have hp1 : C_v * (M_ρ + E_T + E_u) * E_init ≤ C_v * (M_ρ + E_tot) * E_tot :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp [E_tot]; linarith) hCv_pos.le)
        (by dsimp [E_tot]; linarith) hEi (by positivity)
    have hp2 : E_T * M_ρ ≤ E_tot * M_ρ :=
      mul_le_mul_of_nonneg_right (by dsimp [E_tot]; linarith) hMρ_nn
    have hp3 : T * F_err ≤ T * (E_tot * M_ρ + C_v * (M_ρ + E_tot) * E_tot) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (by dsimp [E_tot]; linarith) hMρ_nn)
        (mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp [E_tot]; linarith) hCv_pos.le)
          (by dsimp [E_tot]; linarith) hEμ (by positivity))) hT_pos.le
    exact (le_div_iff₀ (by positivity : 0 < 2 * C2H)).mpr (hraw.trans (by
      linarith only [hp1, hp2, hp3, show C_v * (M_ρ + E_tot) * E_tot + E_tot * M_ρ +
        T * (E_tot * M_ρ + C_v * (M_ρ + E_tot) * E_tot) =
        (C_v + 1 + T + T * C_v) * M_ρ * E_tot + C_v * (1 + T) * E_tot ^ 2 by ring]))
  have hMρ_quad : M_ρ ^ 2 ≤ K_ρ ^ 2 * E_tot ^ 2 := by
    have hE2 : E_init ^ 2 + E_μ ^ 2 ≤ 2 * E_tot ^ 2 := by
      dsimp only [E_tot]; nlinarith only [hEi, hET, hEu, hEμ]
    have h1 := hMρ_sq.trans (mul_le_mul_of_nonneg_left (add_le_add hE2 hI_bd) hCρ2_pos.le)
    rw [show C_ρ2 * (2 * E_tot ^ 2 +
        ((C_v + 1 + T + T * C_v) * M_ρ * E_tot + C_v * (1 + T) * E_tot ^ 2) / (2 * C2H)) =
        A_quad * E_tot ^ 2 + B_lin * M_ρ * E_tot by dsimp only [A_quad, B_lin]; ring] at h1
    have harg_nn : 0 ≤ 2 * A_quad + B_lin ^ 2 := by dsimp only [A_quad]; positivity
    have hK_sq : 2 * A_quad + B_lin ^ 2 ≤ K_ρ ^ 2 := by
      change 2 * A_quad + B_lin ^ 2 ≤ (Real.sqrt (2 * A_quad + B_lin ^ 2) + 1) ^ 2
      nlinarith only [Real.sq_sqrt harg_nn, Real.sqrt_nonneg (2 * A_quad + B_lin ^ 2)]
    linarith only [h1, sq_nonneg (M_ρ - B_lin * E_tot),
      mul_le_mul_of_nonneg_right hK_sq (sq_nonneg E_tot)]
  have hMρ_fin : M_ρ ≤ K_ρ * E_tot := by
    have hsq := Real.sqrt_le_sqrt hMρ_quad
    rwa [Real.sqrt_sq hMρ_nn, ← mul_pow, Real.sqrt_sq (by positivity)] at hsq
  refine ⟨(hv_le_all t ht).trans ((show C_v * (M_ρ + E_T + E_u) ≤ C_v * (K_ρ + 1) * E_tot by
      dsimp only [E_tot] at hMρ_fin ⊢; nlinarith only [hMρ_fin, hCv_pos, hEi, hET, hEu, hEμ]).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hEtot_nn)),
    (hρ_le_M t ht).trans (hMρ_fin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hEtot_nn))⟩

private theorem exists_linSol_with_bound {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C_lin > 0, ∀ t₀ ∈ Icc 0 M.horizon, ∀ η : ProbSimplex d, ∀ h : EuclideanSpace ℝ (Fin d),
      ∃ v ρ : ℝ → EuclideanSpace ℝ (Fin d), IsLinearizedMFGSolutionOn M t₀ η h v ρ ∧
        ∀ t ∈ Icc t₀ M.horizon, ‖v t‖ ≤ C_lin * ‖h‖ ∧ ‖ρ t‖ ≤ C_lin * ‖h‖ := by
  obtain ⟨W, _, _, R_A, B_dF, B_dg, B_dγ, _, _, _, _, _, _, _, hRA_nn, hBdF_nn, hBdg_nn, hBdγ_nn,
    _, hbox, hRA, _, _, _, _, hBdγ, _, _, _, hBdF, hBdg⟩ := extract_mfg_reg_bounds hreg
  obtain ⟨C_forced, hCf_pos, hforced⟩ := M.forced_linearized_stability hreg
  have hreg_c := hreg; obtain ⟨hT_pos, _, _, _, _, hγ, _, _, _, _, _, _, _⟩ := hreg_c
  let T := M.horizon
  let K_op : ℝ := max (2 * (d : ℝ) * R_A + Real.sqrt (d : ℝ) * B_dF)
    (2 * (d : ℝ) * B_dγ + (d : ℝ) * R_A)
  let L_ivp : ℝ≥0 := (K_op + 1).toNNReal; let expL : ℝ := Real.exp ((L_ivp : ℝ) * T)
  let C_lin : ℝ := (C_forced * (1 + Real.sqrt (d : ℝ) * B_dg) + 1) * expL + 1
  refine ⟨C_lin, by positivity, fun t₀ ht₀ η h ↦ ?_⟩
  let u := M.valueSolOn t₀ η; let μ := M.measureSolOn t₀ η
  have hsol := M.isMFGSystemSolutionOn_sol hreg ht₀ η
  let P := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let ivpField : ℝ → P → P := fun s z ↦ (linHJBField M u μ s z.1 z.2, linKFPField M u μ s z.1 z.2)
  have hivp_add : ∀ s (z₁ z₂ : P), ivpField s (z₁ + z₂) = ivpField s z₁ + ivpField s z₂ :=
    fun s z₁ z₂ ↦ Prod.ext (linHJBField_add M u μ s z₁.1 z₁.2 z₂.1 z₂.2)
      (linKFPField_add M u μ s z₁.1 z₁.2 z₂.1 z₂.2)
  have hivp_smul : ∀ s (c : ℝ) (z : P), ivpField s (c • z) = c • ivpField s z :=
    fun s c z ↦ Prod.ext (linHJBField_smul M u μ s c z.1 z.2) (linKFPField_smul M u μ s c z.1 z.2)
  have hivp_sub : ∀ s (z₁ z₂ : P), ivpField s (z₁ - z₂) = ivpField s z₁ - ivpField s z₂ :=
    fun s z₁ z₂ ↦ Prod.ext (linHJBField_sub M u μ s z₁.1 z₁.2 z₂.1 z₂.2)
      (linKFPField_sub M u μ s z₁.1 z₁.2 z₂.1 z₂.2)
  have hivp_cont : ∀ z : P, ContinuousOn (fun s ↦ ivpField s z) (Icc t₀ T) := fun _ ↦
    (continuousOn_linHJBField hreg ht₀ η continuousOn_const continuousOn_const).prodMk
      (continuousOn_linKFPField hreg ht₀ η continuousOn_const continuousOn_const)
  have hivp_norm : ∀ s ∈ Icc t₀ T, ∀ z : P, ‖ivpField s z‖ ≤ (L_ivp : ℝ) * ‖z‖ := fun s hs z ↦ by
    have hKop_nn : 0 ≤ K_op := by positivity
    rw [Real.coe_toNNReal _ (by positivity), Prod.norm_def]
    have hpair := norm_linFields_le (u := u) (μ := μ) hRA_nn hBdF_nn hBdγ_nn (hsol.2.2.2.1 s hs)
      (fun x ↦ hRA x _ (hγ x _).1) (fun x ↦ hBdF x _ (hsol.2.2.2.1 s hs))
      (fun y ↦ hBdγ y _ (hbox t₀ ht₀ η s hs y)) z.1 z.2
    rw [show max ‖z.1‖ ‖z.2‖ = ‖z‖ from rfl] at hpair
    exact (max_le hpair.1 hpair.2).trans (by nlinarith only [norm_nonneg z])
  have hivp_lip : ∀ s ∈ Icc t₀ T, LipschitzWith L_ivp (ivpField s) := fun s hs ↦
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← hivp_sub]; exact hivp_norm s hs (z₁ - z₂)
  choose Z hZ using fun z₀ : P ↦
    ODE.existsUnique_sol_on_Icc_of_lipschitz ht₀.2 hivp_cont hivp_lip z₀
  have hZ_add : ∀ z₁ z₂ : P, ∀ s ∈ Icc t₀ T, Z (z₁ + z₂) s = Z z₁ s + Z z₂ s :=
    fun z₁ z₂ _ hs ↦ ((hZ (z₁ + z₂)).2.2.2.2.2 (fun r ↦ Z z₁ r + Z z₂ r)
      ((hZ z₁).1.add (hZ z₂).1) (by simp [(hZ z₁).2.1, (hZ z₂).2.1])
      (fun r hr ↦ by rw [hivp_add]; exact ((hZ z₁).2.2.2.1 r hr).add ((hZ z₂).2.2.2.1 r hr))
      hs).symm
  have hZ_smul : ∀ (c : ℝ) (z₀ : P), ∀ s ∈ Icc t₀ T, Z (c • z₀) s = c • Z z₀ s :=
    fun c z₀ _ hs ↦ ((hZ (c • z₀)).2.2.2.2.2 (fun r ↦ c • Z z₀ r)
      ((hZ z₀).1.const_smul c) (by simp [(hZ z₀).2.1])
      (fun r hr ↦ by rw [hivp_smul]; exact ((hZ z₀).2.2.2.1 r hr).const_smul c) hs).symm
  have hZ_gr : ∀ z₀ : P, ∀ s ∈ Icc t₀ T, ‖Z z₀ s‖ ≤ ‖z₀‖ * expL := fun z₀ s hs ↦ by
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := t₀) (δ := ‖z₀‖)
      (K := L_ivp) (ε := 0) ⟨le_rfl, ht₀.2⟩ (hZ z₀).1 (hZ z₀).2.2.2.1 (by rw [(hZ z₀).2.1])
      (fun r hr ↦ by simpa only [add_zero] using hivp_norm r (Ioo_subset_Icc_self hr) (Z z₀ r)) s hs
    rw [gronwallBound_ε0, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hgr
    exact hgr.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2, ht₀.1]) L_ivp.2))
      (norm_nonneg z₀))
  have hT_mem : T ∈ Icc t₀ T := ⟨ht₀.2, le_rfl⟩
  let shootMap : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v₀ ↦ (Z (v₀, 0) T).1 - linTerminalVal M (μ T) (Z (v₀, 0) T).2
      map_add' := fun v₁ v₂ ↦ by
        rw [show ((v₁ + v₂, (0 : EuclideanSpace ℝ (Fin d))) : P) = (v₁, 0) + (v₂, 0) by simp,
          hZ_add (v₁, 0) (v₂, 0) T hT_mem, Prod.fst_add, Prod.snd_add, linTerminalVal_add]
        abel
      map_smul' := fun c v₀ ↦ by
        rw [show ((c • v₀, (0 : EuclideanSpace ℝ (Fin d))) : P) = c • (v₀, 0) by simp,
          hZ_smul c (v₀, 0) T hT_mem, Prod.smul_fst, Prod.smul_snd, linTerminalVal_smul,
          RingHom.id_apply, smul_sub] }
  let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hv₀_forced : ∀ v₀ : EuclideanSpace ℝ (Fin d), ∀ s ∈ Icc t₀ T,
      ‖(Z (v₀, 0) s).1‖ ≤ C_forced * ‖shootMap v₀‖ ∧
      ‖(Z (v₀, 0) s).2‖ ≤ C_forced * ‖shootMap v₀‖ := fun v₀ s hs ↦ by
    simpa only [zero_add, add_zero] using hforced t₀ ht₀ η (fun r ↦ (Z (v₀, 0) r).1)
      (fun r ↦ (Z (v₀, 0) r).2) 0 0 0 ‖shootMap v₀‖ 0 0 le_rfl (norm_nonneg _) le_rfl le_rfl
      (continuous_fst.comp_continuousOn (hZ (v₀, 0)).1)
      (continuous_snd.comp_continuousOn (hZ (v₀, 0)).1) continuousOn_const continuousOn_const
      (by rw [(hZ (v₀, 0)).2.1]; exact (zeroSumSubspace d).zero_mem)
      (fun _ _ ↦ (zeroSumSubspace d).zero_mem)
      (fun r hr ↦ (fstCLM.hasFDerivAt.comp_hasDerivAt r
        ((hZ (v₀, 0)).2.2.2.1 r hr)).congr_deriv (by simp [fstCLM, ivpField, u, μ]))
      (fun r hr ↦ (sndCLM.hasFDerivAt.comp_hasDerivAt r
        ((hZ (v₀, 0)).2.2.2.1 r hr)).congr_deriv (by simp [sndCLM, ivpField, u, μ]))
      (by simp [(hZ (v₀, 0)).2.1]) le_rfl (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) s hs
  have hshoot_inj : Function.Injective shootMap := fun v₁ v₂ heq ↦ by
    have h0 := (hv₀_forced (v₁ - v₂) t₀ ⟨le_rfl, ht₀.2⟩).1
    rw [(hZ (v₁ - v₂, 0)).2.1, map_sub, heq, sub_self, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  obtain ⟨v₀, hv₀_eq⟩ := LinearMap.injective_iff_surjective.mp hshoot_inj
    (linTerminalVal M (μ T) (Z (0, h) T).2 - (Z (0, h) T).1)
  let v : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (Z (v₀, h) s).1
  let ρ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (Z (v₀, h) s).2
  have hdecomp : ∀ s ∈ Icc t₀ T, Z (v₀, h) s = Z (v₀, 0) s + Z (0, h) s := fun s hs ↦ by
    rw [show ((v₀, h) : P) = (v₀, 0) + (0, h) by simp]; exact hZ_add (v₀, 0) (0, h) s hs
  refine ⟨v, ρ, ⟨ht₀.2, continuous_fst.comp_continuousOn (hZ (v₀, h)).1,
    continuous_snd.comp_continuousOn (hZ (v₀, h)).1, by simp [ρ, (hZ (v₀, h)).2.1],
    fun x ↦ ?_, fun t ht x ↦ hasDerivWithinAt_ofLp
      (fstCLM.hasFDerivAt.comp_hasDerivWithinAt t ((hZ (v₀, h)).2.2.1 t ht)) x,
    fun t ht x ↦ hasDerivWithinAt_ofLp
      (sndCLM.hasFDerivAt.comp_hasDerivWithinAt t ((hZ (v₀, h)).2.2.1 t ht)) x⟩, fun t ht ↦ ?_⟩
  · have hy := congr_arg (fun w ↦ w.ofLp x) hv₀_eq
    simp only [shootMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, linTerminalVal_ofLp] at hy
    have hdT := hdecomp T hT_mem
    have h1x : (v T).ofLp x = (Z (v₀, 0) T).1.ofLp x + (Z (0, h) T).1.ofLp x := by
      dsimp only [v]; rw [hdT]; rfl
    have h2x : ρ T = (Z (v₀, 0) T).2 + (Z (0, h) T).2 := by dsimp only [ρ]; rw [hdT]; rfl
    rw [h1x, h2x, map_add]; linarith only [hy]
  · have h0h : ‖((0, h) : P)‖ = ‖h‖ := by simp [Prod.norm_def]
    have hZh_t : ‖Z (0, h) t‖ ≤ ‖h‖ * expL := h0h ▸ hZ_gr (0, h) t ht
    have hZh_T : ‖Z (0, h) T‖ ≤ ‖h‖ * expL := h0h ▸ hZ_gr (0, h) T hT_mem
    have hterm_bd : ‖shootMap v₀‖ ≤ (1 + Real.sqrt (d : ℝ) * B_dg) * expL * ‖h‖ := by
      rw [hv₀_eq]
      have hlt : ‖linTerminalVal M (μ T) (Z (0, h) T).2‖ ≤
          Real.sqrt (d : ℝ) * B_dg * (‖h‖ * expL) := by
        rw [mul_assoc]; refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
        rw [linTerminalVal_ofLp, ← Real.norm_eq_abs]
        exact ((fderiv ℝ (M.terminalCost x) (μ T)).le_opNorm _).trans
          (mul_le_mul (hBdg x _ (hsol.2.2.2.1 T hT_mem))
            ((norm_snd_le (Z (0, h) T)).trans hZh_T) (norm_nonneg _) hBdg_nn)
      linarith only [norm_sub_le (linTerminalVal M (μ T) (Z (0, h) T).2) (Z (0, h) T).1, hlt,
        (norm_fst_le (Z (0, h) T)).trans hZh_T,
        show Real.sqrt (d : ℝ) * B_dg * (‖h‖ * expL) + ‖h‖ * expL =
          (1 + Real.sqrt (d : ℝ) * B_dg) * expL * ‖h‖ by ring]
    have hv0_t := hv₀_forced v₀ t ht
    have hv0_bd1 := hv0_t.1.trans (mul_le_mul_of_nonneg_left hterm_bd hCf_pos.le)
    have hv0_bd2 := hv0_t.2.trans (mul_le_mul_of_nonneg_left hterm_bd hCf_pos.le)
    have hd_eq := hdecomp t ht
    refine ⟨?_, ?_⟩
    · have htri : ‖v t‖ ≤ ‖(Z (v₀, 0) t).1‖ + ‖(Z (0, h) t).1‖ := by
        dsimp only [v]; rw [hd_eq]; exact norm_add_le _ _
      have h1_t : ‖(Z (0, h) t).1‖ ≤ ‖h‖ * expL := (norm_fst_le _).trans hZh_t
      dsimp only [C_lin]; nlinarith only [htri, hv0_bd1, h1_t, norm_nonneg h]
    · have htri : ‖ρ t‖ ≤ ‖(Z (v₀, 0) t).2‖ + ‖(Z (0, h) t).2‖ := by
        dsimp only [ρ]; rw [hd_eq]; exact norm_add_le _ _
      have h2_t : ‖(Z (0, h) t).2‖ ≤ ‖h‖ * expL := (norm_snd_le _).trans hZh_t
      dsimp only [C_lin]; nlinarith only [htri, hv0_bd2, h2_t, norm_nonneg h]

/-- **Existence and uniqueness of classical solutions** to the linearized forward–backward MFG BVP
on `[t₀, M.horizon]` under `IsRegularMFG M`. -/
theorem FiniteStateMFG.existsUnique_linearizedMFGSolutionOn {d : ℕ} {M : FiniteStateMFG d}
    [NeZero d] (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon)
    (η : ProbSimplex d) (h : EuclideanSpace ℝ (Fin d)) :
    ∃ v ρ : ℝ → EuclideanSpace ℝ (Fin d), IsLinearizedMFGSolutionOn M t₀ η h v ρ ∧
      ∀ v' ρ' : ℝ → EuclideanSpace ℝ (Fin d), IsLinearizedMFGSolutionOn M t₀ η h v' ρ' →
        EqOn v' v (Icc t₀ M.horizon) ∧ EqOn ρ' ρ (Icc t₀ M.horizon) := by
  obtain ⟨_, _, hex⟩ := exists_linSol_with_bound hreg
  obtain ⟨v, ρ, hsol, _⟩ := hex t₀ ht₀ η h
  obtain ⟨C_f, _, hforced⟩ := M.forced_linearized_stability hreg
  refine ⟨v, ρ, hsol, fun v' ρ' hsol' ↦ ?_⟩
  have heq := hsol.vec_eqs; have heq' := hsol'.vec_eqs
  have hzero : ∀ t ∈ Icc t₀ M.horizon, ‖v' t - v t‖ ≤ 0 ∧ ‖ρ' t - ρ t‖ ≤ 0 := fun t ht ↦ by
    simpa using hforced t₀ ht₀ η (fun s ↦ v' s - v s) (fun s ↦ ρ' s - ρ s) 0 0 0 0 0 0
      le_rfl le_rfl le_rfl le_rfl (hsol'.2.1.sub hsol.2.1) (hsol'.2.2.1.sub hsol.2.2.1)
      continuousOn_const continuousOn_const
      (by simp [hsol'.2.2.2.1, hsol.2.2.2.1, (zeroSumSubspace d).zero_mem])
      (fun _ _ ↦ (zeroSumSubspace d).zero_mem)
      (fun s hs ↦ ((heq'.2.2.2.1 s hs).sub (heq.2.2.2.1 s hs)).congr_deriv
        (by simp [linHJBField_sub]))
      (fun s hs ↦ ((heq'.2.2.2.2 s hs).sub (heq.2.2.2.2 s hs)).congr_deriv
        (by simp [linKFPField_sub]))
      (by simp [hsol'.2.2.2.1, hsol.2.2.2.1]) (by simp [heq'.1, heq.1, linTerminalVal_sub])
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) t ht
  exact ⟨fun t ht ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (hzero t ht).1),
    fun t ht ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (hzero t ht).2)⟩

/-- Canonical linearized value trajectory `v^{t₀, η, h}` on `[t₀, M.horizon]`. -/
noncomputable def FiniteStateMFG.linValueSolOn {d : ℕ} (M : FiniteStateMFG d) (t₀ : ℝ)
    (η : ProbSimplex d) (h : EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hex : ∃ v ρ, IsLinearizedMFGSolutionOn M t₀ η h v ρ then Classical.choose hex else 0

/-- Canonical linearized measure trajectory `ρ^{t₀, η, h}` on `[t₀, M.horizon]`. -/
noncomputable def FiniteStateMFG.linMeasureSolOn {d : ℕ} (M : FiniteStateMFG d) (t₀ : ℝ)
    (η : ProbSimplex d) (h : EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hex : ∃ v ρ, IsLinearizedMFGSolutionOn M t₀ η h v ρ then
    Classical.choose (Classical.choose_spec hex) else fun _ ↦ h

/-- Under `IsRegularMFG M` and `t₀ ∈ [0, M.horizon]`,
`(M.linValueSolOn t₀ η h, M.linMeasureSolOn t₀ η h)` solves `IsLinearizedMFGSolutionOn M t₀ η h`. -/
theorem FiniteStateMFG.isLinearizedMFGSolutionOn_linSol {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    (h : EuclideanSpace ℝ (Fin d)) :
    IsLinearizedMFGSolutionOn M t₀ η h (M.linValueSolOn t₀ η h) (M.linMeasureSolOn t₀ η h) := by
  classical
  obtain ⟨v, ρ, hsol, _⟩ := M.existsUnique_linearizedMFGSolutionOn hreg ht₀ η h
  have hex : ∃ v ρ, IsLinearizedMFGSolutionOn M t₀ η h v ρ := ⟨v, ρ, hsol⟩
  simp only [FiniteStateMFG.linValueSolOn, FiniteStateMFG.linMeasureSolOn, hex, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec hex)

/-- Uniqueness characterization for `linValueSolOn` and `linMeasureSolOn` on `Icc t₀ M.horizon`. -/
theorem FiniteStateMFG.eqOn_linSol_of_isLinearizedMFGSolutionOn {d : ℕ} {M : FiniteStateMFG d}
    [NeZero d] (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon)
    {η : ProbSimplex d} {h : EuclideanSpace ℝ (Fin d)} {v ρ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsLinearizedMFGSolutionOn M t₀ η h v ρ) :
    EqOn v (M.linValueSolOn t₀ η h) (Icc t₀ M.horizon) ∧
      EqOn ρ (M.linMeasureSolOn t₀ η h) (Icc t₀ M.horizon) := by
  obtain ⟨_, _, _, huniq⟩ := M.existsUnique_linearizedMFGSolutionOn hreg ht₀ η h
  have h1 := huniq v ρ hsol
  have h2 := huniq _ _ (M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η h)
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Initial condition `M.linMeasureSolOn t₀ η h t₀ = h`. -/
@[simp]
theorem FiniteStateMFG.linMeasureSolOn_init {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    (h : EuclideanSpace ℝ (Fin d)) : M.linMeasureSolOn t₀ η h t₀ = h :=
  (M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η h).2.2.2.1

/-- Terminal condition for `M.linValueSolOn t₀ η h` at `M.horizon`. -/
theorem FiniteStateMFG.linValueSolOn_horizon {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    (h : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    (M.linValueSolOn t₀ η h M.horizon).ofLp x =
      fderiv ℝ (M.terminalCost x) (M.measureSolOn t₀ η M.horizon)
        (M.linMeasureSolOn t₀ η h M.horizon) :=
  (M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η h).2.2.2.2.1 x

private theorem isLinearizedMFGSolutionOn_add {d : ℕ} {M : FiniteStateMFG d} {t₀ : ℝ}
    {η : ProbSimplex d} {h₁ h₂ : EuclideanSpace ℝ (Fin d)}
    {v₁ ρ₁ v₂ ρ₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hs₁ : IsLinearizedMFGSolutionOn M t₀ η h₁ v₁ ρ₁)
    (hs₂ : IsLinearizedMFGSolutionOn M t₀ η h₂ v₂ ρ₂) :
    IsLinearizedMFGSolutionOn M t₀ η (h₁ + h₂) (fun t ↦ v₁ t + v₂ t) (fun t ↦ ρ₁ t + ρ₂ t) :=
  ⟨hs₁.1, hs₁.2.1.add hs₂.2.1, hs₁.2.2.1.add hs₂.2.2.1, by simp [hs₁.2.2.2.1, hs₂.2.2.2.1],
    fun x ↦ by simp [PiLp.add_apply, hs₁.2.2.2.2.1 x, hs₂.2.2.2.2.1 x, map_add],
    fun t ht x ↦ hasDerivWithinAt_ofLp (((hs₁.vec_eqs.2.1 t ht).add
      (hs₂.vec_eqs.2.1 t ht)).congr_deriv (linHJBField_add M _ _ t _ _ _ _).symm) x,
    fun t ht x ↦ hasDerivWithinAt_ofLp (((hs₁.vec_eqs.2.2.1 t ht).add
      (hs₂.vec_eqs.2.2.1 t ht)).congr_deriv (linKFPField_add M _ _ t _ _ _ _).symm) x⟩

private theorem isLinearizedMFGSolutionOn_smul {d : ℕ} {M : FiniteStateMFG d} {t₀ : ℝ} (c : ℝ)
    {η : ProbSimplex d} {h : EuclideanSpace ℝ (Fin d)} {v ρ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hs : IsLinearizedMFGSolutionOn M t₀ η h v ρ) :
    IsLinearizedMFGSolutionOn M t₀ η (c • h) (fun t ↦ c • v t) (fun t ↦ c • ρ t) :=
  ⟨hs.1, hs.2.1.const_smul c, hs.2.2.1.const_smul c, by simp [hs.2.2.2.1],
    fun x ↦ by simp [PiLp.smul_apply, smul_eq_mul, hs.2.2.2.2.1 x, map_smul],
    fun t ht x ↦ hasDerivWithinAt_ofLp
      (((hs.vec_eqs.2.1 t ht).const_smul c).congr_deriv (linHJBField_smul M _ _ t c _ _).symm) x,
    fun t ht x ↦ hasDerivWithinAt_ofLp
      (((hs.vec_eqs.2.2.1 t ht).const_smul c).congr_deriv (linKFPField_smul M _ _ t c _ _).symm) x⟩

/-- Additivity of `(linValueSolOn, linMeasureSolOn)` in the initial perturbation `h`. -/
theorem FiniteStateMFG.linSolOn_add {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    (h₁ h₂ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) :
    M.linValueSolOn t₀ η (h₁ + h₂) t = M.linValueSolOn t₀ η h₁ t + M.linValueSolOn t₀ η h₂ t ∧
      M.linMeasureSolOn t₀ η (h₁ + h₂) t =
        M.linMeasureSolOn t₀ η h₁ t + M.linMeasureSolOn t₀ η h₂ t := by
  have heq := M.eqOn_linSol_of_isLinearizedMFGSolutionOn hreg ht₀ (isLinearizedMFGSolutionOn_add
    (M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η h₁)
    (M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η h₂))
  exact ⟨(heq.1 ht).symm, (heq.2 ht).symm⟩

/-- Scalar homogeneity of `(linValueSolOn, linMeasureSolOn)` in the initial perturbation `h`. -/
theorem FiniteStateMFG.linSolOn_smul {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    (c : ℝ) (h : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) :
    M.linValueSolOn t₀ η (c • h) t = c • M.linValueSolOn t₀ η h t ∧
      M.linMeasureSolOn t₀ η (c • h) t = c • M.linMeasureSolOn t₀ η h t := by
  have heq := M.eqOn_linSol_of_isLinearizedMFGSolutionOn hreg ht₀
    (isLinearizedMFGSolutionOn_smul c (M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η h))
  exact ⟨(heq.1 ht).symm, (heq.2 ht).symm⟩

/-- Vanishing of `(linValueSolOn, linMeasureSolOn)` at `h = 0`. -/
theorem FiniteStateMFG.linSolOn_zero {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) :
    M.linValueSolOn t₀ η 0 t = 0 ∧ M.linMeasureSolOn t₀ η 0 t = 0 := by
  simpa using M.linSolOn_smul hreg ht₀ η 0 0 ht

/-- Subtraction linearity of `(linValueSolOn, linMeasureSolOn)` in `h`. -/
theorem FiniteStateMFG.linSolOn_sub {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    (h₁ h₂ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) :
    M.linValueSolOn t₀ η (h₁ - h₂) t = M.linValueSolOn t₀ η h₁ t - M.linValueSolOn t₀ η h₂ t ∧
      M.linMeasureSolOn t₀ η (h₁ - h₂) t =
        M.linMeasureSolOn t₀ η h₁ t - M.linMeasureSolOn t₀ η h₂ t := by
  rw [sub_eq_add_neg]
  have ha := M.linSolOn_add hreg ht₀ η h₁ (-h₂) ht
  have hn := M.linSolOn_smul hreg ht₀ η (-1) h₂ ht
  simp only [neg_one_smul] at hn
  exact ⟨by rw [ha.1, hn.1, sub_eq_add_neg], by rw [ha.2, hn.2, sub_eq_add_neg]⟩

/-- Conservation of total coordinate sum along `M.linMeasureSolOn t₀ η h`. -/
theorem FiniteStateMFG.linMeasureSolOn_sub_init_mem_zeroSumSubspace {d : ℕ} {M : FiniteStateMFG d}
    [NeZero d] (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    (h : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc t₀ M.horizon) :
    M.linMeasureSolOn t₀ η h t - h ∈ zeroSumSubspace d := by
  have hsol := M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η h
  obtain ⟨_, _, _, _, _, hγ, _, _, _, _, _, _, _⟩ := hreg
  have hsum := ODE.sum_eq_const_of_sum_deriv_eq_zero hsol.2.2.1 hsol.vec_eqs.2.2.2.2
    (fun r _ ↦ mem_zeroSumSubspace_iff.mp (linKFPField_mem_zeroSumSubspace hγ _ _ r _ _)) t ht
  rw [mem_zeroSumSubspace_iff]
  simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hsum, hsol.2.2.2.1, sub_self]

/-- Forward invariance of `zeroSumSubspace d` under `M.linMeasureSolOn t₀ η h`. -/
theorem FiniteStateMFG.linMeasureSolOn_mem_zeroSumSubspace {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 M.horizon) (η : ProbSimplex d)
    {h : EuclideanSpace ℝ (Fin d)} (hh : h ∈ zeroSumSubspace d) {t : ℝ}
    (ht : t ∈ Icc t₀ M.horizon) : M.linMeasureSolOn t₀ η h t ∈ zeroSumSubspace d := by
  simpa using (zeroSumSubspace d).add_mem
    (M.linMeasureSolOn_sub_init_mem_zeroSumSubspace hreg ht₀ η h ht) hh

/-- **Uniform linear stability** of `(M.linValueSolOn t₀ η h, M.linMeasureSolOn t₀ η h)`. -/
theorem FiniteStateMFG.norm_linSolOn_le {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C_lin > 0, ∀ t₀ ∈ Icc 0 M.horizon, ∀ η : ProbSimplex d, ∀ h : EuclideanSpace ℝ (Fin d),
      ∀ t ∈ Icc t₀ M.horizon,
        ‖M.linValueSolOn t₀ η h t‖ ≤ C_lin * ‖h‖ ∧ ‖M.linMeasureSolOn t₀ η h t‖ ≤ C_lin * ‖h‖ := by
  obtain ⟨C_lin, hC_pos, hex⟩ := exists_linSol_with_bound hreg
  refine ⟨C_lin, hC_pos, fun t₀ ht₀ η h t ht ↦ ?_⟩
  obtain ⟨v, ρ, hsol, hbd⟩ := hex t₀ ht₀ η h
  have heq := M.eqOn_linSol_of_isLinearizedMFGSolutionOn hreg ht₀ hsol
  rw [← heq.1 ht, ← heq.2 ht]; exact hbd t ht

/-- Uniform time-Lipschitz continuity of `(M.linValueSolOn t₀ η h, M.linMeasureSolOn t₀ η h)`. -/
theorem FiniteStateMFG.linSolOn_lipschitz_time {d : ℕ} {M : FiniteStateMFG d} [NeZero d]
    (hreg : IsRegularMFG M) :
    ∃ C_tlin > 0, ∀ t₀ ∈ Icc 0 M.horizon, ∀ η : ProbSimplex d, ∀ h : EuclideanSpace ℝ (Fin d),
      ∀ s ∈ Icc t₀ M.horizon, ∀ t ∈ Icc t₀ M.horizon,
        ‖M.linValueSolOn t₀ η h s - M.linValueSolOn t₀ η h t‖ ≤ C_tlin * |s - t| * ‖h‖ ∧
        ‖M.linMeasureSolOn t₀ η h s - M.linMeasureSolOn t₀ η h t‖ ≤ C_tlin * |s - t| * ‖h‖ := by
  obtain ⟨W, _, _, R_A, B_dF, _, B_dγ, _, _, _, _, _, _, _, hRA_nn, hBdF_nn, _, hBdγ_nn, _,
    hbox, hRA, _, _, _, _, hBdγ, _, _, _, hBdF, _⟩ := extract_mfg_reg_bounds hreg
  obtain ⟨C_lin, hClin_pos, hClin⟩ := M.norm_linSolOn_le hreg
  have hreg_c := hreg; obtain ⟨_, _, _, _, _, hγ, _, _, _, _, _, _, _⟩ := hreg_c
  let K_op : ℝ := max (2 * (d : ℝ) * R_A + Real.sqrt (d : ℝ) * B_dF)
    (2 * (d : ℝ) * B_dγ + (d : ℝ) * R_A)
  have hKop_nn : 0 ≤ K_op := by positivity
  let C_tlin : ℝ := K_op * C_lin + 1
  refine ⟨C_tlin, by positivity, fun t₀ ht₀ η h s hs t ht ↦ ?_⟩
  have hsol_bg := M.isMFGSystemSolutionOn_sol hreg ht₀ η
  have hvec := (M.isLinearizedMFGSolutionOn_linSol hreg ht₀ η h).vec_eqs
  have hderiv_bd : ∀ r ∈ Icc t₀ M.horizon,
      ‖linHJBField M (M.valueSolOn t₀ η) (M.measureSolOn t₀ η) r
        (M.linValueSolOn t₀ η h r) (M.linMeasureSolOn t₀ η h r)‖ ≤ C_tlin * ‖h‖ ∧
      ‖linKFPField M (M.valueSolOn t₀ η) (M.measureSolOn t₀ η) r
        (M.linValueSolOn t₀ η h r) (M.linMeasureSolOn t₀ η h r)‖ ≤ C_tlin * ‖h‖ := fun r hr ↦ by
    have hp := norm_linFields_le (u := M.valueSolOn t₀ η) (μ := M.measureSolOn t₀ η)
      hRA_nn hBdF_nn hBdγ_nn (hsol_bg.2.2.2.1 r hr) (fun x ↦ hRA x _ (hγ x _).1)
      (fun x ↦ hBdF x _ (hsol_bg.2.2.2.1 r hr)) (fun y ↦ hBdγ y _ (hbox t₀ ht₀ η r hr y))
      (M.linValueSolOn t₀ η h r) (M.linMeasureSolOn t₀ η h r)
    have hb := hClin t₀ ht₀ η h r hr
    have hmul := mul_le_mul_of_nonneg_left (max_le hb.1 hb.2) hKop_nn
    exact ⟨(hp.1.trans hmul).trans (by dsimp [C_tlin]; nlinarith [norm_nonneg h]),
      (hp.2.trans hmul).trans (by dsimp [C_tlin]; nlinarith [norm_nonneg h])⟩
  have hv_d := ((convex_Icc t₀ M.horizon).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (C := (C_tlin * ‖h‖).toNNReal) hvec.2.1 fun r hr ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
      exact (hderiv_bd r hr).1).norm_sub_le hs ht
  have hρ_d := ((convex_Icc t₀ M.horizon).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (C := (C_tlin * ‖h‖).toNNReal) hvec.2.2.1 fun r hr ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
      exact (hderiv_bd r hr).2).norm_sub_le hs ht
  rw [Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs] at hv_d hρ_d
  exact ⟨hv_d.trans_eq (by ring), hρ_d.trans_eq (by ring)⟩


end Papers.arxiv_2602_13169
