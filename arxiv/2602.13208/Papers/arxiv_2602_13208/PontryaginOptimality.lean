module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.BileckiContraction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# First-Principles Volterra Pontryagin Optimality System

Proves Theorem 8 (`\label{Theorem8}`, `\label{bbie3}`) of Yurtoğlu et al. (`arXiv:2602.13208v1`)
from first principles under standard Lean axioms using `BileckiContraction.lean` and the
repaired Hamiltonian derivative identities in `OptimalControl.lean`:

1. **Sensitivity and integral variational inequality**: linearizes the AB Volterra state equation
   along convex control perturbations $u_\varepsilon = (1 - \varepsilon) u^* + \varepsilon u$,
   constructs nearby perturbed solutions via a tubular Bilecki ball contraction, integrates by parts
   via `MeasureTheory.integral_inner_abIntegral_eq`, and deduces the integrated variational
   inequality.
2. **Complete Volterra Pontryagin optimality system**: constructs the unique continuous
   right-sided Volterra co-state trajectory $\lambda$, proves the exact Volterra terminal algebraic
   relation $\lambda(t_f) = \frac{1-\alpha}{B} \nabla_x \mathcal{H}(x^*(t_f), u^*(t_f),
   \lambda(t_f)) \ne 0$, pointwise minimization `IsMinOn`, and the repaired optimal control
   projection formula `optimalControlProjection` for local minimizers
   (`pontryagin_optimality_system_abVolterra`) and global minimizers
   (`pontryagin_optimality_system_abVolterra_global`), quantifying optimality over **all**
   measurable admissible controls in `admissibleControls tf` (including bang-bang and piecewise
   continuous controls, without restricting comparison controls to be continuous). Joint
   non-vacuity and singularity witnesses live in `PontryaginNonvacuity.lean`.

## Main declarations

- `Papers.«arxiv-2602.13208».pontryagin_optimality_system_abVolterra`:
  first-principles Volterra Pontryagin optimality theorem under local optimality.
- `Papers.«arxiv-2602.13208».pontryagin_optimality_system_abVolterra_global`:
  global-minimizer specialization of `pontryagin_optimality_system_abVolterra`.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 6
  (`\label{sec:6}`, `\label{Theorem8}`, `\label{bbie3}`, `\label{eq36}`, `\label{eq37}`,
  `\label{eq38}`, lines 1525–1702).

## Formalization notes

See `OptimalControl.lean` (`literal_costate_eh_ne_true_partial`, `literal_bbie3_not_minimizer`,
`no_c1_costate_with_zero_terminal_value`, `volterra_costate_terminal_ne_zero`) and
`PontryaginNonvacuity.lean` (singularity when $\frac{1-\alpha}{B}\|D_x f\| \ge 1$) for the
compiled Section 6 errata that motivate the repaired right-sided Volterra adjoint formulation.
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology Pointwise

private lemma continuousOn_sum3 {f : Fin 3 → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ k : Fin 3, ContinuousOn (f k) s) :
    ContinuousOn (fun t ↦ ∑ k : Fin 3, f k t) s := by
  have h1 : ContinuousOn (fun t ↦ (f 0 t + f 1 t) + f 2 t) s := ((hf 0).add (hf 1)).add (hf 2)
  exact h1.congr fun t _ ↦ by rw [Fin.sum_univ_three]

private lemma exists_perturbed_abVolterra_near {p : MonkeypoxRates} {α B tf ρ η_err : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)} {xStar δx : ℝ → EuclideanSpace ℝ (Fin 8)}
    {uStar u : ℝ → Fin 3 → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (htf : 0 ≤ tf) (hρ : 0 < ρ)
    (hη_err : 0 < η_err)
    (hx_cont : ContinuousOn xStar (Set.Icc 0 tf)) (hu_cont : ContinuousOn uStar (Set.Icc 0 tf))
    (hx_sol : IsControlledABVolterraSolution p α B tf uStar x₀ xStar)
    (hNh : ∀ t ∈ Set.Icc 0 tf, totalHuman (xStar t) ≠ 0)
    (hNr : ∀ t ∈ Set.Icc 0 tf, totalRodent (xStar t) ≠ 0)
    (hsmall : ∀ t ∈ Set.Icc 0 tf,
      ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (uStar t)) (xStar t)‖ < 1)
    (huc : ContinuousOn u (Set.Icc 0 tf))
    (hδx_cont : ContinuousOn δx (Set.Icc 0 tf))
    (hδx_ab : ∀ t ∈ Set.Icc 0 tf, δx t = MeasureTheory.abIntegral α B 0
      (fun s ↦ fderiv ℝ (controlledDrift p α (uStar s)) (xStar s) (δx s) +
        driftControlBilin (fun k ↦ u s k - uStar s k) (xStar s)) t) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      ∃ x_ε : ℝ → EuclideanSpace ℝ (Fin 8), ContinuousOn x_ε (Set.Icc 0 tf) ∧
        IsControlledABVolterraSolution p α B tf ((1 - ε) • uStar + ε • u) x₀ x_ε ∧
        (∀ t ∈ Set.Icc 0 tf, ‖x_ε t - xStar t‖ ≤ ρ) ∧
        (∀ t ∈ Set.Icc 0 tf, ‖x_ε t - xStar t - ε • δx t‖ ≤ ε * η_err) := by
  obtain ⟨r₀, _, hr₀_tube⟩ := exists_tube_pos_radius htf hx_cont hNh hNr
  let Kset : Set (EuclideanSpace ℝ (Fin 8)) :=
    (xStar '' Set.Icc 0 tf) + Metric.closedBall (0 : EuclideanSpace ℝ (Fin 8)) (r₀ / 2)
  have hK_cpct : IsCompact Kset :=
    (isCompact_Icc.image_of_continuousOn hx_cont).add (isCompact_closedBall _ _)
  have hK_nz : ∀ y ∈ Kset, totalHuman y ≠ 0 ∧ totalRodent y ≠ 0 := by
    rintro y ⟨x, hx, d, hd, rfl⟩; obtain ⟨t, ht, rfl⟩ := hx
    exact hr₀_tube t ht (xStar t + d) (by
      rw [add_sub_cancel_left]; exact (mem_closedBall_zero_iff.mp hd).trans (by linarith))
  have hF0_cont : ContinuousOn (fun y ↦ fderiv ℝ (controlledDrift p α 0) y) Kset := fun y hy ↦
    (ContDiffAt.fderiv_right_succ (n := (1 : ℕ))
      (contDiffAt_controlledDrift_zero p α (hK_nz y hy).1
        (hK_nz y hy).2)).continuousAt.continuousWithinAt
  have hF0_unif := hK_cpct.uniformContinuousOn_of_continuous hF0_cont
  let du : ℝ → Fin 3 → ℝ := fun s k ↦ u s k - uStar s k
  have hdu_cont : ContinuousOn du (Set.Icc 0 tf) := huc.sub hu_cont
  obtain ⟨tu, _, hdu_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr htf⟩
    (continuous_norm.comp_continuousOn hdu_cont)
  let Mdu : ℝ := ‖du tu‖ + 1
  have hdu_le_Mdu : ∀ s ∈ Set.Icc 0 tf, ‖du s‖ ≤ Mdu := fun s hs ↦
    (isMaxOn_iff.mp hdu_max s hs).trans (le_add_of_nonneg_right zero_le_one)
  let C_b : ℝ := ‖driftControlBilin‖
  have hA_cont :=
    continuousOn_fderiv_controlledDrift (p := p) (α := α) hx_cont hu_cont hNh hNr
  have hbu_cont : ContinuousOn (fun s ↦ driftControlBilin (du s) (xStar s)) (Set.Icc 0 tf) :=
    (driftControlBilin.continuous.comp_continuousOn hdu_cont).clm_apply hx_cont
  obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr htf⟩
    (continuous_norm.comp_continuousOn hA_cont)
  let L₀ : ℝ := ‖fderiv ℝ (controlledDrift p α (uStar t₀)) (xStar t₀)‖
  obtain ⟨K, hK_pos, δ, hδ_pos, q, hq_lt1, _, hq_bound⟩ :=
    choose_bilecki_params hα0 hα1 hB htf (norm_nonneg _) (hsmall t₀ ht₀)
  let C_bk : ℝ :=
    (1 - α) / B + (α / B) * (δ ^ α + Real.exp (-K * δ) * tf ^ α) / Real.Gamma (α + 1)
  have hC_bk_pos : 0 < C_bk := by
    have : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have : 0 < 1 - α := sub_pos.mpr hα1; positivity
  let q_eff : ℝ := (1 + q) / 2
  have hq_eff_lt1 : q_eff < 1 := by dsimp [q_eff]; linarith
  have hq_eff_nn : 0 ≤ q_eff := by dsimp [q_eff]; positivity
  let η_lip : ℝ := (1 - q) / (2 * C_bk)
  have hη_lip_pos : 0 < η_lip := div_pos (sub_pos.mpr hq_lt1) (by positivity)
  let xStarC : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) := mkContIcc xStar hx_cont
  let M_du : ℝ := C_b * (‖xStarC‖ + r₀ / 2) * Mdu + 1
  have hM_du_pos : 0 < M_du := by positivity
  let M_scale : ℝ :=
    ((C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)) * C_bk / (1 - q)) * Real.exp (K * tf) + 1
  have hM_scale_pos : 0 < M_scale := by
    have := sub_pos.mpr hq_eff_lt1; have := sub_pos.mpr hq_lt1; positivity
  let η_step : ℝ := min η_lip (η_err / M_scale)
  have hη_step_pos : 0 < η_step := lt_min hη_lip_pos (div_pos hη_err hM_scale_pos)
  have hη_step_le_lip : η_step ≤ η_lip := min_le_left _ _
  obtain ⟨γ₀, hγ₀_pos, hF0_Lip⟩ := Metric.uniformContinuousOn_iff.mp hF0_unif
    (η_step / 2) (by positivity)
  let r_raw : ℝ := min (min (r₀ / 2) ρ) (min (γ₀ / 2) (r₀ / 2))
  let r_ball : ℝ := Real.exp (-K * tf) * r_raw
  have hr_raw_pos : 0 < r_raw :=
    lt_min (lt_min (by positivity) hρ) (lt_min (by positivity) (by positivity))
  have hr_ball_pos : 0 < r_ball := mul_pos (Real.exp_pos _) hr_raw_pos
  have hball_tube : ∀ f : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)),
      bileckiDist tf K f xStarC ≤ r_ball → ∀ s : Set.Icc (0 : ℝ) tf,
      ‖f s - xStar s.1‖ ≤ r₀ / 2 ∧ ‖f s - xStar s.1‖ ≤ ρ ∧
      ‖f s - xStar s.1‖ ≤ γ₀ / 2 := fun f hf s ↦ by
    have hd := (exp_mul_dist_le_bileckiDist htf hK_pos.le f xStarC).trans hf
    have hdp : dist f xStarC ≤ r_raw := by
      rwa [show r_ball = Real.exp (-K * tf) * r_raw from rfl,
        mul_le_mul_iff_right₀ (Real.exp_pos _)] at hd
    have hs : ‖f s - xStar s.1‖ ≤ r_raw := by
      rw [← dist_eq_norm]
      have hxs : xStarC s = xStar s.1 := mkContIcc_apply xStar hx_cont s
      rw [← hxs]
      exact (ContinuousMap.dist_apply_le_dist s).trans hdp
    exact ⟨hs.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hs.trans ((min_le_left _ _).trans (min_le_right _ _)),
      hs.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hball_nz : ∀ f : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)),
      bileckiDist tf K f xStarC ≤ r_ball → ∀ s : Set.Icc (0 : ℝ) tf,
      totalHuman (f s) ≠ 0 ∧ totalRodent (f s) ≠ 0 := fun f hf s ↦
    hK_nz (f s) ⟨xStar s.1, Set.mem_image_of_mem xStar s.2, f s - xStar s.1,
      mem_closedBall_zero_iff.mpr (hball_tube f hf s).1, by abel⟩
  let M_lip_diff : ℝ := C_b * Mdu + 1
  have hM_lip_pos : 0 < M_lip_diff := by positivity
  let ε₀ : ℝ :=
    min (r_ball * (1 - q_eff) / (C_bk * M_du + 1)) (min (η_step / (2 * M_lip_diff)) 1)
  have hε₀_pos : 0 < ε₀ := lt_min (div_pos (mul_pos hr_ball_pos (sub_pos.mpr hq_eff_lt1))
    (by positivity)) (lt_min (div_pos hη_step_pos (by positivity)) one_pos)
  refine ⟨ε₀, hε₀_pos, fun ε hε0 hεε₀ ↦ ?_⟩
  let uε : ℝ → Fin 3 → ℝ := ((1 - ε) • uStar + ε • u)
  have huε_cont : ContinuousOn uε (Set.Icc 0 tf) :=
    (continuousOn_const.smul hu_cont).add (continuousOn_const.smul huc)
  have huε_sub : ∀ s k, uε s k - uStar s k = ε * du s k := fun s k ↦ by
    simp only [uε, du, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h_bilin_ctrl : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 8)),
      controlledDrift p α (uε s) y - controlledDrift p α (uStar s) y =
        ε • driftControlBilin (du s) y := fun s y ↦ by
    rw [controlledDrift_eq_zero_add_bilin p α (uε s) y,
      controlledDrift_eq_zero_add_bilin p α (uStar s) y, add_sub_add_left_eq_sub,
      ← sub_apply, ← map_sub]
    rw [show uε s - uStar s = ε • du s from by
      ext k; simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using huε_sub s k, map_smul]
    simp only [smul_apply]
  have h_diff_ball_lip : ∀ f g : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)),
      bileckiDist tf K f xStarC ≤ r_ball → bileckiDist tf K g xStarC ≤ r_ball →
      ∀ s : Set.Icc (0 : ℝ) tf,
      ‖(controlledDrift p α (uε s.1) (f s) - controlledDrift p α (uε s.1) (g s)) -
        fderiv ℝ (controlledDrift p α (uStar s.1)) (xStar s.1) (f s - g s)‖ ≤
        η_step * ‖f s - g s‖ := fun f g hf hg s ↦ by
    let B_ball : Set (EuclideanSpace ℝ (Fin 8)) :=
      Metric.closedBall (xStar s.1) (min (r₀ / 2) (γ₀ / 2))
    have hfg_diff : ∀ z ∈ B_ball, DifferentiableAt ℝ
        (fun y ↦ controlledDrift p α (uε s.1) y -
          fderiv ℝ (controlledDrift p α (uStar s.1)) (xStar s.1) y) z := fun z hz ↦ by
      have hzK : z ∈ Kset := ⟨xStar s.1, Set.mem_image_of_mem xStar s.2, z - xStar s.1,
        mem_closedBall_zero_iff.mpr ((mem_closedBall_iff_norm.mp hz).trans (min_le_left _ _)),
        by abel⟩
      exact (differentiableAt_controlledDrift p α (uε s.1)
        (hK_nz z hzK).1 (hK_nz z hzK).2).1.sub
        (fderiv ℝ (controlledDrift p α (uStar s.1)) (xStar s.1)).differentiableAt
    have hfg_bd : ∀ z ∈ B_ball, ‖fderiv ℝ
        (fun y ↦ controlledDrift p α (uε s.1) y -
          fderiv ℝ (controlledDrift p α (uStar s.1)) (xStar s.1) y) z‖ ≤ η_step := fun z hz ↦ by
      have hz_norm := mem_closedBall_iff_norm.mp hz
      have hzK : z ∈ Kset := ⟨xStar s.1, Set.mem_image_of_mem xStar s.2, z - xStar s.1,
        mem_closedBall_zero_iff.mpr (hz_norm.trans (min_le_left _ _)), by abel⟩
      have hK_x : xStar s.1 ∈ Kset :=
        ⟨xStar s.1, Set.mem_image_of_mem xStar s.2, 0,
          Metric.mem_closedBall_self (le_of_lt (by positivity)), add_zero _⟩
      have hd1 := (differentiableAt_controlledDrift p α (uε s.1)
        (hK_nz z hzK).1 (hK_nz z hzK).2).1.hasFDerivAt
      have hd2 := ContinuousLinearMap.hasFDerivAt
        (fderiv ℝ (controlledDrift p α (uStar s.1)) (xStar s.1)) (x := z)
      have hsub_fd : HasFDerivAt
          (fun y ↦ controlledDrift p α (uε s.1) y -
            (fderiv ℝ (controlledDrift p α (uStar s.1)) (xStar s.1)) y)
          (fderiv ℝ (controlledDrift p α (uε s.1)) z -
            fderiv ℝ (controlledDrift p α (uStar s.1)) (xStar s.1)) z := hd1.sub hd2
      rw [hsub_fd.fderiv,
        (differentiableAt_controlledDrift p α (uε s.1) (hK_nz z hzK).1 (hK_nz z hzK).2).2,
        (differentiableAt_controlledDrift p α (uStar s.1) (hNh s.1 s.2) (hNr s.1 s.2)).2,
        show fderiv ℝ (controlledDrift p α 0) z + driftControlBilin (uε s.1) -
            (fderiv ℝ (controlledDrift p α 0) (xStar s.1) + driftControlBilin (uStar s.1)) =
          (fderiv ℝ (controlledDrift p α 0) z - fderiv ℝ (controlledDrift p α 0) (xStar s.1)) +
            driftControlBilin (uε s.1 - uStar s.1) from by rw [map_sub]; abel]
      have h1 : ‖fderiv ℝ (controlledDrift p α 0) z -
          fderiv ℝ (controlledDrift p α 0) (xStar s.1)‖ ≤ η_step / 2 := by
        rw [← dist_eq_norm]
        exact (hF0_Lip z hzK (xStar s.1) hK_x (by
          rw [dist_eq_norm]; linarith [hz_norm.trans (min_le_right _ _)])).le
      have h2 : ‖driftControlBilin (uε s.1 - uStar s.1)‖ ≤ η_step / 2 := by
        have hsub : uε s.1 - uStar s.1 = ε • du s.1 := by
          ext k; simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using huε_sub s.1 k
        rw [hsub, map_smul, norm_smul, Real.norm_of_nonneg hε0]
        calc ε * ‖driftControlBilin (du s.1)‖
            ≤ ε * (C_b * Mdu) := mul_le_mul_of_nonneg_left
                ((driftControlBilin.le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left (hdu_le_Mdu s.1 s.2) (norm_nonneg _))) hε0
          _ ≤ ε * M_lip_diff := by nlinarith [hε0]
          _ ≤ (η_step / (2 * M_lip_diff)) * M_lip_diff :=
              mul_le_mul_of_nonneg_right (hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
                hM_lip_pos.le
          _ = η_step / 2 := by field_simp [hM_lip_pos.ne']
      exact (norm_add_le _ _).trans (by linarith)
    have h_mvt := (convex_closedBall (xStar s.1)
        (min (r₀ / 2) (γ₀ / 2))).norm_image_sub_le_of_norm_fderiv_le hfg_diff hfg_bd
      (mem_closedBall_iff_norm.mpr (le_min (hball_tube g hg s).1 (hball_tube g hg s).2.2))
      (mem_closedBall_iff_norm.mpr (le_min (hball_tube f hf s).1 (hball_tube f hf s).2.2))
    exact le_of_eq_of_le (by congr 1; rw [map_sub]; abel) h_mvt
  let retract : ℝ → EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8) := fun s y ↦
    xStar s + (min 1 ((r₀ / 2) / max (‖y - xStar s‖) (r₀ / 2))) • (y - xStar s)
  have hretract_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 8) ↦ retract q.1 q.2)
      (Set.Icc 0 tf ×ˢ Set.univ) := by
    have hxs := hx_cont.comp (continuousOn_fst :
        ContinuousOn (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 8) → ℝ) (Set.Icc 0 tf ×ˢ Set.univ))
      (fun q (hq : q ∈ Set.Icc 0 tf ×ˢ Set.univ) ↦ hq.1)
    have hdiff := continuousOn_snd.sub hxs
    have hden : ∀ q ∈ Set.Icc 0 tf ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 8))),
        max ‖q.2 - xStar q.1‖ (r₀ / 2) ≠ 0 := fun _ _ ↦ by
      have : 0 < r₀ / 2 := by positivity
      exact (lt_max_of_lt_right this).ne'
    exact hxs.add ((continuousOn_const.inf (continuousOn_const.div
      ((continuous_norm.comp_continuousOn hdiff).sup continuousOn_const) hden)).smul hdiff)
  have hretract_tube : ∀ s ∈ Set.Icc 0 tf, ∀ y : EuclideanSpace ℝ (Fin 8),
      ‖retract s y - xStar s‖ ≤ r₀ / 2 := fun s _ y ↦ by
    dsimp [retract]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (le_min zero_le_one (div_nonneg (by positivity) (le_max_of_le_right (by positivity))))]
    by_cases hy : ‖y - xStar s‖ ≤ r₀ / 2
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (by linarith)
    · push Not at hy
      have hm : max ‖y - xStar s‖ (r₀ / 2) = ‖y - xStar s‖ := max_eq_left hy.le
      calc min 1 ((r₀ / 2) / max ‖y - xStar s‖ (r₀ / 2)) * ‖y - xStar s‖
          ≤ ((r₀ / 2) / ‖y - xStar s‖) * ‖y - xStar s‖ :=
            mul_le_mul_of_nonneg_right (by rw [hm]; exact min_le_right _ _) (norm_nonneg _)
        _ = r₀ / 2 := div_mul_cancel₀ _ (by linarith)
  have hretract_eq : ∀ f : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)),
      bileckiDist tf K f xStarC ≤ r_ball → ∀ s ∈ Set.Icc 0 tf,
      retract s (evalIcc tf htf f s) = evalIcc tf htf f s := fun f hf s hs ↦ by
    rw [evalIcc_apply_mem htf f hs]
    dsimp [retract]
    have hm : max ‖f ⟨s, hs⟩ - xStar s‖ (r₀ / 2) = r₀ / 2 :=
      max_eq_right (hball_tube f hf ⟨s, hs⟩).1
    have hr2 : 0 < r₀ / 2 := by positivity
    rw [hm, div_self hr2.ne', min_self, one_smul, add_sub_cancel]
  let op_ε : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) →
      C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) := fun f ↦
    mkContIcc (fun t ↦ x₀ + MeasureTheory.abIntegral α B 0
        (fun s ↦ controlledDrift p α (uε s) (retract s (evalIcc tf htf f s))) t)
      (continuousOn_const.add (MeasureTheory.ContinuousOn.abIntegral hα0 htf
        (continuousOn_controlledDrift_comp_Icc
          (hretract_cont.comp (continuousOn_id.prodMk (continuousOn_evalIcc htf f))
            fun s hs ↦ ⟨hs, trivial⟩) huε_cont
          (fun s hs ↦ (hr₀_tube s hs _ ((hretract_tube s hs (evalIcc tf htf f s)).trans
            (by linarith : r₀ / 2 ≤ r₀))).1)
          (fun s hs ↦ (hr₀_tube s hs _ ((hretract_tube s hs (evalIcc tf htf f s)).trans
            (by linarith : r₀ / 2 ≤ r₀))).2))))
  have hop_xStar : ∀ t : Set.Icc (0 : ℝ) tf, op_ε xStarC t - xStarC t =
      ε • MeasureTheory.abIntegral α B 0
        (fun s ↦ driftControlBilin (du s) (xStar s)) t.1 := by
    intro t
    have hre : ∀ s ∈ Set.Icc 0 tf, retract s (evalIcc tf htf xStarC s) = xStar s := fun s hs ↦
      (hretract_eq xStarC (by rw [bileckiDist_self htf hK_pos.le]; exact hr_ball_pos.le) s hs).trans
        ((evalIcc_apply_mem htf xStarC hs).trans (mkContIcc_apply xStar hx_cont ⟨s, hs⟩))
    have hc1 := continuousOn_controlledDrift_comp_Icc (p := p) (α := α) hx_cont huε_cont hNh hNr
    have hc2 := continuousOn_controlledDrift_comp_Icc (p := p) (α := α) hx_cont hu_cont hNh hNr
    have h_ab1 := MeasureTheory.abIntegral_congr (α := α) (B := B) (a := 0) (t := t.1)
      (congrArg (controlledDrift p α (uε t.1)) (hre t.1 t.2)) fun s hs ↦
        congrArg (controlledDrift p α (uε s)) (hre s ⟨hs.1.le, hs.2.le.trans t.2.2⟩)
    dsimp [op_ε, xStarC]; rw [mkContIcc_apply, mkContIcc_apply]
    rw [h_ab1]; conv_lhs => rhs; rw [(isControlledABVolterraSolution_iff.mp hx_sol).2 t.1 t.2]
    have h_ab_diff : MeasureTheory.abIntegral α B 0 (fun s ↦
          controlledDrift p α (uε s) (xStar s) - controlledDrift p α (uStar s) (xStar s)) t.1 =
        MeasureTheory.abIntegral α B 0 (fun s ↦
          controlledDrift p α (uε s) (xStar s)) t.1 -
        MeasureTheory.abIntegral α B 0 (fun s ↦
          controlledDrift p α (uStar s) (xStar s)) t.1 := by
      have hsub := MeasureTheory.abIntegral_sub (B := B)
        ((hc1.mono (Icc_subset_Icc_right t.2.2)).riemannLiouvilleIntegrable hα0)
        ((hc2.mono (Icc_subset_Icc_right t.2.2)).riemannLiouvilleIntegrable hα0)
      exact (MeasureTheory.abIntegral_congr rfl fun s _ ↦ (Pi.sub_apply
        (fun θ ↦ controlledDrift p α (uε θ) (xStar θ))
        (fun θ ↦ controlledDrift p α (uStar θ) (xStar θ)) s).symm).trans hsub
    rw [add_sub_add_left_eq_sub, ← h_ab_diff,
      MeasureTheory.abIntegral_congr (h_bilin_ctrl t.1 (xStar t.1))
        fun s _ ↦ h_bilin_ctrl s (xStar s)]
    exact MeasureTheory.abIntegral_const_smul α B 0 ε _ t.1
  have hcenter_bd : bileckiDist tf K (op_ε xStarC) xStarC ≤ C_bk * (ε * M_du) := by
    rw [bileckiDist_le_iff htf hK_pos.le]; intro t
    rw [hop_xStar t, norm_smul, Real.norm_of_nonneg hε0]
    have hbd_bu : ∀ s ∈ Set.Icc 0 tf, ‖driftControlBilin (du s) (xStar s)‖ ≤
        M_du * Real.exp (K * s) := fun s hs ↦ by
      have hxs_bd : ‖xStar s‖ ≤ ‖xStarC‖ := by
        simpa [xStarC] using ContinuousMap.norm_coe_le_norm xStarC ⟨s, hs⟩
      have h1 : ‖driftControlBilin (du s) (xStar s)‖ ≤ C_b * (‖xStarC‖ + r₀ / 2) * Mdu := by
        calc ‖driftControlBilin (du s) (xStar s)‖
            ≤ ‖driftControlBilin (du s)‖ * ‖xStar s‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C_b * ‖du s‖) * ‖xStar s‖ := mul_le_mul_of_nonneg_right
              (driftControlBilin.le_opNorm _) (norm_nonneg _)
          _ ≤ (C_b * Mdu) * (‖xStarC‖ + r₀ / 2) := mul_le_mul
              (mul_le_mul_of_nonneg_left (hdu_le_Mdu s hs) (norm_nonneg _))
              (by linarith) (norm_nonneg _) (by positivity)
          _ = C_b * (‖xStarC‖ + r₀ / 2) * Mdu := by ring
      exact (h1.trans (by dsimp [M_du]; linarith)).trans (le_mul_of_one_le_right hM_du_pos.le
        (Real.one_le_exp (mul_nonneg hK_pos.le hs.1)))
    have h_ab_bd := abIntegral_bilecki_bound hα0 hB htf hK_pos.le hM_du_pos.le δ hδ_pos
      hbu_cont hbd_bu t.1 t.2
    rw [abs_of_pos (sub_pos.mpr hα1)] at h_ab_bd
    calc Real.exp (-K * t.1) * (ε * ‖MeasureTheory.abIntegral α B 0 _ t.1‖)
        = ε * (Real.exp (-K * t.1) * ‖MeasureTheory.abIntegral α B 0 _ t.1‖) := by ring
      _ ≤ ε * (M_du * C_bk) := mul_le_mul_of_nonneg_left h_ab_bd hε0
      _ = C_bk * (ε * M_du) := by ring
  have hcenter : bileckiDist tf K (op_ε xStarC) xStarC ≤ (1 - q_eff) * r_ball := by
    refine hcenter_bd.trans ?_
    have hmul := (le_div_iff₀ (by positivity : 0 < C_bk * M_du + 1)).mp
      (hεε₀.trans (min_le_left _ _))
    nlinarith [mul_nonneg hC_bk_pos.le hM_du_pos.le, hε0]
  have hcontract : ∀ f g, bileckiDist tf K f xStarC ≤ r_ball →
      bileckiDist tf K g xStarC ≤ r_ball →
      bileckiDist tf K (op_ε f) (op_ε g) ≤ q_eff * bileckiDist tf K f g := fun f g hf hg ↦ by
    rw [bileckiDist_le_iff htf hK_pos.le]; intro t
    have hf_cont := continuousOn_controlledDrift_comp_Icc (p := p) (α := α)
      (continuousOn_evalIcc htf f) huε_cont
      (fun s hs ↦ by rw [evalIcc_apply_mem htf f hs]; exact (hball_nz f hf ⟨s, hs⟩).1)
      (fun s hs ↦ by rw [evalIcc_apply_mem htf f hs]; exact (hball_nz f hf ⟨s, hs⟩).2)
    have hg_cont := continuousOn_controlledDrift_comp_Icc (p := p) (α := α)
      (continuousOn_evalIcc htf g) huε_cont
      (fun s hs ↦ by rw [evalIcc_apply_mem htf g hs]; exact (hball_nz g hg ⟨s, hs⟩).1)
      (fun s hs ↦ by rw [evalIcc_apply_mem htf g hs]; exact (hball_nz g hg ⟨s, hs⟩).2)
    have hsub_eq : op_ε f t - op_ε g t = MeasureTheory.abIntegral α B 0
        (fun s ↦ controlledDrift p α (uε s) (evalIcc tf htf f s) -
          controlledDrift p α (uε s) (evalIcc tf htf g s)) t.1 := by
      have hc1 := MeasureTheory.abIntegral_congr (α := α) (B := B) (a := 0) (t := t.1)
        (congrArg (controlledDrift p α (uε t.1)) (hretract_eq f hf t.1 t.2)) fun s hs ↦
          congrArg (controlledDrift p α (uε s))
            (hretract_eq f hf s ⟨hs.1.le, hs.2.le.trans t.2.2⟩)
      have hc2 := MeasureTheory.abIntegral_congr (α := α) (B := B) (a := 0) (t := t.1)
        (congrArg (controlledDrift p α (uε t.1)) (hretract_eq g hg t.1 t.2)) fun s hs ↦
          congrArg (controlledDrift p α (uε s))
            (hretract_eq g hg s ⟨hs.1.le, hs.2.le.trans t.2.2⟩)
      dsimp [op_ε]; rw [mkContIcc_apply, mkContIcc_apply]
      rw [add_sub_add_left_eq_sub, hc1, hc2, ← MeasureTheory.abIntegral_sub
        ((hf_cont.mono (Icc_subset_Icc_right t.2.2)).riemannLiouvilleIntegrable hα0)
        ((hg_cont.mono (Icc_subset_Icc_right t.2.2)).riemannLiouvilleIntegrable hα0)]
      exact MeasureTheory.abIntegral_congr rfl fun _ _ ↦ rfl
    have hbound_diff : ∀ s ∈ Set.Icc 0 tf,
        ‖controlledDrift p α (uε s) (evalIcc tf htf f s) -
          controlledDrift p α (uε s) (evalIcc tf htf g s)‖ ≤
        ((L₀ + η_lip) * bileckiDist tf K f g) * Real.exp (K * s) := fun s hs ↦ by
      rw [evalIcc_apply_mem htf f hs, evalIcc_apply_mem htf g hs]
      have htri := norm_le_add_norm_add
        (controlledDrift p α (uε s) (f ⟨s, hs⟩) - controlledDrift p α (uε s) (g ⟨s, hs⟩))
        (-fderiv ℝ (controlledDrift p α (uStar s)) (xStar s) (f ⟨s, hs⟩ - g ⟨s, hs⟩))
      rw [norm_neg] at htri
      have h_lip1 : ‖(controlledDrift p α (uε s) (f ⟨s, hs⟩) -
            controlledDrift p α (uε s) (g ⟨s, hs⟩)) +
          -fderiv ℝ (controlledDrift p α (uStar s)) (xStar s) (f ⟨s, hs⟩ - g ⟨s, hs⟩)‖ ≤
          η_lip * ‖f ⟨s, hs⟩ - g ⟨s, hs⟩‖ := by
        have hstep := (h_diff_ball_lip f g hf hg ⟨s, hs⟩).trans
          (mul_le_mul_of_nonneg_right hη_step_le_lip (norm_nonneg _))
        rw [sub_eq_add_neg] at hstep; exact hstep
      have h_lip2 : ‖fderiv ℝ (controlledDrift p α (uStar s)) (xStar s)
          (f ⟨s, hs⟩ - g ⟨s, hs⟩)‖ ≤ L₀ * ‖f ⟨s, hs⟩ - g ⟨s, hs⟩‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (isMaxOn_iff.mp ht₀_max s hs) (norm_nonneg _))
      have hn : ‖controlledDrift p α (uε s) (f ⟨s, hs⟩) -
            controlledDrift p α (uε s) (g ⟨s, hs⟩)‖ ≤
          (L₀ + η_lip) * ‖f ⟨s, hs⟩ - g ⟨s, hs⟩‖ := by
        linarith
      have hexp : Real.exp (-K * s) * Real.exp (K * s) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      calc _ ≤ (L₀ + η_lip) * ‖f ⟨s, hs⟩ - g ⟨s, hs⟩‖ := hn
        _ = (L₀ + η_lip) * (Real.exp (-K * s) * ‖f ⟨s, hs⟩ - g ⟨s, hs⟩‖) * Real.exp (K * s) := by
            linear_combination -(L₀ + η_lip) * ‖f ⟨s, hs⟩ - g ⟨s, hs⟩‖ * hexp
        _ ≤ ((L₀ + η_lip) * bileckiDist tf K f g) * Real.exp (K * s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (term_le_bileckiDist hK_pos.le f g ⟨s, hs⟩) (by positivity)) (Real.exp_nonneg _)
    have hbd := abIntegral_bilecki_bound hα0 hB htf hK_pos.le
      (mul_nonneg (by positivity) (bileckiDist_nonneg htf hK_pos.le f g)) δ hδ_pos
      (hf_cont.sub hg_cont) hbound_diff t.1 t.2
    rw [abs_of_pos (sub_pos.mpr hα1)] at hbd; rw [hsub_eq]
    have hq_eta : (L₀ + η_lip) * C_bk ≤ q_eff := by
      calc (L₀ + η_lip) * C_bk = L₀ * C_bk + η_lip * C_bk := by ring
        _ ≤ q + (1 - q) / 2 := add_le_add hq_bound
            (by dsimp [η_lip]; field_simp [hC_bk_pos.ne']; linarith)
        _ = q_eff := by dsimp [q_eff]; ring
    exact hbd.trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right hq_eta (bileckiDist_nonneg htf hK_pos.le f g)))
  obtain ⟨f_ε, hfε_mem, hfε_fix, hfε_bd, _⟩ := existsUnique_fixedPoint_bileckiBall
    htf hK_pos.le hq_eff_nn hq_eff_lt1 hr_ball_pos.le xStarC op_ε hcenter hcontract
  let x_ε := evalIcc tf htf f_ε
  have hxε_cont : ContinuousOn x_ε (Set.Icc 0 tf) := continuousOn_evalIcc htf f_ε
  have hxε_sol : IsControlledABVolterraSolution p α B tf uε x₀ x_ε := by
    rw [isControlledABVolterraSolution_iff]
    refine ⟨hxε_cont, fun t ht ↦ ?_⟩
    have hfix_t := congrArg (fun φ : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) ↦ φ ⟨t, ht⟩)
      hfε_fix
    dsimp [op_ε] at hfix_t; rw [mkContIcc_apply] at hfix_t
    have hc_eq := MeasureTheory.abIntegral_congr (α := α) (B := B) (a := 0) (t := t)
      (congrArg (controlledDrift p α (uε t)) (hretract_eq f_ε hfε_mem t ht)) fun s hs ↦
        congrArg (controlledDrift p α (uε s))
          (hretract_eq f_ε hfε_mem s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    dsimp [x_ε]; rw [evalIcc_apply_mem htf f_ε ht]
    exact hfix_t.symm.trans (congrArg (x₀ + ·) hc_eq)
  have hxε_norm_bd : ∀ t ∈ Set.Icc 0 tf,
      ‖x_ε t - xStar t‖ ≤ (C_bk * (ε * M_du) / (1 - q_eff)) * Real.exp (K * t) := fun t ht ↦ by
    dsimp [x_ε]; rw [evalIcc_apply_mem htf f_ε ht]
    have hbd1 : Real.exp (-K * t) * ‖f_ε ⟨t, ht⟩ - xStar t‖ ≤
        C_bk * (ε * M_du) / (1 - q_eff) := by
      have hdiv : bileckiDist tf K f_ε xStarC ≤ C_bk * (ε * M_du) / (1 - q_eff) :=
        (le_div_iff₀ (sub_pos.mpr hq_eff_lt1)).mpr
          (by rw [mul_comm]; exact hfε_bd.trans hcenter_bd)
      have ht1 := (term_le_bileckiDist hK_pos.le f_ε xStarC ⟨t, ht⟩).trans hdiv
      dsimp [xStarC] at ht1; rw [mkContIcc_apply] at ht1; exact ht1
    calc ‖f_ε ⟨t, ht⟩ - xStar t‖
        = Real.exp (K * t) * (Real.exp (-K * t) * ‖f_ε ⟨t, ht⟩ - xStar t‖) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (K * t) * (C_bk * (ε * M_du) / (1 - q_eff)) :=
            mul_le_mul_of_nonneg_left hbd1 (Real.exp_nonneg _)
      _ = _ := by ring
  let rC : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8)) :=
    mkContIcc (fun t ↦ x_ε t - xStar t - ε • δx t)
      ((hxε_cont.sub hx_cont).sub ((continuousOn_const (c := ε)).smul hδx_cont))
  have hrC_eq : ∀ s ∈ Set.Icc 0 tf,
      x_ε s - xStar s - ε • δx s = MeasureTheory.abIntegral α B 0 (fun θ ↦
        (controlledDrift p α (uε θ) (x_ε θ) - controlledDrift p α (uε θ) (xStar θ) -
          fderiv ℝ (controlledDrift p α (uStar θ)) (xStar θ) (x_ε θ - xStar θ)) +
        fderiv ℝ (controlledDrift p α (uStar θ)) (xStar θ)
          (x_ε θ - xStar θ - ε • δx θ)) s := fun s hs ↦ by
    have hf1 := continuousOn_controlledDrift_comp_Icc (p := p) (α := α) hxε_cont huε_cont
      (fun θ hθ ↦ by
        dsimp [x_ε]; rw [evalIcc_apply_mem htf f_ε hθ]; exact (hball_nz f_ε hfε_mem ⟨θ, hθ⟩).1)
      (fun θ hθ ↦ by
        dsimp [x_ε]; rw [evalIcc_apply_mem htf f_ε hθ]; exact (hball_nz f_ε hfε_mem ⟨θ, hθ⟩).2)
    have hf2 := continuousOn_controlledDrift_comp_Icc (p := p) (α := α) hx_cont hu_cont hNh hNr
    have hf3 := (hA_cont.clm_apply hδx_cont).add hbu_cont
    have hr_sub : x_ε s - xStar s - ε • δx s = MeasureTheory.abIntegral α B 0 (fun θ ↦
        controlledDrift p α (uε θ) (x_ε θ) - controlledDrift p α (uStar θ) (xStar θ) -
          ε • (fderiv ℝ (controlledDrift p α (uStar θ)) (xStar θ) (δx θ) +
            driftControlBilin (du θ) (xStar θ))) s := by
      have hab_sub1 := MeasureTheory.abIntegral_sub (B := B)
        ((hf1.mono (Icc_subset_Icc_right hs.2)).riemannLiouvilleIntegrable hα0)
        ((hf2.mono (Icc_subset_Icc_right hs.2)).riemannLiouvilleIntegrable hα0)
      have hab_smul := MeasureTheory.abIntegral_const_smul α B 0 ε
        (fun θ ↦ fderiv ℝ (controlledDrift p α (uStar θ)) (xStar θ) (δx θ) +
          driftControlBilin (du θ) (xStar θ)) s
      have hab_sub2 := MeasureTheory.abIntegral_sub (B := B)
        (((hf1.sub hf2).mono (Icc_subset_Icc_right hs.2)).riemannLiouvilleIntegrable hα0)
        (((hf3.const_smul ε).mono (Icc_subset_Icc_right hs.2)).riemannLiouvilleIntegrable hα0)
      rw [(isControlledABVolterraSolution_iff.mp hxε_sol).2 s hs,
        (isControlledABVolterraSolution_iff.mp hx_sol).2 s hs,
        hδx_ab s hs, add_sub_add_left_eq_sub, ← hab_sub1, ← hab_smul]
      exact (hab_sub2.symm).trans (MeasureTheory.abIntegral_congr
        (by simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply])
        fun θ _ ↦ by simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply])
    rw [hr_sub]; refine MeasureTheory.abIntegral_congr ?_ fun θ _ ↦ ?_
    · rw [show controlledDrift p α (uε s) (x_ε s) - controlledDrift p α (uStar s) (xStar s) =
          (controlledDrift p α (uε s) (x_ε s) - controlledDrift p α (uε s) (xStar s)) +
            (controlledDrift p α (uε s) (xStar s) - controlledDrift p α (uStar s) (xStar s))
          by abel, h_bilin_ctrl s (xStar s), smul_add]
      simp only [map_sub, map_smul]; abel
    · rw [show controlledDrift p α (uε θ) (x_ε θ) - controlledDrift p α (uStar θ) (xStar θ) =
          (controlledDrift p α (uε θ) (x_ε θ) - controlledDrift p α (uε θ) (xStar θ)) +
            (controlledDrift p α (uε θ) (xStar θ) - controlledDrift p α (uStar θ) (xStar θ))
          by abel, h_bilin_ctrl θ (xStar θ), smul_add]
      simp only [map_sub, map_smul]; abel
  let R_rem := bileckiDist tf K rC 0
  have hrem_bd : R_rem ≤
      C_bk * (ε * (η_step * (C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)))) + q * R_rem := by
    have hf1 := continuousOn_controlledDrift_comp_Icc (p := p) (α := α) hxε_cont huε_cont
      (fun θ hθ ↦ by
        dsimp [x_ε]; rw [evalIcc_apply_mem htf f_ε hθ]; exact (hball_nz f_ε hfε_mem ⟨θ, hθ⟩).1)
      (fun θ hθ ↦ by
        dsimp [x_ε]; rw [evalIcc_apply_mem htf f_ε hθ]; exact (hball_nz f_ε hfε_mem ⟨θ, hθ⟩).2)
    have hf2 := continuousOn_controlledDrift_comp_Icc (p := p) (α := α) hx_cont huε_cont hNh hNr
    let g1 : ℝ → EuclideanSpace ℝ (Fin 8) := fun θ ↦
      controlledDrift p α (uε θ) (x_ε θ) - controlledDrift p α (uε θ) (xStar θ) -
        fderiv ℝ (controlledDrift p α (uStar θ)) (xStar θ) (x_ε θ - xStar θ)
    let g2 : ℝ → EuclideanSpace ℝ (Fin 8) := fun θ ↦
      fderiv ℝ (controlledDrift p α (uStar θ)) (xStar θ) (x_ε θ - xStar θ - ε • δx θ)
    have h_lin_r : ContinuousOn g2 (Set.Icc 0 tf) :=
      (hA_cont.clm_apply ((hxε_cont.sub hx_cont).sub (hδx_cont.const_smul ε))).congr
        fun _ _ ↦ by dsimp [g2]
    have h_nonl_r : ContinuousOn g1 (Set.Icc 0 tf) :=
      ((hf1.sub hf2).sub (hA_cont.clm_apply (hxε_cont.sub hx_cont))).congr
        fun _ _ ↦ by dsimp [g1]
    rw [show R_rem = bileckiDist tf K rC 0 from rfl, bileckiDist_le_iff htf hK_pos.le]; intro t
    have hrt : rC t - (0 : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) t =
        x_ε t.1 - xStar t.1 - ε • δx t.1 := by dsimp [rC]; rw [mkContIcc_apply]; simp
    have hab_add := MeasureTheory.abIntegral_add (B := B)
      ((h_nonl_r.mono (Icc_subset_Icc_right t.2.2)).riemannLiouvilleIntegrable hα0)
      ((h_lin_r.mono (Icc_subset_Icc_right t.2.2)).riemannLiouvilleIntegrable hα0)
    have hab_eq : MeasureTheory.abIntegral α B 0 (fun θ ↦ g1 θ + g2 θ) t.1 =
        MeasureTheory.abIntegral α B 0 g1 t.1 + MeasureTheory.abIntegral α B 0 g2 t.1 :=
      (MeasureTheory.abIntegral_congr (Pi.add_apply g1 g2 t.1).symm
        fun θ _ ↦ (Pi.add_apply g1 g2 θ).symm).trans hab_add
    rw [hrt, hrC_eq t.1 t.2, hab_eq]
    have h_e1 : ∀ s ∈ Set.Icc 0 tf,
        ‖controlledDrift p α (uε s) (x_ε s) - controlledDrift p α (uε s) (xStar s) -
          fderiv ℝ (controlledDrift p α (uStar s)) (xStar s) (x_ε s - xStar s)‖ ≤
        (ε * (η_step * (C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)))) * Real.exp (K * s) :=
      fun s hs ↦ by
      have hd := h_diff_ball_lip f_ε xStarC hfε_mem
        (by rw [bileckiDist_self htf hK_pos.le]; exact hr_ball_pos.le) ⟨s, hs⟩
      dsimp [xStarC] at hd
      rw [mkContIcc_apply] at hd
      dsimp [x_ε]; rw [evalIcc_apply_mem htf f_ε hs]
      have hxn := hxε_norm_bd s hs; dsimp [x_ε] at hxn; rw [evalIcc_apply_mem htf f_ε hs] at hxn
      have hexp_tf : Real.exp (K * s) ≤ Real.exp (K * tf) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK_pos.le)
      have h1 : 1 ≤ Real.exp (K * s) := Real.one_le_exp (mul_nonneg hK_pos.le hs.1)
      have hnn : 0 ≤ η_step * ((C_bk * (ε * M_du) / (1 - q_eff)) * Real.exp (K * tf)) := by
        have := sub_pos.mpr hq_eff_lt1; positivity
      calc _ ≤ η_step * ‖f_ε ⟨s, hs⟩ - xStar s‖ := hd
        _ ≤ η_step * ((C_bk * (ε * M_du) / (1 - q_eff)) * Real.exp (K * s)) :=
            mul_le_mul_of_nonneg_left hxn hη_step_pos.le
        _ ≤ η_step * ((C_bk * (ε * M_du) / (1 - q_eff)) * Real.exp (K * tf)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_tf (by positivity))
              hη_step_pos.le
        _ ≤ η_step * ((C_bk * (ε * M_du) / (1 - q_eff)) * Real.exp (K * tf)) * Real.exp (K * s) :=
            le_mul_of_one_le_right hnn h1
        _ = _ := by ring
    have h_e2 : ∀ s ∈ Set.Icc 0 tf,
        ‖fderiv ℝ (controlledDrift p α (uStar s)) (xStar s) (x_ε s - xStar s - ε • δx s)‖ ≤
        (L₀ * R_rem) * Real.exp (K * s) := fun s hs ↦ by
      have htm := term_le_bileckiDist hK_pos.le rC 0 ⟨s, hs⟩
      have hre : rC ⟨s, hs⟩ - (0 : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) ⟨s, hs⟩ =
          x_ε s - xStar s - ε • δx s := by dsimp [rC]; rw [mkContIcc_apply]; simp
      rw [hre] at htm
      have hexp : Real.exp (-K * s) * Real.exp (K * s) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      calc _ ≤ L₀ * ‖x_ε s - xStar s - ε • δx s‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (isMaxOn_iff.mp ht₀_max s hs) (norm_nonneg _))
        _ = L₀ * (Real.exp (-K * s) * ‖x_ε s - xStar s - ε • δx s‖) * Real.exp (K * s) := by
            linear_combination -L₀ * ‖x_ε s - xStar s - ε • δx s‖ * hexp
        _ ≤ (L₀ * R_rem) * Real.exp (K * s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htm (norm_nonneg _))
              (Real.exp_nonneg _)
    have h_b1 := abIntegral_bilecki_bound hα0 hB htf hK_pos.le (by
      have := sub_pos.mpr hq_eff_lt1; positivity) δ hδ_pos h_nonl_r h_e1 t.1 t.2
    have h_b2 := abIntegral_bilecki_bound hα0 hB htf hK_pos.le
      (mul_nonneg (norm_nonneg _) (bileckiDist_nonneg htf hK_pos.le rC 0))
      δ hδ_pos h_lin_r h_e2 t.1 t.2
    rw [abs_of_pos (sub_pos.mpr hα1)] at h_b1 h_b2
    have htri := mul_le_mul_of_nonneg_left (norm_add_le
      (MeasureTheory.abIntegral α B 0 g1 t.1) (MeasureTheory.abIntegral α B 0 g2 t.1))
      (Real.exp_nonneg (-K * t.1))
    have h_b2' : Real.exp (-K * t.1) * ‖MeasureTheory.abIntegral α B 0 g2 t.1‖ ≤
        q * R_rem := h_b2.trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right hq_bound (bileckiDist_nonneg htf hK_pos.le rC 0)))
    linarith
  have hrem_solve : R_rem ≤
      ε * (η_step * (C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)) * C_bk / (1 - q)) := by
    rw [mul_div_assoc', le_div_iff₀ (sub_pos.mpr hq_lt1)]; linarith
  refine ⟨x_ε, hxε_cont, hxε_sol,
    fun t ht ↦ by
      dsimp [x_ε]; rw [evalIcc_apply_mem htf f_ε ht]; exact (hball_tube f_ε hfε_mem ⟨t, ht⟩).2.1,
    fun t ht ↦ ?_⟩
  have htm := term_le_bileckiDist hK_pos.le rC 0 ⟨t, ht⟩
  have hre : rC ⟨t, ht⟩ - (0 : C(Set.Icc (0 : ℝ) tf, EuclideanSpace ℝ (Fin 8))) ⟨t, ht⟩ =
      x_ε t - xStar t - ε • δx t := by dsimp [rC]; rw [mkContIcc_apply]; simp
  rw [hre] at htm
  have hexp : Real.exp (K * t) ≤ Real.exp (K * tf) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_pos.le)
  have hnn :
      0 ≤ ε * (η_step * (C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)) * C_bk / (1 - q)) := by
    have := sub_pos.mpr hq_eff_lt1; have := sub_pos.mpr hq_lt1; positivity
  have h_eta_scale : η_step *
      ((C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)) * C_bk / (1 - q) * Real.exp (K * tf)) ≤
      η_err := by
    have hstep_le : η_step ≤ η_err / M_scale := min_le_right _ _
    have hm_le :
        (C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)) * C_bk / (1 - q) * Real.exp (K * tf) ≤
          M_scale := by dsimp [M_scale]; linarith
    calc η_step *
          ((C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)) * C_bk / (1 - q) * Real.exp (K * tf))
        ≤ η_step * M_scale := mul_le_mul_of_nonneg_left hm_le hη_step_pos.le
      _ ≤ (η_err / M_scale) * M_scale := mul_le_mul_of_nonneg_right hstep_le hM_scale_pos.le
      _ = η_err := div_mul_cancel₀ _ hM_scale_pos.ne'
  calc ‖x_ε t - xStar t - ε • δx t‖
      = Real.exp (K * t) * (Real.exp (-K * t) * ‖x_ε t - xStar t - ε • δx t‖) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (K * t) * R_rem := mul_le_mul_of_nonneg_left htm (Real.exp_nonneg _)
    _ ≤ Real.exp (K * t) * (ε * (η_step * (C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)) *
          C_bk / (1 - q))) := mul_le_mul_of_nonneg_left hrem_solve (Real.exp_nonneg _)
    _ ≤ Real.exp (K * tf) * (ε * (η_step * (C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)) *
          C_bk / (1 - q))) := mul_le_mul_of_nonneg_right hexp hnn
    _ = ε * (η_step *
          ((C_bk * M_du / (1 - q_eff) * Real.exp (K * tf)) * C_bk / (1 - q) *
            Real.exp (K * tf))) := by ring
    _ ≤ ε * η_err := mul_le_mul_of_nonneg_left h_eta_scale hε0

private lemma variational_inequality_integral_of_local_opt {p : MonkeypoxRates} {α B tf ρ : ℝ}
    {w : Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {xStar lam : ℝ → EuclideanSpace ℝ (Fin 8)}
    {uStar u : ℝ → Fin 3 → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (htf : 0 < tf) (hρ : 0 < ρ)
    (hx_cont : ContinuousOn xStar (Set.Icc 0 tf)) (hu_cont : ContinuousOn uStar (Set.Icc 0 tf))
    (hx_sol : IsControlledABVolterraSolution p α B tf uStar x₀ xStar)
    (hNh : ∀ t ∈ Set.Icc 0 tf, totalHuman (xStar t) ≠ 0)
    (hNr : ∀ t ∈ Set.Icc 0 tf, totalRodent (xStar t) ≠ 0)
    (hsmall : ∀ t ∈ Set.Icc 0 tf,
      ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (uStar t)) (xStar t)‖ < 1)
    (hlam_cont : ContinuousOn lam (Set.Icc 0 tf))
    (hlam_eq : ∀ t ∈ Set.Icc 0 tf, lam t = MeasureTheory.abIntegralRight α B tf
      (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) t)
    (huc : ContinuousOn u (Set.Icc 0 tf))
    (hopt : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x_ε : ℝ → EuclideanSpace ℝ (Fin 8),
      IsControlledABVolterraSolution p α B tf ((1 - ε) • uStar + ε • u) x₀ x_ε →
      (∀ t ∈ Set.Icc 0 tf, ‖x_ε t - xStar t‖ ≤ ρ) →
      objectiveFunctional tf w xStar uStar ≤
        objectiveFunctional tf w x_ε ((1 - ε) • uStar + ε • u)) :
    0 ≤ ∫ t in (0 : ℝ)..tf,
      ∑ k : Fin 3, hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k *
        (u t k - uStar t k) := by
  have htf_le : 0 ≤ tf := htf.le
  let du : ℝ → Fin 3 → ℝ := fun s k ↦ u s k - uStar s k
  have hdu_cont : ContinuousOn du (Set.Icc 0 tf) := huc.sub hu_cont
  obtain ⟨tu, _, hdu_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr htf_le⟩
    (continuous_norm.comp_continuousOn hdu_cont)
  let Mdu : ℝ := ‖du tu‖ + 1
  have hdu_le_Mdu : ∀ s ∈ Set.Icc 0 tf, ‖du s‖ ≤ Mdu := fun s hs ↦
    (isMaxOn_iff.mp hdu_max s hs).trans (le_add_of_nonneg_right zero_le_one)
  have hA_cont := continuousOn_fderiv_controlledDrift (p := p) (α := α) hx_cont hu_cont hNh hNr
  have hbu_cont : ContinuousOn (fun s ↦ driftControlBilin (du s) (xStar s)) (Set.Icc 0 tf) :=
    (driftControlBilin.continuous.comp_continuousOn hdu_cont).clm_apply hx_cont
  obtain ⟨δx, hδx_cont, hδx_eq, _⟩ := existsUnique_linear_abVolterra hα0 hα1 hB htf_le
    hA_cont (MeasureTheory.ContinuousOn.abIntegral (B := B) hα0 htf_le hbu_cont) hsmall
  have hδx_ab : ∀ t ∈ Set.Icc 0 tf, δx t = MeasureTheory.abIntegral α B 0
      (fun s ↦ fderiv ℝ (controlledDrift p α (uStar s)) (xStar s) (δx s) +
        driftControlBilin (du s) (xStar s)) t := fun t ht ↦ by
    rw [hδx_eq t ht, add_comm]
    have h1 := ((hA_cont.clm_apply hδx_cont).mono
      (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
    have h2 := (hbu_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
    exact (MeasureTheory.abIntegral_add (α := α) (B := B) h1 h2).symm.trans
      (MeasureTheory.abIntegral_congr rfl fun s _ ↦ (Pi.add_apply _ _ s))
  let M_du_q : ℝ := ∑ k : Fin 3, |w k| / 2 * Mdu ^ 2
  have hM_du_q_nn : 0 ≤ M_du_q := by positivity
  let c_lin : ℝ := ∫ t in (0 : ℝ)..tf,
    ((ih (δx t) + eh (δx t)) + ∑ k : Fin 3, w k * uStar t k * du t k)
  have hc_lin_eq : c_lin = ∫ t in (0 : ℝ)..tf,
      ∑ k : Fin 3, hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k * du t k := by
    have hint1 : IntervalIntegrable (fun t ↦ ih (δx t) + eh (δx t)) volume 0 tf :=
      (((ihCLM.continuous.comp_continuousOn hδx_cont).add
        (ehCLM.continuous.comp_continuousOn hδx_cont)).congr fun t _ ↦ by
          simp [ihCLM_apply, ehCLM_apply]).intervalIntegrable_of_Icc htf_le
    have hint2 : IntervalIntegrable (fun t ↦ ∑ k : Fin 3, w k * uStar t k * du t k) volume 0 tf :=
      (continuousOn_sum3 fun k ↦ (continuousOn_const.mul
        ((continuous_apply k).comp_continuousOn hu_cont)).mul
        ((continuous_apply k).comp_continuousOn hdu_cont)).intervalIntegrable_of_Icc htf_le
    have hcostate_cont : ContinuousOn (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s))
        (Set.Icc 0 tf) := by
      have hc0 : ContinuousOn (fun s ↦ mkCompartments 0 1 1 0 0 0 0 0 +
          ContinuousLinearMap.adjoint (fderiv ℝ (controlledDrift p α (uStar s)) (xStar s)) (lam s))
          (Set.Icc 0 tf) :=
        continuousOn_const.add ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn
          hA_cont).clm_apply hlam_cont)
      refine hc0.congr fun s hs ↦ ?_
      apply ext_inner_right (𝕜 := ℝ); intro dx
      rw [inner_add_left, inner_costateRHS_eq p α (uStar s) (lam s) dx (hNh s hs) (hNr s hs),
        ContinuousLinearMap.adjoint_inner_left]
      congr 1; rw [inner_euclidean8_eq]; simp; ring
    have hg_cont : ContinuousOn (fun s ↦ fderiv ℝ (controlledDrift p α (uStar s)) (xStar s) (δx s) +
        driftControlBilin (du s) (xStar s)) (Set.Icc 0 tf) :=
      (hA_cont.clm_apply hδx_cont).add hbu_cont
    have hibp :=
      MeasureTheory.integral_inner_abIntegral_eq (B := B) hα0 htf_le hcostate_cont hg_cont
    have h_lhs_eq : (∫ t in (0 : ℝ)..tf, inner ℝ (costateRHS p α (xStar t) (uStar t) (lam t))
          (δx t)) =
        ∫ t in (0 : ℝ)..tf, inner ℝ (lam t)
          (fderiv ℝ (controlledDrift p α (uStar t)) (xStar t) (δx t) +
            driftControlBilin (du t) (xStar t)) := by
      calc _ = ∫ t in (0 : ℝ)..tf, inner ℝ (costateRHS p α (xStar t) (uStar t) (lam t))
              (MeasureTheory.abIntegral α B 0 _ t) :=
            intervalIntegral.integral_congr fun t ht ↦ by
              rw [uIcc_of_le htf_le] at ht; rw [hδx_ab t ht]
        _ = ∫ t in (0 : ℝ)..tf, inner ℝ (MeasureTheory.abIntegralRight α B tf _ t) _ := hibp
        _ = _ := intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le htf_le] at ht; rw [← hlam_eq t ht]
    have h_inner_cancel : (∫ t in (0 : ℝ)..tf, ih (δx t) + eh (δx t)) =
        ∫ t in (0 : ℝ)..tf, inner ℝ (lam t) (driftControlBilin (du t) (xStar t)) := by
      have ha1 : IntervalIntegrable (fun t ↦ inner ℝ (costateRHS p α (xStar t) (uStar t) (lam t))
          (δx t)) volume 0 tf :=
        (continuous_inner.comp_continuousOn
          (hcostate_cont.prodMk hδx_cont)).intervalIntegrable_of_Icc htf_le
      have ha2 : IntervalIntegrable (fun t ↦ inner ℝ (lam t)
          (fderiv ℝ (controlledDrift p α (uStar t)) (xStar t) (δx t))) volume 0 tf :=
        (continuous_inner.comp_continuousOn
          (hlam_cont.prodMk (hA_cont.clm_apply hδx_cont))).intervalIntegrable_of_Icc htf_le
      have ha3 : IntervalIntegrable (fun t ↦ inner ℝ (lam t)
          (fderiv ℝ (controlledDrift p α (uStar t)) (xStar t) (δx t) +
            driftControlBilin (du t) (xStar t))) volume 0 tf :=
        (continuous_inner.comp_continuousOn (hlam_cont.prodMk hg_cont)).intervalIntegrable_of_Icc
          htf_le
      calc (∫ t in (0 : ℝ)..tf, ih (δx t) + eh (δx t))
          = ∫ t in (0 : ℝ)..tf,
              (inner ℝ (costateRHS p α (xStar t) (uStar t) (lam t)) (δx t) -
                inner ℝ (lam t) (fderiv ℝ (controlledDrift p α (uStar t)) (xStar t) (δx t))) :=
            intervalIntegral.integral_congr fun t ht ↦ by
              rw [uIcc_of_le htf_le] at ht
              rw [inner_costateRHS_eq p α (uStar t) (lam t) (δx t) (hNh t ht) (hNr t ht)]; ring
        _ = (∫ t in (0 : ℝ)..tf, inner ℝ (costateRHS p α (xStar t) (uStar t) (lam t)) (δx t)) -
              (∫ t in (0 : ℝ)..tf, inner ℝ (lam t)
                (fderiv ℝ (controlledDrift p α (uStar t)) (xStar t) (δx t))) :=
            intervalIntegral.integral_sub ha1 ha2
        _ = (∫ t in (0 : ℝ)..tf, inner ℝ (lam t)
              (fderiv ℝ (controlledDrift p α (uStar t)) (xStar t) (δx t) +
                driftControlBilin (du t) (xStar t))) -
              (∫ t in (0 : ℝ)..tf, inner ℝ (lam t)
                (fderiv ℝ (controlledDrift p α (uStar t)) (xStar t) (δx t))) := by rw [h_lhs_eq]
        _ = ∫ t in (0 : ℝ)..tf,
              (inner ℝ (lam t) (fderiv ℝ (controlledDrift p α (uStar t)) (xStar t) (δx t) +
                driftControlBilin (du t) (xStar t)) -
              inner ℝ (lam t) (fderiv ℝ (controlledDrift p α (uStar t)) (xStar t) (δx t))) :=
            (intervalIntegral.integral_sub ha3 ha2).symm
        _ = _ := intervalIntegral.integral_congr fun t _ ↦ by rw [inner_add_right]; ring
    have hint3 : IntervalIntegrable (fun t ↦ inner ℝ (lam t) (driftControlBilin (du t) (xStar t)))
        volume 0 tf :=
      (continuous_inner.comp_continuousOn (hlam_cont.prodMk hbu_cont)).intervalIntegrable_of_Icc
        htf_le
    dsimp [c_lin]
    rw [intervalIntegral.integral_add hint1 hint2, h_inner_cancel,
      ← intervalIntegral.integral_add hint3 hint2]
    exact intervalIntegral.integral_congr fun t _ ↦
      inner_driftControlBilin_add_quad p α w (xStar t) (uStar t) (du t) (lam t)
  rw [← hc_lin_eq]
  refine le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ ?_
  let η_err : ℝ := δ₀ / (4 * (tf + 1))
  have hη_err : 0 < η_err := by positivity
  obtain ⟨ε₀, hε₀_pos, h_sol_of_eps⟩ := exists_perturbed_abVolterra_near
    hα0 hα1 hB htf_le hρ hη_err hx_cont hu_cont hx_sol hNh hNr hsmall huc hδx_cont hδx_ab
  obtain ⟨ε_opt, hε_opt_pos, hopt_mem⟩ := Metric.mem_nhdsWithin_iff.mp hopt
  let ε : ℝ := min (min ε₀ (min (ε_opt / 2) 1)) (δ₀ / (2 * (tf * M_du_q + 1)))
  have hε_pos : 0 < ε := lt_min (lt_min hε₀_pos (lt_min (by positivity) one_pos)) (by positivity)
  have hε_le0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_opt : ε ∈ Metric.ball (0 : ℝ) ε_opt ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le]
        exact (min_le_left _ _).trans_lt (lt_of_le_of_lt
          ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)), hε_pos⟩
  obtain ⟨x_ε, hxε_cont, hxε_sol, hxε_ρ, hxε_rem⟩ := h_sol_of_eps ε hε_pos.le hε_le0
  have hJ_nonneg := sub_nonneg.mpr (hopt_mem hε_opt x_ε hxε_sol hxε_ρ)
  let uε := (1 - ε) • uStar + ε • u
  have huε_cont : ContinuousOn uε (Set.Icc 0 tf) :=
    (continuousOn_const.smul hu_cont).add (continuousOn_const.smul huc)
  have h_pt_bd : ∀ t ∈ Set.Icc 0 tf,
      ‖(ih (x_ε t - xStar t - ε • δx t) + eh (x_ε t - xStar t - ε • δx t)) +
          ε ^ 2 * ∑ k : Fin 3, w k / 2 * (du t k) ^ 2‖ ≤
        ε * (2 * η_err + ε * M_du_q) := fun t ht ↦ by
    let d := x_ε t - xStar t - ε • δx t
    have hih : |ih d| ≤ ‖d‖ := by
      simpa only [ih_apply, Real.norm_eq_abs] using PiLp.norm_apply_le d (2 : Fin 8)
    have heh : |eh d| ≤ ‖d‖ := by
      simpa only [eh_apply, Real.norm_eq_abs] using PiLp.norm_apply_le d (1 : Fin 8)
    have hq_bd : |∑ k : Fin 3, w k / 2 * (du t k) ^ 2| ≤ M_du_q := by
      calc |∑ k : Fin 3, w k / 2 * (du t k) ^ 2|
          ≤ ∑ k : Fin 3, |w k / 2 * (du t k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 3, |w k| / 2 * Mdu ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            have hdu_k : |du t k| ≤ Mdu := by
              have hk : |du t k| ≤ ‖du t‖ := by
                simpa only [Real.norm_eq_abs] using
                  (pi_norm_le_iff_of_nonneg (norm_nonneg (du t))).mp le_rfl k
              exact hk.trans (hdu_le_Mdu t ht)
            rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdu_k 2)
              (div_nonneg (abs_nonneg _) zero_le_two)
    calc ‖(ih d + eh d) + ε ^ 2 * ∑ k : Fin 3, w k / 2 * (du t k) ^ 2‖
        ≤ ‖ih d + eh d‖ + ‖ε ^ 2 * ∑ k : Fin 3, w k / 2 * (du t k) ^ 2‖ := norm_add_le _ _
      _ ≤ (|ih d| + |eh d|) + ε ^ 2 * |∑ k : Fin 3, w k / 2 * (du t k) ^ 2| := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hε_pos.le]
          exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (ε * η_err + ε * η_err) + ε ^ 2 * M_du_q :=
          add_le_add (add_le_add (hih.trans (hxε_rem t ht)) (heh.trans (hxε_rem t ht)))
            (mul_le_mul_of_nonneg_left hq_bd (sq_nonneg _))
      _ = ε * (2 * η_err + ε * M_du_q) := by ring
  have hI1 : IntervalIntegrable (fun t ↦ controlLagrangian w (x_ε t) (uε t)) volume 0 tf := by
    have hc : ContinuousOn (fun t ↦ ihCLM (x_ε t) + ehCLM (x_ε t) +
        (w 0 / 2 * (uε t 0) ^ 2 + w 1 / 2 * (uε t 1) ^ 2 + w 2 / 2 * (uε t 2) ^ 2))
        (Set.Icc 0 tf) :=
      ((ihCLM.continuous.comp_continuousOn hxε_cont).add
        (ehCLM.continuous.comp_continuousOn hxε_cont)).add
        (((continuousOn_const.mul (((continuous_apply 0).comp_continuousOn huε_cont).pow 2)).add
          (continuousOn_const.mul (((continuous_apply 1).comp_continuousOn huε_cont).pow 2))).add
          (continuousOn_const.mul (((continuous_apply 2).comp_continuousOn huε_cont).pow 2)))
    exact (hc.congr fun t _ ↦ by
      simp only [controlLagrangian_apply, ihCLM_apply, ehCLM_apply]; ring).intervalIntegrable_of_Icc
      htf_le
  have hI2 : IntervalIntegrable (fun t ↦ controlLagrangian w (xStar t) (uStar t)) volume 0 tf := by
    have hc : ContinuousOn (fun t ↦ ihCLM (xStar t) + ehCLM (xStar t) +
        (w 0 / 2 * (uStar t 0) ^ 2 + w 1 / 2 * (uStar t 1) ^ 2 + w 2 / 2 * (uStar t 2) ^ 2))
        (Set.Icc 0 tf) :=
      ((ihCLM.continuous.comp_continuousOn hx_cont).add
        (ehCLM.continuous.comp_continuousOn hx_cont)).add
        (((continuousOn_const.mul (((continuous_apply 0).comp_continuousOn hu_cont).pow 2)).add
          (continuousOn_const.mul (((continuous_apply 1).comp_continuousOn hu_cont).pow 2))).add
          (continuousOn_const.mul (((continuous_apply 2).comp_continuousOn hu_cont).pow 2)))
    exact (hc.congr fun t _ ↦ by
      simp only [controlLagrangian_apply, ihCLM_apply, ehCLM_apply]; ring).intervalIntegrable_of_Icc
      htf_le
  have hI3 : IntervalIntegrable
      (fun t ↦ ε * ((ih (δx t) + eh (δx t)) + ∑ k : Fin 3, w k * uStar t k * du t k))
      volume 0 tf := by
    have hc : ContinuousOn (fun t ↦ ε * ((ihCLM (δx t) + ehCLM (δx t)) +
        ∑ k : Fin 3, w k * uStar t k * du t k)) (Set.Icc 0 tf) :=
      (((ihCLM.continuous.comp_continuousOn hδx_cont).add
        (ehCLM.continuous.comp_continuousOn hδx_cont)).add
        (continuousOn_sum3 fun k ↦ (continuousOn_const.mul
          ((continuous_apply k).comp_continuousOn hu_cont)).mul
          ((continuous_apply k).comp_continuousOn hdu_cont))).const_mul ε
    exact (hc.congr fun t _ ↦ by simp only [ihCLM_apply, ehCLM_apply]).intervalIntegrable_of_Icc
      htf_le
  have hJ_int : (objectiveFunctional tf w x_ε uε - objectiveFunctional tf w xStar uStar) -
      ε * c_lin = ∫ t in (0 : ℝ)..tf,
        ((ih (x_ε t - xStar t - ε • δx t) + eh (x_ε t - xStar t - ε • δx t)) +
          ε ^ 2 * ∑ k : Fin 3, w k / 2 * (du t k) ^ 2) := by
    simp only [objectiveFunctional_apply, c_lin]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hI1 hI2,
      ← intervalIntegral.integral_sub (hI1.sub hI2) hI3]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [controlLagrangian_apply, ih_sub, eh_sub, ih_smul, eh_smul, smul_eq_mul,
      Fin.sum_univ_three, uε, du, Pi.add_apply, Pi.smul_apply]; ring
  have hJ_bd := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
    h_pt_bd t (uIoc_subset_uIcc.trans (uIcc_of_le htf_le).subset ht)
  rw [← hJ_int, Real.norm_eq_abs, sub_zero, abs_of_nonneg htf_le] at hJ_bd
  have hJ_upper : objectiveFunctional tf w x_ε uε - objectiveFunctional tf w xStar uStar ≤
      ε * c_lin + ε * (2 * η_err + ε * M_du_q) * tf := by
    linarith [le_abs_self
      ((objectiveFunctional tf w x_ε uε - objectiveFunctional tf w xStar uStar) - ε * c_lin)]
  have h_mul_pos : 0 ≤ ε * c_lin + ε * (2 * η_err + ε * M_du_q) * tf :=
    hJ_nonneg.trans hJ_upper
  have h_div : 0 ≤ c_lin + (2 * η_err + ε * M_du_q) * tf := by nlinarith [hε_pos]
  have h_eta_bd : 2 * η_err * tf ≤ δ₀ / 2 := by
    have hdiv : tf / (tf + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hη_def : η_err = δ₀ / (4 * (tf + 1)) := rfl
    have heq : 2 * η_err * tf = (δ₀ / 2) * (tf / (tf + 1)) := by
      rw [hη_def]; field_simp [(by positivity : tf + 1 ≠ 0)]; ring
    rw [heq]
    calc (δ₀ / 2) * (tf / (tf + 1)) ≤ (δ₀ / 2) * 1 :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = δ₀ / 2 := mul_one _
  have h_eps_bd : ε * M_du_q * tf ≤ δ₀ / 2 := by
    have hε_le_div : ε ≤ δ₀ / (2 * (tf * M_du_q + 1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (tf * M_du_q + 1))).mp hε_le_div
    calc ε * M_du_q * tf ≤ ε * (tf * M_du_q + 1) := by nlinarith [hε_pos]
      _ ≤ δ₀ / 2 := by linarith
  linarith

/-- **Volterra Pontryagin optimality system**: for any continuous locally optimal pair
$(u^*, x^*)$ solving the Atangana–Baleanu Volterra integral system with positive human and rodent
total populations and $\sup_{t \in [0, t_f]} \frac{1-\alpha}{B} \|D_x f(u^*(t), x^*(t))\| < 1$,
there exists a unique continuous right-sided Volterra co-state trajectory $\lambda : [0, t_f] \to
\mathbb{R}^8$ satisfying $\lambda(t) = \prescript{\mathrm{AB}}{}I_{t_f^-}^\alpha \nabla_x
\mathcal{H}(x^*, u^*, \lambda)(t)$, the repaired Volterra terminal relation $\lambda(t_f) =
\frac{1-\alpha}{B} \nabla_x \mathcal{H}(x^*(t_f), u^*(t_f), \lambda(t_f)) \ne 0$, pointwise
minimization of $\mathcal{H}$ on `controlBox`, and the repaired optimal control projection
`optimalControlProjection`. -/
theorem pontryagin_optimality_system_abVolterra {p : MonkeypoxRates} {α B tf ρ : ℝ}
    {w : Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)}
    {xStar : ℝ → EuclideanSpace ℝ (Fin 8)} {uStar : ℝ → Fin 3 → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (htf : 0 < tf) (hρ : 0 < ρ)
    (hw : ∀ k : Fin 3, 0 < w k)
    (hu_adm : uStar ∈ admissibleControls tf)
    (hu_cont : ContinuousOn uStar (Set.Icc 0 tf))
    (hx_cont : ContinuousOn xStar (Set.Icc 0 tf))
    (hx_sol : IsControlledABVolterraSolution p α B tf uStar x₀ xStar)
    (hNh : ∀ t ∈ Set.Icc 0 tf, totalHuman (xStar t) ≠ 0)
    (hNr : ∀ t ∈ Set.Icc 0 tf, totalRodent (xStar t) ≠ 0)
    (hsmall : ∀ t ∈ Set.Icc 0 tf,
      ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (uStar t)) (xStar t)‖ < 1)
    (hopt : ∀ u ∈ admissibleControls tf,
      MeasureTheory.AEStronglyMeasurable u (volume.restrict (Set.Icc 0 tf)) →
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 8),
      IsControlledABVolterraSolution p α B tf u x₀ x →
      (∀ t ∈ Set.Icc 0 tf, ‖x t - xStar t‖ ≤ ρ) →
      objectiveFunctional tf w xStar uStar ≤ objectiveFunctional tf w x u) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 8),
      ContinuousOn lam (Set.Icc 0 tf) ∧
      (∀ t ∈ Set.Icc 0 tf, lam t = MeasureTheory.abIntegralRight α B tf
        (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) t) ∧
      (∀ lam' : ℝ → EuclideanSpace ℝ (Fin 8), ContinuousOn lam' (Set.Icc 0 tf) →
        (∀ t ∈ Set.Icc 0 tf, lam' t = MeasureTheory.abIntegralRight α B tf
          (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam' s)) t) →
        Set.EqOn lam' lam (Set.Icc 0 tf)) ∧
      (lam tf = ((1 - α) / B) • costateRHS p α (xStar tf) (uStar tf) (lam tf) ∧ lam tf ≠ 0) ∧
      (∀ t ∈ Set.Icc 0 tf, IsMinOn (fun v ↦ pontryaginHamiltonian p α w (xStar t) v (lam t))
        controlBox (uStar t)) ∧
      (∀ t ∈ Set.Icc 0 tf, uStar t = optimalControlProjection w (xStar t) (lam t)) := by
  have htf_le : 0 ≤ tf := htf.le
  rw [mem_admissibleControls_iff] at hu_adm
  have hu_box : ∀ t ∈ Set.Icc 0 tf, uStar t ∈ controlBox := fun t ht ↦
    mem_controlBox_iff.mpr (hu_adm t ht)
  obtain ⟨lam, hlam_cont, hlam_eq, hlam_uniq⟩ := existsUnique_abIntegralRight_costate
    hα0 hα1 hB htf_le hx_cont hu_cont hNh hNr hsmall
  have hterm := volterra_costate_terminal_ne_zero p hα1 hB.ne' xStar uStar
    (hlam_eq tf (right_mem_Icc.mpr htf_le))
  have hvi_pt : ∀ t ∈ Set.Icc 0 tf, ∀ v ∈ controlBox,
      0 ≤ ∑ k : Fin 3, hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k *
        (v k - uStar t k) := by
    intro t₀ ht₀ v hv
    by_contra hneg
    push Not at hneg
    let g : ℝ → ℝ := fun s ↦
      ∑ k : Fin 3, hamiltonianControlGrad w (xStar s) (uStar s) (lam s) k * (v k - uStar s k)
    have hg_cont : ContinuousOn g (Set.Icc 0 tf) := by
      refine continuousOn_sum3 fun k ↦ ContinuousOn.mul ?_
        (continuousOn_const.sub ((continuous_apply k).comp_continuousOn hu_cont))
      fin_cases k
      · refine ContinuousOn.congr (f := fun s ↦ w 0 * uStar s 0 -
            (shCLM (lam s) - rhCLM (lam s)) * shCLM (xStar s)) ?_ fun s _ ↦ by
          simp only [Fin.zero_eta, hamiltonianControlGrad_zero, shCLM_apply, rhCLM_apply]
        exact (continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hu_cont)).sub
          (((shCLM.continuous.comp_continuousOn hlam_cont).sub
            (rhCLM.continuous.comp_continuousOn hlam_cont)).mul
            (shCLM.continuous.comp_continuousOn hx_cont))
      · refine ContinuousOn.congr (f := fun s ↦ w 1 * uStar s 1 -
            (ihCLM (lam s) - rhCLM (lam s)) * ihCLM (xStar s)) ?_ fun s _ ↦ by
          simp only [Fin.mk_one, hamiltonianControlGrad_one, ihCLM_apply, rhCLM_apply]
        exact (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hu_cont)).sub
          (((ihCLM.continuous.comp_continuousOn hlam_cont).sub
            (rhCLM.continuous.comp_continuousOn hlam_cont)).mul
            (ihCLM.continuous.comp_continuousOn hx_cont))
      · refine ContinuousOn.congr (f := fun s ↦ w 2 * uStar s 2 -
            (ihCLM (lam s) - qhCLM (lam s)) * ihCLM (xStar s)) ?_ fun s _ ↦ by
          simp only [Fin.reduceFinMk, hamiltonianControlGrad_two, ihCLM_apply, qhCLM_apply]
        exact (continuousOn_const.mul ((continuous_apply 2).comp_continuousOn hu_cont)).sub
          (((ihCLM.continuous.comp_continuousOn hlam_cont).sub
            (qhCLM.continuous.comp_continuousOn hlam_cont)).mul
            (ihCLM.continuous.comp_continuousOn hx_cont))
    have hlt0 : g t₀ < 0 := hneg
    have hnhds : ∀ᶠ s in 𝓝[Set.Icc 0 tf] t₀, g s < 0 :=
      (hg_cont t₀ ht₀).eventually (Iio_mem_nhds hlt0)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    let ψ : ℝ → ℝ := fun s ↦ max (1 - |s - t₀| / δ) 0
    have hψ_cont : Continuous ψ :=
      (continuous_const.sub ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const
        δ)).max continuous_const
    have hψ_nonneg : ∀ s, 0 ≤ ψ s := fun s ↦ le_max_right _ _
    have hψ_le_one : ∀ s, ψ s ≤ 1 := fun s ↦
      max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hδ_pos.le)) zero_le_one
    have hψ_supp : ∀ s, δ ≤ |s - t₀| → ψ s = 0 := fun s hs ↦ by
      dsimp [ψ]
      rw [max_eq_right]
      have : 1 ≤ |s - t₀| / δ := (one_le_div hδ_pos).mpr hs
      linarith
    let u_pert : ℝ → Fin 3 → ℝ := fun s k ↦ (1 - ψ s) * uStar s k + ψ s * v k
    have hu_pert_cont : ContinuousOn u_pert (Set.Icc 0 tf) := by
      rw [continuousOn_pi]
      intro k
      exact ((continuousOn_const.sub hψ_cont.continuousOn).mul
        ((continuous_apply k).comp_continuousOn hu_cont)).add
        (hψ_cont.continuousOn.mul continuousOn_const)
    have hu_pert_adm : u_pert ∈ admissibleControls tf := by
      rw [mem_admissibleControls_iff]
      intro s hs
      have hconv := convex_controlBox (hu_box s hs) hv (sub_nonneg.mpr (hψ_le_one s))
        (hψ_nonneg s) (sub_add_cancel _ _)
      rw [mem_controlBox_iff] at hconv
      simpa only [u_pert, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hconv
    have h_opt_pert : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ x_ε : ℝ → EuclideanSpace ℝ (Fin 8),
        IsControlledABVolterraSolution p α B tf ((1 - ε) • uStar + ε • u_pert) x₀ x_ε →
        (∀ t ∈ Set.Icc 0 tf, ‖x_ε t - xStar t‖ ≤ ρ) →
        objectiveFunctional tf w xStar uStar ≤
          objectiveFunctional tf w x_ε ((1 - ε) • uStar + ε • u_pert) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with ε ⟨hε0, hε1⟩ x_ε hx_ε hρ_ε
      have h_mix_adm : (1 - ε) • uStar + ε • u_pert ∈ admissibleControls tf :=
        convex_admissibleControls tf (mem_admissibleControls_iff.mpr hu_adm) hu_pert_adm
          (sub_nonneg.mpr hε1.le) hε0.le (sub_add_cancel _ _)
      have h_mix_cont : ContinuousOn ((1 - ε) • uStar + ε • u_pert) (Set.Icc 0 tf) :=
        (continuousOn_const.smul hu_cont).add (continuousOn_const.smul hu_pert_cont)
      exact hopt _ h_mix_adm (h_mix_cont.aestronglyMeasurable measurableSet_Icc) x_ε hx_ε hρ_ε
    have h_int_nn := variational_inequality_integral_of_local_opt hα0 hα1 hB htf hρ hx_cont
      hu_cont hx_sol hNh hNr hsmall hlam_cont hlam_eq hu_pert_cont h_opt_pert
    have h_integrand_eq : ∀ s,
        (∑ k : Fin 3, hamiltonianControlGrad w (xStar s) (uStar s) (lam s) k *
          (u_pert s k - uStar s k)) = ψ s * g s := fun s ↦ by
      dsimp [u_pert, g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have h_nonpos_on : ∀ s ∈ Set.Icc 0 tf, 0 ≤ -(ψ s * g s) := fun s hs ↦ by
      by_cases hdist : |s - t₀| < δ
      · have hmem : s ∈ Metric.ball t₀ δ ∩ Set.Icc 0 tf :=
          ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hdist, hs⟩
        have hgs : g s < 0 := hδ_ball hmem
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hψ_nonneg s) hgs.le)
      · push Not at hdist
        rw [hψ_supp s hdist, zero_mul, neg_zero]
    let a₀ : ℝ := max 0 (t₀ - δ / 2)
    let b₀ : ℝ := min tf (t₀ + δ / 2)
    have ha₀_nonneg : 0 ≤ a₀ := le_max_left _ _
    have hb₀_le_tf : b₀ ≤ tf := min_le_left _ _
    have ha₀_lt_b₀ : a₀ < b₀ := by
      dsimp [a₀, b₀]
      have h1 := ht₀.1; have h2 := ht₀.2
      exact max_lt (lt_min htf (by linarith)) (lt_min (by linarith) (by linarith))
    let m₀ : ℝ := (a₀ + b₀) / 2
    have hm₀_mem : m₀ ∈ Set.Ioo a₀ b₀ := ⟨by dsimp [m₀]; linarith, by dsimp [m₀]; linarith⟩
    have hm₀_Icc : m₀ ∈ Set.Icc 0 tf :=
      ⟨ha₀_nonneg.trans hm₀_mem.1.le, hm₀_mem.2.le.trans hb₀_le_tf⟩
    have hm₀_dist : |m₀ - t₀| < δ := by
      have hm1 : t₀ - δ / 2 ≤ a₀ := le_max_right _ _
      have hm2 : b₀ ≤ t₀ + δ / 2 := min_le_right _ _
      have hm1' : a₀ < m₀ := hm₀_mem.1
      have hm2' : m₀ < b₀ := hm₀_mem.2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hψ_m₀ : 0 < ψ m₀ := by
      dsimp [ψ]
      refine lt_max_of_lt_left (sub_pos.mpr ((div_lt_one hδ_pos).mpr hm₀_dist))
    have hg_m₀ : g m₀ < 0 :=
      hδ_ball ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hm₀_dist, hm₀_Icc⟩
    have h_neg_cont : ContinuousOn (fun s ↦ -(ψ s * g s)) (Set.Icc 0 tf) :=
      (hψ_cont.continuousOn.mul hg_cont).neg
    have h_int_pos : 0 < ∫ s in (0 : ℝ)..tf, -(ψ s * g s) := by
      refine intervalIntegral.integral_pos htf h_neg_cont
        (fun s hs ↦ h_nonpos_on s (Set.Ioc_subset_Icc_self hs)) ⟨m₀, hm₀_Icc, ?_⟩
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hψ_m₀ hg_m₀)
    have h_int_eq : (∫ s in (0 : ℝ)..tf, -(ψ s * g s)) =
        -(∫ s in (0 : ℝ)..tf,
          ∑ k : Fin 3, hamiltonianControlGrad w (xStar s) (uStar s) (lam s) k *
            (u_pert s k - uStar s k)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [h_integrand_eq s]
    linarith
  have hu_eq : ∀ t ∈ Set.Icc 0 tf, uStar t = optimalControlProjection w (xStar t) (lam t) :=
    fun t ht ↦ ((isMinOn_pontryaginHamiltonian_control_iff p α hw (xStar t) (lam t)
      (hu_box t ht)).2).mp (hvi_pt t ht)
  refine ⟨lam, hlam_cont, hlam_eq, hlam_uniq, hterm, fun t ht ↦ ?_, hu_eq⟩
  exact ((isMinOn_pontryaginHamiltonian_control_iff p α hw (xStar t) (lam t)
    (hu_box t ht)).1).mpr (hu_eq t ht)

/-- Global-minimizer specialization of `pontryagin_optimality_system_abVolterra`. -/
theorem pontryagin_optimality_system_abVolterra_global {p : MonkeypoxRates} {α B tf : ℝ}
    {w : Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)}
    {xStar : ℝ → EuclideanSpace ℝ (Fin 8)} {uStar : ℝ → Fin 3 → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (htf : 0 < tf)
    (hw : ∀ k : Fin 3, 0 < w k)
    (hu_adm : uStar ∈ admissibleControls tf)
    (hu_cont : ContinuousOn uStar (Set.Icc 0 tf))
    (hx_cont : ContinuousOn xStar (Set.Icc 0 tf))
    (hx_sol : IsControlledABVolterraSolution p α B tf uStar x₀ xStar)
    (hNh : ∀ t ∈ Set.Icc 0 tf, totalHuman (xStar t) ≠ 0)
    (hNr : ∀ t ∈ Set.Icc 0 tf, totalRodent (xStar t) ≠ 0)
    (hsmall : ∀ t ∈ Set.Icc 0 tf,
      ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (uStar t)) (xStar t)‖ < 1)
    (hopt : ∀ u ∈ admissibleControls tf,
      MeasureTheory.AEStronglyMeasurable u (volume.restrict (Set.Icc 0 tf)) →
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 8),
      IsControlledABVolterraSolution p α B tf u x₀ x →
      objectiveFunctional tf w xStar uStar ≤ objectiveFunctional tf w x u) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 8),
      ContinuousOn lam (Set.Icc 0 tf) ∧
      (∀ t ∈ Set.Icc 0 tf, lam t = MeasureTheory.abIntegralRight α B tf
        (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) t) ∧
      (∀ lam' : ℝ → EuclideanSpace ℝ (Fin 8), ContinuousOn lam' (Set.Icc 0 tf) →
        (∀ t ∈ Set.Icc 0 tf, lam' t = MeasureTheory.abIntegralRight α B tf
          (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam' s)) t) →
        Set.EqOn lam' lam (Set.Icc 0 tf)) ∧
      (lam tf = ((1 - α) / B) • costateRHS p α (xStar tf) (uStar tf) (lam tf) ∧ lam tf ≠ 0) ∧
      (∀ t ∈ Set.Icc 0 tf, IsMinOn (fun v ↦ pontryaginHamiltonian p α w (xStar t) v (lam t))
        controlBox (uStar t)) ∧
      (∀ t ∈ Set.Icc 0 tf, uStar t = optimalControlProjection w (xStar t) (lam t)) :=
  pontryagin_optimality_system_abVolterra hα0 hα1 hB htf zero_lt_one hw hu_adm hu_cont
    hx_cont hx_sol hNh hNr hsmall fun u hu hu_m x hx _ ↦ hopt u hu hu_m x hx

end Papers.arxiv_2602_13208
