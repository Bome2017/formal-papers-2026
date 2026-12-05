module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.LinearHeat
public import Papers.arxiv_2607_03031.WellPosednessL2

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# $L^2$-Mild Local and Maximal Well-Posedness and Blow-Up Alternatives

This module establishes local and maximal mild well-posedness and the $L^2$-blow-up alternative
for both the boundary-shifted and boundary-coupled Allen–Cahn systems on $(0, 1)$ under standard
Lean axioms:

1. **Lipschitz state-feedback well-posedness (Appendix A.1, Lemma A.3)**:
   local existence, uniqueness, $C([t_1, t_2]; \mathcal{H}) \le 2 r$ a priori bound, maximal
   continuation on $[t_1, t_1 + T_{\max})$, and blow-up alternative for both shifted
   (`existsUnique_local_shiftedMildSol_lipschitzFeedback`,
   `existsUnique_maximal_shiftedMildSol_lipschitzFeedback`) and Allen–Cahn
   (`existsUnique_local_allenCahnMildSol_lipschitzFeedback`,
   `existsUnique_maximal_allenCahnMildSol_lipschitzFeedback`) systems.
2. **Bounded-control well-posedness (Appendix A.1, Lemma A.4)**:
   local existence, uniqueness, uniform a priori bounds
   (`norm_le_two_mul_of_shiftedMildSol_boundedControl`,
   `norm_le_eight_mul_of_allenCahnMildSol_boundedControl`), maximal continuation, and blow-up
   alternative (`existsUnique_maximal_shiftedMildSol_boundedControl`,
   `existsUnique_maximal_allenCahnMildSol_boundedControl`).

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`:
- Appendix A.1:
  `existsUnique_local_shiftedMildSol_lipschitzFeedback`,
  `existsUnique_maximal_shiftedMildSol_lipschitzFeedback`,
  `existsUnique_local_allenCahnMildSol_lipschitzFeedback`,
  `existsUnique_maximal_allenCahnMildSol_lipschitzFeedback`.
- Appendix A.1 and Appendix C:
  `existsUnique_local_shiftedMildSol_boundedControl`,
  `norm_le_two_mul_of_shiftedMildSol_boundedControl`,
  `existsUnique_maximal_shiftedMildSol_boundedControl`,
  `existsUnique_local_allenCahnMildSol_boundedControl`,
  `norm_le_eight_mul_of_allenCahnMildSol_boundedControl`,
  `existsUnique_maximal_allenCahnMildSol_boundedControl`.

## Formalization Notes

None.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

public section

noncomputable section

namespace Papers.arxiv_2607_03031

/-! ### Section 1: Unified Picard Local Contraction and Convergence -/

private lemma mem_halfOpenHorizon_iff {t₁ t : ℝ} {T : ℝ≥0∞} (hT : 0 < T) :
    t ∈ halfOpenHorizon t₁ T ↔ t₁ ≤ t ∧ ENNReal.ofReal (t - t₁) < T := by
  by_cases htop : T = ⊤
  · subst htop
    rw [halfOpenHorizon_top, mem_Ici]
    exact ⟨fun h ↦ ⟨h, ENNReal.ofReal_lt_top⟩, fun h ↦ h.1⟩
  · have hpos : 0 < T.toReal := ENNReal.toReal_pos hT.ne' htop
    rw [← ENNReal.ofReal_toReal htop, halfOpenHorizon_ofReal t₁ hpos, mem_Ico,
      ENNReal.ofReal_lt_ofReal_iff hpos]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma intervalIntegrable_grad_sq {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {wH1 : ℝ → UnitIntervalH10} (hw : MemLp wH1 2 (volume.restrict (Ioo s₁ s₂))) :
    IntervalIntegrable
      (fun τ ↦ ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ ^ 2) volume s₁ s₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs]
  simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two] using
    (memLp_gradient_of_memLp_H10 hw).integrable_norm_rpow (by norm_num) (by norm_num)

private lemma integrable_norm_sq_of_memLp {α : Type*} [NormedAddCommGroup α] {μ : Measure ℝ}
    {f : ℝ → α} (hf : MemLp f 2 μ) : Integrable (fun τ ↦ ‖f τ‖ ^ 2) μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    hf.integrable_norm_rpow (by norm_num) (by norm_num)

private noncomputable def picardTimeStep (r L_G B_ext : ℝ) : ℝ :=
  let R := 2 * r
  let C₁ := R + 2 * L_G * R + 2 * B_ext + |1 - Real.pi ^ 2 / 4| * R + 2 * R ^ 3
  let C₂ := 4 * R ^ 3
  let A := max (1 + 2 * L_G + |1 - Real.pi ^ 2 / 4| + 6 * R ^ 2) (C₁ / r) + 1
  let B := max (12 * R ^ 2) (C₂ / r) + 1
  min (1 / (4 * A)) ((1 / (4 * B)) ^ 2)

private lemma picardTimeStep_pos {r L_G B_ext : ℝ} (hr : 0 < r) (hLG : 0 ≤ L_G)
    (hBext : 0 ≤ B_ext) : 0 < picardTimeStep r L_G B_ext := by
  dsimp only [picardTimeStep]
  have hC₁ : 0 ≤ 2 * r + 2 * L_G * (2 * r) + 2 * B_ext + |1 - Real.pi ^ 2 / 4| * (2 * r) +
      2 * (2 * r) ^ 3 := by positivity
  have hC₂ : 0 ≤ 4 * (2 * r) ^ 3 := by positivity
  have hA : 0 < max (1 + 2 * L_G + |1 - Real.pi ^ 2 / 4| + 6 * (2 * r) ^ 2)
      ((2 * r + 2 * L_G * (2 * r) + 2 * B_ext + |1 - Real.pi ^ 2 / 4| * (2 * r) +
        2 * (2 * r) ^ 3) / r) + 1 := by
    have : 0 ≤ max (1 + 2 * L_G + |1 - Real.pi ^ 2 / 4| + 6 * (2 * r) ^ 2)
        ((2 * r + 2 * L_G * (2 * r) + 2 * B_ext + |1 - Real.pi ^ 2 / 4| * (2 * r) +
          2 * (2 * r) ^ 3) / r) := le_max_of_le_right (div_nonneg hC₁ hr.le)
    linarith
  have hB : 0 < max (12 * (2 * r) ^ 2) ((4 * (2 * r) ^ 3) / r) + 1 := by
    have : 0 ≤ max (12 * (2 * r) ^ 2) ((4 * (2 * r) ^ 3) / r) :=
      le_max_of_le_right (div_nonneg hC₂ hr.le)
    linarith
  positivity

private lemma isShiftedMildSolOn_refl (t₁ : ℝ) (wa₀ : StateSpaceH) (u : ℝ → ℝ) :
    IsShiftedMildSolOn t₁ t₁ wa₀ u (fun _ ↦ wa₀) := by
  refine (isShiftedMildSolOn_def _ _ _ _ _).mpr ⟨continuousOn_const, IntervalIntegrable.refl,
    fun t ht ↦ ?_, (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr
      ⟨continuousOn_const, fun t ht ↦ ?_, 0, MemLp.zero, ?_⟩⟩
  · obtain rfl := le_antisymm ht.2 ht.1
    rw [intervalIntegral.integral_same, add_zero]
  · obtain rfl := le_antisymm ht.2 ht.1
    rw [sub_self, Real.toNNReal_zero, intervalIntegral.integral_same, add_zero,
      ← (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).toStronglyContinuousSemigroup_apply,
      (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).map_zero_apply]
  · simp [Measure.restrict_empty]

private lemma continuous_of_lip {L_G : ℝ} (hLG : 0 ≤ L_G) {G : StateSpaceH → ℝ}
    (hG_lip : ∀ z₁ z₂ : StateSpaceH, |G z₁ - G z₂| ≤ L_G * ‖z₁ - z₂‖) : Continuous G := by
  rw [Metric.continuous_iff]; intro z₀ ε hε
  refine ⟨ε / (L_G + 1), div_pos hε (by linarith), fun z hz ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hz
  calc |G z - G z₀| ≤ L_G * ‖z - z₀‖ := hG_lip z z₀
    _ ≤ (L_G + 1) * ‖z - z₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L_G + 1) * (ε / (L_G + 1)) := mul_lt_mul_of_pos_left hz (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma picard_time_bounds {r L_G B_ext s₁ s₂ : ℝ} (hr : 0 < r) (hLG : 0 ≤ L_G)
    (hBext : 0 ≤ B_ext) (hs : s₁ < s₂) (hs_le : s₂ ≤ s₁ + picardTimeStep r L_G B_ext) :
    let R := 2 * r
    let C₁ := R + 2 * L_G * R + 2 * B_ext + |1 - Real.pi ^ 2 / 4| * R + 2 * R ^ 3
    let C₂ := 4 * R ^ 3
    C₁ * (s₂ - s₁) + C₂ * Real.sqrt (s₂ - s₁) ≤ r ∧
      (1 + 2 * L_G + |1 - Real.pi ^ 2 / 4| + 6 * R ^ 2) * (s₂ - s₁) +
        12 * R ^ 2 * Real.sqrt (s₂ - s₁) ≤ 1 / 2 := by
  dsimp only
  set R := 2 * r
  set C₁ := R + 2 * L_G * R + 2 * B_ext + |1 - Real.pi ^ 2 / 4| * R + 2 * R ^ 3
  set C₂ := 4 * R ^ 3
  set A := max (1 + 2 * L_G + |1 - Real.pi ^ 2 / 4| + 6 * R ^ 2) (C₁ / r) + 1
  set B := max (12 * R ^ 2) (C₂ / r) + 1
  have hA_pos : 0 < A := by
    have : 0 ≤ C₁ := by dsimp only [C₁, R]; positivity
    have : 0 ≤ max (1 + 2 * L_G + |1 - Real.pi ^ 2 / 4| + 6 * R ^ 2) (C₁ / r) :=
      le_max_of_le_right (div_nonneg this hr.le)
    dsimp only [A]; linarith
  have hB_pos : 0 < B := by
    have : 0 ≤ C₂ := by dsimp only [C₂, R]; positivity
    have : 0 ≤ max (12 * R ^ 2) (C₂ / r) := le_max_of_le_right (div_nonneg this hr.le)
    dsimp only [B]; linarith
  have hd_le : s₂ - s₁ ≤ min (1 / (4 * A)) ((1 / (4 * B)) ^ 2) := by
    linarith [show picardTimeStep r L_G B_ext = min (1 / (4 * A)) ((1 / (4 * B)) ^ 2) from rfl]
  have h1 : A * (s₂ - s₁) ≤ 1 / 4 := by
    calc A * (s₂ - s₁) ≤ A * (1 / (4 * A)) :=
          mul_le_mul_of_nonneg_left (hd_le.trans (min_le_left _ _)) hA_pos.le
      _ = 1 / 4 := by field_simp [hA_pos.ne']
  have h2 : B * Real.sqrt (s₂ - s₁) ≤ 1 / 4 := by
    have hsqrt : Real.sqrt (s₂ - s₁) ≤ 1 / (4 * B) :=
      (Real.sqrt_le_sqrt (hd_le.trans (min_le_right _ _))).trans_eq
        (Real.sqrt_sq (by positivity))
    calc B * Real.sqrt (s₂ - s₁) ≤ B * (1 / (4 * B)) := mul_le_mul_of_nonneg_left hsqrt hB_pos.le
      _ = 1 / 4 := by field_simp [hB_pos.ne']
  have hlen_nn : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hs.le
  have hsq_nn : 0 ≤ Real.sqrt (s₂ - s₁) := Real.sqrt_nonneg _
  have hC1_le : C₁ ≤ r * A := by
    have : C₁ / r ≤ A := (le_max_right _ _).trans (by dsimp only [A]; linarith)
    exact ((div_le_iff₀ hr).mp this).trans_eq (mul_comm _ _)
  have hC2_le : C₂ ≤ r * B := by
    have : C₂ / r ≤ B := (le_max_right _ _).trans (by dsimp only [B]; linarith)
    exact ((div_le_iff₀ hr).mp this).trans_eq (mul_comm _ _)
  have hK1 : 1 + 2 * L_G + |1 - Real.pi ^ 2 / 4| + 6 * R ^ 2 ≤ A :=
    (le_max_left _ _).trans (by dsimp only [A]; linarith)
  have hK2 : 12 * R ^ 2 ≤ B := (le_max_left _ _).trans (by dsimp only [B]; linarith)
  refine ⟨?_, ?_⟩
  · have ha : C₁ * (s₂ - s₁) ≤ r * (A * (s₂ - s₁)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC1_le hlen_nn
    have hb : C₂ * Real.sqrt (s₂ - s₁) ≤ r * (B * Real.sqrt (s₂ - s₁)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC2_le hsq_nn
    nlinarith [ha, hb, h1, h2]
  · nlinarith [mul_le_mul_of_nonneg_right hK1 hlen_nn, mul_le_mul_of_nonneg_right hK2 hsq_nn]

private lemma picard_base_iter {r s₁ s₂ : ℝ} (hr : 0 < r) (hs : s₁ < s₂) {wa₀ : StateSpaceH}
    (hwa₀ : ‖wa₀‖ ≤ r) :
    ∃ (wa_init : ℝ → StateSpaceH) (wH1₀ : ℝ → UnitIntervalH10),
      ContinuousOn wa_init (Icc s₁ s₂) ∧
      MemLp wH1₀ 2 (volume.restrict (Ioo s₁ s₂)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
        TauCeti.W1p.value (wH1₀ τ : UnitIntervalH1) = (wa_init τ).fst) ∧
      (∀ t ∈ Icc s₁ s₂, ‖wa_init t‖ ≤ 2 * r) ∧
      (∫ τ in s₁..s₂,
        ‖TauCeti.W1p.gradient (wH1₀ τ : UnitIntervalH1)‖ ^ 2 ≤ (2 * r) ^ 2) := by
  have hy₀_int : IntegrableOn (0 : ℝ → UnitIntervalL2) (Ioo s₁ s₂) := integrableOn_zero
  obtain ⟨y₀, hy₀_sol, _⟩ := existsUnique_dirichletHeatMildSolOn hs wa₀.fst hy₀_int
  obtain ⟨hy₀_bd, wH1₀, hwH1₀_mem, hwH1₀_val, hy₀_grad⟩ :=
    dirichletHeatMildSolOn_norm_bounds hs hy₀_int hy₀_sol
  let wa_init : ℝ → StateSpaceH := fun t ↦ WithLp.toLp 1 (y₀ t, wa₀.snd)
  let eqv := (WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).symm
  have hc0 : ContinuousOn wa_init (Icc s₁ s₂) := eqv.continuous.comp_continuousOn
    (((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hy₀_sol).1.prodMk continuousOn_const)
  have hwa₀_fst : ‖wa₀.fst‖ ≤ r := by
    have := hwa₀; rw [norm_stateSpaceH] at this; linarith [abs_nonneg wa₀.snd]
  have hbd0 : ∀ t ∈ Icc s₁ s₂, ‖wa_init t‖ ≤ 2 * r := fun t ht ↦ by
    rw [norm_stateSpaceH]
    have h1 := hy₀_bd t ht
    simp only [Pi.zero_apply, norm_zero, intervalIntegral.integral_zero, add_zero] at h1
    rw [norm_stateSpaceH] at hwa₀
    change ‖y₀ t‖ + |wa₀.snd| ≤ 2 * r; linarith
  have hgrad0 : ∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (wH1₀ τ : UnitIntervalH1)‖ ^ 2 ≤
      (2 * r) ^ 2 := by
    simp only [Pi.zero_apply, norm_zero, intervalIntegral.integral_zero, add_zero] at hy₀_grad
    exact hy₀_grad.trans (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
  exact ⟨wa_init, wH1₀, hc0, hwH1₀_mem, hwH1₀_val, hbd0, hgrad0⟩

private lemma picard_next_step {r L_G B_ext s₁ s₂ : ℝ} (hr : 0 < r) (hLG : 0 ≤ L_G)
    (hBext : 0 ≤ B_ext) (hs : s₁ < s₂) (hs_le : s₂ ≤ s₁ + picardTimeStep r L_G B_ext)
    {wa₀ : StateSpaceH} (hwa₀ : ‖wa₀‖ ≤ r) {G : StateSpaceH → ℝ} (hG0 : G 0 = 0)
    (hG_lip : ∀ z₁ z₂ : StateSpaceH, |G z₁ - G z₂| ≤ L_G * ‖z₁ - z₂‖)
    {u_ext : ℝ → ℝ} (hu_int : IntervalIntegrable u_ext volume s₁ s₂)
    (hu_bdd : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂), |u_ext τ| ≤ B_ext)
    {wa : ℝ → StateSpaceH} {wH1 : ℝ → UnitIntervalH10}
    (hc : ContinuousOn wa (Icc s₁ s₂))
    (hm : MemLp wH1 2 (volume.restrict (Ioo s₁ s₂)))
    (hv : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (wH1 τ : UnitIntervalH1) = (wa τ).fst)
    (hbd : ∀ t ∈ Icc s₁ s₂, ‖wa t‖ ≤ 2 * r)
    (hgrad : ∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ ^ 2 ≤ (2 * r) ^ 2) :
    ∃ (wa' : ℝ → StateSpaceH) (zH1 : ℝ → UnitIntervalH10),
      ContinuousOn wa' (Icc s₁ s₂) ∧
      MemLp zH1 2 (volume.restrict (Ioo s₁ s₂)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
        TauCeti.W1p.value (zH1 τ : UnitIntervalH1) = (wa' τ).fst) ∧
      (∀ t ∈ Icc s₁ s₂, ‖wa' t‖ ≤ 2 * r) ∧
      (∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (zH1 τ : UnitIntervalH1)‖ ^ 2 ≤ (2 * r) ^ 2) ∧
      IsDirichletHeatMildSolOn s₁ s₂ wa₀.fst
        (shiftedForcing wa (fun τ ↦ G (wa τ) + u_ext τ)) (fun t ↦ (wa' t).fst) ∧
      (∀ t ∈ Icc s₁ s₂, (wa' t).snd = wa₀.snd +
        ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (wa τ).snd + (G (wa τ) + u_ext τ))) := by
  let u : ℝ → ℝ := fun τ ↦ G (wa τ) + u_ext τ
  have hGwa_cont : ContinuousOn (fun τ ↦ G (wa τ)) (Icc s₁ s₂) :=
    (continuous_of_lip hLG hG_lip).comp_continuousOn hc
  have hu_tot : IntervalIntegrable u volume s₁ s₂ :=
    (hGwa_cont.intervalIntegrable_of_Icc hs.le).add hu_int
  have hf_int : IntegrableOn (shiftedForcing wa u) (Ioo s₁ s₂) := by
    rw [show shiftedForcing wa u = fun τ ↦ (wa τ).fst - boundaryLiftOp (u τ) -
        cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst) from
      funext fun τ ↦ shiftedForcing_def wa u τ]
    exact integrableOn_shiftedForcing hs.le hc hu_tot hm hv
  obtain ⟨z, hz_sol, _⟩ := existsUnique_dirichletHeatMildSolOn hs wa₀.fst hf_int
  obtain ⟨hz_bd, zH1, hzH1_mem, hzH1_val, hz_grad⟩ :=
    dirichletHeatMildSolOn_norm_bounds hs hf_int hz_sol
  let b_rhs : ℝ → ℝ := fun τ ↦ (1 - Real.pi ^ 2 / 4) * (wa τ).snd + u τ
  have hb_int : IntervalIntegrable b_rhs volume s₁ s₂ :=
    intervalIntegrable_ode_rhs hs.le hc hu_tot
  let wa' : ℝ → StateSpaceH := fun t ↦ WithLp.toLp 1 (z t, wa₀.snd + ∫ τ in s₁..t, b_rhs τ)
  let R := 2 * r
  let μ := volume.restrict (Ioo s₁ s₂)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hμ_real : μ.real univ = s₂ - s₁ := by
    simp [μ, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.le)]
  let g : ℝ → ℝ := fun τ ↦ ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖
  have hg_int : Integrable g μ := (memLp_gradient_of_memLp_H10 hm).norm.integrable one_le_two
  have hg_le : ∫ τ in s₁..s₂, g τ ≤ R * Real.sqrt (s₂ - s₁) :=
    integral_norm_gradient_le_sqrt hs.le hm (by positivity) hgrad
  have hu_ae : ∀ᵐ τ ∂μ, |u τ| ≤ L_G * R + B_ext := by
    filter_upwards [hu_bdd, ae_restrict_mem measurableSet_Ioo] with τ huτ hioo
    have hG_le : |G (wa τ)| ≤ L_G * R := by
      have h0 := hG_lip (wa τ) 0
      rw [hG0, sub_zero, sub_zero] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (hbd τ (Ioo_subset_Icc_self hioo)) hLG)
    exact (abs_add_le _ _).trans (add_le_add hG_le huτ)
  let C_f : ℝ := R + L_G * R + B_ext + 2 * R ^ 3
  have hf_ae : ∀ᵐ τ ∂μ, ‖shiftedForcing wa u τ‖ ≤ C_f + 4 * R ^ 2 * g τ := by
    filter_upwards [hv, hu_ae, ae_restrict_mem measurableSet_Ioo] with τ hτ huτ hioo
    have hbdτ := hbd τ (Ioo_subset_Icc_self hioo)
    rw [norm_stateSpaceH] at hbdτ
    have hw_le : ‖(wa τ).fst‖ ≤ R := (le_add_of_nonneg_right (abs_nonneg _)).trans hbdτ
    have ha_le : |(wa τ).snd| ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans hbdτ
    have ha_sq : (wa τ).snd ^ 2 ≤ R ^ 2 := by
      nlinarith [abs_nonneg (wa τ).snd, sq_abs (wa τ).snd]
    have hcub := norm_cubicNemytskiiL2_shifted_le (wH1 τ) (wa τ).snd
    rw [hτ] at hcub
    have hgτ_nn : 0 ≤ g τ := norm_nonneg _
    have hfac1 : 2 * (wa τ).snd ^ 2 + 4 * ‖(wa τ).fst‖ * g τ ≤ 2 * R ^ 2 + 4 * R * g τ := by
      nlinarith [mul_le_mul_of_nonneg_right hw_le hgτ_nn]
    have hcub' : ‖cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)‖ ≤
        2 * R ^ 3 + 4 * R ^ 2 * g τ := by
      refine hcub.trans ?_
      calc (2 * (wa τ).snd ^ 2 + 4 * ‖(wa τ).fst‖ * g τ) * (|(wa τ).snd| + ‖(wa τ).fst‖)
          ≤ (2 * R ^ 2 + 4 * R * g τ) * R :=
            mul_le_mul hfac1 (by linarith) (by positivity) (by positivity)
        _ = 2 * R ^ 3 + 4 * R ^ 2 * g τ := by ring
    have hD_le : ‖boundaryLiftOp (u τ)‖ ≤ L_G * R + B_ext :=
      (norm_boundaryLiftOp_apply_le _).trans huτ
    rw [shiftedForcing_def]
    have htr : ‖(wa τ).fst - boundaryLiftOp (u τ) -
        cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)‖ ≤
        ‖(wa τ).fst‖ + ‖boundaryLiftOp (u τ)‖ +
          ‖cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    dsimp only [C_f]; linarith
  have hf_int_le : ∫ τ in s₁..s₂, ‖shiftedForcing wa u τ‖ ≤
      C_f * (s₂ - s₁) + 4 * R ^ 3 * Real.sqrt (s₂ - s₁) := by
    have hdom_int : Integrable (fun τ ↦ C_f + 4 * R ^ 2 * g τ) μ :=
      (integrable_const C_f).add (hg_int.const_mul (4 * R ^ 2))
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
    refine (integral_mono_ae hf_int.norm hdom_int hf_ae).trans ?_
    rw [integral_add (integrable_const C_f) (hg_int.const_mul (4 * R ^ 2)), integral_const,
      hμ_real, smul_eq_mul, integral_const_mul]
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo] at hg_le
    nlinarith [mul_le_mul_of_nonneg_left hg_le (by positivity : 0 ≤ 4 * R ^ 2)]
  have hb_ae : ∀ᵐ τ ∂μ, |b_rhs τ| ≤ |1 - Real.pi ^ 2 / 4| * R + L_G * R + B_ext := by
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with τ huτ hioo
    have hbdτ := hbd τ (Ioo_subset_Icc_self hioo)
    rw [norm_stateSpaceH] at hbdτ
    have ha_le : |(wa τ).snd| ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans hbdτ
    dsimp only [b_rhs]
    calc |(1 - Real.pi ^ 2 / 4) * (wa τ).snd + u τ|
        ≤ |(1 - Real.pi ^ 2 / 4) * (wa τ).snd| + |u τ| := abs_add_le _ _
      _ = |1 - Real.pi ^ 2 / 4| * |(wa τ).snd| + |u τ| := by rw [abs_mul]
      _ ≤ |1 - Real.pi ^ 2 / 4| * R + (L_G * R + B_ext) :=
          add_le_add (mul_le_mul_of_nonneg_left ha_le (abs_nonneg _)) huτ
      _ = |1 - Real.pi ^ 2 / 4| * R + L_G * R + B_ext := by ring
  have hb_int_le : ∫ τ in s₁..s₂, |b_rhs τ| ≤
      (|1 - Real.pi ^ 2 / 4| * R + L_G * R + B_ext) * (s₂ - s₁) := by
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
    refine (integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mp hb_int).norm
      (integrable_const _) hb_ae).trans_eq ?_
    rw [integral_const, hμ_real, smul_eq_mul]; ring
  have hstep_bds := picard_time_bounds hr hLG hBext hs hs_le
  have hsum_int : (∫ τ in s₁..s₂, ‖shiftedForcing wa u τ‖) + ∫ τ in s₁..s₂, |b_rhs τ| ≤ r := by
    have hadd : C_f * (s₂ - s₁) + 4 * R ^ 3 * Real.sqrt (s₂ - s₁) +
        (|1 - Real.pi ^ 2 / 4| * R + L_G * R + B_ext) * (s₂ - s₁) =
        (R + 2 * L_G * R + 2 * B_ext + |1 - Real.pi ^ 2 / 4| * R + 2 * R ^ 3) * (s₂ - s₁) +
          4 * R ^ 3 * Real.sqrt (s₂ - s₁) := by
      dsimp only [C_f]; ring
    linarith [hstep_bds.1]
  have hwa'_cont : ContinuousOn wa' (Icc s₁ s₂) := by
    let eqv := (WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).symm
    have h1 : ContinuousOn z (Icc s₁ s₂) := ((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hz_sol).1
    have h2 : ContinuousOn (fun t ↦ wa₀.snd + ∫ τ in s₁..t, b_rhs τ) (Icc s₁ s₂) := by
      refine continuousOn_const.add ?_
      have hs_mem : s₁ ∈ uIcc s₁ s₂ := left_mem_uIcc
      have hcp := intervalIntegral.continuousOn_primitive_interval' hb_int hs_mem
      rwa [uIcc_of_le hs.le] at hcp
    exact eqv.continuous.comp_continuousOn (h1.prodMk h2)
  have hf_int_nn : 0 ≤ ∫ τ in s₁..s₂, ‖shiftedForcing wa u τ‖ :=
    intervalIntegral.integral_nonneg hs.le fun _ _ ↦ norm_nonneg _
  have hb_int_nn : 0 ≤ ∫ τ in s₁..s₂, |b_rhs τ| :=
    intervalIntegral.integral_nonneg hs.le fun _ _ ↦ abs_nonneg _
  have hwa₀_fst : ‖wa₀.fst‖ ≤ r := by
    have := hwa₀; rw [norm_stateSpaceH] at this; linarith [abs_nonneg wa₀.snd]
  refine ⟨wa', zH1, hwa'_cont, hzH1_mem, hzH1_val, fun t ht ↦ ?_, ?_, hz_sol, fun _ _ ↦ rfl⟩
  · rw [norm_stateSpaceH]
    change ‖z t‖ + |wa₀.snd + ∫ τ in s₁..t, b_rhs τ| ≤ 2 * r
    have hzt : ‖z t‖ ≤ ‖wa₀.fst‖ + ∫ τ in s₁..s₂, ‖shiftedForcing wa u τ‖ :=
      (hz_bd t ht).trans (add_le_add le_rfl
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mpr hf_int.norm)))
    have hat : |wa₀.snd + ∫ τ in s₁..t, b_rhs τ| ≤ |wa₀.snd| + ∫ τ in s₁..s₂, |b_rhs τ| :=
      (abs_add_le _ _).trans (add_le_add le_rfl
        ((intervalIntegral.abs_integral_le_integral_abs ht.1).trans
          (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hb_int.norm)))
    rw [norm_stateSpaceH] at hwa₀
    linarith
  · refine hz_grad.trans ?_
    exact pow_le_pow_left₀ (add_nonneg (norm_nonneg _) hf_int_nn) (by linarith) 2

private lemma picard_iter_seq {r L_G B_ext s₁ s₂ : ℝ} (hr : 0 < r) (hLG : 0 ≤ L_G)
    (hBext : 0 ≤ B_ext) (hs : s₁ < s₂) (hs_le : s₂ ≤ s₁ + picardTimeStep r L_G B_ext)
    {wa₀ : StateSpaceH} (hwa₀ : ‖wa₀‖ ≤ r) {G : StateSpaceH → ℝ} (hG0 : G 0 = 0)
    (hG_lip : ∀ z₁ z₂ : StateSpaceH, |G z₁ - G z₂| ≤ L_G * ‖z₁ - z₂‖)
    {u_ext : ℝ → ℝ} (hu_int : IntervalIntegrable u_ext volume s₁ s₂)
    (hu_bdd : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂), |u_ext τ| ≤ B_ext) :
    ∃ (wa : ℕ → ℝ → StateSpaceH) (wH1 : ℕ → ℝ → UnitIntervalH10),
      (∀ n, ContinuousOn (wa n) (Icc s₁ s₂)) ∧
      (∀ n, MemLp (wH1 n) 2 (volume.restrict (Ioo s₁ s₂))) ∧
      (∀ n, ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
        TauCeti.W1p.value (wH1 n τ : UnitIntervalH1) = (wa n τ).fst) ∧
      (∀ n, ∀ t ∈ Icc s₁ s₂, ‖wa n t‖ ≤ 2 * r) ∧
      (∀ n, ∫ τ in s₁..s₂,
        ‖TauCeti.W1p.gradient (wH1 n τ : UnitIntervalH1)‖ ^ 2 ≤ (2 * r) ^ 2) ∧
      (∀ n, IsDirichletHeatMildSolOn s₁ s₂ wa₀.fst
        (shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ)) (fun t ↦ (wa (n + 1) t).fst)) ∧
      (∀ n, ∀ t ∈ Icc s₁ s₂, (wa (n + 1) t).snd = wa₀.snd +
        ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (wa n τ).snd + (G (wa n τ) + u_ext τ))) := by
  let P : (ℝ → StateSpaceH) × (ℝ → UnitIntervalH10) → Prop := fun p ↦
    ContinuousOn p.1 (Icc s₁ s₂) ∧
    MemLp p.2 2 (volume.restrict (Ioo s₁ s₂)) ∧
    (∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (p.2 τ : UnitIntervalH1) = (p.1 τ).fst) ∧
    (∀ t ∈ Icc s₁ s₂, ‖p.1 t‖ ≤ 2 * r) ∧
    (∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (p.2 τ : UnitIntervalH1)‖ ^ 2 ≤ (2 * r) ^ 2)
  let StepRel (p p' : (ℝ → StateSpaceH) × (ℝ → UnitIntervalH10)) : Prop :=
    P p' ∧
    IsDirichletHeatMildSolOn s₁ s₂ wa₀.fst
      (shiftedForcing p.1 (fun τ ↦ G (p.1 τ) + u_ext τ)) (fun t ↦ (p'.1 t).fst) ∧
    (∀ t ∈ Icc s₁ s₂, (p'.1 t).snd = wa₀.snd +
      ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (p.1 τ).snd + (G (p.1 τ) + u_ext τ)))
  obtain ⟨wa_init, wH1₀, hc0, hm0, hv0, hbd0, hgrad0⟩ := picard_base_iter hr hs hwa₀
  have hP0 : P (wa_init, wH1₀) := ⟨hc0, hm0, hv0, hbd0, hgrad0⟩
  have hstep : ∀ p, P p → ∃ p', StepRel p p' := fun p hp ↦ by
    obtain ⟨wa', zH1, h1, h2, h3, h4, h5, h6, h7⟩ :=
      picard_next_step hr hLG hBext hs hs_le hwa₀ hG0 hG_lip hu_int hu_bdd
        hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    exact ⟨(wa', zH1), ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
  let next (s : { p // P p }) : { p // P p } :=
    ⟨(hstep s.1 s.2).choose, (hstep s.1 s.2).choose_spec.1⟩
  let seq : ℕ → { p // P p } := Nat.rec ⟨(wa_init, wH1₀), hP0⟩ (fun _ s ↦ next s)
  exact ⟨fun n ↦ (seq n).1.1, fun n ↦ (seq n).1.2, fun n ↦ (seq n).2.1,
    fun n ↦ (seq n).2.2.1, fun n ↦ (seq n).2.2.2.1, fun n ↦ (seq n).2.2.2.2.1,
    fun n ↦ (seq n).2.2.2.2.2,
    fun n ↦ (hstep (seq n).1 (seq n).2).choose_spec.2.1,
    fun n ↦ (hstep (seq n).1 (seq n).2).choose_spec.2.2⟩

private lemma picard_iter_diff {r L_G B_ext s₁ s₂ : ℝ} (hr : 0 < r) (hLG : 0 ≤ L_G)
    (hBext : 0 ≤ B_ext) (hs : s₁ < s₂) (hs_le : s₂ ≤ s₁ + picardTimeStep r L_G B_ext)
    (wa₀ : StateSpaceH) {G : StateSpaceH → ℝ}
    (hG_lip : ∀ z₁ z₂ : StateSpaceH, |G z₁ - G z₂| ≤ L_G * ‖z₁ - z₂‖)
    {u_ext : ℝ → ℝ} (hu_int : IntervalIntegrable u_ext volume s₁ s₂)
    {wa : ℕ → ℝ → StateSpaceH} {wH1 : ℕ → ℝ → UnitIntervalH10}
    (hc : ∀ n, ContinuousOn (wa n) (Icc s₁ s₂))
    (hm : ∀ n, MemLp (wH1 n) 2 (volume.restrict (Ioo s₁ s₂)))
    (hv : ∀ n, ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (wH1 n τ : UnitIntervalH1) = (wa n τ).fst)
    (hbd : ∀ n, ∀ t ∈ Icc s₁ s₂, ‖wa n t‖ ≤ 2 * r)
    (hgrad : ∀ n, ∫ τ in s₁..s₂,
      ‖TauCeti.W1p.gradient (wH1 n τ : UnitIntervalH1)‖ ^ 2 ≤ (2 * r) ^ 2)
    (hheat : ∀ n, IsDirichletHeatMildSolOn s₁ s₂ wa₀.fst
      (shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ)) (fun t ↦ (wa (n + 1) t).fst))
    (hode : ∀ n, ∀ t ∈ Icc s₁ s₂, (wa (n + 1) t).snd = wa₀.snd +
      ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (wa n τ).snd + (G (wa n τ) + u_ext τ))) :
    ∀ n : ℕ,
      (∀ t ∈ Icc s₁ s₂, ‖wa (n + 1) t - wa n t‖ ≤ (1 / 2 : ℝ) ^ n * (4 * r)) ∧
      (∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient
          ((wH1 (n + 1) τ - wH1 n τ : UnitIntervalH10) : UnitIntervalH1)‖ ^ 2 ≤
        ((1 / 2 : ℝ) ^ n * (4 * r)) ^ 2) := by
  let D₀ : ℝ := 4 * r
  have hD₀_nn : 0 ≤ D₀ := by positivity
  have hK_le := (picard_time_bounds hr hLG hBext hs hs_le).2
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · exact (norm_sub_le _ _).trans (by linarith [hbd 1 t ht, hbd 0 t ht])
    · have hsq_int : ∀ m, IntervalIntegrable
          (fun τ ↦ ‖TauCeti.W1p.gradient (wH1 m τ : UnitIntervalH1)‖ ^ 2) volume s₁ s₂ :=
        fun m ↦ intervalIntegrable_grad_sq hs.le (hm m)
      have hdiff_int : IntervalIntegrable (fun τ ↦ ‖TauCeti.W1p.gradient
          ((wH1 1 τ - wH1 0 τ : UnitIntervalH10) : UnitIntervalH1)‖ ^ 2) volume s₁ s₂ :=
        intervalIntegrable_grad_sq hs.le ((hm 1).sub (hm 0))
      have hpt : ∀ τ ∈ Icc s₁ s₂,
          ‖TauCeti.W1p.gradient
            ((wH1 1 τ - wH1 0 τ : UnitIntervalH10) : UnitIntervalH1)‖ ^ 2 ≤
          2 * ‖TauCeti.W1p.gradient (wH1 1 τ : UnitIntervalH1)‖ ^ 2 +
            2 * ‖TauCeti.W1p.gradient (wH1 0 τ : UnitIntervalH1)‖ ^ 2 := fun τ _ ↦ by
        rw [Submodule.coe_sub, TauCeti.W1p.gradient_sub]
        have h1 := norm_sub_le (TauCeti.W1p.gradient (wH1 1 τ : UnitIntervalH1))
          (TauCeti.W1p.gradient (wH1 0 τ : UnitIntervalH1))
        have h2 : (‖TauCeti.W1p.gradient (wH1 1 τ : UnitIntervalH1)‖ +
            ‖TauCeti.W1p.gradient (wH1 0 τ : UnitIntervalH1)‖) ^ 2 ≤
            2 * ‖TauCeti.W1p.gradient (wH1 1 τ : UnitIntervalH1)‖ ^ 2 +
              2 * ‖TauCeti.W1p.gradient (wH1 0 τ : UnitIntervalH1)‖ ^ 2 := by
          nlinarith [sq_nonneg (‖TauCeti.W1p.gradient (wH1 1 τ : UnitIntervalH1)‖ -
            ‖TauCeti.W1p.gradient (wH1 0 τ : UnitIntervalH1)‖)]
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
      refine (intervalIntegral.integral_mono_on hs.le hdiff_int
        (((hsq_int 1).const_mul 2).add ((hsq_int 0).const_mul 2)) hpt).trans ?_
      rw [intervalIntegral.integral_add ((hsq_int 1).const_mul 2) ((hsq_int 0).const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hg1 := hgrad 1
      have hg0 := hgrad 0
      nlinarith
  | succ n ih =>
    have hu_n : ∀ m, IntervalIntegrable (fun τ ↦ G (wa m τ) + u_ext τ) volume s₁ s₂ :=
      fun m ↦ ((continuous_of_lip hLG hG_lip).comp_continuousOn
        (hc m)).intervalIntegrable_of_Icc hs.le |>.add hu_int
    have hlip : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
        |(G (wa (n + 1) τ) + u_ext τ) - (G (wa n τ) + u_ext τ)| ≤
        L_G * ‖wa (n + 1) τ - wa n τ‖ :=
      Filter.Eventually.of_forall fun τ ↦ by
        rw [show (G (wa (n + 1) τ) + u_ext τ) - (G (wa n τ) + u_ext τ) =
            G (wa (n + 1) τ) - G (wa n τ) by ring]
        exact hG_lip _ _
    have hm_bds := mildStep_diff_bounds hs wa₀ (hc (n + 1)) (hc n) (hu_n (n + 1)) (hu_n n)
      (hm (n + 1)) (hm n) (hv (n + 1)) (hv n) (hheat (n + 1)) (hheat n)
      (hv (n + 2)) (hv (n + 1)) (hode (n + 1)) (hode n) (by positivity) (by positivity) hLG
      (mul_nonneg (pow_nonneg (by norm_num) n) hD₀_nn)
      (hbd (n + 1)) (hbd n) (hgrad (n + 1)) (hgrad n) hlip ih.1
    set K := (1 + 2 * L_G + |1 - Real.pi ^ 2 / 4| + 6 * (2 * r) ^ 2) * (s₂ - s₁) +
      12 * (2 * r) * (2 * r) * Real.sqrt (s₂ - s₁)
    have hK_bd : K * ((1 / 2 : ℝ) ^ n * D₀) ≤ (1 / 2 : ℝ) ^ (n + 1) * D₀ := by
      have hK_half : K ≤ 1 / 2 := by dsimp only [K]; linarith [hK_le]
      calc K * ((1 / 2 : ℝ) ^ n * D₀)
          ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * D₀) :=
            mul_le_mul_of_nonneg_right hK_half (mul_nonneg (pow_nonneg (by norm_num) n) hD₀_nn)
        _ = (1 / 2 : ℝ) ^ (n + 1) * D₀ := by rw [pow_succ']; ring
    refine ⟨fun t ht ↦ (hm_bds.1 t ht).trans hK_bd, hm_bds.2.trans ?_⟩
    have hK_nn : 0 ≤ K * ((1 / 2 : ℝ) ^ n * D₀) := by dsimp only [K]; positivity
    exact pow_le_pow_left₀ hK_nn hK_bd 2

private lemma picard_h10_limit {r s₁ s₂ : ℝ} (hr : 0 < r) (hs : s₁ < s₂)
    {wa : ℕ → ℝ → StateSpaceH} {wH1 : ℕ → ℝ → UnitIntervalH10}
    (hm : ∀ n, MemLp (wH1 n) 2 (volume.restrict (Ioo s₁ s₂)))
    (hv : ∀ n, ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (wH1 n τ : UnitIntervalH1) = (wa n τ).fst)
    (hdiff_grad : ∀ n : ℕ, ∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient
      ((wH1 (n + 1) τ - wH1 n τ : UnitIntervalH10) : UnitIntervalH1)‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ n * (4 * r)) ^ 2)
    {wa_lim : ℝ → StateSpaceH}
    (hwa_lim_tend : ∀ t ∈ Icc s₁ s₂, Tendsto (fun n ↦ wa n t) atTop (𝓝 (wa_lim t))) :
    ∃ wH1_lim : ℝ → UnitIntervalH10,
      MemLp wH1_lim 2 (volume.restrict (Ioo s₁ s₂)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
        TauCeti.W1p.value (wH1_lim τ : UnitIntervalH1) = (wa_lim τ).fst) := by
  let μ := volume.restrict (Ioo s₁ s₂)
  let D₀ : ℝ := 4 * r
  let wH1_Lp : ℕ → Lp UnitIntervalH10 2 μ := fun n ↦ (hm n).toLp (wH1 n)
  have hwH1_geom : ∀ n : ℕ,
      dist (wH1_Lp n) (wH1_Lp (n + 1)) ≤ (2 * Real.sqrt 2 * D₀) / 2 / 2 ^ n := fun n ↦ by
    rw [dist_comm, dist_eq_norm]
    have hsq : ‖wH1_Lp (n + 1) - wH1_Lp n‖ ^ 2 ≤ ((2 * Real.sqrt 2 * D₀) / 2 / 2 ^ n) ^ 2 := by
      dsimp only [wH1_Lp]
      rw [← MemLp.toLp_sub, MemLp.norm_toLp_sq]
      have hsq_int : Integrable (fun τ ↦ 2 * ‖TauCeti.W1p.gradient
          ((wH1 (n + 1) τ - wH1 n τ : UnitIntervalH10) : UnitIntervalH1)‖ ^ 2) μ :=
        (integrable_norm_sq_of_memLp
          (memLp_gradient_of_memLp_H10 ((hm (n + 1)).sub (hm n)))).const_mul 2
      have hsq_norm : Integrable (fun τ ↦ ‖wH1 (n + 1) τ - wH1 n τ‖ ^ 2) μ :=
        integrable_norm_sq_of_memLp ((hm (n + 1)).sub (hm n))
      have hle_pt : ∀ τ, ‖wH1 (n + 1) τ - wH1 n τ‖ ^ 2 ≤ 2 * ‖TauCeti.W1p.gradient
          ((wH1 (n + 1) τ - wH1 n τ : UnitIntervalH10) : UnitIntervalH1)‖ ^ 2 := fun τ ↦
        (norm_unitIntervalH10_sq_le_mul_norm_gradient_sq _).trans
          (mul_le_mul_of_nonneg_right (by linarith [one_add_inv_pi_sq_div_two_lt_one])
            (sq_nonneg _))
      have hgrad_ioo : ∫ τ in Ioo s₁ s₂, ‖TauCeti.W1p.gradient
          ((wH1 (n + 1) τ - wH1 n τ : UnitIntervalH10) : UnitIntervalH1)‖ ^ 2 ≤
          ((1 / 2 : ℝ) ^ n * D₀) ^ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
        exact hdiff_grad n
      have hint_mono : ∫ τ in Ioo s₁ s₂, ‖wH1 (n + 1) τ - wH1 n τ‖ ^ 2 ≤
          2 * ((1 / 2 : ℝ) ^ n * D₀) ^ 2 :=
        ((integral_mono hsq_norm hsq_int hle_pt).trans_eq (integral_const_mul _ _)).trans
          (mul_le_mul_of_nonneg_left hgrad_ioo zero_le_two)
      refine hint_mono.trans_eq ?_
      dsimp only [D₀]
      simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  obtain ⟨g_Lp, hg_tend⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hwH1_geom)
  let wH1_lim : ℝ → UnitIntervalH10 := g_Lp
  refine ⟨wH1_lim, Lp.memLp g_Lp, ?_⟩
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg_tend).exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ τ ∂μ, ∀ n : ℕ, (wH1_Lp n : ℝ → UnitIntervalH10) τ = wH1 n τ :=
    ae_all_iff.mpr fun n ↦ (hm n).coeFn_toLp
  have hval_all : ∀ᵐ τ ∂μ, ∀ n : ℕ,
      TauCeti.W1p.value (wH1 n τ : UnitIntervalH1) = (wa n τ).fst :=
    ae_all_iff.mpr hv
  filter_upwards [hns_ae, hcoe_all, hval_all, ae_restrict_mem measurableSet_Ioo] with
    τ hτ_tend hcoe hval hioo
  let valL : UnitIntervalH10 →L[ℝ] UnitIntervalL2 :=
    TauCeti.W1p.valueL.comp (Submodule.subtypeL _)
  have hval_eq : ∀ u : UnitIntervalH10, valL u = TauCeti.W1p.value (u : UnitIntervalH1) :=
    fun u ↦ by
      dsimp only [valL]
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, TauCeti.W1p.valueL_apply]
  have ht1 : Tendsto (fun i ↦ TauCeti.W1p.value (wH1 (ns i) τ : UnitIntervalH1)) atTop
      (𝓝 (TauCeti.W1p.value (wH1_lim τ : UnitIntervalH1))) := by
    have ht_coe : Tendsto (fun i ↦ wH1 (ns i) τ) atTop (𝓝 (wH1_lim τ)) :=
      hτ_tend.congr fun i ↦ hcoe (ns i)
    have ht_val := valL.continuous.continuousAt.tendsto.comp ht_coe
    rw [hval_eq] at ht_val
    exact ht_val.congr fun i ↦ hval_eq (wH1 (ns i) τ)
  have ht2 : Tendsto (fun i ↦ TauCeti.W1p.value (wH1 (ns i) τ : UnitIntervalH1)) atTop
      (𝓝 (wa_lim τ).fst) := by
    let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
    have hfst : Tendsto (fun i ↦ (wa (ns i) τ).fst) atTop (𝓝 (wa_lim τ).fst) :=
      (continuous_fst.comp eqv.continuous).continuousAt.tendsto.comp
        ((hwa_lim_tend τ (Ioo_subset_Icc_self hioo)).comp hns_mono.tendsto_atTop)
    exact hfst.congr fun i ↦ (hval (ns i)).symm
  exact tendsto_nhds_unique ht1 ht2

private lemma picard_ode_limit {r L_G s₁ s₂ : ℝ} (hr : 0 < r) (hs : s₁ < s₂) (hLG : 0 ≤ L_G)
    {wa₀ : StateSpaceH} {G : StateSpaceH → ℝ}
    (hG_lip : ∀ z₁ z₂ : StateSpaceH, |G z₁ - G z₂| ≤ L_G * ‖z₁ - z₂‖)
    {u_ext : ℝ → ℝ} (hu_int : IntervalIntegrable u_ext volume s₁ s₂)
    {wa : ℕ → ℝ → StateSpaceH} {wa_lim : ℝ → StateSpaceH}
    (hc : ∀ n, ContinuousOn (wa n) (Icc s₁ s₂))
    (hode : ∀ n, ∀ t ∈ Icc s₁ s₂, (wa (n + 1) t).snd = wa₀.snd +
      ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (wa n τ).snd + (G (wa n τ) + u_ext τ)))
    (hwa_lim_cont : ContinuousOn wa_lim (Icc s₁ s₂))
    (hwa_lim_tend : ∀ t ∈ Icc s₁ s₂, Tendsto (fun n ↦ wa n t) atTop (𝓝 (wa_lim t)))
    (hwa_rate : ∀ n : ℕ, ∀ t ∈ Icc s₁ s₂, ‖wa n t - wa_lim t‖ ≤ (2 * (4 * r)) / 2 ^ n) :
    ∀ t ∈ Icc s₁ s₂, (wa_lim t).snd = wa₀.snd +
      ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (wa_lim τ).snd + (G (wa_lim τ) + u_ext τ)) := by
  let u_lim : ℝ → ℝ := fun τ ↦ G (wa_lim τ) + u_ext τ
  have hu_lim_int : IntervalIntegrable u_lim volume s₁ s₂ :=
    ((continuous_of_lip hLG hG_lip).comp_continuousOn hwa_lim_cont).intervalIntegrable_of_Icc
      hs.le |>.add hu_int
  intro t ht
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have hlhs : Tendsto (fun n ↦ (wa (n + 1) t).snd) atTop (𝓝 (wa_lim t).snd) :=
    ((continuous_snd.comp eqv.continuous).continuousAt.tendsto.comp
      (hwa_lim_tend t ht)).comp (tendsto_add_atTop_nat 1)
  have hdiff_int : ∀ n, |∫ τ in s₁..t,
      (((1 - Real.pi ^ 2 / 4) * (wa n τ).snd + (G (wa n τ) + u_ext τ)) -
        ((1 - Real.pi ^ 2 / 4) * (wa_lim τ).snd + u_lim τ))| ≤
      (|1 - Real.pi ^ 2 / 4| + L_G) * (s₂ - s₁) * ((2 * (4 * r)) / 2 ^ n) := fun n ↦ by
    have hi1 : IntervalIntegrable
        (fun τ ↦ (1 - Real.pi ^ 2 / 4) * (wa n τ).snd + (G (wa n τ) + u_ext τ)) volume s₁ t :=
      (intervalIntegrable_ode_rhs hs.le (hc n)
        (((continuous_of_lip hLG hG_lip).comp_continuousOn (hc n)).intervalIntegrable_of_Icc
          hs.le |>.add hu_int)).mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hs.le]; exact Icc_subset_Icc_right ht.2)
    have hi2 : IntervalIntegrable
        (fun τ ↦ (1 - Real.pi ^ 2 / 4) * (wa_lim τ).snd + u_lim τ) volume s₁ t :=
      (intervalIntegrable_ode_rhs hs.le hwa_lim_cont hu_lim_int).mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hs.le]; exact Icc_subset_Icc_right ht.2)
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
    refine (intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).norm
      (intervalIntegrable_const (c := (|1 - Real.pi ^ 2 / 4| + L_G) * ((2 * (4 * r)) / 2 ^ n)))
      fun τ hτ ↦ ?_).trans ?_
    · have hτ' : τ ∈ Icc s₁ s₂ := ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [Real.norm_eq_abs, show ((1 - Real.pi ^ 2 / 4) * (wa n τ).snd + (G (wa n τ) +
          u_ext τ)) - ((1 - Real.pi ^ 2 / 4) * (wa_lim τ).snd + u_lim τ) =
          (1 - Real.pi ^ 2 / 4) * ((wa n τ).snd - (wa_lim τ).snd) +
            (G (wa n τ) - G (wa_lim τ)) by dsimp only [u_lim]; ring]
      have ha_sub : |(wa n τ).snd - (wa_lim τ).snd| ≤ ‖wa n τ - wa_lim τ‖ := by
        rw [show (wa n τ).snd - (wa_lim τ).snd = (wa n τ - wa_lim τ).snd from rfl,
          norm_stateSpaceH]
        exact le_add_of_nonneg_left (norm_nonneg _)
      refine (abs_add_le _ _).trans ?_; rw [abs_mul]
      calc |1 - Real.pi ^ 2 / 4| * |(wa n τ).snd - (wa_lim τ).snd| + |G (wa n τ) - G (wa_lim τ)|
          ≤ |1 - Real.pi ^ 2 / 4| * ‖wa n τ - wa_lim τ‖ + L_G * ‖wa n τ - wa_lim τ‖ :=
            add_le_add (mul_le_mul_of_nonneg_left ha_sub (abs_nonneg _)) (hG_lip _ _)
        _ = (|1 - Real.pi ^ 2 / 4| + L_G) * ‖wa n τ - wa_lim τ‖ := by ring
        _ ≤ (|1 - Real.pi ^ 2 / 4| + L_G) * ((2 * (4 * r)) / 2 ^ n) :=
            mul_le_mul_of_nonneg_left (hwa_rate n τ hτ') (by positivity)
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      calc (t - s₁) * ((|1 - Real.pi ^ 2 / 4| + L_G) * (2 * (4 * r) / 2 ^ n))
          ≤ (s₂ - s₁) * ((|1 - Real.pi ^ 2 / 4| + L_G) * (2 * (4 * r) / 2 ^ n)) :=
            mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
        _ = (|1 - Real.pi ^ 2 / 4| + L_G) * (s₂ - s₁) * (2 * (4 * r) / 2 ^ n) := by ring
  have hrhs_tend : Tendsto (fun n ↦ wa₀.snd +
      ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (wa n τ).snd + (G (wa n τ) + u_ext τ))) atTop
      (𝓝 (wa₀.snd + ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (wa_lim τ).snd + u_lim τ))) := by
    refine tendsto_const_nhds.add ?_
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : Tendsto (fun n : ℕ ↦ (|1 - Real.pi ^ 2 / 4| + L_G) * (s₂ - s₁) *
        ((2 * (4 * r)) / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
      have h1 := (hpow.const_mul (2 * (4 * r))).const_mul ((|1 - Real.pi ^ 2 / 4| + L_G) *
        (s₂ - s₁))
      rw [mul_zero, mul_zero] at h1
      exact h1.congr fun n ↦ by rw [one_div, inv_pow]; ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
    rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub]
    · exact hdiff_int n
    · exact (intervalIntegrable_ode_rhs hs.le (hc n)
        (((continuous_of_lip hLG hG_lip).comp_continuousOn (hc n)).intervalIntegrable_of_Icc
          hs.le |>.add hu_int)).mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hs.le]; exact Icc_subset_Icc_right ht.2)
    · exact (intervalIntegrable_ode_rhs hs.le hwa_lim_cont hu_lim_int).mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hs.le]; exact Icc_subset_Icc_right ht.2)
  exact tendsto_nhds_unique hlhs (hrhs_tend.congr fun n ↦ (hode n t ht).symm)

private lemma picard_heat_limit {r L_G s₁ s₂ : ℝ} (hr : 0 < r) (hs : s₁ < s₂) (hLG : 0 ≤ L_G)
    {wa₀ : StateSpaceH} {G : StateSpaceH → ℝ}
    (hG_lip : ∀ z₁ z₂ : StateSpaceH, |G z₁ - G z₂| ≤ L_G * ‖z₁ - z₂‖)
    {u_ext : ℝ → ℝ} (hu_int : IntervalIntegrable u_ext volume s₁ s₂)
    {wa : ℕ → ℝ → StateSpaceH} {wH1 : ℕ → ℝ → UnitIntervalH10}
    (hc : ∀ n, ContinuousOn (wa n) (Icc s₁ s₂))
    (hm : ∀ n, MemLp (wH1 n) 2 (volume.restrict (Ioo s₁ s₂)))
    (hv : ∀ n, ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (wH1 n τ : UnitIntervalH1) = (wa n τ).fst)
    (hbd : ∀ n, ∀ t ∈ Icc s₁ s₂, ‖wa n t‖ ≤ 2 * r)
    (hgrad : ∀ n, ∫ τ in s₁..s₂,
      ‖TauCeti.W1p.gradient (wH1 n τ : UnitIntervalH1)‖ ^ 2 ≤ (2 * r) ^ 2)
    (hheat : ∀ n, IsDirichletHeatMildSolOn s₁ s₂ wa₀.fst
      (shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ)) (fun t ↦ (wa (n + 1) t).fst))
    {wa_lim : ℝ → StateSpaceH} {wH1_lim : ℝ → UnitIntervalH10}
    (hwa_lim_cont : ContinuousOn wa_lim (Icc s₁ s₂))
    (hwa_lim_bd : ∀ t ∈ Icc s₁ s₂, ‖wa_lim t‖ ≤ 2 * r)
    (hwa_lim_tend : ∀ t ∈ Icc s₁ s₂, Tendsto (fun n ↦ wa n t) atTop (𝓝 (wa_lim t)))
    (hwa_rate : ∀ n : ℕ, ∀ t ∈ Icc s₁ s₂, ‖wa n t - wa_lim t‖ ≤ (2 * (4 * r)) / 2 ^ n)
    (hwH1_lim_mem : MemLp wH1_lim 2 (volume.restrict (Ioo s₁ s₂)))
    (hwH1_lim_val : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (wH1_lim τ : UnitIntervalH1) = (wa_lim τ).fst) :
    IsDirichletHeatMildSolOn s₁ s₂ wa₀.fst
      (shiftedForcing wa_lim (fun τ ↦ G (wa_lim τ) + u_ext τ)) (fun t ↦ (wa_lim t).fst) := by
  let μ := volume.restrict (Ioo s₁ s₂)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hμ_real : μ.real univ = s₂ - s₁ := by
    simp [μ, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.le)]
  let u_lim : ℝ → ℝ := fun τ ↦ G (wa_lim τ) + u_ext τ
  have hu_lim_int : IntervalIntegrable u_lim volume s₁ s₂ :=
    ((continuous_of_lip hLG hG_lip).comp_continuousOn hwa_lim_cont).intervalIntegrable_of_Icc
      hs.le |>.add hu_int
  have hf_lim_int : IntegrableOn (shiftedForcing wa_lim u_lim) (Ioo s₁ s₂) := by
    rw [show shiftedForcing wa_lim u_lim = fun τ ↦ (wa_lim τ).fst - boundaryLiftOp (u_lim τ) -
        cubicNemytskiiL2 (boundaryLiftOp (wa_lim τ).snd + (wa_lim τ).fst) from
      funext fun τ ↦ shiftedForcing_def wa_lim u_lim τ]
    exact integrableOn_shiftedForcing hs.le hwa_lim_cont hu_lim_int hwH1_lim_mem hwH1_lim_val
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have hfst_cont : ContinuousOn (fun t ↦ (wa_lim t).fst) (Icc s₁ s₂) :=
    continuous_fst.comp_continuousOn (eqv.continuous.comp_continuousOn hwa_lim_cont)
  refine (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr ⟨hfst_cont, fun t ht ↦ ?_,
    wH1_lim, hwH1_lim_mem, hwH1_lim_val⟩
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  let g_lim : ℝ → ℝ := fun τ ↦ ‖TauCeti.W1p.gradient (wH1_lim τ : UnitIntervalH1)‖
  have hg_lim_int : Integrable g_lim μ :=
    (memLp_gradient_of_memLp_H10 hwH1_lim_mem).norm.integrable one_le_two
  let M_grad : ℝ := ∫ τ in Ioo s₁ s₂, g_lim τ
  let R := 2 * r
  let D₀ : ℝ := 4 * r
  have hf_step_err : ∀ n : ℕ, ‖(wa (n + 1) t).fst - mildHeatCurve s₁ wa₀.fst
      (shiftedForcing wa_lim u_lim) t‖ ≤
      ((1 + L_G + 6 * R ^ 2) * (s₂ - s₁) + 6 * R * (R * Real.sqrt (s₂ - s₁)) +
        6 * R * M_grad) * ((2 * D₀) / 2 ^ n) := fun n ↦ by
    have hu_n : IntervalIntegrable (fun τ ↦ G (wa n τ) + u_ext τ) volume s₁ s₂ :=
      ((continuous_of_lip hLG hG_lip).comp_continuousOn (hc n)).intervalIntegrable_of_Icc
        hs.le |>.add hu_int
    have hf_n : IntegrableOn
        (shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ)) (Ioo s₁ s₂) := by
      rw [show shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) = fun τ ↦
          (wa n τ).fst - boundaryLiftOp (G (wa n τ) + u_ext τ) -
            cubicNemytskiiL2 (boundaryLiftOp (wa n τ).snd + (wa n τ).fst) from
        funext fun τ ↦ shiftedForcing_def (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) τ]
      exact integrableOn_shiftedForcing hs.le (hc n) hu_n (hm n) (hv n)
    have hf_diff : IntegrableOn
        (shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) - shiftedForcing wa_lim u_lim)
        (Ioo s₁ s₂) := hf_n.sub hf_lim_int
    have hm_eq := ((isDirichletHeatMildSolOn_def _ _ _ _ _).mp (hheat n)).2.1 t ht
    rw [hm_eq, mildHeatCurve_def, add_sub_add_left_eq_sub]
    have hsub_int : (∫ τ in s₁..t, S (t - τ).toNNReal
          (shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) τ)) -
        ∫ τ in s₁..t, S (t - τ).toNNReal (shiftedForcing wa_lim u_lim τ) =
        ∫ τ in s₁..t, S (t - τ).toNNReal
          ((shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) -
            shiftedForcing wa_lim u_lim) τ) := by
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_dirichletSemigroupL2_apply hf_n ht)
        (intervalIntegrable_dirichletSemigroupL2_apply hf_lim_int ht)]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [Pi.sub_apply, map_sub]
    rw [hsub_int]
    have hnorm_le : ‖∫ τ in s₁..t, S (t - τ).toNNReal
        ((shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) -
          shiftedForcing wa_lim u_lim) τ)‖ ≤
        ∫ τ in s₁..s₂, ‖(shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) -
          shiftedForcing wa_lim u_lim) τ‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      refine (intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_dirichletSemigroupL2_apply hf_diff ht).norm
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          (hf_diff.mono_set (Ioo_subset_Ioo_right ht.2)).norm)
        fun τ _ ↦ ((S (t - τ).toNNReal).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right (S.contracting _) (norm_nonneg _)).trans_eq
            (one_mul _))).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mpr hf_diff.norm)
    refine hnorm_le.trans ?_
    let g_n : ℝ → ℝ := fun τ ↦ ‖TauCeti.W1p.gradient (wH1 n τ : UnitIntervalH1)‖
    have hg_n_int : Integrable g_n μ :=
      (memLp_gradient_of_memLp_H10 (hm n)).norm.integrable one_le_two
    have hg_n_le : ∫ τ in Ioo s₁ s₂, g_n τ ≤ R * Real.sqrt (s₂ - s₁) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
      exact integral_norm_gradient_le_sqrt hs.le (hm n) (by positivity) (hgrad n)
    let ε_n : ℝ := (2 * D₀) / 2 ^ n
    have hε_nn : 0 ≤ ε_n := by positivity
    have hae_diff : ∀ᵐ τ ∂μ, ‖(shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) -
        shiftedForcing wa_lim u_lim) τ‖ ≤
        (1 + L_G + 6 * R ^ 2) * ε_n + 6 * R * ε_n * g_n τ + 6 * R * ε_n * g_lim τ := by
      filter_upwards [hv n, hwH1_lim_val, ae_restrict_mem measurableSet_Ioo] with
        τ hn_val hlim_val hioo
      have hicc := Ioo_subset_Icc_self hioo
      have hb1 := hbd n τ hicc
      have hb2 := hwa_lim_bd τ hicc
      rw [norm_stateSpaceH] at hb1 hb2
      have hw1 : ‖(wa n τ).fst‖ ≤ R := (le_add_of_nonneg_right (abs_nonneg _)).trans hb1
      have ha1 : |(wa n τ).snd| ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans hb1
      have hw2 : ‖(wa_lim τ).fst‖ ≤ R := (le_add_of_nonneg_right (abs_nonneg _)).trans hb2
      have ha2 : |(wa_lim τ).snd| ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans hb2
      have ha1_sq : (wa n τ).snd ^ 2 ≤ R ^ 2 := by
        nlinarith [abs_nonneg (wa n τ).snd, sq_abs (wa n τ).snd]
      have ha2_sq : (wa_lim τ).snd ^ 2 ≤ R ^ 2 := by
        nlinarith [abs_nonneg (wa_lim τ).snd, sq_abs (wa_lim τ).snd]
      have hcub := norm_cubicNemytskiiL2_shifted_sub_le (wH1 n τ) (wH1_lim τ)
        (wa n τ).snd (wa_lim τ).snd
      rw [hn_val, hlim_val] at hcub
      have hgn_nn : 0 ≤ g_n τ := norm_nonneg _
      have hgl_nn : 0 ≤ g_lim τ := norm_nonneg _
      have hM : (3 / 2 : ℝ) * ((2 * (wa n τ).snd ^ 2 + 4 * ‖(wa n τ).fst‖ * g_n τ) +
            (2 * (wa_lim τ).snd ^ 2 + 4 * ‖(wa_lim τ).fst‖ * g_lim τ)) ≤
          6 * R ^ 2 + 6 * R * g_n τ + 6 * R * g_lim τ := by
        nlinarith [mul_le_mul_of_nonneg_right hw1 hgn_nn, mul_le_mul_of_nonneg_right hw2 hgl_nn]
      change _ ≤ _ * (‖(wa n τ - wa_lim τ).fst‖ + |(wa n τ - wa_lim τ).snd|) at hcub
      rw [← norm_stateSpaceH] at hcub
      have hcub' := hcub.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
      have hlin : ‖(wa n τ - wa_lim τ).fst -
          boundaryLiftOp ((G (wa n τ) + u_ext τ) - u_lim τ)‖ ≤
          (1 + L_G) * ‖wa n τ - wa_lim τ‖ := by
        have h1 : ‖(wa n τ - wa_lim τ).fst‖ ≤ ‖wa n τ - wa_lim τ‖ := by
          rw [norm_stateSpaceH]; exact le_add_of_nonneg_right (abs_nonneg _)
        have h2 : ‖boundaryLiftOp ((G (wa n τ) + u_ext τ) - u_lim τ)‖ ≤
            L_G * ‖wa n τ - wa_lim τ‖ := by
          refine (norm_boundaryLiftOp_apply_le _).trans ?_
          rw [show (G (wa n τ) + u_ext τ) - u_lim τ = G (wa n τ) - G (wa_lim τ) by
            dsimp only [u_lim]; ring]
          exact hG_lip _ _
        exact (norm_sub_le _ _).trans (by linarith)
      have hfeq : (shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) -
          shiftedForcing wa_lim u_lim) τ =
          ((wa n τ - wa_lim τ).fst - boundaryLiftOp ((G (wa n τ) + u_ext τ) - u_lim τ)) -
            (cubicNemytskiiL2 (boundaryLiftOp (wa n τ).snd + (wa n τ).fst) -
              cubicNemytskiiL2 (boundaryLiftOp (wa_lim τ).snd + (wa_lim τ).fst)) := by
        rw [Pi.sub_apply, shiftedForcing_def, shiftedForcing_def, map_sub]
        change _ = ((wa n τ).fst - (wa_lim τ).fst - _) - _; abel
      have htot : ‖(shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) -
          shiftedForcing wa_lim u_lim) τ‖ ≤
          (1 + L_G + 6 * R ^ 2 + 6 * R * g_n τ + 6 * R * g_lim τ) * ‖wa n τ - wa_lim τ‖ := by
        rw [hfeq]
        exact (norm_sub_le _ _).trans (by linarith [hlin, hcub'])
      have hcnn : 0 ≤ 1 + L_G + 6 * R ^ 2 + 6 * R * g_n τ + 6 * R * g_lim τ := by positivity
      calc ‖(shiftedForcing (wa n) (fun τ ↦ G (wa n τ) + u_ext τ) -
            shiftedForcing wa_lim u_lim) τ‖
          ≤ (1 + L_G + 6 * R ^ 2 + 6 * R * g_n τ + 6 * R * g_lim τ) * ‖wa n τ - wa_lim τ‖ := htot
        _ ≤ (1 + L_G + 6 * R ^ 2 + 6 * R * g_n τ + 6 * R * g_lim τ) * ε_n :=
            mul_le_mul_of_nonneg_left (hwa_rate n τ hicc) hcnn
        _ = (1 + L_G + 6 * R ^ 2) * ε_n + 6 * R * ε_n * g_n τ + 6 * R * ε_n * g_lim τ := by
            ring
    have hdom_int : Integrable (fun τ ↦ (1 + L_G + 6 * R ^ 2) * ε_n + 6 * R * ε_n * g_n τ +
        6 * R * ε_n * g_lim τ) μ :=
      ((integrable_const _).add (hg_n_int.const_mul _)).add (hg_lim_int.const_mul _)
    have h12 : Integrable (fun x ↦ (1 + L_G + 6 * R ^ 2) * ε_n + 6 * R * ε_n * g_n x) μ :=
      (integrable_const _).add (hg_n_int.const_mul _)
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
    refine (integral_mono_ae hf_diff.norm hdom_int hae_diff).trans ?_
    rw [integral_add h12 (hg_lim_int.const_mul (6 * R * ε_n)),
      integral_add (integrable_const _) (hg_n_int.const_mul (6 * R * ε_n)),
      integral_const, hμ_real, smul_eq_mul, integral_const_mul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hg_n_le (by positivity : 0 ≤ 6 * R * ε_n)
    dsimp only [M_grad, ε_n]; nlinarith
  have hfst_tend : Tendsto (fun n ↦ (wa (n + 1) t).fst) atTop (𝓝 (wa_lim t).fst) :=
    ((continuous_fst.comp eqv.continuous).continuousAt.tendsto.comp
      (hwa_lim_tend t ht)).comp (tendsto_add_atTop_nat 1)
  have hcurve_tend : Tendsto (fun n ↦ (wa (n + 1) t).fst) atTop
      (𝓝 (mildHeatCurve s₁ wa₀.fst (shiftedForcing wa_lim u_lim) t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : Tendsto (fun n : ℕ ↦ ((1 + L_G + 6 * R ^ 2) * (s₂ - s₁) +
        6 * R * (R * Real.sqrt (s₂ - s₁)) + 6 * R * M_grad) * ((2 * D₀) / (2 : ℝ) ^ n)) atTop
        (𝓝 0) := by
      have h1 := (hpow.const_mul (2 * D₀)).const_mul ((1 + L_G + 6 * R ^ 2) * (s₂ - s₁) +
        6 * R * (R * Real.sqrt (s₂ - s₁)) + 6 * R * M_grad)
      rw [mul_zero, mul_zero] at h1
      exact h1.congr fun n ↦ by rw [one_div, inv_pow]; ring
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hf_step_err h0
  exact (tendsto_nhds_unique hfst_tend hcurve_tend).trans (mildHeatCurve_def _ _ _ _)

private lemma exists_local_shiftedMildSol_unified {r L_G B_ext s₁ s₂ : ℝ} (hr : 0 < r)
    (hLG : 0 ≤ L_G) (hBext : 0 ≤ B_ext) (hs : s₁ < s₂)
    (hs_le : s₂ ≤ s₁ + picardTimeStep r L_G B_ext)
    {wa₀ : StateSpaceH} (hwa₀ : ‖wa₀‖ ≤ r) {G : StateSpaceH → ℝ} (hG0 : G 0 = 0)
    (hG_lip : ∀ z₁ z₂ : StateSpaceH, |G z₁ - G z₂| ≤ L_G * ‖z₁ - z₂‖)
    {u_ext : ℝ → ℝ} (hu_int : IntervalIntegrable u_ext volume s₁ s₂)
    (hu_bdd : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂), |u_ext τ| ≤ B_ext) :
    ∃ wa : ℝ → StateSpaceH,
      IsShiftedMildSolOn s₁ s₂ wa₀ (fun τ ↦ G (wa τ) + u_ext τ) wa ∧
      (∀ t ∈ Icc s₁ s₂, ‖wa t‖ ≤ 2 * r) := by
  obtain ⟨wa, wH1, hc, hm, hv, hbd, hgrad, hheat, hode⟩ :=
    picard_iter_seq hr hLG hBext hs hs_le hwa₀ hG0 hG_lip hu_int hu_bdd
  have hdiff := picard_iter_diff hr hLG hBext hs hs_le wa₀ hG_lip hu_int hc hm hv hbd hgrad
    hheat hode
  let D₀ : ℝ := 4 * r
  let wa_lim : ℝ → StateSpaceH := fun t ↦ limUnder atTop (fun n ↦ wa n t)
  have hwa_geom : ∀ t ∈ Icc s₁ s₂, ∀ n : ℕ, dist (wa n t) (wa (n + 1) t) ≤ (2 * D₀) / 2 / 2 ^ n :=
    fun t ht n ↦ by
      rw [dist_comm, dist_eq_norm]
      exact ((hdiff n).1 t ht).trans_eq (by rw [one_div, inv_pow, div_eq_mul_inv]; ring)
  have hwa_lim_tend : ∀ t ∈ Icc s₁ s₂, Tendsto (fun n ↦ wa n t) atTop (𝓝 (wa_lim t)) :=
    fun t ht ↦ tendsto_nhds_limUnder
      (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hwa_geom t ht)))
  have hwa_rate : ∀ n : ℕ, ∀ t ∈ Icc s₁ s₂, ‖wa n t - wa_lim t‖ ≤ (2 * D₀) / 2 ^ n :=
    fun n t ht ↦ by
      rw [← dist_eq_norm]
      exact dist_le_of_le_geometric_two_of_tendsto (hwa_geom t ht) (hwa_lim_tend t ht) n
  have hwa_unif : TendstoUniformlyOn wa wa_lim atTop (Icc s₁ s₂) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have htend0 : Tendsto (fun n : ℕ ↦ (2 * D₀) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have h1 := hpow.const_mul (2 * D₀)
      rw [mul_zero] at h1
      exact h1.congr fun n ↦ by rw [one_div, inv_pow]; ring
    obtain ⟨N, hN⟩ := (htend0.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (hwa_rate n t ht).trans_lt (hN n hn)
  have hwa_lim_cont : ContinuousOn wa_lim (Icc s₁ s₂) :=
    hwa_unif.continuousOn (Frequently.of_forall hc)
  have hwa_lim_bd : ∀ t ∈ Icc s₁ s₂, ‖wa_lim t‖ ≤ 2 * r := fun t ht ↦
    le_of_tendsto ((continuous_norm.continuousAt.tendsto).comp (hwa_lim_tend t ht))
      (Eventually.of_forall fun n ↦ hbd n t ht)
  obtain ⟨wH1_lim, hwH1_lim_mem, hwH1_lim_val⟩ :=
    picard_h10_limit hr hs hm hv (fun n ↦ (hdiff n).2) hwa_lim_tend
  have hode_lim := picard_ode_limit hr hs hLG hG_lip hu_int hc hode hwa_lim_cont hwa_lim_tend
    hwa_rate
  have hheat_lim := picard_heat_limit hr hs hLG hG_lip hu_int hc hm hv hbd hgrad hheat
    hwa_lim_cont hwa_lim_bd hwa_lim_tend hwa_rate hwH1_lim_mem hwH1_lim_val
  rw [show shiftedForcing wa_lim (fun τ ↦ G (wa_lim τ) + u_ext τ) = fun τ ↦
      (wa_lim τ).fst - boundaryLiftOp (G (wa_lim τ) + u_ext τ) -
        cubicNemytskiiL2 (boundaryLiftOp (wa_lim τ).snd + (wa_lim τ).fst) from
    funext fun τ ↦ shiftedForcing_def wa_lim (fun τ ↦ G (wa_lim τ) + u_ext τ) τ] at hheat_lim
  have hu_lim_int : IntervalIntegrable (fun τ ↦ G (wa_lim τ) + u_ext τ) volume s₁ s₂ :=
    ((continuous_of_lip hLG hG_lip).comp_continuousOn hwa_lim_cont).intervalIntegrable_of_Icc
      hs.le |>.add hu_int
  exact ⟨wa_lim, (isShiftedMildSolOn_def _ _ _ _ _).mpr
    ⟨hwa_lim_cont, hu_lim_int, hode_lim, hheat_lim⟩, hwa_lim_bd⟩

private lemma isShiftedMildSolOn_glue_lipschitzFeedback {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ ≤ t₃) {wa₀ : StateSpaceH} {G : StateSpaceH → ℝ} {wa₁ wa₂ : ℝ → StateSpaceH}
    (hsol₁ : IsShiftedMildSolOn t₁ t₂ wa₀ (fun τ ↦ G (wa₁ τ)) wa₁)
    (hsol₂ : IsShiftedMildSolOn t₂ t₃ (wa₁ t₂) (fun τ ↦ G (wa₂ τ)) wa₂) :
    let wa : ℝ → StateSpaceH := fun t ↦ if t ≤ t₂ then wa₁ t else wa₂ t
    IsShiftedMildSolOn t₁ t₃ wa₀ (fun τ ↦ G (wa τ)) wa := by
  intro wa
  have heq1 : Set.EqOn wa₁ wa (Icc t₁ t₂) := fun t ht ↦ by
    dsimp only [wa]; split_ifs with h
    · rfl
    · exact absurd ht.2 h
  have heq2 : Set.EqOn wa₂ wa (Icc t₂ t₃) := fun t ht ↦ by
    dsimp only [wa]
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · split_ifs with h
      · exact hsol₂.init h₂₃
      · exact absurd le_rfl h
    · split_ifs with h
      · exact absurd h hlt.not_ge
      · rfl
  have h1' : IsShiftedMildSolOn t₁ t₂ wa₀ (fun τ ↦ G (wa τ)) wa := by
    have hcon : (fun τ ↦ G (wa₁ τ)) =ᵐ[volume.restrict (Ioo t₁ t₂)] (fun τ ↦ G (wa τ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [heq1 (Ioo_subset_Icc_self hτ)]
    exact ((IsShiftedMildSolOn.congr_control h₁₂ hcon).mp hsol₁).congr_sol heq1
  have h2' : IsShiftedMildSolOn t₂ t₃ (wa t₂) (fun τ ↦ G (wa τ)) wa := by
    have hcon : (fun τ ↦ G (wa₂ τ)) =ᵐ[volume.restrict (Ioo t₂ t₃)] (fun τ ↦ G (wa τ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [heq2 (Ioo_subset_Icc_self hτ)]
    have hinit : wa₁ t₂ = wa t₂ := heq1 (right_mem_Icc.mpr h₁₂)
    rw [hinit] at hsol₂
    exact ((IsShiftedMildSolOn.congr_control h₂₃ hcon).mp hsol₂).congr_sol heq2
  exact h1'.trans h₁₂ h₂₃ h2'

private lemma isShiftedMildSolOn_glue_boundedControl {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ ≤ t₃) {wa₀ : StateSpaceH} {g : ℝ → ℝ} {wa₁ wa₂ : ℝ → StateSpaceH}
    (hsol₁ : IsShiftedMildSolOn t₁ t₂ wa₀ g wa₁)
    (hsol₂ : IsShiftedMildSolOn t₂ t₃ (wa₁ t₂) g wa₂) :
    let wa : ℝ → StateSpaceH := fun t ↦ if t ≤ t₂ then wa₁ t else wa₂ t
    IsShiftedMildSolOn t₁ t₃ wa₀ g wa := by
  intro wa
  have heq1 : Set.EqOn wa₁ wa (Icc t₁ t₂) := fun t ht ↦ by
    dsimp only [wa]; split_ifs with h
    · rfl
    · exact absurd ht.2 h
  have heq2 : Set.EqOn wa₂ wa (Icc t₂ t₃) := fun t ht ↦ by
    dsimp only [wa]
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · split_ifs with h
      · exact hsol₂.init h₂₃
      · exact absurd le_rfl h
    · split_ifs with h
      · exact absurd h hlt.not_ge
      · rfl
  have h1' : IsShiftedMildSolOn t₁ t₂ wa₀ g wa := hsol₁.congr_sol heq1
  have h2' : IsShiftedMildSolOn t₂ t₃ (wa t₂) g wa := by
    have hinit : wa₁ t₂ = wa t₂ := heq1 (right_mem_Icc.mpr h₁₂)
    rw [hinit] at hsol₂
    exact hsol₂.congr_sol heq2
  exact h1'.trans h₁₂ h₂₃ h2'

private lemma existsUnique_maximal_shiftedMildSol_core (t₁ : ℝ) (wa₀ : StateSpaceH)
    (ctrl : (ℝ → StateSpaceH) → ℝ → ℝ)
    (h_congr : ∀ {T : ℝ} {wa₁ wa₂ : ℝ → StateSpaceH}, t₁ ≤ T → Set.EqOn wa₁ wa₂ (Icc t₁ T) →
      IsShiftedMildSolOn t₁ T wa₀ (ctrl wa₁) wa₁ → IsShiftedMildSolOn t₁ T wa₀ (ctrl wa₂) wa₂)
    (h_uniq : ∀ {T : ℝ} {wa₁ wa₂ : ℝ → StateSpaceH}, t₁ ≤ T →
      IsShiftedMildSolOn t₁ T wa₀ (ctrl wa₁) wa₁ →
      IsShiftedMildSolOn t₁ T wa₀ (ctrl wa₂) wa₂ → Set.EqOn wa₁ wa₂ (Icc t₁ T))
    (h_ext : ∀ r : ℝ, 0 < r → ∃ δ > 0, ∀ {t T' : ℝ} {wa_t : ℝ → StateSpaceH},
      t₁ ≤ t → t ≤ T' → T' ≤ t + δ → ‖wa_t t‖ ≤ r →
      IsShiftedMildSolOn t₁ t wa₀ (ctrl wa_t) wa_t →
      ∃ wa' : ℝ → StateSpaceH, IsShiftedMildSolOn t₁ T' wa₀ (ctrl wa') wa') :
    ∃ T_max : ℝ≥0∞, 0 < T_max ∧
      ∃ wa : ℝ → StateSpaceH,
        (∀ t₂ ∈ halfOpenHorizon t₁ T_max, IsShiftedMildSolOn t₁ t₂ wa₀ (ctrl wa) wa) ∧
        (∀ T : ℝ, t₁ ≤ T → ∀ wa' : ℝ → StateSpaceH,
          IsShiftedMildSolOn t₁ T wa₀ (ctrl wa') wa' →
          T ∈ halfOpenHorizon t₁ T_max ∧ Set.EqOn wa' wa (Icc t₁ T)) ∧
        (T_max ≠ ⊤ → Tendsto (fun t ↦ ‖wa t‖) (𝓝[<] (t₁ + T_max.toReal)) atTop) := by
  let E : Set ℝ := { T : ℝ | t₁ ≤ T ∧
    ∃ wa_T : ℝ → StateSpaceH, IsShiftedMildSolOn t₁ T wa₀ (ctrl wa_T) wa_T }
  let T_max : ℝ≥0∞ := ⨆ T ∈ E, ENNReal.ofReal (T - t₁)
  have hE_ext : ∀ {T : ℝ}, T ∈ E → ∃ T' > T, T' ∈ E := by
    intro T ⟨hT, wa_T, hsol_T⟩
    obtain ⟨δ, hδ, hex⟩ := h_ext (‖wa_T T‖ + 1) (by positivity)
    obtain ⟨wa', hsol'⟩ := hex hT (le_add_of_nonneg_right hδ.le) le_rfl (by linarith) hsol_T
    exact ⟨T + δ, by linarith, by linarith, wa', hsol'⟩
  have hT_pos : 0 < T_max := by
    have ht1_mem : t₁ ∈ E := ⟨le_rfl, _, isShiftedMildSolOn_refl t₁ wa₀ _⟩
    obtain ⟨T', hT'_gt, hT'_mem⟩ := hE_ext ht1_mem
    have hlt : 0 < ENNReal.ofReal (T' - t₁) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hT'_gt)
    exact hlt.trans_le (le_biSup (fun T ↦ ENNReal.ofReal (T - t₁)) hT'_mem)
  have hE_iff : ∀ {T : ℝ}, t₁ ≤ T → (T ∈ E ↔ T ∈ halfOpenHorizon t₁ T_max) := by
    intro T hT
    rw [mem_halfOpenHorizon_iff hT_pos]
    constructor
    · intro hTE
      obtain ⟨T', hT'_gt, hT'_mem⟩ := hE_ext hTE
      refine ⟨hT, ?_⟩
      have hlt : ENNReal.ofReal (T - t₁) < ENNReal.ofReal (T' - t₁) :=
        (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (lt_of_le_of_lt hT hT'_gt))).mpr (by linarith)
      exact hlt.trans_le (le_biSup (fun S ↦ ENNReal.ofReal (S - t₁)) hT'_mem)
    · rintro ⟨_, hlt⟩
      dsimp only [T_max] at hlt
      rw [lt_iSup_iff] at hlt
      obtain ⟨S, hSE⟩ := hlt
      rw [lt_iSup_iff] at hSE
      obtain ⟨hS_mem, hS_lt⟩ := hSE
      have hT_lt_S : T < S := by
        by_contra hle; push Not at hle
        exact hS_lt.not_ge (ENNReal.ofReal_le_ofReal (sub_le_sub_right hle t₁))
      obtain ⟨_, wa_S, hsol_S⟩ := hS_mem
      have hsub := hsol_S.mono_Icc le_rfl hT hT_lt_S.le
      rw [hsol_S.init (hT.trans hT_lt_S.le)] at hsub
      exact ⟨hT, wa_S, hsub⟩
  classical
  let wa : ℝ → StateSpaceH := fun t ↦
    if h : t ∈ halfOpenHorizon t₁ T_max then
      ((hE_iff ((mem_halfOpenHorizon_iff hT_pos).mp h).1).mpr h).2.choose t
    else 0
  have hwa_eq : ∀ {t₂ : ℝ} (ht₂ : t₂ ∈ halfOpenHorizon t₁ T_max) {sol₂ : ℝ → StateSpaceH},
      IsShiftedMildSolOn t₁ t₂ wa₀ (ctrl sol₂) sol₂ → Set.EqOn sol₂ wa (Icc t₁ t₂) := by
    intro t₂ ht₂ sol₂ hsol₂ t ht
    have ht₂' := (mem_halfOpenHorizon_iff hT_pos).mp ht₂
    have ht_mem : t ∈ halfOpenHorizon t₁ T_max := (mem_halfOpenHorizon_iff hT_pos).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal (sub_le_sub_right ht.2 t₁)).trans_lt ht₂'.2⟩
    have hsol_t := ((hE_iff ht.1).mpr ht_mem).2.choose_spec
    have hsol₂_sub := hsol₂.mono_Icc le_rfl ht.1 ht.2
    rw [hsol₂.init ht₂'.1] at hsol₂_sub
    have heq := h_uniq ht.1 hsol₂_sub hsol_t
    dsimp only [wa]; split_ifs
    exact heq (right_mem_Icc.mpr ht.1)
  have hwa_sol : ∀ t₂ ∈ halfOpenHorizon t₁ T_max, IsShiftedMildSolOn t₁ t₂ wa₀ (ctrl wa) wa := by
    intro t₂ ht₂
    have ht₂' := (mem_halfOpenHorizon_iff hT_pos).mp ht₂
    obtain ⟨_, sol₂, hsol₂⟩ := (hE_iff ht₂'.1).mpr ht₂
    exact h_congr ht₂'.1 (hwa_eq ht₂ hsol₂) hsol₂
  refine ⟨T_max, hT_pos, wa, hwa_sol, fun T hT wa' hwa' ↦ ?_, fun hT_fin ↦ ?_⟩
  · have hTE : T ∈ halfOpenHorizon t₁ T_max := (hE_iff hT).mp ⟨hT, wa', hwa'⟩
    exact ⟨hTE, hwa_eq hTE hwa'⟩
  · rw [tendsto_atTop]; intro M
    set r : ℝ := max M 1
    obtain ⟨δ, hδ, hex⟩ := h_ext r (by positivity)
    have hd_pos : 0 < T_max.toReal := ENNReal.toReal_pos hT_pos.ne' hT_fin
    set Tend : ℝ := t₁ + T_max.toReal
    set t₀ : ℝ := max t₁ (Tend - δ / 2)
    have ht₀_lt : t₀ < Tend := max_lt (by linarith) (by linarith)
    filter_upwards [Ico_mem_nhdsLT ht₀_lt] with t ht
    by_contra hlt_M; push Not at hlt_M
    have hwt_le : ‖wa t‖ ≤ r := hlt_M.le.trans (le_max_left _ _)
    have ht_lt : ENNReal.ofReal (t - t₁) < T_max := by
      rw [← ENNReal.ofReal_toReal hT_fin]
      exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (by dsimp only [Tend] at ht; linarith [ht.2])
    have ht_mem : t ∈ halfOpenHorizon t₁ T_max :=
      (mem_halfOpenHorizon_iff hT_pos).mpr ⟨(le_max_left _ _).trans ht.1, ht_lt⟩
    have ht_ge : t₁ ≤ t := ((mem_halfOpenHorizon_iff hT_pos).mp ht_mem).1
    have ht_end : Tend ≤ t + δ := by
      have : Tend - δ / 2 ≤ t := (le_max_right _ _).trans ht.1; linarith
    obtain ⟨wa', hsol'⟩ := hex ht_ge ht.2.le ht_end hwt_le (hwa_sol t ht_mem)
    have hTend_mem : Tend ∈ halfOpenHorizon t₁ T_max :=
      (hE_iff (by dsimp only [Tend]; linarith)).mp ⟨by dsimp only [Tend]; linarith, wa', hsol'⟩
    have hcontra := ((mem_halfOpenHorizon_iff hT_pos).mp hTend_mem).2
    rw [show Tend - t₁ = T_max.toReal by dsimp only [Tend]; ring, ENNReal.ofReal_toReal hT_fin]
      at hcontra
    exact lt_irrefl T_max hcontra

/-! ### Section 2: Lipschitz Feedback Well-Posedness (Appendix A.1, Lemma A.3) -/

/-- **Local well-posedness with Lipschitz state feedback** (Appendix A.1, Lemma A.3):
for `L ≥ 0` and `r > 0`, there exists `T₁ = T₁(r, L) > 0` such that for every Lipschitz feedback
`G : \mathcal{H} → ℝ` with `G 0 = 0` and Lipschitz constant `L`, every `t₁ ≤ t₂ ≤ t₁ + T₁`, and
every initial datum `wa₀` with `‖wa₀‖ ≤ r`, the shifted Allen–Cahn system admits a unique mild
solution `wa` on `[t₁, t₂]` satisfying `‖wa t‖ ≤ 2 r` for all `t ∈ [t₁, t₂]`. -/
theorem existsUnique_local_shiftedMildSol_lipschitzFeedback {L : ℝ} (hL : 0 ≤ L) {r : ℝ}
    (hr : 0 < r) :
    ∃ T₁ > 0, ∀ (G : StateSpaceH → ℝ), G 0 = 0 →
      (∀ wa₁ wa₂ : StateSpaceH, |G wa₁ - G wa₂| ≤ L * ‖wa₁ - wa₂‖) →
      ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → t₂ ≤ t₁ + T₁ →
      ∀ {wa₀ : StateSpaceH}, ‖wa₀‖ ≤ r →
        ∃ wa : ℝ → StateSpaceH,
          IsShiftedMildSolOn t₁ t₂ wa₀ (fun τ ↦ G (wa τ)) wa ∧
          (∀ t ∈ Icc t₁ t₂, ‖wa t‖ ≤ 2 * r) ∧
          (∀ wa' : ℝ → StateSpaceH,
            IsShiftedMildSolOn t₁ t₂ wa₀ (fun τ ↦ G (wa' τ)) wa' →
            Set.EqOn wa' wa (Icc t₁ t₂)) := by
  refine ⟨picardTimeStep r L 0, picardTimeStep_pos hr hL le_rfl,
    fun G hG0 hG_lip {t₁ t₂} ht₁₂ ht_le {wa₀} hwa₀ ↦ ?_⟩
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · refine ⟨fun _ ↦ wa₀, isShiftedMildSolOn_refl t₁ wa₀ _, fun _ _ ↦ by linarith,
      fun wa' hsol' ↦ eqOn_shiftedMildSolOn_lipschitzFeedback le_rfl hL G hG_lip hsol'
        (isShiftedMildSolOn_refl t₁ wa₀ _)⟩
  · obtain ⟨wa, hsol, hbd⟩ := exists_local_shiftedMildSol_unified hr hL le_rfl hlt ht_le hwa₀ hG0
      hG_lip IntervalIntegrable.zero (Eventually.of_forall fun _ ↦ by simp)
    rw [show (fun τ ↦ G (wa τ) + (0 : ℝ → ℝ) τ) = fun τ ↦ G (wa τ) from
      funext fun _ ↦ add_zero _] at hsol
    exact ⟨wa, hsol, hbd,
      fun wa' hwa' ↦ eqOn_shiftedMildSolOn_lipschitzFeedback ht₁₂ hL G hG_lip hwa' hsol⟩

/-- **Maximal well-posedness and `L^2`-blow-up alternative with Lipschitz state feedback**
(Appendix A.1, Lemma A.3): for any `t₁ : ℝ`, `wa₀ ∈ \mathcal{H}`, and Lipschitz
feedback `G : \mathcal{H} → ℝ` with `G 0 = 0`, there exists a maximal existence duration
`0 < T_max ≤ ∞` and a unique maximal mild solution `wa` on `[t₁, t₁ + T_max)` such that if
`T_max < ∞`, then `‖wa t‖ → +∞` as `t → (t₁ + T_max)⁻`. -/
theorem existsUnique_maximal_shiftedMildSol_lipschitzFeedback {L : ℝ} (hL : 0 ≤ L)
    (G : StateSpaceH → ℝ) (hG0 : G 0 = 0)
    (hG_lip : ∀ wa₁ wa₂ : StateSpaceH, |G wa₁ - G wa₂| ≤ L * ‖wa₁ - wa₂‖)
    (t₁ : ℝ) (wa₀ : StateSpaceH) :
    ∃ T_max : ℝ≥0∞, 0 < T_max ∧
      ∃ wa : ℝ → StateSpaceH,
        (∀ t₂ ∈ halfOpenHorizon t₁ T_max,
          IsShiftedMildSolOn t₁ t₂ wa₀ (fun τ ↦ G (wa τ)) wa) ∧
        (∀ T : ℝ, t₁ ≤ T → ∀ wa' : ℝ → StateSpaceH,
          IsShiftedMildSolOn t₁ T wa₀ (fun τ ↦ G (wa' τ)) wa' →
          T ∈ halfOpenHorizon t₁ T_max ∧ Set.EqOn wa' wa (Icc t₁ T)) ∧
        (T_max ≠ ⊤ → Tendsto (fun t ↦ ‖wa t‖) (𝓝[<] (t₁ + T_max.toReal)) atTop) := by
  refine existsUnique_maximal_shiftedMildSol_core t₁ wa₀ (fun wa τ ↦ G (wa τ))
    (fun {T wa₁ wa₂} hT heq hsol ↦ ?_)
    (fun {T wa₁ wa₂} hT h1 h2 ↦ eqOn_shiftedMildSolOn_lipschitzFeedback hT hL G hG_lip h1 h2)
    (fun r hr ↦ ?_)
  · have hcon : (fun τ ↦ G (wa₁ τ)) =ᵐ[volume.restrict (Ioo t₁ T)] (fun τ ↦ G (wa₂ τ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [heq (Ioo_subset_Icc_self hτ)]
    exact ((IsShiftedMildSolOn.congr_control hT hcon).mp hsol).congr_sol heq
  · obtain ⟨δ, hδ, hloc⟩ := existsUnique_local_shiftedMildSol_lipschitzFeedback hL hr
    refine ⟨δ, hδ, fun {t T' wa_t} h_ge htT' ht_end hwt hsol_t ↦ ?_⟩
    obtain ⟨wa_ext, hsol_ext, _⟩ := hloc G hG0 hG_lip htT' ht_end hwt
    exact ⟨_, isShiftedMildSolOn_glue_lipschitzFeedback h_ge htT' hsol_t hsol_ext⟩

/-- **Allen–Cahn local well-posedness with Lipschitz state feedback**:
boundary-coupled counterpart of `existsUnique_local_shiftedMildSol_lipschitzFeedback`. -/
theorem existsUnique_local_allenCahnMildSol_lipschitzFeedback {L : ℝ} (hL : 0 ≤ L) {r : ℝ}
    (hr : 0 < r) :
    ∃ T₁ > 0, ∀ (F : StateSpaceH → ℝ), F 0 = 0 →
      (∀ ya₁ ya₂ : StateSpaceH, |F ya₁ - F ya₂| ≤ L * ‖ya₁ - ya₂‖) →
      ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → t₂ ≤ t₁ + T₁ →
      ∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ r →
        ∃ ya : ℝ → StateSpaceH,
          IsAllenCahnMildSolOn t₁ t₂ ya₀ (fun τ ↦ F (ya τ)) ya ∧
          (∀ t ∈ Icc t₁ t₂, ‖toShiftedStateH (ya t)‖ ≤ 4 * r) ∧
          (∀ t ∈ Icc t₁ t₂, ‖ya t‖ ≤ 8 * r) ∧
          (∀ ya' : ℝ → StateSpaceH,
            IsAllenCahnMildSolOn t₁ t₂ ya₀ (fun τ ↦ F (ya' τ)) ya' →
            Set.EqOn ya' ya (Icc t₁ t₂)) := by
  obtain ⟨T₁, hT₁, hloc⟩ :=
    existsUnique_local_shiftedMildSol_lipschitzFeedback (by positivity : 0 ≤ 2 * L)
      (by positivity : 0 < 2 * r)
  refine ⟨T₁, hT₁, fun F hF0 hF_lip {t₁ t₂} ht₁₂ ht_le {ya₀} hya₀ ↦ ?_⟩
  let G : StateSpaceH → ℝ := fun wa ↦ F (toShiftedStateH.symm wa)
  have hG0 : G 0 = 0 := by dsimp only [G]; rw [map_zero, hF0]
  have hG_lip : ∀ wa₁ wa₂ : StateSpaceH, |G wa₁ - G wa₂| ≤ (2 * L) * ‖wa₁ - wa₂‖ :=
    fun wa₁ wa₂ ↦ calc
      |G wa₁ - G wa₂| ≤ L * ‖toShiftedStateH.symm wa₁ - toShiftedStateH.symm wa₂‖ := hF_lip _ _
      _ = L * ‖toShiftedStateH.symm (wa₁ - wa₂)‖ := by rw [map_sub]
      _ ≤ L * (2 * ‖wa₁ - wa₂‖) := mul_le_mul_of_nonneg_left (norm_toShiftedStateH_symm_le _) hL
      _ = (2 * L) * ‖wa₁ - wa₂‖ := by ring
  obtain ⟨wa, hsol_w, hbd_w, _⟩ := hloc G hG0 hG_lip ht₁₂ ht_le
    ((norm_toShiftedStateH_le ya₀).trans (mul_le_mul_of_nonneg_left hya₀ zero_le_two))
  let ya : ℝ → StateSpaceH := fun t ↦ toShiftedStateH.symm (wa t)
  have hyw : (fun t ↦ toShiftedStateH (ya t)) = wa :=
    funext fun t ↦ toShiftedStateH.apply_symm_apply (wa t)
  have hsol_y : IsAllenCahnMildSolOn t₁ t₂ ya₀ (fun τ ↦ F (ya τ)) ya := by
    rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn ht₁₂, hyw]
    exact hsol_w
  refine ⟨ya, hsol_y, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun ya' hya' ↦ eqOn_allenCahnMildSolOn_lipschitzFeedback ht₁₂ hL F hF_lip hya' hsol_y⟩
  · have hwa_bd := hbd_w t ht
    dsimp only [ya]
    rw [toShiftedStateH.apply_symm_apply]
    linarith
  · exact (norm_toShiftedStateH_symm_le (wa t)).trans (by linarith [hbd_w t ht])

/-- **Allen–Cahn maximal well-posedness and blow-up alternative with Lipschitz state feedback**:
boundary-coupled counterpart of `existsUnique_maximal_shiftedMildSol_lipschitzFeedback`. -/
theorem existsUnique_maximal_allenCahnMildSol_lipschitzFeedback {L : ℝ} (hL : 0 ≤ L)
    (F : StateSpaceH → ℝ) (hF0 : F 0 = 0)
    (hF_lip : ∀ ya₁ ya₂ : StateSpaceH, |F ya₁ - F ya₂| ≤ L * ‖ya₁ - ya₂‖)
    (t₁ : ℝ) (ya₀ : StateSpaceH) :
    ∃ T_max : ℝ≥0∞, 0 < T_max ∧
      ∃ ya : ℝ → StateSpaceH,
        (∀ t₂ ∈ halfOpenHorizon t₁ T_max,
          IsAllenCahnMildSolOn t₁ t₂ ya₀ (fun τ ↦ F (ya τ)) ya) ∧
        (∀ T : ℝ, t₁ ≤ T → ∀ ya' : ℝ → StateSpaceH,
          IsAllenCahnMildSolOn t₁ T ya₀ (fun τ ↦ F (ya' τ)) ya' →
          T ∈ halfOpenHorizon t₁ T_max ∧ Set.EqOn ya' ya (Icc t₁ T)) ∧
        (T_max ≠ ⊤ → Tendsto (fun t ↦ ‖ya t‖) (𝓝[<] (t₁ + T_max.toReal)) atTop) := by
  let G : StateSpaceH → ℝ := fun wa ↦ F (toShiftedStateH.symm wa)
  have hG0 : G 0 = 0 := by dsimp only [G]; rw [map_zero, hF0]
  have hG_lip : ∀ wa₁ wa₂ : StateSpaceH, |G wa₁ - G wa₂| ≤ (2 * L) * ‖wa₁ - wa₂‖ :=
    fun wa₁ wa₂ ↦ calc
      |G wa₁ - G wa₂| ≤ L * ‖toShiftedStateH.symm wa₁ - toShiftedStateH.symm wa₂‖ := hF_lip _ _
      _ = L * ‖toShiftedStateH.symm (wa₁ - wa₂)‖ := by rw [map_sub]
      _ ≤ L * (2 * ‖wa₁ - wa₂‖) := mul_le_mul_of_nonneg_left (norm_toShiftedStateH_symm_le _) hL
      _ = (2 * L) * ‖wa₁ - wa₂‖ := by ring
  obtain ⟨T_max, hT_pos, wa, hwa_sol, hwa_max, hwa_blow⟩ :=
    existsUnique_maximal_shiftedMildSol_lipschitzFeedback (by positivity) G hG0 hG_lip t₁
      (toShiftedStateH ya₀)
  let ya : ℝ → StateSpaceH := fun t ↦ toShiftedStateH.symm (wa t)
  have hyw : (fun t ↦ toShiftedStateH (ya t)) = wa :=
    funext fun t ↦ toShiftedStateH.apply_symm_apply (wa t)
  refine ⟨T_max, hT_pos, ya, fun t₂ ht₂ ↦ ?_, fun T hT ya' hya' ↦ ?_, fun hT_fin ↦ ?_⟩
  · have ht₂' := (mem_halfOpenHorizon_iff hT_pos).mp ht₂
    rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn ht₂'.1, hyw]
    exact hwa_sol t₂ ht₂
  · have hs' := (isAllenCahnMildSolOn_iff_isShiftedMildSolOn hT ya₀ (fun τ ↦ F (ya' τ)) ya').mp hya'
    rw [show (fun τ ↦ F (ya' τ)) = (fun τ ↦ G (toShiftedStateH (ya' τ))) from
      funext fun τ ↦ (congrArg F (toShiftedStateH.symm_apply_apply (ya' τ))).symm] at hs'
    obtain ⟨hmem, heq⟩ := hwa_max T hT _ hs'
    refine ⟨hmem, fun t ht ↦ ?_⟩
    have h := congrArg (fun z ↦ toShiftedStateH.symm z) (heq ht)
    rwa [toShiftedStateH.symm_apply_apply] at h
  · have h_tend := (hwa_blow hT_fin).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    rw [tendsto_atTop] at h_tend ⊢
    intro M
    filter_upwards [h_tend M] with t ht
    have hwa_le : ‖wa t‖ ≤ 2 * ‖ya t‖ := by
      have := norm_toShiftedStateH_le (ya t)
      rwa [show toShiftedStateH (ya t) = wa t from toShiftedStateH.apply_symm_apply (wa t)] at this
    linarith

/-! ### Section 3: Bounded Control Well-Posedness (Appendix A.1, Lemma A.4) -/

/-- **Local well-posedness with bounded control** (Appendix A.1, Lemma A.4):
for `L ≥ 0` and `r > 0`, there exists `T₂ = T₂(r, L) > 0` such that for any `t₁ ≤ t₂ ≤ t₁ + T₂`,
any `IntervalIntegrable` control `u` bounded a.e. by `L` on `(t₁, t₂)`, and any `‖wa₀‖ ≤ r`, the
shifted Allen–Cahn system admits a unique mild solution `wa` on `[t₁, t₂]` satisfying
`‖wa t‖ ≤ 2 r` for all `t ∈ [t₁, t₂]`. -/
theorem existsUnique_local_shiftedMildSol_boundedControl {L : ℝ} (hL : 0 ≤ L) {r : ℝ}
    (hr : 0 < r) :
    ∃ T₂ > 0, ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → t₂ ≤ t₁ + T₂ →
      ∀ {wa₀ : StateSpaceH}, ‖wa₀‖ ≤ r →
      ∀ {u : ℝ → ℝ}, IntervalIntegrable u volume t₁ t₂ →
        (∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), |u τ| ≤ L) →
        ∃ wa : ℝ → StateSpaceH,
          IsShiftedMildSolOn t₁ t₂ wa₀ u wa ∧
          (∀ t ∈ Icc t₁ t₂, ‖wa t‖ ≤ 2 * r) ∧
          (∀ wa' : ℝ → StateSpaceH, IsShiftedMildSolOn t₁ t₂ wa₀ u wa' →
            Set.EqOn wa' wa (Icc t₁ t₂)) := by
  refine ⟨picardTimeStep r 0 L, picardTimeStep_pos hr le_rfl hL,
    fun {t₁ t₂} ht₁₂ ht_le {wa₀} hwa₀ {u} hu_int hu_bdd ↦ ?_⟩
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · refine ⟨fun _ ↦ wa₀, isShiftedMildSolOn_refl t₁ wa₀ u, fun _ _ ↦ by linarith,
      fun wa' hsol' ↦ eqOn_shiftedMildSolOn_boundedControl le_rfl hsol'
        (isShiftedMildSolOn_refl t₁ wa₀ u)⟩
  · obtain ⟨wa, hsol, hbd⟩ := exists_local_shiftedMildSol_unified hr le_rfl hL hlt ht_le hwa₀
      (rfl : (0 : StateSpaceH → ℝ) 0 = 0) (fun _ _ ↦ by simp) hu_int hu_bdd
    rw [show (fun τ ↦ (0 : StateSpaceH → ℝ) (wa τ) + u τ) = u from funext fun _ ↦ zero_add _]
      at hsol
    exact ⟨wa, hsol, hbd, fun wa' hwa' ↦ eqOn_shiftedMildSolOn_boundedControl ht₁₂ hwa' hsol⟩

/-- Automatic local `C([t₁, t₂]; \mathcal{H}) ≤ 2 r` a priori bound for any existing shifted
mild solution with `L`-bounded control on `[t₁, t₂] ⊆ [t₁, t₁ + T₂]`. -/
theorem norm_le_two_mul_of_shiftedMildSol_boundedControl {L : ℝ} (hL : 0 ≤ L) {r : ℝ}
    (hr : 0 < r) :
    ∃ T₂ > 0, ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → t₂ ≤ t₁ + T₂ →
      ∀ {wa₀ : StateSpaceH}, ‖wa₀‖ ≤ r →
      ∀ {u : ℝ → ℝ} {wa : ℝ → StateSpaceH},
        (∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), |u τ| ≤ L) →
        IsShiftedMildSolOn t₁ t₂ wa₀ u wa →
        ∀ t ∈ Icc t₁ t₂, ‖wa t‖ ≤ 2 * r := by
  obtain ⟨T₂, hT₂, hloc⟩ := existsUnique_local_shiftedMildSol_boundedControl hL hr
  refine ⟨T₂, hT₂, fun {t₁ t₂} ht₁₂ ht_le {wa₀} hwa₀ {u wa} hu_bdd hsol t ht ↦ ?_⟩
  have hu_int : IntervalIntegrable u volume t₁ t₂ :=
    ((isShiftedMildSolOn_def _ _ _ _ _).mp hsol).2.1
  obtain ⟨wa', _, hbd', huniq⟩ := hloc ht₁₂ ht_le hwa₀ hu_int hu_bdd
  rw [huniq wa hsol ht]
  exact hbd' t ht

/-- **Maximal well-posedness and `L^2`-blow-up alternative with bounded control**
(Appendix A.1, Lemma A.4): for `L ≥ 0`, `t₁ : ℝ`, an `L^∞(t₁, +∞)` control `g`
bounded a.e. by `L`, and `wa₀ ∈ \mathcal{H}`, there exists a maximal existence duration
`0 < T_max' ≤ ∞` and a unique maximal mild solution `wa` on `[t₁, t₁ + T_max')` such that if
`T_max' < ∞`, then `‖wa t‖ → +∞` as `t → (t₁ + T_max')⁻`. -/
theorem existsUnique_maximal_shiftedMildSol_boundedControl {L : ℝ} (hL : 0 ≤ L) (t₁ : ℝ)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi t₁)))
    (hg_bdd : ∀ᵐ τ ∂volume.restrict (Ioi t₁), |g τ| ≤ L) (wa₀ : StateSpaceH) :
    ∃ T_max' : ℝ≥0∞, 0 < T_max' ∧
      ∃ wa : ℝ → StateSpaceH,
        (∀ t₂ ∈ halfOpenHorizon t₁ T_max', IsShiftedMildSolOn t₁ t₂ wa₀ g wa) ∧
        (∀ T : ℝ, t₁ ≤ T → ∀ wa' : ℝ → StateSpaceH,
          IsShiftedMildSolOn t₁ T wa₀ g wa' →
          T ∈ halfOpenHorizon t₁ T_max' ∧ Set.EqOn wa' wa (Icc t₁ T)) ∧
        (T_max' ≠ ⊤ → Tendsto (fun t ↦ ‖wa t‖) (𝓝[<] (t₁ + T_max'.toReal)) atTop) := by
  have hg_sub_bdd : ∀ {a b : ℝ}, t₁ ≤ a → ∀ᵐ τ ∂volume.restrict (Ioo a b), |g τ| ≤ L :=
    fun {a b} hta ↦ ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hta)) hg_bdd
  have hg_sub_int : ∀ {a b : ℝ}, t₁ ≤ a → a ≤ b → IntervalIntegrable g volume a b :=
    fun {a b} hta hab ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
      have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
      refine (integrableOn_const (C := L) (hs := by simp [Real.volume_Ioo])).mono'
        (hg_meas.mono_measure (Measure.restrict_mono
          (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hta)) le_rfl)) ?_
      filter_upwards [hg_sub_bdd hta] with τ hτ
      rwa [Real.norm_eq_abs]
  refine existsUnique_maximal_shiftedMildSol_core t₁ wa₀ (fun _ ↦ g)
    (fun {T wa₁ wa₂} _ heq hsol ↦ hsol.congr_sol heq)
    (fun {T wa₁ wa₂} hT h1 h2 ↦ eqOn_shiftedMildSolOn_boundedControl hT h1 h2)
    (fun r hr ↦ ?_)
  obtain ⟨δ, hδ, hloc⟩ := existsUnique_local_shiftedMildSol_boundedControl hL hr
  refine ⟨δ, hδ, fun {t T' wa_t} h_ge htT' ht_end hwt hsol_t ↦ ?_⟩
  obtain ⟨wa_ext, hsol_ext, _⟩ := hloc htT' ht_end hwt (hg_sub_int h_ge htT') (hg_sub_bdd h_ge)
  exact ⟨_, isShiftedMildSolOn_glue_boundedControl h_ge htT' hsol_t hsol_ext⟩

/-- **Allen–Cahn local well-posedness with bounded control**:
boundary-coupled counterpart of `existsUnique_local_shiftedMildSol_boundedControl`. -/
theorem existsUnique_local_allenCahnMildSol_boundedControl {L : ℝ} (hL : 0 ≤ L) {r : ℝ}
    (hr : 0 < r) :
    ∃ T₂ > 0, ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → t₂ ≤ t₁ + T₂ →
      ∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ r →
      ∀ {u : ℝ → ℝ}, IntervalIntegrable u volume t₁ t₂ →
        (∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), |u τ| ≤ L) →
        ∃ ya : ℝ → StateSpaceH,
          IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya ∧
          (∀ t ∈ Icc t₁ t₂, ‖toShiftedStateH (ya t)‖ ≤ 4 * r) ∧
          (∀ t ∈ Icc t₁ t₂, ‖ya t‖ ≤ 8 * r) ∧
          (∀ ya' : ℝ → StateSpaceH, IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya' →
            Set.EqOn ya' ya (Icc t₁ t₂)) := by
  obtain ⟨T₂, hT₂, hloc⟩ :=
    existsUnique_local_shiftedMildSol_boundedControl hL (by positivity : 0 < 2 * r)
  refine ⟨T₂, hT₂, fun {t₁ t₂} ht₁₂ ht_le {ya₀} hya₀ {u} hu_int hu_bdd ↦ ?_⟩
  obtain ⟨wa, hsol_w, hbd_w, _⟩ := hloc ht₁₂ ht_le
    ((norm_toShiftedStateH_le ya₀).trans (mul_le_mul_of_nonneg_left hya₀ zero_le_two))
    hu_int hu_bdd
  let ya : ℝ → StateSpaceH := fun t ↦ toShiftedStateH.symm (wa t)
  have hyw : (fun t ↦ toShiftedStateH (ya t)) = wa :=
    funext fun t ↦ toShiftedStateH.apply_symm_apply (wa t)
  have hsol_y : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya := by
    rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn ht₁₂, hyw]
    exact hsol_w
  refine ⟨ya, hsol_y, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun ya' hya' ↦ eqOn_allenCahnMildSolOn_boundedControl ht₁₂ hya' hsol_y⟩
  · have hwa_bd := hbd_w t ht
    dsimp only [ya]
    rw [toShiftedStateH.apply_symm_apply]
    linarith
  · exact (norm_toShiftedStateH_symm_le (wa t)).trans (by linarith [hbd_w t ht])

/-- Automatic local `C([t₁, t₂]; \mathcal{H}) ≤ 8 r` a priori bound for any existing Allen–Cahn
mild solution with `L`-bounded control on `[t₁, t₂] ⊆ [t₁, t₁ + T₂]`, directly yielding
`\eqref{1to269}` when `r = ε / 8`. -/
theorem norm_le_eight_mul_of_allenCahnMildSol_boundedControl {L : ℝ} (hL : 0 ≤ L) {r : ℝ}
    (hr : 0 < r) :
    ∃ T₂ > 0, ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → t₂ ≤ t₁ + T₂ →
      ∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ r →
      ∀ {u : ℝ → ℝ} {ya : ℝ → StateSpaceH},
        (∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), |u τ| ≤ L) →
        IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya →
        ∀ t ∈ Icc t₁ t₂, ‖ya t‖ ≤ 8 * r := by
  obtain ⟨T₂, hT₂, hloc⟩ := existsUnique_local_allenCahnMildSol_boundedControl hL hr
  refine ⟨T₂, hT₂, fun {t₁ t₂} ht₁₂ ht_le {ya₀} hya₀ {u ya} hu_bdd hsol t ht ↦ ?_⟩
  have hu_int : IntervalIntegrable u volume t₁ t₂ :=
    ((isAllenCahnMildSolOn_def _ _ _ _ _).mp hsol).2.1
  obtain ⟨ya', _, _, hbd', huniq⟩ := hloc ht₁₂ ht_le hya₀ hu_int hu_bdd
  rw [huniq ya hsol ht]
  exact hbd' t ht

/-- **Allen–Cahn maximal well-posedness and blow-up alternative with bounded control**:
boundary-coupled counterpart of `existsUnique_maximal_shiftedMildSol_boundedControl`. -/
theorem existsUnique_maximal_allenCahnMildSol_boundedControl {L : ℝ} (hL : 0 ≤ L) (t₁ : ℝ)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi t₁)))
    (hg_bdd : ∀ᵐ τ ∂volume.restrict (Ioi t₁), |g τ| ≤ L) (ya₀ : StateSpaceH) :
    ∃ T_max' : ℝ≥0∞, 0 < T_max' ∧
      ∃ ya : ℝ → StateSpaceH,
        (∀ t₂ ∈ halfOpenHorizon t₁ T_max', IsAllenCahnMildSolOn t₁ t₂ ya₀ g ya) ∧
        (∀ T : ℝ, t₁ ≤ T → ∀ ya' : ℝ → StateSpaceH,
          IsAllenCahnMildSolOn t₁ T ya₀ g ya' →
          T ∈ halfOpenHorizon t₁ T_max' ∧ Set.EqOn ya' ya (Icc t₁ T)) ∧
        (T_max' ≠ ⊤ → Tendsto (fun t ↦ ‖ya t‖) (𝓝[<] (t₁ + T_max'.toReal)) atTop) := by
  obtain ⟨T_max', hT_pos, wa, hwa_sol, hwa_max, hwa_blow⟩ :=
    existsUnique_maximal_shiftedMildSol_boundedControl hL t₁ hg_meas hg_bdd (toShiftedStateH ya₀)
  let ya : ℝ → StateSpaceH := fun t ↦ toShiftedStateH.symm (wa t)
  have hyw : (fun t ↦ toShiftedStateH (ya t)) = wa :=
    funext fun t ↦ toShiftedStateH.apply_symm_apply (wa t)
  refine ⟨T_max', hT_pos, ya, fun t₂ ht₂ ↦ ?_, fun T hT ya' hya' ↦ ?_, fun hT_fin ↦ ?_⟩
  · have ht₂' := (mem_halfOpenHorizon_iff hT_pos).mp ht₂
    rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn ht₂'.1, hyw]
    exact hwa_sol t₂ ht₂
  · have hs' := (isAllenCahnMildSolOn_iff_isShiftedMildSolOn hT ya₀ g ya').mp hya'
    obtain ⟨hmem, heq⟩ := hwa_max T hT _ hs'
    refine ⟨hmem, fun t ht ↦ ?_⟩
    have h := congrArg (fun z ↦ toShiftedStateH.symm z) (heq ht)
    rwa [toShiftedStateH.symm_apply_apply] at h
  · have h_tend := (hwa_blow hT_fin).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    rw [tendsto_atTop] at h_tend ⊢
    intro M
    filter_upwards [h_tend M] with t ht
    have hwa_le : ‖wa t‖ ≤ 2 * ‖ya t‖ := by
      have := norm_toShiftedStateH_le (ya t)
      rwa [show toShiftedStateH (ya t) = wa t from toShiftedStateH.apply_symm_apply (wa t)] at this
    linarith

end Papers.arxiv_2607_03031
end
