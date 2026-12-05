module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Thomas M. Surowiec,
   "Risk-Averse Ensemble Control for Control-Affine Systems", arXiv:2605.02791,
   https://arxiv.org/abs/2605.02791v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2605_02791.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Ensemble Trajectories and Banach-Space Carathéodory ODEs
Well-posedness, pointwise-to-Banach lifting, a priori growth and perturbation estimates, and
weak-to-strong continuity for random control-linear ensemble systems (`arXiv:2605.02791`,
Section 2 and Appendix A), proved under standard Lean axioms.
## Formalization notes
* In `\label{lem:lipsch_traj}` (`main.tex:1521-1530`), the Grönwall step on $u + v$ requires
  $\exp(L (\|u\|_{L^1} + \|v\|_{L^1}))$, and coordinate summation uses `controlCoordL1`. Both
  exact and simplified bounds are proved in `norm_pointwiseTraj_add_sub_le` and
  `norm_pointwiseTraj_add_sub_le'`.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_02791
open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-! ### 1. Control $L^1$ / $L^q$ Norm Estimates and Weak Pairing Convergence -/
private lemma iiIcc {E : Type*} [NormedAddCommGroup E] {a b c d : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Icc a b) volume) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f volume c d :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hf.mono_set (Icc_subset_Icc hac hdb))
private lemma iiSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 ≤ r)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Icc 0 r) volume) {G : ℝ → E} (hG : ContinuousOn G
    (Icc 0 r)) : IntervalIntegrable (fun s ↦ w s • G s) volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr (hw.smul_continuousOn hG isCompact_Icc)
private lemma ii_le_Icc {g : ℝ → ℝ} {T t : ℝ} (hg : IntegrableOn g (Icc 0 T) volume)
    (hg0 : ∀ s, 0 ≤ g s) (ht : t ∈ Icc 0 T) : ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in Icc 0 T, g s :=
  (intervalIntegral.integral_of_le ht.1).trans_le <| setIntegral_mono_set hg
    (Eventually.of_forall hg0) (Eventually.of_forall <|
      Ioc_subset_Icc_self.trans <| Icc_subset_Icc_right ht.2)
private lemma norm_sum_smul_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (w : ι → ℝ) (v : ι → E) {B : ℝ} (hB : ∀ i ∈ s, ‖v i‖ ≤ B) :
    ‖∑ i ∈ s, w i • v i‖ ≤ B * ∑ i ∈ s, |w i| :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ (norm_smul (w i) (v i)).trans_le <|
    Real.norm_eq_abs _ ▸ mul_comm |w i| ‖v i‖ ▸ mul_le_mul_of_nonneg_right (hB i hi)
      (abs_nonneg _)).trans_eq (Finset.mul_sum ..).symm)
private lemma intOn_coord {T : ℝ} {k : ℕ} {u : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) (i : Fin k) : IntegrableOn (fun t ↦ u t i) (Icc 0 T)
    volume := (PiLp.proj 2 (fun _ : Fin k ↦ ℝ) i : ControlVec k →L[ℝ] ℝ).integrableOn_comp hu
private lemma intOn_sum_abs {T : ℝ} {k : ℕ} {u : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) : IntegrableOn (fun t ↦ ∑ i : Fin k, |u t i|)
    (Icc 0 T) volume := integrable_finsetSum _ fun i _ ↦ (intOn_coord hu i).norm
/-- Pointwise coordinate $\ell^1$-to-Euclidean bound $\sum_{i=1}^k |v_i| \le k \|v\|_2$. -/
theorem sum_abs_controlVec_le_card_mul_norm {k : ℕ} (v : ControlVec k) : ∑ i : Fin k, |v i| ≤ k
    * ‖v‖ := (Finset.sum_le_sum fun i _ ↦ (Real.norm_eq_abs _).symm.trans_le
  (PiLp.norm_apply_le v i)).trans_eq (by simp)
/-- Pointwise Cauchy–Schwarz bound $\sum_{i=1}^k |v_i| \le \sqrt{k}\,\|v\|_2$. -/
theorem sum_abs_controlVec_le_sqrt_mul_norm {k : ℕ} (v : ControlVec k) : ∑ i : Fin k, |v i| ≤
    Real.sqrt k * ‖v‖ := by
  have h2 : Real.sqrt (∑ i : Fin k, |v i| ^ 2) = ‖v‖ := by rw [EuclideanSpace.norm_eq]; simp
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, h2] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun _ : Fin k ↦ (1 : ℝ)) (fun i ↦ |v i|)
section ControlTimeVars
variable {T : ℝ} {k : ℕ} {q : ℝ}
/-- Every control $u \in L^q([0, T], \mathbb{R}^k)$ ($q > 1$) is integrable on $[0, T]$. -/
theorem integrableOn_control (hq : 1 < q) (u : ControlLp T k q) : IntegrableOn u (Icc 0 T)
    volume := memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent
  (ENNReal.one_le_ofReal.mpr hq.le))
theorem integrableOn_control_norm (hq : 1 < q) (u : ControlLp T k q) : IntegrableOn
    (fun t ↦ ‖u t‖) (Icc 0 T) volume := (integrableOn_control hq u).norm
theorem integrable_control_norm (hq : 1 < q) (u : ControlLp T k q) : Integrable (fun t ↦ ‖u t‖)
    (timeMeasure T) := integrableOn_control_norm hq u
theorem integrableOn_control_coord (hq : 1 < q) (u : ControlLp T k q) : IntegrableOn
    (fun t ↦ ∑ i : Fin k, |u t i|) (Icc 0 T) volume := intOn_sum_abs (integrableOn_control hq u)
theorem controlCoordL1_nonneg (T : ℝ) {k : ℕ} (u : ℝ → ControlVec k) : 0 ≤ controlCoordL1 T u :=
  (controlCoordL1_apply T u).symm ▸ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem controlBochnerL1_nonneg (T : ℝ) {k : ℕ} (u : ℝ → ControlVec k) : 0 ≤ controlBochnerL1 T
    u := (controlBochnerL1_apply T u).symm ▸ integral_nonneg fun _ ↦ norm_nonneg _
private lemma cL1_le_mul {c : ℝ} {u : ℝ → ControlVec k} (hu : IntegrableOn u (Icc 0 T) volume)
    (h : ∀ t, ∑ i : Fin k, |u t i| ≤ c * ‖u t‖) : controlCoordL1 T u ≤ c * controlBochnerL1 T u
    := (controlCoordL1_apply T u).symm ▸ (controlBochnerL1_apply T u).symm ▸ (integral_const_mul
  c (fun t ↦ ‖u t‖)).symm ▸ integral_mono (intOn_sum_abs hu) (hu.norm.const_mul _) h
theorem controlCoordL1_le_sqrt_mul_controlBochnerL1 {u : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) : controlCoordL1 T u ≤ Real.sqrt k * controlBochnerL1
    T u := cL1_le_mul hu fun t ↦ sum_abs_controlVec_le_sqrt_mul_norm (u t)
theorem controlCoordL1_le_card_mul_controlBochnerL1 {u : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) : controlCoordL1 T u ≤ k * controlBochnerL1 T u :=
  cL1_le_mul hu fun t ↦ sum_abs_controlVec_le_card_mul_norm (u t)
/-- Subinterval Hölder bound $\int_{[s, t]} \|u(r)\|_2\,dr \le (t - s)^{1 - 1/q} \|u\|_{L^q}$. -/
theorem setIntegral_control_norm_le_rpow_mul_norm {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] (u : ControlLp T k q) : ∫ r in Icc s
    t, ‖u r‖ ≤ (t - s) ^ (1 - 1 / q) * ‖u‖ := by
  have hle := Measure.restrict_mono (Icc_subset_Icc hs ht) (le_refl volume)
  have hq1 : 1 ≤ ENNReal.ofReal q := Fact.out
  have hu_st := (Lp.memLp u).mono_measure hle
  have hcmp := (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1 hu_st.aestronglyMeasurable).trans
    (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure u hle) (by positivity))
  rw [show 1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal = 1 - 1 / q by
      simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)],
    show (volume.restrict (Icc s t)) univ = ENNReal.ofReal (t - s) by simp] at hcmp
  rw [show (∫ r in Icc s t, ‖u r‖) = (eLpNorm u 1 (volume.restrict (Icc s t))).toReal by
    rw [← L1.norm_of_fun_eq_integral_norm (memLp_one_iff_integrable.mp (hu_st.mono_exponent hq1))]
    exact Lp.norm_toLp u _]
  simpa [ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
    (sub_nonneg.mpr hst), mul_comm] using ENNReal.toReal_mono (ENNReal.mul_ne_top
    (Lp.memLp u).eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ((div_le_one
      (by linarith)).mpr hq.le)) ENNReal.ofReal_ne_top)) hcmp
/-- Hölder inequality `controlBochnerL1 T u ≤ T ^ (1 - 1 / q) * ‖u‖` (`main.tex:1067`). -/
theorem controlBochnerL1_le_rpow_mul_norm (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] (u : ControlLp T k q) : controlBochnerL1 T u ≤ T ^ (1 - 1 / q)
    * ‖u‖ := by simpa only [controlBochnerL1_apply, sub_zero] using
  setIntegral_control_norm_le_rpow_mul_norm le_rfl hT le_rfl hq u
end ControlTimeVars
theorem WeakTendsto.tendsto_clm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {uSeq : ℕ → E} {uInf : E} (hw : WeakTendsto uSeq uInf) (φ : E →L[ℝ] ℝ) : Tendsto
    (fun m ↦ φ (uSeq m)) atTop (𝓝 (φ uInf)) := ((WeakBilin.eval (topDualPairing ℝ E).flip φ
  ).continuous.tendsto (toWeakSpace ℝ E uInf)).comp (weakTendsto_iff.mp hw)
/-- Weak convergence gives $\int_0^t u_{m,i} g \to \int_0^t u_{\infty,i} g$ for continuous $g$. -/
theorem tendsto_integral_smul_of_weakTendsto {T : ℝ} {k : ℕ} {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q}
    (hw : WeakTendsto uSeq uInf) (i : Fin k) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Tendsto (fun m ↦ ∫ s in (0 : ℝ)..t, uSeq m s i * g s) atTop
    (𝓝 (∫ s in (0 : ℝ)..t, uInf s i * g s)) := by
  have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp q)) := fact_one_le_ofReal_conjugateExp hq
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let wFun := (Ioc 0 t).indicator (fun s ↦ g s • EuclideanSpace.single i (1 : ℝ))
  have hw_mem : MemLp wFun (ENNReal.ofReal (conjugateExp q)) (timeMeasure T) := MemLp.of_bound
    (((hg.aestronglyMeasurable measurableSet_Icc).smul_const _).indicator measurableSet_Ioc)
    (max M 0) ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
      by_cases hst : s ∈ Ioc 0 t
      · simpa [wFun, hst, norm_smul] using (hM s hs).trans (le_max_left M 0)
      · simp [wFun, hst])
  let φ := (controlPairingCLM T k hq).flip (hw_mem.toLp wFun)
  have hφ_eq (u : ControlLp T k q) : φ u = ∫ s in (0 : ℝ)..t, u s i * g s := by
    rw [show φ u = ∫ s, ⟪u s, (hw_mem.toLp wFun) s⟫_ℝ ∂timeMeasure T from
        controlPairingCLM_apply T k hq u _, intervalIntegral.integral_of_le ht.1,
      ← Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (hw_mem.coeFn_toLp.mono fun s hs ↦ ?_)
    by_cases hst : s ∈ Ioc 0 t <;> simp [hs, wFun, hst, inner_smul_right,
      EuclideanSpace.inner_single_right, mul_comm]
  simpa only [hφ_eq] using hw.tendsto_clm φ
/-- Vector-valued weak-convergence integral lemma for $G \in C^0([0, T], \mathbb{R}^n)$. -/
theorem tendsto_integral_vec_smul_of_weakTendsto {T : ℝ} {n k : ℕ} {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q}
    (hw : WeakTendsto uSeq uInf) (i : Fin k) {G : ℝ → StateVec n}
    (hG : ContinuousOn G (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) : Tendsto (fun m ↦ ∫ s in
    (0 : ℝ)..t, uSeq m s i • G s) atTop (𝓝 (∫ s in (0 : ℝ)..t, uInf s i • G s)) := by
  let proj (j : Fin n) : StateVec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j
  have hproj (u : ControlLp T k q) (j : Fin n) : proj j (∫ s in (0 : ℝ)..t, u s i • G s) =
      ∫ s in (0 : ℝ)..t, u s i * G s j := (ContinuousLinearMap.intervalIntegral_comp_comm (proj j)
    (iiSmul ht.1 ((intOn_coord (integrableOn_control hq u) i).mono_set (Icc_subset_Icc_right ht.2))
      (hG.mono (Icc_subset_Icc_right ht.2)))).symm
  rw [(EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds.mpr fun j ↦ (hproj uInf j ▸ tendsto_integral_smul_of_weakTendsto hq hw i
    ((proj j).continuous.comp_continuousOn hG) ht).congr fun m ↦ (hproj (uSeq m) j).symm
/-! ### 2. Banach-Space $W^{1,q}$ Carathéodory ODEs (`\label{thm:existence_ODE}`) -/
/-- Function-component projection $Y \mapsto Y \in L^q((0, T), E)$ on `BochnerW1q T q E`. -/
abbrev bochnerW1qPrev {T q : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fact (1 ≤ ENNReal.ofReal q)] (Y : BochnerW1q T q E) : Lp E
    (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)) := TauCeti.WeakDerivStep.prev (mu := volume)
  (Omega := ⟨Ioo 0 T, isOpen_Ioo⟩) (p := ENNReal.ofReal q) _ Y
/-- Weak-derivative projection $Y \mapsto DY \in L^q((0, T), \mathbb{R} \to_L E)$. -/
abbrev bochnerW1qDeriv {T q : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fact (1 ≤ ENNReal.ofReal q)] (Y : BochnerW1q T q E) : Lp (ℝ →L[ℝ] E)
    (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)) := TauCeti.WeakDerivStep.weakFDeriv
  (mu := volume) (Omega := ⟨Ioo 0 T, isOpen_Ioo⟩) (p := ENNReal.ofReal q) _ Y
/-- Every $L^q$-Lipschitz field on $[0, T]$ ($T \ge 0$, $q \ge 1$) is Carathéodory-Lipschitz. -/
theorem IsLqLipschitz.exists_isCaratheodoryLipschitzOn {E : Type*} [NormedAddCommGroup E]
    {T q : ℝ} (hT : 0 ≤ T) (hq : 1 ≤ q) {F : ℝ → E → E} (hF : IsLqLipschitz T q F) : ∃ ℓ : ℝ →
    ℝ, MemLp ℓ (ENNReal.ofReal q) (timeMeasure T) ∧ ODE.IsCaratheodoryLipschitzOn F 0 T ℓ := by
  rcases isLqLipschitz_iff.mp hF with ⟨hcar, ℓ, hℓ_nn, hℓ_mem, hℓ_lip⟩
  rcases isLqCaratheodory_iff.mp hcar with ⟨_, hmeas, hbnd⟩
  obtain ⟨_, _, hh₁_mem, hh₁_le⟩ := hbnd 1 one_pos; have hq1 := ENNReal.one_le_ofReal.mpr hq
  exact ⟨ℓ, hℓ_mem, hT, memLp_one_iff_integrable.mp (hℓ_mem.mono_exponent hq1), hℓ_nn, hmeas,
    (memLp_one_iff_integrable.mp (hh₁_mem.mono_exponent hq1)).mono' (hmeas 0)
      (hh₁_le 0 (by simp)), hℓ_lip⟩
private lemma continuousOn_extendZeroIcc {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (y : C(Icc (0 : ℝ) T, E)) : ContinuousOn (extendZeroIcc T y) (Icc 0 T) :=
  (y.continuous.Icc_extend' (h := hT)).continuousOn.congr fun _ ht ↦
    (extendZeroIcc_of_mem y ht).trans (IccExtend_of_mem hT y ht).symm
private lemma memLp_comp_of_isLqLipschitz {E : Type*} [NormedAddCommGroup E] {T q : ℝ}
    (hT : 0 ≤ T) (hq : 1 ≤ q) {F : ℝ → E → E} (hF : IsLqLipschitz T q F) (y : C(Icc (0 : ℝ) T,
    E)) : MemLp (fun t ↦ F t (extendZeroIcc T y t)) (ENNReal.ofReal q) (timeMeasure T) := by
  obtain ⟨_, hℓ_mem, hcar⟩ := hF.exists_isCaratheodoryLipschitzOn hT hq
  obtain ⟨_, _, hh₁_mem, hh₁_le⟩ := (isLqCaratheodory_iff.mp (isLqLipschitz_iff.mp hF).1).2.2 1
    one_pos
  refine (hh₁_mem.add (hℓ_mem.mul_const ‖y‖)).mono' (hcar.integrableOn_comp
    (continuousOn_extendZeroIcc hT y)).aestronglyMeasurable ?_
  filter_upwards [hh₁_le 0 (by simp), hcar.ae_lipschitz, hcar.ae_nonneg] with t ht0 hlip hnn
  exact ((norm_add_le (F t 0) (F t (extendZeroIcc T y t) - F t 0)).trans_eq' (by simp)).trans
    (add_le_add ht0 ((hlip _ 0).trans (by
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left (norm_extendZeroIcc_le T y t) hnn)))
private lemma ae_hasDerivAt_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {T : ℝ} {ℓ : ℝ → ℝ} (hf : ODE.IsCaratheodoryLipschitzOn f
    0 T ℓ) (x₀ : E) {y : ℝ → E} (heq : EqOn y (hf.forwardSol x₀) (Icc 0 T)) : ∀ᵐ t ∂timeMeasure T,
    HasDerivAt y (f t (y t)) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hf.ae_hasDerivAt_forwardSol x₀),
    show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton],
    show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with t hd ht0 htT ht
  exact heq ht ▸ (hd ht).congr_of_eventuallyEq (Filter.eventually_of_mem
    (Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htT)) fun _ hs ↦ heq (Ioo_subset_Icc_self hs))
private lemma eq_add_intervalIntegral_of_bochnerW1q {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T q : ℝ} (hT : 0 ≤ T) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)] {F : ℝ → E → E} (hF : IsLqLipschitz T q F) (y₀ : E)
    (Y : BochnerW1q T q E) (y : C(Icc (0 : ℝ) T, E)) (hy0 : y ⟨0, left_mem_Icc.mpr hT⟩ = y₀)
    (hy_ac : AbsolutelyContinuousOnInterval (extendZeroIcc T y) 0 T) (hprev : (bochnerW1qPrev Y :
    ℝ → E) =ᵐ[volume.restrict (Ioo 0 T)] extendZeroIcc T y) (hderiv : (bochnerW1qDeriv Y : ℝ → ℝ
    →L[ℝ] E) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (F t (extendZeroIcc T y t))) : ∀ t : Icc (0 : ℝ) T, y t = y₀ + ∫ s in (0 : ℝ)..t.1, F s
    (extendZeroIcc T y s) := fun t ↦ by
  have hftc := (((TauCeti.WeakDerivStep.hasWeakFDerivOn_base_prev (mu := volume)
    (Omega := ⟨Ioo 0 T, isOpen_Ioo⟩) (p := ENNReal.ofReal q) _ Y).hasWeakLineDerivOn 1
    ).congr_ae_deriv (hderiv.mono fun t ht ↦ by dsimp only; rw [← bochnerW1qDeriv, ht]; simp)
    ).integral_eq_sub (memLp_one_iff_integrable.mp (((memLp_comp_of_isLqLipschitz hT hq hF y
      ).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).mono_exponent
      (ENNReal.one_le_ofReal.mpr hq))) (uIcc_of_le hT ▸ hy_ac.continuousOn) hprev
    (left_mem_Icc.mpr hT) t.2
  rw [extendZeroIcc_of_mem y t.2, extendZeroIcc_of_mem y (left_mem_Icc.mpr hT), hy0] at hftc
  rw [hftc, add_sub_cancel]
/-- Existence and uniqueness of $W^{1,q}$ Carathéodory ODEs (`\label{thm:existence_ODE}`). -/
theorem existsUnique_bochnerW1q_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T q : ℝ} (hT : 0 < T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {F : ℝ → E → E} (hF : IsLqLipschitz T q F) (y₀ : E) : (∃! y : C(Icc (0 : ℝ) T, E), y ⟨0,
    left_mem_Icc.mpr hT.le⟩ = y₀ ∧ ∀ t : Icc (0 : ℝ) T, y t = y₀ + ∫ s in (0 : ℝ)..t.1, F s
    (extendZeroIcc T y s)) ∧ ∃! Y : BochnerW1q T q E, ∃ y : C(Icc (0 : ℝ) T, E), y
    ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀ ∧ AbsolutelyContinuousOnInterval (extendZeroIcc T y) 0 T ∧
    (∀ᵐ t ∂timeMeasure T, HasDerivAt (extendZeroIcc T y) (F t (extendZeroIcc T y t)) t) ∧
    ((bochnerW1qPrev Y : ℝ → E) =ᵐ[volume.restrict (Ioo 0 T)] extendZeroIcc T y) ∧
    ((bochnerW1qDeriv Y : ℝ → ℝ →L[ℝ] E) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F t (extendZeroIcc T y t))) := by
  obtain ⟨_, _, hcar⟩ := hF.exists_isCaratheodoryLipschitzOn hT.le hq.le
  let ySol : C(Icc (0 : ℝ) T, E) := ⟨fun t ↦ hcar.forwardSol y₀ t.1,
    (hcar.continuousOn_forwardSol y₀).comp_continuous continuous_subtype_val Subtype.prop⟩
  have hy_eq : EqOn (extendZeroIcc T ySol) (hcar.forwardSol y₀) (Icc 0 T) := fun _ ht ↦ by
    simp [ySol, extendZeroIcc_of_mem _ ht]
  have hy_int (t : Icc (0 : ℝ) T) : ySol t = y₀ + ∫ s in (0 : ℝ)..t.1, F s (extendZeroIcc T ySol s)
      := (hcar.forwardSol_eq_add_intervalIntegral y₀ t.1 t.2).trans (congrArg (y₀ + ·)
    (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le t.2.1] at hs; rw [hy_eq ⟨hs.1, hs.2.trans t.2.2⟩]))
  have hy_uniq (y' : C(Icc (0 : ℝ) T, E)) (hy' : ∀ t : Icc (0 : ℝ) T, y' t = y₀ + ∫ s in
      (0 : ℝ)..t.1, F s (extendZeroIcc T y' s)) : y' = ySol := ContinuousMap.ext fun t ↦
    (extendZeroIcc_of_mem y' t.2).symm ▸ hcar.eqOn_forwardSol_of_eq_add_intervalIntegral
      (continuousOn_extendZeroIcc hT.le y') (fun r hr ↦ (extendZeroIcc_of_mem y' hr).symm ▸
        hy' ⟨r, hr⟩) t.2
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
  let p := ENNReal.ofReal q; let μI := volume.restrict (Ioo 0 T)
  have _ : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hy_mem : MemLp (extendZeroIcc T ySol) p μI := MemLp.of_bound
    (((continuousOn_extendZeroIcc hT.le ySol).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo) ‖ySol‖ (Eventually.of_forall (norm_extendZeroIcc_le T ySol))
  have hg_mem : MemLp (fun t ↦ F t (extendZeroIcc T ySol t)) p μI := (memLp_comp_of_isLqLipschitz
    hT.le hq.le hF ySol).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  let D_fun (t : ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F t (extendZeroIcc T ySol t))
  have hD_mem : MemLp D_fun p μI := hg_mem.continuousLinearMap_comp
    (ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ))
  let YSol : BochnerW1q T q E := TauCeti.WeakDerivStep.mk (mu := volume) (Omega := Ω) (p := p)
    (ContinuousLinearMap.id ℝ (Lp E p μI)) _ _ ((Module.Basis.singleton Unit ℝ
      ).hasWeakFDerivOn_of_forall (IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.mp
        ((Lp.memLp _).mono_exponent Fact.out))) fun _ ↦ by
      have hw_prim := ((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := Ω) (v := (1 : ℝ)) y₀
        ).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (memLp_one_iff_integrable.mp
          (hg_mem.mono_exponent (ENNReal.one_le_ofReal.mpr hq.le))))).congr_ae_deriv
        (EventuallyEq.of_eq (zero_add _))
      change TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) Ω (hy_mem.toLp _) (fun t ↦
        hD_mem.toLp D_fun t ((Module.Basis.singleton Unit ℝ) ()))
        ((Module.Basis.singleton Unit ℝ) ())
      simpa only [Module.Basis.singleton_apply] using (hw_prim.congr_ae (by
        filter_upwards [hy_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t htx ht
        have hmt : t ∈ Icc 0 T := Ioo_subset_Icc_self ht; dsimp only [Pi.add_apply]
        rw [htx, extendZeroIcc_of_mem ySol hmt, hy_int ⟨t, hmt⟩])).congr_ae_deriv
        (hD_mem.coeFn_toLp.mono fun t htD ↦ by
          change F t (extendZeroIcc T ySol t) = (hD_mem.toLp D_fun : ℝ → ℝ →L[ℝ] E) t 1
          rw [htD]; simp [D_fun]))
  have hY_prev : (bochnerW1qPrev YSol : ℝ → E) =ᵐ[μI] extendZeroIcc T ySol := by
    rw [bochnerW1qPrev, TauCeti.WeakDerivStep.prev_mk]; exact hy_mem.coeFn_toLp
  refine ⟨⟨ySol, ⟨by simp [ySol], hy_int⟩, fun y' hy' ↦ hy_uniq y' hy'.2⟩,
    ⟨YSol, ⟨ySol, by simp [ySol], (hcar.absolutelyContinuousOnInterval_forwardSol y₀).congr
      fun _ ht ↦ (hy_eq (uIcc_of_le hT.le ▸ ht)).symm, ae_hasDerivAt_of_eqOn hcar y₀ hy_eq,
      hY_prev, by rw [bochnerW1qDeriv, TauCeti.WeakDerivStep.weakFDeriv_mk]; exact hD_mem.coeFn_toLp
      ⟩, fun Y' ⟨y', hy'0, hy'_ac, _, hY'_prev, hY'_deriv⟩ ↦ ?_⟩⟩
  obtain rfl := hy_uniq y' (eq_add_intervalIntegral_of_bochnerW1q hT.le hq.le hF y₀ Y' y' hy'0
    hy'_ac hY'_prev hY'_deriv)
  exact TauCeti.WeakDerivStep.ext (mu := volume) (Omega := Ω) (p := p)
    (Lp.ext (hY'_prev.trans hY_prev.symm))
/-! ### 3. Finite-Dimensional Noise and Control-Affine Drift Augmentation -/
/-- Finite-dimensional bounded noise implies `FieldAssumptions` (`main.tex:223-234`). -/
theorem fieldAssumptions_of_finiteDimNoise {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {n k l : ℕ} {F : Fin k → StateVec n → Θ → StateVec n}
    {F_tilde : Fin k → StateVec n → EuclideanSpace ℝ (Fin l) → StateVec n}
    {φ : Θ → EuclideanSpace ℝ (Fin l)} {L_tilde C_tilde : EuclideanSpace ℝ (Fin l) → ℝ} {r : ℝ}
    (hr : 0 < r) (hdecomp : ∀ i x θ, F i x θ = F_tilde i x (φ θ)) (hφ_meas : Measurable φ)
    (hφ_bnd : ∀ᵐ θ ∂μ, ‖φ θ‖ ≤ r) (hF_cont : ∀ i, Continuous (Function.uncurry (F_tilde i)))
    (hL_cont : Continuous L_tilde) (hL_pos : ∀ z, 0 < L_tilde z) (hC_cont : Continuous C_tilde)
    (hC_pos : ∀ z, 0 < C_tilde z)
    (hLip : ∀ i x₁ x₂ z, ‖F_tilde i x₁ z - F_tilde i x₂ z‖ ≤ L_tilde z * ‖x₁ - x₂‖)
    (hZero : ∀ i z, ‖F_tilde i 0 z‖ ≤ C_tilde z) : FieldAssumptions F μ := by
  have hK : (closedBall (0 : EuclideanSpace ℝ (Fin l)) r).Nonempty := ⟨0, mem_closedBall_self hr.le⟩
  obtain ⟨zL, _, hzL⟩ := (isCompact_closedBall 0 r).exists_isMaxOn hK hL_cont.continuousOn
  obtain ⟨zC, _, hzC⟩ := (isCompact_closedBall 0 r).exists_isMaxOn hK hC_cont.continuousOn
  exact fieldAssumptions_iff.mpr ⟨L_tilde zL, C_tilde zC, fieldAssumptionsWith_iff.mpr
      ⟨hL_pos zL, hC_pos zC, fun i ↦ (show Function.uncurry (F i) = Function.uncurry (F_tilde i) ∘
        Prod.map id φ by ext ⟨x, θ⟩; simp [hdecomp]) ▸ (hF_cont i).measurable.comp
        (measurable_id.prodMap hφ_meas), hφ_bnd.mono fun θ hθ i x₁ x₂ ↦ hdecomp i x₁ θ ▸
          hdecomp i x₂ θ ▸ (hLip i x₁ x₂ _).trans (mul_le_mul_of_nonneg_right
            (isMaxOn_iff.mp hzL _ (by simpa [dist_zero_right] using hθ)) (norm_nonneg _)),
        hφ_bnd.mono fun θ hθ i ↦ hdecomp i 0 θ ▸ (hZero i _).trans
          (isMaxOn_iff.mp hzC _ (by simpa [dist_zero_right] using hθ))⟩⟩
/-- Drift-augmented ensemble vector field $\bar{F} = (F_0, F)$ (`\label{rmk:control-affine}`). -/
def driftAugmentedField {Θ : Type*} {n k : ℕ} (F₀ : StateVec n → Θ → StateVec n)
    (F : Fin k → StateVec n → Θ → StateVec n) : Fin (k + 1) → StateVec n → Θ → StateVec n :=
  Fin.cases F₀ F
theorem driftAugmentedField_def {Θ : Type*} {n k : ℕ} (F₀ : StateVec n → Θ → StateVec n)
    (F : Fin k → StateVec n → Θ → StateVec n) : driftAugmentedField F₀ F = Fin.cases F₀ F := by rfl
@[simp, grind =]
theorem driftAugmentedField_zero {Θ : Type*} {n k : ℕ} (F₀ : StateVec n → Θ → StateVec n)
    (F : Fin k → StateVec n → Θ → StateVec n) : driftAugmentedField F₀ F 0 = F₀ := by
  simp [driftAugmentedField_def]
@[simp, grind =]
theorem driftAugmentedField_succ {Θ : Type*} {n k : ℕ} (F₀ : StateVec n → Θ → StateVec n)
    (F : Fin k → StateVec n → Θ → StateVec n) (i : Fin k) : driftAugmentedField F₀ F i.succ = F
    i := by simp [driftAugmentedField_def]
/-- Drift-augmented control $\bar{u}(t) = (1, u(t))$ (`\label{rmk:control-affine}`). -/
def driftAugmentedControl {k : ℕ} (u : ℝ → ControlVec k) (t : ℝ) : ControlVec (k + 1) :=
  WithLp.toLp 2 (Fin.cases (1 : ℝ) (fun i ↦ u t i))
theorem driftAugmentedControl_def {k : ℕ} (u : ℝ → ControlVec k) (t : ℝ) : driftAugmentedControl
    u t = WithLp.toLp 2 (Fin.cases (1 : ℝ) (fun i ↦ u t i)) := by rfl
@[simp, grind =]
theorem driftAugmentedControl_zero {k : ℕ} (u : ℝ → ControlVec k) (t : ℝ) :
    driftAugmentedControl u t 0 = 1 := by simp [driftAugmentedControl_def]
@[simp, grind =]
theorem driftAugmentedControl_succ {k : ℕ} (u : ℝ → ControlVec k) (t : ℝ) (i : Fin k) :
    driftAugmentedControl u t i.succ = u t i := by simp [driftAugmentedControl_def]
theorem sum_driftAugmentedControl_smul {Θ : Type*} {n k : ℕ} (F₀ : StateVec n → Θ → StateVec n)
    (F : Fin k → StateVec n → Θ → StateVec n) (u : ℝ → ControlVec k) (t : ℝ) (x : StateVec n)
    (θ : Θ) : (∑ j : Fin (k + 1), driftAugmentedControl u t j • driftAugmentedField F₀ F j x θ)
    = F₀ x θ + ∑ i : Fin k, u t i • F i x θ := by rw [Fin.sum_univ_succ]; simp
/-- Equivalence of `FieldAssumptionsWith` for the drift-augmented system $(F_0, F)$. -/
theorem fieldAssumptionsWith_driftAugmentedField {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    {F₀ : StateVec n → Θ → StateVec n} {F : Fin k → StateVec n → Θ → StateVec n} {μ : Measure Θ}
    {L C : ℝ} : FieldAssumptionsWith (driftAugmentedField F₀ F) μ L C ↔ FieldAssumptionsWith
    (fun _ : Fin 1 ↦ F₀) μ L C ∧ FieldAssumptionsWith F μ L C := by
  simp only [fieldAssumptionsWith_iff, Fin.forall_iff_succ, driftAugmentedField_zero,
    driftAugmentedField_succ, IsEmpty.forall_iff, and_true]
  exact ⟨fun ⟨hL, hC, ⟨hm0, hm⟩, hlip, h0⟩ ↦ ⟨⟨hL, hC, hm0, hlip.mono fun _ h ↦ h.1, h0.mono fun
      _ h ↦ h.1⟩, ⟨hL, hC, hm, hlip.mono fun _ h ↦ h.2, h0.mono fun _ h ↦ h.2⟩⟩,
    fun ⟨⟨hL, hC, hm0, hlip0, h00⟩, ⟨_, _, hm, hlip, h0⟩⟩ ↦ ⟨hL, hC, ⟨hm0, hm⟩, hlip0.and hlip,
      h00.and h0⟩⟩
/-- Equivalence of `SmoothFieldAssumptionsWith` for the drift-augmented system $(F_0, F)$. -/
theorem smoothFieldAssumptionsWith_driftAugmentedField {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
    {F₀ : StateVec n → Θ → StateVec n} {F : Fin k → StateVec n → Θ → StateVec n} {μ : Measure Θ}
    {L' : ℝ} : SmoothFieldAssumptionsWith (driftAugmentedField F₀ F) μ L' ↔
    SmoothFieldAssumptionsWith (fun _ : Fin 1 ↦ F₀) μ L' ∧ SmoothFieldAssumptionsWith F μ L' := by
  simp only [smoothFieldAssumptionsWith_iff, Fin.forall_iff_succ, driftAugmentedField_zero,
    driftAugmentedField_succ, IsEmpty.forall_iff, and_true]
  exact ⟨fun ⟨hL', ⟨hc0, hc⟩, ⟨hm0, hm⟩, hlip⟩ ↦ ⟨⟨hL', hc0, hm0, hlip.mono fun _ h ↦ h.1⟩,
      ⟨hL', hc, hm, hlip.mono fun _ h ↦ h.2⟩⟩,
    fun ⟨⟨hL', hc0, hm0, hlip0⟩, ⟨_, hc, hm, hlip⟩⟩ ↦ ⟨hL', ⟨hc0, hc⟩, ⟨hm0, hm⟩, hlip0.and hlip⟩⟩
/-! ### 4. Pointwise Trajectories, Growth Bound, and Perturbation Estimates -/
section PointwiseTrajectories
variable {Θ : Type*} {n k : ℕ}
/-- Parameter-wise regularity predicate holding $\mu$-a.e. under `FieldAssumptionsWith`. -/
def GoodFieldParam (F : Fin k → StateVec n → Θ → StateVec n) (L C : ℝ) (θ : Θ) : Prop :=
  (∀ (i : Fin k) (x₁ x₂ : StateVec n), ‖F i x₁ θ - F i x₂ θ‖ ≤ L * ‖x₁ - x₂‖) ∧
  (∀ i : Fin k, ‖F i 0 θ‖ ≤ C)
theorem goodFieldParam_def (F : Fin k → StateVec n → Θ → StateVec n) (L C : ℝ) (θ : Θ) :
    GoodFieldParam F L C θ = ((∀ (i : Fin k) (x₁ x₂ : StateVec n), ‖F i x₁ θ - F i x₂ θ‖ ≤ L *
    ‖x₁ - x₂‖) ∧ (∀ i : Fin k, ‖F i 0 θ‖ ≤ C)) := by rfl
@[simp, grind =]
theorem goodFieldParam_iff {F : Fin k → StateVec n → Θ → StateVec n} {L C : ℝ} {θ : Θ} :
    GoodFieldParam F L C θ ↔ (∀ (i : Fin k) (x₁ x₂ : StateVec n), ‖F i x₁ θ - F i x₂ θ‖ ≤ L *
    ‖x₁ - x₂‖) ∧ (∀ i : Fin k, ‖F i 0 θ‖ ≤ C) := by rfl
theorem FieldAssumptionsWith.ae_goodFieldParam [MeasurableSpace Θ]
    {F : Fin k → StateVec n → Θ → StateVec n} {μ : Measure Θ} {L C : ℝ}
    (hF : FieldAssumptionsWith F μ L C) : ∀ᵐ θ ∂μ, GoodFieldParam F L C θ :=
  (fieldAssumptionsWith_iff.mp hF).2.2.2.1.and (fieldAssumptionsWith_iff.mp hF).2.2.2.2
theorem GoodFieldParam.norm_le {F : Fin k → StateVec n → Θ → StateVec n} {L C : ℝ} {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (i : Fin k) (x : StateVec n) : ‖F i x θ‖ ≤ C + L * ‖x‖ := by
  have h1 := norm_add_le (F i 0 θ) (F i x θ - F i 0 θ); rw [add_sub_cancel] at h1
  exact h1.trans (add_le_add (hθ.2 i) (by simpa only [sub_zero] using hθ.1 i x 0))
private lemma GoodFieldParam.continuous {F : Fin k → StateVec n → Θ → StateVec n} {L C : ℝ}
    {θ : Θ} (hθ : GoodFieldParam F L C θ) (i : Fin k) : Continuous (fun x ↦ F i x θ) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max L 0)) fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right L 0)]
    exact (hθ.1 i x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    ).continuous
/-- Pointwise control-linear ODE right-hand side $\sum_{i=1}^k u_i(t) F_i(x, \theta)$. -/
def pointwiseRHS (F : Fin k → StateVec n → Θ → StateVec n) (u : ℝ → ControlVec k) (θ : Θ)
    (t : ℝ) (x : StateVec n) : StateVec n := ∑ i : Fin k, u t i • F i x θ
theorem pointwiseRHS_def (F : Fin k → StateVec n → Θ → StateVec n) (u : ℝ → ControlVec k)
    (θ : Θ) (t : ℝ) (x : StateVec n) : pointwiseRHS F u θ t x = ∑ i : Fin k, u t i • F i x θ :=
    by rfl
@[simp, grind =]
theorem pointwiseRHS_apply (F : Fin k → StateVec n → Θ → StateVec n) (u : ℝ → ControlVec k)
    (θ : Θ) (t : ℝ) (x : StateVec n) : pointwiseRHS F u θ t x = ∑ i : Fin k, u t i • F i x θ :=
    by rfl
/-- Carathéodory-Lipschitz property of `pointwiseRHS F u θ` on $[0, T]$. -/
theorem isCaratheodoryLipschitzOn_pointwiseRHS {T : ℝ} (hT : 0 ≤ T)
    {F : Fin k → StateVec n → Θ → StateVec n} {L C : ℝ} {θ : Θ} (hθ : GoodFieldParam F L C θ)
    {u : ℝ → ControlVec k} (hu : IntegrableOn u (Icc 0 T) volume) :
    ODE.IsCaratheodoryLipschitzOn (pointwiseRHS F u θ) 0 T
    (fun t ↦ max L 0 * ∑ i : Fin k, |u t i|) :=
  have hsum := intOn_sum_abs hu
  ⟨hT, hsum.const_mul _, Eventually.of_forall fun _ ↦ mul_nonneg (le_max_right L 0)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun x ↦ Finset.aestronglyMeasurable_fun_sum
      Finset.univ fun i _ ↦ (intOn_coord hu i).aestronglyMeasurable.smul_const (F i x θ),
    (hsum.const_mul (max C 0)).mono' (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (intOn_coord hu i).aestronglyMeasurable.smul_const (F i 0 θ)) (Eventually.of_forall fun _ ↦
        (norm_sum_smul_le _ _ _ fun i _ ↦ (hθ.2 i).trans (le_max_left C 0)).trans_eq (by ring)),
    Eventually.of_forall fun t x y ↦ by
      simp only [pointwiseRHS_apply, ← Finset.sum_sub_distrib, ← smul_sub]
      exact (norm_sum_smul_le _ _ _ fun i _ ↦ (hθ.1 i x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))).trans_eq (by ring)⟩
/-- Pointwise state trajectory $x_u^\theta : \mathbb{R} \to \mathbb{R}^n$. -/
def pointwiseTraj (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u : ℝ → ControlVec k) (θ : Θ) : ℝ → StateVec n := let _ := Classical.propDecidable
  if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (pointwiseRHS F u θ) 0 T ℓ then
    h.2.choose_spec.forwardSol (x₀ θ) else fun _ ↦ x₀ θ
theorem pointwiseTraj_def (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) (θ : Θ) : pointwiseTraj T F x₀ u θ = (let _ :=
    Classical.propDecidable
      if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (pointwiseRHS F u θ) 0 T ℓ then
        h.2.choose_spec.forwardSol (x₀ θ) else fun _ ↦ x₀ θ) := by rfl
theorem pointwiseTraj_eqOn_forwardSol {T : ℝ} {F : Fin k → StateVec n → Θ → StateVec n}
    {x₀ : Θ → StateVec n} {u : ℝ → ControlVec k} {θ : Θ} {ℓ : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (pointwiseRHS F u θ) 0 T ℓ) : EqOn
    (pointwiseTraj T F x₀ u θ) (hf.forwardSol (x₀ θ)) (Icc 0 T) := by
  let _ := Classical.propDecidable
  have hex : 0 ≤ T ∧ ∃ ℓ', ODE.IsCaratheodoryLipschitzOn (pointwiseRHS F u θ) 0 T ℓ' :=
    ⟨hf.le, ℓ, hf⟩
  rw [pointwiseTraj_def]; dsimp only; rw [dite_eq_left hex]
  exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral (hex.2.choose_spec.continuousOn_forwardSol
    (x₀ θ)) (hex.2.choose_spec.forwardSol_eq_add_intervalIntegral (x₀ θ))
@[simp, grind =]
theorem pointwiseTraj_zero (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) (θ : Θ) :
    pointwiseTraj T F x₀ u θ 0 = x₀ θ := by
  let _ := Classical.propDecidable; rw [pointwiseTraj_def]; dsimp only
  by_cases h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (pointwiseRHS F u θ) 0 T ℓ
  · rw [dite_eq_left h]; exact h.2.choose_spec.forwardSol_initial (x₀ θ)
  · rw [dite_eq_right h]
section PointwiseProps
variable {T : ℝ} {F : Fin k → StateVec n → Θ → StateVec n} {x₀ : Θ → StateVec n}
  {L C : ℝ} {θ : Θ} {q : ℝ}
theorem continuousOn_pointwiseTraj (hT : 0 ≤ T) (x₀ : Θ → StateVec n)
    (hθ : GoodFieldParam F L C θ) (hq : 1 < q) (u : ControlLp T k q) : ContinuousOn
    (pointwiseTraj T F x₀ u θ) (Icc 0 T) :=
  let hf := isCaratheodoryLipschitzOn_pointwiseRHS hT hθ (integrableOn_control hq u)
  (hf.continuousOn_forwardSol (x₀ θ)).congr (pointwiseTraj_eqOn_forwardSol (x₀ := x₀) hf)
theorem absolutelyContinuousOnInterval_pointwiseTraj (hT : 0 ≤ T) (x₀ : Θ → StateVec n)
    (hθ : GoodFieldParam F L C θ) (hq : 1 < q) (u : ControlLp T k q) :
    AbsolutelyContinuousOnInterval (pointwiseTraj T F x₀ u θ) 0 T :=
  let hf := isCaratheodoryLipschitzOn_pointwiseRHS hT hθ (integrableOn_control hq u)
  (hf.absolutelyContinuousOnInterval_forwardSol (x₀ θ)).congr fun _ ht ↦
    (pointwiseTraj_eqOn_forwardSol (x₀ := x₀) hf (uIcc_of_le hT ▸ ht)).symm
theorem pointwiseTraj_eq_add_intervalIntegral (hT : 0 ≤ T) (x₀ : Θ → StateVec n)
    (hθ : GoodFieldParam F L C θ) (hq : 1 < q) (u : ControlLp T k q) : ∀ t ∈ Icc 0 T,
    pointwiseTraj T F x₀ u θ t = x₀ θ + ∫ s in (0 : ℝ)..t, pointwiseRHS F u θ s
    (pointwiseTraj T F x₀ u θ s) := fun t ht ↦ by
  have hf := isCaratheodoryLipschitzOn_pointwiseRHS hT hθ (integrableOn_control hq u)
  have heq := pointwiseTraj_eqOn_forwardSol (x₀ := x₀) hf; rw [heq ht]
  refine (hf.forwardSol_eq_add_intervalIntegral (x₀ θ) t ht).trans
    (congrArg (x₀ θ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_))
  rw [uIcc_of_le ht.1] at hs; rw [heq ⟨hs.1, hs.2.trans ht.2⟩]
theorem ae_hasDerivAt_pointwiseTraj (hT : 0 ≤ T) (x₀ : Θ → StateVec n)
    (hθ : GoodFieldParam F L C θ) (hq : 1 < q) (u : ControlLp T k q) : ∀ᵐ t ∂timeMeasure T,
    HasDerivAt (pointwiseTraj T F x₀ u θ) (pointwiseRHS F u θ t (pointwiseTraj T F x₀ u θ t)) t
    := ae_hasDerivAt_of_eqOn (isCaratheodoryLipschitzOn_pointwiseRHS hT hθ
  (integrableOn_control hq u)) (x₀ θ) (pointwiseTraj_eqOn_forwardSol _)
theorem eqOn_pointwiseTraj_of_eq_add_intervalIntegral (hT : 0 ≤ T) (hθ : GoodFieldParam F L C θ)
    (hq : 1 < q) (u : ControlLp T k q) {x : ℝ → StateVec n} (hx : ContinuousOn x (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, x t = x₀ θ + ∫ s in (0 : ℝ)..t, pointwiseRHS F u θ s (x s)) : EqOn x
    (pointwiseTraj T F x₀ u θ) (Icc 0 T) :=
  let hf := isCaratheodoryLipschitzOn_pointwiseRHS hT hθ (integrableOn_control hq u)
  (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hx hsol).trans
    (pointwiseTraj_eqOn_forwardSol hf).symm
private lemma pointwiseTraj_k0 {T : ℝ} (hT : 0 ≤ T) {x₀ : Θ → StateVec n} {F : Fin 0 → StateVec
    n → Θ → StateVec n} {L C : ℝ} {θ : Θ} (hθ : GoodFieldParam F L C θ) {q : ℝ} (hq : 1 < q) (u :
    ControlLp T 0 q) {t : ℝ} (ht : t ∈ Icc 0 T) : pointwiseTraj T F x₀ u θ t = x₀ θ := by
  simpa [pointwiseRHS_apply] using pointwiseTraj_eq_add_intervalIntegral hT x₀ hθ hq u t ht
private lemma ii_coord_le {T : ℝ} {k : ℕ} {q : ℝ} (hq : 1 < q) (u : ControlLp T k q) {t : ℝ} (ht :
    t ∈ Icc 0 T) : ∫ s in (0 : ℝ)..t, ∑ i : Fin k, |u s i| ≤ controlCoordL1 T u :=
  (controlCoordL1_apply T u).symm ▸ ii_le_Icc (integrableOn_control_coord hq u)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ht
/-- Pathwise Grönwall growth estimate (`\label{lem:bound_traj}`, `\label{eq:bound_X}`). -/
theorem norm_pointwiseTraj_le (hT : 0 ≤ T) (x₀ : Θ → StateVec n) (hθ : GoodFieldParam F L C θ)
    (hq : 1 < q) (u : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖pointwiseTraj T F x₀ u θ t‖
    ≤ (‖x₀ θ‖ + C * controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u) := by
  by_cases hk : k = 0; · subst hk; simp [pointwiseTraj_k0 hT hθ hq u ht, controlCoordL1_apply]
  have i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hθ.2 i₀); by_cases hn : n = 0
  · subst hn; rw [Subsingleton.elim (pointwiseTraj T F x₀ u θ t) 0, Subsingleton.elim (x₀ θ) 0]
    simpa using mul_nonneg (mul_nonneg hC0 (controlCoordL1_nonneg T u)) (Real.exp_nonneg _)
  have hL0 : 0 ≤ L := by
    have h1 := hθ.1 i₀ (EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1) 0
    rw [sub_zero, PiLp.norm_single] at h1; simpa using (norm_nonneg _).trans h1
  have hf := isCaratheodoryLipschitzOn_pointwiseRHS hT hθ (integrableOn_control hq u)
  have hsub := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun _ _ ↦ (0 : StateVec n))
    (x₂ := fun _ ↦ (0 : StateVec n)) hf (continuousOn_pointwiseTraj hT x₀ hθ hq u)
    continuousOn_const (by simp [IntegrableOn]) (fun r hr ↦ (pointwiseTraj_zero T F x₀ u θ).symm ▸
      pointwiseTraj_eq_add_intervalIntegral hT x₀ hθ hq u r hr) (fun _ _ ↦ by simp) t ht
  simp only [pointwiseTraj_zero, sub_zero, max_eq_left hL0] at hsub
  have hcoord := ii_coord_le hq u ht; have _ := controlCoordL1_nonneg T u
  exact hsub.trans (mul_le_mul (add_le_add_right (((intervalIntegral.integral_mono_on ht.1
    (iiIcc hf.integrableOn_zero.norm le_rfl ht.1 ht.2) (iiIcc ((integrableOn_control_coord hq u
    ).const_mul C) le_rfl ht.1 ht.2) fun s _ ↦ norm_sum_smul_le _ _ _ fun i _ ↦ hθ.2 i
    ).trans_eq (intervalIntegral.integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
      hcoord hC0)) _) (Real.exp_le_exp.mpr ((intervalIntegral.integral_const_mul L _).symm ▸
      mul_le_mul_of_nonneg_left hcoord hL0)) (Real.exp_nonneg _) (by positivity))
/-- Euclidean-norm growth bound (`\label{lem:bound_traj}`). -/
theorem norm_pointwiseTraj_le_sqrt (hT : 0 ≤ T) (x₀ : Θ → StateVec n) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hθ : GoodFieldParam F L C θ) (hq : 1 < q) (u : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T)
    : ‖pointwiseTraj T F x₀ u θ t‖ ≤ (‖x₀ θ‖ + C * (Real.sqrt k * controlBochnerL1 T u)) *
    Real.exp (L * (Real.sqrt k * controlBochnerL1 T u)) := by
  have h2 := controlCoordL1_le_sqrt_mul_controlBochnerL1 (integrableOn_control hq u)
  have _ := controlBochnerL1_nonneg T u
  exact (norm_pointwiseTraj_le hT x₀ hθ hq u ht).trans (mul_le_mul (add_le_add_right
    (mul_le_mul_of_nonneg_left h2 hC) _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hL))
    (Real.exp_nonneg _) (by positivity))
theorem ae_norm_pointwiseTraj_le (hT : 0 ≤ T) [MeasurableSpace Θ] {μ : Measure Θ}
    (x₀ : Θ → StateVec n) (hF : FieldAssumptionsWith F μ L C) (hq : 1 < q) : ∀ᵐ θ ∂μ, ∀
    (u : ControlLp T k q), ∀ t ∈ Icc 0 T, ‖pointwiseTraj T F x₀ u θ t‖ ≤
    (‖x₀ θ‖ + C * controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u) :=
  hF.ae_goodFieldParam.mono fun _ hθ u _ ht ↦ norm_pointwiseTraj_le hT x₀ hθ hq u ht
/-- Subinterval increment bound on $x_u^\theta$ for $0 \le s \le t \le T$. -/
theorem norm_pointwiseTraj_sub_le (hT : 0 ≤ T) (x₀ : Θ → StateVec n)
    (hθ : GoodFieldParam F L C θ) (hq : 1 < q) (u : ControlLp T k q) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) : ‖pointwiseTraj T F x₀ u θ t - pointwiseTraj T F x₀ u θ s‖ ≤
    (max C 0 + max L 0 * ((‖x₀ θ‖ + max C 0 * controlCoordL1 T u) * Real.exp (max L 0 *
    controlCoordL1 T u))) * ∫ r in Icc s t, ∑ i : Fin k, |u r i| := by
  have hθ' : GoodFieldParam F (max L 0) (max C 0) θ := ⟨fun i x₁ x₂ ↦ (hθ.1 i x₁ x₂).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)),
    fun i ↦ (hθ.2 i).trans (le_max_left C 0)⟩
  set M := (‖x₀ θ‖ + max C 0 * controlCoordL1 T u) * Real.exp (max L 0 * controlCoordL1 T u)
  have hint := (isCaratheodoryLipschitzOn_pointwiseRHS hT hθ (integrableOn_control hq u)
    ).integrableOn_comp (continuousOn_pointwiseTraj hT x₀ hθ hq u)
  have hdiff : pointwiseTraj T F x₀ u θ t - pointwiseTraj T F x₀ u θ s =
      ∫ r in s..t, pointwiseRHS F u θ r (pointwiseTraj T F x₀ u θ r) := by
    rw [pointwiseTraj_eq_add_intervalIntegral hT x₀ hθ hq u t ⟨hs.trans hst, ht⟩,
      pointwiseTraj_eq_add_intervalIntegral hT x₀ hθ hq u s ⟨hs, hst.trans ht⟩,
      ← intervalIntegral.integral_add_adjacent_intervals (iiIcc hint le_rfl hs (hst.trans ht))
        (iiIcc hint hs hst ht)]; abel
  have hM0 : 0 ≤ M := by have _ := controlCoordL1_nonneg T u; positivity
  refine (hdiff ▸ ((intervalIntegral.norm_integral_le_of_norm_le hst
    (Eventually.of_forall fun r hr ↦ norm_sum_smul_le _ _ _ fun i _ ↦ (hθ'.norm_le i _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (norm_pointwiseTraj_le hT x₀ hθ' hq u
        ⟨hs.trans hr.1.le, hr.2.trans ht⟩) (le_max_right L 0)) _))
    (iiIcc ((integrableOn_control_coord hq u).const_mul (max C 0 + max L 0 * M)) hs hst ht)
    ).trans_eq (intervalIntegral.integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
    ((intervalIntegral.integral_of_le hst).trans_le <| setIntegral_mono_set
      ((integrableOn_control_coord hq u).mono_set (Icc_subset_Icc hs ht))
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Eventually.of_forall Ioc_subset_Icc_self)) (by positivity)))
/-- Repaired quantitative $L^1$ control-perturbation bound (`\label{lem:lipsch_traj}`). -/
theorem norm_pointwiseTraj_add_sub_le (hT : 0 ≤ T) (x₀ : Θ → StateVec n) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hq : 1 < q) (u v : ControlLp T k q) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ‖pointwiseTraj T F x₀ (u + v : ControlLp T k q) θ t - pointwiseTraj T F
    x₀ u θ t‖ ≤ (C + L * (‖x₀ θ‖ + C * controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u))
    * Real.exp (L * (controlCoordL1 T u + controlCoordL1 T v)) * controlCoordL1 T v := by
  by_cases hk : k = 0
  · subst hk; rw [pointwiseTraj_k0 hT hθ hq _ ht, pointwiseTraj_k0 hT hθ hq _ ht]
    simp [controlCoordL1_apply]
  let pt := pointwiseTraj T F x₀ u θ; have hC0 : 0 ≤ C := (norm_nonneg _).trans (hθ.2 ⟨0, by omega⟩)
  let w : ControlLp T k q := u + v
  have hw_ae : (w : ℝ → ControlVec k) =ᵐ[timeMeasure T] u + v := Lp.coeFn_add u v
  have hf_w := isCaratheodoryLipschitzOn_pointwiseRHS hT hθ (integrableOn_control hq w)
  have hf_u := isCaratheodoryLipschitzOn_pointwiseRHS hT hθ (integrableOn_control hq u)
  have hcont_u := continuousOn_pointwiseTraj hT x₀ hθ hq u
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf_w
    (continuousOn_pointwiseTraj hT x₀ hθ hq w) hcont_u (hf_u.integrableOn_comp hcont_u)
    (fun r hr ↦ (pointwiseTraj_zero T F x₀ w θ).symm ▸ pointwiseTraj_eq_add_intervalIntegral hT
      x₀ hθ hq w r hr) (fun r hr ↦ (pointwiseTraj_zero T F x₀ u θ).symm ▸
        pointwiseTraj_eq_add_intervalIntegral hT x₀ hθ hq u r hr) t ht
  simp only [pointwiseTraj_zero, sub_self, norm_zero, zero_add, max_eq_left hL] at hbound
  set K_u := C + L * (‖x₀ θ‖ + C * controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u)
  have hKu0 : 0 ≤ K_u := by have _ := controlCoordL1_nonneg T u; positivity
  have hsum_u := integrableOn_control_coord hq u; have hsum_v := integrableOn_control_coord hq v
  have hae_pt : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖pointwiseRHS F w θ s (pt s) - pointwiseRHS F u θ
      s (pt s)‖ ≤ K_u * ∑ i : Fin k, |v s i| := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hw_ae,
      ae_restrict_mem measurableSet_Icc] with s hsw hst
    have hsub : pointwiseRHS F w θ s (pt s) - pointwiseRHS F u θ s (pt s) =
        ∑ i : Fin k, v s i • F i (pt s) θ := by
      simp only [pointwiseRHS_apply, ← Finset.sum_sub_distrib, ← sub_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; have := congrArg (fun z : ControlVec k ↦ z i) hsw
      simp only [Pi.add_apply, PiLp.add_apply] at this; rw [show w s i - u s i = v s i by linarith]
    exact hsub ▸ norm_sum_smul_le _ _ _ fun i _ ↦ (hθ.norm_le i _).trans (add_le_add_right
      ((mul_le_mul_of_nonneg_left (norm_pointwiseTraj_le hT x₀ hθ hq u (Icc_subset_Icc_right ht.2
        hst)) hL).trans_eq (mul_assoc L _ _).symm) _)
  have hdiff_le := ((intervalIntegral.integral_mono_ae_restrict ht.1 (iiIcc
    ((hf_w.integrableOn_comp hcont_u).sub (hf_u.integrableOn_comp hcont_u)).norm le_rfl ht.1 ht.2)
    (iiIcc (hsum_v.const_mul K_u) le_rfl ht.1 ht.2) hae_pt).trans_eq
    (intervalIntegral.integral_const_mul _ _)).trans
    (mul_le_mul_of_nonneg_left (ii_coord_le hq v ht) hKu0)
  have hw_coord : controlCoordL1 T w ≤ controlCoordL1 T u + controlCoordL1 T v := by
    rw [controlCoordL1_apply, controlCoordL1_apply, controlCoordL1_apply,
      ← integral_add hsum_u hsum_v]
    refine integral_mono_ae (integrableOn_control_coord hq w) (hsum_u.add hsum_v)
      (hw_ae.mono fun s hsw ↦ (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq Finset.sum_add_distrib)
    have := congrArg (fun z : ControlVec k ↦ z i) hsw
    simp only [Pi.add_apply, PiLp.add_apply] at this; rw [this]; exact abs_add_le _ _
  have hk_le : (∫ s in (0 : ℝ)..t, L * ∑ i : Fin k, |w s i|) ≤ L * (controlCoordL1 T u +
      controlCoordL1 T v) := (intervalIntegral.integral_const_mul L _).symm ▸
    mul_le_mul_of_nonneg_left ((ii_coord_le hq w ht).trans hw_coord) hL
  exact (hbound.trans (mul_le_mul hdiff_le (Real.exp_le_exp.mpr hk_le) (Real.exp_nonneg _)
    (mul_nonneg hKu0 (controlCoordL1_nonneg T v)))).trans_eq (by ring)
/-- Simplified exponential upper bound for the repaired $L^1$ perturbation estimate
(`\label{lem:lipsch_traj}`). -/
theorem norm_pointwiseTraj_add_sub_le' (hT : 0 ≤ T) (x₀ : Θ → StateVec n) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hq : 1 < q) (u v : ControlLp T k q) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ‖pointwiseTraj T F x₀ (u + v : ControlLp T k q) θ t - pointwiseTraj T F
    x₀ u θ t‖ ≤ (C + L * (‖x₀ θ‖ + C * controlCoordL1 T u)) * Real.exp
    (2 * L * controlCoordL1 T u + L * controlCoordL1 T v) * controlCoordL1 T v := by
  by_cases hk : k = 0; · subst hk; simpa [controlCoordL1_apply] using
    norm_pointwiseTraj_add_sub_le hT x₀ hL hθ hq u v ht
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hθ.2 ⟨0, Nat.pos_of_ne_zero hk⟩)
  set U := controlCoordL1 T u; set V := controlCoordL1 T v
  have hU0 := controlCoordL1_nonneg T u; have hV0 := controlCoordL1_nonneg T v
  have hC_exp := le_mul_of_one_le_right hC0 (Real.one_le_exp (mul_nonneg hL hU0))
  refine (norm_pointwiseTraj_add_sub_le hT x₀ hL hθ hq u v ht).trans <| (by gcongr; linarith :
    (C + L * (‖x₀ θ‖ + C * U) * Real.exp (L * U)) * Real.exp (L * (U + V)) * V ≤
      ((C + L * (‖x₀ θ‖ + C * U)) * Real.exp (L * U)) * Real.exp (L * (U + V)) * V).trans_eq
    (by rw [mul_assoc _ (Real.exp (L * U)), ← Real.exp_add]; ring_nf)
theorem ae_norm_pointwiseTraj_add_sub_le (hT : 0 ≤ T) [MeasurableSpace Θ] {μ : Measure Θ}
    (x₀ : Θ → StateVec n) (hF : FieldAssumptionsWith F μ L C) (hq : 1 < q) : ∀ᵐ θ ∂μ, ∀
    (u v : ControlLp T k q), ∀ t ∈ Icc 0 T, ‖pointwiseTraj T F x₀ (u + v : ControlLp T k q) θ t
    - pointwiseTraj T F x₀ u θ t‖ ≤
    (C + L * (‖x₀ θ‖ + C * controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u)) * Real.exp
    (L * (controlCoordL1 T u + controlCoordL1 T v)) * controlCoordL1 T v :=
  hF.ae_goodFieldParam.mono fun _ hθ u v _ ht ↦
    norm_pointwiseTraj_add_sub_le hT x₀ (fieldAssumptionsWith_iff.mp hF).1.le hθ hq u v ht
end PointwiseProps
end PointwiseTrajectories
/-! ### 5. Measurability, Banach-Space Ensemble Trajectories, and Pointwise Identification -/
private def gGrid (r : ℝ) (N j : ℕ) : ℝ := (j : ℝ) / ((N : ℝ) + 1) * r
private def idxGrid (r : ℝ) (N : ℕ) (s : ℝ) : ℕ := min N ⌊((N : ℝ) + 1) * s / r⌋₊
private lemma gGrid_mem_Icc {r : ℝ} (hr : 0 ≤ r) (N : ℕ) {j : ℕ} (hj : j ≤ N) :
    gGrid r N j ∈ Icc 0 r := ⟨by dsimp [gGrid]; positivity, by
  dsimp [gGrid]; nlinarith [show (j : ℝ) / ((N : ℝ) + 1) ≤ 1 from
    (div_le_one (by positivity)).mpr (by exact_mod_cast hj.trans (Nat.le_succ N))]⟩
private lemma norm_pGrid_sub_le {r : ℝ} (hr : 0 < r) (N : ℕ) {s : ℝ} (hs : s ∈ Icc 0 r) :
    ‖gGrid r N (idxGrid r N s) - s‖ ≤ r / ((N : ℝ) + 1) := by
  set u := ((N : ℝ) + 1) * s / r; have hu0 : 0 ≤ u := by positivity [hs.1]
  have hbnd : u - 1 ≤ (idxGrid r N s : ℝ) ∧ (idxGrid r N s : ℝ) ≤ u := by
    by_cases hfl : ⌊u⌋₊ ≤ N
    · rw [show idxGrid r N s = ⌊u⌋₊ from min_eq_right hfl]
      exact ⟨by linarith [Nat.lt_floor_add_one u], Nat.floor_le hu0⟩
    · have hfl' : (N : ℝ) + 1 ≤ ⌊u⌋₊ := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hfl)
      rw [show idxGrid r N s = N from min_eq_left (Nat.le_of_succ_le (not_le.mp hfl))]
      have hu1 : u ≤ (N : ℝ) + 1 := (div_le_iff₀ hr).mpr (by nlinarith [hs.2])
      exact ⟨by linarith, by linarith [hfl'.trans (Nat.floor_le hu0)]⟩
  have hdiff : gGrid r N (idxGrid r N s) - s = ((idxGrid r N s : ℝ) - u) * (r / ((N : ℝ) + 1)) := by
    have hpos1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [gGrid, u]; field_simp [hr.ne', hpos1]
  rw [Real.norm_eq_abs, abs_le, hdiff]
  exact ⟨by nlinarith [hbnd.1, show 0 ≤ r / ((N : ℝ) + 1) by positivity],
    by nlinarith [hbnd.2, show 0 ≤ r / ((N : ℝ) + 1) by positivity]⟩
private lemma sum_indicator_idxGrid {E : Type*} [AddCommMonoid E] [Module ℝ E] (r : ℝ) (N : ℕ)
    (w : ℝ → ℝ) (V : ℕ → E) (s : ℝ) : (∑ j ∈ Finset.range (N + 1), ({τ | idxGrid r N τ =
    j}.indicator w s) • V j) = w s • V (idxGrid r N s) :=
  (Finset.sum_eq_single (idxGrid r N s) (fun _ _ hj ↦ by simp [Ne.symm hj])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))) h)).trans (by simp)
private lemma tendsto_sum_grid_intervalIntegral {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] {r : ℝ} (hr0 : 0 < r) {w : ℝ → ℝ} (hw : IntegrableOn w
    (Icc 0 r) volume) {G : ℝ → E'} (hG : ContinuousOn G (Icc 0 r)) : Tendsto (fun N ↦ ∑ j ∈
    Finset.range (N + 1), (∫ s in (0 : ℝ)..r, {τ | idxGrid r N τ = j}.indicator w s) • G (gGrid r
    N j)) atTop (𝓝 (∫ s in (0 : ℝ)..r, w s • G s)) := by
  have hm_idx (N : ℕ) : Measurable (idxGrid r N) := measurable_const.min
    (Nat.measurable_floor.comp ((measurable_id.const_mul _).div_const r))
  have hsmul (N j : ℕ) : IntervalIntegrable (fun s ↦ ({τ | idxGrid r N τ = j}.indicator w s) • G
      (gGrid r N j)) volume 0 r := (intervalIntegrable_iff_integrableOn_Icc_of_le hr0.le).mpr
    ((hw.indicator (hm_idx N (measurableSet_singleton j))).smul_const _)
  let U := max (∫ s in Icc 0 r, |w s|) 1; have hU_pos : 0 < U := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hG) (ε / (2 * U)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (r / δ); refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hstep_le : r / ((N : ℝ) + 1) < δ := (div_lt_iff₀ (by positivity)).mpr <| by
    nlinarith [(div_lt_iff₀ hδ).mp hN₀,
      show (N₀ : ℝ) < (N : ℝ) + 1 from by exact_mod_cast Nat.lt_succ_of_le hN]
  have hi1 : IntervalIntegrable (fun s ↦ w s • G (gGrid r N (idxGrid r N s))) volume 0 r :=
    (IntervalIntegrable.sum (Finset.range (N + 1)) fun j _ ↦ hsmul N j).congr fun s _ ↦
      (Finset.sum_apply ..).trans (sum_indicator_idxGrid r N w (fun j ↦ G (gGrid r N j)) s)
  have hstep_eq : (∑ j ∈ Finset.range (N + 1), (∫ s in (0 : ℝ)..r, {τ | idxGrid r N τ =
      j}.indicator w s) • G (gGrid r N j)) = ∫ s in (0 : ℝ)..r, w s • G (gGrid r N (idxGrid r N s))
      := (Finset.sum_congr rfl fun _ _ ↦ (intervalIntegral.integral_smul_const _ _).symm).trans
    ((intervalIntegral.integral_finsetSum (s := Finset.range (N + 1)) fun j _ ↦ hsmul N j
      ).symm.trans (intervalIntegral.integral_congr fun s _ ↦ sum_indicator_idxGrid ..))
  rw [hstep_eq, dist_eq_norm, ← intervalIntegral.integral_sub hi1 (iiSmul hr0.le hw hG)]
  have hpt : ∀ᵐ s, s ∈ Ioc 0 r → ‖w s • G (gGrid r N (idxGrid r N s)) - w s • G s‖ ≤ |w s| * (ε /
      (2 * U)) := Eventually.of_forall fun s hs ↦ by
    have hsr := Ioc_subset_Icc_self hs; rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hunif _ (gGrid_mem_Icc hr0.le N (min_le_left _ _)) s hsr
      (by rw [dist_eq_norm]; exact (norm_pGrid_sub_le hr0 N hsr).trans_lt hstep_le)).le
      (abs_nonneg _)
  have hbound := ((intervalIntegral.norm_integral_le_of_norm_le hr0.le hpt (iiIcc (hw.norm.mul_const
    (ε / (2 * U))) le_rfl hr0.le le_rfl)).trans_eq (intervalIntegral.integral_mul_const _ _)
    ).trans_eq (by rw [intervalIntegral.integral_of_le hr0.le])
  have hle_int : (∫ s in Ioc 0 r, |w s|) ≤ U := (setIntegral_mono_set hw.norm
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall Ioc_subset_Icc_self)).trans
    (le_max_left _ _)
  exact (hbound.trans (mul_le_mul_of_nonneg_right hle_int (by positivity))).trans_lt
    (by rw [show U * (ε / (2 * U)) = ε / 2 by field_simp [hU_pos.ne']]; exact half_lt_self hε)
private lemma aestronglyMeasurable_field_comp {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {n : ℕ} {G : StateVec n → Θ → StateVec n} (hG : Measurable (Function.uncurry G))
    {X : Θ → StateVec n} (hX : AEStronglyMeasurable X μ) : AEStronglyMeasurable
    (fun θ ↦ G (X θ) θ) μ := (hG.comp (hX.measurable_mk.prodMk measurable_id)
  ).aestronglyMeasurable.congr (hX.ae_eq_mk.mono fun θ h ↦ by
    change G (hX.mk X θ) θ = G (X θ) θ; rw [← h])
private lemma norm_toLp_le_of_ae_le {Θ E : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {f : Θ → E} {g : Θ → ℝ} (hf : MemLp f p μ) (hg : MemLp g p
    μ) (h : ∀ᵐ θ ∂μ, ‖f θ‖ ≤ g θ) : ‖hf.toLp f‖ ≤ ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]; exact ENNReal.toReal_mono hg.eLpNorm_ne_top <| eLpNorm_mono_ae
    hf.aestronglyMeasurable (h.mono fun θ hθ ↦ by rwa [Real.norm_of_nonneg ((norm_nonneg _).trans
      hθ)])
private lemma integral_mul_exp_two_mul_integral' {k_wt : ℝ → ℝ} {T r : ℝ} (hT : 0 ≤ T)
    (hk : IntegrableOn k_wt (Icc 0 T) volume) (hr : r ∈ Icc 0 T) : (∫ s in (0 : ℝ)..r, k_wt s *
    Real.exp (2 * ∫ τ in (0 : ℝ)..s, k_wt τ)) = (Real.exp (2 * ∫ τ in (0 : ℝ)..r, k_wt τ) - 1) / 2
    := by
  have hk_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hk
  let K (t : ℝ) := ∫ τ in (0 : ℝ)..t, k_wt τ
  have hΨ_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (2 * K t) / 2) 0 r :=
    (((hk_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).const_mul 2
      ).comp_of_contDiffAt (φ := fun t ↦ Real.exp t / 2)
        fun _ _ ↦ (Real.contDiff_exp.div_const 2).contDiffAt).mono
      (by rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hr.2)
  have hcongr : ∀ᵐ s, s ∈ uIoc 0 r → k_wt s * Real.exp (2 * K s) =
      deriv (fun t ↦ Real.exp (2 * K t) / 2) s := hk_i.ae_hasDerivAt_integral.mono fun s hs hsr ↦ by
    rw [uIoc_of_le hr.1] at hsr
    have hdK := hs (uIcc_of_le hT ▸ ⟨hsr.1.le, hsr.2.trans hr.2⟩) 0 left_mem_uIcc
    exact ((((hdK.const_mul 2).exp).div_const 2).congr_deriv (by ring)).deriv.symm
  rw [intervalIntegral.integral_congr_ae hcongr, hΨ_ac.integral_deriv_eq_sub]
  simp only [K, intervalIntegral.integral_same, mul_zero, Real.exp_zero]; ring
private lemma norm_toLpOrZero_sub_le_of_ae_mul {Θ E : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {f₁ f₂ : Θ → E} {dom : Θ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf₁ : MemLp f₁ p μ) (hf₂ : MemLp f₂ p μ) (hdom : MemLp dom p μ) (hae : ∀ᵐ θ ∂μ,
    ‖f₁ θ - f₂ θ‖ ≤ c * dom θ) : ‖toLpOrZero p μ f₁ - toLpOrZero p μ f₂‖ ≤ c * ‖hdom.toLp dom‖
    := by
  rw [toLpOrZero_of_memLp hf₁, toLpOrZero_of_memLp hf₂, ← MemLp.toLp_sub]
  refine (norm_toLp_le_of_ae_le (hf₁.sub hf₂) (hdom.const_mul c) hae).trans_eq ?_
  rw [show (hdom.const_mul c).toLp (fun θ ↦ c * dom θ) = c • hdom.toLp dom from by
    rw [← MemLp.toLp_const_smul]; rfl, norm_smul, Real.norm_of_nonneg hc]
private lemma ae_intervalIntegral_smul_eq {Θ E : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ}
    (hr0 : 0 < r) {w : ℝ → ℝ} (hw : IntegrableOn w (Icc 0 r) volume) {G : ℝ → Lp E p μ} (hG :
    ContinuousOn G (Icc 0 r)) {Fθ : Θ → ℝ → E} (hFθ : ∀ᵐ θ ∂μ, ContinuousOn (Fθ θ) (Icc 0 r))
    (hgrid : ∀ N, ∀ j ∈ Finset.range (N + 1), (G (gGrid r N j) : Θ → E) =ᵐ[μ] fun θ ↦ Fθ θ (gGrid
    r N j)) : ((∫ s in (0 : ℝ)..r, w s • G s : Lp E p μ) : Θ → E) =ᵐ[μ] fun θ ↦ ∫ s in (0 : ℝ)..r,
    w s • Fθ θ s := by
  let c (N j : ℕ) : ℝ := ∫ s in (0 : ℝ)..r, {τ | idxGrid r N τ = j}.indicator w s
  have hI (N : ℕ) : ((∑ j ∈ Finset.range (N + 1), c N j • G (gGrid r N j) : Lp E p μ) : Θ → E)
      =ᵐ[μ] fun θ ↦ ∑ j ∈ Finset.range (N + 1), c N j • Fθ θ (gGrid r N j) := by
    filter_upwards [MeasureTheory.Lp.coeFn_finsetSum (Finset.range (N + 1)) (fun j ↦ c N j • G
      (gGrid r N j)), (ae_ball_iff (Finset.countable_toSet _)).mpr fun j hj ↦ (Lp.coeFn_smul
        (c N j) (G (gGrid r N j))).trans ((hgrid N j hj).mono fun θ h ↦ by
          rw [Pi.smul_apply, h])] with θ hs hj
    rw [hs, Finset.sum_apply]; exact Finset.sum_congr rfl fun j hjm ↦ hj j hjm
  obtain ⟨ns, hns, haeB⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_sum_grid_intervalIntegral hr0 hw hG)).exists_seq_tendsto_ae
  filter_upwards [haeB, ae_all_iff.mpr hI, hFθ] with θ hxB hIθ hθ
  exact tendsto_nhds_unique hxB (((tendsto_sum_grid_intervalIntegral hr0 hw hθ).congr
    fun N ↦ (hIθ N).symm).comp hns.tendsto_atTop)
section MeasAndFinite
variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {n k : ℕ}
private lemma intervalIntegral_pointwiseRHS {Θ : Type*} {n k : ℕ}
    {F : Fin k → StateVec n → Θ → StateVec n} {L C : ℝ} {θ : Θ} (hθ : GoodFieldParam F L C θ)
    {T q r : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ T) (hq : 1 < q) (u : ControlLp T k q)
    {x : ℝ → StateVec n} (hx : ContinuousOn x (Icc 0 r)) : (∫ s in (0 : ℝ)..r, pointwiseRHS F u θ s
    (x s)) = ∑ i : Fin k, ∫ s in (0 : ℝ)..r, u s i • F i (x s) θ :=
  intervalIntegral.integral_finsetSum (s := Finset.univ) fun i _ ↦ iiSmul hr0
    ((intOn_coord (integrableOn_control hq u) i).mono_set (Icc_subset_Icc_right hrT))
    ((hθ.continuous i).comp_continuousOn hx)
/-- Evaluation $\theta \mapsto x_u^\theta(t)$ is $\mu$-a.e. strongly measurable on $[0, T]$. -/
theorem measurable_pointwiseTraj_eval {T : ℝ} (hT : 0 ≤ T)
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : AEStronglyMeasurable x₀ μ) {q : ℝ} (hq : 1 < q) (u : ControlLp T k q) {t : ℝ}
    (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun θ ↦ pointwiseTraj T F x₀ u θ t) μ := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩; have hgood_ae := hFLC.ae_goodFieldParam
  rcases fieldAssumptionsWith_iff.mp hFLC with ⟨hL, _, hF_meas, _, _⟩
  have hu := integrableOn_control hq u; let pic : ℕ → Θ → ℝ → StateVec n := Nat.rec
    (fun θ _ ↦ x₀ θ) fun _ prev θ r ↦ x₀ θ + ∫ s in (0 : ℝ)..r, pointwiseRHS F u θ s (prev θ s)
  have hcont (m : ℕ) {θ : Θ} (hθ : GoodFieldParam F L C θ) : ContinuousOn (pic m θ) (Icc 0 T) :=
    Nat.rec continuousOn_const (fun _ ih ↦ continuousOn_const.add <| uIcc_of_le hT ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸
        (isCaratheodoryLipschitzOn_pointwiseRHS hT hθ hu).integrableOn_comp ih)) m
  have hmeas (m : ℕ) : ∀ {r : ℝ}, r ∈ Icc 0 T → AEStronglyMeasurable (fun θ ↦ pic m θ r) μ := by
    induction m with | zero => exact fun _ ↦ hx₀ | succ m ih =>
      intro r hr; rcases hr.1.eq_or_lt with rfl | hr0; · simpa [pic] using hx₀
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ hx₀.add
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          Finset.aestronglyMeasurable_fun_sum (Finset.range (N + 1)) fun j hj ↦
            have h1 := gGrid_mem_Icc hr0.le N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
            (aestronglyMeasurable_field_comp (hF_meas i) (ih ⟨h1.1, h1.2.trans hr.2⟩)).const_smul
              (∫ s in (0 : ℝ)..r, {τ | idxGrid r N τ = j}.indicator (fun τ ↦ u τ i) s)))
        (hgood_ae.mono fun θ hθ ↦ ?_)
      have hc := (hcont m hθ).mono (Icc_subset_Icc_right hr.2)
      rw [show pic (m + 1) θ r = x₀ θ + ∑ i, ∫ s in (0 : ℝ)..r, u s i • F i (pic m θ s) θ from
        congrArg (x₀ θ + ·) (intervalIntegral_pointwiseRHS hθ hr0.le hr.2 hq u hc)]
      exact tendsto_const_nhds.add (_root_.tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_sum_grid_intervalIntegral hr0 ((intOn_coord hu i).mono_set
          (Icc_subset_Icc_right hr.2)) ((hθ.continuous i).comp_continuousOn hc))
  let k_wt (s : ℝ) := L * ∑ i : Fin k, |u s i|; let K (r : ℝ) := ∫ s in (0 : ℝ)..r, k_wt s
  have hk_int : IntegrableOn k_wt (Icc 0 T) volume := (integrableOn_control_coord hq u).const_mul L
  have hk_exp : IntegrableOn (fun s ↦ k_wt s * Real.exp (2 * K s)) (Icc 0 T) volume :=
    hk_int.smul_continuousOn (Real.continuous_exp.comp_continuousOn <| continuousOn_const.mul <|
      uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hk_int))
      isCompact_Icc
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ hmeas m ht)
    (hgood_ae.mono fun θ hθ ↦ ?_)
  let y := pointwiseTraj T F x₀ u θ; have hy_cont := continuousOn_pointwiseTraj hT x₀ hθ hq u
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.sub hy_cont).norm
  have hB0_nn : 0 ≤ B0 := (norm_nonneg _).trans (hB0 0 (left_mem_Icc.mpr hT))
  have hf := isCaratheodoryLipschitzOn_pointwiseRHS hT hθ hu
  have hbound_m (m : ℕ) : ∀ r ∈ Icc 0 T, ‖pic m θ r - y r‖ ≤ (1 / 2 : ℝ) ^ m * B0 *
      Real.exp (2 * K r) := by
    induction m with
    | zero =>
      intro r hr; rw [pow_zero, one_mul]
      have hK_nn : 0 ≤ K r := intervalIntegral.integral_nonneg hr.1 fun _ _ ↦
        mul_nonneg hL.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      exact (by simpa using hB0 r hr : ‖x₀ θ - y r‖ ≤ B0).trans
        (le_mul_of_one_le_right hB0_nn (Real.one_le_exp (by linarith)))
    | succ m ih =>
      intro r hr
      have hdiff : pic (m + 1) θ r - y r =
          ∫ s in (0 : ℝ)..r, pointwiseRHS F u θ s (pic m θ s) - pointwiseRHS F u θ s (y s) := by
        dsimp only [y]; rw [show pic (m + 1) θ r = x₀ θ + ∫ s in (0 : ℝ)..r, pointwiseRHS F u θ s
            (pic m θ s) from rfl, pointwiseTraj_eq_add_intervalIntegral hT x₀ hθ hq u r hr,
          add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (iiIcc (hf.integrableOn_comp
            (hcont m hθ)) le_rfl hr.1 hr.2) (iiIcc (hf.integrableOn_comp hy_cont) le_rfl hr.1 hr.2)]
      have hpt : ∀ᵐ s, s ∈ Ioc 0 r → ‖pointwiseRHS F u θ s (pic m θ s) -
          pointwiseRHS F u θ s (y s)‖ ≤ ((1 / 2 : ℝ) ^ m * B0) * (k_wt s * Real.exp (2 * K s)) :=
        (ae_restrict_iff' measurableSet_Icc).mp hf.ae_lipschitz |>.mono fun s hslip hs ↦ by
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
          have h1 := hslip hsT (pic m θ s) (y s); rw [max_eq_left hL.le] at h1
          exact (h1.trans (mul_le_mul_of_nonneg_left (ih s hsT) (mul_nonneg hL.le
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))).trans_eq (by ring)
      exact ((hdiff ▸ (intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt (iiIcc
        (hk_exp.const_mul _) le_rfl hr.1 hr.2)).trans_eq ((intervalIntegral.integral_const_mul _ _
        ).trans (congrArg _ (integral_mul_exp_two_mul_integral' hT hk_int hr)))).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
          (by positivity)) (by positivity))).trans_eq (by ring)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ hbound_m m t ht) <| by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const B0).mul_const (Real.exp (2 * K t))
/-- Banach-space ensemble vector field $\mathcal{F}_u$ (`\label{eq:def_field_Banach}`). -/
def ensembleField (μ : Measure Θ) (p₀ : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (u : ℝ → ControlVec k) (t : ℝ) (X : EnsembleLp Θ μ n p₀) : EnsembleLp Θ μ n p₀ :=
  ∑ i : Fin k, u t i • toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ F i (X θ) θ)
theorem ensembleField_def (μ : Measure Θ) (p₀ : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (u : ℝ → ControlVec k) (t : ℝ) (X : EnsembleLp Θ μ n p₀) : ensembleField μ p₀ F u t X = ∑ i
    : Fin k, u t i • toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ F i (X θ) θ) := by rfl
@[simp, grind =]
theorem ensembleField_apply (μ : Measure Θ) (p₀ : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (u : ℝ → ControlVec k) (t : ℝ) (X : EnsembleLp Θ μ n p₀) : ensembleField μ p₀ F u t X = ∑ i
    : Fin k, u t i • toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ F i (X θ) θ) := by rfl
theorem memLp_field_comp [IsFiniteMeasure μ] {p₀ : ℝ} {F : Fin k → StateVec n → Θ → StateVec n}
    {L C : ℝ} (hF : FieldAssumptionsWith F μ L C) (i : Fin k) (X : EnsembleLp Θ μ n p₀) : MemLp
    (fun θ ↦ F i (X θ) θ) (ENNReal.ofReal p₀) μ := ((memLp_const C).add
  ((Lp.memLp X).norm.const_mul L)).mono' (aestronglyMeasurable_field_comp
    ((fieldAssumptionsWith_iff.mp hF).2.2.1 i) (Lp.aestronglyMeasurable X))
  (hF.ae_goodFieldParam.mono fun θ hθ ↦ hθ.norm_le i (X θ))
private lemma norm_const_prob_le [IsProbabilityMeasure μ] {p₀ : ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖(memLp_const (μ := μ) (p := ENNReal.ofReal p₀) c).toLp (fun _ ↦ c)‖ ≤ c := by
  rw [Lp.norm_toLp]; have hb := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p₀) (μ := μ)
    (memLp_const (p := ENNReal.ofReal p₀) c).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hc])
  rw [measure_univ, ENNReal.one_rpow, one_mul] at hb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hc)
theorem norm_field_toLpOrZero_sub_le [IsFiniteMeasure μ] {p₀ : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]
    {F : Fin k → StateVec n → Θ → StateVec n} {L C : ℝ} (hF : FieldAssumptionsWith F μ L C)
    (i : Fin k) (X₁ X₂ : EnsembleLp Θ μ n p₀) : ‖toLpOrZero (ENNReal.ofReal p₀) μ
    (fun θ ↦ F i (X₁ θ) θ) - toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ F i (X₂ θ) θ)‖ ≤ L * ‖X₁
    - X₂‖ := by
  have hres := norm_toLpOrZero_sub_le_of_ae_mul (fieldAssumptionsWith_iff.mp hF).1.le
    (memLp_field_comp hF i X₁) (memLp_field_comp hF i X₂) (Lp.memLp (X₁ - X₂)).norm
    (by filter_upwards [hF.ae_goodFieldParam, Lp.coeFn_sub X₁ X₂] with θ hθ hsub
        simpa only [hsub, Pi.sub_apply] using hθ.1 i (X₁ θ) (X₂ θ))
  rwa [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable (X₁ - X₂)), ← Lp.norm_def] at hres
/-- State-Lipschitz bound on $\mathcal{F}_u(t, \cdot)$ (`main.tex:290`). -/
theorem norm_ensembleField_sub_le [IsFiniteMeasure μ] {p₀ : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]
    {F : Fin k → StateVec n → Θ → StateVec n} {L C : ℝ} (hF : FieldAssumptionsWith F μ L C)
    (u : ℝ → ControlVec k) (t : ℝ) (X₁ X₂ : EnsembleLp Θ μ n p₀) : ‖ensembleField μ p₀ F u t X₁
    - ensembleField μ p₀ F u t X₂‖ ≤ (L * Real.sqrt k * ‖u t‖) * ‖X₁ - X₂‖ := by
  have hL := (fieldAssumptionsWith_iff.mp hF).1.le
  simp only [ensembleField_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  exact ((norm_sum_smul_le Finset.univ (fun i ↦ u t i) _ fun i _ ↦
    norm_field_toLpOrZero_sub_le hF i X₁ X₂).trans (mul_le_mul_of_nonneg_left
      (sum_abs_controlVec_le_sqrt_mul_norm (u t)) (mul_nonneg hL (norm_nonneg _)))).trans_eq
    (by ring)
/-- Continuous Banach-space ensemble trajectory $X^u$ (`\label{prop:existence_ODE_Banach}`). -/
def ensembleTraj (T : ℝ) (μ : Measure Θ) (p₀ : ℝ) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) :
    C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₀) :=
  let X₀ := toLpOrZero (ENNReal.ofReal p₀) μ x₀; let _ := Classical.propDecidable
  if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (ensembleField μ p₀ F u) 0 T ℓ then
    ⟨fun t : Icc (0 : ℝ) T ↦ h.2.choose_spec.forwardSol X₀ t.1,
      (h.2.choose_spec.continuousOn_forwardSol X₀).comp_continuous continuous_subtype_val
        Subtype.prop⟩ else ContinuousMap.const _ X₀
theorem ensembleTraj_def (T : ℝ) (μ : Measure Θ) (p₀ : ℝ) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) :
    ensembleTraj T μ p₀ F x₀ u = (let X₀ := toLpOrZero (ENNReal.ofReal p₀) μ x₀
      let _ := Classical.propDecidable
      if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (ensembleField μ p₀ F u) 0 T ℓ then
        ⟨fun t : Icc (0 : ℝ) T ↦ h.2.choose_spec.forwardSol X₀ t.1,
          (h.2.choose_spec.continuousOn_forwardSol X₀).comp_continuous continuous_subtype_val
            Subtype.prop⟩ else ContinuousMap.const _ X₀) := by rfl
theorem ensembleTraj_apply_eq_forwardSol {T p₀ : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]
    {F : Fin k → StateVec n → Θ → StateVec n} {x₀ : Θ → StateVec n} {u : ℝ → ControlVec k}
    {ℓ : ℝ → ℝ} (hf : ODE.IsCaratheodoryLipschitzOn (ensembleField μ p₀ F u) 0 T ℓ)
    (t : Icc (0 : ℝ) T) : ensembleTraj T μ p₀ F x₀ u t = hf.forwardSol
    (toLpOrZero (ENNReal.ofReal p₀) μ x₀) t.1 := by
  let _ := Classical.propDecidable; let X₀ := toLpOrZero (ENNReal.ofReal p₀) μ x₀
  have hex : 0 ≤ T ∧ ∃ ℓ', ODE.IsCaratheodoryLipschitzOn (ensembleField μ p₀ F u) 0 T ℓ' :=
    ⟨hf.le, ℓ, hf⟩
  rw [ensembleTraj_def]; dsimp only; rw [dite_eq_left hex]
  exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral (hex.2.choose_spec.continuousOn_forwardSol X₀)
    (hex.2.choose_spec.forwardSol_eq_add_intervalIntegral X₀) t.2
@[simp, grind =]
theorem ensembleTraj_zero {T : ℝ} (hT : 0 ≤ T) (μ : Measure Θ) (p₀ : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p₀)] (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) : ensembleTraj T μ p₀ F x₀ u
    ⟨0, left_mem_Icc.mpr hT⟩ = toLpOrZero (ENNReal.ofReal p₀) μ x₀ := by
  let _ := Classical.propDecidable; rw [ensembleTraj_def]; dsimp only
  by_cases h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn (ensembleField μ p₀ F u) 0 T ℓ
  · rw [dite_eq_left h]; exact h.2.choose_spec.forwardSol_initial _
  · rw [dite_eq_right h]; rfl
/-- Bochner-Sobolev $W^{1,q}((0, T), L^{p_0}_\mu(\Theta, \mathbb{R}^n))$ ensemble trajectory. -/
def ensembleTrajW1q (T q : ℝ) (μ : Measure Θ) (p₀ : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ControlLp T k q) : BochnerW1q T q (EnsembleLp Θ μ n p₀) :=
  let _ := Classical.propDecidable
  if h : 0 < T ∧ 1 < q ∧ IsLqLipschitz T q (ensembleField μ p₀ F u) then
    (existsUnique_bochnerW1q_ode h.1 h.2.1 h.2.2 (toLpOrZero (ENNReal.ofReal p₀) μ x₀)).2.choose
  else 0
theorem ensembleTrajW1q_def (T q : ℝ) (μ : Measure Θ) (p₀ : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ControlLp T k q) : ensembleTrajW1q T q μ p₀ F x₀ u = (let _ :=
    Classical.propDecidable
      if h : 0 < T ∧ 1 < q ∧ IsLqLipschitz T q (ensembleField μ p₀ F u) then
        (existsUnique_bochnerW1q_ode h.1 h.2.1 h.2.2
          (toLpOrZero (ENNReal.ofReal p₀) μ x₀)).2.choose else 0) := by rfl
end MeasAndFinite
section ProbMeasureSection
variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ] {n k : ℕ}
/-- Sublinear $L^{p_0}_\mu$ growth estimate (`main.tex:300`). -/
theorem norm_field_toLpOrZero_le {p₀ : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]
    {F : Fin k → StateVec n → Θ → StateVec n} {L C : ℝ} (hF : FieldAssumptionsWith F μ L C)
    (i : Fin k) (X : EnsembleLp Θ μ n p₀) : ‖toLpOrZero (ENNReal.ofReal p₀) μ
    (fun θ ↦ F i (X θ) θ)‖ ≤ C + L * ‖X‖ := by
  rcases fieldAssumptionsWith_iff.mp hF with ⟨hL, hC, _, _, _⟩
  have hg_mem : MemLp (fun θ ↦ C + L * ‖X θ‖) (ENNReal.ofReal p₀) μ :=
    (memLp_const C).add ((Lp.memLp X).norm.const_mul L)
  rw [toLpOrZero_of_memLp (memLp_field_comp hF i X)]
  refine (norm_toLp_le_of_ae_le _ hg_mem (hF.ae_goodFieldParam.mono fun _ hθ ↦
    hθ.norm_le i _)).trans ?_
  rw [show hg_mem.toLp (fun θ ↦ C + L * ‖X θ‖) =
    (memLp_const C).toLp (fun _ ↦ C) + L • ((Lp.memLp X).norm).toLp (fun θ ↦ ‖X θ‖) from by
      rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]; rfl]
  refine (norm_add_le _ _).trans (add_le_add (norm_const_prob_le (μ := μ) (p₀ := p₀) hC.le) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL, Lp.norm_toLp,
    eLpNorm_norm _ (Lp.aestronglyMeasurable X), ← Lp.norm_def]
/-- Sublinear growth bound on $\mathcal{F}_u(t, X)$ (`main.tex:305`). -/
theorem norm_ensembleField_le {p₀ : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]
    {F : Fin k → StateVec n → Θ → StateVec n} {L C : ℝ} (hF : FieldAssumptionsWith F μ L C)
    (u : ℝ → ControlVec k) (t : ℝ) (X : EnsembleLp Θ μ n p₀) : ‖ensembleField μ p₀ F u t X‖ ≤
    (C + L * ‖X‖) * (Real.sqrt k * ‖u t‖) := by
  rcases fieldAssumptionsWith_iff.mp hF with ⟨hL, hC, _, _, _⟩; rw [ensembleField_apply]
  exact (norm_sum_smul_le Finset.univ (fun i ↦ u t i) _ fun i _ ↦
    norm_field_toLpOrZero_le hF i X).trans (mul_le_mul_of_nonneg_left
      (sum_abs_controlVec_le_sqrt_mul_norm (u t)) (by positivity))
/-- $L^q$-Carathéodory property of the Banach-space ensemble vector field $\mathcal{F}_u$. -/
theorem isLqCaratheodory_ensembleField {T q p₀ : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ) (u : ControlLp T k q)
    : IsLqCaratheodory T q (ensembleField μ p₀ F u) := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  have hL := (fieldAssumptionsWith_iff.mp hFLC).1; have hC := (fieldAssumptionsWith_iff.mp hFLC).2.1
  refine isLqCaratheodory_iff.mpr ⟨Eventually.of_forall fun t ↦ (LipschitzWith.of_dist_le_mul
    (K := Real.toNNReal (L * Real.sqrt k * ‖u t‖)) fun X₁ X₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact norm_ensembleField_sub_le hFLC u t X₁ X₂).continuous,
    fun X ↦ Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((PiLp.proj 2 (fun _ : Fin k ↦ ℝ) i : ControlVec k →L[ℝ] ℝ
        ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).smul_const _,
    fun c _ ↦ ⟨fun t ↦ (C + L * c) * (Real.sqrt k * ‖u t‖), Eventually.of_forall fun _ ↦ by
      positivity, ((Lp.memLp u).norm.const_mul (Real.sqrt k)).const_mul (C + L * c), fun X hX ↦
        Eventually.of_forall fun t ↦ (norm_ensembleField_le hFLC u t X).trans
          (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))⟩⟩
/-- $L^q$-Lipschitz property of $\mathcal{F}_u$ (`\label{prop:existence_ODE_Banach}`). -/
theorem isLqLipschitz_ensembleField {T q p₀ : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ) (u : ControlLp T k q)
    : IsLqLipschitz T q (ensembleField μ p₀ F u) := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  exact isLqLipschitz_iff.mpr ⟨isLqCaratheodory_ensembleField (fieldAssumptions_iff.mpr
      ⟨L, C, hFLC⟩) u, fun t ↦ L * Real.sqrt k * ‖u t‖, Eventually.of_forall fun _ ↦
      mul_nonneg (mul_nonneg (fieldAssumptionsWith_iff.mp hFLC).1.le (Real.sqrt_nonneg _))
        (norm_nonneg _), (Lp.memLp u).norm.const_mul (L * Real.sqrt k),
    Eventually.of_forall fun t X₁ X₂ ↦ norm_ensembleField_sub_le hFLC u t X₁ X₂⟩
theorem ensembleTraj_eq_add_intervalIntegral {T q p₀ : ℝ} (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal p₀)] {F : Fin k → StateVec n → Θ → StateVec n}
    (hF : FieldAssumptions F μ) (x₀ : Θ → StateVec n) (u : ControlLp T k q) (t : Icc (0 : ℝ) T)
    : ensembleTraj T μ p₀ F x₀ u t = toLpOrZero (ENNReal.ofReal p₀) μ x₀ + ∫ s in (0 : ℝ)..t.1,
    ensembleField μ p₀ F u s (extendZeroIcc T (ensembleTraj T μ p₀ F x₀ u) s) := by
  obtain ⟨_, _, hf⟩ := (isLqLipschitz_ensembleField (p₀ := p₀) hF u
    ).exists_isCaratheodoryLipschitzOn hT hq.le; rw [ensembleTraj_apply_eq_forwardSol hf t]
  refine (hf.forwardSol_eq_add_intervalIntegral _ t.1 t.2).trans
    (congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_))
  rw [uIcc_of_le t.2.1] at hs; rw [extendZeroIcc_of_mem _ ⟨hs.1, hs.2.trans t.2.2⟩,
    ensembleTraj_apply_eq_forwardSol hf ⟨s, hs.1, hs.2.trans t.2.2⟩]
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_ensembleTraj {T q p₀ : ℝ} (hT : 0 ≤ T)
    (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal p₀)] {F : Fin k → StateVec n → Θ → StateVec n}
    (hF : FieldAssumptions F μ) (x₀ : Θ → StateVec n) (u : ControlLp T k q) :
    AbsolutelyContinuousOnInterval (extendZeroIcc T (ensembleTraj T μ p₀ F x₀ u)) 0 T ∧ ∀ᵐ t
    ∂timeMeasure T, HasDerivAt (extendZeroIcc T (ensembleTraj T μ p₀ F x₀ u))
    (ensembleField μ p₀ F u t (extendZeroIcc T (ensembleTraj T μ p₀ F x₀ u) t)) t := by
  obtain ⟨_, _, hf⟩ := (isLqLipschitz_ensembleField (p₀ := p₀) hF u
    ).exists_isCaratheodoryLipschitzOn hT hq.le; let X := ensembleTraj T μ p₀ F x₀ u
  rw [ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (hf.integrableOn_comp (continuousOn_extendZeroIcc hT X))]
  intro t ht; rw [extendZeroIcc_of_mem X ht, extendZeroIcc_of_mem X (left_mem_Icc.mpr hT),
    ensembleTraj_zero hT]; exact ensembleTraj_eq_add_intervalIntegral hT hq hF x₀ u ⟨t, ht⟩
theorem ensembleTraj_unique {T q p₀ : ℝ} (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal p₀)] {F : Fin k → StateVec n → Θ → StateVec n}
    (hF : FieldAssumptions F μ) {x₀ : Θ → StateVec n} {u : ControlLp T k q}
    {Y : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₀)} (hY : ∀ t : Icc (0 : ℝ) T, Y t = toLpOrZero
    (ENNReal.ofReal p₀) μ x₀ + ∫ s in (0 : ℝ)..t.1, ensembleField μ p₀ F u s (extendZeroIcc T Y
    s)) : Y = ensembleTraj T μ p₀ F x₀ u := by
  obtain ⟨_, _, hf⟩ := (isLqLipschitz_ensembleField (p₀ := p₀) hF u
    ).exists_isCaratheodoryLipschitzOn hT hq.le; exact ContinuousMap.ext fun t ↦ by
    have h1 := hf.eqOn_forwardSol_of_eq_add_intervalIntegral (continuousOn_extendZeroIcc hT Y)
      (fun s hs ↦ by rw [extendZeroIcc_of_mem Y hs]; exact hY ⟨s, hs⟩) t.2
    rwa [extendZeroIcc_of_mem Y t.2, ← ensembleTraj_apply_eq_forwardSol hf t] at h1
theorem bochnerW1qPrev_and_deriv_ensembleTrajW1q {T q p₀ : ℝ} (hT : 0 < T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ) (x₀ : Θ → StateVec n)
    (u : ControlLp T k q) : ((bochnerW1qPrev (ensembleTrajW1q T q μ p₀ F x₀ u) : ℝ → EnsembleLp
    Θ μ n p₀) =ᵐ[volume.restrict (Ioo 0 T)] extendZeroIcc T (ensembleTraj T μ p₀ F x₀ u)) ∧
    ((bochnerW1qDeriv (ensembleTrajW1q T q μ p₀ F x₀ u) : ℝ → ℝ →L[ℝ] EnsembleLp Θ μ n p₀)
    =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (ensembleField μ p₀ F u t (extendZeroIcc T (ensembleTraj T μ p₀ F x₀ u) t))) := by
  let _ := Classical.propDecidable
  have hc : 0 < T ∧ 1 < q ∧ IsLqLipschitz T q (ensembleField μ p₀ F u) :=
    ⟨hT, hq, isLqLipschitz_ensembleField (p₀ := p₀) hF u⟩
  rw [ensembleTrajW1q_def]; dsimp only; rw [dite_eq_left hc]
  obtain ⟨y, hy0, hy_ac, _, hprev, hderiv⟩ :=
    (existsUnique_bochnerW1q_ode hc.1 hc.2.1 hc.2.2 _).2.choose_spec.1
  obtain rfl : y = ensembleTraj T μ p₀ F x₀ u := ensembleTraj_unique hT.le hq hF
    (eq_add_intervalIntegral_of_bochnerW1q hT.le hq.le hc.2.2 _ _ y hy0 hy_ac hprev hderiv)
  exact ⟨hprev, hderiv⟩
/-- Pointwise $\mu$-a.e. identification $X^u_t(\theta) = x_u^\theta(t)$ (`eq:pointwise_X`). -/
theorem coeFn_ensembleTraj_ae {T q p₀ : ℝ} (hT : 0 < T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal p₀)] {F : Fin k → StateVec n → Θ → StateVec n}
    (hF : FieldAssumptions F μ) {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    (u : ControlLp T k q) (t : Icc (0 : ℝ) T) : (ensembleTraj T μ p₀ F x₀ u t : Θ → StateVec n)
    =ᵐ[μ] fun θ ↦ pointwiseTraj T F x₀ u θ t.1 := by
  rcases initialDataAssumption_iff.mp hx₀ with ⟨_, hx₀_mem⟩
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩; have hgood_ae := hFLC.ae_goodFieldParam
  rcases fieldAssumptionsWith_iff.mp hFLC with ⟨hL, hC, _, _, _⟩
  let p := ENNReal.ofReal p₀; let U := controlCoordL1 T u; let pt := pointwiseTraj T F x₀ u
  let dom0 (θ : Θ) := (‖x₀ θ‖ + C * U) * Real.exp (L * U)
  have hdom0_mem : MemLp dom0 p μ := (hx₀_mem.norm.add (memLp_const (C * U))).mul_const _
  have hpt_mem {r : ℝ} (hr : r ∈ Icc 0 T) : MemLp (fun θ ↦ pt θ r) p μ := hdom0_mem.mono'
    (measurable_pointwiseTraj_eval hT.le hF hx₀_mem.aestronglyMeasurable hq u hr)
    (hgood_ae.mono fun _ hθ ↦ norm_pointwiseTraj_le hT.le x₀ hθ hq u hr)
  let X_fun (r : ℝ) := toLpOrZero p μ (fun θ ↦ pt θ r)
  have hcand_ae {r : ℝ} (hr : r ∈ Icc 0 T) : (X_fun r : Θ → StateVec n) =ᵐ[μ] fun θ ↦ pt θ r :=
    coeFn_toLpOrZero (hpt_mem hr)
  have hdom1_mem : MemLp (fun θ ↦ C + L * dom0 θ) p μ := (memLp_const C).add (hdom0_mem.const_mul L)
  let prim (r : ℝ) := ∫ s in (0 : ℝ)..r, ∑ i : Fin k, |u s i|
  have hsum_int := integrableOn_control_coord hq u
  let K_n := ‖hdom1_mem.toLp (fun θ ↦ C + L * dom0 θ)‖ + 1
  have hcand_cont : ContinuousOn X_fun (Icc 0 T) := by
    rw [Metric.continuousOn_iff]; intro r₁ hr₁ ε hε
    obtain ⟨δ, hδ, hprim_δ⟩ := Metric.continuousOn_iff.mp (uIcc_of_le hT.le ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT.le ▸ hsum_int))
      r₁ hr₁ (ε / K_n) (by positivity)
    refine ⟨δ, hδ, fun r₂ hr₂ hr_dist ↦ ?_⟩; rw [dist_eq_norm]
    have hdist {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : ‖X_fun b - X_fun a‖ ≤ K_n *
        |prim b - prim a| := by
      wlog hab : a ≤ b generalizing a b
      · rw [norm_sub_rev, abs_sub_comm]; exact this hb ha (le_of_not_ge hab)
      have hIcc : (∫ s in Icc a b, ∑ i : Fin k, |u s i|) = prim b - prim a := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (iiIcc hsum_int le_rfl ha.1 ha.2) (iiIcc hsum_int ha.1 hab hb.2)
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
        dsimp [prim]; linarith
      have hdI : 0 ≤ prim b - prim a := hIcc ▸ integral_nonneg fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [abs_of_nonneg hdI, mul_comm]
      refine (norm_toLpOrZero_sub_le_of_ae_mul hdI (hpt_mem hb) (hpt_mem ha) hdom1_mem
        (hgood_ae.mono fun θ hθ ↦ ?_)).trans (mul_le_mul_of_nonneg_left (lt_add_one _).le hdI)
      have hinc := norm_pointwiseTraj_sub_le hT.le x₀ hθ hq u ha.1 hab hb.2
      rw [max_eq_left hL.le, max_eq_left hC.le, hIcc] at hinc
      simpa only [dom0, U, mul_comm] using hinc
    exact (hdist hr₁ hr₂).trans_lt ((mul_lt_mul_of_pos_left (Real.dist_eq .. ▸
      hprim_δ r₂ hr₂ hr_dist) (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity)))
  let X_cand : C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₀) :=
    ⟨fun r ↦ X_fun r.1, hcand_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hcand_sol (r : Icc (0 : ℝ) T) : X_cand r = toLpOrZero p μ x₀ +
      ∫ s in (0 : ℝ)..r.1, ensembleField μ p₀ F u s (extendZeroIcc T X_cand s) := by
    rcases r.2.1.eq_or_lt with hr0 | hr0
    · obtain rfl : r = ⟨0, left_mem_Icc.mpr hT.le⟩ := Subtype.ext hr0.symm
      simp only [intervalIntegral.integral_same, add_zero]; refine Lp.ext ?_
      filter_upwards [hcand_ae (left_mem_Icc.mpr hT.le), coeFn_toLpOrZero hx₀_mem] with θ h1 h2
      change (X_fun 0 : Θ → StateVec n) θ = _; dsimp only [pt] at h1
      rw [h1, h2, pointwiseTraj_zero]
    · let G (i : Fin k) (s : ℝ) := toLpOrZero p μ (fun θ ↦ F i (X_fun s θ) θ)
      have hG_cont (i : Fin k) : ContinuousOn (G i) (Icc 0 r.1) :=
        ((LipschitzWith.of_dist_le_mul (K := Real.toNNReal L)
          (f := fun X : EnsembleLp Θ μ n p₀ ↦ toLpOrZero p μ (fun θ ↦ F i (X θ) θ)) fun X₁ X₂ ↦ by
            simpa only [dist_eq_norm, Real.coe_toNNReal _ hL.le] using
              norm_field_toLpOrZero_sub_le hFLC i X₁ X₂).continuous).comp_continuousOn
          (hcand_cont.mono (Icc_subset_Icc_right r.2.2))
      have hu := integrableOn_control hq u
      have hterm_ae (i : Fin k) : ((∫ s in (0 : ℝ)..r.1, u s i • G i s : EnsembleLp Θ μ n p₀) :
          Θ → StateVec n) =ᵐ[μ] fun θ ↦ ∫ s in (0 : ℝ)..r.1, u s i • F i (pt θ s) θ :=
        ae_intervalIntegral_smul_eq hr0 ((intOn_coord hu i).mono_set (Icc_subset_Icc_right r.2.2))
          (hG_cont i) (hgood_ae.mono fun θ hθ ↦ (hθ.continuous i).comp_continuousOn
            ((continuousOn_pointwiseTraj hT.le x₀ hθ hq u).mono (Icc_subset_Icc_right r.2.2)))
          fun N j hj ↦ by
            have hg_mem := gGrid_mem_Icc hr0.le N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
            filter_upwards [coeFn_toLpOrZero (memLp_field_comp hFLC i (X_fun (gGrid r.1 N j))),
              hcand_ae ⟨hg_mem.1, hg_mem.2.trans r.2.2⟩] with θ hg hX; dsimp only [G]; rw [hg, hX]
      rw [show (∫ s in (0 : ℝ)..r.1, ensembleField μ p₀ F u s (extendZeroIcc T X_cand s)) =
          ∑ i : Fin k, ∫ s in (0 : ℝ)..r.1, u s i • G i s from
        (intervalIntegral.integral_congr fun s hs ↦ (by
          rw [uIcc_of_le hr0.le] at hs
          rw [extendZeroIcc_of_mem X_cand ⟨hs.1, hs.2.trans r.2.2⟩, ensembleField_apply]; rfl)
          ).trans (intervalIntegral.integral_finsetSum (s := Finset.univ) fun i _ ↦ iiSmul hr0.le
            ((intOn_coord hu i).mono_set (Icc_subset_Icc_right r.2.2)) (hG_cont i))]
      refine Lp.ext ?_
      filter_upwards [hcand_ae r.2, Lp.coeFn_add (toLpOrZero p μ x₀) _, coeFn_toLpOrZero hx₀_mem,
        MeasureTheory.Lp.coeFn_finsetSum Finset.univ (fun i ↦ ∫ s in (0 : ℝ)..r.1, u s i • G i s),
        ae_all_iff.mpr hterm_ae, hgood_ae] with θ hX hadd hx0 hsum ht_ae hθ
      change (X_fun r.1 : Θ → StateVec n) θ = _
      rw [hX, hadd, Pi.add_apply, hx0, hsum, Finset.sum_apply]; simp_rw [ht_ae]
      rw [← intervalIntegral_pointwiseRHS hθ hr0.le r.2.2 hq u
        ((continuousOn_pointwiseTraj hT.le x₀ hθ hq u).mono (Icc_subset_Icc_right r.2.2))]
      exact pointwiseTraj_eq_add_intervalIntegral hT.le x₀ hθ hq u r.1 r.2
  rw [← ensembleTraj_unique hT.le hq hF hcand_sol]; exact hcand_ae t.2
/-- Continuous inclusion $L^{p_0}_\mu \hookrightarrow L^{p_1}_\mu$ ($1 \le p_1 \le p_0$). -/
def ensembleLpInclusion {p₀ p₁ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)] : EnsembleLp Θ μ n p₀ →L[ℝ]
    EnsembleLp Θ μ n p₁ :=
  have _ := hp₁; have hle := ENNReal.ofReal_le_ofReal hp₁₀
  let incl (X : EnsembleLp Θ μ n p₀) := ((Lp.memLp X).mono_exponent hle).toLp X
  LinearMap.mkContinuous {
    toFun := incl
    map_add' := fun X Y ↦ Lp.ext <| by
      filter_upwards [((Lp.memLp (X + Y)).mono_exponent hle).coeFn_toLp,
        ((Lp.memLp X).mono_exponent hle).coeFn_toLp, ((Lp.memLp Y).mono_exponent hle).coeFn_toLp,
        Lp.coeFn_add X Y, Lp.coeFn_add (incl X) (incl Y)] with θ hXY hX hY ha1 ha2
      rw [hXY, ha1, ha2, Pi.add_apply, Pi.add_apply, hX, hY]
    map_smul' := fun c X ↦ Lp.ext <| by
      filter_upwards [((Lp.memLp (c • X)).mono_exponent hle).coeFn_toLp,
        ((Lp.memLp X).mono_exponent hle).coeFn_toLp, Lp.coeFn_smul c X,
        Lp.coeFn_smul c (incl X)] with θ hcX hX hs1 hs2
      rw [hcX, hs1, RingHom.id_apply, hs2, Pi.smul_apply, Pi.smul_apply, hX] } 1 fun X ↦ by
    rw [one_mul]; change ‖incl X‖ ≤ ‖X‖; rw [Lp.norm_toLp]
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle (Lp.aestronglyMeasurable X)
    rw [measure_univ, ENNReal.one_rpow, mul_one] at hcmp
    exact (ENNReal.toReal_mono (Lp.memLp X).eLpNorm_ne_top hcmp).trans_eq (Lp.norm_def X).symm
theorem coeFn_ensembleLpInclusion {p₀ p₁ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)] (X : EnsembleLp Θ μ n p₀) :
    (ensembleLpInclusion hp₁ hp₁₀ X : Θ → StateVec n) =ᵐ[μ] X :=
  ((Lp.memLp X).mono_exponent (ENNReal.ofReal_le_ofReal hp₁₀)).coeFn_toLp
theorem norm_ensembleLpInclusion_le {p₀ p₁ : ℝ} (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)] : ‖ensembleLpInclusion (Θ :=
    Θ) (μ := μ) (n := n) hp₁ hp₁₀‖ ≤ 1 := by
  have _ := hp₁; rw [ensembleLpInclusion]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
end ProbMeasureSection
section ProbMeasureExplicit
variable {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}
/-- Ensemble trajectory in $C^0([0, T], L^{p_1}_\mu)$ ($1 \le p_1 \le p_0$). -/
def ensembleTrajLp1 (T : ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ] {p₀ p₁ : ℝ} (hp₁ : 1 ≤ p₁)
    (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) :
    C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁) :=
  ⟨fun t ↦ ensembleLpInclusion hp₁ hp₁₀ (ensembleTraj T μ p₀ F x₀ u t),
    (ensembleLpInclusion hp₁ hp₁₀).continuous.comp (ensembleTraj T μ p₀ F x₀ u).continuous⟩
theorem ensembleTrajLp1_def (T : ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ] {p₀ p₁ : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal p₀)]
    [Fact (1 ≤ ENNReal.ofReal p₁)] (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) : ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u = ⟨fun t
    ↦ ensembleLpInclusion hp₁ hp₁₀ (ensembleTraj T μ p₀ F x₀ u t), (ensembleLpInclusion hp₁
    hp₁₀).continuous.comp (ensembleTraj T μ p₀ F x₀ u).continuous⟩ := by rfl
@[simp, grind =]
theorem ensembleTrajLp1_apply (T : ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ] {p₀ p₁ : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k)
    (t : Icc (0 : ℝ) T) : ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u t = ensembleLpInclusion hp₁ hp₁₀
    (ensembleTraj T μ p₀ F x₀ u t) := by rfl
end ProbMeasureExplicit
section ProbMeasureSection2
variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ] {n k : ℕ}
theorem coeFn_ensembleTrajLp1_ae {T q p₀ p₁ : ℝ} (hT : 0 < T) (hq : 1 < q) (hp₁ : 1 ≤ p₁)
    (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) (u : ControlLp T k q) (t : Icc (0 : ℝ) T) :
    (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u t : Θ → StateVec n) =ᵐ[μ] fun θ ↦ pointwiseTraj T F x₀
    u θ t.1 := (coeFn_ensembleLpInclusion hp₁ hp₁₀ _).trans (coeFn_ensembleTraj_ae hT hq hF hx₀ u t)
end ProbMeasureSection2
/-! ### 6. Complete Continuity of Ensemble Trajectories (`\label{prop:unif_conv_map_X}`) -/
private def pointwiseTrajC {Θ : Type*} {n k : ℕ} {T q L C : ℝ} (hT : 0 ≤ T)
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hq : 1 < q) (u : ControlLp T k q) :
    C(Icc (0 : ℝ) T, StateVec n) := ⟨fun t ↦ pointwiseTraj T F x₀ u θ t.1,
  (continuousOn_pointwiseTraj hT x₀ hθ hq u).comp_continuous continuous_subtype_val Subtype.prop⟩
private lemma controlCoordL1_le_Umax {T q R : ℝ} {k : ℕ} (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] {u : ControlLp T k q} (hu : ‖u‖ ≤ R) : controlCoordL1 T u ≤
    Real.sqrt k * (T ^ (1 - 1 / q) * R) :=
  (controlCoordL1_le_sqrt_mul_controlBochnerL1 (integrableOn_control hq u)).trans
    (mul_le_mul_of_nonneg_left ((controlBochnerL1_le_rpow_mul_norm hT hq u).trans
      (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hT _))) (Real.sqrt_nonneg _))
private lemma weakTendsto_norm_bound {T q : ℝ} {k : ℕ} [Fact (1 ≤ ENNReal.ofReal q)]
    {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q} (hw : WeakTendsto uSeq uInf) :
    ∃ R, 0 ≤ R ∧ ‖uInf‖ ≤ R ∧ ∀ m, ‖uSeq m‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp
    (weakTendsto_iff.mp hw).isBounded_range_of_toWeakSpace
  exact ⟨max (max R₀ ‖uInf‖) 0, le_max_right _ _, (le_max_right _ _).trans (le_max_left _ _),
    fun m ↦ ((hR₀ _ (mem_range_self m)).trans (le_max_left _ _)).trans (le_max_left _ _)⟩
private lemma norm_pointwiseTraj_le_of_Umax {T q L C Umax : ℝ} {Θ : Type*} {n k : ℕ}
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ} (hT : 0 ≤ T)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hθ : GoodFieldParam F L C θ) (hq : 1 < q) {u : ControlLp T k q}
    (hu : controlCoordL1 T u ≤ Umax) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖pointwiseTraj T F x₀ u θ t‖ ≤
    (‖x₀ θ‖ + C * Umax) * Real.exp (L * Umax) :=
  have _ := (controlCoordL1_nonneg T u).trans hu
  (norm_pointwiseTraj_le hT x₀ hθ hq u ht).trans (by gcongr)
private lemma tendsto_subseq_integral_pointwiseRHS {T q L C Umax : ℝ} (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] {Θ : Type*} {n k : ℕ}
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ} (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) {vSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q}
    (hw : WeakTendsto vSeq uInf) (hL1 : ∀ m, controlCoordL1 T (vSeq m) ≤ Umax) (yLim : C(Icc
    (0 : ℝ) T, StateVec n)) (hconv : Tendsto (fun m ↦ pointwiseTrajC hT x₀ hθ hq (vSeq m)) atTop
    (𝓝 yLim)) {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin k) : Tendsto (fun m ↦ ∫ s in (0 : ℝ)..t,
    vSeq m s i • F i (pointwiseTraj T F x₀ (vSeq m) θ s) θ) atTop (𝓝 (∫ s in (0 : ℝ)..t,
    uInf s i • F i (IccExtend hT yLim s) θ)) := by
  let yExt := IccExtend hT yLim; let pt m := pointwiseTraj T F x₀ (vSeq m) θ
  have hFi_cont : ContinuousOn (fun s ↦ F i (yExt s) θ) (Icc 0 T) :=
    (hθ.continuous i).comp_continuousOn yLim.continuous.Icc_extend'.continuousOn
  have hUmax0 : 0 ≤ Umax := (controlCoordL1_nonneg T (vSeq 0)).trans (hL1 0)
  have hlim1 : Tendsto (fun m ↦ ∫ s in (0 : ℝ)..t, vSeq m s i • (F i (pt m s) θ - F i (yExt s)
      θ)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦
      ?_) (by simpa using ((tendsto_iff_dist_tendsto_zero.mp hconv).const_mul L).const_mul Umax)
    rw [sub_zero]; have hpt : ∀ᵐ s, s ∈ Ioc 0 t → ‖vSeq m s i • (F i (pt m s) θ - F i (yExt s)
        θ)‖ ≤ |vSeq m s i| * (L * dist (pointwiseTrajC hT x₀ hθ hq (vSeq m)) yLim) :=
      Eventually.of_forall fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩; rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((hθ.1 i _ _).trans (mul_le_mul_of_nonneg_left ?_ hL))
          (abs_nonneg _)
        simpa only [pointwiseTrajC, ContinuousMap.coe_mk, yExt, IccExtend_of_mem hT _ hsT,
          dist_eq_norm] using ContinuousMap.dist_apply_le_dist
          (f := pointwiseTrajC hT x₀ hθ hq (vSeq m)) (g := yLim) ⟨s, hsT⟩
    refine (((intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt (iiIcc
      ((intOn_coord (integrableOn_control hq _) i).norm.mul_const _) le_rfl ht.1 ht.2)).trans_eq
      (intervalIntegral.integral_mul_const _ _)).trans (mul_le_mul_of_nonneg_right
      ((ii_le_Icc (intOn_coord (integrableOn_control hq _) i).norm (fun _ ↦ norm_nonneg _) ht).trans
        (controlCoordL1_apply T (vSeq m) ▸ integral_mono (intOn_coord (integrableOn_control hq _)
          i).norm (integrableOn_control_coord hq _) fun s ↦ (Real.norm_eq_abs _).symm ▸
            Finset.single_le_sum (f := fun i' : Fin k ↦ |vSeq m s i'|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ i))) (mul_nonneg hL dist_nonneg))).trans
      (mul_le_mul_of_nonneg_right (hL1 m) (mul_nonneg hL dist_nonneg))
  simpa only [zero_add] using (hlim1.add (tendsto_integral_vec_smul_of_weakTendsto hq hw i
    hFi_cont ht)).congr fun m ↦ by
    have hui := (intOn_coord (integrableOn_control hq (vSeq m)) i).mono_set
      (Icc_subset_Icc_right ht.2)
    have h1 := iiSmul ht.1 hui (G := fun s ↦ F i (pt m s) θ)
      ((hθ.continuous i).comp_continuousOn ((continuousOn_pointwiseTraj hT x₀ hθ hq (vSeq m)
        ).mono (Icc_subset_Icc_right ht.2)))
    have h2 := iiSmul ht.1 hui (hFi_cont.mono (Icc_subset_Icc_right ht.2))
    simp_rw [smul_sub]; rw [intervalIntegral.integral_sub h1 h2, sub_add_cancel]
/-- Pathwise uniform convergence $x_{u_m}^\theta \to x_{u_\infty}^\theta$ on $[0, T]$. -/
theorem tendstoUniformlyOn_pointwiseTraj_of_weakTendsto {T q : ℝ} (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] {Θ : Type*} {n k : ℕ}
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {L C : ℝ} {θ : Θ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hθ : GoodFieldParam F L C θ) {uSeq : ℕ → ControlLp T k q}
    {uInf : ControlLp T k q} (hw : WeakTendsto uSeq uInf) : TendstoUniformlyOn
    (fun m ↦ pointwiseTraj T F x₀ (uSeq m) θ) (pointwiseTraj T F x₀ uInf θ) atTop (Icc 0 T) := by
  obtain ⟨R, _, _, hu_norm⟩ := weakTendsto_norm_bound hw
  have hexp_pos : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one (by linarith)]; exact hq
  let Umax := Real.sqrt k * (T ^ (1 - 1 / q) * R); have hUmax_nn : 0 ≤ Umax := by positivity
  have hu_L1 (m : ℕ) : controlCoordL1 T (uSeq m) ≤ Umax := controlCoordL1_le_Umax hT hq (hu_norm m)
  let M := (‖x₀ θ‖ + C * Umax) * Real.exp (L * Umax); have hM_nn : 0 ≤ M := by positivity
  let K_hold := (C + L * M) * (Real.sqrt k * R); let cmap := pointwiseTrajC hT x₀ hθ hq
  have hhold (s t : Icc (0 : ℝ) T) (m : ℕ) : dist (cmap (uSeq m) s) (cmap (uSeq m) t) ≤ K_hold *
      (dist s t) ^ (1 - 1 / q) := by
    wlog hst : s.1 ≤ t.1 generalizing s t
    · rw [dist_comm, dist_comm s t]; exact this t s (le_of_not_ge hst)
    have hinc := norm_pointwiseTraj_sub_le hT x₀ hθ hq (uSeq m) s.2.1 hst t.2.2
    rw [max_eq_left hL, max_eq_left hC] at hinc
    have _ := hu_L1 m; have _ := controlCoordL1_nonneg T (uSeq m)
    have hfac : C + L * ((‖x₀ θ‖ + C * controlCoordL1 T (uSeq m)) *
        Real.exp (L * controlCoordL1 T (uSeq m))) ≤ C + L * M := by dsimp [M]; gcongr
    have hint_cs : (∫ r in Icc s.1 t.1, ∑ i : Fin k, |uSeq m r i|) ≤ Real.sqrt k *
        ((t.1 - s.1) ^ (1 - 1 / q) * R) := ((integral_mono ((integrableOn_control_coord hq _
        ).mono_set (Icc_subset_Icc s.2.1 t.2.2)) (((integrableOn_control_norm hq _).mono_set
        (Icc_subset_Icc s.2.1 t.2.2)).const_mul _) fun r ↦ sum_abs_controlVec_le_sqrt_mul_norm
        (uSeq m r)).trans_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
      ((setIntegral_control_norm_le_rpow_mul_norm s.2.1 hst t.2.2 hq _).trans
        (mul_le_mul_of_nonneg_left (hu_norm m) (Real.rpow_nonneg (sub_nonneg.mpr hst) _)))
      (Real.sqrt_nonneg _))
    rw [dist_comm, dist_eq_norm, show dist s t = t.1 - s.1 from by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]]
    exact (hinc.trans (mul_le_mul hfac hint_cs (integral_nonneg fun _ ↦ Finset.sum_nonneg
      fun _ _ ↦ abs_nonneg _) (by positivity))).trans_eq (by dsimp [K_hold]; ring)
  have hcomp : IsCompact (closure (range fun m ↦ cmap (uSeq m))) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (Metric.equicontinuous_of_continuity_modulus (fun δ ↦ K_hold * δ ^ (1 - 1 / q)) (by
        simpa only [Real.zero_rpow hexp_pos.ne', mul_zero] using
          ((Real.continuous_rpow_const hexp_pos.le).const_mul K_hold).tendsto 0) _ hhold)
      fun t ↦ ⟨closedBall 0 M, isCompact_closedBall 0 M, fun m ↦ mem_closedBall_zero_iff.mpr
        (norm_pointwiseTraj_le_of_Umax x₀ hT hL hC hθ hq (hu_L1 m) t.2)⟩
  have htend_cmap : Tendsto (fun m ↦ cmap (uSeq m)) atTop (𝓝 (cmap uInf)) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨yLim, _, ms, hms_mono, hms_tend⟩ := hcomp.tendsto_subseq fun j ↦
      subset_closure (mem_range_self (ns j))
    refine ⟨ms, ?_⟩; have hw_sub : WeakTendsto (fun j ↦ uSeq (ns (ms j))) uInf :=
      weakTendsto_iff.mpr ((weakTendsto_iff.mp hw).comp (hns.comp hms_mono.tendsto_atTop))
    let yExt : ℝ → StateVec n := IccExtend hT yLim
    have hyExt_cont : ContinuousOn yExt (Icc 0 T) := yLim.continuous.Icc_extend'.continuousOn
    have hyExt_sol (t : ℝ) (ht : t ∈ Icc 0 T) : yExt t = x₀ θ + ∫ s in (0 : ℝ)..t, pointwiseRHS
        F uInf θ s (yExt s) := by
      have hLHS : Tendsto (fun j ↦ pointwiseTraj T F x₀ (uSeq (ns (ms j))) θ t) atTop (𝓝 (yExt t))
          := by simpa only [Function.comp_def, cmap, pointwiseTrajC, ContinuousMap.coe_mk, yExt,
        IccExtend_of_mem hT _ ht] using
        (ContinuousMap.tendsto_iff_tendstoUniformly.mp hms_tend).tendsto_at ⟨t, ht⟩
      have hRHS := (tendsto_const_nhds (x := x₀ θ)).add (_root_.tendsto_finsetSum Finset.univ
        fun i _ ↦ tendsto_subseq_integral_pointwiseRHS hT hq x₀ hL hθ hw_sub
          (fun j ↦ hu_L1 (ns (ms j))) yLim hms_tend ht i)
      rw [intervalIntegral_pointwiseRHS hθ ht.1 ht.2 hq uInf
        (hyExt_cont.mono (Icc_subset_Icc_right ht.2))]
      refine tendsto_nhds_unique hLHS (hRHS.congr fun j ↦ ?_)
      rw [← intervalIntegral_pointwiseRHS hθ ht.1 ht.2 hq _
        ((continuousOn_pointwiseTraj hT x₀ hθ hq _).mono (Icc_subset_Icc_right ht.2))]
      exact (pointwiseTraj_eq_add_intervalIntegral hT x₀ hθ hq _ t ht).symm
    have hy_eq : yLim = cmap uInf := ContinuousMap.ext fun t ↦ by
      simpa only [yExt, IccExtend_of_mem hT _ t.2, cmap, pointwiseTrajC, ContinuousMap.coe_mk]
        using eqOn_pointwiseTraj_of_eq_add_intervalIntegral hT hθ hq uInf hyExt_cont hyExt_sol t.2
    rwa [hy_eq] at hms_tend
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp htend_cmap) ε hε] with m hm t ht; rw [dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := cmap (uSeq m)) (g := cmap uInf) ⟨t, ht⟩).trans_lt hm
/-- Supremum-norm convergence $x_{u_m}^\theta \to x_{u_\infty}^\theta$ for $\mu$-a.e. $\theta$. -/
theorem tendsto_unif_pointwiseTraj_of_weakTendsto {T q : ℝ} (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {n k : ℕ}
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ) (x₀ : Θ → StateVec n)
    : ∀ᵐ θ ∂μ, ∀ (uSeq : ℕ → ControlLp T k q) (uInf : ControlLp T k q), WeakTendsto uSeq uInf →
    Tendsto (fun m ↦ sSup ((fun t ↦ ‖pointwiseTraj T F x₀ (uSeq m) θ t - pointwiseTraj T F x₀
    uInf θ t‖) '' Icc 0 T)) atTop (𝓝 0) := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  filter_upwards [hFLC.ae_goodFieldParam] with θ hθ uSeq uInf hw
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_pointwiseTraj_of_weakTendsto
    hT hq x₀ (fieldAssumptionsWith_iff.mp hFLC).1.le (fieldAssumptionsWith_iff.mp hFLC).2.1.le hθ
    hw) (ε / 2) (half_pos hε)] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (Real.sSup_nonneg (forall_mem_image.mpr fun _ _ ↦ norm_nonneg _))]
  refine (csSup_le ((nonempty_Icc.mpr hT).image _) ?_).trans_lt (half_lt_self hε)
  rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [← dist_eq_norm, dist_comm]; exact (hm t ht).le
section EnsembleWeakToStrong
variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ] {T q p₀ : ℝ}
  {n k : ℕ}
/-- Weak-to-strong continuity of $u \mapsto X^u$ (`\label{prop:unif_conv_map_X}`). -/
theorem tendsto_ensembleTraj_of_weakTendsto (hT : 0 < T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q}
    (hw : WeakTendsto uSeq uInf) : Tendsto (fun m ↦ ensembleTraj T μ p₀ F x₀ (uSeq m)) atTop
    (𝓝 (ensembleTraj T μ p₀ F x₀ uInf)) := by
  rcases initialDataAssumption_iff.mp hx₀ with ⟨_, hx₀_mem⟩
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩; have hgood_ae := hFLC.ae_goodFieldParam
  have hL := (fieldAssumptionsWith_iff.mp hFLC).1.le
  have hC := (fieldAssumptionsWith_iff.mp hFLC).2.1.le
  obtain ⟨R, _, hRinf, hRm⟩ := weakTendsto_norm_bound hw
  let Umax := Real.sqrt k * (T ^ (1 - 1 / q) * R); let pt := pointwiseTraj T F x₀
  have hUm (m : ℕ) : controlCoordL1 T (uSeq m) ≤ Umax := controlCoordL1_le_Umax hT.le hq (hRm m)
  have hUinf : controlCoordL1 T uInf ≤ Umax := controlCoordL1_le_Umax hT.le hq hRinf
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  let supDiff (m : ℕ) (θ : Θ) : ℝ≥0∞ := ⨆ t : D, ‖pt (uSeq m) θ t.1.1 - pt uInf θ t.1.1‖ₑ ^ p₀
  have _ : Countable D := hD_cnt.to_subtype
  have hsup_meas (m : ℕ) : AEMeasurable (supDiff m) μ := AEMeasurable.iSup fun t ↦
    (((measurable_pointwiseTraj_eval hT.le hF hx₀_mem.aestronglyMeasurable hq (uSeq m) t.1.2).sub
      (measurable_pointwiseTraj_eval hT.le hF hx₀_mem.aestronglyMeasurable hq uInf
        t.1.2)).eNorm).pow_const p₀
  let dom (θ : Θ) : ℝ := 2 * ((‖x₀ θ‖ + C * Umax) * Real.exp (L * Umax))
  have hdom_mem : MemLp dom (ENNReal.ofReal p₀) μ :=
    ((hx₀_mem.norm.add (memLp_const (C * Umax))).mul_const (Real.exp (L * Umax))).const_mul 2
  have hp0_ne : ENNReal.ofReal p₀ ≠ 0 := by simp; linarith
  have hdom_fin : ∫⁻ θ, ‖dom θ‖ₑ ^ p₀ ∂μ ≠ ⊤ := by
    have hlt := hdom_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0_ne ENNReal.ofReal_ne_top
      hdom_mem.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith), one_div] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr (by linarith))).mp hlt |>.ne
  have hdom_bound (m : ℕ) : supDiff m ≤ᵐ[μ] fun θ ↦ ‖dom θ‖ₑ ^ p₀ :=
    hgood_ae.mono fun θ hθ ↦ iSup_le fun t ↦ ENNReal.rpow_le_rpow (by
      have htri : ‖pt (uSeq m) θ t.1.1 - pt uInf θ t.1.1‖ ≤ dom θ := (norm_sub_le _ _).trans (by
        dsimp [dom]; linarith [norm_pointwiseTraj_le_of_Umax x₀ hT.le hL hC hθ hq (hUm m) t.1.2,
          norm_pointwiseTraj_le_of_Umax x₀ hT.le hL hC hθ hq hUinf t.1.2])
      simpa only [← ofReal_norm, Real.norm_of_nonneg ((norm_nonneg _).trans htri)] using
        ENNReal.ofReal_le_ofReal htri) (by linarith)
  have hsup_lim : ∀ᵐ θ ∂μ, Tendsto (fun m ↦ supDiff m θ) atTop (𝓝 0) := by
    filter_upwards [tendsto_unif_pointwiseTraj_of_weakTendsto hT.le hq hF x₀, hgood_ae] with θ
      hθ_unif hθ
    have h2 : Tendsto (fun m ↦ (ENNReal.ofReal (sSup ((fun t ↦ ‖pt (uSeq m) θ t - pt uInf θ t‖)
        '' Icc 0 T))) ^ p₀) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos
        (by linarith : 0 < p₀)] using (((ENNReal.continuous_rpow_const (y := p₀)).comp
        ENNReal.continuous_ofReal).tendsto 0).comp (hθ_unif uSeq uInf hw)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ bot_le)
      fun m ↦ iSup_le fun t ↦ ENNReal.rpow_le_rpow ?_ (by linarith)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_csSup
      ((isCompact_Icc.image_of_continuousOn ((continuousOn_pointwiseTraj hT.le x₀ hθ hq
        (uSeq m)).sub (continuousOn_pointwiseTraj hT.le x₀ hθ hq uInf)).norm).bddAbove)
      (mem_image_of_mem _ t.1.2))
  have hrpow_lim : Tendsto (fun m ↦ ((∫⁻ θ, supDiff m θ ∂μ) ^ p₀⁻¹).toReal) atTop (𝓝 0) := by
    have hlint : Tendsto (fun m ↦ ∫⁻ θ, supDiff m θ ∂μ) atTop (𝓝 0) := by
      simpa using tendsto_lintegral_of_dominated_convergence' (fun θ ↦ ‖dom θ‖ₑ ^ p₀) hsup_meas
        hdom_bound hdom_fin hsup_lim
    have h1 : Tendsto (fun m ↦ (∫⁻ θ, supDiff m θ ∂μ) ^ p₀⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr (by linarith : 0 < p₀))]
        using ((ENNReal.continuous_rpow_const (y := p₀⁻¹)).tendsto 0).comp hlint
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦
    (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr fun t ↦ ?_) hrpow_lim
  refine (isClosed_le ((ensembleTraj T μ p₀ F x₀ (uSeq m)).continuous.sub
    (ensembleTraj T μ p₀ F x₀ uInf).continuous).norm continuous_const).closure_subset_iff.mpr
    (fun r hr ↦ ?_) (hD_dense t)
  change ‖ensembleTraj T μ p₀ F x₀ (uSeq m) r - ensembleTraj T μ p₀ F x₀ uInf r‖ ≤ _
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0_ne ENNReal.ofReal_ne_top
    (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal (by linarith), one_div]
  refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr (by linarith))
      (ne_top_of_le_ne_top hdom_fin (lintegral_mono_ae (hdom_bound m))))
    (ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (inv_nonneg.mpr (by linarith)))
  filter_upwards [Lp.coeFn_sub (ensembleTraj T μ p₀ F x₀ (uSeq m) r)
    (ensembleTraj T μ p₀ F x₀ uInf r), coeFn_ensembleTraj_ae hT hq hF hx₀ (uSeq m) r,
    coeFn_ensembleTraj_ae hT hq hF hx₀ uInf r] with θ hsub hm1 hinf1
  rw [hsub, Pi.sub_apply, hm1, hinf1]
  exact le_iSup (fun s : D ↦ ‖pt (uSeq m) θ s.1.1 - pt uInf θ s.1.1‖ₑ ^ p₀) ⟨r, hr⟩
/-- Weak-to-strong sequential continuity of `ensembleTrajLp1` for $1 \le p_1 \le p_0$. -/
theorem tendsto_ensembleTrajLp1_of_weakTendsto {p₁ : ℝ} (hT : 0 < T) (hq : 1 < q) (hp₁ : 1 ≤ p₁)
    (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
    [Fact (1 ≤ ENNReal.ofReal p₁)] {F : Fin k → StateVec n → Θ → StateVec n}
    (hF : FieldAssumptions F μ) {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q} (hw : WeakTendsto uSeq uInf) : Tendsto
    (fun m ↦ ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ (uSeq m)) atTop
    (𝓝 (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ uInf)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_ensembleTraj_of_weakTendsto hT hq hF hx₀ hw))
  rw [ContinuousMap.coe_sub, Pi.sub_apply, ensembleTrajLp1_apply, ensembleTrajLp1_apply, ← map_sub]
  exact (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_ensembleLpInclusion_le hp₁ hp₁₀) (norm_nonneg _))).trans_eq (one_mul _)).trans
    (ContinuousMap.norm_coe_le_norm (ensembleTraj T μ p₀ F x₀ (uSeq m) -
      ensembleTraj T μ p₀ F x₀ uInf) t)
end EnsembleWeakToStrong
end Papers.arxiv_2605_02791
