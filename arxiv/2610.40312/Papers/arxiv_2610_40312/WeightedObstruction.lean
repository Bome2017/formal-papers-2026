module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei ShuAng, "A Proof for Generalized
   Egalitarianism", arXiv:2610.40312 (v1), https://arxiv.org/abs/2610.40312v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40312.AffineRepresentation
public import Papers.arxiv_2610_40312.SmoothApproximation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Singular Weighted-Integral Obstruction and Inverse-Coordinate Tail Kernel

This module formalizes Subsections 2.1 and 2.2 (`\label{sec:weighted-obstruction}`, lines 292–531)
of Wei ShuAng, *A Proof for Generalized Egalitarianism* (`arXiv:2610.40312v1`). Subsections 2.3 and
2.4 (two-direction bump perturbations, Hessian rank contradiction, and constancy of weights under
dual independence) are formalized in `Papers.arxiv_2610_40312.WeightedObstructionRigidity`.

## Main declarations

* `Papers.arxiv_2610_40312.IsAdmissibleWeight` and
  `Papers.arxiv_2610_40312.IsSingularWeight`: positive $C^1((0, 1))$ weights with finite first
  moment $\int_0^1 u w(u)\,du < \infty$, and singular weights with $\int_0^1 w(u)\,du = \infty$.
* `Papers.arxiv_2610_40312.weightedEval`, `Papers.arxiv_2610_40312.weightedOrder`, and
  `Papers.arxiv_2610_40312.weightModulus`: the weighted evaluation
  $U_w(L) = \int_0^1 w(u)L(u)\,du$, its induced preference ordering on $\mathcal{L}$, and its
  continuity modulus $\omega_w(d)$, satisfying all five primal axioms.
* `Papers.arxiv_2610_40312.truncLorenzCurve` and
  `Papers.arxiv_2610_40312.singularPowerWeight`: the truncated-ramp test family $L_\varepsilon$,
  the difference-quotient blow-up and failure of area representation for singular weights, and the
  concrete singular family $w_p(u) = u^{-p}$ for $1 \le p < 2$.
* `Papers.arxiv_2610_40312.tailWeightKernel`, `Papers.arxiv_2610_40312.dualKernelEval`, and
  `Papers.arxiv_2610_40312.weightedEval_eq_dualKernelIntegral`: the tail kernel
  $H(x) = \int_x^1 w(u)\,du$, its $C^2((0, 1))$ regularity and left continuity at $1$, the
  horizontal-slice identity $U_w(L) = \int_0^1 H(L^{-1}(t))\,dt$ on $\mathcal{L}^\uparrow$, and the
  indifference fiber constraint on $Y$.

## Source correspondence

* Subsection 2.1 (lines 305–450): `IsAdmissibleWeight`, `IsSingularWeight`, `weightedEval`,
  `weightedOrder`, `weightModulus`, primal Axioms 1–5, `truncLorenzCurve`,
  `not_exists_lipschitz_weightedEval_of_isSingularWeight`,
  `not_representsOn_lorenzArea_of_isSingularWeight`, `singularPowerWeight`.
* Subsection 2.2 (lines 453–531): `tailWeightKernel`, `dualKernelEval`,
  `weightedEval_eq_dualKernelIntegral`, `representsOn_dualKernelEval_inverseLorenzDomain`,
  `dualKernelEval_eq_of_W_Y_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open MeasureTheory Filter
open scoped unitInterval Topology ContDiff

/-! ### 1. Subsection 2.1: Admissible and Singular Weights Satisfying Primal Axioms 1–5 -/

/-- A positive moment-integrable weight $w \in C^1((0, 1))$ satisfying $w(u) > 0$ on $(0, 1)$ and
$\int_0^1 u\,w(u)\,du < \infty$ (lines 318–326 and 455–457). -/
structure IsAdmissibleWeight (w : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 w (Set.Ioo 0 1)
  pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < w u
  moment_integrable : IntegrableOn (fun u : ℝ ↦ u * w u) (Set.Ioo 0 1) MeasureTheory.volume

@[simp]
theorem isAdmissibleWeight_iff (w : ℝ → ℝ) :
    IsAdmissibleWeight w ↔
      ContDiffOn ℝ 1 w (Set.Ioo 0 1) ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < w u) ∧
        IntegrableOn (fun u : ℝ ↦ u * w u) (Set.Ioo 0 1) MeasureTheory.volume :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- A singular admissible weight $w$ satisfying $\int_0^1 w(u)\,du = \infty$ (lines 318–326). -/
structure IsSingularWeight (w : ℝ → ℝ) : Prop extends IsAdmissibleWeight w where
  not_integrable : ¬IntegrableOn w (Set.Ioo 0 1) MeasureTheory.volume

@[simp]
theorem isSingularWeight_iff (w : ℝ → ℝ) :
    IsSingularWeight w ↔
      IsAdmissibleWeight w ∧ ¬IntegrableOn w (Set.Ioo 0 1) MeasureTheory.volume :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The finite first-moment constant $C_w := \int_0^1 u\,w(u)\,du$ (line 342). -/
noncomputable def weightMomentConst (w : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, u * w u

theorem weightMomentConst_def (w : ℝ → ℝ) :
    weightMomentConst w = ∫ u in Set.Ioo (0 : ℝ) 1, u * w u :=
  rfl

/-- The weighted integral functional $U_w(L) := \int_0^1 w(u) L(u)\,du$ (line 329). -/
noncomputable def weightedEval (w : ℝ → ℝ) (L : C(unitInterval, ℝ)) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, w u * extendIcc L u

theorem weightedEval_def (w : ℝ → ℝ) (L : C(unitInterval, ℝ)) :
    weightedEval w L = ∫ u in Set.Ioo (0 : ℝ) 1, w u * extendIcc L u :=
  rfl

/-- The preference ordering $L \succsim_w M \iff U_w(L) \ge U_w(M)$ induced by $U_w$ (line 331). -/
def weightedOrder (w : ℝ → ℝ) (L M : C(unitInterval, ℝ)) : Prop :=
  weightedEval w M ≤ weightedEval w L

@[simp, grind =]
theorem weightedOrder_iff (w : ℝ → ℝ) (L M : C(unitInterval, ℝ)) :
    weightedOrder w L M ↔ weightedEval w M ≤ weightedEval w L :=
  Iff.rfl

/-- The modulus of continuity $\omega_w(d) := \int_0^1 \min\{u, d\}\,w(u)\,du$ (line 350). -/
noncomputable def weightModulus (w : ℝ → ℝ) (d : ℝ) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, min u d * w u

theorem weightModulus_def (w : ℝ → ℝ) (d : ℝ) :
    weightModulus w d = ∫ u in Set.Ioo (0 : ℝ) 1, min u d * w u :=
  rfl

private theorem integrableOn_Ioc_iff_Ioo {f : ℝ → ℝ} {a b : ℝ} :
    IntegrableOn f (Set.Ioc a b) volume ↔ IntegrableOn f (Set.Ioo a b) volume := by
  rw [IntegrableOn, IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

/-- For any admissible weight $w$ and $L \in \mathcal{L}$, $u \mapsto w(u)L(u)$ is integrable on
$(0, 1)$ because $0 \le L(u) \le u$ (lines 334–336). -/
theorem integrableOn_mul_extendIcc_of_mem_lorenzDomain {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) :
    IntegrableOn (fun u ↦ w u * extendIcc L u) (Set.Ioo 0 1) MeasureTheory.volume := by
  have hmeas : AEStronglyMeasurable (fun u ↦ w u * extendIcc L u)
      (volume.restrict (Set.Ioo 0 1)) :=
    (hw.contDiffOn.continuousOn.mul (continuousOn_extendIcc L _)).aestronglyMeasurable
      measurableSet_Ioo
  refine hw.moment_integrable.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  obtain ⟨h0, hle⟩ := extendIcc_nonneg_and_le_of_mem_lorenzDomain hL (Set.Ioo_subset_Icc_self hu)
  have hw_pos : 0 ≤ w u := (hw.pos u hu).le
  rw [Real.norm_of_nonneg (mul_nonneg hw_pos h0), mul_comm]
  exact mul_le_mul_of_nonneg_right hle hw_pos

theorem weightedEval_nonneg {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) :
    0 ≤ weightedEval w L := by
  refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
  obtain ⟨h0, -⟩ := extendIcc_nonneg_and_le_of_mem_lorenzDomain hL (Set.Ioo_subset_Icc_self hu)
  exact mul_nonneg (hw.pos u hu).le h0

theorem weightedEval_equalityCurve (w : ℝ → ℝ) :
    weightedEval w equalityCurve = weightMomentConst w := by
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [extendIcc_equalityCurve_of_mem (Set.Ioo_subset_Icc_self hu), mul_comm]

theorem weightedEval_le_weightMomentConst {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) :
    weightedEval w L ≤ weightMomentConst w := by
  refine setIntegral_mono_on (integrableOn_mul_extendIcc_of_mem_lorenzDomain hw hL)
    hw.moment_integrable measurableSet_Ioo fun u hu ↦ ?_
  obtain ⟨-, hle⟩ := extendIcc_nonneg_and_le_of_mem_lorenzDomain hL (Set.Ioo_subset_Icc_self hu)
  rw [mul_comm (w u)]
  exact mul_le_mul_of_nonneg_right hle (hw.pos u hu).le

theorem weightMomentConst_nonneg {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    0 ≤ weightMomentConst w := by
  rw [← weightedEval_equalityCurve]
  exact weightedEval_nonneg hw equalityCurve_mem_lorenzDomain

theorem integrableOn_min_mul_weight {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) {d : ℝ} (hd : 0 ≤ d) :
    IntegrableOn (fun u ↦ min u d * w u) (Set.Ioo 0 1) MeasureTheory.volume := by
  have hmin_cont : ContinuousOn (fun u : ℝ ↦ min u d) (Set.Ioo 0 1) :=
    (continuous_id.min continuous_const).continuousOn
  have hmeas : AEStronglyMeasurable (fun u ↦ min u d * w u) (volume.restrict (Set.Ioo 0 1)) :=
    (hmin_cont.mul hw.contDiffOn.continuousOn).aestronglyMeasurable measurableSet_Ioo
  refine hw.moment_integrable.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hmin_nn : 0 ≤ min u d := le_min hu.1.le hd
  have hw_nn : 0 ≤ w u := (hw.pos u hu).le
  rw [Real.norm_of_nonneg (mul_nonneg hmin_nn hw_nn)]
  exact mul_le_mul_of_nonneg_right (min_le_left u d) hw_nn

/-- Pointwise modulus estimate $|U_w(L) - U_w(M)| \le \omega_w(\|L - M\|_\infty)$ on $\mathcal{L}$
(lines 344–351). -/
theorem abs_weightedEval_sub_le_weightModulus {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hM : M ∈ LorenzDomain) :
    |weightedEval w L - weightedEval w M| ≤ weightModulus w ‖L - M‖ := by
  have hintL := integrableOn_mul_extendIcc_of_mem_lorenzDomain hw hL
  have hintM := integrableOn_mul_extendIcc_of_mem_lorenzDomain hw hM
  have hintMod := integrableOn_min_mul_weight hw (norm_nonneg (L - M))
  rw [weightedEval_def, weightedEval_def, ← integral_sub hintL hintM, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on (hintL.sub hintM).norm hintMod measurableSet_Ioo fun u hu ↦ ?_
  have hu_Icc := Set.Ioo_subset_Icc_self hu
  obtain ⟨hL0, hLu⟩ := extendIcc_nonneg_and_le_of_mem_lorenzDomain hL hu_Icc
  obtain ⟨hM0, hMu⟩ := extendIcc_nonneg_and_le_of_mem_lorenzDomain hM hu_Icc
  have hdiff_norm : |extendIcc L u - extendIcc M u| ≤ ‖L - M‖ := by
    simpa [extendIcc_sub] using abs_extendIcc_le_norm (L - M) u
  have hdiff_u : |extendIcc L u - extendIcc M u| ≤ u :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hw_nn : 0 ≤ w u := (hw.pos u hu).le
  calc
    ‖w u * extendIcc L u - w u * extendIcc M u‖
        = |extendIcc L u - extendIcc M u| * w u := by
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, mul_comm]
    _ ≤ min u ‖L - M‖ * w u :=
          mul_le_mul_of_nonneg_right (le_min hdiff_u hdiff_norm) hw_nn

/-- Dominated convergence $\omega_w(d) \to 0$ as $d \downarrow 0$ (lines 353–355). -/
theorem tendsto_weightModulus_nhdsGE_zero {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    Tendsto (weightModulus w) (𝓝[≥] 0) (𝓝 0) := by
  suffices h : Tendsto (weightModulus w) (𝓝[≥] 0)
      (𝓝 (∫ _ in Set.Ioo (0 : ℝ) 1, (0 : ℝ))) by simpa using h
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ u * w u) ?_ ?_
    hw.moment_integrable ?_
  · filter_upwards [self_mem_nhdsWithin] with d _
    have hmin_cont : ContinuousOn (fun u : ℝ ↦ min u d) (Set.Ioo 0 1) :=
      (continuous_id.min continuous_const).continuousOn
    exact (hmin_cont.mul hw.contDiffOn.continuousOn).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 ≤ d)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hnn : 0 ≤ min u d * w u := mul_nonneg (le_min hu.1.le hd) (hw.pos u hu).le
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (min_le_left u d) (hw.pos u hu).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hlim : Tendsto (fun d : ℝ ↦ min u d * w u) (𝓝 0) (𝓝 (min u 0 * w u)) :=
      ((continuous_const.min continuous_id).mul continuous_const).continuousAt.tendsto
    simpa [min_eq_right hu.1.le] using hlim.mono_left nhdsWithin_le_nhds

/-- Uniform-norm continuity of $U_w$ on $\mathcal{L}$ (lines 344–356). -/
theorem continuousOn_weightedEval_lorenzDomain {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    ContinuousOn (weightedEval w) LorenzDomain := by
  rw [Metric.continuousOn_iff]
  intro M hM ε hε
  have hlim := tendsto_weightModulus_nhdsGE_zero hw
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim ε hε
  refine ⟨δ, hδ_pos, fun L hL hdist ↦ ?_⟩
  have hnorm_lt : dist ‖L - M‖ 0 < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]
  have hmod_lt : dist (weightModulus w ‖L - M‖) 0 < ε := hδ (norm_nonneg _) hnorm_lt
  rw [Real.dist_eq, sub_zero] at hmod_lt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_weightedEval_sub_le_weightModulus hw hL hM)
    (lt_of_le_of_lt (le_abs_self _) hmod_lt)

/-- Affinity of $U_w$ under primal mixtures on $\mathcal{L}$ (lines 357–364). -/
theorem isAffineOn_weightedEval_lorenzDomain {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    IsAffineOn LorenzDomain (weightedEval w) := by
  intro L M hL hM l _
  have hintL := integrableOn_mul_extendIcc_of_mem_lorenzDomain hw hL
  have hintM := integrableOn_mul_extendIcc_of_mem_lorenzDomain hw hM
  have heq : (fun u ↦ w u * extendIcc (primalMixture l L M) u) =
      fun u ↦ l * (w u * extendIcc L u) + (1 - l) * (w u * extendIcc M u) := by
    ext u
    rw [extendIcc_primalMixture]
    ring
  rw [weightedEval_def, heq, integral_add (hintL.const_mul l) (hintM.const_mul (1 - l)),
    integral_const_mul, integral_const_mul, ← weightedEval_def, ← weightedEval_def]

theorem representsOn_weightedEval (w : ℝ → ℝ) :
    RepresentsOn LorenzDomain (weightedOrder w) (weightedEval w) :=
  fun _ _ _ _ ↦ Iff.rfl

/-- Primal Axiom 1 (complete preorder) for `weightedOrder w` (lines 388–390). -/
theorem isCompletePreorderOnLorenz_weightedOrder (w : ℝ → ℝ) :
    IsCompletePreorderOnLorenz (weightedOrder w) :=
  ⟨fun _ _ _ _ ↦ le_total _ _, fun _ _ _ _ _ _ hLM hMN ↦ le_trans hMN hLM⟩

/-- Primal Axiom 2 (primal mixture independence) for `weightedOrder w` (lines 358–367). -/
theorem satisfiesPrimalIndependence_weightedOrder {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    SatisfiesPrimalIndependence (weightedOrder w) := by
  intro L M N hL hM hN l hl
  rw [weightedOrder_iff, weightedOrder_iff,
    isAffineOn_weightedEval_lorenzDomain hw hL hN ⟨hl.1.le, hl.2.le⟩,
    isAffineOn_weightedEval_lorenzDomain hw hM hN ⟨hl.1.le, hl.2.le⟩]
  exact ⟨fun h ↦ by nlinarith [hl.1], fun h ↦ by nlinarith [hl.1]⟩

/-- Primal Axiom 3 (closed-graph continuity on $\mathcal{L}$) for `weightedOrder w` (line 387). -/
theorem satisfiesUniformContinuity_weightedOrder {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    SatisfiesUniformContinuity (weightedOrder w) := by
  have hcont : Continuous (LorenzDomain.domRestrict (weightedEval w)) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_weightedEval_lorenzDomain hw)
  exact isClosed_le (hcont.comp continuous_snd) (hcont.comp continuous_fst)

/-- Primal Axiom 4 (weak Lorenz dominance) for `weightedOrder w` (lines 367–372). -/
theorem satisfiesWeakLorenzDominance_weightedOrder {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    SatisfiesWeakLorenzDominance (weightedOrder w) := by
  intro L M hL hM hLM
  refine setIntegral_mono_on (integrableOn_mul_extendIcc_of_mem_lorenzDomain hw hM)
    (integrableOn_mul_extendIcc_of_mem_lorenzDomain hw hL) measurableSet_Ioo fun u hu ↦ ?_
  have hu_Icc := Set.Ioo_subset_Icc_self hu
  rw [extendIcc_of_mem M hu_Icc, extendIcc_of_mem L hu_Icc]
  exact mul_le_mul_of_nonneg_left (hLM ⟨u, hu_Icc⟩) (hw.pos u hu).le

/-- The concrete quadratic Lorenz curve $Q(u) = u^2$ on $[0, 1]$ (line 374). -/
def quadLorenzCurve : C(unitInterval, ℝ) :=
  ofContinuousOn (fun u : ℝ ↦ u ^ 2) (by fun_prop)

@[simp, grind =]
theorem quadLorenzCurve_apply (x : unitInterval) :
    quadLorenzCurve x = (x : ℝ) ^ 2 :=
  rfl

theorem extendIcc_quadLorenzCurve_of_mem {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc quadLorenzCurve u = u ^ 2 :=
  extendIcc_ofContinuousOn_eq_on _ _ hu

theorem quadLorenzCurve_mem_strictLorenzDomain : quadLorenzCurve ∈ StrictLorenzDomain := by
  have hsmooth : quadLorenzCurve ∈ SmoothIcc :=
    (contDiffOn_id.pow 2).congr fun _ hu ↦ extendIcc_quadLorenzCurve_of_mem hu
  have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, derivIcc quadLorenzCurve x = 2 * x := fun x hx ↦ by
    rw [derivIcc_def, derivWithin_congr (fun _ hy ↦ extendIcc_quadLorenzCurve_of_mem hy)
      (extendIcc_quadLorenzCurve_of_mem hx)]
    have h := (hasDerivAt_pow 2 x).hasDerivWithinAt (s := Set.Icc 0 1)
    simpa using h.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  have hd2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDerivIcc 2 quadLorenzCurve x = 2 := fun x hx ↦ by
    rw [iteratedDerivIcc_def, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    change derivWithin (derivIcc quadLorenzCurve) (Set.Icc 0 1) x = 2
    rw [derivWithin_congr (fun _ hy ↦ hd1 _ hy) (hd1 x hx)]
    have h := ((hasDerivAt_id' x).const_mul (2 : ℝ)).hasDerivWithinAt (s := Set.Icc 0 1)
    simpa using h.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  refine ⟨mem_lorenzDomain_of_smooth hsmooth (by simp) (by simp)
    (fun x hx ↦ by rw [hd1 x hx]; linarith [hx.1])
    (fun x hx ↦ by rw [hd2 x hx]; norm_num), ?_⟩
  intro x y hxy
  exact sq_lt_sq.mpr (by rw [abs_of_nonneg x.2.1, abs_of_nonneg y.2.1]; exact hxy)

/-- Strict inequality $U_w(Q) < U_w(E)$ for any $Q \in \mathcal{L}$ with $Q \ne E$
(lines 373–385). -/
theorem weightedEval_lt_equalityCurve_of_ne {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {Q : C(unitInterval, ℝ)} (hQ : Q ∈ LorenzDomain) (hne : Q ≠ equalityCurve) :
    weightedEval w Q < weightedEval w equalityCurve := by
  have hex : ∃ x₀ : unitInterval, Q x₀ < equalityCurve x₀ := by
    by_contra h_all
    push Not at h_all
    exact hne (ContinuousMap.ext fun x ↦ le_antisymm (le_coe_of_mem_lorenzDomain hQ x) (h_all x))
  obtain ⟨x₀, hx₀_lt⟩ := hex
  have hx₀_gt0 : (0 : ℝ) < x₀ := by
    by_contra hle
    push Not at hle
    have h0 : x₀ = 0 := Subtype.ext (le_antisymm hle x₀.2.1)
    subst h0
    simp [hQ.1] at hx₀_lt
  have hx₀_lt1 : (x₀ : ℝ) < 1 := by
    by_contra hge
    push Not at hge
    have h1 : x₀ = 1 := Subtype.ext (le_antisymm x₀.2.2 hge)
    subst h1
    simp [hQ.2.1] at hx₀_lt
  let g : ℝ → ℝ := fun u ↦ u - extendIcc Q u
  have hg_cont : Continuous g := continuous_id.sub (continuous_extendIcc Q)
  have hg_pos : 0 < g x₀ := by
    dsimp [g]
    rw [extendIcc_coe]
    linarith [equalityCurve_apply x₀]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (hg_cont.continuousAt (x := (x₀ : ℝ))) (g x₀ / 2) (half_pos hg_pos)
  let r : ℝ := min (min (δ / 2) ((x₀ : ℝ) / 2)) ((1 - (x₀ : ℝ)) / 2)
  have hr_pos : 0 < r :=
    lt_min (lt_min (half_pos hδ_pos) (half_pos hx₀_gt0)) (half_pos (sub_pos.mpr hx₀_lt1))
  let a : ℝ := (x₀ : ℝ) - r
  let b : ℝ := (x₀ : ℝ) + r
  have ha_pos : 0 < a := by
    have : r ≤ (x₀ : ℝ) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp [a]; linarith
  have hb_lt1 : b < 1 := by
    have : r ≤ (1 - (x₀ : ℝ)) / 2 := min_le_right _ _
    dsimp [b]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hI_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun u hu ↦ ⟨lt_of_lt_of_le ha_pos hu.1, lt_of_le_of_lt hu.2 hb_lt1⟩
  have hg_ge : ∀ u ∈ Set.Icc a b, g x₀ / 2 ≤ g u := fun u hu ↦ by
    obtain ⟨hu_a, hu_b⟩ := hu
    have hr_δ : r ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hdist : dist u (x₀ : ℝ) < δ := by
      rw [Real.dist_eq, abs_lt]
      dsimp [a, b] at hu_a hu_b
      constructor <;> linarith
    have h := hδ hdist
    rw [Real.dist_eq, abs_lt] at h
    linarith
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hab.le) (hw.contDiffOn.continuousOn.mono hI_sub)
  have hw_min_pos : 0 < w u_min := hw.pos u_min (hI_sub hu_min_mem)
  have hintE := integrableOn_mul_extendIcc_of_mem_lorenzDomain hw equalityCurve_mem_lorenzDomain
  have hintQ := integrableOn_mul_extendIcc_of_mem_lorenzDomain hw hQ
  have hdiff_eq : weightedEval w equalityCurve - weightedEval w Q =
      ∫ u in Set.Ioo (0 : ℝ) 1, w u * (extendIcc equalityCurve u - extendIcc Q u) := by
    rw [weightedEval_def, weightedEval_def, ← integral_sub hintE hintQ]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ (mul_sub _ _ _).symm
  have hdiff_ge : ∫ u in Set.Icc a b, w u * (extendIcc equalityCurve u - extendIcc Q u) ≤
      ∫ u in Set.Ioo (0 : ℝ) 1, w u * (extendIcc equalityCurve u - extendIcc Q u) := by
    refine setIntegral_mono_set (hintE.sub hintQ |>.congr_fun
      (fun u _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioo) ?_ hI_sub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_Icc := Set.Ioo_subset_Icc_self hu
    rw [extendIcc_equalityCurve_of_mem hu_Icc]
    exact mul_nonneg (hw.pos u hu).le
      (sub_nonneg.mpr (extendIcc_nonneg_and_le_of_mem_lorenzDomain hQ hu_Icc).2)
  have hlow : (w u_min * (g x₀ / 2)) * (b - a) ≤
      ∫ u in Set.Icc a b, w u * (extendIcc equalityCurve u - extendIcc Q u) := by
    have hconst : ∫ _ in Set.Icc a b, w u_min * (g x₀ / 2) = (w u_min * (g x₀ / 2)) * (b - a) := by
      simp [Real.volume_real_Icc_of_le hab.le, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      ((hintE.sub hintQ |>.congr_fun (fun u _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioo).mono_set
        hI_sub)
      measurableSet_Icc fun u hu ↦ ?_
    rw [extendIcc_equalityCurve_of_mem (Set.Ioo_subset_Icc_self (hI_sub hu))]
    exact mul_le_mul (hu_min hu) (hg_ge u hu) (half_pos hg_pos).le (hw.pos u (hI_sub hu)).le
  have hpos_prod : 0 < (w u_min * (g x₀ / 2)) * (b - a) :=
    mul_pos (mul_pos hw_min_pos (half_pos hg_pos)) (sub_pos.mpr hab)
  linarith

/-- Primal Axiom 5 (nontriviality on both $\mathcal{L}$ and $\mathcal{L}^\uparrow$) for
`weightedOrder w`, witnessed on $E$ and $Q(u) = u^2$ (lines 373–386). -/
theorem satisfiesNontriviality_weightedOrder {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    SatisfiesNontriviality (weightedOrder w) := by
  have hQ_ne : quadLorenzCurve ≠ equalityCurve := by
    intro h
    have hval := congr_arg (fun f : C(unitInterval, ℝ) ↦ f ⟨1 / 2, by norm_num⟩) h
    norm_num [quadLorenzCurve_apply, equalityCurve_apply] at hval
  have hlt := weightedEval_lt_equalityCurve_of_ne hw quadLorenzCurve_mem_strictLorenzDomain.1 hQ_ne
  have hstrict : StrictRel (weightedOrder w) equalityCurve quadLorenzCurve := by
    rw [strictRel_iff, weightedOrder_iff, weightedOrder_iff]
    exact ⟨hlt.le, not_le_of_gt hlt⟩
  exact ⟨⟨equalityCurve, equalityCurve_mem_lorenzDomain,
      quadLorenzCurve, quadLorenzCurve_mem_strictLorenzDomain.1, hstrict⟩,
    ⟨equalityCurve, equalityCurve_mem_strictLorenzDomain,
      quadLorenzCurve, quadLorenzCurve_mem_strictLorenzDomain, hstrict⟩⟩

/-- Affine uniqueness for two affine representatives of the same preorder on a convex set $X$
(lines 394–399). -/
private theorem affine_uniqueness_on_convex {X : Set C(unitInterval, ℝ)} (hX : Convex ℝ X)
    {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}
    {U A : C(unitInterval, ℝ) → ℝ}
    (hRepU : RepresentsOn X r U) (hAffU : IsAffineOn X U)
    (hRepA : RepresentsOn X r A) (hAffA : IsAffineOn X A)
    {x₀ x₁ : C(unitInterval, ℝ)} (hx₀ : x₀ ∈ X) (hx₁ : x₁ ∈ X) (hUx : U x₀ < U x₁) :
    ∃ c₀ c₁ : ℝ, 0 < c₁ ∧ ∀ x ∈ X, U x = c₀ + c₁ * A x := by
  have hle_iff : ∀ x ∈ X, ∀ y ∈ X, U x ≤ U y ↔ A x ≤ A y := fun x hx y hy ↦
    (hRepU hy hx).symm.trans (hRepA hy hx)
  have heq_iff : ∀ x ∈ X, ∀ y ∈ X, U x = U y ↔ A x = A y := fun x hx y hy ↦ by
    rw [le_antisymm_iff, le_antisymm_iff, hle_iff x hx y hy, hle_iff y hy x hx]
  have hAx : A x₀ < A x₁ :=
    lt_of_not_ge fun hle ↦ not_le_of_gt hUx ((hle_iff x₁ hx₁ x₀ hx₀).mpr hle)
  let c₁ : ℝ := (U x₁ - U x₀) / (A x₁ - A x₀)
  have hc₁_pos : 0 < c₁ := div_pos (sub_pos.mpr hUx) (sub_pos.mpr hAx)
  let c₀ : ℝ := U x₀ - c₁ * A x₀
  have hc_x₀ : c₀ + c₁ * A x₀ = U x₀ := by dsimp [c₀]; ring
  have hc_x₁ : c₀ + c₁ * A x₁ = U x₁ := by
    dsimp [c₀, c₁]
    field_simp [(sub_pos.mpr hAx).ne']
    ring
  have h_mid_interval : ∀ y ∈ X, U x₀ ≤ U y → U y ≤ U x₁ → U y = c₀ + c₁ * A y := by
    intro y hy hy₀ hy₁
    let l : ℝ := (U y - U x₀) / (U x₁ - U x₀)
    have hl : l ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hy₀) (sub_pos.mpr hUx).le,
        (div_le_one (sub_pos.mpr hUx)).mpr (sub_le_sub_right hy₁ _)⟩
    let z := primalMixture l x₁ x₀
    have hz : z ∈ X := primalMixture_mem_of_convex hX hl hx₁ hx₀
    have hUz : U z = U y := by
      rw [hAffU hx₁ hx₀ hl]
      dsimp [l]
      field_simp [(sub_pos.mpr hUx).ne']
      ring
    have hAz_eq_Ay : A y = A z := (heq_iff y hy z hz).mp hUz.symm
    rw [hAz_eq_Ay, hAffA hx₁ hx₀ hl]
    calc
      U y = U z := hUz.symm
      _ = l * U x₁ + (1 - l) * U x₀ := hAffU hx₁ hx₀ hl
      _ = l * (c₀ + c₁ * A x₁) + (1 - l) * (c₀ + c₁ * A x₀) := by rw [hc_x₁, hc_x₀]
      _ = c₀ + c₁ * (l * A x₁ + (1 - l) * A x₀) := by ring
  refine ⟨c₀, c₁, hc₁_pos, fun x hx ↦ ?_⟩
  let m := primalMixture (1 / 2) x₁ x₀
  have hm : m ∈ X := primalMixture_mem_of_convex hX ⟨by norm_num, by norm_num⟩ hx₁ hx₀
  have hUm : U m = (U x₀ + U x₁) / 2 := by rw [hAffU hx₁ hx₀ ⟨by norm_num, by norm_num⟩]; ring
  have hAm_eq : c₀ + c₁ * A m = U m :=
    (h_mid_interval m hm (by linarith) (by linarith)).symm
  let rad : ℝ := (U x₁ - U x₀) / 2
  have hrad_pos : 0 < rad := half_pos (sub_pos.mpr hUx)
  let t : ℝ := min (1 / 2) (rad / (|U x - U m| + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hrad_pos (by positivity))
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, le_trans (min_le_left _ _) (by norm_num)⟩
  let y := primalMixture t x m
  have hy : y ∈ X := primalMixture_mem_of_convex hX ht_mem hx hm
  have hUy : U y = U m + t * (U x - U m) := by rw [hAffU hx hm ht_mem]; ring
  have ht_bound : |t * (U x - U m)| ≤ rad := by
    rw [abs_mul, abs_of_pos ht_pos]
    have ht_le : t ≤ rad / (|U x - U m| + 1) := min_le_right _ _
    have h1 : t * |U x - U m| ≤ (rad / (|U x - U m| + 1)) * |U x - U m| :=
      mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
    have h2 : (rad / (|U x - U m| + 1)) * |U x - U m| ≤ rad := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [abs_nonneg (U x - U m)]
    exact le_trans h1 h2
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht_bound
  dsimp [rad] at ht_lo ht_hi
  have hy_eq := h_mid_interval y hy (by linarith) (by linarith)
  rw [hAffU hx hm ht_mem, hAffA hx hm ht_mem] at hy_eq
  have hlin : t * U x + (1 - t) * U m =
      t * (c₀ + c₁ * A x) + (1 - t) * (c₀ + c₁ * A m) := by
    linarith
  rw [hAm_eq] at hlin
  have hmul : t * (U x - (c₀ + c₁ * A x)) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with ht0 | hsub
  · exact absurd ht0 ht_pos.ne'
  · linarith

/-- The truncated-ramp Lorenz curve
$L_\varepsilon(u) := \max\{u - \varepsilon, 0\} / (1 - \varepsilon)$ (lines 410–415). -/
noncomputable def truncLorenzCurve (ε : ℝ) : C(unitInterval, ℝ) :=
  ofContinuousOn (fun u : ℝ ↦ max (u - ε) 0 / (1 - ε))
    (((continuous_id.sub continuous_const).max continuous_const).div_const _).continuousOn

@[simp, grind =]
theorem truncLorenzCurve_apply (ε : ℝ) (x : unitInterval) :
    truncLorenzCurve ε x = max ((x : ℝ) - ε) 0 / (1 - ε) :=
  rfl

theorem extendIcc_truncLorenzCurve_of_mem (ε : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    extendIcc (truncLorenzCurve ε) u = max (u - ε) 0 / (1 - ε) :=
  extendIcc_ofContinuousOn_eq_on _ _ hu

/-- For $\varepsilon \in (0, 1)$, $L_\varepsilon \in \mathcal{L}$ (lines 414–415). -/
theorem truncLorenzCurve_mem_lorenzDomain {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    truncLorenzCurve ε ∈ LorenzDomain := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  refine ⟨?_, ?_, ?_, convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · change max ((0 : ℝ) - ε) 0 / (1 - ε) = 0
    rw [zero_sub, max_eq_right (by linarith [hε.1]), zero_div]
  · change max ((1 : ℝ) - ε) 0 / (1 - ε) = 1
    rw [max_eq_left h1ε.le, div_self h1ε.ne']
  · intro x y hxy
    simp only [truncLorenzCurve_apply]
    exact div_le_div_of_nonneg_right
      (max_le_max_right 0 (sub_le_sub_right (Subtype.coe_le_coe.mpr hxy) ε)) h1ε.le
  · have hxy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy ha hb hab
    rw [extendIcc_truncLorenzCurve_of_mem ε hxy, extendIcc_truncLorenzCurve_of_mem ε hx,
      extendIcc_truncLorenzCurve_of_mem ε hy]
    simp only [smul_eq_mul]
    have hmax : max (a * x + b * y - ε) 0 ≤ a * max (x - ε) 0 + b * max (y - ε) 0 := by
      refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _)))
      calc
        a * x + b * y - ε = a * x + b * y - (a + b) * ε := by rw [hab, one_mul]
        _ = a * (x - ε) + b * (y - ε) := by ring
        _ ≤ a * max (x - ε) 0 + b * max (y - ε) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    calc
      max (a * x + b * y - ε) 0 / (1 - ε)
          ≤ (a * max (x - ε) 0 + b * max (y - ε) 0) / (1 - ε) :=
            div_le_div_of_nonneg_right hmax h1ε.le
      _ = a * (max (x - ε) 0 / (1 - ε)) + b * (max (y - ε) 0 / (1 - ε)) := by ring

/-- Uniform distance $\|E - L_\varepsilon\|_\infty = \varepsilon$ for $\varepsilon \in (0, 1)$
(lines 417–427). -/
theorem norm_equalityCurve_sub_truncLorenzCurve {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ‖equalityCurve - truncLorenzCurve ε‖ = ε := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ hε.1.le).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, equalityCurve_apply, truncLorenzCurve_apply]
    rcases le_total (x : ℝ) ε with hxε | hεx
    · rw [max_eq_right (sub_nonpos.mpr hxε), zero_div, sub_zero, abs_of_nonneg x.2.1]
      exact hxε
    · rw [max_eq_left (sub_nonneg.mpr hεx)]
      have heq : (x : ℝ) - ((x : ℝ) - ε) / (1 - ε) = ε * (1 - (x : ℝ)) / (1 - ε) := by
        field_simp [h1ε.ne']
        ring
      have hnn : 0 ≤ ε * (1 - (x : ℝ)) / (1 - ε) :=
        div_nonneg (mul_nonneg hε.1.le (sub_nonneg.mpr x.2.2)) h1ε.le
      rw [heq, abs_of_nonneg hnn, div_le_iff₀ h1ε]
      nlinarith [x.2.2, hε.1]
  · let xε : unitInterval := ⟨ε, hε.1.le, hε.2.le⟩
    have hle := ContinuousMap.norm_coe_le_norm (equalityCurve - truncLorenzCurve ε) xε
    simpa [xε, abs_of_pos hε.1] using hle

/-- Every tail integral $\int_\varepsilon^1 w(u)\,du$ is integrable for $x > 0$, bounded by
$C_w / x$ (lines 429–430 and 467). -/
theorem integrableOn_weight_Ioo_of_pos {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn w (Set.Ioo x 1) MeasureTheory.volume := by
  rcases le_or_gt 1 x with hx1 | hx1
  · simp [Set.Ioo_eq_empty (not_lt.mpr hx1)]
  · have hsub : Set.Ioo x 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hx.le le_rfl
    have hmeas : AEStronglyMeasurable w (volume.restrict (Set.Ioo x 1)) :=
      (hw.contDiffOn.continuousOn.mono hsub).aestronglyMeasurable measurableSet_Ioo
    refine ((hw.moment_integrable.mono_set hsub).const_mul (1 / x)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hw_pos : 0 ≤ w u := (hw.pos u (hsub hu)).le
    rw [Real.norm_of_nonneg hw_pos]
    have h1 : x * w u ≤ u * w u := mul_le_mul_of_nonneg_right hu.1.le hw_pos
    calc
      w u = (1 / x) * (x * w u) := by field_simp [hx.ne']
      _ ≤ (1 / x) * (u * w u) := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hx.le)

/-- Difference-quotient lower bound on $L_\varepsilon$:
$\frac{U_w(E) - U_w(L_\varepsilon)}{\|E - L_\varepsilon\|_\infty} \ge
\int_\varepsilon^1 w(u)\,du - C_w$ (lines 432–440). -/
theorem diffQuotient_truncLorenzCurve_ge {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ u in Set.Ioo ε 1, w u) - weightMomentConst w ≤
      (weightedEval w equalityCurve - weightedEval w (truncLorenzCurve ε)) /
        ‖equalityCurve - truncLorenzCurve ε‖ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hLε := truncLorenzCurve_mem_lorenzDomain hε
  have hintE := integrableOn_mul_extendIcc_of_mem_lorenzDomain hw equalityCurve_mem_lorenzDomain
  have hintL := integrableOn_mul_extendIcc_of_mem_lorenzDomain hw hLε
  have hsub_set : Set.Ioo ε 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hε.1.le le_rfl
  have hint_diff : IntegrableOn
      (fun u ↦ w u * (extendIcc equalityCurve u - extendIcc (truncLorenzCurve ε) u))
      (Set.Ioo 0 1) volume :=
    (hintE.sub hintL).congr_fun (fun _ _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioo
  have htail_le : ∫ u in Set.Ioo ε 1,
        w u * (extendIcc equalityCurve u - extendIcc (truncLorenzCurve ε) u) ≤
      weightedEval w equalityCurve - weightedEval w (truncLorenzCurve ε) := by
    rw [weightedEval_def, weightedEval_def, ← integral_sub hintE hintL,
      setIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ (mul_sub _ _ _).symm)]
    refine setIntegral_mono_set hint_diff ?_ hsub_set.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_Icc := Set.Ioo_subset_Icc_self hu
    rw [extendIcc_equalityCurve_of_mem hu_Icc]
    exact mul_nonneg (hw.pos u hu).le
      (sub_nonneg.mpr (extendIcc_nonneg_and_le_of_mem_lorenzDomain hLε hu_Icc).2)
  have htail_eq : ∫ u in Set.Ioo ε 1,
        w u * (extendIcc equalityCurve u - extendIcc (truncLorenzCurve ε) u) =
      (ε / (1 - ε)) * ∫ u in Set.Ioo ε 1, (1 - u) * w u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hε.1.le hu.1.le, hu.2.le⟩
    rw [extendIcc_equalityCurve_of_mem hu_Icc, extendIcc_truncLorenzCurve_of_mem ε hu_Icc,
      max_eq_left (sub_nonneg.mpr hu.1.le)]
    field_simp [h1ε.ne']
    ring
  have hint_w := integrableOn_weight_Ioo_of_pos hw hε.1
  have hint_uw := hw.moment_integrable.mono_set hsub_set
  have h1u_nn : 0 ≤ ∫ u in Set.Ioo ε 1, (1 - u) * w u :=
    setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      mul_nonneg (sub_nonneg.mpr hu.2.le) (hw.pos u (hsub_set hu)).le
  have h1u_eq : ∫ u in Set.Ioo ε 1, (1 - u) * w u =
      (∫ u in Set.Ioo ε 1, w u) - ∫ u in Set.Ioo ε 1, u * w u := by
    have heq : Set.EqOn (fun u ↦ (1 - u) * w u) (fun u ↦ w u - u * w u) (Set.Ioo ε 1) :=
      fun u _ ↦ by ring
    rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_sub hint_w hint_uw]
  have huw_le : ∫ u in Set.Ioo ε 1, u * w u ≤ weightMomentConst w := by
    refine setIntegral_mono_set hw.moment_integrable ?_ hsub_set.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg hu.1.le (hw.pos u hu).le
  rw [norm_equalityCurve_sub_truncLorenzCurve hε, le_div_iff₀ hε.1]
  have hfac : ε * ∫ u in Set.Ioo ε 1, (1 - u) * w u ≤
      (ε / (1 - ε)) * ∫ u in Set.Ioo ε 1, (1 - u) * w u := by
    have h1_le : 1 ≤ 1 / (1 - ε) := (one_le_div h1ε).mpr (by linarith [hε.1])
    calc
      ε * ∫ u in Set.Ioo ε 1, (1 - u) * w u
          = ε * (1 * ∫ u in Set.Ioo ε 1, (1 - u) * w u) := by ring
      _ ≤ ε * ((1 / (1 - ε)) * ∫ u in Set.Ioo ε 1, (1 - u) * w u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le h1u_nn) hε.1.le
      _ = (ε / (1 - ε)) * ∫ u in Set.Ioo ε 1, (1 - u) * w u := by ring
  rw [htail_eq] at htail_le
  have hstep : ε * ((∫ u in Set.Ioo ε 1, w u) - weightMomentConst w) ≤
      ε * ∫ u in Set.Ioo ε 1, (1 - u) * w u := by
    rw [h1u_eq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left huw_le _) hε.1.le
  linarith

/-- For a singular weight $w$, the tail integral $\int_\varepsilon^1 w(u)\,du$ diverges to $+\infty$
as $\varepsilon \downarrow 0$ (lines 440–442). -/
theorem tendsto_tailIntegral_atTop_of_isSingularWeight {w : ℝ → ℝ} (hw : IsSingularWeight w) :
    Tendsto (fun ε : ℝ ↦ ∫ u in Set.Ioo ε 1, w u) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro B
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hall_le : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∫ u in Set.Ioo δ 1, w u ≤ max B 0 := by
    intro δ hδ
    have hfreq := hnot.and_eventually
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ.1)))
    obtain ⟨ε, hε_lt, hε_gt0, hεδ⟩ := hfreq.exists
    push Not at hε_lt
    have hsub : Set.Ioo δ 1 ⊆ Set.Ioo ε 1 := Set.Ioo_subset_Ioo hεδ.le le_rfl
    have hmono : ∫ u in Set.Ioo δ 1, w u ≤ ∫ u in Set.Ioo ε 1, w u := by
      refine setIntegral_mono_set (integrableOn_weight_Ioo_of_pos hw.toIsAdmissibleWeight hε_gt0)
        ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (hw.pos u ⟨lt_trans hε_gt0 hu.1, hu.2⟩).le
    exact le_trans hmono (le_trans hε_lt.le (le_max_left B 0))
  let a : ℕ → ℝ := fun n ↦ (1 / 2) * (1 / ((n : ℝ) + 1))
  have ha_pos : ∀ n : ℕ, a n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp [a]
    refine ⟨by positivity, ?_⟩
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  have hfi : ∀ n : ℕ, IntegrableOn w (Set.Ioc (a n) 1) volume := fun n ↦
    integrableOn_Ioc_iff_Ioo.mpr
      (integrableOn_weight_Ioo_of_pos hw.toIsAdmissibleWeight (ha_pos n).1)
  have hbound : ∀ᶠ n in atTop, (∫ u in Set.Ioc (a n) 1, ‖w u‖) ≤ max B 0 := by
    refine Eventually.of_forall fun n ↦ ?_
    rw [integral_Ioc_eq_integral_Ioo]
    have heq : ∫ u in Set.Ioo (a n) 1, ‖w u‖ = ∫ u in Set.Ioo (a n) 1, w u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
        Real.norm_of_nonneg (hw.pos u ⟨lt_trans (ha_pos n).1 hu.1, hu.2⟩).le
    rw [heq]
    exact hall_le (a n) (ha_pos n)
  have hint_Ioc : IntegrableOn w (Set.Ioc 0 1) volume :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hfi ha_lim hbound
  exact hw.not_integrable (integrableOn_Ioc_iff_Ioo.mp hint_Ioc)

/-- Blow-up of the difference quotient
$\frac{U_w(E) - U_w(L_\varepsilon)}{\|E - L_\varepsilon\|_\infty} \to +\infty$ as
$\varepsilon \downarrow 0$ for any singular weight $w$ (lines 434–443). -/
theorem tendsto_diffQuotient_truncLorenzCurve_atTop {w : ℝ → ℝ} (hw : IsSingularWeight w) :
    Tendsto (fun ε : ℝ ↦
      (weightedEval w equalityCurve - weightedEval w (truncLorenzCurve ε)) /
        ‖equalityCurve - truncLorenzCurve ε‖) (𝓝[>] 0) atTop := by
  have hlim := (tendsto_tailIntegral_atTop_of_isSingularWeight hw).atTop_add
    (tendsto_const_nhds (x := -weightMomentConst w))
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε hε0 hε1
  simpa [sub_eq_add_neg] using diffQuotient_truncLorenzCurve_ge hw.toIsAdmissibleWeight ⟨hε0, hε1⟩

/-- For any singular weight $w$, $U_w$ admits no global uniform-norm Lipschitz bound on
$\mathcal{L}$ (lines 446–449). -/
theorem not_exists_lipschitz_weightedEval_of_isSingularWeight {w : ℝ → ℝ}
    (hw : IsSingularWeight w) :
    ¬∃ C : ℝ, ∀ L ∈ LorenzDomain, ∀ M ∈ LorenzDomain,
      |weightedEval w L - weightedEval w M| ≤ C * ‖L - M‖ := by
  rintro ⟨C, hC⟩
  have hlim := tendsto_diffQuotient_truncLorenzCurve_atTop hw
  have hev := (tendsto_atTop.mp hlim (C + 1)).and
    (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))))
  obtain ⟨ε, hge, hε0, hε1⟩ := hev.exists
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, hε1⟩
  have hlip := hC equalityCurve equalityCurve_mem_lorenzDomain
    (truncLorenzCurve ε) (truncLorenzCurve_mem_lorenzDomain hε)
  have hnorm_pos : 0 < ‖equalityCurve - truncLorenzCurve ε‖ := by
    rw [norm_equalityCurve_sub_truncLorenzCurve hε]; exact hε0
  have hquot_le :
      (weightedEval w equalityCurve - weightedEval w (truncLorenzCurve ε)) /
        ‖equalityCurve - truncLorenzCurve ε‖ ≤ C := by
    rw [div_le_iff₀ hnorm_pos]
    exact le_trans (le_abs_self _) hlip
  linarith

/-- For any singular weight $w$, `weightedOrder w` is not represented on $\mathcal{L}$ by the
Lorenz-area functional `lorenzArea` (lines 394–408 and 449–450). -/
theorem not_representsOn_lorenzArea_of_isSingularWeight {w : ℝ → ℝ} (hw : IsSingularWeight w) :
    ¬RepresentsOn LorenzDomain (weightedOrder w) lorenzArea := by
  intro hRepA
  have hQ_ne : quadLorenzCurve ≠ equalityCurve := by
    intro h
    have hval := congr_arg (fun f : C(unitInterval, ℝ) ↦ f ⟨1 / 2, by norm_num⟩) h
    norm_num [quadLorenzCurve_apply, equalityCurve_apply] at hval
  have hUQ := weightedEval_lt_equalityCurve_of_ne hw.toIsAdmissibleWeight
    quadLorenzCurve_mem_strictLorenzDomain.1 hQ_ne
  obtain ⟨c₀, c₁, hc₁_pos, h_aff⟩ := affine_uniqueness_on_convex convex_lorenzDomain
    (representsOn_weightedEval w) (isAffineOn_weightedEval_lorenzDomain hw.toIsAdmissibleWeight)
    hRepA (isAffineOn_lorenzArea LorenzDomain)
    quadLorenzCurve_mem_strictLorenzDomain.1 equalityCurve_mem_lorenzDomain hUQ
  refine not_exists_lipschitz_weightedEval_of_isSingularWeight hw ⟨c₁, fun L hL M hM ↦ ?_⟩
  rw [h_aff L hL, h_aff M hM, show c₀ + c₁ * lorenzArea L - (c₀ + c₁ * lorenzArea M) =
    c₁ * (lorenzArea L - lorenzArea M) by ring, abs_mul, abs_of_pos hc₁_pos]
  exact mul_le_mul_of_nonneg_left (abs_lorenzArea_sub_le L M) hc₁_pos.le

/-- The singular power weight family $w_p(u) := u^{-p}$ for $1 \le p < 2$ (lines 309–312). -/
noncomputable def singularPowerWeight (p : ℝ) (u : ℝ) : ℝ :=
  u ^ (-p)

theorem singularPowerWeight_def (p : ℝ) (u : ℝ) :
    singularPowerWeight p u = u ^ (-p) :=
  rfl

/-- Explicit moment $\int_0^1 u\,w_p(u)\,du = \frac{1}{2 - p}$ for $1 \le p < 2$ (line 316). -/
theorem moment_singularPowerWeight {p : ℝ} (hp : p ∈ Set.Ico (1 : ℝ) 2) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u * singularPowerWeight p u = 1 / (2 - p) := by
  have heq : Set.EqOn (fun u : ℝ ↦ u * singularPowerWeight p u)
      (fun u : ℝ ↦ u ^ (1 - p)) (Set.Ioo 0 1) := fun u hu ↦ by
    dsimp only
    rw [singularPowerWeight_def, sub_eq_add_neg, Real.rpow_add hu.1, Real.rpow_one]
  rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith [hp.2] : -1 < 1 - p))]
  have h2p : 1 - p + 1 = 2 - p := by ring
  rw [h2p, Real.one_rpow, Real.zero_rpow (by linarith [hp.2] : 2 - p ≠ 0), sub_zero]

/-- For every $p \in [1, 2)$, $w_p(u) = u^{-p}$ is a singular weight (lines 313–317). -/
theorem isSingularWeight_singularPowerWeight {p : ℝ} (hp : p ∈ Set.Ico (1 : ℝ) 2) :
    IsSingularWeight (singularPowerWeight p) where
  contDiffOn := fun u hu ↦ (Real.contDiffAt_rpow_const_of_ne hu.1.ne').contDiffWithinAt
  pos u hu := Real.rpow_pos_of_pos hu.1 (-p)
  moment_integrable := by
    have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (1 - p)) (Set.Ioo 0 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [hp.2])
    refine hrpow.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [singularPowerWeight_def, sub_eq_add_neg, Real.rpow_add hu.1, Real.rpow_one]
  not_integrable := by
    rw [show singularPowerWeight p = fun u : ℝ ↦ u ^ (-p) from rfl,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith [hp.1]

/-! ### 2. Subsection 2.2: Tail Kernel $H$ and Horizontal-Slice Identity in Inverse Coordinates -/

/-- The tail weight kernel $H(x) := \int_x^1 w(u)\,du$ for $x \in (0, 1]$ and $0$ otherwise
(lines 464–468). -/
noncomputable def tailWeightKernel (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ioc (0 : ℝ) 1 then ∫ u in Set.Ioo x 1, w u else 0

theorem tailWeightKernel_def (w : ℝ → ℝ) (x : ℝ) :
    tailWeightKernel w x = if x ∈ Set.Ioc (0 : ℝ) 1 then ∫ u in Set.Ioo x 1, w u else 0 :=
  rfl

theorem tailWeightKernel_of_mem_Ioc (w : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    tailWeightKernel w x = ∫ u in Set.Ioo x 1, w u := by
  simp [tailWeightKernel, hx]

@[simp]
theorem tailWeightKernel_zero (w : ℝ → ℝ) : tailWeightKernel w 0 = 0 := by
  simp [tailWeightKernel]

@[simp]
theorem tailWeightKernel_one (w : ℝ → ℝ) : tailWeightKernel w 1 = 0 := by
  simp [tailWeightKernel]

theorem tailWeightKernel_nonneg {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) (x : ℝ) :
    0 ≤ tailWeightKernel w x := by
  dsimp [tailWeightKernel]
  split_ifs with hx
  · exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      (hw.pos u ⟨lt_trans hx.1 hu.1, hu.2⟩).le
  · exact le_rfl

/-- Upper bound $H(x) \le \frac{1}{x} \int_x^1 u\,w(u)\,du \le C_w / x$ for $x \in (0, 1]$
(lines 467 and 471–473). -/
theorem tailWeightKernel_le_div_tailMoment {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    tailWeightKernel w x ≤ (1 / x) * ∫ u in Set.Ioo x 1, u * w u := by
  rw [tailWeightKernel_of_mem_Ioc w hx, ← integral_const_mul]
  have hsub : Set.Ioo x 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hx.1.le le_rfl
  refine setIntegral_mono_on (integrableOn_weight_Ioo_of_pos hw hx.1)
    ((hw.moment_integrable.mono_set hsub).const_mul (1 / x)) measurableSet_Ioo fun u hu ↦ ?_
  have hw_nn : 0 ≤ w u := (hw.pos u (hsub hu)).le
  calc
    w u = (1 / x) * (x * w u) := by field_simp [hx.1.ne']
    _ ≤ (1 / x) * (u * w u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu.1.le hw_nn)
            (one_div_nonneg.mpr hx.1.le)

theorem tailWeightKernel_le_moment_div {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    tailWeightKernel w x ≤ weightMomentConst w / x := by
  have hsub : Set.Ioo x 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo hx.1.le le_rfl
  have hmono : ∫ u in Set.Ioo x 1, u * w u ≤ weightMomentConst w := by
    refine setIntegral_mono_set hw.moment_integrable ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg hu.1.le (hw.pos u hu).le
  calc
    tailWeightKernel w x ≤ (1 / x) * ∫ u in Set.Ioo x 1, u * w u :=
      tailWeightKernel_le_div_tailMoment hw hx
    _ ≤ (1 / x) * weightMomentConst w :=
      mul_le_mul_of_nonneg_left hmono (one_div_nonneg.mpr hx.1.le)
    _ = weightMomentConst w / x := by ring

/-- Left continuity $\lim_{x \uparrow 1} H(x) = 0$ at $1$ (lines 471–475). -/
theorem tendsto_tailWeightKernel_nhdsLT_one {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    Tendsto (tailWeightKernel w) (𝓝[<] 1) (𝓝 0) := by
  have h_mom : Tendsto (fun x : ℝ ↦ ∫ u in Set.Ioo x 1, u * w u) (𝓝[<] 1) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in Set.Ioo (0 : ℝ) 1, (0 : ℝ) := by simp
    have h_ind : Tendsto
        (fun x : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, (Set.Ioo x 1).indicator (fun u ↦ u * w u) u)
        (𝓝[<] 1) (𝓝 0) := by
      nth_rw 2 [h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ u * w u) ?_ ?_
        hw.moment_integrable ?_
      · exact Eventually.of_forall fun x ↦
          ((continuousOn_id.mul hw.contDiffOn.continuousOn).aestronglyMeasurable
            measurableSet_Ioo).indicator measurableSet_Ioo
      · refine Eventually.of_forall fun x ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        refine (norm_indicator_le_norm_self (fun u ↦ u * w u) u).trans ?_
        rw [Real.norm_of_nonneg (mul_nonneg hu.1.le (hw.pos u hu).le)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu.2)] with x (hux : u < x)
        exact (Set.indicator_of_notMem (fun h : u ∈ Set.Ioo x 1 ↦ not_lt_of_ge h.1.le hux) _).symm
    refine h_ind.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx1 hx0
    rw [setIntegral_indicator measurableSet_Ioo, Set.Ioo_inter_Ioo, max_eq_right hx0.le, min_self]
  refine squeeze_zero' ?_ ?_ (by simpa using h_mom.const_mul (2 : ℝ))
  · exact Eventually.of_forall fun x ↦ tailWeightKernel_nonneg hw x
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with x (hx1 : x < 1) (hx_half : 1 / 2 < x)
    have hx_Ioc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hx_half, hx1.le⟩
    have hnn : 0 ≤ ∫ u in Set.Ioo x 1, u * w u :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦
        mul_nonneg (lt_trans hx_Ioc.1 hu.1).le (hw.pos u ⟨lt_trans hx_Ioc.1 hu.1, hu.2⟩).le
    have h1x : 1 / x ≤ 2 := by
      rw [div_le_iff₀ hx_Ioc.1]
      linarith
    exact (tailWeightKernel_le_div_tailMoment hw hx_Ioc).trans
      (mul_le_mul_of_nonneg_right h1x hnn)

/-- First derivative $H'(x) = -w(x)$ on $(0, 1)$ (line 475). -/
theorem hasDerivAt_tailWeightKernel {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (tailWeightKernel w) (-w x) x := by
  let a : ℝ := x / 2
  let m : ℝ := (x + 1) / 2
  have ha0 : 0 < a := half_pos hx.1
  have hax : a < x := half_lt_self hx.1
  have hxm : x < m := by dsimp [m]; linarith [hx.2]
  have hm1 : m < 1 := by dsimp [m]; linarith [hx.2]
  have ham : a ≤ m := (lt_trans hax hxm).le
  have hsub_am : Set.Icc a m ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun u hu ↦ ⟨lt_of_lt_of_le ha0 hu.1, lt_of_le_of_lt hu.2 hm1⟩
  let wClamp : ℝ → ℝ := fun u ↦ w (Set.projIcc a m ham u)
  have hwClamp_cont : Continuous wClamp :=
    (continuousOn_iff_continuous_domRestrict.mp (hw.contDiffOn.continuousOn.mono hsub_am)).comp
      continuous_projIcc
  have hwx : wClamp x = w x := by
    dsimp [wClamp]
    rw [Set.projIcc_of_mem ham ⟨hax.le, hxm.le⟩]
  have hderiv_aux :
      HasDerivAt (fun y ↦ -(∫ u in m..y, wClamp u) + ∫ u in Set.Ioo m 1, w u) (-w x) x := by
    have h1 := (hwClamp_cont.integral_hasStrictDerivAt m x).hasDerivAt.neg
    rw [hwx] at h1
    simpa using h1.add_const (∫ u in Set.Ioo m 1, w u)
  refine hderiv_aux.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hax hxm] with y hy
  have hy_Ioc : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_trans ha0 hy.1, (lt_trans hy.2 hm1).le⟩
  rw [tailWeightKernel_of_mem_Ioc w hy_Ioc, ← integral_Ioc_eq_integral_Ioo]
  have hunion : Set.Ioc y 1 = Set.Ioc y m ∪ Set.Ioc m 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc hy.2.le hm1.le).symm
  have hint_y1 : IntegrableOn w (Set.Ioc y 1) volume :=
    integrableOn_Ioc_iff_Ioo.mpr (integrableOn_weight_Ioo_of_pos hw hy_Ioc.1)
  have hint_ym : IntegrableOn w (Set.Ioc y m) volume :=
    hint_y1.mono_set (Set.Ioc_subset_Ioc_right hm1.le)
  have hint_m1 : IntegrableOn w (Set.Ioc m 1) volume :=
    hint_y1.mono_set (Set.Ioc_subset_Ioc_left hy.2.le)
  rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    hint_ym hint_m1, integral_Ioc_eq_integral_Ioo (x := m) (y := 1),
    ← intervalIntegral.integral_of_le hy.2.le]
  congr 1
  rw [← intervalIntegral.integral_symm m y (f := wClamp)]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hy.2.le] at hu
  dsimp [wClamp]
  rw [Set.projIcc_of_mem ham ⟨le_trans hy.1.le hu.1, hu.2⟩]

theorem deriv_tailWeightKernel {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (tailWeightKernel w) x = -w x :=
  (hasDerivAt_tailWeightKernel hw hx).deriv

/-- Differentiability of $-w$ on $(0, 1)$ with derivative $-w'(x)$ (line 475). -/
theorem hasDerivAt_neg_weight {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ -w y) (-deriv w x) x :=
  (((hw.contDiffOn.differentiableOn one_ne_zero).differentiableAt
    (isOpen_Ioo.mem_nhds hx)).hasDerivAt).neg

theorem hasDerivAt_deriv_tailWeightKernel {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (tailWeightKernel w)) (-deriv w x) x := by
  refine (hasDerivAt_neg_weight hw hx).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact deriv_tailWeightKernel hw hy

theorem iteratedDeriv_two_tailWeightKernel {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (tailWeightKernel w) x = -deriv w x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_tailWeightKernel hw hx).deriv

/-- $C^2((0, 1))$ regularity of $H = \text{tailWeightKernel } w$ (line 475). -/
theorem contDiffOn_tailWeightKernel {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    ContDiffOn ℝ 2 (tailWeightKernel w) (Set.Ioo 0 1) := by
  change ContDiffOn ℝ ((1 : ℕ) + 1) (tailWeightKernel w) (Set.Ioo 0 1)
  rw [contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hasDerivAt_tailWeightKernel hw hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact hw.contDiffOn.neg.congr fun x hx ↦ by
    rw [derivWithin_of_isOpen isOpen_Ioo hx, deriv_tailWeightKernel hw hx]

/-- The inverse-domain integral functional $J_H(F) := \int_0^1 H(F(t))\,dt$ (equation (2),
line 512). -/
noncomputable def dualKernelEval (w : ℝ → ℝ) (F : C(unitInterval, ℝ)) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, tailWeightKernel w (extendIcc F t)

theorem dualKernelEval_def (w : ℝ → ℝ) (F : C(unitInterval, ℝ)) :
    dualKernelEval w F = ∫ t in Set.Ioo (0 : ℝ) 1, tailWeightKernel w (extendIcc F t) :=
  rfl

private theorem extendIcc_mem_Ioo_of_invertible {f : C(unitInterval, ℝ)}
    (hf : f 0 = 0 ∧ f 1 = 1 ∧ StrictMono f) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    extendIcc f t ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht_Icc := Set.Ioo_subset_Icc_self ht
  rw [extendIcc_of_mem f ht_Icc]
  refine ⟨?_, ?_⟩
  · rw [← hf.1]
    exact hf.2.2 (Subtype.coe_lt_coe.mp ht.1)
  · rw [← hf.2.1]
    exact hf.2.2 (Subtype.coe_lt_coe.mp ht.2)

/-- Horizontal-slice identity (equation (1), lines 477–502) and integrability of
$t \mapsto H(F(t))$ for $L \in \mathcal{L}^\uparrow$ and $F = L^{-1}$. -/
theorem integrableOn_and_weightedEval_eq_dualKernelIntegral {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {L : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) :
    IntegrableOn (fun t ↦ tailWeightKernel w (extendIcc (curveInv L) t)) (Set.Ioo 0 1)
        MeasureTheory.volume ∧
      weightedEval w L = dualKernelEval w (curveInv L) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F := curveInv L
  have hinvL := invertible_of_mem_strictLorenzDomain hL
  have hF := curveInv_mem_inverseLorenzDomain hL
  have hinvF := invertible_of_mem_inverseLorenzDomain hF
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ extendIcc L p.1}
  let K : ℝ × ℝ → ℝ := S.indicator (fun p ↦ w p.1)
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_snd ((continuous_extendIcc L).measurable.comp measurable_fst)
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    have hw_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1) (μ.prod μ) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hw.contDiffOn.continuousOn.comp continuousOn_fst
        (fun p (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ↦ hp.1)).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo)
    exact hw_prod.indicator hS_meas
  have hK_nonneg : ∀ p : ℝ × ℝ, p.1 ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ K p := fun p hp ↦
    Set.indicator_nonneg (fun _ _ ↦ (hw.pos p.1 hp).le) p
  have h_slice_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun t ↦ K (u, t)) μ ∧ ∫ t, K (u, t) ∂μ = w u * extendIcc L u := by
    intro u hu
    have hLu := extendIcc_mem_Ioo_of_invertible hinvL hu
    have h_eq_on : Set.EqOn (fun t ↦ K (u, t))
        ((Set.Ioc 0 (extendIcc L u)).indicator (fun _ ↦ w u)) (Set.Ioo 0 1) := by
      intro t ht
      simp only [K, S, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioc]
      by_cases htle : t ≤ extendIcc L u
      · have hm : 0 < t ∧ t ≤ extendIcc L u := ⟨ht.1, htle⟩
        simp [htle, hm]
      · simp [htle]
    have hint : Integrable (fun t ↦ K (u, t)) μ := by
      have hconst : IntegrableOn (fun _ : ℝ ↦ w u) (Set.Ioo 0 1) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      exact (hconst.indicator measurableSet_Ioc).congr_fun h_eq_on.symm measurableSet_Ioo
    have hint_val : ∫ t, K (u, t) ∂μ = w u * extendIcc L u := by
      have hsub_u : Set.Ioc 0 (extendIcc L u) ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hLu.2⟩
      dsimp [μ]
      rw [setIntegral_congr_fun measurableSet_Ioo h_eq_on,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right hsub_u]
      simp [Real.volume_real_Ioc_of_le hLu.1.le, mul_comm]
    exact ⟨hint, hint_val⟩
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (h_slice_u u hu).1
    · refine (integrableOn_mul_extendIcc_of_mem_lorenzDomain hw hL.1).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [← (h_slice_u u hu).2]
      exact integral_congr_ae (Eventually.of_forall fun t ↦
        (Real.norm_of_nonneg (hK_nonneg (u, t) hu)).symm)
  have h_slice_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u, K (u, t) ∂μ = tailWeightKernel w (extendIcc F t) := by
    intro t ht
    have hFt := extendIcc_mem_Ioo_of_invertible hinvF ht
    have hLFt : extendIcc L (extendIcc F t) = t :=
      extendIcc_extendIcc_curveInv hinvL (Set.Ioo_subset_Icc_self ht)
    have hmonoL := strictMonoOn_extendIcc hL.2
    have h_eq_on : Set.EqOn (fun u ↦ K (u, t))
        ((Set.Ico (extendIcc F t) 1).indicator w) (Set.Ioo 0 1) := by
      intro u hu
      have hiff : t ≤ extendIcc L u ↔ extendIcc F t ≤ u := by
        nth_rw 1 [← hLFt]
        exact hmonoL.le_iff_le (Set.Ioo_subset_Icc_self hFt) (Set.Ioo_subset_Icc_self hu)
      simp only [K, S, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ico]
      by_cases htle : t ≤ extendIcc L u
      · have hm : extendIcc F t ≤ u ∧ u < 1 := ⟨hiff.mp htle, hu.2⟩
        simp [htle, hm]
      · have hnot : ¬(extendIcc F t ≤ u ∧ u < 1) := fun hm ↦ htle (hiff.mpr hm.1)
        simp [htle, hnot]
    have hsub_t : Set.Ico (extendIcc F t) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun x hx ↦ ⟨lt_of_lt_of_le hFt.1 hx.1, hx.2⟩
    dsimp [μ]
    rw [setIntegral_congr_fun measurableSet_Ioo h_eq_on,
      setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_self_of_subset_right hsub_t,
      integral_Ico_eq_integral_Ioo, ← tailWeightKernel_of_mem_Ioc w ⟨hFt.1, hFt.2.le⟩]
  have hint_H : IntegrableOn (fun t ↦ tailWeightKernel w (extendIcc F t))
      (Set.Ioo 0 1) volume := by
    have hint_norm := hK_int.integral_norm_prod_right
    refine hint_norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← h_slice_t t ht]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.norm_of_nonneg (hK_nonneg (u, t) hu)
  refine ⟨hint_H, ?_⟩
  have hswap := integral_integral_swap (μ := μ) (ν := μ) (f := fun u t ↦ K (u, t)) hK_int
  have hlhs : ∫ u, (∫ t, K (u, t) ∂μ) ∂μ = weightedEval w L := by
    rw [weightedEval_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ (h_slice_u u hu).2
  have hrhs : ∫ t, (∫ u, K (u, t) ∂μ) ∂μ = dualKernelEval w F := by
    rw [dualKernelEval_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ h_slice_t t ht
  exact hlhs.symm.trans (hswap.trans hrhs)

/-- **Horizontal-slice identity (1)** (lines 477–502): for any admissible weight $w$ and
$L \in \mathcal{L}^\uparrow$, $U_w(L) = J_H(L^{-1})$. -/
theorem weightedEval_eq_dualKernelIntegral {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {L : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) :
    weightedEval w L = dualKernelEval w (curveInv L) :=
  (integrableOn_and_weightedEval_eq_dualKernelIntegral hw hL).2

theorem integrableOn_tailWeightKernel_of_mem_inverseLorenzDomain {w : ℝ → ℝ}
    (hw : IsAdmissibleWeight w) {F : C(unitInterval, ℝ)} (hF : F ∈ InverseLorenzDomain) :
    IntegrableOn (fun t ↦ tailWeightKernel w (extendIcc F t))
      (Set.Ioo 0 1) MeasureTheory.volume := by
  have hL : curveInv F ∈ StrictLorenzDomain := curveInv_mem_strictLorenzDomain hF
  simpa [curveInv_curveInv_of_mem_inverseLorenzDomain hF] using
    (integrableOn_and_weightedEval_eq_dualKernelIntegral hw hL).1

theorem dualKernelEval_eq_weightedEval_curveInv {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    {F : C(unitInterval, ℝ)} (hF : F ∈ InverseLorenzDomain) :
    dualKernelEval w F = weightedEval w (curveInv F) := by
  have h := weightedEval_eq_dualKernelIntegral hw (curveInv_mem_strictLorenzDomain hF)
  rw [curveInv_curveInv_of_mem_inverseLorenzDomain hF] at h
  exact h.symm

/-- On the inverse domain $Y$, the transported preorder `dualTransportRel (weightedOrder w)` is
represented by $J_H = \text{dualKernelEval } w$ (lines 503–515). -/
theorem representsOn_dualKernelEval_inverseLorenzDomain {w : ℝ → ℝ} (hw : IsAdmissibleWeight w) :
    RepresentsOn InverseLorenzDomain (dualTransportRel (weightedOrder w)) (dualKernelEval w) := by
  intro F G hF hG
  rw [dualTransportRel_iff, weightedOrder_iff,
    dualKernelEval_eq_weightedEval_curveInv hw hF,
    dualKernelEval_eq_weightedEval_curveInv hw hG]

/-- Indifference fiber constraint (equation (3), lines 522–530): for any affine representation pair
`reps : AffineReps (weightedOrder w)` and $F, G \in Y$, equality $\mathscr{A}(F) = \mathscr{A}(G)$
forces $J_H(F) = J_H(G)$. -/
theorem dualKernelEval_eq_of_W_Y_eq {w : ℝ → ℝ} (hw : IsAdmissibleWeight w)
    (reps : AffineReps (weightedOrder w)) {F G : C(unitInterval, ℝ)}
    (hF : F ∈ InverseLorenzDomain) (hG : G ∈ InverseLorenzDomain)
    (hW : reps.W_Y F = reps.W_Y G) :
    dualKernelEval w F = dualKernelEval w G := by
  have hFG : dualTransportRel (weightedOrder w) F G := (reps.represents_W_Y hF hG).mpr hW.ge
  have hGF : dualTransportRel (weightedOrder w) G F := (reps.represents_W_Y hG hF).mpr hW.le
  exact le_antisymm
    ((representsOn_dualKernelEval_inverseLorenzDomain hw hG hF).mp hGF)
    ((representsOn_dualKernelEval_inverseLorenzDomain hw hF hG).mp hFG)

end Papers.arxiv_2610_40312
