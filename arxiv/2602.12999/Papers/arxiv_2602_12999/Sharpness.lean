module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Borrelli, Jean-Baptiste Follet,
   Boris Thibert, "Submanifolds of class $C^{1,α}$ and sets with positive $μ$-reach",
   arXiv:2602.12999 (v1), https://arxiv.org/abs/2602.12999v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2602_12999.SharpnessMedial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharpness of the Critical Function Asymptotics on $\mathcal{C}_\alpha$

This module formalizes Section 5 of Borrelli–Follet–Thibert (*Submanifolds of class $C^{1,\alpha}$
and sets with positive $\mu$-reach*, arXiv:2602.12999v1): the parametric formula for the critical
function of $\mathcal{C}_\alpha = \{(t, |t|^{1+\alpha}) \mid t \in \mathbb{R}\}$, its sharp
asymptotic expansion as $d \to 0^+$, the boundary-case counterexample at $\alpha = 0$, the
differentiability and derivative asymptotics of the critical function on $(0, \infty)$, and the
derivative trichotomy at $d = 0$ across $\alpha \in (0, 1/3)$, $\alpha = 1/3$, and
$\alpha \in (1/3, 1)$. All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter Asymptotics

/-! ### Parametric distance along the medial axis of $\mathcal{C}_\alpha$ -/

/-- The distance parameter $\tilde{d}_\alpha(t) = t \sqrt{1 + ((1 + \alpha) t^\alpha)^{-2}}$
from the medial-axis point $(0, h_\alpha(t))$ to $\mathcal{C}_\alpha$. -/
noncomputable def sharpParamDist (α t : ℝ) : ℝ :=
  t * Real.sqrt (1 + ((1 + α) * t ^ α)⁻¹ ^ 2)

/-- Unfolding formula for `sharpParamDist`. -/
lemma sharpParamDist_def (α : ℝ) :
    sharpParamDist α = fun t ↦ t * Real.sqrt (1 + ((1 + α) * t ^ α)⁻¹ ^ 2) := by rfl

/-- Evaluation formula for `sharpParamDist`. -/
@[simp]
lemma sharpParamDist_apply (α t : ℝ) :
    sharpParamDist α t = t * Real.sqrt (1 + ((1 + α) * t ^ α)⁻¹ ^ 2) := by rfl

/-- Equivalent square-root form $\tilde{d}_\alpha(t) = \sqrt{t^2 + (t^{1-\alpha}/(1+\alpha))^2}$
for $t > 0$. -/
lemma sharpParamDist_eq_sqrt {α t : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (ht : 0 < t) :
    sharpParamDist α t = Real.sqrt (t ^ 2 + (t ^ (1 - α) / (1 + α)) ^ 2) := by
  simp only [sharpParamDist_apply]
  rw [show t * Real.sqrt (1 + ((1 + α) * t ^ α)⁻¹ ^ 2) =
      Real.sqrt (t ^ 2) * Real.sqrt (1 + ((1 + α) * t ^ α)⁻¹ ^ 2) by rw [Real.sqrt_sq ht.le],
    ← Real.sqrt_mul (sq_nonneg t)]
  congr 1
  have h1a : (1 : ℝ) + α ≠ 0 := by linarith [hα.1]
  have hta : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht α).ne'
  rw [Real.rpow_sub ht, Real.rpow_one]
  field_simp [h1a, hta]

/-- Factored form $\tilde{d}_\alpha(t) = \frac{t^{1-\alpha}}{1+\alpha}
\sqrt{1 + ((1+\alpha) t^\alpha)^2}$ for $t > 0$. -/
lemma sharpParamDist_eq_factor {α t : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (ht : 0 < t) :
    sharpParamDist α t =
      t ^ (1 - α) / (1 + α) * Real.sqrt (1 + ((1 + α) * t ^ α) ^ 2) := by
  rw [sharpParamDist_eq_sqrt hα ht]
  have hc_pos : 0 < t ^ (1 - α) / (1 + α) :=
    div_pos (Real.rpow_pos_of_pos ht _) (by linarith [hα.1])
  rw [show t ^ (1 - α) / (1 + α) * Real.sqrt (1 + ((1 + α) * t ^ α) ^ 2) =
      Real.sqrt ((t ^ (1 - α) / (1 + α)) ^ 2) * Real.sqrt (1 + ((1 + α) * t ^ α) ^ 2) by
        rw [Real.sqrt_sq hc_pos.le], ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  have h1a : (1 : ℝ) + α ≠ 0 := by linarith [hα.1]
  have hp : t ^ (1 - α) * t ^ α = t := by rw [← Real.rpow_add ht]; simp
  calc t ^ 2 + (t ^ (1 - α) / (1 + α)) ^ 2
      = (t ^ (1 - α) * t ^ α) ^ 2 + (t ^ (1 - α) / (1 + α)) ^ 2 := by rw [hp]
    _ = (t ^ (1 - α) / (1 + α)) ^ 2 * (1 + ((1 + α) * t ^ α) ^ 2) := by
        field_simp [h1a]; ring

/-- `sharpParamDist α` is positive on $(0, \infty)$ for $\alpha \in [0, 1)$. -/
lemma sharpParamDist_pos {α t : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (ht : 0 < t) :
    0 < sharpParamDist α t := by
  rw [sharpParamDist_eq_sqrt hα ht]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg _))

/-- `sharpParamDist α` is strictly increasing on $(0, \infty)$ for $\alpha \in [0, 1)$. -/
lemma strictMonoOn_sharpParamDist {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    StrictMonoOn (sharpParamDist α) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  rw [sharpParamDist_eq_sqrt hα ha0, sharpParamDist_eq_sqrt hα hb0]
  refine Real.sqrt_lt_sqrt (by positivity) (add_lt_add (pow_lt_pow_left₀ hab ha0.le two_ne_zero) ?_)
  have hr : a ^ (1 - α) < b ^ (1 - α) := Real.rpow_lt_rpow ha0.le hab (sub_pos.mpr hα.2)
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right hr (by linarith [hα.1]))
    (div_nonneg (Real.rpow_nonneg ha0.le _) (by linarith [hα.1])) two_ne_zero

/-- `sharpParamDist α` is a bijection from $(0, \infty)$ onto $(0, \infty)$ for
$\alpha \in [0, 1)$. -/
lemma bijOn_sharpParamDist {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Set.BijOn (sharpParamDist α) (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨fun t ht ↦ sharpParamDist_pos hα ht,
    (strictMonoOn_sharpParamDist hα).injOn, fun d hd ↦ ?_⟩
  set f : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + (t ^ (1 - α) / (1 + α)) ^ 2)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    ((continuousOn_id.pow 2).add
      (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_pos.mpr hα.2).le).div_const _).pow
        2)).sqrt
  have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow (sub_pos.mpr hα.2).ne']
  have hf_top : Tendsto f atTop atTop :=
    tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
      calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht).symm
        _ ≤ f t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))⟩) tendsto_id
  obtain ⟨t, ht, hft⟩ :=
    intermediate_value_Ici (a := (0 : ℝ)) hf_cont hf_top (by rw [hf0]; exact hd.le)
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ by subst h; rw [hf0] at hft; exact hd.ne hft
  exact ⟨t, ht_pos, by rw [sharpParamDist_eq_sqrt hα ht_pos]; exact hft⟩

/-! ### Explicit parametric formula for the critical function of $\mathcal{C}_\alpha$ -/

private lemma infDist_sharpMedial_eq {α t : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (ht : 0 < t) :
    Metric.infDist !₂[0, sharpMedialHeight α t] (sharpCurve α) = sharpParamDist α t := by
  have hproj := metricProjSet_sharpCurve_of_height hα ht
  have hmem : !₂[t, t ^ (1 + α)] ∈ Metric.metricProjSet (sharpCurve α)
      !₂[0, sharpMedialHeight α t] := by rw [hproj]; simp
  rw [← (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hmem).2,
    ← Real.sqrt_sq dist_nonneg, dist_sq_fin2, sharpParamDist_eq_sqrt hα ht]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sharpMedialHeight_apply]
  ring

private lemma norm_generalizedGrad_sharpMedial {α t : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (ht : 0 < t) :
    ‖generalizedGrad (sharpCurve α) !₂[0, sharpMedialHeight α t]‖ =
      (((1 + α) * t ^ α) ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
  have hproj := metricProjSet_sharpCurve_of_height hα ht
  have hctr : minBallCenter (sharpCurve α) !₂[0, sharpMedialHeight α t] = !₂[0, t ^ (1 + α)] := by
    rw [minBallCenter_pair hproj]
    ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      ring
  rw [generalizedGrad_def, hctr, infDist_sharpMedial_eq hα ht, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos (sharpParamDist_pos hα ht)]
  have hsub_norm : ‖(!₂[0, sharpMedialHeight α t] : EuclideanSpace ℝ (Fin 2)) -
      !₂[0, t ^ (1 + α)]‖ = t ^ (1 - α) / (1 + α) := by
    rw [← dist_eq_norm, ← Real.sqrt_sq dist_nonneg, dist_sq_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
      zero_pow two_ne_zero, zero_add, sharpMedialHeight_apply, add_sub_cancel_right]
    exact Real.sqrt_sq (div_nonneg (Real.rpow_nonneg ht.le _) (by linarith [hα.1]))
  rw [hsub_norm, sharpParamDist_eq_factor hα ht]
  have hc_ne : t ^ (1 - α) / (1 + α) ≠ 0 :=
    (div_pos (Real.rpow_pos_of_pos ht _) (by linarith [hα.1])).ne'
  rw [mul_inv, mul_comm _ (Real.sqrt _)⁻¹, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one,
    Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), add_comm]

private lemma norm_generalizedGrad_of_notMem_medialAxisCore {α : ℝ} (hα : 0 ≤ α)
    {q : EuclideanSpace ℝ (Fin 2)} (hq_not : q ∉ Metric.medialAxisCore (sharpCurve α))
    (hd : 0 < Metric.infDist q (sharpCurve α)) :
    ‖generalizedGrad (sharpCurve α) q‖ = 1 := by
  obtain ⟨r, hr⟩ := Metric.metricProjSet_nonempty (nonempty_sharpCurve hα)
    (isClosed_sharpCurve hα) q
  have hsing : Metric.metricProjSet (sharpCurve α) q = {r, r} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self]
    refine ⟨fun hz ↦ by_contra fun hne ↦
      hq_not (Metric.mem_medialAxisCore_iff.mpr ⟨z, hz, r, hr, hne⟩), fun h ↦ h ▸ hr⟩
  have hctr : minBallCenter (sharpCurve α) q = r := by rw [minBallCenter_pair hsing]; module
  rw [generalizedGrad_def, hctr, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd,
    ← dist_eq_norm, (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hr).2,
    inv_mul_cancel₀ hd.ne']

/-- Parametric characterization of the critical function of $\mathcal{C}_\alpha$ for
$\alpha \in [0, 1)$: `sharpParamDist α` is a strictly increasing bijection $(0, \infty) \to
(0, \infty)$, and $\chi_{\mathcal{C}_\alpha}(\tilde{d}_\alpha(t)) = (((1+\alpha) t^\alpha)^2
+ 1)^{-1/2}$ for every $t > 0$. -/
theorem lem_fonction_pair_c1alpha {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    StrictMonoOn (sharpParamDist α) (Set.Ioi 0) ∧
    Set.BijOn (sharpParamDist α) (Set.Ioi 0) (Set.Ioi 0) ∧
    ∀ t > 0, criticalFunction (sharpCurve α) (sharpParamDist α t) =
      (((1 + α) * t ^ α) ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨strictMonoOn_sharpParamDist hα, bijOn_sharpParamDist hα, fun t ht ↦ ?_⟩
  have hd_pos : 0 < sharpParamDist α t := sharpParamDist_pos hα ht
  rw [criticalFunction_of_ne_zero (sharpCurve α) hd_pos.ne']
  set p : EuclideanSpace ℝ (Fin 2) := !₂[0, sharpMedialHeight α t]
  have hp_mem : p ∈ offsetBoundary (sharpCurve α) (sharpParamDist α t) := by
    rw [mem_offsetBoundary_iff]; exact infDist_sharpMedial_eq hα ht
  have hp_val : ‖generalizedGrad (sharpCurve α) p‖ =
      (((1 + α) * t ^ α) ^ 2 + 1) ^ (-(1 / 2 : ℝ)) :=
    norm_generalizedGrad_sharpMedial hα ht
  have hp_le_one : ‖generalizedGrad (sharpCurve α) p‖ ≤ 1 := by
    rw [hp_val, Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀
      (Real.one_le_rpow (by linarith [sq_nonneg ((1 + α) * t ^ α)]) (by norm_num))
  have hleast : IsLeast ((fun q ↦ ‖generalizedGrad (sharpCurve α) q‖) ''
      offsetBoundary (sharpCurve α) (sharpParamDist α t))
      ‖generalizedGrad (sharpCurve α) p‖ := by
    refine ⟨⟨p, hp_mem, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    by_cases hqM : q ∈ Metric.medialAxisCore (sharpCurve α)
    · rw [(lem_medial_axis_exemple_fonction_pair hα).1] at hqM
      obtain ⟨s, hs_pos, hsq⟩ := (bijOn_sharpMedialHeight hα).2.2 hqM.2
      have hq_eq : q = !₂[0, sharpMedialHeight α s] := by
        ext i; fin_cases i
        · simpa using hqM.1
        · simpa using hsq.symm
      have hdq : sharpParamDist α s = sharpParamDist α t := by
        rw [← infDist_sharpMedial_eq hα hs_pos, ← hq_eq]
        exact mem_offsetBoundary_iff.mp hq
      rw [hq_eq, (strictMonoOn_sharpParamDist hα).injOn hs_pos ht hdq]
    · have hq_dist : Metric.infDist q (sharpCurve α) = sharpParamDist α t :=
        mem_offsetBoundary_iff.mp hq
      rw [norm_generalizedGrad_of_notMem_medialAxisCore hα.1 hqM (hq_dist ▸ hd_pos)]
      exact hp_le_one
  rw [hleast.csInf_eq, hp_val]

/-! ### Inverse distance parameter and asymptotic equivalence (Proposition 5.1) -/

private noncomputable def sharpParamInv (α : ℝ) : ℝ → ℝ :=
  Function.invFunOn (sharpParamDist α) (Set.Ioi 0)

private lemma sharpParamInv_mem {α d : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hd : 0 < d) :
    0 < sharpParamInv α d :=
  Function.invFunOn_mem ((bijOn_sharpParamDist hα).2.2 hd)

private lemma sharpParamDist_inv {α d : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hd : 0 < d) :
    sharpParamDist α (sharpParamInv α d) = d :=
  (bijOn_sharpParamDist hα).invOn_invFunOn.2 hd

private lemma sharpParamInv_dist {α t : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (ht : 0 < t) :
    sharpParamInv α (sharpParamDist α t) = t :=
  (bijOn_sharpParamDist hα).invOn_invFunOn.1 ht

private lemma tendsto_sharpParamInv_zero {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (sharpParamInv α) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun d hd ↦ sharpParamInv_mem hα hd⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (sharpParamDist_pos hα hε)] with d hd
  have hinv_pos : 0 < sharpParamInv α d := sharpParamInv_mem hα hd.1
  have hlt : sharpParamInv α d < ε := by
    by_contra hge
    push Not at hge
    have hle : sharpParamDist α ε ≤ sharpParamDist α (sharpParamInv α d) :=
      (strictMonoOn_sharpParamDist hα).monotoneOn hε hinv_pos hge
    rw [sharpParamDist_inv hα hd.1] at hle
    linarith [hd.2]
  rw [Real.dist_eq, sub_zero, abs_of_pos hinv_pos]
  exact hlt

private lemma tendsto_sharpParam_u {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ ((1 + α) * t ^ α) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ t ^ α := continuous_id.rpow_const fun _ ↦ Or.inr hα.le
    simpa [Real.zero_rpow hα.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using (hpow.const_mul (1 + α)).pow 2

/-- Asymptotic equivalence $1 - \chi_{\mathcal{C}_\alpha}^2(d) \sim_{d \to 0^+}
(1 + \alpha)^{\frac{2}{1-\alpha}} d^{\frac{2\alpha}{1-\alpha}}$ for $\alpha \in (0, 1)$. -/
theorem prop_equivalent_fct_critique_cas_pair {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (fun d ↦ 1 - criticalFunction (sharpCurve α) d ^ 2) ~[𝓝[>] (0 : ℝ)]
      (fun d ↦ (1 + α) ^ (2 / (1 - α)) * d ^ (2 * α / (1 - α))) := by
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  have h1m : 0 < 1 - α := sub_pos.mpr hα.2
  have h1p : 0 < 1 + α := by linarith [hα.1]
  have ht_equiv :
      (fun t ↦ 1 - criticalFunction (sharpCurve α) (sharpParamDist α t) ^ 2) ~[𝓝[>] (0 : ℝ)]
        (fun t ↦ (1 + α) ^ (2 / (1 - α)) * (sharpParamDist α t) ^ (2 * α / (1 - α))) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (mul_pos (Real.rpow_pos_of_pos h1p _)
          (Real.rpow_pos_of_pos (sharpParamDist_pos hα_ico ht) _)).ne')]
    have hu := tendsto_sharpParam_u hα.1
    have hlim : Tendsto
        (fun t : ℝ ↦ (1 + ((1 + α) * t ^ α) ^ 2)⁻¹ *
          ((1 + ((1 + α) * t ^ α) ^ 2) ^ (α / (1 - α)))⁻¹)
        (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 + ((1 + α) * t ^ α) ^ 2) (𝓝[>] 0) (𝓝 1) := by
        simpa using hu.const_add 1
      have h2 : Tendsto (fun t : ℝ ↦ (1 + ((1 + α) * t ^ α) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) := by
        simpa using h1.inv₀ one_ne_zero
      have h3 : Tendsto (fun t : ℝ ↦ ((1 + ((1 + α) * t ^ α) ^ 2) ^ (α / (1 - α)))⁻¹)
          (𝓝[>] 0) (𝓝 1) := by
        simpa [Real.one_rpow] using (h1.rpow_const (Or.inl one_ne_zero)).inv₀ (by simp)
      simpa using h2.mul h3
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    set u := ((1 + α) * t ^ α) ^ 2
    have hu_pos : 0 < u := sq_pos_of_pos (mul_pos h1p (Real.rpow_pos_of_pos ht0 α))
    have h1u_pos : 0 < 1 + u := by linarith
    have hchi_sq : criticalFunction (sharpCurve α) (sharpParamDist α t) ^ 2 = (1 + u)⁻¹ := by
      rw [(lem_fonction_pair_c1alpha hα_ico).2.2 t ht0, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one, add_comm]
    have hlhs : 1 - criticalFunction (sharpCurve α) (sharpParamDist α t) ^ 2 =
        u * (1 + u)⁻¹ := by
      rw [hchi_sq]
      field_simp [h1u_pos.ne']; ring
    have hrhs : (1 + α) ^ (2 / (1 - α)) * (sharpParamDist α t) ^ (2 * α / (1 - α)) =
        u * (1 + u) ^ (α / (1 - α)) := by
      rw [sharpParamDist_eq_factor hα_ico ht0,
        Real.mul_rpow (div_nonneg (Real.rpow_nonneg ht0.le _) h1p.le) (Real.sqrt_nonneg _),
        Real.div_rpow (Real.rpow_nonneg ht0.le _) h1p.le,
        ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul h1u_pos.le]
      have he1 : (1 - α) * (2 * α / (1 - α)) = 2 * α := by field_simp [h1m.ne']
      have he2 : (1 / 2 : ℝ) * (2 * α / (1 - α)) = α / (1 - α) := by ring
      have he3 : (1 + α) ^ (2 / (1 - α)) / (1 + α) ^ (2 * α / (1 - α)) = (1 + α) ^ 2 := by
        rw [← Real.rpow_sub h1p, show 2 / (1 - α) - 2 * α / (1 - α) = (2 : ℝ) by
          field_simp [h1m.ne'], Real.rpow_two]
      rw [he1, he2]
      have hu_eq : u = (1 + α) ^ 2 * t ^ (2 * α) := by
        simp only [u, mul_pow, ← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht0.le]
        ring_nf
      rw [hu_eq, ← he3]
      ring
    simp only [Pi.div_apply]
    rw [hlhs, hrhs]
    field_simp [hu_pos.ne', h1u_pos.ne', (Real.rpow_pos_of_pos h1u_pos _).ne']
  have hcomp := ht_equiv.comp_tendsto (tendsto_sharpParamInv_zero hα_ico)
  refine (hcomp.congr_left ?_).congr_right ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    change 1 - criticalFunction (sharpCurve α) (sharpParamDist α (sharpParamInv α d)) ^ 2 = _
    rw [sharpParamDist_inv hα_ico hd]
  · filter_upwards [self_mem_nhdsWithin] with d hd
    change (1 + α) ^ (2 / (1 - α)) * (sharpParamDist α (sharpParamInv α d)) ^ (2 * α / (1 - α)) = _
    rw [sharpParamDist_inv hα_ico hd]

/-- At $\alpha = 0$, the critical function of $\mathcal{C}_0$ is identically $2^{-1/2}$ on
$(0, \infty)$. -/
lemma criticalFunction_sharpCurve_zero {d : ℝ} (hd : 0 < d) :
    criticalFunction (sharpCurve 0) d = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  obtain ⟨t, ht, hdt⟩ := (bijOn_sharpParamDist h0).2.2 hd
  rw [← hdt, (lem_fonction_pair_c1alpha h0).2.2 t ht]
  norm_num

/-- Boundary-case counterexample at $\alpha = 0$: $1 - \chi_{\mathcal{C}_0}^2(d) = 1/2$ for all
$d > 0$, which is not asymptotically equivalent to $1$ as $d \to 0^+$. -/
theorem counterexample_prop_equivalent_fct_critique_alpha_zero :
    ¬ ((fun d ↦ 1 - criticalFunction (sharpCurve 0) d ^ 2) ~[𝓝[>] (0 : ℝ)]
        (fun d ↦ (1 + (0 : ℝ)) ^ (2 / (1 - (0 : ℝ))) * d ^ (2 * (0 : ℝ) / (1 - (0 : ℝ))))) := by
  intro heq
  have hne : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      (1 + (0 : ℝ)) ^ (2 / (1 - (0 : ℝ))) * d ^ (2 * (0 : ℝ) / (1 - (0 : ℝ))) ≠ 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun d _ ↦ by norm_num
  have htend := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hconst : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    simp only [Pi.div_apply]
    rw [criticalFunction_sharpCurve_zero hd, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h12 : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hconst
  norm_num at h12

/-! ### Differentiability and derivative asymptotics (Corollary 5.2) -/

private lemma hasDerivAt_sharpParamDist {α t : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 < t) :
    HasDerivAt (sharpParamDist α)
      (((1 - α) / (1 + α)) * t ^ (-α) *
        (1 + ((1 + α) * t ^ α) ^ 2 / (1 - α)) *
        (1 + ((1 + α) * t ^ α) ^ 2) ^ (-(1 / 2 : ℝ))) t := by
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  have h1m : 0 < 1 - α := sub_pos.mpr hα.2
  have h1p : 0 < 1 + α := by linarith [hα.1]
  set w : ℝ → ℝ := fun s ↦ s ^ 2 + (s ^ (1 - α) / (1 + α)) ^ 2
  have hw_pos : 0 < w t := add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg _)
  have hw_deriv : HasDerivAt w
      (2 * t + 2 * (1 - α) / (1 + α) ^ 2 * t ^ (1 - 2 * α)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ (1 - α) / (1 + α)) ^ 2)
        (2 * (1 - α) / (1 + α) ^ 2 * t ^ (1 - 2 * α)) t := by
      have hr := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl ht.ne')).div_const (1 + α)
      have hp := hr.fun_pow 2
      convert hp using 1
      have hmul : t ^ (1 - α) * t ^ (1 - α - 1) = t ^ (1 - 2 * α) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      simp only [Nat.cast_ofNat]
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      calc 2 * (1 - α) / (1 + α) ^ 2 * t ^ (1 - 2 * α)
          = 2 * (1 - α) / (1 + α) ^ 2 * (t ^ (1 - α) * t ^ (1 - α - 1)) := by rw [hmul]
        _ = 2 * (t ^ (1 - α) / (1 + α)) * ((1 - α) * t ^ (1 - α - 1) / (1 + α)) := by
            field_simp [h1p.ne']
    exact h1.add h2
  have hsqrt := (Real.hasDerivAt_sqrt hw_pos.ne').comp t hw_deriv
  have heq : (fun s ↦ Real.sqrt (w s)) =ᶠ[𝓝 t] sharpParamDist α := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (sharpParamDist_eq_sqrt hα_ico hs).symm
  have hfinal := hsqrt.congr_of_eventuallyEq heq.symm
  convert hfinal using 1
  have hwt : Real.sqrt (w t) = sharpParamDist α t := (sharpParamDist_eq_sqrt hα_ico ht).symm
  rw [hwt, sharpParamDist_eq_factor hα_ico ht, Real.sqrt_eq_rpow]
  set u := ((1 + α) * t ^ α) ^ 2
  have h1u_pos : 0 < 1 + u := by positivity
  rw [Real.rpow_neg h1u_pos.le]
  have hp1 : t ^ (1 - α) * t ^ (-α) = t ^ (1 - 2 * α) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hp2 : t ^ (1 - α) * t ^ (-α) * (t ^ α) ^ 2 = t := by
    rw [hp1, ← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
      show 1 - 2 * α + α * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
  have hnum :
      2 * t + 2 * (1 - α) / (1 + α) ^ 2 * t ^ (1 - 2 * α) =
        2 * (t ^ (1 - α) / (1 + α)) * (((1 - α) / (1 + α)) * t ^ (-α) * (1 + u / (1 - α))) := by
    calc 2 * t + 2 * (1 - α) / (1 + α) ^ 2 * t ^ (1 - 2 * α)
        = 2 * (t ^ (1 - α) * t ^ (-α) * (t ^ α) ^ 2) +
            2 * (1 - α) / (1 + α) ^ 2 * (t ^ (1 - α) * t ^ (-α)) := by rw [hp2, hp1]
      _ = 2 * (t ^ (1 - α) / (1 + α)) *
            (((1 - α) / (1 + α)) * t ^ (-α) * (1 + u / (1 - α))) := by
          simp only [u]
          field_simp [h1p.ne', h1m.ne']
          ring
  rw [hnum]
  have ht1a_ne : t ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hrp_ne : (1 + u) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1u_pos _).ne'
  field_simp [h1p.ne', ht1a_ne, hrp_ne]

private lemma continuousAt_sharpParamInv {α d : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hd : 0 < d) :
    ContinuousAt (sharpParamInv α) d := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set t := sharpParamInv α d
  have ht_pos : 0 < t := sharpParamInv_mem hα hd
  set ε' := min ε (t / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos ht_pos)
  have ht_lo : 0 < t - ε' := by linarith [min_le_right ε (t / 2)]
  have ht_hi : 0 < t + ε' := by linarith
  have hmono := strictMonoOn_sharpParamDist hα
  have hlo : sharpParamDist α (t - ε') < d := by
    rw [← sharpParamDist_inv hα hd]
    exact hmono ht_lo ht_pos (by linarith)
  have hhi : d < sharpParamDist α (t + ε') := by
    rw [← sharpParamDist_inv hα hd]
    exact hmono ht_pos ht_hi (by linarith)
  set δ := min (d - sharpParamDist α (t - ε')) (sharpParamDist α (t + ε') - d)
  refine ⟨δ, lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi), fun y hy ↦ ?_⟩
  have hy_lo : sharpParamDist α (t - ε') < y := by
    have h1 : |y - d| < d - sharpParamDist α (t - ε') :=
      lt_of_lt_of_le (by rwa [Real.dist_eq] at hy) (min_le_left _ _)
    linarith [(abs_lt.mp h1).1]
  have hy_hi : y < sharpParamDist α (t + ε') := by
    have h2 : |y - d| < sharpParamDist α (t + ε') - d :=
      lt_of_lt_of_le (by rwa [Real.dist_eq] at hy) (min_le_right _ _)
    linarith [(abs_lt.mp h2).2]
  have hy_pos : 0 < y := lt_trans (sharpParamDist_pos hα ht_lo) hy_lo
  have hiy_pos : 0 < sharpParamInv α y := sharpParamInv_mem hα hy_pos
  have hiy_gt : t - ε' < sharpParamInv α y := by
    by_contra hle; push Not at hle
    have := hmono.monotoneOn hiy_pos ht_lo hle
    rw [sharpParamDist_inv hα hy_pos] at this; linarith
  have hiy_lt : sharpParamInv α y < t + ε' := by
    by_contra hge; push Not at hge
    have := hmono.monotoneOn ht_hi hiy_pos hge
    rw [sharpParamDist_inv hα hy_pos] at this; linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left ε (t / 2)], by linarith [min_le_left ε (t / 2)]⟩

private lemma hasDerivAt_criticalFunction_sharpCurve {α t : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 < t) :
    HasDerivAt (criticalFunction (sharpCurve α))
      (-(α * (1 + α) ^ 3 / (1 - α)) * t ^ (3 * α - 1) *
        (1 + ((1 + α) * t ^ α) ^ 2)⁻¹ *
        (1 + ((1 + α) * t ^ α) ^ 2 / (1 - α))⁻¹)
      (sharpParamDist α t) := by
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  have h1m : 0 < 1 - α := sub_pos.mpr hα.2
  have h1p : 0 < 1 + α := by linarith [hα.1]
  set d := sharpParamDist α t
  have hd_pos : 0 < d := sharpParamDist_pos hα_ico ht
  have ht_inv : sharpParamInv α d = t := sharpParamInv_dist hα_ico ht
  set u := ((1 + α) * t ^ α) ^ 2
  have h1u_pos : 0 < 1 + u := by positivity
  set d' := ((1 - α) / (1 + α)) * t ^ (-α) * (1 + u / (1 - α)) * (1 + u) ^ (-(1 / 2 : ℝ))
  have hd'_pos : 0 < d' := by
    have h1 : 0 < (1 - α) / (1 + α) := div_pos h1m h1p
    have h2 : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht _
    have h3 : 0 < 1 + u / (1 - α) := by positivity
    have h4 : 0 < (1 + u) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1u_pos _
    positivity
  have hd_deriv : HasDerivAt (sharpParamDist α) d' (sharpParamInv α d) := by
    rw [ht_inv]; exact hasDerivAt_sharpParamDist hα ht
  have hinv_deriv : HasDerivAt (sharpParamInv α) d'⁻¹ d :=
    hd_deriv.of_local_left_inverse (continuousAt_sharpParamInv hα_ico hd_pos) hd'_pos.ne'
      (Filter.eventually_of_mem (Ioi_mem_nhds hd_pos) fun y hy ↦ sharpParamDist_inv hα_ico hy)
  set ψ : ℝ → ℝ := fun s ↦ (((1 + α) * s ^ α) ^ 2 + 1) ^ (-(1 / 2 : ℝ))
  have hψ_deriv : HasDerivAt ψ
      (-α * (1 + α) ^ 2 * t ^ (2 * α - 1) * (1 + u) ^ (-(3 / 2 : ℝ))) t := by
    have hg : HasDerivAt (fun s : ℝ ↦ ((1 + α) * s ^ α) ^ 2 + 1)
        (2 * α * (1 + α) ^ 2 * t ^ (2 * α - 1)) t := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).const_mul (1 + α)).fun_pow 2
      have h2 := h1.add_const (1 : ℝ)
      convert h2 using 1
      have hp : t ^ α * t ^ (α - 1) = t ^ (2 * α - 1) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      linear_combination -2 * α * (1 + α) ^ 2 * hp
    have hcomp : HasDerivAt ψ
        (-(1 / 2 : ℝ) * (u + 1) ^ (-(1 / 2 : ℝ) - 1) * (2 * α * (1 + α) ^ 2 * t ^ (2 * α - 1))) t :=
      HasDerivAt.comp t
        (h₂ := fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))
        (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
          (Or.inl (show u + 1 ≠ 0 by positivity))) hg
    convert hcomp using 1
    rw [add_comm u 1, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring]
    ring
  have hcomp : HasDerivAt (ψ ∘ sharpParamInv α)
      ((-α * (1 + α) ^ 2 * t ^ (2 * α - 1) * (1 + u) ^ (-(3 / 2 : ℝ))) * d'⁻¹) d := by
    have hψ' : HasDerivAt ψ
        (-α * (1 + α) ^ 2 * t ^ (2 * α - 1) * (1 + u) ^ (-(3 / 2 : ℝ)))
        (sharpParamInv α d) := by rwa [ht_inv]
    exact hψ'.comp d hinv_deriv
  have heq : (ψ ∘ sharpParamInv α) =ᶠ[𝓝 d] criticalFunction (sharpCurve α) := by
    filter_upwards [Ioi_mem_nhds hd_pos] with y hy
    change ψ (sharpParamInv α y) = criticalFunction (sharpCurve α) y
    have hiy := sharpParamInv_mem hα_ico hy
    rw [← sharpParamDist_inv hα_ico hy, (lem_fonction_pair_c1alpha hα_ico).2.2 _ hiy]
    rw [sharpParamDist_inv hα_ico hy]
  have hfinal := hcomp.congr_of_eventuallyEq heq.symm
  convert hfinal using 1
  simp only [d']
  have ht_pow : t ^ (2 * α - 1) * (t ^ (-α))⁻¹ = t ^ (3 * α - 1) := by
    rw [← Real.rpow_neg ht.le, neg_neg, ← Real.rpow_add ht]; congr 1; ring
  have hu_pow : (1 + u) ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ (-(1 / 2 : ℝ)))⁻¹ = (1 + u)⁻¹ := by
    rw [← Real.rpow_neg h1u_pos.le, neg_neg, ← Real.rpow_add h1u_pos,
      show -(3 / 2 : ℝ) + 1 / 2 = -1 by ring, Real.rpow_neg_one]
  have h1u_ne : (1 + u) ≠ 0 := h1u_pos.ne'
  have h1um_ne : (1 + u / (1 - α)) ≠ 0 := by positivity
  calc -(α * (1 + α) ^ 3 / (1 - α)) * t ^ (3 * α - 1) * (1 + u)⁻¹ * (1 + u / (1 - α))⁻¹
      = -(α * (1 + α) ^ 3 / (1 - α)) * (t ^ (2 * α - 1) * (t ^ (-α))⁻¹) *
          ((1 + u) ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ (-(1 / 2 : ℝ)))⁻¹) *
          (1 + u / (1 - α))⁻¹ := by rw [ht_pow, hu_pow]
    _ = -α * (1 + α) ^ 2 * t ^ (2 * α - 1) * (1 + u) ^ (-(3 / 2 : ℝ)) *
          ((1 - α) / (1 + α) * t ^ (-α) * (1 + u / (1 - α)) * (1 + u) ^ (-(1 / 2 : ℝ)))⁻¹ := by
        have hta_ne : t ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        have hru_ne : (1 + u) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1u_pos _).ne'
        field_simp [h1m.ne', h1p.ne', h1um_ne, hta_ne, hru_ne]

/-- Differentiability and derivative asymptotics of $\chi_{\mathcal{C}_\alpha}$ on $(0, \infty)$
for $\alpha \in (0, 1)$:
$\chi'_{\mathcal{C}_\alpha}(d) \sim_{d \to 0^+}
-\frac{\alpha (1 + \alpha)^{2/(1-\alpha)}}{1 - \alpha} d^{\frac{3\alpha - 1}{1 - \alpha}}$. -/
theorem coro_equivalent_derive_fonction_crit_cas_pair {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableOn ℝ (criticalFunction (sharpCurve α)) (Set.Ioi (0 : ℝ)) ∧
    (deriv (criticalFunction (sharpCurve α))) ~[𝓝[>] (0 : ℝ)]
      (fun d ↦ -(α * (1 + α) ^ (2 / (1 - α)) / (1 - α)) * d ^ ((3 * α - 1) / (1 - α))) := by
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  have h1m : 0 < 1 - α := sub_pos.mpr hα.2
  have h1p : 0 < 1 + α := by linarith [hα.1]
  refine ⟨fun d hd ↦ ?_, ?_⟩
  · obtain ⟨t, ht, hdt⟩ := (bijOn_sharpParamDist hα_ico).2.2 hd
    rw [← hdt]
    exact (hasDerivAt_criticalFunction_sharpCurve hα ht).differentiableAt.differentiableWithinAt
  · have ht_equiv :
        (fun t ↦ deriv (criticalFunction (sharpCurve α)) (sharpParamDist α t)) ~[𝓝[>] (0 : ℝ)]
          (fun t ↦ -(α * (1 + α) ^ (2 / (1 - α)) / (1 - α)) *
            (sharpParamDist α t) ^ ((3 * α - 1) / (1 - α))) := by
      rw [Asymptotics.isEquivalent_iff_tendsto_one
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
          have hc : 0 < α * (1 + α) ^ (2 / (1 - α)) / (1 - α) :=
            div_pos (mul_pos hα.1 (Real.rpow_pos_of_pos h1p _)) h1m
          have hd := Real.rpow_pos_of_pos (sharpParamDist_pos hα_ico ht) ((3 * α - 1) / (1 - α))
          exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hd).ne)]
      have hu := tendsto_sharpParam_u hα.1
      have h1 : Tendsto (fun t : ℝ ↦ 1 + ((1 + α) * t ^ α) ^ 2) (𝓝[>] 0) (𝓝 1) := by
        simpa using hu.const_add 1
      have h2 : Tendsto (fun t : ℝ ↦ (1 + ((1 + α) * t ^ α) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) := by
        simpa using h1.inv₀ one_ne_zero
      have h3 : Tendsto (fun t : ℝ ↦ (1 + ((1 + α) * t ^ α) ^ 2 / (1 - α))⁻¹)
          (𝓝[>] 0) (𝓝 1) := by
        have ha : Tendsto (fun t : ℝ ↦ 1 + ((1 + α) * t ^ α) ^ 2 / (1 - α)) (𝓝[>] 0) (𝓝 1) := by
          simpa using (hu.div_const (1 - α)).const_add 1
        simpa using ha.inv₀ one_ne_zero
      have h4 : Tendsto
          (fun t : ℝ ↦ ((1 + ((1 + α) * t ^ α) ^ 2) ^ ((3 * α - 1) / (2 * (1 - α))))⁻¹)
          (𝓝[>] 0) (𝓝 1) := by
        simpa [Real.one_rpow] using (h1.rpow_const (Or.inl one_ne_zero)).inv₀ (by simp)
      have hlim : Tendsto
          (fun t : ℝ ↦ (1 + ((1 + α) * t ^ α) ^ 2)⁻¹ *
            (1 + ((1 + α) * t ^ α) ^ 2 / (1 - α))⁻¹ *
            ((1 + ((1 + α) * t ^ α) ^ 2) ^ ((3 * α - 1) / (2 * (1 - α))))⁻¹)
          (𝓝[>] 0) (𝓝 1) := by
        simpa using (h2.mul h3).mul h4
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      set u := ((1 + α) * t ^ α) ^ 2
      have h1u_pos : 0 < 1 + u := by positivity
      simp only [Pi.div_apply]
      rw [(hasDerivAt_criticalFunction_sharpCurve hα ht0).deriv]
      have hrhs :
          -(α * (1 + α) ^ (2 / (1 - α)) / (1 - α)) *
              (sharpParamDist α t) ^ ((3 * α - 1) / (1 - α)) =
            -(α * (1 + α) ^ 3 / (1 - α)) * t ^ (3 * α - 1) *
              (1 + u) ^ ((3 * α - 1) / (2 * (1 - α))) := by
        rw [sharpParamDist_eq_factor hα_ico ht0,
          Real.mul_rpow (div_nonneg (Real.rpow_nonneg ht0.le _) h1p.le) (Real.sqrt_nonneg _),
          Real.div_rpow (Real.rpow_nonneg ht0.le _) h1p.le,
          ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul h1u_pos.le]
        have he1 : (1 - α) * ((3 * α - 1) / (1 - α)) = 3 * α - 1 := by field_simp [h1m.ne']
        have he2 : (1 / 2 : ℝ) * ((3 * α - 1) / (1 - α)) = (3 * α - 1) / (2 * (1 - α)) := by
          field_simp [h1m.ne']
        have he3 : (1 + α) ^ (2 / (1 - α)) / (1 + α) ^ ((3 * α - 1) / (1 - α)) = (1 + α) ^ 3 := by
          rw [← Real.rpow_sub h1p,
            show 2 / (1 - α) - (3 * α - 1) / (1 - α) = (3 : ℝ) by field_simp [h1m.ne']; ring,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [he1, he2, ← he3]
        ring
      rw [hrhs]
      have hcn : -(α * (1 + α) ^ 3 / (1 - α)) * t ^ (3 * α - 1) ≠ 0 := by
        have hpos : 0 < α * (1 + α) ^ 3 / (1 - α) * t ^ (3 * α - 1) :=
          mul_pos (div_pos (mul_pos hα.1 (pow_pos h1p 3)) h1m) (Real.rpow_pos_of_pos ht0 _)
        linarith
      have hru_ne : (1 + u) ^ ((3 * α - 1) / (2 * (1 - α))) ≠ 0 :=
        (Real.rpow_pos_of_pos h1u_pos _).ne'
      have h1um_ne : (1 + u / (1 - α)) ≠ 0 := (show (0 : ℝ) < 1 + u / (1 - α) by positivity).ne'
      have h1mu_ne : 1 - α + u ≠ 0 := by positivity
      dsimp only [u] at h1u_pos hru_ne h1um_ne h1mu_ne ⊢
      field_simp [hcn, hru_ne, h1u_pos.ne', h1um_ne, h1mu_ne, hα.1.ne', h1m.ne']
    have hcomp := ht_equiv.comp_tendsto (tendsto_sharpParamInv_zero hα_ico)
    refine (hcomp.congr_left ?_).congr_right ?_
    · filter_upwards [self_mem_nhdsWithin] with d hd
      change deriv (criticalFunction (sharpCurve α)) (sharpParamDist α (sharpParamInv α d)) = _
      rw [sharpParamDist_inv hα_ico hd]
    · filter_upwards [self_mem_nhdsWithin] with d hd
      change -(α * (1 + α) ^ (2 / (1 - α)) / (1 - α)) *
        (sharpParamDist α (sharpParamInv α d)) ^ ((3 * α - 1) / (1 - α)) = _
      rw [sharpParamDist_inv hα_ico hd]

/-! ### Derivative trichotomy at $d = 0$ -/

private lemma tendsto_criticalFunction_sharpCurve_zero {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (criticalFunction (sharpCurve α)) (𝓝[>] 0) (𝓝 1) := by
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1.le, hα.2⟩
  have ht : Tendsto (fun t ↦ criticalFunction (sharpCurve α) (sharpParamDist α t))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ (((1 + α) * t ^ α) ^ 2 + 1) ^ (-(1 / 2 : ℝ)))
        (𝓝[>] 0) (𝓝 1) := by
      have ha : Tendsto (fun t : ℝ ↦ ((1 + α) * t ^ α) ^ 2 + 1) (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_sharpParam_u hα.1).add_const 1
      simpa [Real.one_rpow] using ha.rpow_const (Or.inl one_ne_zero)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((lem_fonction_pair_c1alpha hα_ico).2.2 t ht).symm
  refine (ht.comp (tendsto_sharpParamInv_zero hα_ico)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change criticalFunction (sharpCurve α) (sharpParamDist α (sharpParamInv α d)) = _
  rw [sharpParamDist_inv hα_ico hd]

private lemma slope_factorization {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ F : ℝ → ℝ,
      Tendsto F (𝓝[>] 0) (𝓝 (-(1 / 2) * (1 + α) ^ (2 / (1 - α)))) ∧
      (fun d ↦ (criticalFunction (sharpCurve α) d - 1) / d) =ᶠ[𝓝[>] 0]
        (fun d ↦ F d * d ^ ((3 * α - 1) / (1 - α))) := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα.2
  have h1p : 0 < 1 + α := by linarith [hα.1]
  set F : ℝ → ℝ := fun d ↦
    -((1 - criticalFunction (sharpCurve α) d ^ 2) /
      ((1 + α) ^ (2 / (1 - α)) * d ^ (2 * α / (1 - α)))) *
      (1 + α) ^ (2 / (1 - α)) / (1 + criticalFunction (sharpCurve α) d)
  refine ⟨F, ?_, ?_⟩
  · have hq : Tendsto
        (fun d ↦ (1 - criticalFunction (sharpCurve α) d ^ 2) /
          ((1 + α) ^ (2 / (1 - α)) * d ^ (2 * α / (1 - α))))
        (𝓝[>] 0) (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one
        (Filter.eventually_of_mem self_mem_nhdsWithin fun d hd ↦
          (mul_pos (Real.rpow_pos_of_pos h1p _) (Real.rpow_pos_of_pos hd _)).ne')).mp
        (prop_equivalent_fct_critique_cas_pair hα)
    have hden : Tendsto (fun d ↦ 1 + criticalFunction (sharpCurve α) d) (𝓝[>] 0) (𝓝 2) := by
      simpa [one_add_one_eq_two] using
        (tendsto_criticalFunction_sharpCurve_zero hα).const_add 1
    have hlim := ((hq.neg.mul_const ((1 + α) ^ (2 / (1 - α)))).div hden two_ne_zero)
    convert hlim using 2
    ring
  · filter_upwards [self_mem_nhdsWithin,
        (tendsto_criticalFunction_sharpCurve_zero hα).eventually (Ioi_mem_nhds zero_lt_one)]
      with d hd hchi_pos
    have hd0 : 0 < d := hd
    have h1chi_ne : 1 + criticalFunction (sharpCurve α) d ≠ 0 := by linarith
    have hc_ne : (1 + α) ^ (2 / (1 - α)) ≠ 0 := (Real.rpow_pos_of_pos h1p _).ne'
    have hdp : d ^ (2 * α / (1 - α)) = d * d ^ ((3 * α - 1) / (1 - α)) := by
      rw [show (2 * α / (1 - α) : ℝ) = 1 + (3 * α - 1) / (1 - α) by field_simp [h1m.ne']; ring,
        Real.rpow_add hd0, Real.rpow_one]
    simp only [F]
    rw [hdp]
    field_simp [hd0.ne', h1chi_ne, hc_ne, (Real.rpow_pos_of_pos hd0 _).ne']
    ring

private lemma ici_diff_zero_eq_ioi : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
  ext x; simp [lt_iff_le_and_ne, ne_comm]

/-- Right derivative at $d = 0$ for $\alpha \in (1/3, 1)$: $\chi'_{\mathcal{C}_\alpha}(0) = 0$. -/
theorem hasDerivWithinAt_criticalFunction_sharpCurve_of_gt {α : ℝ}
    (hα : α ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    HasDerivWithinAt (criticalFunction (sharpCurve α)) 0 (Set.Ici 0) 0 := by
  have hα_ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  obtain ⟨F, hF, heq⟩ := slope_factorization hα_ioo
  rw [hasDerivWithinAt_iff_tendsto_slope, ici_diff_zero_eq_ioi]
  have hexp : 0 < (3 * α - 1) / (1 - α) := div_pos (by linarith [hα.1]) (sub_pos.mpr hα.2)
  have hpow : Tendsto (fun d : ℝ ↦ d ^ ((3 * α - 1) / (1 - α))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun d : ℝ ↦ d ^ ((3 * α - 1) / (1 - α)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hexp.le
    simpa [Real.zero_rpow hexp.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun d ↦ F d * d ^ ((3 * α - 1) / (1 - α))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hF.mul hpow
  refine hlim.congr' ?_
  filter_upwards [heq] with d hd
  simp only [slope_def_field, sub_zero, criticalFunction_zero]
  exact hd.symm

/-- Right derivative at $d = 0$ for $\alpha = 1/3$:
$\chi'_{\mathcal{C}_{1/3}}(0) = -\frac{1}{2}\left(\frac{4}{3}\right)^3$. -/
theorem hasDerivWithinAt_criticalFunction_sharpCurve_one_third :
    HasDerivWithinAt (criticalFunction (sharpCurve (1 / 3)))
      (-(1 / 2) * (4 / 3) ^ 3) (Set.Ici 0) 0 := by
  have hα : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨F, hF, heq⟩ := slope_factorization hα
  rw [hasDerivWithinAt_iff_tendsto_slope, ici_diff_zero_eq_ioi]
  have hval : -(1 / 2 : ℝ) * (1 + 1 / 3 : ℝ) ^ (2 / (1 - 1 / 3 : ℝ)) = -(1 / 2) * (4 / 3) ^ 3 := by
    have he : (2 : ℝ) / (1 - 1 / 3) = ((3 : ℕ) : ℝ) := by norm_num
    rw [he, Real.rpow_natCast]
    norm_num
  rw [hval] at hF
  refine hF.congr' ?_
  filter_upwards [heq] with d hd
  have hz : (3 * (1 / 3 : ℝ) - 1) / (1 - 1 / 3) = 0 := by norm_num
  simp only [slope_def_field, sub_zero, criticalFunction_zero]
  rw [hd, hz, Real.rpow_zero, mul_one]

/-- Infinite negative right slope at $d = 0$ for $\alpha \in (0, 1/3)$:
$\frac{\chi_{\mathcal{C}_\alpha}(d) - 1}{d} \to -\infty$ as $d \to 0^+$. -/
theorem tendsto_slope_criticalFunction_sharpCurve_of_lt {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 3)) :
    Tendsto (fun d ↦ (criticalFunction (sharpCurve α) d - 1) / d) (𝓝[>] 0) atBot := by
  have hα_ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  obtain ⟨F, hF, heq⟩ := slope_factorization hα_ioo
  have h1m : 0 < 1 - α := by linarith [hα.2]
  have h1p : 0 < 1 + α := by linarith [hα.1]
  have hc_neg : -(1 / 2 : ℝ) * (1 + α) ^ (2 / (1 - α)) < 0 := by
    have : 0 < (1 + α) ^ (2 / (1 - α)) := Real.rpow_pos_of_pos h1p _
    linarith
  have hpos_exp : 0 < (1 - 3 * α) / (1 - α) := div_pos (by linarith [hα.2]) h1m
  have hpow_top : Tendsto (fun d : ℝ ↦ d ^ ((3 * α - 1) / (1 - α))) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun d : ℝ ↦ (d ^ ((1 - 3 * α) / (1 - α)))⁻¹) (𝓝[>] 0) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun d hd ↦
        Real.rpow_pos_of_pos hd _⟩
      have hc : Continuous fun d : ℝ ↦ d ^ ((1 - 3 * α) / (1 - α)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr hpos_exp.le
      simpa [Real.zero_rpow hpos_exp.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [← Real.rpow_neg (le_of_lt hd)]
    congr 1; ring
  exact (Filter.Tendsto.neg_mul_atTop hc_neg hF hpow_top).congr' heq.symm

end Papers.arxiv_2602_12999
