module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630v1, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.AsymptoticOCP

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences

/-!
# Optimal Release Time Attainment for Finite-Width Pulses

Formalizes the period-shift reduction and joint continuity of the single-pulse endpoint map,
openness of `ℐ_S`, and attainment of period-normalized optimal release times
`t₀^{S*} ∈ [1/S, 1/S + T]` with `p_S^* < p^T_M` before `t₀^{S*}` and `p_S^* = p^T_M` from
`t₀^{S*}` onward (`proofs_ocp.tex:220-230`). Convergence of `t₀^{S*}` and the unnormalized
counterexample are formalized in `Papers.arxiv_2601_08630.AsymptoticTheorem`.

## Main declarations

* `Papers.arxiv_2601_08630.controlSol_singlePulse_add_nat_mul_T`,
  `mem_admissibleEfforts_iff_gt_maximal_Icc`.
* `Papers.arxiv_2601_08630.continuousOn_controlSol_singlePulse_endpoint`,
  `isOpen_admissibleEfforts`, `optimalEffort_not_mem_admissibleEfforts`.
* `Papers.arxiv_2601_08630.eq_maximal_after_and_lt_before_of_eq_at_release`,
  `exists_optimalReleaseTime_period`.

## Source correspondence

* `main_results.tex`: Theorem `OCP_asymptotic`
  (`main_results.tex:239-257`).
* `proofs_ocp.tex`: Attainment of `(t₀^{S*}, p_S^*)`
  (`proofs_ocp.tex:220-230`).

## Formalization Notes

None (the unbounded unnormalized release-time issue is treated in `AsymptoticTheorem`).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

private lemma period_pos_m {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) : 0 < T :=
  (isTimePeriodic_iff.mp (hasBistableODEHyps_iff.mp hf).2.1).1

private lemma abs_projIcc_sub_le (x y : ℝ) :
    |(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) -
      (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)| ≤ |x - y| := by
  simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
    (LipschitzWith.projIcc zero_le_one).dist_le_mul x y

/-! ### Period-shift invariance and `[1/S, 1/S + T]` reduction -/

private lemma controlSol_singlePulse_add_T {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C t₀ S : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC : 0 ≤ C) (hS : 0 < S) (ht₀ : 1 / S ≤ t₀) :
    ∀ t ∈ Ici (0 : ℝ),
      controlSol f g K (singlePulseControl C (t₀ + T) (1 / S)) 0 (t + T) =
        controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 t := by
  have hT := period_pos_m hf
  have h1S_pos : 0 < 1 / S := one_div_pos.mpr hS
  have ht₀T : 1 / S ≤ t₀ + T := by linarith
  let p := controlSol f g K (singlePulseControl C t₀ (1 / S)) 0
  let q := controlSol f g K (singlePulseControl C (t₀ + T) (1 / S)) 0
  have hp_spec := controlSol_spec (u := singlePulseControl C t₀ (1 / S)) hf hg hK
    (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ integrableOn_singlePulseControl)
    (ae_nonneg_singlePulseControl hC h1S_pos)
  have hq_spec := controlSol_spec (u := singlePulseControl C (t₀ + T) (1 / S)) hf hg hK
    (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ integrableOn_singlePulseControl)
    (ae_nonneg_singlePulseControl hC h1S_pos)
  obtain ⟨hp_mem, hp_cont, hp_0, _, hp_int⟩ := isCaratheodoryControlSol_iff.mp hp_spec
  obtain ⟨hq_mem, hq_cont, hq_0, _, hq_int⟩ := isCaratheodoryControlSol_iff.mp hq_spec
  have hqT_0 : q T = 0 :=
    controlSol_singlePulse_zero_pre hf hg hK hC hS ht₀T T ⟨hT.le, by linarith⟩
  have hf_per := (isTimePeriodic_iff.mp (hasBistableODEHyps_iff.mp hf).2.1).2
  have hK_per := (hasCarryingCapacityHyp_iff.mp hK).2.2.1
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨⟨Lg, hLg⟩, _, _, _⟩ := hasControlWeightHyp_iff.mp hg
  obtain ⟨Kmin, hKmin_pos, hKmin⟩ := hK.exists_pos_min
  intro b hb
  have hL_p := isCaratheodoryLipschitzOn_clampedControlVF (u := singlePulseControl C t₀ (1 / S))
    hf hLf hLg hK hKmin_pos hKmin le_rfl hb integrableOn_singlePulseControl
  have hL_q := isCaratheodoryLipschitzOn_clampedControlVF
    (u := singlePulseControl C (t₀ + T) (1 / S))
    hf hLf hLg hK hKmin_pos hKmin le_rfl (add_nonneg hb hT.le) integrableOn_singlePulseControl
  have hp_cl : ∀ r ∈ Icc (0 : ℝ) b, p r = (0 : ℝ) + ∫ s in (0 : ℝ)..r,
      clampedControlVF f g K (singlePulseControl C t₀ (1 / S)) s (p s) := fun r hr ↦ by
    dsimp only [p]
    rw [hp_int r hr.1]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs
      simp only [clampedControlVF_apply, Set.projIcc_of_mem _ (hp_mem s hs.1)]
  let qshift : ℝ → ℝ := fun r ↦ q (r + T)
  have hq_cl_all : IntegrableOn
      (fun s ↦ clampedControlVF f g K (singlePulseControl C (t₀ + T) (1 / S)) s (q s))
      (Icc 0 (b + T)) :=
    hL_q.integrableOn_comp (hq_cont.mono Icc_subset_Ici_self)
  have hqshift_cl : ∀ r ∈ Icc (0 : ℝ) b, qshift r = (0 : ℝ) + ∫ s in (0 : ℝ)..r,
      clampedControlVF f g K (singlePulseControl C t₀ (1 / S)) s (qshift s) := fun r hr ↦ by
    have hrT_nn : 0 ≤ r + T := add_nonneg hr.1 hT.le
    have hq_proj : ∀ s ∈ Ici (0 : ℝ),
        (Set.projIcc (0 : ℝ) 1 zero_le_one (q s) : ℝ) = q s := fun s hs ↦
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hq_mem s hs))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (hq_cl_all.mono_set (Icc_subset_Icc_right
          (le_add_of_nonneg_left (show (0 : ℝ) ≤ b from hb)))))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (show T ≤ r + T by linarith [hr.1])).mpr
        (hq_cl_all.mono_set (Icc_subset_Icc hT.le (by linarith [hr.2]))))
    have hq_T_eq : (∫ s in (0 : ℝ)..T,
        clampedControlVF f g K (singlePulseControl C (t₀ + T) (1 / S)) s (q s)) = 0 := by
      have h1 := hq_int T hT.le
      have hc : (∫ s in (0 : ℝ)..T,
          clampedControlVF f g K (singlePulseControl C (t₀ + T) (1 / S)) s (q s)) =
          ∫ s in (0 : ℝ)..T, (f s (q s) +
            (singlePulseControl C (t₀ + T) (1 / S) s / K s) * g (q s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT.le] at hs
          rw [clampedControlVF_apply, hq_proj s hs.1]
      rw [hc]; linarith
    have hq_rT : q (r + T) = (∫ s in T..(r + T),
        clampedControlVF f g K (singlePulseControl C (t₀ + T) (1 / S)) s (q s)) := by
      have h1 := hq_int (r + T) hrT_nn
      have hc : (∫ s in (0 : ℝ)..(r + T),
          clampedControlVF f g K (singlePulseControl C (t₀ + T) (1 / S)) s (q s)) =
          ∫ s in (0 : ℝ)..(r + T), (f s (q s) +
            (singlePulseControl C (t₀ + T) (1 / S) s / K s) * g (q s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hrT_nn] at hs
          rw [clampedControlVF_apply, hq_proj s hs.1]
      linarith
    have hchg := intervalIntegral.integral_comp_mul_add
      (fun s ↦ clampedControlVF f g K (singlePulseControl C (t₀ + T) (1 / S)) s (q s))
      one_ne_zero T (a := (0 : ℝ)) (b := r)
    simp only [inv_one, one_smul, mul_zero, zero_add, one_mul] at hchg
    rw [show qshift r = q (r + T) from rfl, hq_rT, ← hchg, zero_add]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    have hper_f : f (s + T) (Set.projIcc (0 : ℝ) 1 zero_le_one (q (s + T)) : ℝ) =
        f s (Set.projIcc (0 : ℝ) 1 zero_le_one (q (s + T)) : ℝ) :=
      hf_per s hs.1 _ (Subtype.coe_prop _)
    have hper_K : K (s + T) = K s := hK_per s hs.1
    have hper_u : singlePulseControl C (t₀ + T) (1 / S) (s + T) =
        singlePulseControl C t₀ (1 / S) s := by
      rw [singlePulseControl_def, singlePulseControl_def]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; constructor <;> linarith [h1.1, h1.2]
      · exfalso; apply h1; constructor <;> linarith [h2.1, h2.2]
      · rfl
    simp only [clampedControlVF_apply, qshift, hper_f, hper_K, hper_u]
  have hqshift_cont : ContinuousOn qshift (Icc (0 : ℝ) b) :=
    hq_cont.comp (continuous_id.add continuous_const).continuousOn
      fun s hs ↦ add_nonneg hs.1 hT.le
  have heq_p := hL_p.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hp_cont.mono Icc_subset_Ici_self) hp_cl
  have heq_q := hL_p.eqOn_forwardSol_of_eq_add_intervalIntegral hqshift_cont hqshift_cl
  exact (heq_q (right_mem_Icc.mpr hb)).trans (heq_p (right_mem_Icc.mpr hb)).symm

/-- `T`-period shift invariance of single-pulse Carathéodory solutions. -/
theorem controlSol_singlePulse_add_nat_mul_T {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C t₀ S : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC : 0 ≤ C) (hS : 0 < S) (ht₀ : 1 / S ≤ t₀) :
    ∀ n : ℕ, ∀ t ∈ Ici (0 : ℝ),
      controlSol f g K (singlePulseControl C (t₀ + (n : ℝ) * T) (1 / S)) 0
          (t + (n : ℝ) * T) =
        controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 t := by
  have hT := period_pos_m hf
  intro n
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
      intro t ht
      have h1 : 1 / S ≤ t₀ + (n : ℝ) * T := by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hT.le]
      have hstep := controlSol_singlePulse_add_T hf hg hK hC hS h1 (t + (n : ℝ) * T)
        (add_nonneg ht (mul_nonneg n.cast_nonneg hT.le))
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← add_assoc]
      exact hstep.trans (ih t ht)

/-- Period-normalized characterization of `C ∈ ℐ_S` with `t₀ ∈ [1 / S, 1 / S + T]`. -/
theorem mem_admissibleEfforts_iff_gt_maximal_Icc {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T S C : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hS : 0 < S) :
    C ∈ admissibleEfforts f g K S ↔
      0 < C ∧ ∃ t₀ ∈ Icc (1 / S) (1 / S + T),
        maximalPeriodicSol f T t₀ <
          controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 t₀ := by
  have hT := period_pos_m hf
  rw [mem_admissibleEfforts_iff_gt_maximal hf hg hK hS]
  refine ⟨fun ⟨hC, t₀, ht₀, hgt⟩ ↦ ⟨hC, ?_⟩,
    fun ⟨hC, t₀, ht₀, hgt⟩ ↦ ⟨hC, t₀, ht₀.1, hgt⟩⟩
  let m : ℕ := Nat.floor ((t₀ - 1 / S) / T)
  let t₀' : ℝ := t₀ - (m : ℝ) * T
  have hm_ge : (m : ℝ) * T ≤ t₀ - 1 / S :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht₀) hT.le))
  have hm_lt : t₀ - 1 / S < ((m : ℝ) + 1) * T :=
    (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one ((t₀ - 1 / S) / T))
  have ht₀'_mem : t₀' ∈ Icc (1 / S) (1 / S + T) := ⟨by linarith, by linarith⟩
  have hshift_eq : controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 t₀ =
      controlSol f g K (singlePulseControl C t₀' (1 / S)) 0 t₀' := by
    have h := controlSol_singlePulse_add_nat_mul_T hf hg hK hC.le hS ht₀'_mem.1 m t₀'
      ((one_div_pos.mpr hS).le.trans ht₀'_mem.1)
    simpa only [t₀', sub_add_cancel] using h
  have hM_per := (isPeriodicOdefSol_iff.mp (maximalPeriodicSol_spec hf).1).2
  have hM_nat : ∀ k : ℕ, ∀ r ∈ Ici (0 : ℝ),
      maximalPeriodicSol f T (r + (k : ℝ) * T) = maximalPeriodicSol f T r := by
    intro k
    induction k with
    | zero => intro r _; simp
    | succ k ihk =>
        intro r hr
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hM_per _ (add_nonneg hr (mul_nonneg k.cast_nonneg hT.le)), ihk r hr]
  have hM_eq : maximalPeriodicSol f T t₀ = maximalPeriodicSol f T t₀' := by
    have h := hM_nat m t₀' ((one_div_pos.mpr hS).le.trans ht₀'_mem.1)
    simpa only [t₀', sub_add_cancel] using h
  rw [hshift_eq, hM_eq] at hgt
  exact ⟨t₀', ht₀'_mem, hgt⟩

/-! ### Joint continuity of `(C, t₀) ↦ p_{C, t₀}(t₀)` and openness of `ℐ_S` -/

private noncomputable def rescaledPulse (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (C t₀ S τ : ℝ) : ℝ :=
  controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 ((t₀ - 1 / S) + τ / S)

private noncomputable def rescaledPulseVF (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (C t₀ S s x : ℝ) : ℝ :=
  (1 / S) * f (t₀ - 1 / S + s / S) (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) +
    (C / K (t₀ - 1 / S + s / S)) * g (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)

private lemma isCaratheodoryLipschitzOn_rescaledPulseVF {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ}
    {T C t₀ S Kmin : ℝ} {Lf Lg : ℝ≥0}
    (hf : HasBistableODEHyps f T) (hLf : ∀ t ∈ Ici (0 : ℝ), LipschitzOnWith Lf (f t) (Icc 0 1))
    (hLg : LipschitzOnWith Lg g (Icc 0 1))
    (hK : HasCarryingCapacityHyp K T) (hKmin_pos : 0 < Kmin)
    (hKmin : ∀ t ∈ Ici (0 : ℝ), Kmin ≤ K t) (hC : 0 ≤ C) (hS : 0 < S) (ht₀ : 1 / S ≤ t₀) :
    ODE.IsCaratheodoryLipschitzOn (rescaledPulseVF f g K C t₀ S) 0 1
      (fun _ ↦ (1 / S) * (Lf : ℝ) + C / Kmin * (Lg : ℝ)) := by
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hcont_K := (hasCarryingCapacityHyp_iff.mp hK).2.1
  have htime_cont : ContinuousOn (fun s : ℝ ↦ t₀ - 1 / S + s / S) (Icc 0 1) :=
    (continuous_const.add (continuous_id.div_const S)).continuousOn
  have htime_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ t₀ - 1 / S + s / S := fun s hs ↦ by
    have : 0 ≤ s / S := div_nonneg hs.1 hS.le
    linarith [sub_nonneg.mpr ht₀]
  have hcont_x : ∀ x : ℝ, ContinuousOn (fun s ↦ rescaledPulseVF f g K C t₀ S s x) (Icc 0 1) :=
    fun x ↦ by
      have hp : (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ∈ Icc (0 : ℝ) 1 := Subtype.coe_prop _
      have h1 : ContinuousOn (fun s ↦ (1 / S) * f (t₀ - 1 / S + s / S)
          (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) (Icc 0 1) :=
        continuousOn_const.mul (hcont_f.comp (htime_cont.prodMk continuousOn_const)
          fun s hs ↦ ⟨htime_nn s hs, hp⟩)
      have h2 : ContinuousOn (fun s ↦ (C / K (t₀ - 1 / S + s / S)) *
          g (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)) (Icc 0 1) :=
        (continuousOn_const.div (hcont_K.comp htime_cont fun s hs ↦ htime_nn s hs)
          fun s hs ↦ (hK.pos_of_nonneg (htime_nn s hs)).ne').mul continuousOn_const
      exact h1.add h2
  refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Filter.Eventually.of_forall fun _ ↦ by positivity,
    fun x ↦ (hcont_x x).aestronglyMeasurable measurableSet_Icc,
    (hcont_x 0).integrableOn_Icc, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs x y
  have hs_nn := htime_nn s hs
  set px : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  set py : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)
  have hfl := (hLf _ hs_nn).dist_le_mul px (Subtype.coe_prop _) py (Subtype.coe_prop _)
  have hgl := hLg.dist_le_mul px (Subtype.coe_prop _) py (Subtype.coe_prop _)
  rw [Real.dist_eq, Real.dist_eq] at hfl hgl
  have hK_le : C / K (t₀ - 1 / S + s / S) ≤ C / Kmin :=
    div_le_div_of_nonneg_left hC hKmin_pos (hKmin _ hs_nn)
  have hrew : rescaledPulseVF f g K C t₀ S s x - rescaledPulseVF f g K C t₀ S s y =
      (1 / S) * (f (t₀ - 1 / S + s / S) px - f (t₀ - 1 / S + s / S) py) +
        (C / K (t₀ - 1 / S + s / S)) * (g px - g py) := by
    simp only [rescaledPulseVF, px, py]; ring
  rw [Real.norm_eq_abs, hrew, Real.norm_eq_abs]
  calc |(1 / S) * (f (t₀ - 1 / S + s / S) px - f (t₀ - 1 / S + s / S) py) +
          (C / K (t₀ - 1 / S + s / S)) * (g px - g py)|
      ≤ (1 / S) * |f (t₀ - 1 / S + s / S) px - f (t₀ - 1 / S + s / S) py| +
          (C / K (t₀ - 1 / S + s / S)) * |g px - g py| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (one_div_pos.mpr hS).le]
        · rw [abs_mul, abs_of_nonneg (div_nonneg hC (hK.pos_of_nonneg hs_nn).le)]
    _ ≤ (1 / S) * ((Lf : ℝ) * |px - py|) + (C / Kmin) * ((Lg : ℝ) * |px - py|) :=
        add_le_add (mul_le_mul_of_nonneg_left hfl (one_div_pos.mpr hS).le)
          (mul_le_mul hK_le hgl (abs_nonneg _) (div_nonneg hC hKmin_pos.le))
    _ = ((1 / S) * (Lf : ℝ) + C / Kmin * (Lg : ℝ)) * |px - py| := by ring
    _ ≤ ((1 / S) * (Lf : ℝ) + C / Kmin * (Lg : ℝ)) * |x - y| :=
        mul_le_mul_of_nonneg_left (abs_projIcc_sub_le x y) (by positivity)

private lemma rescaledPulse_eq_integral {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C t₀ S : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC : 0 ≤ C) (hS : 0 < S) (ht₀ : 1 / S ≤ t₀) :
    (∀ τ ∈ Icc (0 : ℝ) 1, rescaledPulse f g K C t₀ S τ ∈ Icc (0 : ℝ) 1) ∧
    ContinuousOn (rescaledPulse f g K C t₀ S) (Icc (0 : ℝ) 1) ∧
    rescaledPulse f g K C t₀ S 0 = 0 ∧
    rescaledPulse f g K C t₀ S 1 =
      controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 t₀ ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, rescaledPulse f g K C t₀ S τ =
      (0 : ℝ) + ∫ s in (0 : ℝ)..τ, rescaledPulseVF f g K C t₀ S s
        (rescaledPulse f g K C t₀ S s)) := by
  have h1S_pos : 0 < 1 / S := one_div_pos.mpr hS
  have hspec := controlSol_spec (u := singlePulseControl C t₀ (1 / S)) hf hg hK
    (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ integrableOn_singlePulseControl)
    (ae_nonneg_singlePulseControl hC h1S_pos)
  obtain ⟨hp_mem, hp_cont, _, _, _⟩ := isCaratheodoryControlSol_iff.mp hspec
  have hp_deriv := controlSol_singlePulse_hasDerivWithinAt hf hg hK hC hS ht₀
  have hmap : MapsTo (fun τ : ℝ ↦ (t₀ - 1 / S) + τ / S) (Icc (0 : ℝ) 1)
      (Icc (t₀ - 1 / S) t₀) := fun τ hτ ↦
    ⟨by linarith [div_nonneg hτ.1 hS.le],
     by have := div_le_div_of_nonneg_right hτ.2 hS.le; linarith⟩
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, rescaledPulse f g K C t₀ S τ ∈ Icc (0 : ℝ) 1 := fun τ hτ ↦
    hp_mem _ ((sub_nonneg.mpr ht₀).trans (hmap hτ).1)
  have hcont : ContinuousOn (rescaledPulse f g K C t₀ S) (Icc (0 : ℝ) 1) :=
    (hp_cont.mono fun x (hx : x ∈ Icc (t₀ - 1 / S) t₀) ↦ (sub_nonneg.mpr ht₀).trans hx.1).comp
      (continuous_const.add (continuous_id.div_const S)).continuousOn hmap
  have h0 : rescaledPulse f g K C t₀ S 0 = 0 := by
    simp only [rescaledPulse, zero_div, add_zero]
    exact controlSol_singlePulse_zero_pre hf hg hK hC hS ht₀ (t₀ - 1 / S)
      ⟨sub_nonneg.mpr ht₀, le_rfl⟩
  have h1 : rescaledPulse f g K C t₀ S 1 =
      controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 t₀ := by
    simp only [rescaledPulse, sub_add_cancel]
  have hd_u : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (rescaledPulse f g K C t₀ S)
        (rescaledPulseVF f g K C t₀ S τ (rescaledPulse f g K C t₀ S τ)) (Icc (0 : ℝ) 1) τ :=
    fun τ hτ ↦ by
      have hd_lin : HasDerivWithinAt (fun s : ℝ ↦ (t₀ - 1 / S) + s / S) (1 / S)
          (Icc (0 : ℝ) 1) τ := by
        have hd_at := ((hasDerivAt_id τ).div_const S).const_add (t₀ - 1 / S)
        convert hd_at.hasDerivWithinAt using 1; simp only [one_div, id_eq]
      have hd_p := (hp_deriv _ (hmap hτ)).comp τ hd_lin hmap
      have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one (rescaledPulse f g K C t₀ S τ) : ℝ) =
          rescaledPulse f g K C t₀ S τ :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hmem τ hτ))
      have halg : (f ((t₀ - 1 / S) + τ / S) (rescaledPulse f g K C t₀ S τ) +
          (C * S / K ((t₀ - 1 / S) + τ / S)) * g (rescaledPulse f g K C t₀ S τ)) * (1 / S) =
          rescaledPulseVF f g K C t₀ S τ (rescaledPulse f g K C t₀ S τ) := by
        dsimp only [rescaledPulseVF]
        rw [hproj]
        dsimp only [rescaledPulse]
        field_simp [hS.ne']
      exact hd_p.congr_deriv halg
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hcont_K := (hasCarryingCapacityHyp_iff.mp hK).2.1
  have hcont_rhs : ContinuousOn
      (fun s ↦ rescaledPulseVF f g K C t₀ S s (rescaledPulse f g K C t₀ S s)) (Icc 0 1) := by
    have htime_c : ContinuousOn (fun s : ℝ ↦ t₀ - 1 / S + s / S) (Icc 0 1) :=
      (continuous_const.add (continuous_id.div_const S)).continuousOn
    have htime_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ t₀ - 1 / S + s / S := fun s hs ↦
      (sub_nonneg.mpr ht₀).trans (hmap hs).1
    have hproj_eq : ∀ s ∈ Icc (0 : ℝ) 1,
        (Set.projIcc (0 : ℝ) 1 zero_le_one (rescaledPulse f g K C t₀ S s) : ℝ) =
          rescaledPulse f g K C t₀ S s := fun s hs ↦
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hmem s hs))
    have hp_c := hcont
    have hf_c : ContinuousOn (fun s ↦ (1 / S) * f (t₀ - 1 / S + s / S)
        (Set.projIcc (0 : ℝ) 1 zero_le_one (rescaledPulse f g K C t₀ S s) : ℝ)) (Icc 0 1) :=
      ContinuousOn.congr
        ((continuousOn_const (c := 1 / S)).mul (hcont_f.comp (htime_c.prodMk hp_c)
          fun s hs ↦ ⟨htime_nn s hs, hmem s hs⟩))
        (fun s hs ↦ by
          simp only [Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair,
            hproj_eq s hs])
    have hg_c : ContinuousOn (fun s ↦ (C / K (t₀ - 1 / S + s / S)) * g
        (Set.projIcc (0 : ℝ) 1 zero_le_one (rescaledPulse f g K C t₀ S s) : ℝ)) (Icc 0 1) :=
      ContinuousOn.congr
        (((continuousOn_const (c := C)).div (hcont_K.comp htime_c fun s hs ↦ htime_nn s hs)
          fun s hs ↦ (hK.pos_of_nonneg (htime_nn s hs)).ne').mul
          (hg.continuousOn.comp hp_c fun s hs ↦ hmem s hs))
        (fun s hs ↦ by
          simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply, hproj_eq s hs])
    exact hf_c.add hg_c
  refine ⟨hmem, hcont, h0, h1, fun τ hτ ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
    (hcont.mono (Icc_subset_Icc_right hτ.2))
    (fun s hs ↦ (hd_u s (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le hτ.2⟩)).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le hτ.2)))
    ((hcont_rhs.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1)
  linarith

/-- Joint continuity of `(C, t₀) ↦ controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 t₀` on
`[0, +∞) × [1 / S, +∞)` for fixed `S > 0`. -/
theorem continuousOn_controlSol_singlePulse_endpoint {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T S : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hS : 0 < S) :
    ContinuousOn (fun q : ℝ × ℝ ↦ controlSol f g K (singlePulseControl q.1 q.2 (1 / S)) 0 q.2)
      (Ici (0 : ℝ) ×ˢ Ici (1 / S)) := by
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨⟨Lg, hLg⟩, _, _, _⟩ := hasControlWeightHyp_iff.mp hg
  obtain ⟨Kmin, hKmin_pos, hKmin⟩ := hK.exists_pos_min
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hcont_K := (hasCarryingCapacityHyp_iff.mp hK).2.1
  rw [Metric.continuousOn_iff]
  rintro ⟨C₁, t₁⟩ hq₁ ε hε
  have hC₁ : 0 ≤ C₁ := hq₁.1
  have ht₁ : 1 / S ≤ t₁ := hq₁.2
  let kC : ℝ := (1 / S) * (Lf : ℝ) + C₁ / Kmin * (Lg : ℝ)
  let E : ℝ := Real.exp kC
  have hE_pos : 0 < E := Real.exp_pos kC
  let η : ℝ := ε / (2 * E)
  have hη_pos : 0 < η := by positivity
  have hunif_f := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hcont_f.mono (Set.prod_mono (Icc_subset_Ici_self : Icc (0 : ℝ) (t₁ + 1) ⊆ Ici 0)
      Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at hunif_f
  obtain ⟨δf, hδf_pos, hδf⟩ := hunif_f (S * η / 3) (by positivity)
  have hKinv_cont : ContinuousOn (fun t ↦ (K t)⁻¹) (Icc (0 : ℝ) (t₁ + 1)) :=
    (hcont_K.mono Icc_subset_Ici_self).inv₀ fun t ht ↦ (hK.pos_of_nonneg ht.1).ne'
  have hunif_K := isCompact_Icc.uniformContinuousOn_of_continuous hKinv_cont
  rw [Metric.uniformContinuousOn_iff] at hunif_K
  obtain ⟨δK, hδK_pos, hδK⟩ := hunif_K (η / (3 * (C₁ + 1))) (by positivity)
  let δ : ℝ := min (min (1 : ℝ) (min δf δK)) (η * Kmin / 3)
  have hδ_pos : 0 < δ := lt_min (lt_min one_pos (lt_min hδf_pos hδK_pos)) (by positivity)
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨C₂, t₂⟩ hq₂ hdist
  have hC₂ : 0 ≤ C₂ := hq₂.1
  have ht₂ : 1 / S ≤ t₂ := hq₂.2
  have hdC : |C₂ - C₁| < δ := by
    simpa only [Real.dist_eq] using (le_max_left _ _).trans_lt hdist
  have hdt : |t₂ - t₁| < δ := by
    simpa only [Real.dist_eq] using (le_max_right _ _).trans_lt hdist
  have hdt1 : |t₂ - t₁| < 1 := hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdt_f : |t₂ - t₁| < δf :=
    hdt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdt_K : |t₂ - t₁| < δK :=
    hdt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hdC_eta : |C₂ - C₁| < η * Kmin / 3 := hdC.trans_le (min_le_right _ _)
  obtain ⟨hm1, hc1, h01, h11, hi1⟩ := rescaledPulse_eq_integral hf hg hK hC₁ hS ht₁
  obtain ⟨hm2, hc2, h02, h12, hi2⟩ := rescaledPulse_eq_integral hf hg hK hC₂ hS ht₂
  have hL1 := isCaratheodoryLipschitzOn_rescaledPulseVF hf hLf hLg hK hKmin_pos hKmin
    hC₁ hS ht₁
  have hL2 := isCaratheodoryLipschitzOn_rescaledPulseVF hf hLf hLg hK hKmin_pos hKmin
    hC₂ hS ht₂
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hL1 hc1 hc2
    (hL2.integrableOn_comp hc2)
    (fun τ hτ ↦ by rw [h01]; exact hi1 τ hτ)
    (fun τ hτ ↦ by rw [h02]; exact hi2 τ hτ)
    1 (right_mem_Icc.mpr zero_le_one)
  simp only [h01, h02, sub_self, norm_zero, zero_add, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, one_mul, Real.norm_eq_abs] at hgr
  have hrem_int : IntervalIntegrable
      (fun s ↦ |rescaledPulseVF f g K C₁ t₁ S s (rescaledPulse f g K C₂ t₂ S s) -
        rescaledPulseVF f g K C₂ t₂ S s (rescaledPulse f g K C₂ t₂ S s)|) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((hL1.integrableOn_comp hc2).sub (hL2.integrableOn_comp hc2)).norm
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      |rescaledPulseVF f g K C₁ t₁ S s (rescaledPulse f g K C₂ t₂ S s) -
        rescaledPulseVF f g K C₂ t₂ S s (rescaledPulse f g K C₂ t₂ S s)| ≤ η := fun s hs ↦ by
    set u := (Set.projIcc (0 : ℝ) 1 zero_le_one (rescaledPulse f g K C₂ t₂ S s) : ℝ)
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := Subtype.coe_prop _
    have ht1_mem : t₁ - 1 / S + s / S ∈ Icc (0 : ℝ) (t₁ + 1) :=
      ⟨by linarith [sub_nonneg.mpr ht₁, div_nonneg hs.1 hS.le],
       by have := div_le_div_of_nonneg_right hs.2 hS.le; linarith⟩
    have ht2_mem : t₂ - 1 / S + s / S ∈ Icc (0 : ℝ) (t₁ + 1) :=
      ⟨by linarith [sub_nonneg.mpr ht₂, div_nonneg hs.1 hS.le],
       by have := div_le_div_of_nonneg_right hs.2 hS.le; linarith [(abs_lt.mp hdt1).2]⟩
    have htdist : dist (t₁ - 1 / S + s / S) (t₂ - 1 / S + s / S) = |t₂ - t₁| := by
      rw [Real.dist_eq, abs_sub_comm]; ring_nf
    have hqdist : dist (t₁ - 1 / S + s / S, u) (t₂ - 1 / S + s / S, u) < δf := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨htdist ▸ hdt_f, by simp [hδf_pos]⟩
    have hf_diff : |f (t₁ - 1 / S + s / S) u - f (t₂ - 1 / S + s / S) u| < S * η / 3 := by
      simpa only [Real.dist_eq, Function.uncurry_apply_pair] using
        hδf _ ⟨ht1_mem, hu_mem⟩ _ ⟨ht2_mem, hu_mem⟩ hqdist
    have hK_diff : |(K (t₁ - 1 / S + s / S))⁻¹ - (K (t₂ - 1 / S + s / S))⁻¹| <
        η / (3 * (C₁ + 1)) := by
      simpa only [Real.dist_eq] using hδK _ ht1_mem _ ht2_mem (htdist ▸ hdt_K)
    have hrew : rescaledPulseVF f g K C₁ t₁ S s (rescaledPulse f g K C₂ t₂ S s) -
          rescaledPulseVF f g K C₂ t₂ S s (rescaledPulse f g K C₂ t₂ S s) =
        (1 / S) * (f (t₁ - 1 / S + s / S) u - f (t₂ - 1 / S + s / S) u) +
          ((C₁ * ((K (t₁ - 1 / S + s / S))⁻¹ - (K (t₂ - 1 / S + s / S))⁻¹)) +
            (C₁ - C₂) * (K (t₂ - 1 / S + s / S))⁻¹) * g u := by
      simp only [rescaledPulseVF, u, div_eq_mul_inv]; ring
    rw [hrew]
    have ht1_term : |(1 / S) * (f (t₁ - 1 / S + s / S) u - f (t₂ - 1 / S + s / S) u)| ≤ η / 3 := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hS)]
      calc (1 / S) * |f (t₁ - 1 / S + s / S) u - f (t₂ - 1 / S + s / S) u|
          ≤ (1 / S) * (S * η / 3) := mul_le_mul_of_nonneg_left hf_diff.le (one_div_pos.mpr hS).le
        _ = η / 3 := by field_simp [hS.ne']
    have ht2_term : |C₁ * ((K (t₁ - 1 / S + s / S))⁻¹ - (K (t₂ - 1 / S + s / S))⁻¹)| ≤
        η / 3 := by
      rw [abs_mul, abs_of_nonneg hC₁]
      calc C₁ * |(K (t₁ - 1 / S + s / S))⁻¹ - (K (t₂ - 1 / S + s / S))⁻¹|
          ≤ C₁ * (η / (3 * (C₁ + 1))) := mul_le_mul_of_nonneg_left hK_diff.le hC₁
        _ ≤ (C₁ + 1) * (η / (3 * (C₁ + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 3 := by field_simp [(show (C₁ + 1) ≠ 0 by positivity)]
    have hK2_pos : 0 < K (t₂ - 1 / S + s / S) := hK.pos_of_nonneg ht2_mem.1
    have hK2_inv_le : |(K (t₂ - 1 / S + s / S))⁻¹| ≤ Kmin⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hK2_pos)]
      exact inv_anti₀ hKmin_pos (hKmin _ ht2_mem.1)
    have ht3_term : |(C₁ - C₂) * (K (t₂ - 1 / S + s / S))⁻¹| ≤ η / 3 := by
      rw [abs_mul, abs_sub_comm]
      calc |C₂ - C₁| * |(K (t₂ - 1 / S + s / S))⁻¹|
          ≤ (η * Kmin / 3) * Kmin⁻¹ :=
            mul_le_mul hdC_eta.le hK2_inv_le (abs_nonneg _) (by positivity)
        _ = η / 3 := by field_simp [hKmin_pos.ne']
    have hg_le1 : |g u| ≤ 1 := by
      rw [abs_of_nonneg (hg.nonneg_of_mem hu_mem)]; exact hg.le_one_of_mem hu_mem
    have hmul_g :
        |((C₁ * ((K (t₁ - 1 / S + s / S))⁻¹ - (K (t₂ - 1 / S + s / S))⁻¹)) +
            (C₁ - C₂) * (K (t₂ - 1 / S + s / S))⁻¹) * g u| ≤ 2 * η / 3 := by
      rw [abs_mul]
      calc |C₁ * ((K (t₁ - 1 / S + s / S))⁻¹ - (K (t₂ - 1 / S + s / S))⁻¹) +
              (C₁ - C₂) * (K (t₂ - 1 / S + s / S))⁻¹| * |g u|
          ≤ (η / 3 + η / 3) * 1 :=
            mul_le_mul ((abs_add_le _ _).trans (add_le_add ht2_term ht3_term)) hg_le1
              (abs_nonneg _) (by positivity)
        _ = 2 * η / 3 := by ring
    linarith [abs_add_le
      ((1 / S) * (f (t₁ - 1 / S + s / S) u - f (t₂ - 1 / S + s / S) u))
      (((C₁ * ((K (t₁ - 1 / S + s / S))⁻¹ - (K (t₂ - 1 / S + s / S))⁻¹)) +
        (C₁ - C₂) * (K (t₂ - 1 / S + s / S))⁻¹) * g u)]
  have hint_le := intervalIntegral.integral_mono_on zero_le_one hrem_int
    intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_le
  rw [Real.dist_eq, abs_sub_comm, ← h11, ← h12]
  calc |rescaledPulse f g K C₁ t₁ S 1 - rescaledPulse f g K C₂ t₂ S 1|
      ≤ (∫ s in (0 : ℝ)..1,
          |rescaledPulseVF f g K C₁ t₁ S s (rescaledPulse f g K C₂ t₂ S s) -
            rescaledPulseVF f g K C₂ t₂ S s (rescaledPulse f g K C₂ t₂ S s)|) * E := hgr
    _ ≤ η * E := mul_le_mul_of_nonneg_right hint_le hE_pos.le
    _ = ε / 2 := by simp only [η]; field_simp [hE_pos.ne']
    _ < ε := half_lt_self hε

/-- Openness of `admissibleEfforts f g K S` (`proofs_ocp.tex:225`). -/
theorem isOpen_admissibleEfforts {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T S : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hS : 0 < S) :
    IsOpen (admissibleEfforts f g K S) := by
  rw [Metric.isOpen_iff]
  intro C hC_mem
  rw [mem_admissibleEfforts_iff_gt_maximal hf hg hK hS] at hC_mem
  obtain ⟨hC_pos, t₀, ht₀, hgt⟩ := hC_mem
  have hcont_all := continuousOn_controlSol_singlePulse_endpoint hf hg hK hS
  have hcont_C : ContinuousOn
      (fun C' ↦ controlSol f g K (singlePulseControl C' t₀ (1 / S)) 0 t₀) (Ici (0 : ℝ)) := by
    have hmap : ContinuousOn (fun C' : ℝ ↦ (C', t₀)) (Ici (0 : ℝ)) :=
      continuousOn_id.prodMk continuousOn_const
    exact hcont_all.comp hmap fun C' hC' ↦ ⟨hC', ht₀⟩
  have hcontAt : ContinuousAt
      (fun C' ↦ controlSol f g K (singlePulseControl C' t₀ (1 / S)) 0 t₀) C :=
    (hcont_C C hC_pos.le).continuousAt (Ici_mem_nhds hC_pos)
  have hev : ∀ᶠ C' in 𝓝 C, C' ∈ Ioi (0 : ℝ) ∧
      maximalPeriodicSol f T t₀ < controlSol f g K (singlePulseControl C' t₀ (1 / S)) 0 t₀ :=
    Filter.Eventually.and (Ioi_mem_nhds hC_pos) (hcontAt.eventually (Ioi_mem_nhds hgt))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun C' hC' ↦ ?_⟩
  obtain ⟨hC'_pos, hC'_gt⟩ := hδ hC'
  exact (mem_admissibleEfforts_iff_gt_maximal hf hg hK hS).mpr ⟨hC'_pos, t₀, ht₀, hC'_gt⟩

/-- The infimum `C_S^*` does not belong to the open set `ℐ_S` because `ℐ_S` is open. -/
theorem optimalEffort_not_mem_admissibleEfforts {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T S : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hS : 0 < S) :
    optimalEffort f g K S ∉ admissibleEfforts f g K S := by
  intro hmem
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_admissibleEfforts hf hg hK hS) _ hmem
  have hsub_mem : optimalEffort f g K S - δ / 2 ∈ admissibleEfforts f g K S := by
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hle := csInf_le (admissibleEfforts_bddBelow f g K S) hsub_mem
  rw [← optimalEffort_def] at hle
  linarith

/-! ### Period-normalized threshold optimizer `t₀^{S*} ∈ [1/S, 1/S + T]` -/

/-- Any threshold release `(C, t₀)` with `p(t₀) = p^T_M(t₀)` satisfies `p(t) < p^T_M(t)` on
`[0, t₀)` and `p(t) = p^T_M(t)` on `[t₀, +∞)` (`proofs_ocp.tex:221-229`). -/
theorem eq_maximal_after_and_lt_before_of_eq_at_release {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ}
    {T S C t₀ : ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC : 0 < C) (hS : 0 < S) (ht₀ : 1 / S ≤ t₀)
    (heq : controlSol f g K (singlePulseControl C t₀ (1 / S)) 0 t₀ =
      maximalPeriodicSol f T t₀) :
    let p := controlSol f g K (singlePulseControl C t₀ (1 / S)) 0
    (∀ t ∈ Ici t₀, p t = maximalPeriodicSol f T t) ∧
    (∀ t ∈ Ico (0 : ℝ) t₀, p t < maximalPeriodicSol f T t) := by
  intro p
  have h1S_pos : 0 < 1 / S := one_div_pos.mpr hS
  have ht₀_nn : 0 ≤ t₀ := h1S_pos.le.trans ht₀
  have hspec := controlSol_spec (u := singlePulseControl C t₀ (1 / S)) hf hg hK
    (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ integrableOn_singlePulseControl)
    (ae_nonneg_singlePulseControl hC.le h1S_pos)
  have hu0_after : ∀ᵐ s ∂volume.restrict (Ioi t₀), singlePulseControl C t₀ (1 / S) s = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [singlePulseControl_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hs)
  have hp_after := controlSol_isOdefSol_after hf hg hK (fun _ _ ↦ integrableOn_singlePulseControl)
    ht₀_nn hu0_after hspec
  obtain ⟨hM_per, hM_Ioo, _⟩ := maximalPeriodicSol_spec hf
  have hM_sol := (isPeriodicOdefSol_iff.mp hM_per).1
  have hM_after : IsOdefSolFrom f t₀ (p t₀) (maximalPeriodicSol f T) :=
    isOdefSolFrom_iff.mpr ⟨isOdefSol_iff.mpr
      ⟨fun s hs ↦ (isOdefSol_iff.mp hM_sol).1 s (ht₀_nn.trans hs),
       fun s hs ↦ ((isOdefSol_iff.mp hM_sol).2 s (ht₀_nn.trans hs)).mono
         (Ici_subset_Ici.mpr ht₀_nn)⟩, heq.symm⟩
  have hEq_after : ∀ t ∈ Ici t₀, p t = maximalPeriodicSol f T t := fun t ht ↦
    isOdefSolFrom_unique hf ht₀_nn hp_after hM_after t ht
  refine ⟨hEq_after, fun t ht ↦ ?_⟩
  by_cases ht_pre : t ≤ t₀ - 1 / S
  · have hp_0 : p t = 0 :=
      controlSol_singlePulse_zero_pre hf hg hK hC.le hS ht₀ t ⟨ht.1, ht_pre⟩
    rw [hp_0]
    exact (hM_Ioo t ht.1).1
  · push Not at ht_pre
    by_contra hle
    push Not at hle
    let d : ℝ → ℝ := fun s ↦ p s - maximalPeriodicSol f T s
    have hp_deriv := controlSol_singlePulse_hasDerivWithinAt hf hg hK hC.le hS ht₀
    have hM_cont : ContinuousOn (maximalPeriodicSol f T) (Icc (t₀ - 1 / S) t₀) :=
      (maximalPeriodicSol_continuousOn hf).mono fun _ hs ↦ (sub_nonneg.mpr ht₀).trans hs.1
    have hd_cont : ContinuousOn d (Icc (t₀ - 1 / S) t₀) :=
      ContinuousOn.sub (fun s hs ↦ (hp_deriv s hs).continuousWithinAt) hM_cont
    have hd_deriv_eq : ∀ s ∈ Icc (t₀ - 1 / S) t₀, p s = maximalPeriodicSol f T s →
        ∃ d' > 0, HasDerivWithinAt d d' (Icc (t₀ - 1 / S) t₀) s := fun s hs hps ↦ by
      have hs0 : 0 ≤ s := (sub_nonneg.mpr ht₀).trans hs.1
      have hM_d : HasDerivWithinAt (maximalPeriodicSol f T)
          (f s (maximalPeriodicSol f T s)) (Icc (t₀ - 1 / S) t₀) s :=
        ((isOdefSol_iff.mp hM_sol).2 s hs0).mono fun _ hr ↦ (sub_nonneg.mpr ht₀).trans hr.1
      have hd_s := (hp_deriv s hs).sub hM_d
      dsimp only [p] at hps
      rw [hps, add_sub_cancel_left] at hd_s
      have hd'_pos : 0 < (C * S / K s) * g (maximalPeriodicSol f T s) :=
        mul_pos (div_pos (mul_pos hC hS) (hK.pos_of_nonneg hs0))
          (hg.pos_of_mem_Ico (Ioo_subset_Ico_self (hM_Ioo s hs0)))
      exact ⟨_, hd'_pos, hd_s⟩
    obtain ⟨dt₀, hdt₀_pos, hdt₀_deriv⟩ := hd_deriv_eq t₀ ⟨sub_le_self _ h1S_pos.le, le_rfl⟩ heq
    have hslope_t₀ := hasDerivWithinAt_iff_tendsto_slope.mp hdt₀_deriv
    have hsub_lt : 𝓝[<] t₀ ≤ 𝓝[Icc (t₀ - 1 / S) t₀ \ {t₀}] t₀ := by
      refine nhdsWithin_le_of_mem ?_
      filter_upwards [Ioo_mem_nhdsLT (show t < t₀ from ht.2)] with r hr
      exact ⟨⟨ht_pre.le.trans hr.1.le, hr.2.le⟩, hr.2.ne⟩
    have hslope_pos_ev : ∀ᶠ r in 𝓝[<] t₀, 0 < slope d t₀ r :=
      (hslope_t₀.mono_left hsub_lt).eventually (Ioi_mem_nhds hdt₀_pos)
    have hd_neg_ev : ∀ᶠ r in 𝓝[<] t₀, d r < 0 := by
      filter_upwards [hslope_pos_ev, self_mem_nhdsWithin] with r hr_sl hr_lt
      rw [slope_def_field, show d t₀ = 0 from sub_eq_zero.mpr heq, sub_zero] at hr_sl
      exact (div_pos_iff.mp hr_sl).elim (fun h ↦ absurd h.2 (not_lt.mpr (sub_neg.mpr hr_lt).le))
        (fun h ↦ h.1)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hd_neg_ev
    obtain ⟨a', ha'_lt, ha'_neg⟩ := hd_neg_ev
    let r₀ : ℝ := max t ((t₀ + max t (t₀ - a' / 2)) / 2)
    have ht_le_r₀ : t ≤ r₀ := le_max_left _ _
    have hr₀_lt_t₀ : r₀ < t₀ := by
      refine max_lt ht.2 ?_
      have : max t (t₀ - a' / 2) < t₀ := max_lt ht.2 (by linarith)
      linarith
    have ha'_lt_r₀ : t₀ - a' < r₀ := by
      have : t₀ - a' / 2 ≤ max t (t₀ - a' / 2) := le_max_right _ _
      have : (t₀ + max t (t₀ - a' / 2)) / 2 ≤ r₀ := le_max_right _ _
      linarith
    have hr_neg : ∀ r ∈ Ico r₀ t₀, d r < 0 := fun r hr ↦ by
      refine ha'_neg ?_ hr.2
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2.le)]
      linarith [hr.1, ha'_lt_r₀]
    have h_not_r₀ : False := by
      by_cases ht_ge_r₀ : r₀ ≤ t
      · have := hr_neg t ⟨ht_ge_r₀, ht.2⟩
        dsimp only [d] at this; linarith
      · let B : Set ℝ := {s ∈ Icc t r₀ | 0 ≤ d s}
        have hB_ne : B.Nonempty := ⟨t, ⟨le_rfl, ht_le_r₀⟩, sub_nonneg.mpr hle⟩
        have hB_closed : IsClosed B := by
          rw [show B = Icc t r₀ ∩ d ⁻¹' Ici 0 by ext s; simp [B] ]
          exact (hd_cont.mono (Icc_subset_Icc ht_pre.le hr₀_lt_t₀.le)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Ici
        set t₂ : ℝ := sSup B
        have ht₂_mem : t₂ ∈ B :=
          hB_closed.csSup_mem hB_ne ⟨r₀, fun _ (h : _ ∈ B) ↦ h.1.2⟩
        have ht₂_lt_r₀ : t₂ < r₀ := lt_of_le_of_ne ht₂_mem.1.2 fun h ↦ by
          have := hr_neg r₀ ⟨le_rfl, hr₀_lt_t₀⟩
          linarith [ht₂_mem.2, h ▸ ht₂_mem.2]
        have hd_neg_after : ∀ r ∈ Ioo t₂ t₀, d r < 0 := fun r hr ↦ by
          by_cases hrr₀ : r < r₀
          · by_contra hge
            push Not at hge
            have hr_mem : r ∈ B := ⟨⟨ht₂_mem.1.1.trans hr.1.le, hrr₀.le⟩, hge⟩
            exact (le_csSup ⟨r₀, fun _ (h : _ ∈ B) ↦ h.1.2⟩ hr_mem).not_gt hr.1
          · exact hr_neg r ⟨not_lt.mp hrr₀, hr.2⟩
        have hdt₂_eq : d t₂ = 0 := by
          refine le_antisymm ?_ ht₂_mem.2
          have hsub : 𝓝[>] t₂ ≤ 𝓝[Icc (t₀ - 1 / S) t₀] t₂ := nhdsWithin_le_of_mem (by
            filter_upwards [Ioo_mem_nhdsGT (ht₂_lt_r₀.trans hr₀_lt_t₀)] with r hr
            exact ⟨ht_pre.le.trans (ht₂_mem.1.1.trans hr.1.le), hr.2.le⟩)
          have ht₂_in : t₂ ∈ Icc (t₀ - 1 / S) t₀ :=
            ⟨ht_pre.le.trans ht₂_mem.1.1, (ht₂_lt_r₀.trans hr₀_lt_t₀).le⟩
          exact le_of_tendsto ((hd_cont t₂ ht₂_in).mono_left hsub) (by
            filter_upwards [Ioo_mem_nhdsGT (ht₂_lt_r₀.trans hr₀_lt_t₀)] with r hr
            exact (hd_neg_after r hr).le)
        obtain ⟨dt₂, hdt₂_pos, hdt₂_deriv⟩ := hd_deriv_eq t₂
          ⟨ht_pre.le.trans ht₂_mem.1.1, (ht₂_lt_r₀.trans hr₀_lt_t₀).le⟩ (sub_eq_zero.mp hdt₂_eq)
        have hslope_t₂ := hasDerivWithinAt_iff_tendsto_slope.mp hdt₂_deriv
        have hsub_gt : 𝓝[>] t₂ ≤ 𝓝[Icc (t₀ - 1 / S) t₀ \ {t₂}] t₂ := by
          refine nhdsWithin_le_of_mem ?_
          filter_upwards [Ioo_mem_nhdsGT (ht₂_lt_r₀.trans hr₀_lt_t₀)] with r hr
          exact ⟨⟨ht_pre.le.trans (ht₂_mem.1.1.trans hr.1.le), hr.2.le⟩, hr.1.ne'⟩
        have hev_pos := ((hslope_t₂.mono_left hsub_gt).eventually (Ioi_mem_nhds hdt₂_pos)).and
          (Ioo_mem_nhdsGT (ht₂_lt_r₀.trans hr₀_lt_t₀))
        obtain ⟨r, hr_sl, hr_Ioo⟩ := hev_pos.exists
        rw [slope_def_field, hdt₂_eq, sub_zero] at hr_sl
        have hdr_pos : 0 < d r := (div_pos_iff.mp hr_sl).elim (fun h ↦ h.1)
          (fun h ↦ absurd h.2 (not_lt.mpr (sub_pos.mpr hr_Ioo.1).le))
        linarith [hd_neg_after r hr_Ioo]
    exact h_not_r₀

/-- Existence of a period-normalized optimal release time `t₀^* ∈ [1/S, 1/S + T]` at `C_S^*`
satisfying `p_S^*(t) < p^T_M(t)` on `[0, t₀^*)` and `p_S^*(t) = p^T_M(t)` on `[t₀^*, +∞)`
(`proofs_ocp.tex:221-229`). -/
theorem exists_optimalReleaseTime_period {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T S : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hS : 0 < S)
    (hne : (admissibleEfforts f g K S).Nonempty) (hpos : 0 < optimalEffort f g K S) :
    ∃ t₀Star ∈ Icc (1 / S) (1 / S + T),
      let pStar := controlSol f g K (singlePulseControl (optimalEffort f g K S) t₀Star (1 / S)) 0
      pStar t₀Star = maximalPeriodicSol f T t₀Star ∧
      (∀ t ∈ Ici t₀Star, pStar t = maximalPeriodicSol f T t) ∧
      (∀ t ∈ Ico (0 : ℝ) t₀Star, pStar t < maximalPeriodicSol f T t) := by
  have hT := period_pos_m hf
  set C_S := optimalEffort f g K S
  have hC_not : C_S ∉ admissibleEfforts f g K S :=
    optimalEffort_not_mem_admissibleEfforts hf hg hK hS
  have hex_seq : ∀ n : ℕ, ∃ C ∈ admissibleEfforts f g K S,
      C < C_S + 1 / ((n : ℝ) + 1) := fun n ↦
    (csInf_lt_iff (admissibleEfforts_bddBelow f g K S) hne).mp
      (by rw [← optimalEffort_def]; exact lt_add_of_pos_right C_S (by positivity))
  choose C_seq hC_mem hC_lt using hex_seq
  have hex_t : ∀ n : ℕ, ∃ t ∈ Icc (1 / S) (1 / S + T),
      maximalPeriodicSol f T t < controlSol f g K (singlePulseControl (C_seq n) t (1 / S)) 0 t :=
    fun n ↦ ((mem_admissibleEfforts_iff_gt_maximal_Icc hf hg hK hS).mp (hC_mem n)).2
  choose t_seq ht_mem ht_gt using hex_t
  obtain ⟨t₀Star, ht₀_mem, φ, hφ_mono, ht_tend⟩ := isCompact_Icc.tendsto_subseq ht_mem
  have hC_ge : ∀ n : ℕ, C_S ≤ C_seq n := fun n ↦ by
    dsimp only [C_S]
    rw [optimalEffort_def]
    exact csInf_le (admissibleEfforts_bddBelow f g K S) (hC_mem n)
  have h_upper_tend : Tendsto (fun n : ℕ ↦ C_S + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 C_S) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_apply, add_zero] using
      (tendsto_const_nhds (x := C_S)).add (hdiv.comp hφ_mono.tendsto_atTop)
  have hC_tend : Tendsto (C_seq ∘ φ) atTop (𝓝 C_S) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper_tend
      (fun n ↦ hC_ge (φ n)) (fun n ↦ (hC_lt (φ n)).le)
  have hpair_tend : Tendsto (fun n ↦ (C_seq (φ n), t_seq (φ n))) atTop (𝓝 (C_S, t₀Star)) :=
    hC_tend.prodMk_nhds ht_tend
  have hcont_end := continuousOn_controlSol_singlePulse_endpoint hf hg hK hS
  have hend_tend : Tendsto
      (fun n ↦ controlSol f g K (singlePulseControl (C_seq (φ n)) (t_seq (φ n)) (1 / S)) 0
        (t_seq (φ n))) atTop
      (𝓝 (controlSol f g K (singlePulseControl C_S t₀Star (1 / S)) 0 t₀Star)) := by
    refine (hcont_end (C_S, t₀Star) ⟨hpos.le, ht₀_mem.1⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_tend ?_)
    exact Eventually.of_forall fun n ↦ ⟨(hpos.trans_le (hC_ge (φ n))).le, (ht_mem (φ n)).1⟩
  have hM_tend : Tendsto (fun n ↦ maximalPeriodicSol f T (t_seq (φ n))) atTop
      (𝓝 (maximalPeriodicSol f T t₀Star)) := by
    have ht₀_nn : 0 ≤ t₀Star := (one_div_pos.mpr hS).le.trans ht₀_mem.1
    exact ((maximalPeriodicSol_continuousOn hf) t₀Star ht₀_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend
        (Eventually.of_forall fun n ↦ (one_div_pos.mpr hS).le.trans (ht_mem (φ n)).1))
  have hge_lim : maximalPeriodicSol f T t₀Star ≤
      controlSol f g K (singlePulseControl C_S t₀Star (1 / S)) 0 t₀Star :=
    le_of_tendsto_of_tendsto' hM_tend hend_tend fun n ↦ (ht_gt (φ n)).le
  have hle_lim : controlSol f g K (singlePulseControl C_S t₀Star (1 / S)) 0 t₀Star ≤
      maximalPeriodicSol f T t₀Star := by
    by_contra hgt_lim
    push Not at hgt_lim
    exact hC_not ((mem_admissibleEfforts_iff_gt_maximal hf hg hK hS).mpr
      ⟨hpos, t₀Star, ht₀_mem.1, hgt_lim⟩)
  have heq : controlSol f g K (singlePulseControl C_S t₀Star (1 / S)) 0 t₀Star =
      maximalPeriodicSol f T t₀Star := le_antisymm hle_lim hge_lim
  obtain ⟨hafter, hbefore⟩ := eq_maximal_after_and_lt_before_of_eq_at_release hf hg hK hpos hS
    ht₀_mem.1 heq
  exact ⟨t₀Star, ht₀_mem, heq, hafter, hbefore⟩

end Papers.arxiv_2601_08630
