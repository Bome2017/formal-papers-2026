module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22191.DynamicAdaptiveEpoch

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Phase Aggregation and Dynamic Regret for Horizon-Free `TP-VR-Opt++`

Complete formalization of phase dynamic regret aggregation (`lem:dyn-phase`), cumulative
horizon-free adaptive dynamic regret guarantee (`thm:tp-vr-opt-pp`), and intended-domain
non-vacuity witness for `TP-VR-Opt++` (`alg:tp-vr-opt-pp`) in `arXiv:2605.22191v1`.

## Main declarations
- `Papers.arxiv_2605_22191.lem_dyn_phase`: phase dynamic regret aggregation (`lem:dyn-phase`).
- `Papers.arxiv_2605_22191.tpvr_opt_pp_polylog_bounds`,
  `Papers.arxiv_2605_22191.tpvr_opt_pp_dynamic_regret_phases`,
  `Papers.arxiv_2605_22191.tpvr_opt_pp_dynamic_regret`: horizon-free adaptive dynamic regret
  guarantees for `TP-VR-Opt++` (`thm:tp-vr-opt-pp`).
- `Papers.arxiv_2605_22191.tpvr_opt_pp_nonvacuous`: intended-domain non-vacuity witness on
  `unitBallDomain 2` at `T = 2` (`P_2 = 1 / 2 > 0`, `S_bar_2 ≥ 1 / 64`).

## Source correspondence

Corresponds to `arXiv:2605.22191v1`, `implications.tex` lines 81–133 and
`app_implications.tex` lines 283–460, 628–669:
- Lemma `lem:dyn-phase` (`app_implications.tex:283–460`): `lem_dyn_phase`.
- Theorem `thm:tp-vr-opt-pp` (`implications.tex:118–128`, `app_implications.tex:628–669`):
  `tpvr_opt_pp_dynamic_regret_phases`, `tpvr_opt_pp_dynamic_regret`.

## Formalization Notes

See `README.md#formalization-notes` for the stopping-round conditioning repair on
`lem:dyn-epoch` (`app_implications.tex:192`) and the `S_{\min} = \max\{1, L^2\}` initialization in
`lem:dyn-phase`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Elementary Measurability and Integrability Helpers -/


private lemma meas_mono_dyn {Ω α : Type*} [MeasurableSpace α] {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f : Ω → α} (hf : Measurable[m] f) : Measurable[mΩ] f :=
  hf.mono hm le_rfl

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P) :
    ∫ ω, Real.sqrt (X ω) ∂P ≤ Real.sqrt (∫ ω, X ω ∂P) := by
  have hpw_c : ∀ {c : ℝ}, 0 < c → ∀ ω, Real.sqrt (X ω) ≤ X ω / (2 * c) + c / 2 := by
    intro c hc ω
    have hsq : 0 ≤ (Real.sqrt (X ω) - c) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (hX0 ω)] at hsq
    calc Real.sqrt (X ω) = (2 * c * Real.sqrt (X ω)) / (2 * c) := by field_simp [hc.ne']
      _ ≤ (X ω + c ^ 2) / (2 * c) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = X ω / (2 * c) + c / 2 := by field_simp [hc.ne']
  have hsq_int : Integrable (fun ω ↦ Real.sqrt (X ω)) P := by
    refine Integrable.mono' ((hX_int.div_const 2).add (integrable_const (1 / 2)))
      (Real.continuous_sqrt.comp_aestronglyMeasurable hX_int.1) (Eventually.of_forall fun ω ↦ ?_)
    rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using hpw_c one_pos ω
  have h_bound : ∀ {c : ℝ}, 0 < c →
      ∫ ω, Real.sqrt (X ω) ∂P ≤ (∫ ω, X ω ∂P) / (2 * c) + c / 2 := fun {c} hc ↦ by
    have h1 := integral_mono hsq_int ((hX_int.div_const (2 * c)).add (integrable_const (c / 2)))
      (hpw_c hc)
    change ∫ ω, Real.sqrt (X ω) ∂P ≤
      ∫ ω, ((fun ω' ↦ X ω' / (2 * c)) ω + (fun _ : Ω ↦ c / 2) ω) ∂P at h1
    rw [integral_add (hX_int.div_const (2 * c)) (integrable_const (c / 2)), integral_div,
      integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
    exact h1
  have hI0 : 0 ≤ ∫ ω, X ω ∂P := integral_nonneg hX0
  rcases hI0.eq_or_lt with hzero | hpos
  · rw [← hzero, Real.sqrt_zero]; by_contra hgt
    have hb := h_bound (lt_of_not_ge hgt)
    rw [← hzero, zero_div, zero_add] at hb; linarith
  · have hc : 0 < Real.sqrt (∫ ω, X ω ∂P) := Real.sqrt_pos.2 hpos
    refine (h_bound hc).trans_eq ?_
    have heq : (∫ ω, X ω ∂P) / (2 * Real.sqrt (∫ ω, X ω ∂P)) =
        Real.sqrt (∫ ω, X ω ∂P) / 2 := by
      rw [div_eq_div_iff (by positivity) two_ne_zero]; nlinarith [Real.sq_sqrt hpos.le]
    linarith

private lemma integrable_sum_epoch_indicator {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (a b : ℕ) {S : Ω → Finset ℕ}
    (hsub : ∀ ω, S ω ⊆ Finset.Ico a b)
    (hmeas_set : ∀ t ∈ Finset.Ico a b, MeasurableSet[mΩ] {ω | t ∈ S ω})
    {g : ℕ → Ω → ℝ} (hg_meas : ∀ t ∈ Finset.Ico a b, Measurable[mΩ] (g t))
    {B : ℝ} (hg_bdd : ∀ t ∈ Finset.Ico a b, ∀ ω, |g t ω| ≤ B) :
    Integrable (fun ω ↦ ∑ t ∈ S ω, g t ω) P := by
  have hrew : (fun ω ↦ ∑ t ∈ S ω, g t ω) =
      fun ω ↦ ∑ t ∈ Finset.Ico a b, {ω' | t ∈ S ω'}.indicator (g t) ω := by
    ext1 ω
    have hfilt : S ω = (Finset.Ico a b).filter (fun t ↦ t ∈ S ω) := by
      ext t; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hsub ω h, h⟩, fun h ↦ h.2⟩
    conv_lhs => rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; by_cases h : t ∈ S ω <;> simp [h]
  rw [hrew]
  refine integrable_finsetSum _ fun t ht ↦
    (Integrable.of_bound (hg_meas t ht).aestronglyMeasurable B (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hg_bdd t ht ω)).indicator (hmeas_set t ht)

private lemma integrable_sqrt_nonneg_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable[mΩ] X) {B : ℝ}
    (hXB : ∀ ω, X ω ≤ B) : Integrable (fun ω ↦ Real.sqrt (X ω)) P := by
  refine Integrable.of_bound (Real.continuous_sqrt.measurable.comp hXm).aestronglyMeasurable
    (Real.sqrt B) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hXB ω)


/-! ### Phase Regret Aggregation (`lem:dyn-phase`, `app_implications.tex:283–460`) -/

section PhaseRegret

private lemma two_le_clog_mul_add_two {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    2 ≤ Nat.clog 2 (d * H + 2) := by
  rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2), pow_one]
  have : 1 ≤ d * H := Nat.mul_le_mul hd hH; omega

private lemma phaseObsResidual_tpvrOptPP_nonneg {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) {T k b : ℕ} (hb : b ≤ min T (phaseStart (k + 1)))
    (ω : Ω) :
    0 ≤ phaseObsResidual (tpvrOptPPPhaseStep dom f m v β Smin y0 k) Smin d (phaseStart k)
      (metaInitState d) b ω := by
  rw [phaseObsResidual_eq]
  exact Finset.sum_nonneg fun t ht ↦ phaseStepRes_tpvrOptPP_nonneg dom f m v β Smin y0 hb ω ht

private lemma phaseObsResidual_tpvrOptPP_le {Ω : Type*} {d : ℕ} [NeZero d] (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L)
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {Smin : ℝ} (hSmin : 0 < Smin) (y0 : EuclideanSpace ℝ (Fin d))
    {T k b : ℕ} (hb : b ≤ min T (phaseStart (k + 1))) (ω : Ω) :
    phaseObsResidual (tpvrOptPPPhaseStep dom (fun s ↦ (f s).fn) m v β Smin y0 k)
        Smin d (phaseStart k) (metaInitState d) b ω ≤
      (b - phaseStart k : ℕ) * (4 * (d : ℝ) ^ 2 * L ^ 2) := by
  rw [phaseObsResidual_eq]
  calc ∑ t ∈ Finset.Ico (phaseStart k) b,
          phaseStepRes (tpvrOptPPPhaseStep dom (fun s ↦ (f s).fn) m v β Smin y0 k)
            Smin d (phaseStart k) (metaInitState d) t ω
      ≤ ∑ _ ∈ Finset.Ico (phaseStart k) b, (4 * (d : ℝ) ^ 2 * L ^ 2) :=
        Finset.sum_le_sum fun t ht ↦ phaseStepRes_tpvrOptPP_le dom f hβ hm_bdd v hSmin y0 hb ω ht
    _ = (b - phaseStart k : ℕ) * (4 * (d : ℝ) ^ 2 * L ^ 2) := by simp

private lemma dyn_phase_pw_bound {Ω : Type*} {d : ℕ} [NeZero d] (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L)
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {Smin : ℝ} (hSmin : 0 < Smin) (y0 : EuclideanSpace ℝ (Fin d))
    {T k : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d))
    (hu : ∀ t ∈ Finset.Ico (phaseStart k) (min T (phaseStart (k + 1))), u t ∈ dom.X)
    {E : Ω → ℕ} (hE_lt : ∀ ω, E ω < Nat.clog 2 (d * phaseLen k + 2)) (ω : Ω) :
    let b := min T (phaseStart (k + 1))
    let M := Nat.clog 2 (d * phaseLen k + 2)
    let N_max := metaEpochNumExperts dom Smin (phaseLen k) M
    let fFn := fun t ↦ (f t).fn
    let step_k := tpvrOptPPPhaseStep dom fFn m v β Smin y0 k
    let x := tpvrOptPPPlay dom fFn m v β Smin y0
    let y := tpvrOptPPCenter dom fFn m v β Smin y0
    let gHat := tpvrOptPPGrad dom fFn m v β Smin y0
    let J := fun e ω' ↦ phaseEpochRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω'
    let P_k := finsetPathLength u (phaseRounds T k)
    let cA := 4 * dom.D * Real.sqrt (8 * (d : ℝ) * Real.log N_max) +
      (L + L * dom.D / dom.r) / ((d : ℝ) * β)
    (∀ ω', E ω' = phaseLastEpoch step_k Smin d (phaseStart k) (metaInitState d) b ω') →
    finsetDynamicRegret fFn (fun t ↦ x t ω) u (phaseRounds T k) ≤
      4 * cA * Real.sqrt (phaseBudget Smin (E ω)) +
        (3 / Real.sqrt 2) * Real.sqrt ((M : ℝ) * (dom.D ^ 2 + dom.D * P_k) *
          phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω) +
        (∑ e ∈ Finset.range M, ∑ t ∈ J e ω,
          ⟪(f t).grad (y t ω) - gHat t ω,
            y t ω - (1 - adaptiveDelta dom β (phaseLen k) (phaseBudget Smin e) / dom.r) • u t⟫_ℝ) +
        dom.D * Real.sqrt
          ((M : ℝ) * phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω) +
        (3 * dom.D + 3 * L * dom.D) * (M : ℝ) := by
  intro b M N_max fFn step_k x y gHat J P_k cA hE_eq
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hM2 : 2 ≤ M := two_le_clog_mul_add_two (NeZero.one_le (n := d)) (phaseLen_pos k)
  have hbiU : (Finset.range M).biUnion (fun e ↦ J e ω) = Finset.Ico (phaseStart k) b :=
    biUnion_phaseEpochRounds_of_lt step_k Smin d (phaseStart k) (metaInitState d) ω
      (fun _ ↦ hE_eq ω ▸ hE_lt ω)
  have hreg_decomp : finsetDynamicRegret fFn (fun t ↦ x t ω) u (phaseRounds T k) =
      ∑ e ∈ Finset.range M, finsetDynamicRegret fFn (fun t ↦ x t ω) u (J e ω) := by
    rw [phaseRounds_eq T k]
    change ∑ t ∈ Finset.Ico (phaseStart k) b, (fFn t (x t ω) - fFn t (u t)) =
      ∑ e ∈ Finset.range M, ∑ t ∈ J e ω, (fFn t (x t ω) - fFn t (u t))
    rw [← hbiU, Finset.sum_biUnion]
    exact (phaseEpochRounds_pairwiseDisjoint step_k Smin d (phaseStart k) (metaInitState d)
      b ω).subset (Set.subset_univ _)
  have hsum_ep := Finset.sum_le_sum fun e (_ : e ∈ Finset.range M) ↦
    pathwise_meta_epoch_regret_le dom f hβ hm_bdd v hSmin y0 (le_refl b) u hu ω (e := e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_ep
  have hcA_nn : 0 ≤ cA := by
    have hlog : 0 ≤ Real.log N_max := by
      rw [show N_max = metaNumExperts dom.D (phaseLen k)
        (metaBaseStep dom.D d (phaseBudget Smin M)) from
        metaEpochNumExperts_def dom Smin (phaseLen k) M]
      exact (log_metaNumExperts_pos dom.D (phaseLen k)
        (metaBaseStep dom.D d (phaseBudget Smin M))).le
    dsimp only [cA]; positivity [dom.D_nonneg, dom.r_pos]
  have hsub_E : Finset.range (E ω + 1) ⊆ Finset.range M :=
    Finset.range_mono (Nat.succ_le_of_lt (hE_lt ω))
  let S_e := phaseBudget Smin
  let N_e := fun e ↦ metaEpochNumExperts dom Smin (phaseLen k) e
  let J_good := fun e ↦
    phaseEpochGoodRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω
  let O_trig := fun e ↦
    phaseEpochTrigger step_k Smin d (phaseStart k) (metaInitState d) b e ω
  let R_good := fun e ↦ ∑ t ∈ J_good e, ‖gHat t ω - m t ω‖ ^ 2
  let P_ep := fun e ↦ finsetPathLength u (J e ω)
  have hterm_split : ∀ e, (if (J e ω).Nonempty then
      4 * dom.D * Real.sqrt (8 * (d : ℝ) * S_e e * Real.log (N_e e)) +
        (3 / Real.sqrt 2) * Real.sqrt (R_good e * (dom.D ^ 2 + 2 * dom.D * P_ep e)) +
        3 * dom.D + (L + L * dom.D / dom.r) * Real.sqrt (S_e e) / ((d : ℝ) * β) else 0) ≤
      (if e ∈ Finset.range (E ω + 1) then cA * Real.sqrt (S_e e) else 0) +
      (3 / Real.sqrt 2) * Real.sqrt (R_good e * (dom.D ^ 2 + 2 * dom.D * P_ep e)) + 3 * dom.D :=
    fun e ↦ by
      by_cases hne : (J e ω).Nonempty
      · simp only [hne, ↓reduceIte]
        have he_le : e ≤ E ω := by
          by_contra hgt
          rw [hE_eq ω] at hgt
          exact hne.ne_empty (phaseEpochRounds_eq_empty_of_gt step_k Smin
            d (phaseStart k) (metaInitState d) ω (Nat.lt_of_not_ge hgt))
        have hmem : e ∈ Finset.range (E ω + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le he_le)
        simp only [hmem, ↓reduceIte]
        have hN_le : N_e e ≤ N_max := metaEpochNumExperts_mono dom hSmin (phaseLen_pos k) le_rfl
          (he_le.trans (Nat.le_of_lt (hE_lt ω)))
        have hlog_le : Real.log (N_e e) ≤ Real.log N_max := Real.log_le_log
          (by exact_mod_cast one_le_metaEpochNumExperts dom Smin (phaseLen k) e)
          (by exact_mod_cast hN_le)
        have hsqA : Real.sqrt (8 * (d : ℝ) * S_e e * Real.log (N_e e)) ≤
            Real.sqrt (8 * (d : ℝ) * Real.log N_max) * Real.sqrt (S_e e) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by
            rw [show 8 * (d : ℝ) * S_e e * Real.log (N_e e) =
                (8 * (d : ℝ) * Real.log (N_e e)) * S_e e by ring,
              show 8 * (d : ℝ) * Real.log N_max * S_e e =
                (8 * (d : ℝ) * Real.log N_max) * S_e e by ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity))
              (phaseBudget_nonneg hSmin.le e))
        have hc1 : 4 * dom.D * Real.sqrt (8 * (d : ℝ) * S_e e * Real.log (N_e e)) +
            (L + L * dom.D / dom.r) * Real.sqrt (S_e e) / ((d : ℝ) * β) ≤
            cA * Real.sqrt (S_e e) := by
          have hm := mul_le_mul_of_nonneg_left hsqA (by positivity [dom.D_nonneg] : 0 ≤ 4 * dom.D)
          have hdiv : (L + L * dom.D / dom.r) * Real.sqrt (S_e e) / ((d : ℝ) * β) =
              ((L + L * dom.D / dom.r) / ((d : ℝ) * β)) * Real.sqrt (S_e e) := by ring
          dsimp only [cA]; linarith
        linarith
      · simp only [hne, ↓reduceIte]; split_ifs <;> positivity [dom.D_nonneg]
  have hA_sum : ∑ e ∈ Finset.range M,
      (if e ∈ Finset.range (E ω + 1) then cA * Real.sqrt (S_e e) else 0) ≤
      4 * cA * Real.sqrt (S_e (E ω)) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub_E,
      ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_sqrt_phaseBudget_le hSmin.le (E ω)) hcA_nn).trans_eq
      (by ring)
  have hB_cs : ∑ e ∈ Finset.range M,
      Real.sqrt (R_good e * (dom.D ^ 2 + 2 * dom.D * P_ep e)) ≤
      Real.sqrt ((M : ℝ) * (dom.D ^ 2 + dom.D * P_k) *
        phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
      (fun e ↦ Real.sqrt (dom.D ^ 2 + 2 * dom.D * P_ep e)) (fun e ↦ Real.sqrt (R_good e))
    have hcongr_lhs : ∑ e ∈ Finset.range M,
        Real.sqrt (dom.D ^ 2 + 2 * dom.D * P_ep e) * Real.sqrt (R_good e) =
        ∑ e ∈ Finset.range M, Real.sqrt (R_good e * (dom.D ^ 2 + 2 * dom.D * P_ep e)) :=
      Finset.sum_congr rfl fun e _ ↦ by
        rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _)
          (mul_nonneg (by positivity [dom.D_nonneg]) (finsetPathLength_nonneg u (J e ω)))),
          mul_comm]
    have hsq_A : ∑ e ∈ Finset.range M, (Real.sqrt (dom.D ^ 2 + 2 * dom.D * P_ep e)) ^ 2 ≤
        (M : ℝ) * (dom.D ^ 2 + dom.D * P_k) := by
      have hrew : ∑ e ∈ Finset.range M, (Real.sqrt (dom.D ^ 2 + 2 * dom.D * P_ep e)) ^ 2 =
          (M : ℝ) * dom.D ^ 2 + 2 * dom.D * ∑ e ∈ Finset.range M, P_ep e := by
        rw [Finset.sum_congr rfl fun e _ ↦ Real.sq_sqrt (add_nonneg (sq_nonneg _)
            (mul_nonneg (by positivity [dom.D_nonneg]) (finsetPathLength_nonneg u (J e ω)))),
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
      have hP_sub : ∑ e ∈ Finset.range M, P_ep e ≤ P_k := by
        dsimp only [P_ep, P_k]; rw [phaseRounds_eq T k]
        exact sum_finsetPathLength_phaseEpochRounds_le step_k Smin d (phaseStart k)
          (metaInitState d) b M ω u
      have h2le : 2 * (dom.D * P_k) ≤ (M : ℝ) * (dom.D * P_k) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hM2)
          (mul_nonneg dom.D_nonneg (finsetPathLength_nonneg u _))
      have hPm := mul_le_mul_of_nonneg_left hP_sub (by positivity [dom.D_nonneg] : 0 ≤ 2 * dom.D)
      rw [hrew]; linarith
    have hsq_R : ∑ e ∈ Finset.range M, (Real.sqrt (R_good e)) ^ 2 ≤
        phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω := by
      rw [Finset.sum_congr rfl fun e _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        phaseObsResidual_eq]
      have hle_ep : ∑ e ∈ Finset.range M, R_good e ≤ ∑ e ∈ Finset.range M, ∑ t ∈ J e ω,
          phaseStepRes step_k Smin d (phaseStart k) (metaInitState d) t ω :=
        Finset.sum_le_sum fun e _ ↦ by
          have h1 : R_good e = ∑ t ∈ J_good e,
              phaseStepRes step_k Smin d (phaseStart k) (metaInitState d) t ω :=
            Finset.sum_congr rfl fun t ht ↦ (tpvrOptPP_eq_on_phaseRounds dom fFn m v β Smin y0
              (mem_phaseRounds_of_Ico (le_refl b) (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω
                (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht))) ω).2.2.symm
          rw [h1]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _) fun t ht _ ↦
              phaseStepRes_tpvrOptPP_nonneg dom fFn m v β Smin y0 (le_refl b) ω
                (phaseEpochRounds_subset_Ico _ _ _ _ _ _ _ _ ht)
      rwa [← Finset.sum_biUnion ((phaseEpochRounds_pairwiseDisjoint step_k Smin d
        (phaseStart k) (metaInitState d) b ω).subset (Set.subset_univ _)), hbiU] at hle_ep
    rw [hcongr_lhs] at hcs
    exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul hsq_A hsq_R
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg M) (add_nonneg (sq_nonneg _)
        (mul_nonneg dom.D_nonneg (finsetPathLength_nonneg u _))))))
  have hdet_le : ∑ e ∈ Finset.range M, (if (J e ω).Nonempty then
      4 * dom.D * Real.sqrt (8 * (d : ℝ) * S_e e * Real.log (N_e e)) +
        (3 / Real.sqrt 2) * Real.sqrt (R_good e * (dom.D ^ 2 + 2 * dom.D * P_ep e)) +
        3 * dom.D + (L + L * dom.D / dom.r) * Real.sqrt (S_e e) / ((d : ℝ) * β) else 0) ≤
      4 * cA * Real.sqrt (S_e (E ω)) + (3 / Real.sqrt 2) * Real.sqrt ((M : ℝ) *
        (dom.D ^ 2 + dom.D * P_k) * phaseObsResidual step_k Smin d (phaseStart k)
        (metaInitState d) b ω) + 3 * dom.D * (M : ℝ) := by
    calc ∑ e ∈ Finset.range M, _ ≤ ∑ e ∈ Finset.range M,
          ((if e ∈ Finset.range (E ω + 1) then cA * Real.sqrt (S_e e) else 0) +
            (3 / Real.sqrt 2) * Real.sqrt (R_good e * (dom.D ^ 2 + 2 * dom.D * P_ep e)) +
            3 * dom.D) := Finset.sum_le_sum fun e _ ↦ hterm_split e
      _ = (∑ e ∈ Finset.range M, if e ∈ Finset.range (E ω + 1) then cA * Real.sqrt (S_e e) else 0) +
            (3 / Real.sqrt 2) * ∑ e ∈ Finset.range M,
              Real.sqrt (R_good e * (dom.D ^ 2 + 2 * dom.D * P_ep e)) + 3 * dom.D * (M : ℝ) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by
          have hBm := mul_le_mul_of_nonneg_left hB_cs (by positivity : (0 : ℝ) ≤ 3 / Real.sqrt 2)
          linarith
  have htrig_cs : ∑ e ∈ Finset.range M, ∑ t ∈ O_trig e, ‖gHat t ω - m t ω‖ ≤
      Real.sqrt ((M : ℝ) * phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω) :=
    sum_trigger_norm_le_sqrt step_k Smin (phaseStart k) (metaInitState d) b M ω gHat m
      (fun _ ht ↦ phaseStepRes_tpvrOptPP_nonneg dom fFn m v β Smin y0 (le_refl b) ω ht)
      (fun t ht ↦ (tpvrOptPP_eq_on_phaseRounds dom fFn m v β Smin y0
        (mem_phaseRounds_of_Ico (le_refl b) ht) ω).2.2.ge)
  have htrig_card : ∑ e ∈ Finset.range M, ((O_trig e).card : ℝ) ≤ (M : ℝ) :=
    (Finset.sum_le_sum fun e _ ↦ by
      have hcard :=
        phaseEpochTrigger_card_le step_k Smin d (phaseStart k) (metaInitState d) b e ω
      exact (Nat.cast_le.2 hcard : ((O_trig e).card : ℝ) ≤ (1 : ℕ))).trans (by simp)
  have hm1 := mul_le_mul_of_nonneg_left htrig_cs dom.D_nonneg
  have hm2 := mul_le_mul_of_nonneg_left htrig_card
    (by positivity [dom.D_nonneg] : 0 ≤ 3 * L * dom.D)
  rw [hreg_decomp]; dsimp only [J, J_good, O_trig, R_good, P_ep] at hsum_ep ⊢; linarith

private lemma dyn_phase_agg_algebra {d : ℕ} [NeZero d] (dom : BcoDomain d)
    (L β Λ_k P_k M N_max : ℝ)
    (hd1 : 1 ≤ (d : ℝ)) (hL : 0 ≤ L) (hβ : 0 < β) (hΛ_nn : 0 ≤ Λ_k) (hP_nn : 0 ≤ P_k)
    (hM_nn : 0 ≤ M) (hlog_nn : 0 ≤ Real.log N_max) {I_bud I_B I_trig : ℝ}
    (hI_bud : I_bud ≤ Real.sqrt ((8 / 7) * Λ_k))
    (hI_B : (3 / Real.sqrt 2) * I_B ≤
      6 * Real.sqrt (8 / 7) * Real.sqrt M * Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)))
    (hI_trig : I_trig ≤ 4 * Real.sqrt (M * (d : ℝ) * Λ_k)) :
    (4 * (4 * dom.D * Real.sqrt (8 * (d : ℝ) * Real.log N_max) +
        (L + L * dom.D / dom.r) / ((d : ℝ) * β)) + 2 * dom.D) * I_bud +
      (3 / Real.sqrt 2) * I_B + dom.D * I_trig ≤
      (16 * Real.sqrt (8 * Real.log N_max) * Real.sqrt (8 / 7) +
          2 * Real.sqrt (8 / 7) +
          4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) +
          (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt M) *
        Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
  have hD_le : dom.D ≤ Real.sqrt (dom.D ^ 2 + dom.D * P_k) :=
    Real.le_sqrt_of_sq_le (by linarith [mul_nonneg dom.D_nonneg hP_nn])
  have h1_le_sqd : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hsqrt_Λ_le : Real.sqrt ((8 / 7) * Λ_k) * dom.D ≤
      Real.sqrt (8 / 7) * Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
    rw [Real.sqrt_mul (by norm_num),
      show (d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k) = ((d : ℝ) * (dom.D ^ 2 + dom.D * P_k)) * Λ_k
        by ring, Real.sqrt_mul (by positivity [dom.D_nonneg])]
    have hleft : dom.D ≤ Real.sqrt ((d : ℝ) * (dom.D ^ 2 + dom.D * P_k)) := by
      rw [Real.sqrt_mul hd_pos.le]
      exact hD_le.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h1_le_sqd)
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hleft (Real.sqrt_nonneg Λ_k))
      (Real.sqrt_nonneg (8 / 7))]
  have hterm1 : 16 * dom.D * Real.sqrt (8 * (d : ℝ) * Real.log N_max) *
        Real.sqrt ((8 / 7) * Λ_k) ≤
      16 * Real.sqrt (8 * Real.log N_max) * Real.sqrt (8 / 7) *
        Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
    have hrt1 : Real.sqrt (8 * (d : ℝ) * Real.log N_max) =
        Real.sqrt (8 * Real.log N_max) * Real.sqrt d := by
      rw [show 8 * (d : ℝ) * Real.log N_max = (8 * Real.log N_max) * (d : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    have hrt2 : Real.sqrt ((8 / 7) * Λ_k) = Real.sqrt (8 / 7) * Real.sqrt Λ_k :=
      Real.sqrt_mul (by norm_num) Λ_k
    have hrt3 : Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) =
        Real.sqrt d * (Real.sqrt Λ_k * Real.sqrt (dom.D ^ 2 + dom.D * P_k)) := by
      rw [show (d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k) =
          (d : ℝ) * (Λ_k * (dom.D ^ 2 + dom.D * P_k)) by ring,
        Real.sqrt_mul hd_pos.le, Real.sqrt_mul hΛ_nn]
    rw [hrt1, hrt2, hrt3]
    have hd_le := mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ Real.sqrt d * Real.sqrt Λ_k)
    have hmul := mul_le_mul_of_nonneg_left hd_le
      (by positivity : 0 ≤ 16 * Real.sqrt (8 * Real.log N_max) * Real.sqrt (8 / 7))
    linarith
  have hterm2 : 2 * dom.D * Real.sqrt ((8 / 7) * Λ_k) ≤
      2 * Real.sqrt (8 / 7) * Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
    linarith [mul_le_mul_of_nonneg_left hsqrt_Λ_le zero_le_two]
  have hterm3 : (4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β)) * Real.sqrt ((8 / 7) * Λ_k) ≤
      4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) *
        Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
    rw [show 4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β) * Real.sqrt ((8 / 7) * Λ_k) =
        (4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D)) *
          (Real.sqrt ((8 / 7) * Λ_k) * dom.D) by field_simp [dom.D_pos.ne']]
    exact (mul_le_mul_of_nonneg_left hsqrt_Λ_le
      (by positivity [dom.r_pos, dom.D_pos])).trans_eq (by ring)
  have hbud_full := mul_le_mul_of_nonneg_left hI_bud (by positivity [dom.D_nonneg, dom.r_pos] :
    0 ≤ 4 * (4 * dom.D * Real.sqrt (8 * (d : ℝ) * Real.log N_max) +
      (L + L * dom.D / dom.r) / ((d : ℝ) * β)) + 2 * dom.D)
  have htrig_full : dom.D * I_trig ≤
      4 * Real.sqrt M * Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
    calc dom.D * I_trig ≤ dom.D * (4 * Real.sqrt (M * (d : ℝ) * Λ_k)) :=
          mul_le_mul_of_nonneg_left hI_trig dom.D_nonneg
      _ = 4 * Real.sqrt M * (Real.sqrt ((d : ℝ) * Λ_k) * dom.D) := by
          rw [mul_assoc M (d : ℝ) Λ_k, Real.sqrt_mul hM_nn]; ring
      _ ≤ 4 * Real.sqrt M * (Real.sqrt ((d : ℝ) * Λ_k) * Real.sqrt (dom.D ^ 2 + dom.D * P_k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hD_le (Real.sqrt_nonneg _)) (by positivity)
      _ = 4 * Real.sqrt M * Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
          rw [← Real.sqrt_mul (by positivity)]
  have hexp :
      (4 * (4 * dom.D * Real.sqrt (8 * (d : ℝ) * Real.log N_max) +
          (L + L * dom.D / dom.r) / ((d : ℝ) * β)) + 2 * dom.D) *
        Real.sqrt ((8 / 7) * Λ_k) =
        16 * dom.D * Real.sqrt (8 * (d : ℝ) * Real.log N_max) * Real.sqrt ((8 / 7) * Λ_k) +
          (4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β)) * Real.sqrt ((8 / 7) * Λ_k) +
          2 * dom.D * Real.sqrt ((8 / 7) * Λ_k) := by
    ring
  have hrhs :
      (16 * Real.sqrt (8 * Real.log N_max) * Real.sqrt (8 / 7) + 2 * Real.sqrt (8 / 7) +
          4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) +
          (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt M) *
        Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) =
        16 * Real.sqrt (8 * Real.log N_max) * Real.sqrt (8 / 7) *
            Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) +
          2 * Real.sqrt (8 / 7) * Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) +
          4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) *
            Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) +
          6 * Real.sqrt (8 / 7) * Real.sqrt M *
            Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) +
          4 * Real.sqrt M * Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
    ring
  linarith

/-- **Lemma `lem:dyn-phase`**: in phase `k` over horizon `T`, letting
`Sbar_k = E[∑_{t ∈ I_k} ‖∇f_t(x_t) - m_t‖^2]`, `Λ_k = Sbar_k + 2 S_min`,
`P_k = finsetPathLength u (phaseRounds T k)`, `M_k = ⌈log₂(d H_k + 2)⌉`, and
`N_max = metaEpochNumExperts dom S_min H_k M_k`, the expected dynamic regret of `TP-VR-Opt++`
over phase `k` scales as `Õ(√(d Λ_k (D^2 + D P_k)))`. -/
theorem lem_dyn_phase {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d))
    (T k : ℕ) (u : ℕ → EuclideanSpace ℝ (Fin d)) (hu : ∀ t ∈ phaseRounds T k, u t ∈ dom.X) :
    let fFn := fun t ↦ (f t).fn
    let Smin := adaptiveSmin L
    let x := tpvrOptPPPlay dom fFn m v β Smin y0
    let Sbar_k := ∫ ω, ∑ t ∈ phaseRounds T k, ‖(f t).grad (x t ω) - m t ω‖ ^ 2 ∂P
    let Λ_k := Sbar_k + 2 * Smin
    let P_k := finsetPathLength u (phaseRounds T k)
    let M := Nat.clog 2 (d * phaseLen k + 2)
    let N_max := metaEpochNumExperts dom Smin (phaseLen k) M
    ∫ ω, finsetDynamicRegret fFn (fun t ↦ x t ω) u (phaseRounds T k) ∂P ≤
      (16 * Real.sqrt (8 * Real.log N_max) * Real.sqrt (8 / 7) +
          2 * Real.sqrt (8 / 7) +
          4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) +
          (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt (M : ℝ)) *
        Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) +
      (3 * dom.D + 3 * L * dom.D) * (M : ℝ) := by
  intro fFn Smin x Sbar_k Λ_k P_k M N_max
  let b := min T (phaseStart (k + 1))
  have hb : b ≤ min T (phaseStart (k + 1)) := le_rfl
  have hbH : b - phaseStart k ≤ phaseLen k := by have := phaseStart_succ k; omega
  have hIco_eq : phaseRounds T k = Finset.Ico (phaseStart k) b := phaseRounds_eq T k
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hH1 : (1 : ℝ) ≤ phaseLen k := by exact_mod_cast phaseLen_pos k
  have hH_pos : (0 : ℝ) < phaseLen k := by linarith
  have hSmin_pos : 0 < Smin := adaptiveSmin_pos L
  have hSL : L ^ 2 ≤ Smin := sq_le_adaptiveSmin L
  have hM_pos : (0 : ℝ) < M := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2)
      (two_le_clog_mul_add_two (NeZero.one_le (n := d)) (phaseLen_pos k))
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hv_meas : ∀ t, Measurable[mΩ] (v t) := fun t ↦ meas_mono_dyn (F.le (t + 1)) (hv_adapt t)
  have hu_Ico : ∀ t ∈ Finset.Ico (phaseStart k) b, u t ∈ dom.X := fun t ht ↦ hu t (hIco_eq ▸ ht)
  let step_k := tpvrOptPPPhaseStep dom fFn m v β Smin y0 k
  let y := tpvrOptPPCenter dom fFn m v β Smin y0
  let gHat := tpvrOptPPGrad dom fFn m v β Smin y0
  let J : ℕ → Ω → Finset ℕ := fun e ω ↦
    phaseEpochRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω
  let E : Ω → ℕ := phaseLastEpoch step_k Smin d (phaseStart k) (metaInitState d) b
  let S_e : ℕ → ℝ := phaseBudget Smin
  let δ_e : ℕ → ℝ := fun e ↦ adaptiveDelta dom β (phaseLen k) (S_e e)
  let u'_e : ℕ → ℕ → EuclideanSpace ℝ (Fin d) := fun e t ↦ (1 - δ_e e / dom.r) • u t
  have hE_lt : ∀ ω, E ω < M :=
    fun ω ↦ phaseLastEpoch_lt_bound _ hSmin_pos hSL (NeZero.one_le (n := d)) (phaseLen_pos k)
      (phaseStart k) (metaInitState d) hbH
      (fun t ht ↦ phaseStepRes_tpvrOptPP_nonneg dom fFn m v β Smin y0 hb ω ht)
      (fun t ht ↦ phaseStepRes_tpvrOptPP_le dom f hβ hm_bdd v hSmin_pos y0 hb ω ht)
  obtain ⟨hstep1, hstep2⟩ := tpvrOptPPPhaseStep_adapted F dom hf_meas hm_adapt hv_adapt β Smin y0 k
  have hu'_X : ∀ e, ∀ t ∈ Finset.Ico (phaseStart k) b, u'_e e t ∈ dom.X := fun e t ht ↦
    dom.shrunkSet_subset_X (div_nonneg (adaptiveDelta_nonneg dom hβ.le) dom.r_pos.le)
      ((div_le_one dom.r_pos).2 (adaptiveDelta_le_r dom β _ _))
      (dom.smul_mem_shrunkSet (hu_Ico t ht))
  have hJ_meas : ∀ e, ∀ t ∈ Finset.Ico (phaseStart k) b, MeasurableSet[mΩ] {ω | t ∈ J e ω} :=
    fun e t _ ↦ F.le t _ (measurableSet_mem_phaseEpochRounds F step_k Smin
      d (phaseStart k) (metaInitState d) hstep1 hstep2 b e t)
  have hreg_e_int : ∀ e, Integrable
      (fun ω ↦ finsetDynamicRegret fFn (fun t ↦ x t ω) u (J e ω)) P := fun e ↦
    integrable_tpvrOptPP_epochRegret P F dom f hβ hm_adapt hv_adapt Smin y0 k b e u hu_Ico
  have hbias_e_int : ∀ e, Integrable
      (fun ω ↦ ∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e e t⟫_ℝ) P := fun e ↦
    integrable_tpvrOptPP_epochBias P F dom f hβ hm_adapt hm_bdd hv_adapt
      hSmin_pos y0 k b e (u'_e e) (hu'_X e)
  have hcardJ_int : ∀ e, Integrable (fun ω ↦ ((J e ω).card : ℝ)) P := fun e ↦ by
    have heq : (fun ω ↦ ((J e ω).card : ℝ)) = fun ω ↦ ∑ _ ∈ J e ω, (1 : ℝ) := by ext1 ω; simp
    rw [heq]
    exact integrable_sum_epoch_indicator (phaseStart k) b
      (fun ω ↦ phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω) (hJ_meas e)
      (fun _ _ ↦ measurable_const) (B := 1) (fun _ _ _ ↦ by norm_num)
  have hE_meas : Measurable[mΩ] E := by
    have heq : E = phaseRunEpoch step_k Smin d (phaseStart k) (metaInitState d) (b - 1) := by
      ext1 ω; exact phaseLastEpoch_eq _ _ _ _ _ b ω
    rw [heq]; exact meas_mono_dyn (F.le (b - 1))
      (measurable_tpvrOptPPPhaseEpoch F dom hf_meas hm_adapt hv_adapt β Smin y0 k (b - 1))
  have hbud_int : Integrable (fun ω ↦ S_e (E ω)) P :=
    Integrable.of_bound ((measurable_of_countable S_e).comp hE_meas).aestronglyMeasurable
      (S_e M) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (phaseBudget_nonneg hSmin_pos.le _)]
        exact phaseBudget_mono hSmin_pos.le (hE_lt ω).le)
  have hsqbud_int : Integrable (fun ω ↦ Real.sqrt (S_e (E ω))) P :=
    integrable_sqrt_nonneg_le ((measurable_of_countable S_e).comp hE_meas)
      (fun ω ↦ phaseBudget_mono hSmin_pos.le (hE_lt ω).le)
  have hobs_meas :
      Measurable[mΩ] (phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b) :=
    meas_mono_dyn (F.le b)
      (measurable_phaseObsResidual F step_k Smin d (phaseStart k) (metaInitState d) hstep1 hstep2 b)
  have hobs_nn := phaseObsResidual_tpvrOptPP_nonneg dom fFn m v β Smin y0 hb
  have hobs_le := phaseObsResidual_tpvrOptPP_le dom f hβ hm_bdd v hSmin_pos y0 hb
  have hobs_int :
      Integrable (phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b) P :=
    Integrable.of_bound hobs_meas.aestronglyMeasurable
      ((b - phaseStart k : ℕ) * (4 * (d : ℝ) ^ 2 * L ^ 2)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hobs_nn ω)]; exact hobs_le ω)
  have hsqobs_int : Integrable (fun ω ↦ Real.sqrt
      ((M : ℝ) * phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω)) P :=
    integrable_sqrt_nonneg_le (measurable_const.mul hobs_meas)
      (fun ω ↦ mul_le_mul_of_nonneg_left (hobs_le ω) (Nat.cast_nonneg M))
  have htermB_factor_nn : 0 ≤ (M : ℝ) * (dom.D ^ 2 + dom.D * P_k) :=
    mul_nonneg hM_pos.le (add_nonneg (sq_nonneg _)
      (mul_nonneg dom.D_nonneg (finsetPathLength_nonneg u _)))
  have htermB_int : Integrable (fun ω ↦ Real.sqrt
      ((M : ℝ) * (dom.D ^ 2 + dom.D * P_k) *
        phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω)) P := by
    have heq : (fun ω ↦ Real.sqrt ((M : ℝ) * (dom.D ^ 2 + dom.D * P_k) *
        phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω)) =
        fun ω ↦ Real.sqrt (dom.D ^ 2 + dom.D * P_k) * Real.sqrt ((M : ℝ) *
          phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω) := by
      ext1 ω
      rw [show (M : ℝ) * (dom.D ^ 2 + dom.D * P_k) *
          phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω =
        (dom.D ^ 2 + dom.D * P_k) * ((M : ℝ) *
          phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω) by ring,
        Real.sqrt_mul (add_nonneg (sq_nonneg _)
          (mul_nonneg dom.D_nonneg (finsetPathLength_nonneg u _)))]
    rw [heq]; exact hsqobs_int.const_mul _
  let cA : ℝ := 4 * dom.D * Real.sqrt (8 * (d : ℝ) * Real.log N_max) +
    (L + L * dom.D / dom.r) / ((d : ℝ) * β)
  have hreg_phase_int : Integrable
      (fun ω ↦ finsetDynamicRegret fFn (fun t ↦ x t ω) u (phaseRounds T k)) P := by
    have hrew : (fun ω ↦ finsetDynamicRegret fFn (fun t ↦ x t ω) u (phaseRounds T k)) =
        fun ω ↦ ∑ e ∈ Finset.range M, finsetDynamicRegret fFn (fun t ↦ x t ω) u (J e ω) := by
      ext1 ω
      have hbiU := biUnion_phaseEpochRounds_of_lt step_k Smin d (phaseStart k) (metaInitState d) ω
        (fun _ ↦ hE_lt ω)
      rw [hIco_eq]
      change ∑ t ∈ Finset.Ico (phaseStart k) b, (fFn t (x t ω) - fFn t (u t)) =
        ∑ e ∈ Finset.range M, ∑ t ∈ J e ω, (fFn t (x t ω) - fFn t (u t))
      rw [← hbiU, Finset.sum_biUnion]
      exact (phaseEpochRounds_pairwiseDisjoint step_k Smin d (phaseStart k) (metaInitState d)
        b ω).subset (Set.subset_univ _)
    rw [hrew]; exact integrable_finsetSum _ fun e _ ↦ hreg_e_int e
  let g1 : Ω → ℝ := fun ω ↦ 4 * cA * Real.sqrt (S_e (E ω))
  let g2 : Ω → ℝ := fun ω ↦ (3 / Real.sqrt 2) *
    Real.sqrt ((M : ℝ) * (dom.D ^ 2 + dom.D * P_k) *
      phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω)
  let g3 : Ω → ℝ := fun ω ↦
    ∑ e ∈ Finset.range M, ∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e e t⟫_ℝ
  let g4 : Ω → ℝ := fun ω ↦ dom.D *
    Real.sqrt ((M : ℝ) * phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω)
  let g5 : Ω → ℝ := fun _ ↦ (3 * dom.D + 3 * L * dom.D) * (M : ℝ)
  have hg1_int : Integrable g1 P := hsqbud_int.const_mul (4 * cA)
  have hg2_int : Integrable g2 P := htermB_int.const_mul (3 / Real.sqrt 2)
  have hg3_int : Integrable g3 P := integrable_finsetSum (Finset.range M) fun e _ ↦ hbias_e_int e
  have hg4_int : Integrable g4 P := hsqobs_int.const_mul dom.D
  have hg12_int : Integrable (fun ω ↦ g1 ω + g2 ω) P := hg1_int.add hg2_int
  have hg123_int : Integrable (fun ω ↦ (g1 ω + g2 ω) + g3 ω) P := hg12_int.add hg3_int
  have hg1234_int : Integrable (fun ω ↦ ((g1 ω + g2 ω) + g3 ω) + g4 ω) P := hg123_int.add hg4_int
  have hg5_int : Integrable g5 P := integrable_const _
  have hg12345_int : Integrable (fun ω ↦ (((g1 ω + g2 ω) + g3 ω) + g4 ω) + g5 ω) P :=
    hg1234_int.add hg5_int
  have hint_phase := integral_mono hreg_phase_int hg12345_int
    fun ω ↦ dyn_phase_pw_bound dom f hβ hm_bdd v hSmin_pos y0 u hu_Ico hE_lt ω (fun _ ↦ rfl)
  rw [integral_add hg1234_int hg5_int, integral_add hg123_int hg4_int,
    integral_add hg12_int hg3_int, integral_add hg1_int hg2_int] at hint_phase
  dsimp only [g1, g2, g3, g4, g5] at hint_phase
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun e _ ↦ hbias_e_int e,
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hint_phase
  have hbias_sum_le : ∑ e ∈ Finset.range M,
      ∫ ω, (∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e e t⟫_ℝ) ∂P ≤
      2 * dom.D * ∫ ω, Real.sqrt (S_e (E ω)) ∂P := by
    have hper_e : ∀ e ∈ Finset.range M,
        ∫ ω, (∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e e t⟫_ℝ) ∂P ≤
        ∫ ω, (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ) ∂P := fun e _ ↦ by
      have heq_g : ∫ ω, (∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e e t⟫_ℝ) ∂P =
          ∫ ω, (∑ t ∈ J e ω, ⟪(f t).grad (y t ω) -
            tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) (δ_e e),
            y t ω - u'_e e t⟫_ℝ) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun t ht ↦ ?_)
        dsimp only [gHat]
        rw [tpvrOptPPGrad_eq_on_phaseEpochRounds dom fFn m v β Smin y0 hb ht]
      rw [heq_g, integral_const_mul]
      exact expected_epochRounds_bias_le F hv_meas hv_law hv_indep dom f hβ.le step_k
        Smin (phaseStart k) (metaInitState d) b e
        (fun t _ ↦ measurable_tpvrOptPPPhaseEpoch F dom hf_meas hm_adapt hv_adapt β Smin y0 k t)
        (adaptiveDelta_pos dom hβ (phaseLen_pos k) (phaseBudget_pos hSmin_pos e))
        (adaptiveDelta_le_r dom β (phaseLen k) (S_e e)) y m
        (fun t _ ↦ measurable_tpvrOptPPCenter F dom hf_meas hm_adapt hv_adapt β Smin y0 t)
        (fun t _ ω ht ↦ tpvrOptPPCenter_mem_epochShrunk dom fFn m v β Smin y0 hb ω ht)
        (fun t _ ↦ hm_adapt t) (fun t _ ω ↦ hm_bdd t ω) (u'_e e) (hu'_X e)
    calc ∑ e ∈ Finset.range M,
            ∫ ω, (∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e e t⟫_ℝ) ∂P
        ≤ ∑ e ∈ Finset.range M,
            ∫ ω, (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ) ∂P :=
          Finset.sum_le_sum hper_e
      _ = ∫ ω, ∑ e ∈ Finset.range M,
            (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ) ∂P :=
          (integral_finsetSum _ fun e _ ↦ (hcardJ_int e).const_mul _).symm
      _ ≤ ∫ ω, 2 * dom.D * Real.sqrt (S_e (E ω)) ∂P := by
          refine integral_mono (integrable_finsetSum _ fun e _ ↦ (hcardJ_int e).const_mul _)
            (hsqbud_int.const_mul (2 * dom.D)) fun ω ↦ ?_
          have hsub_E : Finset.range (E ω + 1) ⊆ Finset.range M :=
            Finset.range_mono (Nat.succ_le_of_lt (hE_lt ω))
          have hterm_le : ∀ e ∈ Finset.range M,
              (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ) ≤
                if e ∈ Finset.range (E ω + 1) then (dom.D / 2) * Real.sqrt (S_e e) else 0 := by
            intro e _
            by_cases he : e ∈ Finset.range (E ω + 1)
            · simp only [he, ↓reduceIte]
              have hc : ((J e ω).card : ℝ) ≤ (phaseLen k : ℝ) := by
                exact_mod_cast ((Finset.card_le_card
                  (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)).trans_eq (Nat.card_Ico _ _)).trans
                  hbH
              have hδH : δ_e e * ((J e ω).card : ℝ) ≤ Real.sqrt (S_e e) / ((d : ℝ) * β) := by
                calc δ_e e * ((J e ω).card : ℝ) ≤ δ_e e * (phaseLen k : ℝ) :=
                      mul_le_mul_of_nonneg_left hc (adaptiveDelta_nonneg dom hβ.le)
                  _ ≤ (Real.sqrt (S_e e) / ((d : ℝ) * β * (phaseLen k : ℝ))) * (phaseLen k : ℝ) :=
                      mul_le_mul_of_nonneg_right (adaptiveDelta_le_sqrt_div dom β (phaseLen k) _)
                        hH_pos.le
                  _ = Real.sqrt (S_e e) / ((d : ℝ) * β) := by
                      field_simp [hd_pos.ne', hβ.ne', hH_pos.ne']
              calc (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ)
                  = (dom.D * (d : ℝ) * β / 2) * (δ_e e * ((J e ω).card : ℝ)) := by ring
                _ ≤ (dom.D * (d : ℝ) * β / 2) * (Real.sqrt (S_e e) / ((d : ℝ) * β)) :=
                    mul_le_mul_of_nonneg_left hδH (by positivity [dom.D_nonneg])
                _ = (dom.D / 2) * Real.sqrt (S_e e) := by field_simp [hd_pos.ne', hβ.ne']
            · have he_gt : E ω < e := by rw [Finset.mem_range] at he; omega
              dsimp only [J]
              rw [phaseEpochRounds_eq_empty_of_gt step_k Smin d (phaseStart k)
                (metaInitState d) ω he_gt]
              simp [he]
          calc ∑ e ∈ Finset.range M, (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ)
              ≤ ∑ e ∈ Finset.range M,
                  (if e ∈ Finset.range (E ω + 1) then (dom.D / 2) * Real.sqrt (S_e e) else 0) :=
                Finset.sum_le_sum hterm_le
            _ = (dom.D / 2) * ∑ e ∈ Finset.range (E ω + 1), Real.sqrt (S_e e) := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.2 hsub_E, ← Finset.mul_sum]
            _ ≤ (dom.D / 2) * (4 * Real.sqrt (S_e (E ω))) :=
                mul_le_mul_of_nonneg_left (sum_sqrt_phaseBudget_le hSmin_pos.le (E ω))
                  (by positivity [dom.D_nonneg])
            _ = 2 * dom.D * Real.sqrt (S_e (E ω)) := by ring
      _ = 2 * dom.D * ∫ ω, Real.sqrt (S_e (E ω)) ∂P := integral_const_mul _ _
  have hSbar_eq : Sbar_k = ∫ ω, ∑ t ∈ Finset.Ico (phaseStart k) b,
      ‖(f t).grad (y t ω + adaptiveDelta dom β (phaseLen k)
        (phaseBudget Smin (phaseRunEpoch step_k Smin d (phaseStart k) (metaInitState d) t ω)) •
        (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2 ∂P := by
    dsimp only [Sbar_k]; rw [hIco_eq]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun t ht ↦ ?_)
    have hph := mem_phaseRounds_of_Ico hb ht
    dsimp only [x, y]
    rw [tpvrOptPPPlay_def, tpvrOptPPDelta_def, roundPhase_eq_of_mem_phaseRounds hph]
  have hy_mem_lyap : ∀ t ∈ Finset.Ico (phaseStart k) b, ∀ ω,
      y t ω ∈ dom.shrunkSet (adaptiveDelta dom β (phaseLen k)
        (phaseBudget Smin (phaseRunEpoch step_k Smin d (phaseStart k) (metaInitState d) t ω)) /
        dom.r) := fun t ht ω ↦ by
    have hm_sh := tpvrOptPPCenter_mem_shrunkSet dom fFn m v β Smin y0 t ω
    rwa [tpvrOptPPDelta_def,
      roundPhase_eq_of_mem_phaseRounds (mem_phaseRounds_of_Ico hb ht)] at hm_sh
  have hstepRes_lyap : ∀ t ∈ Finset.Ico (phaseStart k) b, ∀ ω,
      phaseStepRes step_k Smin d (phaseStart k) (metaInitState d) t ω =
        ‖tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d))
          (adaptiveDelta dom β (phaseLen k) (phaseBudget Smin
            (phaseRunEpoch step_k Smin d (phaseStart k) (metaInitState d) t ω))) - m t ω‖ ^ 2 :=
    fun t ht ω ↦ by
      obtain ⟨_, hδ, hsr⟩ := tpvrOptPP_eq_on_phaseRounds dom fFn m v β Smin y0
        (mem_phaseRounds_of_Ico hb ht) ω
      rw [hsr, tpvrOptPPGrad_def, hδ]
  have hbud_lyap := expected_finalBudget_le_const F hv_meas hv_law hv_indep dom f hβ
    (phaseLen_pos k) hbH step_k hSmin_pos (metaInitState d)
    (fun t _ ↦ measurable_tpvrOptPPPhaseEpoch F dom hf_meas hm_adapt hv_adapt β Smin y0 k t)
    y m (fun t _ ↦ measurable_tpvrOptPPCenter F dom hf_meas hm_adapt hv_adapt β Smin y0 t)
    hy_mem_lyap (fun t _ ↦ hm_adapt t) (fun t _ ω ↦ hm_bdd t ω) hstepRes_lyap
  have hobs_lyap := expected_phaseObsResidual_le_const F hv_meas hv_law hv_indep dom f hβ
    (phaseLen_pos k) hbH step_k hSmin_pos (metaInitState d)
    (fun t _ ↦ measurable_tpvrOptPPPhaseEpoch F dom hf_meas hm_adapt hv_adapt β Smin y0 k t)
    y m (fun t _ ↦ measurable_tpvrOptPPCenter F dom hf_meas hm_adapt hv_adapt β Smin y0 t)
    hy_mem_lyap (fun t _ ↦ hm_adapt t) (fun t _ ω ↦ hm_bdd t ω) hstepRes_lyap
  dsimp only at hbud_lyap hobs_lyap; rw [← hSbar_eq] at hbud_lyap hobs_lyap
  have hSbar_nn : 0 ≤ Sbar_k := integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbud_Λ : ∫ ω, S_e (E ω) ∂P ≤ (8 / 7) * Λ_k := by dsimp only [S_e, E, Λ_k]; linarith
  have hobs_Λ : ∫ ω, phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω ∂P ≤
      (64 / 7) * (d : ℝ) * Λ_k := by
    have hdiv_le : Smin / (phaseLen k : ℝ) ≤ Smin := div_le_self hSmin_pos.le hH1
    have hmul_le : Smin ≤ (d : ℝ) * Smin := le_mul_of_one_le_left hSmin_pos.le hd1
    dsimp only [Λ_k]; linarith
  have hjensen_bud : ∫ ω, Real.sqrt (S_e (E ω)) ∂P ≤ Real.sqrt ((8 / 7) * Λ_k) :=
    (integral_sqrt_le_sqrt_integral (fun ω ↦ phaseBudget_nonneg hSmin_pos.le (E ω)) hbud_int).trans
      (Real.sqrt_le_sqrt hbud_Λ)
  have hjensen_obs : ∫ ω, Real.sqrt
      ((M : ℝ) * phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω) ∂P ≤
      4 * Real.sqrt ((M : ℝ) * (d : ℝ) * Λ_k) := by
    have hj := integral_sqrt_le_sqrt_integral
      (fun ω ↦ mul_nonneg (Nat.cast_nonneg M) (hobs_nn ω)) (hobs_int.const_mul (M : ℝ))
    rw [integral_const_mul] at hj
    have hmul : (M : ℝ) * ∫ ω, phaseObsResidual step_k Smin
        d (phaseStart k) (metaInitState d) b ω ∂P ≤ (4 : ℝ) ^ 2 * ((M : ℝ) * (d : ℝ) * Λ_k) :=
      (mul_le_mul_of_nonneg_left hobs_Λ (Nat.cast_nonneg M)).trans (by
        nlinarith [show (0 : ℝ) ≤ (M : ℝ) * (d : ℝ) * Λ_k by positivity])
    exact hj.trans ((Real.sqrt_le_sqrt hmul).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]))
  have hcomb_B : (3 / Real.sqrt 2) * ∫ ω, Real.sqrt
      ((M : ℝ) * (dom.D ^ 2 + dom.D * P_k) *
        phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω) ∂P ≤
      6 * Real.sqrt (8 / 7) * Real.sqrt (M : ℝ) *
        Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
    have hj := integral_sqrt_le_sqrt_integral
      (fun ω ↦ mul_nonneg htermB_factor_nn (hobs_nn ω)) (hobs_int.const_mul _)
    rw [integral_const_mul] at hj
    have hmul : (M : ℝ) * (dom.D ^ 2 + dom.D * P_k) *
          ∫ ω, phaseObsResidual step_k Smin d (phaseStart k) (metaInitState d) b ω ∂P ≤
        8 * (M : ℝ) * (8 / 7) * ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
      have := mul_le_mul_of_nonneg_left hobs_Λ htermB_factor_nn; linarith
    have hsq_rt : Real.sqrt (8 * (M : ℝ) * (8 / 7) * ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k))) =
        2 * Real.sqrt 2 * Real.sqrt (8 / 7) * Real.sqrt (M : ℝ) *
          Real.sqrt ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) := by
      rw [show 8 * (M : ℝ) * (8 / 7) * ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) =
        (2 ^ 2 * 2) * (8 / 7) * (M : ℝ) * ((d : ℝ) * Λ_k * (dom.D ^ 2 + dom.D * P_k)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    exact (mul_le_mul_of_nonneg_left (hj.trans ((Real.sqrt_le_sqrt hmul).trans_eq hsq_rt))
      (by positivity : 0 ≤ 3 / Real.sqrt 2)).trans_eq (by field_simp [hs2]; ring)
  have hlog_Nmax_nn : 0 ≤ Real.log N_max := by
    rw [show N_max = metaNumExperts dom.D (phaseLen k) (metaBaseStep dom.D d (phaseBudget Smin M))
      from metaEpochNumExperts_def dom Smin (phaseLen k) M]
    exact (log_metaNumExperts_pos dom.D (phaseLen k) (metaBaseStep dom.D d (phaseBudget Smin M))).le
  have hagg := dyn_phase_agg_algebra dom L β Λ_k P_k (M : ℝ) N_max hd1 hL hβ (by positivity)
    (finsetPathLength_nonneg u (phaseRounds T k)) hM_pos.le hlog_Nmax_nn
    hjensen_bud hcomb_B hjensen_obs
  dsimp only [cA] at hint_phase; linarith

end PhaseRegret

/-! ### Theorem `thm:tp-vr-opt-pp` (`implications.tex:118–128`, `app_implications.tex:628–669`) -/

section AdaptiveDynamicRegret

/-- Explicit polylogarithmic bounds on `numPhases T`, the phase-epoch cap
`M_k = ⌈log₂(d H_k + 2)⌉`, and the meta-expert count `N_max` over all phases `k < numPhases T`
for horizon `1 ≤ T`. -/
lemma tpvr_opt_pp_polylog_bounds {d T : ℕ} [NeZero d] (dom : BcoDomain d) {Smin : ℝ}
    (hSmin : 1 ≤ Smin) (hT : 1 ≤ T) :
    let L_T := Real.log T / Real.log 2 + 1
    let L_dT := Real.log (2 * (d : ℝ) * T) / Real.log 2 + 2
    let N_T := metaEpochNumExperts dom Smin T (Nat.clog 2 (d * T + 2))
    (numPhases T : ℝ) ≤ L_T ∧
      (∀ k < numPhases T, (Nat.clog 2 (d * phaseLen k + 2) : ℝ) ≤ L_dT) ∧
      (∀ k < numPhases T,
        metaEpochNumExperts dom Smin (phaseLen k) (Nat.clog 2 (d * phaseLen k + 2)) ≤ N_T) ∧
      (N_T : ℝ) ≤ Real.log (8 * (T : ℝ) * Real.sqrt ((d : ℝ) ^ 2 * (T : ℝ) * Smin)) /
        Real.log 2 + 2 := by
  intro L_T L_dT N_T
  have hd1 : 1 ≤ d := NeZero.one_le (n := d)
  have hM_le : ∀ k < numPhases T, (Nat.clog 2 (d * phaseLen k + 2) : ℝ) ≤ L_dT := fun k hk ↦ by
    have hHT : phaseLen k ≤ T := by rw [phaseLen_apply]; exact two_pow_lt_of_lt_numPhases hk
    exact (Nat.cast_le.2 (Nat.clog_mono_right 2 (by nlinarith))).trans
      (clog_mul_add_two_le_log hd1 hT)
  have hN_mono : ∀ k < numPhases T,
      metaEpochNumExperts dom Smin (phaseLen k) (Nat.clog 2 (d * phaseLen k + 2)) ≤ N_T :=
    fun k hk ↦ by
      have hHT : phaseLen k ≤ T := by rw [phaseLen_apply]; exact two_pow_lt_of_lt_numPhases hk
      exact metaEpochNumExperts_mono dom (lt_of_lt_of_le zero_lt_one hSmin) (phaseLen_pos k) hHT
        (Nat.clog_mono_right 2 (by nlinarith))
  have hN_log : (N_T : ℝ) ≤ Real.log (8 * (T : ℝ) * Real.sqrt ((d : ℝ) ^ 2 * (T : ℝ) * Smin)) /
      Real.log 2 + 2 := by
    set E_T := Nat.clog 2 (d * T + 2)
    have hE_pos : 1 ≤ E_T := by
      rw [Nat.one_le_iff_ne_zero]; intro h0
      have h := Nat.le_pow_clog (by decide : 1 < 2) (d * T + 2)
      rw [show Nat.clog 2 (d * T + 2) = 0 from h0, pow_zero] at h; omega
    have hpow_lt : 2 ^ (E_T - 1) < d * T + 2 :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).1 (Nat.sub_lt hE_pos zero_lt_one)
    have hdT : 1 ≤ d * T := Nat.mul_le_mul hd1 hT
    have h2E_le : (2 : ℝ) ^ E_T ≤ 4 * (d : ℝ) * T := by
      have h1 : 2 ^ (E_T - 1) ≤ 2 * (d * T) := by omega
      have h2 : 2 ^ E_T = 2 * 2 ^ (E_T - 1) := by rw [← pow_succ', Nat.sub_add_cancel hE_pos]
      exact (by exact_mod_cast (show 2 ^ E_T ≤ 4 * (d * T) by rw [h2]; omega) :
        (2 : ℝ) ^ E_T ≤ ((4 * (d * T) : ℕ) : ℝ)).trans_eq (by push_cast; ring)
    have hS_ge : 1 ≤ phaseBudget Smin E_T := by
      rw [phaseBudget_apply]
      have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ E_T := one_le_pow₀ one_le_two; nlinarith
    have hS_le : phaseBudget Smin E_T ≤ 4 * (d : ℝ) * (T : ℝ) * Smin := by
      rw [phaseBudget_apply]
      exact (mul_le_mul_of_nonneg_left h2E_le (by positivity)).trans_eq (by ring)
    have hbase : (N_T : ℝ) ≤
        Real.log (4 * (T : ℝ) * Real.sqrt ((d : ℝ) * phaseBudget Smin E_T)) / Real.log 2 + 2 := by
      simpa only [N_T, metaEpochNumExperts_def] using
        metaNumExperts_baseStep_le_log (D := dom.D) (d := d) (H := T)
          (S := phaseBudget Smin E_T) dom.D_pos hT hS_ge
    have harg_le : 4 * (T : ℝ) * Real.sqrt ((d : ℝ) * phaseBudget Smin E_T) ≤
        8 * (T : ℝ) * Real.sqrt ((d : ℝ) ^ 2 * (T : ℝ) * Smin) := by
      have hsq_le : Real.sqrt ((d : ℝ) * phaseBudget Smin E_T) ≤
          Real.sqrt (4 * ((d : ℝ) ^ 2 * (T : ℝ) * Smin)) :=
        Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg d)).trans_eq (by ring))
      have hsq4 : Real.sqrt (4 * ((d : ℝ) ^ 2 * (T : ℝ) * Smin)) =
          2 * Real.sqrt ((d : ℝ) ^ 2 * (T : ℝ) * Smin) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two]
      exact (mul_le_mul_of_nonneg_left (hsq_le.trans_eq hsq4) (by positivity)).trans_eq (by ring)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    have : (0 : ℝ) < T := by exact_mod_cast hT
    have hdiv := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) harg_le) hlog2.le
    linarith
  exact ⟨numPhases_le_log hT, hM_le, hN_mono, hN_log⟩

/-- **Theorem `thm:tp-vr-opt-pp` (phase-count form)**: over any unknown horizon `T : ℕ` with
`K = numPhases T`, `E_T = ⌈log₂(d T + 2)⌉`, and `N_T = metaEpochNumExperts dom S_min T E_T`,
`TP-VR-Opt++` achieves expected dynamic regret against any comparator sequence `u` in `dom.X`
bounded by `Õ(√(d (S + 2 K S_min) (K D^2 + D P_T)))`. -/
theorem tpvr_opt_pp_dynamic_regret_phases {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (hu : ∀ t < T, u t ∈ dom.X) :
    let fFn := fun t ↦ (f t).fn
    let Smin := adaptiveSmin L
    let x := tpvrOptPPPlay dom fFn m v β Smin y0
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    let path := pathLength u T
    let K := numPhases T
    let E_T := Nat.clog 2 (d * T + 2)
    let N_T := metaEpochNumExperts dom Smin T E_T
    ∫ ω, dynamicRegret fFn (fun t ↦ x t ω) u T ∂P ≤
      (16 * Real.sqrt (8 * Real.log N_T) * Real.sqrt (8 / 7) +
          2 * Real.sqrt (8 / 7) +
          4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) +
          (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt (E_T : ℝ)) *
        Real.sqrt ((d : ℝ) * (S + 2 * (K : ℝ) * Smin) * ((K : ℝ) * dom.D ^ 2 + dom.D * path)) +
      (3 * dom.D + 3 * L * dom.D) * (K : ℝ) * (E_T : ℝ) := by
  intro fFn Smin x S path K E_T N_T
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hSmin_pos : 0 < Smin := adaptiveSmin_pos L
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hx_X : ∀ t ω, x t ω ∈ dom.X :=
    fun t ω ↦ tpvrOptPPPlay_mem_X dom fFn m v hβ.le Smin y0 t ω
  have hloss_int : ∀ t < T, Integrable (fun ω ↦ (f t).fn (x t ω) - (f t).fn (u t)) P :=
    fun t ht ↦
      Integrable.of_bound (((f t).measurable_fn.comp (meas_mono_dyn (F.le (t + 1))
        (measurable_tpvrOptPPPlay F dom hf_meas hm_adapt hv_adapt β Smin y0 t))).sub_const
        ((f t).fn (u t))).aestronglyMeasurable (L * dom.D) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact ((f t).abs_sub_le_of_mem hL (hx_X t ω) (hu t ht)).trans
            (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D (hx_X t ω) (hu t ht)) hL))
  have herr_int : ∀ t, Integrable (fun ω ↦ ‖(f t).grad (x t ω) - m t ω‖ ^ 2) P := fun t ↦ by
    let _ : MeasurableSpace Ω := mΩ
    refine Integrable.of_bound ((((f t).measurable_grad.comp (meas_mono_dyn (F.le (t + 1))
      (measurable_tpvrOptPPPlay F dom hf_meas hm_adapt hv_adapt β Smin y0 t))).sub
      (meas_mono_dyn (F.le t) (hm_adapt t))).norm.pow_const 2).aestronglyMeasurable
      (4 * L ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add ((f t).grad_norm_le _ (hx_X t ω)) (hm_bdd t ω)))
      2).trans_eq (by ring)
  have hreg_sum : ∫ ω, dynamicRegret fFn (fun t ↦ x t ω) u T ∂P =
      ∑ k ∈ Finset.range K,
        ∫ ω, finsetDynamicRegret fFn (fun t ↦ x t ω) u (phaseRounds T k) ∂P := by
    have hpw_eq : (fun ω ↦ dynamicRegret fFn (fun t ↦ x t ω) u T) =
        fun ω ↦ ∑ k ∈ Finset.range K,
          finsetDynamicRegret fFn (fun t ↦ x t ω) u (phaseRounds T k) := by
      ext1 ω; exact sum_range_eq_sum_phases (fun t ↦ (f t).fn (x t ω) - (f t).fn (u t)) T
    rw [hpw_eq]
    exact integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun t ht ↦
      hloss_int t (Finset.mem_range.1 (phaseRounds_subset_range T k ht))
  let Sbar_k : ℕ → ℝ := fun k ↦ ∫ ω, ∑ t ∈ phaseRounds T k, ‖(f t).grad (x t ω) - m t ω‖ ^ 2 ∂P
  let Λ_k : ℕ → ℝ := fun k ↦ Sbar_k k + 2 * Smin
  let P_k : ℕ → ℝ := fun k ↦ finsetPathLength u (phaseRounds T k)
  have hΛ_nn : ∀ k, 0 ≤ Λ_k k := fun k ↦
    add_nonneg (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hS_sum : ∑ k ∈ Finset.range K, Sbar_k k = S := by
    change (∑ k ∈ Finset.range K, ∫ ω, ∑ t ∈ phaseRounds T k, ‖(f t).grad (x t ω) - m t ω‖ ^ 2 ∂P) =
      ∫ ω, predErrorSum (fun t ↦ (f t).grad) (fun t ↦ x t ω) (fun t ↦ m t ω) T ∂P
    have hpw_eq : (fun ω ↦ predErrorSum (fun t ↦ (f t).grad) (fun t ↦ x t ω) (fun t ↦ m t ω) T) =
        fun ω ↦ ∑ k ∈ Finset.range K,
          ∑ t ∈ phaseRounds T k, ‖(f t).grad (x t ω) - m t ω‖ ^ 2 := by
      ext1 ω; exact sum_range_eq_sum_phases (fun t ↦ ‖(f t).grad (x t ω) - m t ω‖ ^ 2) T
    rw [hpw_eq]
    exact (integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun t _ ↦ herr_int t).symm
  have hP_sum : ∑ k ∈ Finset.range K, P_k k ≤ path := sum_finsetPathLength_phaseRounds_le u T
  let C_T : ℝ := 16 * Real.sqrt (8 * Real.log N_T) * Real.sqrt (8 / 7) +
    2 * Real.sqrt (8 / 7) +
    4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) +
    (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt (E_T : ℝ)
  have hlogN_nn : 0 ≤ Real.log N_T := by
    rw [show N_T = metaNumExperts dom.D T (metaBaseStep dom.D d (phaseBudget Smin E_T)) from
      metaEpochNumExperts_def dom Smin T E_T]
    exact (log_metaNumExperts_pos dom.D T (metaBaseStep dom.D d (phaseBudget Smin E_T))).le
  have hC_T_nn : 0 ≤ C_T := by dsimp only [C_T]; positivity [dom.D_nonneg, dom.r_pos]
  have hper_k : ∀ k ∈ Finset.range K,
      ∫ ω, finsetDynamicRegret fFn (fun t ↦ x t ω) u (phaseRounds T k) ∂P ≤
        C_T * Real.sqrt ((d : ℝ) * Λ_k k * (dom.D ^ 2 + dom.D * P_k k)) +
          (3 * dom.D + 3 * L * dom.D) * (E_T : ℝ) := fun k hk ↦ by
    have hk_lt : k < numPhases T := Finset.mem_range.1 hk
    have hph := lem_dyn_phase F hv_adapt hv_law hv_indep dom f hβ hm_adapt hm_bdd y0 T k u
      (fun t ht ↦ hu t (Finset.mem_range.1 (phaseRounds_subset_range T k ht)))
    dsimp only at hph
    have hHT : phaseLen k ≤ T := by rw [phaseLen_apply]; exact two_pow_lt_of_lt_numPhases hk_lt
    have hM_le : Nat.clog 2 (d * phaseLen k + 2) ≤ E_T := Nat.clog_mono_right 2 (by nlinarith)
    have hN_le := metaEpochNumExperts_mono dom hSmin_pos (phaseLen_pos k) hHT hM_le
    have hlog_le : Real.log (metaEpochNumExperts dom Smin (phaseLen k)
        (Nat.clog 2 (d * phaseLen k + 2))) ≤ Real.log N_T :=
      Real.log_le_log (by exact_mod_cast one_le_metaEpochNumExperts dom Smin (phaseLen k) _)
        (by exact_mod_cast hN_le)
    have hC_le : 16 * Real.sqrt (8 * Real.log (metaEpochNumExperts dom Smin (phaseLen k)
          (Nat.clog 2 (d * phaseLen k + 2)))) * Real.sqrt (8 / 7) +
        2 * Real.sqrt (8 / 7) +
        4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) +
        (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt (Nat.clog 2 (d * phaseLen k + 2) : ℝ) ≤ C_T := by
      have hs1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 8))
      have hs2 : Real.sqrt (Nat.clog 2 (d * phaseLen k + 2) : ℝ) ≤ Real.sqrt (E_T : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hM_le)
      dsimp only [C_T]
      linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 16)) (Real.sqrt_nonneg (8 / 7)),
        mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ 6 * Real.sqrt (8 / 7) + 4)]
    have hprod_le := mul_le_mul_of_nonneg_right hC_le
      (Real.sqrt_nonneg ((d : ℝ) * Λ_k k * (dom.D ^ 2 + dom.D * P_k k)))
    have htrig_le : (3 * dom.D + 3 * L * dom.D) * (Nat.clog 2 (d * phaseLen k + 2) : ℝ) ≤
        (3 * dom.D + 3 * L * dom.D) * (E_T : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hM_le) (by positivity [dom.D_nonneg])
    dsimp only [Sbar_k, Λ_k, P_k] at hprod_le ⊢; linarith
  have hcs_phases :
      ∑ k ∈ Finset.range K, Real.sqrt ((d : ℝ) * Λ_k k * (dom.D ^ 2 + dom.D * P_k k)) ≤
      Real.sqrt ((d : ℝ) * (S + 2 * (K : ℝ) * Smin) * ((K : ℝ) * dom.D ^ 2 + dom.D * path)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
      (fun k ↦ Real.sqrt ((d : ℝ) * Λ_k k)) (fun k ↦ Real.sqrt (dom.D ^ 2 + dom.D * P_k k))
    have hcongr_lhs : ∑ k ∈ Finset.range K,
        Real.sqrt ((d : ℝ) * Λ_k k) * Real.sqrt (dom.D ^ 2 + dom.D * P_k k) =
        ∑ k ∈ Finset.range K, Real.sqrt ((d : ℝ) * Λ_k k * (dom.D ^ 2 + dom.D * P_k k)) :=
      Finset.sum_congr rfl fun k _ ↦ (Real.sqrt_mul (mul_nonneg hd_pos.le (hΛ_nn k)) _).symm
    have hsq_1 : ∑ k ∈ Finset.range K, (Real.sqrt ((d : ℝ) * Λ_k k)) ^ 2 =
        (d : ℝ) * (S + 2 * (K : ℝ) * Smin) := by
      have hc : ∑ k ∈ Finset.range K, (Real.sqrt ((d : ℝ) * Λ_k k)) ^ 2 =
          ∑ k ∈ Finset.range K, (d : ℝ) * (Sbar_k k + 2 * Smin) :=
        Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (mul_nonneg hd_pos.le (hΛ_nn k))
      rw [hc, ← Finset.mul_sum, Finset.sum_add_distrib, hS_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]; ring
    have hsq_2 : ∑ k ∈ Finset.range K, (Real.sqrt (dom.D ^ 2 + dom.D * P_k k)) ^ 2 ≤
        (K : ℝ) * dom.D ^ 2 + dom.D * path := by
      have hc : ∑ k ∈ Finset.range K, (Real.sqrt (dom.D ^ 2 + dom.D * P_k k)) ^ 2 =
          ∑ k ∈ Finset.range K, (dom.D ^ 2 + dom.D * P_k k) :=
        Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt
          (add_nonneg (sq_nonneg _) (mul_nonneg dom.D_nonneg (finsetPathLength_nonneg u _)))
      rw [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hP_sum dom.D_nonneg) _
    rw [hcongr_lhs, hsq_1] at hcs
    exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left hsq_2
      (by positivity [expectedPredError_nonneg P (fun t ↦ (f t).grad) x m T])))
  rw [hreg_sum]
  calc ∑ k ∈ Finset.range K,
          ∫ ω, finsetDynamicRegret fFn (fun t ↦ x t ω) u (phaseRounds T k) ∂P
      ≤ ∑ k ∈ Finset.range K,
          (C_T * Real.sqrt ((d : ℝ) * Λ_k k * (dom.D ^ 2 + dom.D * P_k k)) +
            (3 * dom.D + 3 * L * dom.D) * (E_T : ℝ)) := Finset.sum_le_sum hper_k
    _ = C_T * (∑ k ∈ Finset.range K, Real.sqrt ((d : ℝ) * Λ_k k * (dom.D ^ 2 + dom.D * P_k k))) +
          (3 * dom.D + 3 * L * dom.D) * (K : ℝ) * (E_T : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]; ring
    _ ≤ C_T * Real.sqrt ((d : ℝ) * (S + 2 * (K : ℝ) * Smin) *
            ((K : ℝ) * dom.D ^ 2 + dom.D * path)) +
          (3 * dom.D + 3 * L * dom.D) * (K : ℝ) * (E_T : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hcs_phases hC_T_nn; linarith

/-- **Theorem `thm:tp-vr-opt-pp` (explicit polylogarithmic bound)**: for any horizon `1 ≤ T` and
any comparator sequence `u` in `dom.X`, `TP-VR-Opt++` without prior knowledge of `T`, `P_T`, or
`S_bar_T` achieves expected dynamic regret bounded by `Õ(√(d S_bar_T (D^2 + D P_T)))` with
explicit `log₂ T`, `log₂(2 d T)`, and `log(N_T)` factors. -/
theorem tpvr_opt_pp_dynamic_regret {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T)
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (hu : ∀ t < T, u t ∈ dom.X) :
    let fFn := fun t ↦ (f t).fn
    let Smin := adaptiveSmin L
    let x := tpvrOptPPPlay dom fFn m v β Smin y0
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    let path := pathLength u T
    let L_T := Real.log T / Real.log 2 + 1
    let L_dT := Real.log (2 * (d : ℝ) * T) / Real.log 2 + 2
    let N_T := Real.log (8 * (T : ℝ) * Real.sqrt ((d : ℝ) ^ 2 * (T : ℝ) * Smin)) / Real.log 2 + 2
    ∫ ω, dynamicRegret fFn (fun t ↦ x t ω) u T ∂P ≤
      (16 * Real.sqrt (8 * Real.log N_T) * Real.sqrt (8 / 7) +
          2 * Real.sqrt (8 / 7) +
          4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) +
          (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt L_dT) *
        Real.sqrt ((d : ℝ) * (S + 2 * L_T * Smin) * (L_T * dom.D ^ 2 + dom.D * path)) +
      (3 * dom.D + 3 * L * dom.D) * L_T * L_dT := by
  intro fFn Smin x S path L_T L_dT N_T
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hS0 : 0 ≤ S := expectedPredError_nonneg P _ _ _ T
  have hSmin_pos : 0 < Smin := adaptiveSmin_pos L
  have hP0 : 0 ≤ path := pathLength_nonneg u T
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hph := tpvr_opt_pp_dynamic_regret_phases F hv_adapt hv_law hv_indep dom f hβ
    hm_adapt hm_bdd y0 T u hu
  dsimp only at hph
  obtain ⟨hK_le, _, _, hN_le⟩ := tpvr_opt_pp_polylog_bounds dom (one_le_adaptiveSmin L) hT
  have hE_le : (Nat.clog 2 (d * T + 2) : ℝ) ≤ L_dT :=
    clog_mul_add_two_le_log (NeZero.one_le (n := d)) hT
  have hK_nn : (0 : ℝ) ≤ numPhases T := Nat.cast_nonneg _
  have hE_nn : (0 : ℝ) ≤ Nat.clog 2 (d * T + 2) := Nat.cast_nonneg _
  have hLT_nn : 0 ≤ L_T := hK_nn.trans hK_le
  have hLdT_nn : 0 ≤ L_dT := hE_nn.trans hE_le
  set N_exp := metaEpochNumExperts dom Smin T (Nat.clog 2 (d * T + 2))
  have hlogN_le : Real.log N_exp ≤ Real.log N_T := Real.log_le_log
    (by exact_mod_cast one_le_metaEpochNumExperts dom Smin T _) hN_le
  have hcoef_le :
      16 * Real.sqrt (8 * Real.log N_exp) * Real.sqrt (8 / 7) + 2 * Real.sqrt (8 / 7) +
        4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) +
        (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt (Nat.clog 2 (d * T + 2) : ℝ) ≤
      16 * Real.sqrt (8 * Real.log N_T) * Real.sqrt (8 / 7) + 2 * Real.sqrt (8 / 7) +
        4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) +
        (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt L_dT := by
    have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogN_le (by norm_num : (0 : ℝ) ≤ 8))
    have h2 := Real.sqrt_le_sqrt hE_le
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 16))
      (Real.sqrt_nonneg (8 / 7)),
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6 * Real.sqrt (8 / 7) + 4)]
  have hinner_le :
      (d : ℝ) * (S + 2 * (numPhases T : ℝ) * Smin) *
          ((numPhases T : ℝ) * dom.D ^ 2 + dom.D * path) ≤
      (d : ℝ) * (S + 2 * L_T * Smin) * (L_T * dom.D ^ 2 + dom.D * path) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) hd0) (by nlinarith [sq_nonneg dom.D])
      (add_nonneg (mul_nonneg hK_nn (sq_nonneg _)) (mul_nonneg dom.D_nonneg hP0))
      (mul_nonneg hd0 (add_nonneg hS0 (mul_nonneg (mul_nonneg zero_le_two hLT_nn) hSmin_pos.le)))
  have hcoef_nn : 0 ≤ 16 * Real.sqrt (8 * Real.log N_T) * Real.sqrt (8 / 7) +
      2 * Real.sqrt (8 / 7) +
      4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β * dom.D) * Real.sqrt (8 / 7) +
      (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt L_dT := by positivity [dom.D_nonneg, dom.r_pos]
  have ht1 := mul_le_mul hcoef_le (Real.sqrt_le_sqrt hinner_le) (Real.sqrt_nonneg _) hcoef_nn
  have ht2 : (3 * dom.D + 3 * L * dom.D) * (numPhases T : ℝ) * (Nat.clog 2 (d * T + 2) : ℝ) ≤
      (3 * dom.D + 3 * L * dom.D) * L_T * L_dT := by
    calc (3 * dom.D + 3 * L * dom.D) * (numPhases T : ℝ) * (Nat.clog 2 (d * T + 2) : ℝ)
        = (3 * dom.D + 3 * L * dom.D) *
            ((numPhases T : ℝ) * (Nat.clog 2 (d * T + 2) : ℝ)) := by ring
      _ ≤ (3 * dom.D + 3 * L * dom.D) * (L_T * L_dT) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hK_le hE_le hE_nn hLT_nn)
            (by positivity [dom.D_nonneg])
      _ = (3 * dom.D + 3 * L * dom.D) * L_T * L_dT := by ring
  linarith

private lemma tpvrOptPPCenter_zero_of_zero {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℕ → sphereSampleSpace d → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (ω : sphereSampleSpace d) :
    tpvrOptPPCenter dom f (fun _ _ ↦ 0) v β Smin 0 0 ω = 0 := by
  have hk0 : roundPhase 0 = 0 := by rw [roundPhase_apply]; decide
  have hep0 : phaseRunEpoch (tpvrOptPPPhaseStep dom f (fun _ _ ↦ 0) v β Smin 0 0) Smin d
      (phaseStart 0) (metaInitState d) 0 ω = 0 :=
    phaseRunEpoch_of_le _ _ _ _ _ phaseStart_zero.ge ω
  have hzero_proj : ∀ α : ℝ, dom.projShrunk α 0 = 0 := fun α ↦
    Optimization.metricProj_eq_self (dom.zero_mem_shrunkSet α)
  rw [tpvrOptPPCenter_def, hk0, hep0, metaRoundCenter_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hexp0 : metaExpertCenter dom (fun _ _ ↦ 0) β Smin (phaseLen 0) (phaseStart 0)
      (tpvrOptPPPhaseInit dom f (fun _ _ ↦ 0) v β Smin 0 0) 0 0
      (phaseRunState (tpvrOptPPPhaseStep dom f (fun _ _ ↦ 0) v β Smin 0 0)
        Smin d (phaseStart 0) (metaInitState d) 0 ω) ω (i : ℕ) = 0 := by
    rw [metaExpertCenter_def, metaCurAux_def]
    simp only [phaseStart_zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
      tpvrOptPPPhaseInit_zero, hzero_proj, smul_zero, sub_zero]
  rw [hexp0, smul_zero]

/-- Canonical `(1 / 4)`-Lipschitz `(1 / 4)`-smooth convex quadratic loss `x ↦ (1 / 8) ‖x‖ ^ 2`
on `unitBallDomain 2`. -/
def eighthNormSqLoss : SmoothConvexLoss (unitBallDomain 2).X (1 / 4) (1 / 4) where
  fn x := (1 / 8 : ℝ) * ‖x‖ ^ 2
  grad x := (1 / 4 : ℝ) • x
  convex := ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    have h1 := norm_add_sq_real (a • x) (b • y)
    have h2 := norm_sub_sq_real x y
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
      inner_smul_left, inner_smul_right, conj_trivial] at h1
    have hlin : (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - ‖a • x + b • y‖ ^ 2 =
        a * b * ‖x - y‖ ^ 2 := by rw [h1, h2]; ring
    rw [hab, one_mul] at hlin
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]⟩
  hasFDeriv x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hid : ∀ h : EuclideanSpace ℝ (Fin 2),
        (1 / 8 : ℝ) * ‖x + h‖ ^ 2 - (1 / 8 : ℝ) * ‖x‖ ^ 2 -
          (innerSL ℝ ((1 / 4 : ℝ) • x)) h = (1 / 8 : ℝ) * ‖h‖ ^ 2 := fun h ↦ by
      rw [norm_add_sq_real, innerSL_apply_apply, inner_smul_left, conj_trivial]; ring
    simp_rw [hid]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity : 0 < 8 * c)) fun h hh ↦ ?_
    rw [mem_ball_zero_iff] at hh; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg h]
  lipschitzOn := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    have hR1 : (unitBallDomain 2).R = 1 := rfl
    have hx1 : ‖x‖ ≤ 1 := by
      simpa [dist_zero_right, hR1] using
        Metric.mem_closedBall.mp ((unitBallDomain 2).subset_ball hx)
    have hy1 : ‖y‖ ≤ 1 := by
      simpa [dist_zero_right, hR1] using
        Metric.mem_closedBall.mp ((unitBallDomain 2).subset_ball hy)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal (1 / 4) (by norm_num),
      show (1 / 8 : ℝ) * ‖x‖ ^ 2 - (1 / 8 : ℝ) * ‖y‖ ^ 2 = ((‖x‖ + ‖y‖) / 8) * (‖x‖ - ‖y‖) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)).trans
      (by nlinarith [norm_nonneg (x - y)])
  grad_norm_le x hx := by
    have hR1 : (unitBallDomain 2).R = 1 := rfl
    have hx1 : ‖x‖ ≤ 1 := by
      simpa [dist_zero_right, hR1] using
        Metric.mem_closedBall.mp ((unitBallDomain 2).subset_ball hx)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; nlinarith
  smoothOn x _ y _ := by rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]

@[simp] lemma eighthNormSqLoss_fn (x : EuclideanSpace ℝ (Fin 2)) :
    eighthNormSqLoss.fn x = (1 / 8 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp] lemma eighthNormSqLoss_grad (x : EuclideanSpace ℝ (Fin 2)) :
    eighthNormSqLoss.grad x = (1 / 4 : ℝ) • x := by rfl

private lemma le_expectedPredError_tpvrOptPP_of_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T) {c : ℝ}
    (hc : ∀ ω, c ≤ ‖(f 0).grad
      (tpvrOptPPPlay dom (fun t ↦ (f t).fn) m v β Smin y0 0 ω) - m 0 ω‖ ^ 2) :
    c ≤ expectedPredError P (fun t ↦ (f t).grad)
      (tpvrOptPPPlay dom (fun t ↦ (f t).fn) m v β Smin y0) m T := by
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  let x := tpvrOptPPPlay dom (fun t ↦ (f t).fn) m v β Smin y0
  have hx_X : ∀ t ω, x t ω ∈ dom.X := fun t ω ↦
    tpvrOptPPPlay_mem_X dom (fun t ↦ (f t).fn) m v hβ Smin y0 t ω
  have herr_int : ∀ t, Integrable (fun ω ↦ ‖(f t).grad (x t ω) - m t ω‖ ^ 2) P := fun t ↦ by
    let _ : MeasurableSpace Ω := mΩ
    have hx0 := meas_mono_dyn (F.le (t + 1))
      (measurable_tpvrOptPPPlay F dom hf_meas hm_adapt hv_adapt β Smin y0 t)
    have hm0 := meas_mono_dyn (F.le t) (hm_adapt t)
    refine Integrable.of_bound ((((f t).measurable_grad.comp hx0).sub hm0).norm.pow_const
      2).aestronglyMeasurable (4 * L ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri : ‖(f t).grad (x t ω) - m t ω‖ ≤ 2 * L :=
      (norm_sub_le _ _).trans (by linarith [(f t).grad_norm_le _ (hx_X t ω), hm_bdd t ω])
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)
  have hpw : ∀ ω, c ≤ predErrorSum (fun t ↦ (f t).grad) (fun t ↦ x t ω) (fun t ↦ m t ω) T :=
    fun ω ↦ (hc ω).trans
      (Finset.single_le_sum (f := fun t ↦ ‖(f t).grad (x t ω) - m t ω‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 hT))
  have hmono := integral_mono (integrable_const c)
    (integrable_finsetSum (Finset.range T) fun t _ ↦ herr_int t) hpw
  rwa [integral_const, smul_eq_mul, probReal_univ, one_mul] at hmono

/-- Intended-domain two-phase dynamic non-vacuity witness for `tpvr_opt_pp_dynamic_regret` on
`unitBallDomain 2` at `T = 2`, spanning active phases `k = 0` and `k = 1`, with quadratic losses
`f_t(x) = (1 / 8) ‖x‖^2` (`L = β = 1 / 4`), zero prediction `m = 0`, non-constant comparator
`u 0 = 0`, `u 1 = single 0 (1 / 2)` (`P_2 = 1 / 2 > 0`), and `S_bar_2 ≥ 1 / 64 > 0`. -/
theorem tpvr_opt_pp_nonvacuous :
    let dom := unitBallDomain 2
    let f0 : SmoothConvexLoss dom.X (1 / 4) (1 / 4) := eighthNormSqLoss
    let f : ℕ → SmoothConvexLoss dom.X (1 / 4) (1 / 4) := fun _ ↦ f0
    let Smin := adaptiveSmin (1 / 4 : ℝ)
    let x := tpvrOptPPPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) (1 / 4) Smin 0
    let S := expectedPredError (sphereMeasure 2) (fun t ↦ (f t).grad) x (fun _ _ ↦ 0) 2
    let u : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ if t = 0 then 0 else EuclideanSpace.single 0 (1 / 2 : ℝ)
    let L_T := Real.log (2 : ℕ) / Real.log 2 + 1
    let L_dT := Real.log (2 * ((2 : ℕ) : ℝ) * (2 : ℕ)) / Real.log 2 + 2
    let N_T := Real.log (8 * ((2 : ℕ) : ℝ) *
      Real.sqrt (((2 : ℕ) : ℝ) ^ 2 * ((2 : ℕ) : ℝ) * Smin)) / Real.log 2 + 2
    numPhases 2 = 2 ∧
      (phaseRounds 2 0).Nonempty ∧
      (phaseRounds 2 1).Nonempty ∧
      pathLength u 2 = 1 / 2 ∧
      1 / 64 ≤ S ∧
      ∫ ω, dynamicRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u 2 ∂sphereMeasure 2 ≤
        (16 * Real.sqrt (8 * Real.log N_T) * Real.sqrt (8 / 7) +
            2 * Real.sqrt (8 / 7) +
            4 * ((1 / 4) + (1 / 4) * dom.D / dom.r) / (((2 : ℕ) : ℝ) * (1 / 4) * dom.D) *
              Real.sqrt (8 / 7) +
            (6 * Real.sqrt (8 / 7) + 4) * Real.sqrt L_dT) *
          Real.sqrt (((2 : ℕ) : ℝ) * (S + 2 * L_T * Smin) *
            (L_T * dom.D ^ 2 + dom.D * pathLength u 2)) +
        (3 * dom.D + 3 * (1 / 4) * dom.D) * L_T * L_dT := by
  intro dom f0 f Smin x S u L_T L_dT N_T
  have hK : numPhases 2 = 2 := by rw [numPhases_apply]; decide
  have hph0 : (phaseRounds 2 0).Nonempty := phaseRounds_nonempty (by rw [hK]; decide)
  have hph1 : (phaseRounds 2 1).Nonempty := phaseRounds_nonempty (by rw [hK]; decide)
  have hpath : pathLength u 2 = 1 / 2 := by
    change ∑ t ∈ Finset.range (2 - 1), ‖u (t + 1) - u t‖ = 1 / 2; simp [u]
  have hu : ∀ t < 2, u t ∈ dom.X := fun t _ ↦ by
    by_cases ht : t = 0
    · simp [u, ht, dom.zero_mem]
    · have h1 : ‖u t‖ = 1 / 2 := by simp [u, ht]
      change u t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      rw [Metric.mem_closedBall, dist_zero_right, h1]; norm_num
  have hS_ge : (1 : ℝ) / 64 ≤ S := by
    have hr1 : dom.r = 1 := rfl
    have hSmin_eq : Smin = 1 := by simp [Smin, adaptiveSmin_apply]; norm_num
    have hδ0_eq : adaptiveDelta dom (1 / 4) (phaseLen 0) (phaseBudget Smin 0) = 1 / 2 := by
      simp only [adaptiveDelta_apply, phaseLen_zero, phaseBudget_zero, hSmin_eq, Real.sqrt_one, hr1]
      norm_num
    have hx0_sq : ∀ ω : sphereSampleSpace 2, ‖(f 0).grad (x 0 ω) - 0‖ ^ 2 = 1 / 64 := fun ω ↦ by
      have hk0 : roundPhase 0 = 0 := by rw [roundPhase_apply]; decide
      have hep0 : phaseRunEpoch (tpvrOptPPPhaseStep dom (fun s ↦ (f s).fn) (fun _ _ ↦ 0)
          (fun t ω' ↦ ω' t) (1 / 4) Smin 0 0) Smin 2 (phaseStart 0) (metaInitState 2) 0 ω = 0 :=
        phaseRunEpoch_of_le _ _ _ _ _ phaseStart_zero.ge ω
      have hy0_eq := tpvrOptPPCenter_zero_of_zero dom (fun s ↦ (f s).fn) (fun t ω' ↦ ω' t)
        (1 / 4) Smin ω
      have hx0 : x 0 ω = (1 / 2 : ℝ) • (ω 0 : EuclideanSpace ℝ (Fin 2)) := by
        dsimp only [x]
        rw [tpvrOptPPPlay_def, hy0_eq, tpvrOptPPDelta_def, hk0, hep0, hδ0_eq, zero_add]
      rw [hx0, sub_zero]
      dsimp only [f, f0]
      rw [eighthNormSqLoss_grad, smul_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        norm_eq_of_mem_sphere, mul_one]
      norm_num
    exact le_expectedPredError_tpvrOptPP_of_zero (sphereFiltration 2)
      (fun t ↦ measurable_eval_sphereFiltration 2 t) dom f (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (m := fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ ↦ by simp) Smin 0
      (by decide : 1 ≤ 2) (fun ω ↦ (hx0_sq ω).ge)
  have hreg := tpvr_opt_pp_dynamic_regret (sphereFiltration 2)
    (fun t ↦ measurable_eval_sphereFiltration 2 t)
    (hasLaw_eval_sphereMeasure 2) (indep_sphereFiltration_eval 2)
    dom f (by norm_num : (0 : ℝ) < 1 / 4) (m := fun _ _ ↦ 0) (fun _ ↦ measurable_const)
    (fun _ _ ↦ by simp) 0 (by decide : 1 ≤ 2) u hu
  exact ⟨hK, hph0, hph1, hpath, hS_ge, hreg⟩

end AdaptiveDynamicRegret

end Papers.arxiv_2605_22191

end
