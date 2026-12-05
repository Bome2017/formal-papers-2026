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

public import Papers.arxiv_2605_22191.DynamicAdaptiveAux

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Meta-Expert Epoch Dynamic Regret for Horizon-Free `TP-VR-Opt++`

Complete formalization of geometric expert-grid selection and the meta-expert epoch dynamic
regret bound (`lem:dyn-epoch`) for `TP-VR-Opt++` (`alg:tp-vr-opt-pp`) in `arXiv:2605.22191v1`.

## Main declarations

- `Papers.arxiv_2605_22191.pathwise_meta_epoch_regret_le`: pathwise meta-expert epoch
  dynamic regret decomposition on `J_{k,e}`.
- `Papers.arxiv_2605_22191.lem_dyn_epoch`,
  `Papers.arxiv_2605_22191.lem_dyn_epoch_standalone`: expected epoch dynamic regret bounds
  (`lem:dyn-epoch`, repaired with exact stopping-round trigger control on `O_{k,e}`).

## Source correspondence

Corresponds to `arXiv:2605.22191v1`, `implications.tex` lines 81–116 and
`app_implications.tex` lines 167–281:
- Lemma `lem:dyn-epoch` (`app_implications.tex:167–281`): `lem_dyn_epoch`,
  `lem_dyn_epoch_standalone`.

## Formalization Notes

See `README.md#formalization-notes` for the stopping-round conditioning repair on
`lem:dyn-epoch` (`app_implications.tex:192`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Elementary Helpers, Measurability/Integrability, and Geometric Grid Selection -/

section GridSelection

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

/-- Grid-selection algebra for Term (B) in `lem:dyn-epoch`. -/
private lemma best_expert_grid_algebra {D S R₀ P_ep : ℝ} {d H : ℕ} [NeZero d]
    (hD : 0 < D) (hS : 0 < S) (hH : 1 ≤ H) (hR₀ : 0 ≤ R₀) (hR_le : R₀ ≤ 8 * (d : ℝ) * S)
    (hP₀ : 0 ≤ P_ep) (hP_le : P_ep ≤ D * (H : ℝ)) :
    let η₀ := metaBaseStep D d S
    let N := metaNumExperts D H η₀
    let A := D ^ 2 + 2 * D * P_ep
    ∃ iStar : Fin N,
      A / (2 * metaExpertStep η₀ (iStar : ℕ)) + metaExpertStep η₀ (iStar : ℕ) * R₀ ≤
        (3 / Real.sqrt 2) * Real.sqrt (R₀ * A) + 3 * D := by
  intro η₀ N A
  have hη₀ : 0 < η₀ := metaBaseStep_pos hD hS
  have hN1 : 1 ≤ N := one_le_metaNumExperts D H η₀
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set ηMax : ℝ := metaExpertStep η₀ (N - 1)
  have hηMax_pos : 0 < ηMax := metaExpertStep_pos hη₀ (N - 1)
  have hηMax_ge : D * (H : ℝ) ≤ ηMax := diam_mul_len_le_max_expertStep hD hH hη₀
  by_cases hcase : A ≤ 2 * ηMax ^ 2 * R₀
  · have hR_pos : 0 < R₀ := by
      by_contra hle; rw [le_antisymm (not_lt.1 hle) hR₀, mul_zero] at hcase; linarith
    set ηStar : ℝ := Real.sqrt (A / (2 * R₀))
    have hηStar_pos : 0 < ηStar := Real.sqrt_pos.2 (div_pos hA_pos (by positivity))
    have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    have hlo_sq : η₀ ^ 2 ≤ A / (2 * R₀) := by
      rw [show η₀ ^ 2 = D ^ 2 / (16 * (d : ℝ) * S) by
        dsimp only [η₀]; rw [metaBaseStep_apply, div_pow, Real.sq_sqrt (by positivity)],
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hD2_le : D ^ 2 ≤ A := by
        dsimp only [A]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * D) hP₀]
      nlinarith [mul_le_mul_of_nonneg_left hR_le (sq_nonneg D)]
    have hlo : η₀ ≤ ηStar := (Real.sqrt_sq hη₀.le) ▸ Real.sqrt_le_sqrt hlo_sq
    have hhi : ηStar ≤ ηMax := by
      rw [show ηStar = Real.sqrt (A / (2 * R₀)) from rfl, ← Real.sqrt_sq hηMax_pos.le]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity)).2 (by linarith))
    obtain ⟨iStar, hi_lo, hi_hi⟩ := exists_metaExpertStep_between hN1 hη₀ hlo hhi
    refine ⟨iStar, ?_⟩
    have hηi_pos := metaExpertStep_pos hη₀ (iStar : ℕ)
    have hterm1 : A / (2 * metaExpertStep η₀ (iStar : ℕ)) ≤ A / ηStar := by
      rw [div_le_div_iff₀ (by positivity) hηStar_pos]
      exact mul_le_mul_of_nonneg_left hi_hi hA_pos.le
    have hterm2 : metaExpertStep η₀ (iStar : ℕ) * R₀ ≤ ηStar * R₀ :=
      mul_le_mul_of_nonneg_right hi_lo hR₀
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    have hsR : Real.sqrt R₀ ≠ 0 := (Real.sqrt_pos.2 hR_pos).ne'
    have h1 : Real.sqrt (R₀ * A) = Real.sqrt R₀ * Real.sqrt A := Real.sqrt_mul hR₀ A
    have h2 : Real.sqrt (2 * R₀) = Real.sqrt 2 * Real.sqrt R₀ := Real.sqrt_mul zero_le_two R₀
    have hη_div : ηStar = Real.sqrt A / Real.sqrt (2 * R₀) := Real.sqrt_div hA_pos.le _
    have hid1 : A / ηStar = Real.sqrt 2 * Real.sqrt (R₀ * A) := by
      rw [hη_div, h2, h1]; field_simp [hs2, hsR]; rw [Real.sq_sqrt hA_pos.le]
    have hid2 : ηStar * R₀ = (1 / Real.sqrt 2) * Real.sqrt (R₀ * A) := by
      rw [hη_div, h2, h1]; field_simp [hs2, hsR]; rw [Real.sq_sqrt hR_pos.le]
    have hsqrt_id : Real.sqrt 2 + 1 / Real.sqrt 2 = 3 / Real.sqrt 2 := by
      field_simp [hs2]; nlinarith [Real.sq_sqrt zero_le_two]
    calc A / (2 * metaExpertStep η₀ (iStar : ℕ)) + metaExpertStep η₀ (iStar : ℕ) * R₀
        ≤ A / ηStar + ηStar * R₀ := add_le_add hterm1 hterm2
      _ = (3 / Real.sqrt 2) * Real.sqrt (R₀ * A) := by rw [hid1, hid2, ← add_mul, hsqrt_id]
      _ ≤ (3 / Real.sqrt 2) * Real.sqrt (R₀ * A) + 3 * D := by linarith
  · have hlt : 2 * ηMax ^ 2 * R₀ < A := lt_of_not_ge hcase
    refine ⟨⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩, ?_⟩
    have hR_lt : R₀ < A / (2 * ηMax ^ 2) := (lt_div_iff₀ (by positivity)).2 (by linarith)
    have hstep1 : A / (2 * ηMax) + ηMax * R₀ ≤ A / ηMax := by
      have hm := mul_le_mul_of_nonneg_left hR_lt.le hηMax_pos.le
      have heq : ηMax * (A / (2 * ηMax ^ 2)) = A / (2 * ηMax) := by field_simp [hηMax_pos.ne']
      have hhalf : A / (2 * ηMax) + A / (2 * ηMax) = A / ηMax := by field_simp [hηMax_pos.ne']; ring
      linarith
    have hA_le : A ≤ D ^ 2 + 2 * D * (D * (H : ℝ)) := by
      dsimp only [A]; linarith [mul_le_mul_of_nonneg_left hP_le (by positivity : 0 ≤ 2 * D)]
    have hstep2 : A / ηMax ≤ 3 * D := by
      calc A / ηMax ≤ (D ^ 2 + 2 * D * (D * (H : ℝ))) / (D * (H : ℝ)) :=
            div_le_div₀ (by positivity) hA_le (mul_pos hD hH') hηMax_ge
        _ = D / (H : ℝ) + 2 * D := by field_simp [hD.ne', hH'.ne']
        _ ≤ D + 2 * D := by linarith [div_le_self hD.le hH1]
        _ = 3 * D := by ring
    exact hstep1.trans (hstep2.trans (le_add_of_nonneg_left (by positivity)))

end GridSelection

/-! ### Meta-Expert Epoch Dynamic Regret (`lem:dyn-epoch`, `app_implications.tex:167–281`) -/

section EpochRegret

lemma mem_phaseRounds_of_Ico {T k b t : ℕ} (hb : b ≤ min T (phaseStart (k + 1)))
    (ht : t ∈ Finset.Ico (phaseStart k) b) : t ∈ phaseRounds T k := by
  have ht' := Finset.mem_Ico.1 ht
  rw [phaseRounds_eq, Finset.mem_Ico]; exact ⟨ht'.1, ht'.2.trans_le hb⟩

lemma tpvrOptPPGrad_eq_on_phaseEpochRounds {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) {T k b e t : ℕ}
    (hb : b ≤ min T (phaseStart (k + 1))) {ω : Ω}
    (ht : t ∈ phaseEpochRounds (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
      Smin d (phaseStart k) (metaInitState d) b e ω) :
    tpvrOptPPGrad dom f m v β Smin y0 t ω =
      tpvrGradEst d (f t) (tpvrOptPPCenter dom f m v β Smin y0 t ω) (m t ω)
        (v t ω : EuclideanSpace ℝ (Fin d))
        (adaptiveDelta dom β (phaseLen k) (phaseBudget Smin e)) := by
  have h1 := (mem_phaseEpochRounds _ _ _ _ _ _ _ _ _).1 ht
  obtain ⟨_, hδ, _⟩ := tpvrOptPP_eq_on_phaseRounds dom f m v β Smin y0
    (mem_phaseRounds_of_Ico hb (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω ht)) ω
  rw [tpvrOptPPGrad_def, hδ, h1.2.2]

private lemma tpvrOptPPCenter_mem_X {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {β : ℝ} (hβ : 0 ≤ β) (Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrOptPPCenter dom f m v β Smin y0 t ω ∈ dom.X :=
  dom.shrunkSet_subset_X
    (by rw [tpvrOptPPDelta_def]; exact div_nonneg (adaptiveDelta_nonneg dom hβ) dom.r_pos.le)
    (by rw [tpvrOptPPDelta_def]; exact (div_le_one dom.r_pos).2 (adaptiveDelta_le_r dom β _ _))
    (tpvrOptPPCenter_mem_shrunkSet dom f m v β Smin y0 t ω)

lemma tpvrOptPPCenter_mem_epochShrunk {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) {T k b e t : ℕ}
    (hb : b ≤ min T (phaseStart (k + 1))) (ω : Ω)
    (ht : t ∈ phaseEpochRounds (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
      Smin d (phaseStart k) (metaInitState d) b e ω) :
    tpvrOptPPCenter dom f m v β Smin y0 t ω ∈
      dom.shrunkSet (adaptiveDelta dom β (phaseLen k) (phaseBudget Smin e) / dom.r) := by
  have h1 := (mem_phaseEpochRounds _ _ _ _ _ _ _ _ _).1 ht
  have hm := tpvrOptPPCenter_mem_shrunkSet dom f m v β Smin y0 t ω
  rw [tpvrOptPPDelta_def, roundPhase_eq_of_mem_phaseRounds
    (mem_phaseRounds_of_Ico hb (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω ht))] at hm
  rwa [show phaseRunEpoch (tpvrOptPPPhaseStep dom f m v β Smin y0 k) Smin d (phaseStart k)
    (metaInitState d) t ω = e from h1.2.2] at hm

private lemma norm_tpvrOptPPGrad_sub_le {Ω : Type*} {d : ℕ} [NeZero d] (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L)
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (Smin : ℝ) (hSmin : 0 < Smin) (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    ‖tpvrOptPPGrad dom (fun s ↦ (f s).fn) m v β Smin y0 t ω - m t ω‖ ≤ 2 * (d : ℝ) * L := by
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hδ0 : 0 < tpvrOptPPDelta dom (fun s ↦ (f s).fn) m v β Smin y0 t ω := by
    rw [tpvrOptPPDelta_def]
    exact adaptiveDelta_pos dom hβ (phaseLen_pos _) (phaseBudget_pos hSmin _)
  have hδr : tpvrOptPPDelta dom (fun s ↦ (f s).fn) m v β Smin y0 t ω ≤ dom.r := by
    rw [tpvrOptPPDelta_def]; exact adaptiveDelta_le_r dom β _ _
  rw [tpvrOptPPGrad_def]
  exact norm_tpvrGradEst_sub_pred_le_two_mul dom (f t) hL hδ0 hδr
    (tpvrOptPPCenter_mem_shrunkSet dom _ m v β Smin y0 t ω) (hm_bdd t ω) (by simp)

lemma phaseStepRes_tpvrOptPP_nonneg {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) {T k b : ℕ}
    (hb : b ≤ min T (phaseStart (k + 1))) (ω : Ω) {t : ℕ} (ht : t ∈ Finset.Ico (phaseStart k) b) :
    0 ≤ phaseStepRes (tpvrOptPPPhaseStep dom f m v β Smin y0 k) Smin d (phaseStart k)
      (metaInitState d) t ω := by
  rw [(tpvrOptPP_eq_on_phaseRounds dom f m v β Smin y0 (mem_phaseRounds_of_Ico hb ht) ω).2.2]
  positivity

lemma phaseStepRes_tpvrOptPP_le {Ω : Type*} {d : ℕ} [NeZero d] (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L)
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {Smin : ℝ} (hSmin : 0 < Smin) (y0 : EuclideanSpace ℝ (Fin d))
    {T k b : ℕ} (hb : b ≤ min T (phaseStart (k + 1))) (ω : Ω)
    {t : ℕ} (ht : t ∈ Finset.Ico (phaseStart k) b) :
    phaseStepRes (tpvrOptPPPhaseStep dom (fun s ↦ (f s).fn) m v β Smin y0 k) Smin d
      (phaseStart k) (metaInitState d) t ω ≤ 4 * (d : ℝ) ^ 2 * L ^ 2 := by
  rw [(tpvrOptPP_eq_on_phaseRounds dom (fun s ↦ (f s).fn) m v β Smin y0
    (mem_phaseRounds_of_Ico hb ht) ω).2.2]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_tpvrOptPPGrad_sub_le dom f hβ hm_bdd v Smin hSmin y0 t ω) 2).trans_eq (by ring)

private lemma tpvrOptPP_goodRounds_res_le {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {β Smin : ℝ} (hSmin : 0 < Smin) (y0 : EuclideanSpace ℝ (Fin d))
    {T k b e : ℕ} (hb : b ≤ min T (phaseStart (k + 1))) (ω : Ω) :
    ∑ t ∈ phaseEpochGoodRounds (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
        Smin d (phaseStart k) (metaInitState d) b e ω,
        ‖tpvrOptPPGrad dom f m v β Smin y0 t ω - m t ω‖ ^ 2 ≤
      8 * (d : ℝ) * phaseBudget Smin e := by
  have heq : ∑ t ∈ phaseEpochGoodRounds (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
        Smin d (phaseStart k) (metaInitState d) b e ω,
        ‖tpvrOptPPGrad dom f m v β Smin y0 t ω - m t ω‖ ^ 2 =
      ∑ t ∈ phaseEpochGoodRounds (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
        Smin d (phaseStart k) (metaInitState d) b e ω,
        phaseStepRes (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
          Smin d (phaseStart k) (metaInitState d) t ω :=
    Finset.sum_congr rfl fun t ht ↦
      (tpvrOptPP_eq_on_phaseRounds dom f m v β Smin y0 (mem_phaseRounds_of_Ico hb
        (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω
          (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht))) ω).2.2.symm
  rw [heq]
  exact phaseEpochGoodRounds_sum_le _ hSmin.le d (phaseStart k) (metaInitState d) b e
    fun t ht ↦ phaseStepRes_tpvrOptPP_nonneg dom f m v β Smin y0 hb ω ht

private lemma tpvrOptPP_epoch_pathLength_le {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (β Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) {T k b e : ℕ}
    (hb : b ≤ min T (phaseStart (k + 1))) (u : ℕ → EuclideanSpace ℝ (Fin d))
    (hu : ∀ t ∈ Finset.Ico (phaseStart k) b, u t ∈ dom.X) (ω : Ω) :
    finsetPathLength u (phaseEpochRounds (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
      Smin d (phaseStart k) (metaInitState d) b e ω) ≤ dom.D * (phaseLen k : ℝ) := by
  rcases lt_or_ge b (phaseStart k) with hlt | hab
  · have hemp : phaseEpochRounds (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
        Smin d (phaseStart k) (metaInitState d) b e ω = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun t ht ↦ by
        have ht' := Finset.mem_Ico.1 (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω ht); omega
    rw [hemp, finsetPathLength_empty]; exact mul_nonneg dom.D_nonneg (Nat.cast_nonneg _)
  · obtain ⟨lo, hi, hlo_a, _, hhi_b, hIco⟩ :=
      exists_Ico_eq_phaseEpochRounds (tpvrOptPPPhaseStep dom f m v β Smin y0 k)
        Smin d (phaseStart k) (metaInitState d) hab e ω
    have hlen : hi - lo ≤ phaseLen k := by
      have := phaseStart_succ k; have := min_le_right T (phaseStart (k + 1)); omega
    rw [hIco]
    exact finsetPathLength_Ico_le_diam_mul dom hlen fun t ht ↦
      hu t (Finset.mem_Ico.2 ⟨hlo_a.trans (Finset.mem_Ico.1 ht).1,
        (Finset.mem_Ico.1 ht).2.trans_le hhi_b⟩)

lemma integrable_tpvrOptPP_epochRegret {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (F : Filtration ℕ mΩ) (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (k b e : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (hu : ∀ t ∈ Finset.Ico (phaseStart k) b, u t ∈ dom.X) :
    Integrable (fun ω ↦ finsetDynamicRegret (fun t ↦ (f t).fn)
      (fun t ↦ tpvrOptPPPlay dom (fun s ↦ (f s).fn) m v β Smin y0 t ω) u
      (phaseEpochRounds (tpvrOptPPPhaseStep dom (fun s ↦ (f s).fn) m v β Smin y0 k)
        Smin d (phaseStart k) (metaInitState d) b e ω)) P := by
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  obtain ⟨h1, h2⟩ := tpvrOptPPPhaseStep_adapted F dom hf_meas hm_adapt hv_adapt β Smin y0 k
  exact integrable_sum_epoch_indicator (phaseStart k) b
    (fun ω ↦ phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)
    (fun t _ ↦ F.le t _ (measurableSet_mem_phaseEpochRounds F _ Smin d (phaseStart k)
      (metaInitState d) h1 h2 b e t))
    (fun t _ ↦ ((f t).measurable_fn.comp (meas_mono_dyn (F.le (t + 1))
      (measurable_tpvrOptPPPlay F dom hf_meas hm_adapt hv_adapt β Smin y0 t))).sub_const
      ((f t).fn (u t)))
    (B := L * dom.D) (fun t ht ω ↦ by
      have hx := tpvrOptPPPlay_mem_X dom (fun s ↦ (f s).fn) m v hβ.le Smin y0 t ω
      exact ((f t).abs_sub_le_of_mem hL hx (hu t ht)).trans
        (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D hx (hu t ht)) hL))

lemma integrable_tpvrOptPP_epochBias {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    {Smin : ℝ} (hSmin : 0 < Smin) (y0 : EuclideanSpace ℝ (Fin d)) (k b e : ℕ)
    (u' : ℕ → EuclideanSpace ℝ (Fin d)) (hu' : ∀ t ∈ Finset.Ico (phaseStart k) b, u' t ∈ dom.X) :
    Integrable (fun ω ↦ ∑ t ∈ phaseEpochRounds
      (tpvrOptPPPhaseStep dom (fun s ↦ (f s).fn) m v β Smin y0 k)
      Smin d (phaseStart k) (metaInitState d) b e ω,
      ⟪(f t).grad (tpvrOptPPCenter dom (fun s ↦ (f s).fn) m v β Smin y0 t ω) -
        tpvrOptPPGrad dom (fun s ↦ (f s).fn) m v β Smin y0 t ω,
        tpvrOptPPCenter dom (fun s ↦ (f s).fn) m v β Smin y0 t ω - u' t⟫_ℝ) P := by
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  obtain ⟨h1, h2⟩ := tpvrOptPPPhaseStep_adapted F dom hf_meas hm_adapt hv_adapt β Smin y0 k
  refine integrable_sum_epoch_indicator (phaseStart k) b
    (fun ω ↦ phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)
    (fun t _ ↦ F.le t _ (measurableSet_mem_phaseEpochRounds F _ Smin d (phaseStart k)
      (metaInitState d) h1 h2 b e t))
    (fun t _ ↦ by
      let _ : MeasurableSpace Ω := mΩ
      have hy0 := meas_mono_dyn (F.le t)
        (measurable_tpvrOptPPCenter F dom hf_meas hm_adapt hv_adapt β Smin y0 t)
      have hg0 := meas_mono_dyn (F.le (t + 1))
        (measurable_tpvrOptPPGrad F dom hf_meas hm_adapt hv_adapt β Smin y0 t)
      exact measurable_inner_of (((f t).measurable_grad.comp hy0).sub hg0) (hy0.sub_const (u' t)))
    (B := (2 * L + 2 * (d : ℝ) * L) * dom.D) (fun t ht ω ↦ ?_)
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hy_X := tpvrOptPPCenter_mem_X dom (fun s ↦ (f s).fn) m v hβ.le Smin y0 t ω
  have hnorm : ‖(f t).grad (tpvrOptPPCenter dom (fun s ↦ (f s).fn) m v β Smin y0 t ω) -
      tpvrOptPPGrad dom (fun s ↦ (f s).fn) m v β Smin y0 t ω‖ ≤ 2 * L + 2 * (d : ℝ) * L := by
    rw [show (f t).grad (tpvrOptPPCenter dom _ m v β Smin y0 t ω) -
        tpvrOptPPGrad dom _ m v β Smin y0 t ω =
      ((f t).grad (tpvrOptPPCenter dom _ m v β Smin y0 t ω) - m t ω) -
        (tpvrOptPPGrad dom _ m v β Smin y0 t ω - m t ω) by abel]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (by linarith [(f t).grad_norm_le _ hy_X, hm_bdd t ω]))
      (norm_tpvrOptPPGrad_sub_le dom f hβ hm_bdd v Smin hSmin y0 t ω))
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hnorm (dom.norm_sub_le_D hy_X (hu' t ht))
    (norm_nonneg _) (by positivity))

private lemma integrable_tpvrOptPP_triggerNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    {Smin : ℝ} (hSmin : 0 < Smin) (y0 : EuclideanSpace ℝ (Fin d)) (k b e : ℕ) :
    Integrable (fun ω ↦ ∑ t ∈ phaseEpochTrigger
      (tpvrOptPPPhaseStep dom (fun s ↦ (f s).fn) m v β Smin y0 k)
      Smin d (phaseStart k) (metaInitState d) b e ω,
      ‖tpvrOptPPGrad dom (fun s ↦ (f s).fn) m v β Smin y0 t ω - m t ω‖) P := by
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  obtain ⟨h1, h2⟩ := tpvrOptPPPhaseStep_adapted F dom hf_meas hm_adapt hv_adapt β Smin y0 k
  exact integrable_sum_epoch_indicator (phaseStart k) b
    (fun ω ↦ (phaseEpochTrigger_subset _ _ _ _ _ b e ω).trans
      (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω))
    (fun t _ ↦ F.le (t + 1) _ (measurableSet_mem_phaseEpochTrigger F _ Smin d (phaseStart k)
      (metaInitState d) h1 h2 b e t))
    (fun t _ ↦ by
      let _ : MeasurableSpace Ω := mΩ
      exact ((meas_mono_dyn (F.le (t + 1))
        (measurable_tpvrOptPPGrad F dom hf_meas hm_adapt hv_adapt β Smin y0 t)).sub
        (meas_mono_dyn (F.le t) (hm_adapt t))).norm)
    (B := 2 * (d : ℝ) * L) (fun t _ ω ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact norm_tpvrOptPPGrad_sub_le dom f hβ hm_bdd v Smin hSmin y0 t ω)

private lemma integrable_tpvrOptPP_triggerCard {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (F : Filtration ℕ mΩ) (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (Smin : ℝ) (y0 : EuclideanSpace ℝ (Fin d)) (k b e : ℕ) :
    Integrable (fun ω ↦ ((phaseEpochTrigger
      (tpvrOptPPPhaseStep dom (fun s ↦ (f s).fn) m v β Smin y0 k)
      Smin d (phaseStart k) (metaInitState d) b e ω).card : ℝ)) P := by
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  obtain ⟨h1, h2⟩ := tpvrOptPPPhaseStep_adapted F dom hf_meas hm_adapt hv_adapt β Smin y0 k
  have heq : (fun ω ↦ ((phaseEpochTrigger
      (tpvrOptPPPhaseStep dom (fun s ↦ (f s).fn) m v β Smin y0 k)
      Smin d (phaseStart k) (metaInitState d) b e ω).card : ℝ)) =
      fun ω ↦ ∑ _ ∈ phaseEpochTrigger (tpvrOptPPPhaseStep dom (fun s ↦ (f s).fn) m v β Smin y0 k)
        Smin d (phaseStart k) (metaInitState d) b e ω, (1 : ℝ) := by ext1 ω; simp
  rw [heq]
  exact integrable_sum_epoch_indicator (phaseStart k) b
    (fun ω ↦ (phaseEpochTrigger_subset _ _ _ _ _ b e ω).trans
      (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω))
    (fun t _ ↦ F.le (t + 1) _ (measurableSet_mem_phaseEpochTrigger F _ Smin d (phaseStart k)
      (metaInitState d) h1 h2 b e t))
    (fun _ _ ↦ measurable_const) (B := 1) (fun _ _ _ ↦ by norm_num)

private lemma goodRounds_meta_inner_le {Ω : Type*} {d : ℕ} [NeZero d] (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {β Smin : ℝ} (hβ : 0 < β) (hSmin : 0 < Smin) (y0 : EuclideanSpace ℝ (Fin d))
    {T k b e : ℕ} (hb : b ≤ min T (phaseStart (k + 1)))
    (u : ℕ → EuclideanSpace ℝ (Fin d))
    (hu : ∀ t ∈ Finset.Ico (phaseStart k) b, u t ∈ dom.X) (ω : Ω) :
    let step_k := tpvrOptPPPhaseStep dom f m v β Smin y0 k
    let S_e := phaseBudget Smin e
    let δ_e := adaptiveDelta dom β (phaseLen k) S_e
    let N := metaEpochNumExperts dom Smin (phaseLen k) e
    let y := tpvrOptPPCenter dom f m v β Smin y0
    let gHat := tpvrOptPPGrad dom f m v β Smin y0
    let J := phaseEpochRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω
    let J_good := phaseEpochGoodRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω
    let R_good := ∑ t ∈ J_good, ‖gHat t ω - m t ω‖ ^ 2
    let P_ep := finsetPathLength u J
    ∑ t ∈ J_good, ⟪gHat t ω, y t ω - (1 - δ_e / dom.r) • u t⟫_ℝ ≤
      4 * dom.D * Real.sqrt (8 * (d : ℝ) * S_e * Real.log N) +
        (3 / Real.sqrt 2) * Real.sqrt (R_good * (dom.D ^ 2 + 2 * dom.D * P_ep)) +
        3 * dom.D := by
  intro step_k S_e δ_e N y gHat J J_good R_good P_ep
  have hS_pos : 0 < S_e := phaseBudget_pos hSmin e
  have hN2 : 2 ≤ N := two_le_metaEpochNumExperts dom Smin (phaseLen k) e
  have hN1 : 1 ≤ N := one_le_metaEpochNumExperts dom Smin (phaseLen k) e
  have hD_pos : 0 < dom.D := dom.D_pos
  have hα0 : 0 ≤ δ_e / dom.r := div_nonneg (adaptiveDelta_nonneg dom hβ.le) dom.r_pos.le
  have hα1 : δ_e / dom.r ≤ 1 := (div_le_one dom.r_pos).2 (adaptiveDelta_le_r dom β _ _)
  rcases lt_or_ge b (phaseStart k) with hlt | hab
  · have hemp : J_good = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun t ht ↦ by
      have ht' := Finset.mem_Ico.1 ((phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)
        ((phaseEpochGoodRounds_subset _ _ _ _ _ b e ω) ht)); omega
    rw [show J_good = ∅ from hemp, Finset.sum_empty]; positivity [hD_pos]
  · obtain ⟨lo, hi, _, hlohi, _, hIco⟩ :=
      exists_Ico_eq_phaseEpochGoodRounds step_k Smin d (phaseStart k) (metaInitState d) hab e ω
    rcases hlohi.eq_or_lt with rfl | hlohi_lt
    · rw [show J_good = ∅ by dsimp only [J_good]; rw [hIco, Finset.Ico_self], Finset.sum_empty]
      positivity [hD_pos]
    · obtain ⟨iStar_raw, hiStar⟩ := best_expert_grid_algebra hD_pos hS_pos (phaseLen_pos k)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (tpvrOptPP_goodRounds_res_le dom f m v (β := β) hSmin y0 hb ω)
        (finsetPathLength_nonneg u J)
        (tpvrOptPP_epoch_pathLength_le dom f m v β Smin y0 hb u hu ω)
      let iStar : Fin N := iStar_raw.cast (metaEpochNumExperts_def dom Smin (phaseLen k) e).symm
      let rawStep := metaPhaseStep dom f m v β Smin (phaseLen k) (phaseStart k)
        (tpvrOptPPPhaseInit dom f m v β Smin y0 k)
      have hrawStep : step_k = rawStep := tpvrOptPPPhaseStep_def dom f m v β Smin y0 k
      have hrawStep' : tpvrOptPPPhaseStep dom f m v β Smin y0 k = rawStep := hrawStep
      have hIco_raw : phaseEpochGoodRounds (metaPhaseStep dom f m v β Smin (phaseLen k)
          (phaseStart k) (tpvrOptPPPhaseInit dom f m v β Smin y0 k)) Smin d
          (phaseStart k) (metaInitState d) b e ω = Finset.Ico lo hi := by
        simpa only [step_k, tpvrOptPPPhaseStep_def] using hIco
      obtain ⟨hw_eq, hyAux_eq⟩ := metaGoodPrefix_equivalence dom f m v β Smin (phaseLen k)
        (phaseStart k) b e (tpvrOptPPPhaseInit dom f m v β Smin y0 k) ω hlohi_lt hIco_raw
      let st := fun t ↦ phaseRunState rawStep Smin d (phaseStart k) (metaInitState d) t ω
      let yExp : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun s i ↦
        metaExpertCenter dom m β Smin (phaseLen k) (phaseStart k)
          (tpvrOptPPPhaseInit dom f m v β Smin y0 k) (lo + s) e (st (lo + s)) ω (i : ℕ)
      let gHatSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦ tpvrGradEst d (f (lo + s))
        (metaRoundCenter dom m β Smin (phaseLen k) (phaseStart k)
          (tpvrOptPPPhaseInit dom f m v β Smin y0 k) (lo + s) e (st (lo + s)) ω)
        (m (lo + s) ω) (v (lo + s) ω : EuclideanSpace ℝ (Fin d)) δ_e
      let yStarExp : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
        metaExpertCenter dom m β Smin (phaseLen k) (phaseStart k)
          (tpvrOptPPPhaseInit dom f m v β Smin y0 k) t e (st t) ω (iStar : ℕ)
      have hon_good : ∀ s < hi - lo,
          y (lo + s) ω = ∑ i : Fin N, (metaRoundWeights dom m β Smin (phaseLen k) (phaseStart k)
            (tpvrOptPPPhaseInit dom f m v β Smin y0 k) (lo + s) e (st (lo + s)) ω i).toReal •
            yExp s i ∧ gHat (lo + s) ω = gHatSeq s := fun s hs ↦ by
        have hmem : lo + s ∈ J_good := by
          dsimp only [J_good]; rw [hIco, Finset.mem_Ico]; omega
        have h1 := (mem_phaseEpochRounds _ _ _ _ _ _ _ _ _).1
          (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ hmem)
        obtain ⟨hy_eq, hδ_eq, _⟩ := tpvrOptPP_eq_on_phaseRounds dom f m v β Smin y0
          (mem_phaseRounds_of_Ico hb (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω
            (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ hmem))) ω
        have hstep_run : phaseRunEpoch (tpvrOptPPPhaseStep dom f m v β Smin y0 k) Smin d
            (phaseStart k) (metaInitState d) (lo + s) ω = e := h1.2.2
        have hst_run : phaseRunState (tpvrOptPPPhaseStep dom f m v β Smin y0 k) Smin d
            (phaseStart k) (metaInitState d) (lo + s) ω = st (lo + s) := by
          dsimp only [st]; rw [hrawStep']
        exact ⟨by
            dsimp only [y, yExp]
            rw [hy_eq, hstep_run, hst_run, metaRoundCenter_def],
          by
            dsimp only [gHat, gHatSeq, δ_e]
            rw [tpvrOptPPGrad_def, hy_eq, hδ_eq, hstep_run, hst_run]⟩
      have hres_seq : ∑ s ∈ Finset.range (hi - lo), ‖gHatSeq s - m (lo + s) ω‖ ^ 2 ≤
          8 * (d : ℝ) * S_e := by
        have hrew : ∑ s ∈ Finset.range (hi - lo), ‖gHatSeq s - m (lo + s) ω‖ ^ 2 = R_good := by
          dsimp only [R_good, J_good]; rw [hIco, Finset.sum_Ico_eq_sum_range]
          exact Finset.sum_congr rfl fun s hs ↦ by rw [(hon_good s (Finset.mem_range.1 hs)).2]
        rw [hrew]; exact tpvrOptPP_goodRounds_res_le dom f m v (β := β) hSmin y0 hb ω
      have hmeta := meta_optimistic_hedge_regret_le (d := d) (N := N) hD_pos hN2 hS_pos
        gHatSeq (fun s ↦ m (lo + s) ω) yExp (hi - lo)
        (fun _ _ i ↦ norm_metaExpertCenter_le_D dom m hβ.le _ _ _ _ _ _ _ (i : ℕ)) hres_seq iStar
      have htermA : ∑ t ∈ J_good, ⟪gHat t ω, y t ω - yStarExp t⟫_ℝ ≤
          4 * dom.D * Real.sqrt (8 * (d : ℝ) * S_e * Real.log N) := by
        have hrew : ∑ t ∈ J_good, ⟪gHat t ω, y t ω - yStarExp t⟫_ℝ =
            ∑ s ∈ Finset.range (hi - lo), ⟪gHatSeq s, (∑ i : Fin N, (optimisticHedgeForecaster
              (metaPrior N hN1) (fun r i' ↦ ⟪gHatSeq r, yExp r i'⟫_ℝ)
              (fun r i' ↦ ⟪m (lo + r) ω, yExp r i'⟫_ℝ)
              (metaLearnRate dom.D d N S_e) s i).toReal • yExp s i) - yExp s iStar⟫_ℝ := by
          rw [show J_good = Finset.Ico lo hi from hIco, Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsg := hon_good s (Finset.mem_range.1 hs)
          rw [hsg.2, hsg.1, ← hw_eq s (Finset.mem_range.1 hs)]
        rwa [hrew]
      let u' : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - δ_e / dom.r) • u t
      have hu'_shr : ∀ t ∈ Finset.Ico lo hi, u' t ∈ dom.shrunkSet (δ_e / dom.r) := fun t ht ↦
        dom.smul_mem_shrunkSet (hu t ((by
          rw [← hIco]; exact (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _).trans
            (phaseEpochRounds_subset_Ico _ _ _ _ _ _ _ _) :
          Finset.Ico lo hi ⊆ Finset.Ico (phaseStart k) b) ht))
      have hshr_diam : ∀ a' ∈ dom.shrunkSet (δ_e / dom.r),
          ∀ b' ∈ dom.shrunkSet (δ_e / dom.r), ‖a' - b'‖ ≤ dom.D := fun a' ha' b' hb' ↦
        dom.norm_sub_le_D (dom.shrunkSet_subset_X hα0 hα1 ha')
          (dom.shrunkSet_subset_X hα0 hα1 hb')
      have hogd := epoch_dynamic_optimistic_ico (dom.shrunkSet_nonempty (δ_e / dom.r))
        (dom.shrunkSet_isClosed (δ_e / dom.r)) (dom.shrunkSet_convex (δ_e / dom.r)) hshr_diam
        (fun t ↦ metaCurAux dom β Smin (phaseLen k) (phaseStart k)
          (tpvrOptPPPhaseInit dom f m v β Smin y0 k) t e (st t) ω (iStar : ℕ))
        yStarExp (fun t ↦ m t ω) (fun t ↦ gHat t ω) u'
        (metaExpertStep_pos (metaBaseStep_pos hD_pos hS_pos) (iStar : ℕ)) hlohi_lt.le hu'_shr
        (fun t _ ↦ by dsimp only [yStarExp]; rw [metaExpertCenter_eq_metricProj])
        (fun t ht ↦ by
          rw [hyAux_eq t ht iStar]
          have hmem : t ∈ J_good := by dsimp only [J_good]; rw [hIco]; exact ht
          have h1 := (mem_phaseEpochRounds _ _ _ _ _ _ _ _ _).1
            (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ hmem)
          obtain ⟨hyc, hδc, _⟩ := tpvrOptPP_eq_on_phaseRounds dom f m v β Smin y0
            (mem_phaseRounds_of_Ico hb (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω
              (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ hmem))) ω
          have hstep_run : phaseRunEpoch (tpvrOptPPPhaseStep dom f m v β Smin y0 k) Smin d
              (phaseStart k) (metaInitState d) t ω = e := h1.2.2
          have hst_run : phaseRunState (tpvrOptPPPhaseStep dom f m v β Smin y0 k) Smin d
              (phaseStart k) (metaInitState d) t ω = st t := by
            dsimp only [st]; rw [hrawStep']
          dsimp only [gHat, δ_e, S_e]
          rw [tpvrOptPPGrad_def, hyc, hδc, hstep_run, hst_run])
      have hinit_diam : ‖u' lo - metaCurAux dom β Smin (phaseLen k) (phaseStart k)
          (tpvrOptPPPhaseInit dom f m v β Smin y0 k) lo e (st lo) ω (iStar : ℕ)‖ ^ 2 /
          (2 * metaExpertStep (metaBaseStep dom.D d S_e) (iStar : ℕ)) ≤
          dom.D ^ 2 / (2 * metaExpertStep (metaBaseStep dom.D d S_e) (iStar : ℕ)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (hshr_diam _ (hu'_shr lo (Finset.mem_Ico.2 ⟨le_rfl, hlohi_lt⟩)) _
            (metaCurAux_mem_shrunkSet _ _ _ _ _ _ _ _ _ _ _)) 2)
          (mul_pos two_pos
            (metaExpertStep_pos (metaBaseStep_pos hD_pos hS_pos) (iStar : ℕ))).le
      have hpath_le : ∑ t ∈ Finset.Ico (lo + 1) hi, ‖u' t - u' (t - 1)‖ ≤ P_ep := by
        rw [← finsetPathLength_Ico u' lo hi, ← hIco]
        exact (finsetPathLength_smul_le hα0 hα1 u J_good).trans
          (finsetPathLength_goodRounds_le step_k Smin d (phaseStart k) (metaInitState d) b e ω u)
      let η₀ := metaBaseStep dom.D d S_e
      have hη_pos : 0 < metaExpertStep η₀ (iStar : ℕ) :=
        metaExpertStep_pos (metaBaseStep_pos (d := d) hD_pos hS_pos) (iStar : ℕ)
      have htermB_alg : dom.D ^ 2 / (2 * metaExpertStep η₀ (iStar : ℕ)) +
          metaExpertStep η₀ (iStar : ℕ) * ∑ t ∈ Finset.Ico lo hi, ‖gHat t ω - m t ω‖ ^ 2 +
          (dom.D / metaExpertStep η₀ (iStar : ℕ)) *
            ∑ t ∈ Finset.Ico (lo + 1) hi, ‖u' t - u' (t - 1)‖ ≤
          (dom.D ^ 2 + 2 * dom.D * P_ep) / (2 * metaExpertStep η₀ (iStar : ℕ)) +
            metaExpertStep η₀ (iStar : ℕ) * R_good := by
        have h1 := mul_le_mul_of_nonneg_left hpath_le (div_nonneg dom.D_nonneg hη_pos.le)
        have h2 : ∑ t ∈ Finset.Ico lo hi, ‖gHat t ω - m t ω‖ ^ 2 = R_good := by
          dsimp only [R_good, J_good]; rw [hIco]
        have halg : dom.D ^ 2 / (2 * metaExpertStep η₀ (iStar : ℕ)) +
              (dom.D / metaExpertStep η₀ (iStar : ℕ)) * P_ep =
            (dom.D ^ 2 + 2 * dom.D * P_ep) / (2 * metaExpertStep η₀ (iStar : ℕ)) := by
          field_simp [hη_pos.ne']
        rw [h2]; linarith
      have htermB : ∑ t ∈ J_good, ⟪gHat t ω, yStarExp t - u' t⟫_ℝ ≤
          (3 / Real.sqrt 2) * Real.sqrt (R_good * (dom.D ^ 2 + 2 * dom.D * P_ep)) + 3 * dom.D := by
        dsimp only [J_good]; rw [hIco]
        have hiStar' : (dom.D ^ 2 + 2 * dom.D * P_ep) / (2 * metaExpertStep η₀ (iStar : ℕ)) +
            metaExpertStep η₀ (iStar : ℕ) * R_good ≤
            (3 / Real.sqrt 2) * Real.sqrt (R_good * (dom.D ^ 2 + 2 * dom.D * P_ep)) +
              3 * dom.D := by
          simpa only [η₀, iStar, Fin.val_cast, R_good, J_good, J, step_k, gHat, P_ep] using hiStar
        dsimp only [η₀] at htermB_alg hiStar'
        exact (hogd.trans (by linarith)).trans hiStar'
      have hsplit : ∑ t ∈ J_good, ⟪gHat t ω, y t ω - u' t⟫_ℝ =
          ∑ t ∈ J_good, ⟪gHat t ω, y t ω - yStarExp t⟫_ℝ +
          ∑ t ∈ J_good, ⟪gHat t ω, yStarExp t - u' t⟫_ℝ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [← inner_add_right, sub_add_sub_cancel]
      linarith

/-- Pathwise decomposition of `TP-VR-Opt++` epoch dynamic regret over `J_{k,e}` into the
Optimistic Hedge meta-regret term, best-expert geometric-grid term, full-epoch martingale bias
sum on `J_{k,e}`, and stopping-round trigger remainder on `O_{k,e}`. -/
theorem pathwise_meta_epoch_regret_le {Ω : Type*} {d : ℕ} [NeZero d] (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L)
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {Smin : ℝ} (hSmin : 0 < Smin) (y0 : EuclideanSpace ℝ (Fin d))
    {T k b e : ℕ} (hb : b ≤ min T (phaseStart (k + 1)))
    (u : ℕ → EuclideanSpace ℝ (Fin d))
    (hu : ∀ t ∈ Finset.Ico (phaseStart k) b, u t ∈ dom.X) (ω : Ω) :
    let fFn := fun t ↦ (f t).fn
    let step_k := tpvrOptPPPhaseStep dom fFn m v β Smin y0 k
    let S_e := phaseBudget Smin e
    let δ_e := adaptiveDelta dom β (phaseLen k) S_e
    let N := metaEpochNumExperts dom Smin (phaseLen k) e
    let u'_e : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - δ_e / dom.r) • u t
    let x := tpvrOptPPPlay dom fFn m v β Smin y0
    let y := tpvrOptPPCenter dom fFn m v β Smin y0
    let gHat := tpvrOptPPGrad dom fFn m v β Smin y0
    let J := phaseEpochRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω
    let J_good := phaseEpochGoodRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω
    let O_trig := phaseEpochTrigger step_k Smin d (phaseStart k) (metaInitState d) b e ω
    let R_good := ∑ t ∈ J_good, ‖gHat t ω - m t ω‖ ^ 2
    let P_ep := finsetPathLength u J
    finsetDynamicRegret fFn (fun t ↦ x t ω) u J ≤
      (if J.Nonempty then
        4 * dom.D * Real.sqrt (8 * (d : ℝ) * S_e * Real.log N) +
          (3 / Real.sqrt 2) * Real.sqrt (R_good * (dom.D ^ 2 + 2 * dom.D * P_ep)) +
          3 * dom.D +
          (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β)
      else 0) +
      ∑ t ∈ J, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e t⟫_ℝ +
      dom.D * (∑ t ∈ O_trig, ‖gHat t ω - m t ω‖) +
      3 * L * dom.D * (O_trig.card : ℝ) := by
  intro fFn step_k S_e δ_e N u'_e x y gHat J J_good O_trig R_good P_ep
  by_cases hJne : J.Nonempty
  · simp only [hJne, ↓reduceIte]
    have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
    have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    have hδ0 : 0 ≤ δ_e := adaptiveDelta_nonneg dom hβ.le
    have hα0 : 0 ≤ δ_e / dom.r := div_nonneg hδ0 dom.r_pos.le
    have hα1 : δ_e / dom.r ≤ 1 := (div_le_one dom.r_pos).2 (adaptiveDelta_le_r dom β _ _)
    have hJ_Ico : ∀ t ∈ J, t ∈ Finset.Ico (phaseStart k) b := fun t ht ↦
      phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω ht
    have hu_J : ∀ t ∈ J, u t ∈ dom.X := fun t ht ↦ hu t (hJ_Ico t ht)
    have hu'_X_J : ∀ t ∈ J, u'_e t ∈ dom.X := fun t ht ↦
      dom.shrunkSet_subset_X hα0 hα1 (dom.smul_mem_shrunkSet (hu_J t ht))
    have hx_X : ∀ t, x t ω ∈ dom.X :=
      fun t ↦ tpvrOptPPPlay_mem_X dom fFn m v hβ.le Smin y0 t ω
    have hy_X_J : ∀ t ∈ J, y t ω ∈ dom.X :=
      fun t _ ↦ tpvrOptPPCenter_mem_X dom fFn m v hβ.le Smin y0 t ω
    have hxy_J : ∀ t ∈ J, ‖x t ω - y t ω‖ ≤ δ_e := fun t ht ↦ by
      have h1 := (mem_phaseEpochRounds _ _ _ _ _ _ _ _ _).1 ht
      obtain ⟨_, hδ_eq, _⟩ := tpvrOptPP_eq_on_phaseRounds dom fFn m v β Smin y0
        (mem_phaseRounds_of_Ico hb (hJ_Ico t ht)) ω
      have hx_eq : x t ω = y t ω + δ_e • (v t ω : EuclideanSpace ℝ (Fin d)) := by
        dsimp only [x, y]; rw [tpvrOptPPPlay_def, hδ_eq, h1.2.2]
      rw [hx_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0,
        norm_eq_of_mem_sphere, mul_one]
    have hreg_split : finsetDynamicRegret fFn (fun t ↦ x t ω) u J =
        finsetDynamicRegret fFn (fun t ↦ x t ω) u J_good +
          ∑ t ∈ O_trig, ((f t).fn (x t ω) - (f t).fn (u t)) := by
      change ∑ t ∈ J, (fFn t (x t ω) - fFn t (u t)) =
        (∑ t ∈ J_good, (fFn t (x t ω) - fFn t (u t))) +
          ∑ t ∈ O_trig, ((f t).fn (x t ω) - (f t).fn (u t))
      dsimp only [J, J_good, O_trig, fFn]
      rw [← phaseEpochGoodRounds_union_trigger step_k Smin d (phaseStart k) (metaInitState d) b e ω,
        Finset.sum_union
          (disjoint_phaseEpochGoodRounds_trigger step_k Smin d (phaseStart k) (metaInitState d)
            b e ω)]
    have htrig_loss : ∑ t ∈ O_trig, ((f t).fn (x t ω) - (f t).fn (u t)) ≤
        L * dom.D * (O_trig.card : ℝ) := by
      calc ∑ t ∈ O_trig, ((f t).fn (x t ω) - (f t).fn (u t))
          ≤ ∑ _ ∈ O_trig, (L * dom.D) := Finset.sum_le_sum fun t ht ↦ by
              have hu_t := hu_J t (phaseEpochTrigger_subset _ _ _ _ _ _ _ _ ht)
              exact ((f t).sub_le_of_mem hL (hx_X t) hu_t).trans
                (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D (hx_X t) hu_t) hL)
        _ = L * dom.D * (O_trig.card : ℝ) := by simp [mul_comm]
    have hshrunk := finsetDynamicRegret_le_shrunk dom f (x := fun t ↦ x t ω)
      (y := fun t ↦ y t ω) (u := u) (J := J_good) (α := δ_e / dom.r) (δ := δ_e) hL
      (fun t ht ↦ hu_J t (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht)) hα0 hα1
      (fun t _ ↦ hx_X t) (fun t ht ↦ hy_X_J t (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht))
      (fun t ht ↦ hxy_J t (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht))
    have hH_pos : (0 : ℝ) < phaseLen k := by exact_mod_cast phaseLen_pos k
    have hcard_good : (J_good.card : ℝ) ≤ (phaseLen k : ℝ) := by
      have hc1 : J_good.card ≤ b - phaseStart k :=
        (Finset.card_le_card ((phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _).trans
          (phaseEpochRounds_subset_Ico _ _ _ _ _ _ _ _))).trans_eq (Nat.card_Ico _ _)
      have hc2 : b - phaseStart k ≤ phaseLen k := by
        have := phaseStart_succ k; have := min_le_right T (phaseStart (k + 1)); omega
      exact_mod_cast hc1.trans hc2
    have hδ_term : (L * δ_e + L * (δ_e / dom.r) * dom.D) * (J_good.card : ℝ) ≤
        (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β) := by
      have hδH : δ_e * (J_good.card : ℝ) ≤ Real.sqrt S_e / ((d : ℝ) * β) := by
        calc δ_e * (J_good.card : ℝ) ≤ δ_e * (phaseLen k : ℝ) :=
              mul_le_mul_of_nonneg_left hcard_good hδ0
          _ ≤ (Real.sqrt S_e / ((d : ℝ) * β * (phaseLen k : ℝ))) * (phaseLen k : ℝ) :=
              mul_le_mul_of_nonneg_right (adaptiveDelta_le_sqrt_div dom β (phaseLen k) S_e)
                hH_pos.le
          _ = Real.sqrt S_e / ((d : ℝ) * β) := by field_simp [hd.ne', hβ.ne', hH_pos.ne']
      calc (L * δ_e + L * (δ_e / dom.r) * dom.D) * (J_good.card : ℝ)
          = (L + L * dom.D / dom.r) * (δ_e * (J_good.card : ℝ)) := by ring
        _ ≤ (L + L * dom.D / dom.r) * (Real.sqrt S_e / ((d : ℝ) * β)) :=
            mul_le_mul_of_nonneg_left hδH (by positivity [dom.D_nonneg, dom.r_pos])
        _ = (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β) := by ring
    have hconv : ∑ t ∈ J_good, ((f t).fn (y t ω) - (f t).fn (u'_e t)) ≤
        ∑ t ∈ J_good, ⟪gHat t ω, y t ω - u'_e t⟫_ℝ +
          ∑ t ∈ J_good, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e t⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hc := (f t).sub_le_inner_grad
        (hy_X_J t (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht))
        (hu'_X_J t (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht))
      rw [show (f t).grad (y t ω) = gHat t ω + ((f t).grad (y t ω) - gHat t ω) by abel,
        inner_add_left] at hc
      linarith
    have hmeta := goodRounds_meta_inner_le dom fFn m v hβ hSmin y0 hb u hu ω (e := e)
    have hbias_split : ∑ t ∈ J_good, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e t⟫_ℝ =
        ∑ t ∈ J, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e t⟫_ℝ +
          ∑ t ∈ O_trig, ⟪gHat t ω - (f t).grad (y t ω), y t ω - u'_e t⟫_ℝ := by
      rw [sum_goodRounds_eq_sum_rounds_sub_trigger step_k Smin d (phaseStart k) (metaInitState d)
        b e ω, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [← inner_neg_left, neg_sub]
    have htrig_inner := sum_trigger_inner_le dom f step_k Smin (phaseStart k) (metaInitState d)
      b e ω y m gHat u'_e
      (fun t ht ↦ hy_X_J t (phaseEpochTrigger_subset _ _ _ _ _ _ _ _ ht))
      (fun t _ ↦ hm_bdd t ω) (fun t ht ↦ hu'_X_J t (phaseEpochTrigger_subset _ _ _ _ _ _ _ _ ht))
    linarith
  · have hJ0 : J = ∅ := Finset.not_nonempty_iff_eq_empty.1 hJne
    have hO0 : O_trig = ∅ := Finset.subset_empty.1 (hJ0 ▸ phaseEpochTrigger_subset _ _ _ _ _ _ _ _)
    have hreg0 : finsetDynamicRegret fFn (fun t ↦ x t ω) u ∅ = 0 := Finset.sum_empty
    simp [hJ0, hO0, hreg0]

/-- **Lemma `lem:dyn-epoch` (sharp trigger-aware expectation form)**: expected dynamic regret of
`TP-VR-Opt++` on epoch `e` of phase `k` up to `b ≤ min T (phaseStart (k + 1))`. -/
theorem lem_dyn_epoch {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) {Smin : ℝ} (hSmin : 0 < Smin)
    (y0 : EuclideanSpace ℝ (Fin d)) {T k b : ℕ} (hb : b ≤ min T (phaseStart (k + 1))) (e : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin d))
    (hu : ∀ t ∈ Finset.Ico (phaseStart k) b, u t ∈ dom.X) :
    let fFn := fun t ↦ (f t).fn
    let step_k := tpvrOptPPPhaseStep dom fFn m v β Smin y0 k
    let S_e := phaseBudget Smin e
    let N := metaEpochNumExperts dom Smin (phaseLen k) e
    let x := tpvrOptPPPlay dom fFn m v β Smin y0
    let gHat := tpvrOptPPGrad dom fFn m v β Smin y0
    let J := fun ω ↦ phaseEpochRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω
    let J_good := fun ω ↦ phaseEpochGoodRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω
    let O_trig := fun ω ↦ phaseEpochTrigger step_k Smin d (phaseStart k) (metaInitState d) b e ω
    let R_good := fun ω ↦ ∑ t ∈ J_good ω, ‖gHat t ω - m t ω‖ ^ 2
    let P_ep := fun ω ↦ finsetPathLength u (J ω)
    ∫ ω, finsetDynamicRegret fFn (fun t ↦ x t ω) u (J ω) ∂P ≤
      4 * dom.D * Real.sqrt (8 * (d : ℝ) * S_e * Real.log N) +
        (3 / Real.sqrt 2) * ∫ ω, Real.sqrt (R_good ω * (dom.D ^ 2 + 2 * dom.D * P_ep ω)) ∂P +
        3 * dom.D + (dom.D / 2) * Real.sqrt S_e +
        (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β) +
        dom.D * ∫ ω, (∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖) ∂P +
        3 * L * dom.D * ∫ ω, ((O_trig ω).card : ℝ) ∂P := by
  intro fFn step_k S_e N x gHat J J_good O_trig R_good P_ep
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hv_meas : ∀ t, Measurable[mΩ] (v t) := fun t ↦ meas_mono_dyn (F.le (t + 1)) (hv_adapt t)
  let δ_e := adaptiveDelta dom β (phaseLen k) S_e
  let u'_e : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - δ_e / dom.r) • u t
  let y := tpvrOptPPCenter dom fFn m v β Smin y0
  have hδ0 : 0 < δ_e := adaptiveDelta_pos dom hβ (phaseLen_pos k) (phaseBudget_pos hSmin e)
  have hu'_X : ∀ t ∈ Finset.Ico (phaseStart k) b, u'_e t ∈ dom.X := fun t ht ↦
    dom.shrunkSet_subset_X (div_nonneg hδ0.le dom.r_pos.le)
      ((div_le_one dom.r_pos).2 (adaptiveDelta_le_r dom β _ _)) (dom.smul_mem_shrunkSet (hu t ht))
  obtain ⟨hstep1, hstep2⟩ := tpvrOptPPPhaseStep_adapted F dom hf_meas hm_adapt hv_adapt β Smin y0 k
  have hJ_meas : ∀ t ∈ Finset.Ico (phaseStart k) b, MeasurableSet[mΩ] {ω | t ∈ J ω} :=
    fun t _ ↦ F.le t _ (measurableSet_mem_phaseEpochRounds F step_k Smin
      d (phaseStart k) (metaInitState d) hstep1 hstep2 b e t)
  have hJ_good_meas : ∀ t ∈ Finset.Ico (phaseStart k) b, MeasurableSet[mΩ] {ω | t ∈ J_good ω} :=
    fun t _ ↦ F.le (t + 1) _ (measurableSet_mem_phaseEpochGoodRounds F step_k Smin
      d (phaseStart k) (metaInitState d) hstep1 hstep2 b e t)
  have hreg_int :=
    integrable_tpvrOptPP_epochRegret P F dom f hβ hm_adapt hv_adapt Smin y0 k b e u hu
  have hbias_int := integrable_tpvrOptPP_epochBias P F dom f hβ hm_adapt hm_bdd hv_adapt
    hSmin y0 k b e u'_e hu'_X
  have htrig_norm_int := integrable_tpvrOptPP_triggerNorm P F dom f hβ hm_adapt hm_bdd hv_adapt
    hSmin y0 k b e
  have htrig_card_int := integrable_tpvrOptPP_triggerCard P F dom f hm_adapt hv_adapt Smin y0 k b e
  have hR_meas : Measurable[mΩ] R_good := by
    have hrew : R_good = fun ω ↦ ∑ t ∈ Finset.Ico (phaseStart k) b,
        {ω' | t ∈ J_good ω'}.indicator (fun ω' ↦ ‖gHat t ω' - m t ω'‖ ^ 2) ω := by
      ext1 ω
      have hfilt : J_good ω = (Finset.Ico (phaseStart k) b).filter (fun t ↦ t ∈ J_good ω) := by
        ext t; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨(phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)
          (phaseEpochGoodRounds_subset _ _ _ _ _ b e ω h), h⟩, fun h ↦ h.2⟩
      dsimp only [R_good]; conv_lhs => rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; by_cases h : t ∈ J_good ω <;> simp [h]
    rw [hrew]; let _ : MeasurableSpace Ω := mΩ
    refine Finset.measurable_sum _ fun t ht ↦ Measurable.indicator ?_ (hJ_good_meas t ht)
    exact (((meas_mono_dyn (F.le (t + 1))
      (measurable_tpvrOptPPGrad F dom hf_meas hm_adapt hv_adapt β Smin y0 t)).sub
      (meas_mono_dyn (F.le t) (hm_adapt t))).norm).pow_const 2
  have hP_meas : Measurable[mΩ] P_ep := by
    let _ : MeasurableSpace Ω := mΩ
    have hrew : P_ep = fun ω ↦ ∑ t ∈ Finset.Ico (phaseStart k) b,
        if t ∈ J ω ∧ (Finset.Ico (phaseStart k) b).filter (fun s ↦ s < t ∧ s ∈ J ω) ≠ ∅ then
          ‖u t - u (t - 1)‖ else 0 := by
      ext1 ω; dsimp only [P_ep]; rw [finsetPathLength_def]
      split_ifs with hne
      · have hfilt : (J ω).erase ((J ω).min' hne) = (Finset.Ico (phaseStart k) b).filter
            (fun t ↦ t ∈ J ω ∧ (Finset.Ico (phaseStart k) b).filter
              (fun s ↦ s < t ∧ s ∈ J ω) ≠ ∅) := by
          ext t; simp only [Finset.mem_erase, Finset.mem_filter, Finset.nonempty_iff_ne_empty.symm,
            Finset.filter_nonempty_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω h2, h2,
              (J ω).min' hne, phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω ((J ω).min'_mem hne),
              lt_of_le_of_ne ((J ω).min'_le t h2) h1.symm, (J ω).min'_mem hne⟩,
            fun ⟨_, h2, s, _, hslt, hsJ⟩ ↦
              ⟨ne_of_gt (lt_of_le_of_lt ((J ω).min'_le s hsJ) hslt), h2⟩⟩
        rw [hfilt, Finset.sum_filter]
      · have h0 : ∀ t ∈ Finset.Ico (phaseStart k) b,
            ¬ (t ∈ J ω ∧ (Finset.Ico (phaseStart k) b).filter (fun s ↦ s < t ∧ s ∈ J ω) ≠ ∅) :=
          fun t _ h ↦ hne ⟨t, h.1⟩
        symm; exact Finset.sum_eq_zero fun t ht ↦ by simp only [h0 t ht, ↓reduceIte]
    rw [hrew]
    refine Finset.measurable_sum _ fun t ht ↦ Measurable.ite ?_ measurable_const measurable_const
    have heq : {ω | t ∈ J ω ∧ (Finset.Ico (phaseStart k) b).filter (fun s ↦ s < t ∧ s ∈ J ω) ≠ ∅} =
        {ω | t ∈ J ω} ∩ ⋃ s ∈ (Finset.Ico (phaseStart k) b).filter (· < t), {ω | s ∈ J ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
        Finset.nonempty_iff_ne_empty.symm, Finset.filter_nonempty_iff, Finset.mem_Ico,
        Set.mem_iUnion, Finset.mem_filter, exists_prop]
      exact ⟨fun ⟨h1, s, hs, h2, h3⟩ ↦ ⟨h1, s, ⟨hs, h2⟩, h3⟩,
        fun ⟨h1, s, ⟨hs, h2⟩, h3⟩ ↦ ⟨h1, s, hs, h2, h3⟩⟩
    rw [heq]
    exact (hJ_meas t ht).inter (Finset.measurableSet_biUnion _ fun s hs ↦
      hJ_meas s (Finset.mem_filter.1 hs).1)
  have hsqrt_int : Integrable
      (fun ω ↦ Real.sqrt (R_good ω * (dom.D ^ 2 + 2 * dom.D * P_ep ω))) P := by
    let _ : MeasurableSpace Ω := mΩ
    exact integrable_sqrt_nonneg_le
      (hR_meas.mul (measurable_const.add (measurable_const.mul hP_meas)))
      (fun ω ↦ mul_le_mul (tpvrOptPP_goodRounds_res_le dom fFn m v (β := β) hSmin y0 hb ω)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (tpvrOptPP_epoch_pathLength_le dom fFn m v β Smin y0 hb u hu ω)
          (by positivity [dom.D_nonneg])))
        (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity [dom.D_nonneg])
          (finsetPathLength_nonneg u (J ω))))
        (by positivity [phaseBudget_pos hSmin e]))
  let C_det : ℝ := 4 * dom.D * Real.sqrt (8 * (d : ℝ) * S_e * Real.log N) + 3 * dom.D +
    (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β)
  let f1 : Ω → ℝ := fun _ ↦ C_det
  let f2 : Ω → ℝ := fun ω ↦
    (3 / Real.sqrt 2) * Real.sqrt (R_good ω * (dom.D ^ 2 + 2 * dom.D * P_ep ω))
  let f3 : Ω → ℝ := fun ω ↦ ∑ t ∈ J ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - u'_e t⟫_ℝ
  let f4 : Ω → ℝ := fun ω ↦ dom.D * ∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖
  let f5 : Ω → ℝ := fun ω ↦ 3 * L * dom.D * ((O_trig ω).card : ℝ)
  have hi1 : Integrable f1 P := integrable_const C_det
  have hi2 : Integrable f2 P := hsqrt_int.const_mul (3 / Real.sqrt 2)
  have hi12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := hi1.add hi2
  have hi123 : Integrable (fun ω ↦ (f1 ω + f2 ω) + f3 ω) P := hi12.add hbias_int
  have hi4 : Integrable f4 P := htrig_norm_int.const_mul dom.D
  have hi5 : Integrable f5 P := htrig_card_int.const_mul (3 * L * dom.D)
  have hi1234 : Integrable (fun ω ↦ ((f1 ω + f2 ω) + f3 ω) + f4 ω) P := hi123.add hi4
  have hint : ∫ ω, finsetDynamicRegret fFn (fun t ↦ x t ω) u (J ω) ∂P ≤
      ∫ ω, (((f1 ω + f2 ω) + f3 ω) + f4 ω) + f5 ω ∂P :=
    integral_mono hreg_int (hi1234.add hi5) fun ω ↦ by
      have hp := pathwise_meta_epoch_regret_le dom f hβ hm_bdd v hSmin y0 hb u hu ω (e := e)
      dsimp only at hp
      have hite : (if (J ω).Nonempty then
          4 * dom.D * Real.sqrt (8 * (d : ℝ) * S_e * Real.log N) +
            (3 / Real.sqrt 2) * Real.sqrt (R_good ω * (dom.D ^ 2 + 2 * dom.D * P_ep ω)) +
            3 * dom.D + (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β) else 0) ≤
          C_det + (3 / Real.sqrt 2) * Real.sqrt (R_good ω * (dom.D ^ 2 + 2 * dom.D * P_ep ω)) := by
        split_ifs
        · dsimp only [C_det]; linarith
        · have hlog : 0 ≤ Real.log N := by
            rw [show N = metaNumExperts dom.D (phaseLen k) (metaBaseStep dom.D d S_e) from
              metaEpochNumExperts_def dom Smin (phaseLen k) e]
            exact (log_metaNumExperts_pos dom.D (phaseLen k) (metaBaseStep dom.D d S_e)).le
          have hnn_C : 0 ≤ C_det := by
            dsimp only [C_det]; positivity [dom.D_nonneg, dom.r_pos]
          have hnn_B : 0 ≤ (3 / Real.sqrt 2) *
              Real.sqrt (R_good ω * (dom.D ^ 2 + 2 * dom.D * P_ep ω)) := by positivity
          linarith
      dsimp only [f1, f2, f3, f4, f5]; linarith
  rw [integral_add hi1234 hi5, integral_add hi123 hi4, integral_add hi12 hbias_int,
    integral_add hi1 hi2] at hint
  dsimp only [f1, f2, f3, f4, f5] at hint
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hbH : b - phaseStart k ≤ phaseLen k := by
    have := phaseStart_succ k; have := min_le_right T (phaseStart (k + 1)); omega
  have hbias_eq : ∫ ω, f3 ω ∂P = ∫ ω, (∑ t ∈ J ω, ⟪(f t).grad (y t ω) -
      tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δ_e,
      y t ω - u'_e t⟫_ℝ) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun t ht ↦ ?_)
    dsimp only [gHat, y, δ_e]
    rw [tpvrOptPPGrad_eq_on_phaseEpochRounds dom fFn m v β Smin y0 hb ht]
  have hbias_le := expected_epochRounds_bias_le_sqrt F hv_meas hv_law hv_indep dom f hβ
    (phaseLen_pos k) step_k hSmin (phaseStart k) (metaInitState d) hbH e
    (fun t _ ↦ measurable_tpvrOptPPPhaseEpoch F dom hf_meas hm_adapt hv_adapt β Smin y0 k t)
    y m (fun t _ ↦ measurable_tpvrOptPPCenter F dom hf_meas hm_adapt hv_adapt β Smin y0 t)
    (fun t _ ω ht ↦ tpvrOptPPCenter_mem_epochShrunk dom fFn m v β Smin y0 hb ω ht)
    (fun t _ ↦ hm_adapt t) (fun t _ ω ↦ hm_bdd t ω) u'_e hu'_X
  dsimp only [f3] at hbias_eq; rw [hbias_eq] at hint; dsimp only [C_det] at hint; linarith

/-- **Lemma `lem:dyn-epoch` (standalone single-epoch bound)**: bounding `|O_{k,e}| ≤ 1`. -/
theorem lem_dyn_epoch_standalone {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) {Smin : ℝ} (hSmin : 0 < Smin)
    (y0 : EuclideanSpace ℝ (Fin d)) {T k b : ℕ} (hb : b ≤ min T (phaseStart (k + 1))) (e : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin d))
    (hu : ∀ t ∈ Finset.Ico (phaseStart k) b, u t ∈ dom.X) :
    let fFn := fun t ↦ (f t).fn
    let step_k := tpvrOptPPPhaseStep dom fFn m v β Smin y0 k
    let S_e := phaseBudget Smin e
    let N := metaEpochNumExperts dom Smin (phaseLen k) e
    let x := tpvrOptPPPlay dom fFn m v β Smin y0
    let gHat := tpvrOptPPGrad dom fFn m v β Smin y0
    let J := fun ω ↦ phaseEpochRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω
    let J_good := fun ω ↦ phaseEpochGoodRounds step_k Smin d (phaseStart k) (metaInitState d) b e ω
    let R_good := fun ω ↦ ∑ t ∈ J_good ω, ‖gHat t ω - m t ω‖ ^ 2
    let P_ep := fun ω ↦ finsetPathLength u (J ω)
    ∫ ω, finsetDynamicRegret fFn (fun t ↦ x t ω) u (J ω) ∂P ≤
      4 * dom.D * Real.sqrt (8 * (d : ℝ) * S_e * Real.log N) +
        (3 / Real.sqrt 2) * ∫ ω, Real.sqrt (R_good ω * (dom.D ^ 2 + 2 * dom.D * P_ep ω)) ∂P +
        3 * dom.D + (dom.D / 2) * Real.sqrt S_e +
        (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β) +
        (2 * (d : ℝ) + 3) * L * dom.D := by
  intro fFn step_k S_e N x gHat J J_good R_good P_ep
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  let O_trig := fun ω ↦ phaseEpochTrigger step_k Smin d (phaseStart k) (metaInitState d) b e ω
  have hbase := lem_dyn_epoch F hv_adapt hv_law hv_indep dom f hβ hm_adapt hm_bdd hSmin y0
    hb e u hu
  dsimp only at hbase
  have hcard_pw : ∀ ω, ((O_trig ω).card : ℝ) ≤ 1 := fun ω ↦
    by exact_mod_cast phaseEpochTrigger_card_le step_k Smin d (phaseStart k) (metaInitState d) b e ω
  have hnorm_le : ∫ ω, (∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖) ∂P ≤ 2 * (d : ℝ) * L := by
    have h1 := integral_mono (integrable_tpvrOptPP_triggerNorm P F dom f hβ hm_adapt hm_bdd
        hv_adapt hSmin y0 k b e) (integrable_const (2 * (d : ℝ) * L)) fun ω ↦
      calc ∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖
          ≤ ∑ _ ∈ O_trig ω, (2 * (d : ℝ) * L) := Finset.sum_le_sum fun t _ ↦
            norm_tpvrOptPPGrad_sub_le dom f hβ hm_bdd v Smin hSmin y0 t ω
        _ = ((O_trig ω).card : ℝ) * (2 * (d : ℝ) * L) := by simp
        _ ≤ 1 * (2 * (d : ℝ) * L) := mul_le_mul_of_nonneg_right (hcard_pw ω) (by positivity)
        _ = 2 * (d : ℝ) * L := one_mul _
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1; exact h1
  have hcard_le : ∫ ω, ((O_trig ω).card : ℝ) ∂P ≤ 1 := by
    have h1 := integral_mono (integrable_tpvrOptPP_triggerCard P F dom f hm_adapt hv_adapt Smin y0
      k b e) (integrable_const (1 : ℝ)) hcard_pw
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1; exact h1
  have hm1 := (mul_le_mul_of_nonneg_left hnorm_le dom.D_nonneg).trans_eq (by ring :
    dom.D * (2 * (d : ℝ) * L) = 2 * (d : ℝ) * L * dom.D)
  have hm2 := (mul_le_mul_of_nonneg_left hcard_le (by positivity [dom.D_nonneg] :
    0 ≤ 3 * L * dom.D)).trans_eq (mul_one _)
  linarith

end EpochRegret

end Papers.arxiv_2605_22191

end
