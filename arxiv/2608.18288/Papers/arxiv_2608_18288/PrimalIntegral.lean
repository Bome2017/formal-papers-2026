module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, and Christine Solnon, "Anytime Solver Evaluation with a Normalized Signed Primal
   Integral and Explicit Reference Policies - Extended Version", arXiv:2608.18288 (v3),
   https://arxiv.org/abs/2608.18288. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or licensors is implied. See README.md.
-/

public import Papers.arxiv_2608_18288.GapKernels
public import Papers.arxiv_2608_18288.Trajectories

/-!
# Normalized Signed Primal Integral and Alternative Scores

Formalizes the Normalized Signed Primal Integral `ascore`, the signed max-form integral
`ascoreMax`, Berthold's primal integral `bertholdScore`, the DIMACS thresholded integrals
`dimacsScore` and `dimacsScore100`, and the origin-feasible raw mean excess gap `rawMeanGap` from
Rascoussier, Billot, Fahed, and Solnon, *Anytime Solver Evaluation with a Normalized Signed Primal
Integral and Explicit Reference Policies --- Extended Version* (`arXiv:2608.18288v3`).

## Main declarations

- `Papers.arxiv_2608_18288.ascore`, `Papers.arxiv_2608_18288.ascoreMax`,
  `Papers.arxiv_2608_18288.bertholdScore`, `Papers.arxiv_2608_18288.dimacsScore`,
  `Papers.arxiv_2608_18288.dimacsScore100`, `Papers.arxiv_2608_18288.extRawGapOrZero`,
  `Papers.arxiv_2608_18288.rawMeanGap`, `Papers.arxiv_2608_18288.rawMeanGap?`: normalized
  time-integral anytime scores over `[0, tr.horizon]`.
- `ascore_eq_sum`, `ascoreMax_eq_sum`, `bertholdScore_eq_sum`, `dimacsScore_eq_sum`,
  `rawMeanGap_eq_sum`: exact finite left-sum evaluations of the integral scores.
- `ascore_mem_Ioc`, `ascoreMax_mem_Ioc`, `ascore_empty`, `ascoreMax_empty`, `bertholdScore_empty`,
  `dimacsScore_empty`, `dimacsScore_of_forall_ge`, `dimacsScore100_11_10_of_forall_ge`,
  `ascore_const`, `ascore_const_self`, `ascoreMax_const`, `ascoreMax_const_self`,
  `ascore_eq_one_iff`, `ascoreMax_eq_one_iff`: range bounds, canonical trace evaluations, DIMACS
  threshold saturation, and sharp empty-stream characterization.
- `ascore_mono_trajectory`, `ascoreMax_mono_trajectory`, `ascore_scale`, `ascoreMax_scale`,
  `ascore_nonneg_of_le`, `ascoreMax_nonneg_of_le`, `ascoreMax_eq_bertholdScore_of_le`,
  `ascore_anti_ref`, `ascore_lt_of_ref_lt`, `ascoreMax_anti_ref`, `ascoreMax_lt_of_ref_lt`:
  monotonicity in trajectories and references, positive objective scaling invariance, and
  coincidence with Berthold above the reference.
- `exists_horizon_ranking_reversal`, `ascore_eq_pos_sub_neg_area`, `ascore_neg_iff_area_lt`,
  `exists_ascore_neg_spent_mostly_above`, `exists_trajectory_horizon_lt_ascore_pos`,
  `exists_kernel_ranking_reversal`: horizon-sensitivity, signed-area decomposition, sign
  nuances, and kernel ranking non-equivalence counterexamples.
- Worked-example exact evaluations and qualitative comparisons for `workedRun1`, `workedRun2`, and
  `workedRun3` at `zRef = 10` (`ascore_workedRun1`, `ascore_workedRun2`, `ascore_workedRun3`,
  `rawMeanGap?_workedRun1`, `rawMeanGap?_workedRun2`, `rawMeanGap?_workedRun3`,
  `rawMeanGap_workedRun3`, `berthold_folds_sign_workedRun3`, etc.).

## Source correspondence

- `0-core-content.tex`, Section 2.2 (`Berthold and DIMACS`): `bertholdScore`, `dimacsScore`,
  `dimacsScore100`, `dimacsScore_empty`, `dimacsScore_of_forall_ge`,
  `dimacsScore100_11_10_of_forall_ge`.
- `0-core-content.tex`, Section 3.2 (`\label{eq:ascore}`): `ascore`, `ascore_eq_sum`,
  `ascore_mem_Ioc`, `ascore_empty`, `ascore_const`, `ascore_const_self`, `ascore_eq_one_iff`,
  `ascore_mono_trajectory`, `ascore_scale`, `exists_horizon_ranking_reversal`,
  `ascore_eq_pos_sub_neg_area`, `ascore_neg_iff_area_lt`,
  `exists_ascore_neg_spent_mostly_above`, `exists_trajectory_horizon_lt_ascore_pos`.
- `0-core-content.tex`, Section 3.3 and `1-appendices.tex`, Appendix A.1 (`\label{app:maxform}`):
  `ascoreMax`, `ascoreMax_eq_sum`, `ascoreMax_mem_Ioc`, `ascoreMax_eq_bertholdScore_of_le`,
  `exists_kernel_ranking_reversal`.
- `1-appendices.tex`, Appendix A.2 (eq. (33)): `ascore_eq_sum`, `ascoreMax_eq_sum`,
  `bertholdScore_eq_sum`, `dimacsScore_eq_sum`.
- `0-core-content.tex`, Section 3.4 (`\label{subsec:worked-example}`, `\label{tab:pi-example}`):
  `extRawGapOrZero`, `rawMeanGap`, `rawMeanGap?`, `rawMeanGap_eq_sum`, and all
  `workedRun1`/`workedRun2`/`workedRun3` evaluations and comparisons.
-/

public section

namespace Papers.arxiv_2608_18288

/-! ### Section 1: Integral Score Definitions -/

/-- Normalized Signed Primal Integral `ascore` of an incumbent trace `tr` against a positive
reference `zRef`: the horizon-normalized time integral of `extSqueezedGap (tr.trajectory t) zRef`
over `[0, tr.horizon]`. -/
noncomputable def ascore (tr : IncumbentTrace) (zRef : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tr.horizon, extSqueezedGap (tr.trajectory t) zRef) / tr.horizon

theorem ascore_def (tr : IncumbentTrace) (zRef : ℝ) :
    ascore tr zRef =
      (∫ t in (0 : ℝ)..tr.horizon, extSqueezedGap (tr.trajectory t) zRef) / tr.horizon := by
  rfl

/-- Normalized signed max-form primal integral `ascoreMax` of an incumbent trace `tr` against
`zRef`: the horizon-normalized time integral of `extSignedMaxGap (tr.trajectory t) zRef` over
`[0, tr.horizon]`. -/
noncomputable def ascoreMax (tr : IncumbentTrace) (zRef : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tr.horizon, extSignedMaxGap (tr.trajectory t) zRef) / tr.horizon

theorem ascoreMax_def (tr : IncumbentTrace) (zRef : ℝ) :
    ascoreMax tr zRef =
      (∫ t in (0 : ℝ)..tr.horizon, extSignedMaxGap (tr.trajectory t) zRef) / tr.horizon := by
  rfl

/-- Berthold's normalized primal integral of an incumbent trace `tr` against `zRef`: the
horizon-normalized time integral of `extBertholdGap (tr.trajectory t) zRef` over
`[0, tr.horizon]`. -/
noncomputable def bertholdScore (tr : IncumbentTrace) (zRef : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tr.horizon, extBertholdGap (tr.trajectory t) zRef) / tr.horizon

theorem bertholdScore_def (tr : IncumbentTrace) (zRef : ℝ) :
    bertholdScore tr zRef =
      (∫ t in (0 : ℝ)..tr.horizon, extBertholdGap (tr.trajectory t) zRef) / tr.horizon := by
  rfl

/-- DIMACS thresholded primal integral (unitless scale) with acceptance multiplier `θ`: the
horizon-normalized time integral of `extDimacsGap θ (tr.trajectory t) zRef` over
`[0, tr.horizon]`. -/
noncomputable def dimacsScore (θ : ℝ) (tr : IncumbentTrace) (zRef : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tr.horizon, extDimacsGap θ (tr.trajectory t) zRef) / tr.horizon

theorem dimacsScore_def (θ : ℝ) (tr : IncumbentTrace) (zRef : ℝ) :
    dimacsScore θ tr zRef =
      (∫ t in (0 : ℝ)..tr.horizon, extDimacsGap θ (tr.trajectory t) zRef) / tr.horizon := by
  rfl

/-- Conventional percentage-scaled (`× 100`) DIMACS primal integral score. -/
noncomputable def dimacsScore100 (θ : ℝ) (tr : IncumbentTrace) (zRef : ℝ) : ℝ :=
  100 * dimacsScore θ tr zRef

theorem dimacsScore100_def (θ : ℝ) (tr : IncumbentTrace) (zRef : ℝ) :
    dimacsScore100 θ tr zRef = 100 * dimacsScore θ tr zRef := by
  rfl

/-- Extended raw excess gap returning `0` at the pre-incumbent sentinel `⊤` and
`rawExcessGap x zRef` on finite incumbents `(x : ℝ)`. Intended for traces that are already feasible
at `t = 0` (`tr.trajectory 0 ≠ ⊤`), where `⊤` is never attained on `[0, tr.horizon]`. -/
noncomputable def extRawGapOrZero (z : WithTop ℝ) (zRef : ℝ) : ℝ :=
  match z with
  | ⊤ => 0
  | (x : ℝ) => rawExcessGap x zRef

theorem extRawGapOrZero_def (z : WithTop ℝ) (zRef : ℝ) :
    extRawGapOrZero z zRef = match z with | ⊤ => 0 | (x : ℝ) => rawExcessGap x zRef := by
  rfl

@[simp, grind =]
theorem extRawGapOrZero_top (zRef : ℝ) : extRawGapOrZero ⊤ zRef = 0 := by rfl

@[simp, grind =]
theorem extRawGapOrZero_coe (x zRef : ℝ) :
    extRawGapOrZero (x : WithTop ℝ) zRef = rawExcessGap x zRef := by rfl

/-- Horizon-normalized mean raw excess gap of a trace `tr` relative to `zRef`. Only meaningful
when `tr` is feasible from `t = 0` (`tr.trajectory 0 ≠ ⊤`), so `tr.trajectory t` is finite
everywhere on `[0, tr.horizon]` and the sentinel value at `⊤` does not contribute. -/
noncomputable def rawMeanGap (tr : IncumbentTrace) (zRef : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tr.horizon, extRawGapOrZero (tr.trajectory t) zRef) / tr.horizon

theorem rawMeanGap_def (tr : IncumbentTrace) (zRef : ℝ) :
    rawMeanGap tr zRef =
      (∫ t in (0 : ℝ)..tr.horizon, extRawGapOrZero (tr.trajectory t) zRef) / tr.horizon := by
  rfl

/-- If `tr` is already feasible at `t = 0` (`tr.trajectory 0 ≠ ⊤`), then `tr.trajectory t` is
finite for every `t ≥ 0` (in particular on `[0, tr.horizon]`). -/
theorem trajectory_ne_top_of_nonneg (tr : IncumbentTrace) (h0 : tr.trajectory 0 ≠ ⊤)
    {t : ℝ} (ht : 0 ≤ t) : tr.trajectory t ≠ ⊤ := by
  intro htop
  have hle : tr.trajectory t ≤ tr.trajectory 0 := tr.trajectory_antitone ht
  rw [htop] at hle
  exact h0 (top_le_iff.mp hle)

/-- When `tr` is feasible from `t = 0` (`tr.trajectory 0 ≠ ⊤`), `rawMeanGap tr zRef` is independent
of the sentinel value assigned at `⊤`. -/
theorem rawMeanGap_eq_integral_of_trajectory_zero_ne_top (tr : IncumbentTrace) (zRef c : ℝ)
    (h0 : tr.trajectory 0 ≠ ⊤) :
    rawMeanGap tr zRef =
      (∫ t in (0 : ℝ)..tr.horizon,
        (match tr.trajectory t with | ⊤ => c | (x : ℝ) => rawExcessGap x zRef)) / tr.horizon := by
  rw [rawMeanGap_def]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le tr.horizon_pos.le fun t ht ↦ ?_
  have hne := trajectory_ne_top_of_nonneg tr h0 ht.1.le
  cases hval : tr.trajectory t with
  | top => exact absurd hval hne
  | coe x => simp [extRawGapOrZero_coe]

/-- Optional whole-run mean raw excess gap `rawMeanGap? tr zRef : Option ℝ`: returns `none` when
`tr` has no valid incumbent at `t = 0` (`tr.trajectory 0 = ⊤`, where the raw gap has no finite
whole-run average) and `some (rawMeanGap tr zRef)` when `tr.trajectory 0 ≠ ⊤`. -/
noncomputable def rawMeanGap? (tr : IncumbentTrace) (zRef : ℝ) : Option ℝ :=
  match tr.trajectory 0 with
  | ⊤ => none
  | (_ : ℝ) => some (rawMeanGap tr zRef)

theorem rawMeanGap?_def (tr : IncumbentTrace) (zRef : ℝ) :
    rawMeanGap? tr zRef =
      match tr.trajectory 0 with
      | ⊤ => none
      | (_ : ℝ) => some (rawMeanGap tr zRef) := by
  rfl

/-! ### Section 2: Exact Finite-Sum Evaluations -/

/-- Exact finite-sum evaluation of `ascore tr zRef` over the `m + 1` breakpoint cells
`[tr.timeAt i, tr.timeAt (i + 1))`. -/
theorem ascore_eq_sum (tr : IncumbentTrace) (zRef : ℝ) :
    ascore tr zRef =
      (∑ i ∈ Finset.range (tr.events.length + 1),
        extSqueezedGap (tr.stateAt i) zRef * (tr.timeAt (i + 1) - tr.timeAt i)) /
          tr.horizon := by
  rw [ascore_def, tr.integral_comp_trajectory (fun z ↦ extSqueezedGap z zRef)]

/-- Exact finite-sum evaluation of `ascoreMax tr zRef` over the `m + 1` breakpoint cells. -/
theorem ascoreMax_eq_sum (tr : IncumbentTrace) (zRef : ℝ) :
    ascoreMax tr zRef =
      (∑ i ∈ Finset.range (tr.events.length + 1),
        extSignedMaxGap (tr.stateAt i) zRef * (tr.timeAt (i + 1) - tr.timeAt i)) /
          tr.horizon := by
  rw [ascoreMax_def, tr.integral_comp_trajectory (fun z ↦ extSignedMaxGap z zRef)]

/-- Exact finite-sum evaluation of `bertholdScore tr zRef` over the `m + 1` breakpoint cells. -/
theorem bertholdScore_eq_sum (tr : IncumbentTrace) (zRef : ℝ) :
    bertholdScore tr zRef =
      (∑ i ∈ Finset.range (tr.events.length + 1),
        extBertholdGap (tr.stateAt i) zRef * (tr.timeAt (i + 1) - tr.timeAt i)) /
          tr.horizon := by
  rw [bertholdScore_def, tr.integral_comp_trajectory (fun z ↦ extBertholdGap z zRef)]

/-- Exact finite-sum evaluation of `dimacsScore θ tr zRef` over the `m + 1` breakpoint cells. -/
theorem dimacsScore_eq_sum (θ : ℝ) (tr : IncumbentTrace) (zRef : ℝ) :
    dimacsScore θ tr zRef =
      (∑ i ∈ Finset.range (tr.events.length + 1),
        extDimacsGap θ (tr.stateAt i) zRef * (tr.timeAt (i + 1) - tr.timeAt i)) /
          tr.horizon := by
  rw [dimacsScore_def, tr.integral_comp_trajectory (fun z ↦ extDimacsGap θ z zRef)]

/-- Exact finite-sum evaluation of `rawMeanGap tr zRef` when `tr` is feasible from `t = 0`
(`tr.trajectory 0 ≠ ⊤`): the pre-incumbent interval `[t₀, t₁)` has zero width, so every summand
evaluates `rawExcessGap` on a finite retained incumbent objective. -/
theorem rawMeanGap_eq_sum (tr : IncumbentTrace) (zRef : ℝ) (h0 : tr.trajectory 0 ≠ ⊤) :
    rawMeanGap tr zRef =
      (∑ i : Fin tr.events.length,
        rawExcessGap tr.events[i].obj zRef *
          (tr.timeAt (i.1 + 2) - tr.timeAt (i.1 + 1))) / tr.horizon := by
  have hnot : ¬ ∀ e ∈ tr.events, (0 : ℝ) < e.time := by
    intro hall
    exact h0 ((tr.trajectory_eq_top_iff 0).mpr hall)
  have hex : ∃ e ∈ tr.events, e.time ≤ 0 := by
    by_contra hnone
    apply hnot
    intro e he
    by_contra hle
    exact hnone ⟨e, he, le_of_not_gt hle⟩
  obtain ⟨e, he, he_le⟩ := hex
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hlen : 0 < tr.events.length := Nat.zero_lt_of_lt hk
  have ht0_le : tr.events[0].time ≤ tr.events[k].time := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp tr.times_mono 0 k hlen hk hkpos
  have ht0_eq : tr.events[0].time = 0 :=
    le_antisymm (ht0_le.trans he_le) (tr.times_nonneg _ (List.getElem_mem hlen))
  have ht1 : tr.timeAt 1 = 0 := by
    rw [tr.timeAt_succ_of_lt hlen, ht0_eq]
  rw [rawMeanGap_def, tr.integral_comp_trajectory (fun z ↦ extRawGapOrZero z zRef),
    Finset.sum_range_succ']
  have hzero : extRawGapOrZero (tr.stateAt 0) zRef * (tr.timeAt 1 - tr.timeAt 0) = 0 := by
    rw [ht1, tr.timeAt_zero, sub_self, mul_zero]
  rw [hzero, add_zero, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tr.stateAt_succ_of_lt i.isLt, extRawGapOrZero_coe, Nat.add_assoc]
  rfl

/-! ### Section 3: Bounds, Boundary Cases, Monotonicity, and Invariance -/

private lemma score_integral_le_of_le (tr : IncumbentTrace) (φ : WithTop ℝ → ℝ) (C : ℝ)
    (h : ∀ t ∈ Set.Icc 0 tr.horizon, φ (tr.trajectory t) ≤ C) :
    (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t)) / tr.horizon ≤ C := by
  have hInt :
      (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t)) ≤ ∫ _ in (0 : ℝ)..tr.horizon, C :=
    intervalIntegral.integral_mono_on tr.horizon_pos.le
      (tr.intervalIntegrable_comp_horizon φ) intervalIntegrable_const h
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hInt
  exact (div_le_iff₀ tr.horizon_pos).mpr (by simpa [mul_comm] using hInt)

private lemma le_score_integral_of_le (tr : IncumbentTrace) (φ : WithTop ℝ → ℝ) (L : ℝ)
    (h : ∀ t ∈ Set.Icc 0 tr.horizon, L ≤ φ (tr.trajectory t)) :
    L ≤ (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t)) / tr.horizon := by
  have hInt :
      (∫ _ in (0 : ℝ)..tr.horizon, L) ≤ ∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t) :=
    intervalIntegral.integral_mono_on tr.horizon_pos.le
      intervalIntegrable_const (tr.intervalIntegrable_comp_horizon φ) h
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hInt
  exact (le_div_iff₀ tr.horizon_pos).mpr (by simpa [mul_comm] using hInt)

private lemma score_empty_eq (Γ : ℝ) (hΓ : 0 < Γ) (φ : WithTop ℝ → ℝ) :
    (∫ t in (0 : ℝ)..(IncumbentTrace.empty Γ hΓ).horizon,
      φ ((IncumbentTrace.empty Γ hΓ).trajectory t)) / (IncumbentTrace.empty Γ hΓ).horizon =
      φ ⊤ := by
  rw [IncumbentTrace.empty_horizon]
  simp only [IncumbentTrace.trajectory_empty, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  rw [mul_comm]
  exact mul_div_cancel_right₀ _ hΓ.ne'

private lemma score_const_eq (Γ : ℝ) (hΓ : 0 < Γ) (z₀ : ℝ) (hz₀ : 0 < z₀)
    (φ : WithTop ℝ → ℝ) :
    (∫ t in (0 : ℝ)..(IncumbentTrace.const Γ hΓ z₀ hz₀).horizon,
      φ ((IncumbentTrace.const Γ hΓ z₀ hz₀).trajectory t)) /
        (IncumbentTrace.const Γ hΓ z₀ hz₀).horizon =
      φ (z₀ : WithTop ℝ) := by
  rw [IncumbentTrace.const_horizon]
  have hcongr :
      (∫ t in (0 : ℝ)..Γ, φ ((IncumbentTrace.const Γ hΓ z₀ hz₀).trajectory t)) =
        ∫ _ in (0 : ℝ)..Γ, φ (z₀ : WithTop ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le hΓ.le fun t ht ↦ by
      simp [IncumbentTrace.trajectory_const, ht.1.le]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  exact mul_div_cancel_right₀ _ hΓ.ne'

private lemma score_delayed_eq (Γ t₁ z₁ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁Γ : t₁ ≤ Γ)
    (hz₁ : 0 < z₁) (φ : WithTop ℝ → ℝ) :
    (∫ t in (0 : ℝ)..(IncumbentTrace.delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁).horizon,
      φ ((IncumbentTrace.delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁).trajectory t)) /
        (IncumbentTrace.delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁).horizon =
      (φ ⊤ * t₁ + φ (z₁ : WithTop ℝ) * (Γ - t₁)) / Γ := by
  let tr := IncumbentTrace.delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁
  rw [tr.integral_comp_trajectory φ]
  have hlen : tr.events.length = 1 := by simp [tr, IncumbentTrace.delayed_events]
  rw [IncumbentTrace.delayed_horizon, hlen]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    IncumbentTrace.stateAt_def, IncumbentTrace.timeAt_def, IncumbentTrace.delayed_events,
    IncumbentTrace.delayed_horizon, tr]
  norm_num

private lemma score_twoStep_eq (Γ t₁ z₁ t₂ z₂ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ Γ) (hz₂ : 0 < z₂) (hz₁₂ : z₂ < z₁) (φ : WithTop ℝ → ℝ) :
    (∫ t in (0 : ℝ)..(IncumbentTrace.twoStep Γ t₁ z₁ t₂ z₂ hΓ ht₁ ht₁₂ ht₂ hz₂ hz₁₂).horizon,
      φ ((IncumbentTrace.twoStep Γ t₁ z₁ t₂ z₂ hΓ ht₁ ht₁₂ ht₂ hz₂ hz₁₂).trajectory t)) /
        (IncumbentTrace.twoStep Γ t₁ z₁ t₂ z₂ hΓ ht₁ ht₁₂ ht₂ hz₂ hz₁₂).horizon =
      (φ ⊤ * t₁ + φ (z₁ : WithTop ℝ) * (t₂ - t₁) + φ (z₂ : WithTop ℝ) * (Γ - t₂)) / Γ := by
  let tr := IncumbentTrace.twoStep Γ t₁ z₁ t₂ z₂ hΓ ht₁ ht₁₂ ht₂ hz₂ hz₁₂
  rw [tr.integral_comp_trajectory φ]
  have hlen : tr.events.length = 2 := by simp [tr, IncumbentTrace.twoStep_events]
  rw [IncumbentTrace.twoStep_horizon, hlen]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    IncumbentTrace.stateAt_def, IncumbentTrace.timeAt_def, IncumbentTrace.twoStep_events,
    IncumbentTrace.twoStep_horizon, tr]
  norm_num

private lemma score_eq_one_iff_of_kernel (tr : IncumbentTrace) (φ : WithTop ℝ → ℝ)
    (htop : φ ⊤ = 1) (hle1 : ∀ z, ((0 : ℝ) : WithTop ℝ) < z → φ z ≤ 1)
    (hlt1 : ∀ x : ℝ, 0 < x → φ (x : WithTop ℝ) < 1)
    (hmono : ∀ z₁ z₂, ((0 : ℝ) : WithTop ℝ) < z₁ → z₁ ≤ z₂ → φ z₁ ≤ φ z₂) :
    (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t)) / tr.horizon = 1 ↔
      ∀ e ∈ tr.events, e.time = tr.horizon := by
  constructor
  · intro hscore e he
    refine le_antisymm (tr.times_le_horizon e he) ?_
    by_contra hlt_horizon
    have he_lt : e.time < tr.horizon := lt_of_not_ge hlt_horizon
    have h0e : 0 ≤ e.time := tr.times_nonneg e he
    have hsplit :
        (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t)) =
          (∫ t in (0 : ℝ)..e.time, φ (tr.trajectory t)) +
            (∫ t in e.time..tr.horizon, φ (tr.trajectory t)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (tr.intervalIntegrable_comp φ le_rfl h0e (tr.times_le_horizon e he))
        (tr.intervalIntegrable_comp φ h0e (tr.times_le_horizon e he) le_rfl)).symm
    have h1 : (∫ t in (0 : ℝ)..e.time, φ (tr.trajectory t)) ≤ ∫ _ in (0 : ℝ)..e.time, (1 : ℝ) :=
      intervalIntegral.integral_mono_on h0e
        (tr.intervalIntegrable_comp φ le_rfl h0e (tr.times_le_horizon e he))
        intervalIntegrable_const fun t _ ↦ hle1 _ (tr.trajectory_pos t)
    have h2 :
        (∫ t in e.time..tr.horizon, φ (tr.trajectory t)) ≤
          ∫ _ in e.time..tr.horizon, φ (e.obj : WithTop ℝ) :=
      intervalIntegral.integral_mono_on (tr.times_le_horizon e he)
        (tr.intervalIntegrable_comp φ h0e (tr.times_le_horizon e he) le_rfl)
        intervalIntegrable_const fun t ht ↦
          hmono _ _ (tr.trajectory_pos t) (tr.trajectory_le_of_mem he ht.1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have hgap : φ (e.obj : WithTop ℝ) < 1 := hlt1 e.obj (tr.objs_pos e he)
    have hmul : (tr.horizon - e.time) * φ (e.obj : WithTop ℝ) < (tr.horizon - e.time) * 1 :=
      mul_lt_mul_of_pos_left hgap (sub_pos.mpr he_lt)
    have hsum_lt : (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t)) < tr.horizon := by
      linarith
    have hEq : (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t)) = tr.horizon :=
      (div_eq_one_iff_eq tr.horizon_pos.ne').mp hscore
    linarith
  · intro hall
    have hcongr :
        (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t)) = ∫ _ in (0 : ℝ)..tr.horizon, (1 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le tr.horizon_pos.le fun t ht ↦ by
        have htop_t : tr.trajectory t = ⊤ :=
          (tr.trajectory_eq_top_iff t).mpr fun e he ↦ by
            rw [hall e he]
            exact ht.2
        rw [htop_t, htop]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      div_self tr.horizon_pos.ne']

private lemma score_mono_trajectory_of_kernel {tr₁ tr₂ : IncumbentTrace} (φ : WithTop ℝ → ℝ)
    (hΓ : tr₁.horizon = tr₂.horizon)
    (hmono : ∀ z₁ z₂, ((0 : ℝ) : WithTop ℝ) < z₁ → z₁ ≤ z₂ → φ z₁ ≤ φ z₂)
    (hdom : ∀ t ∈ Set.Icc 0 tr₁.horizon, tr₁.trajectory t ≤ tr₂.trajectory t) :
    (∫ t in (0 : ℝ)..tr₁.horizon, φ (tr₁.trajectory t)) / tr₁.horizon ≤
      (∫ t in (0 : ℝ)..tr₂.horizon, φ (tr₂.trajectory t)) / tr₂.horizon := by
  have hInt :
      (∫ t in (0 : ℝ)..tr₁.horizon, φ (tr₁.trajectory t)) ≤
        ∫ t in (0 : ℝ)..tr₁.horizon, φ (tr₂.trajectory t) := by
    refine intervalIntegral.integral_mono_on tr₁.horizon_pos.le
      (tr₁.intervalIntegrable_comp_horizon φ) ?_ fun t ht ↦
        hmono _ _ (tr₁.trajectory_pos t) (hdom t ht)
    rw [hΓ]
    exact tr₂.intervalIntegrable_comp_horizon φ
  rw [← hΓ]
  exact div_le_div_of_nonneg_right hInt tr₁.horizon_pos.le

private lemma extSignedMaxGap_scale {c : ℝ} (hc : 0 < c) (z : WithTop ℝ) (zRef : ℝ) :
    extSignedMaxGap (WithTop.map (fun x ↦ c * x) z) (c * zRef) = extSignedMaxGap z zRef := by
  cases z with
  | top => simp
  | coe x =>
    change extSignedMaxGap ((c * x : ℝ) : WithTop ℝ) (c * zRef) = signedMaxGap x zRef
    rw [extSignedMaxGap_coe, signedMaxGap_mul_left hc]

private lemma score_lt_of_ref_lt_of_kernel (tr : IncumbentTrace) (φ : WithTop ℝ → ℝ → ℝ)
    {r₁ r₂ : ℝ} (hanti : ∀ z : WithTop ℝ, ((0 : ℝ) : WithTop ℝ) < z → φ z r₂ ≤ φ z r₁)
    (hstrict : ∀ x : ℝ, 0 < x → φ (x : WithTop ℝ) r₂ < φ (x : WithTop ℝ) r₁)
    (hne : ∃ e ∈ tr.events, e.time < tr.horizon) :
    (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t) r₂) / tr.horizon <
      (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t) r₁) / tr.horizon := by
  obtain ⟨e, he, he_lt⟩ := hne
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hlen : 0 < tr.events.length := Nat.zero_lt_of_lt hk
  have ht0_le : tr.events[0].time ≤ tr.events[k].time := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp tr.times_mono 0 k hlen hk hkpos
  have hwidth_sum :
      (∑ j ∈ Finset.range tr.events.length, (tr.timeAt (j + 2) - tr.timeAt (j + 1))) =
        tr.horizon - tr.events[0].time := by
    have htele := Finset.sum_range_sub (fun j ↦ tr.timeAt (j + 1)) tr.events.length
    rw [tr.timeAt_length_add_one, tr.timeAt_succ_of_lt hlen] at htele
    exact htele
  have hex_pos :
      ∃ j ∈ Finset.range tr.events.length, 0 < tr.timeAt (j + 2) - tr.timeAt (j + 1) := by
    by_contra hnone
    have hle0 :
        (∑ j ∈ Finset.range tr.events.length, (tr.timeAt (j + 2) - tr.timeAt (j + 1))) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ by
        by_contra hpos
        exact hnone ⟨j, hj, lt_of_not_ge hpos⟩
    linarith
  obtain ⟨j, hj_mem, hj_pos⟩ := hex_pos
  have hj : j < tr.events.length := Finset.mem_range.mp hj_mem
  rw [tr.integral_comp_trajectory (fun z ↦ φ z r₂),
    tr.integral_comp_trajectory (fun z ↦ φ z r₁)]
  refine div_lt_div_of_pos_right ?_ tr.horizon_pos
  refine Finset.sum_lt_sum ?_ ⟨j + 1, Finset.mem_range.mpr (Nat.add_lt_add_right hj 1), ?_⟩
  · intro i _
    exact mul_le_mul_of_nonneg_right (hanti _ (tr.stateAt_pos i))
      (sub_nonneg.mpr (tr.timeAt_mono (Nat.le_succ i)))
  · rw [tr.stateAt_succ_of_lt hj]
    exact mul_lt_mul_of_pos_right (hstrict _ (tr.objs_pos _ (List.getElem_mem hj))) hj_pos

/-- Upper bound `ascore tr zRef ≤ 1` for every positive reference `zRef`. -/
theorem ascore_le_one (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef) :
    ascore tr zRef ≤ 1 := by
  rw [ascore_def]
  exact score_integral_le_of_le tr (fun z ↦ extSqueezedGap z zRef) 1 fun t _ ↦
    extSqueezedGap_le_one (tr.trajectory_pos t) hRef

/-- Strict lower bound `-1 < ascore tr zRef` for every positive reference `zRef`, proved from the
existence of a uniform strictly positive lower bound on `tr.trajectory`. -/
theorem neg_one_lt_ascore (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef) :
    -1 < ascore tr zRef := by
  obtain ⟨zMin, hzMin, hle⟩ := tr.exists_pos_lower_bound
  rw [ascore_def]
  refine lt_of_lt_of_le (squeezedGap_mem_Ioo hzMin hRef).1 ?_
  exact le_score_integral_of_le tr (fun z ↦ extSqueezedGap z zRef) (squeezedGap zMin zRef)
    fun t _ ↦ extSqueezedGap_mono_left hRef (WithTop.coe_lt_coe.mpr hzMin) (hle t)

/-- Range of `ascore`: `ascore tr zRef ∈ Set.Ioc (-1) 1` for every positive reference `zRef`. -/
theorem ascore_mem_Ioc (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef) :
    ascore tr zRef ∈ Set.Ioc (-1) 1 :=
  ⟨neg_one_lt_ascore tr hRef, ascore_le_one tr hRef⟩

/-- Upper bound `ascoreMax tr zRef ≤ 1` for every positive reference `zRef`. -/
theorem ascoreMax_le_one (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef) :
    ascoreMax tr zRef ≤ 1 := by
  rw [ascoreMax_def]
  exact score_integral_le_of_le tr (fun z ↦ extSignedMaxGap z zRef) 1 fun t _ ↦
    (extSignedMaxGap_mem_Ioc (tr.trajectory_pos t) hRef).2

/-- Strict lower bound `-1 < ascoreMax tr zRef` for every positive reference `zRef`. -/
theorem neg_one_lt_ascoreMax (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef) :
    -1 < ascoreMax tr zRef := by
  obtain ⟨zMin, hzMin, hle⟩ := tr.exists_pos_lower_bound
  rw [ascoreMax_def]
  have hlt : -1 < signedMaxGap zMin zRef := by
    simpa [extSignedMaxGap_coe] using
      (extSignedMaxGap_mem_Ioc (WithTop.coe_lt_coe.mpr hzMin) hRef).1
  refine lt_of_lt_of_le hlt ?_
  exact le_score_integral_of_le tr (fun z ↦ extSignedMaxGap z zRef) (signedMaxGap zMin zRef)
    fun t _ ↦ extSignedMaxGap_mono_left hRef (WithTop.coe_lt_coe.mpr hzMin) (hle t)

/-- Range of `ascoreMax`: `ascoreMax tr zRef ∈ Set.Ioc (-1) 1` for every positive reference
`zRef`. -/
theorem ascoreMax_mem_Ioc (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef) :
    ascoreMax tr zRef ∈ Set.Ioc (-1) 1 :=
  ⟨neg_one_lt_ascoreMax tr hRef, ascoreMax_le_one tr hRef⟩

@[simp, grind =]
theorem ascore_empty (Γ : ℝ) (hΓ : 0 < Γ) (zRef : ℝ) :
    ascore (IncumbentTrace.empty Γ hΓ) zRef = 1 := by
  rw [ascore_def, score_empty_eq Γ hΓ (fun z ↦ extSqueezedGap z zRef), extSqueezedGap_top]

@[simp, grind =]
theorem ascoreMax_empty (Γ : ℝ) (hΓ : 0 < Γ) (zRef : ℝ) :
    ascoreMax (IncumbentTrace.empty Γ hΓ) zRef = 1 := by
  rw [ascoreMax_def, score_empty_eq Γ hΓ (fun z ↦ extSignedMaxGap z zRef), extSignedMaxGap_top]

@[simp, grind =]
theorem bertholdScore_empty (Γ : ℝ) (hΓ : 0 < Γ) (zRef : ℝ) :
    bertholdScore (IncumbentTrace.empty Γ hΓ) zRef = 1 := by
  rw [bertholdScore_def, score_empty_eq Γ hΓ (fun z ↦ extBertholdGap z zRef), extBertholdGap_top]

@[simp, grind =]
theorem dimacsScore_empty (θ Γ : ℝ) (hΓ : 0 < Γ) (zRef : ℝ) :
    dimacsScore θ (IncumbentTrace.empty Γ hΓ) zRef = θ - 1 := by
  rw [dimacsScore_def, score_empty_eq Γ hΓ (fun z ↦ extDimacsGap θ z zRef), extDimacsGap_top]

/-- Saturation of `dimacsScore` when no retained incumbent crosses the threshold `θ * zRef`: if
`θ * zRef ≤ e.obj` for every `e ∈ tr.events`, then `dimacsScore θ tr zRef = θ - 1`. -/
theorem dimacsScore_of_forall_ge (θ : ℝ) (tr : IncumbentTrace) (zRef : ℝ)
    (hge : ∀ e ∈ tr.events, θ * zRef ≤ e.obj) :
    dimacsScore θ tr zRef = θ - 1 := by
  rw [dimacsScore_def]
  have hcongr :
      (∫ t in (0 : ℝ)..tr.horizon, extDimacsGap θ (tr.trajectory t) zRef) =
        ∫ _ in (0 : ℝ)..tr.horizon, (θ - 1) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hle : ((θ * zRef : ℝ) : WithTop ℝ) ≤ tr.trajectory t :=
      (tr.le_trajectory_iff t _).mpr fun e he _ ↦ WithTop.coe_le_coe.mpr (hge e he)
    cases hval : tr.trajectory t with
    | top => rfl
    | coe x =>
      rw [hval] at hle
      exact dimacsGap_of_ge (WithTop.coe_le_coe.mp hle)
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ tr.horizon_pos.ne']

/-- At the standard acceptance multiplier `θ = 11 / 10`, any trace whose retained incumbents all
satisfy `(11 / 10) * zRef ≤ e.obj` receives `dimacsScore100 (11 / 10) tr zRef = 10`. -/
theorem dimacsScore100_11_10_of_forall_ge (tr : IncumbentTrace) (zRef : ℝ)
    (hge : ∀ e ∈ tr.events, (11 / 10) * zRef ≤ e.obj) :
    dimacsScore100 (11 / 10) tr zRef = 10 := by
  rw [dimacsScore100_def, dimacsScore_of_forall_ge (11 / 10) tr zRef hge]
  norm_num

@[simp, grind =]
theorem ascore_const (Γ : ℝ) (hΓ : 0 < Γ) (z₀ : ℝ) (hz₀ : 0 < z₀) (zRef : ℝ) :
    ascore (IncumbentTrace.const Γ hΓ z₀ hz₀) zRef = squeezedGap z₀ zRef := by
  rw [ascore_def, score_const_eq Γ hΓ z₀ hz₀ (fun z ↦ extSqueezedGap z zRef), extSqueezedGap_coe]

/-- A run reaching the positive reference `zRef` immediately at `t = 0` and never improving scores
`0` under `ascore`. -/
theorem ascore_const_self (Γ : ℝ) (hΓ : 0 < Γ) (zRef : ℝ) (hRef : 0 < zRef) :
    ascore (IncumbentTrace.const Γ hΓ zRef hRef) zRef = 0 := by
  rw [ascore_const, squeezedGap_self]

@[simp, grind =]
theorem ascoreMax_const (Γ : ℝ) (hΓ : 0 < Γ) (z₀ : ℝ) (hz₀ : 0 < z₀) (zRef : ℝ) :
    ascoreMax (IncumbentTrace.const Γ hΓ z₀ hz₀) zRef = signedMaxGap z₀ zRef := by
  rw [ascoreMax_def, score_const_eq Γ hΓ z₀ hz₀ (fun z ↦ extSignedMaxGap z zRef),
    extSignedMaxGap_coe]

/-- A run reaching the positive reference `zRef` immediately at `t = 0` and never improving scores
`0` under `ascoreMax`. -/
theorem ascoreMax_const_self (Γ : ℝ) (hΓ : 0 < Γ) (zRef : ℝ) (hRef : 0 < zRef) :
    ascoreMax (IncumbentTrace.const Γ hΓ zRef hRef) zRef = 0 := by
  rw [ascoreMax_const, signedMaxGap_self]

/-- Sharp empty-stream characterization for `ascore`: for `0 < zRef`, `ascore tr zRef = 1` iff
no retained incumbent event occurs strictly before `tr.horizon`. -/
theorem ascore_eq_one_iff (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef) :
    ascore tr zRef = 1 ↔ ∀ e ∈ tr.events, e.time = tr.horizon := by
  rw [ascore_def]
  exact score_eq_one_iff_of_kernel tr (fun z ↦ extSqueezedGap z zRef) (extSqueezedGap_top zRef)
    (fun z hz ↦ extSqueezedGap_le_one hz hRef)
    (fun x hx ↦ (squeezedGap_mem_Ioo hx hRef).2)
    (fun _ _ hz₁ hle ↦ extSqueezedGap_mono_left hRef hz₁ hle)

/-- Sharp empty-stream characterization for `ascoreMax`: for `0 < zRef`, `ascoreMax tr zRef = 1`
iff no retained incumbent event occurs strictly before `tr.horizon`. -/
theorem ascoreMax_eq_one_iff (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef) :
    ascoreMax tr zRef = 1 ↔ ∀ e ∈ tr.events, e.time = tr.horizon := by
  rw [ascoreMax_def]
  refine score_eq_one_iff_of_kernel tr (fun z ↦ extSignedMaxGap z zRef) (extSignedMaxGap_top zRef)
    (fun z hz ↦ (extSignedMaxGap_mem_Ioc hz hRef).2) (fun x hx ↦ ?_)
    (fun _ _ hz₁ hle ↦ extSignedMaxGap_mono_left hRef hz₁ hle)
  have hmem : signedMaxGap x zRef ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [← image_signedMaxGap_Ioi hRef]
    exact ⟨x, hx, rfl⟩
  simpa [extSignedMaxGap_coe] using hmem.2

/-- Pointwise trajectory dominance monotonicity for `ascore`: if `tr₁.horizon = tr₂.horizon` and
`tr₁.trajectory t ≤ tr₂.trajectory t` on `[0, tr₁.horizon]`, then
`ascore tr₁ zRef ≤ ascore tr₂ zRef` for any `0 < zRef`. -/
theorem ascore_mono_trajectory {tr₁ tr₂ : IncumbentTrace} {zRef : ℝ}
    (hΓ : tr₁.horizon = tr₂.horizon) (hRef : 0 < zRef)
    (hdom : ∀ t ∈ Set.Icc 0 tr₁.horizon, tr₁.trajectory t ≤ tr₂.trajectory t) :
    ascore tr₁ zRef ≤ ascore tr₂ zRef := by
  rw [ascore_def, ascore_def]
  exact score_mono_trajectory_of_kernel (fun z ↦ extSqueezedGap z zRef) hΓ
    (fun _ _ hz₁ hle ↦ extSqueezedGap_mono_left hRef hz₁ hle) hdom

/-- Pointwise trajectory dominance monotonicity for `ascoreMax`: if `tr₁.horizon = tr₂.horizon` and
`tr₁.trajectory t ≤ tr₂.trajectory t` on `[0, tr₁.horizon]`, then
`ascoreMax tr₁ zRef ≤ ascoreMax tr₂ zRef` for any `0 < zRef`. -/
theorem ascoreMax_mono_trajectory {tr₁ tr₂ : IncumbentTrace} {zRef : ℝ}
    (hΓ : tr₁.horizon = tr₂.horizon) (hRef : 0 < zRef)
    (hdom : ∀ t ∈ Set.Icc 0 tr₁.horizon, tr₁.trajectory t ≤ tr₂.trajectory t) :
    ascoreMax tr₁ zRef ≤ ascoreMax tr₂ zRef := by
  rw [ascoreMax_def, ascoreMax_def]
  exact score_mono_trajectory_of_kernel (fun z ↦ extSignedMaxGap z zRef) hΓ
    (fun _ _ hz₁ hle ↦ extSignedMaxGap_mono_left hRef hz₁ hle) hdom

/-- Positive objective rescaling invariance of `ascore`: multiplying all incumbent objectives and
the reference `zRef` by `c > 0` leaves `ascore` unchanged. -/
theorem ascore_scale (tr : IncumbentTrace) {c : ℝ} (hc : 0 < c) (zRef : ℝ) :
    ascore (tr.scale c hc) (c * zRef) = ascore tr zRef := by
  rw [ascore_def, ascore_def, IncumbentTrace.scale_horizon]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le tr.horizon_pos.le fun t _ ↦ ?_
  rw [IncumbentTrace.trajectory_scale, extSqueezedGap_scale hc]

/-- Positive objective rescaling invariance of `ascoreMax`: multiplying all incumbent objectives and
the reference `zRef` by `c > 0` leaves `ascoreMax` unchanged. -/
theorem ascoreMax_scale (tr : IncumbentTrace) {c : ℝ} (hc : 0 < c) (zRef : ℝ) :
    ascoreMax (tr.scale c hc) (c * zRef) = ascoreMax tr zRef := by
  rw [ascoreMax_def, ascoreMax_def, IncumbentTrace.scale_horizon]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le tr.horizon_pos.le fun t _ ↦ ?_
  rw [IncumbentTrace.trajectory_scale, extSignedMaxGap_scale hc]

/-- Nonnegativity of `ascore` whenever the trajectory never improves below a positive reference
`zRef` on `[0, tr.horizon]`. -/
theorem ascore_nonneg_of_le (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef)
    (hle : ∀ t ∈ Set.Icc 0 tr.horizon, (zRef : WithTop ℝ) ≤ tr.trajectory t) :
    0 ≤ ascore tr zRef := by
  rw [ascore_def]
  exact le_score_integral_of_le tr (fun z ↦ extSqueezedGap z zRef) 0 fun t ht ↦
    extSqueezedGap_nonneg_of_le hRef (hle t ht)

/-- Nonnegativity of `ascoreMax` whenever the trajectory never improves below a positive reference
`zRef` on `[0, tr.horizon]`. -/
theorem ascoreMax_nonneg_of_le (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef)
    (hle : ∀ t ∈ Set.Icc 0 tr.horizon, (zRef : WithTop ℝ) ≤ tr.trajectory t) :
    0 ≤ ascoreMax tr zRef := by
  rw [ascoreMax_def]
  exact le_score_integral_of_le tr (fun z ↦ extSignedMaxGap z zRef) 0 fun t ht ↦
    extSignedMaxGap_nonneg_of_le hRef (hle t ht)

/-- Coincidence with Berthold's primal integral: whenever `0 < zRef` and `zRef ≤ tr.trajectory t`
everywhere on `[0, tr.horizon]`, `ascoreMax tr zRef = bertholdScore tr zRef`. -/
theorem ascoreMax_eq_bertholdScore_of_le (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef)
    (hle : ∀ t ∈ Set.Icc 0 tr.horizon, (zRef : WithTop ℝ) ≤ tr.trajectory t) :
    ascoreMax tr zRef = bertholdScore tr zRef := by
  rw [ascoreMax_def, bertholdScore_def]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le tr.horizon_pos.le] at ht
  exact extSignedMaxGap_eq_extBertholdGap_of_le hRef (hle t ht)

/-- Antitonicity of `ascore` in the positive reference: strengthening (decreasing) the reference
from `r₂` to `r₁ ≤ r₂` can only increase `ascore`. -/
theorem ascore_anti_ref (tr : IncumbentTrace) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    ascore tr r₂ ≤ ascore tr r₁ := by
  rw [ascore_def, ascore_def]
  refine div_le_div_of_nonneg_right ?_ tr.horizon_pos.le
  exact intervalIntegral.integral_mono_on tr.horizon_pos.le
    (tr.intervalIntegrable_comp_horizon (fun z ↦ extSqueezedGap z r₂))
    (tr.intervalIntegrable_comp_horizon (fun z ↦ extSqueezedGap z r₁))
    fun t _ ↦ extSqueezedGap_anti_right (tr.trajectory_pos t) hr₁ hr₁₂

/-- Strict antitonicity of `ascore` in the positive reference whenever at least one valid incumbent
arrives strictly before `tr.horizon`. -/
theorem ascore_lt_of_ref_lt (tr : IncumbentTrace) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    (hne : ∃ e ∈ tr.events, e.time < tr.horizon) :
    ascore tr r₂ < ascore tr r₁ := by
  rw [ascore_def, ascore_def]
  exact score_lt_of_ref_lt_of_kernel tr extSqueezedGap
    (fun _ hz ↦ extSqueezedGap_anti_right hz hr₁ hlt.le)
    (fun _ hx ↦ extSqueezedGap_lt_of_ref_lt hx hr₁ hlt) hne

/-- Antitonicity of `ascoreMax` in the positive reference: for `0 < r₁ ≤ r₂`,
`ascoreMax tr r₂ ≤ ascoreMax tr r₁`. -/
theorem ascoreMax_anti_ref (tr : IncumbentTrace) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    ascoreMax tr r₂ ≤ ascoreMax tr r₁ := by
  rw [ascoreMax_def, ascoreMax_def]
  refine div_le_div_of_nonneg_right ?_ tr.horizon_pos.le
  exact intervalIntegral.integral_mono_on tr.horizon_pos.le
    (tr.intervalIntegrable_comp_horizon (fun z ↦ extSignedMaxGap z r₂))
    (tr.intervalIntegrable_comp_horizon (fun z ↦ extSignedMaxGap z r₁))
    fun t _ ↦ extSignedMaxGap_anti_right (tr.trajectory_pos t) hr₁ hr₁₂

/-- Strict antitonicity of `ascoreMax` in the positive reference whenever at least one valid
incumbent arrives strictly before `tr.horizon`. -/
theorem ascoreMax_lt_of_ref_lt (tr : IncumbentTrace) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    (hne : ∃ e ∈ tr.events, e.time < tr.horizon) :
    ascoreMax tr r₂ < ascoreMax tr r₁ := by
  rw [ascoreMax_def, ascoreMax_def]
  exact score_lt_of_ref_lt_of_kernel tr extSignedMaxGap
    (fun _ hz ↦ extSignedMaxGap_anti_right hz hr₁ hlt.le)
    (fun _ hx ↦ extSignedMaxGap_lt_of_ref_lt hx hr₁ hlt) hne

/-! ### Section 4: Horizon Sensitivity, Signed-Area Decomposition, and Kernel Non-Equivalence -/

/-- Horizon sensitivity: changing the declared budget from `Γ₁` to `tr.horizon` can reverse the
`ascore` ordering between two trajectories. -/
theorem exists_horizon_ranking_reversal :
    ∃ (trA trB : IncumbentTrace) (Γ₁ : ℝ) (hΓ₁ : 0 < Γ₁),
      trA.horizon = trB.horizon ∧ Γ₁ < trA.horizon ∧
        ascore (trA.truncate Γ₁ hΓ₁) 1 < ascore (trB.truncate Γ₁ hΓ₁) 1 ∧
          ascore trB 1 < ascore trA 1 := by
  let trA := IncumbentTrace.const 2 (by norm_num) 1 (by norm_num)
  let trB := IncumbentTrace.twoStep 2 0 (3 / 2) (3 / 2) (1 / 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hΓ₁ : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨trA, trB, 1, hΓ₁, ?_, by norm_num [trA], ?_, ?_⟩
  · rw [IncumbentTrace.const_horizon, IncumbentTrace.twoStep_horizon]
  · have hA1 : ascore (trA.truncate 1 hΓ₁) 1 = 0 := by
      rw [ascore_def, IncumbentTrace.truncate_horizon]
      have hcongr :
          (∫ t in (0 : ℝ)..1, extSqueezedGap ((trA.truncate 1 hΓ₁).trajectory t) 1) =
            ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ by
          rw [IncumbentTrace.trajectory_truncate trA 1 hΓ₁ ht.2.le]
          simp only [trA, IncumbentTrace.trajectory_const, ht.1.le, ↓reduceIte,
            extSqueezedGap_coe, squeezedGap_self]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_zero, zero_div]
    have hB1 : ascore (trB.truncate 1 hΓ₁) 1 = 1 / 5 := by
      rw [ascore_def, IncumbentTrace.truncate_horizon]
      have hcongr :
          (∫ t in (0 : ℝ)..1, extSqueezedGap ((trB.truncate 1 hΓ₁).trajectory t) 1) =
            ∫ _ in (0 : ℝ)..1, (1 / 5 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ by
          rw [IncumbentTrace.trajectory_truncate trB 1 hΓ₁ ht.2.le]
          have hnot : ¬ ((3 / 2 : ℝ) ≤ t) := by linarith [ht.2]
          have h0t : (0 : ℝ) ≤ t := ht.1.le
          simp only [trB, IncumbentTrace.trajectory_twoStep]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
            ite_eq_left_of_eq_true _ _ (eq_true h0t), extSqueezedGap_coe, squeezedGap_def]
          norm_num
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      norm_num
    linarith
  · have hA2 : ascore trA 1 = 0 := ascore_const_self 2 (by norm_num) 1 (by norm_num)
    have hB2 : ascore trB 1 = -1 / 20 := by
      rw [ascore_def,
        score_twoStep_eq 2 0 (3 / 2) (3 / 2) (1 / 9) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (fun z ↦ extSqueezedGap z 1)]
      simp only [extSqueezedGap_top, extSqueezedGap_coe, squeezedGap_def]
      norm_num
    linarith

/-- Signed-area decomposition of `ascore` into normalized above-reference (positive) area minus
normalized below-reference (negative-magnitude) area. -/
theorem ascore_eq_pos_sub_neg_area (tr : IncumbentTrace) (zRef : ℝ) :
    ascore tr zRef =
      (∫ t in (0 : ℝ)..tr.horizon, max (extSqueezedGap (tr.trajectory t) zRef) 0) / tr.horizon -
        (∫ t in (0 : ℝ)..tr.horizon, max (-extSqueezedGap (tr.trajectory t) zRef) 0) /
          tr.horizon := by
  rw [ascore_def, ← sub_div]
  congr 1
  have hsub :
      (fun t ↦ extSqueezedGap (tr.trajectory t) zRef) =
        fun t ↦ max (extSqueezedGap (tr.trajectory t) zRef) 0 -
          max (-extSqueezedGap (tr.trajectory t) zRef) 0 := by
    ext t
    exact (posPart_sub_negPart (extSqueezedGap (tr.trajectory t) zRef)).symm
  rw [hsub]
  exact intervalIntegral.integral_sub
    (tr.intervalIntegrable_comp_horizon (fun z ↦ max (extSqueezedGap z zRef) 0))
    (tr.intervalIntegrable_comp_horizon (fun z ↦ max (-extSqueezedGap z zRef) 0))

/-- `ascore tr zRef < 0` iff the magnitude-weighted signed area below `zRef` strictly exceeds the
area above `zRef`. -/
theorem ascore_neg_iff_area_lt (tr : IncumbentTrace) (zRef : ℝ) :
    ascore tr zRef < 0 ↔
      (∫ t in (0 : ℝ)..tr.horizon, max (extSqueezedGap (tr.trajectory t) zRef) 0) <
        ∫ t in (0 : ℝ)..tr.horizon, max (-extSqueezedGap (tr.trajectory t) zRef) 0 := by
  rw [ascore_eq_pos_sub_neg_area, sub_neg, div_lt_div_iff_of_pos_right tr.horizon_pos]

/-- Negative-score sign nuance: `ascore tr 1 < 0` does not imply that `tr` spent at least half of
its time budget strictly below the reference. -/
theorem exists_ascore_neg_spent_mostly_above :
    ∃ (tr : IncumbentTrace), ∃ tCross ∈ Set.Ioo (tr.horizon / 2) tr.horizon,
      (∀ t ∈ Set.Ico 0 tCross, (1 : WithTop ℝ) < tr.trajectory t) ∧ ascore tr 1 < 0 := by
  let tr := IncumbentTrace.twoStep 1 0 (3 / 2) (3 / 5) (1 / 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨tr, 3 / 5, ⟨by norm_num [tr], by norm_num [tr]⟩, ?_, ?_⟩
  · intro t ht
    have hnot : ¬ ((3 / 5 : ℝ) ≤ t) := by linarith [ht.2]
    have h0t : (0 : ℝ) ≤ t := ht.1
    simp only [tr, IncumbentTrace.trajectory_twoStep]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_left_of_eq_true _ _ (eq_true h0t),
      ← WithTop.coe_one, WithTop.coe_lt_coe]
    norm_num
  · have hscore : ascore tr 1 = -1 / 5 := by
      rw [ascore_def,
        score_twoStep_eq 1 0 (3 / 2) (3 / 5) (1 / 9) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (fun z ↦ extSqueezedGap z 1)]
      simp only [extSqueezedGap_top, extSqueezedGap_coe, squeezedGap_def]
      norm_num
    linarith

/-- Endpoint-vs-integral sign nuance: finishing strictly below the reference does not imply
`ascore < 0`. -/
theorem exists_trajectory_horizon_lt_ascore_pos :
    ∃ (tr : IncumbentTrace), tr.trajectory tr.horizon < (1 : WithTop ℝ) ∧ 0 < ascore tr 1 := by
  let tr := IncumbentTrace.delayed 1 (3 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨tr, ?_, ?_⟩
  · simp only [tr, IncumbentTrace.delayed_horizon, IncumbentTrace.trajectory_delayed]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by norm_num : (3 / 4 : ℝ) ≤ 1)),
      ← WithTop.coe_one, WithTop.coe_lt_coe]
    norm_num
  · have hscore : ascore tr 1 = 2 / 3 := by
      rw [ascore_def,
        score_delayed_eq 1 (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (fun z ↦ extSqueezedGap z 1)]
      simp only [extSqueezedGap_top, extSqueezedGap_coe, squeezedGap_def]
      norm_num
    linarith

/-- Kernel ranking non-equivalence: although `squeezedGap` and `signedMaxGap` are strictly
increasing functions of each other pointwise, integration can reverse rankings between `ascore`
and `ascoreMax`. -/
theorem exists_kernel_ranking_reversal :
    ∃ (trA trB : IncumbentTrace),
      trA.horizon = trB.horizon ∧
        ascore trA 1 < ascore trB 1 ∧ ascoreMax trB 1 < ascoreMax trA 1 := by
  let trA := IncumbentTrace.const 1 (by norm_num) 2 (by norm_num)
  let trB := IncumbentTrace.delayed 1 (2 / 5) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨trA, trB, ?_, ?_, ?_⟩
  · rw [IncumbentTrace.const_horizon, IncumbentTrace.delayed_horizon]
  · have hA : ascore trA 1 = 1 / 3 := by
      rw [ascore_const, squeezedGap_def]
      norm_num
    have hB : ascore trB 1 = 2 / 5 := by
      rw [ascore_def,
        score_delayed_eq 1 (2 / 5) 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (fun z ↦ extSqueezedGap z 1)]
      simp only [extSqueezedGap_top, extSqueezedGap_coe, squeezedGap_def]
      norm_num
    linarith
  · have hA : ascoreMax trA 1 = 1 / 2 := by
      rw [ascoreMax_const, signedMaxGap_def]
      norm_num
    have hB : ascoreMax trB 1 = 2 / 5 := by
      rw [ascoreMax_def,
        score_delayed_eq 1 (2 / 5) 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (fun z ↦ extSignedMaxGap z 1)]
      simp only [extSignedMaxGap_top, extSignedMaxGap_coe, signedMaxGap_def]
      norm_num
    linarith

/-! ### Section 5: Complete Section 3.4 Worked Example (`zRef = 10`, Horizon `30`) -/

/-- `ascore` for empty Run 1 at `zRef = 10` equals `1`. -/
theorem ascore_workedRun1 : ascore workedRun1 10 = 1 := by
  rw [ascore_def, integral_comp_workedRun1 (fun z ↦ extSqueezedGap z 10), workedRun1_horizon,
    extSqueezedGap_top]
  norm_num

/-- `ascoreMax` for empty Run 1 at `zRef = 10` equals `1`. -/
theorem ascoreMax_workedRun1 : ascoreMax workedRun1 10 = 1 := by
  rw [ascoreMax_def, integral_comp_workedRun1 (fun z ↦ extSignedMaxGap z 10), workedRun1_horizon,
    extSignedMaxGap_top]
  norm_num

/-- `bertholdScore` for empty Run 1 at `zRef = 10` equals `1`. -/
theorem bertholdScore_workedRun1 : bertholdScore workedRun1 10 = 1 := by
  rw [bertholdScore_def, integral_comp_workedRun1 (fun z ↦ extBertholdGap z 10),
    workedRun1_horizon, extBertholdGap_top]
  norm_num

/-- `dimacsScore100` with `θ = 11 / 10` for empty Run 1 at `zRef = 10` equals `10`. -/
theorem dimacsScore100_workedRun1_11_10 : dimacsScore100 (11 / 10) workedRun1 10 = 10 := by
  rw [dimacsScore100_def, dimacsScore_def,
    integral_comp_workedRun1 (fun z ↦ extDimacsGap (11 / 10) z 10), workedRun1_horizon,
    extDimacsGap_top]
  norm_num

/-- `dimacsScore100` with `θ = 2` for empty Run 1 at `zRef = 10` equals `100`. -/
theorem dimacsScore100_workedRun1_2 : dimacsScore100 2 workedRun1 10 = 100 := by
  rw [dimacsScore100_def, dimacsScore_def,
    integral_comp_workedRun1 (fun z ↦ extDimacsGap 2 z 10), workedRun1_horizon, extDimacsGap_top]
  norm_num

/-- `ascore` for Run 2 at `zRef = 10` equals `124511 / 301392`. -/
theorem ascore_workedRun2 : ascore workedRun2 10 = 124511 / 301392 := by
  rw [ascore_def, integral_comp_workedRun2 (fun z ↦ extSqueezedGap z 10), workedRun2_horizon]
  simp only [extSqueezedGap_top, extSqueezedGap_coe, squeezedGap_def]
  norm_num

/-- `ascoreMax` for Run 2 at `zRef = 10` equals `4187681 / 7837830`. -/
theorem ascoreMax_workedRun2 : ascoreMax workedRun2 10 = 4187681 / 7837830 := by
  rw [ascoreMax_def, integral_comp_workedRun2 (fun z ↦ extSignedMaxGap z 10), workedRun2_horizon]
  simp only [extSignedMaxGap_top, extSignedMaxGap_coe, signedMaxGap_def]
  norm_num

/-- `bertholdScore` for Run 2 at `zRef = 10` equals `4187681 / 7837830`, matching `ascoreMax`. -/
theorem bertholdScore_workedRun2 : bertholdScore workedRun2 10 = 4187681 / 7837830 := by
  rw [bertholdScore_def, integral_comp_workedRun2 (fun z ↦ extBertholdGap z 10),
    workedRun2_horizon]
  simp only [extBertholdGap_top, extBertholdGap_coe, bertholdGap_def]
  norm_num

/-- `dimacsScore100` with `θ = 11 / 10` for Run 2 at `zRef = 10` equals `10`. -/
theorem dimacsScore100_workedRun2_11_10 : dimacsScore100 (11 / 10) workedRun2 10 = 10 := by
  rw [dimacsScore100_def, dimacsScore_def,
    integral_comp_workedRun2 (fun z ↦ extDimacsGap (11 / 10) z 10), workedRun2_horizon]
  simp only [extDimacsGap_top, extDimacsGap_coe, dimacsGap_def, rawExcessGap_def]
  norm_num

/-- `dimacsScore100` with `θ = 2` for Run 2 at `zRef = 10` equals `226 / 3`. -/
theorem dimacsScore100_workedRun2_2 : dimacsScore100 2 workedRun2 10 = 226 / 3 := by
  rw [dimacsScore100_def, dimacsScore_def,
    integral_comp_workedRun2 (fun z ↦ extDimacsGap 2 z 10), workedRun2_horizon]
  simp only [extDimacsGap_top, extDimacsGap_coe, dimacsGap_def, rawExcessGap_def]
  norm_num

/-- `ascore` for Run 3 at `zRef = 10` equals `-187903 / 1790712`. -/
theorem ascore_workedRun3 : ascore workedRun3 10 = -187903 / 1790712 := by
  rw [ascore_def, integral_comp_workedRun3 (fun z ↦ extSqueezedGap z 10), workedRun3_horizon]
  simp only [extSqueezedGap_coe, squeezedGap_def]
  norm_num

/-- `ascoreMax` for Run 3 at `zRef = 10` equals `-2347 / 13860`. -/
theorem ascoreMax_workedRun3 : ascoreMax workedRun3 10 = -2347 / 13860 := by
  rw [ascoreMax_def, integral_comp_workedRun3 (fun z ↦ extSignedMaxGap z 10), workedRun3_horizon]
  simp only [extSignedMaxGap_coe, signedMaxGap_def]
  norm_num

/-- `bertholdScore` for Run 3 at `zRef = 10` equals `3197 / 13860`. -/
theorem bertholdScore_workedRun3 : bertholdScore workedRun3 10 = 3197 / 13860 := by
  rw [bertholdScore_def, integral_comp_workedRun3 (fun z ↦ extBertholdGap z 10),
    workedRun3_horizon]
  simp only [extBertholdGap_coe, bertholdGap_def]
  norm_num

/-- `dimacsScore100` with `θ = 11 / 10` for Run 3 at `zRef = 10` equals `-55 / 3`. -/
theorem dimacsScore100_workedRun3_11_10 : dimacsScore100 (11 / 10) workedRun3 10 = -55 / 3 := by
  rw [dimacsScore100_def, dimacsScore_def,
    integral_comp_workedRun3 (fun z ↦ extDimacsGap (11 / 10) z 10), workedRun3_horizon]
  simp only [extDimacsGap_coe, dimacsGap_def, rawExcessGap_def]
  norm_num

/-- `dimacsScore100` with `θ = 2` for Run 3 at `zRef = 10` equals `-16`. -/
theorem dimacsScore100_workedRun3_2 : dimacsScore100 2 workedRun3 10 = -16 := by
  rw [dimacsScore100_def, dimacsScore_def,
    integral_comp_workedRun3 (fun z ↦ extDimacsGap 2 z 10), workedRun3_horizon]
  simp only [extDimacsGap_coe, dimacsGap_def, rawExcessGap_def]
  norm_num

/-- Worked-example Run 3 is feasible from `t = 0` (`workedRun3.trajectory 0 ≠ ⊤`), whereas Runs 1
and 2 are not. -/
theorem workedRun3_trajectory_zero_ne_top : workedRun3.trajectory 0 ≠ ⊤ := by
  have hle : workedRun3.trajectory 0 ≤ ((14 : ℝ) : WithTop ℝ) :=
    workedRun3.trajectory_le_of_mem (e := ⟨0, 14⟩) (by simp [workedRun3_events]) le_rfl
  intro htop
  rw [htop, top_le_iff] at hle
  exact WithTop.coe_ne_top hle

/-- Whole-run mean raw excess gap of Run 3 at `zRef = 10` equals `-4 / 25`. -/
theorem rawMeanGap_workedRun3 : rawMeanGap workedRun3 10 = -4 / 25 := by
  rw [rawMeanGap_def, integral_comp_workedRun3 (fun z ↦ extRawGapOrZero z 10), workedRun3_horizon]
  simp only [extRawGapOrZero_coe, rawExcessGap_def]
  norm_num

@[simp, grind =]
theorem rawMeanGap?_workedRun1 (zRef : ℝ) : rawMeanGap? workedRun1 zRef = none := by
  rw [rawMeanGap?_def, workedRun1_trajectory]

@[simp, grind =]
theorem rawMeanGap?_workedRun2 (zRef : ℝ) : rawMeanGap? workedRun2 zRef = none := by
  have htop : workedRun2.trajectory 0 = ⊤ := by
    rw [IncumbentTrace.trajectory_eq_top_iff, workedRun2_events]
    simp
  rw [rawMeanGap?_def, htop]

@[simp, grind =]
theorem rawMeanGap?_workedRun3 : rawMeanGap? workedRun3 10 = some (-4 / 25) := by
  rw [rawMeanGap?_def]
  cases h : workedRun3.trajectory 0 with
  | top => exact absurd h workedRun3_trajectory_zero_ne_top
  | coe _ => exact congrArg some rawMeanGap_workedRun3

/-- Raw final gap of Run 3 at its terminal objective `5` relative to `zRef = 10` is `-1 / 2`. -/
theorem workedRun3_final_rawExcessGap : rawExcessGap 5 10 = -1 / 2 := by
  rw [rawExcessGap_def]
  norm_num

/-- Extended raw final gap at `workedRun3.trajectory workedRun3.horizon` is `-1 / 2`. -/
theorem workedRun3_final_extRawGap :
    extRawGapOrZero (workedRun3.trajectory workedRun3.horizon) 10 = -1 / 2 := by
  rw [workedRun3_horizon, workedRun3_trajectory_thirty, extRawGapOrZero_coe]
  exact workedRun3_final_rawExcessGap

/-- With threshold `θ = 11 / 10`, DIMACS gives improving Run 2 the exact same score as empty
Run 1. -/
theorem dimacsScore100_workedRun2_eq_workedRun1 :
    dimacsScore100 (11 / 10) workedRun2 10 = dimacsScore100 (11 / 10) workedRun1 10 := by
  rw [dimacsScore100_workedRun2_11_10, dimacsScore100_workedRun1_11_10]

/-- `ascore` strictly separates improving Run 2 from empty Run 1. -/
theorem ascore_workedRun2_lt_workedRun1 : ascore workedRun2 10 < ascore workedRun1 10 := by
  rw [ascore_workedRun2, ascore_workedRun1]
  norm_num

/-- `ascoreMax` strictly separates improving Run 2 from empty Run 1. -/
theorem ascoreMax_workedRun2_lt_workedRun1 :
    ascoreMax workedRun2 10 < ascoreMax workedRun1 10 := by
  rw [ascoreMax_workedRun2, ascoreMax_workedRun1]
  norm_num

/-- With threshold `θ = 2`, `dimacsScore100` strictly separates Run 2 from empty Run 1. -/
theorem dimacsScore100_2_workedRun2_lt_workedRun1 :
    dimacsScore100 2 workedRun2 10 < dimacsScore100 2 workedRun1 10 := by
  rw [dimacsScore100_workedRun2_2, dimacsScore100_workedRun1_2]
  norm_num

/-- Out-of-envelope sign folding: on Run 3 against `zRef = 10`, `ascoreMax` is strictly negative
while Berthold's absolute max-form score is strictly positive. -/
theorem berthold_folds_sign_workedRun3 :
    ascoreMax workedRun3 10 < 0 ∧ 0 < bertholdScore workedRun3 10 := by
  rw [ascoreMax_workedRun3, bertholdScore_workedRun3]
  norm_num

/-- `ascore` strictly orders Run 3 below Run 2. -/
theorem ascore_workedRun3_lt_workedRun2 : ascore workedRun3 10 < ascore workedRun2 10 := by
  rw [ascore_workedRun3, ascore_workedRun2]
  norm_num

/-- `ascoreMax` strictly orders Run 3 below Run 2. -/
theorem ascoreMax_workedRun3_lt_workedRun2 :
    ascoreMax workedRun3 10 < ascoreMax workedRun2 10 := by
  rw [ascoreMax_workedRun3, ascoreMax_workedRun2]
  norm_num

/-- `ascore` of Run 3 at `zRef = 10` is strictly negative. -/
theorem ascore_workedRun3_neg : ascore workedRun3 10 < 0 := by
  rw [ascore_workedRun3]
  norm_num

end Papers.arxiv_2608_18288

end
