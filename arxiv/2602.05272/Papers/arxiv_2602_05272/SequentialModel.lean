module

/- Source paper attribution (adapted work):
Title: Asymptotically optimal sequential change detection for bounded means
Authors: Ashwin Ram, Aaditya Ramdas
Source: arXiv:2602.05272 (v1), https://arxiv.org/abs/2602.05272
Copyright: Copyright (c) 2026 Ashwin Ram, Aaditya Ramdas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Probability.Independence.Integration

/-!
# Canonical Sequential Change-Point Model, Prefix Independence, and Stopped Densities

This module formalizes the canonical sequential change-point detection model on the trajectory
space `ℕ → 𝓧` for `arXiv:2602.05272v1`:

1. **Trajectory filtration and product laws**: the prefix filtration `obsFiltration 𝓧` generated
   by sequential coordinate observations, the pre-change i.i.d. law `noChangeLaw P`, and the
   1-indexed change-point law `changeLaw P Q k` switching from `P` to `Q` at observation `k`,
   together with coordinate independence, marginals, and post-change shift invariance.
2. **Average run length, Pollak CADD, and composite information**: `expectedRunLength`,
   `worstCaseARL`, `postChangeDelay`, `condDelay`, `pollakCADD`, `compositeCADD`, `klInf`, and
   the conditional Markov lower bound on detection delay.
3. **Near-minimizers and post-change log-likelihood increments**: existence of a near-minimizing
   pre-change distribution `P_δ ∈ 𝓜` with finite positive Kullback–Leibler divergence and `Q ≪ P_δ`,
   and the i.i.d. law and expectation of post-change log-likelihood ratios under `changeLaw P Q k`.
4. **Prefix law invariance and pre- and post-change independence**: agreement of `changeLaw P Q k`
   and `noChangeLaw P` on `obsFiltration 𝓧 (k - 1)` (in particular on `{ω | k ≤ T ω}`),
   independence of `obsFiltration 𝓧 (k - 1)` from `postChangeTailSigma 𝓧 k` and
   `postChangeWindowSigma 𝓧 k m`, and conditional probability invariance given `{ω | k ≤ T ω}`.
5. **Finite-horizon and stopped Radon–Nikodym densities**: extended-real step, cumulative, and
   stopped log-likelihood ratios `stepLogLR`, `cumLogLR`, and `stoppedCumLogLR`, finite-horizon
   trimmed Radon–Nikodym derivatives on `obsFiltration 𝓧 n`, stopped σ-algebra measurability,
   stopped change-of-measure identities on `A ⊆ {ω | T ω ≠ ⊤}`, conditional change-of-measure
   ratios given `{ω | k ≤ T ω}`, and an explicit sharpness witness on `Bool` showing that the
   finiteness condition `A ⊆ {ω | T ω ≠ ⊤}` is essential.

## Main declarations

* `Papers.arxiv_2602_05272.obsFiltration`, `Papers.arxiv_2602_05272.noChangeLaw`,
  `Papers.arxiv_2602_05272.changeLaw`, `Papers.arxiv_2602_05272.map_shift_changeLaw`.
* `Papers.arxiv_2602_05272.expectedRunLength`, `Papers.arxiv_2602_05272.worstCaseARL`,
  `Papers.arxiv_2602_05272.postChangeDelay`, `Papers.arxiv_2602_05272.condDelay`,
  `Papers.arxiv_2602_05272.pollakCADD`, `Papers.arxiv_2602_05272.compositeCADD`,
  `Papers.arxiv_2602_05272.klInf`, `Papers.arxiv_2602_05272.mul_div_le_condDelay`.
* `Papers.arxiv_2602_05272.exists_near_minimizer_klInf`,
  `Papers.arxiv_2602_05272.postChange_llr_iid`.
* `Papers.arxiv_2602_05272.postChangeWindowSigma`,
  `Papers.arxiv_2602_05272.postChangeTailSigma`,
  `Papers.arxiv_2602_05272.changeLaw_eq_noChangeLaw_of_measurableSet`,
  `Papers.arxiv_2602_05272.indep_obsFiltration_postChangeTailSigma`,
  `Papers.arxiv_2602_05272.cond_changeLaw_eq_of_measurableSet_postChangeWindowSigma`.
* `Papers.arxiv_2602_05272.stepLogLR`, `Papers.arxiv_2602_05272.cumLogLR`,
  `Papers.arxiv_2602_05272.stoppedCumLogLR`,
  `Papers.arxiv_2602_05272.absolutelyContinuous_trim_changeLaw`,
  `Papers.arxiv_2602_05272.rnDeriv_trim_changeLaw`,
  `Papers.arxiv_2602_05272.changeLaw_eq_setLIntegral_exp_stoppedCumLogLR`,
  `Papers.arxiv_2602_05272.cond_changeLaw_eq_div_noChangeLaw`,
  `Papers.arxiv_2602_05272.exists_counterexample_stopped_density_at_top`.

## Source correspondence

From `arXiv:2602.05272v1` (`colt/intro_relatedwork.tex`, `colt2026-MAIN.tex`, and
`colt_appendix/omitted_proofs.tex`):

* `\label{eq:arl}`: `Papers.arxiv_2602_05272.expectedRunLength`,
  `Papers.arxiv_2602_05272.worstCaseARL`.
* `\label{eq:cadd}`: `Papers.arxiv_2602_05272.postChangeDelay`,
  `Papers.arxiv_2602_05272.condDelay`,
  `Papers.arxiv_2602_05272.pollakCADD`, `Papers.arxiv_2602_05272.compositeCADD`,
  `Papers.arxiv_2602_05272.mul_div_le_condDelay`,
  `Papers.arxiv_2602_05272.mul_div_le_pollakCADD`.
* `\label{eq:klinfgap}`: `Papers.arxiv_2602_05272.klInf`,
  `Papers.arxiv_2602_05272.exists_near_minimizer_klInf`,
  `Papers.arxiv_2602_05272.postChange_llr_iid`.
* `\label{lem:prefix}`: `Papers.arxiv_2602_05272.postChangeWindowSigma`,
  `Papers.arxiv_2602_05272.postChangeTailSigma`,
  `Papers.arxiv_2602_05272.changeLaw_eq_noChangeLaw_of_measurableSet`,
  `Papers.arxiv_2602_05272.measurableSet_le_stoppingTime_obsFiltration`,
  `Papers.arxiv_2602_05272.changeLaw_le_stoppingTime_eq_noChangeLaw`,
  `Papers.arxiv_2602_05272.indep_obsFiltration_postChangeTailSigma`,
  `Papers.arxiv_2602_05272.indep_obsFiltration_postChangeWindowSigma`,
  `Papers.arxiv_2602_05272.cond_changeLaw_eq_of_measurableSet_postChangeTailSigma`,
  `Papers.arxiv_2602_05272.cond_changeLaw_eq_of_measurableSet_postChangeWindowSigma`.
* `\label{lem:density}`: `Papers.arxiv_2602_05272.stepLogLR`,
  `Papers.arxiv_2602_05272.cumLogLR`,
  `Papers.arxiv_2602_05272.stoppedCumLogLR`,
  `Papers.arxiv_2602_05272.changeLaw_eq_setLIntegral_exp_cumLogLR`,
  `Papers.arxiv_2602_05272.absolutelyContinuous_trim_changeLaw`,
  `Papers.arxiv_2602_05272.rnDeriv_trim_changeLaw`,
  `Papers.arxiv_2602_05272.measurableSet_stoppingTime_mem_window`,
  `Papers.arxiv_2602_05272.measurableSet_stoppedCumLogLR_le`,
  `Papers.arxiv_2602_05272.measurableSet_le_stoppingTime_stopped`,
  `Papers.arxiv_2602_05272.changeLaw_inter_ne_top_eq_setLIntegral_exp_stoppedCumLogLR`,
  `Papers.arxiv_2602_05272.changeLaw_eq_setLIntegral_exp_stoppedCumLogLR`,
  `Papers.arxiv_2602_05272.changeLaw_real_eq_integral_indicator_exp_stoppedCumLogLR`,
  `Papers.arxiv_2602_05272.cond_changeLaw_eq_div_noChangeLaw`,
  `Papers.arxiv_2602_05272.cond_changeLaw_real_eq_div_noChangeLaw_real`.

## Formalization Notes

In `arXiv:2602.05272v1`, `\label{lem:density}` states the stopped change-of-measure identity
`P_{k, Q}(A) = E_∞[exp(L_{k, T}) 1_A]` for arbitrary `A ∈ ℱ_T`, decomposing `1_A` over `{T = n}`
for finite `n ≥ 1`. This decomposition holds on `A ∩ {T < ∞}` (and hence whenever
`A ⊆ {T < ∞}`, which covers all finite-window events `A_k = {k ≤ T ≤ k + f - 1}` used in the
paper's main lower bound), whereas on `{T = ∞}` the measures `P_{k, Q}` and `P_∞` can be mutually
singular even when `T < ∞` `P_∞`-almost surely and `E_∞[T] < ∞` (`≥ γ`); see
`Papers.arxiv_2602_05272.exists_counterexample_stopped_density_at_top` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_05272

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

/-! ### 1. Canonical trajectory filtration and pre- and post-change product laws -/

section TrajectoryLaws

/-- The canonical prefix filtration on `ℕ → 𝓧`, where `obsFiltration 𝓧 n` is generated by the
first `n` coordinates `ω 0, …, ω (n - 1)` (with `obsFiltration 𝓧 0 = ⊥`). -/
def obsFiltration (𝓧 : Type*) [MeasurableSpace 𝓧] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝓧)) :=
  prefixFiltration (fun i (ω : ℕ → 𝓧) ↦ ω i) (fun i ↦ measurable_pi_apply i)
/-- Definitional expansion of `obsFiltration` in terms of `prefixFiltration`. -/
theorem obsFiltration_def (𝓧 : Type*) [MeasurableSpace 𝓧] : obsFiltration 𝓧 =
    prefixFiltration (fun i (ω : ℕ → 𝓧) ↦ ω i) (fun i ↦ measurable_pi_apply i) := by rfl
/-- Explicit supremum formula for `obsFiltration 𝓧 n`. -/
theorem obsFiltration_apply (𝓧 : Type*) [MeasurableSpace 𝓧] (n : ℕ) : obsFiltration 𝓧 n =
    ⨆ (i : ℕ) (_ : i < n), MeasurableSpace.comap (fun ω : ℕ → 𝓧 ↦ ω i) inferInstance :=
  prefixFiltration_def (fun i (ω : ℕ → 𝓧) ↦ ω i) (fun i ↦ measurable_pi_apply i) n
@[simp, grind =]
theorem obsFiltration_zero (𝓧 : Type*) [MeasurableSpace 𝓧] : obsFiltration 𝓧 0 = ⊥ :=
  prefixFiltration_zero (fun i (ω : ℕ → 𝓧) ↦ ω i) (fun i ↦ measurable_pi_apply i)

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Whenever `i < n`, coordinate `ω ↦ ω i` is measurable with respect to `obsFiltration 𝓧 n`. -/
theorem measurable_obsFiltration_of_lt {i n : ℕ} (hi : i < n) :
    Measurable[obsFiltration 𝓧 n] (fun ω : ℕ → 𝓧 ↦ ω i) :=
  measurable_prefixFiltration_of_lt (fun j (ω : ℕ → 𝓧) ↦ ω j) (fun j ↦ measurable_pi_apply j) hi
/-- Each coordinate `ω ↦ ω i` is measurable with respect to `obsFiltration 𝓧 (i + 1)`. -/
theorem measurable_obsFiltration_succ (i : ℕ) :
    Measurable[obsFiltration 𝓧 (i + 1)] (fun ω : ℕ → 𝓧 ↦ ω i) :=
  measurable_prefixFiltration_succ (fun j (ω : ℕ → 𝓧) ↦ ω j) (fun j ↦ measurable_pi_apply j) i
/-- `obsFiltration 𝓧 n` coincides with `Filtration.piFinset (Finset.range n)`. -/
theorem obsFiltration_eq_piFinset_range (n : ℕ) :
    obsFiltration 𝓧 n = Filtration.piFinset (X := fun _ : ℕ ↦ 𝓧) (Finset.range n) := by
  change obsFiltration 𝓧 n = MeasurableSpace.comap (Finset.range n).restrict
    (⨆ j : Finset.range n, MeasurableSpace.comap (fun g ↦ g j) inferInstance)
  rw [obsFiltration_apply, MeasurableSpace.comap_iSup]
  refine le_antisymm (iSup₂_le fun i hi ↦ le_iSup_of_le ⟨i, Finset.mem_range.mpr hi⟩
    (by rw [MeasurableSpace.comap_comp]; rfl))
    (iSup_le fun j ↦ le_iSup₂_of_le j.1 (Finset.mem_range.mp j.2)
      (by rw [MeasurableSpace.comap_comp]; rfl))

/-- The pre-change (no-change) i.i.d. trajectory law `P^∞` on `ℕ → 𝓧`. -/
noncomputable def noChangeLaw (P : Measure 𝓧) : Measure (ℕ → 𝓧) :=
  Measure.infinitePi (fun _ : ℕ ↦ P)
/-- Definitional expansion of `noChangeLaw`. -/
theorem noChangeLaw_def (P : Measure 𝓧) :
    noChangeLaw P = Measure.infinitePi (fun _ : ℕ ↦ P) := by rfl
/-- When `P` is a probability measure, `noChangeLaw P` is a probability measure on `ℕ → 𝓧`. -/
instance instIsProbabilityMeasureNoChangeLaw (P : Measure 𝓧) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (noChangeLaw P) := by rw [noChangeLaw_def]; infer_instance
/-- Under `noChangeLaw P`, the coordinate projections `ω ↦ ω i` are mutually independent. -/
theorem iIndepFun_coord_noChangeLaw (P : Measure 𝓧) [IsProbabilityMeasure P] :
    iIndepFun (fun i (ω : ℕ → 𝓧) ↦ ω i) (noChangeLaw P) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
/-- Each coordinate `ω ↦ ω i` has marginal distribution `P` under `noChangeLaw P`. -/
theorem map_coord_noChangeLaw (P : Measure 𝓧) [IsProbabilityMeasure P] (i : ℕ) :
    (noChangeLaw P).map (fun ω : ℕ → 𝓧 ↦ ω i) = P :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) i

/-- The change-point trajectory law `P_{k, Q}^{(P)}` on `ℕ → 𝓧` at 1-indexed change time `k`:
coordinates `i + 1 < k` follow `P` and coordinates `k ≤ i + 1` follow `Q`. -/
noncomputable def changeLaw (P Q : Measure 𝓧) (k : ℕ) : Measure (ℕ → 𝓧) :=
  Measure.infinitePi (fun i : ℕ ↦ if i + 1 < k then P else Q)
/-- Definitional expansion of `changeLaw`. -/
theorem changeLaw_def (P Q : Measure 𝓧) (k : ℕ) :
    changeLaw P Q k = Measure.infinitePi (fun i : ℕ ↦ if i + 1 < k then P else Q) := by rfl
private instance instIsProbabilityMeasureChangeFactor (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k i : ℕ) :
    IsProbabilityMeasure (if i + 1 < k then P else Q) := by split_ifs <;> infer_instance
/-- When `P` and `Q` are probability measures, `changeLaw P Q k` is a probability measure. -/
instance instIsProbabilityMeasureChangeLaw (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k : ℕ) :
    IsProbabilityMeasure (changeLaw P Q k) := by rw [changeLaw_def]; infer_instance
@[simp, grind =] theorem changeLaw_zero (P Q : Measure 𝓧) : changeLaw P Q 0 = noChangeLaw Q := by
  simp [changeLaw_def, noChangeLaw_def]
@[simp, grind =] theorem changeLaw_one (P Q : Measure 𝓧) : changeLaw P Q 1 = noChangeLaw Q := by
  simp [changeLaw_def, noChangeLaw_def]
@[simp, grind =] theorem changeLaw_self (P : Measure 𝓧) (k : ℕ) :
    changeLaw P P k = noChangeLaw P := by simp [changeLaw_def, noChangeLaw_def]

/-- Under `changeLaw P Q k`, the coordinate projections `ω ↦ ω i` are mutually independent. -/
theorem iIndepFun_coord_changeLaw (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k : ℕ) :
    iIndepFun (fun i (ω : ℕ → 𝓧) ↦ ω i) (changeLaw P Q k) :=
  iIndepFun_infinitePi (P := fun i : ℕ ↦ if i + 1 < k then P else Q) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)
/-- Pre-change marginal: for `i + 1 < k`, coordinate `ω ↦ ω i` has law `P` under
`changeLaw P Q k`. -/
theorem map_coord_changeLaw_of_lt (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {k i : ℕ} (hi : i + 1 < k) :
    (changeLaw P Q k).map (fun ω : ℕ → 𝓧 ↦ ω i) = P := by
  rw [changeLaw_def, Measure.infinitePi_map_eval, ite_eq_left hi]
/-- Post-change marginal: for `k ≤ i + 1`, coordinate `ω ↦ ω i` has law `Q` under
`changeLaw P Q k`. -/
theorem map_coord_changeLaw_of_le (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {k i : ℕ} (hi : k ≤ i + 1) :
    (changeLaw P Q k).map (fun ω : ℕ → 𝓧 ↦ ω i) = Q := by
  rw [changeLaw_def, Measure.infinitePi_map_eval, ite_eq_right (not_lt.mpr hi)]
/-- Post-change shift invariance: pushing `changeLaw P Q k` forward along the post-change tail
map `ω ↦ (j ↦ ω (k - 1 + j))` yields the i.i.d. law `noChangeLaw Q`. -/
theorem map_shift_changeLaw (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k : ℕ) :
    (changeLaw P Q k).map (fun (ω : ℕ → 𝓧) (j : ℕ) ↦ ω (k - 1 + j)) = noChangeLaw Q := by
  have hfun : (fun j : ℕ ↦ if k - 1 + j + 1 < k then P else Q) = fun _ ↦ Q :=
    funext fun j ↦ ite_eq_right (not_lt.mpr (by omega))
  rw [changeLaw_def, Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ Nat.add_left_cancel h),
    hfun, noChangeLaw_def]

end TrajectoryLaws

/-! ### 2. Average run length, Pollak CADD, and composite KL separation -/

section DelayAndARL
variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Expected run length `E_{P^∞}[T]` under `noChangeLaw P`, valued in `ℝ≥0∞`. -/
noncomputable def expectedRunLength (P : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (T ω) ∂noChangeLaw P
/-- Definitional expansion of `expectedRunLength`. -/
theorem expectedRunLength_def (P : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) :
    expectedRunLength P T = ∫⁻ ω, ENat.toENNReal (T ω) ∂noChangeLaw P := by rfl

/-- Worst-case average run length `inf_{P ∈ 𝓜} E_{P^∞}[T]` over a pre-change class `𝓜`. -/
noncomputable def worstCaseARL (𝓜 : Set (Measure 𝓧)) (T : (ℕ → 𝓧) → WithTop ℕ) : ℝ≥0∞ :=
  ⨅ P ∈ 𝓜, expectedRunLength P T
/-- Definitional expansion of `worstCaseARL`. -/
theorem worstCaseARL_def (𝓜 : Set (Measure 𝓧)) (T : (ℕ → 𝓧) → WithTop ℕ) :
    worstCaseARL 𝓜 T = ⨅ P ∈ 𝓜, expectedRunLength P T := by rfl
/-- For any `P ∈ 𝓜`, `worstCaseARL 𝓜 T ≤ expectedRunLength P T`. -/
theorem worstCaseARL_le_expectedRunLength {𝓜 : Set (Measure 𝓧)} {P : Measure 𝓧}
    (hP : P ∈ 𝓜) (T : (ℕ → 𝓧) → WithTop ℕ) :
    worstCaseARL 𝓜 T ≤ expectedRunLength P T :=
  biInf_le (fun P' ↦ expectedRunLength P' T) hP
@[simp, grind =] theorem le_worstCaseARL_iff {𝓜 : Set (Measure 𝓧)}
    {T : (ℕ → 𝓧) → WithTop ℕ} {c : ℝ≥0∞} :
    c ≤ worstCaseARL 𝓜 T ↔ ∀ P ∈ 𝓜, c ≤ expectedRunLength P T := le_iInf₂_iff

/-- Post-change detection delay `(t - k + 1)⁺` in `ℝ≥0∞` for `t : WithTop ℕ` relative to `k : ℕ`,
equal to `⊤` at `⊤`, `n + 1 - k` when `k ≤ n`, and `0` when `n < k`. -/
noncomputable def postChangeDelay (k : ℕ) : WithTop ℕ → ℝ≥0∞
  | ⊤ => ⊤
  | (n : ℕ) => if k ≤ n then ((n + 1 - k : ℕ) : ℝ≥0∞) else 0
/-- Definitional match formula for `postChangeDelay`. -/
theorem postChangeDelay_def (k : ℕ) (t : WithTop ℕ) : postChangeDelay k t =
    match t with
    | ⊤ => ⊤
    | (n : ℕ) => if k ≤ n then ((n + 1 - k : ℕ) : ℝ≥0∞) else 0 := by rfl
@[simp, grind =] theorem postChangeDelay_top (k : ℕ) : postChangeDelay k ⊤ = ⊤ := by rfl
/-- Evaluation of `postChangeDelay k` at `(n : WithTop ℕ)`. -/
theorem postChangeDelay_coe (k n : ℕ) :
    postChangeDelay k (n : WithTop ℕ) = if k ≤ n then ((n + 1 - k : ℕ) : ℝ≥0∞) else 0 := by
  rw [natCast_eq_some]; rfl
/-- When `k ≤ n`, `postChangeDelay k n` equals `((n + 1 - k : ℕ) : ℝ≥0∞)`. -/
theorem postChangeDelay_coe_of_le {k n : ℕ} (hkn : k ≤ n) :
    postChangeDelay k (n : WithTop ℕ) = ((n + 1 - k : ℕ) : ℝ≥0∞) := by
  rw [postChangeDelay_coe, ite_eq_left hkn]
/-- When `n < k`, `postChangeDelay k n` vanishes. -/
theorem postChangeDelay_coe_of_lt {k n : ℕ} (hkn : n < k) :
    postChangeDelay k (n : WithTop ℕ) = 0 := by
  rw [postChangeDelay_coe, ite_eq_right (not_le.mpr hkn)]
/-- `postChangeDelay k` is measurable on `WithTop ℕ`. -/
@[fun_prop] theorem measurable_postChangeDelay (k : ℕ) : Measurable (postChangeDelay k) :=
  measurable_of_countable (postChangeDelay k)

/-- If `1 ≤ f` and `k + f - 1 ≤ t`, then `(f : ℝ≥0∞) ≤ postChangeDelay k t`. -/
theorem le_postChangeDelay_of_add_sub_one_le {k f : ℕ} {t : WithTop ℕ} (hf : 1 ≤ f)
    (ht : ((k + f - 1 : ℕ) : WithTop ℕ) ≤ t) : (f : ℝ≥0∞) ≤ postChangeDelay k t := by
  cases t with
  | top => exact le_top
  | coe n =>
    rw [← natCast_eq_some] at ht ⊢; have hle : k + f - 1 ≤ n := WithTop.coe_le_coe.mp ht
    rw [postChangeDelay_coe_of_le (by omega)]; exact Nat.cast_le.mpr (by omega)

/-- If `k + f ≤ t`, then `(f : ℝ≥0∞) ≤ postChangeDelay k t`. -/
theorem le_postChangeDelay_of_add_le {k f : ℕ} {t : WithTop ℕ}
    (ht : ((k + f : ℕ) : WithTop ℕ) ≤ t) : (f : ℝ≥0∞) ≤ postChangeDelay k t := by
  cases t with
  | top => exact le_top
  | coe n =>
    rw [← natCast_eq_some] at ht ⊢; have hle : k + f ≤ n := WithTop.coe_le_coe.mp ht
    rw [postChangeDelay_coe_of_le (by omega)]; exact Nat.cast_le.mpr (by omega)

/-- Conditional expected post-change delay `E_{k, Q}^{(P)}[(T - k + 1)⁺ | T ≥ k]` in `ℝ≥0∞`. -/
noncomputable def condDelay (P Q : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) (k : ℕ) : ℝ≥0∞ :=
  (∫⁻ ω in {ω | (k : WithTop ℕ) ≤ T ω}, postChangeDelay k (T ω) ∂changeLaw P Q k) /
    changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω}
/-- Definitional expansion of `condDelay`. -/
theorem condDelay_def (P Q : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) (k : ℕ) : condDelay P Q T k =
    (∫⁻ ω in {ω | (k : WithTop ℕ) ≤ T ω}, postChangeDelay k (T ω) ∂changeLaw P Q k) /
      changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} := by rfl

/-- Pollak's conditional average delay to detection
`sup_{k ≥ 1 : P_{k, Q}(T ≥ k) > 0} E_{k, Q}^{(P)}[(T - k + 1)⁺ | T ≥ k]`. -/
noncomputable def pollakCADD (P Q : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (_ : 1 ≤ k) (_ : changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0), condDelay P Q T k
/-- Definitional expansion of `pollakCADD`. -/
theorem pollakCADD_def (P Q : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) : pollakCADD P Q T =
    ⨆ (k : ℕ) (_ : 1 ≤ k) (_ : changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0),
      condDelay P Q T k := by rfl

/-- Composite worst-case Pollak CADD `sup_{P ∈ 𝓜} pollakCADD P Q T` over a pre-change family `𝓜`. -/
noncomputable def compositeCADD (𝓜 : Set (Measure 𝓧)) (Q : Measure 𝓧)
    (T : (ℕ → 𝓧) → WithTop ℕ) : ℝ≥0∞ := ⨆ P ∈ 𝓜, pollakCADD P Q T
/-- Definitional expansion of `compositeCADD`. -/
theorem compositeCADD_def (𝓜 : Set (Measure 𝓧)) (Q : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) :
    compositeCADD 𝓜 Q T = ⨆ P ∈ 𝓜, pollakCADD P Q T := by rfl

/-- Least-favorable Kullback–Leibler separation `I(Q; 𝓜) = inf_{P ∈ 𝓜} KL(Q ‖ P)`. -/
noncomputable def klInf (Q : Measure 𝓧) (𝓜 : Set (Measure 𝓧)) : ℝ≥0∞ :=
  ⨅ P ∈ 𝓜, InformationTheory.klDiv Q P
/-- Definitional expansion of `klInf`. -/
theorem klInf_def (Q : Measure 𝓧) (𝓜 : Set (Measure 𝓧)) :
    klInf Q 𝓜 = ⨅ P ∈ 𝓜, InformationTheory.klDiv Q P := by rfl
/-- For any `P ∈ 𝓜`, `klInf Q 𝓜 ≤ InformationTheory.klDiv Q P`. -/
theorem klInf_le_klDiv {Q P : Measure 𝓧} {𝓜 : Set (Measure 𝓧)} (hP : P ∈ 𝓜) :
    klInf Q 𝓜 ≤ InformationTheory.klDiv Q P := biInf_le (InformationTheory.klDiv Q) hP

/-- Any admissible horizon `k ≥ 1` with positive survival mass bounds `pollakCADD` from below. -/
theorem condDelay_le_pollakCADD {P Q : Measure 𝓧} {T : (ℕ → 𝓧) → WithTop ℕ} {k : ℕ}
    (hk : 1 ≤ k) (hpos : changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0) :
    condDelay P Q T k ≤ pollakCADD P Q T := le_iSup₂_of_le k hk (le_iSup_of_le hpos le_rfl)
/-- For any `P ∈ 𝓜`, `pollakCADD P Q T` bounds `compositeCADD 𝓜 Q T` from below. -/
theorem pollakCADD_le_compositeCADD {𝓜 : Set (Measure 𝓧)} {P Q : Measure 𝓧} (hP : P ∈ 𝓜)
    (T : (ℕ → 𝓧) → WithTop ℕ) : pollakCADD P Q T ≤ compositeCADD 𝓜 Q T :=
  le_biSup (fun P' ↦ pollakCADD P' Q T) hP

/-- Conditional Markov lower bound for `condDelay`: for any `obsFiltration 𝓧`-stopping time `T`
and window length `f : ℕ`, `condDelay P Q T k` dominates `f` times the conditional probability of
surviving past `k + f - 1` given `{ω | k ≤ T ω}`. -/
theorem mul_div_le_condDelay {P Q : Measure 𝓧} {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) (k f : ℕ) :
    (f : ℝ≥0∞) * (changeLaw P Q k {ω | ((k + f : ℕ) : WithTop ℕ) ≤ T ω} /
        changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω}) ≤ condDelay P Q T k := by
  rw [condDelay_def, ← mul_div_assoc]; gcongr
  have hmeas : MeasurableSet {ω | ((k + f : ℕ) : WithTop ℕ) ≤ T ω} :=
    (obsFiltration 𝓧).le (k + f) _ (hT.measurableSet_ge (k + f))
  have hsub : {ω | ((k + f : ℕ) : WithTop ℕ) ≤ T ω} ⊆ {ω | (k : WithTop ℕ) ≤ T ω} := fun ω hω ↦
    (WithTop.coe_le_coe.mpr (Nat.le_add_right k f)).trans hω
  calc (f : ℝ≥0∞) * changeLaw P Q k {ω | ((k + f : ℕ) : WithTop ℕ) ≤ T ω}
      = ∫⁻ _ in {ω | ((k + f : ℕ) : WithTop ℕ) ≤ T ω}, (f : ℝ≥0∞) ∂changeLaw P Q k := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ ω in {ω | ((k + f : ℕ) : WithTop ℕ) ≤ T ω},
          postChangeDelay k (T ω) ∂changeLaw P Q k :=
          setLIntegral_mono' hmeas fun ω hω ↦ le_postChangeDelay_of_add_le hω
    _ ≤ ∫⁻ ω in {ω | (k : WithTop ℕ) ≤ T ω}, postChangeDelay k (T ω) ∂changeLaw P Q k :=
          lintegral_mono_set hsub

/-- Conditional Markov lower bound for `pollakCADD`: when `1 ≤ k` and `changeLaw P Q k` assigns
nonzero mass to `{ω | k ≤ T ω}`, `pollakCADD P Q T` dominates `f` times the conditional survival
probability at `k + f`. -/
theorem mul_div_le_pollakCADD {P Q : Measure 𝓧} {T : (ℕ → 𝓧) → WithTop ℕ} {k : ℕ}
    (hk : 1 ≤ k) (hpos : changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0)
    (hT : IsStoppingTime (obsFiltration 𝓧) T) (f : ℕ) :
    (f : ℝ≥0∞) * (changeLaw P Q k {ω | ((k + f : ℕ) : WithTop ℕ) ≤ T ω} /
        changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω}) ≤ pollakCADD P Q T :=
  (mul_div_le_condDelay hT k f).trans (condDelay_le_pollakCADD hk hpos)

end DelayAndARL

/-! ### 3. Near-minimizer selection and i.i.d. post-change log-likelihood ratios -/

section NearMinimizerAndLLR
variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- When `0 < klInf Q 𝓜 < ⊤` over a family `𝓜` of probability measures, for every `δ > 0` there
exists a near-minimizing pre-change law `P_δ ∈ 𝓜` with `0 < klDiv Q P_δ ≤ klInf Q 𝓜 + ofReal δ`,
`klDiv Q P_δ < ⊤`, `Q ≪ P_δ`, `Integrable (llr Q P_δ) Q`, and
`∫ x, llr Q P_δ x ∂Q = (klDiv Q P_δ).toReal`. -/
theorem exists_near_minimizer_klInf {𝓜 : Set (Measure 𝓧)} {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    (h𝓜 : ∀ P ∈ 𝓜, IsProbabilityMeasure P) (hpos : 0 < klInf Q 𝓜) (hfin : klInf Q 𝓜 < ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P_δ ∈ 𝓜, 0 < InformationTheory.klDiv Q P_δ ∧
      InformationTheory.klDiv Q P_δ ≤ klInf Q 𝓜 + ENNReal.ofReal δ ∧
      InformationTheory.klDiv Q P_δ < ⊤ ∧ Q ≪ P_δ ∧ Integrable (llr Q P_δ) Q ∧
      ∫ x, llr Q P_δ x ∂Q = (InformationTheory.klDiv Q P_δ).toReal := by
  have hlt : klInf Q 𝓜 < klInf Q 𝓜 + ENNReal.ofReal δ :=
    ENNReal.lt_add_right hfin.ne (ENNReal.ofReal_pos.mpr hδ).ne'
  rw [klInf_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨P_δ, hP_mem, hP_lt⟩ := hlt
  have _ : IsProbabilityMeasure P_δ := h𝓜 P_δ hP_mem
  have hP_pos : 0 < InformationTheory.klDiv Q P_δ := hpos.trans_le (klInf_le_klDiv hP_mem)
  have hP_fin : InformationTheory.klDiv Q P_δ < ⊤ :=
    hP_lt.trans_le (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩).le
  obtain ⟨h_ac, h_int⟩ := InformationTheory.klDiv_ne_top_iff.mp hP_fin.ne
  exact ⟨P_δ, hP_mem, hP_pos, hP_lt.le, hP_fin, h_ac, h_int,
    (InformationTheory.toReal_klDiv_of_measure_eq h_ac (by simp)).symm⟩

/-- Under `changeLaw P Q k`, the post-change log-likelihood ratio sequence
`j ↦ (ω ↦ llr Q P (ω (k - 1 + j)))` is mutually independent. -/
theorem iIndepFun_postChange_llr (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k : ℕ) :
    iIndepFun (fun j (ω : ℕ → 𝓧) ↦ llr Q P (ω (k - 1 + j))) (changeLaw P Q k) :=
  ((iIndepFun_coord_changeLaw P Q k).precomp (fun _ _ h ↦ Nat.add_left_cancel h)).comp
    (fun _ ↦ llr Q P) (fun _ ↦ measurable_llr Q P)

/-- Under `changeLaw P Q k`, each post-change log-likelihood ratio `ω ↦ llr Q P (ω (k - 1 + j))`
has the same distribution as `ω ↦ llr Q P (ω 0)` under `noChangeLaw Q`. -/
theorem identDistrib_postChange_llr_noChangeLaw (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k j : ℕ) :
    IdentDistrib (fun ω : ℕ → 𝓧 ↦ llr Q P (ω (k - 1 + j)))
      (fun ω : ℕ → 𝓧 ↦ llr Q P (ω 0)) (changeLaw P Q k) (noChangeLaw Q) where
  aemeasurable_fst := ((measurable_llr Q P).comp (measurable_pi_apply _)).aemeasurable
  aemeasurable_snd := ((measurable_llr Q P).comp (measurable_pi_apply 0)).aemeasurable
  map_eq := by
    change (changeLaw P Q k).map (llr Q P ∘ fun ω ↦ ω (k - 1 + j)) =
      (noChangeLaw Q).map (llr Q P ∘ fun ω ↦ ω 0)
    rw [← Measure.map_map (measurable_llr Q P) (measurable_pi_apply _),
      ← Measure.map_map (measurable_llr Q P) (measurable_pi_apply 0),
      map_coord_changeLaw_of_le P Q (by omega), map_coord_noChangeLaw]

/-- Under `changeLaw P Q k`, every post-change log-likelihood ratio `ω ↦ llr Q P (ω (k - 1 + j))`
is identically distributed with `ω ↦ llr Q P (ω (k - 1 + 0))`. -/
theorem identDistrib_postChange_llr (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k j : ℕ) :
    IdentDistrib (fun ω : ℕ → 𝓧 ↦ llr Q P (ω (k - 1 + j)))
      (fun ω : ℕ → 𝓧 ↦ llr Q P (ω (k - 1 + 0))) (changeLaw P Q k) (changeLaw P Q k) :=
  (identDistrib_postChange_llr_noChangeLaw P Q k j).trans
    (identDistrib_postChange_llr_noChangeLaw P Q k 0).symm

/-- If `llr Q P` is `Q`-integrable, then each post-change log-likelihood increment
`ω ↦ llr Q P (ω (k - 1 + j))` is integrable under `changeLaw P Q k`. -/
theorem integrable_postChange_llr {P Q : Measure 𝓧} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hint : Integrable (llr Q P) Q) (k j : ℕ) :
    Integrable (fun ω : ℕ → 𝓧 ↦ llr Q P (ω (k - 1 + j))) (changeLaw P Q k) := by
  have hint' : Integrable (llr Q P) ((changeLaw P Q k).map (fun ω : ℕ → 𝓧 ↦ ω (k - 1 + j))) := by
    rwa [map_coord_changeLaw_of_le P Q (by omega)]
  exact hint'.comp_measurable (measurable_pi_apply _)

/-- Under `Q ≪ P`, each post-change log-likelihood increment `ω ↦ llr Q P (ω (k - 1 + j))` has
expectation `(InformationTheory.klDiv Q P).toReal` under `changeLaw P Q k`. -/
theorem integral_postChange_llr {P Q : Measure 𝓧} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) (k j : ℕ) :
    ∫ ω, llr Q P (ω (k - 1 + j)) ∂changeLaw P Q k = (InformationTheory.klDiv Q P).toReal := by
  calc ∫ ω, llr Q P (ω (k - 1 + j)) ∂changeLaw P Q k
      = ∫ x, llr Q P x ∂(changeLaw P Q k).map (fun ω : ℕ → 𝓧 ↦ ω (k - 1 + j)) :=
          (integral_map (measurable_pi_apply _).aemeasurable
            (stronglyMeasurable_llr Q P).aestronglyMeasurable).symm
    _ = ∫ x, llr Q P x ∂Q := by rw [map_coord_changeLaw_of_le P Q (by omega)]
    _ = (InformationTheory.klDiv Q P).toReal :=
          (InformationTheory.toReal_klDiv_of_measure_eq hQP (by simp)).symm

/-- Combined i.i.d. characterization of the post-change log-likelihood increments under
`changeLaw P Q k` when `Q ≪ P` and `Integrable (llr Q P) Q`. -/
theorem postChange_llr_iid {P Q : Measure 𝓧} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (k : ℕ) (hQP : Q ≪ P) (hint : Integrable (llr Q P) Q) :
    iIndepFun (fun j (ω : ℕ → 𝓧) ↦ llr Q P (ω (k - 1 + j))) (changeLaw P Q k) ∧
      (∀ j, IdentDistrib (fun ω : ℕ → 𝓧 ↦ llr Q P (ω (k - 1 + j)))
        (fun ω : ℕ → 𝓧 ↦ llr Q P (ω 0)) (changeLaw P Q k) (noChangeLaw Q)) ∧
      (∀ j, IdentDistrib (fun ω : ℕ → 𝓧 ↦ llr Q P (ω (k - 1 + j)))
        (fun ω : ℕ → 𝓧 ↦ llr Q P (ω (k - 1 + 0))) (changeLaw P Q k) (changeLaw P Q k)) ∧
      (∀ j, Integrable (fun ω : ℕ → 𝓧 ↦ llr Q P (ω (k - 1 + j))) (changeLaw P Q k)) ∧
      (∀ j, ∫ ω, llr Q P (ω (k - 1 + j)) ∂changeLaw P Q k =
        (InformationTheory.klDiv Q P).toReal) :=
  ⟨iIndepFun_postChange_llr P Q k, identDistrib_postChange_llr_noChangeLaw P Q k,
    identDistrib_postChange_llr P Q k, integrable_postChange_llr hint k,
    integral_postChange_llr hQP k⟩

end NearMinimizerAndLLR

/-! ### 4. Prefix law equality and pre- and post-change independence -/

section PrefixIndependence

/-- The post-change window σ-algebra `σ(X_k, …, X_{k+m})` on `ℕ → 𝓧` generated by coordinates
`ω (k - 1 + j)` for `0 ≤ j ≤ m`. -/
@[instance_reducible]
def postChangeWindowSigma (𝓧 : Type*) [MeasurableSpace 𝓧] (k m : ℕ) :
    MeasurableSpace (ℕ → 𝓧) :=
  ⨆ (j : ℕ) (_ : j ≤ m), MeasurableSpace.comap (fun ω : ℕ → 𝓧 ↦ ω (k - 1 + j)) inferInstance
/-- Definitional expansion of `postChangeWindowSigma`. -/
theorem postChangeWindowSigma_def (𝓧 : Type*) [MeasurableSpace 𝓧] (k m : ℕ) :
    postChangeWindowSigma 𝓧 k m =
      ⨆ (j : ℕ) (_ : j ≤ m),
        MeasurableSpace.comap (fun ω : ℕ → 𝓧 ↦ ω (k - 1 + j)) inferInstance := by rfl

/-- The post-change tail σ-algebra `σ(X_k, X_{k+1}, …)` on `ℕ → 𝓧` generated by all coordinates
`ω (k - 1 + j)` for `j : ℕ`. -/
@[instance_reducible]
def postChangeTailSigma (𝓧 : Type*) [MeasurableSpace 𝓧] (k : ℕ) :
    MeasurableSpace (ℕ → 𝓧) :=
  ⨆ j : ℕ, MeasurableSpace.comap (fun ω : ℕ → 𝓧 ↦ ω (k - 1 + j)) inferInstance
/-- Definitional expansion of `postChangeTailSigma`. -/
theorem postChangeTailSigma_def (𝓧 : Type*) [MeasurableSpace 𝓧] (k : ℕ) :
    postChangeTailSigma 𝓧 k =
      ⨆ j : ℕ, MeasurableSpace.comap (fun ω : ℕ → 𝓧 ↦ ω (k - 1 + j)) inferInstance := by rfl

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- For `j ≤ m`, `ω ↦ ω (k - 1 + j)` is measurable in `postChangeWindowSigma 𝓧 k m`. -/
theorem measurable_postChangeWindowSigma_of_le {k m j : ℕ} (hj : j ≤ m) :
    Measurable[postChangeWindowSigma 𝓧 k m] (fun ω : ℕ → 𝓧 ↦ ω (k - 1 + j)) :=
  Measurable.mono (comap_measurable _) (le_iSup₂_of_le j hj le_rfl) le_rfl
/-- Monotonicity of `postChangeWindowSigma 𝓧 k m` in `m`. -/
theorem postChangeWindowSigma_mono {k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    postChangeWindowSigma 𝓧 k m₁ ≤ postChangeWindowSigma 𝓧 k m₂ :=
  biSup_mono fun _ hj ↦ hj.trans hm
/-- `postChangeWindowSigma 𝓧 k m` is contained in the product σ-algebra on `ℕ → 𝓧`. -/
theorem postChangeWindowSigma_le (k m : ℕ) :
    postChangeWindowSigma 𝓧 k m ≤ (inferInstance : MeasurableSpace (ℕ → 𝓧)) :=
  iSup₂_le fun j _ ↦ (measurable_pi_apply (k - 1 + j)).comap_le
/-- Every post-change coordinate `ω ↦ ω (k - 1 + j)` is measurable in `postChangeTailSigma 𝓧 k`. -/
theorem measurable_postChangeTailSigma (k j : ℕ) :
    Measurable[postChangeTailSigma 𝓧 k] (fun ω : ℕ → 𝓧 ↦ ω (k - 1 + j)) :=
  Measurable.mono (comap_measurable _) (le_iSup (fun j' ↦
    MeasurableSpace.comap (fun ω : ℕ → 𝓧 ↦ ω (k - 1 + j')) inferInstance) j) le_rfl
/-- Every finite window σ-algebra `postChangeWindowSigma 𝓧 k m` is contained in
`postChangeTailSigma 𝓧 k`. -/
theorem postChangeWindowSigma_le_postChangeTailSigma (k m : ℕ) :
    postChangeWindowSigma 𝓧 k m ≤ postChangeTailSigma 𝓧 k :=
  iSup₂_le fun j _ ↦ le_iSup
    (fun j' ↦ MeasurableSpace.comap (fun ω : ℕ → 𝓧 ↦ ω (k - 1 + j')) inferInstance) j
/-- `postChangeTailSigma 𝓧 k` is contained in the product σ-algebra on `ℕ → 𝓧`. -/
theorem postChangeTailSigma_le (k : ℕ) :
    postChangeTailSigma 𝓧 k ≤ (inferInstance : MeasurableSpace (ℕ → 𝓧)) :=
  iSup_le fun j ↦ (measurable_pi_apply (k - 1 + j)).comap_le

/-- Prefix law invariance: for every event `G` measurable in `obsFiltration 𝓧 (k - 1)`,
`changeLaw P Q k G = noChangeLaw P G`. -/
theorem changeLaw_eq_noChangeLaw_of_measurableSet (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k : ℕ) {G : Set (ℕ → 𝓧)}
    (hG : MeasurableSet[obsFiltration 𝓧 (k - 1)] G) :
    changeLaw P Q k G = noChangeLaw P G := by
  rw [obsFiltration_eq_piFinset_range] at hG; obtain ⟨S, hS, rfl⟩ := hG
  have hfun : (fun i : Finset.range (k - 1) ↦ if i.1 + 1 < k then P else Q) = fun _ ↦ P :=
    funext fun i ↦ ite_eq_left (by have := Finset.mem_range.mp i.2; omega)
  have h1 : (changeLaw P Q k).map (Finset.range (k - 1)).restrict =
      Measure.pi (fun _ : Finset.range (k - 1) ↦ P) := by
    rw [changeLaw_def, Measure.infinitePi_map_restrict, hfun]
  have h2 : (noChangeLaw P).map (Finset.range (k - 1)).restrict =
      Measure.pi (fun _ : Finset.range (k - 1) ↦ P) := by
    rw [noChangeLaw_def, Measure.infinitePi_map_restrict]
  rw [← Measure.map_apply (Finset.measurable_restrict _) hS,
    ← Measure.map_apply (Finset.measurable_restrict _) hS, h1, h2]

/-- Real-valued prefix law invariance on `obsFiltration 𝓧 (k - 1)`. -/
theorem changeLaw_real_eq_noChangeLaw_real_of_measurableSet (P Q : Measure 𝓧)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (k : ℕ) {G : Set (ℕ → 𝓧)}
    (hG : MeasurableSet[obsFiltration 𝓧 (k - 1)] G) :
    (changeLaw P Q k).real G = (noChangeLaw P).real G := by
  simp only [measureReal_def, changeLaw_eq_noChangeLaw_of_measurableSet P Q k hG]

/-- For any `obsFiltration 𝓧`-stopping time `T` and any `k : ℕ`, `{ω | (k : WithTop ℕ) ≤ T ω}` is
measurable in `obsFiltration 𝓧 (k - 1)`. -/
theorem measurableSet_le_stoppingTime_obsFiltration {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) (k : ℕ) :
    MeasurableSet[obsFiltration 𝓧 (k - 1)] {ω | (k : WithTop ℕ) ≤ T ω} := by
  cases k with
  | zero =>
    have huniv : {ω : ℕ → 𝓧 | ((0 : ℕ) : WithTop ℕ) ≤ T ω} = Set.univ := by ext ω; simp
    exact huniv ▸ @MeasurableSet.univ _ (obsFiltration 𝓧 0)
  | succ m =>
    have hcompl : {ω : ℕ → 𝓧 | ((m + 1 : ℕ) : WithTop ℕ) ≤ T ω} =
        {ω : ℕ → 𝓧 | T ω ≤ (m : WithTop ℕ)}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
      cases T ω with
      | top => simp
      | coe n => rw [← natCast_eq_some]; norm_cast
    rw [Nat.add_sub_cancel, hcompl]; exact (hT m).compl

/-- `changeLaw P Q k` and `noChangeLaw P` agree on `{ω | (k : WithTop ℕ) ≤ T ω}`. -/
theorem changeLaw_le_stoppingTime_eq_noChangeLaw (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) (k : ℕ) :
    changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} = noChangeLaw P {ω | (k : WithTop ℕ) ≤ T ω} :=
  changeLaw_eq_noChangeLaw_of_measurableSet P Q k
    (measurableSet_le_stoppingTime_obsFiltration hT k)
/-- Real-measure version of `changeLaw_le_stoppingTime_eq_noChangeLaw`. -/
theorem changeLaw_real_le_stoppingTime_eq_noChangeLaw_real (P Q : Measure 𝓧)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) (k : ℕ) :
    (changeLaw P Q k).real {ω | (k : WithTop ℕ) ≤ T ω} =
      (noChangeLaw P).real {ω | (k : WithTop ℕ) ≤ T ω} := by
  simp only [measureReal_def, changeLaw_le_stoppingTime_eq_noChangeLaw P Q hT k]

/-- Pre- and post-change tail independence: under `changeLaw P Q k`, `obsFiltration 𝓧 (k - 1)` is
independent of `postChangeTailSigma 𝓧 k`. -/
theorem indep_obsFiltration_postChangeTailSigma (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k : ℕ) :
    Indep (obsFiltration 𝓧 (k - 1)) (postChangeTailSigma 𝓧 k) (changeLaw P Q k) := by
  let m : ℕ → MeasurableSpace (ℕ → 𝓧) :=
    fun i ↦ MeasurableSpace.comap (fun ω : ℕ → 𝓧 ↦ ω i) inferInstance
  have hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (ℕ → 𝓧)) :=
    fun i ↦ (measurable_pi_apply i).comap_le
  have hdisj : Disjoint {i : ℕ | i < k - 1} {i : ℕ | k - 1 ≤ i} :=
    Set.disjoint_left.mpr fun _ hi₁ hi₂ ↦ not_le_of_gt (mem_ofPred.mp hi₁) (mem_ofPred.mp hi₂)
  have hind := indep_iSup_of_disjoint hm_le (iIndepFun_coord_changeLaw P Q k) hdisj
  refine indep_of_indep_of_le hind (by rw [obsFiltration_apply]; rfl) ?_
  rw [postChangeTailSigma_def]
  exact iSup_le fun j ↦ le_iSup₂_of_le (k - 1 + j) (Nat.le_add_right _ _) le_rfl

/-- Pre- and post-change window independence: under `changeLaw P Q k`, `obsFiltration 𝓧 (k - 1)` is
independent of `postChangeWindowSigma 𝓧 k m` for every window horizon `m : ℕ`. -/
theorem indep_obsFiltration_postChangeWindowSigma (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k m : ℕ) :
    Indep (obsFiltration 𝓧 (k - 1)) (postChangeWindowSigma 𝓧 k m) (changeLaw P Q k) :=
  indep_of_indep_of_le_right (indep_obsFiltration_postChangeTailSigma P Q k)
    (postChangeWindowSigma_le_postChangeTailSigma k m)

/-- Conditional probability invariance on `postChangeTailSigma 𝓧 k` given `{ω | k ≤ T ω}`. -/
theorem cond_changeLaw_eq_of_measurableSet_postChangeTailSigma {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) {k : ℕ} {E : Set (ℕ → 𝓧)}
    (hE : MeasurableSet[postChangeTailSigma 𝓧 k] E)
    (hpos : changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0) :
    changeLaw P Q k (E ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
        changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} = changeLaw P Q k E := by
  have hind : IndepSet E {ω | (k : WithTop ℕ) ≤ T ω} (changeLaw P Q k) :=
    (indep_iff_forall_indepSet (changeLaw P Q k)).mp
      (indep_obsFiltration_postChangeTailSigma P Q k).symm E _ hE
      (measurableSet_le_stoppingTime_obsFiltration hT k)
  rw [hind.measure_inter_eq_mul]
  exact ENNReal.mul_div_cancel_right hpos (measure_ne_top (changeLaw P Q k) _)
/-- Real-measure ratio version of `cond_changeLaw_eq_of_measurableSet_postChangeTailSigma`. -/
theorem cond_changeLaw_real_eq_of_measurableSet_postChangeTailSigma {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) {k : ℕ} {E : Set (ℕ → 𝓧)}
    (hE : MeasurableSet[postChangeTailSigma 𝓧 k] E)
    (hpos : changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0) :
    (changeLaw P Q k).real (E ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
        (changeLaw P Q k).real {ω | (k : WithTop ℕ) ≤ T ω} = (changeLaw P Q k).real E := by
  simp only [measureReal_def, ← ENNReal.toReal_div,
    cond_changeLaw_eq_of_measurableSet_postChangeTailSigma hT hE hpos]

/-- Conditional probability invariance on `postChangeWindowSigma 𝓧 k m` given `{ω | k ≤ T ω}`. -/
theorem cond_changeLaw_eq_of_measurableSet_postChangeWindowSigma {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) {k m : ℕ} {E : Set (ℕ → 𝓧)}
    (hE : MeasurableSet[postChangeWindowSigma 𝓧 k m] E)
    (hpos : changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0) :
    changeLaw P Q k (E ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
        changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} = changeLaw P Q k E :=
  cond_changeLaw_eq_of_measurableSet_postChangeTailSigma hT
    (postChangeWindowSigma_le_postChangeTailSigma k m E hE) hpos
/-- Real-measure ratio version of `cond_changeLaw_eq_of_measurableSet_postChangeWindowSigma`. -/
theorem cond_changeLaw_real_eq_of_measurableSet_postChangeWindowSigma {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) {k m : ℕ} {E : Set (ℕ → 𝓧)}
    (hE : MeasurableSet[postChangeWindowSigma 𝓧 k m] E)
    (hpos : changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} ≠ 0) :
    (changeLaw P Q k).real (E ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
        (changeLaw P Q k).real {ω | (k : WithTop ℕ) ≤ T ω} = (changeLaw P Q k).real E :=
  cond_changeLaw_real_eq_of_measurableSet_postChangeTailSigma hT
    (postChangeWindowSigma_le_postChangeTailSigma k m E hE) hpos

end PrefixIndependence

/-! ### 5. Extended-real log-likelihood ratios and finite-horizon and stopped densities -/

section LikelihoodRatiosAndDensities
variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Extended-real single-step log-likelihood ratio `ENNReal.log (Q.rnDeriv P x)` in `EReal`,
evaluating to `⊥` where `Q.rnDeriv P x = 0`. -/
noncomputable def stepLogLR (Q P : Measure 𝓧) (x : 𝓧) : EReal := ENNReal.log (Q.rnDeriv P x)
/-- Definitional expansion of `stepLogLR`. -/
theorem stepLogLR_def (Q P : Measure 𝓧) (x : 𝓧) :
    stepLogLR Q P x = ENNReal.log (Q.rnDeriv P x) := by rfl
/-- `stepLogLR Q P` is measurable. -/
@[fun_prop] theorem measurable_stepLogLR (Q P : Measure 𝓧) : Measurable (stepLogLR Q P) :=
  (Q.measurable_rnDeriv P).ennreal_log
@[simp, grind =] theorem exp_stepLogLR (Q P : Measure 𝓧) (x : 𝓧) :
    EReal.exp (stepLogLR Q P x) = Q.rnDeriv P x := ENNReal.exp_log (Q.rnDeriv P x)
/-- Under `Q ≪ P` for σ-finite measures, `stepLogLR Q P` agrees `Q`-almost everywhere with
`(llr Q P x : EReal)`. -/
theorem ae_stepLogLR_eq_coe_llr {Q P : Measure 𝓧} [SigmaFinite Q] [SigmaFinite P] (hQP : Q ≪ P) :
    ∀ᵐ x ∂Q, stepLogLR Q P x = (llr Q P x : EReal) := by
  filter_upwards [Measure.rnDeriv_pos hQP, hQP.ae_le (Measure.rnDeriv_lt_top Q P)] with x hpos htop
  rw [stepLogLR_def, llr_def, ENNReal.log_pos_real hpos.ne' htop.ne]

/-- Extended-real cumulative post-change log-likelihood ratio `L_{k:n}(ω)` over 1-indexed steps
`i ∈ Finset.Icc k n` (evaluating `ω (i - 1)` for `1 ≤ k`, and `0` when `k = 0` or `n < k`). -/
noncomputable def cumLogLR (Q P : Measure 𝓧) (k n : ℕ) (ω : ℕ → 𝓧) : EReal :=
  if 1 ≤ k then ∑ i ∈ Finset.Icc k n, stepLogLR Q P (ω (i - 1)) else 0
/-- Definitional expansion of `cumLogLR`. -/
theorem cumLogLR_def (Q P : Measure 𝓧) (k n : ℕ) (ω : ℕ → 𝓧) : cumLogLR Q P k n ω =
    if 1 ≤ k then ∑ i ∈ Finset.Icc k n, stepLogLR Q P (ω (i - 1)) else 0 := by rfl
@[simp, grind =] theorem cumLogLR_zero_left (Q P : Measure 𝓧) (n : ℕ) (ω : ℕ → 𝓧) :
    cumLogLR Q P 0 n ω = 0 := by simp [cumLogLR_def]
@[simp, grind =] theorem cumLogLR_zero_right (Q P : Measure 𝓧) (k : ℕ) (ω : ℕ → 𝓧) :
    cumLogLR Q P k 0 ω = 0 := by
  rw [cumLogLR_def]; split_ifs with hk
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · rfl
/-- For `1 ≤ k`, `cumLogLR Q P k n ω` sums `stepLogLR Q P (ω (i - 1))` over `Finset.Icc k n`. -/
theorem cumLogLR_of_one_le (Q P : Measure 𝓧) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (ω : ℕ → 𝓧) :
    cumLogLR Q P k n ω = ∑ i ∈ Finset.Icc k n, stepLogLR Q P (ω (i - 1)) := ite_eq_left hk
/-- For `n < k`, `cumLogLR Q P k n ω = 0`. -/
theorem cumLogLR_of_lt (Q P : Measure 𝓧) {k n : ℕ} (hkn : n < k) (ω : ℕ → 𝓧) :
    cumLogLR Q P k n ω = 0 := by
  rw [cumLogLR_def]; split_ifs
  · rw [Finset.Icc_eq_empty (not_le.mpr hkn), Finset.sum_empty]
  · rfl

private lemma ereal_exp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    EReal.exp (∑ i ∈ s, f i) = ∏ i ∈ s, EReal.exp (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, EReal.exp_add, ih, Finset.prod_cons]
private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ih, EReal.coe_add]
private lemma ae_all_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {p : ι → Ω → Prop} (hp : ∀ i ∈ s, ∀ᵐ ω ∂μ, p i ω) : ∀ᵐ ω ∂μ, ∀ i ∈ s, p i ω := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    filter_upwards [hp a (Finset.mem_cons_self a s),
      ih fun i hi ↦ hp i (Finset.mem_cons_of_mem hi)] with ω ha' hs' i hi
    exact (Finset.mem_cons.mp hi).elim (fun h ↦ h ▸ ha') (hs' i)

/-- For `1 ≤ k`, `EReal.exp (cumLogLR Q P k n ω)` equals
`∏ i ∈ Finset.Icc k n, Q.rnDeriv P (ω (i - 1))`. -/
theorem exp_cumLogLR_eq_prod (Q P : Measure 𝓧) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (ω : ℕ → 𝓧) :
    EReal.exp (cumLogLR Q P k n ω) = ∏ i ∈ Finset.Icc k n, Q.rnDeriv P (ω (i - 1)) := by
  rw [cumLogLR_of_one_le Q P hk, ereal_exp_finset_sum]; simp only [exp_stepLogLR]
/-- Piecewise form of `EReal.exp (cumLogLR Q P k n ω)` for `1 ≤ k`. -/
theorem exp_cumLogLR (Q P : Measure 𝓧) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (ω : ℕ → 𝓧) :
    EReal.exp (cumLogLR Q P k n ω) =
      if n < k then 1 else ∏ i ∈ Finset.Icc k n, Q.rnDeriv P (ω (i - 1)) := by
  rw [exp_cumLogLR_eq_prod Q P hk]; split_ifs with hnk
  · rw [Finset.Icc_eq_empty (not_le.mpr hnk), Finset.prod_empty]
  · rfl
/-- Almost-everywhere form of `exp_cumLogLR` under `noChangeLaw P`. -/
theorem ae_exp_cumLogLR (Q P : Measure 𝓧) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∀ᵐ ω ∂noChangeLaw P, EReal.exp (cumLogLR Q P k n ω) =
      if n < k then 1 else ∏ i ∈ Finset.Icc k n, Q.rnDeriv P (ω (i - 1)) :=
  Eventually.of_forall (exp_cumLogLR Q P hk n)

/-- For every `k` and `n`, `cumLogLR Q P k n` is measurable with respect to `obsFiltration 𝓧 n`. -/
theorem measurable_cumLogLR_obsFiltration (Q P : Measure 𝓧) (k n : ℕ) :
    Measurable[obsFiltration 𝓧 n] (cumLogLR Q P k n) := by
  by_cases hk : 1 ≤ k
  · have h_eq : cumLogLR Q P k n =
        fun ω ↦ ENNReal.log (∏ i ∈ Finset.Icc k n, Q.rnDeriv P (ω (i - 1))) := by
      ext ω; rw [← exp_cumLogLR_eq_prod Q P hk n ω, EReal.log_exp]
    rw [h_eq]; refine Measurable.ennreal_log (Finset.measurable_prod (Finset.Icc k n) fun i hi ↦ ?_)
    obtain ⟨hik, hin⟩ := Finset.mem_Icc.mp hi
    exact (Q.measurable_rnDeriv P).comp (measurable_obsFiltration_of_lt (by omega))
  · have h0 : cumLogLR Q P k n = fun _ ↦ 0 := by ext ω; rw [cumLogLR_def, ite_eq_right hk]
    rw [h0]; exact measurable_const

/-- For `1 ≤ k` and `n ≤ k + m`, `cumLogLR Q P k n` is measurable in
`postChangeWindowSigma 𝓧 k m`. -/
theorem measurable_cumLogLR_postChangeWindowSigma (Q P : Measure 𝓧) {k n m : ℕ} (hk : 1 ≤ k)
    (hnm : n ≤ k + m) :
    Measurable[postChangeWindowSigma 𝓧 k m] (cumLogLR Q P k n) := by
  have h_eq : cumLogLR Q P k n =
      fun ω ↦ ENNReal.log (∏ i ∈ Finset.Icc k n, Q.rnDeriv P (ω (i - 1))) := by
    ext ω; rw [← exp_cumLogLR_eq_prod Q P hk n ω, EReal.log_exp]
  rw [h_eq]; refine Measurable.ennreal_log (Finset.measurable_prod (Finset.Icc k n) fun i hi ↦ ?_)
  obtain ⟨hik, hin⟩ := Finset.mem_Icc.mp hi
  have hidx : i - 1 = k - 1 + (i - k) := by omega
  simp only [hidx]
  exact (Q.measurable_rnDeriv P).comp (measurable_postChangeWindowSigma_of_le (by omega))

/-- Under `changeLaw P Q k` with `1 ≤ k` and `Q ≪ P`, `cumLogLR Q P k n` agrees almost everywhere
with `((∑ i ∈ Finset.Icc k n, llr Q P (ω (i - 1)) : ℝ) : EReal)`. -/
theorem ae_cumLogLR_eq_sum_llr {P Q : Measure 𝓧} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∀ᵐ ω ∂changeLaw P Q k,
      cumLogLR Q P k n ω = ((∑ i ∈ Finset.Icc k n, llr Q P (ω (i - 1)) : ℝ) : EReal) := by
  have hstep : ∀ i ∈ Finset.Icc k n,
      ∀ᵐ ω ∂changeLaw P Q k, stepLogLR Q P (ω (i - 1)) = (llr Q P (ω (i - 1)) : EReal) := by
    intro i hi
    have hae_map : ∀ᵐ x ∂(changeLaw P Q k).map (fun ω : ℕ → 𝓧 ↦ ω (i - 1)),
        stepLogLR Q P x = (llr Q P x : EReal) := by
      rw [map_coord_changeLaw_of_le P Q (by have := (Finset.mem_Icc.mp hi).1; omega)]
      exact ae_stepLogLR_eq_coe_llr hQP
    exact ae_of_ae_map (measurable_pi_apply (i - 1)).aemeasurable hae_map
  filter_upwards [ae_all_finset (Finset.Icc k n) hstep] with ω hω
  rw [cumLogLR_of_one_le Q P hk, Finset.sum_congr rfl hω, ereal_coe_finset_sum]

/-- Stopped cumulative log-likelihood ratio `L_{k, T}(ω)`, equal to `cumLogLR Q P k n ω` when
`T ω = (n : WithTop ℕ)` and `0` when `T ω = ⊤`. -/
noncomputable def stoppedCumLogLR (Q P : Measure 𝓧) (k : ℕ) (T : (ℕ → 𝓧) → WithTop ℕ)
    (ω : ℕ → 𝓧) : EReal :=
  match T ω with | ⊤ => 0 | (n : ℕ) => cumLogLR Q P k n ω
/-- Definitional expansion of `stoppedCumLogLR`. -/
theorem stoppedCumLogLR_def (Q P : Measure 𝓧) (k : ℕ) (T : (ℕ → 𝓧) → WithTop ℕ) (ω : ℕ → 𝓧) :
    stoppedCumLogLR Q P k T ω =
      match T ω with | ⊤ => 0 | (n : ℕ) => cumLogLR Q P k n ω := by rfl
/-- On `{ω | T ω = ⊤}`, `stoppedCumLogLR Q P k T ω = 0`. -/
theorem stoppedCumLogLR_of_eq_top (Q P : Measure 𝓧) (k : ℕ) {T : (ℕ → 𝓧) → WithTop ℕ}
    {ω : ℕ → 𝓧} (hT : T ω = ⊤) : stoppedCumLogLR Q P k T ω = 0 := by rw [stoppedCumLogLR_def, hT]
/-- On `{ω | T ω = (n : WithTop ℕ)}`, `stoppedCumLogLR Q P k T ω = cumLogLR Q P k n ω`. -/
theorem stoppedCumLogLR_of_eq_coe (Q P : Measure 𝓧) (k : ℕ) {T : (ℕ → 𝓧) → WithTop ℕ}
    {n : ℕ} {ω : ℕ → 𝓧} (hT : T ω = (n : WithTop ℕ)) :
    stoppedCumLogLR Q P k T ω = cumLogLR Q P k n ω := by
  rw [stoppedCumLogLR_def, hT, natCast_eq_some]

/-- `stoppedCumLogLR Q P k T` agrees with `stoppedValue (cumLogLR Q P k) T` off `{ω | T ω = ⊤}`
and equals `0` on `{ω | T ω = ⊤}`. -/
theorem stoppedCumLogLR_eq_piecewise_stoppedValue (Q P : Measure 𝓧) (k : ℕ)
    (T : (ℕ → 𝓧) → WithTop ℕ) : stoppedCumLogLR Q P k T =
      Set.piecewise {ω | T ω = ⊤} (fun _ ↦ (0 : EReal)) (stoppedValue (cumLogLR Q P k) T) := by
  ext ω; by_cases htop : T ω = ⊤
  · rw [Set.piecewise_eq_of_mem _ _ _ htop, stoppedCumLogLR_of_eq_top Q P k htop]
  · rw [Set.piecewise_eq_of_notMem _ _ _ htop]
    lift T ω to ℕ using htop with n hn
    rw [stoppedCumLogLR_of_eq_coe Q P k (by rw [← hn, natCast_eq_some])]
    change cumLogLR Q P k n ω = cumLogLR Q P k (T ω).untopA ω; rw [← hn]; rfl

private lemma prod_range_step_density_eq_exp_cumLogLR (Q P : Measure 𝓧) {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (ω : ℕ → 𝓧) :
    (∏ j ∈ Finset.range n, (if j + 1 < k then (1 : ℝ≥0∞) else Q.rnDeriv P (ω j))) =
      EReal.exp (cumLogLR Q P k n ω) := by
  rw [exp_cumLogLR_eq_prod Q P hk]
  by_cases hnk : n < k
  · rw [Finset.Icc_eq_empty (not_le.mpr hnk), Finset.prod_empty]
    exact Finset.prod_eq_one fun j hj ↦ ite_eq_left (by have := Finset.mem_range.mp hj; omega)
  · push Not at hnk
    have hsplit : Finset.range n = Finset.range (k - 1) ∪ Finset.Ico (k - 1) n := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k - 1)) (Finset.Ico (k - 1) n) :=
      Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
        not_le_of_gt (Finset.mem_range.mp hj₁) (Finset.mem_Ico.mp hj₂).1
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_eq_one (s := Finset.range (k - 1))
      (fun j hj ↦ ite_eq_left (by have := Finset.mem_range.mp hj; omega)), one_mul]
    refine Finset.prod_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, ?_, by have := (Finset.mem_Icc.mp hi).1; omega⟩) (fun j hj ↦ ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hj
      rw [ite_eq_right (not_lt.mpr (by omega)), Nat.add_sub_cancel]

/-- Finite-horizon change-of-measure formula: when `1 ≤ k` and `Q ≪ P`, for every event `A`
measurable in `obsFiltration 𝓧 n`,
`changeLaw P Q k A = ∫⁻ ω in A, EReal.exp (cumLogLR Q P k n ω) ∂noChangeLaw P`. -/
theorem changeLaw_eq_setLIntegral_exp_cumLogLR {P Q : Measure 𝓧} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P) {n : ℕ} {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[obsFiltration 𝓧 n] A) :
    changeLaw P Q k A = ∫⁻ ω in A, EReal.exp (cumLogLR Q P k n ω) ∂noChangeLaw P := by
  let d : ℕ → 𝓧 → ℝ≥0∞ := fun j x ↦ if j + 1 < k then 1 else Q.rnDeriv P x
  have hd_meas : ∀ j, Measurable (d j) := fun j ↦ by
    dsimp [d]; split_ifs; exacts [measurable_const, Q.measurable_rnDeriv P]
  let R : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ EReal.exp (cumLogLR Q P k n ω)
  have hR_eq : R = fun ω ↦ ∏ j ∈ Finset.range n, d j (ω j) := by
    ext ω; exact (prod_range_step_density_eq_exp_cumLogLR Q P hk n ω).symm
  have hmap_eq : ((noChangeLaw P).withDensity R).map (Finset.range n).restrict =
      (changeLaw P Q k).map (Finset.range n).restrict := by
    rw [changeLaw_def, Measure.infinitePi_map_restrict]
    refine (Measure.pi_eq (μ := fun i : Finset.range n ↦ if i.1 + 1 < k then P else Q)
      fun t ht ↦ ?_).symm
    rw [Measure.map_apply (Finset.measurable_restrict _) (.univ_pi ht),
      withDensity_apply _ ((MeasurableSet.univ_pi ht).preimage (Finset.measurable_restrict _)),
      ← lintegral_indicator ((MeasurableSet.univ_pi ht).preimage (Finset.measurable_restrict _))]
    let t' : ℕ → Set 𝓧 := fun j ↦ if hj : j ∈ Finset.range n then t ⟨j, hj⟩ else Set.univ
    have ht'_meas : ∀ j, MeasurableSet (t' j) := fun j ↦ by
      dsimp [t']; split_ifs with hj; exacts [ht ⟨j, hj⟩, MeasurableSet.univ]
    have hind_eq : ((Finset.range n).restrict ⁻¹' Set.univ.pi t).indicator R =
        fun ω ↦ ∏ j ∈ Finset.range n, (t' j).indicator (d j) (ω j) := by
      ext ω; by_cases hω : ω ∈ (Finset.range n).restrict ⁻¹' Set.univ.pi t
      · rw [Set.indicator_of_mem hω, hR_eq]; refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hmem : ω j ∈ t' j := by
          rw [show t' j = t ⟨j, hj⟩ from dite_eq_left hj]; exact hω ⟨j, hj⟩ (Set.mem_univ _)
        rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hω]; rw [Set.mem_preimage, Set.mem_pi] at hω; push Not at hω
        obtain ⟨⟨j₀, hj₀⟩, _, hj₀_not⟩ := hω
        have hnot : ω j₀ ∉ t' j₀ := by rwa [show t' j₀ = t ⟨j₀, hj₀⟩ from dite_eq_left hj₀]
        exact (Finset.prod_eq_zero hj₀ (Set.indicator_of_notMem hnot _)).symm
    rw [hind_eq]
    have hindep : iIndepFun (fun j (ω : ℕ → 𝓧) ↦ (t' j).indicator (d j) (ω j)) (noChangeLaw P) :=
      (iIndepFun_coord_noChangeLaw P).comp (fun j ↦ (t' j).indicator (d j))
        (fun j ↦ (hd_meas j).indicator (ht'_meas j))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _ hindep
      (fun j ↦ ((hd_meas j).indicator (ht'_meas j)).comp (measurable_pi_apply j)),
      ← Finset.prod_attach (Finset.range n), Finset.univ_eq_attach]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hlin : ∫⁻ ω, (t' j.1).indicator (d j.1) (ω j.1) ∂noChangeLaw P =
        ∫⁻ x in t' j.1, d j.1 x ∂P := by
      calc ∫⁻ ω, (t' j.1).indicator (d j.1) (ω j.1) ∂noChangeLaw P
          = ∫⁻ x, (t' j.1).indicator (d j.1) x ∂(noChangeLaw P).map (fun ω ↦ ω j.1) :=
              (lintegral_map ((hd_meas j.1).indicator (ht'_meas j.1))
                (measurable_pi_apply j.1)).symm
        _ = ∫⁻ x in t' j.1, d j.1 x ∂P := by
              rw [map_coord_noChangeLaw, lintegral_indicator (ht'_meas j.1)]
    rw [hlin, show t' j.1 = t j from dite_eq_left j.2]; dsimp [d]; split_ifs
    · simp
    · exact Measure.setLIntegral_rnDeriv hQP (t j)
  have hA_amb : MeasurableSet A := (obsFiltration 𝓧).le n A hA
  rw [obsFiltration_eq_piFinset_range] at hA; obtain ⟨S, hS, rfl⟩ := hA
  rw [← Measure.map_apply (Finset.measurable_restrict _) hS, ← hmap_eq,
    Measure.map_apply (Finset.measurable_restrict _) hS, ← withDensity_apply R hA_amb]

/-- Trimmed measure identity at horizon `n`: for `1 ≤ k` and `Q ≪ P`,
`(changeLaw P Q k).trim ((obsFiltration 𝓧).le n)` equals
`((noChangeLaw P).trim ((obsFiltration 𝓧).le n)).withDensity` of the piecewise likelihood ratio. -/
theorem trim_changeLaw_eq_withDensity {P Q : Measure 𝓧} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P) (n : ℕ) :
    (changeLaw P Q k).trim ((obsFiltration 𝓧).le n) =
      ((noChangeLaw P).trim ((obsFiltration 𝓧).le n)).withDensity
        (fun ω ↦ if n < k then 1 else EReal.exp (cumLogLR Q P k n ω)) := by
  let g : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ if n < k then 1 else EReal.exp (cumLogLR Q P k n ω)
  have hg_eq : g = fun ω ↦ EReal.exp (cumLogLR Q P k n ω) := by
    ext ω; dsimp [g]; split_ifs with hnk
    · rw [cumLogLR_of_lt Q P hnk, EReal.exp_zero]
    · rfl
  have hg_meas : Measurable[obsFiltration 𝓧 n] g :=
    hg_eq ▸ (measurable_cumLogLR_obsFiltration Q P k n).ereal_exp
  rw [← trim_withDensity ((obsFiltration 𝓧).le n) hg_meas]
  refine @Measure.ext _ (obsFiltration 𝓧 n) _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq ((obsFiltration 𝓧).le n) hA,
    trim_measurableSet_eq ((obsFiltration 𝓧).le n) hA,
    withDensity_apply _ ((obsFiltration 𝓧).le n A hA), hg_eq]
  exact changeLaw_eq_setLIntegral_exp_cumLogLR hk hQP hA

/-- Finite-horizon absolute continuity of `changeLaw P Q k` with respect to `noChangeLaw P` on
`obsFiltration 𝓧 n` when `1 ≤ k` and `Q ≪ P`. -/
theorem absolutelyContinuous_trim_changeLaw {P Q : Measure 𝓧} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P) (n : ℕ) :
    (changeLaw P Q k).trim ((obsFiltration 𝓧).le n) ≪
      (noChangeLaw P).trim ((obsFiltration 𝓧).le n) := by
  rw [trim_changeLaw_eq_withDensity hk hQP n]; exact withDensity_absolutelyContinuous _ _

/-- Finite-horizon Radon–Nikodym derivative of `changeLaw P Q k` with respect to `noChangeLaw P`
on `obsFiltration 𝓧 n` when `1 ≤ k` and `Q ≪ P`. -/
theorem rnDeriv_trim_changeLaw {P Q : Measure 𝓧} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P) (n : ℕ) :
    ((changeLaw P Q k).trim ((obsFiltration 𝓧).le n)).rnDeriv
        ((noChangeLaw P).trim ((obsFiltration 𝓧).le n)) =ᵐ[(noChangeLaw P).trim
          ((obsFiltration 𝓧).le n)]
      fun ω ↦ if n < k then 1 else EReal.exp (cumLogLR Q P k n ω) := by
  have hg_meas : Measurable[obsFiltration 𝓧 n]
      (fun ω ↦ if n < k then (1 : ℝ≥0∞) else EReal.exp (cumLogLR Q P k n ω)) := by
    split_ifs
    · exact measurable_const
    · exact (measurable_cumLogLR_obsFiltration Q P k n).ereal_exp
  rw [trim_changeLaw_eq_withDensity hk hQP n]
  exact @Measure.rnDeriv_withDensity _ (obsFiltration 𝓧 n)
    ((noChangeLaw P).trim ((obsFiltration 𝓧).le n)) _ _ hg_meas

private lemma measurableSet_ne_top_stopped {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) :
    MeasurableSet[hT.measurableSpace] {ω | T ω ≠ ⊤} := by
  have heq : {ω : ℕ → 𝓧 | T ω ≠ ⊤} = ⋃ n : ℕ, {ω | T ω = (n : WithTop ℕ)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    cases T ω with
    | top => simp
    | coe n => rw [← natCast_eq_some]; exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ WithTop.coe_ne_top⟩
  exact heq ▸ MeasurableSet.iUnion fun n ↦ hT.measurableSet_eq' n

/-- Stopped σ-algebra measurability of `stoppedCumLogLR Q P k T`. -/
theorem measurable_stoppedCumLogLR (Q P : Measure 𝓧) (k : ℕ) {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) :
    Measurable[hT.measurableSpace] (stoppedCumLogLR Q P k T) := by
  rw [stoppedCumLogLR_eq_piecewise_stoppedValue]
  have hadp : StronglyAdapted (obsFiltration 𝓧) (cumLogLR Q P k) := fun n ↦
    (measurable_cumLogLR_obsFiltration Q P k n).stronglyMeasurable
  have htop_meas : MeasurableSet[hT.measurableSpace] {ω | T ω = ⊤} := by
    have heq : {ω : ℕ → 𝓧 | T ω = ⊤} = {ω | T ω ≠ ⊤}ᶜ := by ext ω; simp
    exact heq ▸ (measurableSet_ne_top_stopped hT).compl
  let _ : MeasurableSpace (ℕ → 𝓧) := hT.measurableSpace
  exact Measurable.piecewise htop_meas measurable_const
    (measurable_stoppedValue hadp.isStronglyProgressive_of_discrete hT)

/-- For any `obsFiltration 𝓧`-stopping time `T` and `c : EReal`,
`{ω | stoppedCumLogLR Q P k T ω ≤ c}` belongs to `hT.measurableSpace`. -/
theorem measurableSet_stoppedCumLogLR_le (Q P : Measure 𝓧) (k : ℕ) {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) (c : EReal) :
    MeasurableSet[hT.measurableSpace] {ω | stoppedCumLogLR Q P k T ω ≤ c} :=
  measurableSet_Iic.preimage (measurable_stoppedCumLogLR Q P k hT)
/-- For any `obsFiltration 𝓧`-stopping time `T` and `c : EReal`,
`{ω | c < stoppedCumLogLR Q P k T ω}` belongs to `hT.measurableSpace`. -/
theorem measurableSet_lt_stoppedCumLogLR (Q P : Measure 𝓧) (k : ℕ) {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) (c : EReal) :
    MeasurableSet[hT.measurableSpace] {ω | c < stoppedCumLogLR Q P k T ω} :=
  measurableSet_Ioi.preimage (measurable_stoppedCumLogLR Q P k hT)
/-- The detection-window event `{ω | k ≤ T ω ∧ T ω ≤ k + f - 1}` belongs to `hT.measurableSpace`. -/
theorem measurableSet_stoppingTime_mem_window {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) (k f : ℕ) :
    MeasurableSet[hT.measurableSpace]
      {ω | (k : WithTop ℕ) ≤ T ω ∧ T ω ≤ ((k + f - 1 : ℕ) : WithTop ℕ)} :=
  (hT.measurableSet_ge' k).inter (hT.measurableSet_le' (k + f - 1))
/-- The survival event `{ω | (k : WithTop ℕ) ≤ T ω}` belongs to `hT.measurableSpace`. -/
theorem measurableSet_le_stoppingTime_stopped {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (obsFiltration 𝓧) T) (k : ℕ) :
    MeasurableSet[hT.measurableSpace] {ω | (k : WithTop ℕ) ≤ T ω} := hT.measurableSet_ge' k

/-- General stopped change-of-measure formula on `A ∩ {ω | T ω ≠ ⊤}` for
`A ∈ hT.measurableSpace`. -/
theorem changeLaw_inter_ne_top_eq_setLIntegral_exp_stoppedCumLogLR {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[hT.measurableSpace] A) :
    changeLaw P Q k (A ∩ {ω | T ω ≠ ⊤}) =
      ∫⁻ ω in A ∩ {ω | T ω ≠ ⊤}, EReal.exp (stoppedCumLogLR Q P k T ω) ∂noChangeLaw P := by
  let S : ℕ → Set (ℕ → 𝓧) := fun n ↦ A ∩ {ω | T ω = (n : WithTop ℕ)}
  have hS_meas_n (n : ℕ) : MeasurableSet[obsFiltration 𝓧 n] (S n) :=
    (hT.measurableSet_inter_eq_iff A n).mp (hA.inter (hT.measurableSet_eq' n))
  have hS_meas (n : ℕ) : MeasurableSet (S n) := (obsFiltration 𝓧).le n _ (hS_meas_n n)
  have hS_disj : Pairwise (Disjoint on S) := fun _ _ hmn ↦
    Set.disjoint_left.mpr fun _ hm hn ↦ hmn (WithTop.coe_injective (hm.2.symm.trans hn.2))
  have hUnion : (⋃ n : ℕ, S n) = A ∩ {ω | T ω ≠ ⊤} := by
    ext ω; simp only [S, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    cases T ω with
    | top => simp
    | coe n =>
      rw [← natCast_eq_some]
      exact ⟨fun ⟨_, ha, _⟩ ↦ ⟨ha, WithTop.coe_ne_top⟩, fun ⟨ha, _⟩ ↦ ⟨n, ha, rfl⟩⟩
  rw [← hUnion, measure_iUnion hS_disj hS_meas,
    lintegral_iUnion hS_meas hS_disj (fun ω ↦ EReal.exp (stoppedCumLogLR Q P k T ω))]
  refine tsum_congr fun n ↦ ?_; rw [changeLaw_eq_setLIntegral_exp_cumLogLR hk hQP (hS_meas_n n)]
  exact setLIntegral_congr_fun (hS_meas n) fun ω hω ↦
    congrArg EReal.exp (stoppedCumLogLR_of_eq_coe Q P k hω.2).symm

/-- Stopped change-of-measure formula for `A ∈ hT.measurableSpace` with `A ⊆ {ω | T ω ≠ ⊤}`. -/
theorem changeLaw_eq_setLIntegral_exp_stoppedCumLogLR {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[hT.measurableSpace] A) (hA_sub : A ⊆ {ω | T ω ≠ ⊤}) :
    changeLaw P Q k A = ∫⁻ ω in A, EReal.exp (stoppedCumLogLR Q P k T ω) ∂noChangeLaw P := by
  simpa only [Set.inter_eq_self_of_subset_left hA_sub] using
    changeLaw_inter_ne_top_eq_setLIntegral_exp_stoppedCumLogLR hk hQP hT hA

private lemma integrable_and_integral_indicator_stopped {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[hT.measurableSpace] A) (hA_sub : A ⊆ {ω | T ω ≠ ⊤}) :
    Integrable (A.indicator fun ω ↦ (EReal.exp (stoppedCumLogLR Q P k T ω)).toReal)
        (noChangeLaw P) ∧
      (changeLaw P Q k).real A =
        ∫ ω, A.indicator (fun ω' ↦ (EReal.exp (stoppedCumLogLR Q P k T ω')).toReal) ω
          ∂noChangeLaw P := by
  have hA_amb : MeasurableSet A := hT.measurableSpace_le A hA
  let F : (ℕ → 𝓧) → ℝ≥0∞ := A.indicator fun ω ↦ EReal.exp (stoppedCumLogLR Q P k T ω)
  have hF_meas : Measurable F :=
    (((measurable_stoppedCumLogLR Q P k hT).mono hT.measurableSpace_le le_rfl).ereal_exp).indicator
      hA_amb
  have hF_lint_eq : ∫⁻ ω, F ω ∂noChangeLaw P = changeLaw P Q k A := by
    rw [lintegral_indicator hA_amb,
      changeLaw_eq_setLIntegral_exp_stoppedCumLogLR hk hQP hT hA hA_sub]
  have hF_lt : ∫⁻ ω, F ω ∂noChangeLaw P < ⊤ :=
    hF_lint_eq.trans_lt (measure_lt_top (changeLaw P Q k) A)
  have h_eq : (A.indicator fun ω ↦ (EReal.exp (stoppedCumLogLR Q P k T ω)).toReal) =
      fun ω ↦ (F ω).toReal := by ext ω; by_cases hω : ω ∈ A <;> simp [F, hω]
  rw [h_eq]
  exact ⟨integrable_toReal_of_lintegral_ne_top hF_meas.aemeasurable hF_lt.ne, by
    rw [integral_toReal hF_meas.aemeasurable (ae_lt_top hF_meas hF_lt.ne), hF_lint_eq,
      measureReal_def]⟩

/-- Integrability of `A.indicator (fun ω ↦ (EReal.exp (stoppedCumLogLR Q P k T ω)).toReal)` under
`noChangeLaw P` when `A ⊆ {ω | T ω ≠ ⊤}`. -/
theorem integrable_indicator_toReal_exp_stoppedCumLogLR {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[hT.measurableSpace] A) (hA_sub : A ⊆ {ω | T ω ≠ ⊤}) :
    Integrable (A.indicator fun ω ↦ (EReal.exp (stoppedCumLogLR Q P k T ω)).toReal)
      (noChangeLaw P) :=
  (integrable_and_integral_indicator_stopped hk hQP hT hA hA_sub).1

/-- Real Bochner expectation form of the stopped change-of-measure formula for
`A ⊆ {ω | T ω ≠ ⊤}`. -/
theorem changeLaw_real_eq_integral_indicator_exp_stoppedCumLogLR {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[hT.measurableSpace] A) (hA_sub : A ⊆ {ω | T ω ≠ ⊤}) :
    (changeLaw P Q k).real A =
      ∫ ω, A.indicator (fun ω' ↦ (EReal.exp (stoppedCumLogLR Q P k T ω')).toReal) ω
        ∂noChangeLaw P :=
  (integrable_and_integral_indicator_stopped hk hQP hT hA hA_sub).2

/-- General real Bochner expectation form on `A ∩ {ω | T ω ≠ ⊤}` without assuming
`A ⊆ {ω | T ω ≠ ⊤}`. -/
theorem changeLaw_real_inter_ne_top_eq_integral_indicator_exp_stoppedCumLogLR {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[hT.measurableSpace] A) :
    (changeLaw P Q k).real (A ∩ {ω | T ω ≠ ⊤}) =
      ∫ ω, (A ∩ {ω | T ω ≠ ⊤}).indicator
        (fun ω' ↦ (EReal.exp (stoppedCumLogLR Q P k T ω')).toReal) ω ∂noChangeLaw P :=
  changeLaw_real_eq_integral_indicator_exp_stoppedCumLogLR hk hQP hT
    (hA.inter (measurableSet_ne_top_stopped hT)) Set.inter_subset_right

/-- General conditional stopped change-of-measure formula on `A ∩ {ω | T ω ≠ ⊤}` given
`{ω | (k : WithTop ℕ) ≤ T ω}` in `ℝ≥0∞`. -/
theorem cond_changeLaw_inter_ne_top_eq_div_noChangeLaw {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[hT.measurableSpace] A) :
    changeLaw P Q k (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
        changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} =
      (∫⁻ ω in A ∩ {ω | T ω ≠ ⊤} ∩ {ω | (k : WithTop ℕ) ≤ T ω},
          EReal.exp (stoppedCumLogLR Q P k T ω) ∂noChangeLaw P) /
        noChangeLaw P {ω | (k : WithTop ℕ) ≤ T ω} := by
  have hB : MeasurableSet[hT.measurableSpace]
      (A ∩ {ω | T ω ≠ ⊤} ∩ {ω | (k : WithTop ℕ) ≤ T ω}) :=
    (hA.inter (measurableSet_ne_top_stopped hT)).inter (measurableSet_le_stoppingTime_stopped hT k)
  rw [changeLaw_eq_setLIntegral_exp_stoppedCumLogLR hk hQP hT hB (fun _ hω ↦ hω.1.2),
    changeLaw_le_stoppingTime_eq_noChangeLaw P Q hT k]

/-- Conditional stopped change-of-measure formula given `{ω | (k : WithTop ℕ) ≤ T ω}` for
`A ∈ hT.measurableSpace` with `A ⊆ {ω | T ω ≠ ⊤}`. -/
theorem cond_changeLaw_eq_div_noChangeLaw {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[hT.measurableSpace] A) (hA_sub : A ⊆ {ω | T ω ≠ ⊤}) :
    changeLaw P Q k (A ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
        changeLaw P Q k {ω | (k : WithTop ℕ) ≤ T ω} =
      (∫⁻ ω in A ∩ {ω | (k : WithTop ℕ) ≤ T ω},
          EReal.exp (stoppedCumLogLR Q P k T ω) ∂noChangeLaw P) /
        noChangeLaw P {ω | (k : WithTop ℕ) ≤ T ω} := by
  simpa only [Set.inter_eq_self_of_subset_left hA_sub] using
    cond_changeLaw_inter_ne_top_eq_div_noChangeLaw hk hQP hT hA

/-- Real Bochner expectation form of the conditional stopped change-of-measure formula given
`{ω | (k : WithTop ℕ) ≤ T ω}` for `A ∈ hT.measurableSpace` with `A ⊆ {ω | T ω ≠ ⊤}`. -/
theorem cond_changeLaw_real_eq_div_noChangeLaw_real {P Q : Measure 𝓧}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) (hQP : Q ≪ P)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (obsFiltration 𝓧) T) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[hT.measurableSpace] A) (hA_sub : A ⊆ {ω | T ω ≠ ⊤}) :
    (changeLaw P Q k).real (A ∩ {ω | (k : WithTop ℕ) ≤ T ω}) /
        (changeLaw P Q k).real {ω | (k : WithTop ℕ) ≤ T ω} =
      (∫ ω, (A ∩ {ω | (k : WithTop ℕ) ≤ T ω}).indicator
          (fun ω' ↦ (EReal.exp (stoppedCumLogLR Q P k T ω')).toReal) ω ∂noChangeLaw P) /
        (noChangeLaw P).real {ω | (k : WithTop ℕ) ≤ T ω} := by
  have hAG : MeasurableSet[hT.measurableSpace] (A ∩ {ω | (k : WithTop ℕ) ≤ T ω}) :=
    hA.inter (measurableSet_le_stoppingTime_stopped hT k)
  rw [changeLaw_real_eq_integral_indicator_exp_stoppedCumLogLR hk hQP hT hAG
      (Set.inter_subset_left.trans hA_sub),
    changeLaw_real_le_stoppingTime_eq_noChangeLaw_real P Q hT k]

end LikelihoodRatiosAndDensities

/-! ### 6. Sharpness counterexample for omitting `A ⊆ {ω | T ω ≠ ⊤}` -/

section SharpnessCounterexample

/-- Sharpness of `A ⊆ {ω | T ω ≠ ⊤}` in the stopped change-of-measure formula: for every `γ > 0`,
with `P = 2⁻¹ • dirac true + 2⁻¹ • dirac false` and `Q = dirac true` on `Bool`, both `P` and `Q`
are probability measures satisfying `0 < klInf Q {P} < ⊤` and `Q ≪ P`, and there exists an
explicit `obsFiltration Bool`-stopping time `T` satisfying
`ENNReal.ofReal γ ≤ expectedRunLength P T`, `expectedRunLength P T < ⊤`, and
`noChangeLaw P {ω | T ω = ⊤} = 0`, yet for `A = {ω | T ω = ⊤} ∈ hT.measurableSpace` one has
`changeLaw P Q 1 A = 1` while `∫⁻ ω in A, Z ω ∂noChangeLaw P = 0` for every
`Z : (ℕ → Bool) → ℝ≥0∞`. -/
theorem exists_counterexample_stopped_density_at_top {γ : ℝ} (hγ : 0 < γ) :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let Q : Measure Bool := Measure.dirac true
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      0 < klInf Q {P} ∧ klInf Q {P} < ⊤ ∧ Q ≪ P ∧
      ∃ (T : (ℕ → Bool) → WithTop ℕ) (hT : IsStoppingTime (obsFiltration Bool) T),
        ENNReal.ofReal γ ≤ expectedRunLength P T ∧ expectedRunLength P T < ⊤ ∧
        noChangeLaw P {ω | T ω = ⊤} = 0 ∧ MeasurableSet[hT.measurableSpace] {ω | T ω = ⊤} ∧
        changeLaw P Q 1 {ω | T ω = ⊤} = 1 ∧
        ∀ Z : (ℕ → Bool) → ℝ≥0∞, ∫⁻ ω in {ω | T ω = ⊤}, Z ω ∂noChangeLaw P = 0 := by
  intro P Q
  have _ : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hceil_pos : 1 ≤ ⌈γ⌉₊ := Nat.ceil_pos.mpr hγ
  have hQP : Q ≪ P := fun s hs ↦ by
    simp only [P, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at hs
    exact hs.1.resolve_left (by simp)
  have hrn_true : Q.rnDeriv P true = 2 := by
    let f : Bool → ℝ≥0∞ := fun b ↦ if b then 2 else 0
    have hwd : P.withDensity f = Q := by
      ext s hs; rw [withDensity_apply _ hs, ← lintegral_indicator hs]
      simp only [P, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
      by_cases ht : true ∈ s
      · simp [ht, f, ENNReal.inv_mul_cancel (two_ne_zero' ℝ≥0∞) ENNReal.ofNat_ne_top, Q]
      · simp [ht, f, Q]
    have hae : Q.rnDeriv P =ᵐ[P] f :=
      hwd ▸ Measure.rnDeriv_withDensity P (measurable_of_countable f)
    by_contra hne
    have hsub : ({true} : Set Bool) ⊆ {b | Q.rnDeriv P b ≠ f b} := fun b hb ↦ by
      rw [mem_singleton_iff.mp hb]; simpa [f] using hne
    have h0 : P {true} = 0 := measure_mono_null hsub hae
    simp [P] at h0
  have hkl : klInf Q {P} = ENNReal.ofReal (Real.log 2) := by
    rw [klInf_def, iInf_singleton]
    have hint : Integrable (llr Q P) Q :=
      Integrable.of_bound (measurable_llr Q P).aestronglyMeasurable
        (max ‖llr Q P true‖ ‖llr Q P false‖) (Eventually.of_forall fun b ↦ by cases b <;> simp)
    rw [InformationTheory.klDiv_of_ac_of_integrable hQP hint]
    have huniv : P.real Set.univ = 1 ∧ Q.real Set.univ = 1 := ⟨probReal_univ, probReal_univ⟩
    rw [huniv.1, huniv.2, add_sub_cancel_right]; simp [Q, llr_def, hrn_true]
  let v : ℕ → (ℕ → Bool) → Bool := fun n ω ↦ if 0 < n then ω (n - 1) else true
  have hv_adp : Adapted (obsFiltration Bool) v := fun n ↦ by
    cases n with
    | zero => exact measurable_const
    | succ m =>
      have hv_eq : v (m + 1) = fun ω : ℕ → Bool ↦ ω m := by ext ω; simp [v]
      exact hv_eq ▸ measurable_obsFiltration_succ m
  let T : (ℕ → Bool) → WithTop ℕ := hittingAfter v {false} ⌈γ⌉₊
  have hT : IsStoppingTime (obsFiltration Bool) T :=
    hv_adp.isStoppingTime_hittingAfter (measurableSet_singleton false)
  have hT_low (ω : ℕ → Bool) : ((⌈γ⌉₊ : ℕ) : WithTop ℕ) ≤ T ω := by
    rw [natCast_eq_some]; exact le_hittingAfter ω
  have hT_ge : ENNReal.ofReal γ ≤ expectedRunLength P T := by
    rw [expectedRunLength_def]
    calc ENNReal.ofReal γ
        ≤ (⌈γ⌉₊ : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.le_ceil γ)
      _ = ∫⁻ _, (⌈γ⌉₊ : ℝ≥0∞) ∂noChangeLaw P := by simp
      _ ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂noChangeLaw P := by
            refine lintegral_mono fun ω ↦ ?_
            rw [← ENat.toENNReal_coe ⌈γ⌉₊]; exact ENat.toENNReal_mono (hT_low ω)
  have hT_fin : expectedRunLength P T < ⊤ := by
    rw [expectedRunLength_def,
      lintegral_toENNReal_eq_tsum_measure_gt (noChangeLaw P) hT.measurable']
    have hterm (n : ℕ) : noChangeLaw P {ω | (n : WithTop ℕ) < T ω} ≤
        (if n < ⌈γ⌉₊ then (1 : ℝ≥0∞) else 0) + (2 : ℝ≥0∞) ^ (⌈γ⌉₊ - 1) * (2⁻¹ : ℝ≥0∞) ^ n := by
      by_cases hn : n < ⌈γ⌉₊
      · rw [ite_eq_left hn]; exact prob_le_one.trans le_self_add
      · rw [ite_eq_right hn, zero_add]; push Not at hn
        have hsub : {ω | (n : WithTop ℕ) < T ω} ⊆
            (Finset.Ico (⌈γ⌉₊ - 1) n : Set ℕ).pi (fun _ ↦ ({true} : Set Bool)) := by
          intro ω hω j hj; obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          have hjn : j + 1 ≤ n := Nat.succ_le_of_lt hj2
          have hjg : ⌈γ⌉₊ ≤ j + 1 := by omega
          have hstep : ((j + 1 : ℕ) : WithTop ℕ) < hittingAfter v {false} ⌈γ⌉₊ ω :=
            lt_of_le_of_lt (WithTop.coe_le_coe.mpr hjn) hω
          rw [natCast_eq_some] at hstep
          simpa [v] using notMem_of_lt_hittingAfter hstep hjg
        have hpow : (2⁻¹ : ℝ≥0∞) ^ (n - (⌈γ⌉₊ - 1)) ≤
            (2 : ℝ≥0∞) ^ (⌈γ⌉₊ - 1) * (2⁻¹ : ℝ≥0∞) ^ n := by
          have hn_split : n = (⌈γ⌉₊ - 1) + (n - (⌈γ⌉₊ - 1)) := by omega
          nth_rw 2 [hn_split]
          rw [pow_add, ← mul_assoc, ← mul_pow,
            ENNReal.mul_inv_cancel (two_ne_zero' ℝ≥0∞) ENNReal.ofNat_ne_top, one_pow, one_mul]
        calc noChangeLaw P {ω | (n : WithTop ℕ) < T ω}
            ≤ noChangeLaw P ((Finset.Ico (⌈γ⌉₊ - 1) n : Set ℕ).pi
                (fun _ ↦ ({true} : Set Bool))) := measure_mono hsub
          _ = (2⁻¹ : ℝ≥0∞) ^ (n - (⌈γ⌉₊ - 1)) := by
                rw [noChangeLaw_def, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
                simp [P]
          _ ≤ (2 : ℝ≥0∞) ^ (⌈γ⌉₊ - 1) * (2⁻¹ : ℝ≥0∞) ^ n := hpow
    calc (∑' n : ℕ, noChangeLaw P {ω | (n : WithTop ℕ) < T ω})
        ≤ ∑' n : ℕ, ((if n < ⌈γ⌉₊ then (1 : ℝ≥0∞) else 0) +
            (2 : ℝ≥0∞) ^ (⌈γ⌉₊ - 1) * (2⁻¹ : ℝ≥0∞) ^ n) := tsum_le_tsum hterm
      _ = (∑' n : ℕ, if n < ⌈γ⌉₊ then (1 : ℝ≥0∞) else 0) +
            (2 : ℝ≥0∞) ^ (⌈γ⌉₊ - 1) * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by
            rw [tsum_add, ENNReal.tsum_mul_left]
      _ < ⊤ := by
            refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.mul_lt_top ?_ ?_⟩
            · rw [tsum_eq_sum (s := Finset.range ⌈γ⌉₊) fun n hn ↦
                ite_eq_right (Finset.mem_range.not.mp hn)]; simp [ENNReal.natCast_lt_top]
            · exact ENNReal.pow_lt_top ENNReal.ofNat_lt_top
            · rw [ENNReal.tsum_geometric]; norm_num
  have hT_null : noChangeLaw P {ω | T ω = ⊤} = 0 := by
    simpa [ae_iff] using hT.ae_ne_top_of_lintegral_toENNReal_ne_top hT_fin.ne
  have hA_meas : MeasurableSet[hT.measurableSpace] {ω | T ω = ⊤} := by
    have heq : {ω : ℕ → Bool | T ω = ⊤} = {ω | T ω ≠ ⊤}ᶜ := by ext ω; simp
    exact heq ▸ (measurableSet_ne_top_stopped hT).compl
  have hQ_one : changeLaw P Q 1 {ω | T ω = ⊤} = 1 := by
    have h_all_true : (fun _ : ℕ ↦ true) ∈ {ω | T ω = ⊤} := by
      change hittingAfter v {false} ⌈γ⌉₊ (fun _ : ℕ ↦ true) = ⊤
      rw [hittingAfter_eq_top_iff]; intro j _; simp [v]
    rw [changeLaw_one, noChangeLaw_def]
    change Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac true) {ω | T ω = ⊤} = 1
    rw [Measure.infinitePi_dirac, Measure.dirac_apply' _ (hT.measurableSpace_le _ hA_meas),
      Set.indicator_of_mem h_all_true, Pi.one_apply]
  refine ⟨inferInstance, hQ_prob, hkl ▸ ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two),
    hkl ▸ ENNReal.ofReal_lt_top, hQP, T, hT, hT_ge, hT_fin, hT_null, hA_meas, hQ_one, fun Z ↦ ?_⟩
  rw [Measure.restrict_eq_zero.mpr hT_null, lintegral_zero_measure]

end SharpnessCounterexample

end Papers.arxiv_2602_05272
