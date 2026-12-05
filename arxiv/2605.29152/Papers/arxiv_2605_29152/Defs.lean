module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohua Das, Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley, and Tomaso Poggio,
"Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias",
arXiv:2605.29152 (v1), https://arxiv.org/abs/2605.29152v1. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Core Definitions and Metrics for Initialization-Scale Memory

Foundational definitions and API for Das, Beneventano, Dey, McKinley, and Poggio,
*Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias*
(`arXiv:2605.29152v1`, `arxiv.tex`).

## Main declarations

- **Initialization memory**: `expectedMetric`, `returnedInitMemory`,
  `returnedInitMemory_nonneg`, `returnedInitMemory_singleton`,
  `returnedInitMemory_eq_zero_iff`, `abs_expectedMetric_sub_le_returnedInitMemory`,
  `returnedInitMemory_eq_zero_of_ae_const`, `returnedInitMemory_mono`,
  `returnedInitMemory_add_const`, `returnedInitMemory_smul_nonneg`.
- **OLS initialization sensitivity**: `initSensitivity`, `initSensitivity_eq_abs_sum_div`,
  `olsTSS_scales_pos_iff`, `olsSlope_scales_affine`,
  `initSensitivity_le_of_returnedInitMemory`,
  `initSensitivity_eq_zero_of_returnedInitMemory_eq_zero`.
- **Interpolation & repair gap**: `interpThreshold`, `interpEpoch`, `interpEpochWithin`,
  `repairGap`, `interpEpoch_eq_coe_iff`, `interpEpoch_eq_top_iff`,
  `le_trainAcc_of_interpEpoch_eq`, `interpEpoch_mono_threshold`,
  `interpEpochWithin_eq_some_iff`, `repairGap_pos_of_strictMono`,
  `repairGap_neg_of_strictMono`, `repairGap_eq_zero_of_const`.
- **Trainable-kernel Frobenius norm**: `networkFrobeniusNorm`,
  `networkFrobeniusNorm_sq_eq_sum_trace`, `networkFrobeniusNorm_sq_eq_sum_entries`,
  `networkFrobeniusNorm_smul`, `networkFrobeniusNorm_eq_zero_iff`.
- **Forgetting clocks & cosine schedule**: `sgdClock`, `l2Clock`, `adaptClock`,
  `cosineSchedule`, `sgdClock_le_l2Clock_le_adaptClock`, `cosineSchedule_mem_Icc`,
  `cosineSchedule_antitone`, `adaptClock_cosineSchedule_bounds`.

## Source correspondence

- Section 2 (`\label{sec:design}`, lines 504–516): `expectedMetric`, `returnedInitMemory`.
- Section 2 (`\label{sec:design}`, lines 551–561) & Appendix B (`\label{app:tables}`,
  lines 1421–1445): `interpThreshold`, `interpEpoch`, `interpEpochWithin`,
  `networkFrobeniusNorm`, `repairGap`.
- Section 4 (`\label{sec:timescales}`, lines 750–760 & 838–839): `sgdClock`, `l2Clock`,
  `adaptClock`, `initSensitivity`.
- Appendix A (`\label{app:experiments}`, line 1332): `cosineSchedule`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_29152

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

/-! ### Returned-predictor initialization memory -/

/-- Expected metric $\mathbb{E}_s[m(A(\sigma, s))]$ at scale $\sigma$ under $\mu$. -/
noncomputable def expectedMetric {Ω Pred : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℝ → Ω → Pred) (m : Pred → ℝ) (σ : ℝ) : ℝ :=
  ∫ s, m (A σ s) ∂μ

/-- Returned-predictor initialization memory $\max_{\sigma \in \Sigma} \mathbb{E}_s[m(A(\sigma, s))]
- \min_{\sigma \in \Sigma} \mathbb{E}_s[m(A(\sigma, s))]$. -/
noncomputable def returnedInitMemory {Ω Pred : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℝ → Ω → Pred) (m : Pred → ℝ)
    (scales : Finset ℝ) (hscales : scales.Nonempty) : ℝ :=
  scales.sup' hscales (expectedMetric μ A m) - scales.inf' hscales (expectedMetric μ A m)

theorem expectedMetric_def {Ω Pred : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℝ → Ω → Pred) (m : Pred → ℝ) (σ : ℝ) :
    expectedMetric μ A m σ = ∫ s, m (A σ s) ∂μ := rfl

theorem returnedInitMemory_def {Ω Pred : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℝ → Ω → Pred) (m : Pred → ℝ) (scales : Finset ℝ) (hscales : scales.Nonempty) :
    returnedInitMemory μ A m scales hscales = scales.sup' hscales (expectedMetric μ A m) -
      scales.inf' hscales (expectedMetric μ A m) := rfl

/-- Initialization memory over any nonempty finite scale sweep is nonnegative. -/
theorem returnedInitMemory_nonneg {Ω Pred : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℝ → Ω → Pred) (m : Pred → ℝ) (scales : Finset ℝ) (hscales : scales.Nonempty) :
    0 ≤ returnedInitMemory μ A m scales hscales :=
  let ⟨_, hσ₀⟩ := hscales
  sub_nonneg.mpr ((Finset.inf'_le (expectedMetric μ A m) hσ₀).trans (Finset.le_sup' _ hσ₀))

@[simp, grind =]
theorem returnedInitMemory_singleton {Ω Pred : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℝ → Ω → Pred) (m : Pred → ℝ) (σ : ℝ)
    (hscales : ({σ} : Finset ℝ).Nonempty := Finset.singleton_nonempty σ) :
    returnedInitMemory μ A m {σ} hscales = 0 := by simp [returnedInitMemory]

theorem returnedInitMemory_eq_zero_iff {Ω Pred : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℝ → Ω → Pred) (m : Pred → ℝ) (scales : Finset ℝ) (hscales : scales.Nonempty) :
    returnedInitMemory μ A m scales hscales = 0 ↔
      ∀ σ₁ ∈ scales, ∀ σ₂ ∈ scales, expectedMetric μ A m σ₁ = expectedMetric μ A m σ₂ := by
  rw [returnedInitMemory_def, sub_eq_zero]
  refine ⟨fun heq σ₁ h₁ σ₂ h₂ ↦ ?_, fun hconst ↦ let ⟨σ₀, hσ₀⟩ := hscales; le_antisymm
    ((Finset.sup'_le hscales _ fun σ hσ ↦ (hconst σ hσ σ₀ hσ₀).le).trans
      (Finset.le_inf' hscales _ fun σ hσ ↦ (hconst σ₀ hσ₀ σ hσ).le))
    ((Finset.inf'_le _ hσ₀).trans (Finset.le_sup' _ hσ₀))⟩
  linarith [Finset.inf'_le (expectedMetric μ A m) h₁, Finset.le_sup' (expectedMetric μ A m) h₁,
    Finset.inf'_le (expectedMetric μ A m) h₂, Finset.le_sup' (expectedMetric μ A m) h₂]

/-- Expected metric difference between two scales is bounded by initialization memory. -/
theorem abs_expectedMetric_sub_le_returnedInitMemory {Ω Pred : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℝ → Ω → Pred) (m : Pred → ℝ) (scales : Finset ℝ)
    (hscales : scales.Nonempty) {σ₁ σ₂ : ℝ} (h₁ : σ₁ ∈ scales) (h₂ : σ₂ ∈ scales) :
    |expectedMetric μ A m σ₁ - expectedMetric μ A m σ₂| ≤
      returnedInitMemory μ A m scales hscales := by
  rw [returnedInitMemory_def, abs_sub_le_iff]
  constructor <;> linarith [Finset.inf'_le (expectedMetric μ A m) h₁,
    Finset.le_sup' (expectedMetric μ A m) h₁, Finset.inf'_le (expectedMetric μ A m) h₂,
    Finset.le_sup' (expectedMetric μ A m) h₂]

/-- Initialization memory vanishes when $A$ agrees $\mu$-a.e. with one predictor across $\Sigma$. -/
theorem returnedInitMemory_eq_zero_of_ae_const {Ω Pred : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℝ → Ω → Pred) (m : Pred → ℝ) (scales : Finset ℝ)
    (hscales : scales.Nonempty) (h : ∃ a : Ω → Pred, ∀ σ ∈ scales, ∀ᵐ s ∂μ, A σ s = a s) :
    returnedInitMemory μ A m scales hscales = 0 :=
  have ⟨_, ha⟩ := h
  (returnedInitMemory_eq_zero_iff μ A m scales hscales).mpr fun σ₁ h₁ σ₂ h₂ ↦
    integral_congr_ae (by filter_upwards [ha σ₁ h₁, ha σ₂ h₂] with s hs₁ hs₂; rw [hs₁, hs₂])

/-- Shifting an integrable metric by a constant on a probability space preserves memory. -/
theorem returnedInitMemory_add_const {Ω Pred : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℝ → Ω → Pred) (m : Pred → ℝ)
    (scales : Finset ℝ) (hscales : scales.Nonempty)
    (hInt : ∀ σ ∈ scales, Integrable (fun s ↦ m (A σ s)) μ) (c : ℝ) :
    returnedInitMemory μ A (fun p ↦ m p + c) scales hscales =
      returnedInitMemory μ A m scales hscales := by
  have hexp : ∀ σ ∈ scales, expectedMetric μ A (fun p ↦ m p + c) σ =
      expectedMetric μ A m σ + c := fun σ hσ ↦ by
    simp [expectedMetric_def, integral_add (hInt σ hσ) (integrable_const c)]
  have hmono : Monotone (· + c) := fun _ _ h ↦ add_le_add_left h c
  rw [returnedInitMemory_def, returnedInitMemory_def, (Finset.sup'_congr hscales rfl hexp).trans
    (Finset.apply_sup'_eq_sup'_comp hscales (· + c) (fun x y ↦ hmono.map_sup x y)).symm,
    (Finset.inf'_congr hscales rfl hexp).trans
    (Finset.apply_inf'_eq_inf'_comp hscales (· + c) (fun x y ↦ hmono.map_inf x y)).symm]; ring

/-- Scaling a metric by a nonnegative factor $c \ge 0$ scales initialization memory by $c$. -/
theorem returnedInitMemory_smul_nonneg {Ω Pred : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℝ → Ω → Pred) (m : Pred → ℝ) (scales : Finset ℝ) (hscales : scales.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) :
    returnedInitMemory μ A (fun p ↦ c * m p) scales hscales =
      c * returnedInitMemory μ A m scales hscales := by
  have hexp : expectedMetric μ A (fun p ↦ c * m p) = (c * ·) ∘ expectedMetric μ A m :=
    funext fun σ ↦ integral_const_mul c (fun s ↦ m (A σ s))
  have hmono : Monotone (c * ·) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
  rw [returnedInitMemory_def, returnedInitMemory_def, hexp,
    ← Finset.apply_sup'_eq_sup'_comp hscales (c * ·) (fun x y ↦ hmono.map_sup x y),
    ← Finset.apply_inf'_eq_inf'_comp hscales (c * ·) (fun x y ↦ hmono.map_inf x y), mul_sub]

/-- Enlarging the finite initialization-scale sweep $\Sigma_1 \subseteq \Sigma_2$ increases
initialization memory. -/
theorem returnedInitMemory_mono {Ω Pred : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℝ → Ω → Pred) (m : Pred → ℝ) {scales₁ scales₂ : Finset ℝ}
    (h₁ : scales₁.Nonempty) (h₂ : scales₂.Nonempty) (hsub : scales₁ ⊆ scales₂) :
    returnedInitMemory μ A m scales₁ h₁ ≤ returnedInitMemory μ A m scales₂ h₂ :=
  sub_le_sub (Finset.sup'_le h₁ _ fun _ hσ ↦ Finset.le_sup' _ (hsub hσ))
    (Finset.le_inf' h₁ _ fun _ hσ ↦ Finset.inf'_le _ (hsub hσ))

/-! ### Interpolation epoch and checkpoint repair gap -/

/-- Default training-accuracy threshold $99.5\% = 995 / 1000$ defining interpolation. -/
noncomputable def interpThreshold : ℝ := 995 / 1000

theorem interpThreshold_def : interpThreshold = 995 / 1000 := rfl

/-- First epoch $\tau_{\mathrm{interp}} = \min \{t : \mathrm{TrainAcc}_t \ge \theta\}$ at which
training accuracy reaches `threshold`, or $\top$ if never reached. -/
noncomputable def interpEpoch (threshold : ℝ) (trainAcc : ℕ → ℝ) : WithTop ℕ :=
  sInf ((fun t : ℕ ↦ (t : WithTop ℕ)) '' { t : ℕ | threshold ≤ trainAcc t })

/-- First epoch at or before $T$ at which training accuracy reaches `threshold`, or `none`. -/
noncomputable def interpEpochWithin (T : ℕ) (threshold : ℝ) (trainAcc : ℕ → ℝ) : Option ℕ :=
  ((Finset.range (T + 1)).filter (fun t ↦ threshold ≤ trainAcc t)).min

theorem interpEpoch_def (threshold : ℝ) (trainAcc : ℕ → ℝ) :
    interpEpoch threshold trainAcc =
      sInf ((fun t : ℕ ↦ (t : WithTop ℕ)) '' { t : ℕ | threshold ≤ trainAcc t }) := rfl

theorem interpEpoch_eq_coe_iff (threshold : ℝ) (trainAcc : ℕ → ℝ) (t₀ : ℕ) :
    interpEpoch threshold trainAcc = (t₀ : WithTop ℕ) ↔
      threshold ≤ trainAcc t₀ ∧ ∀ t < t₀, trainAcc t < threshold := by
  let S : Set (WithTop ℕ) :=
    (fun t : ℕ ↦ (t : WithTop ℕ)) '' { t : ℕ | threshold ≤ trainAcc t }
  change sInf S = (t₀ : WithTop ℕ) ↔ _
  refine ⟨fun hs ↦ ⟨?_, fun t ht ↦ ?_⟩, fun ⟨ht₀, hlt⟩ ↦ le_antisymm (sInf_le ⟨t₀, ht₀, rfl⟩)
    (le_sInf fun _ ⟨t, ht, hx⟩ ↦ hx ▸ Nat.cast_le.mpr (by
      by_contra! hlt'; exact (hlt t hlt').not_ge ht))⟩
  · by_contra! hnot
    have hle : ((t₀ + 1 : ℕ) : WithTop ℕ) ≤ sInf S := le_sInf fun x ⟨t, ht, hx⟩ ↦ by
      rw [← hx, Nat.cast_le]; by_contra! hlt_succ
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt_succ with hlt' | rfl
      · exact (Nat.cast_le.mp (hs ▸ sInf_le ⟨t, ht, rfl⟩ : (t₀ : WithTop ℕ) ≤ t)).not_gt hlt'
      · exact hnot.not_ge ht
    rw [hs, Nat.cast_le] at hle; omega
  · by_contra! hle
    exact (Nat.cast_le.mp (hs ▸ sInf_le ⟨t, hle, rfl⟩ : (t₀ : WithTop ℕ) ≤ t)).not_gt ht

theorem interpEpoch_eq_top_iff (threshold : ℝ) (trainAcc : ℕ → ℝ) :
    interpEpoch threshold trainAcc = ⊤ ↔ ∀ t : ℕ, trainAcc t < threshold := by
  rw [interpEpoch_def, sInf_eq_top]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact ⟨fun h t ↦ by by_contra! hle; exact WithTop.natCast_ne_top t (h t hle),
    fun h t ht ↦ absurd ht (h t).not_ge⟩

/-- At a finite interpolation epoch $t_0$, the training accuracy meets the threshold. -/
theorem le_trainAcc_of_interpEpoch_eq {threshold : ℝ} {trainAcc : ℕ → ℝ} {t₀ : ℕ}
    (h : interpEpoch threshold trainAcc = (t₀ : WithTop ℕ)) : threshold ≤ trainAcc t₀ :=
  ((interpEpoch_eq_coe_iff threshold trainAcc t₀).mp h).1

/-- Raising the interpolation threshold does not decrease the interpolation epoch. -/
theorem interpEpoch_mono_threshold {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) (trainAcc : ℕ → ℝ) :
    interpEpoch θ₁ trainAcc ≤ interpEpoch θ₂ trainAcc :=
  sInf_le_sInf fun _ ⟨t, ht, hx⟩ ↦ ⟨t, h.trans ht, hx⟩

theorem interpEpochWithin_def (T : ℕ) (threshold : ℝ) (trainAcc : ℕ → ℝ) :
    interpEpochWithin T threshold trainAcc =
      ((Finset.range (T + 1)).filter (fun t ↦ threshold ≤ trainAcc t)).min := rfl

theorem interpEpochWithin_eq_some_iff (T : ℕ) (threshold : ℝ) (trainAcc : ℕ → ℝ) (t₀ : ℕ) :
    interpEpochWithin T threshold trainAcc = some t₀ ↔
      t₀ ≤ T ∧ threshold ≤ trainAcc t₀ ∧ ∀ t < t₀, trainAcc t < threshold := by
  let S := (Finset.range (T + 1)).filter (fun t ↦ threshold ≤ trainAcc t)
  change S.min = (t₀ : WithTop ℕ) ↔ _
  refine ⟨fun hmin ↦ ?_, fun ⟨htT, ht₀, hlt⟩ ↦ le_antisymm
    (Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le htT), ht₀⟩))
    (Finset.le_min fun t htS ↦ WithTop.coe_le_coe.mpr (by
      by_contra! hlt'; exact absurd (Finset.mem_filter.mp htS).2 (hlt t hlt').not_ge))⟩
  have hmem := Finset.mem_of_min hmin
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hmem
  refine ⟨hmem.1, hmem.2, fun t ht ↦ ?_⟩
  by_contra! hle
  exact (WithTop.coe_le_coe.mp (hmin ▸ Finset.min_le (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (ht.le.trans hmem.1)), hle⟩) :
      (t₀ : WithTop ℕ) ≤ t)).not_gt ht

/-- Checkpoint repair gap $\Delta_{\mathrm{repair}} = \mathrm{ValAcc}_{\tau_{\mathrm{best}}} -
\mathrm{ValAcc}_{\tau_{\mathrm{interp}}}$. -/
def repairGap (valAcc : ℕ → ℝ) (τBest τInterp : ℕ) : ℝ := valAcc τBest - valAcc τInterp

theorem repairGap_def (valAcc : ℕ → ℝ) (τBest τInterp : ℕ) :
    repairGap valAcc τBest τInterp = valAcc τBest - valAcc τInterp := rfl

@[simp, grind =]
theorem repairGap_self (valAcc : ℕ → ℝ) (τ : ℕ) : repairGap valAcc τ τ = 0 :=
  sub_self (valAcc τ)

/-- Strict monotonicity with $\tau_{\mathrm{interp}} < \tau_{\mathrm{best}}$ yields positive gap. -/
theorem repairGap_pos_of_strictMono {valAcc : ℕ → ℝ} (hmono : StrictMono valAcc)
    {τBest τInterp : ℕ} (hlt : τInterp < τBest) : 0 < repairGap valAcc τBest τInterp :=
  sub_pos.mpr (hmono hlt)

/-- Strict monotonicity with $\tau_{\mathrm{best}} < \tau_{\mathrm{interp}}$ yields negative gap. -/
theorem repairGap_neg_of_strictMono {valAcc : ℕ → ℝ} (hmono : StrictMono valAcc)
    {τBest τInterp : ℕ} (hlt : τBest < τInterp) : repairGap valAcc τBest τInterp < 0 :=
  sub_neg.mpr (hmono hlt)

/-- If validation accuracy is constant across epochs, the repair gap vanishes. -/
theorem repairGap_eq_zero_of_const {valAcc : ℕ → ℝ} (hconst : ∀ t₁ t₂, valAcc t₁ = valAcc t₂)
    (τBest τInterp : ℕ) : repairGap valAcc τBest τInterp = 0 :=
  sub_eq_zero.mpr (hconst τBest τInterp)

/-! ### Trainable-kernel Frobenius norm -/

/-- Total trainable-kernel Frobenius norm
$\|W\|_F = \left(\sum_\ell \|W^{(\ell)}\|_F^2\right)^{1/2}$ across layers $\ell \in \iota$. -/
noncomputable def networkFrobeniusNorm {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (W : (ℓ : ι) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) : ℝ :=
  Real.sqrt (∑ ℓ : ι, ‖W ℓ‖ ^ 2)

theorem networkFrobeniusNorm_def {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (W : (ℓ : ι) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) :
    networkFrobeniusNorm W = Real.sqrt (∑ ℓ : ι, ‖W ℓ‖ ^ 2) := rfl

/-- The total trainable-kernel Frobenius norm is nonnegative. -/
theorem networkFrobeniusNorm_nonneg {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (W : (ℓ : ι) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) : 0 ≤ networkFrobeniusNorm W :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem networkFrobeniusNorm_zero {ι : Type*} [Fintype ι] {m n : ι → ℕ} :
    networkFrobeniusNorm (0 : (ℓ : ι) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) = 0 := by
  simp [networkFrobeniusNorm]

/-- The squared trainable-kernel Frobenius norm equals the sum of squared layer norms. -/
theorem networkFrobeniusNorm_sq {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (W : (ℓ : ι) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) :
    networkFrobeniusNorm W ^ 2 = ∑ ℓ : ι, ‖W ℓ‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The squared trainable-kernel Frobenius norm equals the sum of Gram matrix traces
$\sum_\ell \mathrm{tr}((W^{(\ell)})^\top W^{(\ell)})$. -/
theorem networkFrobeniusNorm_sq_eq_sum_trace {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (W : (ℓ : ι) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) :
    networkFrobeniusNorm W ^ 2 = ∑ ℓ : ι, ((W ℓ)ᵀ * W ℓ).trace := by
  rw [networkFrobeniusNorm_sq]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp

/-- The squared trainable-kernel Frobenius norm equals the sum of squares of entries. -/
theorem networkFrobeniusNorm_sq_eq_sum_entries {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (W : (ℓ : ι) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) :
    networkFrobeniusNorm W ^ 2 = ∑ ℓ : ι, ∑ i : Fin (m ℓ), ∑ j : Fin (n ℓ), (W ℓ i j) ^ 2 := by
  rw [networkFrobeniusNorm_sq]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

/-- Homogeneity of the trainable-kernel Frobenius norm under scalar rescaling $W \mapsto c W$. -/
theorem networkFrobeniusNorm_smul {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (c : ℝ) (W : (ℓ : ι) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) :
    networkFrobeniusNorm (c • W) = |c| * networkFrobeniusNorm W := by
  have hsum : ∑ ℓ : ι, ‖(c • W) ℓ‖ ^ 2 = c ^ 2 * ∑ ℓ : ι, ‖W ℓ‖ ^ 2 := by
    simp [Finset.mul_sum, norm_smul, mul_pow]
  rw [networkFrobeniusNorm_def, networkFrobeniusNorm_def, hsum, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

theorem networkFrobeniusNorm_eq_zero_iff {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (W : (ℓ : ι) → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) : networkFrobeniusNorm W = 0 ↔ W = 0 := by
  rw [networkFrobeniusNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [funext_iff]

/-! ### Cumulative forgetting clocks and cosine learning-rate schedule -/

/-- Minibatch-SGD stochastic forgetting clock
$\mathcal{T}_{\mathrm{SGD}} = \frac{1}{b} \sum_{k < K} \eta_k^2$. -/
noncomputable def sgdClock (b : ℝ) (η : ℕ → ℝ) (K : ℕ) : ℝ :=
  (1 / b) * ∑ k ∈ Finset.range K, (η k) ^ 2

/-- Explicit $L_2$ norm-decay forgetting clock
$\mathcal{T}_{L_2} = \lambda \sum_{k < K} \eta_k$. -/
def l2Clock (lam : ℝ) (η : ℕ → ℝ) (K : ℕ) : ℝ := lam * ∑ k ∈ Finset.range K, η k

/-- First-order adaptive forgetting clock $\mathcal{T}_{\mathrm{adapt}} = \sum_{k < K} \eta_k$. -/
def adaptClock (η : ℕ → ℝ) (K : ℕ) : ℝ := ∑ k ∈ Finset.range K, η k

theorem sgdClock_def (b : ℝ) (η : ℕ → ℝ) (K : ℕ) :
    sgdClock b η K = (1 / b) * ∑ k ∈ Finset.range K, (η k) ^ 2 := rfl

theorem l2Clock_def (lam : ℝ) (η : ℕ → ℝ) (K : ℕ) :
    l2Clock lam η K = lam * ∑ k ∈ Finset.range K, η k := rfl

theorem adaptClock_def (η : ℕ → ℝ) (K : ℕ) : adaptClock η K = ∑ k ∈ Finset.range K, η k := rfl

@[simp, grind =]
theorem sgdClock_zero (b : ℝ) (η : ℕ → ℝ) : sgdClock b η 0 = 0 := by simp [sgdClock]

@[simp, grind =]
theorem sgdClock_succ (b : ℝ) (η : ℕ → ℝ) (K : ℕ) :
    sgdClock b η (K + 1) = sgdClock b η K + (1 / b) * (η K) ^ 2 := by
  simp [sgdClock, Finset.sum_range_succ, mul_add]

@[simp, grind =]
theorem l2Clock_zero (lam : ℝ) (η : ℕ → ℝ) : l2Clock lam η 0 = 0 := by simp [l2Clock]

@[simp, grind =]
theorem l2Clock_succ (lam : ℝ) (η : ℕ → ℝ) (K : ℕ) :
    l2Clock lam η (K + 1) = l2Clock lam η K + lam * η K := by
  simp [l2Clock, Finset.sum_range_succ, mul_add]

@[simp, grind =]
theorem adaptClock_zero (η : ℕ → ℝ) : adaptClock η 0 = 0 := by simp [adaptClock]

@[simp, grind =]
theorem adaptClock_succ (η : ℕ → ℝ) (K : ℕ) :
    adaptClock η (K + 1) = adaptClock η K + η K := by
  simp [adaptClock, Finset.sum_range_succ]

/-- The minibatch-SGD clock is nonnegative for any positive batch size $b > 0$. -/
theorem sgdClock_nonneg {b : ℝ} (hb : 0 < b) (η : ℕ → ℝ) (K : ℕ) : 0 ≤ sgdClock b η K :=
  mul_nonneg (one_div_nonneg.mpr hb.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The $L_2$ clock is nonnegative for $\lambda \ge 0$ and nonnegative step sizes. -/
theorem l2Clock_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (η : ℕ → ℝ) (K : ℕ)
    (hη : ∀ k < K, 0 ≤ η k) : 0 ≤ l2Clock lam η K :=
  mul_nonneg hlam (Finset.sum_nonneg fun k hk ↦ hη k (Finset.mem_range.mp hk))

/-- The adaptive transport clock is nonnegative for nonnegative step sizes. -/
theorem adaptClock_nonneg (η : ℕ → ℝ) (K : ℕ) (hη : ∀ k < K, 0 ≤ η k) : 0 ≤ adaptClock η K :=
  Finset.sum_nonneg fun k hk ↦ hη k (Finset.mem_range.mp hk)

/-- The minibatch-SGD clock is monotone nondecreasing in the update horizon $K$. -/
theorem sgdClock_mono {b : ℝ} (hb : 0 < b) (η : ℕ → ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    sgdClock b η K₁ ≤ sgdClock b η K₂ :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun _ _ _ ↦ sq_nonneg _)
    (one_div_nonneg.mpr hb.le)

/-- The adaptive transport clock is monotone nondecreasing in $K$ for nonnegative schedules. -/
theorem adaptClock_mono (η : ℕ → ℝ) {K₁ K₂ : ℕ}
    (hη : ∀ k < K₂, 0 ≤ η k) (hK : K₁ ≤ K₂) : adaptClock η K₁ ≤ adaptClock η K₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
    fun k hk _ ↦ hη k (Finset.mem_range.mp hk)

/-- The $L_2$ clock is monotone nondecreasing in $K$ for $\lambda \ge 0$ and $\eta \ge 0$. -/
theorem l2Clock_mono {lam : ℝ} (hlam : 0 ≤ lam) (η : ℕ → ℝ) {K₁ K₂ : ℕ}
    (hη : ∀ k < K₂, 0 ≤ η k) (hK : K₁ ≤ K₂) : l2Clock lam η K₁ ≤ l2Clock lam η K₂ :=
  mul_le_mul_of_nonneg_left (adaptClock_mono η hη hK) hlam

/-- Constant learning-rate specialization $\mathcal{T}_{\mathrm{SGD}} = K \eta_0^2 / b$. -/
theorem sgdClock_const (b η₀ : ℝ) (K : ℕ) :
    sgdClock b (fun _ ↦ η₀) K = (K : ℝ) * η₀ ^ 2 / b := by simp [sgdClock]; ring

/-- Constant learning-rate specialization $\mathcal{T}_{L_2} = K \eta_0 \lambda$. -/
theorem l2Clock_const (lam η₀ : ℝ) (K : ℕ) :
    l2Clock lam (fun _ ↦ η₀) K = (K : ℝ) * η₀ * lam := by simp [l2Clock]; ring

/-- Constant learning-rate specialization $\mathcal{T}_{\mathrm{adapt}} = K \eta_0$. -/
theorem adaptClock_const (η₀ : ℝ) (K : ℕ) :
    adaptClock (fun _ ↦ η₀) K = (K : ℝ) * η₀ := by simp [adaptClock]

/-- Forgetting-clock hierarchy $\mathcal{T}_{\mathrm{SGD}} \le \mathcal{T}_{L_2} \le
\mathcal{T}_{\mathrm{adapt}}$ when $0 < b$, $\lambda \le 1$, and $0 \le \eta_k \le b \lambda$. -/
theorem sgdClock_le_l2Clock_le_adaptClock {b lam : ℝ} (hb : 0 < b) (hlam : lam ≤ 1)
    (η : ℕ → ℝ) (K : ℕ) (hη : ∀ k < K, 0 ≤ η k) (hstep : ∀ k < K, η k ≤ b * lam) :
    sgdClock b η K ≤ l2Clock lam η K ∧ l2Clock lam η K ≤ adaptClock η K := by
  refine ⟨?_, ?_⟩
  · rw [sgdClock_def, l2Clock_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hdiv : η k / b ≤ lam := (div_le_iff₀ hb).mpr (by rw [mul_comm]; exact hstep k hk')
    calc (1 / b) * (η k) ^ 2 = (η k / b) * η k := by ring
      _ ≤ lam * η k := mul_le_mul_of_nonneg_right hdiv (hη k hk')
  · rw [l2Clock_def]
    exact (mul_le_mul_of_nonneg_right hlam (adaptClock_nonneg η K hη)).trans_eq (one_mul _)

/-- Cosine learning-rate decay schedule
$\eta_k = \eta_0 \big[\alpha + (1 - \alpha)\tfrac{1}{2}(1 + \cos(\pi k / K))\big]$. -/
noncomputable def cosineSchedule (η₀ α : ℝ) (K k : ℕ) : ℝ :=
  η₀ * (α + (1 - α) * ((1 + Real.cos (Real.pi * (k : ℝ) / (K : ℝ))) / 2))

theorem cosineSchedule_def (η₀ α : ℝ) (K k : ℕ) :
    cosineSchedule η₀ α K k =
      η₀ * (α + (1 - α) * ((1 + Real.cos (Real.pi * (k : ℝ) / (K : ℝ))) / 2)) := rfl

@[simp, grind =]
theorem cosineSchedule_zero (η₀ α : ℝ) (K : ℕ) : cosineSchedule η₀ α K 0 = η₀ := by
  simp [cosineSchedule]

/-- At $k = K > 0$, the cosine schedule reaches its terminal learning rate $\eta_0 \alpha$. -/
theorem cosineSchedule_last (η₀ α : ℝ) {K : ℕ} (hK : 0 < K) :
    cosineSchedule η₀ α K K = η₀ * α := by
  rw [cosineSchedule_def, mul_div_cancel_right₀ Real.pi (Nat.cast_ne_zero.mpr hK.ne'),
    Real.cos_pi]; ring

/-- For $\eta_0 \ge 0$ and $\alpha \le 1$, every step of the cosine schedule lies in
$[\eta_0 \alpha, \eta_0]$. -/
theorem cosineSchedule_mem_Icc {η₀ α : ℝ} (hη₀ : 0 ≤ η₀) (hα : α ≤ 1) (K k : ℕ) :
    cosineSchedule η₀ α K k ∈ Set.Icc (η₀ * α) η₀ := by
  have hcos₁ := Real.neg_one_le_cos (Real.pi * (k : ℝ) / (K : ℝ))
  have hcos₂ := Real.cos_le_one (Real.pi * (k : ℝ) / (K : ℝ))
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  exact ⟨mul_le_mul_of_nonneg_left (by nlinarith) hη₀,
    (mul_le_mul_of_nonneg_left (by nlinarith) hη₀).trans_eq (mul_one η₀)⟩

/-- For $\eta_0 \ge 0$ and $\alpha \le 1$, the cosine schedule is antitone on $\{0, \ldots, K\}$. -/
theorem cosineSchedule_antitone {η₀ α : ℝ} (hη₀ : 0 ≤ η₀) (hα : α ≤ 1) (K : ℕ) :
    AntitoneOn (cosineSchedule η₀ α K) (Set.Iic K) := by
  intro k₁ hk₁ k₂ hk₂ hk
  simp only [Set.mem_Iic] at hk₁ hk₂
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h1 : k₁ = 0 := Nat.le_zero.mp hk₁
    have h2 : k₂ = 0 := Nat.le_zero.mp hk₂
    rw [h1, h2]
  · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hKpos).mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk₂) Real.pi_pos.le))
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) Real.pi_pos.le) hKpos.le)
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
    exact mul_le_mul_of_nonneg_left (by gcongr) hη₀

/-- Cumulative adaptive clock bounds $K \eta_0 \alpha \le \mathcal{T}_{\mathrm{adapt}} \le K \eta_0$
along a $K$-step cosine schedule with $\eta_0 \ge 0$ and $\alpha \le 1$. -/
theorem adaptClock_cosineSchedule_bounds {η₀ α : ℝ} (hη₀ : 0 ≤ η₀) (hα : α ≤ 1) (K : ℕ) :
    (K : ℝ) * (η₀ * α) ≤ adaptClock (cosineSchedule η₀ α K) K ∧
      adaptClock (cosineSchedule η₀ α K) K ≤ (K : ℝ) * η₀ :=
  ⟨(by simp : (K : ℝ) * (η₀ * α) = ∑ _k ∈ Finset.range K, (η₀ * α)).trans_le
    (Finset.sum_le_sum fun k _ ↦ (cosineSchedule_mem_Icc hη₀ hα K k).1),
   (Finset.sum_le_sum fun k _ ↦ (cosineSchedule_mem_Icc hη₀ hα K k).2).trans_eq (by simp)⟩

/-! ### Ordinary-least-squares initialization sensitivity $|\beta(t)|$ -/

/-- Initialization sensitivity $|\hat{\beta}(\Sigma, y)|$ estimated by ordinary least squares
across the finite initialization-scale sweep $\Sigma$, defined via the canonical finite-sample OLS
slope `ProbabilityTheory.olsSlope` on `↥scales`. -/
noncomputable def initSensitivity (scales : Finset ℝ) (y : ℝ → ℝ) : ℝ :=
  |ProbabilityTheory.olsSlope (Subtype.val : scales → ℝ) (fun σ : scales ↦ y σ)|

theorem initSensitivity_def (scales : Finset ℝ) (y : ℝ → ℝ) :
    initSensitivity scales y =
      |ProbabilityTheory.olsSlope (Subtype.val : scales → ℝ) (fun σ : scales ↦ y σ)| := rfl

/-- Initialization sensitivity is nonnegative. -/
theorem initSensitivity_nonneg (scales : Finset ℝ) (y : ℝ → ℝ) :
    0 ≤ initSensitivity scales y := abs_nonneg _

private lemma sampleMean_scales_eq (scales : Finset ℝ) (f : ℝ → ℝ) :
    ProbabilityTheory.sampleMean (fun σ : scales ↦ f σ) =
      ProbabilityTheory.finsetSampleMean scales f := by
  rw [ProbabilityTheory.sampleMean_apply, ProbabilityTheory.finsetSampleMean_apply,
    Fintype.card_coe, Finset.univ_eq_attach,
    Finset.sum_attach scales f]

private lemma sampleMean_subtype_val_eq (scales : Finset ℝ) :
    ProbabilityTheory.sampleMean (Subtype.val : scales → ℝ) =
      ProbabilityTheory.finsetSampleMean scales id :=
  sampleMean_scales_eq scales id

/-- Centered-sum formula for `ProbabilityTheory.olsTSS` across a finite sweep $\Sigma$. -/
theorem olsTSS_scales_eq_sum (scales : Finset ℝ) :
    ProbabilityTheory.olsTSS (Subtype.val : scales → ℝ) =
      ∑ σ ∈ scales, (σ - ProbabilityTheory.finsetSampleMean scales id) ^ 2 := by
  rw [ProbabilityTheory.olsTSS_def, sampleMean_subtype_val_eq scales, Finset.univ_eq_attach]
  exact Finset.sum_attach scales fun σ ↦ (σ - ProbabilityTheory.finsetSampleMean scales id) ^ 2

/-- Centered-sum formula for `initSensitivity` over a finite initialization-scale sweep $\Sigma$,
bridging `ProbabilityTheory.olsSlope`, `ProbabilityTheory.olsTSS`, and
`ProbabilityTheory.finsetSampleMean`. -/
theorem initSensitivity_eq_abs_sum_div (scales : Finset ℝ) (y : ℝ → ℝ) :
    initSensitivity scales y =
      |(∑ σ ∈ scales, (σ - ProbabilityTheory.finsetSampleMean scales id) *
          (y σ - ProbabilityTheory.finsetSampleMean scales y)) /
        ProbabilityTheory.olsTSS (Subtype.val : scales → ℝ)| := by
  rw [initSensitivity_def, ProbabilityTheory.olsSlope_eq_sum_centerVec_div]
  congr 1
  have hnum : (∑ σ : scales, ProbabilityTheory.centerVec (Subtype.val : scales → ℝ) σ *
        ProbabilityTheory.centerVec (fun s : scales ↦ y s) σ) =
      ∑ σ ∈ scales, (σ - ProbabilityTheory.finsetSampleMean scales id) *
        (y σ - ProbabilityTheory.finsetSampleMean scales y) := by
    simp only [ProbabilityTheory.centerVec_apply, sampleMean_subtype_val_eq scales,
      sampleMean_scales_eq scales y, Finset.univ_eq_attach]
    exact Finset.sum_attach scales fun σ ↦
      (σ - ProbabilityTheory.finsetSampleMean scales id) *
        (y σ - ProbabilityTheory.finsetSampleMean scales y)
  have hden : (∑ σ : scales, ProbabilityTheory.centerVec (Subtype.val : scales → ℝ) σ ^ 2) =
      ProbabilityTheory.olsTSS (Subtype.val : scales → ℝ) := by
    simp only [ProbabilityTheory.olsTSS_def, ProbabilityTheory.centerVec_apply]
  rw [hnum, hden]

/-- The total sum of squares `ProbabilityTheory.olsTSS` across $\Sigma$ is strictly positive if
and only if $\Sigma$ contains at least two distinct initialization scales. -/
theorem olsTSS_scales_pos_iff (scales : Finset ℝ) :
    0 < ProbabilityTheory.olsTSS (Subtype.val : scales → ℝ) ↔
      ∃ σ₁ ∈ scales, ∃ σ₂ ∈ scales, σ₁ ≠ σ₂ := by
  rw [ProbabilityTheory.olsTSS_pos_iff_sampleVariance_pos, ProbabilityTheory.sampleVariance_pos_iff]
  exact ⟨fun ⟨⟨σ₁, h₁⟩, ⟨σ₂, h₂⟩, hne⟩ ↦ ⟨σ₁, h₁, σ₂, h₂, hne⟩,
    fun ⟨σ₁, h₁, σ₂, h₂, hne⟩ ↦ ⟨⟨σ₁, h₁⟩, ⟨σ₂, h₂⟩, hne⟩⟩

/-- On an affine response $y(\sigma) = m \sigma + c$ over a sweep with positive scale variance,
`ProbabilityTheory.olsSlope` equals $m$ and `initSensitivity` equals $|m|$. -/
theorem olsSlope_scales_affine {scales : Finset ℝ}
    (hvar : 0 < ProbabilityTheory.olsTSS (Subtype.val : scales → ℝ)) (m c : ℝ) {y : ℝ → ℝ}
    (hy : ∀ σ ∈ scales, y σ = m * σ + c) :
    ProbabilityTheory.olsSlope (Subtype.val : scales → ℝ) (fun σ : scales ↦ y σ) = m ∧
      initSensitivity scales y = |m| := by
  have hsv : 0 < ProbabilityTheory.sampleVariance (Subtype.val : scales → ℝ) :=
    (ProbabilityTheory.olsTSS_pos_iff_sampleVariance_pos _).mp hvar
  have hzero : ∑ σ : scales, (y σ - (c + m * (σ : ℝ))) ^ 2 = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ by rw [hy σ.1 σ.2]; ring
  have hrss : ProbabilityTheory.olsRSS (Subtype.val : scales → ℝ) (fun σ : scales ↦ y σ) =
      ∑ σ : scales, (y σ - (c + m * (σ : ℝ))) ^ 2 :=
    le_antisymm (ProbabilityTheory.olsRSS_le_sum_sq_affine hsv (fun σ : scales ↦ y σ) c m)
      (hzero.symm ▸ ProbabilityTheory.olsRSS_nonneg _ _)
  have hsl : ProbabilityTheory.olsSlope (Subtype.val : scales → ℝ) (fun σ : scales ↦ y σ) = m :=
    ((ProbabilityTheory.olsRSS_eq_sum_sq_affine_iff hsv (fun σ : scales ↦ y σ) c m).mp hrss).2.symm
  exact ⟨hsl, by rw [initSensitivity_def, hsl]⟩

/-- Upper bound on the OLS initialization sensitivity of expected metric performance in terms of
returned-predictor initialization memory over a sweep with positive scale variance. -/
theorem initSensitivity_le_of_returnedInitMemory {Ω Pred : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℝ → Ω → Pred) (m : Pred → ℝ)
    {scales : Finset ℝ} (hscales : scales.Nonempty)
    (hvar : 0 < ProbabilityTheory.olsTSS (Subtype.val : scales → ℝ)) :
    initSensitivity scales (expectedMetric μ A m) ≤
      ((∑ σ ∈ scales, |σ - ProbabilityTheory.finsetSampleMean scales id|) /
        (2 * ProbabilityTheory.olsTSS (Subtype.val : scales → ℝ))) *
        returnedInitMemory μ A m scales hscales := by
  let y := expectedMetric μ A m
  let mid := (scales.sup' hscales y + scales.inf' hscales y) / 2
  let x : scales → ℝ := Subtype.val
  have hshift : (∑ σ ∈ scales, (σ - ProbabilityTheory.finsetSampleMean scales id) *
        (y σ - ProbabilityTheory.finsetSampleMean scales y)) =
      ∑ σ ∈ scales, (σ - ProbabilityTheory.finsetSampleMean scales id) * (y σ - mid) := by
    have hsum0 : ∑ σ ∈ scales, (σ - ProbabilityTheory.finsetSampleMean scales id) = 0 := by
      have hc := ProbabilityTheory.sum_centerVec x
      simp only [ProbabilityTheory.centerVec_apply, x, sampleMean_subtype_val_eq scales,
        Finset.univ_eq_attach] at hc
      rwa [Finset.sum_attach scales
        (fun σ ↦ σ - ProbabilityTheory.finsetSampleMean scales id)] at hc
    have hdiff : ∀ σ, (σ - ProbabilityTheory.finsetSampleMean scales id) *
          (y σ - ProbabilityTheory.finsetSampleMean scales y) -
        (σ - ProbabilityTheory.finsetSampleMean scales id) * (y σ - mid) =
        (mid - ProbabilityTheory.finsetSampleMean scales y) *
          (σ - ProbabilityTheory.finsetSampleMean scales id) := fun _ ↦ by ring
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [hdiff, ← Finset.mul_sum, hsum0, mul_zero]
  have hbd : |∑ σ ∈ scales, (σ - ProbabilityTheory.finsetSampleMean scales id) * (y σ - mid)| ≤
      (returnedInitMemory μ A m scales hscales / 2) *
        ∑ σ ∈ scales, |σ - ProbabilityTheory.finsetSampleMean scales id| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ hσ ↦ ?_
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) (abs_nonneg _)
    have hsup := Finset.le_sup' y hσ
    have hinf := Finset.inf'_le y hσ
    rw [returnedInitMemory_def]
    constructor <;> dsimp [y, mid] at * <;> linarith
  rw [initSensitivity_eq_abs_sum_div, hshift, abs_div, abs_of_pos hvar]
  calc |∑ σ ∈ scales, (σ - ProbabilityTheory.finsetSampleMean scales id) * (y σ - mid)| /
        ProbabilityTheory.olsTSS x
      ≤ ((returnedInitMemory μ A m scales hscales / 2) *
          ∑ σ ∈ scales, |σ - ProbabilityTheory.finsetSampleMean scales id|) /
          ProbabilityTheory.olsTSS x :=
        div_le_div_of_nonneg_right hbd hvar.le
    _ = ((∑ σ ∈ scales, |σ - ProbabilityTheory.finsetSampleMean scales id|) /
          (2 * ProbabilityTheory.olsTSS x)) *
          returnedInitMemory μ A m scales hscales := by ring

/-- Zero returned-predictor initialization memory implies zero OLS initialization sensitivity. -/
theorem initSensitivity_eq_zero_of_returnedInitMemory_eq_zero {Ω Pred : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ℝ → Ω → Pred) (m : Pred → ℝ)
    {scales : Finset ℝ} (hscales : scales.Nonempty)
    (hmem : returnedInitMemory μ A m scales hscales = 0) :
    initSensitivity scales (expectedMetric μ A m) = 0 := by
  have hconst := (returnedInitMemory_eq_zero_iff μ A m scales hscales).mp hmem
  obtain ⟨σ₀, hσ₀⟩ := hscales
  have hy : (fun σ : scales ↦ expectedMetric μ A m σ) = fun _ ↦ expectedMetric μ A m σ₀ :=
    funext fun σ ↦ hconst σ.1 σ.2 σ₀ hσ₀
  rw [initSensitivity_def, hy, ProbabilityTheory.olsSlope_def,
    ProbabilityTheory.sampleCovariance_comm, ProbabilityTheory.sampleCovariance_const_left,
    zero_div, abs_zero]

end

end Papers.arxiv_2605_29152
