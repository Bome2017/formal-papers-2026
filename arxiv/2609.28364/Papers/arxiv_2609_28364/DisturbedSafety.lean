module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yu, Chuchu Fan, "LEAP-CBF: A
   Safety Filter for Uncertain Systems with Least-Effort Adversarial Potentials",
   arXiv:2609.28364 (v1), https://arxiv.org/abs/2609.28364. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28364.LEAPValue

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Safety for Disturbed Systems: Disturbance-Budget Certificates and Switching Filters

Formalizes the first part of Section IV of *LEAP-CBF: A Safety Filter for Uncertain Systems with
Least-Effort Adversarial Potentials* (`arXiv:2609.28364v1`):

1. **Cumulative disturbance budget and admissible disturbances (Eqs. 10–11, Definition 2)**:
   `disturbanceBudget` ($A_t = \int_0^t \ell(d_s)\,ds$), FTC right-derivative
   (`hasDerivWithinAt_disturbanceBudget_of_rightContinuous`, `hasDerivWithinAt_disturbanceBudget`),
   `admissibleDisturbances` ($\mathcal{D}_{\mathrm{feas}} = \{d : A_t < D, \forall t \geq 0\}$),
   time-shift invariance of $\mathcal{D}_{\mathrm{feas}}$, and **Definition 2**
   (`IsDisturbanceBudgetSafe`).
2. **Theorem 2 (`\label{thm:budget}`, Eq. 12)**: `leapSafeSet_disturbanceBudgetSafe_ennreal`
   (covering both finite $J^{\pi_{\mathrm{fb}}}(x_0)$ and $J^{\pi_{\mathrm{fb}}}(x_0) = \infty$)
   and `leapSafeSet_disturbanceBudgetSafe` proving that under the fallback policy
   $\pi_{\mathrm{fb}}$, every state $x_0 \in \mathcal{S}_D$ is safe under disturbance budget $D$.
3. **Switching safety filter $\pi_{\mathrm{sw}}$ (Eq. 13), Theorem 3 (`\label{thm:budget_switch}`),
   and Corollary 1 (`\label{thm:switch_qp}`)**: `switchingFilter`, the last-threshold-crossing
   lemma `exists_last_threshold_crossing` ($s = \max\{t \in [0, T] : J^{\pi_{\mathrm{fb}}}(x_t) =
   D\}$), **Theorem 3** (`switchingFilter_disturbanceBudgetSafe`), and **Corollary 1**
   (`switchingQPFilter`, `switchingQPFilter_disturbanceBudgetSafe`).

The disturbance-budget CBF-QP filter (Eqs. 14–15), Theorem 4 (`\label{thm:budget_qp}`), and the
control-affine quadratic-effort QP reduction are formalized in
`Papers.«arxiv-2609.28364».BudgetQP`.

## Main declarations

* `Papers.«arxiv-2609.28364».disturbanceBudget`,
  `Papers.«arxiv-2609.28364».admissibleDisturbances`
* `Papers.«arxiv-2609.28364».hasDerivWithinAt_disturbanceBudget_of_rightContinuous`,
  `Papers.«arxiv-2609.28364».hasDerivWithinAt_disturbanceBudget`,
  `Papers.«arxiv-2609.28364».continuousOn_disturbanceBudget_of_integrable`
* `Papers.«arxiv-2609.28364».IsDisturbanceBudgetSafe`
* `Papers.«arxiv-2609.28364».leapSafeSet_disturbanceBudgetSafe_ennreal`,
  `Papers.«arxiv-2609.28364».leapSafeSet_disturbanceBudgetSafe`
* `Papers.«arxiv-2609.28364».switchingFilter`,
  `Papers.«arxiv-2609.28364».switchingFilter_disturbanceBudgetSafe`
* `Papers.«arxiv-2609.28364».switchingQPFilter`,
  `Papers.«arxiv-2609.28364».switchingQPFilter_disturbanceBudgetSafe`
-/

public section

namespace Papers.arxiv_2609_28364

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ## 1. Disturbance Budget $A_t$, Admissible Signals $\mathcal{D}_{\mathrm{feas}}$, and
Definition 2 (Eqs. 10–11) -/

section DisturbanceBudgetDefs

variable {E U_type D_type : Type*}

/-- **Cumulative disturbance budget (accumulated effort)** $A_t = \int_0^t \ell(d_s)\, ds$
(Section IV, Eq. 10, `\label{eq:disturbance_budget}`). -/
noncomputable def disturbanceBudget (ℓ : D_type → ℝ) (d : ℝ → D_type) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ℓ (d s)

theorem disturbanceBudget_def (ℓ : D_type → ℝ) (d : ℝ → D_type) (t : ℝ) :
    disturbanceBudget ℓ d t = ∫ s in (0 : ℝ)..t, ℓ (d s) := by rfl

@[simp, grind =]
theorem disturbanceBudget_apply (ℓ : D_type → ℝ) (d : ℝ → D_type) (t : ℝ) :
    disturbanceBudget ℓ d t = ∫ s in (0 : ℝ)..t, ℓ (d s) := by rfl

theorem disturbanceBudget_zero (ℓ : D_type → ℝ) (d : ℝ → D_type) :
    disturbanceBudget ℓ d 0 = 0 :=
  intervalIntegral.integral_same

/-- When the effort rate `ℓ` is nonnegative on `D_set`, the accumulated disturbance effort $A_t$ is
nonnegative for all $t \geq 0$. -/
theorem disturbanceBudget_nonneg {D_set : Set D_type} {ℓ : D_type → ℝ} {d : ℝ → D_type} {t : ℝ}
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w) (hd : ∀ s ∈ Icc 0 t, d s ∈ D_set) (ht : 0 ≤ t) :
    0 ≤ disturbanceBudget ℓ d t :=
  intervalIntegral.integral_nonneg ht fun s hs ↦ hℓ (d s) (hd s hs)

/-- **Time-shift identity for accumulated disturbance effort** (Section IV, Theorem 3 proof,
line 393): for the shifted disturbance $\widetilde{d}_t = d_{t+s}$, the accumulated effort
satisfies $\widetilde{A}_t = A_{t+s} - A_s$. -/
theorem disturbanceBudget_shift {ℓ : D_type → ℝ} {d : ℝ → D_type} {s t : ℝ}
    (hint₁ : IntervalIntegrable (fun τ ↦ ℓ (d τ)) volume 0 s)
    (hint₂ : IntervalIntegrable (fun τ ↦ ℓ (d τ)) volume s (t + s)) :
    disturbanceBudget ℓ (fun τ ↦ d (τ + s)) t =
      disturbanceBudget ℓ d (t + s) - disturbanceBudget ℓ d s := by
  rw [disturbanceBudget_apply, integral_comp_add_right (fun τ ↦ ℓ (d τ)) s, zero_add]
  have hsum := integral_add_adjacent_intervals hint₁ hint₂
  simp only [disturbanceBudget_apply]
  linarith

/-- Continuity of $t \mapsto A_t$ on $[0, T]$ whenever $t \mapsto \ell(d_t)$ is interval-integrable
on $[0, T]$. -/
theorem continuousOn_disturbanceBudget_of_integrable {ℓ : D_type → ℝ} {d : ℝ → D_type} {T : ℝ}
    (hT : 0 ≤ T) (hint : IntervalIntegrable (fun s ↦ ℓ (d s)) volume 0 T) :
    ContinuousOn (disturbanceBudget ℓ d) (Icc 0 T) := by
  change ContinuousOn (fun b ↦ ∫ s in (0 : ℝ)..b, ℓ (d s)) (Icc 0 T)
  simpa only [uIcc_of_le hT] using
    intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc

/-- Right-hand derivative $\dot{A}_t = \ell(d_t)$ of the accumulated disturbance effort along any
interval-integrable disturbance whose effort profile $t \mapsto \ell(d_t)$ is strongly measurable
and right-continuous at $t \in [0, T)$ (covers piecewise-continuous / step-pulse disturbances as
well as continuous disturbances). -/
theorem hasDerivWithinAt_disturbanceBudget_of_rightContinuous {ℓ : D_type → ℝ} {d : ℝ → D_type}
    {T t : ℝ}
    (hint : IntervalIntegrable (fun s ↦ ℓ (d s)) volume 0 T)
    (hmeas : StronglyMeasurableAtFilter (fun s ↦ ℓ (d s)) (𝓝[Ici t] t) volume)
    (hrc : ContinuousWithinAt (fun s ↦ ℓ (d s)) (Ici t) t)
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (disturbanceBudget ℓ d) (ℓ (d t)) (Ici t) t := by
  have hint_t : IntervalIntegrable (fun s ↦ ℓ (d s)) volume 0 t :=
    hint.mono_set (uIcc_subset_uIcc_left (by
      rw [uIcc_of_le (ht.1.trans ht.2.le)]
      exact ⟨ht.1, ht.2.le⟩))
  have : Fact (t ∈ Icc t T) := ⟨left_mem_Icc.mpr ht.2.le⟩
  have hprim : HasDerivWithinAt (disturbanceBudget ℓ d) (ℓ (d t)) (Icc t T) t :=
    integral_hasDerivWithinAt_right hint_t
      (hmeas.filter_mono (nhdsWithin_mono t Icc_subset_Ici_self))
      (hrc.mono Icc_subset_Ici_self)
  exact hprim.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht.2)

/-- Right-hand derivative $\dot{A}_t = \ell(d_t)$ of the accumulated disturbance effort along a
disturbance signal with continuous effort profile $t \mapsto \ell(d_t)$ on $[0, T]$ (Section IV,
Theorem 4 proof, line 423). -/
theorem hasDerivWithinAt_disturbanceBudget {ℓ : D_type → ℝ} {d : ℝ → D_type} {T t : ℝ}
    (hcont : ContinuousOn (fun s ↦ ℓ (d s)) (Icc 0 T)) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (disturbanceBudget ℓ d) (ℓ (d t)) (Ici t) t := by
  have ht_mem : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  have : Fact (t ∈ Icc 0 T) := ⟨ht_mem⟩
  have hint : IntervalIntegrable (fun s ↦ ℓ (d s)) volume 0 t :=
    (hcont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
  have hprim : HasDerivWithinAt (disturbanceBudget ℓ d) (ℓ (d t)) (Icc 0 T) t :=
    integral_hasDerivWithinAt_right hint
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hcont t ht_mem)
  have hmem : Icc 0 T ∈ 𝓝[Ici t] t :=
    mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
      fun s hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
  exact hprim.mono_of_mem_nhdsWithin hmem

/-- Continuity of $t \mapsto A_t$ on $[0, T]$ when $t \mapsto \ell(d_t)$ is continuous on
$[0, T]$. -/
theorem continuousOn_disturbanceBudget {ℓ : D_type → ℝ} {d : ℝ → D_type} {T : ℝ}
    (hT : 0 ≤ T) (hcont : ContinuousOn (fun s ↦ ℓ (d s)) (Icc 0 T)) :
    ContinuousOn (disturbanceBudget ℓ d) (Icc 0 T) :=
  continuousOn_disturbanceBudget_of_integrable hT
    (by rwa [uIcc_of_le hT] : ContinuousOn (fun s ↦ ℓ (d s)) (uIcc 0 T)).intervalIntegrable

/-- **Admissible disturbance signals** $\mathcal{D}_{\mathrm{feas}} = \{(d_t)_{t \geq 0} : A_t < D,
\forall t \geq 0\}$ (Section IV, Eq. 11). -/
def admissibleDisturbances (D_set : Set D_type) (ℓ : D_type → ℝ) (D : ℝ) : Set (ℝ → D_type) :=
  {d | (∀ t ≥ 0, d t ∈ D_set) ∧
    (∀ t ≥ 0, IntervalIntegrable (fun s ↦ ℓ (d s)) volume 0 t) ∧
    ∀ t ≥ 0, disturbanceBudget ℓ d t < D}

theorem admissibleDisturbances_def (D_set : Set D_type) (ℓ : D_type → ℝ) (D : ℝ) :
    admissibleDisturbances D_set ℓ D =
      {d | (∀ t ≥ 0, d t ∈ D_set) ∧
        (∀ t ≥ 0, IntervalIntegrable (fun s ↦ ℓ (d s)) volume 0 t) ∧
        ∀ t ≥ 0, disturbanceBudget ℓ d t < D} := by rfl

@[simp, grind =]
theorem mem_admissibleDisturbances_iff {D_set : Set D_type} {ℓ : D_type → ℝ} {D : ℝ}
    {d : ℝ → D_type} :
    d ∈ admissibleDisturbances D_set ℓ D ↔
      (∀ t ≥ 0, d t ∈ D_set) ∧
        (∀ t ≥ 0, IntervalIntegrable (fun s ↦ ℓ (d s)) volume 0 t) ∧
        ∀ t ≥ 0, disturbanceBudget ℓ d t < D := Iff.rfl

/-- For any $D > 0$, if $0 \in \mathcal{D}$ and $\ell(0) = 0$, the zero disturbance signal belongs
to $\mathcal{D}_{\mathrm{feas}}$. -/
theorem zero_mem_admissibleDisturbances [Zero D_type] {D_set : Set D_type} {ℓ : D_type → ℝ}
    {D : ℝ} (hD : 0 < D) (h0 : (0 : D_type) ∈ D_set) (hℓ0 : ℓ 0 = 0) :
    (fun _ : ℝ ↦ (0 : D_type)) ∈ admissibleDisturbances D_set ℓ D := by
  refine mem_admissibleDisturbances_iff.mpr ⟨fun _ _ ↦ h0, fun _ _ ↦ by simp [hℓ0], fun t _ ↦ ?_⟩
  simp [disturbanceBudget_apply, hℓ0, hD]

/-- **Time-shift invariance of $\mathcal{D}_{\mathrm{feas}}$** (Section IV, Theorem 3 proof,
line 393): if $d \in \mathcal{D}_{\mathrm{feas}}$, $\ell \geq 0$ on `D_set`, and $s \geq 0$, then
the shifted disturbance $\widetilde{d}_t = d_{t+s}$ belongs to $\mathcal{D}_{\mathrm{feas}}$ since
$\widetilde{A}_t = A_{t+s} - A_s \leq A_{t+s} < D$ for all $t \geq 0$. -/
theorem shift_mem_admissibleDisturbances {D_set : Set D_type} {ℓ : D_type → ℝ} {D : ℝ}
    {d : ℝ → D_type} {s : ℝ}
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w) (hd : d ∈ admissibleDisturbances D_set ℓ D) (hs : 0 ≤ s) :
    (fun t ↦ d (t + s)) ∈ admissibleDisturbances D_set ℓ D := by
  have hd' := mem_admissibleDisturbances_iff.mp hd
  refine mem_admissibleDisturbances_iff.mpr
    ⟨fun t ht ↦ hd'.1 (t + s) (add_nonneg ht hs), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hint_ts : IntervalIntegrable (fun τ ↦ ℓ (d τ)) volume s (t + s) :=
      (hd'.2.1 (t + s) (add_nonneg ht hs)).mono_set
        (by rw [uIcc_of_le (le_add_of_nonneg_left ht), uIcc_of_le (add_nonneg ht hs)]
            exact Icc_subset_Icc_left hs)
    simpa [zero_add] using hint_ts.comp_add_right s
  · have hint₁ : IntervalIntegrable (fun τ ↦ ℓ (d τ)) volume 0 s := hd'.2.1 s hs
    have hint₂ : IntervalIntegrable (fun τ ↦ ℓ (d τ)) volume s (t + s) :=
      (hd'.2.1 (t + s) (add_nonneg ht hs)).mono_set
        (by rw [uIcc_of_le (le_add_of_nonneg_left ht), uIcc_of_le (add_nonneg ht hs)]
            exact Icc_subset_Icc_left hs)
    have hAs_nonneg : 0 ≤ disturbanceBudget ℓ d s :=
      disturbanceBudget_nonneg hℓ (fun τ hτ ↦ hd'.1 τ hτ.1) hs
    have hAts_lt : disturbanceBudget ℓ d (t + s) < D :=
      hd'.2.2 (t + s) (add_nonneg ht hs)
    rw [disturbanceBudget_shift hint₁ hint₂]
    linarith

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 2 (Disturbance-Budget Safety)** (Section IV, lines 332–334):
For a given disturbance budget $D > 0$, a system started from $x_0$ under feedback policy $\pi$ is
**safe under budget $D$** if no trajectory driven by an admissible disturbance signal
$(d_t)_{t \geq 0} \in \mathcal{D}_{\mathrm{feas}}$ ever enters the failure set $\mathcal{F}$. -/
def IsDisturbanceBudgetSafe (f : E → U_type → D_type → E) (X : Set E) (D_set : Set D_type)
    (F : Set E) (ℓ : D_type → ℝ) (D : ℝ) (π : E → U_type) (x₀ : E) : Prop :=
  ∀ d ∈ admissibleDisturbances D_set ℓ D, ∀ T ≥ 0, ∀ x : ℝ → E,
    x 0 = x₀ → IsDisturbedTrajectoryOn f X T x (fun t ↦ π (x t)) d →
      ∀ t ∈ Icc 0 T, x t ∉ F

theorem isDisturbanceBudgetSafe_def (f : E → U_type → D_type → E) (X : Set E)
    (D_set : Set D_type) (F : Set E) (ℓ : D_type → ℝ) (D : ℝ) (π : E → U_type) (x₀ : E) :
    IsDisturbanceBudgetSafe f X D_set F ℓ D π x₀ =
      (∀ d ∈ admissibleDisturbances D_set ℓ D, ∀ T ≥ 0, ∀ x : ℝ → E,
        x 0 = x₀ → IsDisturbedTrajectoryOn f X T x (fun t ↦ π (x t)) d →
          ∀ t ∈ Icc 0 T, x t ∉ F) := by rfl

@[grind =]
theorem isDisturbanceBudgetSafe_iff {f : E → U_type → D_type → E} {X : Set E}
    {D_set : Set D_type} {F : Set E} {ℓ : D_type → ℝ} {D : ℝ} {π : E → U_type} {x₀ : E} :
    IsDisturbanceBudgetSafe f X D_set F ℓ D π x₀ ↔
      ∀ d ∈ admissibleDisturbances D_set ℓ D, ∀ T ≥ 0, ∀ x : ℝ → E,
        x 0 = x₀ → IsDisturbedTrajectoryOn f X T x (fun t ↦ π (x t)) d →
          ∀ t ∈ Icc 0 T, x t ∉ F := Iff.rfl

/-- Characterization of `IsDisturbanceBudgetSafe` by terminal-time failure avoidance: since any
trajectory on `[0, T]` restricts to `[0, t]` for `t ∈ [0, T]`, avoiding `F` at all `t ∈ [0, T]` is
equivalent to avoiding `F` at the terminal time `T` of every finite-horizon trajectory. -/
theorem isDisturbanceBudgetSafe_iff_terminal {f : E → U_type → D_type → E} {X : Set E}
    {D_set : Set D_type} {F : Set E} {ℓ : D_type → ℝ} {D : ℝ} {π : E → U_type} {x₀ : E} :
    IsDisturbanceBudgetSafe f X D_set F ℓ D π x₀ ↔
      ∀ d ∈ admissibleDisturbances D_set ℓ D, ∀ T ≥ 0, ∀ x : ℝ → E,
        x 0 = x₀ → IsDisturbedTrajectoryOn f X T x (fun t ↦ π (x t)) d → x T ∉ F := by
  refine ⟨fun h d hd T hT x hx₀ hx ↦ h d hd T hT x hx₀ hx T ⟨hT, le_rfl⟩,
    fun h d hd T _ x hx₀ hx t ht ↦ h d hd t ht.1 x hx₀ (hx.restrict ht.1 ht.2)⟩

/-- Any global trajectory on `[0, ∞)` from a disturbance-budget-safe initial state `x₀` under
$d \in \mathcal{D}_{\mathrm{feas}}$ avoids the failure set $\mathcal{F}$ for all $t \geq 0$. -/
theorem IsDisturbanceBudgetSafe.not_mem_failureSet_of_global
    {f : E → U_type → D_type → E} {X : Set E} {D_set : Set D_type} {F : Set E}
    {ℓ : D_type → ℝ} {D : ℝ} {π : E → U_type} {x₀ : E} {x : ℝ → E} {d : ℝ → D_type}
    (hsafe : IsDisturbanceBudgetSafe f X D_set F ℓ D π x₀)
    (hd : d ∈ admissibleDisturbances D_set ℓ D)
    (hx : IsGlobalDisturbedTrajectory f X x₀ x (fun t ↦ π (x t)) d)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∉ F :=
  hsafe d hd t ht x hx.init (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

end DisturbanceBudgetDefs

/-! ## 2. Theorem 2: Disturbance-Budget Safety Certificate (`\label{thm:budget}`, Eq. 12) -/

section Theorem2

variable {E U_type D_type : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 2 (extended-real form, including $J^{\pi_{\mathrm{fb}}}(x_0) = \infty$)**
(Section IV, Theorem 2, Eq. 12 & line 374):
If $D \leq J^{\pi_{\mathrm{fb}}}(x_0)$ in `[0, ∞]` (including the case
$J^{\pi_{\mathrm{fb}}}(x_0) = \top = \infty$), then under the fallback policy $\pi_{\mathrm{fb}}$,
`x₀` is safe under disturbance budget `D`. -/
theorem leapSafeSet_disturbanceBudgetSafe_ennreal
    {f : E → U_type → D_type → E} {X : Set E} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {D : ℝ} {x₀ : E}
    (hx₀ : ENNReal.ofReal D ≤ leapValueENNReal f X D_set F π_fb ℓ x₀) :
    IsDisturbanceBudgetSafe f X D_set F ℓ D π_fb x₀ := by
  rw [isDisturbanceBudgetSafe_iff_terminal]
  intro d hd T hT x hx₀_init hx hxTF
  have hd' := mem_admissibleDisturbances_iff.mp hd
  have hfeas : IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d :=
    isFeasibleFailureTrajectory_iff.mpr ⟨hx₀_init, hx, fun t ht ↦ hd'.1 t ht.1, hd'.2.1 T hT, hxTF⟩
  have hle : ENNReal.ofReal D ≤ ENNReal.ofReal (disturbanceBudget ℓ d T) :=
    hx₀.trans (leapValueENNReal_le_of_feasible hfeas)
  have hD_pos : 0 < D := by simpa only [disturbanceBudget_zero] using hd'.2.2 0 le_rfl
  have hlt : ENNReal.ofReal (disturbanceBudget ℓ d T) < ENNReal.ofReal D :=
    (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr (hd'.2.2 T hT)
  exact not_lt_of_ge hle hlt

/-- **Theorem 2 (Disturbance-budget safety certificate, `\label{thm:budget}`)**
(Section IV, lines 366–375, Eq. 12):
$J_D^{\pi_{\mathrm{fb}}}$ certifies the safety of the set $\mathcal{S}_D$ under budget $D$ in the
sense that, under the fallback policy $\pi_{\mathrm{fb}}$, all states $x_0 \in \mathcal{S}_D$ are
safe under budget $D$. -/
theorem leapSafeSet_disturbanceBudgetSafe
    {f : E → U_type → D_type → E} {X : Set E} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {D : ℝ} {x₀ : E}
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hx₀ : x₀ ∈ leapSafeSet X (leapValue f X D_set F π_fb ℓ) D) :
    IsDisturbanceBudgetSafe f X D_set F ℓ D π_fb x₀ := by
  rw [isDisturbanceBudgetSafe_iff_terminal]
  intro d hd T hT x hx₀_init hx hxTF
  have hd' := mem_admissibleDisturbances_iff.mp hd
  have hfeas : IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d :=
    isFeasibleFailureTrajectory_iff.mpr ⟨hx₀_init, hx, fun t ht ↦ hd'.1 t ht.1, hd'.2.1 T hT, hxTF⟩
  have hJ_le : leapValue f X D_set F π_fb ℓ x₀ ≤ disturbanceBudget ℓ d T :=
    leapValue_le_of_feasible hℓ hfeas
  have hD_le : D ≤ leapValue f X D_set F π_fb ℓ x₀ := (mem_leapSafeSet_iff.mp hx₀).2
  have hAT_lt : disturbanceBudget ℓ d T < D := hd'.2.2 T hT
  linarith

end Theorem2

/-! ## 3. Switching Safety Filter $\pi_{\mathrm{sw}}$ (Eq. 13), Theorem 3, and Corollary 1 -/

section SwitchingFilter

variable {E U_type D_type : Type*}

/-- **Switching safety filter** $\pi_{\mathrm{sw}}$ (Section IV, Eq. 13,
`\label{eq:budget_switch}`): returns $\pi_{\mathrm{nom}}(x)$ when
$J_D^{\pi_{\mathrm{fb}}}(x) > 0$ and $\pi_{\mathrm{fb}}(x)$ when
$J_D^{\pi_{\mathrm{fb}}}(x) \leq 0$. -/
noncomputable def switchingFilter (J : E → ℝ) (D : ℝ) (π_nom π_fb : E → U_type) (x : E) :
    U_type :=
  if 0 < shiftedLEAP J D x then π_nom x else π_fb x

theorem switchingFilter_def (J : E → ℝ) (D : ℝ) (π_nom π_fb : E → U_type) (x : E) :
    switchingFilter J D π_nom π_fb x =
      if 0 < shiftedLEAP J D x then π_nom x else π_fb x := by rfl

@[grind =]
theorem switchingFilter_of_pos {J : E → ℝ} {D : ℝ} (π_nom π_fb : E → U_type) {x : E}
    (h : 0 < shiftedLEAP J D x) :
    switchingFilter J D π_nom π_fb x = π_nom x :=
  ite_eq_left h

@[grind =]
theorem switchingFilter_of_nonpos {J : E → ℝ} {D : ℝ} (π_nom π_fb : E → U_type) {x : E}
    (h : shiftedLEAP J D x ≤ 0) :
    switchingFilter J D π_nom π_fb x = π_fb x :=
  ite_eq_right (not_lt.mpr h)

/-- **Last threshold crossing lemma** (Section IV, Theorem 3 proof, line 391):
if a continuous scalar trajectory $g : \mathbb{R} \to \mathbb{R}$ on $[0, T]$ ($0 \leq T$) starts at
$g(0) \geq D$ and ends at $g(T) < D$, then
$s \coloneqq \sup\{t \in [0, T] : g(t) \geq D\}$ satisfies $s \in [0, T)$, $g(s) = D$, and
$g(t) < D$ for all $t \in (s, T]$ (hence $g(t) \leq D$ for all $t \in [s, T]$). -/
theorem exists_last_threshold_crossing {g : ℝ → ℝ} {T D : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) (h0 : D ≤ g 0) (hT_lt : g T < D) :
    ∃ s ∈ Ico 0 T, g s = D ∧ (∀ t ∈ Ioc s T, g t < D) ∧ ∀ t ∈ Icc s T, g t ≤ D := by
  let S : Set ℝ := {t ∈ Icc 0 T | D ≤ g t}
  have hS_closed : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let s := sSup S
  have hmem : s ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, hT⟩, h0⟩ ⟨T, fun _ ht ↦ ht.1.2⟩
  have hs_lt : s < T := lt_of_le_of_ne hmem.1.2 fun h ↦ not_lt_of_ge (h ▸ hmem.2) hT_lt
  have hlt_after : ∀ t ∈ Ioc s T, g t < D := fun t ht ↦ by_contra fun hnot ↦
    not_le_of_gt ht.1 (le_csSup ⟨T, fun _ h ↦ h.1.2⟩
      ⟨⟨hmem.1.1.trans ht.1.le, ht.2⟩, not_lt.mp hnot⟩)
  have hle_s : g s ≤ D := by
    have hcont : ContinuousWithinAt g (Ioc s T) s :=
      (hg s hmem.1).mono fun t ht ↦ ⟨hmem.1.1.trans ht.1.le, ht.2⟩
    have hne : (𝓝[Ioc s T] s).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hs_lt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun t ht ↦ (hlt_after t ht).le)
  have hgs_eq : g s = D := le_antisymm hle_s hmem.2
  refine ⟨s, ⟨hmem.1.1, hs_lt⟩, hgs_eq, hlt_after, fun t ht ↦ ?_⟩
  exact ht.1.eq_or_lt.elim (fun h ↦ h ▸ hgs_eq.le) fun hgt ↦ (hlt_after t ⟨hgt, ht.2⟩).le

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3 (Disturbance-budget safety of the switching filter, `\label{thm:budget_switch}`)**
(Section IV, lines 385–395):
Suppose $J^{\pi_{\mathrm{fb}}}$ is finite and continuous on $\mathcal{X}$. Then, every
$x_0 \in \mathcal{S}_D$ is safe under budget $D$ under $\pi_{\mathrm{sw}}$. -/
theorem switchingFilter_disturbanceBudgetSafe
    {f : E → U_type → D_type → E} {X : Set E} {D_set : Set D_type} {F : Set E}
    {π_nom π_fb : E → U_type} {ℓ : D_type → ℝ} {D : ℝ} {x₀ : E}
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hJ_cont : ContinuousOn (leapValue f X D_set F π_fb ℓ) X)
    (hx₀ : x₀ ∈ leapSafeSet X (leapValue f X D_set F π_fb ℓ) D) :
    IsDisturbanceBudgetSafe f X D_set F ℓ D
      (switchingFilter (leapValue f X D_set F π_fb ℓ) D π_nom π_fb) x₀ := by
  let J := leapValue f X D_set F π_fb ℓ
  rw [isDisturbanceBudgetSafe_iff_terminal]
  intro d hd T hT x hx₀_init hx hxTF
  have hd' := mem_admissibleDisturbances_iff.mp hd
  have hD_pos : 0 < D := by simpa only [disturbanceBudget_zero] using hd'.2.2 0 le_rfl
  have hJx_cont : ContinuousOn (fun t ↦ J (x t)) (Icc 0 T) :=
    hJ_cont.comp hx.continuousOn fun t ht ↦ hx.mem_domain ht
  have hJ0 : D ≤ J (x 0) := hx₀_init.symm ▸ (mem_leapSafeSet_iff.mp hx₀).2
  have hJT : J (x T) < D := by
    dsimp only [J]
    rw [leapValue_eq_zero_of_mem_failureSet (hd'.1 0 le_rfl) (hx.mem_domain ⟨hT, le_rfl⟩) hxTF]
    exact hD_pos
  obtain ⟨s, hs, hJs_eq, _, hle_after⟩ :=
    exists_last_threshold_crossing hT hJx_cont hJ0 hJT
  have hs_Icc : s ∈ Icc 0 T := Ico_subset_Icc_self hs
  have hx_shift := hx.shift hs_Icc
  have hu_eq : EqOn (fun t ↦ switchingFilter J D π_nom π_fb (x (t + s)))
      (fun t ↦ π_fb (x (t + s))) (Ico 0 (T - s)) := by
    intro t ht
    have hts : t + s ∈ Icc s T := ⟨le_add_of_nonneg_left ht.1, by linarith [ht.2]⟩
    have hJD_nonpos : shiftedLEAP J D (x (t + s)) ≤ 0 := by
      rw [shiftedLEAP_apply]
      exact sub_nonpos.mpr (hle_after (t + s) hts)
    exact switchingFilter_of_nonpos π_nom π_fb hJD_nonpos
  have hx_fb : IsDisturbedTrajectoryOn f X (T - s) (fun t ↦ x (t + s))
      (fun t ↦ π_fb (x (t + s))) (fun t ↦ d (t + s)) :=
    hx_shift.congr_signals hu_eq (eqOn_refl _ _)
  have hxs_safe : x s ∈ leapSafeSet X J D :=
    mem_leapSafeSet_iff.mpr ⟨hx.mem_domain hs_Icc, hJs_eq.ge⟩
  have hd_shift : (fun t ↦ d (t + s)) ∈ admissibleDisturbances D_set ℓ D :=
    shift_mem_admissibleDisturbances hℓ hd hs.1
  have hsafe_s := leapSafeSet_disturbanceBudgetSafe hℓ hxs_safe
  have hnot_F := (isDisturbanceBudgetSafe_iff_terminal.mp hsafe_s)
    (fun t ↦ d (t + s)) hd_shift (T - s) (sub_nonneg.mpr hs.2.le)
    (fun t ↦ x (t + s)) (by simp) hx_fb
  rw [sub_add_cancel] at hnot_F
  exact hnot_F hxTF

/-- Nominal command of the CBF-QP switching filter: returns `π_qp x` when the CBF-QP feasible set
is nonempty and falls back to `π_fb x` otherwise. -/
noncomputable def qpOrFallback [Zero D_type]
    (f : E → U_type → D_type → E) (U : Set U_type) (J : E → ℝ) (D : ℝ) (α : ℝ → ℝ)
    (π_qp π_fb : E → U_type) (x : E) : U_type := by
  classical
  exact if (cbfQPFeasibleSet f U (shiftedLEAP J D) α x).Nonempty then π_qp x else π_fb x

/-- **CBF-QP switching safety filter** $\pi_{\mathrm{sw+qp}}$ (Section IV, Corollary 1,
`\label{thm:switch_qp}`, lines 396–400): applies the CBF-QP controller `π_qp` when
$J_D^{\pi_{\mathrm{fb}}}(x) > 0$ and the CBF-QP constraint set is nonempty, and switches to the
fallback policy $\pi_{\mathrm{fb}}$ whenever the QP is infeasible or
$J_D^{\pi_{\mathrm{fb}}}(x) \leq 0$. -/
noncomputable def switchingQPFilter [Zero D_type]
    (f : E → U_type → D_type → E) (U : Set U_type) (J : E → ℝ) (D : ℝ) (α : ℝ → ℝ)
    (π_qp π_fb : E → U_type) (x : E) : U_type := by
  classical
  exact if 0 < shiftedLEAP J D x ∧ (cbfQPFeasibleSet f U (shiftedLEAP J D) α x).Nonempty then
    π_qp x
  else
    π_fb x

theorem switchingQPFilter_of_pos_nonempty [Zero D_type]
    {f : E → U_type → D_type → E} {U : Set U_type} {J : E → ℝ} {D : ℝ} {α : ℝ → ℝ}
    (π_qp π_fb : E → U_type) {x : E}
    (hpos : 0 < shiftedLEAP J D x)
    (hfeas : (cbfQPFeasibleSet f U (shiftedLEAP J D) α x).Nonempty) :
    switchingQPFilter f U J D α π_qp π_fb x = π_qp x := by
  classical
  dsimp [switchingQPFilter]
  exact ite_eq_left ⟨hpos, hfeas⟩

theorem switchingQPFilter_of_not [Zero D_type]
    {f : E → U_type → D_type → E} {U : Set U_type} {J : E → ℝ} {D : ℝ} {α : ℝ → ℝ}
    (π_qp π_fb : E → U_type) {x : E}
    (hnot : ¬(0 < shiftedLEAP J D x ∧ (cbfQPFeasibleSet f U (shiftedLEAP J D) α x).Nonempty)) :
    switchingQPFilter f U J D α π_qp π_fb x = π_fb x := by
  classical
  dsimp [switchingQPFilter]
  exact ite_eq_right hnot

/-- $\pi_{\mathrm{sw+qp}}$ is a special case of $\pi_{\mathrm{sw}}$ whose nominal command defaults
to $\pi_{\mathrm{fb}}$ whenever the CBF-QP is infeasible. -/
theorem switchingQPFilter_eq_switchingFilter [Zero D_type]
    (f : E → U_type → D_type → E) (U : Set U_type) (J : E → ℝ) (D : ℝ) (α : ℝ → ℝ)
    (π_qp π_fb : E → U_type) :
    switchingQPFilter f U J D α π_qp π_fb =
      switchingFilter J D (qpOrFallback f U J D α π_qp π_fb) π_fb := by
  classical
  ext x
  dsimp only [switchingQPFilter, switchingFilter, qpOrFallback]
  by_cases h1 : 0 < shiftedLEAP J D x
  · by_cases h2 : (cbfQPFeasibleSet f U (shiftedLEAP J D) α x).Nonempty
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1]

/-- **Corollary 1 (Disturbance-budget safety of the switching CBF-QP filter,
`\label{thm:switch_qp}`)** (Section IV, lines 396–400):
For any $x_0 \in \mathcal{S}_D$, the system is safe under budget $D$ under
$\pi_{\mathrm{sw+qp}}$ (in particular for any CBF-QP minimizer selector `π_qp`). -/
theorem switchingQPFilter_disturbanceBudgetSafe [Zero D_type]
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type} {F : Set E}
    {α : ℝ → ℝ} {π_qp π_fb : E → U_type} {ℓ : D_type → ℝ} {D : ℝ} {x₀ : E}
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hJ_cont : ContinuousOn (leapValue f X D_set F π_fb ℓ) X)
    (hx₀ : x₀ ∈ leapSafeSet X (leapValue f X D_set F π_fb ℓ) D) :
    IsDisturbanceBudgetSafe f X D_set F ℓ D
      (switchingQPFilter f U (leapValue f X D_set F π_fb ℓ) D α π_qp π_fb) x₀ := by
  rw [switchingQPFilter_eq_switchingFilter]
  exact switchingFilter_disturbanceBudgetSafe hℓ hJ_cont hx₀

end SwitchingFilter

end Papers.arxiv_2609_28364
