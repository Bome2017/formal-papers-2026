module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Peter Quawas, Miroslav Krstic,
   Yuanyuan Shi, "Sampling-Horizon Neural Operator Predictors for Nonlinear Control under
   Delayed Inputs", arXiv:2603.29119 (v1), https://arxiv.org/abs/2603.29119. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29119.Operators

/-!
# Hybrid Sampling Schedules, Causal Input Histories, and Closed-Loop Well-Posedness

Formalization of the discrete sampling schedules, causal input-history segments `U_i`, the two
approximate predictor-feedback hybrid closed-loop systems (Case 1 and Case 2), and their global
Carathéodory well-posedness for `arXiv:2603.29119v1` (*"Sampling-Horizon Neural Operator
Predictors for Nonlinear Control under Delayed Inputs"*, Luke Bhan, Peter Quawas, Miroslav
Krstic, Yuanyuan Shi, 2026).

## Main declarations

- **Sampling schedules**:
  `Papers.arxiv_2603_29119.IsSamplingSchedule`,
  `Papers.arxiv_2603_29119.IsUniformSchedule`,
  `Papers.arxiv_2603_29119.IsBoundedSchedule`,
  `Papers.arxiv_2603_29119.IsSamplingSchedule.existsUnique_mem_Ico`,
  `Papers.arxiv_2603_29119.isSamplingSchedule_of_isUniformSchedule`,
  `Papers.arxiv_2603_29119.isBoundedSchedule_of_isUniformSchedule`.
- **Causal shifted input histories**:
  `Papers.arxiv_2603_29119.causalHistory`,
  `Papers.arxiv_2603_29119.isValidInputHistory_causalHistory`,
  `Papers.arxiv_2603_29119.predictorOp_congr_Ico`,
  `Papers.arxiv_2603_29119.samplingHorizonOp_congr_Ico`.
- **Closed-loop hybrid systems and global well-posedness**:
  `Papers.arxiv_2603_29119.IsCase1ClosedLoop`,
  `Papers.arxiv_2603_29119.IsCase2ClosedLoop`,
  `Papers.arxiv_2603_29119.exists_case1ClosedLoop`,
  `Papers.arxiv_2603_29119.exists_case2ClosedLoop`.

## Source correspondence

- `main.tex`, Section 1 (Notation: $U_i(\theta) = U(T_i + \theta)$
  for $\theta \in [-D, 0)$), Section 2 (Problem Formulation, Eqs. (1)–(8)), Section 4 (Case 1 and
  Case 2 closed-loop feedback laws, Eqs. (18)–(21)), and Appendix A.2 (well-posedness of the
  hybrid feedback law).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2603_29119

local notation "State" n:max => EuclideanSpace ℝ (Fin n)
local notation "Input" m:max => EuclideanSpace ℝ (Fin m)

/-! ### 1. Discrete Sampling Schedules of $\mathbb{R}_+$ -/

section SamplingSchedules

/-- A sequence of sampling instants `T : ℕ → ℝ` partitioning `[0, ∞)` with `T 0 = 0`, strict
monotonicity, and `T i → ∞`. -/
@[expose] def IsSamplingSchedule (T : ℕ → ℝ) : Prop :=
  T 0 = 0 ∧ StrictMono T ∧ Tendsto T atTop atTop

/-- Defining formula for `IsSamplingSchedule`. -/
theorem isSamplingSchedule_def (T : ℕ → ℝ) :
    IsSamplingSchedule T = (T 0 = 0 ∧ StrictMono T ∧ Tendsto T atTop atTop) := rfl

/-- Characterization of `IsSamplingSchedule`. -/
@[simp, grind =]
theorem isSamplingSchedule_iff {T : ℕ → ℝ} :
    IsSamplingSchedule T ↔ T 0 = 0 ∧ StrictMono T ∧ Tendsto T atTop atTop := Iff.rfl

/-- Uniform sampling schedule `T 0 = 0` and `T (i + 1) - T i = h` (Case 1). -/
@[expose] def IsUniformSchedule (T : ℕ → ℝ) (h : ℝ) : Prop :=
  T 0 = 0 ∧ ∀ i : ℕ, T (i + 1) - T i = h

/-- Defining formula for `IsUniformSchedule`. -/
theorem isUniformSchedule_def (T : ℕ → ℝ) (h : ℝ) :
    IsUniformSchedule T h = (T 0 = 0 ∧ ∀ i : ℕ, T (i + 1) - T i = h) := rfl

/-- Characterization of `IsUniformSchedule`. -/
@[simp, grind =]
theorem isUniformSchedule_iff {T : ℕ → ℝ} {h : ℝ} :
    IsUniformSchedule T h ↔ T 0 = 0 ∧ ∀ i : ℕ, T (i + 1) - T i = h := Iff.rfl

/-- Bounded non-uniform sampling schedule on `[0, ∞)` with `T (i + 1) - T i ≤ h` (Case 2). -/
@[expose] def IsBoundedSchedule (T : ℕ → ℝ) (h : ℝ) : Prop :=
  IsSamplingSchedule T ∧ ∀ i : ℕ, T (i + 1) - T i ≤ h

/-- Defining formula for `IsBoundedSchedule`. -/
theorem isBoundedSchedule_def (T : ℕ → ℝ) (h : ℝ) :
    IsBoundedSchedule T h = (IsSamplingSchedule T ∧ ∀ i : ℕ, T (i + 1) - T i ≤ h) := rfl

/-- Characterization of `IsBoundedSchedule`. -/
@[simp, grind =]
theorem isBoundedSchedule_iff {T : ℕ → ℝ} {h : ℝ} :
    IsBoundedSchedule T h ↔ IsSamplingSchedule T ∧ ∀ i : ℕ, T (i + 1) - T i ≤ h := Iff.rfl

namespace IsSamplingSchedule

variable {T : ℕ → ℝ}

theorem zero_eq (hT : IsSamplingSchedule T) : T 0 = 0 := hT.1
theorem strictMono (hT : IsSamplingSchedule T) : StrictMono T := hT.2.1
theorem tendsto_atTop (hT : IsSamplingSchedule T) : Tendsto T atTop atTop := hT.2.2

theorem nonneg (hT : IsSamplingSchedule T) (i : ℕ) : 0 ≤ T i :=
  hT.zero_eq ▸ hT.strictMono.monotone (Nat.zero_le i)

theorem lt_succ (hT : IsSamplingSchedule T) (i : ℕ) : T i < T (i + 1) :=
  hT.strictMono (Nat.lt_succ_self i)

theorem le_of_le (hT : IsSamplingSchedule T) {i j : ℕ} (hij : i ≤ j) : T i ≤ T j :=
  hT.strictMono.monotone hij

theorem exists_gt (hT : IsSamplingSchedule T) (t : ℝ) : ∃ N : ℕ, t < T N := by
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hT.tendsto_atTop) (t + 1)
  exact ⟨N, by linarith [hN N le_rfl]⟩

theorem existsUnique_mem_Ico (hT : IsSamplingSchedule T) {t : ℝ} (ht : 0 ≤ t) :
    ∃! i : ℕ, t ∈ Set.Ico (T i) (T (i + 1)) := by
  classical
  have hex : ∃ k : ℕ, t < T k := hT.exists_gt t
  let k₀ : ℕ := Nat.find hex
  have hk₀_gt : t < T k₀ := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have h0' : k₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', hT.zero_eq] at hk₀_gt
    linarith
  let i : ℕ := k₀ - 1
  have hi_succ : i + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
  have hi_le : T i ≤ t := by
    by_contra hlt
    exact Nat.find_min hex (Nat.sub_lt hk₀_pos Nat.one_pos) (not_le.mp hlt)
  refine ⟨i, ⟨hi_le, hi_succ ▸ hk₀_gt⟩, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hle : T (j + 1) ≤ T i := hT.le_of_le hji
    linarith [hj.2, hi_le]
  · have hle : T (i + 1) ≤ T j := hT.le_of_le hij
    linarith [hj.1, hi_succ ▸ hk₀_gt]

end IsSamplingSchedule

theorem isUniformSchedule_eq_mul {T : ℕ → ℝ} {h : ℝ} (hT : IsUniformSchedule T h) (i : ℕ) :
    T i = (i : ℝ) * h := by
  induction i with
  | zero => simp [hT.1]
  | succ i ih =>
    have hstep := hT.2 i
    push_cast
    linarith

theorem isSamplingSchedule_of_isUniformSchedule {T : ℕ → ℝ} {h : ℝ} (hh : 0 < h)
    (hT : IsUniformSchedule T h) : IsSamplingSchedule T := by
  refine ⟨hT.1, strictMono_nat_of_lt_succ fun i ↦ by linarith [hT.2 i], ?_⟩
  have hfun : T = fun i : ℕ ↦ (i : ℝ) * h := funext (isUniformSchedule_eq_mul hT)
  rw [hfun]
  exact Filter.Tendsto.atTop_mul_const hh tendsto_natCast_atTop_atTop

theorem isBoundedSchedule_of_isUniformSchedule {T : ℕ → ℝ} {h : ℝ} (hh : 0 < h)
    (hT : IsUniformSchedule T h) : IsBoundedSchedule T h :=
  ⟨isSamplingSchedule_of_isUniformSchedule hh hT, fun i ↦ (hT.2 i).le⟩

end SamplingSchedules

/-! ### 2. Causal Shifted Input Histories and Measurability Helpers -/

section CausalHistory

variable {n m : ℕ}

/-- Causal shifted input history `U_i(θ) = U(T_i + θ)` for `θ < 0`, zero-padded for `θ ≥ 0`
so that `causalHistory U T_i` depends strictly on `U` over `[T_i - D, T_i)`. -/
@[expose] noncomputable def causalHistory (U : ℝ → Input m) (t θ : ℝ) : Input m := by
  classical
  exact if θ < 0 then U (t + θ) else 0

/-- Defining formula for `causalHistory`. -/
theorem causalHistory_def (U : ℝ → Input m) (t : ℝ) :
    causalHistory U t = fun θ ↦ by classical exact if θ < 0 then U (t + θ) else 0 := rfl

@[simp]
theorem causalHistory_apply_of_neg (U : ℝ → Input m) (t : ℝ) {θ : ℝ} (hθ : θ < 0) :
    causalHistory U t θ = U (t + θ) := by
  rw [causalHistory_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hθ h

@[simp]
theorem causalHistory_apply_of_nonneg (U : ℝ → Input m) (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    causalHistory U t θ = 0 := by
  rw [causalHistory_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hθ)

/-- Translation invariance of `AEStronglyMeasurable` on compact intervals. -/
theorem aestronglyMeasurable_comp_add_left {E : Type*} [TopologicalSpace E]
    {g : ℝ → E} {a b s : ℝ}
    (hg : MeasureTheory.AEStronglyMeasurable g
      (MeasureTheory.volume.restrict (Set.Icc (s + a) (s + b)))) :
    MeasureTheory.AEStronglyMeasurable (fun θ ↦ g (s + θ))
      (MeasureTheory.volume.restrict (Set.Icc a b)) := by
  have hpre : (fun θ : ℝ ↦ s + θ) ⁻¹' Set.Icc (s + a) (s + b) = Set.Icc a b := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (MeasureTheory.measurePreserving_add_left MeasureTheory.volume s).restrict_preimage
    (s := Set.Icc (s + a) (s + b)) measurableSet_Icc
  rw [hpre] at hmp
  exact hg.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving

/-- Causal shifted history `causalHistory U t` is an admissible input history on `[-D, 0]`
whenever `U` is measurable on `[-D, t]` and bounded on `[t - D, t)`. -/
theorem isValidInputHistory_causalHistory {D t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    {U : ℝ → Input m}
    (hU_meas : MeasureTheory.AEStronglyMeasurable U
      (MeasureTheory.volume.restrict (Set.Icc (-D) t)))
    (hU_bnd : ∀ θ ∈ Set.Ico (t - D) t, ‖U θ‖ ≤ M) :
    IsValidInputHistory D (causalHistory U t) := by
  have hsub : Set.Icc (t + -D) (t + 0) ⊆ Set.Icc (-D) t := by
    intro θ hθ
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hadd_meas : MeasureTheory.AEStronglyMeasurable (fun θ ↦ U (t + θ))
      (MeasureTheory.volume.restrict (Set.Icc (-D) 0)) :=
    aestronglyMeasurable_comp_add_left
      (hU_meas.mono_measure (MeasureTheory.Measure.restrict_mono hsub le_rfl))
  have hmeas : MeasureTheory.AEStronglyMeasurable (causalHistory U t)
      (MeasureTheory.volume.restrict (Set.Icc (-D) 0)) := by
    rw [← MeasureTheory.Measure.restrict_congr_set (MeasureTheory.Ico_ae_eq_Icc (μ := volume))]
    refine (hadd_meas.mono_measure
      (MeasureTheory.Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
    exact (causalHistory_apply_of_neg U t (Set.mem_Ico.mp hθ).2).symm
  refine ⟨hmeas, M, hM, fun θ hθ ↦ ?_⟩
  rcases lt_or_ge θ 0 with hneg | hnn
  · rw [causalHistory_apply_of_neg U t hneg]
    exact hU_bnd (t + θ) ⟨by linarith [hθ.1], by linarith⟩
  · rw [causalHistory_apply_of_nonneg U t hnn, norm_zero]
    exact hM

/-- Pointwise bound on `causalHistory U t` over `Set.Icc (-D) 0` from a bound on
`Set.Ico (t - D) t`. -/
theorem norm_causalHistory_le {D t M : ℝ} (hM : 0 ≤ M) {U : ℝ → Input m}
    (hU_bnd : ∀ θ ∈ Set.Ico (t - D) t, ‖U θ‖ ≤ M) :
    ∀ θ ∈ Set.Icc (-D) 0, ‖causalHistory U t θ‖ ≤ M := by
  intro θ hθ
  rcases lt_or_ge θ 0 with hneg | hnn
  · rw [causalHistory_apply_of_neg U t hneg]
    exact hU_bnd (t + θ) ⟨by linarith [hθ.1], by linarith⟩
  · rw [causalHistory_apply_of_nonneg U t hnn, norm_zero]
    exact hM

/-- `predictorOp` depends only on the values of `U` on the half-open interval `Set.Ico (-D) 0`
(matching `U_i(θ) = U(T_i + θ)` for `θ ∈ [-D, 0)`). -/
theorem predictorOp_congr_Ico {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D : ℝ} (hD : 0 < D) (X : State n) {U₁ U₂ : ℝ → Input m}
    (hU₁ : IsValidInputHistory D U₁) (hU₂ : IsValidInputHistory D U₂)
    (heq : Set.EqOn U₁ U₂ (Set.Ico (-D) 0)) :
    Set.EqOn (predictorOp hf hfc hD X U₁) (predictorOp hf hfc hD X U₂) (Set.Icc (-D) 0) := by
  refine predictorOp_unique hf hfc hD X hU₂ (predictorOp_continuousOn hf hfc hD X hU₁) ?_
  intro s hs
  rw [predictorOp_eq_add_intervalIntegral hf hfc hD X hU₁ s hs]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ θ ∂MeasureTheory.volume, θ ≠ (0 : ℝ) := by
    rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
    have hset : ({x : ℝ | x ≠ 0}ᶜ) = {(0 : ℝ)} := by ext θ; simp
    rw [hset, Real.volume_singleton]
  filter_upwards [hae] with θ hθ_ne hθ_mem
  rw [Set.uIoc_of_le hs.1] at hθ_mem
  rw [heq ⟨hθ_mem.1.le, lt_of_le_of_ne (hθ_mem.2.trans hs.2) hθ_ne⟩]

/-- `samplingHorizonOp` depends only on the values of `U` on `Set.Ico (-D) 0`. -/
theorem samplingHorizonOp_congr_Ico {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (X : State n) {U₁ U₂ : ℝ → Input m}
    (hU₁ : IsValidInputHistory D U₁) (hU₂ : IsValidInputHistory D U₂)
    (heq : Set.EqOn U₁ U₂ (Set.Ico (-D) 0)) :
    Set.EqOn (samplingHorizonOp hf hfc hgas hD hh X U₁)
      (samplingHorizonOp hf hfc hgas hD hh X U₂) (Set.Icc 0 h) := by
  have h0 : predictorOp hf hfc hD X U₁ 0 = predictorOp hf hfc hD X U₂ 0 :=
    predictorOp_congr_Ico hf hfc hD X hU₁ hU₂ heq (right_mem_Icc.mpr (neg_nonpos.mpr hD.le))
  intro s _
  simp only [samplingHorizonOp_apply, h0]

end CausalHistory

/-! ### 3. Closed-Loop Hybrid Systems (Case 1 & Case 2) and Global Well-Posedness -/

section ClosedLoopSystems

variable {n m : ℕ}

/-- **Case 1 Closed-Loop Hybrid System** (Eqs. (1), (18)–(19)): uniform sampling `T (i+1) - T i = h`
with approximate sampling-horizon predictor `M_hat` generating `Z_hat` and control
`U(T_i + s) = κ (Z_hat (T_i + s))` on `[0, h)`. -/
@[expose] def IsCase1ClosedLoop {f : State n → Input m → State n} (κ : State n → Input m)
    (D h : ℝ) (T : ℕ → ℝ) (M_hat : State n → (ℝ → Input m) → ℝ → State n)
    (X₀ : State n) (U₀ : ℝ → Input m) (X Z_hat : ℝ → State n) (U : ℝ → Input m) : Prop :=
  ContinuousOn X (Set.Ici 0) ∧ X 0 = X₀ ∧
  (∀ θ < 0, U θ = U₀ θ) ∧
  (∀ b ≥ 0, MeasureTheory.AEStronglyMeasurable U (MeasureTheory.volume.restrict (Set.Icc (-D) b))) ∧
  (∀ b ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc (-D) b, ‖U t‖ ≤ M) ∧
  (∀ i : ℕ, ∀ s ∈ Set.Ico 0 h, Z_hat (T i + s) = M_hat (X (T i)) (causalHistory U (T i)) s) ∧
  (∀ i : ℕ, ∀ s ∈ Set.Ico 0 h, U (T i + s) = κ (Z_hat (T i + s))) ∧
  (∀ t ≥ 0, X t = X₀ + ∫ τ in (0 : ℝ)..t, f (X τ) (U (τ - D)))

/-- Defining formula for `IsCase1ClosedLoop`. -/
theorem isCase1ClosedLoop_def {f : State n → Input m → State n} (κ : State n → Input m)
    (D h : ℝ) (T : ℕ → ℝ) (M_hat : State n → (ℝ → Input m) → ℝ → State n)
    (X₀ : State n) (U₀ : ℝ → Input m) (X Z_hat : ℝ → State n) (U : ℝ → Input m) :
    IsCase1ClosedLoop (f := f) κ D h T M_hat X₀ U₀ X Z_hat U =
      (ContinuousOn X (Set.Ici 0) ∧ X 0 = X₀ ∧
      (∀ θ < 0, U θ = U₀ θ) ∧
      (∀ b ≥ 0, MeasureTheory.AEStronglyMeasurable U
        (MeasureTheory.volume.restrict (Set.Icc (-D) b))) ∧
      (∀ b ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc (-D) b, ‖U t‖ ≤ M) ∧
      (∀ i : ℕ, ∀ s ∈ Set.Ico 0 h,
        Z_hat (T i + s) = M_hat (X (T i)) (causalHistory U (T i)) s) ∧
      (∀ i : ℕ, ∀ s ∈ Set.Ico 0 h, U (T i + s) = κ (Z_hat (T i + s))) ∧
      (∀ t ≥ 0, X t = X₀ + ∫ τ in (0 : ℝ)..t, f (X τ) (U (τ - D)))) := rfl

/-- Characterization of `IsCase1ClosedLoop`. -/
@[simp, grind =]
theorem isCase1ClosedLoop_iff {f : State n → Input m → State n} {κ : State n → Input m}
    {D h : ℝ} {T : ℕ → ℝ} {M_hat : State n → (ℝ → Input m) → ℝ → State n}
    {X₀ : State n} {U₀ : ℝ → Input m} {X Z_hat : ℝ → State n} {U : ℝ → Input m} :
    IsCase1ClosedLoop (f := f) κ D h T M_hat X₀ U₀ X Z_hat U ↔
      ContinuousOn X (Set.Ici 0) ∧ X 0 = X₀ ∧
      (∀ θ < 0, U θ = U₀ θ) ∧
      (∀ b ≥ 0, MeasureTheory.AEStronglyMeasurable U
        (MeasureTheory.volume.restrict (Set.Icc (-D) b))) ∧
      (∀ b ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc (-D) b, ‖U t‖ ≤ M) ∧
      (∀ i : ℕ, ∀ s ∈ Set.Ico 0 h,
        Z_hat (T i + s) = M_hat (X (T i)) (causalHistory U (T i)) s) ∧
      (∀ i : ℕ, ∀ s ∈ Set.Ico 0 h, U (T i + s) = κ (Z_hat (T i + s))) ∧
      (∀ t ≥ 0, X t = X₀ + ∫ τ in (0 : ℝ)..t, f (X τ) (U (τ - D))) := Iff.rfl

/-- **Case 2 Closed-Loop Hybrid System** (Eqs. (1), (20)–(22)): bounded non-uniform sampling
with approximate predictor endpoint `P_hat_end` initializing the continuous closed-loop ODE
`\dot{Z_hat} = f (Z_hat, κ (Z_hat))` and `U s = κ (Z_hat s)` on `[T_i, T_{i+1})`. -/
@[expose] def IsCase2ClosedLoop {f : State n → Input m → State n} (κ : State n → Input m)
    (D : ℝ) (T : ℕ → ℝ) (P_hat_end : State n → (ℝ → Input m) → State n)
    (X₀ : State n) (U₀ : ℝ → Input m) (X Z_hat : ℝ → State n) (U : ℝ → Input m) : Prop :=
  ContinuousOn X (Set.Ici 0) ∧ X 0 = X₀ ∧
  (∀ θ < 0, U θ = U₀ θ) ∧
  (∀ b ≥ 0, MeasureTheory.AEStronglyMeasurable U (MeasureTheory.volume.restrict (Set.Icc (-D) b))) ∧
  (∀ b ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc (-D) b, ‖U t‖ ≤ M) ∧
  (∀ i : ℕ, ContinuousOn Z_hat (Set.Ico (T i) (T (i + 1)))) ∧
  (∀ i : ℕ, Z_hat (T i) = P_hat_end (X (T i)) (causalHistory U (T i))) ∧
  (∀ i : ℕ, ∀ s ∈ Set.Ico (T i) (T (i + 1)),
    Z_hat s = Z_hat (T i) + ∫ τ in (T i)..s, f (Z_hat τ) (κ (Z_hat τ))) ∧
  (∀ i : ℕ, ∀ s ∈ Set.Ico (T i) (T (i + 1)), U s = κ (Z_hat s)) ∧
  (∀ t ≥ 0, X t = X₀ + ∫ τ in (0 : ℝ)..t, f (X τ) (U (τ - D)))

/-- Defining formula for `IsCase2ClosedLoop`. -/
theorem isCase2ClosedLoop_def {f : State n → Input m → State n} (κ : State n → Input m)
    (D : ℝ) (T : ℕ → ℝ) (P_hat_end : State n → (ℝ → Input m) → State n)
    (X₀ : State n) (U₀ : ℝ → Input m) (X Z_hat : ℝ → State n) (U : ℝ → Input m) :
    IsCase2ClosedLoop (f := f) κ D T P_hat_end X₀ U₀ X Z_hat U =
      (ContinuousOn X (Set.Ici 0) ∧ X 0 = X₀ ∧
      (∀ θ < 0, U θ = U₀ θ) ∧
      (∀ b ≥ 0, MeasureTheory.AEStronglyMeasurable U
        (MeasureTheory.volume.restrict (Set.Icc (-D) b))) ∧
      (∀ b ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc (-D) b, ‖U t‖ ≤ M) ∧
      (∀ i : ℕ, ContinuousOn Z_hat (Set.Ico (T i) (T (i + 1)))) ∧
      (∀ i : ℕ, Z_hat (T i) = P_hat_end (X (T i)) (causalHistory U (T i))) ∧
      (∀ i : ℕ, ∀ s ∈ Set.Ico (T i) (T (i + 1)),
        Z_hat s = Z_hat (T i) + ∫ τ in (T i)..s, f (Z_hat τ) (κ (Z_hat τ))) ∧
      (∀ i : ℕ, ∀ s ∈ Set.Ico (T i) (T (i + 1)), U s = κ (Z_hat s)) ∧
      (∀ t ≥ 0, X t = X₀ + ∫ τ in (0 : ℝ)..t, f (X τ) (U (τ - D)))) := rfl

/-- Characterization of `IsCase2ClosedLoop`. -/
@[simp, grind =]
theorem isCase2ClosedLoop_iff {f : State n → Input m → State n} {κ : State n → Input m}
    {D : ℝ} {T : ℕ → ℝ} {P_hat_end : State n → (ℝ → Input m) → State n}
    {X₀ : State n} {U₀ : ℝ → Input m} {X Z_hat : ℝ → State n} {U : ℝ → Input m} :
    IsCase2ClosedLoop (f := f) κ D T P_hat_end X₀ U₀ X Z_hat U ↔
      ContinuousOn X (Set.Ici 0) ∧ X 0 = X₀ ∧
      (∀ θ < 0, U θ = U₀ θ) ∧
      (∀ b ≥ 0, MeasureTheory.AEStronglyMeasurable U
        (MeasureTheory.volume.restrict (Set.Icc (-D) b))) ∧
      (∀ b ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc (-D) b, ‖U t‖ ≤ M) ∧
      (∀ i : ℕ, ContinuousOn Z_hat (Set.Ico (T i) (T (i + 1)))) ∧
      (∀ i : ℕ, Z_hat (T i) = P_hat_end (X (T i)) (causalHistory U (T i))) ∧
      (∀ i : ℕ, ∀ s ∈ Set.Ico (T i) (T (i + 1)),
        Z_hat s = Z_hat (T i) + ∫ τ in (T i)..s, f (Z_hat τ) (κ (Z_hat τ))) ∧
      (∀ i : ℕ, ∀ s ∈ Set.Ico (T i) (T (i + 1)), U s = κ (Z_hat s)) ∧
      (∀ t ≥ 0, X t = X₀ + ∫ τ in (0 : ℝ)..t, f (X τ) (U (τ - D))) := Iff.rfl

private lemma aestronglyMeasurable_piecewise_Icc_Ico {E : Type*} [TopologicalSpace E]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {g₁ g₂ : ℝ → E}
    (hg₁ : MeasureTheory.AEStronglyMeasurable g₁ (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hg₂ : MeasureTheory.AEStronglyMeasurable g₂ (MeasureTheory.volume.restrict (Set.Ico b c))) :
    MeasureTheory.AEStronglyMeasurable
      (fun s ↦ if s ∈ Set.Ico b c then g₂ s else g₁ s)
      (MeasureTheory.volume.restrict (Set.Icc a c)) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc a c)
  have hIco_sub : Set.Ico b c ⊆ Set.Icc a c :=
    fun s hs ↦ ⟨hab.trans hs.1, hs.2.le⟩
  have hμ1 : μ.restrict (Set.Ico b c) = MeasureTheory.volume.restrict (Set.Ico b c) := by
    dsimp only [μ]
    rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ico,
      Set.inter_eq_left.mpr hIco_sub]
  have hcompl_ae : Set.Icc a c ∩ (Set.Ico b c)ᶜ =ᵐ[MeasureTheory.volume] Set.Icc a b := by
    have hdiff : Set.Icc a c ∩ (Set.Ico b c)ᶜ = Set.Ico a b ∪ {c} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_compl_iff, Set.mem_Ico,
        Set.mem_union, Set.mem_singleton_iff, not_and, not_lt]
      constructor
      · rintro ⟨⟨hsa, hsc⟩, hnot⟩
        rcases eq_or_lt_of_le hsc with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hsa, by_contra fun hge ↦ absurd (hnot (not_lt.mp hge)) (not_le.mpr hlt)⟩
      · rintro (⟨hsa, hsb⟩ | rfl)
        · exact ⟨⟨hsa, hsb.le.trans hbc⟩, fun h ↦ absurd hsb (not_lt.mpr h)⟩
        · exact ⟨⟨hab.trans hbc, le_rfl⟩, fun _ ↦ le_rfl⟩
    rw [hdiff]
    have hIco_ae : (Set.Ico a b : Set ℝ) =ᵐ[MeasureTheory.volume] Set.Icc a b :=
      MeasureTheory.Ico_ae_eq_Icc
    have hsing : ({c} : Set ℝ) =ᵐ[MeasureTheory.volume] (∅ : Set ℝ) := by
      rw [MeasureTheory.ae_eq_empty]
      exact Real.volume_singleton
    exact (hIco_ae.union hsing).trans (by simp)
  have hμ2 : μ.restrict (Set.Ico b c)ᶜ = MeasureTheory.volume.restrict (Set.Icc a b) := by
    dsimp only [μ]
    rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ico.compl, Set.inter_comm]
    exact MeasureTheory.Measure.restrict_congr_set hcompl_ae
  have hpw : MeasureTheory.AEStronglyMeasurable
      (Set.piecewise (Set.Ico b c) g₂ g₁) μ :=
    MeasureTheory.AEStronglyMeasurable.piecewise measurableSet_Ico.nullMeasurableSet
      (hμ1 ▸ hg₂) (hμ2 ▸ hg₁)
  exact hpw.congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private def StepInv {n m : ℕ} (f : State n → Input m → State n) (κ : State n → Input m)
    (D : ℝ) (T : ℕ → ℝ) (X₀ : State n) (U₀ : ℝ → Input m)
    (stepZ : ℕ → State n → (ℝ → Input m) → ℝ → State n) (k : ℕ)
    (p : (ℝ → State n) × (ℝ → Input m) × (ℝ → State n)) : Prop :=
  ContinuousOn p.1 (Set.Icc 0 (T k)) ∧ p.1 0 = X₀ ∧
  (∀ θ < 0, p.2.1 θ = U₀ θ) ∧
  (∀ s ≥ T k, p.2.1 s = 0) ∧
  MeasureTheory.AEStronglyMeasurable p.2.1
    (MeasureTheory.volume.restrict (Set.Icc (-D) (T k))) ∧
  (∃ M ≥ 0, ∀ t ∈ Set.Icc (-D) (T k), ‖p.2.1 t‖ ≤ M) ∧
  (∀ i < k, ∀ s ∈ Set.Ico (T i) (T (i + 1)),
    p.2.2 s = stepZ i (p.1 (T i)) (causalHistory p.2.1 (T i)) s) ∧
  (∀ i < k, ∀ s ∈ Set.Ico (T i) (T (i + 1)), p.2.1 s = κ (p.2.2 s)) ∧
  (∀ t ∈ Set.Icc 0 (T k), p.1 t = X₀ + ∫ τ in (0 : ℝ)..t, f (p.1 τ) (p.2.1 (τ - D)))

private lemma stepInv_next {n m : ℕ} {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f)
    (hfc : IsStronglyForwardComplete f) (hκ : ContDiff ℝ 1 κ)
    {D : ℝ} (hD : 0 < D) {T : ℕ → ℝ} (hT : IsSamplingSchedule T)
    (X₀ : State n) (U₀ : ℝ → Input m)
    (stepZ : ℕ → State n → (ℝ → Input m) → ℝ → State n)
    (hstep_meas : ∀ (i : ℕ) (Xi : State n) (V : ℝ → Input m),
      IsValidInputHistory D V →
      MeasureTheory.AEStronglyMeasurable (stepZ i Xi V)
        (MeasureTheory.volume.restrict (Set.Ico (T i) (T (i + 1)))))
    (hstep_bnd : ∀ (i : ℕ) (Xi : State n) (V : ℝ → Input m),
      IsValidInputHistory D V →
      ∃ M ≥ 0, ∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖stepZ i Xi V s‖ ≤ M)
    {k : ℕ} {p : (ℝ → State n) × (ℝ → Input m) × (ℝ → State n)}
    (hp : StepInv f κ D T X₀ U₀ stepZ k p) :
    ∃ q, StepInv f κ D T X₀ U₀ stepZ (k + 1) q ∧
      (∀ t ≤ T k, q.1 t = p.1 t) ∧
      (∀ s < T k, q.2.1 s = p.2.1 s ∧ q.2.2 s = p.2.2 s) := by
  classical
  rcases p with ⟨Xk, Uk, Zk⟩
  rcases hp with ⟨hXk_cont, hXk_0, hUk_neg, hUk_ge, hUk_meas, ⟨Mk, hMk, hUk_bnd⟩,
    hZk_eq, hUk_eq, hXk_sol⟩
  dsimp only at hXk_cont hXk_0 hUk_neg hUk_ge hUk_meas hUk_bnd hZk_eq hUk_eq hXk_sol
  have hTk_nn : 0 ≤ T k := hT.nonneg k
  have hTk_lt : T k < T (k + 1) := hT.lt_succ k
  have hV_valid : IsValidInputHistory D (causalHistory Uk (T k)) :=
    isValidInputHistory_causalHistory hTk_nn hMk hUk_meas
      fun θ hθ ↦ hUk_bnd θ ⟨by linarith [hθ.1], hθ.2.le⟩
  let Zpiece : ℝ → State n := stepZ k (Xk (T k)) (causalHistory Uk (T k))
  have hZp_meas := hstep_meas k (Xk (T k)) (causalHistory Uk (T k)) hV_valid
  obtain ⟨MZp, hMZp, hZp_bnd⟩ := hstep_bnd k (Xk (T k)) (causalHistory Uk (T k)) hV_valid
  let Uk1 : ℝ → Input m := fun s ↦ if s ∈ Set.Ico (T k) (T (k + 1)) then κ (Zpiece s) else Uk s
  let Zk1 : ℝ → State n := fun s ↦ if s ∈ Set.Ico (T k) (T (k + 1)) then Zpiece s else Zk s
  have hUk1_neg : ∀ θ < 0, Uk1 θ = U₀ θ := fun θ hθ ↦ by
    dsimp only [Uk1]
    rw [ite_eq_right_iff.mpr (fun hmem ↦ absurd (by linarith [hmem.1, hTk_nn] : False) id),
      hUk_neg θ hθ]
  have hUk1_ge : ∀ s ≥ T (k + 1), Uk1 s = 0 := fun s hs ↦ by
    dsimp only [Uk1]
    rw [ite_eq_right_iff.mpr (fun hmem ↦ absurd (by linarith [hmem.2] : False) id),
      hUk_ge s (hTk_lt.le.trans hs)]
  have hκZp_meas : MeasureTheory.AEStronglyMeasurable (fun s ↦ κ (Zpiece s))
      (MeasureTheory.volume.restrict (Set.Ico (T k) (T (k + 1)))) :=
    hκ.continuous.comp_aestronglyMeasurable hZp_meas
  have hUk1_meas : MeasureTheory.AEStronglyMeasurable Uk1
      (MeasureTheory.volume.restrict (Set.Icc (-D) (T (k + 1)))) :=
    aestronglyMeasurable_piecewise_Icc_Ico (by linarith) hTk_lt.le hUk_meas hκZp_meas
  obtain ⟨Rκ, hRκ⟩ := (isCompact_closedBall (0 : State n) MZp).exists_bound_of_continuousOn
    hκ.continuous.continuousOn
  let Mκ : ℝ := max Rκ 0
  let Mk1 : ℝ := max Mk Mκ
  have hMk1 : 0 ≤ Mk1 := le_trans hMk (le_max_left _ _)
  have hUk1_bnd : ∀ t ∈ Set.Icc (-D) (T (k + 1)), ‖Uk1 t‖ ≤ Mk1 := by
    intro t ht
    dsimp only [Uk1]
    split_ifs with hmem
    · have hZmem : Zpiece t ∈ Metric.closedBall 0 MZp := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hZp_bnd t hmem
      exact ((hRκ _ hZmem).trans (le_max_left Rκ 0)).trans (le_max_right Mk Mκ)
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt_top
      · rw [hUk_ge _ hTk_lt.le, norm_zero]; exact hMk1
      · have ht_le : t ≤ T k := by
          by_contra hgt
          exact hmem ⟨(not_le.mp hgt).le, hlt_top⟩
        exact (hUk_bnd t ⟨ht.1, ht_le⟩).trans (le_max_left _ _)
  have hω_meas : MeasureTheory.AEStronglyMeasurable (fun τ ↦ Uk1 (τ - D))
      (MeasureTheory.volume.restrict (Set.Icc (T k) (T (k + 1)))) := by
    have hsub : Set.Icc (-D + T k) (-D + T (k + 1)) ⊆ Set.Icc (-D) (T (k + 1)) := by
      intro τ hτ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h1 := aestronglyMeasurable_comp_add_left
      (hUk1_meas.mono_measure (MeasureTheory.Measure.restrict_mono hsub le_rfl))
    exact h1.congr (Filter.Eventually.of_forall fun τ ↦ by dsimp only; rw [neg_add_eq_sub])
  have hω_bnd : ∀ τ ∈ Set.Icc (T k) (T (k + 1)), ‖Uk1 (τ - D)‖ ≤ Mk1 := fun τ hτ ↦
    hUk1_bnd (τ - D) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨Y, hY_cont, hY_sol, _⟩ := existsUnique_forwardCaratheodorySol hf hfc (Xk (T k))
    hTk_lt.le hMk1 hω_meas hω_bnd
  let Xk1 : ℝ → State n := fun t ↦ if t ≤ T k then Xk t else Y t
  have hY_Tk : Y (T k) = Xk (T k) := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hY_sol (T k) (left_mem_Icc.mpr hTk_lt.le)
  have hXk1_agree : ∀ t ≤ T k, Xk1 t = Xk t :=
    fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hXk1_agree_Y : ∀ t ∈ Set.Icc (T k) (T (k + 1)), Xk1 t = Y t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [Xk1, hY_Tk]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)
  have hXk1_cont : ContinuousOn Xk1 (Set.Icc 0 (T (k + 1))) := by
    have hunion : Set.Icc 0 (T (k + 1)) = Set.Icc 0 (T k) ∪ Set.Icc (T k) (T (k + 1)) :=
      (Set.Icc_union_Icc_eq_Icc hTk_nn hTk_lt.le).symm
    rw [hunion]
    exact (hXk_cont.congr fun t ht ↦ hXk1_agree t ht.2).union_of_isClosed
      (hY_cont.congr fun t ht ↦ hXk1_agree_Y t ht) isClosed_Icc isClosed_Icc
  have hXk1_0 : Xk1 0 = X₀ := by rw [hXk1_agree 0 hTk_nn, hXk_0]
  have hUk1_agree : ∀ s < T k, Uk1 s = Uk s :=
    fun s hs ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hs (not_lt.mpr hmem.1)
  have hZk1_agree : ∀ s < T k, Zk1 s = Zk s :=
    fun s hs ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hs (not_lt.mpr hmem.1)
  have hcausal_eq : ∀ i ≤ k, causalHistory Uk1 (T i) = causalHistory Uk (T i) := by
    intro i hi
    funext θ
    rcases lt_or_ge θ 0 with hneg | hnn
    · rw [causalHistory_apply_of_neg _ _ hneg, causalHistory_apply_of_neg _ _ hneg]
      exact hUk1_agree _ (lt_of_lt_of_le (add_lt_of_neg_right _ hneg) (hT.le_of_le hi))
    · rw [causalHistory_apply_of_nonneg _ _ hnn, causalHistory_apply_of_nonneg _ _ hnn]
  have hXk1_sol : ∀ t ∈ Set.Icc 0 (T (k + 1)),
      Xk1 t = X₀ + ∫ τ in (0 : ℝ)..t, f (Xk1 τ) (Uk1 (τ - D)) := by
    have hprev_int : ∀ t ∈ Set.Icc 0 (T k),
        Xk1 t = X₀ + ∫ τ in (0 : ℝ)..t, f (Xk1 τ) (Uk1 (τ - D)) := by
      intro t ht
      rw [hXk1_agree t ht.2, hXk_sol t ht]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hτ
      rw [hXk1_agree τ (hτ.2.trans ht.2), hUk1_agree (τ - D) (by linarith [hτ.2, ht.2])]
    intro t ht
    rcases le_or_gt t (T k) with hle | hgt
    · exact hprev_int t ⟨ht.1, hle⟩
    · have hTk_mem : T k ∈ Set.Icc 0 (T k) := ⟨hTk_nn, le_rfl⟩
      have ht_Icc : t ∈ Set.Icc (T k) (T (k + 1)) := ⟨hgt.le, ht.2⟩
      have hU_shift0 : MeasureTheory.AEStronglyMeasurable (fun τ ↦ Uk1 (τ - D))
          (MeasureTheory.volume.restrict (Set.Icc 0 (T k))) := by
        have hsub : Set.Icc (-D + 0) (-D + T k) ⊆ Set.Icc (-D) (T (k + 1)) :=
          fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2, hTk_lt.le]⟩
        exact (aestronglyMeasurable_comp_add_left
          (hUk1_meas.mono_measure (MeasureTheory.Measure.restrict_mono hsub le_rfl))).congr
          (Filter.Eventually.of_forall fun τ ↦ by dsimp only; rw [neg_add_eq_sub])
      have h1 : IntervalIntegrable (fun τ ↦ f (Xk1 τ) (Uk1 (τ - D))) volume 0 (T k) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hTk_nn).mpr
          (integrableOn_comp_of_locallyLipschitzProd' hf hMk1
            (hXk1_cont.mono (Set.Icc_subset_Icc_right hTk_lt.le)) hU_shift0
            fun τ hτ ↦ hUk1_bnd (τ - D) ⟨by linarith [hτ.1], by linarith [hτ.2, hTk_lt.le]⟩)
      have h2 : IntervalIntegrable (fun τ ↦ f (Xk1 τ) (Uk1 (τ - D))) volume (T k) t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le).mpr
          (integrableOn_comp_of_locallyLipschitzProd' hf hMk1
            (hXk1_cont.mono (Set.Icc_subset_Icc hTk_nn ht.2))
            (hω_meas.mono_measure (MeasureTheory.Measure.restrict_mono
              (Set.Icc_subset_Icc_right ht.2) le_rfl))
            fun τ hτ ↦ hω_bnd τ ⟨hτ.1, hτ.2.trans ht.2⟩)
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hprev_Tk := hprev_int (T k) hTk_mem
      have hY_t : Xk1 t = Xk1 (T k) + ∫ τ in (T k)..t, f (Xk1 τ) (Uk1 (τ - D)) := by
        rw [hXk1_agree_Y t ht_Icc, hXk1_agree (T k) le_rfl, hY_sol t ht_Icc]
        congr 1
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hgt.le] at hτ
        rw [hXk1_agree_Y τ ⟨hτ.1, hτ.2.trans ht.2⟩]
      rw [hY_t, hprev_Tk, add_assoc, hadj]
  refine ⟨(Xk1, Uk1, Zk1),
    ⟨hXk1_cont, hXk1_0, hUk1_neg, hUk1_ge, hUk1_meas, ⟨Mk1, hMk1, hUk1_bnd⟩,
      ?_, ?_, hXk1_sol⟩,
    hXk1_agree, fun s hs ↦ ⟨hUk1_agree s hs, hZk1_agree s hs⟩⟩
  · intro i hi s hs
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
    · have hs_lt : s < T k := lt_of_lt_of_le hs.2 (hT.le_of_le hilt)
      rw [hZk1_agree s hs_lt, hZk_eq i hilt s hs, hXk1_agree (T i) (hT.le_of_le hilt.le),
        hcausal_eq i hilt.le]
    · simp only [Zk1, Zpiece, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
      rw [hXk1_agree _ le_rfl, hcausal_eq _ le_rfl]
  · intro i hi s hs
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
    · have hs_lt : s < T k := lt_of_lt_of_le hs.2 (hT.le_of_le hilt)
      rw [hUk1_agree s hs_lt, hZk1_agree s hs_lt, hUk_eq i hilt s hs]
    · simp only [Uk1, Zk1, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]

private lemma exists_hybridClosedLoop_of_step {n m : ℕ} {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f)
    (hfc : IsStronglyForwardComplete f) (hκ : ContDiff ℝ 1 κ)
    {D : ℝ} (hD : 0 < D) {T : ℕ → ℝ} (hT : IsSamplingSchedule T)
    (X₀ : State n) {U₀ : ℝ → Input m} (hU₀ : IsValidInputHistory D U₀)
    (stepZ : ℕ → State n → (ℝ → Input m) → ℝ → State n)
    (hstep_meas : ∀ (i : ℕ) (Xi : State n) (V : ℝ → Input m),
      IsValidInputHistory D V →
      MeasureTheory.AEStronglyMeasurable (stepZ i Xi V)
        (MeasureTheory.volume.restrict (Set.Ico (T i) (T (i + 1)))))
    (hstep_bnd : ∀ (i : ℕ) (Xi : State n) (V : ℝ → Input m),
      IsValidInputHistory D V →
      ∃ M ≥ 0, ∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖stepZ i Xi V s‖ ≤ M) :
    ∃ (X Z_hat : ℝ → State n) (U : ℝ → Input m),
      ContinuousOn X (Set.Ici 0) ∧ X 0 = X₀ ∧
      (∀ θ < 0, U θ = U₀ θ) ∧
      (∀ b ≥ 0, MeasureTheory.AEStronglyMeasurable U
        (MeasureTheory.volume.restrict (Set.Icc (-D) b))) ∧
      (∀ b ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc (-D) b, ‖U t‖ ≤ M) ∧
      (∀ i : ℕ, ∀ s ∈ Set.Ico (T i) (T (i + 1)),
        Z_hat s = stepZ i (X (T i)) (causalHistory U (T i)) s) ∧
      (∀ i : ℕ, ∀ s ∈ Set.Ico (T i) (T (i + 1)), U s = κ (Z_hat s)) ∧
      (∀ t ≥ 0, X t = X₀ + ∫ τ in (0 : ℝ)..t, f (X τ) (U (τ - D))) := by
  classical
  have hbase_inv : StepInv f κ D T X₀ U₀ stepZ 0
      (fun _ ↦ X₀, fun θ ↦ if θ < 0 then U₀ θ else 0, fun _ ↦ 0) := by
    have hU0_meas : MeasureTheory.AEStronglyMeasurable
        (fun θ : ℝ ↦ if θ < 0 then U₀ θ else (0 : Input m))
        (MeasureTheory.volume.restrict (Set.Icc (-D) (T 0))) := by
      rw [hT.zero_eq]
      rw [← MeasureTheory.Measure.restrict_congr_set (MeasureTheory.Ico_ae_eq_Icc (μ := volume))]
      refine (hU₀.1.mono_measure
        (MeasureTheory.Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ico.mp hθ).2 h).symm
    obtain ⟨M₀, hM₀, hU₀_bnd⟩ := hU₀.2
    refine ⟨continuousOn_const, rfl, fun θ hθ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hθ h,
      fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hT.zero_eq ▸ hs)), hU0_meas,
      ⟨M₀, hM₀, fun θ hθ ↦ ?_⟩,
      fun i hi ↦ False.elim (Nat.not_lt_zero i hi),
      fun i hi ↦ False.elim (Nat.not_lt_zero i hi),
      fun t ht ↦ ?_⟩
    · dsimp only
      by_cases hneg : θ < 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h]; exact hU₀_bnd θ ⟨hθ.1, hneg.le⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg, norm_zero]; exact hM₀
    · have ht0 : t = 0 := by rw [hT.zero_eq] at ht; linarith [ht.1, ht.2]
      subst ht0; simp
  let seq : (k : ℕ) →
      {p : (ℝ → State n) × (ℝ → Input m) × (ℝ → State n) // StepInv f κ D T X₀ U₀ stepZ k p} :=
    Nat.rec ⟨_, hbase_inv⟩ fun k pk ↦
      let hex := stepInv_next hf hfc hκ hD hT X₀ U₀ stepZ hstep_meas hstep_bnd pk.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  have hsucc : ∀ k : ℕ,
      (∀ t ≤ T k, (seq (k + 1)).1.1 t = (seq k).1.1 t) ∧
      (∀ s < T k, (seq (k + 1)).1.2.1 s = (seq k).1.2.1 s ∧
        (seq (k + 1)).1.2.2 s = (seq k).1.2.2 s) := fun k ↦
    let hex := stepInv_next hf hfc hκ hD hT X₀ U₀ stepZ hstep_meas hstep_bnd (seq k).2
    (Classical.choose_spec hex).2
  have hagree_X : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ t ≤ T k₁, (seq k₂).1.1 t = (seq k₁).1.1 t := by
    intro k₁ k₂ hle
    induction k₂ with
    | zero =>
      have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero hle
      subst hk1; intro _ _; rfl
    | succ k₂ ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · intro _ _; rfl
      · intro t ht
        have hk : k₁ ≤ k₂ := Nat.lt_succ_iff.mp hlt
        exact ((hsucc k₂).1 t (ht.trans (hT.le_of_le hk))).trans (ih hk t ht)
  have hagree_UZ : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ s < T k₁,
      (seq k₂).1.2.1 s = (seq k₁).1.2.1 s ∧ (seq k₂).1.2.2 s = (seq k₁).1.2.2 s := by
    intro k₁ k₂ hle
    induction k₂ with
    | zero =>
      have hk1 : k₁ = 0 := Nat.eq_zero_of_le_zero hle
      subst hk1; intro _ _; exact ⟨rfl, rfl⟩
    | succ k₂ ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · intro _ _; exact ⟨rfl, rfl⟩
      · intro s hs
        have hk : k₁ ≤ k₂ := Nat.lt_succ_iff.mp hlt
        have h1 := (hsucc k₂).2 s (hs.trans_le (hT.le_of_le hk))
        have h2 := ih hk s hs
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  let idx (t : ℝ) : ℕ := Classical.choose (hT.exists_gt (max t 0))
  have hidx_gt (t : ℝ) : max t 0 < T (idx t) := Classical.choose_spec (hT.exists_gt (max t 0))
  let X : ℝ → State n := fun t ↦ (seq (idx t)).1.1 t
  let U : ℝ → Input m := fun s ↦ if s < 0 then U₀ s else (seq (idx s)).1.2.1 s
  let Z_hat : ℝ → State n := fun s ↦ (seq (idx s)).1.2.2 s
  have hX_eq_on : ∀ (N : ℕ) {t : ℝ}, t ≤ T N → X t = (seq N).1.1 t := by
    intro N t ht
    dsimp only [X]
    rcases le_total (idx t) N with hle | hge
    · exact (hagree_X hle t ((le_max_left t 0).trans_lt (hidx_gt t)).le).symm
    · exact hagree_X hge t ht
  have hU_eq_on : ∀ (N : ℕ) {s : ℝ}, s < T N → U s = (seq N).1.2.1 s := by
    intro N s hs
    dsimp only [U]
    rcases lt_or_ge s 0 with hneg | hnn
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h, (seq N).2.2.2.1 s hneg]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hnn)]
      rcases le_total (idx s) N with hle | hge
      · exact ((hagree_UZ hle s ((le_max_left s 0).trans_lt (hidx_gt s))).1).symm
      · exact (hagree_UZ hge s hs).1
  have hZ_eq_on : ∀ (N : ℕ) {s : ℝ}, s < T N → Z_hat s = (seq N).1.2.2 s := by
    intro N s hs
    dsimp only [Z_hat]
    rcases le_total (idx s) N with hle | hge
    · exact ((hagree_UZ hle s ((le_max_left s 0).trans_lt (hidx_gt s))).2).symm
    · exact (hagree_UZ hge s hs).2
  refine ⟨X, Z_hat, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨N, hN⟩ := hT.exists_gt t
    have hcontN := ((seq N).2.1 t ⟨ht, hN.le⟩).congr
      (fun τ hτ ↦ hX_eq_on N hτ.2) (hX_eq_on N hN.le)
    have hnhds : Set.Icc (0 : ℝ) (T N) ∈ 𝓝[Set.Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio (T N), isOpen_Iio, hN, fun _ hτ ↦ ⟨hτ.2, hτ.1.le⟩⟩
    exact hcontN.mono_of_mem_nhdsWithin hnhds
  · have h0 : 0 ≤ T 0 := hT.nonneg 0
    rw [hX_eq_on 0 h0, (seq 0).2.2.1]
  · intro θ hθ; dsimp only [U]; exact ite_eq_left_iff.mpr fun h ↦ absurd hθ h
  · intro b _
    obtain ⟨N, hN⟩ := hT.exists_gt b
    have hsub : Set.Icc (-D) b ⊆ Set.Icc (-D) (T N) := Set.Icc_subset_Icc_right hN.le
    have hmeasN :=
      (seq N).2.2.2.2.2.1.mono_measure (MeasureTheory.Measure.restrict_mono hsub le_rfl)
    refine hmeasN.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hU_eq_on N ((Set.mem_Icc.mp hs).2.trans_lt hN)).symm
  · intro b _
    obtain ⟨N, hN⟩ := hT.exists_gt b
    obtain ⟨MN, hMN, hMN_bnd⟩ := (seq N).2.2.2.2.2.2.1
    refine ⟨MN, hMN, fun s hs ↦ ?_⟩
    rw [hU_eq_on N ((Set.mem_Icc.mp hs).2.trans_lt hN)]
    exact hMN_bnd s ⟨(Set.mem_Icc.mp hs).1, (Set.mem_Icc.mp hs).2.trans hN.le⟩
  · intro i s hs
    have hZ_eq := (seq (i + 1)).2.2.2.2.2.2.2.1 i (Nat.lt_succ_self i) s hs
    have hhist : causalHistory (seq (i + 1)).1.2.1 (T i) = causalHistory U (T i) := by
      funext θ
      rcases lt_or_ge θ 0 with hneg | hnn
      · rw [causalHistory_apply_of_neg _ _ hneg, causalHistory_apply_of_neg _ _ hneg]
        exact (hU_eq_on (i + 1) ((add_lt_of_neg_right _ hneg).trans (hT.lt_succ i))).symm
      · rw [causalHistory_apply_of_nonneg _ _ hnn, causalHistory_apply_of_nonneg _ _ hnn]
    rw [hZ_eq_on (i + 1) hs.2, hZ_eq, hX_eq_on (i + 1) (hT.le_of_le (Nat.le_succ i)), hhist]
  · intro i s hs
    have hU_eq := (seq (i + 1)).2.2.2.2.2.2.2.2.1 i (Nat.lt_succ_self i) s hs
    rw [hU_eq_on (i + 1) hs.2, hZ_eq_on (i + 1) hs.2]
    exact hU_eq
  · intro t ht
    obtain ⟨N, hN⟩ := hT.exists_gt t
    have hsolN := (seq N).2.2.2.2.2.2.2.2.2 t ⟨ht, hN.le⟩
    rw [hX_eq_on N hN.le, hsolN]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    rw [hX_eq_on N (hτ.2.trans hN.le), hU_eq_on N (by linarith [hτ.2, hN])]

/-- **Global Well-Posedness for Case 1** (Appendix A.2, sentence 1): under Assumptions 1–3, any
uniform sampling schedule, admissible initial input history `U₀`, and bounded measurable
multi-step predictor `M_hat` generate a global closed-loop trajectory `(X, Z_hat, U)`. -/
theorem exists_case1ClosedLoop {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f)
    (hfc : IsStronglyForwardComplete f) (hκ : ContDiff ℝ 1 κ)
    {D h : ℝ} (hD : 0 < D) (hh : 0 < h) {T : ℕ → ℝ} (hT : IsUniformSchedule T h)
    (M_hat : State n → (ℝ → Input m) → ℝ → State n)
    (hM_meas : ∀ (Xi : State n) (V : ℝ → Input m), IsValidInputHistory D V →
      MeasureTheory.AEStronglyMeasurable (M_hat Xi V)
        (MeasureTheory.volume.restrict (Set.Ico 0 h)))
    (hM_bnd : ∀ (Xi : State n) (V : ℝ → Input m), IsValidInputHistory D V →
      ∃ M ≥ 0, ∀ s ∈ Set.Ico 0 h, ‖M_hat Xi V s‖ ≤ M)
    (X₀ : State n) {U₀ : ℝ → Input m} (hU₀ : IsValidInputHistory D U₀) :
    ∃ (X Z_hat : ℝ → State n) (U : ℝ → Input m),
      IsCase1ClosedLoop (f := f) κ D h T M_hat X₀ U₀ X Z_hat U := by
  have hTs := isSamplingSchedule_of_isUniformSchedule hh hT
  let stepZ : ℕ → State n → (ℝ → Input m) → ℝ → State n :=
    fun i Xi V s ↦ M_hat Xi V (s - T i)
  have hstep_meas : ∀ (i : ℕ) (Xi : State n) (V : ℝ → Input m), IsValidInputHistory D V →
      MeasureTheory.AEStronglyMeasurable (stepZ i Xi V)
        (MeasureTheory.volume.restrict (Set.Ico (T i) (T (i + 1)))) := by
    intro i Xi V hV
    have hpre : (fun s : ℝ ↦ s - T i) ⁻¹' Set.Ico 0 h = Set.Ico (T i) (T (i + 1)) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_Ico]
      have hdiff := hT.2 i
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp :=
      (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume (T i)).restrict_preimage
        (s := Set.Ico 0 h) measurableSet_Ico
    rw [hpre] at hmp
    exact (hM_meas Xi V hV).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hstep_bnd : ∀ (i : ℕ) (Xi : State n) (V : ℝ → Input m), IsValidInputHistory D V →
      ∃ M ≥ 0, ∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖stepZ i Xi V s‖ ≤ M := by
    intro i Xi V hV
    obtain ⟨M, hM, hMb⟩ := hM_bnd Xi V hV
    refine ⟨M, hM, fun s hs ↦ hMb (s - T i) ⟨sub_nonneg.mpr hs.1, ?_⟩⟩
    linarith [hs.2, hT.2 i]
  obtain ⟨X, Z_hat, U, hX_cont, hX0, hU_neg, hU_meas, hU_bnd, hZ_eq, hU_eq, hX_sol⟩ :=
    exists_hybridClosedLoop_of_step hf hfc hκ hD hTs X₀ hU₀ stepZ hstep_meas hstep_bnd
  refine ⟨X, Z_hat, U, hX_cont, hX0, hU_neg, hU_meas, hU_bnd, ?_, ?_, hX_sol⟩
  · intro i s hs
    have hs_mem : T i + s ∈ Set.Ico (T i) (T (i + 1)) := by
      refine ⟨by linarith [hs.1], ?_⟩; linarith [hs.2, hT.2 i]
    have heq := hZ_eq i (T i + s) hs_mem
    dsimp only [stepZ] at heq
    rwa [add_sub_cancel_left] at heq
  · intro i s hs
    have hs_mem : T i + s ∈ Set.Ico (T i) (T (i + 1)) := by
      refine ⟨by linarith [hs.1], ?_⟩; linarith [hs.2, hT.2 i]
    exact hU_eq i (T i + s) hs_mem

/-- **Global Well-Posedness for Case 2** (Appendix A.2, sentence 1): under Assumptions 1–3, any
bounded sampling schedule, admissible initial input history `U₀`, and predictor endpoint map
`P_hat_end` generate a global closed-loop trajectory `(X, Z_hat, U)`. -/
theorem exists_case2ClosedLoop {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f)
    (hfc : IsStronglyForwardComplete f) (hgas : IsGASFeedback f κ)
    {D h : ℝ} (hD : 0 < D) (hh : 0 < h) {T : ℕ → ℝ} (hT : IsBoundedSchedule T h)
    (P_hat_end : State n → (ℝ → Input m) → State n)
    (X₀ : State n) {U₀ : ℝ → Input m} (hU₀ : IsValidInputHistory D U₀) :
    ∃ (X Z_hat : ℝ → State n) (U : ℝ → Input m),
      IsCase2ClosedLoop (f := f) κ D T P_hat_end X₀ U₀ X Z_hat U := by
  let stepZ : ℕ → State n → (ℝ → Input m) → ℝ → State n :=
    fun i Xi V s ↦ sampleHorizonFlowOp hf hgas hh (P_hat_end Xi V) (s - T i)
  have hstep_cont : ∀ (i : ℕ) (Xi : State n) (V : ℝ → Input m),
      ContinuousOn (stepZ i Xi V) (Set.Icc (T i) (T (i + 1))) := by
    intro i Xi V
    exact (sampleHorizonFlowOp_continuousOn hf hgas hh (P_hat_end Xi V)).comp
      (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, hT.2 i]⟩
  have hstep_meas : ∀ (i : ℕ) (Xi : State n) (V : ℝ → Input m), IsValidInputHistory D V →
      MeasureTheory.AEStronglyMeasurable (stepZ i Xi V)
        (MeasureTheory.volume.restrict (Set.Ico (T i) (T (i + 1)))) := by
    intro i Xi V _
    exact ((hstep_cont i Xi V).aestronglyMeasurable measurableSet_Icc).mono_measure
      (MeasureTheory.Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl)
  have hstep_bnd : ∀ (i : ℕ) (Xi : State n) (V : ℝ → Input m), IsValidInputHistory D V →
      ∃ M ≥ 0, ∀ s ∈ Set.Ico (T i) (T (i + 1)), ‖stepZ i Xi V s‖ ≤ M := by
    intro i Xi V _
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hstep_cont i Xi V)
    exact ⟨max M 0, le_max_right M 0, fun s hs ↦
      (hM s (Set.Ico_subset_Icc_self hs)).trans (le_max_left M 0)⟩
  obtain ⟨X, Z_hat, U, hX_cont, hX0, hU_neg, hU_meas, hU_bnd, hZ_eq, hU_eq, hX_sol⟩ :=
    exists_hybridClosedLoop_of_step hf hfc hgas.1 hD hT.1 X₀ hU₀ stepZ hstep_meas hstep_bnd
  refine ⟨X, Z_hat, U, hX_cont, hX0, hU_neg, hU_meas, hU_bnd, ?_, ?_, ?_, hU_eq, hX_sol⟩
  · intro i
    exact ((hstep_cont i (X (T i)) (causalHistory U (T i))).mono Set.Ico_subset_Icc_self).congr
      fun s hs ↦ hZ_eq i s hs
  · intro i
    have hmem : T i ∈ Set.Ico (T i) (T (i + 1)) := ⟨le_rfl, hT.1.lt_succ i⟩
    rw [hZ_eq i (T i) hmem]
    dsimp only [stepZ]
    rw [sub_self]
    simpa only [intervalIntegral.integral_same, add_zero] using
      sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh
        (P_hat_end (X (T i)) (causalHistory U (T i))) 0 (left_mem_Icc.mpr hh.le)
  · intro i s hs
    have hs_sub : s - T i ∈ Set.Icc 0 h := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2, hT.2 i]⟩
    have hTi_mem : T i ∈ Set.Ico (T i) (T (i + 1)) := ⟨le_rfl, hT.1.lt_succ i⟩
    have hflow := sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh
      (P_hat_end (X (T i)) (causalHistory U (T i))) (s - T i) hs_sub
    have h0 : stepZ i (X (T i)) (causalHistory U (T i)) (T i) =
        P_hat_end (X (T i)) (causalHistory U (T i)) := by
      dsimp only [stepZ]; rw [sub_self]
      simpa only [intervalIntegral.integral_same, add_zero] using
        sampleHorizonFlowOp_eq_add_intervalIntegral hf hgas hh
          (P_hat_end (X (T i)) (causalHistory U (T i))) 0 (left_mem_Icc.mpr hh.le)
    rw [hZ_eq i s hs, hZ_eq i (T i) hTi_mem, h0]
    dsimp only [stepZ] at hflow ⊢
    rw [hflow]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun τ ↦ f (sampleHorizonFlowOp hf hgas hh
          (P_hat_end (X (T i)) (causalHistory U (T i))) τ)
        (κ (sampleHorizonFlowOp hf hgas hh
          (P_hat_end (X (T i)) (causalHistory U (T i))) τ)))
      (T i) (a := T i) (b := s)
    rw [sub_self] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hq
    have hq_mem : T i + (q - T i) ∈ Set.Ico (T i) (T (i + 1)) := by
      rw [add_sub_cancel]
      exact ⟨hq.1, hq.2.trans_lt hs.2⟩
    have hq_eq := hZ_eq i q ⟨hq.1, hq.2.trans_lt hs.2⟩
    dsimp only [stepZ] at hq_eq
    rw [hq_eq]

end ClosedLoopSystems

end Papers.arxiv_2603_29119
