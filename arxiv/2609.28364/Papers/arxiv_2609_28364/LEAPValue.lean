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

public import Papers.arxiv_2609_28364.NominalCBF

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Least-Effort Adversarial Potential (LEAP) for Undisturbed Systems

Formalizes Section III of *LEAP-CBF: A Safety Filter for Uncertain Systems with Least-Effort
Adversarial Potentials* (`arXiv:2609.28364v1`):

1. **LEAP reachability value (Eq. 5)**: feasible finite-time failure trajectories
   `IsFeasibleFailureTrajectory`, first-hitting failure trajectories
   `IsFirstHittingFailureTrajectory`, extended-real and real LEAP potentials `leapValueENNReal`
   and `leapValue`, threshold-shifted potential `shiftedLEAP`
   ($J_D^{\pi_{\mathrm{fb}}}(x) \coloneqq J^{\pi_{\mathrm{fb}}}(x) - D$), and safe set
   `leapSafeSet` ($\mathcal{S}_D$).
2. **Boundary and first-hitting properties (Eq. 5, line 272)**: nonnegativity
   (`leapValue_nonneg`), vanishing on the failure set ($J^{\pi_{\mathrm{fb}}} = 0$ on
   $\mathcal{F}$), characterization of $J^{\pi_{\mathrm{fb}}} = +\infty$ when no disturbance can
   cause failure, and equivalence with the first-hitting-time infimum
   $T^\star = \inf\{t \geq 0 : x_t \in \mathcal{F}\}$ on closed failure sets
   (`exists_first_hitting_feasibleFailureTrajectory`, `leapValueENNReal_eq_iInf_firstHitting`).
3. **Dynamic Programming Principle and Stationary HJB Inequality (Eqs. 6–8)**: Bellman
   subadditivity along fallback trajectories (`leapValueENNReal_le_add_of_trajectory`,
   `leapValue_le_add_of_trajectory`) and derivation of the stationary HJB inequality from
   infinitesimal trajectory concatenation (`hjb_inequality_of_trajectory_subadditivity`,
   `leapValue_hjb_inequality_of_hasFDerivAt`).
4. **Theorem 1 (lines 277–296, Eqs. 6–9) and HJ Reachability comparison (lines 298–312)**:
   **Theorem 1** (`shiftedLEAP_isCBF`, `shifted_leapValue_isCBF`) proving that under $C^1$
   regularity on $\mathcal{X}$, $J_D^{\pi_{\mathrm{fb}}}$ is a Control Barrier Function (`IsCBF`)
   for the nominal system (holding for every extended class-$\mathcal{K}$ function $\alpha$) with
   $\mathcal{S}_D \subseteq \mathcal{F}^\complement$, alongside the nominal Hamilton–Jacobi
   reachability value `hjReachabilityValue`, its exact positive-scaling linearity
   (`hjReachabilityValue_const_mul`), and surface-function scaling sensitivity
   (`surfaceFunction_sublevel_and_scaling`).

## Main declarations

* `Papers.«arxiv-2609.28364».IsFeasibleFailureTrajectory`,
  `Papers.«arxiv-2609.28364».IsFirstHittingFailureTrajectory`
* `Papers.«arxiv-2609.28364».leapValueENNReal`, `Papers.«arxiv-2609.28364».leapValue`
* `Papers.«arxiv-2609.28364».shiftedLEAP`, `Papers.«arxiv-2609.28364».leapSafeSet`
* `Papers.«arxiv-2609.28364».leapValueENNReal_eq_zero_of_mem_failureSet`,
  `Papers.«arxiv-2609.28364».leapValue_eq_zero_of_mem_failureSet`,
  `Papers.«arxiv-2609.28364».leapValueENNReal_eq_top_iff`
* `Papers.«arxiv-2609.28364».exists_first_hitting_feasibleFailureTrajectory`,
  `Papers.«arxiv-2609.28364».leapValueENNReal_eq_iInf_firstHitting`
* `Papers.«arxiv-2609.28364».leapValueENNReal_le_add_of_trajectory`,
  `Papers.«arxiv-2609.28364».leapValue_le_add_of_trajectory`
* `Papers.«arxiv-2609.28364».leapValue_hjb_inequality_of_hasFDerivAt`
* `Papers.«arxiv-2609.28364».shiftedLEAP_isCBF`, `Papers.«arxiv-2609.28364».shifted_leapValue_isCBF`
* `Papers.«arxiv-2609.28364».hjReachabilityValue`,
  `Papers.«arxiv-2609.28364».hjReachabilityValue_const_mul`,
  `Papers.«arxiv-2609.28364».surfaceFunction_sublevel_and_scaling`
-/

public section

namespace Papers.arxiv_2609_28364

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

section LEAPUndisturbed

variable {E U_type D_type : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A tuple `(T, x, d)` is a **feasible finite-time failure trajectory** from `x₀` under fallback
policy `π_fb` and effort rate `ℓ` (Section III, Eq. 5) if `x` is a disturbed trajectory of
$\dot{x}_t = f(x_t, \pi_{\mathrm{fb}}(x_t), d_t)$ on `[0, T]` inside `X` starting at `x 0 = x₀`,
`d` takes values in `D_set` on `[0, T]`, `t ↦ ℓ (d t)` is integrable on `[0, T]`, and `x T ∈ F`. -/
def IsFeasibleFailureTrajectory (f : E → U_type → D_type → E) (X : Set E) (D_set : Set D_type)
    (F : Set E) (π_fb : E → U_type) (ℓ : D_type → ℝ) (x₀ : E)
    (T : ℝ) (x : ℝ → E) (d : ℝ → D_type) : Prop :=
  x 0 = x₀ ∧
    IsDisturbedTrajectoryOn f X T x (fun t ↦ π_fb (x t)) d ∧
    (∀ t ∈ Icc 0 T, d t ∈ D_set) ∧
    IntervalIntegrable (fun t ↦ ℓ (d t)) volume 0 T ∧
    x T ∈ F

theorem isFeasibleFailureTrajectory_def (f : E → U_type → D_type → E) (X : Set E)
    (D_set : Set D_type) (F : Set E) (π_fb : E → U_type) (ℓ : D_type → ℝ) (x₀ : E)
    (T : ℝ) (x : ℝ → E) (d : ℝ → D_type) :
    IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d =
      (x 0 = x₀ ∧
        IsDisturbedTrajectoryOn f X T x (fun t ↦ π_fb (x t)) d ∧
        (∀ t ∈ Icc 0 T, d t ∈ D_set) ∧
        IntervalIntegrable (fun t ↦ ℓ (d t)) volume 0 T ∧
        x T ∈ F) := by rfl

@[grind =]
theorem isFeasibleFailureTrajectory_iff {f : E → U_type → D_type → E} {X : Set E}
    {D_set : Set D_type} {F : Set E} {π_fb : E → U_type} {ℓ : D_type → ℝ} {x₀ : E}
    {T : ℝ} {x : ℝ → E} {d : ℝ → D_type} :
    IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d ↔
      x 0 = x₀ ∧
        IsDisturbedTrajectoryOn f X T x (fun t ↦ π_fb (x t)) d ∧
        (∀ t ∈ Icc 0 T, d t ∈ D_set) ∧
        IntervalIntegrable (fun t ↦ ℓ (d t)) volume 0 T ∧
        x T ∈ F := Iff.rfl

/-- A **first-hitting feasible failure trajectory** (Section III, Eq. 5c): a feasible failure
trajectory `(T, x, d)` for which `T = inf {t ∈ [0, T] : x t ∈ F}` and `x t ∉ F` for all
`t ∈ [0, T)`. -/
def IsFirstHittingFailureTrajectory (f : E → U_type → D_type → E) (X : Set E) (D_set : Set D_type)
    (F : Set E) (π_fb : E → U_type) (ℓ : D_type → ℝ) (x₀ : E)
    (T : ℝ) (x : ℝ → E) (d : ℝ → D_type) : Prop :=
  IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d ∧
    T = sInf {t ∈ Icc 0 T | x t ∈ F} ∧
    ∀ t ∈ Ico 0 T, x t ∉ F

theorem isFirstHittingFailureTrajectory_def (f : E → U_type → D_type → E) (X : Set E)
    (D_set : Set D_type) (F : Set E) (π_fb : E → U_type) (ℓ : D_type → ℝ) (x₀ : E)
    (T : ℝ) (x : ℝ → E) (d : ℝ → D_type) :
    IsFirstHittingFailureTrajectory f X D_set F π_fb ℓ x₀ T x d =
      (IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d ∧
        T = sInf {t ∈ Icc 0 T | x t ∈ F} ∧
        ∀ t ∈ Ico 0 T, x t ∉ F) := by rfl

/-- **Extended-real LEAP value** $J^{\pi_{\mathrm{fb}}}(x_0) \in [0, \infty]$ (Section III, Eq. 5):
the infimum of $\int_0^T \ell(d_t)\, dt$ over all feasible finite-time failure trajectories from
`x₀` under the fallback policy `π_fb`, with the infimum over the empty set equal to `⊤ = +∞`. -/
noncomputable def leapValueENNReal (f : E → U_type → D_type → E) (X : Set E) (D_set : Set D_type)
    (F : Set E) (π_fb : E → U_type) (ℓ : D_type → ℝ) (x₀ : E) : ℝ≥0∞ :=
  ⨅ (T : ℝ) (x : ℝ → E) (d : ℝ → D_type)
    (_ : IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d),
    ENNReal.ofReal (∫ t in (0 : ℝ)..T, ℓ (d t))

theorem leapValueENNReal_def (f : E → U_type → D_type → E) (X : Set E) (D_set : Set D_type)
    (F : Set E) (π_fb : E → U_type) (ℓ : D_type → ℝ) (x₀ : E) :
    leapValueENNReal f X D_set F π_fb ℓ x₀ =
      ⨅ (T : ℝ) (x : ℝ → E) (d : ℝ → D_type)
        (_ : IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d),
        ENNReal.ofReal (∫ t in (0 : ℝ)..T, ℓ (d t)) := by rfl

/-- **Real-valued LEAP value** $J^{\pi_{\mathrm{fb}}}(x_0) \in \mathbb{R}$ (Section III, Eq. 5). -/
noncomputable def leapValue (f : E → U_type → D_type → E) (X : Set E) (D_set : Set D_type)
    (F : Set E) (π_fb : E → U_type) (ℓ : D_type → ℝ) (x₀ : E) : ℝ :=
  (leapValueENNReal f X D_set F π_fb ℓ x₀).toReal

theorem leapValue_def (f : E → U_type → D_type → E) (X : Set E) (D_set : Set D_type)
    (F : Set E) (π_fb : E → U_type) (ℓ : D_type → ℝ) (x₀ : E) :
    leapValue f X D_set F π_fb ℓ x₀ =
      (leapValueENNReal f X D_set F π_fb ℓ x₀).toReal := by rfl

/-- **Threshold-shifted LEAP potential**
$J_D^{\pi_{\mathrm{fb}}}(x) \coloneqq J^{\pi_{\mathrm{fb}}}(x) - D$
(Section III, Theorem 1, line 278; Section IV, line 364). -/
def shiftedLEAP (J : E → ℝ) (D : ℝ) (x : E) : ℝ :=
  J x - D

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem shiftedLEAP_def (J : E → ℝ) (D : ℝ) (x : E) :
    shiftedLEAP J D x = J x - D := by rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp, grind =]
theorem shiftedLEAP_apply (J : E → ℝ) (D : ℝ) (x : E) :
    shiftedLEAP J D x = J x - D := by rfl

@[simp]
theorem fderiv_shiftedLEAP (J : E → ℝ) (D : ℝ) (x : E) :
    fderiv ℝ (shiftedLEAP J D) x = fderiv ℝ J x :=
  fderiv_sub_const D

/-- The **LEAP thresholded safe set**
$\mathcal{S}_D \coloneqq \{x \in \mathcal{X} : J_D^{\pi_{\mathrm{fb}}}(x) \geq 0\}$
(Section III, Theorem 1, line 278; Section IV, line 364). -/
def leapSafeSet (X : Set E) (J : E → ℝ) (D : ℝ) : Set E :=
  {x ∈ X | 0 ≤ shiftedLEAP J D x}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem leapSafeSet_def (X : Set E) (J : E → ℝ) (D : ℝ) :
    leapSafeSet X J D = {x ∈ X | 0 ≤ shiftedLEAP J D x} := by rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp, grind =]
theorem mem_leapSafeSet_iff {X : Set E} {J : E → ℝ} {D : ℝ} {x : E} :
    x ∈ leapSafeSet X J D ↔ x ∈ X ∧ D ≤ J x := by
  simp [leapSafeSet, shiftedLEAP, sub_nonneg]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem leapSafeSet_eq_cbfSafeSet (X : Set E) (J : E → ℝ) (D : ℝ) :
    leapSafeSet X J D = cbfSafeSet X (shiftedLEAP J D) := by
  ext x
  simp [mem_leapSafeSet_iff, mem_cbfSafeSet_iff, shiftedLEAP_apply, sub_nonneg]

/-- The real LEAP value is always nonnegative ($J^{\pi_{\mathrm{fb}}}(x_0) \geq 0$, line 272). -/
theorem leapValue_nonneg (f : E → U_type → D_type → E) (X : Set E) (D_set : Set D_type)
    (F : Set E) (π_fb : E → U_type) (ℓ : D_type → ℝ) (x₀ : E) :
    0 ≤ leapValue f X D_set F π_fb ℓ x₀ :=
  ENNReal.toReal_nonneg

/-- Any feasible finite-time failure trajectory `(T, x, d)` upper-bounds `leapValueENNReal`. -/
theorem leapValueENNReal_le_of_feasible {f : E → U_type → D_type → E} {X : Set E}
    {D_set : Set D_type} {F : Set E} {π_fb : E → U_type} {ℓ : D_type → ℝ} {x₀ : E}
    {T : ℝ} {x : ℝ → E} {d : ℝ → D_type}
    (hfeas : IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d) :
    leapValueENNReal f X D_set F π_fb ℓ x₀ ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, ℓ (d t)) :=
  iInf_le_of_le T (iInf_le_of_le x (iInf_le_of_le d (iInf_le _ hfeas)))

/-- Any feasible finite-time failure trajectory `(T, x, d)` with nonnegative effort rate `ℓ`
upper-bounds the real LEAP value `leapValue`. -/
theorem leapValue_le_of_feasible {f : E → U_type → D_type → E} {X : Set E}
    {D_set : Set D_type} {F : Set E} {π_fb : E → U_type} {ℓ : D_type → ℝ} {x₀ : E}
    {T : ℝ} {x : ℝ → E} {d : ℝ → D_type}
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hfeas : IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d) :
    leapValue f X D_set F π_fb ℓ x₀ ≤ ∫ t in (0 : ℝ)..T, ℓ (d t) := by
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ℓ (d t) :=
    intervalIntegral.integral_nonneg hfeas.2.1.nonneg fun t ht ↦ hℓ (d t) (hfeas.2.2.1 t ht)
  rw [leapValue_def, ← ENNReal.toReal_ofReal hint_nonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (leapValueENNReal_le_of_feasible hfeas)

/-- On the failure set $\mathcal{F}$, the extended-real LEAP value is zero
($J^{\pi_{\mathrm{fb}}}(x_0) = 0$ for $x_0 \in \mathcal{F}$, Section III, line 272). -/
theorem leapValueENNReal_eq_zero_of_mem_failureSet {f : E → U_type → D_type → E} {X : Set E}
    {D_set : Set D_type} {F : Set E} {π_fb : E → U_type} {ℓ : D_type → ℝ} {x₀ : E}
    {d₀ : D_type} (hd₀ : d₀ ∈ D_set) (hx₀X : x₀ ∈ X) (hx₀F : x₀ ∈ F) :
    leapValueENNReal f X D_set F π_fb ℓ x₀ = 0 := by
  have hfeas : IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ 0
      (fun _ ↦ x₀) (fun _ ↦ d₀) :=
    ⟨rfl, IsDisturbedTrajectoryOn.of_zero hx₀X, fun _ _ ↦ hd₀,
      IntervalIntegrable.refl, hx₀F⟩
  exact nonpos_iff_eq_zero.mp (by simpa using leapValueENNReal_le_of_feasible hfeas)

/-- On the failure set $\mathcal{F}$, the real LEAP value is zero
($J^{\pi_{\mathrm{fb}}}(x_0) = 0$ for $x_0 \in \mathcal{F}$, Section III, line 272). -/
theorem leapValue_eq_zero_of_mem_failureSet {f : E → U_type → D_type → E} {X : Set E}
    {D_set : Set D_type} {F : Set E} {π_fb : E → U_type} {ℓ : D_type → ℝ} {x₀ : E}
    {d₀ : D_type} (hd₀ : d₀ ∈ D_set) (hx₀X : x₀ ∈ X) (hx₀F : x₀ ∈ F) :
    leapValue f X D_set F π_fb ℓ x₀ = 0 := by
  simp [leapValue_def, leapValueENNReal_eq_zero_of_mem_failureSet hd₀ hx₀X hx₀F]

/-- The extended-real LEAP value equals `⊤ = +∞` if and only if no feasible disturbance trajectory
can drive `x₀` into the failure set $\mathcal{F}$ in finite time (Section III, line 272). -/
theorem leapValueENNReal_eq_top_iff {f : E → U_type → D_type → E} {X : Set E}
    {D_set : Set D_type} {F : Set E} {π_fb : E → U_type} {ℓ : D_type → ℝ} {x₀ : E} :
    leapValueENNReal f X D_set F π_fb ℓ x₀ = ⊤ ↔
      ∀ T x d, ¬ IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d := by
  simp only [leapValueENNReal_def, iInf_eq_top, ENNReal.ofReal_ne_top, imp_false]

/-- **First-hitting-time reduction** (Eq. 5c): when the failure set `F` is closed and the effort
rate `ℓ` is nonnegative on `D_set`, any feasible failure trajectory `(T, x, d)` restricts to its
first hitting time $T^\star = \inf\{t \in [0, T] : x_t \in \mathcal{F}\} \in [0, T]$, which is a
first-hitting feasible failure trajectory with cumulative effort at most
$\int_0^T \ell(d_t)\, dt$. -/
theorem exists_first_hitting_feasibleFailureTrajectory
    {f : E → U_type → D_type → E} {X : Set E} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {x₀ : E} {T : ℝ} {x : ℝ → E} {d : ℝ → D_type}
    (hF_closed : IsClosed F) (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hfeas : IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ T x d) :
    ∃ Tstar ∈ Icc 0 T,
      Tstar = sInf {t ∈ Icc 0 T | x t ∈ F} ∧
      IsFirstHittingFailureTrajectory f X D_set F π_fb ℓ x₀ Tstar x d ∧
      (∫ t in (0 : ℝ)..Tstar, ℓ (d t)) ≤ ∫ t in (0 : ℝ)..T, ℓ (d t) := by
  let S : Set ℝ := {t ∈ Icc 0 T | x t ∈ F}
  have hS_closed : IsClosed S :=
    hfeas.2.1.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hF_closed
  let Tstar := sInf S
  have hmem : Tstar ∈ S :=
    hS_closed.csInf_mem ⟨T, ⟨hfeas.2.1.nonneg, le_rfl⟩, hfeas.2.2.2.2⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
  have hnot_before : ∀ t ∈ Ico 0 Tstar, x t ∉ F := fun t ht htF ↦
    not_le_of_gt ht.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨ht.1, ht.2.le.trans hmem.1.2⟩, htF⟩)
  have hint_star : IntervalIntegrable (fun t ↦ ℓ (d t)) volume 0 Tstar :=
    hfeas.2.2.2.1.mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hfeas.2.1.nonneg]; exact hmem.1))
  have hint_rest : IntervalIntegrable (fun t ↦ ℓ (d t)) volume Tstar T :=
    hfeas.2.2.2.1.mono_set
      (uIcc_subset_uIcc_right (by rw [uIcc_of_le hfeas.2.1.nonneg]; exact hmem.1))
  have hfeas_star : IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ Tstar x d :=
    ⟨hfeas.1, hfeas.2.1.restrict hmem.1.1 hmem.1.2,
      fun t ht ↦ hfeas.2.2.1 t ⟨ht.1, ht.2.trans hmem.1.2⟩, hint_star, hmem.2⟩
  have hS_star_eq : {t ∈ Icc 0 Tstar | x t ∈ F} = {Tstar} := by
    ext t
    constructor
    · rintro ⟨ht, htF⟩
      exact le_antisymm ht.2 (by_contra fun hlt ↦ hnot_before t ⟨ht.1, not_le.mp hlt⟩ htF)
    · rintro rfl
      exact ⟨⟨hmem.1.1, le_rfl⟩, hmem.2⟩
  have hTstar_eq : Tstar = sInf {t ∈ Icc 0 Tstar | x t ∈ F} := by
    rw [hS_star_eq, csInf_singleton]
  have hrest_nonneg : 0 ≤ ∫ t in Tstar..T, ℓ (d t) :=
    intervalIntegral.integral_nonneg hmem.1.2 fun t ht ↦
      hℓ (d t) (hfeas.2.2.1 t ⟨hmem.1.1.trans ht.1, ht.2⟩)
  refine ⟨Tstar, hmem.1, rfl, ⟨hfeas_star, hTstar_eq, hnot_before⟩, ?_⟩
  rw [← integral_add_adjacent_intervals hint_star hint_rest]
  linarith

/-- **Equivalence of `leapValueENNReal` with the first-hitting-time infimum** (Eq. 5c):
for closed `F` and nonnegative `ℓ`, minimizing over all finite hitting times equals minimizing over
first-hitting failure trajectories `IsFirstHittingFailureTrajectory`. -/
theorem leapValueENNReal_eq_iInf_firstHitting
    {f : E → U_type → D_type → E} {X : Set E} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} (x₀ : E)
    (hF_closed : IsClosed F) (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w) :
    leapValueENNReal f X D_set F π_fb ℓ x₀ =
      ⨅ (T : ℝ) (x : ℝ → E) (d : ℝ → D_type)
        (_ : IsFirstHittingFailureTrajectory f X D_set F π_fb ℓ x₀ T x d),
        ENNReal.ofReal (∫ t in (0 : ℝ)..T, ℓ (d t)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun T ↦ le_iInf fun x ↦ le_iInf fun d ↦ le_iInf fun hfh ↦ ?_
    exact leapValueENNReal_le_of_feasible hfh.1
  · rw [leapValueENNReal_def]
    refine le_iInf fun T ↦ le_iInf fun x ↦ le_iInf fun d ↦ le_iInf fun hfeas ↦ ?_
    obtain ⟨Tstar, _, _, hfh, hint_le⟩ :=
      exists_first_hitting_feasibleFailureTrajectory hF_closed hℓ hfeas
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hint_le)
    refine (iInf_le _ Tstar).trans ?_
    refine (iInf_le _ x).trans ?_
    refine (iInf_le _ d).trans ?_
    exact iInf_le _ hfh

/-- **Dynamic Programming Principle (Bellman subadditivity) for `leapValueENNReal`**: along any
fallback trajectory `x₁` on `[0, h]` starting at `x₁ 0 = x₀` with disturbance `d₁`,
$$J^{\pi_{\mathrm{fb}}}(x_0) \leq \int_0^h \ell(d_{1,t})\, dt + J^{\pi_{\mathrm{fb}}}(x_1(h)).$$ -/
theorem leapValueENNReal_le_add_of_trajectory
    {f : E → U_type → D_type → E} {X : Set E} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {x₀ : E} {h : ℝ} {x₁ : ℝ → E} {d₁ : ℝ → D_type}
    (hx₀ : x₁ 0 = x₀)
    (hx₁ : IsDisturbedTrajectoryOn f X h x₁ (fun t ↦ π_fb (x₁ t)) d₁)
    (hd₁ : ∀ t ∈ Icc 0 h, d₁ t ∈ D_set)
    (hint₁ : IntervalIntegrable (fun t ↦ ℓ (d₁ t)) volume 0 h) :
    leapValueENNReal f X D_set F π_fb ℓ x₀ ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..h, ℓ (d₁ t)) +
        leapValueENNReal f X D_set F π_fb ℓ (x₁ h) := by
  rw [add_comm, ← tsub_le_iff_right, leapValueENNReal_def f X D_set F π_fb ℓ (x₁ h)]
  refine le_iInf fun T₂ ↦ le_iInf fun x₂ ↦ le_iInf fun d₂ ↦ le_iInf fun hfeas₂ ↦ ?_
  rw [tsub_le_iff_right, add_comm]
  have hT₁ := hx₁.nonneg
  have hT₂ := hfeas₂.2.1.nonneg
  have hglue_traj := hx₁.glue hfeas₂.2.1 hfeas₂.1
  have hu_eq : EqOn (glueRight h (fun t ↦ π_fb (x₁ t)) (fun t ↦ π_fb (x₂ t)))
      (fun t ↦ π_fb (glueForward h x₁ x₂ t)) (Ico 0 (h + T₂)) := by
    intro t ht
    dsimp only
    by_cases hlt : t < h
    · rw [glueRight_of_lt _ _ hlt, glueForward_of_le x₁ x₂ hlt.le]
    · have hge : h ≤ t := not_lt.mp hlt
      rw [glueRight_of_ge _ _ hge, glueForward_eq_right hfeas₂.1 hge]
  have hd_mem : ∀ t ∈ Icc 0 (h + T₂), glueRight h d₁ d₂ t ∈ D_set := by
    intro t ht
    by_cases hlt : t < h
    · rw [glueRight_of_lt _ _ hlt]; exact hd₁ t ⟨ht.1, hlt.le⟩
    · have hge : h ≤ t := not_lt.mp hlt
      rw [glueRight_of_ge _ _ hge]
      exact hfeas₂.2.2.1 (t - h) ⟨sub_nonneg.mpr hge, by linarith [ht.2]⟩
  have hcomp_glue : (fun t ↦ ℓ (glueRight h d₁ d₂ t)) =
      glueRight h (fun t ↦ ℓ (d₁ t)) (fun t ↦ ℓ (d₂ t)) := by
    ext t; by_cases hlt : t < h <;> simp [glueRight_def, hlt]
  obtain ⟨hint_glue, heq_int⟩ := intervalIntegral_glueRight hT₁ hT₂ hint₁ hfeas₂.2.2.2.1
  rw [← hcomp_glue] at hint_glue heq_int
  have hfeas_glued : IsFeasibleFailureTrajectory f X D_set F π_fb ℓ x₀ (h + T₂)
      (glueForward h x₁ x₂) (glueRight h d₁ d₂) := by
    refine ⟨by rw [glueForward_of_le x₁ x₂ hT₁, hx₀],
      hglue_traj.congr_signals hu_eq (eqOn_refl _ _), hd_mem, hint_glue, ?_⟩
    rw [glueForward_eq_right hfeas₂.1 (le_add_of_nonneg_right hT₂), add_sub_cancel_left]
    exact hfeas₂.2.2.2.2
  refine (leapValueENNReal_le_of_feasible hfeas_glued).trans ?_
  rw [heq_int]
  exact ENNReal.ofReal_add_le

/-- **Dynamic Programming Principle for the real LEAP value `leapValue`**: along any fallback
trajectory `x₁` on `[0, h]` starting at `x₁ 0 = x₀` with disturbance `d₁`, if `x₁ h` has finite
LEAP value, then
$$J^{\pi_{\mathrm{fb}}}(x_0) \leq \int_0^h \ell(d_{1,t})\, dt + J^{\pi_{\mathrm{fb}}}(x_1(h)).$$ -/
theorem leapValue_le_add_of_trajectory
    {f : E → U_type → D_type → E} {X : Set E} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {x₀ : E} {h : ℝ} {x₁ : ℝ → E} {d₁ : ℝ → D_type}
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hx₀ : x₁ 0 = x₀)
    (hx₁ : IsDisturbedTrajectoryOn f X h x₁ (fun t ↦ π_fb (x₁ t)) d₁)
    (hd₁ : ∀ t ∈ Icc 0 h, d₁ t ∈ D_set)
    (hint₁ : IntervalIntegrable (fun t ↦ ℓ (d₁ t)) volume 0 h)
    (hfin : leapValueENNReal f X D_set F π_fb ℓ (x₁ h) ≠ ⊤) :
    leapValue f X D_set F π_fb ℓ x₀ ≤
      (∫ t in (0 : ℝ)..h, ℓ (d₁ t)) + leapValue f X D_set F π_fb ℓ (x₁ h) := by
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..h, ℓ (d₁ t) :=
    intervalIntegral.integral_nonneg hx₁.nonneg fun t ht ↦ hℓ (d₁ t) (hd₁ t ht)
  have hle := leapValueENNReal_le_add_of_trajectory (F := F) hx₀ hx₁ hd₁ hint₁
  have hne : ENNReal.ofReal (∫ t in (0 : ℝ)..h, ℓ (d₁ t)) +
      leapValueENNReal f X D_set F π_fb ℓ (x₁ h) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩
  have htoReal := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin,
    ENNReal.toReal_ofReal hint_nonneg, ← leapValue_def, ← leapValue_def] at htoReal

/-- **Stationary Hamilton–Jacobi–Bellman (HJB) inequality derived from trajectory concatenation**
(Section III, Eq. 6, lines 283–287): if a potential $J : E \to \mathbb{R}$ satisfies the Dynamic
Programming inequality $J(x) \leq h \ell(d) + J(x_1(h))$ along a local fallback trajectory $x_1$ on
$[0, \delta]$ ($\delta > 0$) starting at $x_1(0) = x$ with constant disturbance $d$, and $J$ is
Fréchet differentiable at $x$, then
$$0 \leq \ell(d) + \nabla J(x)^\top f(x, \pi_{\mathrm{fb}}(x), d).$$ -/
theorem hjb_inequality_of_trajectory_subadditivity
    {f : E → U_type → D_type → E} {X : Set E} {π_fb : E → U_type} {ℓ : D_type → ℝ}
    {J : E → ℝ} {x : E} {d : D_type} {δ : ℝ} {x₁ : ℝ → E}
    (hδ : 0 < δ) (hx₁_zero : x₁ 0 = x)
    (hx₁ : IsDisturbedTrajectoryOn f X δ x₁ (fun t ↦ π_fb (x₁ t)) (fun _ ↦ d))
    (hJ_diff : DifferentiableAt ℝ J x)
    (hbellman : ∀ h ∈ Icc 0 δ, J x ≤ h * ℓ d + J (x₁ h)) :
    0 ≤ ℓ d + fderiv ℝ J x (f x (π_fb x) d) := by
  let φ : ℝ → ℝ := fun t ↦ t * ℓ d + J (x₁ t)
  have hderiv_x₁ : HasDerivWithinAt x₁ (f x (π_fb x) d) (Ici 0) 0 := by
    simpa only [hx₁_zero] using hx₁.hasDerivWithinAt_Ici ⟨le_rfl, hδ⟩
  have hJ_at : HasFDerivAt J (fderiv ℝ J x) (x₁ 0) :=
    hx₁_zero.symm ▸ hJ_diff.hasFDerivAt
  have hderiv_Jx₁ : HasDerivWithinAt (J ∘ x₁) (fderiv ℝ J x (f x (π_fb x) d)) (Ici 0) 0 :=
    hJ_at.comp_hasDerivWithinAt 0 hderiv_x₁
  have hderiv_lin : HasDerivWithinAt (fun t : ℝ ↦ t * ℓ d) (ℓ d) (Ici 0) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.mul_const (ℓ d)
  have hderiv_φ : HasDerivWithinAt φ (ℓ d + fderiv ℝ J x (f x (π_fb x) d)) (Ici 0) 0 :=
    hderiv_lin.add hderiv_Jx₁
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_φ).mono_left
    (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioo 0 δ) ↦ ⟨ht.1.le, ne_of_gt ht.1⟩))
  have hne : (𝓝[Ioo 0 δ] 0).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hδ]; infer_instance
  have hφ0 : φ 0 = J x := by simp [φ, hx₁_zero]
  refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  rw [slope_def_field, hφ0, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hbellman t (Ioo_subset_Icc_self ht))) ht.1.le

/-- **Stationary HJB inequality for the exact LEAP value `leapValue`** (Section III, Eq. 6):
if `leapValue` is finite on `X` and Fréchet differentiable at `x ∈ X`, then for every constant
disturbance `d ∈ D_set` admitting a positive-horizon local fallback trajectory from `x`,
$$0 \leq \ell(d) + \nabla J^{\pi_{\mathrm{fb}}}(x)^\top f(x, \pi_{\mathrm{fb}}(x), d).$$ -/
theorem leapValue_hjb_inequality_of_hasFDerivAt
    {f : E → U_type → D_type → E} {X : Set E} {D_set : Set D_type} {F : Set E}
    {π_fb : E → U_type} {ℓ : D_type → ℝ} {x : E} {d : D_type} {δ : ℝ} {x₁ : ℝ → E}
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w)
    (hfin : ∀ z ∈ X, leapValueENNReal f X D_set F π_fb ℓ z ≠ ⊤)
    (hd : d ∈ D_set) (hδ : 0 < δ) (hx₁_zero : x₁ 0 = x)
    (hx₁ : IsDisturbedTrajectoryOn f X δ x₁ (fun t ↦ π_fb (x₁ t)) (fun _ ↦ d))
    (hJ_diff : DifferentiableAt ℝ (leapValue f X D_set F π_fb ℓ) x) :
    0 ≤ ℓ d + fderiv ℝ (leapValue f X D_set F π_fb ℓ) x (f x (π_fb x) d) := by
  refine hjb_inequality_of_trajectory_subadditivity hδ hx₁_zero hx₁ hJ_diff fun h hh ↦ ?_
  have hle := leapValue_le_add_of_trajectory hℓ hx₁_zero (hx₁.restrict hh.1 hh.2)
    (fun _ _ ↦ hd) intervalIntegrable_const (hfin (x₁ h) (hx₁.mem_domain hh))
  simpa [intervalIntegral.integral_const] using hle

/-- **Theorem 1 (LEAP as a Control Barrier Function for the nominal system)**
(Section III, lines 277–296, Eqs. 6–9):
For any disturbance budget $D > 0$, let
$J_D^{\pi_{\mathrm{fb}}}(x) \coloneqq J^{\pi_{\mathrm{fb}}}(x) - D$ and
$\mathcal{S}_D \coloneqq \{x \in \mathcal{X} : J_D^{\pi_{\mathrm{fb}}}(x) \geq 0\}$.
Under $C^1$ regularity on $\mathcal{X}$, vanishing on $\mathcal{F}$, and the stationary HJB
inequality (Eq. 6) on $\mathcal{S}_D$ with $\ell(0) = 0$ and $\pi_{\mathrm{fb}}(x) \in \mathcal{U}$,
$J_D^{\pi_{\mathrm{fb}}}$ is a Control Barrier Function (`IsCBF`) for the nominal dynamics
$\dot{\bar{x}}_t = \bar{f}(\bar{x}_t, u_t)$, satisfies Eq. (9) for every extended
class-$\mathcal{K}$ function $\alpha$, and satisfies
$\mathcal{S}_D \subseteq \mathcal{F}^\complement$. -/
theorem shiftedLEAP_isCBF [Zero D_type]
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type}
    {F : Set E} {π_fb : E → U_type} {ℓ : D_type → ℝ} {J : E → ℝ} {D : ℝ}
    (hD : 0 < D)
    (hJ_C1 : ∀ x ∈ X, ContDiffAt ℝ 1 J x)
    (hJ_zero_on_F : ∀ x ∈ F, J x = 0)
    (h0_mem : (0 : D_type) ∈ D_set)
    (hℓ_zero : ℓ 0 = 0)
    (hπ_fb : ∀ x ∈ leapSafeSet X J D, π_fb x ∈ U)
    (hHJB : ∀ x ∈ leapSafeSet X J D, ∀ d ∈ D_set, 0 ≤ ℓ d + fderiv ℝ J x (f x (π_fb x) d)) :
    IsCBF f X U F (shiftedLEAP J D) ∧
      leapSafeSet X J D ⊆ Fᶜ ∧
      ∀ α : ℝ → ℝ, ODE.IsExtendedClassK α → ∀ x ∈ leapSafeSet X J D,
        ((-α (shiftedLEAP J D x) : ℝ) : EReal) ≤ cbfDirectionalSup f U (shiftedLEAP J D) x := by
  have hsign : ∀ x ∈ F, shiftedLEAP J D x < 0 := fun x hxF ↦ by
    rw [shiftedLEAP_apply, hJ_zero_on_F x hxF, zero_sub]
    exact neg_lt_zero.mpr hD
  have hC1_shift : ∀ x ∈ X, ContDiffAt ℝ 1 (shiftedLEAP J D) x := fun x hx ↦
    (hJ_C1 x hx).sub contDiffAt_const
  have hall_α : ∀ α : ℝ → ℝ, ODE.IsExtendedClassK α → ∀ x ∈ leapSafeSet X J D,
      ((-α (shiftedLEAP J D x) : ℝ) : EReal) ≤ cbfDirectionalSup f U (shiftedLEAP J D) x := by
    intro α hα x hxS
    have h0_ineq : 0 ≤ fderiv ℝ (shiftedLEAP J D) x (nominalDynamics f x (π_fb x)) := by
      have h := hHJB x hxS 0 h0_mem
      rw [hℓ_zero, zero_add] at h
      simpa only [fderiv_shiftedLEAP, nominalDynamics_apply] using h
    have hsup : ((0 : ℝ) : EReal) ≤ cbfDirectionalSup f U (shiftedLEAP J D) x :=
      le_cbfDirectionalSup_of_mem (hπ_fb x hxS) h0_ineq
    have hJD_nonneg : 0 ≤ shiftedLEAP J D x := sub_nonneg.mpr (mem_leapSafeSet_iff.mp hxS).2
    have hα_nonpos : (-α (shiftedLEAP J D x) : ℝ) ≤ 0 :=
      neg_nonpos.mpr (hα.nonneg_of_nonneg hJD_nonneg)
    exact (EReal.coe_le_coe_iff.mpr hα_nonpos).trans hsup
  refine ⟨isCBF_iff.mpr ⟨hC1_shift, hsign, id, ODE.isExtendedClassK_id, fun x hxX hJD ↦
      hall_α id ODE.isExtendedClassK_id x (mem_leapSafeSet_iff.mpr ⟨hxX, sub_nonneg.mp hJD⟩)⟩,
    ?_, hall_α⟩
  rw [leapSafeSet_eq_cbfSafeSet]
  exact cbfSafeSet_disjoint_failureSet hsign

/-- **Theorem 1 specialized directly to `leapValue`** (Section III, lines 277–296, Eqs. 6–9):
when `leapValue` is finite and $C^1$ on `X`, $F \subseteq X$, $0 \in \mathcal{D}$ with
$\ell(0) = 0$, and every state in $\mathcal{S}_D$ admits a local undisturbed fallback trajectory,
the shifted potential `shiftedLEAP (leapValue f X D_set F π_fb ℓ) D` is a Control Barrier Function
(`IsCBF`) for the nominal dynamics (satisfying Eq. 9 for every extended class-$\mathcal{K}$
function $\alpha$) with $\mathcal{S}_D \subseteq \mathcal{F}^\complement$. -/
theorem shifted_leapValue_isCBF [Zero D_type]
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {D_set : Set D_type}
    {F : Set E} {π_fb : E → U_type} {ℓ : D_type → ℝ} {D : ℝ}
    (hD : 0 < D) (hFX : F ⊆ X) (h0_mem : (0 : D_type) ∈ D_set)
    (hℓ : ∀ w ∈ D_set, 0 ≤ ℓ w) (hℓ_zero : ℓ 0 = 0)
    (hfin : ∀ z ∈ X, leapValueENNReal f X D_set F π_fb ℓ z ≠ ⊤)
    (hJ_C1 : ∀ x ∈ X, ContDiffAt ℝ 1 (leapValue f X D_set F π_fb ℓ) x)
    (hπ_fb : ∀ x ∈ leapSafeSet X (leapValue f X D_set F π_fb ℓ) D, π_fb x ∈ U)
    (hflow : ∀ x ∈ leapSafeSet X (leapValue f X D_set F π_fb ℓ) D,
      ∃ δ > 0, ∃ x₁ : ℝ → E, x₁ 0 = x ∧
        IsDisturbedTrajectoryOn f X δ x₁ (fun t ↦ π_fb (x₁ t)) (fun _ ↦ 0)) :
    IsCBF f X U F (shiftedLEAP (leapValue f X D_set F π_fb ℓ) D) ∧
      leapSafeSet X (leapValue f X D_set F π_fb ℓ) D ⊆ Fᶜ ∧
      ∀ α : ℝ → ℝ, ODE.IsExtendedClassK α →
        ∀ x ∈ leapSafeSet X (leapValue f X D_set F π_fb ℓ) D,
          ((-α (shiftedLEAP (leapValue f X D_set F π_fb ℓ) D x) : ℝ) : EReal) ≤
            cbfDirectionalSup f U (shiftedLEAP (leapValue f X D_set F π_fb ℓ) D) x := by
  let J := leapValue f X D_set F π_fb ℓ
  have hsign : ∀ x ∈ F, shiftedLEAP J D x < 0 := fun x hxF ↦ by
    dsimp only [J]
    rw [shiftedLEAP_apply, leapValue_eq_zero_of_mem_failureSet h0_mem (hFX hxF) hxF, zero_sub]
    exact neg_lt_zero.mpr hD
  have hC1_shift : ∀ x ∈ X, ContDiffAt ℝ 1 (shiftedLEAP J D) x := fun x hx ↦
    (hJ_C1 x hx).sub contDiffAt_const
  have hall_α : ∀ α : ℝ → ℝ, ODE.IsExtendedClassK α → ∀ x ∈ leapSafeSet X J D,
      ((-α (shiftedLEAP J D x) : ℝ) : EReal) ≤ cbfDirectionalSup f U (shiftedLEAP J D) x := by
    intro α hα x hxS
    obtain ⟨δ, hδ, x₁, hx₁_zero, hx₁⟩ := hflow x hxS
    have hJ_diff : DifferentiableAt ℝ J x :=
      (hJ_C1 x (mem_leapSafeSet_iff.mp hxS).1).differentiableAt one_ne_zero
    have h0_ineq : 0 ≤ fderiv ℝ (shiftedLEAP J D) x (nominalDynamics f x (π_fb x)) := by
      have h := leapValue_hjb_inequality_of_hasFDerivAt hℓ hfin h0_mem hδ hx₁_zero hx₁ hJ_diff
      rw [hℓ_zero, zero_add] at h
      simpa only [J, fderiv_shiftedLEAP, nominalDynamics_apply] using h
    have hsup : ((0 : ℝ) : EReal) ≤ cbfDirectionalSup f U (shiftedLEAP J D) x :=
      le_cbfDirectionalSup_of_mem (hπ_fb x hxS) h0_ineq
    have hJD_nonneg : 0 ≤ shiftedLEAP J D x := sub_nonneg.mpr (mem_leapSafeSet_iff.mp hxS).2
    have hα_nonpos : (-α (shiftedLEAP J D x) : ℝ) ≤ 0 :=
      neg_nonpos.mpr (hα.nonneg_of_nonneg hJD_nonneg)
    exact (EReal.coe_le_coe_iff.mpr hα_nonpos).trans hsup
  refine ⟨isCBF_iff.mpr ⟨hC1_shift, hsign, id, ODE.isExtendedClassK_id, fun x hxX hJD ↦
      hall_α id ODE.isExtendedClassK_id x (mem_leapSafeSet_iff.mpr ⟨hxX, sub_nonneg.mp hJD⟩)⟩,
    ?_, hall_α⟩
  rw [leapSafeSet_eq_cbfSafeSet]
  exact cbfSafeSet_disjoint_failureSet hsign

/-- **Forward invariance of $\mathcal{S}_D$ under a CBF-QP safety filter** (Section III, line 296):
constructing a CBF-QP safety filter (Eq. 4) with $J_D^{\pi_{\mathrm{fb}}}$ as the CBF guarantees
that $\mathcal{S}_D \subseteq \mathcal{F}^\complement$ is forward invariant along nominal
closed-loop trajectories. -/
theorem leapSafeSet_forward_invariant_of_cbfQP [Zero D_type]
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type}
    {J : E → ℝ} {D : ℝ} {α : ℝ → ℝ} {π : E → U_type}
    (hα : ODE.IsExtendedClassK α)
    (hJ_diff : ∀ x ∈ X, DifferentiableAt ℝ J x)
    (hqp : ∀ x ∈ X, π x ∈ cbfQPFeasibleSet f U (shiftedLEAP J D) α x)
    {x₀ : E} (hx₀ : x₀ ∈ leapSafeSet X J D) {x : ℝ → E}
    (hx : IsGlobalDisturbedTrajectory f X x₀ x (fun t ↦ π (x t)) (fun _ ↦ 0)) :
    ∀ t ≥ 0, x t ∈ leapSafeSet X J D := by
  rw [leapSafeSet_eq_cbfSafeSet] at hx₀ ⊢
  exact cbfSafeSet_forward_invariant hα (fun z hz ↦ (hJ_diff z hz).sub_const D)
    (fun z hz ↦ (mem_cbfQPFeasibleSet_iff.mp (hqp z hz)).2) hx₀ hx

/-- **Nominal Hamilton–Jacobi (HJ) reachability value**
$V_{\mathrm{HJ}}(x_0) = \sup_\pi \inf_{t \geq 0} h(\bar{x}_t)$
for a surface function $h : E \to \mathbb{R}$ specifying failure $\{x : h(x) \leq 0\} = \mathcal{F}$
(Section III, line 300). -/
noncomputable def hjReachabilityValue [Zero D_type]
    (f : E → U_type → D_type → E) (X : Set E) (U : Set U_type)
    (h : E → ℝ) (x₀ : E) : EReal :=
  ⨆ (π : E → U_type) (_ : ∀ z ∈ X, π z ∈ U)
    (x : ℝ → E) (_ : IsGlobalDisturbedTrajectory f X x₀ x (fun t ↦ π (x t)) (fun _ ↦ 0)),
    ⨅ t ∈ Ici (0 : ℝ), ((h (x t) : ℝ) : EReal)

theorem hjReachabilityValue_def [Zero D_type]
    (f : E → U_type → D_type → E) (X : Set E) (U : Set U_type)
    (h : E → ℝ) (x₀ : E) :
    hjReachabilityValue f X U h x₀ =
      ⨆ (π : E → U_type) (_ : ∀ z ∈ X, π z ∈ U)
        (x : ℝ → E) (_ : IsGlobalDisturbedTrajectory f X x₀ x (fun t ↦ π (x t)) (fun _ ↦ 0)),
        ⨅ t ∈ Ici (0 : ℝ), ((h (x t) : ℝ) : EReal) := by rfl

private theorem ereal_mul_le_mul_of_pos {c : ℝ} (hc : 0 < c) {a b : EReal} (hab : a ≤ b) :
    (c : EReal) * a ≤ (c : EReal) * b := by
  have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  cases a with
  | bot =>
    rw [EReal.mul_bot_of_pos hc_pos]
    exact bot_le
  | top =>
    have hb : b = ⊤ := top_unique hab
    rw [hb, EReal.mul_top_of_pos hc_pos]
  | coe r =>
    cases b with
    | bot => exact absurd hab (not_le.mpr (EReal.bot_lt_coe r))
    | top =>
      rw [EReal.mul_top_of_pos hc_pos]
      exact le_top
    | coe s =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) hc.le

private noncomputable def erealMulPosOrderIso {c : ℝ} (hc : 0 < c) : EReal ≃o EReal where
  toFun y := (c : EReal) * y
  invFun y := ((c⁻¹ : ℝ) : EReal) * y
  left_inv y := by
    dsimp only
    have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
    have hci_pos : (0 : EReal) < ((c⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (inv_pos.mpr hc)
    cases y with
    | bot => rw [EReal.mul_bot_of_pos hc_pos, EReal.mul_bot_of_pos hci_pos]
    | top => rw [EReal.mul_top_of_pos hc_pos, EReal.mul_top_of_pos hci_pos]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
  right_inv y := by
    dsimp only
    have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
    have hci_pos : (0 : EReal) < ((c⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (inv_pos.mpr hc)
    cases y with
    | bot => rw [EReal.mul_bot_of_pos hci_pos, EReal.mul_bot_of_pos hc_pos]
    | top => rw [EReal.mul_top_of_pos hci_pos, EReal.mul_top_of_pos hc_pos]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']
  map_rel_iff' {a b} := by
    have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
    have hci_pos : (0 : EReal) < ((c⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (inv_pos.mpr hc)
    constructor
    · intro h
      change (c : EReal) * a ≤ (c : EReal) * b at h
      have h' := ereal_mul_le_mul_of_pos (inv_pos.mpr hc) h
      have hinv : ∀ y : EReal, ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * y) = y := fun y ↦ by
        cases y with
        | bot => rw [EReal.mul_bot_of_pos hc_pos, EReal.mul_bot_of_pos hci_pos]
        | top => rw [EReal.mul_top_of_pos hc_pos, EReal.mul_top_of_pos hci_pos]
        | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
      rwa [hinv a, hinv b] at h'
    · exact ereal_mul_le_mul_of_pos hc

/-- Positive rescaling of the surface function $h \mapsto c \cdot h$ ($c > 0$) scales the nominal
Hamilton–Jacobi reachability value by $c$:
$V_{\mathrm{HJ}}(x_0; c \cdot h) = c \cdot V_{\mathrm{HJ}}(x_0; h)$ (Section III, lines 303–304). -/
theorem hjReachabilityValue_const_mul [Zero D_type]
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type}
    {h : E → ℝ} {c : ℝ} (hc : 0 < c) (x₀ : E) :
    hjReachabilityValue f X U (fun x ↦ c * h x) x₀ =
      (c : EReal) * hjReachabilityValue f X U h x₀ := by
  let e := erealMulPosOrderIso hc
  have he : ∀ y : EReal, e y = (c : EReal) * y := fun _ ↦ rfl
  rw [← he, hjReachabilityValue_def, hjReachabilityValue_def]
  simp only [OrderIso.map_iSup, OrderIso.map_iInf]
  simp only [he, EReal.coe_mul]

/-- Scaling the surface function $h \mapsto c \cdot h$ ($c > 0$) preserves the failure set
$\{x : h(x) \leq 0\} = \mathcal{F}$ while scaling the nominal HJ reachability value by $c$,
formalizing the observation that $V_{\mathrm{HJ}}$'s magnitude depends on the choice of surface
function $h$ even when $\{x : h(x) \leq 0\} = \mathcal{F}$ is fixed (Section III, lines 303–304). -/
theorem surfaceFunction_sublevel_and_scaling [Zero D_type]
    {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type}
    {h : E → ℝ} {c : ℝ} (hc : 0 < c) (x₀ : E) :
    {x : E | c * h x ≤ 0} = {x : E | h x ≤ 0} ∧
      hjReachabilityValue f X U (fun x ↦ c * h x) x₀ =
        (c : EReal) * hjReachabilityValue f X U h x₀ := by
  refine ⟨?_, hjReachabilityValue_const_mul hc x₀⟩
  ext x; simp [mul_nonpos_iff, hc.le, not_le.mpr hc]

end LEAPUndisturbed

end Papers.arxiv_2609_28364
