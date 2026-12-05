module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.NumericalExample
public import Papers.arxiv_2609_07281.PrescribedTimeTrajectory

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semi-Global Exact Prescribed-Time Stabilization, Necessity, Gain Truncation, and Sirisena Example

This module formalizes the main stabilization theorem (Theorem 2), the semi-global sufficiency and
necessity characterization, the gain-truncation corollary for the reciprocal schedule (Remark 2),
and the Section IV Sirisena benchmark prescribed-time stabilization claims from Xie–Zhou
(*Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear Time-Varying
Feedback*, `arXiv:2609.07281v1`) under standard Lean axioms:

1. **Reciprocal gain schedule `prescribedTimeGamma`** (`\eqref{defgamat}`):
   Defines $\gamma(t) = T \gamma_0 / (T - t)$ on $[0, T)$, proves positivity, lower bound
   $\gamma(t) \ge \gamma_0$, continuity, the exact derivative identity
   $\dot{\gamma}(t) = \gamma(t)^2 / (T \gamma_0)$, and the closed-form integral
   $\int_0^t \gamma(s)\,\mathrm{d}s = -T \gamma_0 \ln((T - t)/T)$.
2. **Main prescribed-time stabilization theorem (`theorem_two`)** (`\label{theostate}`):
   Combines the time-varying Lyapunov criterion `isExactFiniteTimeStable_of_lyapunov` with the
   nested-PLE Lyapunov sandwich and differential bounds to prove solvability of the exact
   prescribed-time stabilization problem on any initial set $\Omega \subseteq \mathscr{E}(\gamma_0)$
   for every $T > (2 n + \delta_{\mathrm{c}}) / (2 n \gamma_0)$ and $\eta \ge 0$, together with the
   two-sided state decay estimates `\eqref{xle}` and saturated-control decay estimate `\eqref{ule}`
   sharing the same decay exponent $\alpha_4 = \frac{1}{2} \varepsilon_2 \gamma_0 T$.
3. **Semi-global sufficiency, necessity, and exact characterization**:
   Establishes existence of a prescribed-time threshold $T_0 > 0$ for every bounded $\Omega$
   (`exists_threshold_solvesPrescribedTimeProblem`, `semiGlobal_prescribedTime_stabilization`),
   proves the converse necessity of `IsControllableClosedLHP A B` via the Popov–Belevitch–Hautus
   eigenvector test and a complex modal mean-value estimate
   (`isControllableClosedLHP_of_semiGlobal_prescribedTime`), and combines both directions into
   `semiGlobal_prescribedTime_iff_isControllableClosedLHP`.
4. **Remark 2 gain truncation for `prescribedTimeGamma`** (`remark_two_prescribedTimeGamma`):
   Specializes `remark_two_truncated_gain` to trajectories of the reciprocal schedule and
   establishes arbitrary pre-truncation norm closeness $\varepsilon > 0$ near $T$.
5. **Section IV Sirisena benchmark prescribed-time results**:
   Specializes the norm-ball ellipsoid criterion (`sirisena_closedBall_subset_ellipsoid_iff`),
   defines the boundary initial state `sirisenaBoundaryVec` and `sirisenaInitialState` of norm $D$,
   and proves prescribed-time solvability on $\overline{B}(0, D)$
   (`sirisena_prescribedTime_solvable`).

## Main declarations

- `prescribedTimeGamma`, `prescribedTimeGamma_def`, `prescribedTimeGamma_apply`,
  `prescribedTimeGamma_zero`, `prescribedTimeGamma_pos`, `le_prescribedTimeGamma`,
  `continuousOn_prescribedTimeGamma`, `hasDerivAt_prescribedTimeGamma`,
  `intervalIntegral_prescribedTimeGamma`.
- `theorem_two`.
- `exists_threshold_solvesPrescribedTimeProblem`, `semiGlobal_prescribedTime_stabilization`,
  `isControllableClosedLHP_of_semiGlobal_prescribedTime`,
  `semiGlobal_prescribedTime_iff_isControllableClosedLHP`.
- `remark_two_prescribedTimeGamma`.
- `sirisena_closedBall_subset_ellipsoid_iff`, `sirisenaBoundaryVec`, `sirisenaBoundaryVec_def`,
  `norm_sirisenaBoundaryVec_eq_two`, `sirisenaInitialState`, `sirisenaInitialState_def`,
  `sirisenaInitialState_apply`, `norm_sirisenaInitialState`, `sirisenaInitialState_mem_closedBall`,
  `sirisena_prescribedTime_solvable`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Section III.B, Theorem 2 (`\label{theostate}`, `\eqref{defT}`, `\eqref{defgamat}`, `\eqref{xle}`,
  `\eqref{ule}`, lines 410–543): `prescribedTimeGamma`, `theorem_two`.
- Section I–III semi-global solvability and necessity characterization (lines 76, 133–134, 208–211,
  287, 435): `exists_threshold_solvesPrescribedTimeProblem`,
  `semiGlobal_prescribedTime_stabilization`, `isControllableClosedLHP_of_semiGlobal_prescribedTime`,
  `semiGlobal_prescribedTime_iff_isControllableClosedLHP`.
- Section III.B, Remark 2 gain truncation (lines 581–596): `remark_two_prescribedTimeGamma`.
- Section IV, Sirisena benchmark prescribed-time setup (lines 690–697):
  `sirisena_closedBall_subset_ellipsoid_iff`, `sirisenaBoundaryVec`, `sirisenaInitialState`,
  `sirisena_prescribedTime_solvable`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Reciprocal Gain Schedule `prescribedTimeGamma` -/

section ReciprocalSchedule

/-- The reciprocal prescribed-time gain schedule $\gamma(t) = \frac{T}{T - t} \gamma_0$ on
`[0, T)`. -/
noncomputable def prescribedTimeGamma (T γ₀ t : ℝ) : ℝ :=
  T * γ₀ / (T - t)

/-- Definitional expansion of `prescribedTimeGamma`. -/
theorem prescribedTimeGamma_def (T γ₀ : ℝ) :
    prescribedTimeGamma T γ₀ = fun t ↦ T * γ₀ / (T - t) := by
  rfl

/-- Pointwise evaluation of `prescribedTimeGamma`. -/
@[simp, grind =]
theorem prescribedTimeGamma_apply (T γ₀ t : ℝ) :
    prescribedTimeGamma T γ₀ t = T * γ₀ / (T - t) := by
  rfl

/-- At `t = 0`, `prescribedTimeGamma T γ₀ 0 = γ₀` whenever `T ≠ 0`. -/
theorem prescribedTimeGamma_zero {T γ₀ : ℝ} (hT : T ≠ 0) :
    prescribedTimeGamma T γ₀ 0 = γ₀ := by
  rw [prescribedTimeGamma_apply, sub_zero, mul_div_cancel_left₀ _ hT]

/-- Positivity of `prescribedTimeGamma T γ₀ t` for `0 < T`, `0 < γ₀`, and `t < T`. -/
theorem prescribedTimeGamma_pos {T γ₀ t : ℝ} (hT : 0 < T) (hγ₀ : 0 < γ₀) (ht : t < T) :
    0 < prescribedTimeGamma T γ₀ t :=
  div_pos (mul_pos hT hγ₀) (sub_pos.mpr ht)

/-- Lower bound `γ₀ ≤ prescribedTimeGamma T γ₀ t` for `t ∈ [0, T)` when `0 < T` and `0 < γ₀`. -/
theorem le_prescribedTimeGamma {T γ₀ t : ℝ} (hT : 0 < T) (hγ₀ : 0 < γ₀) (ht : t ∈ Set.Ico 0 T) :
    γ₀ ≤ prescribedTimeGamma T γ₀ t := by
  have hsub_pos : 0 < T - t := sub_pos.mpr ht.2
  rw [prescribedTimeGamma_apply]
  calc γ₀ = T * γ₀ / T := by rw [mul_div_cancel_left₀ _ hT.ne']
    _ ≤ T * γ₀ / (T - t) :=
        div_le_div_of_nonneg_left (mul_pos hT hγ₀).le hsub_pos (sub_le_self T ht.1)

/-- Continuity of `prescribedTimeGamma T γ₀` on `[0, T)`. -/
theorem continuousOn_prescribedTimeGamma (T γ₀ : ℝ) :
    ContinuousOn (prescribedTimeGamma T γ₀) (Set.Ico 0 T) := by
  rw [prescribedTimeGamma_def]
  exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
    fun _ ht ↦ (sub_pos.mpr ht.2).ne'

/-- Exact derivative identity
$\dot{\gamma}(t) = \gamma(t)^2 / (T \gamma_0)$ for `prescribedTimeGamma T γ₀` when `T ≠ 0`,
`γ₀ ≠ 0`, and `t < T`. -/
theorem hasDerivAt_prescribedTimeGamma {T γ₀ t : ℝ} (hT : T ≠ 0) (hγ₀ : γ₀ ≠ 0) (ht : t < T) :
    HasDerivAt (prescribedTimeGamma T γ₀)
      ((prescribedTimeGamma T γ₀ t) ^ 2 / (T * γ₀)) t := by
  have hsub_ne : T - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hden : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
    (hasDerivAt_id t).const_sub T
  have hdiv : HasDerivAt (fun s : ℝ ↦ T * γ₀ / (T - s))
      ((0 * (T - t) - T * γ₀ * (-1)) / (T - t) ^ 2) t :=
    (hasDerivAt_const t (T * γ₀)).div hden hsub_ne
  rw [prescribedTimeGamma_def]
  refine hdiv.congr_deriv ?_
  dsimp only
  have hTg_ne : T * γ₀ ≠ 0 := mul_ne_zero hT hγ₀
  field_simp [hTg_ne, hsub_ne]
  ring

/-- Exact closed-form interval integral
$\int_0^t \gamma(s)\,\mathrm{d}s = -T \gamma_0 \ln((T - t) / T)$ for `0 < T` and `t ∈ [0, T)`. -/
theorem intervalIntegral_prescribedTimeGamma {T γ₀ t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Ico 0 T) :
    ∫ s in (0 : ℝ)..t, prescribedTimeGamma T γ₀ s =
      -(T * γ₀) * Real.log ((T - t) / T) := by
  let F : ℝ → ℝ := fun s ↦ -(T * γ₀) * Real.log (T - s)
  have hsub_Icc : Set.uIcc 0 t ⊆ Set.Ico 0 T := by
    rw [Set.uIcc_of_le ht.1]
    exact fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (prescribedTimeGamma T γ₀ s) s := by
    intro s hs
    have hs_pos : 0 < T - s := sub_pos.mpr (hsub_Icc hs).2
    have h1 : HasDerivAt (fun u : ℝ ↦ T - u) (-1) s :=
      (hasDerivAt_id s).const_sub T
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (T - u)) ((-1) / (T - s)) s :=
      h1.log hs_pos.ne'
    have h3 : HasDerivAt F (-(T * γ₀) * ((-1) / (T - s))) s := h2.const_mul (-(T * γ₀))
    refine h3.congr_deriv ?_
    rw [prescribedTimeGamma_apply]
    field_simp [hs_pos.ne']
  have hint : IntervalIntegrable (prescribedTimeGamma T γ₀) volume 0 t :=
    ((continuousOn_prescribedTimeGamma T γ₀).mono hsub_Icc).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [sub_zero, Real.log_div (sub_pos.mpr ht.2).ne' hT.ne']
  ring

end ReciprocalSchedule

/-! ### 2. Main Prescribed-Time Stabilization Theorem (Theorem 2) -/

section TheoremTwo

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

private lemma prescribedTime_pos_of_gt {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀)
    (hT : (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
      (2 * (Fintype.card n : ℝ) * γ₀) < T) :
    0 < T := by
  have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_pos : 0 < nestedPDeltaC A B := nestedPDeltaC_pos hAB
  exact lt_trans (by positivity) hT

private lemma eps2_pos_of_gt {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T : ℝ} (hγ₀ : 0 < γ₀)
    (hT : (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
      (2 * (Fintype.card n : ℝ) * γ₀) < T) :
    0 < 1 - (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
      (2 * (Fintype.card n : ℝ) * γ₀ * T) := by
  have hT_pos : 0 < T := prescribedTime_pos_of_gt hAB hγ₀ hT
  have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
      (2 * (Fintype.card n : ℝ) * γ₀ * T) < 1 := by
    rw [div_lt_one (by positivity)]
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * (Fintype.card n : ℝ) * γ₀)).mp hT
    linarith
  linarith

private lemma systemLieDeriv_lyapV_prescribedTimeGamma_upper
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ₀ T η t : ℝ} (hγ₀ : 0 < γ₀)
    (hT : (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
      (2 * (Fintype.card n : ℝ) * γ₀) < T)
    (hη : 0 ≤ η) (ht : t ∈ Set.Ico 0 T) {x : EuclideanSpace ℝ n}
    (hV4 : lyapV A B (prescribedTimeGamma T γ₀) t x ≤ 4) :
    systemLieDeriv (lyapV A B (prescribedTimeGamma T γ₀))
      (closedLoopField A B (saturatedFeedback A B (prescribedTimeGamma T γ₀) η)) T t x ≤
      -((1 - (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
          (2 * (Fintype.card n : ℝ) * γ₀ * T)) * prescribedTimeGamma T γ₀ t) *
        lyapV A B (prescribedTimeGamma T γ₀) t x := by
  have hT_pos : 0 < T := prescribedTime_pos_of_gt hAB hγ₀ hT
  have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : 0 < prescribedTimeGamma T γ₀ t := prescribedTimeGamma_pos hT_pos hγ₀ ht.2
  have hγ_deriv := hasDerivAt_prescribedTimeGamma hT_pos.ne' hγ₀.ne' ht.2
  have hdγ_nn : 0 ≤ (prescribedTimeGamma T γ₀ t) ^ 2 / (T * γ₀) := by positivity
  have hup := systemLieDeriv_lyapV_upper_uniform hAB hη ht hγ_pos hγ_deriv hdγ_nn hV4
  refine hup.trans_eq ?_
  congr 1
  field_simp [hN_pos.ne', hγ_pos.ne', hT_pos.ne', hγ₀.ne']
  ring

private lemma lyapV_prescribedTimeGamma_sublevel_and_decay
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ₀ T η : ℝ} (hγ₀ : 0 < γ₀)
    (hT : (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
      (2 * (Fintype.card n : ℝ) * γ₀) < T)
    (hη : 0 ≤ η) {x : ℝ → EuclideanSpace ℝ n}
    (hx : IsTrajectoryOn
      (closedLoopField A B (saturatedFeedback A B (prescribedTimeGamma T γ₀) η)) T x)
    (hx0 : x 0 ∈ ellipsoid A B γ₀) :
    ∀ t ∈ Set.Ico 0 T,
      lyapV A B (prescribedTimeGamma T γ₀) t (x t) ≤ 4 ∧
      lyapV A B (prescribedTimeGamma T γ₀) t (x t) ≤
        ((T - t) / T) ^
            ((1 - (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
                (2 * (Fintype.card n : ℝ) * γ₀ * T)) * γ₀ * T) *
          lyapV A B (prescribedTimeGamma T γ₀) 0 (x 0) := by
  have hT_pos : 0 < T := prescribedTime_pos_of_gt hAB hγ₀ hT
  set γ : ℝ → ℝ := prescribedTimeGamma T γ₀
  set ε₂ : ℝ := 1 - (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
    (2 * (Fintype.card n : ℝ) * γ₀ * T)
  have hε₂_pos : 0 < ε₂ := eps2_pos_of_gt hAB hγ₀ hT
  set μ : ℝ → ℝ := fun t ↦ -(ε₂ * γ t)
  have hw_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun s ↦ lyapV A B γ s (x s))
        (systemLieDeriv (lyapV A B γ)
          (closedLoopField A B (saturatedFeedback A B γ η)) T t (x t))
        (Set.Ico 0 T) t := fun t ht ↦
    hasDerivWithinAt_comp_trajectory hx
      (fun s hs ↦ (differentiableAt_lyapV hAB (prescribedTimeGamma_pos hT_pos hγ₀ hs.2)
        (hasDerivAt_prescribedTimeGamma hT_pos.ne' hγ₀.ne' hs.2) (x s)).differentiableWithinAt)
      ht
  have hw0 : lyapV A B γ 0 (x 0) ≤ 4 :=
    (lyapV_le_four_iff_mem_ellipsoid A B (prescribedTimeGamma_zero hT_pos.ne') (x 0)).mpr hx0
  have hμ_neg : ∀ t ∈ Set.Ico 0 T, μ t < 0 := fun t ht ↦
    neg_lt_zero.mpr (mul_pos hε₂_pos (prescribedTimeGamma_pos hT_pos hγ₀ ht.2))
  have hsub : ∀ t ∈ Set.Ico 0 T, lyapV A B γ t (x t) ≤ 4 := fun t ht ↦
    le_of_hasDerivWithinAt_le_mul_of_neg (by norm_num) hw_deriv hμ_neg
      (fun s hs hVs ↦ systemLieDeriv_lyapV_prescribedTimeGamma_upper hAB hγ₀ hT hη hs hVs)
      hw0 ht
  have hμ_pc : IsPiecewiseContinuousInto μ T Set.univ :=
    ContinuousOn.isPiecewiseContinuousInto
      ((continuousOn_const.mul (continuousOn_prescribedTimeGamma T γ₀)).neg)
      fun _ _ ↦ Set.mem_univ _
  intro t ht
  refine ⟨hsub t ht, ?_⟩
  have hgron := le_exp_integral_mul_of_hasDerivWithinAt_le hμ_pc hw_deriv
    (fun s hs ↦ systemLieDeriv_lyapV_prescribedTimeGamma_upper hAB hγ₀ hT hη hs (hsub s hs)) ht
  have hint : ∫ s in (0 : ℝ)..t, μ s =
      (ε₂ * γ₀ * T) * Real.log ((T - t) / T) := by
    have hmul : (fun s ↦ μ s) = fun s ↦ (-ε₂) * γ s := by
      ext s
      simp [μ]
    rw [hmul, intervalIntegral.integral_const_mul, intervalIntegral_prescribedTimeGamma hT_pos ht]
    ring
  have hexp : Real.exp (∫ s in (0 : ℝ)..t, μ s) = ((T - t) / T) ^ (ε₂ * γ₀ * T) := by
    rw [hint, Real.rpow_def_of_pos (div_pos (sub_pos.mpr ht.2) hT_pos)]
    congr 1
    ring
  rwa [hexp] at hgron

private lemma norm_sq_saturatedFeedback_le_lyapV {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ : ℝ → ℝ} {η t : ℝ} (hγ : 0 < γ t)
    (x : EuclideanSpace ℝ n) :
    ‖saturatedFeedback A B γ η t x‖ ^ 2 ≤ (1 / 2 + η) ^ 2 * lyapV A B γ t x := by
  set P := nestedP A B (γ t)
  set v : m → ℝ := Bᵀ *ᵥ (P *ᵥ x.ofLp)
  have hnorm_v : ‖WithLp.toLp 2 v‖ ^ 2 = x.ofLp ⬝ᵥ ((P * B * Bᵀ * P) *ᵥ x.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : m, ‖(WithLp.toLp 2 v).ofLp i‖ ^ 2) = v ⬝ᵥ v := by
      simp only [Real.norm_eq_abs, sq_abs]
      simp only [dotProduct, sq]
    rw [hsum]
    symm
    calc x.ofLp ⬝ᵥ ((P * B * Bᵀ * P) *ᵥ x.ofLp)
        = x.ofLp ⬝ᵥ (P *ᵥ (B *ᵥ (Bᵀ *ᵥ (P *ᵥ x.ofLp)))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (x.ofLp ᵥ* P) ⬝ᵥ (B *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
      _ = (Pᵀ *ᵥ x.ofLp) ⬝ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_transpose]
      _ = (P *ᵥ x.ofLp) ⬝ᵥ (B *ᵥ v) := by rw [(isSymm_nestedP A B (γ t)).eq]
      _ = ((P *ᵥ x.ofLp) ᵥ* B) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = v ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
  have htrace := (posSemidef_two_card_smul_nestedP_sub_mul hAB hγ).dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at htrace
  rw [saturatedFeedback_apply, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs, hnorm_v,
    lyapV_apply]
  exact mul_le_mul_of_nonneg_left htrace (sq_nonneg _)

/-- **Theorem 2 (`\label{theostate}`, `\eqref{defT}`, `\eqref{defgamat}`, `\eqref{xle}`,
`\eqref{ule}`)**: under `IsControllableClosedLHP A B`, for any `γ₀ > 0` with
`Ω ⊆ ellipsoid A B γ₀`, any prescribed time
`T > (2 * Fintype.card n + nestedPDeltaC A B) / (2 * Fintype.card n * γ₀)`, and any `η ≥ 0`,
the saturated linear time-varying feedback driven by `prescribedTimeGamma T γ₀` solves the exact
prescribed-time stabilization problem on `Ω`, and every trajectory starting in `ellipsoid A B γ₀`
satisfies the two-sided state decay bounds `\eqref{xle}` and the saturated-control decay bound
`\eqref{ule}` with a common decay exponent `α₄ > 0`. -/
theorem theorem_two {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {Ω : Set (EuclideanSpace ℝ n)}
    {γ₀ T η : ℝ} (hγ₀ : 0 < γ₀) (hΩ : Ω ⊆ ellipsoid A B γ₀)
    (hT : (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
      (2 * (Fintype.card n : ℝ) * γ₀) < T)
    (hη : 0 ≤ η) :
    SolvesPrescribedTimeProblem A B Ω T
        (saturatedFeedback A B (prescribedTimeGamma T γ₀) η) ∧
      ∃ α₁ > (0 : ℝ), ∃ α₂ > (0 : ℝ), ∃ α₃ > (0 : ℝ), ∃ α₄ > (0 : ℝ), ∃ α₅ > (0 : ℝ),
        ∀ x : ℝ → EuclideanSpace ℝ n,
          IsTrajectoryOn
            (closedLoopField A B (saturatedFeedback A B (prescribedTimeGamma T γ₀) η)) T x →
          x 0 ∈ ellipsoid A B γ₀ →
          ∀ t ∈ Set.Ico 0 T,
            (α₁ * (T - t) ^ α₃ * ‖x 0‖ ≤ ‖x t‖ ∧
              ‖x t‖ ≤ α₂ * (T - t) ^ α₄ * ‖x 0‖) ∧
            ‖stdSaturation (saturatedFeedback A B (prescribedTimeGamma T γ₀) η t (x t))‖ ≤
              α₅ * (T - t) ^ α₄ * ‖x 0‖ := by
  have hT_pos : 0 < T := prescribedTime_pos_of_gt hAB hγ₀ hT
  have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  set γ : ℝ → ℝ := prescribedTimeGamma T γ₀
  set N : ℝ := (Fintype.card n : ℝ)
  set μc : ℕ := controllabilityIndex A B
  have hγ_cont : ContinuousOn γ (Set.Ico 0 T) := continuousOn_prescribedTimeGamma T γ₀
  have hγ_pos : ∀ t ∈ Set.Ico 0 T, 0 < γ t :=
    fun t ht ↦ prescribedTimeGamma_pos hT_pos hγ₀ ht.2
  have hγ_ge : ∀ t ∈ Set.Ico 0 T, γ₀ ≤ γ t :=
    fun t ht ↦ le_prescribedTimeGamma hT_pos hγ₀ ht
  have hγ_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivAt γ ((γ t) ^ 2 / (T * γ₀)) t :=
    fun t ht ↦ hasDerivAt_prescribedTimeGamma hT_pos.ne' hγ₀.ne' ht.2
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨φ, hφ_pos, hφ⟩ := exists_pos_norm_nestedP_le_pow_of_ge hAB hγ₀
  obtain ⟨k, hk_pos, hk_ric_both⟩ := theorem_one_item4 hAB
  have hk_ric : ∀ s > 0,
      ((Aᵀ * nestedP A B s + nestedP A B s * A - nestedP A B s * B * Bᵀ * nestedP A B s) -
        (-(k * (s - minEigenvalueRe A))) • nestedP A B s).PosSemidef :=
    fun s hs ↦ (hk_ric_both s hs).1
  set c₁ : ℝ := 2 * N * γ₀ * lambdaMin (nestedP A B γ₀)
  have hlmin_pos : 0 < lambdaMin (nestedP A B γ₀) :=
    lambdaMin_pos_of_posDef (posDef_nestedP hAB hγ₀)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  set κ₁ : ℝ → ℝ := fun _ ↦ c₁
  set κ₂ : ℝ → ℝ := fun t ↦ 2 * N * φ * (γ t) ^ (2 * μc)
  set ε₁ : ℝ := 4 * η * N + k - k * minEigenvalueRe A / γ₀
  have hε₁_pos : 0 < ε₁ := eps1_pos hAB hη hγ₀ hk_pos
  set ε₂ : ℝ := 1 - (2 * N + nestedPDeltaC A B) / (2 * N * γ₀ * T)
  have hε₂_pos : 0 < ε₂ := eps2_pos_of_gt hAB hγ₀ hT
  set ν : ℝ → ℝ := fun t ↦ -(ε₁ * γ t)
  set μ : ℝ → ℝ := fun t ↦ -(ε₂ * γ t)
  have hκ₁_pc : IsPiecewiseContinuousInto κ₁ T (Set.Ioi 0) :=
    ContinuousOn.isPiecewiseContinuousInto continuousOn_const fun _ _ ↦ hc₁_pos
  have hκ₂_cont : ContinuousOn κ₂ (Set.Ico 0 T) :=
    continuousOn_const.mul (hγ_cont.pow (2 * μc))
  have hκ₂_pc : IsPiecewiseContinuousInto κ₂ T (Set.Ioi 0) :=
    ContinuousOn.isPiecewiseContinuousInto hκ₂_cont fun t ht ↦
      mul_pos (mul_pos (mul_pos two_pos hN_pos) hφ_pos) (pow_pos (hγ_pos t ht) _)
  have hν_pc : IsPiecewiseContinuousInto ν T Set.univ :=
    ContinuousOn.isPiecewiseContinuousInto (continuousOn_const.mul hγ_cont).neg
      fun _ _ ↦ Set.mem_univ _
  have hμ_pc : IsPiecewiseContinuousInto μ T (Set.Iio 0) :=
    ContinuousOn.isPiecewiseContinuousInto (continuousOn_const.mul hγ_cont).neg fun t ht ↦
      neg_lt_zero.mpr (mul_pos hε₂_pos (hγ_pos t ht))
  have hint_μ : ∀ t ∈ Set.Ico 0 T,
      ∫ s in (0 : ℝ)..t, μ s = (ε₂ * γ₀ * T) * Real.log ((T - t) / T) := by
    intro t ht
    have hfn : (fun s ↦ μ s) = fun s ↦ (-ε₂) * γ s := by ext s; simp [μ]
    rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral_prescribedTimeGamma hT_pos ht]
    ring
  have hint_ν : ∀ t ∈ Set.Ico 0 T,
      ∫ s in (0 : ℝ)..t, ν s = (ε₁ * γ₀ * T) * Real.log ((T - t) / T) := by
    intro t ht
    have hfn : (fun s ↦ ν s) = fun s ↦ (-ε₁) * γ s := by ext s; simp [ν]
    rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral_prescribedTimeGamma hT_pos ht]
    ring
  have hfts : IsFTSFunction (fun t ↦ (∫ s in (0 : ℝ)..t, μ s) - Real.log (κ₁ t)) T := by
    refine ⟨hT_pos, ?_, ?_⟩
    · have hcont : ContinuousOn
          (fun t ↦ (ε₂ * γ₀ * T) * Real.log ((T - t) / T) - Real.log c₁) (Set.Ico 0 T) := by
        refine (continuousOn_const.mul ?_).sub continuousOn_const
        exact ((continuousOn_const.sub continuousOn_id).div_const T).log
          fun t ht ↦ (div_pos (sub_pos.mpr ht.2) hT_pos).ne'
      exact ContinuousOn.isPiecewiseContinuousInto
        (hcont.congr fun t ht ↦ by rw [hint_μ t ht]) fun _ _ ↦ Set.mem_univ _
    · have hratio : Filter.Tendsto (fun t : ℝ ↦ (T - t) / T)
          (nhdsWithin T (Set.Iio T)) (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hlim : Filter.Tendsto (fun t : ℝ ↦ (T - t) / T)
              (nhdsWithin T (Set.Iio T)) (nhds ((T - T) / T)) :=
            (((continuous_const.sub continuous_id).div_const T).tendsto T).mono_left
              nhdsWithin_le_nhds
          simpa using hlim
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact div_pos (sub_pos.mpr ht) hT_pos
      have hlog : Filter.Tendsto (fun t : ℝ ↦ Real.log ((T - t) / T))
          (nhdsWithin T (Set.Iio T)) Filter.atBot :=
        Real.tendsto_log_nhdsGT_zero.comp hratio
      have hscaled : Filter.Tendsto
          (fun t : ℝ ↦ (ε₂ * γ₀ * T) * Real.log ((T - t) / T) - Real.log c₁)
          (nhdsWithin T (Set.Iio T)) Filter.atBot := by
        have hmul := Filter.Tendsto.const_mul_atBot (by positivity : 0 < ε₂ * γ₀ * T) hlog
        simpa [sub_eq_add_neg] using hmul.atBot_add tendsto_const_nhds
      have hmem : Set.Ico 0 T ∈ nhdsWithin T (Set.Iio T) := by
        have hIoi : Set.Ioi (0 : ℝ) ∈ nhdsWithin T (Set.Iio T) :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hT_pos)
        exact Filter.mem_of_superset (Filter.inter_mem hIoi self_mem_nhdsWithin)
          fun s hs ↦ ⟨hs.1.le, hs.2⟩
      refine hscaled.congr' ?_
      filter_upwards [hmem] with t ht
      rw [hint_μ t ht]
  obtain ⟨hEFTS, hupper_sq, hlower_sq⟩ :=
    isExactFiniteTimeStable_of_lyapunov
      (f := closedLoopField A B (saturatedFeedback A B γ η))
      (V := lyapV A B γ) (v₁ := fun s ↦ s ^ 2) (v₂ := fun s ↦ s ^ 2)
      (κ₁ := κ₁) (κ₂ := κ₂) (ν := ν) (μ := μ) (T := T) (c := 4)
      hT_pos (fun t _ ↦ closedLoopField_saturatedFeedback_zero A B γ η t) (by norm_num)
      isClassK_sq isClassK_sq hκ₁_pc hκ₂_pc hν_pc hμ_pc
      (fun t ht x ↦ (differentiableAt_lyapV hAB (hγ_pos t ht)
        (hγ_deriv t ht) x).differentiableWithinAt)
      (fun t ht x ↦ lyapV_sandwich hAB hγ₀ (hγ_ge t ht) hφ x)
      (fun t ht x ↦ systemLieDeriv_lyapV_lower hAB hη hγ₀ hk_pos hk_ric ht
        (hγ_pos t ht) (hγ_ge t ht) (hγ_deriv t ht) (by positivity) x)
      (fun t ht x hV4 ↦ systemLieDeriv_lyapV_prescribedTimeGamma_upper hAB hγ₀ hT hη ht hV4)
      hfts
  have hlevel_eq : {x : EuclideanSpace ℝ n | lyapV A B γ 0 x ≤ 4} = ellipsoid A B γ₀ := by
    ext x
    exact lyapV_le_four_iff_mem_ellipsoid A B (prescribedTimeGamma_zero hT_pos.ne') x
  rw [hlevel_eq] at hEFTS
  have hsol : SolvesPrescribedTimeProblem A B Ω T (saturatedFeedback A B γ η) :=
    ⟨exists_trajectoryOn_saturatedFeedback hAB hT_pos hγ_cont hγ_pos, hEFTS.mono_domain hΩ⟩
  refine ⟨hsol, ?_⟩
  set p₁ : ℝ := ε₁ * γ₀ * T
  set p₂ : ℝ := ε₂ * γ₀ * T
  have hp₁_pos : 0 < p₁ := by dsimp only [p₁]; positivity
  have hp₂_pos : 0 < p₂ := by dsimp only [p₂]; positivity
  set α₃ : ℝ := (μc : ℝ) + p₁ / 2
  set α₄ : ℝ := p₂ / 2
  have hα₃_pos : 0 < α₃ := by dsimp only [α₃]; positivity
  have hα₄_pos : 0 < α₄ := by dsimp only [α₄]; positivity
  set D₁ : ℝ := 2 * N * φ * (T * γ₀) ^ (2 * μc) * T ^ p₁
  have hD₁_pos : 0 < D₁ := by
    have hTp₁ : 0 < T ^ p₁ := Real.rpow_pos_of_pos hT_pos p₁
    dsimp only [D₁]
    positivity
  set α₁ : ℝ := Real.sqrt (c₁ / D₁)
  have hα₁_pos : 0 < α₁ := Real.sqrt_pos.mpr (div_pos hc₁_pos hD₁_pos)
  set D₂ : ℝ := c₁ * T ^ p₂
  have hD₂_pos : 0 < D₂ := mul_pos hc₁_pos (Real.rpow_pos_of_pos hT_pos p₂)
  have hκ₂0_pos : 0 < κ₂ 0 := by
    have hγ0 : γ 0 = γ₀ := prescribedTimeGamma_zero hT_pos.ne'
    dsimp only [κ₂]
    rw [hγ0]
    positivity
  set α₂ : ℝ := Real.sqrt (κ₂ 0 / D₂)
  have hα₂_pos : 0 < α₂ := Real.sqrt_pos.mpr (div_pos hκ₂0_pos hD₂_pos)
  have hlmax_pos : 0 < lambdaMax (nestedP A B γ₀) :=
    lt_of_lt_of_le hlmin_pos (lambdaMin_le_lambdaMax_of_isSymm (isSymm_nestedP A B γ₀))
  set α₅ : ℝ := (1 / 2 + η) * Real.sqrt (2 * N * γ₀ * lambdaMax (nestedP A B γ₀) / T ^ p₂)
  have hα₅_pos : 0 < α₅ := by
    have hrad : 0 < 2 * N * γ₀ * lambdaMax (nestedP A B γ₀) / T ^ p₂ :=
      div_pos (by positivity) (Real.rpow_pos_of_pos hT_pos p₂)
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr hrad)
  refine ⟨α₁, hα₁_pos, α₂, hα₂_pos, α₃, hα₃_pos, α₄, hα₄_pos, α₅, hα₅_pos, ?_⟩
  intro x hx hx0 t ht
  have hsub_pos : 0 < T - t := sub_pos.mpr ht.2
  have hexp_μ : Real.exp (∫ s in (0 : ℝ)..t, μ s) = (T - t) ^ p₂ / T ^ p₂ := by
    rw [hint_μ t ht, ← Real.div_rpow hsub_pos.le hT_pos.le,
      Real.rpow_def_of_pos (div_pos hsub_pos hT_pos)]
    congr 1
    ring
  have hexp_ν : Real.exp (∫ s in (0 : ℝ)..t, ν s) = (T - t) ^ p₁ / T ^ p₁ := by
    rw [hint_ν t ht, ← Real.div_rpow hsub_pos.le hT_pos.le,
      Real.rpow_def_of_pos (div_pos hsub_pos hT_pos)]
    congr 1
    ring
  have hrpow_α₄ : ((T - t) ^ α₄) ^ 2 = (T - t) ^ p₂ := by
    rw [← Real.rpow_natCast ((T - t) ^ α₄) 2, ← Real.rpow_mul hsub_pos.le]
    congr 1
    dsimp only [α₄]
    ring
  have hrpow_α₃ : ((T - t) ^ α₃) ^ 2 = (T - t) ^ (2 * μc) * (T - t) ^ p₁ := by
    rw [← Real.rpow_natCast ((T - t) ^ α₃) 2, ← Real.rpow_mul hsub_pos.le,
      ← Real.rpow_natCast (T - t) (2 * μc), ← Real.rpow_add hsub_pos]
    congr 1
    dsimp only [α₃]
    push_cast
    ring
  have hlow : α₁ * (T - t) ^ α₃ * ‖x 0‖ ≤ ‖x t‖ := by
    have hlb := hlower_sq x hx t ht
    rw [hexp_ν] at hlb
    have hlhs_sq :
        (α₁ * (T - t) ^ α₃ * ‖x 0‖) ^ 2 =
          (c₁ / κ₂ t) * ((T - t) ^ p₁ / T ^ p₁) * ‖x 0‖ ^ 2 := by
      have hκ₂t_eq : κ₂ t = 2 * N * φ * (T * γ₀) ^ (2 * μc) / (T - t) ^ (2 * μc) := by
        dsimp only [κ₂, γ]
        rw [prescribedTimeGamma_apply, div_pow]
        ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hc₁_pos.le hD₁_pos.le), hrpow_α₃, hκ₂t_eq]
      dsimp only [D₁]
      have hTp₁_ne : T ^ p₁ ≠ 0 := (Real.rpow_pos_of_pos hT_pos p₁).ne'
      have hsub_pow_ne : (T - t) ^ (2 * μc) ≠ 0 := pow_ne_zero _ hsub_pos.ne'
      have hTg_ne : (T * γ₀) ^ (2 * μc) ≠ 0 := pow_ne_zero _ (mul_pos hT_pos hγ₀).ne'
      field_simp [hN_pos.ne', hφ_pos.ne', hTp₁_ne, hsub_pow_ne, hTg_ne]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rwa [hlhs_sq]
  have hup : ‖x t‖ ≤ α₂ * (T - t) ^ α₄ * ‖x 0‖ := by
    have hV0_le4 : lyapV A B γ 0 (x 0) ≤ 4 :=
      (lyapV_le_four_iff_mem_ellipsoid A B (prescribedTimeGamma_zero hT_pos.ne') (x 0)).mpr hx0
    have hub := hupper_sq x hx hV0_le4 t ht
    rw [hexp_μ] at hub
    have hrhs_sq :
        (α₂ * (T - t) ^ α₄ * ‖x 0‖) ^ 2 =
          (κ₂ 0 / c₁) * ((T - t) ^ p₂ / T ^ p₂) * ‖x 0‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hκ₂0_pos.le hD₂_pos.le), hrpow_α₄]
      dsimp only [D₂]
      have hTp₂_ne : T ^ p₂ ≠ 0 := (Real.rpow_pos_of_pos hT_pos p₂).ne'
      field_simp [hc₁_pos.ne', hTp₂_ne]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rwa [hrhs_sq]
  have hctrl : ‖stdSaturation (saturatedFeedback A B γ η t (x t))‖ ≤
      α₅ * (T - t) ^ α₄ * ‖x 0‖ := by
    have hdecay := (lyapV_prescribedTimeGamma_sublevel_and_decay hAB hγ₀ hT hη hx hx0 t ht).2
    have hV0_bound :
        lyapV A B γ 0 (x 0) ≤ 2 * N * γ₀ * lambdaMax (nestedP A B γ₀) * ‖x 0‖ ^ 2 := by
      dsimp only [γ]
      rw [lyapV_apply, prescribedTimeGamma_zero hT_pos.ne']
      have hray := quadForm_le_lambdaMax_mul_norm_sq (isSymm_nestedP A B γ₀) (x 0)
      have hmul := mul_le_mul_of_nonneg_left hray (by positivity : 0 ≤ 2 * N * γ₀)
      simpa only [mul_assoc] using hmul
    have hsat_sq : ‖stdSaturation (saturatedFeedback A B γ η t (x t))‖ ^ 2 ≤
        ‖saturatedFeedback A B γ η t (x t)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_stdSaturation_le _) 2
    have hfb_sq := norm_sq_saturatedFeedback_le_lyapV hAB (η := η) (hγ_pos t ht) (x t)
    have hratio_eq : ((T - t) / T) ^ p₂ = (T - t) ^ p₂ / T ^ p₂ :=
      Real.div_rpow hsub_pos.le hT_pos.le p₂
    have htot_sq :
        ‖stdSaturation (saturatedFeedback A B γ η t (x t))‖ ^ 2 ≤
          (α₅ * (T - t) ^ α₄ * ‖x 0‖) ^ 2 := by
      calc ‖stdSaturation (saturatedFeedback A B γ η t (x t))‖ ^ 2
          ≤ (1 / 2 + η) ^ 2 * lyapV A B γ t (x t) := hsat_sq.trans hfb_sq
        _ ≤ (1 / 2 + η) ^ 2 * (((T - t) / T) ^ p₂ * lyapV A B γ 0 (x 0)) :=
            mul_le_mul_of_nonneg_left hdecay (sq_nonneg _)
        _ ≤ (1 / 2 + η) ^ 2 *
              (((T - t) / T) ^ p₂ * (2 * N * γ₀ * lambdaMax (nestedP A B γ₀) * ‖x 0‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hV0_bound
                (Real.rpow_nonneg (div_pos hsub_pos hT_pos).le _))
              (sq_nonneg _)
        _ = (α₅ * (T - t) ^ α₄ * ‖x 0‖) ^ 2 := by
            rw [hratio_eq, mul_pow, mul_pow, hrpow_α₄]
            dsimp only [α₅]
            have hdiv_nn : 0 ≤ 2 * N * γ₀ * lambdaMax (nestedP A B γ₀) / T ^ p₂ :=
              div_nonneg (by positivity) (Real.rpow_pos_of_pos hT_pos p₂).le
            rw [mul_pow, Real.sq_sqrt hdiv_nn]
            ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp htot_sq
  exact ⟨⟨hlow, hup⟩, hctrl⟩

end TheoremTwo

/-! ### 3. Semi-Global Sufficiency, Necessity, and Exact Characterization -/

section SemiGlobalCharacterization

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- For every bounded initial-state set `Ω` under `IsControllableClosedLHP A B`, there exists a
finite threshold `T₀ > 0` such that for every prescribed time `T > T₀` and every `η ≥ 0`, some
positive parameter `γ₀ > 0` satisfies `Ω ⊆ ellipsoid A B γ₀` and yields a saturated prescribed-time
stabilizing controller driven by `prescribedTimeGamma T γ₀`. -/
theorem exists_threshold_solvesPrescribedTimeProblem {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {Ω : Set (EuclideanSpace ℝ n)}
    (hΩ : Bornology.IsBounded Ω) :
    ∃ T₀ > 0, ∀ T > T₀, ∀ η ≥ 0, ∃ γ₀ > 0,
      Ω ⊆ ellipsoid A B γ₀ ∧
        SolvesPrescribedTimeProblem A B Ω T
          (saturatedFeedback A B (prescribedTimeGamma T γ₀) η) := by
  obtain ⟨γ₀, hγ₀, hsub⟩ := exists_pos_subset_ellipsoid hAB hΩ
  have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_pos : 0 < nestedPDeltaC A B := nestedPDeltaC_pos hAB
  set T₀ : ℝ := (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) / (2 * (Fintype.card n : ℝ) * γ₀)
  refine ⟨T₀, by dsimp only [T₀]; positivity, fun T hT η hη ↦ ?_⟩
  exact ⟨γ₀, hγ₀, hsub, (theorem_two hAB hγ₀ hsub hT hη).1⟩

/-- **Semi-global exact prescribed-time stabilizability**: under `IsControllableClosedLHP A B`, for
every bounded set `Ω` there exists `T₀ > 0` such that for every `T > T₀`, some feedback `U` solves
the saturated exact prescribed-time stabilization problem on `Ω`. -/
theorem semiGlobal_prescribedTime_stabilization {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {Ω : Set (EuclideanSpace ℝ n)}
    (hΩ : Bornology.IsBounded Ω) :
    ∃ T₀ > 0, ∀ T > T₀, ∃ U, SolvesPrescribedTimeProblem A B Ω T U := by
  obtain ⟨T₀, hT₀, h⟩ := exists_threshold_solvesPrescribedTimeProblem hAB hΩ
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  obtain ⟨γ₀, _, _, hsol⟩ := h T hT 0 le_rfl
  exact ⟨saturatedFeedback A B (prescribedTimeGamma T γ₀) 0, hsol⟩

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    simpa [mul_one] using hid.const_mul c
  simpa [mul_comm] using hlin.cexp

omit [DecidableEq n] [Nonempty n] in
private lemma hasDerivWithinAt_modal_weighted {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {U : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ m} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ n} (hx : IsTrajectoryOn (closedLoopField A B U) T x)
    {μ : ℂ} {v : n → ℂ} (hAv : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt
      (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) * ∑ i : n, v i * ((x s).ofLp i : ℂ))
      (Complex.exp (-μ * (t : ℂ)) *
        ∑ k : m, ((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) k *
          ((stdSaturation (U t (x t))).ofLp k : ℂ))
      (Set.Ico 0 T) t := by
  have hx_t : HasDerivWithinAt x (closedLoopField A B U t (x t)) (Set.Ico 0 T) t := hx t ht
  have hcoord : ∀ i : n,
      HasDerivWithinAt (fun s : ℝ ↦ v i * ((x s).ofLp i : ℂ))
        (v i * ((closedLoopField A B U t (x t)).ofLp i : ℂ)) (Set.Ico 0 T) t := fun i ↦ by
    have hproj : HasDerivWithinAt (fun s : ℝ ↦ (x s).ofLp i)
        ((closedLoopField A B U t (x t)).ofLp i) (Set.Ico 0 T) t := by
      simpa only [Function.comp_def, PiLp.proj_apply] using
        (PiLp.proj 2 (fun _ : n ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hx_t
    have hc : HasDerivWithinAt (fun s : ℝ ↦ ((x s).ofLp i : ℂ))
        (((closedLoopField A B U t (x t)).ofLp i : ℂ)) (Set.Ico 0 T) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hproj
    exact hc.const_mul (v i)
  have hz : HasDerivWithinAt (fun s : ℝ ↦ ∑ i : n, v i * ((x s).ofLp i : ℂ))
      (∑ i : n, v i * ((closedLoopField A B U t (x t)).ofLp i : ℂ)) (Set.Ico 0 T) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ hcoord i
  have hexp : HasDerivWithinAt (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)))
      ((-μ) * Complex.exp (-μ * (t : ℂ))) (Set.Ico 0 T) t :=
    (hasDerivAt_cexp_mul_ofReal (-μ) t).hasDerivWithinAt
  have hprod := hexp.mul hz
  refine hprod.congr_deriv ?_
  have hA_term :
      ∑ i : n, v i * (((A *ᵥ (x t).ofLp) i : ℝ) : ℂ) =
        μ * ∑ j : n, v j * ((x t).ofLp j : ℂ) := by
    calc ∑ i : n, v i * (((A *ᵥ (x t).ofLp) i : ℝ) : ℂ)
        = ∑ i : n, ∑ j : n, v i * ((A i j : ℂ) * ((x t).ofLp j : ℂ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
            Finset.mul_sum]
      _ = ∑ j : n, (∑ i : n, (Aᵀ.map (algebraMap ℝ ℂ)) j i * v i) * ((x t).ofLp j : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.map_apply, Matrix.transpose_apply, Complex.coe_algebraMap]
          ring
      _ = ∑ j : n, (μ * v j) * ((x t).ofLp j : ℂ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := congrFun hAv j
          simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
            congrArg (· * ((x t).ofLp j : ℂ)) hj
      _ = μ * ∑ j : n, v j * ((x t).ofLp j : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hB_term :
      ∑ i : n, v i * (((B *ᵥ (stdSaturation (U t (x t))).ofLp) i : ℝ) : ℂ) =
        ∑ k : m, ((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) k *
          ((stdSaturation (U t (x t))).ofLp k : ℂ) := by
    calc ∑ i : n, v i * (((B *ᵥ (stdSaturation (U t (x t))).ofLp) i : ℝ) : ℂ)
        = ∑ i : n, ∑ k : m,
            v i * ((B i k : ℂ) * ((stdSaturation (U t (x t))).ofLp k : ℂ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
            Finset.mul_sum]
      _ = ∑ k : m, (∑ i : n, (Bᵀ.map (algebraMap ℝ ℂ)) k i * v i) *
            ((stdSaturation (U t (x t))).ofLp k : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.map_apply, Matrix.transpose_apply, Complex.coe_algebraMap]
          ring
      _ = ∑ k : m, ((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) k *
            ((stdSaturation (U t (x t))).ofLp k : ℂ) := by
          rfl
  have hfield :
      ∑ i : n, v i * ((closedLoopField A B U t (x t)).ofLp i : ℂ) =
        μ * (∑ j : n, v j * ((x t).ofLp j : ℂ)) +
          ∑ k : m, ((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) k *
            ((stdSaturation (U t (x t))).ofLp k : ℂ) := by
    have hsplit :
        ∑ i : n, v i * ((closedLoopField A B U t (x t)).ofLp i : ℂ) =
          (∑ i : n, v i * (((A *ᵥ (x t).ofLp) i : ℝ) : ℂ)) +
            ∑ i : n, v i * (((B *ᵥ (stdSaturation (U t (x t))).ofLp) i : ℝ) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [closedLoopField_apply, PiLp.add_apply, Complex.ofReal_add, mul_add]
    rw [hsplit, hA_term, hB_term]
  rw [hfield]
  ring

private lemma norm_sub_le_sub_of_hasDerivWithinAt_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w w' : ℝ → E} {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ∀ t ∈ Set.Icc a b, HasDerivWithinAt w (w' t) (Set.Icc a b) t)
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt φ (φ' t) (Set.Icc a b) t)
    (hle : ∀ t ∈ Set.Icc a b, ‖w' t‖ ≤ φ' t) :
    ‖w b - w a‖ ≤ φ b - φ a := by
  have hε_bound : ∀ ε > 0, ‖w b - w a‖ ≤ φ b - φ a + ε * (b - a) := by
    intro ε hε
    let S : Set ℝ := {s ∈ Set.Icc a b | ‖w s - w a‖ ≤ φ s - φ a + ε * (s - a)}
    have ha_mem : a ∈ S := ⟨⟨le_rfl, hab⟩, by simp⟩
    have hS_ne : S.Nonempty := ⟨a, ha_mem⟩
    have hS_bdd : BddAbove S := ⟨b, fun s hs ↦ hs.1.2⟩
    have hw_cont : ContinuousOn w (Set.Icc a b) := fun t ht ↦ (hw t ht).continuousWithinAt
    have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun t ht ↦ (hφ t ht).continuousWithinAt
    have hS_closed : IsClosed S := by
      have hcont_diff :
          ContinuousOn (fun s ↦ ‖w s - w a‖ - (φ s - φ a + ε * (s - a))) (Set.Icc a b) :=
        (hw_cont.sub continuousOn_const).norm.sub
          ((hφ_cont.sub continuousOn_const).add
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      have hS_eq :
          S = Set.Icc a b ∩
            (fun s ↦ ‖w s - w a‖ - (φ s - φ a + ε * (s - a))) ⁻¹' Set.Iic 0 := by
        ext s
        simp [S]
      rw [hS_eq]
      exact hcont_diff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set c : ℝ := sSup S
    have hc_mem : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hc_eq : c = b := by
      by_contra hne
      have hc_lt : c < b := lt_of_le_of_ne hc_mem.1.2 hne
      have hw_c := hasDerivWithinAt_iff_tendsto.mp (hw c hc_mem.1)
      have hφ_c := hasDerivWithinAt_iff_tendsto.mp (hφ c hc_mem.1)
      have hw_ev : ∀ᶠ s in nhdsWithin c (Set.Icc a b),
          ‖w s - w c - (s - c) • w' c‖ ≤ (ε / 2) * ‖s - c‖ := by
        have hlt := hw_c (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
        filter_upwards [hlt] with s hs
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)] at hs
        rcases eq_or_ne s c with rfl | hsc
        · simp
        · have hpos : 0 < ‖s - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsc)
          calc ‖w s - w c - (s - c) • w' c‖
              = (‖s - c‖⁻¹ * ‖w s - w c - (s - c) • w' c‖) * ‖s - c‖ := by
                rw [mul_comm (‖s - c‖⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
            _ ≤ (ε / 2) * ‖s - c‖ := mul_le_mul_of_nonneg_right hs.le hpos.le
      have hφ_ev : ∀ᶠ s in nhdsWithin c (Set.Icc a b),
          |φ s - φ c - (s - c) * φ' c| ≤ (ε / 2) * |s - c| := by
        have hlt := hφ_c (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
        filter_upwards [hlt] with s hs
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)] at hs
        rcases eq_or_ne s c with rfl | hsc
        · simp
        · have hpos : 0 < |s - c| := abs_pos.mpr (sub_ne_zero.mpr hsc)
          calc |φ s - φ c - (s - c) * φ' c|
              = (|s - c|⁻¹ * |φ s - φ c - (s - c) * φ' c|) * |s - c| := by
                rw [mul_comm |s - c|⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
            _ ≤ (ε / 2) * |s - c| := by
                rw [Real.norm_eq_abs, smul_eq_mul] at hs
                exact mul_le_mul_of_nonneg_right hs.le hpos.le
      have hcomb := (eventually_nhdsWithin_iff.trans Metric.eventually_nhds_iff).mp
        (hw_ev.and hφ_ev)
      obtain ⟨δ, hδ_pos, hδ⟩ := hcomb
      set s : ℝ := min b (c + δ / 2)
      have hs_gt : c < s := lt_min hc_lt (by linarith)
      have hs_mem_Icc : s ∈ Set.Icc a b := ⟨hc_mem.1.1.trans hs_gt.le, min_le_left b _⟩
      have hs_dist : dist s c < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
        have : s ≤ c + δ / 2 := min_le_right b _
        linarith
      obtain ⟨hw_s, hφ_s⟩ := hδ hs_dist hs_mem_Icc
      have hsc_pos : 0 < s - c := sub_pos.mpr hs_gt
      have hws_le : ‖w s - w c‖ ≤ (‖w' c‖ + ε / 2) * (s - c) := by
        have htri : ‖w s - w c‖ ≤ ‖w s - w c - (s - c) • w' c‖ + ‖(s - c) • w' c‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (w s - w c - (s - c) • w' c) ((s - c) • w' c)
        rw [norm_smul, Real.norm_of_nonneg hsc_pos.le] at htri
        rw [Real.norm_of_nonneg hsc_pos.le] at hw_s
        linarith
      have hφs_ge : (φ' c - ε / 2) * (s - c) ≤ φ s - φ c := by
        rw [abs_of_pos hsc_pos] at hφ_s
        have hlo := (abs_le.mp hφ_s).1
        linarith
      have hs_in_S : s ∈ S := by
        refine ⟨hs_mem_Icc, ?_⟩
        have htri : ‖w s - w a‖ ≤ ‖w c - w a‖ + ‖w s - w c‖ := by
          simpa only [sub_add_sub_cancel'] using norm_add_le (w c - w a) (w s - w c)
        have hmul_le : (‖w' c‖ + ε / 2) * (s - c) ≤ (φ' c + ε / 2) * (s - c) :=
          mul_le_mul_of_nonneg_right (by linarith [hle c hc_mem.1]) hsc_pos.le
        linarith [hc_mem.2]
      exact (not_le_of_gt hs_gt) (le_csSup hS_bdd hs_in_S)
    rw [← hc_eq]
    exact hc_mem.2
  by_contra hgt
  push Not at hgt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp at hgt
  · set ε : ℝ := (‖w b - w a‖ - (φ b - φ a)) / (2 * (b - a))
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have hbd := hε_bound ε hε_pos
    have hmul : ε * (b - a) = (‖w b - w a‖ - (φ b - φ a)) / 2 := by
      dsimp only [ε]
      field_simp [(sub_pos.mpr hlt).ne']
    linarith

omit [DecidableEq n] [Nonempty n] in
private lemma tendsto_modal_zero_of_tendsto_norm {v : n → ℂ} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ n}
    (hx : Filter.Tendsto (fun t ↦ ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∑ i : n, v i * ((x t).ofLp i : ℂ))
      (nhdsWithin T (Set.Iio T)) (nhds 0) := by
  have hmul : Filter.Tendsto (fun t ↦ (∑ i : n, ‖v i‖) * ‖x t‖)
      (nhdsWithin T (Set.Iio T)) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := ∑ i : n, ‖v i‖)).mul hx
  refine squeeze_zero_norm (fun t ↦ ?_) hmul
  calc ‖∑ i : n, v i * ((x t).ofLp i : ℂ)‖
      ≤ ∑ i : n, ‖v i * ((x t).ofLp i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, ‖v i‖ * ‖x t‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x t) i) (norm_nonneg _)
    _ = (∑ i : n, ‖v i‖) * ‖x t‖ := (Finset.sum_mul _ _ _).symm

omit [Nonempty n] in
/-- **Necessity of `IsControllableClosedLHP`**: if for every bounded initial-state set `Ω` there
exists some horizon `T > 0` and feedback `U` solving the saturated prescribed-time stabilization
problem on `Ω`, then `(A, B)` is controllable and all eigenvalues of `A` lie in the closed
left-half plane. -/
theorem isControllableClosedLHP_of_semiGlobal_prescribedTime
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (h : ∀ Ω : Set (EuclideanSpace ℝ n), Bornology.IsBounded Ω →
      ∃ T > 0, ∃ U, SolvesPrescribedTimeProblem A B Ω T U) :
    IsControllableClosedLHP A B := by
  rw [isControllableClosedLHP_iff]
  constructor
  · rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv hAv hBv
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    let x₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
    obtain ⟨T, hT_pos, U, hsol⟩ := h {x₀} Bornology.isBounded_singleton
    obtain ⟨x, hx0, hx_traj⟩ := hsol.1 x₀
    let z : ℝ → ℂ := fun t ↦ ∑ i : n, v i * ((x t).ofLp i : ℂ)
    let w : ℝ → ℂ := fun t ↦ Complex.exp (-lam * (t : ℂ)) * z t
    have hw_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt w 0 (Set.Ico 0 T) t := by
      intro t ht
      have hmod := hasDerivWithinAt_modal_weighted hx_traj hAv ht
      have hzero :
          Complex.exp (-lam * (t : ℂ)) *
            ∑ k : m, ((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) k *
              ((stdSaturation (U t (x t))).ofLp k : ℂ) = 0 := by
        rw [hBv]
        simp
      rwa [hzero] at hmod
    have hw_const : ∀ t ∈ Set.Ico 0 T, w t = w 0 := fun t ht ↦
      (convex_Ico 0 T).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hw_deriv s hs).hasFDerivWithinAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hu : UniqueDiffWithinAt ℝ (Set.Ico 0 T) s := uniqueDiffOn_Ico 0 T s hs
          simpa using (hw_deriv s hs).hasFDerivWithinAt.fderivWithin hu)
        ht ⟨le_rfl, hT_pos⟩
    have hz0 : z 0 = v i₀ := by
      dsimp only [z]
      rw [hx0]
      dsimp only [x₀]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    have hw0 : w 0 = v i₀ := by simp [w, hz0]
    have hz_eq : ∀ t ∈ Set.Ico 0 T, z t = Complex.exp (lam * (t : ℂ)) * v i₀ := by
      intro t ht
      have hwt : Complex.exp (-lam * (t : ℂ)) * z t = v i₀ := by
        simpa only [w, hw0] using hw_const t ht
      calc z t = Complex.exp (lam * (t : ℂ)) * (Complex.exp (-lam * (t : ℂ)) * z t) := by
            rw [← mul_assoc, ← Complex.exp_add]
            have hadd : lam * (t : ℂ) + -lam * (t : ℂ) = 0 := by ring
            rw [hadd, Complex.exp_zero, one_mul]
        _ = Complex.exp (lam * (t : ℂ)) * v i₀ := by rw [hwt]
    have hx_lim : Filter.Tendsto (fun t ↦ ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds 0) :=
      hsol.2.1.2.2.2 x hx_traj hx0
    have hz_lim0 : Filter.Tendsto z (nhdsWithin T (Set.Iio T)) (nhds 0) :=
      tendsto_modal_zero_of_tendsto_norm hx_lim
    have hz_lim_exp : Filter.Tendsto z (nhdsWithin T (Set.Iio T))
        (nhds (Complex.exp (lam * (T : ℂ)) * v i₀)) := by
      have hcont : Continuous (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * v i₀) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          continuous_const
      have hlim := (hcont.tendsto T).mono_left (nhdsWithin_le_nhds (s := Set.Iio T))
      have hmem : Set.Ico 0 T ∈ nhdsWithin T (Set.Iio T) := by
        have hIoi : Set.Ioi (0 : ℝ) ∈ nhdsWithin T (Set.Iio T) :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hT_pos)
        exact Filter.mem_of_superset (Filter.inter_mem hIoi self_mem_nhdsWithin)
          fun s hs ↦ ⟨hs.1.le, hs.2⟩
      exact hlim.congr' (by filter_upwards [hmem] with t ht; exact (hz_eq t ht).symm)
    have heq0 : Complex.exp (lam * (T : ℂ)) * v i₀ = 0 :=
      tendsto_nhds_unique hz_lim_exp hz_lim0
    exact mul_ne_zero (Complex.exp_ne_zero _) hi₀ heq0
  · intro μ hμ
    by_contra hgt
    push Not at hgt
    have hspec : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) :=
      mem_eigenvalueMultiset_iff_mem_spectrum.mp hμ
    have hdet0 : (μ • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)).det = 0 := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hspec
      simpa [Algebra.algebraMap_eq_smul_one] using hspec
    have hdetT : (μ • (1 : Matrix n n ℂ) - Aᵀ.map (algebraMap ℝ ℂ)).det = 0 := by
      have htr : (μ • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ))ᵀ =
          μ • (1 : Matrix n n ℂ) - Aᵀ.map (algebraMap ℝ ℂ) := by
        simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.transpose_map]
      rw [← htr, Matrix.det_transpose, hdet0]
    obtain ⟨v, hv, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hAv : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul0
      exact hmul0.symm
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    set M : ℝ := ∑ k : m, ‖((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) k‖
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hvi₀_pos : 0 < ‖v i₀‖ := norm_pos_iff.mpr hi₀
    set c : ℝ := (M / μ.re + 1) / ‖v i₀‖
    have hc_pos : 0 < c := div_pos (by positivity) hvi₀_pos
    let x₀ : EuclideanSpace ℝ n := c • WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
    obtain ⟨T, hT_pos, U, hsol⟩ := h {x₀} Bornology.isBounded_singleton
    obtain ⟨x, hx0, hx_traj⟩ := hsol.1 x₀
    let z : ℝ → ℂ := fun t ↦ ∑ i : n, v i * ((x t).ofLp i : ℂ)
    let w : ℝ → ℂ := fun t ↦ Complex.exp (-μ * (t : ℂ)) * z t
    let w' : ℝ → ℂ := fun t ↦
      Complex.exp (-μ * (t : ℂ)) *
        ∑ k : m, ((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) k *
          ((stdSaturation (U t (x t))).ofLp k : ℂ)
    let φ : ℝ → ℝ := fun s ↦ -(M / μ.re) * Real.exp (-μ.re * s)
    let φ' : ℝ → ℝ := fun s ↦ M * Real.exp (-μ.re * s)
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ -μ.re * u) (-μ.re) s := by
        simpa using (hasDerivAt_id s).const_mul (-μ.re)
      have h1 : HasDerivAt φ (-(M / μ.re) * (Real.exp (-μ.re * s) * (-μ.re))) s :=
        (hlin.exp).const_mul (-(M / μ.re))
      refine h1.congr_deriv ?_
      dsimp only [φ']
      field_simp [hgt.ne']
    have hw'_le : ∀ t ∈ Set.Ico 0 T, ‖w' t‖ ≤ φ' t := by
      intro t _
      dsimp only [w', φ']
      rw [norm_mul, Complex.norm_exp]
      have hre : (-μ * (t : ℂ)).re = -μ.re * t := by simp
      rw [hre]
      have hsum_le :
          ‖∑ k : m, ((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) k *
              ((stdSaturation (U t (x t))).ofLp k : ℂ)‖ ≤ M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, stdSaturation_ofLp_apply]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (abs_scalarSat_le_one _) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have hw_bound : ∀ t ∈ Set.Ico 0 T, ‖w 0‖ ≤ ‖w t‖ + M / μ.re := by
      intro t ht
      have hsub_Icc : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hmv := norm_sub_le_sub_of_hasDerivWithinAt_le ht.1
        (fun s hs ↦ (hasDerivWithinAt_modal_weighted hx_traj hAv (hsub_Icc hs)).mono hsub_Icc)
        (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt)
        (fun s hs ↦ hw'_le s (hsub_Icc hs))
      have hφ_diff : φ t - φ 0 ≤ M / μ.re := by
        dsimp only [φ]
        rw [mul_zero, Real.exp_zero, mul_one]
        have hpos : 0 ≤ (M / μ.re) * Real.exp (-μ.re * t) :=
          mul_nonneg (div_nonneg hM_nn hgt.le) (Real.exp_pos _).le
        linarith
      have hrev : ‖w 0‖ - ‖w t‖ ≤ ‖w t - w 0‖ := by
        simpa only [norm_sub_rev] using norm_sub_norm_le (w 0) (w t)
      linarith
    have hx_lim : Filter.Tendsto (fun t ↦ ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds 0) :=
      hsol.2.1.2.2.2 x hx_traj hx0
    have hz_lim0 : Filter.Tendsto z (nhdsWithin T (Set.Iio T)) (nhds 0) :=
      tendsto_modal_zero_of_tendsto_norm hx_lim
    have hw_lim0 : Filter.Tendsto (fun t ↦ ‖w t‖ + M / μ.re)
        (nhdsWithin T (Set.Iio T)) (nhds (M / μ.re)) := by
      have hexp_lim : Filter.Tendsto (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ)))
          (nhdsWithin T (Set.Iio T)) (nhds (Complex.exp (-μ * (T : ℂ)))) :=
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).tendsto T).mono_left
          nhdsWithin_le_nhds
      have hw0_lim : Filter.Tendsto (fun t ↦ ‖w t‖) (nhdsWithin T (Set.Iio T)) (nhds 0) := by
        simpa [w] using (hexp_lim.mul hz_lim0).norm
      simpa using hw0_lim.add tendsto_const_nhds
    have hmem : Set.Ico 0 T ∈ nhdsWithin T (Set.Iio T) := by
      have hIoi : Set.Ioi (0 : ℝ) ∈ nhdsWithin T (Set.Iio T) :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hT_pos)
      exact Filter.mem_of_superset (Filter.inter_mem hIoi self_mem_nhdsWithin)
        fun s hs ↦ ⟨hs.1.le, hs.2⟩
    have hw0_le : ‖w 0‖ ≤ M / μ.re :=
      ge_of_tendsto hw_lim0 (by filter_upwards [hmem] with t ht; exact hw_bound t ht)
    have hz0 : z 0 = (c : ℂ) * v i₀ := by
      dsimp only [z]
      rw [hx0]
      dsimp only [x₀]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₀]
      · simp [mul_comm]
      · intro i _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro hmem'
        exact absurd (Finset.mem_univ i₀) hmem'
    have hw0_norm : ‖w 0‖ = M / μ.re + 1 := by
      simp only [w, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hz0, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      dsimp only [c]
      exact div_mul_cancel₀ _ hvi₀_pos.ne'
    linarith

/-- **Exact characterization of semi-global prescribed-time stabilizability**: a real linear system
`(A, B)` is semi-globally exact prescribed-time stabilizable under actuator saturation if and only
if `IsControllableClosedLHP A B` holds. -/
theorem semiGlobal_prescribedTime_iff_isControllableClosedLHP
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    (∀ Ω : Set (EuclideanSpace ℝ n), Bornology.IsBounded Ω →
      ∃ T₀ > 0, ∀ T > T₀, ∃ U, SolvesPrescribedTimeProblem A B Ω T U) ↔
    IsControllableClosedLHP A B := by
  constructor
  · intro h
    refine isControllableClosedLHP_of_semiGlobal_prescribedTime fun Ω hΩ ↦ ?_
    obtain ⟨T₀, hT₀, hT⟩ := h Ω hΩ
    obtain ⟨U, hU⟩ := hT (T₀ + 1) (by linarith)
    exact ⟨T₀ + 1, by linarith, U, hU⟩
  · intro hAB Ω hΩ
    exact semiGlobal_prescribedTime_stabilization hAB hΩ

end SemiGlobalCharacterization

/-! ### 4. Remark 2 Gain Truncation for `prescribedTimeGamma` -/

section RemarkTwoPrescribedTimeGamma

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- **Remark 2 for `prescribedTimeGamma`** (lines 581–596): for any closed-loop trajectory `x` on
`[0, T)` starting in `ellipsoid A B γ₀` under the Theorem 2 conditions,
(1) for every truncation time `T_c ∈ (0, T)`, freezing the schedule via
`truncatedGamma (prescribedTimeGamma T γ₀) T_c` extends `x` to a unique global trajectory `x_bar` on
`[0, ∞)` agreeing on `[0, T_c]`, decaying exponentially on `[T_c, ∞)`, converging to `0` at
`atTop`, and respecting the unit saturation bound globally; and
(2) for every `ε > 0`, there exists `T_c ∈ (0, T)` such that `‖x t‖ ≤ ε` for all `t ∈ [T_c, T)`. -/
theorem remark_two_prescribedTimeGamma {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ T η : ℝ} (hγ₀ : 0 < γ₀)
    (hT : (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
      (2 * (Fintype.card n : ℝ) * γ₀) < T)
    (hη : 0 ≤ η) {x : ℝ → EuclideanSpace ℝ n}
    (hx : IsTrajectoryOn
      (closedLoopField A B (saturatedFeedback A B (prescribedTimeGamma T γ₀) η)) T x)
    (hx0 : x 0 ∈ ellipsoid A B γ₀) :
    (∀ T_c ∈ Set.Ioo 0 T,
      ∃ x_bar : ℝ → EuclideanSpace ℝ n,
        (x_bar 0 = x 0 ∧
          ∀ t ∈ Set.Ici 0,
            HasDerivWithinAt x_bar
              (closedLoopField A B
                (saturatedFeedback A B (truncatedGamma (prescribedTimeGamma T γ₀) T_c) η)
                t (x_bar t))
              (Set.Ici 0) t) ∧
        (∀ y : ℝ → EuclideanSpace ℝ n, y 0 = x 0 →
          (∀ t ∈ Set.Ici 0,
            HasDerivWithinAt y
              (closedLoopField A B
                (saturatedFeedback A B (truncatedGamma (prescribedTimeGamma T γ₀) T_c) η)
                t (y t))
              (Set.Ici 0) t) →
          Set.EqOn y x_bar (Set.Ici 0)) ∧
        Set.EqOn x_bar x (Set.Icc 0 T_c) ∧
        (∀ t ≥ T_c,
          lyapV A B (fun _ ↦ prescribedTimeGamma T γ₀ T_c) t (x_bar t) ≤
            Real.exp (-(prescribedTimeGamma T γ₀ T_c) * (t - T_c)) *
              lyapV A B (prescribedTimeGamma T γ₀) T_c (x T_c) ∧
          ‖x_bar t‖ ≤
            Real.sqrt
                (4 / (2 * (Fintype.card n : ℝ) * prescribedTimeGamma T γ₀ T_c *
                  lambdaMin (nestedP A B (prescribedTimeGamma T γ₀ T_c)))) *
              Real.exp (-(prescribedTimeGamma T γ₀ T_c / 2) * (t - T_c))) ∧
        Filter.Tendsto (fun t ↦ ‖x_bar t‖) Filter.atTop (nhds 0) ∧
        (∀ t ≥ 0, ∀ i : m,
          |(stdSaturation
            (saturatedFeedback A B (truncatedGamma (prescribedTimeGamma T γ₀) T_c) η
              t (x_bar t))).ofLp i| ≤ 1)) ∧
    (∀ ε > 0, ∃ T_c ∈ Set.Ioo 0 T, ∀ t ∈ Set.Ico T_c T, ‖x t‖ ≤ ε) := by
  have hT_pos : 0 < T := prescribedTime_pos_of_gt hAB hγ₀ hT
  have hγ_cont : ContinuousOn (prescribedTimeGamma T γ₀) (Set.Ico 0 T) :=
    continuousOn_prescribedTimeGamma T γ₀
  have hγ_pos : ∀ t ∈ Set.Ico 0 T, 0 < prescribedTimeGamma T γ₀ t :=
    fun t ht ↦ prescribedTimeGamma_pos hT_pos hγ₀ ht.2
  constructor
  · intro T_c hTc
    have hV_Tc : lyapV A B (prescribedTimeGamma T γ₀) T_c (x T_c) ≤ 4 :=
      (lyapV_prescribedTimeGamma_sublevel_and_decay hAB hγ₀ hT hη hx hx0 T_c
        ⟨hTc.1.le, hTc.2⟩).1
    exact remark_two_truncated_gain hAB hT_pos hTc hγ_cont hγ_pos hη hx hV_Tc
  · intro ε hε
    have hsol := (theorem_two hAB hγ₀ Subset.rfl hT hη).1
    have hlim : Filter.Tendsto (fun t ↦ ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds 0) :=
      hsol.2.1.2.2.2 x hx hx0
    have hev := (eventually_nhdsWithin_iff.trans Metric.eventually_nhds_iff).mp
      (hlim.eventually (Iio_mem_nhds hε))
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set T_c : ℝ := max (T / 2) (T - δ / 2)
    have hTc_mem : T_c ∈ Set.Ioo 0 T :=
      ⟨lt_of_lt_of_le (half_pos hT_pos) (le_max_left _ _),
        max_lt (half_lt_self hT_pos) (by linarith)⟩
    refine ⟨T_c, hTc_mem, fun t ht ↦ ?_⟩
    have hdist : dist t T < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      have hge : T - δ / 2 ≤ t := (le_max_right (T / 2) (T - δ / 2)).trans ht.1
      linarith
    exact (hδ hdist ht.2).le

end RemarkTwoPrescribedTimeGamma

/-! ### 5. Section IV Sirisena Prescribed-Time Benchmark Claims -/

section SirisenaPrescribedTime

/-- **Section IV norm-ball ellipsoid characterization** (line 694): for the 4th-order Sirisena
system, `Metric.closedBall 0 D ⊆ ellipsoid sirisenaA sirisenaB γ₀` holds if and only if
`8 * γ₀ * lambdaMax (sirisenaP γ₀) * D ^ 2 ≤ 4`. -/
theorem sirisena_closedBall_subset_ellipsoid_iff {γ₀ D : ℝ} (hγ₀ : 0 < γ₀) (hD : 0 ≤ D) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) D ⊆ ellipsoid sirisenaA sirisenaB γ₀ ↔
      8 * γ₀ * lambdaMax (sirisenaP γ₀) * D ^ 2 ≤ 4 := by
  rw [closedBall_subset_ellipsoid_iff isControllableClosedLHP_sirisena hγ₀ hD,
    nestedP_sirisena_eq hγ₀, Fintype.card_fin]
  norm_num

/-- Reference boundary direction vector $[1, -1, 1, -1]^{\mathrm{T}} \in \mathbb{R}^4$ used in the
Section IV Sirisena initial condition. -/
def sirisenaBoundaryVec : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, -1, 1, -1]

/-- Definitional expansion of `sirisenaBoundaryVec`. -/
theorem sirisenaBoundaryVec_def :
    sirisenaBoundaryVec = WithLp.toLp 2 ![1, -1, 1, -1] := by
  rfl

/-- The reference boundary direction vector satisfies `‖sirisenaBoundaryVec‖ = 2`. -/
theorem norm_sirisenaBoundaryVec_eq_two : ‖sirisenaBoundaryVec‖ = 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, sirisenaBoundaryVec_def]
  norm_num

/-- Boundary initial state $x(0) = (D / 2) [1, -1, 1, -1]^{\mathrm{T}}$ of norm $D$ for the
Section IV Sirisena benchmark. -/
noncomputable def sirisenaInitialState (D : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (D / 2) • sirisenaBoundaryVec

/-- Definitional expansion of `sirisenaInitialState`. -/
theorem sirisenaInitialState_def :
    sirisenaInitialState = fun D ↦ (D / 2) • sirisenaBoundaryVec := by
  rfl

/-- Pointwise evaluation of `sirisenaInitialState`. -/
@[simp, grind =]
theorem sirisenaInitialState_apply (D : ℝ) :
    sirisenaInitialState D = (D / 2) • sirisenaBoundaryVec := by
  rfl

/-- For `D ≥ 0`, the Sirisena initial state has exact Euclidean norm `D`. -/
theorem norm_sirisenaInitialState {D : ℝ} (hD : 0 ≤ D) :
    ‖sirisenaInitialState D‖ = D := by
  rw [sirisenaInitialState_apply, norm_smul, Real.norm_of_nonneg (by linarith),
    norm_sirisenaBoundaryVec_eq_two]
  ring

/-- For `D ≥ 0`, `sirisenaInitialState D` lies in `Metric.closedBall 0 D`. -/
theorem sirisenaInitialState_mem_closedBall {D : ℝ} (hD : 0 ≤ D) :
    sirisenaInitialState D ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) D := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_sirisenaInitialState hD]

/-- **Section IV Sirisena prescribed-time solvability**: whenever `γ₀ > 0`, `D ≥ 0`,
`8 * γ₀ * lambdaMax (sirisenaP γ₀) * D ^ 2 ≤ 4`,
`T > (8 + nestedPDeltaC sirisenaA sirisenaB) / (8 * γ₀)`, and `η ≥ 0`, the reciprocal-schedule
saturated feedback solves the exact prescribed-time stabilization problem on
`Metric.closedBall 0 D` for the Sirisena system. -/
theorem sirisena_prescribedTime_solvable {γ₀ D T η : ℝ} (hγ₀ : 0 < γ₀) (hD : 0 ≤ D)
    (hball : 8 * γ₀ * lambdaMax (sirisenaP γ₀) * D ^ 2 ≤ 4)
    (hT : (8 + nestedPDeltaC sirisenaA sirisenaB) / (8 * γ₀) < T)
    (hη : 0 ≤ η) :
    SolvesPrescribedTimeProblem sirisenaA sirisenaB (Metric.closedBall 0 D) T
      (saturatedFeedback sirisenaA sirisenaB (prescribedTimeGamma T γ₀) η) := by
  have hΩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) D ⊆
      ellipsoid sirisenaA sirisenaB γ₀ :=
    (sirisena_closedBall_subset_ellipsoid_iff hγ₀ hD).mpr hball
  have hT' : (2 * (Fintype.card (Fin 4) : ℝ) + nestedPDeltaC sirisenaA sirisenaB) /
      (2 * (Fintype.card (Fin 4) : ℝ) * γ₀) < T := by
    rw [Fintype.card_fin]
    norm_num
    exact hT
  exact (theorem_two isControllableClosedLHP_sirisena hγ₀ hΩ hT' hη).1

end SirisenaPrescribedTime

end Papers.arxiv_2609_07281
