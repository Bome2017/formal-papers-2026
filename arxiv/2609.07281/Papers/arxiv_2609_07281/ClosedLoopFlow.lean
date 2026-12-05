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

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2609_07281.DerivativeBounds
public import Papers.arxiv_2609_07281.LyapunovFTS

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Saturated Closed-Loop Feedback, ODE Flow Existence/Uniqueness, and Loewner Monotonicity

This module establishes the closed-loop well-posedness and Loewner monotonicity infrastructure for
the nested parametric Lyapunov equation (PLE) saturated feedback law of Xie–Zhou (*Semi-Global
Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear Time-Varying Feedback*,
`arXiv:2609.07281v1`) under standard Lean axioms:

1. **Nested-PLE saturated feedback controller `saturatedFeedback`**:
   Defines $u(t, x) = -(1 / 2 + \eta) B^{\mathrm{T}} P(\gamma(t)) x$ and verifies equilibrium at
   the origin (`closedLoopField_saturatedFeedback_zero`).
2. **Joint continuity and uniform Lipschitz bounds on compact intervals**:
   Proves joint continuity (`continuousOn_uncurry_closedLoopField_saturatedFeedback`) and uniform
   global spatial Lipschitz continuity (`exists_lipschitz_closedLoopField_saturatedFeedback`) of
   `closedLoopField A B (saturatedFeedback A B γ η)` on `[a, b] × ℝⁿ` for any continuous positive
   schedule `γ`.
3. **Existence and uniqueness of classical closed-loop trajectories**:
   Glues compact-interval Picard–Lindelöf flows from `ODE.nonautFlow` to obtain unique classical
   trajectories on `[0, T)` (`existsUnique_trajectoryOn_Ico_of_continuousOn`,
   `exists_trajectoryOn_saturatedFeedback`, `eqOn_Ico_of_isTrajectoryOn`), uniqueness on compact
   subintervals (`eqOn_Icc_of_hasDerivWithinAt_saturatedFeedback`), and global forward trajectories
   on `[0, ∞)` (`exists_global_trajectory_saturatedFeedback`,
   `eqOn_Ici_of_hasDerivWithinAt_saturatedFeedback`).
4. **Loewner monotonicity of `nestedP`**:
   Uses positivity of `nestedPDeriv` and the mean-value monotonicity theorem to prove
   $P(\gamma_2) - P(\gamma_1) \succeq 0$ for $0 < \gamma_1 \le \gamma_2$
   (`posSemidef_nestedP_sub_of_le`) and the uniform lower Rayleigh bound
   `lambdaMin_nestedP_mul_norm_sq_le_of_le`.

## Main declarations

- `saturatedFeedback`, `saturatedFeedback_def`, `saturatedFeedback_apply`,
  `saturatedFeedback_zero`, `closedLoopField_saturatedFeedback_zero`.
- `continuousOn_uncurry_closedLoopField_saturatedFeedback`,
  `exists_lipschitz_closedLoopField_saturatedFeedback`.
- `eqOn_Icc_of_hasDerivWithinAt_saturatedFeedback`, `eqOn_Ico_of_isTrajectoryOn`,
  `existsUnique_trajectoryOn_Ico_of_continuousOn`, `exists_trajectoryOn_saturatedFeedback`,
  `eqOn_Ici_of_hasDerivWithinAt_saturatedFeedback`, `exists_global_trajectory_saturatedFeedback`.
- `quadForm_nestedP_mono`, `posSemidef_nestedP_sub_of_le`,
  `lambdaMin_nestedP_mul_norm_sq_le_of_le`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Feedback law `\eqref{defgamat}` (line 420): `saturatedFeedback`,
  `closedLoopField_saturatedFeedback_zero`.
- Closed-loop ODE existence and uniqueness on `[0, T)` and `[0, ∞)` (Section IV.A, Theorem 2 and
  Remark 2): `continuousOn_uncurry_closedLoopField_saturatedFeedback`,
  `exists_lipschitz_closedLoopField_saturatedFeedback`,
  `existsUnique_trajectoryOn_Ico_of_continuousOn`, `exists_trajectoryOn_saturatedFeedback`,
  `eqOn_Ico_of_isTrajectoryOn`, `eqOn_Icc_of_hasDerivWithinAt_saturatedFeedback`,
  `exists_global_trajectory_saturatedFeedback`.
- Monotonicity of $P(\gamma)$ in $\gamma > 0$ (Theorem 2 Lyapunov lower bound):
  `posSemidef_nestedP_sub_of_le`, `lambdaMin_nestedP_mul_norm_sq_le_of_le`.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2609_07281

/-! ### 1. Nested-PLE Saturated Feedback Controller -/

section SaturatedFeedback

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The unsaturated linear time-varying feedback gain
$u(t, x) = -(1 / 2 + \eta) B^{\mathrm{T}} P(\gamma(t)) x$ driven by the nested PLE solution
`nestedP A B (γ t)`. -/
noncomputable def saturatedFeedback (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ → ℝ) (η : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  -(1 / 2 + η) • WithLp.toLp 2 (Bᵀ *ᵥ (nestedP A B (γ t) *ᵥ x.ofLp))

/-- Definitional expansion of `saturatedFeedback`. -/
theorem saturatedFeedback_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ → ℝ) (η : ℝ) :
    saturatedFeedback A B γ η =
      fun t x ↦ -(1 / 2 + η) • WithLp.toLp 2 (Bᵀ *ᵥ (nestedP A B (γ t) *ᵥ x.ofLp)) := by
  rfl

/-- Pointwise evaluation of `saturatedFeedback`. -/
@[simp, grind =]
theorem saturatedFeedback_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ → ℝ) (η : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ n) :
    saturatedFeedback A B γ η t x =
      -(1 / 2 + η) • WithLp.toLp 2 (Bᵀ *ᵥ (nestedP A B (γ t) *ᵥ x.ofLp)) := by
  rfl

/-- The feedback law vanishes at the origin `x = 0`. -/
@[grind =]
theorem saturatedFeedback_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ → ℝ) (η t : ℝ) :
    saturatedFeedback A B γ η t 0 = 0 := by
  simp [saturatedFeedback_apply]

/-- The origin `x = 0` is an equilibrium of the saturated closed-loop vector field
`closedLoopField A B (saturatedFeedback A B γ η)`. -/
theorem closedLoopField_saturatedFeedback_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ → ℝ)
    (η t : ℝ) :
    closedLoopField A B (saturatedFeedback A B γ η) t 0 = 0 := by
  simp [closedLoopField_apply, stdSaturation_zero]

end SaturatedFeedback

/-! ### 2. Continuity and Uniform Lipschitz Bounds on Compact Intervals -/

section ContinuityAndLipschitz

/-- The Euclidean norm on `EuclideanSpace ℝ p` is bounded above by the $\ell^1$ sum of coordinate
absolute values. -/
private lemma norm_euclidean_le_sum_abs {p : Type*} [Fintype p] (w : EuclideanSpace ℝ p) :
    ‖w‖ ≤ ∑ i : p, |w.ofLp i| := by
  have hsum_nn : 0 ≤ ∑ i : p, |w.ofLp i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (sq_le_sq₀ (norm_nonneg w) hsum_nn).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : p, ‖w.ofLp i‖ ^ 2
      = ∑ i : p, |w.ofLp i| * |w.ofLp i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq]
    _ ≤ ∑ i : p, |w.ofLp i| * (∑ j : p, |w.ofLp j|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (w.ofLp j)) (Finset.mem_univ i)
    _ = (∑ i : p, |w.ofLp i|) ^ 2 := by
        rw [← Finset.sum_mul, sq]

/-- Elementary $\ell^1$-matrix-entry operator norm bound on `EuclideanSpace`. -/
private lemma norm_toLp_mulVec_le {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (v : EuclideanSpace ℝ q) :
    ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ (∑ i : p, ∑ j : q, |M i j|) * ‖v‖ := by
  calc ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖
      ≤ ∑ i : p, |(M *ᵥ v.ofLp) i| := norm_euclidean_le_sum_abs _
    _ ≤ ∑ i : p, ∑ j : q, |M i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc |(M *ᵥ v.ofLp) i|
            = |∑ j : q, M i j * v.ofLp j| := rfl
          _ ≤ ∑ j : q, |M i j * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : q, |M i j| * ‖v‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    _ = (∑ i : p, ∑ j : q, |M i j|) * ‖v‖ := by
        simp_rw [← Finset.sum_mul]

/-- Continuity of a finite sum of real-valued continuous functions. -/
private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity on a set of a finite sum of real-valued functions. -/
private lemma continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    {S : Set α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint continuity of matrix-vector multiplication on `Matrix p q ℝ × (q → ℝ)`. -/
private lemma continuous_matrix_mulVec {p q : Type*} [Fintype q] :
    Continuous (fun pair : Matrix p q ℝ × (q → ℝ) ↦ pair.1 *ᵥ pair.2) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun pair : Matrix p q ℝ × (q → ℝ) ↦ ∑ j : q, pair.1 i j * pair.2 j)
  refine continuous_finset_sum_real Finset.univ fun j _ ↦ ?_
  have h1 : Continuous (fun pair : Matrix p q ℝ × (q → ℝ) ↦ pair.1 i j) := by
    have hrow : Continuous (fun M : Matrix p q ℝ ↦ M i) := continuous_apply i
    exact (continuous_apply j).comp (hrow.comp continuous_fst)
  have h2 : Continuous (fun pair : Matrix p q ℝ × (q → ℝ) ↦ pair.2 j) :=
    (continuous_apply j).comp continuous_snd
  exact h1.mul h2

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- Joint continuity of the saturated closed-loop vector field
`closedLoopField A B (saturatedFeedback A B γ η)` on `[a, b] × ℝⁿ` whenever `γ` is continuous
and strictly positive on `[a, b]`. -/
theorem continuousOn_uncurry_closedLoopField_saturatedFeedback
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ → ℝ} {η a b : ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_pos : ∀ t ∈ Set.Icc a b, 0 < γ t) :
    ContinuousOn
      (Function.uncurry (closedLoopField A B (saturatedFeedback A B γ η)))
      (Set.Icc a b ×ˢ Set.univ) := by
  have hP_cont : ContinuousOn (fun t ↦ nestedP A B (γ t)) (Set.Icc a b) :=
    (continuousOn_nestedP hAB).comp hγ_cont fun t ht ↦ hγ_pos t ht
  have hP_fst :
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ nestedP A B (γ p.1))
        (Set.Icc a b ×ˢ Set.univ) :=
    hP_cont.comp continuous_fst.continuousOn fun p hp ↦ hp.1
  have hofLp :
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ p.2.ofLp)
        (Set.Icc a b ×ˢ Set.univ) :=
    ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).comp continuous_snd).continuousOn
  have hAx :
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ WithLp.toLp 2 (A *ᵥ p.2.ofLp))
        (Set.Icc a b ×ˢ Set.univ) := by
    have hmul : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ A *ᵥ p.2.ofLp)
        (Set.Icc a b ×ˢ Set.univ) :=
      continuous_matrix_mulVec.comp_continuousOn (continuousOn_const.prodMk hofLp)
    exact (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).comp_continuousOn hmul
  have hPx :
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ nestedP A B (γ p.1) *ᵥ p.2.ofLp)
        (Set.Icc a b ×ˢ Set.univ) :=
    continuous_matrix_mulVec.comp_continuousOn (hP_fst.prodMk hofLp)
  have hU :
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ n ↦ saturatedFeedback A B γ η p.1 p.2)
        (Set.Icc a b ×ˢ Set.univ) := by
    have hBT : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ n ↦ Bᵀ *ᵥ (nestedP A B (γ p.1) *ᵥ p.2.ofLp))
        (Set.Icc a b ×ˢ Set.univ) :=
      continuous_matrix_mulVec.comp_continuousOn (continuousOn_const.prodMk hPx)
    have htoLp : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ n ↦
          WithLp.toLp 2 (Bᵀ *ᵥ (nestedP A B (γ p.1) *ᵥ p.2.ofLp)))
        (Set.Icc a b ×ˢ Set.univ) :=
      (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).comp_continuousOn hBT
    simp_rw [saturatedFeedback_apply]
    exact (continuousOn_const (c := -(1 / 2 + η))).smul htoLp
  have hsat :
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ n ↦ (stdSaturation (saturatedFeedback A B γ η p.1 p.2)).ofLp)
        (Set.Icc a b ×ˢ Set.univ) :=
    ((PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ)).comp
      lipschitzWith_one_stdSaturation.continuous).comp_continuousOn hU
  have hBu :
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ n ↦
          WithLp.toLp 2 (B *ᵥ (stdSaturation (saturatedFeedback A B γ η p.1 p.2)).ofLp))
        (Set.Icc a b ×ˢ Set.univ) :=
    (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).comp_continuousOn
      (continuous_matrix_mulVec.comp_continuousOn (continuousOn_const.prodMk hsat))
  exact hAx.add hBu

/-- Uniform global spatial Lipschitz bound for the saturated closed-loop vector field
`closedLoopField A B (saturatedFeedback A B γ η)` on `[a, b]` whenever `γ` is continuous and
strictly positive on `[a, b]`. -/
theorem exists_lipschitz_closedLoopField_saturatedFeedback
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ → ℝ} {η a b : ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_pos : ∀ t ∈ Set.Icc a b, 0 < γ t) :
    ∃ K : ℝ, ∀ t ∈ Set.Icc a b, ∀ x y : EuclideanSpace ℝ n,
      ‖closedLoopField A B (saturatedFeedback A B γ η) t x -
        closedLoopField A B (saturatedFeedback A B γ η) t y‖ ≤ K * ‖x - y‖ := by
  have hP_cont : ContinuousOn (fun t ↦ nestedP A B (γ t)) (Set.Icc a b) :=
    (continuousOn_nestedP hAB).comp hγ_cont fun t ht ↦ hγ_pos t ht
  have hl1_cont :
      ContinuousOn (fun t ↦ ∑ i : n, ∑ j : n, |nestedP A B (γ t) i j|) (Set.Icc a b) := by
    refine continuousOn_finset_sum_real Finset.univ fun i _ ↦
      continuousOn_finset_sum_real Finset.univ fun j _ ↦ ?_
    have hij : ContinuousOn (fun t ↦ nestedP A B (γ t) i j) (Set.Icc a b) := by
      have hrow : Continuous (fun M : Matrix n n ℝ ↦ M i) := continuous_apply i
      exact ((continuous_apply j).comp hrow).comp_continuousOn hP_cont
    exact continuous_abs.comp_continuousOn hij
  obtain ⟨C_P, hC_P⟩ := isCompact_Icc.exists_bound_of_continuousOn hl1_cont
  set C_A : ℝ := ∑ i : n, ∑ j : n, |A i j|
  set C_B : ℝ := ∑ i : n, ∑ j : m, |B i j|
  set C_BT : ℝ := ∑ i : m, ∑ j : n, |Bᵀ i j|
  have hCB_nn : 0 ≤ C_B :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCBT_nn : 0 ≤ C_BT :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C_A + C_B * (|-(1 / 2 + η)| * (C_BT * max C_P 0)), fun t ht x y ↦ ?_⟩
  have hsumP_le : ∑ i : n, ∑ j : n, |nestedP A B (γ t) i j| ≤ max C_P 0 := by
    have hnn : 0 ≤ ∑ i : n, ∑ j : n, |nestedP A B (γ t) i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hb : ∑ i : n, ∑ j : n, |nestedP A B (γ t) i j| ≤ C_P := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hC_P t ht
    exact hb.trans (le_max_left _ _)
  have hdiff :
      closedLoopField A B (saturatedFeedback A B γ η) t x -
        closedLoopField A B (saturatedFeedback A B γ η) t y =
      WithLp.toLp 2 (A *ᵥ (x - y).ofLp) +
        WithLp.toLp 2
          (B *ᵥ
            (stdSaturation (saturatedFeedback A B γ η t x) -
              stdSaturation (saturatedFeedback A B γ η t y)).ofLp) := by
    ext i
    simp [closedLoopField_apply, Matrix.mulVec_sub]
    ring
  have hA_bound : ‖WithLp.toLp 2 (A *ᵥ (x - y).ofLp)‖ ≤ C_A * ‖x - y‖ :=
    norm_toLp_mulVec_le A (x - y)
  have hU_diff :
      saturatedFeedback A B γ η t x - saturatedFeedback A B γ η t y =
      -(1 / 2 + η) • WithLp.toLp 2 (Bᵀ *ᵥ (nestedP A B (γ t) *ᵥ (x - y).ofLp)) := by
    ext i
    simp [saturatedFeedback_apply, Matrix.mulVec_sub]
    ring
  have hU_bound :
      ‖saturatedFeedback A B γ η t x - saturatedFeedback A B γ η t y‖ ≤
        (|-(1 / 2 + η)| * (C_BT * max C_P 0)) * ‖x - y‖ := by
    rw [hU_diff, norm_smul, Real.norm_eq_abs]
    have hBT_step :
        ‖WithLp.toLp 2 (Bᵀ *ᵥ (nestedP A B (γ t) *ᵥ (x - y).ofLp))‖ ≤
          C_BT * ‖WithLp.toLp 2 (nestedP A B (γ t) *ᵥ (x - y).ofLp)‖ :=
      norm_toLp_mulVec_le Bᵀ (WithLp.toLp 2 (nestedP A B (γ t) *ᵥ (x - y).ofLp))
    have hP_step :
        ‖WithLp.toLp 2 (nestedP A B (γ t) *ᵥ (x - y).ofLp)‖ ≤ max C_P 0 * ‖x - y‖ :=
      (norm_toLp_mulVec_le (nestedP A B (γ t)) (x - y)).trans
        (mul_le_mul_of_nonneg_right hsumP_le (norm_nonneg _))
    calc |-(1 / 2 + η)| * ‖WithLp.toLp 2 (Bᵀ *ᵥ (nestedP A B (γ t) *ᵥ (x - y).ofLp))‖
        ≤ |-(1 / 2 + η)| * (C_BT * (max C_P 0 * ‖x - y‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact hBT_step.trans (mul_le_mul_of_nonneg_left hP_step hCBT_nn)
      _ = (|-(1 / 2 + η)| * (C_BT * max C_P 0)) * ‖x - y‖ := by ring
  have hsat_bound :
      ‖stdSaturation (saturatedFeedback A B γ η t x) -
        stdSaturation (saturatedFeedback A B γ η t y)‖ ≤
        (|-(1 / 2 + η)| * (C_BT * max C_P 0)) * ‖x - y‖ := by
    have hlip :=
      lipschitzWith_one_stdSaturation.dist_le_mul
        (saturatedFeedback A B γ η t x) (saturatedFeedback A B γ η t y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
    exact hlip.trans hU_bound
  have hB_bound :
      ‖WithLp.toLp 2
        (B *ᵥ
          (stdSaturation (saturatedFeedback A B γ η t x) -
            stdSaturation (saturatedFeedback A B γ η t y)).ofLp)‖ ≤
      C_B * ((|-(1 / 2 + η)| * (C_BT * max C_P 0)) * ‖x - y‖) :=
    (norm_toLp_mulVec_le B _).trans (mul_le_mul_of_nonneg_left hsat_bound hCB_nn)
  rw [hdiff]
  calc ‖WithLp.toLp 2 (A *ᵥ (x - y).ofLp) +
          WithLp.toLp 2
            (B *ᵥ
              (stdSaturation (saturatedFeedback A B γ η t x) -
                stdSaturation (saturatedFeedback A B γ η t y)).ofLp)‖
      ≤ ‖WithLp.toLp 2 (A *ᵥ (x - y).ofLp)‖ +
          ‖WithLp.toLp 2
            (B *ᵥ
              (stdSaturation (saturatedFeedback A B γ η t x) -
                stdSaturation (saturatedFeedback A B γ η t y)).ofLp)‖ := norm_add_le _ _
    _ ≤ C_A * ‖x - y‖ + C_B * ((|-(1 / 2 + η)| * (C_BT * max C_P 0)) * ‖x - y‖) :=
        add_le_add hA_bound hB_bound
    _ = (C_A + C_B * (|-(1 / 2 + η)| * (C_BT * max C_P 0))) * ‖x - y‖ := by ring

end ContinuityAndLipschitz

/-! ### 3. Existence and Uniqueness of Classical Closed-Loop Trajectories -/

section TrajectoryExistenceUniqueness

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- **Uniqueness on `[0, τ]`**: any two classical solutions of the saturated closed-loop ODE on
`[0, τ]` with the same initial state at `t = 0` coincide throughout `[0, τ]`. -/
theorem eqOn_Icc_of_hasDerivWithinAt_saturatedFeedback
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ → ℝ} {η τ : ℝ} (hτ : 0 ≤ τ)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 τ))
    (hγ_pos : ∀ t ∈ Set.Icc 0 τ, 0 < γ t)
    {x y : ℝ → EuclideanSpace ℝ n}
    (hx_deriv : ∀ t ∈ Set.Icc 0 τ,
      HasDerivWithinAt x (closedLoopField A B (saturatedFeedback A B γ η) t (x t))
        (Set.Icc 0 τ) t)
    (hy_deriv : ∀ t ∈ Set.Icc 0 τ,
      HasDerivWithinAt y (closedLoopField A B (saturatedFeedback A B γ η) t (y t))
        (Set.Icc 0 τ) t)
    (hxy0 : x 0 = y 0) :
    Set.EqOn x y (Set.Icc 0 τ) := by
  set F := closedLoopField A B (saturatedFeedback A B γ η)
  have hF_cont := continuousOn_uncurry_closedLoopField_saturatedFeedback hAB (η := η) hγ_cont hγ_pos
  obtain ⟨K, hF_lip⟩ :=
    exists_lipschitz_closedLoopField_saturatedFeedback hAB (η := η) hγ_cont hγ_pos
  have h0 : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, hτ⟩
  have hx_eq := ODE.eq_nonautFlow_of_hasDerivWithinAt h0 hF_cont hF_lip
    (fun t ht ↦ (hx_deriv t ht).continuousWithinAt) rfl hx_deriv
  have hy_eq := ODE.eq_nonautFlow_of_hasDerivWithinAt h0 hF_cont hF_lip
    (fun t ht ↦ (hy_deriv t ht).continuousWithinAt) hxy0.symm hy_deriv
  intro t ht
  rw [hx_eq ht, hy_eq ht]

/-- **Uniqueness on `[0, T)`**: any two closed-loop trajectories on `[0, T)` with the same initial
state at `t = 0` agree on all of `[0, T)`. -/
theorem eqOn_Ico_of_isTrajectoryOn
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ → ℝ} {η T : ℝ}
    (hγ_cont : ContinuousOn γ (Set.Ico 0 T))
    (hγ_pos : ∀ t ∈ Set.Ico 0 T, 0 < γ t)
    {x y : ℝ → EuclideanSpace ℝ n}
    (hx : IsTrajectoryOn (closedLoopField A B (saturatedFeedback A B γ η)) T x)
    (hy : IsTrajectoryOn (closedLoopField A B (saturatedFeedback A B γ η)) T y)
    (hxy0 : x 0 = y 0) :
    Set.EqOn x y (Set.Ico 0 T) := by
  intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  exact eqOn_Icc_of_hasDerivWithinAt_saturatedFeedback hAB ht.1
    (hγ_cont.mono hsub) (fun s hs ↦ hγ_pos s (hsub hs))
    (fun s hs ↦ (hx s (hsub hs)).mono hsub)
    (fun s hs ↦ (hy s (hsub hs)).mono hsub) hxy0 ⟨ht.1, le_rfl⟩

/-- Consistency of compact-interval `ODE.nonautFlow` segments on nested intervals `[0, b₁]` and
`[0, b₂]` inside a domain where `γ` is continuous and positive. -/
private lemma nonautFlow_saturatedFeedback_eq_of_le
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ → ℝ} {η b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₁₂ : b₁ ≤ b₂)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 b₂))
    (hγ_pos : ∀ t ∈ Set.Icc 0 b₂, 0 < γ t)
    (x₀ : EuclideanSpace ℝ n) {s : ℝ} (hs : s ∈ Set.Icc 0 b₁) :
    ODE.nonautFlow (closedLoopField A B (saturatedFeedback A B γ η)) 0 b₂ 0 x₀ s =
      ODE.nonautFlow (closedLoopField A B (saturatedFeedback A B γ η)) 0 b₁ 0 x₀ s := by
  set F := closedLoopField A B (saturatedFeedback A B γ η)
  have hsub : Set.Icc 0 b₁ ⊆ Set.Icc 0 b₂ := Set.Icc_subset_Icc_right hb₁₂
  have hF_cont₂ :=
    continuousOn_uncurry_closedLoopField_saturatedFeedback hAB (η := η) hγ_cont hγ_pos
  obtain ⟨K₂, hF_lip₂⟩ :=
    exists_lipschitz_closedLoopField_saturatedFeedback hAB (η := η) hγ_cont hγ_pos
  have hF_cont₁ :=
    continuousOn_uncurry_closedLoopField_saturatedFeedback hAB (η := η)
      (hγ_cont.mono hsub) (fun t ht ↦ hγ_pos t (hsub ht))
  obtain ⟨K₁, hF_lip₁⟩ :=
    exists_lipschitz_closedLoopField_saturatedFeedback hAB (η := η)
      (hγ_cont.mono hsub) (fun t ht ↦ hγ_pos t (hsub ht))
  have h0₂ : (0 : ℝ) ∈ Set.Icc 0 b₂ := ⟨le_rfl, hb₁.trans hb₁₂⟩
  have h0₁ : (0 : ℝ) ∈ Set.Icc 0 b₁ := ⟨le_rfl, hb₁⟩
  have hderiv₂ : ∀ t ∈ Set.Icc 0 b₁,
      HasDerivWithinAt (ODE.nonautFlow F 0 b₂ 0 x₀) (F t (ODE.nonautFlow F 0 b₂ 0 x₀ t))
        (Set.Icc 0 b₁) t := fun t ht ↦
    (ODE.hasDerivWithinAt_nonautFlow h0₂ hF_cont₂ hF_lip₂ x₀ (hsub ht)).mono hsub
  have heq := ODE.eq_nonautFlow_of_hasDerivWithinAt h0₁ hF_cont₁ hF_lip₁
    ((ODE.continuousOn_nonautFlow h0₂ hF_cont₂ hF_lip₂ x₀).mono hsub)
    (ODE.nonautFlow_init F h0₂ x₀) hderiv₂
  exact heq hs

/-- **Existence and uniqueness of classical closed-loop trajectories on `[0, T)`**: for every
continuous positive gain schedule `γ` on `[0, T)` with `0 < T` and every initial state `x₀`, there
is a unique function `x : ℝ → EuclideanSpace ℝ n` vanishing outside `[0, T)` with `x 0 = x₀` that
solves $\dot{x} = A x + B \sigma(u(t, x))$ on `[0, T)`. -/
theorem existsUnique_trajectoryOn_Ico_of_continuousOn
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ → ℝ} {η T : ℝ} (hT : 0 < T)
    (hγ_cont : ContinuousOn γ (Set.Ico 0 T))
    (hγ_pos : ∀ t ∈ Set.Ico 0 T, 0 < γ t)
    (x₀ : EuclideanSpace ℝ n) :
    ∃! x : ℝ → EuclideanSpace ℝ n,
      (∀ t ∉ Set.Ico 0 T, x t = 0) ∧ x 0 = x₀ ∧
        IsTrajectoryOn (closedLoopField A B (saturatedFeedback A B γ η)) T x := by
  classical
  set F := closedLoopField A B (saturatedFeedback A B γ η)
  let x : ℝ → EuclideanSpace ℝ n :=
    fun t ↦ if t ∈ Set.Ico 0 T then ODE.nonautFlow F 0 ((t + T) / 2) 0 x₀ t else 0
  have hx_out : ∀ t ∉ Set.Ico 0 T, x t = 0 := fun t ht ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h ht
  have hx_init : x 0 = x₀ := by
    have h0T : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
    have h0mid : (0 : ℝ) ∈ Set.Icc 0 ((0 + T) / 2) := ⟨le_rfl, by linarith⟩
    have hx0 : x 0 = ODE.nonautFlow F 0 ((0 + T) / 2) 0 x₀ 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd h0T h
    rw [hx0]
    exact ODE.nonautFlow_init F h0mid x₀
  have hx_eq_on_Icc : ∀ {b : ℝ}, 0 ≤ b → b < T →
      Set.EqOn x (ODE.nonautFlow F 0 b 0 x₀) (Set.Icc 0 b) := by
    intro b hb hbT s hs
    have hsT : s ∈ Set.Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 hbT⟩
    have hxs : x s = ODE.nonautFlow F 0 ((s + T) / 2) 0 x₀ s :=
      ite_eq_left_iff.mpr fun h ↦ absurd hsT h
    rw [hxs]
    set b' : ℝ := (s + T) / 2
    set M : ℝ := max b b'
    have hb'_ge_s : s ≤ b' := by dsimp only [b']; linarith [hsT.2]
    have hb'_nn : 0 ≤ b' := hs.1.trans hb'_ge_s
    have hb'_lt : b' < T := by dsimp only [b']; linarith [hsT.2]
    have hM_lt : M < T := max_lt hbT hb'_lt
    have hM_sub : Set.Icc 0 M ⊆ Set.Ico 0 T := fun r hr ↦ ⟨hr.1, lt_of_le_of_lt hr.2 hM_lt⟩
    have h1 := nonautFlow_saturatedFeedback_eq_of_le hAB (η := η) hb'_nn (le_max_right b b')
      (hγ_cont.mono hM_sub) (fun r hr ↦ hγ_pos r (hM_sub hr)) x₀ ⟨hs.1, hb'_ge_s⟩
    have h2 := nonautFlow_saturatedFeedback_eq_of_le hAB (η := η) hb (le_max_left b b')
      (hγ_cont.mono hM_sub) (fun r hr ↦ hγ_pos r (hM_sub hr)) x₀ hs
    exact h1.symm.trans h2
  have hx_traj : IsTrajectoryOn F T x := by
    intro τ hτ
    set b : ℝ := (τ + T) / 2
    have hτb : τ < b := by dsimp only [b]; linarith [hτ.2]
    have hb_nn : 0 ≤ b := hτ.1.trans hτb.le
    have hbT : b < T := by dsimp only [b]; linarith [hτ.2]
    have hsub : Set.Icc 0 b ⊆ Set.Ico 0 T := fun r hr ↦ ⟨hr.1, lt_of_le_of_lt hr.2 hbT⟩
    have hF_cont :=
      continuousOn_uncurry_closedLoopField_saturatedFeedback hAB (η := η)
        (hγ_cont.mono hsub) (fun r hr ↦ hγ_pos r (hsub hr))
    obtain ⟨K, hF_lip⟩ :=
      exists_lipschitz_closedLoopField_saturatedFeedback hAB (η := η)
        (hγ_cont.mono hsub) (fun r hr ↦ hγ_pos r (hsub hr))
    have h0b : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb_nn⟩
    have hτ_Icc : τ ∈ Set.Icc 0 b := ⟨hτ.1, hτb.le⟩
    have hderiv_flow :
        HasDerivWithinAt (ODE.nonautFlow F 0 b 0 x₀)
          (F τ (ODE.nonautFlow F 0 b 0 x₀ τ)) (Set.Icc 0 b) τ :=
      ODE.hasDerivWithinAt_nonautFlow h0b hF_cont hF_lip x₀ hτ_Icc
    have heq := hx_eq_on_Icc hb_nn hbT
    have hderiv_Icc : HasDerivWithinAt x (F τ (x τ)) (Set.Icc 0 b) τ := by
      rw [heq hτ_Icc]
      exact hderiv_flow.congr heq (heq hτ_Icc)
    have hmem : Set.Icc 0 b ∈ 𝓝[Set.Ico 0 T] τ := by
      have hIio : Set.Iio b ∈ 𝓝[Set.Ico 0 T] τ :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hτb)
      exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hIio)
        fun r hr ↦ ⟨hr.1.1, hr.2.le⟩
    exact hderiv_Icc.mono_of_mem_nhdsWithin hmem
  refine ⟨x, ⟨hx_out, hx_init, hx_traj⟩, fun y ⟨hy_out, hy_init, hy_traj⟩ ↦ ?_⟩
  funext t
  by_cases ht : t ∈ Set.Ico 0 T
  · exact eqOn_Ico_of_isTrajectoryOn hAB hγ_cont hγ_pos hy_traj hx_traj (hy_init.trans hx_init.symm)
      ht
  · rw [hy_out t ht, hx_out t ht]

/-- Existence of a classical closed-loop trajectory on `[0, T)` from any initial state `x₀`. -/
theorem exists_trajectoryOn_saturatedFeedback
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ → ℝ} {η T : ℝ} (hT : 0 < T)
    (hγ_cont : ContinuousOn γ (Set.Ico 0 T))
    (hγ_pos : ∀ t ∈ Set.Ico 0 T, 0 < γ t)
    (x₀ : EuclideanSpace ℝ n) :
    ∃ x : ℝ → EuclideanSpace ℝ n,
      x 0 = x₀ ∧ IsTrajectoryOn (closedLoopField A B (saturatedFeedback A B γ η)) T x := by
  obtain ⟨x, ⟨_, hinit, htraj⟩, _⟩ :=
    existsUnique_trajectoryOn_Ico_of_continuousOn hAB hT hγ_cont hγ_pos x₀
  exact ⟨x, hinit, htraj⟩

/-- **Uniqueness on `[0, ∞)`**: any two classical solutions of the saturated closed-loop ODE on
`[0, ∞)` with the same initial state at `t = 0` agree on all of `[0, ∞)`. -/
theorem eqOn_Ici_of_hasDerivWithinAt_saturatedFeedback
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ → ℝ} {η : ℝ}
    (hγ_cont : ContinuousOn γ (Set.Ici 0))
    (hγ_pos : ∀ t ∈ Set.Ici 0, 0 < γ t)
    {x y : ℝ → EuclideanSpace ℝ n}
    (hx_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (closedLoopField A B (saturatedFeedback A B γ η) t (x t))
        (Set.Ici 0) t)
    (hy_deriv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt y (closedLoopField A B (saturatedFeedback A B γ η) t (y t))
        (Set.Ici 0) t)
    (hxy0 : x 0 = y 0) :
    Set.EqOn x y (Set.Ici 0) := by
  intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Ici 0 := fun s hs ↦ hs.1
  exact eqOn_Icc_of_hasDerivWithinAt_saturatedFeedback hAB ht
    (hγ_cont.mono hsub) (fun s hs ↦ hγ_pos s (hsub hs))
    (fun s hs ↦ (hx_deriv s (hsub hs)).mono hsub)
    (fun s hs ↦ (hy_deriv s (hsub hs)).mono hsub) hxy0 ⟨ht, le_rfl⟩

/-- **Global forward trajectory existence on `[0, ∞)`**: for every continuous positive schedule `γ`
on `[0, ∞)` and every initial state `x₀`, the saturated closed-loop ODE admits a classical forward
solution on `[0, ∞)`. -/
theorem exists_global_trajectory_saturatedFeedback
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ → ℝ} {η : ℝ}
    (hγ_cont : ContinuousOn γ (Set.Ici 0))
    (hγ_pos : ∀ t ∈ Set.Ici 0, 0 < γ t)
    (x₀ : EuclideanSpace ℝ n) :
    ∃ x : ℝ → EuclideanSpace ℝ n,
      x 0 = x₀ ∧ ∀ t ∈ Set.Ici 0,
        HasDerivWithinAt x (closedLoopField A B (saturatedFeedback A B γ η) t (x t))
          (Set.Ici 0) t := by
  set F := closedLoopField A B (saturatedFeedback A B γ η)
  let x : ℝ → EuclideanSpace ℝ n :=
    fun t ↦ ODE.nonautFlow F 0 (max t 0 + 1) 0 x₀ t
  have hx_init : x 0 = x₀ := by
    have h01 : (0 : ℝ) ∈ Set.Icc 0 (max (0 : ℝ) 0 + 1) := by norm_num
    exact ODE.nonautFlow_init F h01 x₀
  have hx_eq_on_Icc : ∀ {b : ℝ}, 0 ≤ b →
      Set.EqOn x (ODE.nonautFlow F 0 b 0 x₀) (Set.Icc 0 b) := by
    intro b hb s hs
    set b' : ℝ := max s 0 + 1
    set M : ℝ := max b b'
    have hb'_ge_s : s ≤ b' := by
      dsimp only [b']
      linarith [le_max_left s 0]
    have hb'_nn : 0 ≤ b' := hs.1.trans hb'_ge_s
    have hM_sub : Set.Icc 0 M ⊆ Set.Ici 0 := fun r hr ↦ hr.1
    have h1 := nonautFlow_saturatedFeedback_eq_of_le hAB (η := η) hb'_nn (le_max_right b b')
      (hγ_cont.mono hM_sub) (fun r hr ↦ hγ_pos r (hM_sub hr)) x₀ ⟨hs.1, hb'_ge_s⟩
    have h2 := nonautFlow_saturatedFeedback_eq_of_le hAB (η := η) hb (le_max_left b b')
      (hγ_cont.mono hM_sub) (fun r hr ↦ hγ_pos r (hM_sub hr)) x₀ hs
    exact h1.symm.trans h2
  refine ⟨x, hx_init, fun τ hτ ↦ ?_⟩
  set b : ℝ := τ + 1
  have hτb : τ < b := by dsimp only [b]; linarith
  have hb_nn : 0 ≤ b := hτ.trans hτb.le
  have hsub : Set.Icc 0 b ⊆ Set.Ici 0 := fun r hr ↦ hr.1
  have hF_cont :=
    continuousOn_uncurry_closedLoopField_saturatedFeedback hAB (η := η)
      (hγ_cont.mono hsub) (fun r hr ↦ hγ_pos r (hsub hr))
  obtain ⟨K, hF_lip⟩ :=
    exists_lipschitz_closedLoopField_saturatedFeedback hAB (η := η)
      (hγ_cont.mono hsub) (fun r hr ↦ hγ_pos r (hsub hr))
  have h0b : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb_nn⟩
  have hτ_Icc : τ ∈ Set.Icc 0 b := ⟨hτ, hτb.le⟩
  have hderiv_flow :
      HasDerivWithinAt (ODE.nonautFlow F 0 b 0 x₀)
        (F τ (ODE.nonautFlow F 0 b 0 x₀ τ)) (Set.Icc 0 b) τ :=
    ODE.hasDerivWithinAt_nonautFlow h0b hF_cont hF_lip x₀ hτ_Icc
  have heq := hx_eq_on_Icc hb_nn
  have hderiv_Icc : HasDerivWithinAt x (F τ (x τ)) (Set.Icc 0 b) τ := by
    rw [heq hτ_Icc]
    exact hderiv_flow.congr heq (heq hτ_Icc)
  have hmem : Set.Icc 0 b ∈ 𝓝[Set.Ici 0] τ := by
    have hIio : Set.Iio b ∈ 𝓝[Set.Ici 0] τ :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hτb)
    exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hIio)
      fun r hr ↦ ⟨hr.1, hr.2.le⟩
  exact hderiv_Icc.mono_of_mem_nhdsWithin hmem

end TrajectoryExistenceUniqueness

/-! ### 4. Loewner Monotonicity of `nestedP` -/

section LoewnerMonotonicity

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- Scalar derivative of the quadratic form `γ ↦ v ⬝ᵥ (nestedP A B γ *ᵥ v)` at `γ > 0`. -/
private lemma hasDerivAt_quadForm_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ : ℝ} (hγ : 0 < γ) (v : n → ℝ) :
    HasDerivAt (fun s ↦ v ⬝ᵥ (nestedP A B s *ᵥ v))
      (v ⬝ᵥ (nestedPDeriv A B γ *ᵥ v)) γ := by
  have hP := hasDerivAt_nestedP hAB hγ
  have hcoord : ∀ i j : n, HasDerivAt (fun s ↦ nestedP A B s i j) (nestedPDeriv A B γ i j) γ :=
    fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hP i) j
  change HasDerivAt (fun s ↦ ∑ i : n, v i * ∑ j : n, nestedP A B s i j * v j)
    (∑ i : n, v i * ∑ j : n, nestedPDeriv A B γ i j * v j) γ
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hinner :
      HasDerivAt (fun s ↦ ∑ j : n, nestedP A B s i j * v j)
        (∑ j : n, nestedPDeriv A B γ i j * v j) γ :=
    HasDerivAt.fun_sum fun j _ ↦ (hcoord i j).mul_const (v j)
  exact hinner.const_mul (v i)

/-- Monotonicity of the quadratic form `γ ↦ v ⬝ᵥ (nestedP A B γ *ᵥ v)` for `0 < γ₁ ≤ γ₂`. -/
theorem quadForm_nestedP_mono {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂)
    (v : n → ℝ) :
    v ⬝ᵥ (nestedP A B γ₁ *ᵥ v) ≤ v ⬝ᵥ (nestedP A B γ₂ *ᵥ v) := by
  let φ : ℝ → ℝ := fun s ↦ v ⬝ᵥ (nestedP A B s *ᵥ v)
  have hφ_deriv : ∀ s ∈ Set.Icc γ₁ γ₂,
      HasDerivAt φ (v ⬝ᵥ (nestedPDeriv A B s *ᵥ v)) s :=
    fun s hs ↦ hasDerivAt_quadForm_nestedP hAB (lt_of_lt_of_le hγ₁ hs.1) v
  have hφ_cont : ContinuousOn φ (Set.Icc γ₁ γ₂) :=
    fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Icc γ₁ γ₂)) := fun s hs ↦
    (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hφ_nonneg : ∀ s ∈ interior (Set.Icc γ₁ γ₂), 0 ≤ deriv φ s := fun s hs ↦ by
    have hs_Icc : s ∈ Set.Icc γ₁ γ₂ := interior_subset hs
    rw [(hφ_deriv s hs_Icc).deriv]
    have hpd := posDef_nestedPDeriv hAB (lt_of_lt_of_le hγ₁ hs_Icc.1)
    simpa using hpd.posSemidef.dotProduct_mulVec_nonneg v
  have hmono : MonotoneOn φ (Set.Icc γ₁ γ₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc γ₁ γ₂) hφ_cont hφ_diff hφ_nonneg
  exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- **Loewner monotonicity of `nestedP`**: under `IsControllableClosedLHP A B`, the difference
`nestedP A B γ₂ - nestedP A B γ₁` is positive semidefinite for all `0 < γ₁ ≤ γ₂`. -/
theorem posSemidef_nestedP_sub_of_le {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) :
    (nestedP A B γ₂ - nestedP A B γ₁).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr
      ((isSymm_nestedP A B γ₂).sub (isSymm_nestedP A B γ₁)), fun v ↦ ?_⟩
  have hmono := quadForm_nestedP_mono hAB hγ₁ hle v
  simpa [Matrix.sub_mulVec, dotProduct_sub] using sub_nonneg.mpr hmono

/-- Uniform Rayleigh lower bound via Loewner monotonicity: for `0 < γ₁ ≤ γ₂`,
`lambdaMin (nestedP A B γ₁) * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (nestedP A B γ₂ *ᵥ x.ofLp)`. -/
theorem lambdaMin_nestedP_mul_norm_sq_le_of_le {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂)
    (x : EuclideanSpace ℝ n) :
    lambdaMin (nestedP A B γ₁) * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (nestedP A B γ₂ *ᵥ x.ofLp) :=
  (lambdaMin_mul_norm_sq_le_quadForm (isSymm_nestedP A B γ₁) x).trans
    (quadForm_nestedP_mono hAB hγ₁ hle x.ofLp)

end LoewnerMonotonicity

end Papers.arxiv_2609_07281
