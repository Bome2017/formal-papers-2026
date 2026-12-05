module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Jing, Leiyi Dong, Jia Zhao,
   "High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient
   Flows", arXiv:2609.25489, https://arxiv.org/abs/2609.25489. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.GradientFlow.MoreauYosida.Existence

/-!
# Minimizing-Movements Discretization, Moreau–Yosida Resolvent, and First-Order Convergence

This module formalizes Section 2.1 and Section 2.3
(`Remark 1`, ) of `arXiv:2609.25489` (*High-Order Variable-Scaled
Energetic Variational Neural Networks for Phase-Field Gradient Flows* by Xiaobo Jing, Leiyi Dong,
and Jia Zhao).

Specifically, it formalizes:
- The unconstrained and manifold-constrained minimizing-movements (implicit Euler / proximal-map)
  objectives and step predicates (`minMoveObj`, `IsMinMoveStep`, `IsConstrainedMinMoveStep`),
  their equivalence with `TauCeti.moreauYosidaResolvent`
  (`isMinMoveStep_iff_mem_moreauYosidaResolvent`), and existence of minimizing-movements steps on
  proper metric spaces for lower-semicontinuous energies bounded below
  (`exists_isMinMoveStep_of_properSpace`).
- Unconditional discrete energy dissipation (`energy_dissipation`, `energy_monotone`,
  `energy_dissipation_iter`, `constrained_energy_dissipation`).
- The discrete Euler–Lagrange optimality equation `(1 / τ) • (φ_next - φ_prev) + gradE φ_next = 0`
  for smooth energies on real Hilbert spaces (`euler_lagrange_of_isMinMoveStep`).
- First-order temporal convergence for discrete gradient systems with Lipschitz gradient on an
  invariant set containing the exact and discrete trajectories (`first_order_temporal_convergence`,
  `max_first_order_temporal_convergence`, `sSup_first_order_temporal_convergence`).
- The triangle-inequality total error decomposition separating spatial discretization, temporal
  discretization, and network approximation errors (`total_error_decomposition`,
  `total_error_decomposition_with_temporal_bound`), plus a concrete non-vacuity witness.

## Main declarations

- **Minimizing-movements step, Moreau–Yosida resolvent, and energy dissipation**:
  `minMoveObj`, `IsMinMoveStep`, `IsConstrainedMinMoveStep`,
  `isMinMoveStep_iff_mem_moreauYosidaResolvent`, `exists_isMinMoveStep_of_properSpace`,
  `energy_dissipation`, `energy_monotone`, `energy_dissipation_iter`,
  `constrained_energy_dissipation`.
- **Discrete Euler–Lagrange equation and first-order convergence**:
  `euler_lagrange_of_isMinMoveStep`, `taylor_first_order_remainder_bound`,
  `first_order_temporal_convergence`, `max_first_order_temporal_convergence`,
  `sSup_first_order_temporal_convergence`.
- **Total error decomposition and non-vacuity witness**:
  `total_error_decomposition`, `total_error_decomposition_with_temporal_bound`,
  `exists_quadratic_gradient_flow_first_order_witness`.

## Source correspondence

From `arXiv:2609.25489`:

- , :
  `minMoveObj`, `IsMinMoveStep`, `IsConstrainedMinMoveStep`,
  `isMinMoveStep_iff_mem_moreauYosidaResolvent`, `exists_isMinMoveStep_of_properSpace`.
- :
  `energy_dissipation`, `energy_monotone`, `energy_dissipation_iter`.
- , , :
  `euler_lagrange_of_isMinMoveStep`, `taylor_first_order_remainder_bound`,
  `first_order_temporal_convergence`, `max_first_order_temporal_convergence`,
  `sSup_first_order_temporal_convergence`.
- :
  `constrained_energy_dissipation`.
- , :
  `total_error_decomposition`, `total_error_decomposition_with_temporal_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25489

open InnerProductSpace Set Filter
open scoped RealInnerProductSpace Topology NNReal

/-! ### Minimizing-Movements Objective, Moreau–Yosida Resolvent, and Energy Dissipation -/

section MinimizingMovements

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Minimizing-movements objective `Φ_τ^n(φ) = (1 / (2τ)) * ‖φ - φ_prev‖^2 + E(φ)` for a time
step `τ`, previous state `φ_prev`, and energy functional `E : X → ℝ`. -/
noncomputable def minMoveObj (E : X → ℝ) (τ : ℝ) (φ_prev φ : X) : ℝ :=
  (1 / (2 * τ)) * ‖φ - φ_prev‖ ^ 2 + E φ

/-- Definitional expansion of `minMoveObj`. -/
lemma minMoveObj_def (E : X → ℝ) (τ : ℝ) (φ_prev φ : X) :
    minMoveObj E τ φ_prev φ = (1 / (2 * τ)) * ‖φ - φ_prev‖ ^ 2 + E φ := by
  unfold minMoveObj
  rfl

/-- Evaluating `minMoveObj E τ φ_prev` at the previous state `φ_prev` recovers `E φ_prev`. -/
@[simp, grind =]
lemma minMoveObj_self (E : X → ℝ) (τ : ℝ) (φ_prev : X) :
    minMoveObj E τ φ_prev φ_prev = E φ_prev := by
  simp [minMoveObj]

/-- Unconstrained minimizing-movements step `φ_next ∈ argmin_{φ ∈ X} minMoveObj E τ φ_prev φ`. -/
def IsMinMoveStep (E : X → ℝ) (τ : ℝ) (φ_prev φ_next : X) : Prop :=
  ∀ φ : X, minMoveObj E τ φ_prev φ_next ≤ minMoveObj E τ φ_prev φ

/-- Manifold-constrained minimizing-movements step
`φ_next ∈ argmin_{φ ∈ M} minMoveObj E τ φ_prev φ`. -/
def IsConstrainedMinMoveStep (E : X → ℝ) (M : Set X) (τ : ℝ) (φ_prev φ_next : X) : Prop :=
  φ_next ∈ M ∧ ∀ φ ∈ M, minMoveObj E τ φ_prev φ_next ≤ minMoveObj E τ φ_prev φ

/-- Exact equivalence between `IsMinMoveStep E (τ : ℝ) φ_prev φ_next` and membership in
`TauCeti.moreauYosidaResolvent (fun u ↦ (E u : EReal)) τ φ_prev` for `0 < τ`. -/
theorem isMinMoveStep_iff_mem_moreauYosidaResolvent (E : X → ℝ) {τ : ℝ≥0} (hτ : 0 < τ)
    (φ_prev φ_next : X) :
    IsMinMoveStep E (τ : ℝ) φ_prev φ_next ↔
      φ_next ∈ TauCeti.moreauYosidaResolvent (fun u ↦ (E u : EReal)) τ φ_prev := by
  constructor
  · intro hmin
    rw [TauCeti.mem_moreauYosidaResolvent_iff]
    refine ⟨edist_ne_top φ_prev φ_next, fun z _ ↦ ?_⟩
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ φ_prev φ_next,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ φ_prev z,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h := hmin z
    rw [minMoveObj_def, minMoveObj_def] at h
    simpa [dist_eq_norm, norm_sub_rev, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc,
      add_comm] using h
  · intro hmem z
    have h := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hmem z
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [minMoveObj_def, minMoveObj_def]
    simpa [dist_eq_norm, norm_sub_rev, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc,
      add_comm] using h

/-- Existence of minimizing-movements steps on any proper normed space (`[ProperSpace X]`, such
as finite-dimensional Galerkin or grid spaces) for a continuous energy `E` bounded below. -/
theorem exists_isMinMoveStep_of_properSpace [ProperSpace X] {E : X → ℝ} (hE_cont : Continuous E)
    {E_min : ℝ} (hE_bdd : ∀ u : X, E_min ≤ E u) {τ : ℝ} (hτ : 0 < τ) (φ_prev : X) :
    ∃ φ_next : X, IsMinMoveStep E τ φ_prev φ_next := by
  let τnn : ℝ≥0 := ⟨τ, hτ.le⟩
  have hτnn : 0 < τnn := Subtype.mk_lt_mk.mpr hτ
  let τ₀ : ℝ≥0 := τnn + 1
  have hττ₀ : τnn < τ₀ := lt_add_of_pos_right τnn zero_lt_one
  let φE : X → EReal := fun u ↦ (E u : EReal)
  have hlsc : LowerSemicontinuous φE :=
    (continuous_coe_real_ereal.comp hE_cont).lowerSemicontinuous
  have hbot : TauCeti.moreauYosida φE τ₀ φ_prev ≠ ⊥ := by
    have hle : ((E_min : ℝ) : EReal) ≤ TauCeti.moreauYosida φE τ₀ φ_prev := by
      rw [TauCeti.le_moreauYosida_iff]
      intro z _
      have hEz : ((E_min : ℝ) : EReal) ≤ φE z := EReal.coe_le_coe_iff.mpr (hE_bdd z)
      exact le_add_of_le_of_nonneg hEz (EReal.coe_ennreal_nonneg _)
    intro heq
    rw [heq] at hle
    exact not_le_of_gt (EReal.bot_lt_coe E_min) hle
  obtain ⟨φ_next, hmem⟩ :=
    TauCeti.moreauYosidaResolvent_nonempty_of_lowerSemicontinuous hlsc hττ₀ hbot
  exact ⟨φ_next, (isMinMoveStep_iff_mem_moreauYosidaResolvent E hτnn φ_prev φ_next).mpr hmem⟩

/-- Unconditional discrete energy dissipation for the minimizing-movements scheme:
`E(φ_next) + (1 / (2τ)) * ‖φ_next - φ_prev‖^2 ≤ E(φ_prev)`. -/
theorem energy_dissipation {E : X → ℝ} {τ : ℝ} {φ_prev φ_next : X}
    (hmin : IsMinMoveStep E τ φ_prev φ_next) :
    E φ_next + (1 / (2 * τ)) * ‖φ_next - φ_prev‖ ^ 2 ≤ E φ_prev := by
  have h := hmin φ_prev
  rw [minMoveObj_def, minMoveObj_self] at h
  linarith

/-- Unconditional energy monotonicity `E(φ_next) ≤ E(φ_prev)` for `0 < τ`. -/
theorem energy_monotone {E : X → ℝ} {τ : ℝ} (hτ : 0 < τ) {φ_prev φ_next : X}
    (hmin : IsMinMoveStep E τ φ_prev φ_next) :
    E φ_next ≤ E φ_prev := by
  have hdiss := energy_dissipation hmin
  have hnonneg : 0 ≤ (1 / (2 * τ)) * ‖φ_next - φ_prev‖ ^ 2 := by positivity
  linarith

/-- Iterated energy monotonicity `E(φ_seq n) ≤ E(φ_seq 0)` along any minimizing-movements
sequence for `0 < τ`. -/
theorem energy_dissipation_iter {E : X → ℝ} {τ : ℝ} (hτ : 0 < τ) {φ_seq : ℕ → X}
    (hstep : ∀ n : ℕ, IsMinMoveStep E τ (φ_seq n) (φ_seq (n + 1))) (n : ℕ) :
    E (φ_seq n) ≤ E (φ_seq 0) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => exact (energy_monotone hτ (hstep k)).trans ih

/-- Unconditional energy dissipation for a manifold-constrained minimizing-movements step when
the previous state `φ_prev` lies in the admissible set `M`. -/
theorem constrained_energy_dissipation {E : X → ℝ} {M : Set X} {τ : ℝ} {φ_prev φ_next : X}
    (hprev : φ_prev ∈ M) (hmin : IsConstrainedMinMoveStep E M τ φ_prev φ_next) :
    E φ_next + (1 / (2 * τ)) * ‖φ_next - φ_prev‖ ^ 2 ≤ E φ_prev := by
  have h := hmin.2 φ_prev hprev
  rw [minMoveObj_def, minMoveObj_self] at h
  linarith

end MinimizingMovements

/-! ### Discrete Euler–Lagrange Equation and First-Order Temporal Convergence -/

section FirstOrderConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Discrete Euler–Lagrange equation `(1 / τ) • (φ_next - φ_prev) + gradE φ_next = 0` at an
unconstrained minimizer `φ_next` of `minMoveObj E τ φ_prev` when `E` has gradient `gradE φ_next`
and `τ ≠ 0`. -/
theorem euler_lagrange_of_isMinMoveStep {E : H → ℝ} {gradE : H → H} {τ : ℝ} (hτ : τ ≠ 0)
    {φ_prev φ_next : H} (hgrad : HasGradientAt E (gradE φ_next) φ_next)
    (hmin : IsMinMoveStep E τ φ_prev φ_next) :
    (1 / τ) • (φ_next - φ_prev) + gradE φ_next = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  set r : H := (1 / τ) • (φ_next - φ_prev) + gradE φ_next
  have hline : HasDerivAt (fun s : ℝ ↦ φ_next + s • r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add φ_next
  have hgrad0 : HasGradientAt E (gradE φ_next) (φ_next + (0 : ℝ) • r) := by
    simpa using hgrad
  have hE : HasDerivAt (fun s : ℝ ↦ E (φ_next + s • r)) ⟪gradE φ_next, r⟫ 0 := by
    convert (hgrad0.hasFDerivAt.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt <;> simp
  have hdiff : HasDerivAt (fun s : ℝ ↦ (φ_next + s • r) - φ_prev) r 0 := by
    simpa [add_sub_right_comm] using hline.sub_const φ_prev
  have hnormSq :
      HasDerivAt (fun s : ℝ ↦ ‖(φ_next + s • r) - φ_prev‖ ^ 2)
        (2 * ⟪φ_next - φ_prev, r⟫) 0 := by
    have hinner := hdiff.inner ℝ hdiff
    have hrew : (fun s : ℝ ↦ ‖(φ_next + s • r) - φ_prev‖ ^ 2) =
        (fun s : ℝ ↦ ⟪(φ_next + s • r) - φ_prev, (φ_next + s • r) - φ_prev⟫) := by
      ext s
      rw [real_inner_self_eq_norm_sq]
    rw [hrew]
    refine hinner.congr_deriv ?_
    simp [real_inner_comm, two_mul]
  have hobj :
      HasDerivAt (fun s : ℝ ↦ minMoveObj E τ φ_prev (φ_next + s • r))
        ⟪r, r⟫ 0 := by
    have hcomb := (hnormSq.const_mul (1 / (2 * τ))).add hE
    refine hcomb.congr_deriv ?_
    simp only [r, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    field_simp [hτ, h2]
  have hloc : IsLocalMin (fun s : ℝ ↦ minMoveObj E τ φ_prev (φ_next + s • r)) 0 :=
    Filter.Eventually.of_forall fun s ↦ by simpa using hmin (φ_next + s • r)
  exact hloc.hasDerivAt_eq_zero hobj

omit [CompleteSpace H] in
/-- Second-order Taylor remainder bound around `t₁ = t₀ + τ`: for `φ ∈ C^2([0, T]; H)` with
`‖iteratedDerivWithin 2 φ [0, T] t‖ ≤ M₂` on `[0, T]`, if `0 ≤ t₀`, `0 ≤ τ`, and `t₀ + τ ≤ T`,
then `‖φ t₀ - (φ (t₀ + τ) - τ • derivWithin φ (Icc 0 T) (t₀ + τ))‖ ≤ M₂ * τ ^ 2 / 2`. -/
theorem taylor_first_order_remainder_bound {φ : ℝ → H} {T M₂ t₀ τ : ℝ}
    (ht₀ : 0 ≤ t₀) (hτ : 0 ≤ τ) (ht₁ : t₀ + τ ≤ T)
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 T))
    (hM₂ : ∀ t ∈ Icc 0 T, ‖iteratedDerivWithin 2 φ (Icc 0 T) t‖ ≤ M₂) :
    ‖φ t₀ - (φ (t₀ + τ) - τ • derivWithin φ (Icc 0 T) (t₀ + τ))‖ ≤ M₂ * τ ^ 2 / 2 := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp
  have hT : 0 < T := by linarith
  set t₁ : ℝ := t₀ + τ
  set v : ℝ → H := derivWithin φ (Icc 0 T)
  have hv_eq : v = iteratedDerivWithin 1 φ (Icc 0 T) := by
    ext t
    exact (congrFun (iteratedDerivWithin_one (f := φ) (s := Icc 0 T)) t).symm
  have hv_diff : DifferentiableOn ℝ v (Icc 0 T) := by
    rw [hv_eq]
    exact hφ.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hT)
  have hv_deriv : ∀ t ∈ Icc 0 T,
      derivWithin v (Icc 0 T) t = iteratedDerivWithin 2 φ (Icc 0 T) t := by
    intro t _
    rw [hv_eq]
    exact (congrFun (iteratedDerivWithin_succ (f := φ) (s := Icc 0 T) (n := 1)) t).symm
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨by linarith, ht₁⟩
  let f : ℝ → H := fun s ↦ φ (t₁ - s) - φ t₁ + s • v t₁
  let f' : ℝ → H := fun s ↦ -v (t₁ - s) + v t₁
  let B : ℝ → ℝ := fun s ↦ M₂ * s ^ 2 / 2
  let B' : ℝ → ℝ := fun s ↦ M₂ * s
  have hrev_maps : MapsTo (fun s ↦ t₁ - s) (Icc 0 τ) (Icc 0 T) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hf_cont : ContinuousOn f (Icc 0 τ) := by
    have hφ_cont : ContinuousOn (fun s ↦ φ (t₁ - s)) (Icc 0 τ) :=
      (hφ.continuousOn).comp (continuous_const.sub continuous_id).continuousOn hrev_maps
    exact (hφ_cont.sub continuousOn_const).add (continuous_id.smul continuous_const).continuousOn
  have hf'_deriv : ∀ s ∈ Ico 0 τ, HasDerivWithinAt f (f' s) (Ici s) s := by
    intro s hs
    have hs_mem : s ∈ Icc 0 τ := Ico_subset_Icc_self hs
    have hts_mem : t₁ - s ∈ Icc 0 T := hrev_maps hs_mem
    have hφ_hdw : HasDerivWithinAt φ (v (t₁ - s)) (Icc 0 T) (t₁ - s) :=
      (hφ.differentiableOn (by norm_num) (t₁ - s) hts_mem).hasDerivWithinAt
    have hsub_hdw : HasDerivWithinAt (fun u ↦ t₁ - u) (-1) (Icc 0 τ) s := by
      simpa using ((hasDerivAt_id s).const_sub t₁).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun u ↦ φ (t₁ - u)) (-v (t₁ - s)) (Icc 0 τ) s :=
      (hφ_hdw.scomp s hsub_hdw hrev_maps).congr_deriv (by simp)
    have hsmul : HasDerivWithinAt (fun u : ℝ ↦ u • v t₁) (v t₁) (Icc 0 τ) s := by
      simpa using ((hasDerivAt_id s).smul_const (v t₁)).hasDerivWithinAt
    have htot : HasDerivWithinAt f (f' s) (Icc 0 τ) s :=
      (hcomp.sub_const (φ t₁)).add hsmul
    exact htot.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := by
    intro s
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    refine ((hsq.const_mul M₂).div_const 2).congr_deriv ?_
    simp [B']
    ring
  have hbound : ∀ s ∈ Ico 0 τ, ‖f' s‖ ≤ B' s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [f', B']
    have hs_mem : s ∈ Icc 0 τ := Ico_subset_Icc_self hs
    have hts_mem : t₁ - s ∈ Icc 0 T := hrev_maps hs_mem
    have hsub_icc : Icc (t₁ - s) t₁ ⊆ Icc 0 T := Icc_subset_Icc hts_mem.1 ht₁_mem.2
    have hv_sub_diff : DifferentiableOn ℝ v (Icc (t₁ - s) t₁) := hv_diff.mono hsub_icc
    have hv_sub_bound : ∀ y ∈ Ico (t₁ - s) t₁, ‖derivWithin v (Icc (t₁ - s) t₁) y‖ ≤ M₂ := by
      intro y hy
      have hy_mem : y ∈ Icc 0 T := hsub_icc (Ico_subset_Icc_self hy)
      have hlt : t₁ - s < t₁ := by linarith
      have hd_eq : derivWithin v (Icc (t₁ - s) t₁) y = derivWithin v (Icc 0 T) y := by
        refine ((hv_diff y hy_mem).hasDerivWithinAt.mono hsub_icc).derivWithin ?_
        exact uniqueDiffOn_Icc hlt y (Ico_subset_Icc_self hy)
      rw [hd_eq, hv_deriv y hy_mem]
      exact hM₂ y hy_mem
    have hstep := norm_image_sub_le_of_norm_deriv_le_segment hv_sub_diff hv_sub_bound t₁
      (right_mem_Icc.2 (by linarith))
    have hf'_norm : ‖f' s‖ = ‖v t₁ - v (t₁ - s)‖ := by
      simp [f', sub_eq_add_neg, add_comm]
    rw [hf'_norm]
    refine hstep.trans_eq ?_
    simp [B']
  have ha : ‖f 0‖ ≤ B 0 := by simp [f, B]
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf'_deriv ha hB_deriv
    hbound (right_mem_Icc.2 hτ)
  have hf_tau : f τ = φ t₀ - (φ (t₀ + τ) - τ • v (t₀ + τ)) := by
    simp only [f, t₁, add_sub_cancel_right]
    abel
  rw [hf_tau] at hmain
  exact hmain

/-- First-order temporal convergence for a discrete gradient system on a real Hilbert space:
if `φ ∈ C^2([0, T]; H)` solves `∂_t φ(t) = -gradE (φ t)` on `[0, T]`, `gradE` is `L`-Lipschitz on
`B` containing `{φ t | t ∈ [0, T]}` and `{φ_disc n | n * τ ≤ T}`, `‖∂_{tt} φ(t)‖ ≤ M₂` on `[0, T]`,
`φ_disc 0 = φ 0`, and each `φ_disc (n + 1)` minimizes `minMoveObj E τ (φ_disc n)`, then for all
`0 < τ` with `τ * L ≤ 1 / 2` and all `n` with `n * τ ≤ T`,
`‖φ (n * τ) - φ_disc n‖ ≤ (M₂ * T * exp (2 * L * T) / 2) * τ`. -/
theorem first_order_temporal_convergence {E : H → ℝ} {gradE : H → H} {φ : ℝ → H}
    {B : Set H} {T L M₂ τ : ℝ} {φ_disc : ℕ → H}
    (hL : 0 ≤ L) (hM₂ : 0 ≤ M₂) (hτ : 0 < τ) (hτL : τ * L ≤ 1 / 2)
    (hgrad : ∀ u : H, HasGradientAt E (gradE u) u)
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 T))
    (hode : ∀ t ∈ Icc 0 T, derivWithin φ (Icc 0 T) t = -gradE (φ t))
    (hM₂_bound : ∀ t ∈ Icc 0 T, ‖iteratedDerivWithin 2 φ (Icc 0 T) t‖ ≤ M₂)
    (hlip : ∀ u ∈ B, ∀ w ∈ B, ‖gradE u - gradE w‖ ≤ L * ‖u - w‖)
    (hφ_mem : ∀ t ∈ Icc 0 T, φ t ∈ B)
    (hdisc_mem : ∀ n : ℕ, (n : ℝ) * τ ≤ T → φ_disc n ∈ B)
    (hinit : φ_disc 0 = φ 0)
    (hmin : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
      IsMinMoveStep E τ (φ_disc n) (φ_disc (n + 1))) :
    ∀ n : ℕ, (n : ℝ) * τ ≤ T →
      ‖φ ((n : ℝ) * τ) - φ_disc n‖ ≤ (M₂ * T * Real.exp (2 * L * T) / 2) * τ := by
  have hone_sub_pos : 0 < 1 - τ * L := by linarith
  have hinv_le_exp : (1 - τ * L)⁻¹ ≤ Real.exp (2 * τ * L) := by
    have h1 : (1 - τ * L)⁻¹ ≤ 1 + 2 * τ * L := by
      rw [inv_eq_one_div, div_le_iff₀ hone_sub_pos]
      have hprod : (1 + 2 * τ * L) * (1 - τ * L) = 1 + (τ * L) * (1 - 2 * (τ * L)) := by ring
      have hnonneg : 0 ≤ (τ * L) * (1 - 2 * (τ * L)) := by
        apply mul_nonneg (mul_nonneg hτ.le hL)
        linarith
      linarith
    have h2 : 1 + 2 * τ * L ≤ Real.exp (2 * τ * L) := by
      linarith [Real.add_one_le_exp (2 * τ * L)]
    exact h1.trans h2
  have hstep_ind : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
      ‖φ (((n + 1 : ℕ) : ℝ) * τ) - φ_disc (n + 1)‖ ≤
        Real.exp (2 * τ * L) * (‖φ ((n : ℝ) * τ) - φ_disc n‖ + M₂ * τ ^ 2 / 2) := by
    intro n hn1
    set tn : ℝ := (n : ℝ) * τ
    set tn1 : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    have htn1_eq : tn1 = tn + τ := by
      simp only [tn, tn1, Nat.cast_add, Nat.cast_one]
      ring
    have htn_nonneg : 0 ≤ tn := by positivity
    have htn1_mem : tn1 ∈ Icc 0 T := ⟨by positivity, hn1⟩
    have hel : (1 / τ) • (φ_disc (n + 1) - φ_disc n) + gradE (φ_disc (n + 1)) = 0 :=
      euler_lagrange_of_isMinMoveStep hτ.ne' (hgrad (φ_disc (n + 1))) (hmin n hn1)
    have htay : ‖φ tn - (φ tn1 - τ • derivWithin φ (Icc 0 T) tn1)‖ ≤ M₂ * τ ^ 2 / 2 := by
      rw [htn1_eq]
      exact taylor_first_order_remainder_bound htn_nonneg hτ.le (htn1_eq ▸ hn1) hφ hM₂_bound
    set R : H := φ tn - (φ tn1 - τ • derivWithin φ (Icc 0 T) tn1)
    have hφ_eq : φ tn1 = φ tn - τ • gradE (φ tn1) - R := by
      have hderiv := hode tn1 htn1_mem
      have hR : R = φ tn - φ tn1 + τ • (-gradE (φ tn1)) := by
        dsimp only [R]
        rw [hderiv]
        abel
      rw [hR, smul_neg]
      abel
    have hdisc_eq : φ_disc (n + 1) = φ_disc n - τ • gradE (φ_disc (n + 1)) := by
      have h1 : φ_disc (n + 1) - φ_disc n = -(τ • gradE (φ_disc (n + 1))) := by
        have hsmul := congr_arg (fun v : H ↦ τ • v) hel
        rw [smul_add, smul_smul, one_div, mul_inv_cancel₀ hτ.ne', one_smul, smul_zero] at hsmul
        exact eq_neg_of_add_eq_zero_left hsmul
      calc
        φ_disc (n + 1) = φ_disc n + (φ_disc (n + 1) - φ_disc n) := by abel
        _ = φ_disc n - τ • gradE (φ_disc (n + 1)) := by rw [h1, sub_eq_add_neg]
    set ξn : H := φ tn - φ_disc n
    set ξn1 : H := φ tn1 - φ_disc (n + 1)
    have hξ : ξn1 = ξn - τ • (gradE (φ tn1) - gradE (φ_disc (n + 1))) - R := by
      calc
        ξn1 = φ tn1 - φ_disc (n + 1) := rfl
        _ = (φ tn - τ • gradE (φ tn1) - R) - (φ_disc n - τ • gradE (φ_disc (n + 1))) := by
            conv_lhs => rw [hφ_eq, hdisc_eq]
        _ = ξn - τ • (gradE (φ tn1) - gradE (φ_disc (n + 1))) - R := by
            dsimp only [ξn]
            rw [smul_sub]
            abel
    have hgrad_lip : ‖gradE (φ tn1) - gradE (φ_disc (n + 1))‖ ≤ L * ‖ξn1‖ :=
      hlip (φ tn1) (hφ_mem tn1 htn1_mem) (φ_disc (n + 1)) (hdisc_mem (n + 1) hn1)
    have hnorm_le : ‖ξn1‖ ≤ ‖ξn‖ + τ * L * ‖ξn1‖ + M₂ * τ ^ 2 / 2 := by
      calc
        ‖ξn1‖ = ‖ξn - τ • (gradE (φ tn1) - gradE (φ_disc (n + 1))) - R‖ := by rw [hξ]
        _ ≤ ‖ξn - τ • (gradE (φ tn1) - gradE (φ_disc (n + 1)))‖ + ‖R‖ := norm_sub_le _ _
        _ ≤ ‖ξn‖ + ‖τ • (gradE (φ tn1) - gradE (φ_disc (n + 1)))‖ + ‖R‖ := by
            gcongr
            exact norm_sub_le _ _
        _ = ‖ξn‖ + τ * ‖gradE (φ tn1) - gradE (φ_disc (n + 1))‖ + ‖R‖ := by
            rw [norm_smul, Real.norm_of_nonneg hτ.le]
        _ ≤ ‖ξn‖ + τ * (L * ‖ξn1‖) + M₂ * τ ^ 2 / 2 := by gcongr
        _ = ‖ξn‖ + τ * L * ‖ξn1‖ + M₂ * τ ^ 2 / 2 := by ring
    have hmul_le : (1 - τ * L) * ‖ξn1‖ ≤ ‖ξn‖ + M₂ * τ ^ 2 / 2 := by linarith
    calc
      ‖ξn1‖ = (1 - τ * L)⁻¹ * ((1 - τ * L) * ‖ξn1‖) := by
          rw [inv_mul_cancel_left₀ hone_sub_pos.ne']
      _ ≤ Real.exp (2 * τ * L) * (‖ξn‖ + M₂ * τ ^ 2 / 2) := by
          gcongr
  have hgeom : ∀ n : ℕ, (n : ℝ) * τ ≤ T →
      ‖φ ((n : ℝ) * τ) - φ_disc n‖ ≤
        (n : ℝ) * (M₂ * τ ^ 2 / 2) * Real.exp (2 * (n : ℝ) * τ * L) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [hinit]
    | succ k ih =>
      intro hk1
      have hk : (k : ℝ) * τ ≤ T := by
        have hle : (k : ℝ) * τ ≤ ((k + 1 : ℕ) : ℝ) * τ := by
          simp only [Nat.cast_add, Nat.cast_one]
          nlinarith
        exact hle.trans hk1
      have ih_k := ih hk
      have hstep := hstep_ind k hk1
      have hone_le_exp : 1 ≤ Real.exp (2 * (k : ℝ) * τ * L) :=
        Real.one_le_exp (by positivity)
      have hrem_nonneg : 0 ≤ M₂ * τ ^ 2 / 2 := by positivity
      have hexp_pos : 0 ≤ Real.exp (2 * τ * L) := (Real.exp_pos _).le
      calc
        ‖φ (((k + 1 : ℕ) : ℝ) * τ) - φ_disc (k + 1)‖
            ≤ Real.exp (2 * τ * L) * (‖φ ((k : ℝ) * τ) - φ_disc k‖ + M₂ * τ ^ 2 / 2) := hstep
        _ ≤ Real.exp (2 * τ * L) *
              ((k : ℝ) * (M₂ * τ ^ 2 / 2) * Real.exp (2 * (k : ℝ) * τ * L) +
                (M₂ * τ ^ 2 / 2) * Real.exp (2 * (k : ℝ) * τ * L)) := by
              gcongr
              nlinarith
        _ = ((k + 1 : ℕ) : ℝ) * (M₂ * τ ^ 2 / 2) *
              (Real.exp (2 * τ * L) * Real.exp (2 * (k : ℝ) * τ * L)) := by
              simp only [Nat.cast_add, Nat.cast_one]
              ring
        _ = ((k + 1 : ℕ) : ℝ) * (M₂ * τ ^ 2 / 2) *
              Real.exp (2 * ((k + 1 : ℕ) : ℝ) * τ * L) := by
              rw [← Real.exp_add]
              congr 2
              simp only [Nat.cast_add, Nat.cast_one]
              ring
  intro n hn
  have h1 := hgeom n hn
  have hexp_le : Real.exp (2 * (n : ℝ) * τ * L) ≤ Real.exp (2 * L * T) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hfac_nonneg : 0 ≤ (n : ℝ) * (M₂ * τ ^ 2 / 2) := by positivity
  have hexp_T_nonneg : 0 ≤ Real.exp (2 * L * T) := (Real.exp_pos _).le
  have hc : 0 ≤ M₂ * Real.exp (2 * L * T) / 2 := by positivity
  calc
    ‖φ ((n : ℝ) * τ) - φ_disc n‖
        ≤ (n : ℝ) * (M₂ * τ ^ 2 / 2) * Real.exp (2 * (n : ℝ) * τ * L) := h1
    _ ≤ (n : ℝ) * (M₂ * τ ^ 2 / 2) * Real.exp (2 * L * T) := by gcongr
    _ = ((n : ℝ) * τ) * (M₂ * Real.exp (2 * L * T) / 2) * τ := by ring
    _ ≤ T * (M₂ * Real.exp (2 * L * T) / 2) * τ := by gcongr
    _ = (M₂ * T * Real.exp (2 * L * T) / 2) * τ := by ring

/-- Maximum-over-time-steps version of `first_order_temporal_convergence` matching
`max_{0 ≤ n ≤ ⌊T/τ⌋} ‖φ_h(t_n) - φ_h^n‖ ≤ (M_{2,h} * T * exp (2 * L_h * T) / 2) * τ`. -/
theorem max_first_order_temporal_convergence {E : H → ℝ} {gradE : H → H} {φ : ℝ → H}
    {B : Set H} {T L M₂ τ : ℝ} {φ_disc : ℕ → H}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hM₂ : 0 ≤ M₂) (hτ : 0 < τ) (hτL : τ * L ≤ 1 / 2)
    (hgrad : ∀ u : H, HasGradientAt E (gradE u) u)
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 T))
    (hode : ∀ t ∈ Icc 0 T, derivWithin φ (Icc 0 T) t = -gradE (φ t))
    (hM₂_bound : ∀ t ∈ Icc 0 T, ‖iteratedDerivWithin 2 φ (Icc 0 T) t‖ ≤ M₂)
    (hlip : ∀ u ∈ B, ∀ w ∈ B, ‖gradE u - gradE w‖ ≤ L * ‖u - w‖)
    (hφ_mem : ∀ t ∈ Icc 0 T, φ t ∈ B)
    (hdisc_mem : ∀ n : ℕ, (n : ℝ) * τ ≤ T → φ_disc n ∈ B)
    (hinit : φ_disc 0 = φ 0)
    (hmin : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
      IsMinMoveStep E τ (φ_disc n) (φ_disc (n + 1))) :
    let steps := (Finset.range (Nat.floor (T / τ) + 1))
    have hne : steps.Nonempty := Finset.nonempty_range_add_one
    steps.sup' hne (fun n ↦ ‖φ ((n : ℝ) * τ) - φ_disc n‖) ≤
      (M₂ * T * Real.exp (2 * L * T) / 2) * τ := by
  intro steps hne
  rw [Finset.sup'_le_iff]
  intro n hn
  have hn_le_floor : n ≤ Nat.floor (T / τ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hn_le_div : (n : ℝ) ≤ T / τ := (Nat.le_floor_iff (div_nonneg hT hτ.le)).mp hn_le_floor
  have hn_tau : (n : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp hn_le_div
  exact first_order_temporal_convergence hL hM₂ hτ hτL hgrad hφ hode hM₂_bound hlip hφ_mem
    hdisc_mem hinit hmin n hn_tau

/-- Theorem 1 with the explicit
supremum constant `M_{2,h} = sSup {‖∂_{tt} φ_h(t)‖ | t ∈ [0, T]}` on `[0, T]` (`0 < T`). -/
theorem sSup_first_order_temporal_convergence {E : H → ℝ} {gradE : H → H} {φ : ℝ → H}
    {B : Set H} {T L τ : ℝ} {φ_disc : ℕ → H}
    (hT : 0 < T) (hL : 0 ≤ L) (hτ : 0 < τ) (hτL : τ * L ≤ 1 / 2)
    (hgrad : ∀ u : H, HasGradientAt E (gradE u) u)
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 T))
    (hode : ∀ t ∈ Icc 0 T, derivWithin φ (Icc 0 T) t = -gradE (φ t))
    (hlip : ∀ u ∈ B, ∀ w ∈ B, ‖gradE u - gradE w‖ ≤ L * ‖u - w‖)
    (hφ_mem : ∀ t ∈ Icc 0 T, φ t ∈ B)
    (hdisc_mem : ∀ n : ℕ, (n : ℝ) * τ ≤ T → φ_disc n ∈ B)
    (hinit : φ_disc 0 = φ 0)
    (hmin : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
      IsMinMoveStep E τ (φ_disc n) (φ_disc (n + 1))) :
    let M₂ := sSup ((fun t ↦ ‖iteratedDerivWithin 2 φ (Icc 0 T) t‖) '' Icc 0 T)
    let steps := (Finset.range (Nat.floor (T / τ) + 1))
    have hne : steps.Nonempty := Finset.nonempty_range_add_one
    steps.sup' hne (fun n ↦ ‖φ ((n : ℝ) * τ) - φ_disc n‖) ≤
      (M₂ * T * Real.exp (2 * L * T) / 2) * τ := by
  intro M₂ steps hne
  have hcont2 : ContinuousOn (fun t ↦ ‖iteratedDerivWithin 2 φ (Icc 0 T) t‖) (Icc 0 T) :=
    (hφ.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)).norm
  have hbdd : BddAbove ((fun t ↦ ‖iteratedDerivWithin 2 φ (Icc 0 T) t‖) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcont2).bddAbove
  have hM₂_bound : ∀ t ∈ Icc 0 T, ‖iteratedDerivWithin 2 φ (Icc 0 T) t‖ ≤ M₂ :=
    fun t ht ↦ le_csSup hbdd (mem_image_of_mem _ ht)
  have hM₂_nonneg : 0 ≤ M₂ :=
    (norm_nonneg _).trans (hM₂_bound 0 (left_mem_Icc.mpr hT.le))
  exact max_first_order_temporal_convergence hT.le hL hM₂_nonneg hτ hτL hgrad hφ hode
    hM₂_bound hlip hφ_mem hdisc_mem hinit hmin

end FirstOrderConvergence

/-! ### Total Error Decomposition and Non-Vacuity Witness -/

section TotalErrorAndWitness

/-- Triangle-inequality decomposition of the total comparison-grid error into spatial
discretization, temporal discretization, and network approximation errors:
`‖R_h φ_t - φ_θ‖ ≤ ‖R_h φ_t - φ_h‖ + ‖φ_h - φ_disc‖ + ‖φ_disc - φ_θ‖`. -/
theorem total_error_decomposition {V : Type*} [SeminormedAddCommGroup V]
    (R_h_φ φ_h φ_disc φ_θ : V) :
    ‖R_h_φ - φ_θ‖ ≤ ‖R_h_φ - φ_h‖ + ‖φ_h - φ_disc‖ + ‖φ_disc - φ_θ‖ := by
  calc
    ‖R_h_φ - φ_θ‖ ≤ ‖R_h_φ - φ_disc‖ + ‖φ_disc - φ_θ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖R_h_φ - φ_h‖ + ‖φ_h - φ_disc‖) + ‖φ_disc - φ_θ‖ := by
        gcongr
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Combining `total_error_decomposition` with norm equivalence `‖v‖ ≤ C_eq * ‖v‖_flow` and a
first-order temporal bound `‖φ_h - φ_disc‖_flow ≤ C_temp * τ`. -/
theorem total_error_decomposition_with_temporal_bound {V H : Type*}
    [SeminormedAddCommGroup V] [SeminormedAddCommGroup H]
    (R_h_φ φ_h φ_disc φ_θ : V) (φ_h_flow φ_disc_flow : H)
    {C_eq C_temp τ : ℝ} (hC_eq : 0 ≤ C_eq)
    (heq : ‖φ_h - φ_disc‖ ≤ C_eq * ‖φ_h_flow - φ_disc_flow‖)
    (htemp : ‖φ_h_flow - φ_disc_flow‖ ≤ C_temp * τ) :
    ‖R_h_φ - φ_θ‖ ≤ ‖R_h_φ - φ_h‖ + C_eq * (C_temp * τ) + ‖φ_disc - φ_θ‖ := by
  have h1 := total_error_decomposition R_h_φ φ_h φ_disc φ_θ
  have h2 : ‖φ_h - φ_disc‖ ≤ C_eq * (C_temp * τ) :=
    heq.trans (mul_le_mul_of_nonneg_left htemp hC_eq)
  linarith

/-- Non-vacuity witness for `first_order_temporal_convergence`: on `H = ℝ` with quadratic energy
`E(u) = (1 / 2) * u^2`, gradient `gradE u = u` (`L = 1`), exact flow `φ(t) = exp(-t)` on `[0, 1]`,
and exact minimizing-movements iterates `φ_disc n = (1 + τ)⁻¹ ^ n` for `τ = 1 / 4`, all hypotheses
of `first_order_temporal_convergence` hold jointly and yield strict energy dissipation and the
first-order temporal error bound. -/
theorem exists_quadratic_gradient_flow_first_order_witness :
    let E : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let φ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let τ : ℝ := 1 / 4
    let φ_disc : ℕ → ℝ := fun n ↦ (1 + τ)⁻¹ ^ n
    (∀ n : ℕ, IsMinMoveStep E τ (φ_disc n) (φ_disc (n + 1))) ∧
    (∀ n : ℕ, E (φ_disc (n + 1)) < E (φ_disc n)) ∧
    (∀ n : ℕ, (n : ℝ) * τ ≤ 1 →
      ‖φ ((n : ℝ) * τ) - φ_disc n‖ ≤ (1 * 1 * Real.exp (2 * 1 * 1) / 2) * τ) := by
  intro E φ τ φ_disc
  have hinv : (1 + (1 / 4 : ℝ))⁻¹ = 4 / 5 := by norm_num
  have hstep : ∀ n : ℕ, φ_disc (n + 1) = (4 / 5 : ℝ) * φ_disc n := by
    intro n
    simp only [φ_disc, τ, pow_succ', hinv]
  have hmin : ∀ n : ℕ, IsMinMoveStep E τ (φ_disc n) (φ_disc (n + 1)) := by
    intro n u
    rw [hstep]
    simp only [minMoveObj_def, E, τ, Real.norm_eq_abs, sq_abs]
    have hsq : 0 ≤ (u - (4 / 5 : ℝ) * φ_disc n) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨hmin, ?_, ?_⟩
  · intro n
    rw [hstep]
    simp only [E]
    have hpos : 0 < (φ_disc n) ^ 2 := by
      dsimp only [φ_disc]
      positivity
    nlinarith
  · have hgrad : ∀ u : ℝ, HasGradientAt E u u := by
      intro u
      have hd : HasDerivAt E u u := by
        simpa [E] using (hasDerivAt_pow 2 u).div_const 2
      exact hd.hasGradientAt
    have hφ : ContDiffOn ℝ 2 φ (Icc 0 1) :=
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn
    have hode : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin φ (Icc 0 1) t = -φ t := by
      intro t ht
      have hd : HasDerivAt φ (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    have hM₂ : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 φ (Icc 0 1) t‖ ≤ 1 := by
      intro t ht
      have hcd : ContDiff ℝ 2 φ := Real.contDiff_exp.comp contDiff_neg
      have hid2 : iteratedDerivWithin 2 φ (Icc 0 1) t = iteratedDeriv 2 φ t :=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcd.contDiffAt ht
      have hid1 : iteratedDeriv 1 φ = fun s ↦ -Real.exp (-s) := by
        ext s
        rw [iteratedDeriv_one]
        simpa using ((hasDerivAt_neg s).exp).deriv
      have hid2_val : iteratedDeriv 2 φ t = Real.exp (-t) := by
        rw [iteratedDeriv_succ, hid1]
        have hd2 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
          (((hasDerivAt_neg t).exp).neg).congr_deriv (by ring)
        exact hd2.deriv
      rw [hid2, hid2_val, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by linarith [ht.1])
    exact first_order_temporal_convergence zero_le_one zero_le_one (by norm_num) (by norm_num)
      hgrad hφ hode hM₂ (fun u _ w _ ↦ by simp) (fun _ _ ↦ mem_univ _)
      (fun _ _ ↦ mem_univ _) (by simp [φ_disc, φ]) (fun n _ ↦ hmin n)

end TotalErrorAndWitness

end Papers.arxiv_2609_25489
