module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00193.Defs
public import Papers.arxiv_2601_00193.GridLemmas

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Conservation, A Priori Bounds, and Solvability of the TTCD Scheme

Establishes Step II interpolation nodal and Lagrange-weight identities and unique solvability,
discrete energy conservation for Steps I and III, uniform a priori bounds in the discrete $L^2$,
$H^1$, Padé second-difference, and $L^\infty$ norms, unconditional existence and
step-size-conditional uniqueness for Step I, one-step perturbation energy inequalities for
Steps I and III, and unconditional unique solvability for Step III, all under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2601_00193.step2Interp_mul_right`, `step2Interp_subgrid`,
  `step2Interp_lagrange_weights`, `existsUnique_step2Solution`: Step II temporal Lagrange
  interpolation identities and unique solvability.
- `Papers.arxiv_2601_00193.stepSliceEnergy`, `initialDiscreteEnergy`,
  `coarseEnergy_eq_initial`, `fineEnergy_eq_initial`, `coarseEnergy_lower_bound`,
  `fineEnergy_lower_bound`, `step1_apriori_bounds`, `step3_apriori_bounds`: discrete
  conservation invariants and uniform a priori estimates.
- `Papers.arxiv_2601_00193.exists_perturbedStep1Solution`, `exists_step1Solution`,
  `step1StabilityRate`, `step1_perturbation_energy_step`, `step1Solution_unique`,
  `existsUnique_step1Solution`: unconditional existence, perturbation energy inequality, and
  conditional uniqueness for Step I.
- `Papers.arxiv_2601_00193.step3_perturbation_energy_step`,
  `existsUnique_perturbedStep3Solution`, `existsUnique_step3Solution`: unconditional perturbation
  energy inequality and unique solvability for Step III.

## Source correspondence

- `V2.tex` (`arXiv:2601.00193`), Section 3.2, Section 4, and Section 5.4.

## Formalization Notes

See `README.md#formalization-notes`: `fineEnergy_eq_initial` proves conservation for the
corrected summation index `n` (`fineEnergy`), and `step1Solution_unique` /
`existsUnique_step1Solution` impose an explicit coarse time-step condition.
-/

public section

namespace Papers.arxiv_2601_00193

/-! ### 1. Step II interpolation nodal properties and unique solvability -/

/-- Evaluating the Step II temporal interpolant at a coarse node `q * β_τ` recovers the coarse
grid value `u_c q p`. -/
theorem step2Interp_mul_right {β_τ : ℕ} (hβ : 0 < β_τ) {M : ℕ}
    (u_c : ℕ → ZMod M → ℝ) (q : ℕ) (p : ZMod M) :
    step2Interp β_τ u_c (q * β_τ) p = u_c q p := by
  rw [step2Interp_apply, Nat.mul_mod_left, Nat.mul_div_left q hβ]; simp

/-- Expanding the Step II temporal interpolant on the subgrid index `(q - 1) * β_τ + r` for
`1 ≤ q` and `r < β_τ`. -/
theorem step2Interp_subgrid {β_τ : ℕ} {M : ℕ} (u_c : ℕ → ZMod M → ℝ)
    {q r : ℕ} (hq : 1 ≤ q) (hr : r < β_τ) (p : ZMod M) :
    step2Interp β_τ u_c ((q - 1) * β_τ + r) p =
      (1 - (r : ℝ) / (β_τ : ℝ)) * u_c (q - 1) p + ((r : ℝ) / (β_τ : ℝ)) * u_c q p := by
  have hβ : 0 < β_τ := lt_of_le_of_lt (Nat.zero_le r) hr
  have hmod : ((q - 1) * β_τ + r) % β_τ = r := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hdiv : ((q - 1) * β_τ + r) / β_τ = q - 1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ hβ, Nat.div_eq_of_lt hr, zero_add]
  rw [step2Interp_apply, hmod, hdiv, Nat.sub_add_cancel hq]

/-- Coarse-to-fine temporal node coincidence and linear Lagrange interpolation weight identities.
-/
theorem step2Interp_lagrange_weights {T : ℝ} (hT : 0 < T) {N_c β_τ q r : ℕ}
    (hNc : 0 < N_c) (hβ : 0 < β_τ) (hq : 1 ≤ q) :
    timeNode (coarseTimeStep T N_c) q = timeNode (fineTimeStep T N_c β_τ) (q * β_τ) ∧
      (timeNode (coarseTimeStep T N_c) q -
          timeNode (fineTimeStep T N_c β_τ) ((q - 1) * β_τ + r)) /
        (timeNode (coarseTimeStep T N_c) q - timeNode (coarseTimeStep T N_c) (q - 1)) =
        1 - (r : ℝ) / (β_τ : ℝ) ∧
      (timeNode (fineTimeStep T N_c β_τ) ((q - 1) * β_τ + r) -
          timeNode (coarseTimeStep T N_c) (q - 1)) /
        (timeNode (coarseTimeStep T N_c) q - timeNode (coarseTimeStep T N_c) (q - 1)) =
        (r : ℝ) / (β_τ : ℝ) := by
  have hT_ne : T ≠ 0 := hT.ne'
  have hNc_ne : (N_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNc.ne'
  have hβ_ne : (β_τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hβ.ne'
  have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := Nat.cast_pred hq
  simp only [timeNode_apply, coarseTimeStep_apply, fineTimeStep_apply]
  push_cast; rw [hq_cast]; refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Unconditional existence and uniqueness of the Step II temporal interpolant and its compact
second-difference field on the fine temporal mesh. -/
theorem existsUnique_step2Solution {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (N_c β_τ : ℕ) (u_c : ℕ → ZMod M → ℝ) :
    (∃ u_f w_f : ℕ → ZMod M → ℝ, IsStep2Solution L M N_c β_τ u_c u_f w_f) ∧
      ∀ u₁ w₁ u₂ w₂ : ℕ → ZMod M → ℝ,
        IsStep2Solution L M N_c β_τ u_c u₁ w₁ →
        IsStep2Solution L M N_c β_τ u_c u₂ w₂ →
        ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          u₁ k p = u₂ k p ∧ w₁ k p = w₂ k p := by
  refine ⟨⟨fun k ↦ step2Interp β_τ u_c k,
    fun k ↦ compactSecondDiff L hL M (step2Interp β_τ u_c k), ?_⟩, ?_⟩
  · rw [isStep2Solution_iff]
    exact ⟨fun _ _ _ ↦ rfl, fun k _ ↦ (eq_compactSecondDiff_iff hL _ _).mp rfl⟩
  · intro u₁ w₁ u₂ w₂ h₁ h₂ k hk p
    rw [isStep2Solution_iff] at h₁ h₂
    have hu : u₁ k = u₂ k := funext fun q ↦ (h₁.1 k hk q).trans (h₂.1 k hk q).symm
    have hw₁ := (eq_compactSecondDiff_iff hL (u₁ k) (w₁ k)).mpr (h₁.2 k hk)
    have hw₂ := (eq_compactSecondDiff_iff hL (u₂ k) (w₂ k)).mpr (h₂.2 k hk)
    exact ⟨congrFun hu p, by rw [hw₁, hw₂, hu]⟩

/-! ### 2. Discrete conservation and uniform a priori bounds -/

/-- Single-level discrete energy $\|v\|^2 + \mu \, Q(v, w)$ on the periodic grid. -/
noncomputable def stepSliceEnergy (μ h : ℝ) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) : ℝ :=
  gridL2Norm h v ^ 2 + μ * compactSliceEnergy h v w

/-- Unfolding identity for `stepSliceEnergy`. -/
theorem stepSliceEnergy_def (μ h : ℝ) (M : ℕ) [NeZero M] :
    stepSliceEnergy μ h (M := M) =
      fun v w ↦ gridL2Norm h v ^ 2 + μ * compactSliceEnergy h v w := by rfl

/-- Evaluation of `stepSliceEnergy`. -/
@[simp]
theorem stepSliceEnergy_apply (μ h : ℝ) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    stepSliceEnergy μ h v w = gridL2Norm h v ^ 2 + μ * compactSliceEnergy h v w := by rfl

/-- Nonnegativity of `stepSliceEnergy` for `0 ≤ μ` and `0 < h`. -/
theorem stepSliceEnergy_nonneg {μ h : ℝ} (hμ : 0 ≤ μ) (hh : 0 < h) {M : ℕ} [NeZero M]
    (v w : ZMod M → ℝ) : 0 ≤ stepSliceEnergy μ h v w := by
  rw [stepSliceEnergy_apply]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hμ (compactSliceEnergy_nonneg hh v w))

/-- Initial discrete energy $\|u_0\|^2 + \mu \, Q(u_0, w_0)$ associated with the resolved
fourth-order compact second difference $w_0$. -/
noncomputable def initialDiscreteEnergy (μ L : ℝ) (hL : 0 < L) {M : ℕ} [NeZero M]
    (u₀ : ZMod M → ℝ) : ℝ :=
  gridL2Norm (spatialStep L M) u₀ ^ 2 +
    μ * compactSliceEnergy (spatialStep L M) u₀ (compactSecondDiff L hL M u₀)

/-- Unfolding identity for `initialDiscreteEnergy`. -/
theorem initialDiscreteEnergy_def (μ L : ℝ) (hL : 0 < L) (M : ℕ) [NeZero M] :
    initialDiscreteEnergy μ L hL (M := M) =
      fun u₀ ↦
        gridL2Norm (spatialStep L M) u₀ ^ 2 +
          μ * compactSliceEnergy (spatialStep L M) u₀ (compactSecondDiff L hL M u₀) := by rfl

/-- Evaluation of `initialDiscreteEnergy`. -/
@[simp]
theorem initialDiscreteEnergy_apply (μ L : ℝ) (hL : 0 < L) {M : ℕ} [NeZero M]
    (u₀ : ZMod M → ℝ) :
    initialDiscreteEnergy μ L hL u₀ =
      gridL2Norm (spatialStep L M) u₀ ^ 2 +
        μ * compactSliceEnergy (spatialStep L M) u₀ (compactSecondDiff L hL M u₀) := by rfl

/-- Nonnegativity of `initialDiscreteEnergy` for `0 ≤ μ` and `0 < L`. -/
theorem initialDiscreteEnergy_nonneg {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) {M : ℕ} [NeZero M]
    (u₀ : ZMod M → ℝ) : 0 ≤ initialDiscreteEnergy μ L hL u₀ := by
  rw [initialDiscreteEnergy_apply, ← stepSliceEnergy_apply]
  exact stepSliceEnergy_nonneg hμ (spatialStep_pos hL M) u₀ _

/-- At time level `0`, `coarseEnergy` agrees with `initialDiscreteEnergy (u_c 0)` when `w_c 0`
satisfies the compact Padé second-difference relation. -/
theorem coarseEnergy_zero_eq_initialDiscreteEnergy (μ lam L T : ℝ) (hL : 0 < L) {M : ℕ}
    [NeZero M] (N_c : ℕ) {u_c w_c : ℕ → ZMod M → ℝ}
    (hw0 : ∀ p : ZMod M, w_c 0 p = secondDiffX (spatialStep L M) (u_c 0) p -
      (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w_c 0) p) :
    coarseEnergy μ lam L T N_c u_c w_c 0 = initialDiscreteEnergy μ L hL (u_c 0) := by
  have hw := (eq_compactSecondDiff_iff hL (u_c 0) (w_c 0)).mpr hw0
  rw [coarseEnergy_apply, initialDiscreteEnergy_apply, hw,
    Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, mul_zero, add_zero]

/-- At time level `0`, `fineEnergy` agrees with `initialDiscreteEnergy (u 0)` when `w 0`
satisfies the compact Padé second-difference relation. -/
theorem fineEnergy_zero_eq_initialDiscreteEnergy (μ lam L T : ℝ) (hL : 0 < L) {M : ℕ}
    [NeZero M] (N_c β_τ : ℕ) {u w : ℕ → ZMod M → ℝ}
    (hw0 : ∀ p : ZMod M, w 0 p = secondDiffX (spatialStep L M) (u 0) p -
      (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w 0) p) :
    fineEnergy μ lam L T N_c β_τ u w 0 = initialDiscreteEnergy μ L hL (u 0) := by
  have hw := (eq_compactSecondDiff_iff hL (u 0) (w 0)).mpr hw0
  rw [fineEnergy_apply, initialDiscreteEnergy_apply, hw,
    Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, mul_zero, add_zero]

private lemma timeAvg_zero {M : ℕ} (k : ℕ) :
    timeAvg (fun _ : ℕ ↦ (0 : ZMod M → ℝ)) k = 0 := by ext p; simp [timeAvg_apply]

private lemma timeDiff_zero (τ : ℝ) {M : ℕ} (k : ℕ) :
    timeDiff τ (fun _ : ℕ ↦ (0 : ZMod M → ℝ)) k = 0 := by ext p; simp [timeDiff_apply]

private lemma centerDiffX_zero (h : ℝ) {M : ℕ} :
    centerDiffX h (0 : ZMod M → ℝ) = 0 := by ext p; simp [centerDiffX_apply]

private lemma timeAvg_compactAux {h : ℝ} {M N k : ℕ} {u w : ℕ → ZMod M → ℝ}
    (hw : ∀ n ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      w n p = secondDiffX h (u n) p - (h ^ 2 / 12) * secondDiffX h (w n) p)
    (hk : k ∈ Finset.Icc 1 N) (p : ZMod M) :
    timeAvg w k p = secondDiffX h (timeAvg u k) p -
      (h ^ 2 / 12) * secondDiffX h (timeAvg w k) p + 0 := by
  rw [Finset.mem_Icc] at hk
  have h1 := hw k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩) p
  have h0 := hw (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) p
  simp only [secondDiffX_eq_threePoint, timeAvg_apply] at h1 h0 ⊢
  linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h0

private lemma gridInner_linearStepResidual_timeAvg (μ lam : ℝ) {h τ : ℝ} (hh : 0 < h)
    (hτ : τ ≠ 0) {M N : ℕ} [NeZero M] (a b u w : ℕ → ZMod M → ℝ)
    (hw : ∀ n ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      w n p = secondDiffX h (u n) p - (h ^ 2 / 12) * secondDiffX h (w n) p)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    gridInner h (linearStepResidual μ lam h τ a b u w k) (timeAvg u k) =
      (1 / (2 * τ)) *
          (stepSliceEnergy μ h (u k) (w k) - stepSliceEnergy μ h (u (k - 1)) (w (k - 1))) +
        lam * compactSliceEnergy h (timeAvg u k) (timeAvg w k) := by
  have hw' : ∀ n ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      w n p = secondDiffX h (u n) p - (h ^ 2 / 12) * secondDiffX h (w n) p +
        (0 : ℕ → ZMod M → ℝ) n p := fun n hn p ↦ by
    change _ = _ + (0 : ℝ); rw [add_zero]; exact hw n hn p
  have havg : ∀ p : ZMod M, timeAvg w k p = secondDiffX h (timeAvg u k) p -
      (h ^ 2 / 12) * secondDiffX h (timeAvg w k) p + (0 : ZMod M → ℝ) p :=
    fun p ↦ timeAvg_compactAux hw hk p
  have hres : linearStepResidual μ lam h τ a b u w k =
      timeDiff τ u k - μ • timeDiff τ w k + advectionPsi h (timeAvg a k) (timeAvg u k) -
        (h ^ 2 / 2) • advectionPsi h (timeAvg b k) (timeAvg u k) +
        centerDiffX h (timeAvg u k) - (h ^ 2 / 6) • centerDiffX h (timeAvg w k) -
        lam • timeAvg w k := by
    ext p; simp only [linearStepResidual_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  have hdt := gridInner_timeDiff_timeAvg hh.le hτ u k
  have hdt_w := gridInner_timeDiff_timeAvg_of_compactAux hh hτ hw' hk
  have hc_w := gridInner_centerDiffX_of_compactAux hh.ne' havg
  have hwu := gridInner_eq_of_compactAux hh havg
  change _ = _ + h ^ 2 / 12 * gridInner h (timeDiff τ w k) (timeAvg (fun _ ↦ 0) k) +
    gridInner h (timeDiff τ (fun _ ↦ 0) k) (timeAvg u k) at hdt_w
  rw [timeAvg_zero, timeDiff_zero, gridInner_zero_right, gridInner_zero_left, mul_zero,
    add_zero, add_zero] at hdt_w
  rw [centerDiffX_zero, gridInner_zero_right, gridInner_zero_left, mul_zero, add_zero] at hc_w
  rw [gridInner_zero_right, gridInner_zero_left, mul_zero, add_zero, add_zero] at hwu
  rw [hres, gridInner_sub_left, gridInner_sub_left, gridInner_add_left, gridInner_sub_left,
    gridInner_add_left, gridInner_sub_left, gridInner_smul_left, gridInner_smul_left,
    gridInner_smul_left, gridInner_smul_left, hdt, hdt_w, hc_w, hwu,
    gridInner_advectionPsi_self hh.ne', gridInner_advectionPsi_self hh.ne',
    gridInner_centerDiffX_self hh.ne']
  simp only [stepSliceEnergy_apply, compactSliceEnergy_apply]; ring

private lemma energy_eq_initial_of_residual {μ lam h τ : ℝ} (hh : 0 < h) (hτ : τ ≠ 0)
    {M N : ℕ} [NeZero M] {a b u w : ℕ → ZMod M → ℝ}
    (hres : ∀ n ∈ Finset.Icc 1 N, ∀ p : ZMod M, linearStepResidual μ lam h τ a b u w n p = 0)
    (hw : ∀ n ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      w n p = secondDiffX h (u n) p - (h ^ 2 / 12) * secondDiffX h (w n) p)
    {q : ℕ} (hq : q ∈ Finset.Icc 0 N) :
    stepSliceEnergy μ h (u q) (w q) +
        2 * lam * τ * ∑ n ∈ Finset.Icc 1 q, compactSliceEnergy h (timeAvg u n) (timeAvg w n) =
      stepSliceEnergy μ h (u 0) (w 0) := by
  have hstep : ∀ n ∈ Finset.Icc 1 N,
      stepSliceEnergy μ h (u n) (w n) - stepSliceEnergy μ h (u (n - 1)) (w (n - 1)) +
        2 * lam * τ * compactSliceEnergy h (timeAvg u n) (timeAvg w n) = 0 := by
    intro n hn
    have hid := gridInner_linearStepResidual_timeAvg μ lam hh hτ a b u w hw hn
    rw [show linearStepResidual μ lam h τ a b u w n = 0 from funext (hres n hn),
      gridInner_zero_left] at hid
    have hmul := congrArg (fun x ↦ (2 * τ) * x) hid.symm
    rw [mul_zero] at hmul
    have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτ
    calc
      _ = (2 * τ) * ((1 / (2 * τ)) *
          (stepSliceEnergy μ h (u n) (w n) - stepSliceEnergy μ h (u (n - 1)) (w (n - 1))) +
          lam * compactSliceEnergy h (timeAvg u n) (timeAvg w n)) := by field_simp
      _ = 0 := hmul
  induction q with
  | zero => simp
  | succ n ih =>
    have hq_le : n + 1 ≤ N := (Finset.mem_Icc.mp hq).2
    have hn : n + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hq_le⟩
    have hn0 : n ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs := hstep (n + 1) hn
    rw [Nat.add_sub_cancel] at hs
    rw [hsplit, Finset.sum_insert (by simp)]
    linarith [ih hn0]

/-- Discrete energy conservation for Step I: any Step I solution preserves `coarseEnergy`
identically across all coarse time levels `0 ≤ q ≤ N_c`. -/
theorem coarseEnergy_eq_initial {μ lam a L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {M N_c : ℕ} [NeZero M] (hNc : 0 < N_c) {φ : ℝ → ℝ} {u_c w_c : ℕ → ZMod M → ℝ}
    (hsol : IsStep1Solution μ lam a L T M N_c φ u_c w_c) :
    ∀ q ∈ Finset.Icc 0 N_c,
      coarseEnergy μ lam L T N_c u_c w_c q = coarseEnergy μ lam L T N_c u_c w_c 0 := by
  have hh := spatialStep_pos hL M
  have hτ : coarseTimeStep T N_c ≠ 0 := by
    rw [coarseTimeStep_apply]; exact (div_pos hT (Nat.cast_pos.mpr hNc)).ne'
  rw [isStep1Solution_iff, isNCDSolution_iff] at hsol
  intro q hq
  have hres : ∀ n ∈ Finset.Icc 1 N_c, ∀ p : ZMod M,
      linearStepResidual μ lam (spatialStep L M) (coarseTimeStep T N_c)
        u_c w_c u_c w_c n p = 0 := fun n hn p ↦ by
    simpa [linearStepResidual_apply, ncdStepResidual_apply] using hsol.1 n hn p
  have heq := energy_eq_initial_of_residual hh hτ hres hsol.2.1 hq
  rw [coarseEnergy_apply, coarseEnergy_apply, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty, mul_zero, add_zero]
  simpa only [stepSliceEnergy_apply] using heq

/-- Discrete energy conservation for Step III: any Step III solution preserves `fineEnergy`
identically across all fine time levels `0 ≤ k ≤ β_τ * N_c`. -/
theorem fineEnergy_eq_initial {μ lam a L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {M N_c β_τ : ℕ} [NeZero M] (hNc : 0 < N_c) (hβ : 0 < β_τ)
    {φ : ℝ → ℝ} {u_f w_f u w : ℕ → ZMod M → ℝ}
    (hsol : IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u w) :
    ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
      fineEnergy μ lam L T N_c β_τ u w k = fineEnergy μ lam L T N_c β_τ u w 0 := by
  have hh := spatialStep_pos hL M
  have hτ : fineTimeStep T N_c β_τ ≠ 0 := by
    rw [fineTimeStep_apply]; exact (div_pos hT (Nat.cast_pos.mpr (Nat.mul_pos hβ hNc))).ne'
  rw [isStep3Solution_iff] at hsol
  intro k hk
  have heq := energy_eq_initial_of_residual hh hτ hsol.1 hsol.2.1 hk
  rw [fineEnergy_apply, fineEnergy_apply, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty, mul_zero, add_zero]
  simpa only [stepSliceEnergy_apply] using heq

private lemma energy_lower_chain {μ lam h τ : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hh : 0 < h) (hτ : 0 ≤ τ) {M : ℕ} [NeZero M] (u w : ℕ → ZMod M → ℝ) (q : ℕ) :
    0 ≤ gridL2Norm h (u q) ^ 2 ∧
      gridL2Norm h (u q) ^ 2 ≤
        gridL2Norm h (u q) ^ 2 +
          μ * (gridH1Seminorm h (u q) ^ 2 + (h ^ 2 / 18) * gridL2Norm h (w q) ^ 2) +
          2 * lam * τ * ∑ n ∈ Finset.Icc 1 q,
            (gridH1Seminorm h (timeAvg u n) ^ 2 +
              (h ^ 2 / 18) * gridL2Norm h (timeAvg w n) ^ 2) ∧
      gridL2Norm h (u q) ^ 2 +
          μ * (gridH1Seminorm h (u q) ^ 2 + (h ^ 2 / 18) * gridL2Norm h (w q) ^ 2) +
          2 * lam * τ * ∑ n ∈ Finset.Icc 1 q,
            (gridH1Seminorm h (timeAvg u n) ^ 2 +
              (h ^ 2 / 18) * gridL2Norm h (timeAvg w n) ^ 2) ≤
        gridL2Norm h (u q) ^ 2 + μ * compactSliceEnergy h (u q) (w q) +
          2 * lam * τ * ∑ n ∈ Finset.Icc 1 q,
            compactSliceEnergy h (timeAvg u n) (timeAvg w n) := by
  have h1 : 0 ≤ μ * (gridH1Seminorm h (u q) ^ 2 + (h ^ 2 / 18) * gridL2Norm h (w q) ^ 2) := by
    positivity
  have h2 : 0 ≤ 2 * lam * τ * ∑ n ∈ Finset.Icc 1 q,
      (gridH1Seminorm h (timeAvg u n) ^ 2 + (h ^ 2 / 18) * gridL2Norm h (timeAvg w n) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hge_q := compactSliceEnergy_ge hh (u q) (w q)
  have hge_sum : ∑ n ∈ Finset.Icc 1 q,
      (gridH1Seminorm h (timeAvg u n) ^ 2 + (h ^ 2 / 18) * gridL2Norm h (timeAvg w n) ^ 2) ≤
      ∑ n ∈ Finset.Icc 1 q, compactSliceEnergy h (timeAvg u n) (timeAvg w n) :=
    Finset.sum_le_sum fun n _ ↦ compactSliceEnergy_ge hh (timeAvg u n) (timeAvg w n)
  exact ⟨sq_nonneg _, by linarith, add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left hge_q hμ) _)
    (mul_le_mul_of_nonneg_left hge_sum (by positivity))⟩

/-- Coercive lower-bound chain for `coarseEnergy` when `0 ≤ μ`, `0 ≤ lam`, `0 < L`, and
`0 ≤ T`. -/
theorem coarseEnergy_lower_bound {μ lam L T : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hT : 0 ≤ T) {M : ℕ} [NeZero M] (N_c : ℕ)
    (u_c w_c : ℕ → ZMod M → ℝ) (q : ℕ) :
    0 ≤ gridL2Norm (spatialStep L M) (u_c q) ^ 2 ∧
      gridL2Norm (spatialStep L M) (u_c q) ^ 2 ≤
        gridL2Norm (spatialStep L M) (u_c q) ^ 2 +
          μ * (gridH1Seminorm (spatialStep L M) (u_c q) ^ 2 +
            (spatialStep L M ^ 2 / 18) * gridL2Norm (spatialStep L M) (w_c q) ^ 2) +
          2 * lam * coarseTimeStep T N_c * ∑ n ∈ Finset.Icc 1 q,
            (gridH1Seminorm (spatialStep L M) (timeAvg u_c n) ^ 2 +
              (spatialStep L M ^ 2 / 18) *
                gridL2Norm (spatialStep L M) (timeAvg w_c n) ^ 2) ∧
      gridL2Norm (spatialStep L M) (u_c q) ^ 2 +
          μ * (gridH1Seminorm (spatialStep L M) (u_c q) ^ 2 +
            (spatialStep L M ^ 2 / 18) * gridL2Norm (spatialStep L M) (w_c q) ^ 2) +
          2 * lam * coarseTimeStep T N_c * ∑ n ∈ Finset.Icc 1 q,
            (gridH1Seminorm (spatialStep L M) (timeAvg u_c n) ^ 2 +
              (spatialStep L M ^ 2 / 18) *
                gridL2Norm (spatialStep L M) (timeAvg w_c n) ^ 2) ≤
        coarseEnergy μ lam L T N_c u_c w_c q := by
  rw [coarseEnergy_apply]
  exact energy_lower_chain hμ hlam (spatialStep_pos hL M)
    (by rw [coarseTimeStep_apply]; positivity) u_c w_c q

/-- Coercive lower-bound chain for `fineEnergy` when `0 ≤ μ`, `0 ≤ lam`, `0 < L`, and `0 ≤ T`.
-/
theorem fineEnergy_lower_bound {μ lam L T : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hT : 0 ≤ T) {M : ℕ} [NeZero M] (N_c β_τ : ℕ)
    (u w : ℕ → ZMod M → ℝ) (k : ℕ) :
    0 ≤ gridL2Norm (spatialStep L M) (u k) ^ 2 ∧
      gridL2Norm (spatialStep L M) (u k) ^ 2 ≤
        gridL2Norm (spatialStep L M) (u k) ^ 2 +
          μ * (gridH1Seminorm (spatialStep L M) (u k) ^ 2 +
            (spatialStep L M ^ 2 / 18) * gridL2Norm (spatialStep L M) (w k) ^ 2) +
          2 * lam * fineTimeStep T N_c β_τ * ∑ n ∈ Finset.Icc 1 k,
            (gridH1Seminorm (spatialStep L M) (timeAvg u n) ^ 2 +
              (spatialStep L M ^ 2 / 18) *
                gridL2Norm (spatialStep L M) (timeAvg w n) ^ 2) ∧
      gridL2Norm (spatialStep L M) (u k) ^ 2 +
          μ * (gridH1Seminorm (spatialStep L M) (u k) ^ 2 +
            (spatialStep L M ^ 2 / 18) * gridL2Norm (spatialStep L M) (w k) ^ 2) +
          2 * lam * fineTimeStep T N_c β_τ * ∑ n ∈ Finset.Icc 1 k,
            (gridH1Seminorm (spatialStep L M) (timeAvg u n) ^ 2 +
              (spatialStep L M ^ 2 / 18) *
                gridL2Norm (spatialStep L M) (timeAvg w n) ^ 2) ≤
        fineEnergy μ lam L T N_c β_τ u w k := by
  rw [fineEnergy_apply]
  exact energy_lower_chain hμ hlam (spatialStep_pos hL M)
    (by rw [fineTimeStep_apply]; positivity) u w k

private lemma apriori_bounds_of_slice_le {μ L E₀ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {M : ℕ} [NeZero M] {v w : ZMod M → ℝ}
    (hle : gridL2Norm (spatialStep L M) v ^ 2 +
      μ * (gridH1Seminorm (spatialStep L M) v ^ 2 +
        (spatialStep L M ^ 2 / 18) * gridL2Norm (spatialStep L M) w ^ 2) ≤ E₀) :
    let h := spatialStep L M
    gridL2Norm h v ≤ Real.sqrt E₀ ∧
      gridH1Seminorm h v ≤ Real.sqrt (E₀ / μ) ∧
      h * gridL2Norm h w ≤ Real.sqrt (18 * E₀ / μ) ∧
      gridMaxNorm v ≤
        (1 / Real.sqrt L) * Real.sqrt E₀ + (Real.sqrt L / 2) * Real.sqrt (E₀ / μ) := by
  set h := spatialStep L M
  have hl2_sq : gridL2Norm h v ^ 2 ≤ E₀ := by
    have hnn : 0 ≤ μ * (gridH1Seminorm h v ^ 2 + (h ^ 2 / 18) * gridL2Norm h w ^ 2) := by
      positivity
    linarith
  have hh1_sq : gridH1Seminorm h v ^ 2 ≤ E₀ / μ := by
    rw [le_div_iff₀ hμ]
    have hnn : 0 ≤ gridL2Norm h v ^ 2 + μ * ((h ^ 2 / 18) * gridL2Norm h w ^ 2) := by positivity
    linarith
  have hw_sq : (h * gridL2Norm h w) ^ 2 ≤ 18 * E₀ / μ := by
    rw [le_div_iff₀ hμ, mul_pow]
    have hnn : 0 ≤ gridL2Norm h v ^ 2 + μ * gridH1Seminorm h v ^ 2 := by positivity
    linarith
  have hl2 := Real.le_sqrt_of_sq_le hl2_sq
  have hh1 := Real.le_sqrt_of_sq_le hh1_sq
  have hw := Real.le_sqrt_of_sq_le hw_sq
  have hmax : gridMaxNorm v ≤
      (1 / Real.sqrt L) * Real.sqrt E₀ + (Real.sqrt L / 2) * Real.sqrt (E₀ / μ) :=
    (gridMaxNorm_le_l2_add_h1 hL v).trans (add_le_add
      (mul_le_mul_of_nonneg_left hl2 (by positivity))
      (mul_le_mul_of_nonneg_left hh1 (by positivity)))
  exact ⟨hl2, hh1, hw, hmax⟩

/-- Uniform a priori $L^2$, $H^1$, scaled second-difference, and $L^\infty$ bounds for any
Step I solution in terms of the initial discrete energy, independent of $T$ and $N_c$. -/
theorem step1_apriori_bounds {μ lam a L T : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hT : 0 < T) {M N_c : ℕ} [NeZero M] (hNc : 0 < N_c)
    {φ : ℝ → ℝ} {u_c w_c : ℕ → ZMod M → ℝ}
    (hsol : IsStep1Solution μ lam a L T M N_c φ u_c w_c) :
    let E₀ := initialDiscreteEnergy μ L hL (sampleSpatial a L M φ)
    let h := spatialStep L M
    ∀ q ∈ Finset.Icc 0 N_c,
      gridL2Norm h (u_c q) ≤ Real.sqrt E₀ ∧
        gridH1Seminorm h (u_c q) ≤ Real.sqrt (E₀ / μ) ∧
        h * gridL2Norm h (w_c q) ≤ Real.sqrt (18 * E₀ / μ) ∧
        gridMaxNorm (u_c q) ≤
          (1 / Real.sqrt L) * Real.sqrt E₀ + (Real.sqrt L / 2) * Real.sqrt (E₀ / μ) := by
  intro E₀ h q hq
  have hcons := coarseEnergy_eq_initial hL hT hNc hsol q hq
  rw [isStep1Solution_iff, isNCDSolution_iff] at hsol
  have hu0 : u_c 0 = sampleSpatial a L M φ := funext fun p ↦ by
    rw [sampleSpatial_apply]; exact hsol.2.2 p
  have hzero := coarseEnergy_zero_eq_initialDiscreteEnergy μ lam L T hL N_c
    (hsol.2.1 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N_c⟩))
  rw [hu0] at hzero
  have hlow := (coarseEnergy_lower_bound hμ.le hlam hL hT.le N_c u_c w_c q).2.2
  have hτ : 0 ≤ coarseTimeStep T N_c := by rw [coarseTimeStep_apply]; positivity
  have hsum_nn : 0 ≤ 2 * lam * coarseTimeStep T N_c * ∑ n ∈ Finset.Icc 1 q,
      (gridH1Seminorm h (timeAvg u_c n) ^ 2 + (h ^ 2 / 18) * gridL2Norm h (timeAvg w_c n) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact apriori_bounds_of_slice_le hμ hL (by linarith [hcons, hzero, hlow, hsum_nn])

/-- Uniform a priori $L^2$, $H^1$, scaled second-difference, and $L^\infty$ bounds for any
Step III solution in terms of the initial discrete energy, independent of $T$, $N_c$, and
$\beta_\tau$. -/
theorem step3_apriori_bounds {μ lam a L T : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hT : 0 < T) {M N_c β_τ : ℕ} [NeZero M] (hNc : 0 < N_c) (hβ : 0 < β_τ)
    {φ : ℝ → ℝ} {u_f w_f u w : ℕ → ZMod M → ℝ}
    (hsol : IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u w) :
    let E₀ := initialDiscreteEnergy μ L hL (sampleSpatial a L M φ)
    let h := spatialStep L M
    ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
      gridL2Norm h (u k) ≤ Real.sqrt E₀ ∧
        gridH1Seminorm h (u k) ≤ Real.sqrt (E₀ / μ) ∧
        h * gridL2Norm h (w k) ≤ Real.sqrt (18 * E₀ / μ) ∧
        gridMaxNorm (u k) ≤
          (1 / Real.sqrt L) * Real.sqrt E₀ + (Real.sqrt L / 2) * Real.sqrt (E₀ / μ) := by
  intro E₀ h k hk
  have hcons := fineEnergy_eq_initial hL hT hNc hβ hsol k hk
  rw [isStep3Solution_iff] at hsol
  have hu0 : u 0 = sampleSpatial a L M φ := funext fun p ↦ by
    rw [sampleSpatial_apply]; exact hsol.2.2 p
  have hzero := fineEnergy_zero_eq_initialDiscreteEnergy μ lam L T hL N_c β_τ
    (hsol.2.1 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩))
  rw [hu0] at hzero
  have hlow := (fineEnergy_lower_bound hμ.le hlam hL hT.le N_c β_τ u w k).2.2
  have hτ : 0 ≤ fineTimeStep T N_c β_τ := by rw [fineTimeStep_apply]; positivity
  have hsum_nn : 0 ≤ 2 * lam * fineTimeStep T N_c β_τ * ∑ n ∈ Finset.Icc 1 k,
      (gridH1Seminorm h (timeAvg u n) ^ 2 + (h ^ 2 / 18) * gridL2Norm h (timeAvg w n) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact apriori_bounds_of_slice_le hμ hL (by linarith [hcons, hzero, hlow, hsum_nn])

/-! ### 3. Step I unconditional existence and conditional uniqueness -/

private lemma compactSecondDiff_inner_eq {L : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    (v : ZMod M → ℝ) :
    gridInner (spatialStep L M) (compactSecondDiff L hL M v) v =
        -compactSliceEnergy (spatialStep L M) v (compactSecondDiff L hL M v) ∧
      gridInner (spatialStep L M) (centerDiffX (spatialStep L M) (compactSecondDiff L hL M v)) v =
        0 := by
  set h := spatialStep L M; set w := compactSecondDiff L hL M v
  have hh := spatialStep_pos hL M
  have hw : ∀ p : ZMod M, w p = secondDiffX h v p -
      (h ^ 2 / 12) * secondDiffX h w p + (0 : ZMod M → ℝ) p := fun p ↦ by
    rw [Pi.zero_apply, add_zero]; exact (eq_compactSecondDiff_iff hL v w).mp rfl p
  have hwv := gridInner_eq_of_compactAux hh hw
  have hcw := gridInner_centerDiffX_of_compactAux hh.ne' hw
  rw [gridInner_zero_right, gridInner_zero_left, mul_zero, add_zero, add_zero] at hwv
  rw [centerDiffX_zero, gridInner_zero_right, gridInner_zero_left, mul_zero, add_zero] at hcw
  exact ⟨by rw [compactSliceEnergy_apply]; linarith, hcw⟩

private lemma exists_step1_next {μ lam L τ : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hτ : 0 < τ) {M : ℕ} [NeZero M] (u_prev w_prev r_q : ZMod M → ℝ) :
    ∃ v : ZMod M → ℝ,
      let h := spatialStep L M
      let w := compactSecondDiff L hL M v
      ∀ p : ZMod M,
        (2 / τ) * (v p - u_prev p) - μ * (2 / τ) * (w p - w_prev p) +
          advectionPsi h v v p - (h ^ 2 / 2) * advectionPsi h w v p +
          centerDiffX h v p - (h ^ 2 / 6) * centerDiffX h w p - lam * w p = r_q p := by
  set h := spatialStep L M; have hh : 0 < h := spatialStep_pos hL M
  let F : (ZMod M → ℝ) → (ZMod M → ℝ) := fun v p ↦
    let w := compactSecondDiff L hL M v
    (2 / τ) * (v p - u_prev p) - μ * (2 / τ) * (w p - w_prev p) +
      advectionPsi h v v p - (h ^ 2 / 2) * advectionPsi h w v p +
      centerDiffX h v p - (h ^ 2 / 6) * centerDiffX h w p - lam * w p - r_q p
  let P : EuclideanSpace ℝ (ZMod M) → EuclideanSpace ℝ (ZMod M) :=
    fun ξ ↦ WithLp.toLp 2 (F ξ.ofLp)
  have hF_cont : Continuous F := by
    have hcomp := (compactSecondDiff L hL M).continuous_of_finiteDimensional
    refine continuous_pi fun p ↦ ?_
    have hw_coord : ∀ q : ZMod M,
        Continuous (fun v : ZMod M → ℝ ↦ compactSecondDiff L hL M v q) :=
      fun q ↦ (continuous_apply q).comp hcomp
    simp only [F, advectionPsi_apply, centerDiffX_apply]; fun_prop
  have hP_cont : Continuous P :=
    (PiLp.continuous_toLp 2 _).comp (hF_cont.comp (PiLp.continuous_ofLp 2 _))
  have hinner_eq : ∀ ξ η : EuclideanSpace ℝ (ZMod M),
      inner ℝ ξ η = (1 / h) * gridInner h ξ.ofLp η.ofLp := fun ξ η ↦ by
    rw [PiLp.inner_apply, gridInner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hh_ne : h ≠ 0 := hh.ne'
    have hsum : ∑ i : ZMod M, η.ofLp i * ξ.ofLp i = ∑ i : ZMod M, ξ.ofLp i * η.ofLp i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum]; field_simp
  have hnorm_sq : ∀ ξ : EuclideanSpace ℝ (ZMod M),
      gridL2Norm h ξ.ofLp ^ 2 = h * ‖ξ‖ ^ 2 := fun ξ ↦ by
    rw [gridL2Norm_sq hh.le, gridInner_apply, PiLp.norm_sq_eq_of_L2]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hnorm : ∀ ξ : EuclideanSpace ℝ (ZMod M),
      gridL2Norm h ξ.ofLp = Real.sqrt h * ‖ξ‖ := fun ξ ↦ by
    have h1 : gridL2Norm h ξ.ofLp ^ 2 = (Real.sqrt h * ‖ξ‖) ^ 2 := by
      rw [hnorm_sq, mul_pow, Real.sq_sqrt hh.le]
    have hl : 0 ≤ gridL2Norm h ξ.ofLp := gridL2Norm_nonneg h _
    have hr : 0 ≤ Real.sqrt h * ‖ξ‖ := mul_nonneg (Real.sqrt_nonneg h) (norm_nonneg ξ)
    nlinarith
  let B := (2 / τ) * gridL2Norm h u_prev + (2 * μ / τ) * gridL2Norm h w_prev + gridL2Norm h r_q
  let c := 2 / τ; let b := B / Real.sqrt h
  have hc : 0 < c := div_pos two_pos hτ
  have hcoerc : ∀ ξ : EuclideanSpace ℝ (ZMod M), c * ‖ξ‖ ^ 2 - b * ‖ξ‖ ≤ inner ℝ (P ξ) ξ := by
    intro ξ; set v := ξ.ofLp; set w := compactSecondDiff L hL M v
    obtain ⟨hwv, hcw⟩ := compactSecondDiff_inner_eq hL v
    have hF_split : F v = (2 / τ) • (v - u_prev) - (μ * (2 / τ)) • (w - w_prev) +
        advectionPsi h v v - (h ^ 2 / 2) • advectionPsi h w v +
        centerDiffX h v - (h ^ 2 / 6) • centerDiffX h w - lam • w - r_q := by
      ext p; simp only [F, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hgrid_F : gridInner h (F v) v =
        (2 / τ) * (gridL2Norm h v ^ 2 - gridInner h u_prev v) +
          (2 * μ / τ) * (compactSliceEnergy h v w + gridInner h w_prev v) +
          lam * compactSliceEnergy h v w - gridInner h r_q v := by
      rw [hF_split, gridInner_sub_left, gridInner_sub_left, gridInner_sub_left,
        gridInner_add_left, gridInner_sub_left, gridInner_add_left, gridInner_sub_left,
        gridInner_smul_left, gridInner_smul_left, gridInner_smul_left, gridInner_smul_left,
        gridInner_smul_left, gridInner_sub_left, gridInner_sub_left, gridInner_comm h v,
        ← gridL2Norm_sq hh.le v, hwv, hcw, gridInner_advectionPsi_self hh.ne',
        gridInner_advectionPsi_self hh.ne', gridInner_centerDiffX_self hh.ne']
      ring
    have hcs1 := (abs_le.mp (abs_gridInner_le hh.le u_prev v)).2
    have hcs2 := (abs_le.mp (abs_gridInner_le hh.le w_prev v)).1
    have hcs3 := (abs_le.mp (abs_gridInner_le hh.le r_q v)).2
    have hcs_slice := compactSliceEnergy_nonneg hh v w
    have hgrid_lb : (2 / τ) * gridL2Norm h v ^ 2 - B * gridL2Norm h v ≤ gridInner h (F v) v := by
      rw [hgrid_F]; have hp1 : 0 ≤ 2 * μ / τ := by positivity
      have hp2 : 0 ≤ 2 / τ := by positivity
      nlinarith
    rw [hinner_eq (P ξ) ξ]
    change c * ‖ξ‖ ^ 2 - b * ‖ξ‖ ≤ (1 / h) * gridInner h (F v) v
    have hh_ne : h ≠ 0 := hh.ne'
    have hsqrt_ne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    have hdiv : (1 / h) * ((2 / τ) * gridL2Norm h v ^ 2 - B * gridL2Norm h v) =
        c * ‖ξ‖ ^ 2 - b * ‖ξ‖ := by
      rw [hnorm_sq, hnorm]; dsimp only [c, b]
      have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
      calc
        (1 / h) * ((2 / τ) * (h * ‖ξ‖ ^ 2) - B * (Real.sqrt h * ‖ξ‖)) =
            (2 / τ) * ‖ξ‖ ^ 2 - (B * (Real.sqrt h / h)) * ‖ξ‖ := by
          field_simp [hh_ne]
        _ = (2 / τ) * ‖ξ‖ ^ 2 - (B / Real.sqrt h) * ‖ξ‖ := by
          rw [show B * (Real.sqrt h / h) = B / Real.sqrt h by
            rw [← mul_div_assoc, div_eq_div_iff hh_ne hsqrt_ne, mul_assoc, ← sq, hsq, mul_comm]]
    exact hdiv.symm.trans_le (mul_le_mul_of_nonneg_left hgrid_lb (one_div_nonneg.mpr hh.le))
  obtain ⟨ξ, _, hPξ⟩ := exists_zero_of_quadratic_inner_lower_bound hP_cont hc
    (lt_add_one (max 0 (b / c))) hcoerc
  refine ⟨ξ.ofLp, fun p ↦ ?_⟩
  have hp0 : F ξ.ofLp p = 0 := congrArg (fun x : EuclideanSpace ℝ (ZMod M) ↦ x.ofLp p) hPξ
  dsimp only [F] at hp0; linarith

/-- Unconditional existence of a solution to the perturbed Step I nonlinear compact difference
scheme for any initial perturbation `ζ` and discrete midpoint source `r`. -/
theorem exists_perturbedStep1Solution {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (a : ℝ) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {M N_c : ℕ} [NeZero M] (hNc : 0 < N_c)
    (φ : ℝ → ℝ) (ζ : ZMod M → ℝ) (r : ℕ → ZMod M → ℝ) :
    ∃ u_c w_c : ℕ → ZMod M → ℝ,
      IsPerturbedStep1Solution μ lam a L T M N_c φ ζ r u_c w_c := by
  have hτ : 0 < coarseTimeStep T N_c := by
    rw [coarseTimeStep_apply]; exact div_pos hT (Nat.cast_pos.mpr hNc)
  set τ_c := coarseTimeStep T N_c
  let step : ∀ q : ℕ, { pair : (ZMod M → ℝ) × (ZMod M → ℝ) //
      pair.2 = compactSecondDiff L hL M pair.1 } := fun q ↦ Nat.rec
    ⟨(fun p ↦ φ (spatialNode a L M p) + ζ p,
      compactSecondDiff L hL M (fun p ↦ φ (spatialNode a L M p) + ζ p)), rfl⟩
    (fun n prev ↦
      let v := Classical.choose
        (exists_step1_next hμ hlam hL hτ prev.1.1 prev.1.2 (r (n + 1)))
      ⟨((2 : ℝ) • v - prev.1.1, (2 : ℝ) • compactSecondDiff L hL M v - prev.1.2), by
        rw [map_sub, map_smul, prev.2]⟩) q
  refine ⟨fun q ↦ (step q).1.1, fun q ↦ (step q).1.2, ?_⟩
  rw [isPerturbedStep1Solution_iff]
  refine ⟨fun q hq p ↦ ?_, fun q _ p ↦ (eq_compactSecondDiff_iff hL _ _).mp (step q).2 p,
    fun _ ↦ rfl⟩
  rw [Finset.mem_Icc] at hq
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = n + 1 := ⟨q - 1, (Nat.sub_add_cancel hq.1).symm⟩
  let prev := step n
  let v := Classical.choose (exists_step1_next hμ hlam hL hτ prev.1.1 prev.1.2 (r (n + 1)))
  have hv := Classical.choose_spec
    (exists_step1_next hμ hlam hL hτ prev.1.1 prev.1.2 (r (n + 1))) p
  have hu1 : (step (n + 1)).1.1 = (2 : ℝ) • v - prev.1.1 := rfl
  have hw1 : (step (n + 1)).1.2 = (2 : ℝ) • compactSecondDiff L hL M v - prev.1.2 := rfl
  have hu_mid : timeAvg (fun k ↦ (step k).1.1) (n + 1) = v := funext fun j ↦ by
    rw [timeAvg_apply, Nat.add_sub_cancel, hu1]; simp [smul_eq_mul]; ring
  have hw_mid : timeAvg (fun k ↦ (step k).1.2) (n + 1) = compactSecondDiff L hL M v :=
    funext fun j ↦ by rw [timeAvg_apply, Nat.add_sub_cancel, hw1]; simp [smul_eq_mul]; ring
  have hu_dt : timeDiff τ_c (fun k ↦ (step k).1.1) (n + 1) p =
      (2 / τ_c) * (v p - prev.1.1 p) := by
    rw [timeDiff_apply, Nat.add_sub_cancel, hu1]; simp [smul_eq_mul]; ring
  have hw_dt : timeDiff τ_c (fun k ↦ (step k).1.2) (n + 1) p =
      (2 / τ_c) * (compactSecondDiff L hL M v p - prev.1.2 p) := by
    rw [timeDiff_apply, Nat.add_sub_cancel, hw1]; simp [smul_eq_mul]; ring
  rw [ncdStepResidual_apply, hu_dt, hw_dt, hu_mid, hw_mid]
  linear_combination hv

/-- Unconditional existence of a solution to the homogeneous Step I nonlinear compact
difference scheme. -/
theorem exists_step1Solution {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (a : ℝ) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {M N_c : ℕ} [NeZero M] (hNc : 0 < N_c)
    (φ : ℝ → ℝ) :
    ∃ u_c w_c : ℕ → ZMod M → ℝ, IsStep1Solution μ lam a L T M N_c φ u_c w_c := by
  obtain ⟨u_c, w_c, hsol⟩ :=
    exists_perturbedStep1Solution (M := M) hμ hlam a hL hT hNc φ 0 (fun _ _ ↦ 0)
  rw [isPerturbedStep1Solution_iff] at hsol
  exact ⟨u_c, w_c, (isStep1Solution_iff μ lam a L T M N_c φ u_c w_c).mpr
    ((isNCDSolution_iff μ lam a L (coarseTimeStep T N_c) M N_c φ u_c w_c).mpr
      ⟨hsol.1, hsol.2.1, fun p ↦ by simpa using hsol.2.2 p⟩)⟩

private lemma stepSliceEnergy_timeAvg_le {μ h : ℝ} (hμ : 0 ≤ μ) (hh : 0 < h)
    {M : ℕ} [NeZero M] (v w : ℕ → ZMod M → ℝ) (q : ℕ) :
    stepSliceEnergy μ h (timeAvg v q) (timeAvg w q) ≤
      (1 / 2 : ℝ) * (stepSliceEnergy μ h (v q) (w q) +
        stepSliceEnergy μ h (v (q - 1)) (w (q - 1))) := by
  let dv : ZMod M → ℝ := fun p ↦ (1 / 2 : ℝ) * (v q p - v (q - 1) p)
  let dw : ZMod M → ℝ := fun p ↦ (1 / 2 : ℝ) * (w q p - w (q - 1) p)
  have hdiff_l2 : ∀ a : ℕ → ZMod M → ℝ,
      gridL2Norm h (timeAvg a q) ^ 2 +
        gridL2Norm h (fun p ↦ (1 / 2 : ℝ) * (a q p - a (q - 1) p)) ^ 2 =
      (1 / 2 : ℝ) * (gridL2Norm h (a q) ^ 2 + gridL2Norm h (a (q - 1)) ^ 2) := fun a ↦ by
    simp only [gridL2Norm_sq hh.le, gridInner_apply, timeAvg_apply]
    have hpt : ∀ p : ZMod M, ((1 / 2 : ℝ) * (a q p + a (q - 1) p)) *
        ((1 / 2 : ℝ) * (a q p + a (q - 1) p)) +
        ((1 / 2 : ℝ) * (a q p - a (q - 1) p)) * ((1 / 2 : ℝ) * (a q p - a (q - 1) p)) =
        (1 / 2 : ℝ) * (a q p * a q p + a (q - 1) p * a (q - 1) p) := fun p ↦ by ring
    calc
      h * ∑ p, ((1 / 2 : ℝ) * (a q p + a (q - 1) p)) * ((1 / 2 : ℝ) * (a q p + a (q - 1) p)) +
          h * ∑ p, ((1 / 2 : ℝ) * (a q p - a (q - 1) p)) *
            ((1 / 2 : ℝ) * (a q p - a (q - 1) p)) =
          h * ∑ p, (((1 / 2 : ℝ) * (a q p + a (q - 1) p)) *
            ((1 / 2 : ℝ) * (a q p + a (q - 1) p)) +
            ((1 / 2 : ℝ) * (a q p - a (q - 1) p)) * ((1 / 2 : ℝ) * (a q p - a (q - 1) p))) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
      _ = h * ∑ p, (1 / 2 : ℝ) * (a q p * a q p + a (q - 1) p * a (q - 1) p) := by
        congr 1; exact Finset.sum_congr rfl fun p _ ↦ hpt p
      _ = (1 / 2 : ℝ) * (h * ∑ p, a q p * a q p + h * ∑ p, a (q - 1) p * a (q - 1) p) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have hdiff_h1 : ∀ a : ℕ → ZMod M → ℝ,
      gridH1Seminorm h (timeAvg a q) ^ 2 +
        gridH1Seminorm h (fun p ↦ (1 / 2 : ℝ) * (a q p - a (q - 1) p)) ^ 2 =
      (1 / 2 : ℝ) * (gridH1Seminorm h (a q) ^ 2 + gridH1Seminorm h (a (q - 1)) ^ 2) := fun a ↦ by
    simp only [gridH1Seminorm_sq hh.le, gridH1Inner_apply, backwardDiffX_apply, timeAvg_apply]
    have hpt : ∀ p : ZMod M, ((1 / h) * ((1 / 2 : ℝ) * (a q p + a (q - 1) p) -
        (1 / 2 : ℝ) * (a q (p - 1) + a (q - 1) (p - 1)))) *
        ((1 / h) * ((1 / 2 : ℝ) * (a q p + a (q - 1) p) -
          (1 / 2 : ℝ) * (a q (p - 1) + a (q - 1) (p - 1)))) +
        ((1 / h) * ((1 / 2 : ℝ) * (a q p - a (q - 1) p) -
          (1 / 2 : ℝ) * (a q (p - 1) - a (q - 1) (p - 1)))) *
        ((1 / h) * ((1 / 2 : ℝ) * (a q p - a (q - 1) p) -
          (1 / 2 : ℝ) * (a q (p - 1) - a (q - 1) (p - 1)))) =
        (1 / 2 : ℝ) * (((1 / h) * (a q p - a q (p - 1))) * ((1 / h) * (a q p - a q (p - 1))) +
          ((1 / h) * (a (q - 1) p - a (q - 1) (p - 1))) *
            ((1 / h) * (a (q - 1) p - a (q - 1) (p - 1)))) := fun p ↦ by ring
    calc
      h * ∑ p, ((1 / h) * ((1 / 2 : ℝ) * (a q p + a (q - 1) p) -
          (1 / 2 : ℝ) * (a q (p - 1) + a (q - 1) (p - 1)))) *
          ((1 / h) * ((1 / 2 : ℝ) * (a q p + a (q - 1) p) -
            (1 / 2 : ℝ) * (a q (p - 1) + a (q - 1) (p - 1)))) +
          h * ∑ p, ((1 / h) * ((1 / 2 : ℝ) * (a q p - a (q - 1) p) -
            (1 / 2 : ℝ) * (a q (p - 1) - a (q - 1) (p - 1)))) *
          ((1 / h) * ((1 / 2 : ℝ) * (a q p - a (q - 1) p) -
            (1 / 2 : ℝ) * (a q (p - 1) - a (q - 1) (p - 1)))) =
          h * ∑ p, (((1 / h) * ((1 / 2 : ℝ) * (a q p + a (q - 1) p) -
            (1 / 2 : ℝ) * (a q (p - 1) + a (q - 1) (p - 1)))) *
            ((1 / h) * ((1 / 2 : ℝ) * (a q p + a (q - 1) p) -
              (1 / 2 : ℝ) * (a q (p - 1) + a (q - 1) (p - 1)))) +
            ((1 / h) * ((1 / 2 : ℝ) * (a q p - a (q - 1) p) -
              (1 / 2 : ℝ) * (a q (p - 1) - a (q - 1) (p - 1)))) *
            ((1 / h) * ((1 / 2 : ℝ) * (a q p - a (q - 1) p) -
              (1 / 2 : ℝ) * (a q (p - 1) - a (q - 1) (p - 1))))) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
      _ = h * ∑ p, (1 / 2 : ℝ) * (((1 / h) * (a q p - a q (p - 1))) *
          ((1 / h) * (a q p - a q (p - 1))) +
          ((1 / h) * (a (q - 1) p - a (q - 1) (p - 1))) *
            ((1 / h) * (a (q - 1) p - a (q - 1) (p - 1)))) := by
        congr 1; exact Finset.sum_congr rfl fun p _ ↦ hpt p
      _ = (1 / 2 : ℝ) * (h * ∑ p, ((1 / h) * (a q p - a q (p - 1))) *
            ((1 / h) * (a q p - a q (p - 1))) +
          h * ∑ p, ((1 / h) * (a (q - 1) p - a (q - 1) (p - 1))) *
            ((1 / h) * (a (q - 1) p - a (q - 1) (p - 1)))) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have hid : compactSliceEnergy h (timeAvg v q) (timeAvg w q) + compactSliceEnergy h dv dw =
      (1 / 2 : ℝ) * (compactSliceEnergy h (v q) (w q) +
        compactSliceEnergy h (v (q - 1)) (w (q - 1))) := by
    simp only [compactSliceEnergy_apply]
    linear_combination hdiff_h1 v + (h ^ 2 / 12) * hdiff_l2 w - (h ^ 4 / 144) * hdiff_h1 w
  have hc : compactSliceEnergy h (timeAvg v q) (timeAvg w q) ≤
      (1 / 2 : ℝ) * (compactSliceEnergy h (v q) (w q) +
        compactSliceEnergy h (v (q - 1)) (w (q - 1))) := by
    linarith [compactSliceEnergy_nonneg hh dv dw]
  rw [stepSliceEnergy_apply, stepSliceEnergy_apply, stepSliceEnergy_apply]
  linarith [gridL2Norm_timeAvg_sq_le hh.le v q, mul_le_mul_of_nonneg_left hc hμ]

/-- Explicit coarse-grid stability growth rate constant depending solely on `μ`, `L`, and an
initial energy upper bound `E₀`. -/
noncomputable def step1StabilityRate (μ L E₀ : ℝ) : ℝ :=
  5 / 4 + (1 / 6) * (Real.sqrt (E₀ / μ) / Real.sqrt L +
    (1 / 2) * (1 + 19 / μ) *
      ((3 / Real.sqrt L + Real.sqrt L / 2) * Real.sqrt E₀ +
        (3 * Real.sqrt L / 2) * Real.sqrt (E₀ / μ)))

/-- Unfolding identity for `step1StabilityRate`. -/
theorem step1StabilityRate_def (μ L : ℝ) :
    step1StabilityRate μ L = fun E₀ ↦
      5 / 4 + (1 / 6) * (Real.sqrt (E₀ / μ) / Real.sqrt L +
        (1 / 2) * (1 + 19 / μ) *
          ((3 / Real.sqrt L + Real.sqrt L / 2) * Real.sqrt E₀ +
            (3 * Real.sqrt L / 2) * Real.sqrt (E₀ / μ))) := by rfl

/-- Evaluation of `step1StabilityRate`. -/
@[simp]
theorem step1StabilityRate_apply (μ L E₀ : ℝ) :
    step1StabilityRate μ L E₀ =
      5 / 4 + (1 / 6) * (Real.sqrt (E₀ / μ) / Real.sqrt L +
        (1 / 2) * (1 + 19 / μ) *
          ((3 / Real.sqrt L + Real.sqrt L / 2) * Real.sqrt E₀ +
            (3 * Real.sqrt L / 2) * Real.sqrt (E₀ / μ))) := by rfl

/-- Strict positivity of `step1StabilityRate μ L E₀` for `0 < μ`. -/
theorem step1StabilityRate_pos {μ : ℝ} (hμ : 0 < μ) (L E₀ : ℝ) :
    0 < step1StabilityRate μ L E₀ := by
  rw [step1StabilityRate_apply]; positivity

private lemma abs_gridInner_mul_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (a b c : ZMod M → ℝ) :
    |gridInner h (fun p ↦ a p * b p) c| ≤ gridMaxNorm c * gridL2Norm h a * gridL2Norm h b := by
  have hab : |gridInner h (fun p ↦ a p * b p) c| ≤
      gridMaxNorm c * gridInner h (fun p ↦ |a p|) (fun p ↦ |b p|) := by
    rw [gridInner_apply, gridInner_apply, abs_mul, abs_of_nonneg hh]
    have hsum : |∑ p : ZMod M, (a p * b p) * c p| ≤
        ∑ p : ZMod M, gridMaxNorm c * (|a p| * |b p|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul, abs_mul, mul_comm (gridMaxNorm c)]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_gridMaxNorm c p) (by positivity)
    rw [← Finset.mul_sum] at hsum
    exact (mul_le_mul_of_nonneg_left hsum hh).trans_eq (by ring)
  have hcs := abs_gridInner_le hh (fun p ↦ |a p|) (fun p ↦ |b p|)
  have ha : gridL2Norm h (fun p ↦ |a p|) = gridL2Norm h a := by
    simp only [gridL2Norm_apply, gridInner_apply, abs_mul_abs_self]
  have hb : gridL2Norm h (fun p ↦ |b p|) = gridL2Norm h b := by
    simp only [gridL2Norm_apply, gridInner_apply, abs_mul_abs_self]
  rw [ha, hb] at hcs
  have hle := (le_abs_self (gridInner h (fun p ↦ |a p|) (fun p ↦ |b p|))).trans hcs
  nlinarith [gridMaxNorm_nonneg c]

private lemma abs_gridInner_advectionPsi_le {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M]
    (v uAvg eAvg : ZMod M → ℝ) :
    |gridInner h (advectionPsi h v uAvg) eAvg| ≤
      (1 / 3 : ℝ) * (gridMaxNorm eAvg * gridL2Norm h v * gridL2Norm h (centerDiffX h uAvg) +
        gridMaxNorm uAvg * gridL2Norm h v * gridL2Norm h (centerDiffX h eAvg)) := by
  have hexp : advectionPsi h v uAvg = (1 / 3 : ℝ) •
      ((fun p ↦ v p * centerDiffX h uAvg p) + centerDiffX h (fun p ↦ v p * uAvg p)) := by
    ext p; simp [advectionPsi_apply]
  rw [hexp, gridInner_smul_left, gridInner_add_left,
    gridInner_centerDiffX_skew hh.ne' (fun p ↦ v p * uAvg p) eAvg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  have h1 := abs_gridInner_mul_le hh.le v (centerDiffX h uAvg) eAvg
  have h2 : |gridInner h (fun p ↦ v p * uAvg p) (centerDiffX h eAvg)| ≤
      gridMaxNorm uAvg * gridL2Norm h v * gridL2Norm h (centerDiffX h eAvg) := by
    have heq : gridInner h (fun p ↦ v p * uAvg p) (centerDiffX h eAvg) =
        gridInner h (fun p ↦ v p * centerDiffX h eAvg p) uAvg := by
      simp only [gridInner_apply]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact abs_gridInner_mul_le hh.le v (centerDiffX h eAvg) uAvg
  have htri : |gridInner h (fun p ↦ v p * centerDiffX h uAvg p) eAvg +
      -gridInner h (fun p ↦ v p * uAvg p) (centerDiffX h eAvg)| ≤
      |gridInner h (fun p ↦ v p * centerDiffX h uAvg p) eAvg| +
      |gridInner h (fun p ↦ v p * uAvg p) (centerDiffX h eAvg)| := by
    simpa only [← abs_neg (gridInner h (fun p ↦ v p * uAvg p) (centerDiffX h eAvg))] using
      abs_add_le _ (-gridInner h (fun p ↦ v p * uAvg p) (centerDiffX h eAvg))
  nlinarith

private lemma step1_advection_rhs_bound {μ L E₀ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {M : ℕ} [NeZero M] {uAvg eAvg sAvg : ZMod M → ℝ}
    (hu_l2 : gridL2Norm (spatialStep L M) uAvg ≤ Real.sqrt E₀)
    (hu_h1 : gridH1Seminorm (spatialStep L M) uAvg ≤ Real.sqrt (E₀ / μ)) :
    let h := spatialStep L M
    let S := stepSliceEnergy μ h eAvg sAvg
    |gridInner h (advectionPsi h eAvg uAvg) eAvg| +
        (h ^ 2 / 2) * |gridInner h (advectionPsi h sAvg uAvg) eAvg| ≤
      2 * (step1StabilityRate μ L E₀ - 5 / 4) * S := by
  set h := spatialStep L M; have hh := spatialStep_pos hL M
  set A := gridL2Norm h eAvg; set B := gridH1Seminorm h eAvg
  set C := h * gridL2Norm h sAvg; set S := stepSliceEnergy μ h eAvg sAvg
  have hu_max : gridMaxNorm uAvg ≤
      (1 / Real.sqrt L) * Real.sqrt E₀ + (Real.sqrt L / 2) * Real.sqrt (E₀ / μ) :=
    (gridMaxNorm_le_l2_add_h1 hL uAvg).trans (add_le_add
      (mul_le_mul_of_nonneg_left hu_l2 (by positivity))
      (mul_le_mul_of_nonneg_left hu_h1 (by positivity)))
  have hge := compactSliceEnergy_ge hh eAvg sAvg
  have hS_nn := stepSliceEnergy_nonneg hμ.le hh eAvg sAvg
  have hA_sq : A ^ 2 ≤ S := by
    rw [show S = stepSliceEnergy μ h eAvg sAvg from rfl, stepSliceEnergy_apply]
    linarith [mul_nonneg hμ.le (compactSliceEnergy_nonneg hh eAvg sAvg)]
  have hB_sq : B ^ 2 ≤ (1 / μ) * S := by
    rw [one_div_mul_eq_div, le_div_iff₀ hμ, show S = stepSliceEnergy μ h eAvg sAvg from rfl,
      stepSliceEnergy_apply]
    nlinarith [sq_nonneg A, show 0 ≤ (h ^ 2 / 18) * gridL2Norm h sAvg ^ 2 by positivity]
  have hC_sq : C ^ 2 ≤ (18 / μ) * S := by
    rw [mul_pow, show S = stepSliceEnergy μ h eAvg sAvg from rfl, stepSliceEnergy_apply,
      mul_comm (18 / μ), ← mul_div_assoc, le_div_iff₀ hμ]
    nlinarith [sq_nonneg A, sq_nonneg B]
  have hAB : A * B ≤ (1 / 2) * (1 + 19 / μ) * S := by
    have h1 : (1 / μ) * S ≤ (19 / μ) * S :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hμ.le) hS_nn
    nlinarith [sq_nonneg (A - B)]
  have hAC : A * C ≤ (1 / 2) * (1 + 19 / μ) * S := by
    have h1 : (18 / μ) * S ≤ (19 / μ) * S :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hμ.le) hS_nn
    nlinarith [sq_nonneg (A - C)]
  have hBC : B * C ≤ (1 / 2) * (1 + 19 / μ) * S := by
    have h1 : (1 / μ) * S + (18 / μ) * S = (19 / μ) * S := by ring
    nlinarith [sq_nonneg (B - C)]
  have hmε : gridMaxNorm eAvg ≤ (1 / Real.sqrt L) * A + (Real.sqrt L / 2) * B :=
    gridMaxNorm_le_l2_add_h1 hL eAvg
  have hc_u1 : gridL2Norm h (centerDiffX h uAvg) ≤ Real.sqrt (E₀ / μ) :=
    (gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le uAvg).trans hu_h1
  have hc_e1 : gridL2Norm h (centerDiffX h eAvg) ≤ B :=
    gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le eAvg
  have hc_u2 : h * gridL2Norm h (centerDiffX h uAvg) ≤ 2 * Real.sqrt E₀ := by
    have h1 := (gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le uAvg).trans
      (gridH1Seminorm_le_two_div_step_gridL2Norm hh uAvg)
    have hh_ne : h ≠ 0 := hh.ne'
    have hmul := mul_le_mul_of_nonneg_left h1 hh.le
    change h * gridL2Norm h (centerDiffX h uAvg) ≤ h * ((2 / h) * gridL2Norm h uAvg) at hmul
    have h2 : h * gridL2Norm h (centerDiffX h uAvg) ≤ 2 * gridL2Norm h uAvg :=
      hmul.trans_eq (by field_simp [hh_ne])
    linarith
  have hc_e2 : h * gridL2Norm h (centerDiffX h eAvg) ≤ 2 * A := by
    have h1 := (gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le eAvg).trans
      (gridH1Seminorm_le_two_div_step_gridL2Norm hh eAvg)
    have hh_ne : h ≠ 0 := hh.ne'
    have hmul := mul_le_mul_of_nonneg_left h1 hh.le
    change h * gridL2Norm h (centerDiffX h eAvg) ≤ h * ((2 / h) * A) at hmul
    exact hmul.trans_eq (by field_simp [hh_ne])
  have hψ1 := abs_gridInner_advectionPsi_le hh eAvg uAvg eAvg
  have hψ2 := abs_gridInner_advectionPsi_le hh sAvg uAvg eAvg
  have h_b1 : |gridInner h (advectionPsi h eAvg uAvg) eAvg| ≤ (1 / 3 : ℝ) *
      ((Real.sqrt (E₀ / μ) / Real.sqrt L) * S +
        ((1 / Real.sqrt L) * Real.sqrt E₀ + Real.sqrt L * Real.sqrt (E₀ / μ)) *
          ((1 / 2) * (1 + 19 / μ) * S)) := by
    have hmεA : gridMaxNorm eAvg * A ≤
        (1 / Real.sqrt L) * S + (Real.sqrt L / 2) * ((1 / 2) * (1 + 19 / μ) * S) := by
      have h1 := mul_le_mul_of_nonneg_right hmε (gridL2Norm_nonneg h eAvg)
      rw [add_mul, mul_assoc, ← sq, mul_assoc] at h1
      change gridMaxNorm eAvg * A ≤ 1 / Real.sqrt L * A ^ 2 + Real.sqrt L / 2 * (B * A) at h1
      rw [mul_comm B A] at h1
      exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hA_sq (by positivity))
        (mul_le_mul_of_nonneg_left hAB (by positivity)))
    have hm1 := mul_le_mul hmεA hc_u1 (gridL2Norm_nonneg h _) (by positivity)
    have hAe : A * gridL2Norm h (centerDiffX h eAvg) ≤ (1 / 2) * (1 + 19 / μ) * S :=
      (mul_le_mul_of_nonneg_left hc_e1 (gridL2Norm_nonneg h eAvg)).trans hAB
    have hm2 := mul_le_mul hu_max hAe (mul_nonneg (gridL2Norm_nonneg h _)
      (gridL2Norm_nonneg h _)) (by positivity)
    rw [← mul_assoc] at hm2
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact hψ1.trans (hsum.trans_eq (by ring))
  have h_b2 : (h ^ 2 / 2) * |gridInner h (advectionPsi h sAvg uAvg) eAvg| ≤
      (1 / 3 : ℝ) * (((2 / Real.sqrt L + Real.sqrt L / 2) * Real.sqrt E₀ +
        (Real.sqrt L / 2) * Real.sqrt (E₀ / μ)) * ((1 / 2) * (1 + 19 / μ) * S)) := by
    have hC_nn : 0 ≤ C := mul_nonneg hh.le (gridL2Norm_nonneg h sAvg)
    have hmεC : gridMaxNorm eAvg * C ≤
        (1 / Real.sqrt L + Real.sqrt L / 2) * ((1 / 2) * (1 + 19 / μ) * S) := by
      have h1 := mul_le_mul_of_nonneg_right hmε hC_nn
      rw [add_mul, mul_assoc, mul_assoc] at h1
      exact (h1.trans (add_le_add (mul_le_mul_of_nonneg_left hAC (by positivity))
        (mul_le_mul_of_nonneg_left hBC (by positivity)))).trans_eq (by ring)
    have ht1 := mul_le_mul hmεC hc_u2
      (mul_nonneg hh.le (gridL2Norm_nonneg h _)) (by positivity)
    have hCe : C * (h * gridL2Norm h (centerDiffX h eAvg)) ≤
        2 * ((1 / 2) * (1 + 19 / μ) * S) := by
      have h1 := mul_le_mul_of_nonneg_left hc_e2 hC_nn
      exact h1.trans (by linarith [hAC])
    have ht2 := mul_le_mul hu_max hCe
      (mul_nonneg hC_nn (mul_nonneg hh.le (gridL2Norm_nonneg h _))) (by positivity)
    rw [← mul_assoc] at ht2
    have hmul := mul_le_mul_of_nonneg_left hψ2 (by positivity : 0 ≤ h ^ 2 / 2)
    have hdist : (h ^ 2 / 2) * ((1 / 3 : ℝ) *
        (gridMaxNorm eAvg * gridL2Norm h sAvg * gridL2Norm h (centerDiffX h uAvg) +
          gridMaxNorm uAvg * gridL2Norm h sAvg * gridL2Norm h (centerDiffX h eAvg))) =
        (1 / 6 : ℝ) * (gridMaxNorm eAvg * C * (h * gridL2Norm h (centerDiffX h uAvg)) +
          gridMaxNorm uAvg * C * (h * gridL2Norm h (centerDiffX h eAvg))) := by ring
    have hsum := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    exact (hmul.trans_eq hdist).trans (hsum.trans_eq (by ring))
  have hr : (1 / 3 : ℝ) * ((Real.sqrt (E₀ / μ) / Real.sqrt L) * S +
      ((1 / Real.sqrt L) * Real.sqrt E₀ + Real.sqrt L * Real.sqrt (E₀ / μ)) *
        ((1 / 2) * (1 + 19 / μ) * S)) +
      (1 / 3 : ℝ) * (((2 / Real.sqrt L + Real.sqrt L / 2) * Real.sqrt E₀ +
        (Real.sqrt L / 2) * Real.sqrt (E₀ / μ)) * ((1 / 2) * (1 + 19 / μ) * S)) =
      2 * (step1StabilityRate μ L E₀ - 5 / 4) * S := by
    rw [step1StabilityRate_apply]; ring
  linarith

/-- One-step energy inequality for the Step I perturbation difference system relative to a Step I
solution with initial discrete energy bounded by `E₀`. -/
theorem step1_perturbation_energy_step {μ lam a L T E₀ : ℝ}
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (hL : 0 < L) (hT : 0 < T) {M N_c : ℕ} [NeZero M]
    (hNc : 0 < N_c) {φ : ℝ → ℝ} {u_c w_c : ℕ → ZMod M → ℝ}
    (hsol : IsStep1Solution μ lam a L T M N_c φ u_c w_c)
    (hE₀ : initialDiscreteEnergy μ L hL (sampleSpatial a L M φ) ≤ E₀)
    {ζ : ZMod M → ℝ} {r ε_c σ_c : ℕ → ZMod M → ℝ}
    (hpert : IsStep1PerturbationDiff μ lam L T M N_c u_c w_c ζ r ε_c σ_c)
    {q : ℕ} (hq : q ∈ Finset.Icc 1 N_c) :
    let h := spatialStep L M
    let τ_c := coarseTimeStep T N_c
    (1 / (2 * τ_c)) *
        (stepSliceEnergy μ h (ε_c q) (σ_c q) -
          stepSliceEnergy μ h (ε_c (q - 1)) (σ_c (q - 1))) ≤
      step1StabilityRate μ L E₀ *
          (stepSliceEnergy μ h (ε_c q) (σ_c q) +
            stepSliceEnergy μ h (ε_c (q - 1)) (σ_c (q - 1))) +
        (1 / 2 : ℝ) * gridL2Norm h (r q) ^ 2 := by
  have hh : 0 < spatialStep L M := spatialStep_pos hL M
  have hτ : coarseTimeStep T N_c ≠ 0 := by
    rw [coarseTimeStep_apply]; exact (div_pos hT (Nat.cast_pos.mpr hNc)).ne'
  set h := spatialStep L M; set τ_c := coarseTimeStep T N_c
  rw [isStep1PerturbationDiff_iff] at hpert
  let uAvg := timeAvg u_c q; let wAvg := timeAvg w_c q
  let eAvg := timeAvg ε_c q; let sAvg := timeAvg σ_c q
  have hu_add : timeAvg (fun n j ↦ u_c n j + ε_c n j) q = uAvg + eAvg := funext fun p ↦ by
    simp only [timeAvg_apply, Pi.add_apply, uAvg, eAvg]; ring
  have hw_add : timeAvg (fun n j ↦ w_c n j + σ_c n j) q = wAvg + sAvg := funext fun p ↦ by
    simp only [timeAvg_apply, Pi.add_apply, wAvg, sAvg]; ring
  have hbilin : ∀ a₁ a₂ b₁ b₂ : ZMod M → ℝ,
      advectionPsi h (a₁ + a₂) (b₁ + b₂) - advectionPsi h a₁ b₁ =
        advectionPsi h (a₁ + a₂) b₂ + advectionPsi h a₂ b₁ := fun a₁ a₂ b₁ b₂ ↦ by
    ext p; simp only [advectionPsi_apply, centerDiffX_apply, Pi.add_apply, Pi.sub_apply]; ring
  have hres_eq : r q = timeDiff τ_c ε_c q - μ • timeDiff τ_c σ_c q +
      advectionPsi h (uAvg + eAvg) eAvg + advectionPsi h eAvg uAvg -
      (h ^ 2 / 2) • (advectionPsi h (wAvg + sAvg) eAvg + advectionPsi h sAvg uAvg) +
      centerDiffX h eAvg - (h ^ 2 / 6) • centerDiffX h sAvg - lam • sAvg := by
    ext p
    have hp := (hpert.1 q hq p).symm
    have hb1 := congrFun (hbilin uAvg eAvg uAvg eAvg) p
    have hb2 := congrFun (hbilin wAvg sAvg uAvg eAvg) p
    rw [hu_add, hw_add] at hp
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hb1 hb2 ⊢
    linear_combination hp + hb1 - (h ^ 2 / 2) * hb2
  have hσ_aux : ∀ n ∈ Finset.Icc 0 N_c, ∀ p : ZMod M,
      σ_c n p = secondDiffX h (ε_c n) p - (h ^ 2 / 12) * secondDiffX h (σ_c n) p +
        (0 : ℕ → ZMod M → ℝ) n p := fun n hn p ↦ by
    change _ = _ + (0 : ℝ); rw [add_zero]; exact hpert.2.1 n hn p
  have hσ_avg : ∀ p : ZMod M, sAvg p = secondDiffX h eAvg p -
      (h ^ 2 / 12) * secondDiffX h sAvg p + (0 : ZMod M → ℝ) p :=
    fun p ↦ timeAvg_compactAux hpert.2.1 hq p
  have hdt := gridInner_timeDiff_timeAvg hh.le hτ ε_c q
  have hdt_σ := gridInner_timeDiff_timeAvg_of_compactAux hh hτ hσ_aux hq
  have hc_σ := gridInner_centerDiffX_of_compactAux hh.ne' hσ_avg
  have hσε := gridInner_eq_of_compactAux hh hσ_avg
  change _ = _ + h ^ 2 / 12 * gridInner h (timeDiff τ_c σ_c q) (timeAvg (fun _ ↦ 0) q) +
    gridInner h (timeDiff τ_c (fun _ ↦ 0) q) eAvg at hdt_σ
  rw [timeAvg_zero, timeDiff_zero, gridInner_zero_right, gridInner_zero_left, mul_zero,
    add_zero, add_zero] at hdt_σ
  rw [centerDiffX_zero, gridInner_zero_right, gridInner_zero_left, mul_zero, add_zero] at hc_σ
  rw [gridInner_zero_right, gridInner_zero_left, mul_zero, add_zero, add_zero] at hσε
  have hid : (1 / (2 * τ_c)) *
      (stepSliceEnergy μ h (ε_c q) (σ_c q) - stepSliceEnergy μ h (ε_c (q - 1)) (σ_c (q - 1))) +
      lam * compactSliceEnergy h eAvg sAvg =
      gridInner h (r q) eAvg - gridInner h (advectionPsi h eAvg uAvg) eAvg +
        (h ^ 2 / 2) * gridInner h (advectionPsi h sAvg uAvg) eAvg := by
    have hr_in := congrArg (fun f ↦ gridInner h f eAvg) hres_eq
    rw [gridInner_sub_left, gridInner_sub_left, gridInner_add_left, gridInner_sub_left,
      gridInner_add_left, gridInner_add_left, gridInner_sub_left, gridInner_smul_left,
      gridInner_smul_left, gridInner_smul_left, gridInner_smul_left, gridInner_add_left,
      hdt, hdt_σ, hc_σ, hσε, gridInner_advectionPsi_self hh.ne',
      gridInner_advectionPsi_self hh.ne', gridInner_centerDiffX_self hh.ne'] at hr_in
    simp only [stepSliceEnergy_apply, compactSliceEnergy_apply, eAvg, sAvg] at hr_in ⊢
    linear_combination -hr_in
  have hq_mem : q ∈ Finset.Icc 0 N_c := by rw [Finset.mem_Icc] at hq ⊢; omega
  have hq1_mem : q - 1 ∈ Finset.Icc 0 N_c := by rw [Finset.mem_Icc] at hq ⊢; omega
  have hap := step1_apriori_bounds hμ hlam hL hT hNc hsol
  have hu_l2 : gridL2Norm h uAvg ≤ Real.sqrt E₀ := by
    have ha : uAvg = (1 / 2 : ℝ) • (u_c q + u_c (q - 1)) := funext fun p ↦ by
      simp only [uAvg, timeAvg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [ha, gridL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [gridL2Norm_add_le hh.le (u_c q) (u_c (q - 1)), (hap q hq_mem).1,
      (hap (q - 1) hq1_mem).1, Real.sqrt_le_sqrt hE₀]
  have hu_h1 : gridH1Seminorm h uAvg ≤ Real.sqrt (E₀ / μ) := by
    have ha : uAvg = (1 / 2 : ℝ) • (u_c q + u_c (q - 1)) := funext fun p ↦ by
      simp only [uAvg, timeAvg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [ha, gridH1Seminorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [gridH1Seminorm_add_le hh.le (u_c q) (u_c (q - 1)), (hap q hq_mem).2.1,
      (hap (q - 1) hq1_mem).2.1, Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hE₀ hμ.le)]
  have hadv := step1_advection_rhs_bound (eAvg := eAvg) (sAvg := sAvg) hμ hL hu_l2 hu_h1
  set S := stepSliceEnergy μ h eAvg sAvg
  have h_r : gridInner h (r q) eAvg ≤ (1 / 2 : ℝ) * gridL2Norm h (r q) ^ 2 + (1 / 2 : ℝ) * S := by
    have hA_sq : gridL2Norm h eAvg ^ 2 ≤ S := by
      rw [show S = stepSliceEnergy μ h eAvg sAvg from rfl, stepSliceEnergy_apply]
      linarith [mul_nonneg hμ.le (compactSliceEnergy_nonneg hh eAvg sAvg)]
    nlinarith [(le_abs_self _).trans (abs_gridInner_le hh.le (r q) eAvg),
      sq_nonneg (gridL2Norm h (r q) - gridL2Norm h eAvg)]
  have hlam_nn := mul_nonneg hlam (compactSliceEnergy_nonneg hh eAvg sAvg)
  have hrhs : (1 / (2 * τ_c)) *
      (stepSliceEnergy μ h (ε_c q) (σ_c q) - stepSliceEnergy μ h (ε_c (q - 1)) (σ_c (q - 1))) ≤
      2 * (step1StabilityRate μ L E₀ - 1) * S + (1 / 2 : ℝ) * gridL2Norm h (r q) ^ 2 := by
    have h1 := neg_le_abs (gridInner h (advectionPsi h eAvg uAvg) eAvg)
    have h2 := mul_le_mul_of_nonneg_left
      (le_abs_self (gridInner h (advectionPsi h sAvg uAvg) eAvg)) (by positivity : 0 ≤ h ^ 2 / 2)
    linarith
  have hS_avg := stepSliceEnergy_timeAvg_le hμ.le hh ε_c σ_c q
  have hR_nn : 0 ≤ step1StabilityRate μ L E₀ - 1 := by
    rw [step1StabilityRate_apply]
    have h1 : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have h2 : 0 ≤ (1 / 6 : ℝ) * (Real.sqrt (E₀ / μ) / Real.sqrt L +
        (1 / 2) * (1 + 19 / μ) *
          ((3 / Real.sqrt L + Real.sqrt L / 2) * Real.sqrt E₀ +
            (3 * Real.sqrt L / 2) * Real.sqrt (E₀ / μ))) := by positivity
    linarith
  have hS_pair_nn : 0 ≤ stepSliceEnergy μ h (ε_c q) (σ_c q) +
      stepSliceEnergy μ h (ε_c (q - 1)) (σ_c (q - 1)) :=
    add_nonneg (stepSliceEnergy_nonneg hμ.le hh _ _) (stepSliceEnergy_nonneg hμ.le hh _ _)
  linarith [mul_le_mul_of_nonneg_left (show 2 * S ≤
    stepSliceEnergy μ h (ε_c q) (σ_c q) + stepSliceEnergy μ h (ε_c (q - 1)) (σ_c (q - 1)) by
    linarith) hR_nn]

/-- Uniqueness of solutions to the Step I scheme under the explicit coarse time-step condition
`2 * step1StabilityRate μ L E₀ * coarseTimeStep T N_c < 1`. -/
theorem step1Solution_unique {μ lam a L T E₀ : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hT : 0 < T) {M N_c : ℕ} [NeZero M] (hNc : 0 < N_c) (φ : ℝ → ℝ)
    (hE₀ : initialDiscreteEnergy μ L hL (sampleSpatial a L M φ) ≤ E₀)
    (hstep : 2 * step1StabilityRate μ L E₀ * coarseTimeStep T N_c < 1)
    {u₁ w₁ u₂ w₂ : ℕ → ZMod M → ℝ}
    (hsol₁ : IsStep1Solution μ lam a L T M N_c φ u₁ w₁)
    (hsol₂ : IsStep1Solution μ lam a L T M N_c φ u₂ w₂) :
    ∀ q ∈ Finset.Icc 0 N_c, ∀ p : ZMod M, u₁ q p = u₂ q p ∧ w₁ q p = w₂ q p := by
  have hh := spatialStep_pos hL M
  have hτ : 0 < coarseTimeStep T N_c := by
    rw [coarseTimeStep_apply]; exact div_pos hT (Nat.cast_pos.mpr hNc)
  set h := spatialStep L M; set τ_c := coarseTimeStep T N_c
  let ε_c : ℕ → ZMod M → ℝ := fun q p ↦ u₂ q p - u₁ q p
  let σ_c : ℕ → ZMod M → ℝ := fun q p ↦ w₂ q p - w₁ q p
  have hs1 := (isStep1Solution_iff _ _ _ _ _ _ _ _ _ _).mp hsol₁
  have hs2 := (isStep1Solution_iff _ _ _ _ _ _ _ _ _ _).mp hsol₂
  rw [isNCDSolution_iff] at hs1 hs2
  have hpert : IsStep1PerturbationDiff μ lam L T M N_c u₁ w₁ 0 0 ε_c σ_c := by
    rw [isStep1PerturbationDiff_iff]
    refine ⟨fun q hq p ↦ ?_, fun q hq p ↦ ?_, fun p ↦ ?_⟩
    · have hu_sum : (fun n j ↦ u₁ n j + ε_c n j) = u₂ := funext fun n ↦ funext fun j ↦ by
        simp [ε_c]
      have hw_sum : (fun n j ↦ w₁ n j + σ_c n j) = w₂ := funext fun n ↦ funext fun j ↦ by
        simp [σ_c]
      rw [hu_sum, hw_sum]
      have h1 := hs1.1 q hq p; have h2 := hs2.1 q hq p
      simp only [ncdStepResidual_apply, timeDiff_apply, centerDiffX_apply,
        timeAvg_apply] at h1 h2 ⊢
      change _ = 0; linear_combination h2 - h1
    · have h1 := hs1.2.1 q hq p; have h2 := hs2.2.1 q hq p
      simp only [secondDiffX_eq_threePoint] at h1 h2 ⊢
      change w₂ q p - w₁ q p = _; linear_combination h2 - h1
    · simp only [ε_c, Pi.zero_apply, hs1.2.2 p, hs2.2.2 p, sub_self]
  have hS0 : stepSliceEnergy μ h (ε_c 0) (σ_c 0) = 0 := by
    have hε0 : ε_c 0 = 0 := funext fun p ↦ by simp [ε_c, hs1.2.2 p, hs2.2.2 p]
    have hσ0 : σ_c 0 = compactSecondDiff L hL M (ε_c 0) :=
      (eq_compactSecondDiff_iff hL _ _).mpr (((isStep1PerturbationDiff_iff _ _ _ _ _ _
        _ _ _ _ _ _).mp hpert).2.1 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N_c⟩))
    rw [hσ0, hε0, map_zero, stepSliceEnergy_apply, compactSliceEnergy_apply]; simp
  have hS_zero : ∀ q ∈ Finset.Icc 0 N_c, stepSliceEnergy μ h (ε_c q) (σ_c q) = 0 := by
    intro q hq; induction q with
    | zero => exact hS0
    | succ n ih =>
      have hq_le : n + 1 ≤ N_c := (Finset.mem_Icc.mp hq).2
      have hn : n + 1 ∈ Finset.Icc 1 N_c := Finset.mem_Icc.mpr ⟨by omega, hq_le⟩
      have hn0 : n ∈ Finset.Icc 0 N_c := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hs := step1_perturbation_energy_step hμ hlam hL hT hNc hsol₁ hE₀ hpert hn
      simp only [Nat.add_sub_cancel, Pi.zero_apply, gridInner_zero_left, gridL2Norm_apply,
        Real.sqrt_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero] at hs
      rw [ih hn0, sub_zero, add_zero] at hs
      have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * τ_c)
      have h2τ : (2 * τ_c) * ((1 / (2 * τ_c)) * stepSliceEnergy μ h (ε_c (n + 1)) (σ_c (n + 1))) =
          stepSliceEnergy μ h (ε_c (n + 1)) (σ_c (n + 1)) := by
        have hτ_ne := hτ.ne'; field_simp
      rw [h2τ] at hmul
      have hpos : 0 < 1 - 2 * step1StabilityRate μ L E₀ * τ_c := by linarith
      have hnn := stepSliceEnergy_nonneg hμ.le hh (ε_c (n + 1)) (σ_c (n + 1))
      nlinarith
  intro q hq p
  have hSq := hS_zero q hq; rw [stepSliceEnergy_apply] at hSq
  have hnn_c := mul_nonneg hμ.le (compactSliceEnergy_nonneg hh (ε_c q) (σ_c q))
  have hεq : ε_c q = 0 := (gridL2Norm_eq_zero_iff hh (ε_c q)).mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hσq : σ_c q = compactSecondDiff L hL M (ε_c q) :=
    (eq_compactSecondDiff_iff hL _ _).mpr (((isStep1PerturbationDiff_iff _ _ _ _ _ _
      _ _ _ _ _ _).mp hpert).2.1 q hq)
  rw [hεq, map_zero] at hσq
  exact ⟨(sub_eq_zero.mp (congrFun hεq p)).symm, (sub_eq_zero.mp (congrFun hσq p)).symm⟩

/-- Existence and step-size-conditional uniqueness of the Step I coarse-grid solution. -/
theorem existsUnique_step1Solution {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (a : ℝ) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {M N_c : ℕ} [NeZero M] (hNc : 0 < N_c)
    (φ : ℝ → ℝ)
    (hstep : 2 * step1StabilityRate μ L
      (initialDiscreteEnergy μ L hL (sampleSpatial a L M φ)) *
      coarseTimeStep T N_c < 1) :
    (∃ u_c w_c : ℕ → ZMod M → ℝ, IsStep1Solution μ lam a L T M N_c φ u_c w_c) ∧
      ∀ u₁ w₁ u₂ w₂ : ℕ → ZMod M → ℝ,
        IsStep1Solution μ lam a L T M N_c φ u₁ w₁ →
        IsStep1Solution μ lam a L T M N_c φ u₂ w₂ →
        ∀ q ∈ Finset.Icc 0 N_c, ∀ p : ZMod M, u₁ q p = u₂ q p ∧ w₁ q p = w₂ q p :=
  ⟨exists_step1Solution hμ hlam a hL hT hNc φ,
    fun _ _ _ _ h₁ h₂ ↦ step1Solution_unique hμ hlam hL hT hNc φ le_rfl hstep h₁ h₂⟩

/-! ### 4. Step III perturbation energy step and unconditional unique solvability -/

/-- Unconditional one-step energy inequality for the Step III perturbation difference system
without any time-step restriction. -/
theorem step3_perturbation_energy_step {μ lam L T : ℝ} (hlam : 0 ≤ lam)
    (hL : 0 < L) (hT : 0 < T) {M N_c β_τ : ℕ} [NeZero M] (hNc : 0 < N_c) (hβ : 0 < β_τ)
    {u_f w_f : ℕ → ZMod M → ℝ} {ζ : ZMod M → ℝ} {r_hat ε σ : ℕ → ZMod M → ℝ}
    (hpert : IsStep3PerturbationDiff μ lam L T M N_c β_τ u_f w_f ζ r_hat ε σ)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (fineGridCount N_c β_τ)) :
    let h := spatialStep L M
    let τ_f := fineTimeStep T N_c β_τ
    (1 / (2 * τ_f)) *
        (stepSliceEnergy μ h (ε k) (σ k) - stepSliceEnergy μ h (ε (k - 1)) (σ (k - 1))) ≤
      gridInner h (r_hat k) (timeAvg ε k) := by
  have hh := spatialStep_pos hL M
  have hτ : fineTimeStep T N_c β_τ ≠ 0 := by
    rw [fineTimeStep_apply]; exact (div_pos hT (Nat.cast_pos.mpr (Nat.mul_pos hβ hNc))).ne'
  rw [isStep3PerturbationDiff_iff] at hpert
  have hid := gridInner_linearStepResidual_timeAvg μ lam hh hτ u_f w_f ε σ hpert.2.1 hk
  rw [show linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ)
    u_f w_f ε σ k = r_hat k from funext (hpert.1 k hk)] at hid
  linarith [mul_nonneg hlam (compactSliceEnergy_nonneg hh (timeAvg ε k) (timeAvg σ k))]

private lemma existsUnique_step3_next {μ lam L τ : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hL : 0 < L) (hτ : 0 < τ) {M : ℕ} [NeZero M] (u_f_mid w_f_mid rhs_k : ZMod M → ℝ) :
    ∃! v : ZMod M → ℝ,
      let h := spatialStep L M
      let w := compactSecondDiff L hL M v
      ∀ p : ZMod M,
        (1 / τ) * v p - (μ / τ) * w p + (1 / 2 : ℝ) * advectionPsi h u_f_mid v p -
          (h ^ 2 / 4) * advectionPsi h w_f_mid v p + (1 / 2 : ℝ) * centerDiffX h v p -
          (h ^ 2 / 12) * centerDiffX h w p - (lam / 2) * w p = rhs_k p := by
  set h := spatialStep L M; have hh := spatialStep_pos hL M
  let T_lin : (ZMod M → ℝ) →ₗ[ℝ] (ZMod M → ℝ) :=
    { toFun := fun v p ↦
        let w := compactSecondDiff L hL M v
        (1 / τ) * v p - (μ / τ) * w p + (1 / 2 : ℝ) * advectionPsi h u_f_mid v p -
          (h ^ 2 / 4) * advectionPsi h w_f_mid v p + (1 / 2 : ℝ) * centerDiffX h v p -
          (h ^ 2 / 12) * centerDiffX h w p - (lam / 2) * w p
      map_add' := fun v₁ v₂ ↦ funext fun p ↦ by
        simp only [map_add, advectionPsi_apply, centerDiffX_apply, Pi.add_apply]; ring
      map_smul' := fun c v ↦ funext fun p ↦ by
        simp only [map_smul, advectionPsi_apply, centerDiffX_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hT_inner : ∀ v : ZMod M → ℝ, gridInner h (T_lin v) v =
      (1 / τ) * gridL2Norm h v ^ 2 +
        (μ / τ + lam / 2) * compactSliceEnergy h v (compactSecondDiff L hL M v) := by
    intro v; set w := compactSecondDiff L hL M v
    obtain ⟨hwv, hcw⟩ := compactSecondDiff_inner_eq hL v
    have hTv : T_lin v = (1 / τ) • v - (μ / τ) • w +
        (1 / 2 : ℝ) • advectionPsi h u_f_mid v - (h ^ 2 / 4) • advectionPsi h w_f_mid v +
        (1 / 2 : ℝ) • centerDiffX h v - (h ^ 2 / 12) • centerDiffX h w - (lam / 2) • w := by
      ext p; simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]; rfl
    rw [hTv, gridInner_sub_left, gridInner_sub_left, gridInner_add_left, gridInner_sub_left,
      gridInner_add_left, gridInner_sub_left, gridInner_smul_left, gridInner_smul_left,
      gridInner_smul_left, gridInner_smul_left, gridInner_smul_left, gridInner_smul_left,
      gridInner_smul_left, ← gridL2Norm_sq hh.le v, hwv, hcw, gridInner_advectionPsi_self hh.ne',
      gridInner_advectionPsi_self hh.ne', gridInner_centerDiffX_self hh.ne']
    ring
  have hker : ∀ v : ZMod M → ℝ, T_lin v = 0 → v = 0 := fun v hv ↦ by
    have hin := hT_inner v; rw [hv, gridInner_zero_left] at hin
    have hnn := mul_nonneg (by positivity : 0 ≤ μ / τ + lam / 2)
      (compactSliceEnergy_nonneg hh v (compactSecondDiff L hL M v))
    have hl2 : gridL2Norm h v ^ 2 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith) (one_div_pos.mpr hτ)) (sq_nonneg _)
    exact (gridL2Norm_eq_zero_iff hh v).mp (sq_eq_zero_iff.mp hl2)
  have hinj : Function.Injective T_lin := fun v₁ v₂ huv ↦
    sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, huv, sub_self]))
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hinj rhs_k
  refine ⟨v, fun p ↦ congrFun hv p, fun v' hv' ↦ ?_⟩
  have hv'' : T_lin v' = rhs_k := funext hv'
  exact hinj (hv''.trans hv.symm)

/-- Unconditional existence and uniqueness of a solution to the perturbed Step III linearized
compact difference scheme on the fine temporal grid for arbitrary interpolants `(u_f, w_f)`. -/
theorem existsUnique_perturbedStep3Solution {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (a : ℝ) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {M N_c β_τ : ℕ} [NeZero M]
    (hNc : 0 < N_c) (hβ : 0 < β_τ) (φ : ℝ → ℝ) (ζ : ZMod M → ℝ)
    (r_hat u_f w_f : ℕ → ZMod M → ℝ) :
    (∃ u w : ℕ → ZMod M → ℝ,
      IsPerturbedStep3Solution μ lam a L T M N_c β_τ φ ζ r_hat u_f w_f u w) ∧
      ∀ u₁ w₁ u₂ w₂ : ℕ → ZMod M → ℝ,
        IsPerturbedStep3Solution μ lam a L T M N_c β_τ φ ζ r_hat u_f w_f u₁ w₁ →
        IsPerturbedStep3Solution μ lam a L T M N_c β_τ φ ζ r_hat u_f w_f u₂ w₂ →
        ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          u₁ k p = u₂ k p ∧ w₁ k p = w₂ k p := by
  have hτ : 0 < fineTimeStep T N_c β_τ := by
    rw [fineTimeStep_apply]; exact div_pos hT (Nat.cast_pos.mpr (Nat.mul_pos hβ hNc))
  set h := spatialStep L M; set τ_f := fineTimeStep T N_c β_τ
  let rhs : ℕ → (ZMod M → ℝ) → (ZMod M → ℝ) → (ZMod M → ℝ) := fun k u_prev w_prev p ↦
    r_hat k p + (1 / τ_f) * u_prev p - (μ / τ_f) * w_prev p -
      (1 / 2 : ℝ) * advectionPsi h (timeAvg u_f k) u_prev p +
      (h ^ 2 / 4) * advectionPsi h (timeAvg w_f k) u_prev p -
      (1 / 2 : ℝ) * centerDiffX h u_prev p + (h ^ 2 / 12) * centerDiffX h w_prev p +
      (lam / 2) * w_prev p
  have hsplit_res : ∀ (u w : ℕ → ZMod M → ℝ) (k : ℕ) (p : ZMod M),
      linearStepResidual μ lam h τ_f u_f w_f u w k p = r_hat k p ↔
        (1 / τ_f) * u k p - (μ / τ_f) * w k p +
          (1 / 2 : ℝ) * advectionPsi h (timeAvg u_f k) (u k) p -
          (h ^ 2 / 4) * advectionPsi h (timeAvg w_f k) (u k) p +
          (1 / 2 : ℝ) * centerDiffX h (u k) p - (h ^ 2 / 12) * centerDiffX h (w k) p -
          (lam / 2) * w k p = rhs k (u (k - 1)) (w (k - 1)) p := fun u w k p ↦ by
    simp only [linearStepResidual_apply, timeDiff_apply, timeAvg_apply, advectionPsi_apply,
      centerDiffX_apply, rhs]
    constructor <;> intro heq <;> linear_combination heq
  refine ⟨?_, ?_⟩
  · let step : ∀ k : ℕ, { pair : (ZMod M → ℝ) × (ZMod M → ℝ) //
        pair.2 = compactSecondDiff L hL M pair.1 } := fun k ↦ Nat.rec
      ⟨(fun p ↦ φ (spatialNode a L M p) + ζ p,
        compactSecondDiff L hL M (fun p ↦ φ (spatialNode a L M p) + ζ p)), rfl⟩
      (fun n prev ↦
        let v := Classical.choose (existsUnique_step3_next hμ hlam hL hτ
          (timeAvg u_f (n + 1)) (timeAvg w_f (n + 1)) (rhs (n + 1) prev.1.1 prev.1.2)).exists
        ⟨(v, compactSecondDiff L hL M v), rfl⟩) k
    refine ⟨fun k ↦ (step k).1.1, fun k ↦ (step k).1.2, ?_⟩
    rw [isPerturbedStep3Solution_iff]
    refine ⟨fun k hk p ↦ ?_, fun k _ p ↦ (eq_compactSecondDiff_iff hL _ _).mp (step k).2 p,
      fun _ ↦ rfl⟩
    rw [Finset.mem_Icc] at hk
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk.1).symm⟩
    rw [hsplit_res]
    exact Classical.choose_spec (existsUnique_step3_next hμ hlam hL hτ
      (timeAvg u_f (n + 1)) (timeAvg w_f (n + 1))
      (rhs (n + 1) (step n).1.1 (step n).1.2)).exists p
  · intro u₁ w₁ u₂ w₂ h₁ h₂ k hk p
    rw [isPerturbedStep3Solution_iff] at h₁ h₂
    suffices hpair : ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), u₁ k = u₂ k ∧ w₁ k = w₂ k from
      ⟨congrFun (hpair k hk).1 p, congrFun (hpair k hk).2 p⟩
    intro k hk; induction k with
    | zero =>
      have hu0 : u₁ 0 = u₂ 0 := funext fun q ↦ (h₁.2.2 q).trans (h₂.2.2 q).symm
      have h0_mem : 0 ∈ Finset.Icc 0 (fineGridCount N_c β_τ) :=
        Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
      have hw1 := (eq_compactSecondDiff_iff hL _ _).mpr (h₁.2.1 0 h0_mem)
      have hw2 := (eq_compactSecondDiff_iff hL _ _).mpr (h₂.2.1 0 h0_mem)
      exact ⟨hu0, by rw [hw1, hw2, hu0]⟩
    | succ n ih =>
      have hk_le : n + 1 ≤ fineGridCount N_c β_τ := (Finset.mem_Icc.mp hk).2
      have hn : n + 1 ∈ Finset.Icc 1 (fineGridCount N_c β_τ) :=
        Finset.mem_Icc.mpr ⟨by omega, hk_le⟩
      have hn0 : n ∈ Finset.Icc 0 (fineGridCount N_c β_τ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hn_mem : n + 1 ∈ Finset.Icc 0 (fineGridCount N_c β_τ) :=
        Finset.mem_Icc.mpr ⟨by omega, hk_le⟩
      obtain ⟨hu_prev, hw_prev⟩ := ih hn0
      have hw1 := (eq_compactSecondDiff_iff hL _ _).mpr (h₁.2.1 (n + 1) hn_mem)
      have hw2 := (eq_compactSecondDiff_iff hL _ _).mpr (h₂.2.1 (n + 1) hn_mem)
      have hexu := existsUnique_step3_next hμ hlam hL hτ
        (timeAvg u_f (n + 1)) (timeAvg w_f (n + 1)) (rhs (n + 1) (u₁ n) (w₁ n))
      have heq1 : ∀ q : ZMod M, _ := fun q ↦
        (hsplit_res u₁ w₁ (n + 1) q).mp (h₁.1 (n + 1) hn q)
      have heq2 : ∀ q : ZMod M, _ := fun q ↦ by
        have h2 := (hsplit_res u₂ w₂ (n + 1) q).mp (h₂.1 (n + 1) hn q)
        rwa [Nat.add_sub_cancel, ← hu_prev, ← hw_prev] at h2
      rw [Nat.add_sub_cancel] at heq1
      simp only [hw1] at heq1; simp only [hw2] at heq2
      have hu_next := hexu.unique heq1 heq2
      exact ⟨hu_next, by rw [hw1, hw2, hu_next]⟩

/-- Unconditional existence and uniqueness of a solution to the homogeneous Step III linearized
compact difference scheme on the fine temporal grid. -/
theorem existsUnique_step3Solution {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (a : ℝ) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {M N_c β_τ : ℕ} [NeZero M]
    (hNc : 0 < N_c) (hβ : 0 < β_τ) (φ : ℝ → ℝ) (u_f w_f : ℕ → ZMod M → ℝ) :
    (∃ u w : ℕ → ZMod M → ℝ, IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u w) ∧
      ∀ u₁ w₁ u₂ w₂ : ℕ → ZMod M → ℝ,
        IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u₁ w₁ →
        IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u₂ w₂ →
        ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          u₁ k p = u₂ k p ∧ w₁ k p = w₂ k p := by
  have hp := existsUnique_perturbedStep3Solution (M := M) hμ hlam a hL hT hNc hβ φ 0
    (fun _ _ ↦ 0) u_f w_f
  refine ⟨?_, ?_⟩
  · obtain ⟨u, w, hw⟩ := hp.1
    rw [isPerturbedStep3Solution_iff] at hw
    exact ⟨u, w, (isStep3Solution_iff μ lam a L T M N_c β_τ φ u_f w_f u w).mpr
      ⟨hw.1, hw.2.1, fun p ↦ by simpa using hw.2.2 p⟩⟩
  · intro u₁ w₁ u₂ w₂ h₁ h₂
    rw [isStep3Solution_iff] at h₁ h₂
    exact hp.2 u₁ w₁ u₂ w₂
      ((isPerturbedStep3Solution_iff μ lam a L T M N_c β_τ φ 0 (fun _ _ ↦ 0)
        u_f w_f u₁ w₁).mpr ⟨h₁.1, h₁.2.1, fun p ↦ by simpa using h₁.2.2 p⟩)
      ((isPerturbedStep3Solution_iff μ lam a L T M N_c β_τ φ 0 (fun _ _ ↦ 0)
        u_f w_f u₂ w₂).mpr ⟨h₂.1, h₂.2.1, fun p ↦ by simpa using h₂.2.2 p⟩)

end Papers.arxiv_2601_00193
