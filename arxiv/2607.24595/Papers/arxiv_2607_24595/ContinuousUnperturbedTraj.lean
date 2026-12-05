module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang-Kang Zhang, Emilia Fridman, Pengfei
   Wang, "Fixed-time stabilization of systems with nilpotent matrices in the presence of large
   unknown delays", arXiv:2607.24595 (v3), https://arxiv.org/abs/2607.24595. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayContraction
public import Papers.arxiv_2607_24595.ContinuousPerturbedBounds

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Compensated Controller Blocks, ISS Window Bootstrap, and Unperturbed Generalized Trajectories

Shared controller blocks (`ctGainCompensated`, `ctControlCompensated`), integrability and
delay-window contraction bootstrap helpers, and piecewise variation-of-constants existence and
uniqueness (`unperturbedGenTraj`, `isCtSol_unperturbedGenTraj`, `genControl_sol_unique`) for the
continuous-time stabilization formalization of `arXiv:2607.24595v3` (*Fixed-time stabilization of
systems with nilpotent matrices in the presence of large unknown delays*), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Delay-compensated controller blocks (`\label{remark_tv_delay}`, `paper.tex:889-894`)**:
  `Papers.arxiv_2607_24595.ctGainCompensated`,
  `Papers.arxiv_2607_24595.ctControlCompensated`,
  `Papers.arxiv_2607_24595.ctControlCompensated_eq_zero_of_mem_Icc`,
  `Papers.arxiv_2607_24595.ctControlCompensated_eq_block`, and
  `Papers.arxiv_2607_24595.ctControlCompensated_eq_block_measVarying`.
* **Shared integrability and ISS window helpers**:
  `Papers.arxiv_2607_24595.ctMeasConst_eq_ctMeasVarying`,
  `Papers.arxiv_2607_24595.norm_pow_le_pow_norm`,
  `Papers.arxiv_2607_24595.intervalIntegrable_shift_sub_const`,
  `Papers.arxiv_2607_24595.uIcc_subset_uIcc_of_le`,
  `Papers.arxiv_2607_24595.intervalIntegrable_fst_snd`,
  `Papers.arxiv_2607_24595.intervalIntegrable_measMatrix_matMulVec`,
  `Papers.arxiv_2607_24595.intervalIntegrable_ctMeasVarying_act`, and
  `Papers.arxiv_2607_24595.iss_of_delay_window`.
* **Generalized unperturbed trajectory existence and uniqueness**:
  `Papers.arxiv_2607_24595.genControl`,
  `Papers.arxiv_2607_24595.unperturbedGenTraj`,
  `Papers.arxiv_2607_24595.isCtSol_unperturbedGenTraj`, and
  `Papers.arxiv_2607_24595.genControl_sol_unique`.
-/

public section

namespace Papers.arxiv_2607_24595

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology

section CompensatedControllerBlocks

/-- Delay-compensated periodic gain $K_\tau(t) = K(t) \mathrm{e}^{A \tau(t - h)}$ from
Remark 7 (`\label{remark_tv_delay}`, `paper.tex:893`). -/
noncomputable def ctGainCompensated {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) (τ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  ctGain A B₀ S h t * NormedSpace.exp (τ (t - h) • A)

/-- Defining equation for `ctGainCompensated`. -/
theorem ctGainCompensated_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) (τ : ℝ → ℝ) (t : ℝ) :
    ctGainCompensated A B₀ S h τ t = ctGain A B₀ S h t * NormedSpace.exp (τ (t - h) • A) := by
  rfl

/-- When `A = 0`, `ctGainCompensated` reduces to `ctGain`. -/
@[simp] theorem ctGainCompensated_zero {n m : ℕ} (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h : ℝ) (τ : ℝ → ℝ) (t : ℝ) :
    ctGainCompensated (0 : Matrix (Fin n) (Fin n) ℝ) B₀ S h τ t =
      ctGain (0 : Matrix (Fin n) (Fin n) ℝ) B₀ S h t := by
  rw [ctGainCompensated_def, smul_zero, NormedSpace.exp_zero, Matrix.mul_one]

/-- Delay-compensated act-and-wait controller
$u(t) = -K_\tau(t) S(t) g(t) y(t - h)$ (`paper.tex:889-894`). -/
noncomputable def ctControlCompensated {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) (τ : ℝ → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  -(S t * ctSwitch h t) • matMulVec (ctGainCompensated A B₀ S h τ t) (y (t - h))

/-- Defining equation for `ctControlCompensated`. -/
theorem ctControlCompensated_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) (τ : ℝ → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ctControlCompensated A B₀ S h τ y t =
      -(S t * ctSwitch h t) • matMulVec (ctGainCompensated A B₀ S h τ t) (y (t - h)) := by
  rfl

/-- When `A = 0`, `ctControlCompensated` reduces to `ctControl`. -/
@[simp] theorem ctControlCompensated_zero {n m : ℕ} (B₀ : Matrix (Fin n) (Fin m) ℝ)
    (S : ℝ → ℝ) (h : ℝ) (τ : ℝ → ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    ctControlCompensated (0 : Matrix (Fin n) (Fin n) ℝ) B₀ S h τ y =
      ctControl (0 : Matrix (Fin n) (Fin n) ℝ) B₀ S h y := by
  funext t; rw [ctControlCompensated_def, ctControl_def, ctGainCompensated_zero]

/-- On $[3lh, (3l+2)h]$, `ctControlCompensated` vanishes identically. -/
theorem ctControlCompensated_eq_zero_of_mem_Icc {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h t : ℝ} {l : ℕ} (τ : ℝ → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (hh : 0 < h)
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    ctControlCompensated A B₀ S h τ y t = 0 := by
  rw [ctControlCompensated_def, ctSwitch_eq_zero_of_mem_Icc hh ht, mul_zero, neg_zero, zero_smul]

/-- On $((3l+2)h, (3l+3)h]$, `ctControlCompensated` reduces to the compensated block-gain
action with `S t`. -/
theorem ctControlCompensated_eq_block {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h t : ℝ} {l : ℕ} (τ : ℝ → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) (hS : IsAdmissibleWeight h S)
    (ht : t ∈ Set.Ioc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    ctControlCompensated A B₀ S h τ y t =
      -(S t) • matMulVec (ctGainBlock A B₀ S h (t - 3 * (l : ℝ) * h) *
        NormedSpace.exp (τ (t - h) • A)) (y (t - h)) := by
  rw [ctControlCompensated_def, ctGainCompensated_def]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [hS.eq_zero_of_three_mul_add l, zero_mul, neg_zero, zero_smul, zero_smul]
  · have hIco : t ∈ Set.Ico (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) :=
      ⟨le_trans (by push_cast; linarith [hS.pos_h]) ht.1.le, hlt⟩
    rw [hS.mul_ctSwitch_eq_of_mem_Icc ⟨ht.1.le, hlt.le⟩, ctGain_eq_block A B₀ S hS.pos_h hIco]

/-- Specialization of `ctControlCompensated_eq_block` to `ctMeasVarying`. -/
theorem ctControlCompensated_eq_block_measVarying {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h t : ℝ} {l : ℕ} (τ : ℝ → ℝ)
    (x w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (hS : IsAdmissibleWeight h S)
    (ht : t ∈ Set.Ioc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂) t =
      -(S t) • matMulVec (ctGainBlock A B₀ S h (t - 3 * (l : ℝ) * h) *
        NormedSpace.exp (τ (t - h) • A)) (x (t - h - τ (t - h)) + w₂ (t - h)) := by
  have hl_nn : 0 ≤ (l : ℝ) * h := mul_nonneg (Nat.cast_nonneg l) hS.pos_h.le
  have hpos : 0 < t - h := by have := ht.1; push_cast at this; linarith [hS.pos_h]
  rw [ctControlCompensated_eq_block A B₀ τ _ hS ht, ctMeasVarying_of_pos hpos]

end CompensatedControllerBlocks

section SharedHelpers

/-- Constant-delay measurement `ctMeasConst` as a special case of `ctMeasVarying`. -/
theorem ctMeasConst_eq_ctMeasVarying {n : ℕ} (τ₀ : ℝ)
    (x w₂ : ℝ → EuclideanSpace ℝ (Fin n)) :
    ctMeasConst τ₀ x w₂ = ctMeasVarying (fun _ ↦ τ₀) x w₂ := by
  funext t; rw [ctMeasConst_def, ctMeasVarying_def]

/-- Submultiplicativity of the induced Euclidean operator norm for matrix powers. -/
theorem norm_pow_le_pow_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ‖M ^ k‖ ≤ ‖M‖ ^ k :=
  l2_opNorm_pow_le M k

/-- Shift of an interval-integrable function on `[0, ∞)` by subtracting a constant `c`. -/
theorem intervalIntegrable_shift_sub_const {n : ℕ}
    {w : ℝ → EuclideanSpace ℝ (Fin n)} {a b c : ℝ} (hab : a ≤ b) (hac : 0 ≤ a - c)
    (hw : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w volume 0 s) :
    IntervalIntegrable (fun s ↦ w (s - c)) volume a b := by
  simpa [sub_eq_add_neg] using
    ((hw (a - c) hac).symm.trans (hw (b - c) (by linarith))).comp_add_right (-c)

/-- Monotonicity of `Set.uIcc` under ordered interval endpoints. -/
theorem uIcc_subset_uIcc_of_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hca : c ≤ a) (hbd : b ≤ d) : Set.uIcc a b ⊆ Set.uIcc c d := by
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le hcd]; exact Set.Icc_subset_Icc hca hbd

/-- Interval integrability of both projections of an interval-integrable pair-valued function. -/
theorem intervalIntegrable_fst_snd {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {δ : ℝ → E₁ × E₂} {a b : ℝ} (hδ : IntervalIntegrable δ volume a b) :
    IntervalIntegrable (fun s ↦ (δ s).1) volume a b ∧
      IntervalIntegrable (fun s ↦ (δ s).2) volume a b :=
  ⟨⟨(ContinuousLinearMap.fst ℝ E₁ E₂).integrable_comp hδ.1,
    (ContinuousLinearMap.fst ℝ E₁ E₂).integrable_comp hδ.2⟩,
   ⟨(ContinuousLinearMap.snd ℝ E₁ E₂).integrable_comp hδ.1,
    (ContinuousLinearMap.snd ℝ E₁ E₂).integrable_comp hδ.2⟩⟩

/-- Interval integrability of `s ↦ matMulVec (M s) (v s)` when `M` has measurable entries,
uniform operator-norm bound, and `v` is interval integrable on `a..b` (`a ≤ b`). -/
theorem intervalIntegrable_measMatrix_matMulVec {p q : ℕ}
    {M : ℝ → Matrix (Fin p) (Fin q) ℝ} {v : ℝ → EuclideanSpace ℝ (Fin q)}
    {a b C_M : ℝ} (hab : a ≤ b)
    (hM_meas : ∀ i j, Measurable fun s ↦ M s i j) (hM_bdd : ∀ s, ‖M s‖ ≤ C_M)
    (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun s ↦ matMulVec (M s) (v s)) volume a b := by
  classical
  have hv_int : IntegrableOn v (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hv
  have heq : (fun s ↦ matMulVec (M s) (v s)) = fun s ↦ ∑ i : Fin p, ∑ j : Fin q,
      M s i j • WithLp.toLp 2 (Pi.single (M := fun _ : Fin p ↦ ℝ) i ((v s).ofLp j)) := by
    ext s i; simp [matMulVec_def, Matrix.mulVec, dotProduct, Pi.single_apply]
  have haesm : AEStronglyMeasurable (fun s ↦ matMulVec (M s) (v s))
      (volume.restrict (Set.Ioc a b)) := by
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    let L : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      ((EuclideanSpace.equiv (Fin p) ℝ).symm.toLinearMap.comp
        ((LinearMap.single ℝ (fun _ : Fin p ↦ ℝ) i).comp ((LinearMap.proj (R := ℝ) j).comp
          (EuclideanSpace.equiv (Fin q) ℝ).toLinearMap))).toContinuousLinearMap
    exact (hM_meas i j).aestronglyMeasurable.smul
      (L.continuous.comp_aestronglyMeasurable hv_int.aestronglyMeasurable)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (hv_int.norm.const_mul (max C_M 0)).mono' haesm (Eventually.of_forall fun s ↦ ?_)
  exact (norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_right
    ((hM_bdd s).trans (le_max_left _ _)) (norm_nonneg _))

/-- Interval integrability of the delayed measurement `s ↦ ctMeasVarying τ x w₂ (s - h)` on the
act interval `[(3l+2)h, (3l+3)h]`. -/
theorem intervalIntegrable_ctMeasVarying_act {n : ℕ} {h : ℝ} {l : ℕ}
    (τ : ℝ → ℝ) (x w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (hh : 0 < h)
    (hx_cont : ContinuousOn x (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)))
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ h)
    (hw₂ : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) :
    IntervalIntegrable (fun s ↦ ctMeasVarying τ x w₂ (s - h)) volume
      (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) := by
  let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have ha_h : 0 ≤ a - h := by
    rw [show a - h = ((3 * l + 1 : ℕ) : ℝ) * h by dsimp only [a]; push_cast; ring]
    exact mul_nonneg (Nat.cast_nonneg _) hh.le
  let xExt : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ x (min a (max t₀ r))
  have hxExt_cont : Continuous xExt :=
    hx_cont.comp_continuous (continuous_const.min (continuous_const.max continuous_id))
      fun r ↦ ⟨le_min ht₀a (le_max_left _ _), min_le_left _ _⟩
  have hdel_meas : Measurable fun s : ℝ ↦ s - h - τ (s - h) :=
    (measurable_id.sub measurable_const).sub (hτ_meas.comp (measurable_id.sub measurable_const))
  have hdel_mem : ∀ s ∈ Set.Icc a b, s - h - τ (s - h) ∈ Set.Icc t₀ a := fun s hs ↦ by
    have : a - h - h = t₀ := by dsimp only [a, t₀]; push_cast; ring
    have : b - h = a := by dsimp only [b, a]; push_cast; ring
    exact ⟨by linarith [hs.1, (hτ_range (s - h)).2], by linarith [hs.2, (hτ_range (s - h)).1]⟩
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  have hx_del_int : IntervalIntegrable (fun s ↦ x (s - h - τ (s - h))) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (IntegrableOn.of_bound measure_Ioc_lt_top
      (hxExt_cont.comp_aestronglyMeasurable hdel_meas.aestronglyMeasurable) (max Cx 0) ?_).congr_fun
      (fun s hs ↦ by
        have hm := hdel_mem s ⟨hs.1.le, hs.2⟩
        dsimp only [xExt]; rw [max_eq_right hm.1, min_eq_right hm.2]) measurableSet_Ioc
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      have hm := hdel_mem s ⟨hs.1.le, hs.2⟩
      dsimp only [xExt]; rw [max_eq_right hm.1, min_eq_right hm.2]
      exact (hCx _ hm).trans (le_max_left _ _)
  refine (hx_del_int.add (intervalIntegrable_shift_sub_const hab ha_h hw₂)).congr_ae ?_
  rw [Set.uIoc_of_le hab]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
    (ctMeasVarying_of_pos (by linarith [ha_h, hs.1])).symm

/-- Moving-window contraction bootstrap to exponential ISS decay for `t ≥ W`. -/
theorem iss_of_delay_window {n : ℕ} {x w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    {W ρ δ : ℝ} (hW : 0 < W) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hδ : 0 ≤ δ)
    (hx_cont : ContinuousOn x (Set.Ici 0))
    (hw₁_bdd : IsLocallyBoundedOnIci w₁) (hw₂_bdd : IsLocallyBoundedOnIci w₂)
    (hwin : ∀ s : ℝ, W ≤ s →
      ‖x s‖ ≤ ρ * intervalSupNorm x (s - W) s +
        δ * (intervalSupNorm w₁ (s - W) s + intervalSupNorm w₂ (s - W) s)) :
    ∀ t : ℝ, W ≤ t →
      ‖x t‖ ≤ intervalSupNorm x 0 W * Real.exp (Real.log ρ * (t - W) / W) +
        δ * (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t) / (1 - ρ) ^ 2 := by
  intro t ht
  set D : ℝ := δ * (intervalSupNorm w₁ 0 t + intervalSupNorm w₂ 0 t)
  have hD : 0 ≤ D := mul_nonneg hδ (add_nonneg (intervalSupNorm_nonneg _ _ _)
    (intervalSupNorm_nonneg _ _ _))
  have hwin_D : ∀ s ∈ Set.Icc W t, ‖x s‖ ≤ ρ * intervalSupNorm x (s - W) s + D := by
    intro s hs
    have hsub : Set.Icc (s - W) s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc (sub_nonneg.mpr hs.1) hs.2
    have h1 := hw₁_bdd.intervalSupNorm_mono (by linarith : s - W ≤ s) le_rfl hsub
    have h2 := hw₂_bdd.intervalSupNorm_mono (by linarith : s - W ≤ s) le_rfl hsub
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hδ
    exact (hwin s hs.1).trans (add_le_add le_rfl h3)
  rcases eq_or_lt_of_le hρ₀ with rfl | hρ_pos
  · have hbound := hwin_D t ⟨ht, le_rfl⟩
    rw [zero_mul, zero_add] at hbound
    rw [Real.log_zero, zero_mul, zero_div, Real.exp_zero, mul_one, sub_zero, one_pow, div_one]
    exact hbound.trans (le_add_of_nonneg_left (intervalSupNorm_nonneg x 0 W))
  · let V : ℝ → ℝ := fun u ↦ ‖x (u + W)‖
    have hV_cont : ContinuousOn V (Set.Icc (-W) (t - W)) :=
      (hx_cont.comp (continuous_id.add continuous_const).continuousOn
        fun u hu ↦ by change 0 ≤ u + W; linarith [hu.1]).norm
    have hV_init : ∀ s ∈ Set.Icc (-W) 0, V s ≤ intervalSupNorm x 0 W := fun s hs ↦
      norm_le_intervalSupNorm (hx_cont.mono Set.Icc_subset_Ici_self)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hV_ineq : ∀ u ∈ Set.Icc 0 (t - W), V u ≤ ρ * ODE.delayWindowSup V W u + D := by
      intro u hu
      have hsup_eq : ODE.delayWindowSup V W u = intervalSupNorm x (u + W - W) (u + W) := by
        rw [ODE.delayWindowSup_eq_sSup_Icc, intervalSupNorm_def]
        congr 1; ext y; simp only [Set.mem_image, Set.mem_Icc, V]
        refine ⟨fun ⟨r, hr, hy⟩ ↦ ⟨r + W, ⟨by linarith [hr.1], by linarith [hr.2]⟩, hy⟩,
          fun ⟨s, hs, hy⟩ ↦ ⟨s - W, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
            by simpa only [sub_add_cancel] using hy⟩⟩
      rw [hsup_eq]
      exact hwin_D (u + W) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hMM := PaperLib.ODE.delayContraction_Icc hW hρ_pos hρ₁ hD (intervalSupNorm_nonneg x 0 W)
      hV_cont hV_init hV_ineq (t - W) ⟨sub_nonneg.mpr ht, le_rfl⟩
    dsimp only [V] at hMM
    rw [sub_add_cancel, show Real.log ρ / W * (t - W) = Real.log ρ * (t - W) / W by ring] at hMM
    exact hMM

/-- Generalized act-and-wait controller $u(t) = -(S(t) g(t)) (K(t) M(t)) y(t - h)$ covering both
uncompensated (`M = 1`) and delay-compensated (`M t = exp(τ(t - h) A)`) feedback. -/
noncomputable def genControl {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  -(S t * ctSwitch h t) • matMulVec (ctGain A B₀ S h t * M t) (y (t - h))

/-- Defining equation for `genControl`. -/
theorem genControl_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    genControl A B₀ S h M y t =
      -(S t * ctSwitch h t) • matMulVec (ctGain A B₀ S h t * M t) (y (t - h)) := by rfl

/-- When `M = fun _ ↦ 1`, `genControl` reduces to `ctControl`. -/
@[simp] theorem genControl_one {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    genControl A B₀ S h (fun _ ↦ 1) y = ctControl A B₀ S h y := by
  funext t; rw [genControl_def, ctControl_def, Matrix.mul_one]

/-- On $[3lh, (3l+2)h]$, `genControl` vanishes identically. -/
theorem genControl_eq_zero_of_mem_Icc {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h t : ℝ} {l : ℕ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n)) (hh : 0 < h)
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    genControl A B₀ S h M y t = 0 := by
  rw [genControl_def, ctSwitch_eq_zero_of_mem_Icc hh ht, mul_zero, neg_zero, zero_smul]

/-- Specialization of `genControl` to `M = 1` and constant-delay measurement. -/
theorem genControl_eq_ctControl_const {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ)
    (x w₂ : ℝ → EuclideanSpace ℝ (Fin n)) :
    genControl A B₀ S h (fun _ ↦ 1) (ctMeasVarying (fun _ ↦ τ₀) x w₂) =
      ctControl A B₀ S h (ctMeasConst τ₀ x w₂) := by
  rw [genControl_one, ctMeasConst_eq_ctMeasVarying]

/-- Specialization of `genControl` to `M t = exp(τ(t - h) A)` yields `ctControlCompensated`. -/
theorem genControl_eq_ctControlCompensated {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) (τ : ℝ → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    genControl A B₀ S h (fun t ↦ NormedSpace.exp (τ (t - h) • A)) y =
      ctControlCompensated A B₀ S h τ y := by
  funext t
  rw [genControl_def, ctControlCompensated_def, ctGainCompensated_def]

/-- Interval integrability of `s ↦ matMulVec B (genControl A B₀ S h M (ctMeasVarying τ x w₂) s)`
on the act interval `[(3l+2)h, (3l+3)h]`. -/
theorem intervalIntegrable_genControl_act {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {τ : ℝ → ℝ}
    {x w₂ : ℝ → EuclideanSpace ℝ (Fin n)} (l : ℕ)
    (hS : IsAdmissibleWeight h S) (hM_meas : ∀ i j, Measurable fun s ↦ M s i j)
    {C_M : ℝ} (hM_bdd : ∀ s : ℝ, ‖M s‖ ≤ C_M) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ h)
    (hx_cont : ContinuousOn x (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)))
    (hw₂ : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) :
    IntervalIntegrable (fun s ↦ matMulVec B (genControl A B₀ S h M (ctMeasVarying τ x w₂) s))
      volume (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) := by
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith [hS.pos_h]
  have hmeas_int :=
    intervalIntegrable_ctMeasVarying_act τ x w₂ hS.pos_h hx_cont hτ_meas hτ_range hw₂
  have hM_mul := intervalIntegrable_measMatrix_matMulVec hab hM_meas hM_bdd hmeas_int
  have hK_cont : ContinuousOn (fun s ↦ -(S s * ctSwitch h s) • (B * ctGain A B₀ S h s))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hc := (continuousOn_mul_ctSwitch_smul_ctGain A B₀ hS).mono
      fun _ (hs : _ ∈ Set.Icc a b) ↦ (mul_nonneg (Nat.cast_nonneg _) hS.pos_h.le).trans hs.1
    let L : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun N ↦ B * N
          map_add' := fun N₁ N₂ ↦ Matrix.mul_add B N₁ N₂
          map_smul' := fun c N ↦ by simp }
    refine (L.continuous.comp_continuousOn hc).neg.congr fun s _ ↦ ?_
    change -(S s * ctSwitch h s) • (B * ctGain A B₀ S h s) =
      -(B * ((S s * ctSwitch h s) • ctGain A B₀ S h s))
    rw [Matrix.mul_smul, neg_smul]
  refine (intervalIntegrable_continuousOn_matMulVec hK_cont hM_mul).congr fun s _ ↦ ?_
  rw [genControl_def, matMulVec_smul, smul_matMulVec, matMulVec_matMulVec, Matrix.mul_assoc,
    ← matMulVec_matMulVec]

private noncomputable def unperturbedWaitTraj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w₁ : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (Matrix.linearVariationOfConstants A (fun s ↦ (w₁ s).ofLp) t₀ v.ofLp t)

private lemma unperturbedWaitTraj_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w₁ : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    unperturbedWaitTraj A w₁ t₀ v t₀ = v := by
  simp [unperturbedWaitTraj]

private lemma continuousOn_unperturbedWaitTraj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {w₁ : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ b : ℝ} (v : EuclideanSpace ℝ (Fin n))
    (ht₀ : 0 ≤ t₀) (hb : t₀ ≤ b)
    (hw₁ : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₁ volume 0 s) :
    ContinuousOn (unperturbedWaitTraj A w₁ t₀ v) (Set.Icc t₀ b) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have h1 := (hw₁ t₀ ht₀).symm.trans (hw₁ b (ht₀.trans hb))
  exact e.symm.continuous.comp_continuousOn (Matrix.continuousOn_linearVariationOfConstants A v.ofLp
    hb ⟨e.toContinuousLinearMap.integrable_comp h1.1, e.toContinuousLinearMap.integrable_comp h1.2⟩)

private lemma unperturbedWaitTraj_integralEq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {w₁ : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ b : ℝ} (v : EuclideanSpace ℝ (Fin n))
    (ht₀ : 0 ≤ t₀) (hb : t₀ ≤ b)
    (hw₁ : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₁ volume 0 s) :
    ∀ t ∈ Set.Icc t₀ b,
      unperturbedWaitTraj A w₁ t₀ v t =
        v + ∫ s in t₀..t, (matMulVec A (unperturbedWaitTraj A w₁ t₀ v s) + w₁ s) := by
  intro t ht
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have h1 := (hw₁ t₀ ht₀).symm.trans (hw₁ b (ht₀.trans hb))
  have hvoc := Matrix.integralEq_linearVariationOfConstants A v.ofLp hb
    ⟨e.toContinuousLinearMap.integrable_comp h1.1, e.toContinuousLinearMap.integrable_comp h1.2⟩
    t ht
  have hres := congr_arg e.symm hvoc
  rw [map_add] at hres
  have hvv : e.symm v.ofLp = v := rfl
  rw [hvv] at hres
  have hx_cont := continuousOn_unperturbedWaitTraj A v ht₀ hb hw₁
  have hAx_int : IntervalIntegrable
      (fun s ↦ matMulVec A (unperturbedWaitTraj A w₁ t₀ v s)) volume t₀ t :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le ht.1]
      exact (continuous_matMulVec A).comp_continuousOn
        (hx_cont.mono (Set.Icc_subset_Icc_right ht.2)))
  have hw₁_t : IntervalIntegrable w₁ volume t₀ t :=
    h1.mono_set (uIcc_subset_uIcc_of_le ht.1 hb le_rfl ht.2)
  have hcomm := e.symm.toContinuousLinearMap.intervalIntegral_comp_comm
    (⟨e.toContinuousLinearMap.integrable_comp (hAx_int.add hw₁_t).1,
      e.toContinuousLinearMap.integrable_comp (hAx_int.add hw₁_t).2⟩ :
        IntervalIntegrable (fun s ↦ e (matMulVec A (unperturbedWaitTraj A w₁ t₀ v s) + w₁ s))
          volume t₀ t)
  refine hres.trans ?_; congr 1
  change e.symm.toContinuousLinearMap _ = _
  refine (congrArg e.symm.toContinuousLinearMap
    (intervalIntegral.integral_congr fun s _ ↦ ?_)).trans
    (hcomm.symm.trans (intervalIntegral.integral_congr fun s _ ↦ e.symm_apply_apply _))
  change _ = (matMulVec A (unperturbedWaitTraj A w₁ t₀ v s) + w₁ s).ofLp
  rw [WithLp.ofLp_add, ofLp_matMulVec]; rfl

private noncomputable def unperturbedActForcing {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ → ℝ)
    (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (l : ℕ)
    (v : EuclideanSpace ℝ (Fin n)) (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  matMulVec B₀ (genControl A B₀ S h M
    (ctMeasVarying τ (unperturbedWaitTraj A w₁ (((3 * l : ℕ) : ℝ) * h) v) w₂) s) + w₁ s

private lemma intervalIntegrable_unperturbedActForcing {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {τ : ℝ → ℝ}
    {w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hS : IsAdmissibleWeight h S)
    (hM_meas : ∀ i j, Measurable fun s ↦ M s i j) {C_M : ℝ} (hM_bdd : ∀ s : ℝ, ‖M s‖ ≤ C_M)
    (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ h)
    (hw₁ : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₁ volume 0 s)
    (hw₂ : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (l : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    IntervalIntegrable (unperturbedActForcing A B₀ S h M τ w₁ w₂ l v) volume
      (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) := by
  have hh := hS.pos_h
  have ht₀_nn : 0 ≤ ((3 * l : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
  have ht₀a : ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h := by push_cast; linarith
  have hab : ((3 * l + 2 : ℕ) : ℝ) * h ≤ ((3 * l + 3 : ℕ) : ℝ) * h := by push_cast; linarith
  have hx_cont := continuousOn_unperturbedWaitTraj A v ht₀_nn ht₀a hw₁
  have hw₁_int : IntervalIntegrable w₁ volume (((3 * l + 2 : ℕ) : ℝ) * h)
      (((3 * l + 3 : ℕ) : ℝ) * h) :=
    (hw₁ _ (ht₀_nn.trans ht₀a)).symm.trans (hw₁ _ (ht₀_nn.trans (ht₀a.trans hab)))
  exact (intervalIntegrable_genControl_act A B₀ B₀ l hS hM_meas hM_bdd hτ_meas hτ_range
    hx_cont hw₂).add hw₁_int

private noncomputable def unperturbedActTraj {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ → ℝ)
    (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (l : ℕ)
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (Matrix.linearVariationOfConstants A
      (fun s ↦ (unperturbedActForcing A B₀ S h M τ w₁ w₂ l v s).ofLp)
      a (unperturbedWaitTraj A w₁ (((3 * l : ℕ) : ℝ) * h) v a).ofLp t)

private noncomputable def unperturbedEpochState {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ → ℝ)
    (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | l + 1 => unperturbedActTraj A B₀ S h M τ w₁ w₂ l
      (unperturbedEpochState A B₀ S h M τ w₁ w₂ x₀ l) (((3 * l + 3 : ℕ) : ℝ) * h)

/-- Explicit piecewise variation-of-constants closed-loop trajectory for the generalized
unperturbed system (`f = 0`, `dB = 0`) starting at `x₀`. -/
noncomputable def unperturbedGenTraj {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ → ℝ)
    (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let l : ℕ := Nat.floor (t / (3 * h))
  let v := unperturbedEpochState A B₀ S h M τ w₁ w₂ x₀ l
  if t ≤ ((3 * l + 2 : ℕ) : ℝ) * h then
    unperturbedWaitTraj A w₁ (((3 * l : ℕ) : ℝ) * h) v t
  else
    unperturbedActTraj A B₀ S h M τ w₁ w₂ l v t

private lemma unperturbedGenTraj_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ → ℝ)
    (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    unperturbedGenTraj A B₀ S h M τ w₁ w₂ x₀ t =
      let l : ℕ := Nat.floor (t / (3 * h))
      let v := unperturbedEpochState A B₀ S h M τ w₁ w₂ x₀ l
      if t ≤ ((3 * l + 2 : ℕ) : ℝ) * h then
        unperturbedWaitTraj A w₁ (((3 * l : ℕ) : ℝ) * h) v t
      else
        unperturbedActTraj A B₀ S h M τ w₁ w₂ l v t := by rfl

private lemma nat_floor_div_three_mul_gen {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (hl : ((3 * l : ℕ) : ℝ) * h ≤ t) (hr : t < ((3 * l + 3 : ℕ) : ℝ) * h) :
    Nat.floor (t / (3 * h)) = l := by
  have h3h : 0 < 3 * h := by positivity
  refine (Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans hl)
    h3h.le)).mpr ⟨(le_div_iff₀ h3h).mpr (by push_cast at hl ⊢; linarith),
    (div_lt_iff₀ h3h).mpr (by push_cast at hr ⊢; linarith)⟩

/-- Initial value `unperturbedGenTraj A B₀ S h M τ w₁ w₂ x₀ 0 = x₀` when `0 < h`. -/
@[simp] theorem unperturbedGenTraj_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h : ℝ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ → ℝ) (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (hh : 0 < h) :
    unperturbedGenTraj A B₀ S h M τ w₁ w₂ x₀ 0 = x₀ := by
  rw [unperturbedGenTraj_def]; dsimp only
  rw [zero_div, Nat.floor_zero,
    ite_eq_left_iff.mpr (fun hnot ↦ absurd (by push_cast; linarith :
      (0 : ℝ) ≤ ((3 * 0 + 2 : ℕ) : ℝ) * h) hnot),
    Nat.mul_zero, Nat.cast_zero, zero_mul, unperturbedWaitTraj_self, unperturbedEpochState]

private lemma unperturbedGenTraj_three_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h : ℝ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ → ℝ) (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (hh : 0 < h) (l : ℕ) :
    unperturbedGenTraj A B₀ S h M τ w₁ w₂ x₀ (((3 * l : ℕ) : ℝ) * h) =
      unperturbedEpochState A B₀ S h M τ w₁ w₂ x₀ l := by
  rw [unperturbedGenTraj_def]; dsimp only
  rw [nat_floor_div_three_mul_gen hh le_rfl (by push_cast; linarith),
    ite_eq_left_iff.mpr (fun hnot ↦ absurd (by push_cast; linarith) hnot),
    unperturbedWaitTraj_self]

private lemma unperturbedGenTraj_eq_wait {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h t : ℝ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ → ℝ) (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (hh : 0 < h) {l : ℕ}
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    unperturbedGenTraj A B₀ S h M τ w₁ w₂ x₀ t =
      unperturbedWaitTraj A w₁ (((3 * l : ℕ) : ℝ) * h)
        (unperturbedEpochState A B₀ S h M τ w₁ w₂ x₀ l) t := by
  rw [unperturbedGenTraj_def]; dsimp only
  rw [nat_floor_div_three_mul_gen hh ht.1 (ht.2.trans_lt (by push_cast; linarith)),
    ite_eq_left_iff.mpr (fun hnot ↦ absurd ht.2 hnot)]

private lemma unperturbedGenTraj_eq_act {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h t : ℝ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ → ℝ) (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (hh : 0 < h) {l : ℕ}
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    unperturbedGenTraj A B₀ S h M τ w₁ w₂ x₀ t =
      unperturbedActTraj A B₀ S h M τ w₁ w₂ l
        (unperturbedEpochState A B₀ S h M τ w₁ w₂ x₀ l) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt1
  · rw [unperturbedGenTraj_eq_wait A B₀ S M τ w₁ w₂ x₀ hh ⟨by push_cast; linarith, le_rfl⟩,
      unperturbedActTraj]; simp
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
    · rw [show ((3 * l + 3 : ℕ) : ℝ) * h = ((3 * (l + 1) : ℕ) : ℝ) * h by push_cast; ring,
        unperturbedGenTraj_three_mul A B₀ S M τ w₁ w₂ x₀ hh (l + 1), unperturbedEpochState]
      congr 1
    · rw [unperturbedGenTraj_def]; dsimp only
      rw [nat_floor_div_three_mul_gen hh
        ((show ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h by push_cast; linarith).trans
          hlt1.le) hlt2,
        ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hlt1))]

/-- Existence of a Carathéodory solution `unperturbedGenTraj` for the generalized unperturbed
closed-loop system. -/
theorem isCtSol_unperturbedGenTraj {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ → ℝ)
    (w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (hS : IsAdmissibleWeight h S) (hM_meas : ∀ i j, Measurable fun s ↦ M s i j)
    {C_M : ℝ} (hM_bdd : ∀ s : ℝ, ‖M s‖ ≤ C_M) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ h)
    (hw₁ : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₁ volume 0 s)
    (hw₂ : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) :
    let x := unperturbedGenTraj A B₀ S h M τ w₁ w₂ x₀
    IsCtSol A B₀ (genControl A B₀ S h M (ctMeasVarying τ x w₂)) 0 w₁ x := by
  intro x
  have hh := hS.pos_h
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hcont_block : ∀ l : ℕ, ContinuousOn x
      (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) := fun l ↦ by
    let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h
    let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
    have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
    have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
    have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
    have h1 : ContinuousOn x (Set.Icc t₀ a) :=
      (continuousOn_unperturbedWaitTraj A _ ht₀_nn ht₀a hw₁).congr
        fun t ht ↦ unperturbedGenTraj_eq_wait A B₀ S M τ w₁ w₂ x₀ hh ht
    have hact_f := intervalIntegrable_unperturbedActForcing A B₀ hS hM_meas hM_bdd hτ_meas
      hτ_range hw₁ hw₂ l (unperturbedEpochState A B₀ S h M τ w₁ w₂ x₀ l)
    have h2 : ContinuousOn x (Set.Icc a b) :=
      (e.symm.continuous.comp_continuousOn (Matrix.continuousOn_linearVariationOfConstants A _ hab
        ⟨e.toContinuousLinearMap.integrable_comp hact_f.1,
         e.toContinuousLinearMap.integrable_comp hact_f.2⟩)).congr
        fun t ht ↦ unperturbedGenTraj_eq_act A B₀ S M τ w₁ w₂ x₀ hh ht
    rw [← Set.Icc_union_Icc_eq_Icc ht₀a hab]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hx_cont : ContinuousOn x (Set.Ici 0) := by
    have hprefix : ∀ L : ℕ, ContinuousOn x (Set.Icc 0 (((3 * L : ℕ) : ℝ) * h)) := fun L ↦ by
      induction L with
      | zero => simp only [mul_zero, Nat.cast_zero, zero_mul, Set.Icc_self]
                exact continuousOn_singleton _ 0
      | succ L ih =>
        have hunion : Set.Icc 0 (((3 * L : ℕ) : ℝ) * h) ∪
            Set.Icc (((3 * L : ℕ) : ℝ) * h) (((3 * L + 3 : ℕ) : ℝ) * h) =
            Set.Icc 0 (((3 * (L + 1) : ℕ) : ℝ) * h) := by
          simpa [Nat.mul_add] using Set.Icc_union_Icc_eq_Icc
            (mul_nonneg (Nat.cast_nonneg (3 * L)) hh.le)
            (show ((3 * L : ℕ) : ℝ) * h ≤ ((3 * L + 3 : ℕ) : ℝ) * h by push_cast; linarith)
        rw [← hunion]; exact ih.union_of_isClosed (hcont_block L) isClosed_Icc isClosed_Icc
    intro r₀ hr₀
    let L : ℕ := Nat.floor (r₀ / (3 * h)) + 1
    have h3h : 0 < 3 * h := by positivity
    have hr₀_lt : r₀ < ((3 * L : ℕ) : ℝ) * h := by
      have := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (r₀ / (3 * h)))
      simp only [L]; push_cast; linarith
    exact ((hprefix L) r₀ ⟨hr₀, hr₀_lt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio (((3 * L : ℕ) : ℝ) * h), isOpen_Iio, hr₀_lt, fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩)
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    matMulVec A (x s) + matMulVec B₀ (genControl A B₀ S h M (ctMeasVarying τ x w₂) s) +
      (0 : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) s (x s) + w₁ s
  have hg_block : ∀ l : ℕ,
      IntervalIntegrable g volume (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) ∧
      ∀ t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h),
        x t = x (((3 * l : ℕ) : ℝ) * h) + ∫ s in (((3 * l : ℕ) : ℝ) * h)..t, g s := fun l ↦ by
    let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h
    let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
    let v := unperturbedEpochState A B₀ S h M τ w₁ w₂ x₀ l
    have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
    have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
    have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
    have hAx_all : IntervalIntegrable (fun s ↦ matMulVec A (x s)) volume t₀ b :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (ht₀a.trans hab)]
        exact (continuous_matMulVec A).comp_continuousOn
          (hx_cont.mono fun s hs ↦ ht₀_nn.trans hs.1))
    have hw₁_all : IntervalIntegrable w₁ volume t₀ b :=
      (hw₁ t₀ ht₀_nn).symm.trans (hw₁ b (ht₀_nn.trans (ht₀a.trans hab)))
    have hg1 : IntervalIntegrable g volume t₀ a := by
      refine ((hAx_all.mono_set (uIcc_subset_uIcc_of_le ht₀a (ht₀a.trans hab) le_rfl hab)).add
        (hw₁_all.mono_set (uIcc_subset_uIcc_of_le ht₀a (ht₀a.trans hab) le_rfl hab))).congr_ae ?_
      rw [Set.uIoc_of_le ht₀a]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only [g]
        rw [genControl_eq_zero_of_mem_Icc A B₀ S M _ hh ⟨hs.1.le, hs.2⟩,
          matMulVec_zero, Pi.zero_apply, Pi.zero_apply, add_zero, add_zero]
    have hact_f := intervalIntegrable_unperturbedActForcing A B₀ hS hM_meas hM_bdd hτ_meas
      hτ_range hw₁ hw₂ l v
    have hact_eq : ∀ s ∈ Set.Ioc a b,
        g s = matMulVec A (x s) + unperturbedActForcing A B₀ S h M τ w₁ w₂ l v s := fun s hs ↦ by
      have hdel_mem : s - h - τ (s - h) ∈ Set.Icc t₀ a := by
        have : a - h - h = t₀ := by dsimp only [a, t₀]; push_cast; ring
        have : b - h = a := by dsimp only [b, a]; push_cast; ring
        exact ⟨by linarith [hs.1, (hτ_range (s - h)).2], by linarith [hs.2, (hτ_range (s - h)).1]⟩
      have hpos : 0 < s - h := by
        have : a - h = ((3 * l + 1 : ℕ) : ℝ) * h := by dsimp only [a]; push_cast; ring
        have : 0 ≤ a - h := by rw [this]; exact mul_nonneg (Nat.cast_nonneg _) hh.le
        linarith [hs.1]
      dsimp only [g, unperturbedActForcing, x]
      rw [genControl_def, genControl_def, ctMeasVarying_of_pos hpos, ctMeasVarying_of_pos hpos,
        unperturbedGenTraj_eq_wait A B₀ S M τ w₁ w₂ x₀ hh hdel_mem]
      simp only [Pi.zero_apply, add_zero]; abel
    have hg2 : IntervalIntegrable g volume a b := by
      refine ((hAx_all.mono_set (uIcc_subset_uIcc_of_le hab (ht₀a.trans hab) ht₀a le_rfl)).add
        hact_f).congr_ae ?_
      rw [Set.uIoc_of_le hab]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hact_eq s hs).symm
    have hwait_eq : ∀ t ∈ Set.Icc t₀ a, x t = x t₀ + ∫ s in t₀..t, g s := fun t ht ↦ by
      dsimp only [x]
      rw [unperturbedGenTraj_eq_wait A B₀ S M τ w₁ w₂ x₀ hh ht,
        unperturbedGenTraj_three_mul A B₀ S M τ w₁ w₂ x₀ hh l,
        unperturbedWaitTraj_integralEq A v ht₀_nn ht₀a hw₁ t ht]
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le ht.1]
      exact Filter.Eventually.of_forall fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc t₀ a := ⟨hs.1.le, hs.2.trans ht.2⟩
        dsimp only [g, x]
        rw [unperturbedGenTraj_eq_wait A B₀ S M τ w₁ w₂ x₀ hh hs_mem,
          genControl_eq_zero_of_mem_Icc A B₀ S M _ hh hs_mem, matMulVec_zero, Pi.zero_apply,
          Pi.zero_apply, add_zero, add_zero]
    refine ⟨hg1.trans hg2, fun t ht ↦ ?_⟩
    rcases le_or_gt t a with hta | hat
    · exact hwait_eq t ⟨ht.1, hta⟩
    · have hvoc := Matrix.integralEq_linearVariationOfConstants A
        (unperturbedWaitTraj A w₁ t₀ v a).ofLp hab
        ⟨e.toContinuousLinearMap.integrable_comp hact_f.1,
         e.toContinuousLinearMap.integrable_comp hact_f.2⟩ t ⟨hat.le, ht.2⟩
      have hres := congr_arg e.symm hvoc
      rw [map_add] at hres
      have hvw : e.symm (unperturbedWaitTraj A w₁ t₀ v a).ofLp =
          unperturbedWaitTraj A w₁ t₀ v a := rfl
      rw [hvw] at hres
      have hx_act_int : IntervalIntegrable (fun s ↦
          matMulVec A (unperturbedActTraj A B₀ S h M τ w₁ w₂ l v s) +
          unperturbedActForcing A B₀ S h M τ w₁ w₂ l v s) volume a t :=
        ((hAx_all.mono_set (uIcc_subset_uIcc_of_le hat.le (ht₀a.trans hab) ht₀a ht.2)).congr_ae
          (by rw [Set.uIoc_of_le hat.le]; exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            congrArg (matMulVec A) (unperturbedGenTraj_eq_act A B₀ S M τ w₁ w₂ x₀ hh
              ⟨hs.1.le, hs.2.trans ht.2⟩))).add
          (hact_f.mono_set (uIcc_subset_uIcc_of_le hat.le hab le_rfl ht.2))
      have hcomm := e.symm.toContinuousLinearMap.intervalIntegral_comp_comm
        (⟨e.toContinuousLinearMap.integrable_comp hx_act_int.1,
          e.toContinuousLinearMap.integrable_comp hx_act_int.2⟩ :
          IntervalIntegrable (fun s ↦ e (matMulVec A (unperturbedActTraj A B₀ S h M τ w₁ w₂ l v s) +
            unperturbedActForcing A B₀ S h M τ w₁ w₂ l v s)) volume a t)
      have hxa : x a = unperturbedWaitTraj A w₁ t₀ v a := by
        dsimp only [x]; rw [unperturbedGenTraj_eq_wait A B₀ S M τ w₁ w₂ x₀ hh ⟨ht₀a, le_rfl⟩]
      have hg_sub : (∫ s in a..t, g s) = ∫ s in a..t,
          (matMulVec A (unperturbedActTraj A B₀ S h M τ w₁ w₂ l v s) +
          unperturbedActForcing A B₀ S h M τ w₁ w₂ l v s) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le hat.le]
        exact Filter.Eventually.of_forall fun s hs ↦ by
          rw [hact_eq s ⟨hs.1, hs.2.trans ht.2⟩]
          dsimp only [x]
          rw [unperturbedGenTraj_eq_act A B₀ S M τ w₁ w₂ x₀ hh ⟨hs.1.le, hs.2.trans ht.2⟩]
      have hact_t : x t = x a + ∫ s in a..t, g s := by
        rw [hg_sub]
        have hxt : x t = unperturbedActTraj A B₀ S h M τ w₁ w₂ l v t :=
          unperturbedGenTraj_eq_act A B₀ S M τ w₁ w₂ x₀ hh ⟨hat.le, ht.2⟩
        rw [hxt]
        refine hres.trans ?_; rw [hxa]; congr 1
        change e.symm.toContinuousLinearMap _ = _
        refine (congrArg e.symm.toContinuousLinearMap
          (intervalIntegral.integral_congr fun s _ ↦ ?_)).trans
          (hcomm.symm.trans (intervalIntegral.integral_congr fun s _ ↦ e.symm_apply_apply _))
        change _ = (matMulVec A (unperturbedActTraj A B₀ S h M τ w₁ w₂ l v s) +
          unperturbedActForcing A B₀ S h M τ w₁ w₂ l v s).ofLp
        rw [WithLp.ofLp_add, ofLp_matMulVec]; rfl
      have hadd := intervalIntegral.integral_add_adjacent_intervals hg1
        (hg2.mono_set (uIcc_subset_uIcc_of_le hat.le hab le_rfl ht.2))
      rw [hact_t, hwait_eq a ⟨ht₀a, le_rfl⟩, add_assoc, hadd]
  have hg_pref : ∀ L : ℕ, IntervalIntegrable g volume 0 (((3 * L : ℕ) : ℝ) * h) ∧
      x (((3 * L : ℕ) : ℝ) * h) = x 0 + ∫ s in (0 : ℝ)..(((3 * L : ℕ) : ℝ) * h), g s := fun L ↦ by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [show ((3 * (L + 1) : ℕ) : ℝ) * h = ((3 * L + 3 : ℕ) : ℝ) * h by push_cast; ring]
      obtain ⟨hg_L, hstep⟩ := hg_block L
      have hstep' := hstep (((3 * L + 3 : ℕ) : ℝ) * h) ⟨by push_cast; linarith, le_rfl⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals ih.1 hg_L
      exact ⟨ih.1.trans hg_L, by rw [hstep', ih.2, add_assoc, hadd]⟩
  rw [isCtSol_iff]
  refine ⟨hx_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · let L : ℕ := Nat.floor (t / (3 * h)) + 1
    have h3h : 0 < 3 * h := by positivity
    have ht_lt : t < ((3 * L : ℕ) : ℝ) * h := by
      have := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (t / (3 * h)))
      simp only [L]; push_cast; linarith
    exact (hg_pref L).1.mono_set (uIcc_subset_uIcc_of_le ht
      (mul_nonneg (Nat.cast_nonneg _) hh.le) le_rfl ht_lt.le)
  · let l : ℕ := Nat.floor (t / (3 * h))
    have h3h : 0 < 3 * h := by positivity
    have hl_lo : ((3 * l : ℕ) : ℝ) * h ≤ t := by
      have := (le_div_iff₀ h3h).mp (Nat.floor_le (div_nonneg ht h3h.le)); push_cast; linarith
    have hl_hi : t < ((3 * l + 3 : ℕ) : ℝ) * h := by
      have := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (t / (3 * h))); push_cast; linarith
    obtain ⟨hg_l, hstep⟩ := hg_block l
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hg_pref l).1
      (hg_l.mono_set (uIcc_subset_uIcc_of_le hl_lo
        (by push_cast; linarith : ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 3 : ℕ) : ℝ) * h)
        le_rfl hl_hi.le))
    rw [hstep t ⟨hl_lo, hl_hi.le⟩, (hg_pref l).2, add_assoc, hadd]

/-- Uniqueness of Carathéodory solutions on `[0, ∞)` for the generalized unperturbed
closed-loop system. -/
theorem genControl_sol_unique {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ}
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ → ℝ)
    (w₁ w₂ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n))
    (hS : IsAdmissibleWeight h S) (hM_meas : ∀ i j, Measurable fun s ↦ M s i j)
    {C_M : ℝ} (hM_bdd : ∀ s : ℝ, ‖M s‖ ≤ C_M) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ h)
    (hw₂ : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hx0 : x₁ 0 = x₂ 0)
    (hx₁ : IsCtSol A B₀ (genControl A B₀ S h M (ctMeasVarying τ x₁ w₂)) 0 w₁ x₁)
    (hx₂ : IsCtSol A B₀ (genControl A B₀ S h M (ctMeasVarying τ x₂ w₂)) 0 w₁ x₂) :
    Set.EqOn x₁ x₂ (Set.Ici 0) := by
  have hh := hS.pos_h
  have hprefix : ∀ L : ℕ, Set.EqOn x₁ x₂ (Set.Icc 0 (((3 * L : ℕ) : ℝ) * h)) := fun L ↦ by
    induction L with
    | zero =>
      intro t ht; have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1; rw [ht0, hx0]
    | succ L ih =>
      let t₀ : ℝ := ((3 * L : ℕ) : ℝ) * h
      let a : ℝ := ((3 * L + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * (L + 1) : ℕ) : ℝ) * h
      have hb_eq : b = ((3 * L + 3 : ℕ) : ℝ) * h := by dsimp only [b]; push_cast; ring
      have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hh.le
      have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
      have hxt₀ : x₁ t₀ = x₂ t₀ := ih ⟨ht₀_nn, le_rfl⟩
      have hu_wait : ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
          IntervalIntegrable (fun s ↦ matMulVec B₀ (genControl A B₀ S h M y s)) volume t₀ a :=
        fun y ↦
          ((continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin n)))).intervalIntegrable).congr_ae
            (by
              rw [Set.uIoc_of_le ht₀a]
              exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
                dsimp only
                rw [genControl_eq_zero_of_mem_Icc A B₀ S M y hh ⟨hs.1.le, hs.2⟩, matMulVec_zero])
      have hwait_eq : ∀ t ∈ Set.Icc t₀ a, x₁ t = x₂ t := fun t ht ↦ by
        have h1 := hx₁.eq_variationOfConstants_forced ht₀_nn ht₀a
          (hu_wait (ctMeasVarying τ x₁ w₂)) t ht
        have h2 := hx₂.eq_variationOfConstants_forced ht₀_nn ht₀a
          (hu_wait (ctMeasVarying τ x₂ w₂)) t ht
        have hz : ∀ y : ℝ → EuclideanSpace ℝ (Fin n), (∫ s in t₀..t,
            matMulVec (NormedSpace.exp ((t - s) • A))
              (matMulVec B₀ (genControl A B₀ S h M y s))) = 0 := fun y ↦ by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin n)))
            fun s hs ↦ ?_, intervalIntegral.integral_zero]
          rw [Set.uIcc_of_le ht.1] at hs
          rw [genControl_eq_zero_of_mem_Icc A B₀ S M y hh ⟨hs.1, hs.2.trans ht.2⟩,
            matMulVec_zero, matMulVec_zero]
        rw [h1, h2, hxt₀, hz, hz]; simp only [Pi.zero_apply]
      have hx₁_cont : ContinuousOn x₁ (Set.Icc t₀ a) :=
        hx₁.continuousOn.mono fun _ hs ↦ ht₀_nn.trans hs.1
      have hx₂_cont : ContinuousOn x₂ (Set.Icc t₀ a) :=
        hx₂.continuousOn.mono fun _ hs ↦ ht₀_nn.trans hs.1
      have hu1 := hb_eq ▸ intervalIntegrable_genControl_act A B₀ B₀ L hS hM_meas hM_bdd hτ_meas
        hτ_range hx₁_cont hw₂
      have hu2 := hb_eq ▸ intervalIntegrable_genControl_act A B₀ B₀ L hS hM_meas hM_bdd hτ_meas
        hτ_range hx₂_cont hw₂
      intro t ht
      rcases le_or_gt t a with hta | hat
      · by_cases ht0 : t ≤ t₀
        · exact ih ⟨ht.1, ht0⟩
        · exact hwait_eq t ⟨(lt_of_not_ge ht0).le, hta⟩
      · have h1 := hx₁.eq_variationOfConstants_forced (ht₀_nn.trans ht₀a) hab hu1 t ⟨hat.le, ht.2⟩
        have h2 := hx₂.eq_variationOfConstants_forced (ht₀_nn.trans ht₀a) hab hu2 t ⟨hat.le, ht.2⟩
        have hcongr : (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A))
              (matMulVec B₀ (genControl A B₀ S h M (ctMeasVarying τ x₁ w₂) s))) =
            ∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A))
              (matMulVec B₀ (genControl A B₀ S h M (ctMeasVarying τ x₂ w₂) s)) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hat.le] at hs
          have ha_h_pos : 0 < a - h := by
            rw [show a - h = ((3 * L + 1 : ℕ) : ℝ) * h by dsimp only [a]; push_cast; ring]
            positivity
          have hs_pos : 0 < s - h := by linarith [hs.1]
          have hdel_mem : s - h - τ (s - h) ∈ Set.Icc t₀ a := by
            have : a - h - h = t₀ := by dsimp only [a, t₀]; push_cast; ring
            have : b - h = a := by dsimp only [b, a]; push_cast; ring
            exact ⟨by linarith [hs.1, (hτ_range (s - h)).2],
              by linarith [hs.2.trans ht.2, (hτ_range (s - h)).1]⟩
          rw [genControl_def, genControl_def, ctMeasVarying_of_pos hs_pos,
            ctMeasVarying_of_pos hs_pos, hwait_eq _ hdel_mem]
        rw [h1, h2, hwait_eq a ⟨ht₀a, le_rfl⟩, hcongr]; simp only [Pi.zero_apply]
  intro t ht
  let L : ℕ := Nat.floor (t / (3 * h)) + 1
  have h3h : 0 < 3 * h := by positivity
  have ht_lt : t < ((3 * L : ℕ) : ℝ) * h := by
    have hdiv := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (t / (3 * h)))
    simp only [L]; push_cast; linarith
  exact hprefix L ⟨ht, ht_lt.le⟩

end SharedHelpers

end Papers.arxiv_2607_24595
