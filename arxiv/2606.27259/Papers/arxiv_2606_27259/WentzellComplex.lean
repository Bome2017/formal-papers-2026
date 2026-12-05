module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27259.SemigroupOperators
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complexified Wentzell Operator and Resolvent Abscissa Estimates on `[0, L]`

This file sets up the complexification `wentzellComplexHalfLaplacian` of `wentzellHalfLaplacian` on
`C([0, L], ℂ)`, the right-half-plane abscissa `wentzellResolventAbscissa`, and asymptotic bounds
for the principal square-root parameter `cMu z = exp ((1 / 2) * log (2 * z))` used to construct
the decaying-exponential Green's-function resolvent under standard Lean axioms
(`arXiv:2606.27259v1`).

## Main declarations

* `extIccC`: constant extension of a complex continuous function on `[0, L]` to `ℝ`.
* `wentzellComplexHalfLaplacian`: the half-Laplacian on `C([0, L], ℂ)` with sticky boundary
  condition at `0` and general Wentzell boundary condition at `L`.
* `wentzellResolventAbscissa`: right-half-plane abscissa threshold for unrestricted `βL, γL : ℝ`.
* `cMu`: principal complex square root of `2 * z` on `{z : ℂ | 0 < z.re}` and boundary estimates.

## Source correspondence

* Section 3.5 of `main.tex` (lines 1495--1514,
  `remark:wentzell_extension_compact`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2606_27259

/-! ## Interval Extensions and Complex Wentzell Generator -/

/-- Canonical constant extension of a complex continuous function on `[0, L]` to `ℝ`. -/
def extIccC {L : ℝ} (hL : 0 < L) (f : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) : ℂ :=
  f (Set.projIcc 0 L hL.le x)

@[simp] theorem extIccC_apply {L : ℝ} (hL : 0 < L) (f : C(Set.Icc (0 : ℝ) L, ℂ)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) L) : extIccC hL f x = f ⟨x, hx⟩ := by
  unfold extIccC; simp [Set.projIcc_of_mem hL.le hx]

@[simp] theorem extIccC_zero {L : ℝ} (hL : 0 < L) : extIccC hL 0 = 0 := by
  ext; unfold extIccC; simp

@[simp] theorem extIccC_add {L : ℝ} (hL : 0 < L) (f g : C(Set.Icc (0 : ℝ) L, ℂ)) :
    extIccC hL (f + g) = extIccC hL f + extIccC hL g := by
  ext; unfold extIccC; simp

@[simp] theorem extIccC_smul {L : ℝ} (hL : 0 < L) (c : ℂ) (f : C(Set.Icc (0 : ℝ) L, ℂ)) :
    extIccC hL (c • f) = fun x => c * extIccC hL f x := by
  ext; unfold extIccC; simp

/-- Continuity of `extIccC hL f` on `ℝ`. -/
theorem continuous_extIccC {L : ℝ} (hL : 0 < L) (f : C(Set.Icc (0 : ℝ) L, ℂ)) :
    Continuous (extIccC hL f) := by
  unfold extIccC; exact f.continuous.comp continuous_projIcc

/-- Uniform bound on `extIccC hL f` by `‖f‖`. -/
theorem norm_extIccC_le {L : ℝ} (hL : 0 < L) (f : C(Set.Icc (0 : ℝ) L, ℂ)) (x : ℝ) :
    ‖extIccC hL f x‖ ≤ ‖f‖ := by
  unfold extIccC; exact f.norm_coe_le_norm _

private lemma iteratedDerivWithin_zero_at {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L)
    (n : ℕ) (hn : 1 ≤ n) :
    iteratedDerivWithin n (fun _ : ℝ => (0 : ℂ)) (Set.Icc 0 L) x = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL) contDiffAt_const hx]
  cases n with
  | zero => omega
  | succ k => simp

private def wentzellComplexDomain (L κ βL γL : ℝ) (hL : 0 < L) :
    Submodule ℂ C(Set.Icc (0 : ℝ) L, ℂ) where
  carrier := {f | ContDiffOn ℝ 2 (extIccC hL f) (Set.Icc 0 L) ∧
    iteratedDerivWithin 1 (extIccC hL f) (Set.Icc 0 L) 0 =
      (κ : ℂ) * iteratedDerivWithin 2 (extIccC hL f) (Set.Icc 0 L) 0 ∧
    (1 / 2 : ℂ) * iteratedDerivWithin 2 (extIccC hL f) (Set.Icc 0 L) L +
      (βL : ℂ) * iteratedDerivWithin 1 (extIccC hL f) (Set.Icc 0 L) L +
      (γL : ℂ) * f ⟨L, Set.right_mem_Icc.mpr hL.le⟩ = 0}
  zero_mem' := by
    have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
    refine ⟨?_, ?_, ?_⟩
    · rw [extIccC_zero]; exact contDiffOn_const (c := (0 : ℂ))
    · rw [extIccC_zero]
      change iteratedDerivWithin 1 (fun _ : ℝ => (0 : ℂ)) (Set.Icc 0 L) 0 =
        (κ : ℂ) * iteratedDerivWithin 2 (fun _ : ℝ => (0 : ℂ)) (Set.Icc 0 L) 0
      rw [iteratedDerivWithin_zero_at hL h0m 1 le_rfl,
        iteratedDerivWithin_zero_at hL h0m 2 (by norm_num), mul_zero]
    · rw [extIccC_zero]
      change (1 / 2 : ℂ) * iteratedDerivWithin 2 (fun _ : ℝ => (0 : ℂ)) (Set.Icc 0 L) L +
        (βL : ℂ) * iteratedDerivWithin 1 (fun _ : ℝ => (0 : ℂ)) (Set.Icc 0 L) L +
        (γL : ℂ) * (0 : C(Set.Icc (0 : ℝ) L, ℂ)) ⟨L, hLm⟩ = 0
      rw [iteratedDerivWithin_zero_at hL hLm 2 (by norm_num),
        iteratedDerivWithin_zero_at hL hLm 1 le_rfl]
      simp
  add_mem' := by
    rintro f g ⟨hf, hf0, hfL⟩ ⟨hg, hg0, hgL⟩
    have dadd {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
        iteratedDerivWithin m (extIccC hL (f + g)) (Set.Icc 0 L) x =
          iteratedDerivWithin m (extIccC hL f) (Set.Icc 0 L) x +
            iteratedDerivWithin m (extIccC hL g) (Set.Icc 0 L) x := by
      rw [extIccC_add]; exact iteratedDerivWithin_add hx (uniqueDiffOn_Icc hL)
        ((hf.contDiffWithinAt hx).of_le hm) ((hg.contDiffWithinAt hx).of_le hm)
    refine ⟨by rw [extIccC_add]; exact hf.add hg, ?_, ?_⟩
    · rw [dadd one_le_two (Set.left_mem_Icc.mpr hL.le),
        dadd le_rfl (Set.left_mem_Icc.mpr hL.le), hf0, hg0]; ring
    · rw [dadd one_le_two (Set.right_mem_Icc.mpr hL.le),
        dadd le_rfl (Set.right_mem_Icc.mpr hL.le), ContinuousMap.add_apply]
      linear_combination hfL + hgL
  smul_mem' := by
    rintro c f ⟨hf, hf0, hfL⟩
    have dsm {m : ℕ} (hm : (m : WithTop ℕ∞) ≤ 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
        iteratedDerivWithin m (extIccC hL (c • f)) (Set.Icc 0 L) x =
          c * iteratedDerivWithin m (extIccC hL f) (Set.Icc 0 L) x := by
      rw [extIccC_smul]
      exact iteratedDerivWithin_const_mul hx (uniqueDiffOn_Icc hL) c
        ((hf.contDiffWithinAt hx).of_le hm)
    refine ⟨by rw [extIccC_smul]; exact contDiffOn_const.mul hf, ?_, ?_⟩
    · rw [dsm one_le_two (Set.left_mem_Icc.mpr hL.le),
        dsm le_rfl (Set.left_mem_Icc.mpr hL.le), hf0]; ring
    · rw [dsm one_le_two (Set.right_mem_Icc.mpr hL.le),
        dsm le_rfl (Set.right_mem_Icc.mpr hL.le), ContinuousMap.smul_apply, smul_eq_mul]
      linear_combination c * hfL

/-- The complexified Wentzell half-Laplacian on `C([0, L], ℂ)`. -/
def wentzellComplexHalfLaplacian (L κ βL γL : ℝ) (hL : 0 < L) :
    C(Set.Icc (0 : ℝ) L, ℂ) →ₗ.[ℂ] C(Set.Icc (0 : ℝ) L, ℂ) where
  domain := wentzellComplexDomain L κ βL γL hL
  toFun :=
    { toFun := fun f =>
        ⟨fun x => (1 / 2 : ℂ) * iteratedDerivWithin 2 (extIccC hL f.1) (Set.Icc 0 L) x.1,
          (continuousOn_const.mul
            (f.2.1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL))).comp_continuous
            continuous_subtype_val fun x => x.2⟩
      map_add' := fun f g => by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, Submodule.coe_add, extIccC_add]
        rw [iteratedDerivWithin_add x.2 (uniqueDiffOn_Icc hL) (f.2.1.contDiffWithinAt x.2)
          (g.2.1.contDiffWithinAt x.2)]; ring
      map_smul' := fun c f => by
        ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, SetLike.val_smul,
          extIccC_smul, RingHom.id_apply, smul_eq_mul]
        rw [iteratedDerivWithin_const_mul x.2 (uniqueDiffOn_Icc hL) c
          (f.2.1.contDiffWithinAt x.2)]
        ring }

/-- Membership characterization for the domain of `wentzellComplexHalfLaplacian`. -/
theorem mem_wentzellComplexHalfLaplacian_domain_iff (L κ βL γL : ℝ) (hL : 0 < L)
    (f : C(Set.Icc (0 : ℝ) L, ℂ)) :
    f ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain ↔
      ContDiffOn ℝ 2 (extIccC hL f) (Set.Icc 0 L) ∧
        iteratedDerivWithin 1 (extIccC hL f) (Set.Icc 0 L) 0 =
          (κ : ℂ) * iteratedDerivWithin 2 (extIccC hL f) (Set.Icc 0 L) 0 ∧
        (1 / 2 : ℂ) * iteratedDerivWithin 2 (extIccC hL f) (Set.Icc 0 L) L +
          (βL : ℂ) * iteratedDerivWithin 1 (extIccC hL f) (Set.Icc 0 L) L +
          (γL : ℂ) * f ⟨L, Set.right_mem_Icc.mpr hL.le⟩ = 0 := by
  unfold wentzellComplexHalfLaplacian wentzellComplexDomain
  exact Iff.rfl

@[simp] theorem wentzellComplexHalfLaplacian_apply {L κ βL γL : ℝ} {hL : 0 < L}
    (f : (wentzellComplexHalfLaplacian L κ βL γL hL).domain) (x : Set.Icc (0 : ℝ) L) :
    wentzellComplexHalfLaplacian L κ βL γL hL f x =
      (1 / 2 : ℂ) * iteratedDerivWithin 2 (extIccC hL f.1) (Set.Icc 0 L) x.1 := by
  dsimp [wentzellComplexHalfLaplacian]; rfl

/-- Domain membership criterion via a `C^2([0, L], ℂ)` representative `g`. -/
theorem mem_wentzellComplex_of_contDiffOn {L κ βL γL : ℝ} {hL : 0 < L}
    {f : C(Set.Icc (0 : ℝ) L, ℂ)} {g : ℝ → ℂ}
    (heq : ∀ x ∈ Set.Icc (0 : ℝ) L, extIccC hL f x = g x)
    (hg : ContDiffOn ℝ 2 g (Set.Icc 0 L))
    (h0 : iteratedDerivWithin 1 g (Set.Icc 0 L) 0 =
      (κ : ℂ) * iteratedDerivWithin 2 g (Set.Icc 0 L) 0)
    (hLbc : (1 / 2 : ℂ) * iteratedDerivWithin 2 g (Set.Icc 0 L) L +
      (βL : ℂ) * iteratedDerivWithin 1 g (Set.Icc 0 L) L + (γL : ℂ) * g L = 0) :
    f ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain := by
  rw [mem_wentzellComplexHalfLaplacian_domain_iff]
  have d1 := iteratedDerivWithin_congr (n := 1) heq
  have d2 := iteratedDerivWithin_congr (n := 2) heq
  have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
  refine ⟨hg.congr heq, by rw [d1 h0m, d2 h0m]; exact h0,
    by rw [d1 hLm, d2 hLm, ← extIccC_apply hL f hLm, heq L hLm]; exact hLbc⟩

/-! ## Resolvent Abscissa and Complex Wave Parameter Bounds -/

/-- Explicit right-half-plane abscissa threshold for `wentzellHalfLaplacian`. -/
def wentzellResolventAbscissa (L κ βL γL : ℝ) : ℝ :=
  max (32 * (βL ^ 2 + |γL| + 1)) (max ((Real.log 8 / L) ^ 2) (if κ = 0 then 1 else 2 / κ ^ 2))

/-- Definitional unfolding of `wentzellResolventAbscissa`. -/
theorem wentzellResolventAbscissa_def (L κ βL γL : ℝ) :
    wentzellResolventAbscissa L κ βL γL =
      max (32 * (βL ^ 2 + |γL| + 1))
        (max ((Real.log 8 / L) ^ 2) (if κ = 0 then 1 else 2 / κ ^ 2)) := by
  unfold wentzellResolventAbscissa; rfl

/-- Universal lower bound `32 ≤ wentzellResolventAbscissa L κ βL γL`. -/
theorem wentzellResolventAbscissa_ge_32 (L κ βL γL : ℝ) :
    32 ≤ wentzellResolventAbscissa L κ βL γL := by
  rw [wentzellResolventAbscissa_def]
  exact le_trans (by nlinarith [sq_nonneg βL, abs_nonneg γL]) (le_max_left _ _)

/-- Principal complex square root `μ(z) = exp ((1 / 2) * log (2 * z))` of `2 * z`. -/
def cMu (z : ℂ) : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log (2 * z))

/-- Defining square identity `cMu z ^ 2 = 2 * z` on `{z : ℂ | 0 < z.re}`. -/
theorem cMu_sq {z : ℂ} (hz : 0 < z.re) : cMu z ^ 2 = 2 * z := by
  have h2z : (2 : ℂ) * z ≠ 0 := fun h => by
    have hr := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.zero_re] at hr
    linarith
  dsimp [cMu]
  rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log (2 * z) +
      (1 / 2 : ℂ) * Complex.log (2 * z) = Complex.log (2 * z) by ring, Complex.exp_log h2z]

/-- Non-vanishing of `cMu z`. -/
theorem cMu_ne_zero (z : ℂ) : cMu z ≠ 0 := by
  unfold cMu; exact Complex.exp_ne_zero _

/-- Positivity of `(cMu z).re` for `0 < z.re`. -/
theorem cMu_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (cMu z).re := by
  have h2zre : 0 < ((2 : ℂ) * z).re := by simp [hz]
  have harg : |Complex.arg (2 * z)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2zre)
  dsimp [cMu]
  rw [Complex.exp_re]
  have him : ((1 / 2 : ℂ) * Complex.log (2 * z)).im = Complex.arg (2 * z) / 2 := by
    simp [Complex.log_im]; ring
  rw [him]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  rcases abs_lt.mp harg with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- Norm identity `‖cMu z‖ = √(2 * ‖z‖)` for `0 < z.re`. -/
theorem cMu_norm {z : ℂ} (hz : 0 < z.re) : ‖cMu z‖ = Real.sqrt (2 * ‖z‖) := by
  have hsq : ‖cMu z‖ ^ 2 = 2 * ‖z‖ := by
    calc ‖cMu z‖ ^ 2 = ‖cMu z ^ 2‖ := (norm_pow _ 2).symm
      _ = ‖(2 : ℂ) * z‖ := by rw [cMu_sq hz]
      _ = 2 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_lt_cMu_re_sq {z : ℂ} (hz : 0 < z.re) : ‖z‖ < (cMu z).re ^ 2 := by
  have h1 : (cMu z).re ^ 2 + (cMu z).im ^ 2 = 2 * ‖z‖ := by
    have hns : Complex.normSq (cMu z) = ‖cMu z‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [cMu_norm hz, Real.sq_sqrt (by positivity), Complex.normSq_apply] at hns
    linarith [sq (cMu z).re, sq (cMu z).im]
  have h2 : (cMu z).re ^ 2 - (cMu z).im ^ 2 = 2 * z.re := by
    have hre := congrArg Complex.re (cMu_sq hz)
    simpa [sq, Complex.mul_re] using hre
  linarith

/-- Lower bound `‖z‖ < ‖cMu z‖ * (cMu z).re` for `0 < z.re`. -/
theorem cMu_re_mul_norm_ge {z : ℂ} (hz : 0 < z.re) : ‖z‖ < ‖cMu z‖ * (cMu z).re := by
  have hre : Real.sqrt ‖z‖ < (cMu z).re := by
    rw [Real.sqrt_lt' (cMu_re_pos hz)]; exact norm_lt_cMu_re_sq hz
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.re_le_norm z)
  calc ‖z‖ = Real.sqrt ‖z‖ * Real.sqrt ‖z‖ := (Real.mul_self_sqrt hzpos.le).symm
    _ ≤ Real.sqrt (2 * ‖z‖) * Real.sqrt ‖z‖ := by gcongr; linarith
    _ < ‖cMu z‖ * (cMu z).re := by
        rw [cMu_norm hz]; exact mul_lt_mul_of_pos_left hre (Real.sqrt_pos.mpr (by positivity))

/-- Exponential decay across `[0, L]` above `wentzellResolventAbscissa`. -/
theorem cMu_exp_neg_le {L κ βL γL : ℝ} (hL : 0 < L) {z : ℂ}
    (hz : wentzellResolventAbscissa L κ βL γL < z.re) :
    ‖Complex.exp (-cMu z * (L : ℂ))‖ ≤ 1 / 8 := by
  have hzre : 0 < z.re :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le
  have hsq : (Real.log 8 / L) ^ 2 < (cMu z).re ^ 2 := by
    calc (Real.log 8 / L) ^ 2
        ≤ wentzellResolventAbscissa L κ βL γL := by
          rw [wentzellResolventAbscissa_def]; exact (le_max_left _ _).trans (le_max_right _ _)
      _ < z.re := hz
      _ ≤ ‖z‖ := Complex.re_le_norm z
      _ < (cMu z).re ^ 2 := norm_lt_cMu_re_sq hzre
  have hlt : Real.log 8 / L < (cMu z).re := by nlinarith [cMu_re_pos hzre]
  have hmul : Real.log 8 < (cMu z).re * L := (div_lt_iff₀ hL).mp hlt
  rw [Complex.norm_exp]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  calc Real.exp (-(cMu z).re * L)
      ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 8 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- Contraction factor inequality at the sticky left endpoint `x = 0`. -/
theorem cMu_sub_le_add {κ : ℝ} (hκ : 0 ≤ κ) {z : ℂ} (hz : 0 < z.re) :
    ‖cMu z - 2 * (κ : ℂ) * z‖ ≤ ‖cMu z + 2 * (κ : ℂ) * z‖ := by
  have hre : 0 < (cMu z * starRingEnd ℂ z).re := by
    have hz_eq : z = (1 / 2 : ℂ) * cMu z ^ 2 := by
      have h := cMu_sq hz
      linear_combination -h / 2
    have hconj : starRingEnd ℂ z = (1 / 2 : ℂ) * (starRingEnd ℂ (cMu z)) ^ 2 := by
      have h2 : starRingEnd ℂ (2 : ℂ) = 2 := Complex.conj_ofReal 2
      conv_lhs => rw [hz_eq]
      simp [map_mul, map_pow, h2]
    have hmul : cMu z * starRingEnd ℂ z =
        (1 / 2 : ℂ) * ((Complex.normSq (cMu z) : ℝ) : ℂ) * starRingEnd ℂ (cMu z) := by
      rw [hconj, sq]
      have hmc : cMu z * starRingEnd ℂ (cMu z) = (Complex.normSq (cMu z) : ℝ) :=
        Complex.mul_conj (cMu z)
      calc cMu z * ((1 / 2 : ℂ) * (starRingEnd ℂ (cMu z) * starRingEnd ℂ (cMu z)))
          = (1 / 2 : ℂ) * (cMu z * starRingEnd ℂ (cMu z)) * starRingEnd ℂ (cMu z) := by ring
        _ = (1 / 2 : ℂ) * ((Complex.normSq (cMu z) : ℝ) : ℂ) * starRingEnd ℂ (cMu z) := by
            rw [hmc]
    rw [hmul]
    have hpos : 0 < Complex.normSq (cMu z) := by
      rw [Complex.normSq_eq_norm_sq, cMu_norm hz]
      have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
      exact pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos (norm_pos_iff.mpr hz0))) 2
    simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im] using
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hpos) (cMu_re_pos hz)
  have hns : Complex.normSq (cMu z - 2 * (κ : ℂ) * z) ≤
      Complex.normSq (cMu z + 2 * (κ : ℂ) * z) := by
    have hd : Complex.normSq (cMu z + 2 * (κ : ℂ) * z) -
        Complex.normSq (cMu z - 2 * (κ : ℂ) * z) =
        8 * κ * (cMu z * starRingEnd ℂ z).re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hκ) hre.le]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  exact hns

/-- Lower bound `κ * ‖z‖ ≤ ‖cMu z + 2 * κ * z‖` when `0 < κ` above `wentzellResolventAbscissa`. -/
theorem cMu_denom0_lower {L κ βL γL : ℝ} (hκ : 0 < κ) {z : ℂ}
    (hz : wentzellResolventAbscissa L κ βL γL < z.re) :
    κ * ‖z‖ ≤ ‖cMu z + 2 * (κ : ℂ) * z‖ := by
  have hzre : 0 < z.re :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le
  have hr : 2 / κ ^ 2 < ‖z‖ := by
    have hif : (if κ = 0 then (1 : ℝ) else 2 / κ ^ 2) = 2 / κ ^ 2 := by simp [hκ.ne']
    calc 2 / κ ^ 2 = (if κ = 0 then (1 : ℝ) else 2 / κ ^ 2) := hif.symm
      _ ≤ wentzellResolventAbscissa L κ βL γL := by
          rw [wentzellResolventAbscissa_def]; exact (le_max_right _ _).trans (le_max_right _ _)
      _ < z.re := hz
      _ ≤ ‖z‖ := Complex.re_le_norm z
  have hμle : ‖cMu z‖ ≤ κ * ‖z‖ := by
    rw [cMu_norm hzre, Real.sqrt_le_left (by positivity)]
    have hmul : 2 ≤ ‖z‖ * κ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hκ)).mp hr.le
    nlinarith [norm_nonneg z]
  have hrev := norm_sub_norm_le (2 * (κ : ℂ) * z) (-cMu z)
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hκ.le, add_comm] at hrev
  linarith

/-- Non-vanishing of the left boundary denominator `cMu z + 2 * κ * z`. -/
theorem cMu_denom0_ne_zero {L κ βL γL : ℝ} (hκ : 0 ≤ κ) {z : ℂ}
    (hz : wentzellResolventAbscissa L κ βL γL < z.re) :
    cMu z + 2 * (κ : ℂ) * z ≠ 0 := by
  have hzre : 0 < z.re :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le
  rcases eq_or_lt_of_le hκ with rfl | hκpos
  · simpa using cMu_ne_zero z
  · have hge := cMu_denom0_lower hκpos hz
    intro hzero
    rw [hzero, norm_zero] at hge
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hzre (Complex.re_le_norm z)
    linarith [mul_pos hκpos hzpos]

/-- Diagonal-dominance bounds at the right Wentzell endpoint `x = L`. -/
theorem cMu_wentzell_coeff_bounds {L κ βL γL : ℝ} {z : ℂ}
    (hz : wentzellResolventAbscissa L κ βL γL < z.re) :
    (1 / 2 : ℝ) * ‖z‖ ≤ ‖z + (βL : ℂ) * cMu z + (γL : ℂ)‖ ∧
      ‖z - (βL : ℂ) * cMu z + (γL : ℂ)‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by
  have hzn : wentzellResolventAbscissa L κ βL γL < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hzre : 0 < z.re :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hz.le
  have h32 : 32 * (βL ^ 2 + |γL| + 1) < ‖z‖ := by
    rw [wentzellResolventAbscissa_def] at hzn
    exact lt_of_le_of_lt (le_max_left _ _) hzn
  have hβ : ‖(βL : ℂ) * cMu z‖ ≤ (1 / 4 : ℝ) * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, cMu_norm hzre]
    have hsq : (|βL| * Real.sqrt (2 * ‖z‖)) ^ 2 ≤ ((1 / 4 : ℝ) * ‖z‖) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      have hβz : 32 * βL ^ 2 ≤ ‖z‖ := by linarith [abs_nonneg γL]
      nlinarith [norm_nonneg z]
    exact le_of_sq_le_sq hsq (by positivity)
  have hγ : ‖(γL : ℂ)‖ ≤ (1 / 4 : ℝ) * ‖z‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [sq_nonneg βL, abs_nonneg γL]
  have htri1 : ‖(βL : ℂ) * cMu z + (γL : ℂ)‖ ≤ (1 / 2 : ℝ) * ‖z‖ :=
    (norm_add_le _ _).trans (by linarith)
  have htri2 : ‖-((βL : ℂ) * cMu z) + (γL : ℂ)‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    calc ‖-((βL : ℂ) * cMu z) + (γL : ℂ)‖
        ≤ ‖-((βL : ℂ) * cMu z)‖ + ‖(γL : ℂ)‖ := norm_add_le _ _
      _ = ‖(βL : ℂ) * cMu z‖ + ‖(γL : ℂ)‖ := by rw [norm_neg]
      _ ≤ (1 / 2 : ℝ) * ‖z‖ := by linarith
  refine ⟨?_, ?_⟩
  · have hrev := norm_sub_norm_le z (-((βL : ℂ) * cMu z + (γL : ℂ)))
    rw [sub_neg_eq_add, norm_neg, ← add_assoc] at hrev
    linarith
  · rw [sub_eq_add_neg, add_assoc]
    exact (norm_add_le z _).trans (by linarith)

end Papers.arxiv_2606_27259

end
