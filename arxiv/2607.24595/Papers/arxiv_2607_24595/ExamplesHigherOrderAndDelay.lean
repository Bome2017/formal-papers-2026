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

public import Papers.arxiv_2607_24595.ContinuousFastVarying
public import Papers.arxiv_2607_24595.ContinuousNominal
public import Papers.arxiv_2607_24595.ContinuousPerturbed

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 4 Simulation Examples: Examples 3–4 (`paper.tex:1712-1785`)

Formalization of Section 4 (*Simulation Results*, Examples 3–4) of `arXiv:2607.24595v3` (
*Fixed-time stabilization of systems with nilpotent matrices in the presence of large unknown
delays*), covering the triple integrator, fast-varying scalar delay trajectories, and shared
integral/piecewise helpers, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Examples 1–2 live in `Papers.arxiv_2607_24595.ExamplesAndCounterexamples`.

## Main declarations

* **Shared helpers**: `integral_sin_pi_sq_two_three`, `integral_sub_one_mul_sin_pi_sq_two_three`.
* **Example 3 (`paper.tex:1712-1765`)**: `ex3A`, `ex3B0`, `ex3A_cube_eq_zero`, `ex3A_sq_ne_zero`,
  `ex3_isControllable`, `ex3_ctNominalAssump`, `ex3_general_fixedTime`,
  `ex3_special_ic_one_period`, `ex3_special_ic_noisy_fixedTimeISS`, `ex3_noise_free_witness`, and
  `ex3_special_ic_noisy_witness`.
* **Example 4 (`paper.tex:1766-1785`)**: `ex4Tau`, `ex4B0`, `measurable_ex4Tau`,
  `ex4Tau_mem_Icc`, `ex4_isControllable`, `ex4_ctGramian_five`, `ex4_ctGainBlock_five`,
  `ex4EpochState`, `ex4ClosedLoopTraj`, `isCtSol_ex4ClosedLoopTraj`, `ex4_noise_free_witness`, and
  `ex4_noisy_fixedTimeISS_witness`.
-/

public section

namespace Papers.arxiv_2607_24595

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section SharedHelpers

private lemma nat_floor_div_three_mul_here {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (hl : ((3 * l : ℕ) : ℝ) * h ≤ t) (hr : t < ((3 * l + 3 : ℕ) : ℝ) * h) :
    Nat.floor (t / (3 * h)) = l := by
  have h3h : 0 < 3 * h := by positivity
  refine (Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans hl)
    h3h.le)).mpr ⟨(le_div_iff₀ h3h).mpr (by push_cast at hl ⊢; linarith),
      (div_lt_iff₀ h3h).mpr (by push_cast at hr ⊢; linarith)⟩

private lemma floor_div_three_mul_le {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    ((3 * Nat.floor (t / (3 * h)) : ℕ) : ℝ) * h ≤ t := by
  have h3h : 0 < 3 * h := by positivity
  have hfl := (le_div_iff₀ h3h).mp (Nat.floor_le (div_nonneg ht h3h.le)); push_cast; linarith

private lemma lt_floor_div_three_mul_add {h t : ℝ} (hh : 0 < h) :
    t < ((3 * Nat.floor (t / (3 * h)) + 3 : ℕ) : ℝ) * h := by
  have h3h : 0 < 3 * h := by positivity
  have hfl := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (t / (3 * h))); push_cast; linarith

private lemma isCtSol_of_period_pieces {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} {h : ℝ} (hh : 0 < h)
    (hwait_cont : ∀ l : ℕ, ContinuousOn x
      (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)))
    (hact_cont : ∀ l : ℕ, ContinuousOn x
      (Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)))
    (hwait_int : ∀ l : ℕ, IntervalIntegrable
      (fun s ↦ matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) volume
      (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h))
    (hact_int : ∀ l : ℕ, IntervalIntegrable
      (fun s ↦ matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) volume
      (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h))
    (hwait_eq : ∀ l : ℕ, ∀ t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h),
      x t = x (((3 * l : ℕ) : ℝ) * h) + ∫ s in (((3 * l : ℕ) : ℝ) * h)..t,
        (matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s))
    (hact_eq : ∀ l : ℕ, ∀ t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h),
      x t = x (((3 * l + 2 : ℕ) : ℝ) * h) + ∫ s in (((3 * l + 2 : ℕ) : ℝ) * h)..t,
        (matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s)) :
    IsCtSol A B u f w₁ x := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s
  have hblock_cont : ∀ l : ℕ, ContinuousOn x
      (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) := fun l ↦ by
    rw [← Set.Icc_union_Icc_eq_Icc
      (show ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h by push_cast; linarith)
      (show ((3 * l + 2 : ℕ) : ℝ) * h ≤ ((3 * l + 3 : ℕ) : ℝ) * h by push_cast; linarith)]
    exact (hwait_cont l).union_of_isClosed (hact_cont l) isClosed_Icc isClosed_Icc
  have hprefix_cont : ∀ L : ℕ, ContinuousOn x (Set.Icc 0 (((3 * L : ℕ) : ℝ) * h)) := by
    intro L; induction L with
    | zero => simp
    | succ L ih =>
      have hunion : Set.Icc 0 (((3 * L : ℕ) : ℝ) * h) ∪
          Set.Icc (((3 * L : ℕ) : ℝ) * h) (((3 * L + 3 : ℕ) : ℝ) * h) =
          Set.Icc 0 (((3 * (L + 1) : ℕ) : ℝ) * h) := by
        simpa [Nat.mul_add] using Set.Icc_union_Icc_eq_Icc
          (mul_nonneg (Nat.cast_nonneg (3 * L)) hh.le)
          (show ((3 * L : ℕ) : ℝ) * h ≤ ((3 * L + 3 : ℕ) : ℝ) * h by push_cast; linarith)
      rw [← hunion]; exact ih.union_of_isClosed (hblock_cont L) isClosed_Icc isClosed_Icc
  have hlt_L : ∀ t₀ : ℝ, t₀ < ((3 * (Nat.floor (t₀ / (3 * h)) + 1) : ℕ) : ℝ) * h := fun t₀ ↦ by
    simpa [Nat.mul_add] using lt_floor_div_three_mul_add hh (t := t₀)
  have hx_cont : ContinuousOn x (Set.Ici 0) := fun t₀ ht₀ ↦ by
    let L : ℕ := Nat.floor (t₀ / (3 * h)) + 1
    exact ((hprefix_cont L) t₀ ⟨ht₀, (hlt_L t₀).le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio (((3 * L : ℕ) : ℝ) * h), isOpen_Iio, hlt_L t₀, fun u hu ↦ ⟨hu.2, hu.1.le⟩⟩)
  have hblock_int : ∀ l : ℕ, IntervalIntegrable g volume
      (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) :=
    fun l ↦ (hwait_int l).trans (hact_int l)
  have hprefix_int : ∀ L : ℕ, IntervalIntegrable g volume 0 (((3 * L : ℕ) : ℝ) * h) := by
    intro L; induction L with
    | zero => simp
    | succ L ih =>
      rw [show ((3 * (L + 1) : ℕ) : ℝ) * h = ((3 * L + 3 : ℕ) : ℝ) * h by push_cast; ring]
      exact ih.trans (hblock_int L)
  have hblock_eq : ∀ l : ℕ,
      ∀ t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h),
        x t = x (((3 * l : ℕ) : ℝ) * h) + ∫ s in (((3 * l : ℕ) : ℝ) * h)..t, g s := by
    intro l t ht; by_cases htb : t ≤ ((3 * l + 2 : ℕ) : ℝ) * h
    · exact hwait_eq l t ⟨ht.1, htb⟩
    · have hbt : ((3 * l + 2 : ℕ) : ℝ) * h ≤ t := (not_le.mp htb).le
      have h12 : ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h := by push_cast; linarith
      have h13 : ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 3 : ℕ) : ℝ) * h := by push_cast; linarith
      have hsub1 : Set.uIcc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h) ⊆
          Set.uIcc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) := by
        rw [Set.uIcc_of_le h12, Set.uIcc_of_le h13]
        exact Set.Icc_subset_Icc_right (by push_cast; linarith)
      have hsub2 : Set.uIcc (((3 * l + 2 : ℕ) : ℝ) * h) t ⊆
          Set.uIcc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) := by
        rw [Set.uIcc_of_le hbt, Set.uIcc_of_le h13]; exact Set.Icc_subset_Icc h12 ht.2
      rw [hact_eq l t ⟨hbt, ht.2⟩, hwait_eq l _ ⟨h12, le_rfl⟩, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals
          ((hblock_int l).mono_set hsub1) ((hblock_int l).mono_set hsub2)]
  have hepoch_eq : ∀ L : ℕ,
      x (((3 * L : ℕ) : ℝ) * h) = x 0 + ∫ s in (0 : ℝ)..(((3 * L : ℕ) : ℝ) * h), g s := by
    intro L; induction L with
    | zero => simp
    | succ L ih =>
      rw [show ((3 * (L + 1) : ℕ) : ℝ) * h = ((3 * L + 3 : ℕ) : ℝ) * h by push_cast; ring,
        hblock_eq L _ ⟨by push_cast; linarith, le_rfl⟩, ih, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals (hprefix_int L) (hblock_int L)]
  rw [isCtSol_iff]; refine ⟨hx_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hprefix_int (Nat.floor (t / (3 * h)) + 1)).mono_set (Set.uIcc_subset_uIcc
      Set.left_mem_uIcc (by rw [Set.uIcc_of_le (by positivity)]; exact ⟨ht, (hlt_L t).le⟩))
  · let l : ℕ := Nat.floor (t / (3 * h))
    have hl_le : ((3 * l : ℕ) : ℝ) * h ≤ t := floor_div_three_mul_le hh ht
    have hl_lt : t < ((3 * l + 3 : ℕ) : ℝ) * h := lt_floor_div_three_mul_add hh
    have hsub : Set.uIcc (((3 * l : ℕ) : ℝ) * h) t ⊆
        Set.uIcc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by push_cast; linarith)]; exact ⟨hl_le, hl_lt.le⟩)
    have hfull := hblock_eq l t ⟨hl_le, hl_lt.le⟩
    rwa [hepoch_eq l, add_assoc, intervalIntegral.integral_add_adjacent_intervals
      (hprefix_int l) ((hblock_int l).mono_set hsub)] at hfull

private lemma cos_two_pi_mul_eq (s : ℝ) :
    Real.cos (2 * Real.pi * s) = 1 - 2 * (Real.sin (Real.pi * s)) ^ 2 := by
  have hpyth := Real.cos_sq_add_sin_sq (Real.pi * s)
  rw [show 2 * Real.pi * s = 2 * (Real.pi * s) by ring, Real.cos_two_mul']; linarith

/-- Integral of `sin(π s)^2` over `[2, 3]` equals `1 / 2`. -/
theorem integral_sin_pi_sq_two_three :
    (∫ s in (2 : ℝ)..(3 : ℝ), (Real.sin (Real.pi * s)) ^ 2) = 1 / 2 := by
  let F : ℝ → ℝ := fun s ↦ s / 2 - Real.sin (2 * Real.pi * s) / (4 * Real.pi)
  have hderiv : ∀ s ∈ Set.uIcc (2 : ℝ) (3 : ℝ),
      HasDerivAt F ((Real.sin (Real.pi * s)) ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
    have harg : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    convert h1.sub ((harg.sin).div_const (4 * Real.pi)) using 1
    rw [cos_two_pi_mul_eq]; field_simp [Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (2 : ℝ) ≤ 3)
    (fun s hs ↦ (hderiv s (by rwa [Set.uIcc_of_le (by norm_num)])).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Ioo_subset_Icc_self hs))
    ((by fun_prop : Continuous fun s : ℝ ↦ (Real.sin (Real.pi * s)) ^ 2).intervalIntegrable 2 3)]
  dsimp only [F]; rw [show 2 * Real.pi * 3 = ((6 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, show 2 * Real.pi * 2 = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]; norm_num

/-- Integral of `(s - 1) * sin(π s)^2` over `[2, 3]` equals `3 / 4`. -/
theorem integral_sub_one_mul_sin_pi_sq_two_three :
    (∫ s in (2 : ℝ)..(3 : ℝ), (s - 1) * (Real.sin (Real.pi * s)) ^ 2) = 3 / 4 := by
  let F : ℝ → ℝ := fun s ↦ (s - 1) ^ 2 / 4 -
    (s - 1) * Real.sin (2 * Real.pi * s) / (4 * Real.pi) -
    Real.cos (2 * Real.pi * s) / (8 * Real.pi ^ 2)
  have hderiv : ∀ s ∈ Set.uIcc (2 : ℝ) (3 : ℝ),
      HasDerivAt F ((s - 1) * (Real.sin (Real.pi * s)) ^ 2) s := fun s _ ↦ by
    have hs1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2 / 4) ((1 * (s - 1) + (s - 1) * 1) / 4) s := by
      convert (hs1.mul hs1).div_const 4 using 1; ext x; simp only [Pi.mul_apply]; ring
    have harg : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    convert (h1.sub ((hs1.mul harg.sin).div_const (4 * Real.pi))).sub
      ((harg.cos).div_const (8 * Real.pi ^ 2)) using 1
    rw [cos_two_pi_mul_eq]; field_simp [Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (2 : ℝ) ≤ 3)
    (fun s hs ↦ (hderiv s (by rwa [Set.uIcc_of_le (by norm_num)])).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Ioo_subset_Icc_self hs))
    ((by fun_prop : Continuous fun s : ℝ ↦
      (s - 1) * (Real.sin (Real.pi * s)) ^ 2).intervalIntegrable 2 3)]
  dsimp only [F]; rw [show 2 * Real.pi * 3 = ((6 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
    show 2 * Real.pi * 2 = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi]; norm_num

end SharedHelpers

section Example3TripleIntegrator

/-- Triple integrator system matrix $A$ in Example 3 (`paper.tex:1714-1729`). -/
def ex3A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

/-- Defining equation for `ex3A`. -/
theorem ex3A_def : ex3A = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by rfl

/-- Triple integrator input matrix $B_0$ in Example 3 (`paper.tex:1723-1729`). -/
def ex3B0 : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]

/-- Defining equation for `ex3B0`. -/
theorem ex3B0_def : ex3B0 = !![0; 0; 1] := by rfl

/-- Nilpotency `ex3A ^ 3 = 0` of order `q = 3` for Example 3. -/
theorem ex3A_cube_eq_zero : ex3A ^ 3 = 0 := by
  have hsq : ex3A ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, ex3A_def, Matrix.mul_apply, Fin.sum_univ_three]
  rw [pow_succ, hsq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex3A_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-vanishing `ex3A ^ 2 ≠ 0` (minimal nilpotency index `q = 3`). -/
theorem ex3A_sq_ne_zero : ex3A ^ 2 ≠ 0 := by
  intro h; have h02 := congr_fun (congr_fun h 0) 2
  simp [sq, ex3A_def, Matrix.mul_apply, Fin.sum_univ_three] at h02

/-- Kalman controllability of `(ex3A, ex3B0)` in Example 3. -/
theorem ex3_isControllable : Matrix.IsControllable ex3A ex3B0 := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]; intro x
  let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then x 0 else if k = 1 then x 1 else x 2
  refine ⟨3, u, ?_⟩; ext i
  fin_cases i <;>
    simp [u, ex3A_def, ex3B0_def, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
      dotProduct, Matrix.vecHead, Matrix.vecTail]

/-- Verification of Assumption 1 (`CtNominalAssump 3`) for Example 3 (`paper.tex:1714-1738`). -/
theorem ex3_ctNominalAssump : CtNominalAssump 3 ex3A ex3B0 := by
  rw [ctNominalAssump_iff]; refine ⟨ex3_isControllable, le_rfl, ex3A_cube_eq_zero, ?_⟩
  rw [show (3 - 1 : ℕ) = 2 by decide]; exact ex3A_sq_ne_zero

/-- General initial condition convergence in Example 3 (`h = 5`, `τ₀ = 5`, `S = ctWeight 5`):
any closed-loop nominal trajectory satisfies `x(t) = 0` and `u(t) = 0` for all
`t ≥ 3 * 3 * 5 = 45` (`paper.tex:1737`). -/
theorem ex3_general_fixedTime {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsCtSol ex3A ex3B0
      (ctControl ex3A ex3B0 (ctWeight 5) 5 (ctMeasConst 5 x 0)) 0 0 x) :
    ∀ t : ℝ, 45 ≤ t →
      x t = 0 ∧ ctControl ex3A ex3B0 (ctWeight 5) 5 (ctMeasConst 5 x 0) t = 0 := by
  intro t ht; have ht' : 3 * ((3 : ℕ) : ℝ) * 5 ≤ t := by rw [Nat.cast_ofNat]; linarith
  exact ctNominal_fixedTime_stabilization ex3_ctNominalAssump
    (isAdmissibleWeight_ctWeight (by norm_num)) (by norm_num : (0 : ℝ) < 5) (by norm_num)
    le_rfl le_rfl hx t ht'

private lemma mulVec_eq_zero_of_ex3A_mulVec_eq_zero {v : Fin 3 → ℝ} (hv : ex3A *ᵥ v = 0)
    (h τ₀ : ℝ) :
    (NormedSpace.exp ((3 * h) • ex3A) * (1 - NormedSpace.exp ((-τ₀) • ex3A))) *ᵥ v = 0 := by
  have hvanish : ∀ i : ℕ, i ∉ Finset.range 3 →
      (Nat.factorial i : ℝ)⁻¹ • ((-τ₀) • ex3A) ^ i = 0 := fun i hi ↦ by
    have hle : 3 ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
    rw [show ((-τ₀) • ex3A) ^ i = 0 by
      rw [smul_pow, ← Nat.sub_add_cancel hle, pow_add ex3A, ex3A_cube_eq_zero, mul_zero, smul_zero],
      smul_zero]
  have hexp : NormedSpace.exp ((-τ₀) • ex3A) =
      ∑ i ∈ Finset.range 3, (Nat.factorial i : ℝ)⁻¹ • ((-τ₀) • ex3A) ^ i := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact tsum_eq_sum fun i hi ↦ by simpa [NormedSpace.expSeries_apply_eq] using hvanish i hi
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    ∑ i ∈ Finset.range 2, ((Nat.factorial (i + 1) : ℝ)⁻¹ * (-τ₀) ^ (i + 1)) • ex3A ^ i
  have hsplit : NormedSpace.exp ((-τ₀) • ex3A) = 1 + P * ex3A := by
    rw [hexp, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    rw [add_comm]; congr 1; rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, smul_pow, smul_smul, pow_succ ex3A]
  have hsub : 1 - NormedSpace.exp ((-τ₀) • ex3A) = -(P * ex3A) := by
    rw [hsplit, sub_add_cancel_left]
  rw [hsub, Matrix.mul_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hv, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero]

/-- Special initial condition `x(0) = [a, 0, 0]ᵀ` in Example 3 (`paper.tex:1737-1740`): since
`ex3A *ᵥ ![a, 0, 0] = 0`, the one-period transition operator annihilates `x(0)` after a single
period `3 * h` (`t = 15` when `h = 5`), so `x(t) = 0` and `u(t) = 0` for all `t ≥ 3 * h`. -/
theorem ex3_special_ic_one_period (a h τ₀ : ℝ) {S : ℝ → ℝ} (hS : IsAdmissibleWeight h S)
    (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h) {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsCtSol ex3A ex3B0 (ctControl ex3A ex3B0 S h (ctMeasConst τ₀ x 0)) 0 0 x)
    (hx0 : x 0 = WithLp.toLp 2 ![a, 0, 0]) :
    x (3 * h) = 0 ∧ ∀ t : ℝ, 3 * h ≤ t →
      x t = 0 ∧ ctControl ex3A ex3B0 S h (ctMeasConst τ₀ x 0) t = 0 := by
  have hh := hS.pos_h
  have hAx0 : ex3A *ᵥ (x 0).ofLp = 0 := by
    rw [hx0]; ext i; fin_cases i <;> simp [ex3A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hstep1 : matMulVec
      (NormedSpace.exp ((3 * h) • ex3A) * (1 - NormedSpace.exp ((-τ₀) • ex3A))) (x 0) = 0 := by
    ext i; rw [ofLp_matMulVec, mulVec_eq_zero_of_ex3A_mulVec_eq_zero hAx0 h τ₀]; rfl
  have hx3h : x (3 * h) = 0 := by
    have h1 := ctNominal_three_mul ex3_isControllable hS hτ₀_nonneg hτ₀_le hx 1
    rw [show ((3 * 1 : ℕ) : ℝ) * h = 3 * h by push_cast; ring, pow_one] at h1; exact h1.trans hstep1
  have hepoch : ∀ l : ℕ, 1 ≤ l → x (((3 * l : ℕ) : ℝ) * h) = 0 := fun l hl ↦ by
    rw [ctNominal_three_mul ex3_isControllable hS hτ₀_nonneg hτ₀_le hx l,
      ← Nat.sub_add_cancel hl, pow_add, pow_one, ← matMulVec_matMulVec, hstep1, matMulVec_zero]
  refine ⟨hx3h, fun t ht ↦ ?_⟩; have h3h_pos : 0 < 3 * h := by positivity
  let l : ℕ := Nat.floor (t / (3 * h))
  have hl_ge_one : 1 ≤ l := Nat.le_floor ((le_div_iff₀ h3h_pos).mpr (by push_cast; linarith))
  have hl_le : ((3 * l : ℕ) : ℝ) * h ≤ t := floor_div_three_mul_le hh (h3h_pos.le.trans ht)
  have hl_lt : t < ((3 * l + 3 : ℕ) : ℝ) * h := lt_floor_div_three_mul_add hh
  have hxl : x (((3 * l : ℕ) : ℝ) * h) = 0 := hepoch l hl_ge_one
  by_cases hmid : t ≤ ((3 * l + 2 : ℕ) : ℝ) * h
  · exact ⟨by rw [ctNominal_eq_of_mem_wait_Icc hh hx ⟨hl_le, hmid⟩, hxl, matMulVec_zero],
      ctControl_eq_zero_of_mem_Icc ex3A ex3B0 S _ hh ⟨hl_le, hmid⟩⟩
  · have hmid_lt : ((3 * l + 2 : ℕ) : ℝ) * h < t := not_le.mp hmid
    have hmem_act : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) :=
      ⟨hmid_lt.le, hl_lt.le⟩
    refine ⟨by rw [ctNominal_eq_of_mem_act_Icc hS hτ₀_nonneg hτ₀_le hx hmem_act,
        hxl, matMulVec_zero], ?_⟩
    have hmem_wait : t - h - τ₀ ∈
        Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h) := by
      have h1 : ((3 * l + 2 : ℕ) : ℝ) * h = ((3 * l : ℕ) : ℝ) * h + 2 * h := by push_cast; ring
      have h2 : ((3 * l + 3 : ℕ) : ℝ) * h = ((3 * l + 2 : ℕ) : ℝ) * h + h := by push_cast; ring
      refine ⟨?_, ?_⟩ <;> linarith [hmem_act.1, hmem_act.2]
    have hx_del : x (t - h - τ₀) = 0 := by
      rw [ctNominal_eq_of_mem_wait_Icc hh hx hmem_wait, hxl, matMulVec_zero]
    rw [ctControl_eq_block_measConst ex3A ex3B0 x 0 hS ⟨hmid_lt, hl_lt.le⟩, hx_del,
      Pi.zero_apply, add_zero, matMulVec_zero, smul_zero]

private lemma norm_ctPiW_zero_forcing_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ w₂Max t : ℝ} (l : ℕ)
    {w₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hS : IsAdmissibleWeight h S) (hw₂_nonneg : 0 ≤ w₂Max)
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h))
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₂_bound : ∀ s : ℝ, 0 ≤ s → ‖w₂ s‖ ≤ w₂Max) :
    ‖ctPiW A B₀ B S h τ₀ l 0 w₂ t‖ ≤ ctAlpha2 A B₀ B S h * w₂Max := by
  have hh := hS.pos_h; let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have ha_h : 0 ≤ a - h := by
    rw [show a - h = ((3 * l + 1 : ℕ) : ℝ) * h by dsimp only [a]; push_cast; ring]
    exact mul_nonneg (Nat.cast_nonneg _) hh.le
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have hw₂_ab : IntervalIntegrable (fun s ↦ w₂ (s - h)) volume a b := by
    simpa [sub_eq_add_neg] using
      ((hw₂_int (a - h) ha_h).symm.trans (hw₂_int (b - h) (by linarith))).comp_add_right (-h)
  have hsub : Set.uIcc a t ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2
  have hM_cont : ContinuousOn (ctActKernel A B₀ B S h t₀) (Set.Icc a b) :=
    (continuousOn_ctActKernel A B₀ B t₀ hS).mono fun _ hs ↦ ha0.trans hs.1
  have hMw_int : IntervalIntegrable
      (fun s ↦ matMulVec (ctActKernel A B₀ B S h t₀ s) (w₂ (s - h))) volume a t :=
    intervalIntegrable_continuousOn_matMulVec
      (hM_cont.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2))
      (hw₂_ab.mono_set hsub)
  have hpi : ctPiW A B₀ B S h τ₀ l 0 w₂ t =
      -(∫ s in a..t, matMulVec (ctActKernel A B₀ B S h t₀ s) (w₂ (s - h))) := by
    simp only [ctPiW_def, ctActKernel_def, Pi.zero_apply, matMulVec_zero,
      intervalIntegral.integral_zero, add_zero, sub_zero]; rfl
  rw [hpi, norm_neg]
  have hnorm_le : (∫ s in a..t, ‖matMulVec (ctActKernel A B₀ B S h t₀ s) (w₂ (s - h))‖) ≤
      (∫ s in a..t, ‖ctActKernel A B₀ B S h t₀ s‖) * w₂Max := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on ht.1 hMw_int.norm
      (((hM_cont.mono (Set.Icc_subset_Icc_right ht.2)).norm.mul
        continuousOn_const).intervalIntegrable_of_Icc ht.1) fun s hs ↦
      (norm_matMulVec_le _ _).trans
        (mul_le_mul_of_nonneg_left (hw₂_bound (s - h) (by linarith [hs.1])) (norm_nonneg _))
  exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    (hnorm_le.trans (mul_le_mul_of_nonneg_right
      (integral_norm_ctActKernel_le A B₀ B l hS ht) hw₂_nonneg))

/-- Special initial condition `x(0) = [a, 0, 0]ᵀ` in Example 3 under bounded measurement noise
`‖w₂(s)‖ ≤ w₂Max`: since `ex3A *ᵥ ![a, 0, 0] = 0`, the unperturbed transition operator
annihilates `x(0)` in one period, yielding fixed-time ISS
`‖x(t)‖ ≤ ctDeltaGain ex3A ex3B0 0 S h τ₀ * w₂Max` for all `t ≥ 3 * h` (`paper.tex:1739`). -/
theorem ex3_special_ic_noisy_fixedTimeISS (a h τ₀ w₂Max : ℝ) {S : ℝ → ℝ}
    {w₂ x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsAdmissibleWeight h S) (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h)
    (hw₂_nonneg : 0 ≤ w₂Max)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₂_bound : ∀ s : ℝ, 0 ≤ s → ‖w₂ s‖ ≤ w₂Max)
    (hx : IsCtSol ex3A ex3B0 (ctControl ex3A ex3B0 S h (ctMeasConst τ₀ x w₂)) 0 0 x)
    (hx0 : x 0 = WithLp.toLp 2 ![a, 0, 0]) :
    ∀ t : ℝ, 3 * h ≤ t → ‖x t‖ ≤ ctDeltaGain ex3A ex3B0 0 S h τ₀ * w₂Max := by
  have hh := hS.pos_h
  have hx' : IsCtSol ex3A (ex3B0 + 0)
      (ctControl ex3A ex3B0 S h (ctMeasConst τ₀ x w₂)) 0 0 x := by simpa only [add_zero] using hx
  have hAx0 : ex3A *ᵥ (x 0).ofLp = 0 := by
    rw [hx0]; ext i; fin_cases i <;> simp [ex3A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hFx0 : matMulVec (ctF ex3A ex3B0 0 S h τ₀) (x 0) = 0 := by
    rw [ctF_zero_dB]; ext i
    rw [ofLp_matMulVec, mulVec_eq_zero_of_ex3A_mulVec_eq_zero hAx0 h τ₀]; rfl
  have hFlx0 : ∀ l : ℕ, 1 ≤ l → matMulVec (ctF ex3A ex3B0 0 S h τ₀ ^ l) (x 0) = 0 := fun l hl ↦ by
    rw [← Nat.sub_add_cancel hl, pow_add, pow_one, ← matMulVec_matMulVec, hFx0, matMulVec_zero]
  have hbdd := bddAbove_ctF_pow_of_zero_dB ex3B0 S h τ₀ (by omega) ex3A_cube_eq_zero
  let E3 : ℝ := Real.exp (3 * ‖ex3A‖ * h); let η : ℝ := ctEta ex3A ex3B0 0 S h τ₀
  let S_F : ℝ := sSup (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, ‖ctF ex3A ex3B0 0 S h τ₀ ^ i‖)
  let α₁ : ℝ := ctAlpha1 ex3A ex3B0 (ex3B0 + 0) S h τ₀
  let α₂ : ℝ := ctAlpha2 ex3A ex3B0 (ex3B0 + 0) S h
  have hη_nonneg : 0 ≤ η := ctEta_nonneg ex3A ex3B0 0 S h τ₀
  have hα₁_nonneg : 0 ≤ α₁ := ctAlpha1_nonneg ex3A ex3B0 (ex3B0 + 0) S hh.le hτ₀_le
  have hα₂_nonneg : 0 ≤ α₂ := ctAlpha2_nonneg ex3A ex3B0 (ex3B0 + 0) S hh.le
  have hSF_nonneg : 0 ≤ S_F :=
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hE3_nonneg : 0 ≤ E3 := (Real.exp_pos _).le
  have hexp3 : ‖NormedSpace.exp ((3 * h) • ex3A)‖ ≤ E3 :=
    (l2_opNorm_exp_smul_le ex3A (3 * h)).trans (Real.exp_le_exp.mpr
      (by rw [abs_of_nonneg (by positivity)]; ring_nf; rfl))
  have hzero_f : (fun s ↦ (0 : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) s (x s) +
      (0 : ℝ → EuclideanSpace ℝ (Fin 3)) s) = 0 := funext fun _ ↦ by simp
  have hepoch_le : ∀ l : ℕ, 1 ≤ l → ‖x (((3 * l : ℕ) : ℝ) * h)‖ ≤ S_F * E3 * (α₂ * w₂Max) := by
    intro l hl; rw [ctSol_period_pow_eq l ex3_isControllable hS hτ₀_nonneg hτ₀_le hx' hw₂_int,
      hFlx0 l hl, zero_add, hzero_f]
    have hterm : ∀ i ∈ Finset.range l,
        ‖matMulVec (ctF ex3A ex3B0 0 S h τ₀ ^ (l - 1 - i) * NormedSpace.exp ((3 * h) • ex3A))
          (ctPiW ex3A ex3B0 (ex3B0 + 0) S h τ₀ i 0 w₂ (((3 * (i + 1) : ℕ) : ℝ) * h))‖ ≤
        ‖ctF ex3A ex3B0 0 S h τ₀ ^ (l - 1 - i)‖ * (E3 * (α₂ * w₂Max)) := fun i _ ↦ by
      have hmem : (((3 * (i + 1) : ℕ) : ℝ) * h) ∈
          Set.Icc (((3 * i + 2 : ℕ) : ℝ) * h) (((3 * i + 3 : ℕ) : ℝ) * h) := by
        rw [show ((3 * (i + 1) : ℕ) : ℝ) * h = ((3 * i + 3 : ℕ) : ℝ) * h by push_cast; ring]
        exact ⟨by push_cast; linarith, le_rfl⟩
      have hpi := norm_ctPiW_zero_forcing_le ex3A ex3B0 (ex3B0 + 0) (τ₀ := τ₀) i hS hw₂_nonneg
        hmem hw₂_int hw₂_bound
      exact (norm_matMulVec_le _ _).trans ((mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left hexp3 (norm_nonneg _))) hpi (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    have hsum_le := (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by
      rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j ↦ ‖ctF ex3A ex3B0 0 S h τ₀ ^ j‖) l]))
    exact hsum_le.trans ((mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨l, rfl⟩)
      (by positivity)).trans_eq (by ring))
  intro t ht; have h3h_pos : 0 < 3 * h := by positivity
  let l : ℕ := Nat.floor (t / (3 * h))
  have hl_ge_one : 1 ≤ l := Nat.le_floor ((le_div_iff₀ h3h_pos).mpr (by push_cast; linarith))
  have hl_le : ((3 * l : ℕ) : ℝ) * h ≤ t := floor_div_three_mul_le hh (h3h_pos.le.trans ht)
  have hl_lt : t < ((3 * l + 3 : ℕ) : ℝ) * h := lt_floor_div_three_mul_add hh
  have hr_mem : t - 3 * (l : ℝ) * h ∈ Set.Icc 0 (3 * h) := by
    have h1 : ((3 * l : ℕ) : ℝ) * h = 3 * (l : ℝ) * h := by push_cast; ring
    have h2 : ((3 * l + 3 : ℕ) : ℝ) * h = 3 * (l : ℝ) * h + 3 * h := by push_cast; ring
    exact ⟨by linarith, by linarith⟩
  have he_ts : ‖NormedSpace.exp ((t - 3 * (l : ℝ) * h) • ex3A)‖ ≤ E3 :=
    (l2_opNorm_exp_smul_le ex3A _).trans (Real.exp_le_exp.mpr
      (by rw [abs_of_nonneg hr_mem.1]; nlinarith [norm_nonneg ex3A, hr_mem.2]))
  have hx_bound : ‖x t‖ ≤ η * ‖x (((3 * l : ℕ) : ℝ) * h)‖ + E3 * (α₂ * w₂Max) := by
    rcases le_or_gt t (((3 * l + 2 : ℕ) : ℝ) * h) with hmid | hmid
    · have hw := ctSol_eq_on_wait hx' hh l ⟨hl_le, hmid⟩
      simp only [Pi.zero_apply, add_zero, matMulVec_zero, intervalIntegral.integral_zero] at hw
      rw [hw]; have h1 := (norm_matMulVec_le _ (x (((3 * l : ℕ) : ℝ) * h))).trans
        (mul_le_mul_of_nonneg_right
          (he_ts.trans (exp_three_mul_le_ctEta ex3A ex3B0 0 τ₀ hS)) (norm_nonneg _))
      exact h1.trans (le_add_of_nonneg_right (by positivity))
    · have hact := ctSol_eq_on_act l hS hτ₀_nonneg hτ₀_le hx' hw₂_int ⟨hmid.le, hl_lt.le⟩
      rw [hzero_f] at hact
      have hpi := norm_ctPiW_zero_forcing_le ex3A ex3B0 (ex3B0 + 0) (τ₀ := τ₀) l hS hw₂_nonneg
        ⟨hmid.le, hl_lt.le⟩ hw₂_int hw₂_bound
      have hr_act : t - 3 * (l : ℝ) * h ∈ Set.Icc (2 * h) (3 * h) := by
        have h1 : ((3 * l + 2 : ℕ) : ℝ) * h = 3 * (l : ℝ) * h + 2 * h := by push_cast; ring
        have h2 : ((3 * l + 3 : ℕ) : ℝ) * h = 3 * (l : ℝ) * h + 3 * h := by push_cast; ring
        exact ⟨by linarith, by linarith⟩
      have hmat_le : ‖NormedSpace.exp ((t - 3 * (l : ℝ) * h) • ex3A) *
          ctDelta ex3A ex3B0 S h τ₀ l t + ctTheta ex3A ex3B0 0 S h τ₀ l t‖ ≤ η := by
        rw [ctDelta_def, ctTheta_def]
        have hnd := norm_delta_theta_le_ctEta ex3A ex3B0 0 τ₀ hS hr_act
        have hmul : ‖NormedSpace.exp ((t - 3 * (l : ℝ) * h) • ex3A) *
            ctDeltaBlock ex3A ex3B0 S h τ₀ (t - 3 * (l : ℝ) * h)‖ ≤
            E3 * ‖ctDeltaBlock ex3A ex3B0 S h τ₀ (t - 3 * (l : ℝ) * h)‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right he_ts (norm_nonneg _))
        have h1 : 0 ≤ E3 := hE3_nonneg; linarith [norm_add_le
          (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • ex3A) *
            ctDeltaBlock ex3A ex3B0 S h τ₀ (t - 3 * (l : ℝ) * h))
          (ctThetaBlock ex3A ex3B0 0 S h τ₀ (t - 3 * (l : ℝ) * h))]
      rw [hact]; exact (norm_add_le _ _).trans (add_le_add
        ((norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_right hmat_le (norm_nonneg _)))
        ((norm_matMulVec_le _ _).trans (mul_le_mul he_ts hpi (norm_nonneg _) (by positivity))))
  have h1 := hx_bound.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hepoch_le l hl_ge_one) hη_nonneg) le_rfl)
  have hJ_nonneg : 0 ≤ ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖ex3A‖ * s) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  rw [ctDeltaGain_def]
  have hpos_extra : 0 ≤ η * S_F * E3 * α₁ * w₂Max +
      E3 * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖ex3A‖ * s)) * w₂Max + E3 * α₁ * w₂Max := by
    positivity
  dsimp only [E3, η, S_F, α₁, α₂] at h1 hpos_extra
  exact h1.trans ((le_add_of_nonneg_right hpos_extra).trans_eq (by ring))

/-- Non-vacuity witness for Example 3 (`h = 5`, `τ₀ = 5`, `S = ctWeight 5`, `x₀ = [1, 0, 0]ᵀ`):
`nominalClosedLoopTraj` is a genuine `IsCtSol` closed-loop trajectory vanishing identically
for all `t ≥ 3 * 5 = 15` (`paper.tex:1731-1736`). -/
theorem ex3_noise_free_witness :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let x := nominalClosedLoopTraj ex3A ex3B0 (ctWeight 5) 5 5 x₀
    IsCtSol ex3A ex3B0 (ctControl ex3A ex3B0 (ctWeight 5) 5 (ctMeasConst 5 x 0)) 0 0 x ∧
      ∀ t : ℝ, 15 ≤ t →
        x t = 0 ∧ ctControl ex3A ex3B0 (ctWeight 5) 5 (ctMeasConst 5 x 0) t = 0 := by
  intro x₀ x; have hS := isAdmissibleWeight_ctWeight (by norm_num : (0 : ℝ) < 5)
  have hsol : IsCtSol ex3A ex3B0
      (ctControl ex3A ex3B0 (ctWeight 5) 5 (ctMeasConst 5 x 0)) 0 0 x :=
    isCtSol_nominalClosedLoopTraj x₀ ex3_isControllable hS (by norm_num) le_rfl
  exact ⟨hsol, fun t ht ↦ (ex3_special_ic_one_period 1 5 5 hS (by norm_num) le_rfl hsol
    (nominalClosedLoopTraj_zero ex3A ex3B0 (ctWeight 5) 5 x₀ (by norm_num))).2 t (by linarith)⟩

/-- Explicit noisy closed-loop trajectory witness for Example 3 (`h = 5`, `τ₀ = 5`,
`S = ctWeight 5`, `x₀ = [a, 0, 0]ᵀ`, `paper.tex:1742-1759`) with bounded integrable perturbation
`w(t) = 0.01 * (rnd t + [sin(11 t), sin(12 t), sin(13 t)]ᵀ)`. -/
theorem ex3_special_ic_noisy_witness (a : ℝ) {rnd : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hrnd : ∀ t : ℝ, ‖rnd t‖ ≤ 1)
    (hrnd_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable rnd volume 0 s) :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, 0, 0]
    let w₂ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 / 100 : ℝ) •
      (rnd t + WithLp.toLp 2 ![Real.sin (11 * t), Real.sin (12 * t), Real.sin (13 * t)])
    let x := unperturbedGenTraj ex3A ex3B0 (ctWeight 5) 5 (fun _ ↦ 1) (fun _ ↦ 5) 0 w₂ x₀
    IsCtSol ex3A ex3B0
        (ctControl ex3A ex3B0 (ctWeight 5) 5 (ctMeasConst 5 x w₂)) 0 0 x ∧
      ∀ t : ℝ, 15 ≤ t →
        ‖x t‖ ≤ ctDeltaGain ex3A ex3B0 0 (ctWeight 5) 5 5 * (3 / 100) := by
  intro x₀ w₂ x; have hS := isAdmissibleWeight_ctWeight (by norm_num : (0 : ℝ) < 5)
  have hsin_cont : Continuous fun t : ℝ ↦
      (WithLp.toLp 2 ![Real.sin (11 * t), Real.sin (12 * t), Real.sin (13 * t)] :
        EuclideanSpace ℝ (Fin 3)) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> [change Continuous fun t : ℝ ↦ Real.sin (11 * t);
      change Continuous fun t : ℝ ↦ Real.sin (12 * t);
      change Continuous fun t : ℝ ↦ Real.sin (13 * t)] <;> fun_prop
  have hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s := fun s hs ↦
    ((hrnd_int s hs).add (hsin_cont.intervalIntegrable 0 s)).smul (1 / 100 : ℝ)
  have hsol0 := isCtSol_unperturbedGenTraj ex3A ex3B0 (fun _ ↦ 1) (fun _ ↦ 5) 0 w₂ x₀ hS
    (fun _ _ ↦ measurable_const) (fun _ ↦ Matrix.l2_opNorm_one_le) measurable_const
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun s _ ↦ (continuous_zero : Continuous (0 : ℝ → EuclideanSpace ℝ (Fin 3))).intervalIntegrable
      0 s) hw₂_int
  dsimp only at hsol0; rw [genControl_eq_ctControl_const] at hsol0
  have hw₂_bd : ∀ t : ℝ, 0 ≤ t → ‖w₂ t‖ ≤ 3 / 100 := fun t _ ↦ by
    have hsin : ‖(WithLp.toLp 2 ![Real.sin (11 * t), Real.sin (12 * t), Real.sin (13 * t)] :
        EuclideanSpace ℝ (Fin 3))‖ ≤ 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by norm_num))
      refine (Finset.sum_le_sum (g := fun _ : Fin 3 ↦ (1 : ℝ)) fun i _ ↦ ?_).trans (by norm_num)
      fin_cases i <;> [change ‖Real.sin (11 * t)‖ ^ 2 ≤ 1;
        change ‖Real.sin (12 * t)‖ ^ 2 ≤ 1; change ‖Real.sin (13 * t)‖ ^ 2 ≤ 1] <;>
        · rw [Real.norm_eq_abs, sq_abs]; exact Real.sin_sq_le_one _
    dsimp only [w₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    have hsum : ‖rnd t +
        WithLp.toLp 2 ![Real.sin (11 * t), Real.sin (12 * t), Real.sin (13 * t)]‖ ≤ 3 :=
      (norm_add_le _ _).trans (by linarith [hrnd t, hsin])
    linarith
  exact ⟨hsol0, fun t ht ↦ ex3_special_ic_noisy_fixedTimeISS a 5 5 (3 / 100) hS
    (by norm_num) le_rfl (by norm_num) hw₂_int hw₂_bd hsol0
    (unperturbedGenTraj_zero _ _ _ _ _ _ _ _ hS.pos_h) t (by linarith)⟩

end Example3TripleIntegrator

section Example4ScalarFastVaryingDelay

/-- Fast-varying measurement delay $\tau(t) = 4 + \sin(20 t)$ in Example 4
(`paper.tex:1772-1779`). -/
noncomputable def ex4Tau (t : ℝ) : ℝ := 4 + Real.sin (20 * t)

/-- Defining equation for `ex4Tau`. -/
theorem ex4Tau_def (t : ℝ) : ex4Tau t = 4 + Real.sin (20 * t) := by rfl

/-- Scalar input matrix $B_0 = [1]$ in Example 4 (`paper.tex:1768`). -/
def ex4B0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 1)

/-- Defining equation for `ex4B0`. -/
theorem ex4B0_def : ex4B0 = Matrix.of (fun _ _ ↦ 1) := by rfl

/-- Borel measurability of `ex4Tau`. -/
theorem measurable_ex4Tau : Measurable ex4Tau :=
  (show Continuous ex4Tau by
    rw [show ex4Tau = fun t ↦ 4 + Real.sin (20 * t) from funext ex4Tau_def]; fun_prop).measurable

/-- Uniform delay bounds `ex4Tau t ∈ [3, 5]` (hence `0 ≤ ex4Tau t ≤ h` for `h = 5`). -/
theorem ex4Tau_mem_Icc (t : ℝ) : ex4Tau t ∈ Set.Icc 3 5 := by
  rw [ex4Tau_def, Set.mem_Icc]
  exact ⟨by linarith [Real.neg_one_le_sin (20 * t)], by linarith [Real.sin_le_one (20 * t)]⟩

/-- Kalman controllability of the scalar single integrator `(0, ex4B0)` in Example 4. -/
theorem ex4_isControllable : Matrix.IsControllable (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]
  intro x; refine ⟨1, fun _ ↦ x, ?_⟩; ext i; fin_cases i
  simp [ex4B0_def, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
    Matrix.mulVec, dotProduct]

/-- Exact weighted controllability Gramian `ctGramian 0 ex4B0 (ctWeight 5) 5 = [[5 / 2]]`
in Example 4 (`paper.tex:1768-1775`). -/
theorem ex4_ctGramian_five :
    ctGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 (ctWeight 5) 5 =
      Matrix.of (fun _ _ ↦ 5 / 2) := by
  rw [ctGramian_def, Matrix.weightedControllabilityGramian_def]
  have hB : ex4B0 * ex4B0ᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [ex4B0_def, Matrix.mul_apply]
  have hcongr : (∫ s in (2 * (5 : ℝ))..(3 * 5), ctWeight 5 s •
        (NormedSpace.exp ((-s) • (0 : Matrix (Fin 1) (Fin 1) ℝ)) * ex4B0 * ex4B0ᵀ *
          NormedSpace.exp ((-s) • (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ))) =
      ∫ s in (10 : ℝ)..15, (Real.sin (Real.pi * (s / 5))) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp only [smul_zero, Matrix.transpose_zero, NormedSpace.exp_zero, Matrix.one_mul,
      Matrix.mul_one, hB, ctWeight_def, mul_div_assoc]; norm_num
  have hint : (∫ s in (10 : ℝ)..15, (Real.sin (Real.pi * (s / 5))) ^ 2) = 5 / 2 := by
    rw [intervalIntegral.integral_comp_div (fun u : ℝ ↦ (Real.sin (Real.pi * u)) ^ 2)
      (by norm_num : (5 : ℝ) ≠ 0)]; norm_num [integral_sin_pi_sq_two_three]
  rw [hcongr, intervalIntegral.integral_smul_const, hint]; ext i j; fin_cases i; fin_cases j; simp

/-- Constant block feedback gain `ctGainBlock 0 ex4B0 (ctWeight 5) 5 s = [[2 / 5]]` in
Example 4. -/
theorem ex4_ctGainBlock_five (s : ℝ) :
    ctGainBlock (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 (ctWeight 5) 5 s =
      Matrix.of (fun _ _ ↦ 2 / 5) := by
  have hWinv : (ctGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 (ctWeight 5) 5)⁻¹ =
      Matrix.of (fun _ _ ↦ 2 / 5) := by
    rw [ex4_ctGramian_five]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  rw [ctGainBlock_def, hWinv]; ext i j; fin_cases i; fin_cases j; simp [ex4B0_def, Matrix.mul_apply]

/-- Causal period-epoch states `x(15 l)` for the Example 4 scalar single integrator with
fast-varying delay and measurement noise `w₂`. -/
noncomputable def ex4EpochState (w₂ : ℝ → EuclideanSpace ℝ (Fin 1))
    (x₀ : EuclideanSpace ℝ (Fin 1)) : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => x₀
  | l + 1 => -∫ s in (((15 * l + 10 : ℕ) : ℝ))..(((15 * l + 15 : ℕ) : ℝ)),
      ((2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) • w₂ (s - 5)

/-- Defining equation for `ex4EpochState`. -/
theorem ex4EpochState_def (w₂ : ℝ → EuclideanSpace ℝ (Fin 1))
    (x₀ : EuclideanSpace ℝ (Fin 1)) (l : ℕ) :
    ex4EpochState w₂ x₀ l = match l with
      | 0 => x₀
      | k + 1 => -∫ s in (((15 * k + 10 : ℕ) : ℝ))..(((15 * k + 15 : ℕ) : ℝ)),
          ((2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) • w₂ (s - 5) := by
  cases l <;> rfl

/-- Initial epoch state `ex4EpochState w₂ x₀ 0 = x₀`. -/
@[simp] theorem ex4EpochState_zero (w₂ : ℝ → EuclideanSpace ℝ (Fin 1))
    (x₀ : EuclideanSpace ℝ (Fin 1)) : ex4EpochState w₂ x₀ 0 = x₀ := by rfl

/-- Successive epoch state recurrence for `ex4EpochState`. -/
@[simp] theorem ex4EpochState_succ (w₂ : ℝ → EuclideanSpace ℝ (Fin 1))
    (x₀ : EuclideanSpace ℝ (Fin 1)) (l : ℕ) :
    ex4EpochState w₂ x₀ (l + 1) =
      -∫ s in (((15 * l + 10 : ℕ) : ℝ))..(((15 * l + 15 : ℕ) : ℝ)),
        ((2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) • w₂ (s - 5) := by rfl

/-- Causal piecewise closed-loop trajectory for Example 4 (`h = 5`, `τ(t) = 4 + sin(20t)`). -/
noncomputable def ex4ClosedLoopTraj (w₂ : ℝ → EuclideanSpace ℝ (Fin 1))
    (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  let l : ℕ := Nat.floor (t / 15)
  let x_l := ex4EpochState w₂ x₀ l
  if t ≤ ((15 * l + 10 : ℕ) : ℝ) then x_l
  else x_l - ∫ s in (((15 * l + 10 : ℕ) : ℝ))..t,
    ((2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) • (x_l + w₂ (s - 5))

/-- Defining equation for `ex4ClosedLoopTraj`. -/
theorem ex4ClosedLoopTraj_def (w₂ : ℝ → EuclideanSpace ℝ (Fin 1))
    (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    ex4ClosedLoopTraj w₂ x₀ t =
      let l : ℕ := Nat.floor (t / 15)
      let x_l := ex4EpochState w₂ x₀ l
      if t ≤ ((15 * l + 10 : ℕ) : ℝ) then x_l
      else x_l - ∫ s in (((15 * l + 10 : ℕ) : ℝ))..t,
        ((2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) • (x_l + w₂ (s - 5)) := by rfl

/-- Initial value `ex4ClosedLoopTraj w₂ x₀ 0 = x₀`. -/
@[simp] theorem ex4ClosedLoopTraj_zero (w₂ : ℝ → EuclideanSpace ℝ (Fin 1))
    (x₀ : EuclideanSpace ℝ (Fin 1)) : ex4ClosedLoopTraj w₂ x₀ 0 = x₀ := by
  rw [ex4ClosedLoopTraj_def]; dsimp only
  rw [show Nat.floor ((0 : ℝ) / 15) = 0 by simp,
    ite_eq_left_iff.mpr (fun hnot ↦ absurd (by norm_num : (0 : ℝ) ≤ ((15 * 0 + 10 : ℕ) : ℝ)) hnot),
    ex4EpochState_zero]

private lemma ex4_integral_weight_eq_one (l : ℕ) :
    (∫ s in (((15 * l + 10 : ℕ) : ℝ))..(((15 * l + 15 : ℕ) : ℝ)),
      (2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) = 1 := by
  have hshift := intervalIntegral.integral_comp_add_right
    (fun s : ℝ ↦ (2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) ((15 * l : ℕ) : ℝ)
    (a := 10) (b := 15)
  rw [show (10 : ℝ) + ((15 * l : ℕ) : ℝ) = ((15 * l + 10 : ℕ) : ℝ) by push_cast; ring,
    show (15 : ℝ) + ((15 * l : ℕ) : ℝ) = ((15 * l + 15 : ℕ) : ℝ) by push_cast; ring] at hshift
  rw [← hshift]
  have hcongr : (∫ σ in (10 : ℝ)..15,
        (2 / 5 : ℝ) * (Real.sin (Real.pi * (σ + ((15 * l : ℕ) : ℝ)) / 5)) ^ 2) =
      (2 / 5 : ℝ) * ∫ σ in (10 : ℝ)..15, (Real.sin (Real.pi * (σ / 5))) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [show Real.pi * (σ + ((15 * l : ℕ) : ℝ)) / 5 =
        Real.pi * (σ / 5) + ((3 * l : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm (3 * l) 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  rw [hcongr, intervalIntegral.integral_comp_div (fun u : ℝ ↦ (Real.sin (Real.pi * u)) ^ 2)
    (by norm_num : (5 : ℝ) ≠ 0)]
  norm_num [integral_sin_pi_sq_two_three]

private lemma ex4ClosedLoopTraj_eq_wait {w₂ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (x₀ : EuclideanSpace ℝ (Fin 1)) {l : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * 5) (((3 * l + 2 : ℕ) : ℝ) * 5)) :
    ex4ClosedLoopTraj w₂ x₀ t = ex4EpochState w₂ x₀ l := by
  have hfl : Nat.floor (t / 15) = l := by
    simpa only [show 3 * (5 : ℝ) = 15 by norm_num] using nat_floor_div_three_mul_here (h := 5)
      (by norm_num) ht.1 (ht.2.trans_lt (by push_cast; linarith))
  rw [ex4ClosedLoopTraj_def]; dsimp only
  rw [hfl, ite_eq_left_iff.mpr (fun hnot ↦ absurd (by
    have h2 := ht.2; push_cast at h2 ⊢; linarith) hnot)]

/-- For any continuous measurement noise `w₂`, `ex4ClosedLoopTraj w₂ x₀` is a genuine `IsCtSol`
closed-loop trajectory for Example 4 (`h = 5`, `S = ctWeight 5`, `τ(t) = 4 + sin(20 t)`). -/
theorem isCtSol_ex4ClosedLoopTraj {w₂ : ℝ → EuclideanSpace ℝ (Fin 1)} (hw₂ : Continuous w₂)
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 (ctWeight 5) 5
        (ctMeasVarying ex4Tau (ex4ClosedLoopTraj w₂ x₀) w₂))
      0 0 (ex4ClosedLoopTraj w₂ x₀) := by
  have hS := isAdmissibleWeight_ctWeight (by norm_num : (0 : ℝ) < 5)
  let x := ex4ClosedLoopTraj w₂ x₀
  let u := ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 (ctWeight 5) 5 (ctMeasVarying ex4Tau x w₂)
  let φ : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun l s ↦
    ((2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) • (ex4EpochState w₂ x₀ l + w₂ (s - 5))
  have hφ_cont : ∀ l : ℕ, Continuous (φ l) := fun l ↦
    (by fun_prop : Continuous fun s : ℝ ↦ (2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2).smul
      (continuous_const.add (hw₂.comp (continuous_id.sub continuous_const)))
  have hact_formula : ∀ l : ℕ,
      ∀ t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * 5) (((3 * l + 3 : ℕ) : ℝ) * 5),
        x t = ex4EpochState w₂ x₀ l - ∫ s in (((15 * l + 10 : ℕ) : ℝ))..t, φ l s := by
    intro l t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · rw [show ((15 * l + 10 : ℕ) : ℝ) = ((3 * l + 2 : ℕ) : ℝ) * 5 by push_cast; ring,
        intervalIntegral.integral_same, sub_zero]
      exact ex4ClosedLoopTraj_eq_wait x₀ ⟨by push_cast; linarith, le_rfl⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · dsimp only [x]
        rw [show ((3 * l + 3 : ℕ) : ℝ) * 5 = ((3 * (l + 1) : ℕ) : ℝ) * 5 by push_cast; ring,
          ex4ClosedLoopTraj_eq_wait x₀ ⟨le_rfl, by push_cast; linarith⟩, ex4EpochState_succ]
        have h1 : IntervalIntegrable (fun s ↦
            ((2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) • ex4EpochState w₂ x₀ l)
            volume (((15 * l + 10 : ℕ) : ℝ)) (((15 * l + 15 : ℕ) : ℝ)) :=
          (by fun_prop : Continuous fun s : ℝ ↦ ((2 / 5 : ℝ) *
            (Real.sin (Real.pi * s / 5)) ^ 2) • ex4EpochState w₂ x₀ l).intervalIntegrable _ _
        have h2 : IntervalIntegrable
            (fun s ↦ ((2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) • w₂ (s - 5))
            volume (((15 * l + 10 : ℕ) : ℝ)) (((15 * l + 15 : ℕ) : ℝ)) :=
          ((by fun_prop : Continuous fun s : ℝ ↦ (2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2
            ).smul (hw₂.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
        have hsplit : (∫ s in (((15 * l + 10 : ℕ) : ℝ))..(((15 * l + 15 : ℕ) : ℝ)), φ l s) =
            (∫ s in (((15 * l + 10 : ℕ) : ℝ))..(((15 * l + 15 : ℕ) : ℝ)),
              ((2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) • ex4EpochState w₂ x₀ l) +
            ∫ s in (((15 * l + 10 : ℕ) : ℝ))..(((15 * l + 15 : ℕ) : ℝ)),
              ((2 / 5 : ℝ) * (Real.sin (Real.pi * s / 5)) ^ 2) • w₂ (s - 5) := by
          rw [← intervalIntegral.integral_add h1 h2]
          exact intervalIntegral.integral_congr fun s _ ↦ smul_add _ _ _
        rw [show ((3 * (l + 1) : ℕ) : ℝ) * 5 = ((15 * l + 15 : ℕ) : ℝ) by push_cast; ring, hsplit,
          intervalIntegral.integral_smul_const, ex4_integral_weight_eq_one l, one_smul]; abel
      · have hfl : Nat.floor (t / 15) = l := by
          simpa only [show 3 * (5 : ℝ) = 15 by norm_num] using nat_floor_div_three_mul_here
            (h := 5) (by norm_num) ((show ((3 * l : ℕ) : ℝ) * 5 ≤ ((3 * l + 2 : ℕ) : ℝ) * 5 by
              push_cast; linarith).trans hlt1.le) hlt2
        change ex4ClosedLoopTraj w₂ x₀ t = _; rw [ex4ClosedLoopTraj_def]; dsimp only
        rw [hfl, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr (by
          push_cast at hlt1 ⊢; linarith)))]
  have hact_rhs : ∀ l : ℕ,
      ∀ s ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * 5) (((3 * l + 3 : ℕ) : ℝ) * 5),
        matMulVec (0 : Matrix (Fin 1) (Fin 1) ℝ) (x s) + matMulVec ex4B0 (u s) +
          (0 : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) s (x s) +
          (0 : ℝ → EuclideanSpace ℝ (Fin 1)) s = -(φ l s) := by
    intro l s hs; simp only [zero_matMulVec, zero_add, Pi.zero_apply, add_zero]
    have hBu : ∀ v : EuclideanSpace ℝ (Fin 1), matMulVec ex4B0 v = v := fun v ↦ by
      ext i; fin_cases i; simp [ex4B0_def, matMulVec_def, Matrix.mulVec, dotProduct]
    rw [hBu]
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · have h0 : u (((3 * l + 2 : ℕ) : ℝ) * 5) = 0 :=
        ctControl_eq_zero_of_mem_Icc 0 ex4B0 _ _ (by norm_num) ⟨by push_cast; linarith, le_rfl⟩
      have hsin0 : Real.sin (Real.pi * (((3 * l + 2 : ℕ) : ℝ) * 5) / 5) = 0 := by
        rw [show Real.pi * (((3 * l + 2 : ℕ) : ℝ) * 5) / 5 = ((3 * l + 2 : ℕ) : ℝ) * Real.pi by
          push_cast; ring, Real.sin_nat_mul_pi]
      rw [h0]; dsimp only [φ]; rw [hsin0]; simp
    · have hdel : s - 5 - ex4Tau (s - 5) ∈
          Set.Icc (((3 * l : ℕ) : ℝ) * 5) (((3 * l + 2 : ℕ) : ℝ) * 5) := by
        have hτ := ex4Tau_mem_Icc (s - 5)
        refine ⟨?_, ?_⟩ <;> (push_cast at hlt hs ⊢; linarith [hτ.1, hτ.2, hs.2])
      dsimp only [u, x]
      rw [ctControl_eq_block_measVarying 0 ex4B0 ex4Tau _ w₂ hS ⟨hlt, hs.2⟩,
        ex4ClosedLoopTraj_eq_wait x₀ hdel, ex4_ctGainBlock_five]
      have hG : ∀ v : EuclideanSpace ℝ (Fin 1),
          matMulVec (Matrix.of (fun _ _ : Fin 1 ↦ (2 / 5 : ℝ))) v = (2 / 5 : ℝ) • v := fun v ↦ by
        ext i; fin_cases i; simp [matMulVec_def, Matrix.mulVec, dotProduct]
      rw [hG, smul_smul, ctWeight_def]; dsimp only [φ]; rw [← neg_smul]; congr 1; ring
  refine isCtSol_of_period_pieces (h := 5) (by norm_num)
    (fun l ↦ continuousOn_const.congr fun t ht ↦ ex4ClosedLoopTraj_eq_wait x₀ ht)
    (fun l ↦ (continuous_const.sub (intervalIntegral.continuous_primitive
      (fun a b ↦ (hφ_cont l).intervalIntegrable a b) _)).continuousOn.congr fun t ht ↦
      hact_formula l t ht)
    (fun l ↦ (intervalIntegrable_const (c := (0 : EuclideanSpace ℝ (Fin 1)))).congr fun s hs ↦ by
      rw [Set.uIoc_of_le (by push_cast; linarith)] at hs
      have hu0 : u s = 0 :=
        ctControl_eq_zero_of_mem_Icc 0 ex4B0 _ _ (by norm_num) (Set.Ioc_subset_Icc_self hs)
      dsimp only [u, x] at hu0; simp [hu0])
    (fun l ↦ ((hφ_cont l).neg.intervalIntegrable _ _).congr fun s hs ↦ by
      rw [Set.uIoc_of_le (by push_cast; linarith)] at hs
      exact (hact_rhs l s (Set.Ioc_subset_Icc_self hs)).symm)
    (fun l t ht ↦ ?_) (fun l t ht ↦ ?_)
  · have hcongr : (∫ s in (((3 * l : ℕ) : ℝ) * 5)..t,
          (matMulVec (0 : Matrix (Fin 1) (Fin 1) ℝ) (x s) + matMulVec ex4B0 (u s) +
            (0 : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) s (x s) +
            (0 : ℝ → EuclideanSpace ℝ (Fin 1)) s)) =
        ∫ _ in (((3 * l : ℕ) : ℝ) * 5)..t, (0 : EuclideanSpace ℝ (Fin 1)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hu0 : u s = 0 :=
        ctControl_eq_zero_of_mem_Icc 0 ex4B0 _ _ (by norm_num) ⟨hs.1, hs.2.trans ht.2⟩
      dsimp only [u, x] at hu0 ⊢; simp [hu0]
    rw [hcongr, intervalIntegral.integral_zero, add_zero, ex4ClosedLoopTraj_eq_wait x₀ ht,
      ex4ClosedLoopTraj_eq_wait x₀ ⟨le_rfl, by push_cast; linarith⟩]
  · dsimp only [x, u] at hact_formula hact_rhs
    rw [hact_formula l t ht, ex4ClosedLoopTraj_eq_wait x₀ ⟨by push_cast; linarith, le_rfl⟩,
      show ((15 * l + 10 : ℕ) : ℝ) = ((3 * l + 2 : ℕ) : ℝ) * 5 by push_cast; ring]
    have hcongr : (∫ s in (((3 * l + 2 : ℕ) : ℝ) * 5)..t, (matMulVec (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (ex4ClosedLoopTraj w₂ x₀ s) + matMulVec ex4B0 (ctControl 0 ex4B0 (ctWeight 5) 5
        (ctMeasVarying ex4Tau (ex4ClosedLoopTraj w₂ x₀) w₂) s) + (0 : ℝ → EuclideanSpace ℝ
        (Fin 1) → EuclideanSpace ℝ (Fin 1)) s (ex4ClosedLoopTraj w₂ x₀ s) + (0 : ℝ →
        EuclideanSpace ℝ (Fin 1)) s)) = ∫ s in (((3 * l + 2 : ℕ) : ℝ) * 5)..t, -(φ l s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.1] at hs; exact hact_rhs l s ⟨hs.1, hs.2.trans ht.2⟩
    rw [hcongr, intervalIntegral.integral_neg, sub_eq_add_neg]

/-- Noise-free fixed-time stabilization witness for Example 4 (`h = 5`, `S = ctWeight 5`,
`τ(t) = 4 + sin(20 t)`): for every initial state `x₀`, `ex4ClosedLoopTraj 0 x₀` is a genuine
`IsCtSol` closed-loop trajectory vanishing identically (together with `u(t) = 0`) for all
`t ≥ 3 * 5 = 15` (`paper.tex:1770-1775`). -/
theorem ex4_noise_free_witness (x₀ : EuclideanSpace ℝ (Fin 1)) :
    let x := ex4ClosedLoopTraj 0 x₀
    IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0
        (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 (ctWeight 5) 5
          (ctMeasVarying ex4Tau x 0)) 0 0 x ∧
      ∀ t : ℝ, 15 ≤ t →
        x t = 0 ∧
          ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 (ctWeight 5) 5
            (ctMeasVarying ex4Tau x 0) t = 0 := by
  intro x; have hS := isAdmissibleWeight_ctWeight (by norm_num : (0 : ℝ) < 5)
  have hsol := isCtSol_ex4ClosedLoopTraj (w₂ := 0) continuous_zero x₀
  refine ⟨hsol, fun t ht ↦ ?_⟩; let l : ℕ := Nat.floor (t / 15)
  have hl_ge_one : 1 ≤ l :=
    Nat.le_floor ((le_div_iff₀ (by norm_num : (0 : ℝ) < 15)).mpr (by push_cast; linarith))
  have hl_le : ((3 * l : ℕ) : ℝ) * 5 ≤ t := by
    simpa only [show 3 * (5 : ℝ) = 15 by norm_num] using
      floor_div_three_mul_le (h := 5) (by norm_num) (by linarith)
  have hl_lt : t < ((3 * l + 3 : ℕ) : ℝ) * 5 := by
    simpa only [show 3 * (5 : ℝ) = 15 by norm_num] using
      lt_floor_div_three_mul_add (h := 5) (t := t) (by norm_num)
  have hxl : ex4EpochState 0 x₀ l = 0 := by
    rw [← Nat.sub_add_cancel hl_ge_one, ex4EpochState_succ]; simp
  by_cases hmid : t ≤ ((3 * l + 2 : ℕ) : ℝ) * 5
  · exact ⟨by dsimp only [x]; rw [ex4ClosedLoopTraj_eq_wait x₀ ⟨hl_le, hmid⟩, hxl],
      ctControl_eq_zero_of_mem_Icc 0 ex4B0 _ _ (by norm_num) ⟨hl_le, hmid⟩⟩
  · have hmid_lt : ((3 * l + 2 : ℕ) : ℝ) * 5 < t := not_le.mp hmid
    have hfl : Nat.floor (t / 15) = l := by
      simpa only [show 3 * (5 : ℝ) = 15 by norm_num] using
        nat_floor_div_three_mul_here (h := 5) (by norm_num) hl_le hl_lt
    have hxt0 : x t = 0 := by
      change ex4ClosedLoopTraj 0 x₀ t = 0; rw [ex4ClosedLoopTraj_def]; dsimp only
      rw [hfl, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr (by
        push_cast at hmid_lt ⊢; linarith))), hxl]; simp
    have hdel : t - 5 - ex4Tau (t - 5) ∈
        Set.Icc (((3 * l : ℕ) : ℝ) * 5) (((3 * l + 2 : ℕ) : ℝ) * 5) := by
      have hτ := ex4Tau_mem_Icc (t - 5)
      refine ⟨?_, ?_⟩ <;> (push_cast at hmid_lt hl_lt ⊢; linarith [hτ.1, hτ.2])
    refine ⟨hxt0, ?_⟩
    rw [ctControl_eq_block_measVarying 0 ex4B0 ex4Tau x 0 hS ⟨hmid_lt, hl_lt.le⟩,
      show x (t - 5 - ex4Tau (t - 5)) = 0 by
        dsimp only [x]; rw [ex4ClosedLoopTraj_eq_wait x₀ hdel, hxl],
      Pi.zero_apply, add_zero, matMulVec_zero, smul_zero]

/-- Explicit noisy fixed-time ISS witness for Example 4 (`h = 5`, `S = ctWeight 5`,
`τ(t) = 4 + sin(20 t)`) with sinusoidal measurement perturbation `w₂(t) = [sin(13 t)]`
(`‖w₂(s)‖ ≤ 1`), applying `ctScalarFastVarying_unperturbed_fixedTimeISS_three_mul` for `t ≥ 15`
(`paper.tex:1777-1779`). -/
theorem ex4_noisy_fixedTimeISS_witness (x₀ : EuclideanSpace ℝ (Fin 1)) :
    let w₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.sin (13 * t))
    let x := ex4ClosedLoopTraj w₂ x₀
    IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0
        (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 (ctWeight 5) 5
          (ctMeasVarying ex4Tau x w₂)) 0 0 x ∧
      ∀ t : ℝ, 15 ≤ t →
        ‖x t‖ ≤ ctDeltaGain (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 0 (ctWeight 5) 5 0 * 1 := by
  intro w₂ x; have hS := isAdmissibleWeight_ctWeight (by norm_num : (0 : ℝ) < 5)
  have hw₂_cont : Continuous w₂ := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi_iff.mpr fun _ ↦ by fun_prop)
  have hsol := isCtSol_ex4ClosedLoopTraj hw₂_cont x₀
  have hsol' : IsCtSol (0 : Matrix (Fin 1) (Fin 1) ℝ) (ex4B0 + 0)
      (ctControl (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 (ctWeight 5) 5
        (ctMeasVarying ex4Tau x w₂)) 0 0 x := by simpa only [add_zero] using hsol
  have hw₂_bd : ∀ s : ℝ, 0 ≤ s → ‖w₂ s‖ ≤ 1 := fun s _ ↦ by
    simpa [w₂, norm_finOne_toLp] using Real.abs_sin_le_one (13 * s)
  have hiss := ctScalarFastVarying_unperturbed_fixedTimeISS_three_mul ex4_isControllable hS
    (τM := 5) measurable_ex4Tau
    (fun s ↦ ⟨by linarith [(ex4Tau_mem_Icc s).1], (ex4Tau_mem_Icc s).2⟩) le_rfl hsol'
    (fun s _ ↦ hw₂_cont.intervalIntegrable 0 s)
    (IsLocallyBoundedOnIci.of_bdd (C := 0) fun _ _ ↦ by simp)
    (IsLocallyBoundedOnIci.of_bdd hw₂_bd) (fun _ _ ↦ by simp)
  refine ⟨hsol, fun t ht ↦ (hiss t (by linarith)).trans ?_⟩
  have hw1 : intervalSupNorm (0 : ℝ → EuclideanSpace ℝ (Fin 1)) 0 t ≤ 0 :=
    intervalSupNorm_le (by linarith) fun _ _ ↦ by simp
  have hw2 : intervalSupNorm w₂ 0 t ≤ 1 := intervalSupNorm_le (by linarith) fun s hs ↦ hw₂_bd s hs.1
  have hδ := ctDeltaGain_nonneg (0 : Matrix (Fin 1) (Fin 1) ℝ) ex4B0 0 (ctWeight 5)
    (h := 5) (τ₀ := 0) (by norm_num) (by norm_num)
  exact mul_le_mul_of_nonneg_left (by linarith) hδ

end Example4ScalarFastVaryingDelay

end Papers.arxiv_2607_24595
