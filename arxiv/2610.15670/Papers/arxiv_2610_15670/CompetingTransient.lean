module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borsotti, "The entry-exit function
   and nilpotent corrections in multidimensional slow-fast systems", arXiv:2610.15670,
   https://arxiv.org/abs/2610.15670. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2610_15670.Competing
public import Papers.arxiv_2610_15670.CompetingODE
public import Papers.arxiv_2610_15670.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Multiple Transient Switching Points Near `y₀`

Demonstrates the final remark of Section 3 of Jacopo Borsotti,
*The entry-exit function and nilpotent corrections in multidimensional slow-fast systems*,
`arXiv:2610.15670`, formalized under standard Lean axioms: a non-degenerate competing-branch
system may admit multiple transient switching points `‖x_i(y)‖ = ‖x_j(y)‖` inside an
`O(ε)`-neighborhood of the initial slow state `y₀`, well before the genuine spectral crossing
switching point `y_{sw}^ε`.

## Main declarations

* `transientCompSystem`: non-degenerate two-block `CompetingNilpotentSystem 2 (fun _ ↦ 2)` with
  `λ_1(y, ε) = y`, `λ_2(y, ε) = y / 2`, nilpotent shift on block `0`, diagonal block `1`,
  and `y₀ = -1 / 10`.
* `exists_multiple_transient_switchingPoints_near_y₀`: explicit construction of three distinct
  points `y_a < y_b < y_c` in `[y₀, y₀ + 150 ε]` where `‖x_1(y)‖ = ‖x_2(y)‖`, all strictly
  preceding the asymptotic switching point `switchingPoint 0 1 (1 / 10) ε`, for all sufficiently
  small `ε > 0`.

## Source correspondence

Corresponds to the final remark of Section 3 of `arXiv:2610.15670` (analogous to the transient
crossing remark of Section 2).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_15670

private noncomputable def transientCompN (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if j = 0 then Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then (1 : ℝ) else 0 else 0

private noncomputable def transientCompX₀Block (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if j = 0 then WithLp.toLp 2 fun a ↦ if a = 0 then (-1 : ℝ) else 1
  else WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private noncomputable def transientCompX₀ :
    PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 transientCompX₀Block

private theorem transientCompN_zero_sq : transientCompN 0 ^ 2 = 0 := by
  ext a b
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [transientCompN]

private theorem isNilpotent_transientCompN (j : Fin 2) : IsNilpotent (transientCompN j) := by
  fin_cases j
  · exact ⟨2, transientCompN_zero_sq⟩
  · refine ⟨1, ?_⟩
    simp [transientCompN]

private theorem transientCompX₀Block_ne_zero (j : Fin 2) : transientCompX₀Block j ≠ 0 := by
  intro h
  have h0 : transientCompX₀Block j 0 = 0 := by rw [h]; rfl
  fin_cases j <;> simp [transientCompX₀Block] at h0

private theorem transientCompX₀_ne_zero : transientCompX₀ ≠ 0 := by
  intro h
  have h0 : transientCompX₀ 0 = 0 := by rw [h]; rfl
  exact transientCompX₀Block_ne_zero 0 (by simpa [transientCompX₀] using h0)

private theorem transientCompPhiInt_zero (y ε : ℝ) :
    phiInt (fun s _ ↦ s) (fun _ _ ↦ (1 : ℝ)) (-1 / 10) y ε = (y ^ 2 - 1 / 100) / 2 := by
  rw [phiInt_def]
  simp only [div_one]
  have hprim : ∀ s ∈ uIcc (-1 / 10 : ℝ) y, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s :=
    fun s _ ↦ ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (continuous_id.intervalIntegrable _ _)]
  ring

private theorem transientCompPhiInt_one (y ε : ℝ) :
    phiInt (fun s _ ↦ s / 2) (fun _ _ ↦ (1 : ℝ)) (-1 / 10) y ε = (y ^ 2 - 1 / 100) / 4 := by
  rw [phiInt_def]
  simp only [div_one]
  have hprim : ∀ s ∈ uIcc (-1 / 10 : ℝ) y, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (s / 2) s :=
    fun s _ ↦ ((hasDerivAt_pow 2 s).div_const 4).congr_deriv (by ring)
  have hcont : Continuous (fun s : ℝ ↦ s / 2) := continuous_id.div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable _ _)]
  ring

private theorem transientCompPsiInt (y ε : ℝ) :
    psiInt (fun _ _ ↦ (1 : ℝ)) (-1 / 10) y ε = y + 1 / 10 := by
  rw [psiInt_def]
  simp only [inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- Non-degenerate two-block competing system illustrating multiple transient switching points
within an `O(ε)`-neighborhood of `y₀ = -1 / 10`. -/
noncomputable def transientCompSystem : CompetingNilpotentSystem 2 (fun _ ↦ 2) where
  lam j y _ := if j = 0 then y else y / 2
  g _ _ := 1
  N := transientCompN
  μ _ := 0
  y₀ := -1 / 10
  Y := 1
  x₀ := transientCompX₀
  U := univ
  isOpen_U := isOpen_univ
  Icc_prod_zero_subset_U := subset_univ _
  contDiffOn_lam j := by
    fin_cases j
    · change ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1) univ
      exact contDiff_fst.contDiffOn
    · change ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 / 2) univ
      exact (contDiff_fst.div_const 2).contDiffOn
  contDiffOn_g := contDiff_const.contDiffOn
  y₀_lt_μ _ := by norm_num
  y₀_lt_Y := by norm_num
  g_pos _ _ := by norm_num
  sign_lam j y _ := by
    fin_cases j
    · simp
    · change Real.sign (y / 2) = Real.sign (y - 0)
      rw [sub_zero]
      rcases lt_trichotomy y 0 with h | h | h
      · rw [Real.sign_of_neg (by linarith), Real.sign_of_neg h]
      · rw [h, zero_div, Real.sign_zero]
      · rw [Real.sign_of_pos (by linarith), Real.sign_of_pos h]
  isNilpotent_N := isNilpotent_transientCompN
  x₀_ne_zero := transientCompX₀_ne_zero
  exists_phiInt_pos_Y := by
    refine ⟨0, by simpa [transientCompX₀] using transientCompX₀Block_ne_zero 0, ?_⟩
    change 0 < phiInt (fun s _ ↦ s) (fun _ _ ↦ (1 : ℝ)) (-1 / 10) 1 0
    rw [transientCompPhiInt_zero]
    norm_num

private theorem transientCompN_zero_apply_x₀ (a : Fin 2) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (transientCompN 0) (transientCompX₀Block 0) a =
      if a = 0 then 1 else 0 := by
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases a <;> simp [transientCompN, transientCompX₀Block]

private theorem norm_sq_transientCompExpAction_zero (t : ℝ) :
    ‖nilpotentExpAction (transientCompN 0) t (transientCompX₀Block 0)‖ ^ 2 =
      (t - 1) ^ 2 + 1 := by
  have hnil : IsNilpotent (t • transientCompN 0) :=
    ⟨2, by rw [smul_pow, transientCompN_zero_sq, smul_zero]⟩
  have hexp : NormedSpace.exp (t • transientCompN 0) = 1 + t • transientCompN 0 := by
    rw [hnil.normedSpace_exp_eq_exp,
      IsNilpotent.exp_eq_sum (by rw [smul_pow, transientCompN_zero_sq, smul_zero]),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [Nat.factorial]
  have hact : nilpotentExpAction (transientCompN 0) t (transientCompX₀Block 0) =
      transientCompX₀Block 0 +
        t • Matrix.toEuclideanCLM (𝕜 := ℝ) (transientCompN 0) (transientCompX₀Block 0) := by
    rw [nilpotentExpAction_def, hexp, map_add, map_one, map_smul]
    rfl
  rw [hact, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : (transientCompX₀Block 0 +
      t • Matrix.toEuclideanCLM (𝕜 := ℝ) (transientCompN 0) (transientCompX₀Block 0)) 0 =
      t - 1 := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, transientCompN_zero_apply_x₀]
    simp [transientCompX₀Block]
    ring
  have h1 : (transientCompX₀Block 0 +
      t • Matrix.toEuclideanCLM (𝕜 := ℝ) (transientCompN 0) (transientCompX₀Block 0)) 1 = 1 := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, transientCompN_zero_apply_x₀]
    simp [transientCompX₀Block]
  rw [h0, h1, Real.norm_eq_abs, sq_abs, norm_one]
  ring

private theorem norm_sq_transientCompExpAction_one (t : ℝ) :
    ‖nilpotentExpAction (transientCompN 1) t (transientCompX₀Block 1)‖ ^ 2 = 2 := by
  have hzero : transientCompN 1 = 0 := by simp [transientCompN]
  rw [nilpotentExpAction_def, hzero, smul_zero, NormedSpace.exp_zero, map_one,
    one_apply_eq_self, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [transientCompX₀Block]
  norm_num

private theorem norm_sq_transientCompProfile_zero (y ε : ℝ) :
    ‖nilpotentFastProfile (transientCompSystem.lam 0) transientCompSystem.g
        (transientCompSystem.N 0) transientCompSystem.y₀ y ε
        (transientCompSystem.x₀ 0)‖ ^ 2 =
      Real.exp ((y ^ 2 - 1 / 100) / ε) * (((y + 1 / 10) / ε - 1) ^ 2 + 1) := by
  have hlam : transientCompSystem.lam 0 = fun s _ ↦ s := by ext s _; rfl
  have hg : transientCompSystem.g = fun _ _ ↦ (1 : ℝ) := rfl
  have hN : transientCompSystem.N 0 = transientCompN 0 := rfl
  have hy₀ : transientCompSystem.y₀ = -1 / 10 := rfl
  have hx₀ : transientCompSystem.x₀ 0 = transientCompX₀Block 0 := rfl
  rw [nilpotentFastProfile_def, hlam, hg, hN, hy₀, hx₀, transientCompPhiInt_zero,
    transientCompPsiInt, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    norm_sq_transientCompExpAction_zero, sq, ← Real.exp_add]
  congr 2
  ring

private theorem norm_sq_transientCompProfile_one (y ε : ℝ) :
    ‖nilpotentFastProfile (transientCompSystem.lam 1) transientCompSystem.g
        (transientCompSystem.N 1) transientCompSystem.y₀ y ε
        (transientCompSystem.x₀ 1)‖ ^ 2 =
      Real.exp ((y ^ 2 - 1 / 100) / (2 * ε)) * 2 := by
  have hlam : transientCompSystem.lam 1 = fun s _ ↦ s / 2 := by
    ext s _
    change (if (1 : Fin 2) = 0 then s else s / 2) = s / 2
    simp
  have hg : transientCompSystem.g = fun _ _ ↦ (1 : ℝ) := rfl
  have hN : transientCompSystem.N 1 = transientCompN 1 := rfl
  have hy₀ : transientCompSystem.y₀ = -1 / 10 := rfl
  have hx₀ : transientCompSystem.x₀ 1 = transientCompX₀Block 1 := rfl
  rw [nilpotentFastProfile_def, hlam, hg, hN, hy₀, hx₀, transientCompPhiInt_one,
    transientCompPsiInt, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    norm_sq_transientCompExpAction_one, sq, ← Real.exp_add]
  congr 2
  ring

/-- Section 3 final remark (transient switching points near `y₀`): on `transientCompSystem`,
for all sufficiently small `ε > 0`, there exist at least three distinct points `y_a < y_b < y_c`
in `[y₀, y₀ + 150 ε]` where `‖x_1(y)‖ = ‖x_2(y)‖`, strictly preceding the genuine spectral
crossing switching point `switchingPoint 0 1 (1 / 10) ε`. -/
theorem exists_multiple_transient_switchingPoints_near_y₀ :
    let sys := transientCompSystem
    (0 : Fin 2) ∈ sys.activeBlocks ∧ (1 : Fin 2) ∈ sys.activeBlocks ∧
    ∀ᶠ ε in 𝓝[>] 0,
      ∃ y_a ∈ Icc sys.y₀ (sys.y₀ + 150 * ε),
        ∃ y_b ∈ Ioo (sys.y₀ + ε) (sys.y₀ + 4 * ε),
        ∃ y_c ∈ Ioo (sys.y₀ + 4 * ε) (sys.y₀ + 150 * ε),
        y_a < y_b ∧ y_b < y_c ∧
        y_b ∈ Icc sys.y₀ (sys.y₀ + 150 * ε) ∧
        y_c ∈ Icc sys.y₀ (sys.y₀ + 150 * ε) ∧
        ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y_a ε (sys.x₀ 0)‖ =
          ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y_a ε (sys.x₀ 1)‖ ∧
        ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y_b ε (sys.x₀ 0)‖ =
          ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y_b ε (sys.x₀ 1)‖ ∧
        ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y_c ε (sys.x₀ 0)‖ =
          ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y_c ε (sys.x₀ 1)‖ ∧
        y_c < sys.switchingPoint 0 1 (1 / 10) ε := by
  let sys := transientCompSystem
  have h0_ne : sys.x₀ 0 ≠ 0 := transientCompX₀Block_ne_zero 0
  have h1_ne : sys.x₀ 1 ≠ 0 := transientCompX₀Block_ne_zero 1
  have h0_act : (0 : Fin 2) ∈ sys.activeBlocks := (sys.mem_activeBlocks 0).mpr h0_ne
  have h1_act : (1 : Fin 2) ∈ sys.activeBlocks := (sys.mem_activeBlocks 1).mpr h1_ne
  refine ⟨h0_act, h1_act, ?_⟩
  have hy_c_mem : (1 / 10 : ℝ) ∈ Ioo sys.y₀ sys.Y := by
    change (1 / 10 : ℝ) ∈ Ioo (-1 / 10 : ℝ) 1
    exact ⟨by norm_num, by norm_num⟩
  have hcross : phiInt (sys.lam 0) sys.g sys.y₀ (1 / 10) 0 =
      phiInt (sys.lam 1) sys.g sys.y₀ (1 / 10) 0 := by
    have h0 : sys.lam 0 = fun s _ ↦ s := by ext s _; rfl
    have h1 : sys.lam 1 = fun s _ ↦ s / 2 := by
      ext s _
      change (if (1 : Fin 2) = 0 then s else s / 2) = s / 2
      simp
    have hg : sys.g = fun _ _ ↦ (1 : ℝ) := rfl
    have hy₀ : sys.y₀ = -1 / 10 := rfl
    rw [h0, h1, hg, hy₀, transientCompPhiInt_zero, transientCompPhiInt_one]
    norm_num
  have htrans : sys.lam 0 (1 / 10) 0 ≠ sys.lam 1 (1 / 10) 0 := by
    change (1 / 10 : ℝ) ≠ (if (1 : Fin 2) = 0 then (1 / 10 : ℝ) else (1 / 10) / 2)
    norm_num
  have hsw_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < sys.switchingPoint 0 1 (1 / 10) ε :=
    sys.tendsto_switchingPoint h0_act h1_act hy_c_mem hcross htrans (Ioi_mem_nhds (by norm_num))
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 5000), hsw_pos] with
    ε hε hsw
  have hε_pos : 0 < ε := hε.1
  have hε_le : ε ≤ 1 / 5000 := hε.2
  let G : ℝ → ℝ := fun y ↦
    Real.exp ((y ^ 2 - 1 / 100) / (2 * ε)) * (((y + 1 / 10) / ε - 1) ^ 2 + 1) - 2
  have hG_cont : Continuous G := by
    dsimp only [G]
    fun_prop
  have hG_val_1 : G (sys.y₀ + ε) < 0 := by
    dsimp only [G]
    have hy₀ : sys.y₀ = -1 / 10 := rfl
    rw [hy₀]
    have harg1 : ((-1 / 10 + ε) ^ 2 - 1 / 100) / (2 * ε) = -1 / 10 + ε / 2 := by
      field_simp [hε_pos.ne']
      ring
    have harg2 : ((-1 / 10 + ε + 1 / 10) / ε - 1) ^ 2 + 1 = 1 := by
      field_simp [hε_pos.ne']
      ring
    rw [harg1, harg2, mul_one]
    have hexp_lt : Real.exp (-1 / 10 + ε / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hG_val_4 : 0 < G (sys.y₀ + 4 * ε) := by
    dsimp only [G]
    have hy₀ : sys.y₀ = -1 / 10 := rfl
    rw [hy₀]
    have harg1 : ((-1 / 10 + 4 * ε) ^ 2 - 1 / 100) / (2 * ε) = -2 / 5 + 8 * ε := by
      field_simp [hε_pos.ne']
      ring
    have harg2 : ((-1 / 10 + 4 * ε + 1 / 10) / ε - 1) ^ 2 + 1 = 10 := by
      field_simp [hε_pos.ne']
      ring
    rw [harg1, harg2]
    have hexp_gt : (3 / 5 : ℝ) < Real.exp (-2 / 5) := by
      simpa only [show (3 / 5 : ℝ) = -2 / 5 + 1 by norm_num] using
        Real.add_one_lt_exp (show (-2 / 5 : ℝ) ≠ 0 by norm_num)
    have hexp_mono : Real.exp (-2 / 5) < Real.exp (-2 / 5 + 8 * ε) :=
      Real.exp_strictMono (by linarith)
    nlinarith [hexp_gt, hexp_mono]
  have hG_val_150 : G (sys.y₀ + 150 * ε) < 0 := by
    dsimp only [G]
    have hy₀ : sys.y₀ = -1 / 10 := rfl
    rw [hy₀]
    have harg1 : ((-1 / 10 + 150 * ε) ^ 2 - 1 / 100) / (2 * ε) = -15 + 11250 * ε := by
      field_simp [hε_pos.ne']
      ring
    have harg2 : ((-1 / 10 + 150 * ε + 1 / 10) / ε - 1) ^ 2 + 1 = 22202 := by
      field_simp [hε_pos.ne']
      ring
    rw [harg1, harg2]
    have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      simpa [Nat.factorial] using by linarith
    have hexp12 : (5 / 2 : ℝ) ^ 12 ≤ Real.exp 12 := by
      calc
        (5 / 2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) hexp1 12
        _ = Real.exp ((12 : ℕ) * 1) := (Real.exp_nat_mul 1 12).symm
        _ = Real.exp 12 := by norm_num
    have hexp_neg12 : Real.exp (-12) ≤ (2 / 5 : ℝ) ^ 12 := by
      rw [Real.exp_neg]
      calc
        (Real.exp 12)⁻¹ ≤ ((5 / 2 : ℝ) ^ 12)⁻¹ := inv_anti₀ (by positivity) hexp12
        _ = (2 / 5 : ℝ) ^ 12 := by norm_num
    have hexp_bd : Real.exp (-15 + 11250 * ε) ≤ Real.exp (-12) :=
      Real.exp_le_exp.mpr (by linarith)
    have hnum : (2 / 5 : ℝ) ^ 12 * 22202 < 2 := by norm_num
    linarith [hexp_bd, hexp_neg12, hnum]
  obtain ⟨y_b, hy_b_mem, hy_b_eq⟩ :=
    intermediate_value_Icc (by linarith : sys.y₀ + ε ≤ sys.y₀ + 4 * ε)
      hG_cont.continuousOn ⟨hG_val_1.le, hG_val_4.le⟩
  have hy_b_Ioo : y_b ∈ Ioo (sys.y₀ + ε) (sys.y₀ + 4 * ε) := by
    refine ⟨lt_of_le_of_ne hy_b_mem.1 fun h ↦ ?_, lt_of_le_of_ne hy_b_mem.2 fun h ↦ ?_⟩
    · rw [← h] at hy_b_eq
      linarith
    · rw [h] at hy_b_eq
      linarith
  obtain ⟨y_c, hy_c_mem', hy_c_eq⟩ :=
    intermediate_value_Icc' (by linarith : sys.y₀ + 4 * ε ≤ sys.y₀ + 150 * ε)
      hG_cont.continuousOn ⟨hG_val_150.le, hG_val_4.le⟩
  have hy_c_Ioo : y_c ∈ Ioo (sys.y₀ + 4 * ε) (sys.y₀ + 150 * ε) := by
    refine ⟨lt_of_le_of_ne hy_c_mem'.1 fun h ↦ ?_, lt_of_le_of_ne hy_c_mem'.2 fun h ↦ ?_⟩
    · rw [← h] at hy_c_eq
      linarith
    · rw [h] at hy_c_eq
      linarith
  have hnorm_of_G : ∀ y, G y = 0 →
      ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y ε (sys.x₀ 0)‖ =
        ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y ε (sys.x₀ 1)‖ := by
    intro y hyG
    have hGe : Real.exp ((y ^ 2 - 1 / 100) / (2 * ε)) * (((y + 1 / 10) / ε - 1) ^ 2 + 1) = 2 :=
      sub_eq_zero.mp hyG
    have hsq : ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y ε (sys.x₀ 0)‖ ^ 2 =
        ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y ε (sys.x₀ 1)‖ ^ 2 := by
      dsimp only [sys]
      rw [norm_sq_transientCompProfile_zero, norm_sq_transientCompProfile_one]
      have hexp_split : Real.exp ((y ^ 2 - 1 / 100) / ε) =
          Real.exp ((y ^ 2 - 1 / 100) / (2 * ε)) * Real.exp ((y ^ 2 - 1 / 100) / (2 * ε)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_split, mul_assoc, hGe]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hy_c_neg : y_c < 0 := by
    have hy₀ : sys.y₀ = -1 / 10 := rfl
    linarith [hy_c_Ioo.2]
  refine ⟨sys.y₀, ⟨le_rfl, by linarith⟩, y_b, hy_b_Ioo, y_c, hy_c_Ioo,
    by linarith [hy_b_Ioo.1], hy_b_Ioo.2.trans hy_c_Ioo.1,
    ⟨by linarith [hy_b_Ioo.1], by linarith [hy_b_Ioo.2]⟩,
    ⟨by linarith [hy_c_Ioo.1], hy_c_Ioo.2.le⟩,
    ?_, hnorm_of_G y_b hy_b_eq, hnorm_of_G y_c hy_c_eq, hy_c_neg.trans hsw⟩
  rw [nilpotentFastProfile_self, nilpotentFastProfile_self]
  dsimp only [sys, transientCompSystem, transientCompX₀]
  have hn0 : ‖transientCompX₀Block 0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [transientCompX₀Block]
    norm_num
  have hn1 : ‖transientCompX₀Block 1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [transientCompX₀Block]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [hn0, hn1])

end Papers.arxiv_2610_15670
