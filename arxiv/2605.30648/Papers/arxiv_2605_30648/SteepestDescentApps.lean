module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.Defs
public import Papers.arxiv_2605_30648.ModelsAndAlgorithms
public import Papers.arxiv_2605_30648.NUSProperties
public import Papers.arxiv_2605_30648.ExamplesBinaryBandit
public import Papers.arxiv_2605_30648.SteepestDescent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Steepest Descent Applications and Quadratic Lower Bound

Formalizes the practical implications and lower bound for Normalized Steepest Descent (`NSD`)
from Section 4.1 (`Sections/SD.tex:54-72`) and Appendix D (`Appendix/SD-Proofs.tex:95-187`) of
`arXiv:2605.30648v1`: *Convergence of Steepest Descent and Adam under Non-Uniform Smoothness*
by Sharan Vaswani, Yifan Sun, and Reza Babanezhad, under standard Lean axioms.

## Main declarations

- **Softmax bandits (`cor:bandits`)**: `bandits_monotone_loss_not_monotone_opt_prob`,
  `nsd_bandits_convergence`.
- **Separable logistic regression (`thm:nsd-logreg`)**: `nsd_logreg_convergence`,
  `nsd_logreg_convergence_two_phase`.
- **1D quadratic lower bound (`prop:nsd-lb`)**: `nsd_quadratic_lower_bound`.
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators
open Set Finset

/-! ### 1. Multi-Armed Bandits (`cor:bandits`) -/

section BanditsApplication

/-- Counterexample showing that decreasing `banditLoss r` does not imply monotonicity of the
optimal-arm softmax probability (`Appendix/SD-Proofs.tex:99`). -/
theorem bandits_monotone_loss_not_monotone_opt_prob :
    let r : Fin 3 → ℝ := ![1, 9 / 10, 0]
    let θ : EuclideanSpace ℝ (Fin 3) := 0
    let θ' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 10, -10]
    r 0 = (univ : Finset (Fin 3)).sup' univ_nonempty r ∧
      banditLoss r θ' ≤ banditLoss r θ ∧
      (univ : Finset (Fin 3)).softmax θ'.ofLp 0 <
        (univ : Finset (Fin 3)).softmax θ.ofLp 0 := by
  intro r θ θ'
  have hr_sup : (univ : Finset (Fin 3)).sup' univ_nonempty r = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_; fin_cases i <;> norm_num [r]
    · exact Finset.le_sup' r (mem_univ (0 : Fin 3))
  have hr0 : r 0 = (univ : Finset (Fin 3)).sup' univ_nonempty r := by
    rw [hr_sup]; simp [r]
  have hθ_sum : ∑ b : Fin 3, Real.exp (θ.ofLp b) = 3 := by
    rw [Fin.sum_univ_three]; simp [θ]; norm_num
  have hπ0 : (univ : Finset (Fin 3)).softmax θ.ofLp 0 = 1 / 3 := by
    rw [Finset.softmax_apply, hθ_sum]; simp [θ]
  have hθ_rew : ∑ a : Fin 3, (univ : Finset (Fin 3)).softmax θ.ofLp a * r a = 19 / 30 := by
    rw [Fin.sum_univ_three]
    have hπa : ∀ a : Fin 3, (univ : Finset (Fin 3)).softmax θ.ofLp a = 1 / 3 := fun a ↦ by
      rw [Finset.softmax_apply, hθ_sum]; simp [θ]
    rw [hπa 0, hπa 1, hπa 2]
    norm_num [r]
  have hloss_θ : banditLoss r θ = 11 / 30 := by
    rw [banditLoss_def, hr_sup, hθ_rew]; norm_num
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp10_ge : (1024 : ℝ) ≤ Real.exp 10 := by
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ zero_le_two he2 10
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ zero_lt_two he2
  have hexp_neg10 : Real.exp (-10) ≤ 1 / 1024 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp10_ge
  let Z' : ℝ := ∑ b : Fin 3, Real.exp (θ'.ofLp b)
  have hZ'_eq : Z' = Real.exp (-1) + Real.exp 10 + Real.exp (-10) := by
    dsimp [Z']; rw [Fin.sum_univ_three]; simp [θ']
  have hZ'_gt : 1024 < Z' := by
    rw [hZ'_eq]; linarith [Real.exp_pos (-1), Real.exp_pos (-10)]
  have hZ'_le : Z' ≤ Real.exp 10 + 1 := by
    rw [hZ'_eq]; linarith
  have hπ'0_lt : (univ : Finset (Fin 3)).softmax θ'.ofLp 0 <
      (univ : Finset (Fin 3)).softmax θ.ofLp 0 := by
    rw [Finset.softmax_apply, hπ0]
    have hnum : (θ'.ofLp 0) = -1 := by simp [θ']
    rw [hnum]
    calc Real.exp (-1) / Z' ≤ (1 / 2) / 1024 :=
          div_le_div₀ (by positivity) hexp_neg1 (by norm_num) hZ'_gt.le
      _ < 1 / 3 := by norm_num
  have hπ'1_ge : (1024 : ℝ) / 1025 ≤ (univ : Finset (Fin 3)).softmax θ'.ofLp 1 := by
    rw [Finset.softmax_apply]
    have hnum : θ'.ofLp 1 = 10 := by simp [θ']
    have hZ'_pos : 0 < Z' := by linarith
    rw [hnum, div_le_div_iff₀ (by norm_num) hZ'_pos]
    calc (1024 : ℝ) * Z' ≤ 1024 * (Real.exp 10 + 1) :=
          mul_le_mul_of_nonneg_left hZ'_le (by norm_num)
      _ ≤ Real.exp 10 * 1025 := by linarith
  have hθ'_rew : (1024 : ℝ) / 1025 * (9 / 10) ≤
      ∑ a : Fin 3, (univ : Finset (Fin 3)).softmax θ'.ofLp a * r a := by
    rw [Fin.sum_univ_three]
    have h0 : 0 ≤ (univ : Finset (Fin 3)).softmax θ'.ofLp 0 * r 0 :=
      mul_nonneg (Finset.softmax_nonneg _ _ 0) (by norm_num [r])
    have h2 : (univ : Finset (Fin 3)).softmax θ'.ofLp 2 * r 2 = 0 := by simp [r]
    have h1 : (1024 : ℝ) / 1025 * (9 / 10) ≤ (univ : Finset (Fin 3)).softmax θ'.ofLp 1 * r 1 := by
      have hr1 : r 1 = 9 / 10 := by simp [r]
      rw [hr1]; exact mul_le_mul_of_nonneg_right hπ'1_ge (by norm_num)
    linarith
  have hloss_θ' : banditLoss r θ' ≤ banditLoss r θ := by
    rw [banditLoss_def, hr_sup, hloss_θ]
    linarith
  exact ⟨hr0, hloss_θ', hπ'0_lt⟩

private lemma bandit_optSet_nonempty {K : ℕ} [NeZero K] (r : Fin K → ℝ) :
    (univ.filter fun a : Fin K ↦ r a = (univ : Finset (Fin K)).sup' univ_nonempty r).Nonempty := by
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_mem_eq_sup' univ_nonempty r
  exact ⟨aStar, Finset.mem_filter.mpr ⟨mem_univ aStar, haStar.symm⟩⟩

private lemma bandit_nsd_step_invariant {K : ℕ} [NeZero K] {p q : ℝ≥0∞}
    (hpq : (p = 2 ∧ q = 2) ∨ (p = ∞ ∧ q = 1) ∨ (p = 1 ∧ q = ∞))
    (r : Fin K → ℝ) {η : ℝ} (hη : 0 ≤ η) {v v' : EuclideanSpace ℝ (Fin K)}
    (hinv : ∀ j : Fin K, v.ofLp j ≤
      (univ.filter fun a : Fin K ↦ r a = (univ : Finset (Fin K)).sup' univ_nonempty r).sup'
        (bandit_optSet_nonempty r) fun a ↦ v.ofLp a)
    (hstep : IsNSDStep p (banditLoss r) η v v') :
    ∀ j : Fin K, v'.ofLp j ≤
      (univ.filter fun a : Fin K ↦ r a = (univ : Finset (Fin K)).sup' univ_nonempty r).sup'
        (bandit_optSet_nonempty r) fun a ↦ v'.ofLp a := by
  let S := univ.filter fun a : Fin K ↦ r a = (univ : Finset (Fin K)).sup' univ_nonempty r
  have hS : S.Nonempty := bandit_optSet_nonempty r
  let rStar := (univ : Finset (Fin K)).sup' univ_nonempty r
  rcases eq_or_lt_of_le ((banditLoss_isNonnegC2 r).nonneg v) with hloss0 | hloss_pos
  · have hsum0 : ∑ a : Fin K,
        (univ : Finset (Fin K)).softmax v.ofLp a * (rStar - r a) = 0 := by
      have hgap : banditLoss r v =
          ∑ a : Fin K, (univ : Finset (Fin K)).softmax v.ofLp a * (rStar - r a) := by
        rw [banditLoss_def]
        have h1 : rStar = ∑ a : Fin K, (univ : Finset (Fin K)).softmax v.ofLp a * rStar := by
          rw [← Finset.sum_mul, Finset.sum_softmax univ_nonempty, one_mul]
        conv_lhs => enter [1]; exact h1
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hall_opt : ∀ a : Fin K, r a = rStar := fun a ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (Finset.softmax_nonneg _ _ b)
          (sub_nonneg.mpr (Finset.le_sup' r (mem_univ b)))).mp
        hsum0 a (mem_univ a)
      rcases mul_eq_zero.mp hterm with hπ | hdiff
      · exact absurd hπ (Finset.softmax_pos univ_nonempty v.ofLp a).ne'
      · linarith
    intro j
    exact Finset.le_sup' (fun a ↦ v'.ofLp a) (Finset.mem_filter.mpr ⟨mem_univ j, hall_opt j⟩)
  · obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := S.exists_mem_eq_sup' hS fun a ↦ v.ofLp a
    have hra₀ : r a₀ = rStar := (Finset.mem_filter.mp ha₀_mem).2
    have hv_le_a₀ : ∀ j : Fin K, v.ofLp j ≤ v.ofLp a₀ := fun j ↦
      (hinv j).trans_eq ha₀_max
    have hπ_le_a₀ : ∀ j : Fin K,
        (univ : Finset (Fin K)).softmax v.ofLp j ≤
          (univ : Finset (Fin K)).softmax v.ofLp a₀ := fun j ↦ by
      rw [Finset.softmax_apply, Finset.softmax_apply]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hv_le_a₀ j))
        (Finset.sum_exp_pos univ_nonempty v.ofLp).le
    have hπ_a₀_pos : 0 < (univ : Finset (Fin K)).softmax v.ofLp a₀ :=
      Finset.softmax_pos univ_nonempty v.ofLp a₀
    let Rbar := ∑ b : Fin K, (univ : Finset (Fin K)).softmax v.ofLp b * r b
    let g := gradient (banditLoss r) v
    have hg_coord : ∀ i : Fin K,
        g.ofLp i = -((univ : Finset (Fin K)).softmax v.ofLp i * (r i - Rbar)) := fun i ↦ by
      simp [g, banditLoss_gradient, banditWeight_ofLp, Rbar]
    have hga₀_neg : g.ofLp a₀ < 0 := by
      rw [hg_coord a₀, hra₀]
      have hloss_eq : rStar - Rbar = banditLoss r v := (banditLoss_def r v).symm
      rw [hloss_eq]; exact neg_neg_of_pos (mul_pos hπ_a₀_pos hloss_pos)
    obtain ⟨d, hd, rfl⟩ := isNSDStep_iff.mp hstep
    have hle_a₀ : ∀ j : Fin K, v.ofLp j - η * d.ofLp j ≤ v.ofLp a₀ - η * d.ofLp a₀ →
        (v - η • d).ofLp j ≤ S.sup' hS fun a ↦ (v - η • d).ofLp a := fun j hj ↦ by
      calc (v - η • d).ofLp j = v.ofLp j - η * d.ofLp j := by simp
        _ ≤ v.ofLp a₀ - η * d.ofLp a₀ := hj
        _ = (v - η • d).ofLp a₀ := by simp
        _ ≤ S.sup' hS fun a ↦ (v - η • d).ofLp a := Finset.le_sup' _ ha₀_mem
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hga₀_neg
      have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
      have hd_norm : ‖d‖ ≤ 1 := by simpa [lpNorm_two] using (isNSDDirection_iff.mp hd).1
      have hd_inner : ⟪d, g⟫ = ‖g‖ := by
        have h22 : (2 : ℝ≥0∞).HolderConjugate 2 := inferInstance
        rw [hd.inner_eq_lpNorm h22, lpNorm_two]
      have hdiff_sq : ‖d - ‖g‖⁻¹ • g‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, inner_smul_right, hd_inner, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hg_pos.ne']
        nlinarith [norm_nonneg d]
      have hd_eq : d = ‖g‖⁻¹ • g := by
        have hnorm0 : ‖d - ‖g‖⁻¹ • g‖ = 0 := by nlinarith [norm_nonneg (d - ‖g‖⁻¹ • g)]
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      have hg_a₀_le : ∀ j : Fin K, g.ofLp a₀ ≤ g.ofLp j := fun j ↦ by
        rw [hg_coord a₀, hg_coord j, hra₀, neg_le_neg_iff]
        rcases le_or_gt (r j - Rbar) 0 with hneg | hpos
        · have hpos_a₀ : 0 < (univ : Finset (Fin K)).softmax v.ofLp a₀ * (rStar - Rbar) := by
            rw [hg_coord a₀, hra₀] at hga₀_neg; linarith
          exact (mul_nonpos_of_nonneg_of_nonpos (Finset.softmax_nonneg _ _ j) hneg).trans
            hpos_a₀.le
        · exact mul_le_mul (hπ_le_a₀ j) (sub_le_sub_right (Finset.le_sup' r (mem_univ j)) Rbar)
            hpos.le hπ_a₀_pos.le
      intro j
      refine hle_a₀ j ?_
      have hd_le : d.ofLp a₀ ≤ d.ofLp j := by
        rw [hd_eq, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hg_a₀_le j) (inv_nonneg.mpr hg_pos.le)
      linarith [mul_le_mul_of_nonneg_left hd_le hη, hv_le_a₀ j]
    · have hd_norm : lpNorm ∞ d ≤ 1 := (isNSDDirection_iff.mp hd).1
      have hd_inner : ⟪d, g⟫ = lpNorm 1 g := hd.inner_eq_lpNorm ENNReal.HolderConjugate.top_one
      have hterm_nn : ∀ i : Fin K, 0 ≤ |g.ofLp i| - d.ofLp i * g.ofLp i := fun i ↦ by
        have hdi : |d.ofLp i| ≤ 1 := (abs_coord_le_lpNorm le_top d i).trans hd_norm
        have hmul : d.ofLp i * g.ofLp i ≤ |g.ofLp i| :=
          (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hdi)
        linarith
      have hsum0 : ∑ i : Fin K, (|g.ofLp i| - d.ofLp i * g.ofLp i) = 0 := by
        rw [Finset.sum_sub_distrib, ← lpNorm_one g, show ∑ i : Fin K, d.ofLp i * g.ofLp i = ⟪d, g⟫
          from by simp [PiLp.inner_apply, mul_comm], hd_inner, sub_self]
      have ha₀_eq : |g.ofLp a₀| - d.ofLp a₀ * g.ofLp a₀ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).mp hsum0 a₀ (mem_univ a₀)
      have hda₀ : d.ofLp a₀ = -1 := by
        rw [abs_of_neg hga₀_neg] at ha₀_eq
        exact mul_right_cancel₀ hga₀_neg.ne (by linarith)
      intro j
      refine hle_a₀ j ?_
      have hdj : -1 ≤ d.ofLp j := (abs_le.mp ((abs_coord_le_lpNorm le_top d j).trans hd_norm)).1
      rw [hda₀]; nlinarith [hv_le_a₀ j]
    · have hd_norm : lpNorm 1 d ≤ 1 := (isNSDDirection_iff.mp hd).1
      have hd_inner : ⟪d, g⟫ = lpNorm ∞ g := hd.inner_eq_lpNorm ENNReal.HolderConjugate.one_top
      have hgap_nn : ∀ i : Fin K,
          0 ≤ (|d.ofLp i| * |g.ofLp i| - d.ofLp i * g.ofLp i) +
            |d.ofLp i| * (lpNorm ∞ g - |g.ofLp i|) := fun i ↦ by
        have h1 : d.ofLp i * g.ofLp i ≤ |d.ofLp i| * |g.ofLp i| :=
          (le_abs_self _).trans (le_of_eq (abs_mul _ _))
        have h2 : |g.ofLp i| ≤ lpNorm ∞ g := abs_coord_le_lpNorm le_top g i
        exact add_nonneg (sub_nonneg.mpr h1) (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr h2))
      have hsum_le : ∑ i : Fin K, ((|d.ofLp i| * |g.ofLp i| - d.ofLp i * g.ofLp i) +
          |d.ofLp i| * (lpNorm ∞ g - |g.ofLp i|)) ≤ 0 := by
        have hrew : (∑ i : Fin K, ((|d.ofLp i| * |g.ofLp i| - d.ofLp i * g.ofLp i) +
            |d.ofLp i| * (lpNorm ∞ g - |g.ofLp i|))) =
            lpNorm 1 d * lpNorm ∞ g - ⟪d, g⟫ := by
          rw [lpNorm_one, Finset.sum_mul]
          have hinner : ⟪d, g⟫ = ∑ i : Fin K, d.ofLp i * g.ofLp i := by
            simp [PiLp.inner_apply, mul_comm]
          rw [hinner, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hrew, hd_inner]
        nlinarith [lpNorm_nonneg le_top g]
      have hall_zero : ∀ i : Fin K,
          (|d.ofLp i| * |g.ofLp i| - d.ofLp i * g.ofLp i) +
            |d.ofLp i| * (lpNorm ∞ g - |g.ofLp i|) = 0 := fun i ↦
        le_antisymm ((Finset.single_le_sum (fun b _ ↦ hgap_nn b) (mem_univ i)).trans hsum_le)
          (hgap_nn i)
      have hprod_nn : ∀ i : Fin K, 0 ≤ d.ofLp i * g.ofLp i := fun i ↦ by
        have h1 : |d.ofLp i| * |g.ofLp i| - d.ofLp i * g.ofLp i = 0 := by
          have h2 : 0 ≤ |d.ofLp i| * (lpNorm ∞ g - |g.ofLp i|) :=
            mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (abs_coord_le_lpNorm le_top g i))
          have h3 : 0 ≤ |d.ofLp i| * |g.ofLp i| - d.ofLp i * g.ofLp i :=
            sub_nonneg.mpr ((le_abs_self _).trans (le_of_eq (abs_mul _ _)))
          linarith [hall_zero i]
        linarith [mul_nonneg (abs_nonneg (d.ofLp i)) (abs_nonneg (g.ofLp i))]
      have hsupp : ∀ i : Fin K, |g.ofLp i| < lpNorm ∞ g → d.ofLp i = 0 := fun i hlt ↦ by
        have h2 : |d.ofLp i| * (lpNorm ∞ g - |g.ofLp i|) = 0 := by
          have h3 : 0 ≤ |d.ofLp i| * |g.ofLp i| - d.ofLp i * g.ofLp i :=
            sub_nonneg.mpr ((le_abs_self _).trans (le_of_eq (abs_mul _ _)))
          have h4 : 0 ≤ |d.ofLp i| * (lpNorm ∞ g - |g.ofLp i|) :=
            mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (abs_coord_le_lpNorm le_top g i))
          linarith [hall_zero i]
        exact abs_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (sub_pos.mpr hlt).ne')
      have hda₀_nonpos : d.ofLp a₀ ≤ 0 := by
        by_contra! hpos
        have := mul_neg_of_pos_of_neg hpos hga₀_neg
        linarith [hprod_nn a₀]
      have ha₀_inc : v.ofLp a₀ ≤ (v - η • d).ofLp a₀ := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hη hda₀_nonpos]
      intro j
      by_cases hjS : j ∈ S
      · exact Finset.le_sup' (fun a ↦ (v - η • d).ofLp a) hjS
      · have hrj_lt : r j < rStar :=
          lt_of_le_of_ne (Finset.le_sup' r (mem_univ j)) fun h ↦
            hjS (Finset.mem_filter.mpr ⟨mem_univ j, h⟩)
        have hvj_le : (v - η • d).ofLp j ≤ v.ofLp a₀ := by
          rcases le_or_gt 0 (r j - Rbar) with hpos | hneg
          · have hj_strict : |g.ofLp j| < lpNorm ∞ g := by
              have hlt_a₀ : |g.ofLp j| < |g.ofLp a₀| := by
                have hga₀_abs : |g.ofLp a₀| =
                    (univ : Finset (Fin K)).softmax v.ofLp a₀ * (rStar - Rbar) := by
                  rw [abs_of_neg hga₀_neg, hg_coord a₀, hra₀, neg_neg]
                rw [hg_coord j, abs_neg,
                  abs_of_nonneg (mul_nonneg (Finset.softmax_nonneg _ _ j) hpos), hga₀_abs]
                have hgj_eq : (univ : Finset (Fin K)).softmax v.ofLp j * (r j - Rbar) <
                    (univ : Finset (Fin K)).softmax v.ofLp a₀ * (rStar - Rbar) := by
                  calc (univ : Finset (Fin K)).softmax v.ofLp j * (r j - Rbar)
                      < (univ : Finset (Fin K)).softmax v.ofLp j * (rStar - Rbar) :=
                        mul_lt_mul_of_pos_left (sub_lt_sub_right hrj_lt Rbar)
                          (Finset.softmax_pos univ_nonempty v.ofLp j)
                    _ ≤ (univ : Finset (Fin K)).softmax v.ofLp a₀ * (rStar - Rbar) :=
                        mul_le_mul_of_nonneg_right (hπ_le_a₀ j)
                          (show 0 ≤ rStar - Rbar from (banditLoss_def r v) ▸ hloss_pos.le)
                linarith
              exact hlt_a₀.trans_le (abs_coord_le_lpNorm le_top g a₀)
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsupp j hj_strict, mul_zero,
              sub_zero]
            exact hv_le_a₀ j
          · have hgj_pos : 0 < g.ofLp j := by
              rw [hg_coord j]
              exact neg_pos.mpr (mul_neg_of_pos_of_neg
                (Finset.softmax_pos univ_nonempty v.ofLp j) hneg)
            have hdj_nn : 0 ≤ d.ofLp j := by
              by_contra! hdneg
              linarith [mul_neg_of_neg_of_pos hdneg hgj_pos, hprod_nn j]
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            nlinarith [mul_nonneg hη hdj_nn, hv_le_a₀ j]
        exact hvj_le.trans (ha₀_inc.trans (Finset.le_sup' (fun a ↦ (v - η • d).ofLp a) ha₀_mem))

/-- Convergence of Normalized Steepest Descent on the multi-armed bandit softmax policy gradient
objective (`cor:bandits`, `Sections/SD.tex:59-62`, `Appendix/SD-Proofs.tex:95-102`) for
`(p, q) ∈ {(2, 2), (∞, 1), (1, ∞)}`, proved directly via the optimal-arm logit-dominance
invariant. -/
theorem nsd_bandits_convergence {K : ℕ} [NeZero K] {p q : ℝ≥0∞}
    (hpq : (p = 2 ∧ q = 2) ∨ (p = ∞ ∧ q = 1) ∨ (p = 1 ∧ q = ∞))
    (r : Fin K → ℝ) (θ₁ : EuclideanSpace ℝ (Fin K))
    (hunif : ∀ a : Fin K, (univ : Finset (Fin K)).softmax θ₁.ofLp a = (K : ℝ)⁻¹)
    {aStar : Fin K} (haStar : r aStar = (univ : Finset (Fin K)).sup' univ_nonempty r) :
    ∃ η > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      ∀ ε > 0, ∃ T : ℕ, (T : ℝ) ≤ C₁ * Real.log (max 1 (banditLoss r θ₁ / ε)) + C₂ ∧
        ∀ θ : ℕ → EuclideanSpace ℝ (Fin K), θ 1 = θ₁ →
          IsNSDTrajectory p (banditLoss r) (fun _ ↦ η) θ →
            ∀ t : ℕ, T ≤ t →
              r aStar -
                ∑ a : Fin K, (univ : Finset (Fin K)).softmax (θ (t + 1)).ofLp a * r a ≤ ε := by
  let S := univ.filter fun a : Fin K ↦ r a = (univ : Finset (Fin K)).sup' univ_nonempty r
  have hS : S.Nonempty := bandit_optSet_nonempty r
  have hθ₁_const : ∀ j a : Fin K, θ₁.ofLp j = θ₁.ofLp a := fun j a ↦ by
    have hj := hunif j
    have ha := hunif a
    rw [Finset.softmax_apply] at hj ha
    have hZ : 0 < ∑ b : Fin K, Real.exp (θ₁.ofLp b) := Finset.sum_exp_pos univ_nonempty θ₁.ofLp
    have hexp : Real.exp (θ₁.ofLp j) = Real.exp (θ₁.ofLp a) :=
      (div_eq_div_iff hZ.ne' hZ.ne').mp (hj.trans ha.symm) |> fun h ↦
        mul_right_cancel₀ hZ.ne' h
    exact Real.exp_injective hexp
  have hinv₁ : ∀ j : Fin K, θ₁.ofLp j ≤ S.sup' hS fun a ↦ θ₁.ofLp a := fun j ↦ by
    obtain ⟨a₀, ha₀⟩ := hS
    exact (hθ₁_const j a₀).le.trans (Finset.le_sup' (fun a ↦ θ₁.ofLp a) ha₀)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  let H₁ : ℝ := if p = 2 then 24 else 6
  have hH₁_pos : 0 < H₁ := by dsimp [H₁]; split_ifs <;> norm_num
  have hnus : IsNUS p q 0 H₁ (banditLoss r) := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [H₁] using banditLoss_isNUS_l2 r
    · have hne : (∞ : ℝ≥0∞) ≠ 2 := by simp
      simpa [H₁, hne] using banditLoss_isNUS_top_one r
    · have hne : (1 : ℝ≥0∞) ≠ 2 := by simp
      simpa [H₁, hne] using banditLoss_isNUS_one_top r
  have hq1 : 1 ≤ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  let A : ℝ := (K : ℝ)⁻¹
  have hA_pos : 0 < A := inv_pos.mpr hK_pos
  let ηBar : ℝ := 1 / Real.sqrt H₁
  have hηBar_pos : 0 < ηBar := by positivity
  let η : ℝ := min ηBar (A / (2 * H₁))
  have hη_pos : 0 < η := lt_min hηBar_pos (by positivity)
  have hη_step : Real.sqrt H₁ * η ≤ 1 := by
    have hsqrt_pos : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁_pos
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hsqrt_pos.le).trans_eq
      (mul_one_div_cancel hsqrt_pos.ne')
  let C₁ : ℝ := 2 * max (1 / ηBar) (2 * H₁ / A) / A
  refine ⟨η, hη_pos, C₁, by positivity, 1, zero_le_one, fun ε hε ↦ ?_⟩
  let T : ℕ := if banditLoss r θ₁ ≤ ε then 0 else Nat.ceil (C₁ * Real.log (banditLoss r θ₁ / ε))
  refine ⟨T, ?_, fun θ hθ1 htraj t htT ↦ ?_⟩
  · dsimp [T]; split_ifs with hle
    · simp only [Nat.cast_zero]
      exact add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left 1 _))) zero_le_one
    · push Not at hle
      have hmax : max 1 (banditLoss r θ₁ / ε) = banditLoss r θ₁ / ε :=
        max_eq_right ((one_lt_div hε).mpr hle).le
      rw [hmax]
      exact (Nat.ceil_lt_add_one (mul_nonneg (by positivity)
        (Real.log_nonneg ((one_lt_div hε).mpr hle).le))).le
  · have htraj' := isNSDTrajectory_iff.mp htraj
    have hinv_all : ∀ m : ℕ, 1 ≤ m →
        ∀ j : Fin K, (θ m).ofLp j ≤ S.sup' hS fun a ↦ (θ m).ofLp a := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => rw [hθ1]; exact hinv₁
      | succ k hk ih => exact bandit_nsd_step_invariant hpq r hη_pos.le ih (htraj' k hk)
    have hgrad_lb : ∀ m : ℕ, 1 ≤ m → A * banditLoss r (θ m) ≤
        lpNorm q (gradient (banditLoss r) (θ m)) := fun m hm ↦ by
      obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := S.exists_mem_eq_sup' hS fun a ↦ (θ m).ofLp a
      have hra₀ : r a₀ = (univ : Finset (Fin K)).sup' univ_nonempty r :=
        (Finset.mem_filter.mp ha₀_mem).2
      have hπ_ge : A ≤ (univ : Finset (Fin K)).softmax (θ m).ofLp a₀ := by
        have hZ_le : ∑ b : Fin K, Real.exp ((θ m).ofLp b) ≤
            (K : ℝ) * Real.exp ((θ m).ofLp a₀) := by
          calc ∑ b : Fin K, Real.exp ((θ m).ofLp b)
              ≤ ∑ _b : Fin K, Real.exp ((θ m).ofLp a₀) := Finset.sum_le_sum fun b _ ↦
                Real.exp_le_exp.mpr ((hinv_all m hm b).trans_eq ha₀_max)
            _ = (K : ℝ) * Real.exp ((θ m).ofLp a₀) := by simp
        have hZ_pos : 0 < ∑ b : Fin K, Real.exp ((θ m).ofLp b) :=
          Finset.sum_exp_pos univ_nonempty (θ m).ofLp
        rw [Finset.softmax_apply, le_div_iff₀ hZ_pos]
        calc A * ∑ b : Fin K, Real.exp ((θ m).ofLp b)
            ≤ A * ((K : ℝ) * Real.exp ((θ m).ofLp a₀)) := mul_le_mul_of_nonneg_left hZ_le hA_pos.le
          _ = Real.exp ((θ m).ofLp a₀) := by dsimp [A]; field_simp [hK_pos.ne']
      have hnl := (isNonUniformLojasiewicz_iff.mp
        (banditLoss_isNonUniformLojasiewicz r hq1 hra₀)).2.2 (θ m)
      rw [banditLoss_optVal_eq_zero r, sub_zero, Real.rpow_one] at hnl
      exact (mul_le_mul_of_nonneg_right hπ_ge ((banditLoss_isNonnegC2 r).nonneg (θ m))).trans hnl
    have hrec : ∀ m : ℕ, 1 ≤ m →
        banditLoss r (θ (m + 1)) ≤ banditLoss r (θ m) - η * A * banditLoss r (θ m) +
          η ^ 2 * H₁ * banditLoss r (θ m) := fun m hm ↦ by
      have hd := sd_descent (banditLoss_isNonnegC2 r) hnus hη_pos.le hη_step (htraj' m hm)
      have hg := mul_le_mul_of_nonneg_left (hgrad_lb m hm) hη_pos.le
      rw [zero_add] at hd
      linarith
    obtain ⟨hmono, hp1⟩ := sd_recurrence_phase1 hA_pos hH₁_pos hηBar_pos hε
      (fun m _ ↦ (banditLoss_isNonnegC2 r).nonneg (θ m)) hrec
    have hloss_eq : r aStar -
        ∑ a : Fin K, (univ : Finset (Fin K)).softmax (θ (t + 1)).ofLp a * r a =
        banditLoss r (θ (t + 1)) := by
      rw [banditLoss_def, haStar]
    rw [hloss_eq]
    have hT_hit : banditLoss r (θ (T + 1)) ≤ ε := by
      dsimp [T]; split_ifs with hle
      · simpa [hθ1] using hle
      · exact hp1 _ (by simpa [hθ1, C₁] using Nat.le_ceil (C₁ * Real.log (banditLoss r θ₁ / ε)))
    have hstep_mono : ∀ k m : ℕ, k ≤ m → banditLoss r (θ (m + 1)) ≤ banditLoss r (θ (k + 1)) := by
      intro k m hkm
      induction m, hkm using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (hmono (j + 1) (Nat.le_add_left 1 j)).trans ih
    exact (hstep_mono T t htT).trans hT_hit

end BanditsApplication

/-! ### 2. Separable Logistic Regression (`thm:nsd-logreg`) -/

section LogisticApplication

variable {n : ℕ} {ι : Type*} [Fintype ι]

private lemma binaryMargin_le_sqrt_H₁ [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (hsep : 0 < binaryMargin p x y) :
    let H₁ : ℝ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
    0 < H₁ ∧ binaryMargin p x y ≤ Real.sqrt H₁ := by
  intro H₁
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hH₁_nn : 0 ≤ H₁ :=
    (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ (lpNorm q (x i)) ^ 2) (mem_univ 0))
  have hS_ub : ∀ b ∈ ((fun u : EuclideanSpace ℝ ι ↦
      (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u⟫) ''
        {u | lpNorm p u ≤ 1}), b ≤ Real.sqrt H₁ := by
    rintro _ ⟨u, hu, rfl⟩
    refine (Finset.inf'_le _ (mem_univ (0 : Fin n))).trans ?_
    have hy0 : |y 0| = 1 := by rcases hy 0 with h | h <;> simp [h]
    calc y 0 * ⟪x 0, u⟫ ≤ |y 0 * ⟪x 0, u⟫| := le_abs_self _
      _ = |⟪u, x 0⟫| := by rw [abs_mul, hy0, one_mul, real_inner_comm]
      _ ≤ lpNorm p u * lpNorm q (x 0) := abs_inner_le_lpNorm_mul_lpNorm hpq u (x 0)
      _ ≤ 1 * lpNorm q (x 0) := mul_le_mul_of_nonneg_right hu (lpNorm_nonneg hq1 _)
      _ ≤ Real.sqrt H₁ := by
          rw [one_mul, ← Real.sqrt_sq (lpNorm_nonneg hq1 (x 0))]
          exact Real.sqrt_le_sqrt (Finset.le_sup' (fun i ↦ (lpNorm q (x i)) ^ 2) (mem_univ 0))
  have hS_ne : ((fun u : EuclideanSpace ℝ ι ↦
      (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u⟫) ''
        {u | lpNorm p u ≤ 1}).Nonempty :=
    ⟨_, ⟨0, by simp [lpNorm_zero p hp1], rfl⟩⟩
  have hle : binaryMargin p x y ≤ Real.sqrt H₁ := by
    rw [binaryMargin_def]; exact csSup_le hS_ne hS_ub
  have hsqrt_pos : 0 < Real.sqrt H₁ := hsep.trans_le hle
  have hH₁_pos : 0 < H₁ := by
    rcases eq_or_lt_of_le hH₁_nn with h0 | hpos
    · rw [← h0, Real.sqrt_zero] at hsqrt_pos; exact absurd hsqrt_pos (lt_irrefl 0)
    · exact hpos
  exact ⟨hH₁_pos, hle⟩

private lemma logisticLoss_descent_sigmoidAvg [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hη_step : Real.sqrt
      ((univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2) * η ≤ 1)
    {θ θ' : EuclideanSpace ℝ ι} (hstep : IsNSDStep p (logisticLoss x y) η θ θ') :
    let H₁ : ℝ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
    logisticLoss x y θ' ≤ logisticLoss x y θ - η * lpNorm q (gradient (logisticLoss x y) θ) +
      (Real.exp 1 / 2) * H₁ * logisticSigmoidAvg x y θ * η ^ 2 := by
  intro H₁
  obtain ⟨d, hd, rfl⟩ := isNSDStep_iff.mp hstep
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hd_norm : lpNorm p d ≤ 1 := (isNSDDirection_iff.mp hd).1
  have hdiff : θ - η • d - θ = -(η • d) := by abel
  have hnorm_diff : lpNorm p (θ - η • d - θ) ≤ η := by
    rw [hdiff, lpNorm_neg p hp1, lpNorm_smul hp1, abs_of_nonneg hη0]
    exact mul_le_of_le_one_right hη0 hd_norm
  have hf_c2 : ContDiff ℝ 2 (logisticLoss x y) := (logisticLoss_isNonnegC2 x y).contDiff
  let u := θ - η • d - θ
  let g : ℝ → ℝ := fun t ↦ logisticLoss x y (θ + t • u)
  have hg_c2 : ContDiff ℝ 2 g := hf_c2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg_diff : Differentiable ℝ g := hg_c2.differentiable (by decide)
  have hg'_diff : Differentiable ℝ (deriv g) := hg_c2.differentiable_deriv_two
  have hg''_cont : Continuous (deriv (deriv g)) :=
    (hg_c2.deriv' (n := 1)).continuous_deriv le_rfl
  have hgd1 : ∀ t : ℝ, HasDerivAt g ⟪gradient (logisticLoss x y) (θ + t • u), u⟫ t := fun t ↦ by
    have hdf := (hf_c2.differentiable (by decide) (θ + t • u)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ θ + s • u) u t := by
      have h := ((hasDerivAt_id' t).smul_const u).const_add θ; rwa [one_smul] at h
    rw [inner_gradient_left]; exact hdf.comp_hasDerivAt t hline
  have hgd2 : ∀ t : ℝ, deriv (deriv g) t = ⟪hessianCLM (logisticLoss x y) (θ + t • u) u, u⟫ :=
    fun t ↦ by
      have hd1 : deriv g = fun s : ℝ ↦ ⟪u, gradient (logisticLoss x y) (θ + s • u)⟫ := by
        ext s; rw [(hgd1 s).deriv, real_inner_comm]
      have hgrad_c1 : ContDiff ℝ 1 (gradient (logisticLoss x y)) := hf_c2.gradient_right (by decide)
      have hdgrad : HasFDerivAt (gradient (logisticLoss x y))
          (hessianCLM (logisticLoss x y) (θ + t • u)) (θ + t • u) := by
        rw [hessianCLM_def]; exact (hgrad_c1.differentiable one_ne_zero _).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ θ + s • u) u t := by
        have h := ((hasDerivAt_id' t).smul_const u).const_add θ; rwa [one_smul] at h
      have hinner_d : HasDerivAt (fun s : ℝ ↦ ⟪u, gradient (logisticLoss x y) (θ + s • u)⟫)
          ((innerSL ℝ u) (hessianCLM (logisticLoss x y) (θ + t • u) u)) t := by
        simpa [Function.comp_def] using
          (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t (hdgrad.comp_hasDerivAt t hline)
      rw [hd1, hinner_d.deriv, innerSL_apply_apply, real_inner_comm]
  let Φ : ℝ → ℝ := fun t ↦ g t + (1 - t) * deriv g t
  have hΦ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ ((1 - t) * deriv (deriv g) t) t :=
    fun t _ ↦ by
      have h1mt := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      convert (hg_diff t).hasDerivAt.add (h1mt.mul (hg'_diff t).hasDerivAt) using 1; ring
  have htaylor : ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv g) t =
      logisticLoss x y (θ - η • d) -
        (logisticLoss x y θ + ⟪gradient (logisticLoss x y) θ, u⟫) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
      (((continuous_const.sub continuous_id).mul hg''_cont).intervalIntegrable 0 1)]
    have hg1 : g 1 = logisticLoss x y (θ - η • d) := by
      dsimp [g, u]; simp only [one_smul, add_sub_cancel]
    have hg0 : g 0 = logisticLoss x y θ := by simp [g]
    have hg'0 : deriv g 0 = ⟪gradient (logisticLoss x y) θ, u⟫ := by simpa using (hgd1 0).deriv
    simp [Φ, hg1, hg0, hg'0]
  let M : ℝ := Real.exp 1 * H₁ * logisticSigmoidAvg x y θ * η ^ 2
  have hM_nn : 0 ≤ M := by
    have hH₁_nn : 0 ≤ H₁ :=
      (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ (lpNorm q (x i)) ^ 2) (mem_univ 0))
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg 1) hH₁_nn)
      (logisticSigmoidAvg_nonneg x y θ)) (sq_nonneg η)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * deriv (deriv g) t ≤ M * (1 - t) := fun t ht ↦ by
    have hdd : deriv (deriv g) t ≤ M := by
      rw [hgd2 t, real_inner_comm]
      have hinner_hess : ⟪u, hessianCLM (logisticLoss x y) (θ + t • u) u⟫ ≤
          hessianOpNorm p q (logisticLoss x y) (θ + t • u) * (lpNorm p u) ^ 2 := by
        calc ⟪u, hessianCLM (logisticLoss x y) (θ + t • u) u⟫
            ≤ lpNorm p u * lpNorm q (hessianCLM (logisticLoss x y) (θ + t • u) u) :=
              inner_le_lpNorm_mul_lpNorm hpq u _
          _ ≤ lpNorm p u * (hessianOpNorm p q (logisticLoss x y) (θ + t • u) * lpNorm p u) :=
              mul_le_mul_of_nonneg_left
                (by rw [hessianOpNorm_def]; exact lpNorm_apply_le_clmLpOpNorm hp1 hq1 _ _)
                (lpNorm_nonneg hp1 u)
          _ = hessianOpNorm p q (logisticLoss x y) (θ + t • u) * (lpNorm p u) ^ 2 := by ring
      have hsig : logisticSigmoidAvg x y (θ + t • u) ≤
          Real.exp 1 * logisticSigmoidAvg x y θ := by
        have hstep1 := logisticSigmoidAvg_le_exp_mul hpq x y hy θ (θ + t • u)
        have hdist : Real.sqrt H₁ * lpNorm p ((θ + t • u) - θ) ≤ 1 := by
          rw [add_sub_cancel_left, lpNorm_smul hp1, abs_of_nonneg ht.1]
          calc Real.sqrt H₁ * (t * lpNorm p u) = t * (Real.sqrt H₁ * lpNorm p u) := by ring
            _ ≤ 1 * (Real.sqrt H₁ * η) :=
                mul_le_mul ht.2 (mul_le_mul_of_nonneg_left hnorm_diff (Real.sqrt_nonneg H₁))
                  (mul_nonneg (Real.sqrt_nonneg H₁) (lpNorm_nonneg hp1 u)) zero_le_one
            _ ≤ 1 := by linarith
        exact hstep1.trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdist)
            (logisticSigmoidAvg_nonneg x y θ))
      have hH₁_nn : 0 ≤ H₁ :=
        (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ (lpNorm q (x i)) ^ 2) (mem_univ 0))
      calc ⟪u, hessianCLM (logisticLoss x y) (θ + t • u) u⟫
          ≤ hessianOpNorm p q (logisticLoss x y) (θ + t • u) * (lpNorm p u) ^ 2 := hinner_hess
        _ ≤ (H₁ * logisticSigmoidAvg x y (θ + t • u)) * (lpNorm p u) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (logisticLoss_hessianOpNorm_le_sigmoidAvg hpq x y hy (θ + t • u)) (sq_nonneg _)
        _ ≤ (H₁ * (Real.exp 1 * logisticSigmoidAvg x y θ)) * η ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsig hH₁_nn)
              (pow_le_pow_left₀ (lpNorm_nonneg hp1 u) hnorm_diff 2) (sq_nonneg _)
              (mul_nonneg hH₁_nn (mul_nonneg (Real.exp_nonneg 1) (logisticSigmoidAvg_nonneg x y θ)))
        _ = M := by dsimp [M]; ring
    calc (1 - t) * deriv (deriv g) t ≤ (1 - t) * M :=
          mul_le_mul_of_nonneg_left hdd (sub_nonneg.mpr ht.2)
      _ = M * (1 - t) := mul_comm _ _
  have hint_lin : ∫ t in (0 : ℝ)..1, M * (1 - t) = M / 2 := by
    let E : ℝ → ℝ := fun s ↦ -(M * (1 - s) ^ 2 / 2)
    have hE_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt E (M * (1 - t)) t := fun t _ ↦ by
      have h1mt : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      convert ((h1mt.pow 2).const_mul M |>.div_const 2).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hE_deriv
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1)]
    dsimp [E]; ring
  have hrem_le : logisticLoss x y (θ - η • d) -
      (logisticLoss x y θ + ⟪gradient (logisticLoss x y) θ, u⟫) ≤ M / 2 := by
    rw [← htaylor]
    calc ∫ t in (0 : ℝ)..1, (1 - t) * deriv (deriv g) t
        ≤ ∫ t in (0 : ℝ)..1, M * (1 - t) :=
          intervalIntegral.integral_mono_on zero_le_one
            (((continuous_const.sub continuous_id).mul hg''_cont).intervalIntegrable 0 1)
            ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
            hpt
      _ = M / 2 := hint_lin
  have hinner_u : ⟪gradient (logisticLoss x y) θ, u⟫ =
      -(η * lpNorm q (gradient (logisticLoss x y) θ)) := by
    rw [show u = -(η • d) from hdiff, inner_neg_right, inner_smul_right, real_inner_comm,
      hd.inner_eq_lpNorm hpq]
  have hM2_eq : M / 2 = (Real.exp 1 / 2) * H₁ * logisticSigmoidAvg x y θ * η ^ 2 := by
    dsimp [M]; ring
  linarith

/-- Linear convergence of constant-step-size Normalized Steepest Descent on separable logistic
regression (`thm:nsd-logreg`, `Sections/SD.tex:68-71`) using the constant step size
`η = γ_p / (e H₁)`. -/
theorem nsd_logreg_convergence [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (hsep : 0 < binaryMargin p x y) :
    let H₁ : ℝ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
    let γ : ℝ := binaryMargin p x y
    ∃ η > 0, ∃ C > 0,
      ∀ ε > 0, ∃ T : ℕ,
        (T : ℝ) ≤ C * (H₁ / γ ^ 2) *
          ((n : ℝ) ^ 2 + max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε)))) + 2 ∧
        ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = 0 →
          IsNSDTrajectory p (logisticLoss x y) (fun _ ↦ η) θ →
            ∀ t : ℕ, T ≤ t → logisticLoss x y (θ (t + 1)) ≤ ε := by
  intro H₁ γ
  obtain ⟨hH₁_pos, hγ_le⟩ := binaryMargin_le_sqrt_H₁ hpq x y hy hsep
  let η : ℝ := γ / (Real.exp 1 * H₁)
  have hη_pos : 0 < η := div_pos hsep (mul_pos (Real.exp_pos 1) hH₁_pos)
  have hη_step : Real.sqrt H₁ * η ≤ 1 := by
    have hsqrt_pos : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁_pos
    have h1_le_exp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc Real.sqrt H₁ * η = γ / (Real.exp 1 * Real.sqrt H₁) := by
          dsimp [η]
          have hsq : Real.sqrt H₁ ^ 2 = H₁ := Real.sq_sqrt hH₁_pos.le
          field_simp [hH₁_pos.ne', hsqrt_pos.ne']
          rw [hsq, mul_div_cancel_left₀ _ hH₁_pos.ne']
      _ ≤ Real.sqrt H₁ / (1 * Real.sqrt H₁) :=
          div_le_div₀ (Real.sqrt_nonneg H₁) hγ_le (by positivity)
            (mul_le_mul_of_nonneg_right h1_le_exp hsqrt_pos.le)
      _ = 1 := by field_simp [hsqrt_pos.ne']
  have hstep_grad : ∀ {u v : EuclideanSpace ℝ ι},
      IsNSDStep p (logisticLoss x y) η u v →
      logisticLoss x y v ≤
        logisticLoss x y u - (η / 2) * lpNorm q (gradient (logisticLoss x y) u) :=
    fun {u v} hst ↦ by
      have hd := logisticLoss_descent_sigmoidAvg hpq x y hy hη_pos.le hη_step hst
      have hquad_sig : (Real.exp 1 / 2) * H₁ * logisticSigmoidAvg x y u * η ^ 2 =
          (η / 2) * (γ * logisticSigmoidAvg x y u) := by
        dsimp [η]; field_simp [hH₁_pos.ne', (Real.exp_pos 1).ne']
      have hgrad_sig := mul_le_mul_of_nonneg_left
        (logisticLoss_sigmoidAvg_le_grad_lpNorm hpq x y u) (half_pos hη_pos).le
      linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
  let Δ : ℝ := η * γ / (6 * n)
  have hΔ_pos : 0 < Δ := by positivity
  let T₁ : ℕ := Nat.ceil (Real.log 2 / Δ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log zero_lt_two hexp_ge2
    simpa using this
  have hT₁_le : (T₁ : ℝ) ≤ 18 * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 + 1 := by
    have hnn : 0 ≤ Real.log 2 / Δ := div_nonneg hlog2_pos.le hΔ_pos.le
    have hceil := (Nat.ceil_lt_add_one hnn).le
    have hdiv_le : Real.log 2 / Δ ≤ 18 * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 := by
      have hΔ_eq : Real.log 2 / Δ = 6 * Real.exp 1 * Real.log 2 * (H₁ / γ ^ 2) * (n : ℝ) := by
        dsimp [Δ, η]; field_simp [hsep.ne', hH₁_pos.ne', hn_pos.ne', (Real.exp_pos 1).ne']
      rw [hΔ_eq]
      have hexp_le3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have hc_le : 6 * Real.exp 1 * Real.log 2 ≤ 18 := by
        calc 6 * Real.exp 1 * Real.log 2 ≤ 6 * 3 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le3 (by norm_num)) hlog2_le1
                hlog2_pos.le (by norm_num)
          _ = 18 := by norm_num
      have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc 6 * Real.exp 1 * Real.log 2 * (H₁ / γ ^ 2) * (n : ℝ)
          ≤ 18 * (H₁ / γ ^ 2) * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_right hc_le (by positivity : 0 ≤ (H₁ / γ ^ 2) * (n : ℝ))
            linarith
        _ ≤ 18 * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hn_sq (by positivity)
    linarith
  refine ⟨η, hη_pos, 18, by norm_num, fun ε hε ↦ ?_⟩
  let A₂ : ℝ := η * γ / 4
  have hA₂_pos : 0 < A₂ := by positivity
  let T₂ : ℕ := if Real.log 2 / n ≤ ε then 0 else
    Nat.ceil ((1 / A₂) * Real.log ((Real.log 2 / n) / ε))
  refine ⟨T₁ + T₂, ?_, fun θ hθ1 htraj t htT ↦ ?_⟩
  · push_cast
    have hT₂_le : (T₂ : ℝ) ≤
        18 * (H₁ / γ ^ 2) * max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) + 1 := by
      dsimp [T₂]; split_ifs with hle
      · have hmax : 0 ≤ max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) := le_max_left 0 _
        simp only [Nat.cast_zero]; positivity
      · push Not at hle
        have hdiv_pos : 1 < Real.log 2 / ((n : ℝ) * ε) := by
          rw [one_lt_div (mul_pos hn_pos hε)]
          rwa [lt_div_iff₀ hn_pos, mul_comm] at hle
        have hlog_pos : 0 < Real.log (Real.log 2 / ((n : ℝ) * ε)) := Real.log_pos hdiv_pos
        have hratio_eq : (Real.log 2 / n) / ε = Real.log 2 / ((n : ℝ) * ε) := by
          field_simp [hn_pos.ne', hε.ne']
        rw [hratio_eq]
        have hceil := (Nat.ceil_lt_add_one
          (mul_nonneg (one_div_nonneg.mpr hA₂_pos.le) hlog_pos.le)).le
        have hinv_le : 1 / A₂ ≤ 18 * (H₁ / γ ^ 2) := by
          have heq : 1 / A₂ = 4 * Real.exp 1 * (H₁ / γ ^ 2) := by
            dsimp [A₂, η]; field_simp [hsep.ne', hH₁_pos.ne', (Real.exp_pos 1).ne']
          rw [heq]
          have h12 : 4 * Real.exp 1 ≤ 18 := by linarith [Real.exp_one_lt_three]
          exact mul_le_mul_of_nonneg_right h12 (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hinv_le hlog_pos.le
        have hmax_eq : max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) =
            Real.log (Real.log 2 / ((n : ℝ) * ε)) := max_eq_right hlog_pos.le
        rw [hmax_eq]; linarith
    have hsum_eq : 18 * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 +
        18 * (H₁ / γ ^ 2) * max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) =
        18 * (H₁ / γ ^ 2) * ((n : ℝ) ^ 2 + max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε)))) := by
      ring
    linarith
  · have htraj' := isNSDTrajectory_iff.mp htraj
    have hmono : ∀ m : ℕ, 1 ≤ m → logisticLoss x y (θ (m + 1)) ≤ logisticLoss x y (θ m) := by
      intro m hm
      have hst := hstep_grad (htraj' m hm)
      have hgnn :=
        lpNorm_nonneg (ENNReal.HolderConjugate.one_le q p) (gradient (logisticLoss x y) (θ m))
      nlinarith [hη_pos]
    have hstep_mono : ∀ k m : ℕ, k ≤ m →
        logisticLoss x y (θ (m + 1)) ≤ logisticLoss x y (θ (k + 1)) := fun k m hkm ↦ by
      induction m, hkm using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (hmono (j + 1) (Nat.le_add_left 1 j)).trans ih
    have hf_0 : logisticLoss x y (θ 1) = Real.log 2 := by
      rw [hθ1, logisticLoss_def]
      simp only [inner_zero_right, mul_zero, neg_zero, Real.exp_zero, one_add_one_eq_two,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hn_pos.ne' (Real.log 2)
    have hT₁_hit : logisticLoss x y (θ (T₁ + 1)) ≤ Real.log 2 / n := by
      by_contra! hgt
      have hgt_all : ∀ k : ℕ, k ≤ T₁ → Real.log 2 / n < logisticLoss x y (θ (k + 1)) := by
        intro k hk
        exact hgt.trans_le (hstep_mono k T₁ hk)
      have hlin : ∀ m : ℕ, m ≤ T₁ → logisticLoss x y (θ (m + 1)) ≤ Real.log 2 - (m : ℝ) * Δ := by
        intro m hm
        induction m with
        | zero => simpa using hf_0.le
        | succ k ih =>
          have hlg := logisticLoss_grad_lower_large hpq x y hsep (hgt_all k (Nat.le_of_succ_le hm))
          have hst := hstep_grad (htraj' (k + 1) (Nat.le_add_left 1 k))
          change logisticLoss x y (θ (k + 2)) ≤
            logisticLoss x y (θ (k + 1)) -
              η / 2 * lpNorm q (gradient (logisticLoss x y) (θ (k + 1))) at hst
          have hdec : logisticLoss x y (θ (k + 2)) ≤ logisticLoss x y (θ (k + 1)) - Δ := by
            have hmul := mul_le_mul_of_nonneg_left hlg (half_pos hη_pos).le
            change η / 2 * (γ / (3 * n)) ≤
              η / 2 * lpNorm q (gradient (logisticLoss x y) (θ (k + 1))) at hmul
            have hΔ_eq : Δ = η / 2 * (γ / (3 * n)) := by dsimp [Δ]; ring
            linarith
          have ih' := ih (Nat.le_of_succ_le hm)
          push_cast; linarith
      have hT₁_ge : Real.log 2 / Δ ≤ (T₁ : ℝ) := Nat.le_ceil _
      have hT₁_Δ : Real.log 2 ≤ (T₁ : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp hT₁_ge
      have hnonpos : logisticLoss x y (θ (T₁ + 1)) ≤ 0 := by linarith [hlin T₁ le_rfl]
      linarith [div_pos hlog2_pos hn_pos, hgt]
    have hafter_T₁ : ∀ m : ℕ, T₁ ≤ m → logisticLoss x y (θ (m + 1)) ≤ Real.log 2 / n :=
      fun m hm ↦ (hstep_mono T₁ m hm).trans hT₁_hit
    dsimp [T₂] at htT; split_ifs at htT with hle
    · exact (hafter_T₁ t htT).trans hle
    · push Not at hle
      have hA₂_lt1 : A₂ < 1 := by
        have hγ_sq : γ ^ 2 ≤ H₁ := by
          have := pow_le_pow_left₀ hsep.le hγ_le 2
          rwa [Real.sq_sqrt hH₁_pos.le] at this
        have h1 : A₂ ≤ 1 / (4 * Real.exp 1) := by
          dsimp [A₂, η]
          calc γ / (Real.exp 1 * H₁) * γ / 4 = γ ^ 2 / (4 * Real.exp 1 * H₁) := by ring
            _ ≤ H₁ / (4 * Real.exp 1 * H₁) := div_le_div_of_nonneg_right hγ_sq (by positivity)
            _ = (H₁ / H₁) / (4 * Real.exp 1) := by ring
            _ = 1 / (4 * Real.exp 1) := by rw [div_self hH₁_pos.ne']
        have h2 : (4 : ℝ) * Real.exp 1 ≥ 8 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 : (1 : ℝ) / (4 * Real.exp 1) ≤ 1 / 8 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
        linarith
      have hfac_nn : 0 ≤ 1 - A₂ := by linarith
      have hdecay : ∀ m : ℕ,
          logisticLoss x y (θ (T₁ + m + 1)) ≤
            (1 - A₂) ^ m * logisticLoss x y (θ (T₁ + 1)) := fun m ↦ by
        induction m with
        | zero => simp
        | succ k ih =>
          have hsmall := hafter_T₁ (T₁ + k) (Nat.le_add_right T₁ k)
          have hlg := logisticLoss_grad_lower_small hpq x y hsep hsmall
          rw [logisticLoss_optVal_eq_zero (ENNReal.HolderConjugate.one_le p q) x y hsep, sub_zero]
            at hlg
          have hst := hstep_grad (htraj' (T₁ + k + 1) (by omega))
          have h1 : logisticLoss x y (θ (T₁ + (k + 1) + 1)) ≤
              (1 - A₂) * logisticLoss x y (θ (T₁ + k + 1)) := by
            have hmul := mul_le_mul_of_nonneg_left hlg (half_pos hη_pos).le
            have heq : T₁ + (k + 1) + 1 = T₁ + k + 1 + 1 := by omega
            rw [heq]; dsimp [A₂]; linarith
          calc logisticLoss x y (θ (T₁ + (k + 1) + 1))
              ≤ (1 - A₂) * logisticLoss x y (θ (T₁ + k + 1)) := h1
            _ ≤ (1 - A₂) * ((1 - A₂) ^ k * logisticLoss x y (θ (T₁ + 1))) :=
                mul_le_mul_of_nonneg_left ih hfac_nn
            _ = (1 - A₂) ^ (k + 1) * logisticLoss x y (θ (T₁ + 1)) := by rw [pow_succ']; ring
      let K₂ := Nat.ceil ((1 / A₂) * Real.log ((Real.log 2 / n) / ε))
      have hK₂_le : K₂ ≤ t - T₁ := Nat.le_sub_of_add_le' htT
      have hexp_le : (1 - A₂) ^ K₂ ≤ Real.exp (-(K₂ : ℝ) * A₂) := by
        calc (1 - A₂) ^ K₂ ≤ (Real.exp (-A₂)) ^ K₂ :=
              pow_le_pow_left₀ hfac_nn (by linarith [Real.add_one_le_exp (-A₂)]) K₂
          _ = Real.exp (-(K₂ : ℝ) * A₂) := by rw [← Real.exp_nat_mul]; ring_nf
      have hK₂_ge : Real.log ((Real.log 2 / n) / ε) ≤ (K₂ : ℝ) * A₂ := by
        have h1 : (1 / A₂) * Real.log ((Real.log 2 / n) / ε) ≤ (K₂ : ℝ) := Nat.le_ceil _
        calc Real.log ((Real.log 2 / n) / ε) =
              A₂ * ((1 / A₂) * Real.log ((Real.log 2 / n) / ε)) := by field_simp [hA₂_pos.ne']
          _ ≤ A₂ * (K₂ : ℝ) := mul_le_mul_of_nonneg_left h1 hA₂_pos.le
          _ = (K₂ : ℝ) * A₂ := mul_comm _ _
      have hK₂_hit : logisticLoss x y (θ (T₁ + K₂ + 1)) ≤ ε := by
        calc logisticLoss x y (θ (T₁ + K₂ + 1))
            ≤ (1 - A₂) ^ K₂ * logisticLoss x y (θ (T₁ + 1)) := hdecay K₂
          _ ≤ Real.exp (-(K₂ : ℝ) * A₂) * (Real.log 2 / n) :=
              mul_le_mul hexp_le hT₁_hit ((logisticLoss_isNonnegC2 x y).nonneg _)
                (Real.exp_nonneg _)
          _ ≤ Real.exp (-Real.log ((Real.log 2 / n) / ε)) * (Real.log 2 / n) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
          _ = ((Real.log 2 / n) / ε)⁻¹ * (Real.log 2 / n) := by
              rw [Real.exp_neg, Real.exp_log (div_pos (div_pos hlog2_pos hn_pos) hε)]
          _ = ε := by field_simp [hlog2_pos.ne', hn_pos.ne', hε.ne']
      have hidx : T₁ + K₂ ≤ t := by omega
      exact (hstep_mono (T₁ + K₂) t hidx).trans hK₂_hit

/-- Two-phase variant of `thm:nsd-logreg` following the Appendix D step-size choices
(`Appendix/SD-Proofs.tex:125-156`), using Phase 1 step size `η₁ = O(γ_p / (H₁ n))` until
`f(θ_{T₁+1}) ≤ ln 2 / n` and Phase 2 step size `η₂ = O(γ_p / H₁)` thereafter via `sd_descent`. -/
theorem nsd_logreg_convergence_two_phase [NeZero n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (hy : ∀ i : Fin n, y i = 1 ∨ y i = -1) (hsep : 0 < binaryMargin p x y) :
    let H₁ : ℝ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
    let γ : ℝ := binaryMargin p x y
    ∃ η₁ η₂ : ℝ, 0 < η₁ ∧ 0 < η₂ ∧ ∃ C > 0,
      ∀ ε > 0, ∃ T₁ T₂ : ℕ,
        ((T₁ : ℝ) + T₂) ≤ C * (H₁ / γ ^ 2) *
          ((n : ℝ) ^ 2 + max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε)))) + 2 ∧
        ∀ θ : ℕ → EuclideanSpace ℝ ι, θ 1 = 0 →
          (∀ t : ℕ, 1 ≤ t → t ≤ T₁ →
            IsNSDStep p (logisticLoss x y) η₁ (θ t) (θ (t + 1))) →
          (∀ t : ℕ, T₁ < t →
            IsNSDStep p (logisticLoss x y) η₂ (θ t) (θ (t + 1))) →
          ∀ t : ℕ, T₁ + T₂ ≤ t → logisticLoss x y (θ (t + 1)) ≤ ε := by
  intro H₁ γ
  obtain ⟨hH₁_pos, hγ_le⟩ := binaryMargin_le_sqrt_H₁ hpq x y hy hsep
  change 0 < H₁ at hH₁_pos
  change γ ≤ Real.sqrt H₁ at hγ_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa using Real.log_le_log zero_lt_two hexp_ge2
  let η₁ : ℝ := γ / (6 * H₁ * n * Real.log 2)
  let η₂ : ℝ := γ / (4 * H₁)
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₂_pos : 0 < η₂ := by positivity
  have hsqrt_pos : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁_pos
  have hγ_sq : γ ^ 2 ≤ H₁ := by
    have := pow_le_pow_left₀ hsep.le hγ_le 2; rwa [Real.sq_sqrt hH₁_pos.le] at this
  have hη₁_step : Real.sqrt H₁ * η₁ ≤ 1 := by
    have h6 : 1 ≤ 6 * n * Real.log 2 := by
      have h12 : 1 ≤ 2 * Real.log 2 := by
        have hhalf := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hexp1 : Real.exp 1 ≤ Real.exp (Real.log 2 + Real.log 2) := by
          rw [(by norm_num : (1 : ℝ) = 1 / 2 + 1 / 2), Real.exp_add, Real.exp_add,
            Real.exp_log two_pos]
          nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]
        linarith [Real.exp_le_exp.mp hexp1]
      nlinarith
    calc Real.sqrt H₁ * η₁ = γ / (6 * Real.sqrt H₁ * n * Real.log 2) := by
          dsimp [η₁]
          have hsq : Real.sqrt H₁ ^ 2 = H₁ := Real.sq_sqrt hH₁_pos.le
          field_simp [hH₁_pos.ne', hsqrt_pos.ne', hn_pos.ne', hlog2_pos.ne']
          rw [hsq]; ring
      _ ≤ Real.sqrt H₁ / (Real.sqrt H₁ * 1) := by
          refine div_le_div₀ (Real.sqrt_nonneg H₁) hγ_le (by positivity) ?_
          calc Real.sqrt H₁ * 1 ≤ Real.sqrt H₁ * (6 * n * Real.log 2) :=
                mul_le_mul_of_nonneg_left h6 hsqrt_pos.le
            _ = 6 * Real.sqrt H₁ * n * Real.log 2 := by ring
      _ = 1 := by field_simp [hsqrt_pos.ne']
  have hη₂_step : Real.sqrt H₁ * η₂ ≤ 1 := by
    calc Real.sqrt H₁ * η₂ = γ / (4 * Real.sqrt H₁) := by
          dsimp [η₂]
          have hsq : Real.sqrt H₁ ^ 2 = H₁ := Real.sq_sqrt hH₁_pos.le
          field_simp [hH₁_pos.ne', hsqrt_pos.ne']
          rw [hsq]; ring
      _ ≤ Real.sqrt H₁ / (4 * Real.sqrt H₁) := div_le_div_of_nonneg_right hγ_le (by positivity)
      _ ≤ 1 := by field_simp [hsqrt_pos.ne']; norm_num
  have hnus := logisticLoss_isNUS hpq x y hy
  have hfc2 := logisticLoss_isNonnegC2 x y
  let Δ₁ : ℝ := η₁ * γ / (6 * n)
  have hΔ₁_pos : 0 < Δ₁ := by positivity
  let T₁ : ℕ := Nat.ceil (Real.log 2 / Δ₁)
  have hT₁_le : (T₁ : ℝ) ≤ 36 * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 + 1 := by
    have hceil := (Nat.ceil_lt_add_one (div_nonneg hlog2_pos.le hΔ₁_pos.le)).le
    have hdiv : Real.log 2 / Δ₁ = 36 * (Real.log 2) ^ 2 * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 := by
      dsimp [Δ₁, η₁]; field_simp [hsep.ne', hH₁_pos.ne', hn_pos.ne', hlog2_pos.ne']; ring
    have hlog2_sq : (Real.log 2) ^ 2 ≤ 1 := by nlinarith
    have hbound : 36 * (Real.log 2) ^ 2 * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 ≤
        36 * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 := by
      have : 36 * (Real.log 2) ^ 2 ≤ 36 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right this (by positivity)) (sq_nonneg _)
    linarith
  refine ⟨η₁, η₂, hη₁_pos, hη₂_pos, 36, by norm_num, fun ε hε ↦ ?_⟩
  let A₂ : ℝ := η₂ * γ / 4
  have hA₂_pos : 0 < A₂ := by positivity
  let T₂ : ℕ := if Real.log 2 / n ≤ ε then 0 else
    Nat.ceil ((1 / A₂) * Real.log ((Real.log 2 / n) / ε))
  refine ⟨T₁, T₂, ?_, fun θ hθ1 htraj₁ htraj₂ t htT ↦ ?_⟩
  · have hT₂_le : (T₂ : ℝ) ≤
        36 * (H₁ / γ ^ 2) * max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) + 1 := by
      dsimp [T₂]; split_ifs with hle
      · have hmax : 0 ≤ max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) := le_max_left 0 _
        simp only [Nat.cast_zero]; positivity
      · push Not at hle
        have hdiv_pos : 1 < Real.log 2 / ((n : ℝ) * ε) := by
          rw [one_lt_div (mul_pos hn_pos hε)]
          rwa [lt_div_iff₀ hn_pos, mul_comm] at hle
        have hlog_pos : 0 < Real.log (Real.log 2 / ((n : ℝ) * ε)) := Real.log_pos hdiv_pos
        have hratio_eq : (Real.log 2 / n) / ε = Real.log 2 / ((n : ℝ) * ε) := by
          field_simp [hn_pos.ne', hε.ne']
        rw [hratio_eq]
        have hceil := (Nat.ceil_lt_add_one
          (mul_nonneg (one_div_nonneg.mpr hA₂_pos.le) hlog_pos.le)).le
        have hinv_eq : 1 / A₂ = 16 * (H₁ / γ ^ 2) := by
          dsimp [A₂, η₂]; field_simp [hsep.ne', hH₁_pos.ne']; ring
        have hmax_eq : max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) =
            Real.log (Real.log 2 / ((n : ℝ) * ε)) := max_eq_right hlog_pos.le
        have hinv_le : 1 / A₂ ≤ 36 * (H₁ / γ ^ 2) := by
          rw [hinv_eq]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hinv_le hlog_pos.le
        rw [hmax_eq]; linarith
    have hsum_eq : 36 * (H₁ / γ ^ 2) * (n : ℝ) ^ 2 +
        36 * (H₁ / γ ^ 2) * max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε))) =
        36 * (H₁ / γ ^ 2) * ((n : ℝ) ^ 2 + max 0 (Real.log (Real.log 2 / ((n : ℝ) * ε)))) := by
      ring
    linarith
  · have hf_1 : logisticLoss x y (θ 1) = Real.log 2 := by
      rw [hθ1, logisticLoss_def]
      simp only [inner_zero_right, mul_zero, neg_zero, Real.exp_zero, one_add_one_eq_two,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hn_pos.ne' (Real.log 2)
    have hphase1_step : ∀ m : ℕ, 1 ≤ m → m ≤ T₁ → Real.log 2 / n < logisticLoss x y (θ m) →
        logisticLoss x y (θ m) ≤ Real.log 2 →
        logisticLoss x y (θ (m + 1)) ≤ logisticLoss x y (θ m) - Δ₁ := by
      intro m hm hmT hlg hm_le
      have hdesc := sd_descent hfc2 hnus hη₁_pos.le hη₁_step (htraj₁ m hm hmT)
      rw [zero_add] at hdesc
      change logisticLoss x y (θ (m + 1)) ≤
        logisticLoss x y (θ m) - η₁ * lpNorm q (gradient (logisticLoss x y) (θ m)) +
          H₁ * logisticLoss x y (θ m) * η₁ ^ 2 at hdesc
      have hg := logisticLoss_grad_lower_large hpq x y hsep hlg
      change γ / (3 * n) ≤ lpNorm q (gradient (logisticLoss x y) (θ m)) at hg
      have hquad : H₁ * logisticLoss x y (θ m) * η₁ ^ 2 ≤ η₁ * (γ / (6 * n)) := by
        have h1 : H₁ * Real.log 2 * η₁ = γ / (6 * n) := by
          dsimp [η₁]; field_simp [hH₁_pos.ne', hn_pos.ne', hlog2_pos.ne']
        calc H₁ * logisticLoss x y (θ m) * η₁ ^ 2
            ≤ H₁ * Real.log 2 * η₁ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by positivity))
                (sq_nonneg η₁)
          _ = η₁ * (H₁ * Real.log 2 * η₁) := by ring
          _ = η₁ * (γ / (6 * n)) := by rw [h1]
      have hηg : η₁ * (γ / (3 * n)) ≤ η₁ * lpNorm q (gradient (logisticLoss x y) (θ m)) :=
        mul_le_mul_of_nonneg_left hg hη₁_pos.le
      have h21 : η₁ * (γ / (3 * n)) = 2 * (η₁ * (γ / (6 * n))) := by ring
      have h31 : Δ₁ = η₁ * (γ / (6 * n)) := by dsimp [Δ₁]; ring
      linarith
    have hT₁_hit : ∃ k ≤ T₁, logisticLoss x y (θ (k + 1)) ≤ Real.log 2 / n := by
      by_contra! hall
      have hlin : ∀ m : ℕ, m ≤ T₁ →
          logisticLoss x y (θ (m + 1)) ≤ Real.log 2 - (m : ℝ) * Δ₁ ∧
            logisticLoss x y (θ (m + 1)) ≤ Real.log 2 := fun m hm ↦ by
        induction m with
        | zero => simpa using hf_1.le
        | succ k ih =>
          obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hm)
          have hst := hphase1_step (k + 1) (Nat.le_add_left 1 k) hm
            (hall k (Nat.le_of_succ_le hm)) ih2
          have h1 : logisticLoss x y (θ (k + 1 + 1)) ≤ Real.log 2 - ((k : ℝ) + 1) * Δ₁ := by
            linarith
          have h2 : logisticLoss x y (θ (k + 1 + 1)) ≤ Real.log 2 := by
            linarith [hΔ₁_pos]
          push_cast; exact ⟨h1, h2⟩
      have hT₁_ge : Real.log 2 / Δ₁ ≤ (T₁ : ℝ) := Nat.le_ceil _
      have hT₁_Δ : Real.log 2 ≤ (T₁ : ℝ) * Δ₁ := (div_le_iff₀ hΔ₁_pos).mp hT₁_ge
      have h1 := (hlin T₁ le_rfl).1
      linarith only [h1, hT₁_Δ, hall T₁ le_rfl, div_pos hlog2_pos hn_pos]
    obtain ⟨k₀, hk₀_le, hk₀_hit⟩ := hT₁_hit
    have hafter_k₀_small : ∀ m : ℕ, k₀ ≤ m → logisticLoss x y (θ (m + 1)) ≤ Real.log 2 / n ∧
        (T₁ ≤ m → logisticLoss x y (θ (m + 2)) ≤ (1 - A₂) * logisticLoss x y (θ (m + 1))) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        refine ⟨hk₀_hit, fun hkT₁ ↦ ?_⟩
        have hk₀_eq : k₀ = T₁ := le_antisymm hk₀_le hkT₁
        have hdesc := sd_descent hfc2 hnus hη₂_pos.le hη₂_step (htraj₂ (k₀ + 1) (by omega))
        rw [zero_add] at hdesc
        change logisticLoss x y (θ (k₀ + 1 + 1)) ≤
          logisticLoss x y (θ (k₀ + 1)) - η₂ * lpNorm q (gradient (logisticLoss x y) (θ (k₀ + 1))) +
            H₁ * logisticLoss x y (θ (k₀ + 1)) * η₂ ^ 2 at hdesc
        have hlg := logisticLoss_grad_lower_small hpq x y hsep hk₀_hit
        rw [logisticLoss_optVal_eq_zero (ENNReal.HolderConjugate.one_le p q) x y hsep, sub_zero]
          at hlg
        change γ / 2 * logisticLoss x y (θ (k₀ + 1)) ≤
          lpNorm q (gradient (logisticLoss x y) (θ (k₀ + 1))) at hlg
        have hquad : H₁ * logisticLoss x y (θ (k₀ + 1)) * η₂ ^ 2 =
            η₂ * (γ / 4) * logisticLoss x y (θ (k₀ + 1)) := by
          dsimp [η₂]; field_simp [hH₁_pos.ne']
        have hηg : η₂ * (γ / 2 * logisticLoss x y (θ (k₀ + 1))) ≤
            η₂ * lpNorm q (gradient (logisticLoss x y) (θ (k₀ + 1))) :=
          mul_le_mul_of_nonneg_left hlg hη₂_pos.le
        dsimp [A₂]; linarith
      | succ j hj ih =>
        have hj_small : logisticLoss x y (θ (j + 1)) ≤ Real.log 2 / n := ih.1
        have hj_step : logisticLoss x y (θ (j + 2)) ≤ logisticLoss x y (θ (j + 1)) := by
          by_cases hjT₁ : j + 1 ≤ T₁
          · have hdesc := sd_descent hfc2 hnus hη₁_pos.le hη₁_step (htraj₁ (j + 1) (by omega) hjT₁)
            rw [zero_add] at hdesc
            change logisticLoss x y (θ (j + 1 + 1)) ≤
              logisticLoss x y (θ (j + 1)) -
                η₁ * lpNorm q (gradient (logisticLoss x y) (θ (j + 1))) +
                H₁ * logisticLoss x y (θ (j + 1)) * η₁ ^ 2 at hdesc
            have hlg := logisticLoss_grad_lower_small hpq x y hsep hj_small
            rw [logisticLoss_optVal_eq_zero (ENNReal.HolderConjugate.one_le p q) x y hsep, sub_zero]
              at hlg
            change γ / 2 * logisticLoss x y (θ (j + 1)) ≤
              lpNorm q (gradient (logisticLoss x y) (θ (j + 1))) at hlg
            have hη₁_le_η₂ : η₁ ≤ γ / (2 * H₁) := by
              have h6 : 2 ≤ 6 * n * Real.log 2 := by
                have h12 : 1 ≤ 2 * Real.log 2 := by
                  have hhalf := Real.add_one_le_exp (-1 / 2 : ℝ)
                  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                    have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
                      rw [← Real.exp_add]; norm_num
                    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
                  have hexp1 : Real.exp 1 ≤ Real.exp (Real.log 2 + Real.log 2) := by
                    rw [(by norm_num : (1 : ℝ) = 1 / 2 + 1 / 2), Real.exp_add, Real.exp_add,
                      Real.exp_log two_pos]
                    nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]
                  linarith [Real.exp_le_exp.mp hexp1]
                nlinarith
              dsimp [η₁]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc γ * (2 * H₁) = γ * (H₁ * 2) := by ring
                _ ≤ γ * (H₁ * (6 * n * Real.log 2)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hH₁_pos.le) hsep.le
                _ = γ * (6 * H₁ * n * Real.log 2) := by ring
            have hquad : H₁ * logisticLoss x y (θ (j + 1)) * η₁ ^ 2 ≤
                η₁ * (γ / 2 * logisticLoss x y (θ (j + 1))) := by
              calc H₁ * logisticLoss x y (θ (j + 1)) * η₁ ^ 2
                  = η₁ * (H₁ * η₁) * logisticLoss x y (θ (j + 1)) := by ring
                _ ≤ η₁ * (H₁ * (γ / (2 * H₁))) * logisticLoss x y (θ (j + 1)) := by
                    gcongr; exact hfc2.nonneg _
                _ = η₁ * (γ / 2 * logisticLoss x y (θ (j + 1))) := by
                    field_simp [hH₁_pos.ne']
            have hηg := mul_le_mul_of_nonneg_left hlg hη₁_pos.le
            linarith
          · have hdesc := sd_descent hfc2 hnus hη₂_pos.le hη₂_step (htraj₂ (j + 1) (by omega))
            rw [zero_add] at hdesc
            change logisticLoss x y (θ (j + 1 + 1)) ≤
              logisticLoss x y (θ (j + 1)) -
                η₂ * lpNorm q (gradient (logisticLoss x y) (θ (j + 1))) +
                H₁ * logisticLoss x y (θ (j + 1)) * η₂ ^ 2 at hdesc
            have hlg := logisticLoss_grad_lower_small hpq x y hsep hj_small
            rw [logisticLoss_optVal_eq_zero (ENNReal.HolderConjugate.one_le p q) x y hsep, sub_zero]
              at hlg
            change γ / 2 * logisticLoss x y (θ (j + 1)) ≤
              lpNorm q (gradient (logisticLoss x y) (θ (j + 1))) at hlg
            have hquad : H₁ * logisticLoss x y (θ (j + 1)) * η₂ ^ 2 =
                η₂ * (γ / 4) * logisticLoss x y (θ (j + 1)) := by
              dsimp [η₂]; field_simp [hH₁_pos.ne']
            have hηg := mul_le_mul_of_nonneg_left hlg hη₂_pos.le
            linarith [hfc2.nonneg (θ (j + 1)), mul_nonneg (mul_nonneg hη₂_pos.le hsep.le)
              (hfc2.nonneg (θ (j + 1)))]
        have hj1_small : logisticLoss x y (θ (j + 1 + 1)) ≤ Real.log 2 / n := hj_step.trans hj_small
        refine ⟨hj1_small, fun hj1_T₁ ↦ ?_⟩
        have hdesc := sd_descent hfc2 hnus hη₂_pos.le hη₂_step (htraj₂ (j + 1 + 1) (by omega))
        rw [zero_add] at hdesc
        change logisticLoss x y (θ (j + 1 + 1 + 1)) ≤
          logisticLoss x y (θ (j + 1 + 1)) -
            η₂ * lpNorm q (gradient (logisticLoss x y) (θ (j + 1 + 1))) +
            H₁ * logisticLoss x y (θ (j + 1 + 1)) * η₂ ^ 2 at hdesc
        have hlg := logisticLoss_grad_lower_small hpq x y hsep hj1_small
        rw [logisticLoss_optVal_eq_zero (ENNReal.HolderConjugate.one_le p q) x y hsep, sub_zero]
          at hlg
        change γ / 2 * logisticLoss x y (θ (j + 1 + 1)) ≤
          lpNorm q (gradient (logisticLoss x y) (θ (j + 1 + 1))) at hlg
        have hquad : H₁ * logisticLoss x y (θ (j + 1 + 1)) * η₂ ^ 2 =
            η₂ * (γ / 4) * logisticLoss x y (θ (j + 1 + 1)) := by
          dsimp [η₂]; field_simp [hH₁_pos.ne']
        have hηg := mul_le_mul_of_nonneg_left hlg hη₂_pos.le
        dsimp [A₂]; linarith
    have hT₁_small : logisticLoss x y (θ (T₁ + 1)) ≤ Real.log 2 / n :=
      (hafter_k₀_small T₁ hk₀_le).1
    have hA₂_lt1 : A₂ < 1 := by
      dsimp [A₂, η₂]
      calc γ / (4 * H₁) * γ / 4 = γ ^ 2 / (16 * H₁) := by ring
        _ ≤ H₁ / (16 * H₁) := div_le_div_of_nonneg_right hγ_sq (by positivity)
        _ = 1 / 16 := by field_simp [hH₁_pos.ne']
        _ < 1 := by norm_num
    have hfac_nn : 0 ≤ 1 - A₂ := by linarith
    have hdecay : ∀ m : ℕ,
        logisticLoss x y (θ (T₁ + m + 1)) ≤
          (1 - A₂) ^ m * logisticLoss x y (θ (T₁ + 1)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        have h1 := (hafter_k₀_small (T₁ + k) (by omega)).2 (Nat.le_add_right T₁ k)
        have hidx : T₁ + (k + 1) + 1 = T₁ + k + 2 := by omega
        rw [hidx]
        calc logisticLoss x y (θ (T₁ + k + 2))
            ≤ (1 - A₂) * logisticLoss x y (θ (T₁ + k + 1)) := h1
          _ ≤ (1 - A₂) * ((1 - A₂) ^ k * logisticLoss x y (θ (T₁ + 1))) :=
              mul_le_mul_of_nonneg_left ih hfac_nn
          _ = (1 - A₂) ^ (k + 1) * logisticLoss x y (θ (T₁ + 1)) := by rw [pow_succ']; ring
    have hmono_tail : ∀ a b : ℕ, T₁ ≤ a → a ≤ b →
        logisticLoss x y (θ (b + 1)) ≤ logisticLoss x y (θ (a + 1)) := fun a b ha hab ↦ by
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        have h1 := (hafter_k₀_small j (hk₀_le.trans (ha.trans hj))).2 (ha.trans hj)
        have hle1 : (1 - A₂) * logisticLoss x y (θ (j + 1)) ≤ logisticLoss x y (θ (j + 1)) := by
          nlinarith [hfc2.nonneg (θ (j + 1)), hA₂_pos]
        exact (h1.trans hle1).trans ih
    dsimp [T₂] at htT; split_ifs at htT with hle
    · exact (hafter_k₀_small t (hk₀_le.trans htT)).1.trans hle
    · push Not at hle
      let K₂ := Nat.ceil ((1 / A₂) * Real.log ((Real.log 2 / n) / ε))
      have hK₂_le : K₂ ≤ t - T₁ := Nat.le_sub_of_add_le' htT
      have hexp_le : (1 - A₂) ^ K₂ ≤ Real.exp (-(K₂ : ℝ) * A₂) := by
        calc (1 - A₂) ^ K₂ ≤ (Real.exp (-A₂)) ^ K₂ :=
              pow_le_pow_left₀ hfac_nn (by linarith [Real.add_one_le_exp (-A₂)]) K₂
          _ = Real.exp (-(K₂ : ℝ) * A₂) := by rw [← Real.exp_nat_mul]; ring_nf
      have hK₂_ge : Real.log ((Real.log 2 / n) / ε) ≤ (K₂ : ℝ) * A₂ := by
        have h1 : (1 / A₂) * Real.log ((Real.log 2 / n) / ε) ≤ (K₂ : ℝ) := Nat.le_ceil _
        calc Real.log ((Real.log 2 / n) / ε) =
              A₂ * ((1 / A₂) * Real.log ((Real.log 2 / n) / ε)) := by field_simp [hA₂_pos.ne']
          _ ≤ A₂ * (K₂ : ℝ) := mul_le_mul_of_nonneg_left h1 hA₂_pos.le
          _ = (K₂ : ℝ) * A₂ := mul_comm _ _
      have hK₂_hit : logisticLoss x y (θ (T₁ + K₂ + 1)) ≤ ε := by
        calc logisticLoss x y (θ (T₁ + K₂ + 1))
            ≤ (1 - A₂) ^ K₂ * logisticLoss x y (θ (T₁ + 1)) := hdecay K₂
          _ ≤ Real.exp (-(K₂ : ℝ) * A₂) * (Real.log 2 / n) :=
              mul_le_mul hexp_le hT₁_small (hfc2.nonneg _) (Real.exp_nonneg _)
          _ ≤ Real.exp (-Real.log ((Real.log 2 / n) / ε)) * (Real.log 2 / n) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
          _ = ((Real.log 2 / n) / ε)⁻¹ * (Real.log 2 / n) := by
              rw [Real.exp_neg, Real.exp_log (div_pos (div_pos hlog2_pos hn_pos) hε)]
          _ = ε := by field_simp [hlog2_pos.ne', hn_pos.ne', hε.ne']
      exact (hmono_tail (T₁ + K₂) t (Nat.le_add_right T₁ K₂) (by omega)).trans hK₂_hit

end LogisticApplication

/-! ### 3. 1D Quadratic Lower Bound for Normalized Steepest Descent (`prop:nsd-lb`) -/

section QuadraticLowerBound

private lemma gradient_oneDimQuad (θ : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x.ofLp 0) ^ 2 / 2) θ = θ := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
  rw [toDual_gradient]
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 1), coord x = x.ofLp 0 := fun x ↦ by
    simp [coord, PiLp.inner_apply]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x.ofLp 0) ^ 2 / 2) =
      fun x ↦ (coord x) ^ 2 / 2 := by ext x; rw [hcoord]
  rw [hfun]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (θ.ofLp 0) (coord θ) := by
    have h1 := ((hasDerivAt_id' (coord θ)).pow 2).div_const 2
    simpa [hcoord θ] using h1
  have hfderiv := hsq.comp_hasFDerivAt θ coord.hasFDerivAt
  have hcomp : (fun x ↦ coord x ^ 2 / 2) = (fun s ↦ s ^ 2 / 2) ∘ coord := rfl
  rw [hcomp, hfderiv.fderiv]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [smul_apply, smul_eq_mul, hcoord v, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma normGDStep_oneDimQuad_single {η x : ℝ} (hx : x ≠ 0) :
    normGDStep (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z.ofLp 0) ^ 2 / 2) η
      (EuclideanSpace.single (0 : Fin 1) x) =
      EuclideanSpace.single (0 : Fin 1) (if 0 < x then x - η else x + η) := by
  rw [normGDStep_def, gradient_oneDimQuad]
  have hnorm : ‖EuclideanSpace.single (0 : Fin 1) x‖ = |x| := by
    rw [show EuclideanSpace.single (0 : Fin 1) x = PiLp.single 2 (0 : Fin 1) x from rfl,
      PiLp.norm_single, Real.norm_eq_abs]
  rw [hnorm]
  ext i
  rcases Fin.eq_zero i with rfl
  simp only [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
  rcases lt_trichotomy 0 x with hpos | rfl | hneg
  · rw [ite_eq_left hpos, abs_of_pos hpos]; simp [inv_mul_cancel₀ hpos.ne']
  · exact absurd rfl hx
  · rw [ite_eq_right (not_lt.mpr hneg.le), abs_of_neg hneg]
    simp only [↓reduceIte, inv_neg, neg_mul, mul_neg, sub_neg_eq_add]
    rw [inv_mul_cancel₀ hneg.ne, mul_one]

private noncomputable def quadNSDIter (η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin 1)) :
    ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => θ₁
  | 1 => θ₁
  | t + 2 =>
      normGDStep (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z.ofLp 0) ^ 2 / 2) η
        (quadNSDIter η θ₁ (t + 1))

/-- `Ω(1 / √ε)` lower bound for Normalized Steepest Descent on the 1D quadratic `f(θ) = θ² / 2`
(`prop:nsd-lb`, `Appendix/SD-Proofs.tex:159-187`). -/
theorem nsd_quadratic_lower_bound {η ε : ℝ} (hη : 0 < η) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (θ.ofLp 0) ^ 2 / 2
    ∃ θ₁ : EuclideanSpace ℝ (Fin 1), ∃ θ : ℕ → EuclideanSpace ℝ (Fin 1),
      θ 1 = θ₁ ∧ IsNSDTrajectory 2 f (fun _ ↦ η) θ ∧
        ∀ T : ℕ, (T : ℝ) < (1 - Real.sqrt (2 * ε)) / Real.sqrt (8 * ε) → ε < f (θ (T + 1)) := by
  intro f
  rcases lt_or_ge (Real.sqrt (8 * ε)) η with hlarge | hsmall
  · let θ₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (η / 2)
    let θ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦
      EuclideanSpace.single (0 : Fin 1) (if t % 2 = 1 then η / 2 else -η / 2)
    refine ⟨θ₁, θ, by simp [θ, θ₁], isNSDTrajectory_iff.mpr fun t _ ↦ ?_, fun T _ ↦ ?_⟩
    · have hnext : θ (t + 1) = normGDStep f η (θ t) := by
        dsimp [θ]
        by_cases hmod : t % 2 = 1
        · have hmod' : (t + 1) % 2 ≠ 1 := by omega
          rw [ite_eq_left hmod, ite_eq_right hmod',
            normGDStep_oneDimQuad_single (half_pos hη).ne', ite_eq_left (half_pos hη)]
          congr 1; ring
        · have hmod' : (t + 1) % 2 = 1 := by omega
          rw [ite_eq_right hmod, ite_eq_left hmod',
            normGDStep_oneDimQuad_single (by linarith : -η / 2 ≠ 0),
            ite_eq_right (by linarith : ¬ 0 < -η / 2)]
          congr 1; ring
      rw [hnext]; exact normGDStep_isNSDStep f η (θ t)
    · have hf_val : f (θ (T + 1)) = η ^ 2 / 8 := by
        dsimp [f, θ]; split_ifs <;> simp <;> ring
      rw [hf_val]
      have hsq : 8 * ε < η ^ 2 := by
        have := pow_lt_pow_left₀ hlarge (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by linarith [hε.1])] at this
      linarith
  · let θ₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
    let θ : ℕ → EuclideanSpace ℝ (Fin 1) := quadNSDIter η θ₁
    refine ⟨θ₁, θ, rfl, isNSDTrajectory_iff.mpr fun t ht ↦ ?_, fun T hT ↦ ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
      exact normGDStep_isNSDStep f η (θ (k + 1))
    · have h2ε_lt : Real.sqrt (2 * ε) < 1 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith [hε.2]
      have h1sub_pos : 0 < 1 - Real.sqrt (2 * ε) := by linarith
      have h8ε_pos : 0 < Real.sqrt (8 * ε) := Real.sqrt_pos.mpr (by linarith [hε.1])
      have hT_η : (T : ℝ) * η < 1 - Real.sqrt (2 * ε) := by
        have h1 : (T : ℝ) < (1 - Real.sqrt (2 * ε)) / η :=
          hT.trans_le (div_le_div_of_nonneg_left h1sub_pos.le hη hsmall)
        exact (lt_div_iff₀ hη).mp h1
      have hform : ∀ k : ℕ, k ≤ T → θ (k + 1) = EuclideanSpace.single (0 : Fin 1) (1 - k * η) := by
        intro k hk
        induction k with
        | zero => simp [θ, θ₁, quadNSDIter]
        | succ m ih =>
          have hm_le : m ≤ T := Nat.le_of_succ_le hk
          have hm_pos : 0 < 1 - (m : ℝ) * η := by
            have hmT : (m : ℝ) * η ≤ (T : ℝ) * η :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) hη.le
            linarith [Real.sqrt_nonneg (2 * ε)]
          have hstep : θ (m + 1 + 1) = normGDStep f η (θ (m + 1)) := by rfl
          rw [hstep, ih hm_le, normGDStep_oneDimQuad_single hm_pos.ne', ite_eq_left hm_pos]
          congr 1; push_cast; ring
      rw [hform T le_rfl]
      dsimp [f]
      simp only [Pi.single_eq_same]
      have hlt_rem : Real.sqrt (2 * ε) < 1 - (T : ℝ) * η := by linarith
      have hsq : 2 * ε < (1 - (T : ℝ) * η) ^ 2 := by
        have := pow_lt_pow_left₀ hlt_rem (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by linarith [hε.1])] at this
      linarith

end QuadraticLowerBound

end Papers.arxiv_2605_30648
