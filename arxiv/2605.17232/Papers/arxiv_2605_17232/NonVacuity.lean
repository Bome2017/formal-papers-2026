module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17232.MainTheorem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

Concrete multi-token (`Fin 2 → Fin 3`) joint intended-domain non-vacuity witnesses for the
convergence bounds of `arXiv:2605.17232v5` under standard Lean axioms.

## Main results

* `Papers.arxiv_2605_17232.joint_nonvacuity_masked_thm_5_1`: joint non-vacuity for masked
  discrete diffusion with non-exact score estimator `sTil = (5 / 4) • s`.
* `Papers.arxiv_2605_17232.joint_nonvacuity_uniform_thm_5_1`: joint non-vacuity for uniform
  discrete diffusion with non-stationary initial law and strictly positive `wsmLoss`.

## References

* `main.tex` (`arXiv:2605.17232v5`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

section NonVacuity

private lemma integrableRateMatrix_approxRevGen_of_continuousOn {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {Q : ℝ → Matrix Ω Ω ℝ} {sTil : ℝ → Ω → Ω → ℝ} {T : ℝ}
    (hQ : ∀ x y, ContinuousOn (fun t ↦ Q t x y) (Icc 0 T))
    (hsTil : ∀ x y, ContinuousOn (fun t ↦ sTil t x y) (Icc 0 T)) :
    IsIntegrableRateMatrix (approxRevGen Q sTil) T := by
  rw [isIntegrableRateMatrix_iff]; intro x y
  by_cases hxy : x = y
  · subst hxy; simp_rw [approxRevGen_diag]
    exact (integrable_finsetSum _ fun z _ ↦ ((hsTil x z).mul (hQ z x)).integrableOn_Icc).neg
  · simp_rw [approxRevGen_of_ne Q sTil _ hxy]; exact ((hsTil x y).mul (hQ y x)).integrableOn_Icc

private lemma forwardMarginal_unit_ge_mul_exp {S : Type*} [Fintype S] [DecidableEq S]
    {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsMarkovGenerator) (hidem : Q₀ * Q₀ = -Q₀)
    (hdiag : ∀ u : S, -1 ≤ Q₀ u u) (d : ℕ) {p₀ : (Fin d → S) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin d → S) :
    p₀ x * Real.exp (-1) ^ d ≤ forwardMarginal Q₀ d (fun _ ↦ 1) 1 p₀ t x := by
  rw [forwardMarginal_eq_sum_prod hQ₀ hidem d zero_le_one (fun _ _ ↦ zero_le_one)
    intervalIntegrable_const ht.1 ht.2]
  let c : ℝ := 1 - Real.exp (-∫ u in (0 : ℝ)..t, (1 : ℝ))
  have hint_t : ∫ u in (0 : ℝ)..t, (1 : ℝ) = t := by simp
  have hc0 : 0 ≤ c := by
    dsimp only [c]; rw [hint_t]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
  have hc1_lo : Real.exp (-1) ≤ 1 - c := by
    dsimp only [c]; rw [hint_t, sub_sub_cancel]; exact Real.exp_le_exp.mpr (by linarith [ht.2])
  have hK_nn (u v : S) : 0 ≤ (1 + c • Q₀) u v := by
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]
      linarith [mul_le_mul_of_nonneg_left (hdiag u) hc0, (Real.exp_pos (-1)).le]
    · rw [ite_eq_right_iff.mpr fun h ↦ (huv h).elim, zero_add]
      exact mul_nonneg hc0 (hQ₀.offDiag huv)
  have hprod_lo : Real.exp (-1) ^ d ≤ ∏ i : Fin d, (1 + c • Q₀) (x i) (x i) := by
    calc Real.exp (-1) ^ d = ∏ _i : Fin d, Real.exp (-1) := by simp
      _ ≤ ∏ i : Fin d, (1 + c • Q₀) (x i) (x i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ by
            rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
            simp only [↓reduceIte]; linarith [mul_le_mul_of_nonneg_left (hdiag (x i)) hc0]
  exact (mul_le_mul_of_nonneg_left hprod_lo (hp₀.nonneg x)).trans (Finset.single_le_sum
    (f := fun x₀ ↦ p₀ x₀ * ∏ i : Fin d, (1 + c • Q₀) (x₀ i) (x i))
    (fun x₀ _ ↦ mul_nonneg (hp₀.nonneg x₀) (Finset.prod_nonneg fun _ _ ↦ hK_nn _ _))
    (Finset.mem_univ x))

/-- Joint non-vacuity of `abs_expectation_sub_masked_le` on multi-token sequences `Fin 2 → Fin 3`
with absorbing mask `0 : Fin 3`, horizon `T = 1`, unit schedule `β = 1`, full-support initial
distribution `p₀ = uniformBaseDist (Fin 3) 2`, and non-exact score estimator `sTil = (5 / 4) • s`.
-/
theorem joint_nonvacuity_masked_thm_5_1 :
    let p₀ : (Fin 2 → Fin 3) → ℝ := uniformBaseDist (Fin 3) 2
    let β : ℝ → ℝ := fun _ ↦ 1; let Q := maskedRateMatrix (0 : Fin 3) 2 β
    let p := forwardMarginal (maskedTokGenerator (Fin 3) 0) 2 β 1 p₀
    let s := fun t ↦ discreteScore (p t); let sTil := fun t x y ↦ (5 / 4 : ℝ) * s t x y
    ProbabilityTheory.IsProbDist p₀ ∧ IsIntegrableRateMatrix Q 1 ∧
      IsIntegrableRateMatrix (approxRevGen Q sTil) 1 ∧
      (∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 1))) ∧
      (∀ t ∈ Icc 0 1, ∀ x y, x ≠ y → 0 ≤ sTil t x y) ∧
      (∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
        sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2)) ∧
      sTil 0 (fun _ ↦ 0) (fun _ ↦ 1) ≠ s 0 (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ∀ ψ : (Fin 2 → Fin 3) → ℝ,
        |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal Q sTil 1 (maskedBaseDist 0 2) 0 x * ψ x| ≤
          2 * ‖ψ‖ * ((2 : ℝ) * Real.exp (-∫ t in (0 : ℝ)..1, β t) + Real.sqrt (2 * (2 : ℕ)) *
            Real.sqrt (∫ t in (0 : ℝ)..1, β t * (1 - p t (allMaskSeq 0 2))) *
            Real.sqrt (seLoss Q p s sTil 1 + (2 / 3 : ℝ) * cubicRemainderLoss 0 2 β p s sTil 1)) :=
  by
  intro p₀ β Q p s sTil
  have hp₀ : ProbabilityTheory.IsProbDist p₀ := isProbDist_uniformBaseDist (Fin 3) 2
  have hT : (0 : ℝ) ≤ 1 := zero_le_one
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t := fun _ _ ↦ zero_le_one
  have hint_β : IntervalIntegrable β volume 0 1 := intervalIntegrable_const
  have hp_pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin 2 → Fin 3) : 0 < p t x :=
    lt_of_lt_of_le (mul_pos (by simp [p₀]) (by positivity)) (forwardMarginal_unit_ge_mul_exp
      (isMarkovGenerator_maskedTokGenerator 0) (maskedTokGenerator_mul_self 0)
      (fun u ↦ by rw [maskedTokGenerator_apply]; split_ifs <;> norm_num) 2 hp₀ ht x)
  have hp_cont (z : Fin 2 → Fin 3) :=
    continuousOn_forwardMarginal (isMarkovGenerator_maskedTokGenerator 0) 2 hT hint_β p₀ z
  have hsTil_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ sTil t x y) (Icc 0 1) := by
    simp_rw [sTil, s, discreteScore_apply]
    exact continuousOn_const.mul ((hp_cont y).div (hp_cont x) fun t ht ↦ (hp_pos t ht x).ne')
  have hQ_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ Q t x y) (Icc 0 1) := by
    dsimp only [Q]; simp_rw [maskedRateMatrix_apply, β, one_mul]; exact continuousOn_const
  have hint_rev := integrableRateMatrix_approxRevGen_of_continuousOn hQ_cont hsTil_cont
  have hsTil_meas (x y : Fin 2 → Fin 3) :
      AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 1)) :=
    (hsTil_cont x y).aestronglyMeasurable measurableSet_Icc
  have hs_nn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : Fin 2 → Fin 3) : 0 ≤ s t x y := by
    dsimp only [s]; rw [discreteScore_apply]; exact div_nonneg (hp_pos t ht y).le (hp_pos t ht x).le
  have hsTil_nn : ∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 ≤ sTil t x y :=
    fun t ht x y _ ↦ mul_nonneg (by norm_num) (hs_nn t ht x y)
  have hsTil_bdd : ∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 < p t x * Q t y x →
      sTil t x y ∈ Icc (s t x y / 2) (3 * s t x y / 2) := fun t ht x y _ _ ↦ by
    have hsnn := hs_nn t ht x y; dsimp only [sTil]; exact ⟨by linarith, by linarith⟩
  have hne0 : sTil 0 (fun _ ↦ 0) (fun _ ↦ 1) ≠ s 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
    have hs0 : s 0 (fun _ ↦ 0) (fun _ ↦ 1) = 1 := by
      dsimp only [s, p]; rw [forwardMarginal_zero, discreteScore_apply]; simp [p₀]
    dsimp only [sTil]; rw [hs0]; norm_num
  exact ⟨hp₀, isIntegrableRateMatrix_maskedRateMatrix_of_intervalIntegrable (0 : Fin 3) 2 hT hint_β,
    hint_rev, hsTil_meas, hsTil_nn, hsTil_bdd, hne0, abs_expectation_sub_masked_le (0 : Fin 3) 2 hT
      hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hsTil_bdd⟩

/-- Joint non-vacuity of `abs_expectation_sub_uniform_le` on multi-token sequences `Fin 2 → Fin 3`
with horizon `T = 1`, unit schedule `β = 1`, non-stationary full-support initial distribution `p₀`,
and non-exact score estimator `sTil = (5 / 4) • s` yielding strictly positive `wsmLoss`. -/
theorem joint_nonvacuity_uniform_thm_5_1 :
    let p₀ : (Fin 2 → Fin 3) → ℝ := fun x ↦ if x = (fun _ ↦ 0) then 1 / 5 else 1 / 10
    let β : ℝ → ℝ := fun _ ↦ 1; let Q := uniformRateMatrix (Fin 3) 2 β
    let p := forwardMarginal (uniformTokGenerator (Fin 3)) 2 β 1 p₀
    let s := fun t ↦ discreteScore (p t); let sTil := fun t x y ↦ (5 / 4 : ℝ) * s t x y
    ProbabilityTheory.IsProbDist p₀ ∧ p₀ ≠ uniformBaseDist (Fin 3) 2 ∧
      IsIntegrableRateMatrix Q 1 ∧ IsIntegrableRateMatrix (approxRevGen Q sTil) 1 ∧
      (∀ x y, AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 1))) ∧
      (∀ t ∈ Icc 0 1, ∀ x y, x ≠ y → 0 ≤ sTil t x y) ∧
      IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x, p t x * ∑ y ∈ Finset.univ.erase x,
        Q t y x * (s t x y - sTil t x y) ^ 2) volume 0 1 ∧ 0 < wsmLoss Q p s sTil 1 ∧
      ∀ ψ : (Fin 2 → Fin 3) → ℝ,
        |∑ x, p₀ x * ψ x - ∑ x, approxReverseMarginal Q sTil 1 (uniformBaseDist (Fin 3) 2) 0 x *
            ψ x| ≤ 2 * ‖ψ‖ * ((2 : ℝ) * Real.exp (-∫ t in (0 : ℝ)..1, β t) +
          Real.sqrt (2 * (2 : ℕ)) * Real.sqrt (∫ t in (0 : ℝ)..1, β t) *
            Real.sqrt (wsmLoss Q p s sTil 1)) := by
  intro p₀ β Q p s sTil; let z₀ : Fin 2 → Fin 3 := fun _ ↦ 0
  have hp₀_lo (x : Fin 2 → Fin 3) : (1 / 10 : ℝ) ≤ p₀ x := by
    dsimp only [p₀]; split_ifs <;> norm_num
  have hp₀ : ProbabilityTheory.IsProbDist p₀ := by
    rw [ProbabilityTheory.isProbDist_iff]; refine ⟨fun x ↦ by linarith [hp₀_lo x], ?_⟩
    rw [← Finset.sum_erase_add Finset.univ p₀ (Finset.mem_univ z₀)]
    have herase : (∑ x ∈ Finset.univ.erase z₀, p₀ x) = ∑ _x ∈ Finset.univ.erase z₀, (1 / 10 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hx) h).elim
    have hcard : (Finset.univ : Finset (Fin 2 → Fin 3)).card = 9 := by decide
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z₀), hcard]
    simp [p₀, z₀]; norm_num
  have hp₀_ne : p₀ ≠ uniformBaseDist (Fin 3) 2 := fun heq ↦ by
    have hval := congrFun heq z₀; simp [p₀, z₀] at hval; norm_num at hval
  have hT : (0 : ℝ) ≤ 1 := zero_le_one
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t := fun _ _ ↦ zero_le_one
  have hint_β : IntervalIntegrable β volume 0 1 := intervalIntegrable_const
  let r₀ : ℝ := (1 / 10 : ℝ) * Real.exp (-1) ^ 2; have hr₀_pos : 0 < r₀ := by positivity
  have hp_lo (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin 2 → Fin 3) : r₀ ≤ p t x :=
    (mul_le_mul_of_nonneg_right (hp₀_lo x) (by positivity)).trans (forwardMarginal_unit_ge_mul_exp
      isMarkovGenerator_uniformTokGenerator uniformTokGenerator_mul_self
      (fun u ↦ by rw [uniformTokGenerator_apply]; simp) 2 hp₀ ht x)
  have hp_pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin 2 → Fin 3) : 0 < p t x :=
    lt_of_lt_of_le hr₀_pos (hp_lo t ht x)
  have hp_cont (z : Fin 2 → Fin 3) :=
    continuousOn_forwardMarginal isMarkovGenerator_uniformTokGenerator 2 hT hint_β p₀ z
  have hs_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ s t x y) (Icc 0 1) := by
    simp_rw [s, discreteScore_apply]
    exact (hp_cont y).div (hp_cont x) fun t ht ↦ (hp_pos t ht x).ne'
  have hsTil_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ sTil t x y) (Icc 0 1) :=
    continuousOn_const.mul (hs_cont x y)
  have hQ_cont (x y : Fin 2 → Fin 3) : ContinuousOn (fun t ↦ Q t x y) (Icc 0 1) := by
    dsimp only [Q]; simp_rw [uniformRateMatrix_apply, β, one_mul]; exact continuousOn_const
  have hint_rev := integrableRateMatrix_approxRevGen_of_continuousOn hQ_cont hsTil_cont
  have hsTil_meas (x y : Fin 2 → Fin 3) :
      AEStronglyMeasurable (fun t ↦ sTil t x y) (volume.restrict (Icc 0 1)) :=
    (hsTil_cont x y).aestronglyMeasurable measurableSet_Icc
  have hsTil_nn : ∀ t ∈ Icc 0 1, ∀ x y : Fin 2 → Fin 3, x ≠ y → 0 ≤ sTil t x y :=
    fun t ht x y _ ↦ by
      dsimp only [sTil, s]; rw [discreteScore_apply]
      exact mul_nonneg (by norm_num) (div_nonneg (hp_pos t ht y).le (hp_pos t ht x).le)
  have hwsm_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ∑ x, p t x *
      ∑ y ∈ Finset.univ.erase x, Q t y x * (s t x y - sTil t x y) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    refine (integrable_finsetSum _ fun x _ ↦ ?_).const_mul (1 / 2 : ℝ); simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun y _ ↦ ((hp_cont x).mul ((hQ_cont y x).mul
      (((hs_cont x y).sub (hsTil_cont x y)).pow 2))).integrableOn_Icc
  have hwsm_pos : 0 < wsmLoss Q p s sTil 1 := by
    let y₀ : Fin 2 → Fin 3 := Function.update z₀ 0 1
    have hyz₀ : y₀ ≠ z₀ := fun h ↦ by have := congrFun h 0; simp [y₀, z₀] at this
    have hQ_val (t : ℝ) : Q t y₀ z₀ = 1 / 3 := by
      have hback : z₀ = Function.update y₀ 0 0 := by ext i; fin_cases i <;> simp [y₀, z₀]
      dsimp only [Q]; rw [uniformRateMatrix_apply, hback,
        productTokGenerator_update_ne _ _ y₀ 0 (by simp [y₀]), uniformTokGenerator_apply]
      simp [β, y₀]
    have hpt_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : r₀ ^ 3 / 96 ≤ (1 / 2 : ℝ) *
        ∑ x, p t x * ∑ y ∈ Finset.univ.erase x, Q t y x * (s t x y - sTil t x y) ^ 2 := by
      have hpt := isProbDist_forwardMarginal isMarkovGenerator_uniformTokGenerator 2 hT hint_β
        hp₀ ht.1
      have hprod_gen := isMarkovGenerator_productTokGenerator
        (isMarkovGenerator_uniformTokGenerator (S := Fin 3)) 2
      have hQ_nn (x y : Fin 2 → Fin 3) (hxy : x ≠ y) : 0 ≤ Q t y x := by
        dsimp only [Q]; rw [uniformRateMatrix_apply]
        exact mul_nonneg (hnn t ht) (hprod_gen.offDiag hxy.symm)
      have hs_lo : r₀ ≤ s t z₀ y₀ := by
        dsimp only [s]; rw [discreteScore_apply, le_div_iff₀ (hp_pos t ht z₀)]
        exact ((mul_le_mul_of_nonneg_left (hpt.le_one z₀) hr₀_pos.le).trans_eq (mul_one _)).trans
          (hp_lo t ht y₀)
      have hdiff_sq : (1 / 16 : ℝ) * r₀ ^ 2 ≤ (s t z₀ y₀ - sTil t z₀ y₀) ^ 2 := by
        rw [show (s t z₀ y₀ - sTil t z₀ y₀) ^ 2 = (1 / 16 : ℝ) * s t z₀ y₀ ^ 2 by
          dsimp only [sTil]; ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀_pos.le hs_lo 2) (by norm_num)
      have hinner : r₀ ^ 2 / 48 ≤
          ∑ y ∈ Finset.univ.erase z₀, Q t y z₀ * (s t z₀ y - sTil t z₀ y) ^ 2 := by
        refine le_trans ?_ (Finset.single_le_sum (fun y hy ↦ mul_nonneg
          (hQ_nn z₀ y (Finset.ne_of_mem_erase hy).symm) (sq_nonneg _))
          (Finset.mem_erase.mpr ⟨hyz₀, Finset.mem_univ y₀⟩))
        rw [hQ_val t]; linarith
      have houter : r₀ * (r₀ ^ 2 / 48) ≤
          ∑ x, p t x * ∑ y ∈ Finset.univ.erase x, Q t y x * (s t x y - sTil t x y) ^ 2 := by
        refine le_trans ?_ (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hpt.nonneg x)
          (Finset.sum_nonneg fun y hy ↦ mul_nonneg (hQ_nn x y (Finset.ne_of_mem_erase hy).symm)
            (sq_nonneg _))) (Finset.mem_univ z₀))
        exact mul_le_mul (hp_lo t ht z₀) hinner (by positivity) (hpt.nonneg z₀)
      linarith
    rw [wsmLoss_def]
    have hmono := intervalIntegral.integral_mono_on hT intervalIntegrable_const hwsm_int hpt_le
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    exact lt_of_lt_of_le (by positivity) hmono
  exact ⟨hp₀, hp₀_ne, isIntegrableRateMatrix_uniformRateMatrix_of_intervalIntegrable 2 hT hint_β,
    hint_rev, hsTil_meas, hsTil_nn, hwsm_int, hwsm_pos,
    abs_expectation_sub_uniform_le 2 hT hnn hint_β hp₀ hsTil_meas hsTil_nn hint_rev hwsm_int⟩

end NonVacuity

end Papers.arxiv_2605_17232
