module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07692.LieExpressions
public import Papers.arxiv_2607_07692.MultiOperatorBCH
public import Papers.arxiv_2607_07692.SymmetricBCHSeries
public import Papers.arxiv_2607_07692.UnitaryEstimates

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Even Vanishing and General Error Bound for the Symmetric BCH Formula

This module formalizes Section 5 of `arXiv:2607.07692v1`, proving the general even-term vanishing
`W_{2k}(A, B) = 0` (`1 ≤ k`) for skew-adjoint generators in a complete real C⋆-algebra, defining
the symmetric BCH truncation `W^{[p]}(tA, tB)`, and establishing both the Strang splitting error
bound (`p = 1`) and Theorem 3 (`sym_bch_general_bound`).

## Main declarations

* `Papers.arxiv_2607_07692.symBchW_even_eq_zero`: general vanishing `W_{2k}(A, B) = 0` (`1 ≤ k`)
  for skew-adjoint operators in a complete real C⋆-algebra.
* `Papers.arxiv_2607_07692.symBchTrunc`, `Papers.arxiv_2607_07692.symBchTruncDeriv`,
  `Papers.arxiv_2607_07692.symBchTrunc_succ_of_odd`,
  `Papers.arxiv_2607_07692.symBchTruncDeriv_succ_of_odd`: symmetric BCH truncation and
  derivative.
* `Papers.arxiv_2607_07692.sym_bch_strang_bound`,
  `Papers.arxiv_2607_07692.sym_bch_general_bound`: Strang splitting bound and Theorem 3.

## Source correspondence

* `BBCHZ.tex` Section 5 (`lines 697, 709-757`): vanishing of even terms `W_{2j}`, eq.
  `\label{def_W}`, Strang splitting bound, and Theorem 3.

## Formalization Notes

* Theorem 3 (`BBCHZ.tex:756`): the statement prints `A_1 = A_3 = A` omitting `/2`; as shown by
  `BBCHZ.tex:717, 739` and the `\ad_{A/2}^n` factor at `BBCHZ.tex:749`, the recurrence inputs
  are `A_1 = A_3 = (1 / 2) • A, A_2 = B`.
* Equation `\label{def_W}` (`BBCHZ.tex:721`): writes `W_p(A, B)` inside the sum
  `\sum_{j=1}^{p+1} t^j W_p(A, B)` as a misprint for `W_j(A, B)`.
-/

public section

namespace Papers.arxiv_2607_07692

open NormedSpace MeasureTheory intervalIntegral
open scoped Nat Interval

section EvenVanishing

private theorem expProd_symGen_mul_neg {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    [CompleteSpace 𝒜] (A B : 𝒜) (t : ℝ) :
    expProd (symGen A B) t * expProd (symGen (-A) (-B)) t = 1 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hinv : ∀ x : 𝒜, exp x * exp (-x) = 1 := fun x => by
    rw [← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]
  rw [expProd_symGen, expProd_symGen, smul_neg, smul_neg]
  calc
    exp ((t / 2) • A) * (exp (t • B) * exp ((t / 2) • A)) *
        (exp (-((t / 2) • A)) * (exp (-(t • B)) * exp (-((t / 2) • A))))
      = exp ((t / 2) • A) * (exp (t • B) * (exp ((t / 2) • A) * exp (-((t / 2) • A))) *
          exp (-(t • B))) * exp (-((t / 2) • A)) := by simp only [mul_assoc]
    _ = exp ((t / 2) • A) * (exp (t • B) * exp (-(t • B))) * exp (-((t / 2) • A)) := by
        rw [hinv, mul_one]
    _ = 1 := by rw [hinv, mul_one, hinv]

private theorem norm_adPow_le {𝒜 : Type*} [NormedRing 𝒜] (x : 𝒜) (k : ℕ) (y : 𝒜) :
    ‖adPow x k y‖ ≤ (2 * ‖x‖) ^ k * ‖y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adPow_succ, pow_succ]
    calc ‖x * adPow x k y - adPow x k y * x‖
        ≤ ‖x‖ * ‖adPow x k y‖ + ‖adPow x k y‖ * ‖x‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = (2 * ‖x‖) * ‖adPow x k y‖ := by ring
      _ ≤ (2 * ‖x‖) * ((2 * ‖x‖) ^ k * ‖y‖) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * ‖x‖) ^ k * (2 * ‖x‖) * ‖y‖ := by ring

private theorem multi_bch_order_bound {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜]
    [CStarRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A : Fin N → 𝒜}
    (hA : ∀ i, A i ∈ skewAdjoint 𝒜) {n : ℕ} (hn : 2 ≤ n) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖expProd A t - exp (multiBchTrunc n t A)‖ ≤ C * t ^ (n + 1) := by
  let Φ : ℕ → 𝒜 := multiBchPhi A
  let C_R : ℝ := ∑ j ∈ Finset.Icc n ((n - 1) * n - 2), ‖multiBchResidualCoeff n A j‖
  let K_U : ℝ := ∑ j ∈ Finset.Icc 1 n, ‖Φ j‖
  let K_2 : ℝ := ∑ j ∈ Finset.Icc 2 n, ‖Φ j‖
  let K_D : ℝ := ∑ j ∈ Finset.Icc 2 n, (j : ℝ) * ‖Φ j‖
  let B_ad : ℝ := (2 * K_U) ^ (n - 2) * (2 * K_2 * ‖Φ 1‖) + (2 * K_U) ^ (n - 1) * K_D
  let C_ad : ℝ := (1 / (n ! : ℝ)) * B_ad
  let C_V : ℝ := (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ (Finset.Icc 2 N).attach, ∫ σ in (0 : ℝ)..1,
    ‖∑ r ∈ Finset.Icc 1 n, (σ ^ (r - 1) / ((r - 1)! : ℝ)) •
      adPow (A ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) r
        (multiCPrefix A (k.1 - 1) (by have := Finset.mem_Icc.mp k.2; omega) (n - r))‖
  have hCR : 0 ≤ C_R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKU : 0 ≤ K_U := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hK2 : 0 ≤ K_2 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hKD : 0 ≤ K_D := Finset.sum_nonneg fun _ _ => by positivity
  have hBad : 0 ≤ B_ad := by positivity
  have hCV : 0 ≤ C_V := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _)
  refine ⟨C_R + C_ad + C_V, by positivity, fun t ht => ?_⟩
  have hgen := multi_bch_general_bound hA hn ht.1
  have hterm1 : (∫ s in (0 : ℝ)..t, ‖multiBchResidual n s A‖) ≤ C_R * t ^ (n + 1) := by
    have hint1 : IntervalIntegrable (fun s => ‖multiBchResidual n s A‖) volume 0 t := by
      simp_rw [multiBchResidual_eq_sum_Icc hn]
      exact Continuous.intervalIntegrable (by fun_prop) 0 t
    refine (intervalIntegral.integral_mono_on ht.1 hint1
      (Continuous.intervalIntegrable (by fun_prop) 0 t : IntervalIntegrable (fun s : ℝ =>
        s ^ n * C_R) volume 0 t) fun s hs => ?_).trans ?_
    · rw [multiBchResidual_eq_sum_Icc hn s A]
      calc ‖∑ j ∈ Finset.Icc n ((n - 1) * n - 2), s ^ j • multiBchResidualCoeff n A j‖
          ≤ ∑ j ∈ Finset.Icc n ((n - 1) * n - 2), ‖s ^ j • multiBchResidualCoeff n A j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Icc n ((n - 1) * n - 2), s ^ n * ‖multiBchResidualCoeff n A j‖ :=
            Finset.sum_le_sum fun j hj => by
              rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs.1 j)]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs.1 (hs.2.trans ht.2)
                (Finset.mem_Icc.mp hj).1) (norm_nonneg _)
        _ = s ^ n * C_R := (Finset.mul_sum _ _ _).symm
    · rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, mul_comm C_R]
      exact mul_le_mul_of_nonneg_right
        (div_le_self (pow_nonneg ht.1 _) (le_add_of_nonneg_left (Nat.cast_nonneg n))) hCR
  have hterm2 : (1 / (n ! : ℝ)) *
      (∫ s in (0 : ℝ)..t, ‖adPow (multiBchTrunc n s A) (n - 1) (multiBchTruncDeriv n s A)‖) ≤
      C_ad * t ^ (n + 1) := by
    let U : ℝ → 𝒜 := fun s => ∑ j ∈ Finset.Icc 1 n, s ^ (j - 1) • Φ j
    let Z₂ : ℝ → 𝒜 := fun s => ∑ j ∈ Finset.Icc 2 n, s ^ (j - 2) • Φ j
    let Z'₁ : ℝ → 𝒜 := fun s => ∑ j ∈ Finset.Icc 2 n, ((j : ℝ) * s ^ (j - 2)) • Φ j
    have hZ_cont : Continuous fun s => multiBchTrunc n s A := by
      simp_rw [multiBchTrunc_apply]; fun_prop
    have hZd_cont : Continuous fun s => multiBchTruncDeriv n s A := by
      simp_rw [multiBchTruncDeriv_apply]; fun_prop
    have had_cont : Continuous fun s =>
        ‖adPow (multiBchTrunc n s A) (n - 1) (multiBchTruncDeriv n s A)‖ := by
      refine Continuous.norm ?_; induction n - 1 with
      | zero => simpa using hZd_cont
      | succ _ ih => simp_rw [adPow_succ]; exact (hZ_cont.mul ih).sub (ih.mul hZ_cont)
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.1
      (had_cont.intervalIntegrable 0 t) (Continuous.intervalIntegrable (by fun_prop) 0 t :
        IntervalIntegrable (fun s : ℝ => s ^ n * B_ad) volume 0 t) fun s hs => ?_)
      (by positivity)).trans ?_
    · have hs1 : s ≤ 1 := hs.2.trans ht.2
      have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hZU : multiBchTrunc n s A = s • U s := by
        rw [multiBchTrunc_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j hj => by
          rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
      have hZ2 : multiBchTrunc n s A = s • Φ 1 + s ^ 2 • Z₂ s := by
        rw [multiBchTrunc_apply, hsplit, Finset.sum_insert (by simp), pow_one, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun j hj => by
          rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hj).1]
      have hZd : multiBchTruncDeriv n s A = Φ 1 + s • Z'₁ s := by
        rw [multiBchTruncDeriv_apply, hsplit, Finset.sum_insert (by simp), Nat.cast_one,
          Nat.sub_self, pow_zero, mul_one, one_smul, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun j hj => by
          have := (Finset.mem_Icc.mp hj).1
          rw [smul_smul, mul_left_comm, ← pow_succ', show j - 2 + 1 = j - 1 by omega]
      have hcomm_Z2 : multiBchTrunc n s A * Φ 1 - Φ 1 * multiBchTrunc n s A =
          s ^ 2 • (Z₂ s * Φ 1 - Φ 1 * Z₂ s) := by
        rw [hZ2, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; module
      have hdecomp : adPow (multiBchTrunc n s A) (n - 1) (multiBchTruncDeriv n s A) =
          s ^ n • (adPow (U s) (n - 2) (Z₂ s * Φ 1 - Φ 1 * Z₂ s) +
            adPow (U s) (n - 1) (Z'₁ s)) := by
        rw [hZd, adPow_add_right]
        have hp1 : adPow (multiBchTrunc n s A) (n - 1) (Φ 1) =
            s ^ n • adPow (U s) (n - 2) (Z₂ s * Φ 1 - Φ 1 * Z₂ s) := by
          rw [show n - 1 = (n - 2) + 1 by omega, adPow_add, adPow_succ, adPow_zero, hcomm_Z2,
            hZU, adPow_smul_left, adPow_smul_right, smul_smul, ← pow_add,
            show n - 2 + 2 = n by omega]
        have hp2 : adPow (multiBchTrunc n s A) (n - 1) (s • Z'₁ s) =
            s ^ n • adPow (U s) (n - 1) (Z'₁ s) := by
          rw [hZU, adPow_smul_left, adPow_smul_right, smul_smul, ← pow_succ,
            show n - 1 + 1 = n by omega]
        rw [hp1, hp2, smul_add]
      have hU_le : ‖U s‖ ≤ K_U := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs.1 _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.1 hs1))
      have hZ2_le : ‖Z₂ s‖ ≤ K_2 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs.1 _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.1 hs1))
      have hZ'1_le : ‖Z'₁ s‖ ≤ K_D := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1 _))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hs.1 hs1)) (norm_nonneg _))
      have hcomm_norm : ‖Z₂ s * Φ 1 - Φ 1 * Z₂ s‖ ≤ 2 * K_2 * ‖Φ 1‖ := by
        calc ‖Z₂ s * Φ 1 - Φ 1 * Z₂ s‖ ≤ ‖Z₂ s‖ * ‖Φ 1‖ + ‖Φ 1‖ * ‖Z₂ s‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ = 2 * ‖Z₂ s‖ * ‖Φ 1‖ := by ring
          _ ≤ 2 * K_2 * ‖Φ 1‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hZ2_le zero_le_two) (norm_nonneg _)
      rw [hdecomp, norm_smul, Real.norm_of_nonneg (pow_nonneg hs.1 n)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        (pow_nonneg hs.1 n)
      · exact (norm_adPow_le _ _ _).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hU_le zero_le_two) _) hcomm_norm
          (norm_nonneg _) (by positivity))
      · exact (norm_adPow_le _ _ _).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hU_le zero_le_two) _) hZ'1_le
          (norm_nonneg _) (by positivity))
    · rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero]
      have hdiv := div_le_self (pow_nonneg ht.1 (n + 1))
        (le_add_of_nonneg_left (Nat.cast_nonneg n))
      calc (1 / (n ! : ℝ)) * (t ^ (n + 1) / ((n : ℝ) + 1) * B_ad)
          ≤ (1 / (n ! : ℝ)) * (t ^ (n + 1) * B_ad) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv hBad) (by positivity)
        _ = C_ad * t ^ (n + 1) := by dsimp [C_ad]; ring
  have hterm3 : (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ (Finset.Icc 2 N).attach,
      ∫ σ in (0 : ℝ)..1, ‖∑ r ∈ Finset.Icc 1 n, (σ ^ (r - 1) / ((r - 1)! : ℝ)) •
        adPow (A ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩) r
          (multiCPrefix A (k.1 - 1) (by have := Finset.mem_Icc.mp k.2; omega) (n - r))‖ =
      C_V * t ^ (n + 1) := by dsimp [C_V]; ring
  linarith

private theorem norm_exp_sub_one_sub_id_le {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {Y : 𝒜} (hY : Y ∈ skewAdjoint 𝒜) :
    ‖exp Y - (1 + Y)‖ ≤ ‖Y‖ ^ 2 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hexp1 : exp Y - 1 = ∫ t in (0 : ℝ)..1, exp ((1 - t) • Y) * Y := by
    simpa using TauCeti.exp_add_sub_exp_eq_integral (0 : 𝒜) Y
  have hid : (∫ _ in (0 : ℝ)..1, (1 : 𝒜) * Y) = Y := by simp
  have hdiff : exp Y - (1 + Y) = ∫ t in (0 : ℝ)..1, (exp ((1 - t) • Y) - 1) * Y := by
    rw [show exp Y - (1 + Y) = (exp Y - 1) - Y by abel, hexp1]
    conv_lhs => rhs; rw [← hid]
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable continuous_const 0 1)]
    exact intervalIntegral.integral_congr fun t _ => by rw [sub_mul]
  rw [hdiff]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (g := fun _ => ‖Y‖ ^ 2) ?_
    (Continuous.intervalIntegrable continuous_const 0 1)).trans_eq (by simp)
  filter_upwards with t ht
  have ht1 : 0 ≤ 1 - t ∧ 1 - t ≤ 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1.le⟩
  have hnorm_t : ‖exp ((1 - t) • Y) - 1‖ ≤ ‖Y‖ := by
    rw [show exp ((1 - t) • Y) - 1 = ∫ u in (0 : ℝ)..1,
      exp ((1 - u) • ((1 - t) • Y)) * ((1 - t) • Y) by
      simpa using TauCeti.exp_add_sub_exp_eq_integral (0 : 𝒜) ((1 - t) • Y)]
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (g := fun _ => ‖Y‖) ?_
      (Continuous.intervalIntegrable continuous_const 0 1)).trans_eq (by simp)
    filter_upwards with u _
    have hu := exp_mem_unitary_of_skewAdjoint
      (smul_mem_skewAdjoint (r := 1 - u) (smul_mem_skewAdjoint (r := 1 - t) hY))
    rw [CStarRing.norm_mem_unitary_mul _ hu, norm_smul, Real.norm_of_nonneg ht1.1]
    exact mul_le_of_le_one_left (norm_nonneg Y) ht1.2
  exact (norm_mul_le _ _).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hnorm_t (norm_nonneg Y))

private theorem norm_exp_mul_exp_sub_exp_two_smul_le {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜]
    [CStarRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {X Y : 𝒜}
    (hX : X ∈ skewAdjoint 𝒜) (hY : Y ∈ skewAdjoint 𝒜) :
    ‖exp (X + Y) * exp (-X + Y) - exp ((2 : ℝ) • Y)‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  let A₁ := X + Y; let A₂ := -X + Y
  let F₁ : ℝ → 𝒜 := fun s => exp (s • A₁) * exp (s • A₂)
  let M₁ : ℝ → 𝒜 := fun s => A₁ + exp (s • A₁) * A₂ * exp (-s • A₁)
  have hA₁ : A₁ ∈ skewAdjoint 𝒜 := add_mem hX hY
  have hA₂ : A₂ ∈ skewAdjoint 𝒜 := add_mem (neg_mem hX) hY
  have hM₁_cont : Continuous M₁ := by dsimp [M₁]; fun_prop
  have hM₁_skew : ∀ s, M₁ s ∈ skewAdjoint 𝒜 := fun s => by
    refine add_mem hA₁ ?_; rw [skewAdjoint.mem_iff, star_mul, star_mul]
    have hinv : ∀ z ∈ skewAdjoint 𝒜, star (exp z) = exp (-z) := fun z hz =>
      left_inv_eq_right_inv (Unitary.mem_iff.mp (exp_mem_unitary_of_skewAdjoint hz)).1
        (by rw [← exp_add_of_commute (Commute.refl z).neg_right, add_neg_cancel, exp_zero])
    rw [show star (exp (s • A₁)) = exp (-s • A₁) by
      simpa [neg_smul] using hinv _ (smul_mem_skewAdjoint hA₁),
      show star (exp (-s • A₁)) = exp (s • A₁) by
      simpa [neg_smul] using hinv _ (smul_mem_skewAdjoint (r := -s) hA₁),
      skewAdjoint.mem_iff.mp hA₂]; noncomm_ring
  have hF₁_deriv : ∀ s, HasDerivAt F₁ (M₁ s * F₁ s) s := fun s => by
    refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) A₁ s).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A₂ s)).congr_deriv ?_
    have hinv : exp (-s • A₁) * exp (s • A₁) = 1 := by
      rw [neg_smul, ← exp_add_of_commute (Commute.refl (s • A₁)).neg_left,
        neg_add_cancel, exp_zero]
    calc A₁ * exp (s • A₁) * exp (s • A₂) + exp (s • A₁) * (A₂ * exp (s • A₂))
        = A₁ * (exp (s • A₁) * exp (s • A₂)) +
          exp (s • A₁) * A₂ * (exp (-s • A₁) * exp (s • A₁)) * exp (s • A₂) := by
          rw [hinv]; noncomm_ring
      _ = M₁ s * F₁ s := by dsimp [M₁, F₁]; noncomm_ring
  have hivp := unitary_ivp_diff_norm_le hM₁_cont continuous_const hM₁_skew
    (fun _ => smul_mem_skewAdjoint hY) hF₁_deriv (by simp [F₁])
    (fun s => hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((2 : ℝ) • Y) s) (by simp) zero_le_one
  simp only [F₁, one_smul] at hivp
  refine hivp.trans ((intervalIntegral.integral_mono_on zero_le_one
    ((hM₁_cont.sub continuous_const).norm.intervalIntegrable 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1 : IntervalIntegrable (fun s : ℝ =>
      s * (4 * ‖X‖ * ‖Y‖)) volume 0 1) fun s hs => ?_).trans_eq ?_)
  · have hdiff : M₁ s - (2 : ℝ) • Y = s • taylorAdRemainder 1 s A₁ A₂ := by
      dsimp only [M₁]; rw [show (2 : ℝ) • Y = A₁ + A₂ by dsimp [A₁, A₂]; module,
        exp_smul_mul_exp_neg_smul_eq (n := 1) le_rfl s A₁ A₂]
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_smul, adPow_zero, pow_one]; abel
    have hcomm : adPow A₁ 1 A₂ = (2 : ℝ) • (X * Y - Y * X) := by
      dsimp only [A₁, A₂]; rw [adPow_succ, adPow_zero]; simp only [mul_add, add_mul, mul_neg,
        neg_mul, sub_eq_add_neg]; module
    have hcomm_norm : ‖adPow A₁ 1 A₂‖ ≤ 4 * ‖X‖ * ‖Y‖ := by
      rw [hcomm, norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc 2 * ‖X * Y - Y * X‖ ≤ 2 * (‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖) := mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) zero_le_two
        _ = 4 * ‖X‖ * ‖Y‖ := by ring
    simp only [Pi.sub_apply]; rw [hdiff, norm_smul, Real.norm_of_nonneg hs.1]
    have hrem := norm_taylorAdRemainder_le le_rfl s hA₁ A₂
    simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul] at hrem
    exact mul_le_mul_of_nonneg_left (hrem.trans hcomm_norm) hs.1
  · rw [intervalIntegral.integral_mul_const, show (fun s : ℝ => s) = (fun s : ℝ => s ^ 1) by
      ext s; simp, integral_pow]; norm_num; ring

/-- **General even-vanishing theorem (`BBCHZ.tex:697, 719`)**:
For skew-adjoint operators `A, B` in a complete real C⋆-algebra and every `k ≥ 1`,
`symBchW (2 * k) A B = 0`. -/
theorem symBchW_even_eq_zero {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜)
    (hB : B ∈ skewAdjoint 𝒜) : ∀ {k : ℕ}, 1 ≤ k → symBchW (2 * k) A B = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let n := 2 * k; have hn : 2 ≤ n := by omega
    obtain ⟨C₁, hC₁, hbd₁⟩ := multi_bch_order_bound (symGen_mem_skewAdjoint hA hB) hn
    obtain ⟨C₂, hC₂, hbd₂⟩ :=
      multi_bch_order_bound (symGen_mem_skewAdjoint (neg_mem hA) (neg_mem hB)) hn
    let K_X : ℝ := ∑ j ∈ Finset.Icc 1 (n - 1), ‖symBchW j A B‖
    let C_tot : ℝ := C₁ + C₂ + 2 * K_X * ‖symBchW n A B‖ + 4 * ‖symBchW n A B‖ ^ 2
    have hCtot : 0 ≤ C_tot := by
      have hKX : 0 ≤ K_X := Finset.sum_nonneg fun _ _ => norm_nonneg _; positivity
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        2 * t ^ n * ‖symBchW n A B‖ ≤ C_tot * t ^ (n + 1) := by
      intro t ht
      let X : 𝒜 := ∑ j ∈ Finset.Icc 1 (n - 1), t ^ j • symBchW j A B
      let Y : 𝒜 := t ^ n • symBchW n A B
      have hX_skew : X ∈ skewAdjoint 𝒜 :=
        sum_mem fun j _ => smul_mem_skewAdjoint (symBchW_mem_skewAdjoint hA hB j)
      have hY_skew : Y ∈ skewAdjoint 𝒜 := smul_mem_skewAdjoint (symBchW_mem_skewAdjoint hA hB n)
      have hnsucc : n = (n - 1) + 1 := by omega
      have hZ1 : multiBchTrunc n t (symGen A B) = X + Y := by
        rw [multiBchTrunc_apply, hnsucc, Finset.sum_Icc_succ_top (by omega)]
        simp only [← symBchW_eq_multiBchPhi, ← hnsucc]; rfl
      have hZ2 : multiBchTrunc n t (symGen (-A) (-B)) = -X + Y := by
        rw [multiBchTrunc_apply, hnsucc, Finset.sum_Icc_succ_top (by omega)]
        simp only [← symBchW_eq_multiBchPhi, ← hnsucc]
        have hsum_neg : ∑ j ∈ Finset.Icc 1 (n - 1), t ^ j • symBchW j (-A) (-B) = -X := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Icc] at hj; rw [symBchW_neg hj.1 A B]
          rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
          · have h0 := ih m (by omega) (by omega)
            rw [show j = 2 * m by omega, h0]; simp only [smul_zero, neg_zero]
          · rw [show (-1 : ℝ) ^ j = -1 by rw [hm, pow_add, pow_mul]; norm_num, neg_one_smul,
              smul_neg]
        have htop : t ^ n • symBchW n (-A) (-B) = Y := by
          rw [symBchW_neg (by omega) A B, show (-1 : ℝ) ^ n = 1 by
            rw [show n = 2 * k from rfl, pow_mul]; norm_num, one_smul]
        rw [hsum_neg, htop]
      have hG1 : expProd (symGen A B) t ∈ unitary 𝒜 := by
        rw [expProd_symGen]
        exact mul_mem (exp_mem_unitary_of_skewAdjoint (smul_mem_skewAdjoint hA))
          (mul_mem (exp_mem_unitary_of_skewAdjoint (smul_mem_skewAdjoint hB))
            (exp_mem_unitary_of_skewAdjoint (smul_mem_skewAdjoint hA)))
      have hE2 : exp (-X + Y) ∈ unitary 𝒜 :=
        exp_mem_unitary_of_skewAdjoint (add_mem (neg_mem hX_skew) hY_skew)
      have hprod1 : ‖exp (X + Y) * exp (-X + Y) - 1‖ ≤ (C₁ + C₂) * t ^ (n + 1) := by
        have h11 := hbd₁ t ht; have h22 := hbd₂ t ht; rw [hZ1] at h11; rw [hZ2] at h22
        calc ‖exp (X + Y) * exp (-X + Y) - 1‖
            = ‖(exp (X + Y) - expProd (symGen A B) t) * exp (-X + Y) +
                expProd (symGen A B) t * (exp (-X + Y) - expProd (symGen (-A) (-B)) t)‖ := by
              congr 1; rw [sub_mul, mul_sub, ← expProd_symGen_mul_neg A B t]; abel
          _ ≤ ‖(exp (X + Y) - expProd (symGen A B) t) * exp (-X + Y)‖ +
                ‖expProd (symGen A B) t * (exp (-X + Y) - expProd (symGen (-A) (-B)) t)‖ :=
              norm_add_le _ _
          _ = ‖expProd (symGen A B) t - exp (X + Y)‖ +
                ‖expProd (symGen (-A) (-B)) t - exp (-X + Y)‖ := by
              rw [CStarRing.norm_mul_mem_unitary _ hE2, CStarRing.norm_mem_unitary_mul _ hG1,
                norm_sub_rev (exp (X + Y)), norm_sub_rev (exp (-X + Y))]
          _ ≤ C₁ * t ^ (n + 1) + C₂ * t ^ (n + 1) := add_le_add h11 h22
          _ = (C₁ + C₂) * t ^ (n + 1) := by ring
      have hX_norm : ‖X‖ ≤ t * K_X := by
        calc ‖X‖ ≤ ∑ j ∈ Finset.Icc 1 (n - 1), ‖t ^ j • symBchW j A B‖ := norm_sum_le _ _
          _ = ∑ j ∈ Finset.Icc 1 (n - 1), t ^ j * ‖symBchW j A B‖ := Finset.sum_congr rfl
              fun j _ => by rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1 j)]
          _ ≤ ∑ j ∈ Finset.Icc 1 (n - 1), t * ‖symBchW j A B‖ := Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_right (pow_le_of_le_one ht.1 ht.2
                (by have := (Finset.mem_Icc.mp hj).1; omega)) (norm_nonneg _)
          _ = t * K_X := by rw [← Finset.mul_sum]
      have hY_norm : ‖Y‖ = t ^ n * ‖symBchW n A B‖ := by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1 n)]
      have hprod2 : ‖exp (X + Y) * exp (-X + Y) - exp ((2 : ℝ) • Y)‖ ≤
          (2 * K_X * ‖symBchW n A B‖) * t ^ (n + 1) := by
        refine (norm_exp_mul_exp_sub_exp_two_smul_le hX_skew hY_skew).trans ?_
        calc 2 * ‖X‖ * ‖Y‖ ≤ 2 * (t * K_X) * (t ^ n * ‖symBchW n A B‖) := by
              rw [hY_norm]; exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hX_norm zero_le_two)
                (mul_nonneg (pow_nonneg ht.1 _) (norm_nonneg _))
          _ = (2 * K_X * ‖symBchW n A B‖) * t ^ (n + 1) := by rw [pow_succ]; ring
      have htwoY : ‖exp ((2 : ℝ) • Y) - (1 + (2 : ℝ) • Y)‖ ≤
          (4 * ‖symBchW n A B‖ ^ 2) * t ^ (n + 1) := by
        refine (norm_exp_sub_one_sub_id_le (smul_mem_skewAdjoint hY_skew)).trans ?_
        rw [norm_smul, Real.norm_of_nonneg zero_le_two, hY_norm, mul_pow, mul_pow, ← pow_mul]
        exact (by ring : 2 ^ 2 * (t ^ (n * 2) * ‖symBchW n A B‖ ^ 2) =
          (4 * ‖symBchW n A B‖ ^ 2) * t ^ (n * 2)) ▸ mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ht.1 ht.2 (by omega)) (by positivity)
      have htri : ‖(2 : ℝ) • Y‖ ≤ ‖exp ((2 : ℝ) • Y) - 1‖ +
          ‖exp ((2 : ℝ) • Y) - (1 + (2 : ℝ) • Y)‖ := by
        conv_lhs => rw [show (2 : ℝ) • Y = (exp ((2 : ℝ) • Y) - 1) -
          (exp ((2 : ℝ) • Y) - (1 + (2 : ℝ) • Y)) by abel]
        exact norm_sub_le _ _
      have hexp1 : ‖exp ((2 : ℝ) • Y) - 1‖ ≤ ‖exp (X + Y) * exp (-X + Y) - 1‖ +
          ‖exp (X + Y) * exp (-X + Y) - exp ((2 : ℝ) • Y)‖ := by
        conv_lhs => rw [show exp ((2 : ℝ) • Y) - 1 = (exp (X + Y) * exp (-X + Y) - 1) -
          (exp (X + Y) * exp (-X + Y) - exp ((2 : ℝ) • Y)) by abel]
        exact norm_sub_le _ _
      have h2Y_norm : ‖(2 : ℝ) • Y‖ = 2 * t ^ n * ‖symBchW n A B‖ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two, hY_norm]; ring
      linarith
    by_contra hne; have hpos : 0 < ‖symBchW n A B‖ := norm_pos_iff.mpr hne
    let t₀ : ℝ := min (1 : ℝ) (‖symBchW n A B‖ / (C_tot + 1))
    have ht₀_pos : 0 < t₀ := lt_min one_pos (div_pos hpos (by linarith))
    have hbd := hbound t₀ ⟨ht₀_pos.le, min_le_left _ _⟩; rw [pow_succ, ← mul_assoc] at hbd
    have hlin : 2 * ‖symBchW n A B‖ ≤ C_tot * t₀ := le_of_mul_le_mul_right
      (by linarith : (2 * ‖symBchW n A B‖) * t₀ ^ n ≤ (C_tot * t₀) * t₀ ^ n) (pow_pos ht₀_pos n)
    have hcontra : C_tot * t₀ ≤ C_tot * (‖symBchW n A B‖ / (C_tot + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hCtot
    have hcontra2 : C_tot * (‖symBchW n A B‖ / (C_tot + 1)) < ‖symBchW n A B‖ := by
      have := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (lt_add_one C_tot)) hpos
      rw [mul_div_assoc', ← div_mul_eq_mul_div]; linarith
    linarith

end EvenVanishing

section TruncationAndGeneralBound

/-- Truncated symmetric BCH series `W^{[p]}(tA, tB) = ∑_{j=1}^p t^j W_j(A, B)`
(`BBCHZ.tex:712, 721`). -/
noncomputable def symBchTrunc {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (p : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 := ∑ j ∈ Finset.Icc 1 p, t ^ j • symBchW j A B

/-- Definitional equation for `symBchTrunc`. -/
theorem symBchTrunc_def {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (p : ℕ) (t : ℝ) (A B : 𝒜) :
    symBchTrunc p t A B = ∑ j ∈ Finset.Icc 1 p, t ^ j • symBchW j A B := by rw [symBchTrunc]

/-- Evaluation equation for `symBchTrunc`. -/
@[simp]
theorem symBchTrunc_apply {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (p : ℕ) (t : ℝ) (A B : 𝒜) :
    symBchTrunc p t A B = ∑ j ∈ Finset.Icc 1 p, t ^ j • symBchW j A B := by rw [symBchTrunc_def]

/-- Formal `t`-derivative `\dot{W}^{[p]}(tA, tB) = ∑_{j=1}^p j t^{j-1} W_j(A, B)`. -/
noncomputable def symBchTruncDeriv {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (p : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  ∑ j ∈ Finset.Icc 1 p, ((j : ℝ) * t ^ (j - 1)) • symBchW j A B

/-- Definitional equation for `symBchTruncDeriv`. -/
theorem symBchTruncDeriv_def {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (p : ℕ) (t : ℝ) (A B : 𝒜) :
    symBchTruncDeriv p t A B =
      ∑ j ∈ Finset.Icc 1 p, ((j : ℝ) * t ^ (j - 1)) • symBchW j A B := by rw [symBchTruncDeriv]

/-- Evaluation equation for `symBchTruncDeriv`. -/
@[simp]
theorem symBchTruncDeriv_apply {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (p : ℕ) (t : ℝ) (A B : 𝒜) :
    symBchTruncDeriv p t A B =
      ∑ j ∈ Finset.Icc 1 p, ((j : ℝ) * t ^ (j - 1)) • symBchW j A B := by
  rw [symBchTruncDeriv_def]

/-- Equivalence between `symBchTrunc` and `multiBchTrunc` on `symGen A B`. -/
theorem symBchTrunc_eq_multiBchTrunc {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (p : ℕ) (t : ℝ) (A B : 𝒜) : symBchTrunc p t A B = multiBchTrunc p t (symGen A B) := by
  rw [symBchTrunc_apply, multiBchTrunc_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [symBchW_eq_multiBchPhi]

/-- Equivalence between `symBchTruncDeriv` and `multiBchTruncDeriv` on `symGen A B`. -/
theorem symBchTruncDeriv_eq_multiBchTruncDeriv {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (p : ℕ) (t : ℝ) (A B : 𝒜) :
    symBchTruncDeriv p t A B = multiBchTruncDeriv p t (symGen A B) := by
  rw [symBchTruncDeriv_apply, multiBchTruncDeriv_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [symBchW_eq_multiBchPhi]

/-- First-order symmetric truncation `W^{[1]}(tA, tB) = t • (A + B)`. -/
theorem symBchTrunc_one {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (t : ℝ) (A B : 𝒜) :
    symBchTrunc 1 t A B = t • (A + B) := by
  rw [symBchTrunc_apply, Finset.Icc_self, Finset.sum_singleton, pow_one, symBchW_one]

/-- Second-order symmetric truncation coincides with `W^{[1]}(tA, tB) = t • (A + B)`. -/
theorem symBchTrunc_two {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (t : ℝ) (A B : 𝒜) :
    symBchTrunc 2 t A B = t • (A + B) := by
  rw [symBchTrunc_apply, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    pow_one, symBchW_one, symBchW_two, smul_zero, add_zero]

/-- Derivative of the second-order symmetric truncation equals `A + B`. -/
theorem symBchTruncDeriv_two {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (t : ℝ) (A B : 𝒜) :
    symBchTruncDeriv 2 t A B = A + B := by
  rw [symBchTruncDeriv_apply, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    symBchW_one, symBchW_two, smul_zero, add_zero]; simp

/-- For odd `p` and skew-adjoint `A, B`, `W^{[p+1]}(tA, tB) = W^{[p]}(tA, tB)`
(`BBCHZ.tex:721`). -/
theorem symBchTrunc_succ_of_odd {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {p : ℕ} (hp : p % 2 = 1)
    {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) (t : ℝ) :
    symBchTrunc (p + 1) t A B = symBchTrunc p t A B := by
  rw [symBchTrunc_apply, symBchTrunc_apply, Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1),
    show p + 1 = 2 * (p / 2 + 1) by omega, symBchW_even_eq_zero hA hB (by omega), smul_zero,
    add_zero]

/-- For odd `p` and skew-adjoint `A, B`, `\dot{W}^{[p+1]}(tA, tB) = \dot{W}^{[p]}(tA, tB)`. -/
theorem symBchTruncDeriv_succ_of_odd {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {p : ℕ} (hp : p % 2 = 1)
    {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) (t : ℝ) :
    symBchTruncDeriv (p + 1) t A B = symBchTruncDeriv p t A B := by
  rw [symBchTruncDeriv_apply, symBchTruncDeriv_apply,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1), show p + 1 = 2 * (p / 2 + 1) by omega,
    symBchW_even_eq_zero hA hB (by omega), smul_zero, add_zero]

/-- **Strang splitting error bound (`p = 1`, `BBCHZ.tex:723-737`)**:
`‖exp((t/2) A) exp(t B) exp((t/2) A) - exp(t (A + B))‖ ≤`
`(t^3 / 24) ‖[A, [A, B]]‖ + (t^3 / 12) ‖[B, [A, B]]‖`. -/
theorem sym_bch_strang_bound {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜)
    (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A) - exp (t • (A + B))‖ ≤
      (t ^ 3 / 24) * ‖adPow A 2 B‖ + (t ^ 3 / 12) * ‖adPow B 1 (A * B - B * A)‖ := by
  have hgen := multi_bch_general_bound (symGen_mem_skewAdjoint hA hB) (m := 2) le_rfl ht
  rw [expProd_symGen, ← mul_assoc, ← symBchTrunc_eq_multiBchTrunc, symBchTrunc_two] at hgen
  refine hgen.trans_eq ?_
  have had0 : ∀ s : ℝ,
      adPow (multiBchTrunc 2 s (symGen A B)) (2 - 1) (multiBchTruncDeriv 2 s (symGen A B)) = 0 :=
    fun s => by
      rw [← symBchTrunc_eq_multiBchTrunc, ← symBchTruncDeriv_eq_multiBchTruncDeriv,
        symBchTrunc_two, symBchTruncDeriv_two, show 2 - 1 = 1 by rfl, adPow_succ, adPow_zero,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_self]
  simp_rw [multiBchResidual_two, norm_zero, intervalIntegral.integral_zero, zero_add, had0,
    norm_zero, intervalIntegral.integral_zero, mul_zero, zero_add]
  let F : (k : ℕ) → k ∈ Finset.Icc 2 3 → ℝ := fun k hk => ∫ σ in (0 : ℝ)..1,
    ‖∑ n ∈ Finset.Icc 1 2, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
      adPow (symGen A B ⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩) n
        (multiCPrefix (symGen A B) (k - 1) (by have := Finset.mem_Icc.mp hk; omega) (2 - n))‖
  change (t ^ (2 + 1) / ((2 + 1 : ℕ) : ℝ)) * ∑ k ∈ (Finset.Icc 2 3).attach, F k.1 k.2 = _
  rw [sum_attach_Icc_two_succ 1 F, sum_attach_Icc_two_succ 0 (fun k hk => F k (by
    have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
    show (Finset.Icc 2 1).attach = ∅ by decide, Finset.sum_empty, zero_add]
  have hk2 : F 2 (by decide) = (1 / 4 : ℝ) * ‖adPow B 1 (A * B - B * A)‖ := by
    have hcongr : ∀ σ : ℝ,
        (∑ n ∈ Finset.Icc 1 2, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
          adPow (symGen A B ⟨2 - 1, by decide⟩) n
            (multiCPrefix (symGen A B) (2 - 1) (by decide) (2 - n))) =
        (σ / 2 : ℝ) • (-adPow B 1 (A * B - B * A)) := fun σ => by
      rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
      have h0 : multiCPrefix (symGen A B) (2 - 1) (by decide) (2 - 1) = 0 := by
        rw [multiCPrefix_apply, multiC_one_len]; rfl
      have h1 : multiCPrefix (symGen A B) (2 - 1) (by decide) (2 - 2) = (1 / 2 : ℝ) • A := by
        rw [multiCPrefix_apply, multiC_one_len]; simp
      have hs1 : symGen A B ⟨2 - 1, by decide⟩ = B := by rw [symGen_apply]; rfl
      rw [h0, h1, hs1]
      simp only [adPow_zero_right, smul_zero, zero_add]
      simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one, adPow_succ,
        adPow_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_sub, sub_mul, mul_assoc]
      module
    dsimp only [F]; simp_rw [hcongr]
    have hnorm : (∫ σ in (0 : ℝ)..1, ‖(σ / 2 : ℝ) • (-adPow B 1 (A * B - B * A))‖) =
        ∫ σ in (0 : ℝ)..1, (σ / 2) * ‖adPow B 1 (A * B - B * A)‖ :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards with σ hσ; rw [Set.uIoc_of_le zero_le_one] at hσ
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hσ.1.le zero_le_two)])
    rw [hnorm, intervalIntegral.integral_mul_const]
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
    rw [show (fun x : ℝ => x) = (fun x : ℝ => x ^ 1) by ext x; simp, integral_pow]; norm_num
  have hk3 : F 3 (by decide) = (1 / 8 : ℝ) * ‖adPow A 2 B‖ := by
    have hcongr : ∀ σ : ℝ,
        (∑ n ∈ Finset.Icc 1 2, (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
          adPow (symGen A B ⟨3 - 1, by decide⟩) n
            (multiCPrefix (symGen A B) (3 - 1) (by decide) (2 - n))) =
        ((σ - 1) / 4 : ℝ) • adPow A 2 B := fun σ => by
      rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
      have hfun : (fun i : Fin 2 => symGen A B ⟨i.1, by omega⟩) = Fin.init (symGen A B) := by
        ext i; fin_cases i <;> rfl
      have hc0 : multiCPrefix (symGen A B) (3 - 1) (by decide) (2 - 2) = (1 / 2 : ℝ) • A + B := by
        rw [multiCPrefix_apply, hfun]; exact (multiC_symGen_init A B).1
      have hc1 : multiCPrefix (symGen A B) (3 - 1) (by decide) (2 - 1) =
          (1 / 2 : ℝ) • (B * A - A * B) := by
        rw [multiCPrefix_apply, hfun]
        simpa [adPow_succ, adPow_zero] using (multiC_symGen_init A B).2 1 le_rfl
      have hs2 : symGen A B ⟨3 - 1, by decide⟩ = (1 / 2 : ℝ) • A := by rw [symGen_apply]; rfl
      rw [hc0, hc1, hs2]
      simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
        Nat.reduceSub, pow_one, Nat.factorial_one, adPow_succ, adPow_zero, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; module
    dsimp only [F]; simp_rw [hcongr]
    have hnorm : (∫ σ in (0 : ℝ)..1, ‖((σ - 1) / 4 : ℝ) • adPow A 2 B‖) =
        ∫ σ in (0 : ℝ)..1, ((1 - σ) / 4) * ‖adPow A 2 B‖ :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards with σ hσ; rw [Set.uIoc_of_le zero_le_one] at hσ
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hσ.2) (by norm_num))]
        congr 1; ring)
    rw [hnorm, intervalIntegral.integral_mul_const]
    have hint : (∫ σ in (0 : ℝ)..1, (1 - σ) / 4) = 1 / 8 := by
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x / 4) 1, sub_self, sub_zero]
      simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const,
        show (fun x : ℝ => x) = (fun x : ℝ => x ^ 1) by ext x; simp, integral_pow]; norm_num
    rw [hint]
  rw [hk2, hk3]; norm_num; ring

/-- **Theorem 3 (`\label{th:sym}`, `BBCHZ.tex:741-757`)**:
General a posteriori error bound for the order-`p` (`p ≥ 1` odd) truncated symmetric BCH formula
for skew-adjoint operators `A, B`, using `A₁ = A₃ = (1 / 2) • A, A₂ = B` in `\eqref{recur_C}`. -/
theorem sym_bch_general_bound {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {p : ℕ} (hp1 : 1 ≤ p) (hp_odd : p % 2 = 1)
    {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A) - exp (symBchTrunc p t A B)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖multiBchResidual (p + 1) s (symGen A B)‖) +
        (1 / ((p + 1)! : ℝ)) * (∫ s in (0 : ℝ)..t,
          ‖adPow (symBchTrunc (p + 1) s A B) p (symBchTruncDeriv (p + 1) s A B)‖) +
        (t ^ (p + 2) / ((p + 2 : ℕ) : ℝ)) *
          ((1 / (2 * ((p + 1)! : ℝ))) * ‖adPow B (p + 1) A‖ +
            ∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 (p + 1),
              (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
                adPow ((1 / 2 : ℝ) • A) n
                  (multiCPrefix (symGen A B) 2 (by decide) (p + 1 - n))‖) := by
  have hgen := multi_bch_general_bound (symGen_mem_skewAdjoint hA hB) (m := p + 1) (by omega) ht
  rw [expProd_symGen, ← mul_assoc, ← symBchTrunc_eq_multiBchTrunc,
    symBchTrunc_succ_of_odd hp_odd hA hB t] at hgen
  refine hgen.trans_eq ?_
  have had_congr : (∫ s in (0 : ℝ)..t,
      ‖adPow (multiBchTrunc (p + 1) s (symGen A B)) (p + 1 - 1)
        (multiBchTruncDeriv (p + 1) s (symGen A B))‖) =
      ∫ s in (0 : ℝ)..t,
        ‖adPow (symBchTrunc (p + 1) s A B) p (symBchTruncDeriv (p + 1) s A B)‖ :=
    intervalIntegral.integral_congr fun s _ => by
      rw [← symBchTrunc_eq_multiBchTrunc, ← symBchTruncDeriv_eq_multiBchTruncDeriv,
        Nat.add_sub_cancel]
  rw [had_congr]; congr 1; rw [show p + 1 + 1 = p + 2 by omega]; congr 1
  let F : (k : ℕ) → k ∈ Finset.Icc 2 3 → ℝ := fun k hk => ∫ σ in (0 : ℝ)..1,
    ‖∑ n ∈ Finset.Icc 1 (p + 1), (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
      adPow (symGen A B ⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩) n
        (multiCPrefix (symGen A B) (k - 1) (by have := Finset.mem_Icc.mp hk; omega)
          (p + 1 - n))‖
  change (∑ k ∈ (Finset.Icc 2 3).attach, F k.1 k.2) = _
  rw [sum_attach_Icc_two_succ 1 F, sum_attach_Icc_two_succ 0 (fun k hk => F k (by
    have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
    show (Finset.Icc 2 1).attach = ∅ by decide, Finset.sum_empty, zero_add]
  have hk2_eq : F 2 (by decide) = (1 / (2 * ((p + 1)! : ℝ))) * ‖adPow B (p + 1) A‖ := by
    have htwo := multi_bch_two_operators_integral_eq B ((1 / 2 : ℝ) • A) (m := p + 1) (by omega)
    have hprefix : (fun i : Fin (2 - 1) => symGen A B ⟨i.1, by omega⟩) =
        fun i : Fin (2 - 1) => ![(1 / 2 : ℝ) • A, B] ⟨i.1, by omega⟩ := by
      ext i; fin_cases i; simp
    have hs1 : symGen A B ⟨2 - 1, by decide⟩ = ![(1 / 2 : ℝ) • A, B] ⟨2 - 1, by decide⟩ := by
      rw [symGen_apply]; rfl
    have heq_int : F 2 (by decide) = ∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 (p + 1),
        (σ ^ (n - 1) / ((n - 1)! : ℝ)) • adPow (![(1 / 2 : ℝ) • A, B] ⟨2 - 1, by omega⟩) n
          (multiCPrefix ![(1 / 2 : ℝ) • A, B] (2 - 1) (by omega) (p + 1 - n))‖ :=
      intervalIntegral.integral_congr fun σ _ => congrArg norm (Finset.sum_congr rfl fun n _ => by
        rw [multiCPrefix_apply, multiCPrefix_apply, hprefix, hs1])
    rw [heq_int, htwo, adPow_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have hk3_eq : F 3 (by decide) = ∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 (p + 1),
      (σ ^ (n - 1) / ((n - 1)! : ℝ)) • adPow ((1 / 2 : ℝ) • A) n
        (multiCPrefix (symGen A B) 2 (by decide) (p + 1 - n))‖ :=
    intervalIntegral.integral_congr fun σ _ => congrArg norm (Finset.sum_congr rfl fun n _ => by
      have hs2 : symGen A B ⟨3 - 1, by decide⟩ = (1 / 2 : ℝ) • A := by rw [symGen_apply]; rfl
      rw [hs2])
  rw [hk2_eq, hk3_eq]

end TruncationAndGeneralBound

end Papers.arxiv_2607_07692
