module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.RotatedHermiticity
public import Papers.arxiv_2603_21325.RotatedSymmetry
public import Papers.arxiv_2603_21325.WaveFunctions

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case-1 Statement Discrepancy Counterexamples for `arXiv:2603.21325v2`

Explicit, `sorry`-free operator inequalities and eigenstate counterexamples under standard Lean
axioms refuting printed typographical discrepancies in `dynCoul-archiv-final.tex`
(`arXiv:2603.21325v2`): `\eqref{Agamma}`, `\eqref{comLL}`, `\eqref{crosLL}`, `\eqref{crosLLt}`,
`\eqref{comLA}`, `\eqref{H-cas}`, `\eqref{Theta}`, `\eqref{Asig}`, `\eqref{comLAs}`,
`\eqref{comLLgen}`, `\eqref{comLLgen'}`, `\eqref{AalSq}`, `\eqref{bA}`, and Appendix A/B
(`1470, 1496, 1595`).
-/

namespace Papers.arxiv_2603_21325
public section
open scoped ContDiff

/-! ### Private Evaluation Helpers -/

private noncomputable def pt2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
private noncomputable def pt3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 3, 6]
private lemma pt2_0 : pt2 0 = 3 := rfl
private lemma pt2_1 : pt2 1 = 4 := rfl
private lemma pt3_0 : pt3 0 = 2 := rfl
private lemma pt3_1 : pt3 1 = 3 := rfl
private lemma pt3_2 : pt3 2 = 6 := rfl

private lemma pt2_mem : pt2 ∈ regDomain 2 := by
  rw [mem_regDomain_iff]
  refine ⟨fun h ↦ by simpa [pt2_0] using congrFun (congrArg WithLp.ofLp h) 0, fun i j _ ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [pt2_0, pt2_1]

private lemma pt3_mem : pt3 ∈ regDomain 3 := by
  rw [mem_regDomain_iff]
  refine ⟨fun h ↦ by simpa [pt3_0] using congrFun (congrArg WithLp.ofLp h) 0, fun i j _ ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [pt3_0, pt3_1, pt3_2]

private lemma norm_pt2 : ‖pt2‖ = 5 := by
  have h : ‖pt2‖ ^ 2 = 5 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [pt2_0, pt2_1]; norm_num
  nlinarith [norm_nonneg pt2]

private lemma norm_pt3 : ‖pt3‖ = 7 := by
  have h : ‖pt3‖ ^ 2 = 7 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [pt3_0, pt3_1, pt3_2]; norm_num
  nlinarith [norm_nonneg pt3]

private lemma op_ne_zero_of_apply {N : ℕ} {A : Op N} {f : RegFun N}
    {x : EuclideanSpace ℝ (Fin N)} (h : (A f).extend x ≠ 0) : A ≠ 0 :=
  fun h0 ↦ h (by simp [h0])

private lemma swapOp_one {N : ℕ} (i j : Fin N) : swapOp (N := N) i j 1 = 1 := by
  apply RegFun.ext_mem; intro x hx
  rw [swapOp_apply, RegFun.extend_one_of_mem (mem_regDomain_swapVec hx i j),
    RegFun.extend_one_of_mem hx]

private lemma dunklMomOp_one_apply {N : ℕ} (g : ℝ) (i : Fin N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (dunklMomOp g i (1 : RegFun N)).extend x =
      Complex.I * (g : ℂ) * ∑ j ∈ Finset.univ.erase i, ((x i - x j : ℝ)⁻¹ : ℂ) := by
  have hev (s : Finset (Fin N)) (F : Fin N → RegFun N) :
      (∑ k ∈ s, F k).extend x = ∑ k ∈ s, (F k).extend x :=
    map_sum (⟨⟨fun f : RegFun N ↦ f.extend x, RegFun.extend_zero x⟩,
      fun f₁ f₂ ↦ RegFun.extend_add f₁ f₂ x⟩ : RegFun N →+ ℂ) F s
  rw [dunklMomOp_def, LinearMap.smul_apply, RegFun.extend_smul, dunklOp_def, LinearMap.sub_apply,
    RegFun.extend_sub, pderivOp_one, RegFun.extend_zero, zero_sub, LinearMap.smul_apply,
    RegFun.extend_smul, LinearMap.sum_apply, hev, Finset.sum_congr rfl fun j hj ↦ by
      rw [mul_apply_eq_comp, swapOp_one, invDiffOp_apply_of_mem (Finset.mem_erase.mp hj).1.symm 1
        hx, RegFun.extend_one_of_mem hx, mul_one]]; ring

private lemma dunklMomOp_one_pt2_vals :
    (dunklMomOp (N := 2) 1 0 (1 : RegFun 2)).extend pt2 = -Complex.I ∧
      (dunklMomOp (N := 2) 1 1 (1 : RegFun 2)).extend pt2 = Complex.I := by
  refine ⟨?_, ?_⟩ <;> [rw [dunklMomOp_one_apply 1 0 pt2_mem,
    show Finset.univ.erase (0 : Fin 2) = {1} by decide]; rw [dunklMomOp_one_apply 1 1 pt2_mem,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide]] <;>
    (rw [Finset.sum_singleton]; norm_num [pt2_0, pt2_1])

private lemma dunklMomOp_cj_mul {N : ℕ} (g : ℝ) (i : Fin N) (P : MvPolynomial (Fin N) ℂ) :
    dunklMomOp g i (calogeroJastrowFun N g * mvPolyRegFun N P) = calogeroJastrowFun N g *
      mvPolyRegFun N ((-Complex.I) • MvPolynomial.dunklOp N (g : ℂ) i P) := by
  rw [dunklMomOp_def, LinearMap.smul_apply, ← calogeroJastrowOp_apply, ← mul_apply_eq_comp,
    dunklOp_mul_calogeroJastrowOp, mul_apply_eq_comp, calogeroJastrowOp_apply,
    dunklPrimeOp_mvPolyRegFun, mvPolyRegFun_smul, mul_smul_comm]

private lemma dunklMomOp_cj (N : ℕ) (g : ℝ) (i : Fin N) :
    dunklMomOp g i (calogeroJastrowFun N g) = 0 := by
  have h := dunklMomOp_cj_mul g i (1 : MvPolynomial (Fin N) ℂ)
  rwa [mvPolyRegFun_one, mul_one, show (1 : MvPolynomial (Fin N) ℂ) = MvPolynomial.C 1 by simp,
    MvPolynomial.dunklOp_C, smul_zero, mvPolyRegFun_zero, mul_zero] at h

private lemma momSqOp_cj (N : ℕ) (g : ℝ) : momSqOp N g (calogeroJastrowFun N g) = 0 := by
  rw [momSqOp_def, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_apply_eq_comp, dunklMomOp_cj, map_zero]

private lemma swapOp_cj (N : ℕ) (g : ℝ) (i j : Fin N) :
    swapOp i j (calogeroJastrowFun N g) = calogeroJastrowFun N g := by
  rw [swapOp_def, permOp_calogeroJastrowFun]

private lemma exchangeSumOp_2_1_apply (u : RegFun 2) :
    exchangeSumOp 2 1 u = (-1 : ℂ) • swapOp 0 1 u := by
  rw [exchangeSumOp_def, LinearMap.smul_apply, LinearMap.sum_apply, Fin.sum_univ_two,
    show Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} by decide,
    show Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ by decide,
    Finset.sum_singleton, Finset.sum_empty, LinearMap.zero_apply, add_zero]; norm_num

private lemma exchangeSumOp_2_1_cj :
    exchangeSumOp 2 1 (calogeroJastrowFun 2 1) = (-1 : ℂ) • calogeroJastrowFun 2 1 := by
  rw [exchangeSumOp_2_1_apply, swapOp_cj]

private lemma exchangeMatOp_2_1_vals {u : RegFun 2} (h10 : swapOp (N := 2) 1 0 u = u) :
    exchangeMatOp (N := 2) 1 1 1 u = (2 : ℂ) • u ∧
      exchangeMatOp (N := 2) 1 0 1 u = (-1 : ℂ) • u := by
  have h01 : swapOp (N := 2) 0 1 u = u := by
    rw [swapOp_def, Equiv.swap_comm, ← swapOp_def]; exact h10
  refine ⟨?_, ?_⟩
  · rw [exchangeMatOp_def, ite_eq_left rfl, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
      Finset.sum_singleton, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, h10]
    simp [two_smul]
  · rw [exchangeMatOp_def, ite_eq_right (by decide : (0 : Fin 2) ≠ 1), LinearMap.smul_apply, h01]
    simp

private lemma dunklAngMomOp_cj_mul {N : ℕ} (g : ℝ) (i j : Fin N) (P : MvPolynomial (Fin N) ℂ) :
    dunklAngMomOp g i j (calogeroJastrowFun N g * mvPolyRegFun N P) = calogeroJastrowFun N g *
      mvPolyRegFun N ((-Complex.I) • (MvPolynomial.X i * MvPolynomial.dunklOp N (g : ℂ) j P -
        MvPolynomial.X j * MvPolynomial.dunklOp N (g : ℂ) i P)) := by
  have hc (a : Fin N) (Q : MvPolynomial (Fin N) ℂ) : coordOp a (calogeroJastrowFun N g *
      mvPolyRegFun N Q) = calogeroJastrowFun N g * mvPolyRegFun N (MvPolynomial.X a * Q) := by
    rw [← coordOp_mvPolyRegFun]; apply RegFun.ext_mem; intro x _; simp; ring
  rw [dunklAngMomOp_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    dunklMomOp_cj_mul, dunklMomOp_cj_mul, hc, hc, mul_smul_comm, mul_smul_comm, ← mul_sub,
    ← mvPolyRegFun_sub, ← smul_sub]

private lemma exchangeMatOp_cj_mul {N : ℕ} (g : ℝ) (i j : Fin N) (P : MvPolynomial (Fin N) ℂ) :
    exchangeMatOp g i j (calogeroJastrowFun N g * mvPolyRegFun N P) =
      calogeroJastrowFun N g * mvPolyRegFun N (if i = j then
        P + (g : ℂ) • ∑ k ∈ Finset.univ.erase i, MvPolynomial.swapVar i k P
      else (-g : ℂ) • MvPolynomial.swapVar i j P) := by
  have hsw (a b : Fin N) : swapOp a b (calogeroJastrowFun N g * mvPolyRegFun N P) =
      calogeroJastrowFun N g * mvPolyRegFun N (MvPolynomial.swapVar a b P) := by
    rw [show swapOp a b (calogeroJastrowFun N g * mvPolyRegFun N P) = swapOp a b
      (calogeroJastrowFun N g) * swapOp a b (mvPolyRegFun N P) by
        apply RegFun.ext_mem; intro x _; simp,
      swapOp_cj, swapOp_mvPolyRegFun]
  rw [exchangeMatOp_def]; by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.smul_apply, LinearMap.sum_apply]; simp_rw [hsw]; rw [← Finset.mul_sum,
      ← mul_smul_comm, ← mul_add, ← mvPolyRegFun_sum, ← mvPolyRegFun_smul, ← mvPolyRegFun_add]
  · rw [ite_eq_right hij, ite_eq_right hij, LinearMap.smul_apply, hsw, ← mul_smul_comm,
      ← mvPolyRegFun_smul]

private lemma dunklAngMomOp_one_pt3_vals :
    (dunklAngMomOp (N := 3) 1 0 1 (1 : RegFun 3)).extend pt3 = (61 / 12 : ℂ) * Complex.I ∧
      (dunklAngMomOp (N := 3) 1 1 2 (1 : RegFun 3)).extend pt3 = (-9 / 4 : ℂ) * Complex.I ∧
      (dunklAngMomOp (N := 3) 1 0 2 (1 : RegFun 3)).extend pt3 = (26 / 3 : ℂ) * Complex.I ∧
      (dunklAngMomOp (N := 3) 1 2 0 (1 : RegFun 3)).extend pt3 = (-26 / 3 : ℂ) * Complex.I := by
  have hpt (a b : Fin 3) : (dunklAngMomOp (N := 3) 1 a b (1 : RegFun 3)).extend pt3 = Complex.I *
      ((pt3 a : ℂ) * ∑ k : Fin 3, ((pt3 b - pt3 k : ℝ)⁻¹ : ℂ) -
        (pt3 b : ℂ) * ∑ k : Fin 3, ((pt3 a - pt3 k : ℝ)⁻¹ : ℂ)) := by
    rw [dunklAngMomOp_def, LinearMap.sub_apply, RegFun.extend_sub, mul_apply_eq_comp,
      mul_apply_eq_comp, coordOp_apply, coordOp_apply, dunklMomOp_one_apply 1 b pt3_mem,
      dunklMomOp_one_apply 1 a pt3_mem]
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), sub_self, Complex.ofReal_zero,
      inv_zero, sub_zero, Complex.ofReal_one, mul_one]; ring
  have h02 : (dunklAngMomOp (N := 3) 1 0 2 (1 : RegFun 3)).extend pt3 =
      (26 / 3 : ℂ) * Complex.I := by
    rw [hpt, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [pt3_0, pt3_1, pt3_2]; ring
  have h20 : (dunklAngMomOp (N := 3) 1 2 0 (1 : RegFun 3)).extend pt3 =
      (-26 / 3 : ℂ) * Complex.I := by
    rw [dunklAngMomOp_antisymm, LinearMap.neg_apply, RegFun.extend_neg, h02]; ring
  refine ⟨?_, ?_, h02, h20⟩ <;>
    (rw [hpt, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [pt3_0, pt3_1, pt3_2]; ring)

private lemma exchangeMatOp_one_three_eq {a b : Fin 3} (hab : a = b) :
    exchangeMatOp (N := 3) 1 a b (1 : RegFun 3) = (3 : ℂ) • 1 := by
  subst hab; rw [exchangeMatOp_def, ite_eq_left rfl, LinearMap.add_apply, one_apply_eq_self,
    LinearMap.smul_apply, LinearMap.sum_apply, show (∑ k ∈ Finset.univ.erase a, swapOp a k
      (1 : RegFun 3)) = (2 : ℂ) • 1 by simp_rw [swapOp_one, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; norm_num [two_smul]]
  simp; module

private lemma exchangeMatOp_one_three_ne {a b : Fin 3} (hab : a ≠ b) :
    exchangeMatOp (N := 3) 1 a b (1 : RegFun 3) = (-1 : ℂ) • 1 := by
  rw [exchangeMatOp_def, ite_eq_right hab, LinearMap.smul_apply, swapOp_one]; simp

private lemma confGen3_2_mul_radPowFun (α : ℝ) :
    confGen3 2 (calogeroJastrowFun 2 1 * radPowFun 2 α) =
      -((Complex.I * (3 / 2 + (α : ℂ))) • (calogeroJastrowFun 2 1 * radPowFun 2 α)) := by
  have heul : eulerOp 2 (calogeroJastrowFun 2 1 * radPowFun 2 α) = (1 + (α : ℂ)) •
      (calogeroJastrowFun 2 1 * radPowFun 2 α) := by rw [eulerOp_calogeroJastrow_mul,
    eulerOp_radPowFun, calogeroCoupling_def, mul_smul_comm, ← add_smul]; congr 1; norm_num
  rw [confGen3_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, heul, ← add_smul, smul_smul, ← neg_smul]; congr 2; ring

private lemma confGen3_2_cj : confGen3 2 (calogeroJastrowFun 2 1) =
    -((Complex.I * (3 / 2 : ℂ)) • calogeroJastrowFun 2 1) := by
  have hc := confGen3_2_mul_radPowFun 0
  rw [show radPowFun 2 0 = 1 by
    apply RegFun.ext_mem; intro x hx
    rw [radPowFun_apply_of_mem 0 hx, Real.rpow_zero, Complex.ofReal_one,
      RegFun.extend_one_of_mem hx], mul_one] at hc
  norm_num at hc; exact hc

private lemma confGen3_2_dunklMomOp_1_0_cj_X0 : (confGen3 2 * dunklMomOp (N := 2) 1 0)
    (calogeroJastrowFun 2 1 * mvPolyRegFun 2 (MvPolynomial.X 0)) =
      (-3 : ℂ) • calogeroJastrowFun 2 1 := by
  have hdp : dunklMomOp (N := 2) 1 0
      (calogeroJastrowFun 2 1 * mvPolyRegFun 2 (MvPolynomial.X 0)) =
      (-2 * Complex.I) • calogeroJastrowFun 2 1 := by
    rw [dunklMomOp_cj_mul, MvPolynomial.dunklOp_X_self, MvPolynomial.C_eq_smul_one,
      mvPolyRegFun_smul, mvPolyRegFun_smul, mvPolyRegFun_one, mul_smul_comm, mul_smul_comm,
      mul_one, smul_smul]; congr 1; push_cast; ring
  rw [mul_apply_eq_comp, hdp, map_smul, confGen3_2_cj, smul_neg, smul_smul, ← neg_smul]; congr 1
  calc -((-2 * Complex.I) * (Complex.I * (3 / 2 : ℂ))) = 3 * (Complex.I * Complex.I) := by ring
    _ = -3 := by rw [Complex.I_mul_I]; ring

private lemma bA_diff_ne (A B : Op 2) (c₁ c₂ : ℂ) (hc : c₁ * 9 + c₂ * (-3) ≠ 0)
    (hdiff : A - B = c₁ • coordOp (N := 2) 0 + c₂ • (confGen3 2 * dunklMomOp 1 0)) : A ≠ B := by
  intro h; have hev := congrArg (fun T : Op 2 ↦
    (T (calogeroJastrowFun 2 1 * mvPolyRegFun 2 (MvPolynomial.X 0))).extend pt2) hdiff
  rw [LinearMap.sub_apply, RegFun.extend_sub, h, sub_self, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, RegFun.extend_add, RegFun.extend_smul,
    RegFun.extend_smul, coordOp_apply, RegFun.extend_mul, mvPolyRegFun_apply_of_mem _ pt2_mem,
    MvPolynomial.eval_X, pt2_0, confGen3_2_dunklMomOp_1_0_cj_X0, RegFun.extend_smul] at hev
  push_cast at hev
  exact (mul_eq_zero.mp (by linear_combination -hev : (c₁ * 9 + c₂ * (-3)) *
    (calogeroJastrowFun 2 1).extend pt2 = 0)).elim hc
    (calogeroJastrowFun_ne_zero_of_mem 1 pt2_mem)

/-! ### 1. `\eqref{Agamma}` (`dynCoul-archiv-final.tex:264`) -/

/-- Counterexample refuting printed `-(i/2)[\pi_i, S]` in `\eqref{Agamma}` (`264`). -/
theorem agamma_printed_not_conserved : commOp (coulombHam 2 1 1)
    (lrlVecOp 1 1 0 - Complex.I • commOp (dunklMomOp 1 0) (exchangeSumOp 2 1)) ≠ 0 := by
  have hc0 : commOp (coulombHam 2 1 1) (dunklMomOp 1 0) =
      Complex.I • (coordOp 0 * radPowOp 2 (-3)) := by
    have hm0 : commOp (momSqOp 2 1) (dunklMomOp 1 0) = 0 := by
      rw [momSqOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [← commOp_def, commOp_mul_left, commOp_dunklMomOp, mul_zero, zero_mul, add_zero]
    rw [coulombHam_def, commOp_sub_left, commOp_smul_left, commOp_smul_left, hm0, smul_zero,
      zero_sub, Complex.ofReal_one, one_smul, commOp_antisymm, commOp_dunklMomOp_radInvOp,
      neg_neg]
  have hc_comm : commOp (coulombHam 2 1 1) (commOp (dunklMomOp 1 0) (exchangeSumOp 2 1)) =
      Complex.I • commOp (coordOp 0 * radPowOp 2 (-3)) (exchangeSumOp 2 1) := by
    have hj := commOp_jacobi (coulombHam 2 1 1) (dunklMomOp 1 0) (exchangeSumOp 2 1)
    rwa [hc0, commOp_exchangeSumOp_coulombHam, show commOp (dunklMomOp (N := 2) 1 0) 0 = 0 by
      simp [commOp_def], add_zero, commOp_smul_right, commOp_antisymm (exchangeSumOp 2 1),
      smul_neg, ← sub_eq_add_neg, sub_eq_zero] at hj
  rw [commOp_sub_right, commOp_coulombHam_lrlVecOp, zero_sub, commOp_smul_right, hc_comm,
    smul_smul, ← neg_smul, show -(Complex.I * Complex.I) = (1 : ℂ) by rw [Complex.I_mul_I]; ring,
    one_smul]
  refine op_ne_zero_of_apply (f := (1 : RegFun 2)) (x := pt2) ?_
  have h5 : (((5 : ℝ) ^ (-3 : ℝ) : ℝ) : ℂ) = 1 / 125 := by
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hS2 : (exchangeSumOp 2 1 ((coordOp 0 * radPowOp 2 (-3) : Op 2) 1)).extend pt2 =
      -4 / 125 := by
    rw [exchangeSumOp_2_1_apply, RegFun.extend_smul, swapOp_apply, mul_apply_eq_comp,
      coordOp_apply, radPowOp_apply_of_mem (-3) 1 (mem_regDomain_swapVec pt2_mem 0 1),
      RegFun.extend_one_of_mem (mem_regDomain_swapVec pt2_mem 0 1), swapVec_apply,
      Equiv.swap_apply_left, norm_swapVec, norm_pt2, pt2_1, h5]; norm_num
  rw [commOp_apply, RegFun.extend_sub, exchangeSumOp_2_1_apply, swapOp_one, neg_one_smul, map_neg,
    RegFun.extend_neg, hS2, mul_apply_eq_comp, coordOp_apply, radPowOp_apply_of_mem (-3) 1 pt2_mem,
    RegFun.extend_one_of_mem pt2_mem, norm_pt2, pt2_0, h5]; norm_num

/-! ### 2. `\eqref{comLL}` (`dynCoul-archiv-final.tex:292-293`) -/

/-- Counterexample refuting the literal printed sign in `\eqref{comLL}` (`292-293`). -/
theorem comLL_printed_ne : commOp (dunklAngMomOp (N := 3) 1 0 1) (dunklAngMomOp 1 1 2) ≠
    Complex.I • (dunklAngMomOp 1 0 2 * exchangeMatOp 1 1 1 + dunklAngMomOp 1 1 1 *
      exchangeMatOp 1 2 0 - dunklAngMomOp 1 0 1 * exchangeMatOp 1 2 1 - dunklAngMomOp 1 1 2 *
      exchangeMatOp 1 1 0) := by
  intro h; have hev := congrArg (fun T : Op 3 ↦ (T (1 : RegFun 3)).extend pt3)
    ((commOp_dunklAngMomOp (N := 3) 1 0 1 1 2).symm.trans h)
  simp only [dunklAngMomOp_self, zero_mul, sub_zero, add_zero, LinearMap.smul_apply,
    RegFun.extend_smul, LinearMap.sub_apply, LinearMap.add_apply, RegFun.extend_sub,
    RegFun.extend_add, mul_apply_eq_comp] at hev
  rw [exchangeMatOp_one_three_ne (by decide), exchangeMatOp_one_three_eq rfl,
    exchangeMatOp_one_three_ne (by decide)] at hev
  simp only [map_smul, RegFun.extend_smul, dunklAngMomOp_one_pt3_vals] at hev
  apply_fun Complex.re at hev; norm_num [Complex.I_mul_I] at hev

/-! ### 3. `\eqref{crosLL}` (`309`) and `\eqref{crosLLt}` (`372-373`) -/

/-- Counterexample refuting the printed `- S_{kl}` term in `\eqref{crosLL}` (`309`). -/
theorem crosLL_printed_ne :
    dunklAngMomOp (N := 3) 1 0 1 * (dunklAngMomOp 1 2 0 - exchangeMatOp 1 2 0) +
      dunklAngMomOp 1 1 2 * (dunklAngMomOp 1 0 0 - exchangeMatOp 1 0 0) +
      dunklAngMomOp 1 2 0 * (dunklAngMomOp 1 1 0 - exchangeMatOp 1 1 0) ≠ 0 := by
  intro h; have halg : (dunklAngMomOp (N := 3) 1 0 1 * (dunklAngMomOp 1 2 0 -
      exchangeMatOp 1 2 0) + dunklAngMomOp 1 1 2 * (dunklAngMomOp 1 0 0 - exchangeMatOp 1 0 0) +
      dunklAngMomOp 1 2 0 * (dunklAngMomOp 1 1 0 - exchangeMatOp 1 1 0)) - (dunklAngMomOp 1 0 1 *
      (dunklAngMomOp 1 2 0 + Complex.I • exchangeMatOp 1 2 0) + dunklAngMomOp 1 1 2 *
      (dunklAngMomOp 1 0 0 + Complex.I • exchangeMatOp 1 0 0) + dunklAngMomOp 1 2 0 *
      (dunklAngMomOp 1 1 0 + Complex.I • exchangeMatOp 1 1 0)) = -(1 + Complex.I) •
      (dunklAngMomOp 1 0 1 * exchangeMatOp 1 2 0 + dunklAngMomOp 1 1 2 * exchangeMatOp 1 0 0 +
      dunklAngMomOp 1 2 0 * exchangeMatOp 1 1 0) := by
    simp only [mul_sub, mul_add, mul_smul_comm]; module
  rw [h, dunklAngMomOp_crossing (N := 3) 1 0 1 2 0, sub_zero] at halg
  have hev := congrArg (fun T : Op 3 ↦ (T (1 : RegFun 3)).extend pt3) halg.symm
  simp only [LinearMap.smul_apply, LinearMap.add_apply, RegFun.extend_smul, RegFun.extend_add,
    LinearMap.zero_apply, RegFun.extend_zero, mul_apply_eq_comp] at hev
  rw [exchangeMatOp_one_three_ne (by decide), exchangeMatOp_one_three_eq rfl,
    exchangeMatOp_one_three_ne (by decide)] at hev
  simp only [map_smul, RegFun.extend_smul, dunklAngMomOp_one_pt3_vals] at hev
  apply_fun Complex.im at hev; norm_num at hev

/-- Counterexample refuting printed `\eqref{crosLLt}` (`372-373`) on an `l = 1` eigenstate of
`coulombHam 3 1 2` (note every `L_{ij}` annihilates `m = 0`). -/
theorem crosLLt_printed_ne_on_eigenstate :
    let E := energyLevel 3 1 2 (principalQuantum 1 0)
    let f := waveFun 3 1 E ![0, 1, 0] 0
    coulombHam 3 1 2 f = (E : ℂ) • f ∧
      (extAngMomOp 3 1 2 E 0 1 * (extAngMomOp 3 1 2 E 2 0 - extExchangeMatOp 3 1 2 0) +
       extAngMomOp 3 1 2 E 1 2 * (extAngMomOp 3 1 2 E 0 0 - extExchangeMatOp 3 1 0 0) +
       extAngMomOp 3 1 2 E 2 0 * (extAngMomOp 3 1 2 E 1 0 - extExchangeMatOp 3 1 1 0)) f ≠ 0 := by
  intro E f
  have hsum_m : (∑ i : Fin 3, (![0, 1, 0] : Fin 3 → ℕ) i) = 1 := by rw [Fin.sum_univ_three]; rfl
  have hcoul : coulombHam 3 1 2 f = (E : ℂ) • f := by
    simpa only [E, f, hsum_m] using coulombHam_waveFun_of_two_le (N := 3) (by omega)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) ![0, 1, 0] 0
  have hE : E < 0 := energyLevel_neg (by norm_num : (2 : ℝ) ≠ 0)
    (calogeroCoupling_add_principalQuantum_pos (N := 3) (by omega)
      (by norm_num : (0 : ℝ) ≤ 1) 1 0).ne'
  refine ⟨hcoul, fun hzero ↦ ?_⟩
  have hdiff := congrArg₂ (· - ·) hzero (extAngMomOp_crossing_apply hE hcoul 0 1 2 0)
  rw [sub_self, ← LinearMap.sub_apply] at hdiff
  simp only [Fin.isValue, show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, show (1 : Fin 4) =
    (1 : Fin 3).castSucc from rfl, show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
    extAngMomOp_castSucc_castSucc, extExchangeMatOp_castSucc_castSucc, mul_sub, mul_add,
    mul_smul_comm] at hdiff
  rw [show ∀ A B C D X Y : Op 3, A - B + (C - D) + (X - Y) - (A + Complex.I • B + (C +
    Complex.I • D) + (X + Complex.I • Y)) = -(1 + Complex.I) • (B + D + Y) by intros; module,
    LinearMap.smul_apply, smul_eq_zero] at hdiff
  have hcomb := hdiff.resolve_left fun h0 ↦ by have := congrArg Complex.re h0; norm_num at this
  have hharm : deformedHarmonicFun 3 1 ![0, 1, 0] =
      (-7 : ℂ) • mvPolyRegFun 3 (MvPolynomial.X 1) := by
    have hd1 : dunklPrimeOp (N := 3) 1 1 (1 : RegFun 3) = 0 := by rw [← mvPolyRegFun_one,
      dunklPrimeOp_mvPolyRegFun, show (1 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C 1 by simp,
      MvPolynomial.dunklOp_C, mvPolyRegFun_zero]
    have hcg : calogeroCoupling 3 1 = 3 := by rw [calogeroCoupling_def]; norm_num
    have hword : dunklPrimeWordOp (N := 3) 1 ![0, 1, 0] = dunklPrimeOp 1 1 := by
      rw [dunklPrimeWordOp_def, show List.finRange 3 = [0, 1, 2] by decide]; simp
    rw [deformedHarmonicFun_def, hsum_m, hcg, hword]; simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [← mul_one (radPowFun 3 (-2 * (3 - 1) - 3)), dunklPrimeOp_radPowFun_mul, hd1, mul_zero,
      add_zero, mul_one, show (2 * (3 - 1 + (1 : ℝ)) + 3 : ℝ) = 9 by norm_num,
      show (-2 * (3 - 1) - (3 : ℝ)) = -7 by norm_num, show (-7 : ℝ) - 2 = -9 by norm_num]
    apply RegFun.ext_mem; intro x hx
    rw [RegFun.extend_mul, RegFun.extend_smul, coordOp_apply, RegFun.extend_smul,
      radPowFun_apply_of_mem 9 hx, radPowFun_apply_of_mem (-9) hx,
      mvPolyRegFun_apply_of_mem _ hx, MvPolynomial.eval_X]
    calc _ = (-7 : ℂ) * (x 1 : ℂ) * (((‖x‖ ^ (9 : ℝ) : ℝ) * (‖x‖ ^ (-9 : ℝ) : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
      _ = (-7 : ℂ) * (x 1 : ℂ) := by rw [← Real.rpow_add (norm_pos_iff.mpr
          (mem_regDomain_iff.mp hx).1), show (9 : ℝ) + -9 = 0 by norm_num]; simp
  let κ := Real.sqrt (-2 * E); let F := laguerreProfileFun κ (2 * alphaQuantum 3 1 1) 0
  have hF := contDiffOn_laguerreProfileFun κ (2 * alphaQuantum 3 1 1) 0
  have hS_rad (a b : Fin 3) (u : RegFun 3) : exchangeMatOp 1 a b (radFunOf 3 F hF * u) =
      radFunOf 3 F hF * exchangeMatOp 1 a b u := by
    rw [exchangeMatOp_def]; split_ifs <;> simp only [LinearMap.add_apply, one_apply_eq_self,
      LinearMap.smul_apply, LinearMap.sum_apply, mul_add, mul_smul_comm, Finset.mul_sum,
      swapOp_radFunOf_mul]
  rw [show f = ((((2 * κ) ^ (calogeroCoupling 3 1 + (1 : ℝ)) : ℝ) : ℂ) * (-7 : ℂ)) •
      (radFunOf 3 F hF * (calogeroJastrowFun 3 1 * mvPolyRegFun 3 (MvPolynomial.X 1))) by
    rw [show f = waveFun 3 1 E ![0, 1, 0] 0 from rfl, waveFun_eq_radialModeFun_zero_mul 3 1 hE,
      hsum_m, Nat.cast_one, radialModeFun_zero_eq_radFunOf, hharm, mul_smul_comm, mul_smul_comm,
      smul_smul], map_smul, LinearMap.add_apply, LinearMap.add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, hS_rad, dunklAngMomOp_radFunOf_mul, hS_rad,
    dunklAngMomOp_radFunOf_mul, hS_rad, dunklAngMomOp_radFunOf_mul, ← mul_add, ← mul_add] at hcomb
  have hev := congrArg (fun u : RegFun 3 ↦ u.extend pt3) hcomb
  rw [RegFun.extend_smul, RegFun.extend_mul, radFunOf_apply_of_mem 3 F hF pt3_mem,
    RegFun.extend_zero] at hev
  have hpoly := (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (mul_pos two_pos
      (Real.sqrt_pos.mpr (by linarith))) _).ne') (by norm_num)))).resolve_left
    (by dsimp only [F]; rw [laguerreProfileFun_def, Polynomial.genLaguerre_zero,
      Polynomial.eval_one, mul_one]; exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  let X₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1; let φ := calogeroJastrowFun 3 1
  have hS20 : exchangeMatOp (N := 3) 1 2 0 (φ * mvPolyRegFun 3 X₁) =
      φ * mvPolyRegFun 3 (-X₁) := by
    dsimp only [φ]; rw [exchangeMatOp_cj_mul, ite_eq_right (by decide), MvPolynomial.swapVar_X]
    simp [X₁, show (Equiv.swap (2 : Fin 3) 0) 1 = 1 by decide]
  have hS00 : exchangeMatOp (N := 3) 1 0 0 (φ * mvPolyRegFun 3 X₁) =
      φ * mvPolyRegFun 3 (MvPolynomial.X 0 + (2 : ℂ) • X₁) := by
    dsimp only [φ]; rw [exchangeMatOp_cj_mul, ite_eq_left rfl, show Finset.univ.erase (0 : Fin 3)
      = {1, 2} by decide, Finset.sum_pair (by decide), MvPolynomial.swapVar_X,
      MvPolynomial.swapVar_X, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide)
      (by decide)]; congr 2; simp [X₁, ← two_smul ℂ, add_left_comm]
  have hS10 : exchangeMatOp (N := 3) 1 1 0 (φ * mvPolyRegFun 3 X₁) =
      φ * mvPolyRegFun 3 (-MvPolynomial.X 0) := by
    dsimp only [φ]; rw [exchangeMatOp_cj_mul, ite_eq_right (by decide), MvPolynomial.swapVar_X,
      Equiv.swap_apply_left]; simp
  rw [hS20, hS00, hS10, dunklAngMomOp_cj_mul, dunklAngMomOp_cj_mul, dunklAngMomOp_cj_mul] at hpoly
  simp only [X₁, map_neg, map_add, map_smul, MvPolynomial.dunklOp_X_self,
    MvPolynomial.dunklOp_X_of_ne _ (by decide : (1 : Fin 3) ≠ 0),
    MvPolynomial.dunklOp_X_of_ne _ (by decide : (0 : Fin 3) ≠ 1),
    MvPolynomial.dunklOp_X_of_ne _ (by decide : (0 : Fin 3) ≠ 2),
    MvPolynomial.dunklOp_X_of_ne _ (by decide : (1 : Fin 3) ≠ 2),
    RegFun.extend_add, RegFun.extend_mul, mvPolyRegFun_apply_of_mem _ pt3_mem] at hpoly
  simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_neg, map_add, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Complex.ofReal_one] at hpoly
  exact (mul_eq_zero.mp (by linear_combination hpoly : (Complex.I * (4 * (pt3 0 : ℂ) + 4 *
    (pt3 1 : ℂ) + 8 * (pt3 2 : ℂ))) * φ.extend pt3 = 0)).elim (fun h0 ↦ by
    have := congrArg Complex.im h0; norm_num [pt3_0, pt3_1, pt3_2] at this)
    (calogeroJastrowFun_ne_zero_of_mem 1 pt3_mem)

/-! ### 4. `\eqref{comLA}` (`dynCoul-archiv-final.tex:296, 314-315`) -/

/-- Counterexample refuting printed `+i(...)` sign in `\eqref{comLA}` (`296`) for `A^\gamma_i`. -/
theorem comLA_lrlVecOp_ne : commOp (dunklAngMomOp (N := 2) 1 0 1) (lrlVecOp 1 2 1) ≠ Complex.I •
    (lrlVecOp 1 2 0 * exchangeMatOp 1 1 1 - lrlVecOp 1 2 1 * exchangeMatOp 1 0 1) := by
  intro h; have h2 := congrArg (fun T : Op 2 ↦ (T (calogeroJastrowFun 2 1)).extend pt2)
    ((commOp_dunklAngMomOp_lrlVecOp (N := 2) 1 2 0 1 1).symm.trans h)
  have hlrl (i : Fin 2) : lrlVecOp 1 2 i (calogeroJastrowFun 2 1) =
      (-2 : ℂ) • (coordOp i * radInvOp 2) (calogeroJastrowFun 2 1) := by
    have hp (k : Fin 2) := dunklMomOp_cj 2 1 k
    simp [lrlVecOp_def, anticommOp_apply, dunklAngMomOp_def, commOp_apply, hp,
      exchangeSumOp_2_1_cj, neg_smul]
  have hS := exchangeMatOp_2_1_vals (swapOp_cj 2 1 1 0)
  simp only [LinearMap.smul_apply, RegFun.extend_smul, LinearMap.sub_apply, RegFun.extend_sub,
    mul_apply_eq_comp, hS.1, hS.2, map_smul, hlrl, coordOp_apply,
    radInvOp_apply_of_mem _ pt2_mem, norm_pt2, pt2_0, pt2_1] at h2; push_cast at h2
  exact (mul_eq_zero.mp (by linear_combination h2 :
      Complex.I * 8 * (calogeroJastrowFun 2 1).extend pt2 = 0)).elim
    (fun h0 ↦ by have := congrArg Complex.im h0; norm_num at this)
    (calogeroJastrowFun_ne_zero_of_mem 1 pt2_mem)

/-- Counterexample refuting printed `+i(...)` sign in `\eqref{comLA}` (`314-315`) for `x_i`. -/
theorem comLA_coordOp_ne : commOp (dunklAngMomOp (N := 2) 1 0 1) (coordOp 1) ≠
    Complex.I • (coordOp 0 * exchangeMatOp 1 1 1 - coordOp 1 * exchangeMatOp 1 0 1) := by
  intro h; have hev := congrArg (fun T : Op 2 ↦ (T (1 : RegFun 2)).extend pt2)
    ((commOp_dunklAngMomOp_coordOp (N := 2) 1 0 1 1).symm.trans h)
  have hS := exchangeMatOp_2_1_vals (swapOp_one 1 0)
  simp only [LinearMap.smul_apply, RegFun.extend_smul, LinearMap.sub_apply, RegFun.extend_sub,
    mul_apply_eq_comp, hS.1, hS.2, map_smul, coordOp_apply, RegFun.extend_one_of_mem pt2_mem,
    pt2_0, pt2_1] at hev; apply_fun Complex.im at hev; norm_num at hev

/-- Counterexample refuting printed `+i(...)` sign in `\eqref{comLA}` (`314-315`) for `\pi_i`. -/
theorem comLA_dunklMomOp_ne : commOp (dunklAngMomOp (N := 2) 1 0 1) (dunklMomOp 1 1) ≠
    Complex.I • (dunklMomOp 1 0 * exchangeMatOp 1 1 1 -
      dunklMomOp 1 1 * exchangeMatOp 1 0 1) := by
  intro h; have hev := congrArg (fun T : Op 2 ↦ (T (1 : RegFun 2)).extend pt2)
    ((commOp_dunklAngMomOp_dunklMomOp (N := 2) 1 0 1 1).symm.trans h)
  have hS := exchangeMatOp_2_1_vals (swapOp_one 1 0)
  simp only [LinearMap.smul_apply, RegFun.extend_smul, LinearMap.sub_apply, RegFun.extend_sub,
    mul_apply_eq_comp, hS.1, hS.2, map_smul, dunklMomOp_one_pt2_vals] at hev
  apply_fun Complex.re at hev; norm_num [Complex.I_mul_I] at hev

/-! ### 5. `\eqref{H-cas}` (`dynCoul-archiv-final.tex:395`) -/

/-- Counterexample refuting printed `-2 / \gamma^2` in `\eqref{H-cas}` (`395`). -/
theorem hcas_printed_ne :
    let E := energyLevel 2 1 2 1
    let f := waveFun 2 1 E 0 0
    let μ : ℂ := -((2 : ℂ) ^ 2 / (2 * (E : ℂ))) - (((2 : ℂ) - 1) ^ 2) / 4
    coulombHam 2 1 2 f ≠ (-(2 / (2 : ℂ) ^ 2) * (μ + (((2 : ℂ) - 1) ^ 2) / 4)⁻¹) • f := by
  intro E f μ h
  have hpq : principalQuantum (∑ i : Fin 2, (0 : Fin 2 → ℕ) i) 0 = 1 := by
    simp [principalQuantum_def]
  have hcoul : coulombHam 2 1 2 f = (E : ℂ) • f := by
    simpa only [E, f, hpq] using coulombHam_waveFun_of_two_le (N := 2) (by omega)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) 0 0
  have hE_val : E = -8 / 9 := by
    rw [show E = energyLevel 2 1 2 1 from rfl, energyLevel_def, calogeroCoupling_def]; norm_num
  have hzero : (E : ℂ) = -(2 / (2 : ℂ) ^ 2) * (μ + (((2 : ℂ) - 1) ^ 2) / 4)⁻¹ :=
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← hcoul, h, sub_self])).resolve_right
      (waveFun_ne_zero (by omega) 1 (by rw [hE_val]; norm_num)))
  dsimp only [μ] at hzero; rw [hE_val] at hzero; norm_num at hzero

/-! ### 6. `\eqref{Theta}` (`dynCoul-archiv-final.tex:540`) -/

/-- Counterexample refuting the spurious `/2` factor in printed `\eqref{Theta}` (`540`). -/
theorem theta_printed_ne : (1 / 2 : ℂ) • (radOp 2 * stdMomSqOp 2) + ((2 : ℂ) / 2) • ∑ i : Fin 2,
    ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j), ((2 : ℂ) • (1 : Op 2) - swapOp i j) *
    (radOp 2 * (invDiffOp i j * invDiffOp i j)) - ((-1 / 2 : ℝ) : ℂ) • radOp 2 ≠
    equidistHam 2 2 (-1 / 2) := by
  intro h; let S : Op 2 := ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
    ((2 : ℂ) • (1 : Op 2) - swapOp i j) * (radOp 2 * (invDiffOp i j * invDiffOp i j))
  have hdiff := congrArg (· - ((1 / 2 : ℂ) • (radOp 2 * stdMomSqOp 2) -
    ((-1 / 2 : ℝ) : ℂ) • radOp 2)) (h.trans (equidistHam_eq_potential 2 2 (-1 / 2))).symm
  simp only [show ∀ A B X : Op 2, A + X - B - (A - B) = X from fun _ _ _ ↦ by abel] at hdiff
  have hS0 : S = 0 := by
    have h2 := sub_eq_zero.mpr hdiff; change ((2 : ℝ) : ℂ) • S - ((2 : ℂ) / 2) • S = 0 at h2
    rwa [Complex.ofReal_ofNat, ← sub_smul, show (2 : ℂ) - 2 / 2 = 1 by norm_num, one_smul] at h2
  have hev := congrArg (fun T : Op 2 ↦ (T (1 : RegFun 2)).extend pt2) hS0
  have hT0 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ regDomain 2) :
      ((radOp 2 * (invDiffOp 0 1 * invDiffOp 0 1) : Op 2) 1).extend x =
        (‖x‖ : ℂ) * ((x 0 - x 1 : ℝ)⁻¹ : ℂ) ^ 2 := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, radOp_apply_of_mem _ hx, invDiffOp_apply_of_mem
      (by decide) _ hx, invDiffOp_apply_of_mem (by decide) _ hx, RegFun.extend_one_of_mem hx]
    ring
  have hT : ((radOp 2 * (invDiffOp 0 1 * invDiffOp 0 1) : Op 2) (1 : RegFun 2)).extend pt2 =
      5 := by
    rw [hT0 pt2_mem, norm_pt2, pt2_0, pt2_1]; norm_num
  have hTsw : (swapOp (N := 2) 0 1
      ((radOp 2 * (invDiffOp 0 1 * invDiffOp 0 1) : Op 2) 1)).extend pt2 = 5 := by
    rw [swapOp_apply, hT0 (mem_regDomain_swapVec pt2_mem 0 1), norm_swapVec, norm_pt2,
      swapVec_apply, swapVec_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, pt2_0, pt2_1]
    norm_num
  dsimp only [S] at hev; rw [LinearMap.sum_apply, Fin.sum_univ_two, RegFun.extend_add,
    LinearMap.sum_apply, LinearMap.sum_apply, show Finset.univ.filter (fun j : Fin 2 ↦
      (0 : Fin 2) < j) = {1} by decide, show Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j)
      = ∅ by decide, Finset.sum_singleton, Finset.sum_empty, RegFun.extend_zero, add_zero,
    mul_apply_eq_comp ((2 : ℂ) • 1 - swapOp 0 1), LinearMap.sub_apply, RegFun.extend_sub,
    LinearMap.smul_apply, one_apply_eq_self, RegFun.extend_smul, hT, hTsw, LinearMap.zero_apply,
    RegFun.extend_zero] at hev; norm_num at hev

/-! ### 7. `\eqref{Asig}` (`dynCoul-archiv-final.tex:626`) -/

/-- Counterexample refuting printed `(-1)^{\bar 1} = +1` sign in `\eqref{Asig}` (`626`). -/
theorem asig1_printed_ne : (1 / 2 : ℂ) • (coordOp 0 * (momSqOp 2 1 + (1 : ℂ) • 1)) -
    radOp 2 * radMomOp 2 * dunklMomOp 1 0 ≠ dynVec1 (N := 2) 1 0 := by
  refine bA_diff_ne _ _ 1 0 (by norm_num) ?_
  rw [dynVec1_eq]
  simp only [mul_add, mul_sub, one_smul, mul_one, smul_add, smul_sub, zero_smul, add_zero]; module

/-- Counterexample refuting printed `(-1)^{\bar 2} = -1` sign in `\eqref{Asig}` (`626`). -/
theorem asig2_printed_ne : (1 / 2 : ℂ) • (coordOp 0 * (momSqOp 2 1 + (-1 : ℂ) • 1)) -
    radOp 2 * radMomOp 2 * dunklMomOp 1 0 ≠ dynVec2 (N := 2) 1 0 := by
  refine bA_diff_ne _ _ (-1) 0 (by norm_num) ?_
  rw [dynVec2_eq]
  simp only [mul_add, neg_one_smul, mul_neg, mul_one, smul_add, smul_neg, zero_smul, add_zero]
  module

/-! ### 8. `\eqref{comLAs}` (`dynCoul-archiv-final.tex:698`) -/

/-- Counterexample refuting printed `+i(...)` sign in `\eqref{comLAs}` (`698`) for all `α`. -/
theorem comLAs_printed_ne (α : Fin 3) : commOp (dunklAngMomOp (N := 2) 1 0 1) (dynVec 1 α 1) ≠
    Complex.I • (dynVec 1 α 0 * exchangeMatOp 1 1 1 - dynVec 1 α 1 * exchangeMatOp 1 0 1) := by
  intro h; have hrhs := congrArg (· - Complex.I • (dynVec 1 α 0 * exchangeMatOp (N := 2) 1 1 1 -
    dynVec 1 α 1 * exchangeMatOp 1 0 1))
    ((commOp_dunklAngMomOp_dynVec (N := 2) 1 α 0 1 1).symm.trans h)
  rw [sub_self, show (-Complex.I) • (dynVec 1 α 0 * exchangeMatOp (N := 2) 1 1 1 - dynVec 1 α 1 *
    exchangeMatOp 1 0 1) - Complex.I • (dynVec 1 α 0 * exchangeMatOp 1 1 1 - dynVec 1 α 1 *
    exchangeMatOp 1 0 1) = (-2 * Complex.I) • (dynVec 1 α 0 * exchangeMatOp 1 1 1 - dynVec 1 α 1 *
    exchangeMatOp 1 0 1) by module, smul_eq_zero] at hrhs
  replace hrhs := hrhs.resolve_left fun h0 ↦ by have := congrArg Complex.im h0; norm_num at this
  have hScj := exchangeMatOp_2_1_vals (swapOp_cj 2 1 1 0)
  have hS1 := exchangeMatOp_2_1_vals (swapOp_one 1 0)
  have hα : α = 0 ∨ α = 1 ∨ α = 2 := by omega
  rcases hα with rfl | rfl | rfl
  · have hev := congrArg (fun T : Op 2 ↦ (T (calogeroJastrowFun 2 1)).extend pt2) hrhs
    have hd1 (i : Fin 2) : dynVec1 (N := 2) 1 i (calogeroJastrowFun 2 1) =
        (-1 / 2 : ℂ) • coordOp i (calogeroJastrowFun 2 1) := by
      simp [dynVec1_eq, momSqOp_cj, dunklMomOp_cj]; norm_num
    simp only [dynVec_zero, LinearMap.sub_apply, RegFun.extend_sub, mul_apply_eq_comp, hScj.1,
      hScj.2, map_smul, hd1, RegFun.extend_smul, coordOp_apply, pt2_0, pt2_1, LinearMap.zero_apply,
      RegFun.extend_zero] at hev; push_cast at hev
    exact (mul_eq_zero.mp (by linear_combination hev : (-5 : ℂ) * (calogeroJastrowFun 2 1).extend
      pt2 = 0)).elim (by norm_num) (calogeroJastrowFun_ne_zero_of_mem 1 pt2_mem)
  · have hev := congrArg (fun T : Op 2 ↦ (T (calogeroJastrowFun 2 1)).extend pt2) hrhs
    have hd2 (i : Fin 2) : dynVec2 (N := 2) 1 i (calogeroJastrowFun 2 1) =
        (1 / 2 : ℂ) • coordOp i (calogeroJastrowFun 2 1) := by
      simp [dynVec2_eq, momSqOp_cj, dunklMomOp_cj]
    simp only [dynVec_one, LinearMap.sub_apply, RegFun.extend_sub, mul_apply_eq_comp, hScj.1,
      hScj.2, map_smul, hd2, RegFun.extend_smul, coordOp_apply, pt2_0, pt2_1, LinearMap.zero_apply,
      RegFun.extend_zero] at hev; push_cast at hev
    exact (mul_eq_zero.mp (by linear_combination hev : (5 : ℂ) * (calogeroJastrowFun 2 1).extend
      pt2 = 0)).elim (by norm_num) (calogeroJastrowFun_ne_zero_of_mem 1 pt2_mem)
  · have hev := congrArg (fun T : Op 2 ↦ (T (1 : RegFun 2)).extend pt2) hrhs
    simp only [dynVec_two, LinearMap.sub_apply, RegFun.extend_sub, mul_apply_eq_comp, hS1.1,
      hS1.2, map_smul, LinearMap.neg_apply, RegFun.extend_neg, dynGamma_def,
      radOp_apply_of_mem _ pt2_mem, norm_pt2, dunklMomOp_one_pt2_vals, RegFun.extend_smul,
      LinearMap.zero_apply, RegFun.extend_zero] at hev
    apply_fun Complex.im at hev; norm_num at hev

/-! ### 9. `\eqref{comLLgen}` (`742`) and `\eqref{comLLgen'}` (`904`) -/

/-- Counterexample refuting printed overall sign in `\eqref{comLLgen}` (`742`). -/
theorem comLLgen_printed_ne :
    commOp (dynGen 3 1 3 4) (dynGen 3 1 4 5) ≠ Complex.I •
      (dynGen 3 1 4 4 * dynStruct 3 1 3 5 + dynGen 3 1 3 5 * dynStruct 3 1 4 4 -
       dynGen 3 1 4 5 * dynStruct 3 1 3 4 - dynGen 3 1 3 4 * dynStruct 3 1 4 5) := by
  intro h; have h0 := (commOp_dynGen 3 1 3 4 4 5).symm.trans h
  rw [show (3 : Fin (3 + 3)) = Fin.natAdd 3 0 from rfl, show (4 : Fin (3 + 3)) = Fin.natAdd 3 1
    from rfl, show (5 : Fin (3 + 3)) = Fin.natAdd 3 2 from rfl] at h0
  simp only [dynGen_natAdd_natAdd, dynStruct_natAdd_natAdd, Fin.reduceEq, ↓reduceIte,
    minkowskiEta_one, mul_zero, sub_zero, add_zero, zero_add, zero_sub, neg_one_smul,
    smul_neg, mul_neg, mul_one, neg_neg] at h0
  rw [show (![![0, confGen3 3, confGen2 3 1], ![-confGen3 3, 0, confGen1 3 1], ![-confGen2 3 1,
      -confGen1 3 1, 0]] : Fin 3 → Fin 3 → Op 3) 0 2 = confGen2 3 1 from rfl,
    eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_smul] at h0
  have hev := congrArg (fun T : Op 3 ↦ (T (calogeroJastrowFun 3 1)).extend pt3) h0
  rw [LinearMap.smul_apply, RegFun.extend_smul, confGen2_def, LinearMap.smul_apply,
    RegFun.extend_smul, mul_apply_eq_comp, LinearMap.sub_apply, momSqOp_cj, one_apply_eq_self,
    zero_sub, map_neg, RegFun.extend_neg, radOp_apply_of_mem _ pt3_mem, norm_pt3,
    LinearMap.zero_apply, RegFun.extend_zero] at hev; push_cast at hev
  exact (mul_eq_zero.mp (by linear_combination hev : ((2 * Complex.I) * ((1 / 2 : ℂ) * (-7 : ℂ)))
    * (calogeroJastrowFun 3 1).extend pt3 = 0)).elim (fun h0 ↦ by
      have := congrArg Complex.im h0; norm_num at this)
    (calogeroJastrowFun_ne_zero_of_mem 1 pt3_mem)

/-- Counterexample refuting printed overall sign in `\eqref{comLLgen'}` (`904`). -/
theorem comLLgen_rot_printed_ne :
    commOp (rotDynGen 3 1 (-1 / 2) 3 4) (rotDynGen 3 1 (-1 / 2) 4 5) ≠ Complex.I •
      (rotDynGen 3 1 (-1 / 2) 4 4 * dynStruct 3 1 3 5 +
       rotDynGen 3 1 (-1 / 2) 3 5 * dynStruct 3 1 4 4 -
       rotDynGen 3 1 (-1 / 2) 4 5 * dynStruct 3 1 3 4 -
       rotDynGen 3 1 (-1 / 2) 3 4 * dynStruct 3 1 4 5) := by
  simpa only [rotDynGen_def, betaAngle_neg_half, neg_zero, dilationOp_zero, one_mul, mul_one]
    using comLLgen_printed_ne

/-! ### 10. `\eqref{AalSq}` (`dynCoul-archiv-final.tex:830`) -/

/-- Counterexample refuting printed `+\eta_{\alpha\alpha}` sign in `\eqref{AalSq}` (`830`). -/
theorem aalSq_printed_ne (α : Fin 3) : dynVecSqOp 2 1 α ≠ confGen 2 1 α * confGen 2 1 α +
    minkowskiEta α • (confCasimir 2 1 - exchangeSumOp 2 1 + (((2 : ℂ) - 1) / 2) • 1) := by
  intro h; have h0 := (dynVecSqOp_eq 2 1 α).symm.trans h; rw [sub_eq_add_neg] at h0
  have hev := congrArg (fun T : Op 2 ↦ (T (calogeroJastrowFun 2 1)).extend pt2)
    (add_left_cancel h0)
  have hcas : confCasimir 2 1 (calogeroJastrowFun 2 1) =
      (3 / 4 : ℂ) • calogeroJastrowFun 2 1 := by
    have hc := confCasimir_calogeroJastrow_mul_deformedHarmonicFun 2 1 0
    rw [deformedHarmonicFun_zero, mul_one, show (∑ i : Fin 2, (0 : Fin 2 → ℕ) i) = 0 by simp,
      alphaQuantum_def, calogeroCoupling_def] at hc; norm_num at hc; exact hc
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    one_apply_eq_self, hcas, exchangeSumOp_2_1_cj, RegFun.extend_neg, RegFun.extend_smul,
    RegFun.extend_add, RegFun.extend_sub] at hev
  exact (mul_eq_zero.mp (by linear_combination -hev : (minkowskiEta α * (9 / 2 : ℂ)) *
    (calogeroJastrowFun 2 1).extend pt2 = 0)).elim (by fin_cases α <;> norm_num)
    (calogeroJastrowFun_ne_zero_of_mem 1 pt2_mem)

/-! ### 11. `\eqref{bA}` (`dynCoul-archiv-final.tex:922`) -/

private lemma bA_rot1_ne (s t : ℂ) (hc : (s - (-1 / 2 : ℂ)) * 9 + (t + 1) * (-3) ≠ 0) :
    ((Real.sqrt (-2 * (-1 / 2)))⁻¹ : ℂ) • (coordOp 0 * ((1 / 2 : ℂ) • momSqOp 2 1 + s • 1) +
      t • ((radOp 2 * radMomOp 2) * dunklMomOp 1 0)) ≠ rotDynVec1 2 1 (-1 / 2) 0 := by
  refine bA_diff_ne _ _ (s - (-1 / 2 : ℂ)) (t + 1) hc ?_
  rw [rotDynVec1_eq 2 1 (by norm_num) 0, ← confGen3_eq_radOp_mul_radMomOp,
    show ((Real.sqrt (-2 * (-1 / 2)))⁻¹ : ℂ) = 1 by norm_num, one_smul, one_smul,
    show ((-1 / 2 : ℝ) : ℂ) = -1 / 2 by norm_num]
  simp only [mul_add, mul_smul_comm, mul_one, sub_smul, add_smul, one_smul]; abel

private lemma bA_rot2_ne (s t : ℂ) (hc : (s + (-1 / 2 : ℂ)) * 9 + (t + 1) * (-3) ≠ 0) :
    ((Real.sqrt (-2 * (-1 / 2)))⁻¹ : ℂ) • (coordOp 0 * ((1 / 2 : ℂ) • momSqOp 2 1 + s • 1) +
      t • ((radOp 2 * radMomOp 2) * dunklMomOp 1 0)) ≠ rotDynVec2 2 1 (-1 / 2) 0 := by
  refine bA_diff_ne _ _ (s + (-1 / 2 : ℂ)) (t + 1) hc ?_
  rw [rotDynVec2_eq 2 1 (by norm_num) 0, ← confGen3_eq_radOp_mul_radMomOp,
    show ((Real.sqrt (-2 * (-1 / 2)))⁻¹ : ℂ) = 1 by norm_num, one_smul, one_smul,
    show ((-1 / 2 : ℝ) : ℂ) = -1 / 2 by norm_num]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one, add_smul, one_smul]; abel

/-- Counterexample refuting original printed `\eqref{bA}` (`(-1)^1 E, +r p_r \pi`), `\bar A_1`. -/
theorem bA1_printed_ne : ((Real.sqrt (-2 * (-1 / 2)))⁻¹ : ℂ) •
    (coordOp 0 * ((1 / 2 : ℂ) • momSqOp 2 1 - ((-1 / 2 : ℝ) : ℂ) • 1) +
      (radOp 2 * radMomOp 2) * dunklMomOp 1 0) ≠ rotDynVec1 2 1 (-1 / 2) 0 := by
  simpa only [sub_eq_add_neg, ← neg_smul, show -((-1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, one_smul]
    using bA_rot1_ne (1 / 2) 1 (by norm_num)

/-- Counterexample refuting original printed `\eqref{bA}` (`(-1)^2 E, +r p_r \pi`), `\bar A_2`. -/
theorem bA2_printed_ne : ((Real.sqrt (-2 * (-1 / 2)))⁻¹ : ℂ) •
    (coordOp 0 * ((1 / 2 : ℂ) • momSqOp 2 1 + ((-1 / 2 : ℝ) : ℂ) • 1) +
      (radOp 2 * radMomOp 2) * dunklMomOp 1 0) ≠ rotDynVec2 2 1 (-1 / 2) 0 := by
  simpa only [show ((-1 / 2 : ℝ) : ℂ) = -1 / 2 by norm_num, one_smul] using
    bA_rot2_ne (-1 / 2) 1 (by norm_num)

/-- Counterexample refuting partial `\eqref{bA}` (`+( -1 )^{\bar 1} E, +r p_r \pi`), `Ā₁`. -/
theorem bA1_partial_radMom_ne : ((Real.sqrt (-2 * (-1 / 2)))⁻¹ : ℂ) •
    (coordOp 0 * ((1 / 2 : ℂ) • momSqOp 2 1 + ((-1 / 2 : ℝ) : ℂ) • 1) +
      (radOp 2 * radMomOp 2) * dunklMomOp 1 0) ≠ rotDynVec1 2 1 (-1 / 2) 0 := by
  simpa only [show ((-1 / 2 : ℝ) : ℂ) = -1 / 2 by norm_num, one_smul] using
    bA_rot1_ne (-1 / 2) 1 (by norm_num)

/-- Counterexample refuting partial `\eqref{bA}` (`+( -1 )^{\bar 2} E, +r p_r \pi`), `Ā₂`. -/
theorem bA2_partial_radMom_ne : ((Real.sqrt (-2 * (-1 / 2)))⁻¹ : ℂ) •
    (coordOp 0 * ((1 / 2 : ℂ) • momSqOp 2 1 - ((-1 / 2 : ℝ) : ℂ) • 1) +
      (radOp 2 * radMomOp 2) * dunklMomOp 1 0) ≠ rotDynVec2 2 1 (-1 / 2) 0 := by
  simpa only [sub_eq_add_neg, ← neg_smul, show -((-1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, one_smul]
    using bA_rot2_ne (1 / 2) 1 (by norm_num)

/-- Counterexample refuting partial `\eqref{bA}` (`(+(-1)^1 E, -r p_r \pi)`), `\bar A_1`. -/
theorem bA1_partial_energy_ne : ((Real.sqrt (-2 * (-1 / 2)))⁻¹ : ℂ) •
    (coordOp 0 * ((1 / 2 : ℂ) • momSqOp 2 1 - ((-1 / 2 : ℝ) : ℂ) • 1) -
      (radOp 2 * radMomOp 2) * dunklMomOp 1 0) ≠ rotDynVec1 2 1 (-1 / 2) 0 := by
  simpa only [sub_eq_add_neg, ← neg_smul, show -((-1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num,
    neg_one_smul] using bA_rot1_ne (1 / 2) (-1) (by norm_num)

/-- Counterexample refuting partial `\eqref{bA}` (`(+(-1)^2 E, -r p_r \pi)`), `\bar A_2`. -/
theorem bA2_partial_energy_ne : ((Real.sqrt (-2 * (-1 / 2)))⁻¹ : ℂ) •
    (coordOp 0 * ((1 / 2 : ℂ) • momSqOp 2 1 + ((-1 / 2 : ℝ) : ℂ) • 1) -
      (radOp 2 * radMomOp 2) * dunklMomOp 1 0) ≠ rotDynVec2 2 1 (-1 / 2) 0 := by
  simpa only [sub_eq_add_neg, show ((-1 / 2 : ℝ) : ℂ) = -1 / 2 by norm_num, neg_one_smul] using
    bA_rot2_ne (-1 / 2) (-1) (by norm_num)

/-! ### 12. Appendix A & B Typos (`dynCoul-archiv-final.tex:1470, 1496, 1595`) -/

/-- Counterexample refuting duplicated `\pi_j` index in Appendix A
(`dynCoul-archiv-final.tex:1470`). -/
theorem appA_comGG_printed_ne : radOp 2 * commOp (dunklMomOp 1 0) (radOp 2) * dunklMomOp 1 1 -
    radOp 2 * commOp (dunklMomOp 1 1) (radOp 2) * dunklMomOp 1 1 ≠
    commOp (dynGamma (N := 2) 1 0) (dynGamma 1 1) := by
  intro h
  have h0 := sub_eq_zero.mpr (h.trans (by rw [commOp_dynGamma_dynGamma, dunklAngMomOp_def]))
  simp only [commOp_dunklMomOp_radOp, mul_smul_comm, smul_mul_assoc, ← mul_assoc (radOp 2),
    commOp_eq_zero_iff.mp (commOp_radOp_coordOp _), mul_assoc (coordOp _), radOp_mul_radInvOp,
    mul_one] at h0
  rw [show (-Complex.I) • (coordOp 0 * dunklMomOp (N := 2) 1 1) - (-Complex.I) • (coordOp 1 *
    dunklMomOp 1 1) - (-Complex.I) • (coordOp 0 * dunklMomOp 1 1 - coordOp 1 * dunklMomOp 1 0) =
    (-Complex.I) • (coordOp 1 * (dunklMomOp 1 0 - dunklMomOp 1 1)) by rw [mul_sub]; module] at h0
  have hev := congrArg (fun T : Op 2 ↦ (T (1 : RegFun 2)).extend pt2) h0
  rw [LinearMap.smul_apply, RegFun.extend_smul, mul_apply_eq_comp, coordOp_apply,
    LinearMap.sub_apply, RegFun.extend_sub, dunklMomOp_one_pt2_vals.1, dunklMomOp_one_pt2_vals.2,
    pt2_1, LinearMap.zero_apply, RegFun.extend_zero] at hev
  apply_fun Complex.re at hev; norm_num [Complex.I_mul_I] at hev

/-- Counterexample refuting printed `+ K_3 \pi_i` sign in Appendix A (`1496`) for `A_1`. -/
theorem appA_asig1_printed_ne : coordOp 0 * bOp 2 1 1 + confGen3 2 * dunklMomOp 1 0 ≠
    dynVec1 1 0 :=
  bA_diff_ne _ _ 0 2 (by norm_num) (by rw [dynVec1_eq_bOp]; module)

/-- Counterexample refuting printed `+ K_3 \pi_i` sign in Appendix A (`1496`) for `A_2`. -/
theorem appA_asig2_printed_ne : coordOp 0 * bOp 2 1 0 + confGen3 2 * dunklMomOp 1 0 ≠
    dynVec2 1 0 :=
  bA_diff_ne _ _ 0 2 (by norm_num) (by rw [dynVec2_eq_bOp]; module)

private lemma confGen3_poly_apply (u : RegFun 2) (c : ℂ)
    (hc : confGen3 2 u = -((Complex.I * c) • u)) : (Complex.I • confGen3 2) u = c • u ∧
    (confGen3 2 * confGen3 2) u = (-(c ^ 2)) • u ∧
      (Complex.I • confGen3 2 * (Complex.I • confGen3 2 + 1)) u = (c * (c + 1)) • u := by
  have h1 : (Complex.I • confGen3 2) u = c • u := by
    rw [LinearMap.smul_apply, hc, smul_neg, smul_smul, ← mul_assoc, Complex.I_mul_I]; simp
  refine ⟨h1, ?_, ?_⟩
  · rw [mul_apply_eq_comp, hc, map_neg, map_smul, hc, smul_neg, neg_neg, smul_smul]; congr 1
    rw [show (Complex.I * c) * (Complex.I * c) = (Complex.I * Complex.I) * (c ^ 2) by ring,
      Complex.I_mul_I]; ring
  · rw [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, h1,
      show c • u + u = (c + 1) • u by module, map_smul, h1, smul_smul, mul_comm]

/-- Counterexample refuting literal Appendix B typo (`dynCoul-archiv-final.tex:1595`) for
`A_1^2`. -/
theorem appB_asq1_printed_ne : confGen2 2 1 * confGen2 2 1 - Complex.I • confGen3 2 *
    (Complex.I • confGen3 2 + 1) * (momSqOp 2 1 + (1 : ℂ) • 1) - Complex.I • confGen3 2 *
    (Complex.I • confGen3 2 + 1) * momSqOp 2 1 + (Complex.I • confGen3 2 + exchangeSumOp 2 1 -
    (((2 : ℂ) - 1) / 2) • 1) ≠ dynVec1SqOp 2 1 := by
  intro h; have h0 := sub_eq_zero.mpr (h.trans (dynVec1SqOp_eq 2 1))
  let φ := calogeroJastrowFun 2 1; let ψ := φ * radPowFun 2 2
  have hmom_ψ : momSqOp 2 1 ψ = (-8 : ℂ) • φ := by
    dsimp only [ψ, φ]; rw [momSqOp_calogeroJastrow_mul, dunklPrimeLaplacian_radPowFun,
      calogeroCoupling_def]
    norm_num [show radPowFun 2 0 = 1 by
      apply RegFun.ext_mem; intro x hx
      rw [radPowFun_apply_of_mem 0 hx, Real.rpow_zero, Complex.ofReal_one,
        RegFun.extend_one_of_mem hx]]
  obtain ⟨_, _, hφ3⟩ := confGen3_poly_apply φ (3 / 2) confGen3_2_cj
  obtain ⟨hψ1, hψ2, hψ3⟩ := confGen3_poly_apply ψ (7 / 2) (by
    have hc := confGen3_2_mul_radPowFun 2; norm_num at hc; exact hc)
  have hT1 : (Complex.I • confGen3 2 * (Complex.I • confGen3 2 + 1) * (momSqOp 2 1 + (1 : ℂ) • 1))
      ψ = (-8 : ℂ) • ((3 / 2 * (3 / 2 + 1) : ℂ) • φ) + (7 / 2 * (7 / 2 + 1) : ℂ) • ψ := by
    rw [mul_apply_eq_comp, LinearMap.add_apply, one_smul, one_apply_eq_self, hmom_ψ, map_add,
      map_smul, hφ3, hψ3]
  have hS_ψ : exchangeSumOp 2 1 ψ = (-1 : ℂ) • ψ := by
    rw [exchangeSumOp_2_1_apply, show swapOp (N := 2) 0 1 ψ = ψ by
      apply RegFun.ext_mem; intro x hx; rw [swapOp_apply,
        RegFun.extend_mul, RegFun.extend_mul, show swapVec (N := 2) 0 1 x =
          permVec (Equiv.swap 0 1)⁻¹ x from by rw [swapVec_def]; rfl, ← permOp_apply,
        permOp_calogeroJastrowFun, radPowFun_apply_of_mem 2 (mem_regDomain_permVec hx _),
        radPowFun_apply_of_mem 2 hx, norm_permVec]]
  have hev := congrArg (fun T : Op 2 ↦ (T ψ).extend pt2) h0
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    hT1, mul_apply_eq_comp, hmom_ψ, map_smul, hφ3, hS_ψ, hψ1, hψ2, LinearMap.zero_apply,
    RegFun.extend_zero, RegFun.extend_sub, RegFun.extend_add, RegFun.extend_smul,
    show ψ.extend pt2 = 25 * φ.extend pt2 by
      dsimp only [ψ]; rw [RegFun.extend_mul, radPowFun_apply_of_mem 2 pt2_mem, norm_pt2]
      norm_num; ring] at hev
  exact (mul_eq_zero.mp (by linear_combination hev : (60 : ℂ) * φ.extend pt2 = 0)).elim
    (by norm_num) (calogeroJastrowFun_ne_zero_of_mem 1 pt2_mem)

end
end Papers.arxiv_2603_21325
