module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07822.IntegralFamily
public import Papers.arxiv_2602_07822.ParityFamily
public import Papers.arxiv_2602_07822.SumsGeneratingFunctions

import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generating Functions for Parity and Integral-Modification Sums

Formalization of Sections 4.1.4 and 4.1.5 (lines 712--858) of Dmitry Kruchinin and Vladimir
Kruchinin, *"A Family of Generating Functions for Reciprocal Binomial Coefficients and Its
Applications"* (`arXiv:2602.07822`, `ReciprecalBinomial_26_AAM_v3_engl.tex`), covering:
1. Parity row and diagonal sum generating functions $S_1(x), \dots, S_8(x)$ (Section 4.1.4),
   together with closed forms for $S_1(x^2), S_3(x), S_5(x^2)$, and repaired $S_7(x)$;
2. Integral-modification row and diagonal sum generating functions $S_9(x), \dots, S_{14}(x)$
   (Section 4.1.5), together with closed forms for repaired $S_9(x)$ and $S_{10}(x), \dots,
   S_{14}(x)$;
3. Explicit coefficient disproofs of the compiled-source factor and sign typos in $S_7$ and $S_9$
   (Errata 7--8).

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Parity sums $S_1, \dots, S_8$ (Section 4.1.4)**:
  `Papers.arxiv_2602_07822.sumS₁`..`Papers.arxiv_2602_07822.sumS₈`, `sumS₁_def`..`sumS₈_def`,
  `coeff_sumS₁`..`coeff_sumS₈`, `sumS₁_subst_sq_eq`, `sumS₃_eq`, `sumS₅_subst_sq_eq`, `sumS₇_eq`.
- **Integral-modification sums $S_9, \dots, S_{14}$ (Section 4.1.5)**:
  `Papers.arxiv_2602_07822.sumS₉`..`Papers.arxiv_2602_07822.sumS₁₄`,
  `sumS₉_def`..`sumS₁₄_def`, `coeff_sumS₉`..`coeff_sumS₁₄`, `coeff_sumS₉_range_succ`,
  `sumS₉_eq`, `sumS₁₀_eq`, `sumS₁₀_eq_factored`, `sumS₁₁_eq`, `sumS₁₂_eq`, `sumS₁₃_eq`,
  `sumS₁₄_eq`.
- **Compiled-source discrepancy disproofs (Errata 7--8)**:
  `erratum_printed_S7_ne`, `erratum_printed_S9_ne`.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2602_07822

/-! ### Parity Sums `S₁..S₈` (Section 4.1.4, lines 712--795) -/

section ParitySums

private lemma subst_sq_add_neg_X (f : PowerSeries ℚ) :
    (PowerSeries.mk fun n ↦ PowerSeries.coeff (2 * n) f).subst
        (PowerSeries.X ^ 2 : PowerSeries ℚ) =
      (1 / 2 : ℚ) • (f + f.subst (-PowerSeries.X)) := by
  ext n
  rw [PowerSeries.coeff_subst_X_pow two_ne_zero, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.coeff_smul, map_add]
  have hneg : PowerSeries.coeff n (f.subst (-PowerSeries.X)) =
      (-1 : ℚ) ^ n * PowerSeries.coeff n f := by
    have h1 : (-PowerSeries.X : PowerSeries ℚ) = (-1 : ℚ) • PowerSeries.X := by simp
    rw [h1, ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale, mul_comm]
  rw [hneg]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdvd : 2 ∣ k + k := ⟨k, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), PowerSeries.coeff_mk,
      show 2 * ((k + k) / 2) = k + k by omega, ← two_mul k, pow_mul, neg_one_sq, one_pow,
      one_mul, smul_eq_mul]
    ring
  · have hndvd : ¬ (2 ∣ 2 * k + 1) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul, smul_eq_mul]
    ring

private lemma subst_sq_sub_neg_X (f : PowerSeries ℚ) :
    (PowerSeries.mk fun n ↦ if n = 0 then 0 else PowerSeries.coeff (2 * n - 1) f).subst
        (PowerSeries.X ^ 2 : PowerSeries ℚ) =
      PowerSeries.X * ((1 / 2 : ℚ) • (f - f.subst (-PowerSeries.X))) := by
  ext n
  rw [PowerSeries.coeff_subst_X_pow two_ne_zero, Algebra.algebraMap_self, RingHom.id_apply]
  have hneg (m : ℕ) : PowerSeries.coeff m (f.subst (-PowerSeries.X)) =
      (-1 : ℚ) ^ m * PowerSeries.coeff m f := by
    have h1 : (-PowerSeries.X : PowerSeries ℚ) = (-1 : ℚ) • PowerSeries.X := by simp
    rw [h1, ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale, mul_comm]
  cases n with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_zero 2) h), Nat.zero_div, PowerSeries.coeff_mk,
      ite_eq_left rfl, PowerSeries.coeff_zero_X_mul]
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_smul, map_sub, hneg r, smul_eq_mul]
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hndvd : ¬ (2 ∣ (k + k) + 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), ← two_mul k, pow_mul, neg_one_sq,
        one_pow, one_mul, sub_self, mul_zero]
    · have hdvd : 2 ∣ 2 * k + 1 + 1 := ⟨k + 1, by omega⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), PowerSeries.coeff_mk,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega, ite_eq_right (Nat.succ_ne_zero k),
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
        one_mul]
      ring

private lemma rowSumFullSeries_subst_neg_X :
    (rowSumWeightedSeries 1 1).subst (-PowerSeries.X : PowerSeries ℚ) =
      -(2 * PowerSeries.logOf (1 + PowerSeries.X)) *
          Ring.inverse ((2 + PowerSeries.X) ^ 2) -
        PowerSeries.X * Ring.inverse ((1 + PowerSeries.X) * (2 + PowerSeries.X)) +
        Ring.inverse (1 + PowerSeries.X) := by
  let X : PowerSeries ℚ := PowerSeries.X
  have hs : PowerSeries.HasSubst (-X) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [X])
  have hinv_sub {u : PowerSeries ℚ} (hu : IsUnit u) :
      (Ring.inverse u).subst (-X) = Ring.inverse (u.subst (-X)) := by
    have h1 : (u.subst (-X)) * (Ring.inverse u).subst (-X) = 1 := by
      rw [← PowerSeries.coe_substAlgHom hs, ← map_mul, Ring.mul_inverse_cancel u hu, map_one]
    have hu' : IsUnit (u.subst (-X)) := isUnit_iff_exists_inv.mpr ⟨_, h1⟩
    exact hu'.mul_left_cancel (h1.trans (Ring.mul_inverse_cancel _ hu').symm)
  have hlog_sub : (PowerSeries.logOf (1 - X)).subst (-X) = PowerSeries.logOf (1 + X) := by
    have hsX : PowerSeries.HasSubst (-X) := hs
    rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq, sub_sub_cancel_left,
      PowerSeries.subst_comp_subst_apply hsX hs,
      show (-X).subst (-X) = X by
        rw [← PowerSeries.coe_substAlgHom hs, map_neg, PowerSeries.coe_substAlgHom hs,
          PowerSeries.subst_X hs, neg_neg],
      add_sub_cancel_left]
  have hu1 : IsUnit (1 - X) := isUnit_ps_of_constantCoeff_ne_zero (by simp [X])
  have hu2 : IsUnit (2 - X) := isUnit_ps_of_constantCoeff_ne_zero (by simp [X, map_ofNat])
  have hsub1 : (1 - X).subst (-X) = 1 + X := by
    rw [← PowerSeries.coe_substAlgHom hs, map_sub, map_one, PowerSeries.coe_substAlgHom hs,
      PowerSeries.subst_X hs, sub_neg_eq_add]
  have hsub2 : (2 - X).subst (-X) = 2 + X := by
    rw [← PowerSeries.coe_substAlgHom hs, map_sub, map_ofNat, PowerSeries.coe_substAlgHom hs,
      PowerSeries.subst_X hs, sub_neg_eq_add]
  have hsub2sq : ((2 - X) ^ 2).subst (-X) = (2 + X) ^ 2 := by
    rw [← PowerSeries.coe_substAlgHom hs, map_pow, PowerSeries.coe_substAlgHom hs, hsub2]
  have hsub12 : ((1 - X) * (2 - X)).subst (-X) = (1 + X) * (2 + X) := by
    rw [← PowerSeries.coe_substAlgHom hs, map_mul, PowerSeries.coe_substAlgHom hs, hsub1, hsub2]
  change (rowSumWeightedSeries 1 1).subst (-X) = _
  rw [rowSumFullSeries_eq, ← PowerSeries.coe_substAlgHom hs, map_add, map_add, map_mul, map_neg,
    map_mul, map_ofNat, map_mul, PowerSeries.coe_substAlgHom hs, PowerSeries.subst_X hs,
    hlog_sub, hinv_sub (hu2.pow 2), hinv_sub (hu1.mul hu2), hinv_sub hu1, hsub2sq, hsub12, hsub1]
  ring

private lemma rowSumAltSeries_eq :
    rowSumWeightedSeries 1 (-1) =
      psDivX (psDivX (PowerSeries.logOf (1 - PowerSeries.X ^ 2))) +
        Ring.inverse (1 - PowerSeries.X) + Ring.inverse (PowerSeries.X + 1) := by
  let X : PowerSeries ℚ := PowerSeries.X
  have hcl := rowSumWeightedSeries_cleared_eq 1 (-1)
  simp only [add_neg_cancel, map_neg, map_zero, map_one, zero_add, neg_mul, mul_neg,
    one_mul, neg_sq, sub_neg_eq_add, one_pow] at hcl
  have hlog_eq : PowerSeries.logOf ((1 - X) * (1 + X)) = PowerSeries.logOf (1 - X ^ 2) := by
    congr 1; ring
  rw [hlog_eq] at hcl
  have hl0 : PowerSeries.constantCoeff (PowerSeries.logOf (1 - X ^ 2)) = 0 :=
    PowerSeries.constantCoeff_logOf (by simp [X])
  have hl1 : PowerSeries.coeff 1 (PowerSeries.logOf (1 - X ^ 2)) = 0 := by
    rw [PowerSeries.logOf_eq, sub_sub_cancel_left,
      PowerSeries.coeff_one_subst (by simp [X]) (PowerSeries.log ℚ)]
    have hc1 : PowerSeries.coeff 1 (-X ^ 2) = 0 := by
      rw [map_neg, sq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X,
        ite_eq_right zero_ne_one, neg_zero]
    rw [hc1, mul_zero]
  have hX2_div : X ^ 2 * psDivX (psDivX (PowerSeries.logOf (1 - X ^ 2))) =
      PowerSeries.logOf (1 - X ^ 2) := by
    have hcc1 : PowerSeries.constantCoeff (psDivX (PowerSeries.logOf (1 - X ^ 2))) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_psDivX, zero_add, hl1]
    calc
      X ^ 2 * psDivX (psDivX (PowerSeries.logOf (1 - X ^ 2)))
        = X * (X * psDivX (psDivX (PowerSeries.logOf (1 - X ^ 2)))) := by ring
      _ = PowerSeries.logOf (1 - X ^ 2) := by rw [X_mul_psDivX_eq hcc1, X_mul_psDivX_eq hl0]
  have hu1 : IsUnit (1 - X) := isUnit_ps_of_constantCoeff_ne_zero (by simp [X])
  have hu1p : IsUnit (X + 1) := isUnit_ps_of_constantCoeff_ne_zero (by simp [X])
  have hd1 : (1 - X) * Ring.inverse (1 - X) = 1 := Ring.mul_inverse_cancel _ hu1
  have hd1p : (X + 1) * Ring.inverse (X + 1) = 1 := Ring.mul_inverse_cancel _ hu1p
  have hrhs_cl :
      (X ^ 2 * (1 - X) * (1 + X)) *
          (psDivX (psDivX (PowerSeries.logOf (1 - X ^ 2))) +
            Ring.inverse (1 - X) + Ring.inverse (X + 1)) =
        (X ^ 2 * (1 - X) * (1 + X)) * rowSumWeightedSeries 1 (-1) := by
    rw [hcl]
    calc
      (X ^ 2 * (1 - X) * (1 + X)) *
          (psDivX (psDivX (PowerSeries.logOf (1 - X ^ 2))) +
            Ring.inverse (1 - X) + Ring.inverse (X + 1))
        = (X ^ 2 * psDivX (psDivX (PowerSeries.logOf (1 - X ^ 2)))) * (1 - X) * (1 + X) +
            X ^ 2 * (1 + X) * ((1 - X) * Ring.inverse (1 - X)) +
            X ^ 2 * (1 - X) * ((X + 1) * Ring.inverse (X + 1)) := by ring
      _ = PowerSeries.logOf (1 - X ^ 2) * (1 - X) * (1 + X) +
            X ^ 2 * (1 + X) + X ^ 2 * (1 - X) := by
            rw [hX2_div, hd1, hd1p, mul_one, mul_one]
      _ = - -(PowerSeries.logOf (1 - X ^ 2) * (1 - X) * (1 + X)) +
            X * X * (1 - X) + (1 + X) * X ^ 2 := by ring
  have hcancel_u : X ^ 2 *
      (psDivX (psDivX (PowerSeries.logOf (1 - X ^ 2))) +
        Ring.inverse (1 - X) + Ring.inverse (X + 1)) =
      X ^ 2 * rowSumWeightedSeries 1 (-1) := by
    have hu1p' : IsUnit (1 + X) := isUnit_ps_of_constantCoeff_ne_zero (by simp [X])
    refine (hu1.mul hu1p').mul_left_cancel ?_
    calc
      ((1 - X) * (1 + X)) *
          (X ^ 2 * (psDivX (psDivX (PowerSeries.logOf (1 - X ^ 2))) +
            Ring.inverse (1 - X) + Ring.inverse (X + 1)))
        = (X ^ 2 * (1 - X) * (1 + X)) *
            (psDivX (psDivX (PowerSeries.logOf (1 - X ^ 2))) +
              Ring.inverse (1 - X) + Ring.inverse (X + 1)) := by ring
      _ = (X ^ 2 * (1 - X) * (1 + X)) * rowSumWeightedSeries 1 (-1) := hrhs_cl
      _ = ((1 - X) * (1 + X)) * (X ^ 2 * rowSumWeightedSeries 1 (-1)) := by ring
  have hX2_eq (g : PowerSeries ℚ) : X ^ 2 * g = X * (X * g) := by ring
  rw [hX2_eq, hX2_eq] at hcancel_u
  have h1 := congrArg (fun g ↦ psDivX (psDivX g)) hcancel_u
  rw [psDivX_X_mul, psDivX_X_mul, psDivX_X_mul, psDivX_X_mul] at h1
  exact h1.symm

/-- Generating function $S_1(x) = A_1(x, 1) = \sum_{n \ge 0} \bigl(\sum_{m=0}^{2n}
\binom{2n}{m}^{-1}\bigr) x^n$ for sums over even rows. -/
noncomputable def sumS₁ : PowerSeries ℚ :=
  evalSecond 1 (fun n ↦ 2 * n) genFunA₁

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₁`. -/
theorem sumS₁_def : sumS₁ = evalSecond 1 (fun n ↦ 2 * n) genFunA₁ := by rfl

@[simp, grind =]
theorem coeff_sumS₁ (n : ℕ) :
    PowerSeries.coeff n sumS₁ = ∑ m ∈ Finset.range (2 * n + 1), recipBinom (2 * n) m := by
  rw [sumS₁_def, coeff_evalSecond]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [bivCoeff_genFunA₁, one_pow, mul_one]

/-- Closed-form identity for $S_1(x^2) = A_1(x^2, 1)$:
$S_1(x^2) = \frac{4x(\log(1 + x) - \log(1 - x)) - (x^2 + 4)\log(1 - x^2)}{(x^2 - 4)^2} +
\frac{2x^2 + 4}{(x^2 - 4)(x^2 - 1)}$. -/
theorem sumS₁_subst_sq_eq :
    sumS₁.subst (PowerSeries.X ^ 2 : PowerSeries ℚ) =
      (4 * PowerSeries.X *
            (PowerSeries.logOf (1 + PowerSeries.X) - PowerSeries.logOf (1 - PowerSeries.X)) -
          (PowerSeries.X ^ 2 + 4) * PowerSeries.logOf (1 - PowerSeries.X ^ 2)) *
        Ring.inverse ((PowerSeries.X ^ 2 - 4) ^ 2) +
      (2 * PowerSeries.X ^ 2 + 4) *
        Ring.inverse ((PowerSeries.X ^ 2 - 4) * (PowerSeries.X ^ 2 - 1)) := by
  have hS1 : sumS₁ = PowerSeries.mk fun n ↦
      PowerSeries.coeff (2 * n) (rowSumWeightedSeries 1 1) := by
    ext n
    rw [coeff_sumS₁, PowerSeries.coeff_mk, coeff_rowSumWeightedSeries]
    refine Finset.sum_congr rfl fun m _ ↦ by simp
  rw [hS1, subst_sq_add_neg_X, rowSumFullSeries_subst_neg_X, rowSumFullSeries_eq]
  let X : PowerSeries ℚ := PowerSeries.X
  let u1m : PowerSeries ℚ := 1 - X
  let u1p : PowerSeries ℚ := 1 + X
  let u2m : PowerSeries ℚ := 2 - X
  let u2p : PowerSeries ℚ := 2 + X
  have hu1m : IsUnit u1m := isUnit_ps_of_constantCoeff_ne_zero (by simp [u1m, X])
  have hu1p : IsUnit u1p := isUnit_ps_of_constantCoeff_ne_zero (by simp [u1p, X])
  have hu2m : IsUnit u2m := isUnit_ps_of_constantCoeff_ne_zero (by simp [u2m, X, map_ofNat])
  have hu2p : IsUnit u2p := isUnit_ps_of_constantCoeff_ne_zero (by simp [u2p, X, map_ofNat])
  have hlog12 : PowerSeries.logOf (1 - X ^ 2) =
      PowerSeries.logOf u1m + PowerSeries.logOf u1p := by
    rw [show 1 - X ^ 2 = u1m * u1p by dsimp only [u1m, u1p]; ring]
    exact PowerSeries.logOf_mul (by simp [u1m, X]) (by simp [u1p, X])
  have hd4sq : (X ^ 2 - 4) ^ 2 = u2m ^ 2 * u2p ^ 2 := by dsimp only [u2m, u2p]; ring
  have hd41 : (X ^ 2 - 4) * (X ^ 2 - 1) = u1m * u1p * u2m * u2p := by
    dsimp only [u1m, u1p, u2m, u2p]; ring
  let D : PowerSeries ℚ := u1m * u1p * u2m ^ 2 * u2p ^ 2
  have huD : IsUnit D := (((hu1m.mul hu1p).mul (hu2m.pow 2)).mul (hu2p.pow 2))
  refine huD.mul_left_cancel ?_
  have h_inv_2msq : u2m ^ 2 * Ring.inverse (u2m ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ (hu2m.pow 2)
  have h_inv_2psq : u2p ^ 2 * Ring.inverse (u2p ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ (hu2p.pow 2)
  have h_inv_12m : (u1m * u2m) * Ring.inverse (u1m * u2m) = 1 :=
    Ring.mul_inverse_cancel _ (hu1m.mul hu2m)
  have h_inv_12p : (u1p * u2p) * Ring.inverse (u1p * u2p) = 1 :=
    Ring.mul_inverse_cancel _ (hu1p.mul hu2p)
  have h_inv_1m : u1m * Ring.inverse u1m = 1 := Ring.mul_inverse_cancel _ hu1m
  have h_inv_1p : u1p * Ring.inverse u1p = 1 := Ring.mul_inverse_cancel _ hu1p
  have h_inv_4sq : (u2m ^ 2 * u2p ^ 2) * Ring.inverse ((u2m ^ 2 * u2p ^ 2)) = 1 :=
    Ring.mul_inverse_cancel _ ((hu2m.pow 2).mul (hu2p.pow 2))
  have h_inv_41 : (u1m * u1p * u2m * u2p) * Ring.inverse (u1m * u1p * u2m * u2p) = 1 :=
    Ring.mul_inverse_cancel _ (((hu1m.mul hu1p).mul hu2m).mul hu2p)
  rw [hlog12, hd4sq, hd41, Algebra.smul_def]
  have hc_half : PowerSeries.C (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  let Lm := PowerSeries.logOf u1m
  let Lp := PowerSeries.logOf u1p
  change D * (algebraMap ℚ (PowerSeries ℚ) (1 / 2) *
      ((-(2 * Lm) * Ring.inverse (u2m ^ 2) + X * Ring.inverse (u1m * u2m) + Ring.inverse u1m) +
        (-(2 * Lp) * Ring.inverse (u2p ^ 2) - X * Ring.inverse (u1p * u2p) + Ring.inverse u1p))) =
    D * ((4 * X * (Lp - Lm) - (X ^ 2 + 4) * (Lm + Lp)) * Ring.inverse (u2m ^ 2 * u2p ^ 2) +
      (2 * X ^ 2 + 4) * Ring.inverse (u1m * u1p * u2m * u2p))
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hlhs :
      D * (PowerSeries.C (1 / 2 : ℚ) *
        ((-(2 * Lm) * Ring.inverse (u2m ^ 2) + X * Ring.inverse (u1m * u2m) + Ring.inverse u1m) +
          (-(2 * Lp) * Ring.inverse (u2p ^ 2) - X * Ring.inverse (u1p * u2p) +
            Ring.inverse u1p))) =
        -(PowerSeries.C (1 / 2 : ℚ) * 2) * Lm * u1m * u1p * u2p ^ 2 *
            (u2m ^ 2 * Ring.inverse (u2m ^ 2)) +
          PowerSeries.C (1 / 2 : ℚ) * X * u1p * u2m * u2p ^ 2 *
            ((u1m * u2m) * Ring.inverse (u1m * u2m)) +
          PowerSeries.C (1 / 2 : ℚ) * u1p * u2m ^ 2 * u2p ^ 2 * (u1m * Ring.inverse u1m) -
          (PowerSeries.C (1 / 2 : ℚ) * 2) * Lp * u1m * u1p * u2m ^ 2 *
            (u2p ^ 2 * Ring.inverse (u2p ^ 2)) -
          PowerSeries.C (1 / 2 : ℚ) * X * u1m * u2m ^ 2 * u2p *
            ((u1p * u2p) * Ring.inverse (u1p * u2p)) +
          PowerSeries.C (1 / 2 : ℚ) * u1m * u2m ^ 2 * u2p ^ 2 * (u1p * Ring.inverse u1p) := by
    dsimp only [D]; ring
  have hrhs :
      D * ((4 * X * (Lp - Lm) - (X ^ 2 + 4) * (Lm + Lp)) * Ring.inverse (u2m ^ 2 * u2p ^ 2) +
          (2 * X ^ 2 + 4) * Ring.inverse (u1m * u1p * u2m * u2p)) =
        u1m * u1p * (4 * X * (Lp - Lm) - (X ^ 2 + 4) * (Lm + Lp)) *
            ((u2m ^ 2 * u2p ^ 2) * Ring.inverse (u2m ^ 2 * u2p ^ 2)) +
          u2m * u2p * (2 * X ^ 2 + 4) *
            ((u1m * u1p * u2m * u2p) * Ring.inverse (u1m * u1p * u2m * u2p)) := by
    dsimp only [D]; ring
  rw [hlhs, hrhs, h_inv_2msq, h_inv_12m, h_inv_1m, h_inv_2psq, h_inv_12p, h_inv_1p,
    h_inv_4sq, h_inv_41, hc_half]
  simp only [mul_one, one_mul]
  have hrat_poly :
      X * u1p * u2m * u2p ^ 2 + u1p * u2m ^ 2 * u2p ^ 2 - X * u1m * u2m ^ 2 * u2p +
        u1m * u2m ^ 2 * u2p ^ 2 = 2 * (u2m * u2p * (2 * X ^ 2 + 4)) := by
    dsimp only [u1m, u1p, u2m, u2p]; ring
  have hlog_poly :
      -(Lm * u1m * u1p * u2p ^ 2) - Lp * u1m * u1p * u2m ^ 2 =
        u1m * u1p * (4 * X * (Lp - Lm) - (X ^ 2 + 4) * (Lm + Lp)) := by
    dsimp only [u1m, u1p, u2m, u2p]; ring
  linear_combination hlog_poly + PowerSeries.C (1 / 2 : ℚ) * hrat_poly +
    (u2m * u2p * (2 * X ^ 2 + 4)) * hc_half

/-- Generating function $S_2(x) = A_1(x, x) = \sum_{n \ge 0}
\bigl(\sum_{m=0}^{\lfloor 2n/3 \rfloor} \binom{2(n - m)}{m}^{-1}\bigr) x^n$ for diagonal sums
of even rows. -/
noncomputable def sumS₂ : PowerSeries ℚ :=
  diagSubst genFunA₁

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₂`. -/
theorem sumS₂_def : sumS₂ = diagSubst genFunA₁ := by rfl

@[simp, grind =]
theorem coeff_sumS₂ (n : ℕ) :
    PowerSeries.coeff n sumS₂ =
      ∑ m ∈ Finset.range (2 * n / 3 + 1), recipBinom (2 * (n - m)) m := by
  rw [sumS₂_def, coeff_diagSubst]
  have hsub : Finset.range (2 * n / 3 + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ ↦ bivCoeff_genFunA₁ (n - m) m
  · intro m hm hnot
    simp only [Finset.mem_range, not_lt] at hm hnot
    rw [bivCoeff_genFunA₁, recipBinom_of_lt (by omega)]

/-- Generating function $S_3(x) = A_2(x, 1) = \sum_{n \ge 0}
\bigl(\sum_{m=0}^{\lfloor n/2 \rfloor} \binom{n}{2m}^{-1}\bigr) x^n$ for row sums over even
columns. -/
noncomputable def sumS₃ : PowerSeries ℚ :=
  evalSecond 1 (fun n ↦ n / 2) genFunA₂

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₃`. -/
theorem sumS₃_def : sumS₃ = evalSecond 1 (fun n ↦ n / 2) genFunA₂ := by rfl

@[simp, grind =]
theorem coeff_sumS₃ (n : ℕ) :
    PowerSeries.coeff n sumS₃ =
      ∑ m ∈ Finset.range (n / 2 + 1), recipBinom n (2 * m) := by
  rw [sumS₃_def, coeff_evalSecond]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [bivCoeff_genFunA₂, one_pow, mul_one]

/-- Closed-form identity for $S_3(x) = A_2(x, 1)$:
$S_3(x) = \frac{\log(1 - x^2)}{2x^2} + \frac{3}{(x - 2)(x - 1)(x + 1)} -
\frac{\log(1 - x)}{(2 - x)^2}$. -/
theorem sumS₃_eq :
    sumS₃ =
      (1 / 2 : ℚ) • psDivX (psDivX (PowerSeries.logOf (1 - PowerSeries.X ^ 2))) +
        3 * Ring.inverse ((PowerSeries.X - 2) * (PowerSeries.X - 1) * (PowerSeries.X + 1)) -
        PowerSeries.logOf (1 - PowerSeries.X) * Ring.inverse ((2 - PowerSeries.X) ^ 2) := by
  have hsplit :
      sumS₃ = (1 / 2 : ℚ) • (rowSumWeightedSeries 1 1 + rowSumWeightedSeries 1 (-1)) := by
    ext n
    rw [coeff_sumS₃, PowerSeries.coeff_smul, map_add, coeff_rowSumWeightedSeries,
      coeff_rowSumWeightedSeries, ← Finset.sum_add_distrib, smul_eq_mul]
    have hsum_even :
        (∑ m ∈ Finset.range (n + 1),
          (recipBinom n m * 1 ^ (n - m) * 1 ^ m +
            recipBinom n m * 1 ^ (n - m) * (-1 : ℚ) ^ m)) =
          ∑ m ∈ Finset.range (n + 1),
            if Even m then 2 * recipBinom n m else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [one_pow, mul_one]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have he : Even (k + k) := ⟨k, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h), ← two_mul k, pow_mul, neg_one_sq, one_pow]
        ring
      · have hno : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno), pow_succ, pow_mul, neg_one_sq, one_pow]
        ring
    rw [hsum_even]
    have hbij :
        (∑ k ∈ Finset.range (n / 2 + 1), 2 * recipBinom n (2 * k)) =
          ∑ m ∈ Finset.range (n + 1), if Even m then 2 * recipBinom n m else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, ⟨k, by omega⟩⟩
      · intro k₁ _ k₂ _ h; omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        obtain ⟨hmn, k, rfl⟩ := hm
        exact ⟨k, Finset.mem_range.mpr (by omega), by omega⟩
      · intros; rfl
    rw [← hbij, ← Finset.mul_sum]
    ring
  rw [hsplit, rowSumFullSeries_eq, rowSumAltSeries_eq]
  let X : PowerSeries ℚ := PowerSeries.X
  let u1m : PowerSeries ℚ := 1 - X
  let u1p : PowerSeries ℚ := X + 1
  let u2m : PowerSeries ℚ := 2 - X
  have hu1m : IsUnit u1m := isUnit_ps_of_constantCoeff_ne_zero (by simp [u1m, X])
  have hu1p : IsUnit u1p := isUnit_ps_of_constantCoeff_ne_zero (by simp [u1p, X])
  have hu2m : IsUnit u2m := isUnit_ps_of_constantCoeff_ne_zero (by simp [u2m, X, map_ofNat])
  have hden : (X - 2) * (X - 1) * (X + 1) = u2m * u1m * u1p := by
    dsimp only [u1m, u1p, u2m]; ring
  rw [hden]
  have hrat :
      (1 / 2 : ℚ) •
          (X * Ring.inverse (u1m * u2m) + 2 * Ring.inverse u1m + Ring.inverse u1p) =
        3 * Ring.inverse (u2m * u1m * u1p) := by
    have huD : IsUnit (u2m * u1m * u1p) := (hu2m.mul hu1m).mul hu1p
    refine huD.mul_left_cancel ?_
    have h_12m : (u1m * u2m) * Ring.inverse (u1m * u2m) = 1 :=
      Ring.mul_inverse_cancel _ (hu1m.mul hu2m)
    have h_1m : u1m * Ring.inverse u1m = 1 := Ring.mul_inverse_cancel _ hu1m
    have h_1p : u1p * Ring.inverse u1p = 1 := Ring.mul_inverse_cancel _ hu1p
    have h_all : (u2m * u1m * u1p) * Ring.inverse (u2m * u1m * u1p) = 1 :=
      Ring.mul_inverse_cancel _ huD
    have hc_half : PowerSeries.C (1 / 2 : ℚ) * 2 = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    have hlhs :
        (u2m * u1m * u1p) *
            (PowerSeries.C (1 / 2 : ℚ) *
              (X * Ring.inverse (u1m * u2m) + 2 * Ring.inverse u1m + Ring.inverse u1p)) =
          PowerSeries.C (1 / 2 : ℚ) *
            (X * u1p * ((u1m * u2m) * Ring.inverse (u1m * u2m)) +
              2 * u2m * u1p * (u1m * Ring.inverse u1m) +
              u2m * u1m * (u1p * Ring.inverse u1p)) := by ring
    rw [hlhs, h_12m, h_1m, h_1p, mul_one, mul_one, mul_one,
      show (u2m * u1m * u1p) * (3 * Ring.inverse (u2m * u1m * u1p)) =
        3 * ((u2m * u1m * u1p) * Ring.inverse (u2m * u1m * u1p)) by ring, h_all, mul_one]
    have hnum : X * u1p + 2 * u2m * u1p + u2m * u1m = 2 * (3 : PowerSeries ℚ) := by
      dsimp only [u1m, u1p, u2m]; ring
    rw [hnum, ← mul_assoc, hc_half, one_mul]
  let Q := psDivX (psDivX (PowerSeries.logOf (1 - X ^ 2)))
  let L := PowerSeries.logOf u1m
  have hlog_half : (1 / 2 : ℚ) • (-(2 * L) * Ring.inverse (u2m ^ 2)) =
      -(L * Ring.inverse (u2m ^ 2)) := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    have hc_half : PowerSeries.C (1 / 2 : ℚ) * 2 = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    linear_combination -(L * Ring.inverse (u2m ^ 2)) * hc_half
  change (1 / 2 : ℚ) •
      ((-(2 * L) * Ring.inverse (u2m ^ 2) + X * Ring.inverse (u1m * u2m) + Ring.inverse u1m) +
        (Q + Ring.inverse u1m + Ring.inverse u1p)) =
    (1 / 2 : ℚ) • Q + 3 * Ring.inverse (u2m * u1m * u1p) - L * Ring.inverse (u2m ^ 2)
  have hrearr :
      ((-(2 * L) * Ring.inverse (u2m ^ 2) + X * Ring.inverse (u1m * u2m) + Ring.inverse u1m) +
        (Q + Ring.inverse u1m + Ring.inverse u1p)) =
      Q + (-(2 * L) * Ring.inverse (u2m ^ 2)) +
        (X * Ring.inverse (u1m * u2m) + 2 * Ring.inverse u1m + Ring.inverse u1p) := by ring
  rw [hrearr, smul_add, smul_add, hlog_half, hrat]
  ring

/-- Generating function $S_4(x) = A_2(x, x) = \sum_{n \ge 0}
\bigl(\sum_{m=0}^{\lfloor n/3 \rfloor} \binom{n - m}{2m}^{-1}\bigr) x^n$ for diagonal sums of
even columns. -/
noncomputable def sumS₄ : PowerSeries ℚ :=
  diagSubst genFunA₂

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₄`. -/
theorem sumS₄_def : sumS₄ = diagSubst genFunA₂ := by rfl

@[simp, grind =]
theorem coeff_sumS₄ (n : ℕ) :
    PowerSeries.coeff n sumS₄ =
      ∑ m ∈ Finset.range (n / 3 + 1), recipBinom (n - m) (2 * m) := by
  rw [sumS₄_def, coeff_diagSubst]
  have hsub : Finset.range (n / 3 + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ ↦ bivCoeff_genFunA₂ (n - m) m
  · intro m hm hnot
    simp only [Finset.mem_range, not_lt] at hm hnot
    rw [bivCoeff_genFunA₂, recipBinom_of_lt (by omega)]

/-- Generating function $S_5(x) = A_3(x, 1) = \sum_{n \ge 1} \bigl(\sum_{m=0}^{2n - 1}
\binom{2n - 1}{m}^{-1}\bigr) x^n$ for sums over odd rows. -/
noncomputable def sumS₅ : PowerSeries ℚ :=
  evalSecond 1 (fun n ↦ 2 * n - 1) genFunA₃

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₅`. -/
theorem sumS₅_def : sumS₅ = evalSecond 1 (fun n ↦ 2 * n - 1) genFunA₃ := by rfl

@[simp, grind =]
theorem coeff_sumS₅ (n : ℕ) :
    PowerSeries.coeff n sumS₅ =
      if n = 0 then 0 else ∑ m ∈ Finset.range (2 * n), recipBinom (2 * n - 1) m := by
  rw [sumS₅_def, coeff_evalSecond]
  cases n with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [bivCoeff_genFunA₃_of_pos (Nat.succ_pos k), one_pow, mul_one]

/-- Closed-form identity for $S_5(x^2) = A_3(x^2, 1)$:
$S_5(x^2) = \frac{6x^2}{x^4 - 5x^2 + 4} + \frac{x \log(1 + x)}{(2 + x)^2} -
\frac{x \log(1 - x)}{(2 - x)^2}$. -/
theorem sumS₅_subst_sq_eq :
    sumS₅.subst (PowerSeries.X ^ 2 : PowerSeries ℚ) =
      (6 * PowerSeries.X ^ 2) *
          Ring.inverse (PowerSeries.X ^ 4 - 5 * PowerSeries.X ^ 2 + 4) +
        (PowerSeries.X * PowerSeries.logOf (1 + PowerSeries.X)) *
          Ring.inverse ((2 + PowerSeries.X) ^ 2) -
        (PowerSeries.X * PowerSeries.logOf (1 - PowerSeries.X)) *
          Ring.inverse ((2 - PowerSeries.X) ^ 2) := by
  have hS5 : sumS₅ = PowerSeries.mk fun n ↦
      if n = 0 then 0 else PowerSeries.coeff (2 * n - 1) (rowSumWeightedSeries 1 1) := by
    ext n
    rw [coeff_sumS₅, PowerSeries.coeff_mk]
    cases n with
    | zero => rfl
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k),
        coeff_rowSumWeightedSeries, show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega]
      refine Finset.sum_congr rfl fun m _ ↦ by simp
  rw [hS5, subst_sq_sub_neg_X, rowSumFullSeries_subst_neg_X, rowSumFullSeries_eq]
  let X : PowerSeries ℚ := PowerSeries.X
  let u1m : PowerSeries ℚ := 1 - X
  let u1p : PowerSeries ℚ := 1 + X
  let u2m : PowerSeries ℚ := 2 - X
  let u2p : PowerSeries ℚ := 2 + X
  have hu1m : IsUnit u1m := isUnit_ps_of_constantCoeff_ne_zero (by simp [u1m, X])
  have hu1p : IsUnit u1p := isUnit_ps_of_constantCoeff_ne_zero (by simp [u1p, X])
  have hu2m : IsUnit u2m := isUnit_ps_of_constantCoeff_ne_zero (by simp [u2m, X, map_ofNat])
  have hu2p : IsUnit u2p := isUnit_ps_of_constantCoeff_ne_zero (by simp [u2p, X, map_ofNat])
  have hd4 : X ^ 4 - 5 * X ^ 2 + 4 = u1m * u1p * u2m * u2p := by
    dsimp only [u1m, u1p, u2m, u2p]; ring
  rw [hd4, Algebra.smul_def, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  have hc_half : PowerSeries.C (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  have hrat :
      X * (PowerSeries.C (1 / 2 : ℚ) *
        (X * Ring.inverse (u1m * u2m) + Ring.inverse u1m +
          X * Ring.inverse (u1p * u2p) - Ring.inverse u1p)) =
        (6 * X ^ 2) * Ring.inverse (u1m * u1p * u2m * u2p) := by
    have huD : IsUnit (u1m * u1p * u2m * u2p) := ((hu1m.mul hu1p).mul hu2m).mul hu2p
    refine huD.mul_left_cancel ?_
    have h_12m : (u1m * u2m) * Ring.inverse (u1m * u2m) = 1 :=
      Ring.mul_inverse_cancel _ (hu1m.mul hu2m)
    have h_12p : (u1p * u2p) * Ring.inverse (u1p * u2p) = 1 :=
      Ring.mul_inverse_cancel _ (hu1p.mul hu2p)
    have h_1m : u1m * Ring.inverse u1m = 1 := Ring.mul_inverse_cancel _ hu1m
    have h_1p : u1p * Ring.inverse u1p = 1 := Ring.mul_inverse_cancel _ hu1p
    have h_all : (u1m * u1p * u2m * u2p) * Ring.inverse (u1m * u1p * u2m * u2p) = 1 :=
      Ring.mul_inverse_cancel _ huD
    have hlhs :
        (u1m * u1p * u2m * u2p) *
            (X * (PowerSeries.C (1 / 2 : ℚ) *
              (X * Ring.inverse (u1m * u2m) + Ring.inverse u1m +
                X * Ring.inverse (u1p * u2p) - Ring.inverse u1p))) =
          PowerSeries.C (1 / 2 : ℚ) *
            (X ^ 2 * u1p * u2p * ((u1m * u2m) * Ring.inverse (u1m * u2m)) +
              X * u1p * u2m * u2p * (u1m * Ring.inverse u1m) +
              X ^ 2 * u1m * u2m * ((u1p * u2p) * Ring.inverse (u1p * u2p)) -
              X * u1m * u2m * u2p * (u1p * Ring.inverse u1p)) := by ring
    rw [hlhs, h_12m, h_1m, h_12p, h_1p, mul_one, mul_one, mul_one, mul_one,
      show (u1m * u1p * u2m * u2p) * ((6 * X ^ 2) * Ring.inverse (u1m * u1p * u2m * u2p)) =
        (6 * X ^ 2) * ((u1m * u1p * u2m * u2p) * Ring.inverse (u1m * u1p * u2m * u2p)) by ring,
      h_all, mul_one]
    have hpoly :
        X ^ 2 * u1p * u2p + X * u1p * u2m * u2p + X ^ 2 * u1m * u2m - X * u1m * u2m * u2p =
          2 * (6 * X ^ 2) := by
      dsimp only [u1m, u1p, u2m, u2p]; ring
    rw [hpoly, ← mul_assoc, hc_half, one_mul]
  let Lm := PowerSeries.logOf u1m
  let Lp := PowerSeries.logOf u1p
  change X * (PowerSeries.C (1 / 2 : ℚ) *
      ((-(2 * Lm) * Ring.inverse (u2m ^ 2) + X * Ring.inverse (u1m * u2m) + Ring.inverse u1m) -
        (-(2 * Lp) * Ring.inverse (u2p ^ 2) - X * Ring.inverse (u1p * u2p) + Ring.inverse u1p))) =
    (6 * X ^ 2) * Ring.inverse (u1m * u1p * u2m * u2p) +
      (X * Lp) * Ring.inverse (u2p ^ 2) - (X * Lm) * Ring.inverse (u2m ^ 2)
  linear_combination hrat +
    ((X * Lp) * Ring.inverse (u2p ^ 2) - (X * Lm) * Ring.inverse (u2m ^ 2)) * hc_half

/-- Generating function $S_6(x) = A_3(x, x) = \sum_{n \ge 1}
\bigl(\sum_{m=0}^{\lfloor (2n - 1)/3 \rfloor} \binom{2(n - m) - 1}{m}^{-1}\bigr) x^n$ for diagonal
sums of odd rows. -/
noncomputable def sumS₆ : PowerSeries ℚ :=
  diagSubst genFunA₃

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₆`. -/
theorem sumS₆_def : sumS₆ = diagSubst genFunA₃ := by rfl

@[simp, grind =]
theorem coeff_sumS₆ (n : ℕ) :
    PowerSeries.coeff n sumS₆ =
      if n = 0 then 0
      else ∑ m ∈ Finset.range ((2 * n - 1) / 3 + 1), recipBinom (2 * (n - m) - 1) m := by
  rw [sumS₆_def, coeff_diagSubst]
  cases n with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    have hsub : Finset.range ((2 * (k + 1) - 1) / 3 + 1) ⊆ Finset.range (k + 1 + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      rw [bivCoeff_genFunA₃_of_pos (by omega)]
    · intro m hm hnot
      simp only [Finset.mem_range, not_lt] at hm hnot
      rw [bivCoeff_genFunA₃]
      split_ifs with hz
      · rfl
      · exact recipBinom_of_lt (by omega)

/-- Generating function $S_7(x) = A_4(x, 1) = \sum_{n \ge 0}
\bigl(\sum_{m=1}^{\lfloor (n + 1)/2 \rfloor} \binom{n}{2m - 1}^{-1}\bigr) x^n$ for row sums over
odd columns. -/
noncomputable def sumS₇ : PowerSeries ℚ :=
  evalSecond 1 (fun n ↦ (n + 1) / 2) genFunA₄

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₇`. -/
theorem sumS₇_def : sumS₇ = evalSecond 1 (fun n ↦ (n + 1) / 2) genFunA₄ := by rfl

@[simp, grind =]
theorem coeff_sumS₇ (n : ℕ) :
    PowerSeries.coeff n sumS₇ =
      ∑ m ∈ Finset.Icc 1 ((n + 1) / 2), recipBinom n (2 * m - 1) := by
  rw [sumS₇_def, coeff_evalSecond, Finset.range_eq_Ico]
  have hsplit : Finset.Ico 0 ((n + 1) / 2 + 1) =
      insert 0 (Finset.Icc 1 ((n + 1) / 2)) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), bivCoeff_genFunA₄, ite_eq_left rfl, zero_mul,
    zero_add]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
  rw [bivCoeff_genFunA₄_of_pos n hm1, one_pow, mul_one]

/-- Repaired closed-form identity for $S_7(x) = A_4(x, 1)$ (restoring the global factor $1/2$):
$S_7(x) = \frac{1}{2} \bigl(-\frac{\log(1 - x^2)}{x^2} - \frac{1}{x + 1} +
\frac{x}{(1 - x)(2 - x)} - \frac{2 \log(1 - x)}{(2 - x)^2}\bigr)$. -/
theorem sumS₇_eq :
    sumS₇ =
      (1 / 2 : ℚ) •
        (-psDivX (psDivX (PowerSeries.logOf (1 - PowerSeries.X ^ 2))) -
          Ring.inverse (PowerSeries.X + 1) +
          PowerSeries.X * Ring.inverse ((1 - PowerSeries.X) * (2 - PowerSeries.X)) -
          2 * PowerSeries.logOf (1 - PowerSeries.X) *
            Ring.inverse ((2 - PowerSeries.X) ^ 2)) := by
  have hsplit :
      sumS₇ = (1 / 2 : ℚ) • (rowSumWeightedSeries 1 1 - rowSumWeightedSeries 1 (-1)) := by
    ext n
    rw [coeff_sumS₇, PowerSeries.coeff_smul, map_sub, coeff_rowSumWeightedSeries,
      coeff_rowSumWeightedSeries, ← Finset.sum_sub_distrib, smul_eq_mul]
    have hsum_odd :
        (∑ m ∈ Finset.range (n + 1),
          (recipBinom n m * 1 ^ (n - m) * 1 ^ m -
            recipBinom n m * 1 ^ (n - m) * (-1 : ℚ) ^ m)) =
          ∑ m ∈ Finset.range (n + 1),
            if Odd m then 2 * recipBinom n m else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [one_pow, mul_one]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hno : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno), ← two_mul k, pow_mul, neg_one_sq,
          one_pow]
        ring
      · have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ho h), pow_succ, pow_mul, neg_one_sq, one_pow]
        ring
    rw [hsum_odd]
    have hbij :
        (∑ k ∈ Finset.Icc 1 ((n + 1) / 2), 2 * recipBinom n (2 * k - 1)) =
          ∑ m ∈ Finset.range (n + 1), if Odd m then 2 * recipBinom n m else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ ↦ 2 * k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, ⟨k - 1, by omega⟩⟩
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        obtain ⟨hmn, k, rfl⟩ := hm
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intros; rfl
    rw [← hbij, ← Finset.mul_sum]
    ring
  rw [hsplit, rowSumFullSeries_eq, rowSumAltSeries_eq]
  congr 1
  ring

/-- Generating function $S_8(x) = A_4(x, x) = \sum_{n \ge 0}
\bigl(\sum_{m=1}^{\lfloor (n + 1)/3 \rfloor} \binom{n - m}{2m - 1}^{-1}\bigr) x^n$ for diagonal
sums of odd columns. -/
noncomputable def sumS₈ : PowerSeries ℚ :=
  diagSubst genFunA₄

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₈`. -/
theorem sumS₈_def : sumS₈ = diagSubst genFunA₄ := by rfl

@[simp, grind =]
theorem coeff_sumS₈ (n : ℕ) :
    PowerSeries.coeff n sumS₈ =
      ∑ m ∈ Finset.Icc 1 ((n + 1) / 3), recipBinom (n - m) (2 * m - 1) := by
  rw [sumS₈_def, coeff_diagSubst, Finset.range_eq_Ico]
  have hsub : Finset.Ico 0 ((n + 1) / 3 + 1) ⊆ Finset.Ico 0 (n + 1) :=
    Finset.Ico_subset_Ico_right (by omega)
  rw [← Finset.sum_subset hsub]
  · have hsplit : Finset.Ico 0 ((n + 1) / 3 + 1) =
        insert 0 (Finset.Icc 1 ((n + 1) / 3)) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), bivCoeff_genFunA₄, ite_eq_left rfl, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    exact bivCoeff_genFunA₄_of_pos (n - m) hm1
  · intro m hm hnot
    simp only [Finset.mem_Ico] at hm hnot
    have hm1 : 0 < m := by omega
    rw [bivCoeff_genFunA₄_of_pos (n - m) hm1, recipBinom_of_lt (by omega)]

end ParitySums

/-! ### Integral-Modification Sums `S₉..S₁₄` (Section 4.1.5, lines 796--858) -/

section IntegralSums

open scoped Polynomial

private lemma evalY_dilogSeries (a : ℚ) :
    PowerSeries.evalY a ((dilogSeries ℚ).map Polynomial.C) = dilogSeries ℚ := by
  ext n
  rw [PowerSeries.evalY_def, PowerSeries.coeff_map, PowerSeries.coeff_map,
    Polynomial.coe_evalRingHom, Polynomial.eval_C]

private lemma bivCoeff_zero_left_formalLog_one_sub_X_zero_mul (u : MvPowerSeries (Fin 2) ℚ)
    (m : ℕ) :
    bivCoeff 0 m (MvPowerSeries.formalLog (1 - MvPowerSeries.X 0 * u)) = 0 := by
  rw [MvPowerSeries.formalLog_def, sub_sub_cancel_left]
  have h0 : MvPowerSeries.constantCoeff (-(MvPowerSeries.X 0 * u)) = 0 := by simp
  rw [bivCoeff_subst_powerSeries _ h0 0 m]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  cases k with
  | zero =>
    rw [PowerSeries.coeff_log, ite_eq_left rfl, zero_mul]
  | succ r =>
    have hmul : (-(MvPowerSeries.X 0 * u)) ^ (r + 1) =
        MvPowerSeries.X 0 * (MvPowerSeries.X 0 ^ r * (-u) ^ (r + 1)) := by
      rw [show -(MvPowerSeries.X 0 * u) = MvPowerSeries.X 0 * (-u) by ring, mul_pow,
        pow_succ']
      ring
    rw [hmul, bivCoeff_zero_X_zero_mul, mul_zero]

private lemma genFunK_cleared_eq :
    MvPowerSeries.X 0 * (1 - MvPowerSeries.X 0) ^ 2 *
        (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1) * genFunK =
      (1 - MvPowerSeries.X 0) * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1) *
          MvPowerSeries.formalLog (1 - MvPowerSeries.X 0) -
        (1 - MvPowerSeries.X 0) * (1 + (1 - 2 * MvPowerSeries.X 0) * MvPowerSeries.X 1) *
          MvPowerSeries.formalLog
            (1 - MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) +
        MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1) *
          ((dilogSeries ℚ).subst
              (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) -
            (dilogSeries ℚ).subst (MvPowerSeries.X 0)) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let w : MvPowerSeries (Fin 2) ℚ := 1 + (1 - x) * y
  let p : MvPowerSeries (Fin 2) ℚ := 1 + (1 - 2 * x) * y
  let u : MvPowerSeries (Fin 2) ℚ := x * w
  let L1 : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.formalLog (1 - x)
  let L2 : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.formalLog (1 - u)
  let D := (dilogSeries ℚ).subst u - (dilogSeries ℚ).subst x
  have hu1 : IsUnit (1 - x) := isUnit_one_sub_X_zero
  have huw : IsUnit w := by
    rw [show w = 1 + y - x * y by dsimp only [w]; ring]
    exact isUnit_one_add_X_one_sub_mul
  have h1 : (1 - x) * Ring.inverse (1 - x) = 1 := Ring.mul_inverse_cancel _ hu1
  have h1sq : (1 - x) ^ 2 * Ring.inverse ((1 - x) ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ (hu1.pow 2)
  have hw : w * Ring.inverse w = 1 := Ring.mul_inverse_cancel _ huw
  have hxL1 : x * divX L1 = L1 :=
    X_zero_mul_divX_eq fun m ↦ by
      rw [show L1 = MvPowerSeries.formalLog (1 - x * 1) by dsimp only [L1]; ring]
      exact bivCoeff_zero_left_formalLog_one_sub_X_zero_mul 1 m
  have hxL2 : x * divX L2 = L2 :=
    X_zero_mul_divX_eq fun m ↦ bivCoeff_zero_left_formalLog_one_sub_X_zero_mul w m
  rw [genFunK_def]
  change x * (1 - x) ^ 2 * w *
      (Ring.inverse (1 - x) * (divX L1 - p * Ring.inverse w * divX L2) +
        D * Ring.inverse ((1 - x) ^ 2)) =
    (1 - x) * w * L1 - (1 - x) * p * L2 + x * w * D
  calc
    x * (1 - x) ^ 2 * w *
        (Ring.inverse (1 - x) * (divX L1 - p * Ring.inverse w * divX L2) +
          D * Ring.inverse ((1 - x) ^ 2))
      = (1 - x) * w * ((1 - x) * Ring.inverse (1 - x)) * (x * divX L1) -
          (1 - x) * p * ((1 - x) * Ring.inverse (1 - x)) * (w * Ring.inverse w) *
            (x * divX L2) +
          x * w * D * ((1 - x) ^ 2 * Ring.inverse ((1 - x) ^ 2)) := by ring
    _ = (1 - x) * w * L1 - (1 - x) * p * L2 + x * w * D := by
        rw [h1, hw, h1sq, hxL1, hxL2, mul_one, mul_one, mul_one, mul_one]

/-- Generating function $S_9(x) = I(x, 1) = \sum_{n \ge 1} \bigl(\sum_{m=0}^n
\frac{1}{n \binom{n - 1}{m}}\bigr) x^n$ for row sums of $I(x, y)$. -/
noncomputable def sumS₉ : PowerSeries ℚ :=
  evalSecond 1 (fun n ↦ n) genFunI

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₉`. -/
theorem sumS₉_def : sumS₉ = evalSecond 1 (fun n ↦ n) genFunI := by rfl

@[simp, grind =]
theorem coeff_sumS₉ (n : ℕ) :
    PowerSeries.coeff n sumS₉ =
      if n = 0 then 0 else ∑ m ∈ Finset.range n, (n : ℚ)⁻¹ * recipBinom (n - 1) m := by
  rw [sumS₉_def, coeff_evalSecond]
  cases n with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), Finset.sum_range_succ]
    have hlast : bivCoeff (k + 1) (k + 1) genFunI * 1 ^ (k + 1) = 0 := by
      rw [bivCoeff_genFunI, ite_eq_right (Nat.succ_ne_zero k), one_pow, mul_one,
        Nat.add_sub_cancel, recipBinom_of_lt (Nat.lt_succ_self k), mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [bivCoeff_genFunI, ite_eq_right (Nat.succ_ne_zero k), one_pow, mul_one]

/-- For $n \ge 1$, the $m = n$ term $\frac{1}{n \binom{n - 1}{n}}$ vanishes, so
$[x^n] S_9(x) = \sum_{m=0}^n \frac{1}{n \binom{n - 1}{m}}$. -/
theorem coeff_sumS₉_range_succ {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n sumS₉ =
      ∑ m ∈ Finset.range (n + 1), (n : ℚ)⁻¹ * recipBinom (n - 1) m := by
  rw [coeff_sumS₉, ite_eq_right (by omega), Finset.sum_range_succ,
    recipBinom_of_lt (by omega), mul_zero, add_zero]

/-- Repaired closed-form identity for $S_9(x) = I(x, 1)$ (restoring the minus sign):
$S_9(x) = -\frac{2 \log(1 - x)}{2 - x}$. -/
theorem sumS₉_eq :
    sumS₉ = -(2 * PowerSeries.logOf (1 - PowerSeries.X)) * Ring.inverse (2 - PowerSeries.X) := by
  have hdeg : ∀ n m, n < m → bivCoeff n m genFunI = 0 := by
    intro n m hnm
    rw [bivCoeff_genFunI]
    split_ifs with h
    · rfl
    · rw [recipBinom_of_lt (by omega), mul_zero]
  have hmv :
      (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * genFunI =
        -MvPowerSeries.formalLog
          ((1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) := by
    rw [genFunI_eq_neg_div]
    have hu := isUnit_one_add_X_one_sub_mul (R := ℚ)
    calc
      ((1 : MvPowerSeries (Fin 2) ℚ) + MvPowerSeries.X 1 -
          MvPowerSeries.X 0 * MvPowerSeries.X 1) *
          (-MvPowerSeries.formalLog
              ((1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) *
            Ring.inverse (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))
        = -MvPowerSeries.formalLog
              ((1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) *
            ((1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
              Ring.inverse (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) := by
            ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hu, mul_one]
  let Xv : (ℚ[X])⟦X⟧ := PowerSeries.X
  let Yv : (ℚ[X])⟦X⟧ := PowerSeries.C Polynomial.X
  have hU_cc : PowerSeries.constantCoeff ((1 - Xv) * (1 - Xv * Yv)) = 1 := by simp [Xv, Yv]
  have hpoly :
      (1 + Yv - Xv * Yv) * mkPolyY (fun n ↦ n) genFunI =
        -PowerSeries.logOf ((1 - Xv) * (1 - Xv * Yv)) := by
    apply polyYToMv_injective ℚ
    simp only [Xv, Yv, map_add, map_sub, map_mul, map_neg, map_one, polyYToMv_X, polyYToMv_C_X,
      polyYToMv_logOf hU_cc]
    rw [polyYToMv_mkPolyY hdeg]
    exact hmv
  have hev := congrArg (PowerSeries.evalY (1 : ℚ)) hpoly
  rw [map_mul, map_sub, map_add, map_one, map_mul, PowerSeries.evalY_X, PowerSeries.evalY_C,
    Polynomial.eval_X, map_one, mul_one, map_neg, evalY_logOf 1 hU_cc, map_mul, map_sub,
    map_one, map_sub, map_one, map_mul, PowerSeries.evalY_X, PowerSeries.evalY_C,
    Polynomial.eval_X, map_one, mul_one, ← sq, logOf_ps_sq (by simp), ← evalSecond_def,
    ← sumS₉_def] at hev
  have h2 : (1 + 1 - PowerSeries.X : PowerSeries ℚ) = 2 - PowerSeries.X := by ring
  rw [h2] at hev
  have hu2 : IsUnit (2 - PowerSeries.X : PowerSeries ℚ) :=
    isUnit_ps_of_constantCoeff_ne_zero (by simp [map_ofNat])
  refine hu2.mul_left_cancel ?_
  calc
    (2 - PowerSeries.X) * sumS₉ = -(2 * PowerSeries.logOf (1 - PowerSeries.X)) := hev
    _ = -(2 * PowerSeries.logOf (1 - PowerSeries.X)) *
          ((2 - PowerSeries.X) * Ring.inverse (2 - PowerSeries.X)) := by
        rw [Ring.mul_inverse_cancel _ hu2, mul_one]
    _ = (2 - PowerSeries.X) *
          (-(2 * PowerSeries.logOf (1 - PowerSeries.X)) * Ring.inverse (2 - PowerSeries.X)) := by
        ring

/-- Generating function $S_{10}(x) = I(x, x) = \sum_{n \ge 1}
\bigl(\sum_{m=0}^{\lfloor (n - 1)/2 \rfloor} \frac{1}{(n - m)\binom{n - m - 1}{m}}\bigr) x^n$
for diagonal sums of $I(x, y)$. -/
noncomputable def sumS₁₀ : PowerSeries ℚ :=
  diagSubst genFunI

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₁₀`. -/
theorem sumS₁₀_def : sumS₁₀ = diagSubst genFunI := by rfl

@[simp, grind =]
theorem coeff_sumS₁₀ (n : ℕ) :
    PowerSeries.coeff n sumS₁₀ =
      if n = 0 then 0
      else ∑ m ∈ Finset.range ((n - 1) / 2 + 1),
        ((n : ℚ) - m)⁻¹ * recipBinom (n - m - 1) m := by
  rw [sumS₁₀_def, coeff_diagSubst]
  cases n with
  | zero => simp
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    have hsub : Finset.range (k / 2 + 1) ⊆ Finset.range (k + 1 + 1) :=
      Finset.range_mono (by omega)
    rw [show k + 1 - 1 = k by omega, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' := Finset.mem_range.mp hm
      rw [bivCoeff_genFunI, ite_eq_right (by omega), Nat.cast_sub (by omega)]
    · intro m hm hnot
      simp only [Finset.mem_range, not_lt] at hm hnot
      rw [bivCoeff_genFunI]
      split_ifs with hz
      · rfl
      · rw [recipBinom_of_lt (by omega), mul_zero]

/-- Closed-form identity for $S_{10}(x) = I(x, x)$:
$S_{10}(x) = \frac{\log(1 - x + x(x^2 - x))}{(x - 1)x - 1}$. -/
theorem sumS₁₀_eq :
    sumS₁₀ =
      PowerSeries.logOf
          (1 - PowerSeries.X + PowerSeries.X * (PowerSeries.X ^ 2 - PowerSeries.X)) *
        Ring.inverse ((PowerSeries.X - 1) * PowerSeries.X - 1) := by
  have hu : IsUnit ((MvPowerSeries.X 0 - 1) * MvPowerSeries.X 1 - 1 : MvPowerSeries (Fin 2) ℚ) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  rw [sumS₁₀_def, genFunI_def, map_mul, diagSubst_formalLog (by simp), diagSubst_ringInverse hu]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, diagSubst_X_zero, diagSubst_X_one]
  congr 2
  ring

/-- Factored closed-form identity for $S_{10}(x)$:
$S_{10}(x) = -\frac{\log((1 - x)(1 - x^2))}{1 + x - x^2}$. -/
theorem sumS₁₀_eq_factored :
    sumS₁₀ =
      -PowerSeries.logOf ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) *
        Ring.inverse (1 + PowerSeries.X - PowerSeries.X ^ 2) := by
  rw [sumS₁₀_eq]
  have harg :
      (1 - PowerSeries.X + PowerSeries.X * (PowerSeries.X ^ 2 - PowerSeries.X) :
          PowerSeries ℚ) =
        (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) := by ring
  have hden :
      ((PowerSeries.X - 1) * PowerSeries.X - 1 : PowerSeries ℚ) =
        -(1 + PowerSeries.X - PowerSeries.X ^ 2) := by ring
  have hu : IsUnit (1 + PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℚ) :=
    isUnit_ps_of_constantCoeff_ne_zero (by simp)
  rw [harg, hden, ring_inverse_ps_neg hu]
  ring

/-- Generating function $S_{11}(x) = J(x, 1) = \sum_{n \ge 1} \bigl(\sum_{m=1}^n
\frac{1}{n m \binom{n - 1}{m - 1}}\bigr) x^n$ for row sums of $J(x, y)$. -/
noncomputable def sumS₁₁ : PowerSeries ℚ :=
  evalSecond 1 (fun n ↦ n) genFunJ

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₁₁`. -/
theorem sumS₁₁_def : sumS₁₁ = evalSecond 1 (fun n ↦ n) genFunJ := by rfl

@[simp, grind =]
theorem coeff_sumS₁₁ (n : ℕ) :
    PowerSeries.coeff n sumS₁₁ =
      ∑ m ∈ Finset.Icc 1 n, ((n : ℚ) * m)⁻¹ * recipBinom (n - 1) (m - 1) := by
  rw [sumS₁₁_def, coeff_evalSecond, Finset.range_eq_Ico]
  have hsplit : Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), bivCoeff_genFunJ, ite_eq_left (Or.inr rfl), zero_mul,
    zero_add]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_Icc.mp hm
  rw [bivCoeff_genFunJ, ite_eq_right (by omega), one_pow, mul_one]

/-- Closed-form identity for $S_{11}(x) = J(x, 1)$:
$S_{11}(x) = \frac{\mathrm{Li}_2(2x - x^2) - \mathrm{Li}_2(x)}{1 - x}$. -/
theorem sumS₁₁_eq :
    sumS₁₁ =
      ((dilogSeries ℚ).subst (2 * PowerSeries.X - PowerSeries.X ^ 2) - dilogSeries ℚ) *
        Ring.inverse (1 - PowerSeries.X) := by
  have hdeg : ∀ n m, n < m → bivCoeff n m genFunJ = 0 := by
    intro n m hnm
    rw [bivCoeff_genFunJ]
    split_ifs with h
    · rfl
    · rw [recipBinom_of_lt (by omega), mul_zero]
  have hmv :
      (1 - MvPowerSeries.X 0) * genFunJ =
        (dilogSeries ℚ).subst
            (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) -
          (dilogSeries ℚ).subst (MvPowerSeries.X 0) := by
    rw [genFunJ_def]
    calc
      ((1 : MvPowerSeries (Fin 2) ℚ) - MvPowerSeries.X 0) *
          (((dilogSeries ℚ).subst
                (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) -
              (dilogSeries ℚ).subst (MvPowerSeries.X 0)) *
            Ring.inverse (1 - MvPowerSeries.X 0))
        = ((dilogSeries ℚ).subst
                (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1)) -
              (dilogSeries ℚ).subst (MvPowerSeries.X 0)) *
            ((1 - MvPowerSeries.X 0) * Ring.inverse (1 - MvPowerSeries.X 0)) := by ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ isUnit_one_sub_X_zero, mul_one]
  let Xv : (ℚ[X])⟦X⟧ := PowerSeries.X
  let Yv : (ℚ[X])⟦X⟧ := PowerSeries.C Polynomial.X
  let U : (ℚ[X])⟦X⟧ := Xv * (1 + (1 - Xv) * Yv)
  let D : (ℚ[X])⟦X⟧ := (dilogSeries ℚ).map Polynomial.C
  have hpoly : (1 - Xv) * mkPolyY (fun n ↦ n) genFunJ = D.subst U - D.subst Xv := by
    apply polyYToMv_injective ℚ
    simp only [Xv, Yv, U, D, map_sub, map_mul, map_one, polyYToMv_X]
    rw [polyYToMv_mkPolyY hdeg, polyYToMv_subst_polyY (dilogSeries ℚ) (by simp),
      polyYToMv_subst_polyY (dilogSeries ℚ) (by simp)]
    simp only [map_mul, map_add, map_sub, map_one, polyYToMv_X, polyYToMv_C_X]
    exact hmv
  have hev := congrArg (PowerSeries.evalY (1 : ℚ)) hpoly
  have hsU : PowerSeries.HasSubst U :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [U, Xv])
  rw [map_mul, map_sub, map_one, PowerSeries.evalY_X, map_sub, PowerSeries.evalY_subst 1 D hsU,
    PowerSeries.evalY_subst 1 D PowerSeries.HasSubst.X', evalY_dilogSeries 1,
    PowerSeries.evalY_X, PowerSeries.X_subst, ← evalSecond_def, ← sumS₁₁_def] at hev
  have hevU : PowerSeries.evalY 1 U = 2 * PowerSeries.X - PowerSeries.X ^ 2 := by
    simp only [U, Xv, Yv, map_mul, map_add, map_sub, map_one, PowerSeries.evalY_X,
      PowerSeries.evalY_C, Polynomial.eval_X, mul_one]
    ring
  rw [hevU] at hev
  have hu1 : IsUnit (1 - PowerSeries.X : PowerSeries ℚ) :=
    isUnit_ps_of_constantCoeff_ne_zero (by simp)
  refine hu1.mul_left_cancel ?_
  calc
    (1 - PowerSeries.X) * sumS₁₁
      = (dilogSeries ℚ).subst (2 * PowerSeries.X - PowerSeries.X ^ 2) - dilogSeries ℚ := hev
    _ = ((dilogSeries ℚ).subst (2 * PowerSeries.X - PowerSeries.X ^ 2) - dilogSeries ℚ) *
          ((1 - PowerSeries.X) * Ring.inverse (1 - PowerSeries.X)) := by
        rw [Ring.mul_inverse_cancel _ hu1, mul_one]
    _ = (1 - PowerSeries.X) *
          (((dilogSeries ℚ).subst (2 * PowerSeries.X - PowerSeries.X ^ 2) - dilogSeries ℚ) *
            Ring.inverse (1 - PowerSeries.X)) := by ring

/-- Generating function $S_{12}(x) = J(x, x) = \sum_{n \ge 2}
\bigl(\sum_{m=1}^{\lfloor n/2 \rfloor} \frac{1}{m(n - m)\binom{n - m - 1}{m - 1}}\bigr) x^n$
for diagonal sums of $J(x, y)$. -/
noncomputable def sumS₁₂ : PowerSeries ℚ :=
  diagSubst genFunJ

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₁₂`. -/
theorem sumS₁₂_def : sumS₁₂ = diagSubst genFunJ := by rfl

@[simp, grind =]
theorem coeff_sumS₁₂ (n : ℕ) :
    PowerSeries.coeff n sumS₁₂ =
      ∑ m ∈ Finset.Icc 1 (n / 2),
        ((m : ℚ) * ((n : ℚ) - m))⁻¹ * recipBinom (n - m - 1) (m - 1) := by
  rw [sumS₁₂_def, coeff_diagSubst, Finset.range_eq_Ico]
  have hsub : Finset.Ico 0 (n / 2 + 1) ⊆ Finset.Ico 0 (n + 1) :=
    Finset.Ico_subset_Ico_right (by omega)
  rw [← Finset.sum_subset hsub]
  · have hsplit : Finset.Ico 0 (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), bivCoeff_genFunJ, ite_eq_left (Or.inr rfl), zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_Icc.mp hm
    rw [bivCoeff_genFunJ, ite_eq_right (by omega), Nat.cast_sub (by omega)]
    ring
  · intro m hm hnot
    simp only [Finset.mem_Ico] at hm hnot
    rw [bivCoeff_genFunJ]
    split_ifs with h
    · rfl
    · rw [recipBinom_of_lt (by omega), mul_zero]

/-- Closed-form identity for $S_{12}(x) = J(x, x)$:
$S_{12}(x) = \frac{\mathrm{Li}_2(x + x^2 - x^3) - \mathrm{Li}_2(x)}{1 - x}$. -/
theorem sumS₁₂_eq :
    sumS₁₂ =
      ((dilogSeries ℚ).subst (PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3) -
          dilogSeries ℚ) *
        Ring.inverse (1 - PowerSeries.X) := by
  have hu : PowerSeries.HasSubst
      (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1) :
        MvPowerSeries (Fin 2) ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [sumS₁₂_def, genFunJ_def, map_mul, map_sub,
    diagSubst_powerSeries_subst _ hu,
    diagSubst_powerSeries_subst _ (PowerSeries.HasSubst.X 0),
    diagSubst_ringInverse isUnit_one_sub_X_zero]
  simp only [map_sub, map_add, map_mul, map_one, diagSubst_X_zero, diagSubst_X_one,
    PowerSeries.X_subst]
  congr 2
  ring

/-- Generating function $S_{13}(x) = K(x, 1) = \sum_{n \ge 0} \bigl(\sum_{m=1}^{n + 1}
\frac{1}{m \binom{n}{m - 1}}\bigr) x^n$ for row sums of $K(x, y)$. -/
noncomputable def sumS₁₃ : PowerSeries ℚ :=
  evalSecond 1 (fun n ↦ n + 1) genFunK

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₁₃`. -/
theorem sumS₁₃_def : sumS₁₃ = evalSecond 1 (fun n ↦ n + 1) genFunK := by rfl

@[simp, grind =]
theorem coeff_sumS₁₃ (n : ℕ) :
    PowerSeries.coeff n sumS₁₃ =
      ∑ m ∈ Finset.Icc 1 (n + 1), (m : ℚ)⁻¹ * recipBinom n (m - 1) := by
  rw [sumS₁₃_def, coeff_evalSecond, Finset.range_eq_Ico]
  have hsplit : Finset.Ico 0 (n + 1 + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), bivCoeff_genFunK, ite_eq_left rfl, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 := (Finset.mem_Icc.mp hm).1
  rw [bivCoeff_genFunK, ite_eq_right (by omega), one_pow, mul_one]

/-- Closed-form identity for $S_{13}(x) = K(x, 1)$:
$S_{13}(x) = \frac{\mathrm{Li}_2(2x - x^2) - \mathrm{Li}_2(x)}{(1 - x)^2} +
\frac{(3x - 2)\log(1 - x)}{(x - 2)(x - 1)x}$. -/
theorem sumS₁₃_eq :
    sumS₁₃ =
      ((dilogSeries ℚ).subst (2 * PowerSeries.X - PowerSeries.X ^ 2) - dilogSeries ℚ) *
          Ring.inverse ((1 - PowerSeries.X) ^ 2) +
        (3 * PowerSeries.X - 2) * psDivX (PowerSeries.logOf (1 - PowerSeries.X)) *
          Ring.inverse ((PowerSeries.X - 2) * (PowerSeries.X - 1)) := by
  have hdeg : ∀ n m, n + 1 < m → bivCoeff n m genFunK = 0 := by
    intro n m hnm
    rw [bivCoeff_genFunK]
    split_ifs with h
    · rfl
    · rw [recipBinom_of_lt (by omega), mul_zero]
  let Xv : (ℚ[X])⟦X⟧ := PowerSeries.X
  let Yv : (ℚ[X])⟦X⟧ := PowerSeries.C Polynomial.X
  let W : (ℚ[X])⟦X⟧ := 1 + (1 - Xv) * Yv
  let P : (ℚ[X])⟦X⟧ := 1 + (1 - 2 * Xv) * Yv
  let U : (ℚ[X])⟦X⟧ := Xv * W
  let D : (ℚ[X])⟦X⟧ := (dilogSeries ℚ).map Polynomial.C
  have h1X_cc : PowerSeries.constantCoeff (1 - Xv) = 1 := by simp [Xv]
  have h1U_cc : PowerSeries.constantCoeff (1 - U) = 1 := by simp [U, Xv]
  have hpoly :
      Xv * (1 - Xv) ^ 2 * W * mkPolyY (fun n ↦ n + 1) genFunK =
        (1 - Xv) * W * PowerSeries.logOf (1 - Xv) -
          (1 - Xv) * P * PowerSeries.logOf (1 - U) +
          Xv * W * (D.subst U - D.subst Xv) := by
    apply polyYToMv_injective ℚ
    simp only [Xv, Yv, W, P, U, D, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      polyYToMv_X, polyYToMv_C_X, polyYToMv_logOf h1X_cc, polyYToMv_logOf h1U_cc]
    rw [polyYToMv_mkPolyY hdeg, polyYToMv_subst_polyY (dilogSeries ℚ) (by simp),
      polyYToMv_subst_polyY (dilogSeries ℚ) (by simp)]
    simp only [map_mul, map_add, map_sub, map_one, polyYToMv_X, polyYToMv_C_X]
    exact genFunK_cleared_eq
  have hev := congrArg (PowerSeries.evalY (1 : ℚ)) hpoly
  have hsU : PowerSeries.HasSubst U :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [U, Xv])
  have hevW : PowerSeries.evalY 1 W = 2 - PowerSeries.X := by
    simp only [W, Xv, Yv, map_add, map_one, map_mul, map_sub, PowerSeries.evalY_X,
      PowerSeries.evalY_C, Polynomial.eval_X, mul_one]
    ring
  have hevP : PowerSeries.evalY 1 P = 2 * (1 - PowerSeries.X) := by
    simp only [P, Xv, Yv, map_add, map_one, map_mul, map_sub, map_ofNat, PowerSeries.evalY_X,
      PowerSeries.evalY_C, Polynomial.eval_X, mul_one]
    ring
  have hevU : PowerSeries.evalY 1 U = 2 * PowerSeries.X - PowerSeries.X ^ 2 := by
    simp only [U, Xv]
    rw [map_mul, PowerSeries.evalY_X, hevW]
    ring
  have hev_log1X : PowerSeries.evalY 1 (PowerSeries.logOf (1 - Xv)) =
      PowerSeries.logOf (1 - PowerSeries.X) := by
    rw [evalY_logOf 1 h1X_cc]
    simp [Xv]
  have hev_log1U : PowerSeries.evalY 1 (PowerSeries.logOf (1 - U)) =
      2 * PowerSeries.logOf (1 - PowerSeries.X) := by
    rw [evalY_logOf 1 h1U_cc, map_sub, map_one, hevU,
      show (1 - (2 * PowerSeries.X - PowerSeries.X ^ 2) : PowerSeries ℚ) =
        (1 - PowerSeries.X) ^ 2 by ring,
      logOf_ps_sq (by simp)]
  simp only [map_add, map_sub, map_mul, map_pow, map_one] at hev
  rw [PowerSeries.evalY_X, hevW, hevP, hev_log1X, hev_log1U, PowerSeries.evalY_subst 1 D hsU,
    PowerSeries.evalY_subst 1 D PowerSeries.HasSubst.X', evalY_dilogSeries 1,
    PowerSeries.evalY_X, PowerSeries.X_subst, hevU, ← evalSecond_def, ← sumS₁₃_def] at hev
  let x : PowerSeries ℚ := PowerSeries.X
  have hL : x * psDivX (PowerSeries.logOf (1 - x)) = PowerSeries.logOf (1 - x) :=
    X_mul_psDivX_eq (PowerSeries.constantCoeff_logOf (by simp [x]))
  have hlog_simp :
      (1 - x) * (2 - x) * PowerSeries.logOf (1 - x) -
          (1 - x) * (2 * (1 - x)) * (2 * PowerSeries.logOf (1 - x)) =
        x * ((1 - x) * (3 * x - 2) * psDivX (PowerSeries.logOf (1 - x))) := by
    calc
      (1 - x) * (2 - x) * PowerSeries.logOf (1 - x) -
          (1 - x) * (2 * (1 - x)) * (2 * PowerSeries.logOf (1 - x))
        = (1 - x) * (3 * x - 2) * PowerSeries.logOf (1 - x) := by ring
      _ = (1 - x) * (3 * x - 2) * (x * psDivX (PowerSeries.logOf (1 - x))) := by rw [hL]
      _ = x * ((1 - x) * (3 * x - 2) * psDivX (PowerSeries.logOf (1 - x))) := by ring
  rw [hlog_simp] at hev
  have hX_eq :
      x * ((1 - x) ^ 2 * (2 - x) * sumS₁₃) =
        x *
          ((1 - x) * (3 * x - 2) * psDivX (PowerSeries.logOf (1 - x)) +
            (2 - x) * ((dilogSeries ℚ).subst (2 * x - x ^ 2) - dilogSeries ℚ)) := by
    linear_combination hev
  have hcl :
      (1 - x) ^ 2 * (2 - x) * sumS₁₃ =
        (1 - x) * (3 * x - 2) * psDivX (PowerSeries.logOf (1 - x)) +
          (2 - x) * ((dilogSeries ℚ).subst (2 * x - x ^ 2) - dilogSeries ℚ) := by
    have hdiv := congrArg psDivX hX_eq
    simpa only [x, psDivX_X_mul] using hdiv
  let u1 : PowerSeries ℚ := 1 - x
  let u2 : PowerSeries ℚ := 2 - x
  have hu1 : IsUnit u1 := isUnit_ps_of_constantCoeff_ne_zero (by simp [u1, x])
  have hu2 : IsUnit u2 := isUnit_ps_of_constantCoeff_ne_zero (by simp [u2, x, map_ofNat])
  have huD : IsUnit (u1 ^ 2 * u2) := (hu1.pow 2).mul hu2
  refine huD.mul_left_cancel ?_
  have h1sq : u1 ^ 2 * Ring.inverse (u1 ^ 2) = 1 := Ring.mul_inverse_cancel _ (hu1.pow 2)
  have hden21 : (x - 2) * (x - 1) = u2 * u1 := by dsimp only [u1, u2]; ring
  have h12 : (u2 * u1) * Ring.inverse (u2 * u1) = 1 := Ring.mul_inverse_cancel _ (hu2.mul hu1)
  change u1 ^ 2 * u2 * sumS₁₃ =
    u1 ^ 2 * u2 *
      (((dilogSeries ℚ).subst (2 * x - x ^ 2) - dilogSeries ℚ) * Ring.inverse (u1 ^ 2) +
        (3 * x - 2) * psDivX (PowerSeries.logOf (1 - x)) * Ring.inverse ((x - 2) * (x - 1)))
  rw [hden21, hcl]
  calc
    u1 * (3 * x - 2) * psDivX (PowerSeries.logOf (1 - x)) +
        u2 * ((dilogSeries ℚ).subst (2 * x - x ^ 2) - dilogSeries ℚ)
      = u2 * ((dilogSeries ℚ).subst (2 * x - x ^ 2) - dilogSeries ℚ) *
            (u1 ^ 2 * Ring.inverse (u1 ^ 2)) +
          u1 * (3 * x - 2) * psDivX (PowerSeries.logOf (1 - x)) *
            ((u2 * u1) * Ring.inverse (u2 * u1)) := by
          rw [h1sq, h12, mul_one, mul_one, add_comm]
    _ = _ := by ring

/-- Generating function $S_{14}(x) = K(x, x) = \sum_{n \ge 1}
\bigl(\sum_{m=1}^{\lfloor (n + 1)/2 \rfloor} \frac{1}{m \binom{n - m}{m - 1}}\bigr) x^n$
for diagonal sums of $K(x, y)$. -/
noncomputable def sumS₁₄ : PowerSeries ℚ :=
  diagSubst genFunK

/-- Definitional unfolding of `Papers.arxiv_2602_07822.sumS₁₄`. -/
theorem sumS₁₄_def : sumS₁₄ = diagSubst genFunK := by rfl

@[simp, grind =]
theorem coeff_sumS₁₄ (n : ℕ) :
    PowerSeries.coeff n sumS₁₄ =
      ∑ m ∈ Finset.Icc 1 ((n + 1) / 2), (m : ℚ)⁻¹ * recipBinom (n - m) (m - 1) := by
  rw [sumS₁₄_def, coeff_diagSubst, Finset.range_eq_Ico]
  have hsub : Finset.Ico 0 ((n + 1) / 2 + 1) ⊆ Finset.Ico 0 (n + 1) :=
    Finset.Ico_subset_Ico_right (by omega)
  rw [← Finset.sum_subset hsub]
  · have hsplit : Finset.Ico 0 ((n + 1) / 2 + 1) = insert 0 (Finset.Icc 1 ((n + 1) / 2)) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), bivCoeff_genFunK, ite_eq_left rfl, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    rw [bivCoeff_genFunK, ite_eq_right (by omega)]
  · intro m hm hnot
    simp only [Finset.mem_Ico] at hm hnot
    rw [bivCoeff_genFunK]
    split_ifs with h
    · rfl
    · rw [recipBinom_of_lt (by omega), mul_zero]

/-- Closed-form identity for $S_{14}(x) = K(x, x)$:
$S_{14}(x) = \frac{\mathrm{Li}_2(x + x^2 - x^3) - \mathrm{Li}_2(x)}{(1 - x)^2} +
\frac{(2x^2 - x - 1)\log(1 + x) + (3x^2 - x - 1)\log(1 - x)}{(x - 1)x(x^2 - x - 1)}$. -/
theorem sumS₁₄_eq :
    sumS₁₄ =
      ((dilogSeries ℚ).subst (PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3) -
          dilogSeries ℚ) *
          Ring.inverse ((1 - PowerSeries.X) ^ 2) +
        psDivX
            ((2 * PowerSeries.X ^ 2 - PowerSeries.X - 1) *
                PowerSeries.logOf (1 + PowerSeries.X) +
              (3 * PowerSeries.X ^ 2 - PowerSeries.X - 1) *
                PowerSeries.logOf (1 - PowerSeries.X)) *
          Ring.inverse ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 - PowerSeries.X - 1)) := by
  let x : PowerSeries ℚ := PowerSeries.X
  have hu : PowerSeries.HasSubst
      (MvPowerSeries.X 0 * (1 + (1 - MvPowerSeries.X 0) * MvPowerSeries.X 1) :
        MvPowerSeries (Fin 2) ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hdiag := congrArg diagSubst genFunK_cleared_eq
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at hdiag
  rw [diagSubst_formalLog (by simp), diagSubst_formalLog (by simp),
    diagSubst_powerSeries_subst _ hu,
    diagSubst_powerSeries_subst _ (PowerSeries.HasSubst.X 0)] at hdiag
  simp only [map_sub, map_add, map_mul, map_one, diagSubst_X_zero, diagSubst_X_one,
    PowerSeries.X_subst] at hdiag
  rw [← sumS₁₄_def] at hdiag
  have hlog_fac :
      (1 - x * (1 + (1 - x) * x) : PowerSeries ℚ) = (1 - x) ^ 2 * (1 + x) := by ring
  have hlog_split :
      PowerSeries.logOf ((1 - x) ^ 2 * (1 + x)) =
        2 * PowerSeries.logOf (1 - x) + PowerSeries.logOf (1 + x) := by
    rw [PowerSeries.logOf_mul (f := (1 - x) ^ 2) (g := 1 + x) (by simp [x]) (by simp [x]),
      logOf_ps_sq (u := 1 - x) (by simp [x])]
  have harg_poly : x * (1 + (1 - x) * x) = x + x ^ 2 - x ^ 3 := by ring
  have hw_poly : 1 + (1 - x) * x = 1 + x - x ^ 2 := by ring
  have hp_poly : 1 + (1 - 2 * x) * x = 1 + x - 2 * x ^ 2 := by ring
  change x * (1 - x) ^ 2 * (1 + (1 - x) * x) * sumS₁₄ =
      (1 - x) * (1 + (1 - x) * x) * PowerSeries.logOf (1 - x) -
        (1 - x) * (1 + (1 - 2 * x) * x) * PowerSeries.logOf (1 - x * (1 + (1 - x) * x)) +
        x * (1 + (1 - x) * x) *
          ((dilogSeries ℚ).subst (x * (1 + (1 - x) * x)) - dilogSeries ℚ) at hdiag
  rw [hlog_fac, hlog_split, harg_poly, hw_poly, hp_poly] at hdiag
  let Lcomb : PowerSeries ℚ :=
    (2 * x ^ 2 - x - 1) * PowerSeries.logOf (1 + x) +
      (3 * x ^ 2 - x - 1) * PowerSeries.logOf (1 - x)
  have hLcomb_cc : PowerSeries.constantCoeff Lcomb = 0 := by
    dsimp only [Lcomb]
    rw [map_add, map_mul, map_mul, PowerSeries.constantCoeff_logOf (by simp [x]),
      PowerSeries.constantCoeff_logOf (by simp [x]), mul_zero, mul_zero, add_zero]
  have hxL : x * psDivX Lcomb = Lcomb := X_mul_psDivX_eq hLcomb_cc
  have hlog_rearr :
      (1 - x) * (1 + x - x ^ 2) * PowerSeries.logOf (1 - x) -
          (1 - x) * (1 + x - 2 * x ^ 2) *
            (2 * PowerSeries.logOf (1 - x) + PowerSeries.logOf (1 + x)) =
        x * ((1 - x) * psDivX Lcomb) := by
    calc
      (1 - x) * (1 + x - x ^ 2) * PowerSeries.logOf (1 - x) -
          (1 - x) * (1 + x - 2 * x ^ 2) *
            (2 * PowerSeries.logOf (1 - x) + PowerSeries.logOf (1 + x))
        = (1 - x) * Lcomb := by dsimp only [Lcomb]; ring
      _ = (1 - x) * (x * psDivX Lcomb) := by rw [hxL]
      _ = x * ((1 - x) * psDivX Lcomb) := by ring
  rw [hlog_rearr] at hdiag
  have hx_eq :
      x * ((1 - x) ^ 2 * (1 + x - x ^ 2) * sumS₁₄) =
        x * ((1 - x) * psDivX Lcomb +
          (1 + x - x ^ 2) * ((dilogSeries ℚ).subst (x + x ^ 2 - x ^ 3) - dilogSeries ℚ)) := by
    linear_combination hdiag
  have hcl :
      (1 - x) ^ 2 * (1 + x - x ^ 2) * sumS₁₄ =
        (1 - x) * psDivX Lcomb +
          (1 + x - x ^ 2) * ((dilogSeries ℚ).subst (x + x ^ 2 - x ^ 3) - dilogSeries ℚ) := by
    have hdiv := congrArg psDivX hx_eq
    simpa only [x, psDivX_X_mul] using hdiv
  let u1 : PowerSeries ℚ := 1 - x
  let uq : PowerSeries ℚ := 1 + x - x ^ 2
  have hu1 : IsUnit u1 := isUnit_ps_of_constantCoeff_ne_zero (by simp [u1, x])
  have huq : IsUnit uq := isUnit_ps_of_constantCoeff_ne_zero (by simp [uq, x])
  have huD : IsUnit (u1 ^ 2 * uq) := (hu1.pow 2).mul huq
  refine huD.mul_left_cancel ?_
  have h1sq : u1 ^ 2 * Ring.inverse (u1 ^ 2) = 1 := Ring.mul_inverse_cancel _ (hu1.pow 2)
  have hdenq : (x - 1) * (x ^ 2 - x - 1) = uq * u1 := by dsimp only [u1, uq]; ring
  have hq1 : (uq * u1) * Ring.inverse (uq * u1) = 1 := Ring.mul_inverse_cancel _ (huq.mul hu1)
  change u1 ^ 2 * uq * sumS₁₄ =
    u1 ^ 2 * uq *
      (((dilogSeries ℚ).subst (x + x ^ 2 - x ^ 3) - dilogSeries ℚ) * Ring.inverse (u1 ^ 2) +
        psDivX Lcomb * Ring.inverse ((x - 1) * (x ^ 2 - x - 1)))
  rw [hdenq, hcl]
  calc
    u1 * psDivX Lcomb + uq * ((dilogSeries ℚ).subst (x + x ^ 2 - x ^ 3) - dilogSeries ℚ)
      = uq * ((dilogSeries ℚ).subst (x + x ^ 2 - x ^ 3) - dilogSeries ℚ) *
            (u1 ^ 2 * Ring.inverse (u1 ^ 2)) +
          u1 * psDivX Lcomb * ((uq * u1) * Ring.inverse (uq * u1)) := by
          rw [h1sq, hq1, mul_one, mul_one, add_comm]
    _ = _ := by ring

end IntegralSums

/-! ### Compiled-Source Discrepancy Disproofs for `S₇` and `S₉` (Errata 7--8) -/

section CompiledSourceErrata

/-- **Erratum 7 (`S₇`, lines 780--785)**: the printed formula omits the overall factor $1/2$,
giving $[x^1] = 2 \ne 1 = [x^1] S_7$. -/
theorem erratum_printed_S7_ne :
    -psDivX (psDivX (PowerSeries.logOf (1 - PowerSeries.X ^ 2))) -
        Ring.inverse (PowerSeries.X + 1) +
        PowerSeries.X * Ring.inverse ((1 - PowerSeries.X) * (2 - PowerSeries.X)) -
        2 * PowerSeries.logOf (1 - PowerSeries.X) * Ring.inverse ((2 - PowerSeries.X) ^ 2) ≠
      sumS₇ := by
  intro h
  have h2 := congrArg (PowerSeries.coeff 1) sumS₇_eq
  rw [h, PowerSeries.coeff_smul, smul_eq_mul] at h2
  have hc : PowerSeries.coeff 1 sumS₇ = 1 := by
    rw [coeff_sumS₇]
    simp [recipBinom_def]
  rw [hc] at h2
  norm_num at h2

/-- **Erratum 8 (`S₉`, line 806)**: the printed formula $S_9(x) = \frac{2\log(1 - x)}{2 - x}$
misses the minus sign, giving $[x^1] = -1 \ne 1 = [x^1] S_9$. -/
theorem erratum_printed_S9_ne :
    (2 * PowerSeries.logOf (1 - PowerSeries.X)) * Ring.inverse (2 - PowerSeries.X) ≠ sumS₉ := by
  intro h
  have hneg : sumS₉ = -sumS₉ := by
    calc
      sumS₉ = -(2 * PowerSeries.logOf (1 - PowerSeries.X)) * Ring.inverse (2 - PowerSeries.X) :=
          sumS₉_eq
      _ = -((2 * PowerSeries.logOf (1 - PowerSeries.X)) * Ring.inverse (2 - PowerSeries.X)) := by
          ring
      _ = -sumS₉ := by rw [h]
  have hc1 := congrArg (PowerSeries.coeff 1) hneg
  have hc : PowerSeries.coeff 1 sumS₉ = 1 := by
    rw [coeff_sumS₉]
    simp [recipBinom_def]
  rw [map_neg, hc] at hc1
  norm_num at hc1

end CompiledSourceErrata

end Papers.arxiv_2602_07822
