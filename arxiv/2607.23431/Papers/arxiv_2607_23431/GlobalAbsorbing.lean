module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.EnergyAbsorbing
public import Papers.arxiv_2607_23431.LinearizedDecay

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Global Existence and Step-Down Absorbing Ball via the $I$-Method ($0 \le \ell \le 1$)

Section 5 $I$-method global existence and step-down absorbing ball for the quadratic ($p = 2$)
damped Benjamin–Bona–Mahony equation on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ across the full
low-regularity range $0 \le \ell \le 1$, proved under standard Lean axioms.

## Main declarations

* `iOpZero_bbmBilin`, `iOpZero_bbmNonlin_two`: exact identification of $I_N$ applied to
  `bbmBilin` and `bbmNonlin 2` with `iOpBilin`.
* `norm_iOpBilin_mixed_le`, `norm_iOpBilin_self_forcing_le`: $N$-tracked bilinear bounds on
  `iOpBilin` for all $0 \le \ell \le 1$ and $N \ge 1$.
* `iOp_single_stage_bootstrap`: single-stage $I_N$ energy bootstrap on $z = u - v$, yielding
  large-data global existence, uniqueness, real-valuedness, and exponential-plus-forcing $I_N$
  energy decay.
* `hEll_lt_one_global_absorbing`: iterated step-down global absorbing ball at period multiples
  $k\theta$ for all $0 \le \ell \le 1$ and all real-valued initial data $\phi \in H^\ell_0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology
open scoped ENNReal

/-! ### Section 1: Bridge Between `iOpZero`, `bbmBilin`, and `bbmNonlin 2` -/

section BridgeIOpBilin

/-- Exact identification of $I_N ((I - \Delta)^{-1} \partial_x (u v))$ with `iOpBilin`. -/
theorem iOpZero_bbmBilin (N : ℝ) (hN : 1 ≤ N) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u v : HPerZero ℓ) :
    iOpZero N hN ℓ hℓ0 hℓ1 (bbmBilin hℓ0 u v) = iOpBilin N hN ℓ hℓ0 hℓ1 u.1 v.1 := by
  refine HPerZero.ext fun k ↦ ?_
  rw [iOpZero_coeff, bbmBilin_def, bbmMultilin_coeff, iOpBilin_coeff_eq_fourierCoeff]
  have hprod :
      (fun x : UnitAddCircle ↦
        ∏ j : Fin 2, (hPerToL2 (nonneg_of_kimKwak_exp le_rfl (kimKwakExp_two_le hℓ0))
          (![u.1, v.1] j) : UnitAddCircle → ℂ) x) =
      fun x : UnitAddCircle ↦
        (hPerToL2 hℓ0 u.1 : UnitAddCircle → ℂ) x *
          (hPerToL2 hℓ0 v.1 : UnitAddCircle → ℂ) x := by
    funext x
    rw [Fin.prod_univ_two]
    rfl
  rw [hprod]
  ring

/-- Exact identification of $I_N(\tfrac{1}{2}(I - \Delta)^{-1}\partial_x(u^2))$ with
$\tfrac{1}{2}\,\mathrm{iOpBilin}(u, u)$. -/
theorem iOpZero_bbmNonlin_two (N : ℝ) (hN : 1 ≤ N) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u : HPerZero ℓ) :
    iOpZero N hN ℓ hℓ0 hℓ1 (bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) u) =
      ((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 u.1 u.1 := by
  rw [bbmNonlin_two_eq_half_bbmBilin hℓ0 u, map_smul, iOpZero_bbmBilin]

end BridgeIOpBilin

/-! ### Section 2: $N$-Tracked Bilinear Bounds on `iOpBilin` -/

section NTrackedBilinear

private def jWt (k : ℤ) : ℝ := Real.sqrt (besselWeight k)
private theorem jWt_pos (k : ℤ) : 0 < jWt k := Real.sqrt_pos.2 (besselWeight_pos k)
private theorem jWt_nonneg (k : ℤ) : 0 ≤ jWt k := (jWt_pos k).le
private theorem jWt_sq (k : ℤ) : jWt k ^ 2 = besselWeight k := Real.sq_sqrt (besselWeight_nonneg k)

private theorem two_pi_abs_le_jWt (k : ℤ) : 2 * Real.pi * |(k : ℝ)| ≤ jWt k :=
  (pow_le_pow_iff_left₀ (by positivity) (jWt_nonneg k) two_ne_zero).1 <| by
    rw [jWt_sq, besselWeight_apply, mul_pow, mul_pow, sq_abs]; nlinarith

private theorem summable_besselWeight_inv' : Summable (fun k : ℤ ↦ (besselWeight k)⁻¹) := by
  have hpow : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hnat : Summable (fun n : ℕ ↦ (besselWeight (n : ℤ))⁻¹) :=
    (summable_nat_add_iff 1).1 <| hpow.of_nonneg_of_le
      (fun _ ↦ inv_nonneg.2 (besselWeight_nonneg _)) fun n ↦ inv_anti₀ (by positivity) (by
        rw [besselWeight_apply, Int.cast_natCast]
        have : (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 =
            4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
        nlinarith [sq_nonneg (Real.pi - 3), Real.pi_gt_three, sq_nonneg ((n + 1 : ℕ) : ℝ)])
  exact summable_int_iff_summable_nat_and_neg.2 ⟨hnat, by simpa only [besselWeight_neg] using hnat⟩

private def jWtInvSqSum : ℝ := ∑' k : ℤ, (besselWeight k)⁻¹

private theorem jWtInvSqSum_pos : 0 < jWtInvSqSum := zero_lt_one.trans_le <| by
  have h0 := summable_besselWeight_inv'.le_tsum 0 fun k _ ↦ inv_nonneg.2 (besselWeight_nonneg k)
  rwa [besselWeight_zero, inv_one] at h0

private theorem summable_jWt_inv_sq : Summable (fun k : ℤ ↦ (jWt k)⁻¹ ^ 2) := by
  simpa only [inv_pow, jWt_sq] using summable_besselWeight_inv'

private theorem tsum_jWt_inv_sq : ∑' k : ℤ, (jWt k)⁻¹ ^ 2 = jWtInvSqSum := by
  simp only [inv_pow, jWt_sq, jWtInvSqSum]

private theorem summable_and_tsum_mul_le_sqrt' {a b : ℤ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (hb0 : ∀ k, 0 ≤ b k) (ha : Summable (fun k ↦ a k ^ 2)) (hb : Summable (fun k ↦ b k ^ 2)) :
    Summable (fun k ↦ a k * b k) ∧
      ∑' k : ℤ, a k * b k ≤ Real.sqrt (∑' k : ℤ, a k ^ 2) * Real.sqrt (∑' k : ℤ, b k ^ 2) := by
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    ha0 hb0 (by simpa only [Real.rpow_two] using ha) (by simpa only [Real.rpow_two] using hb)
  exact ⟨h.1, by simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h.2⟩

private def convEquiv' : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := Prod.ext (by ring) rfl
  right_inv p := Prod.ext rfl (by ring)

private theorem ell2_conv_ell1_sq_le' {a q : ℤ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hq0 : ∀ n, 0 ≤ q n)
    (ha : Summable (fun m ↦ a m ^ 2)) (hq : Summable q) :
    Summable (fun k : ℤ ↦ (∑' m : ℤ, a m * q (k - m)) ^ 2) ∧
      ∑' k : ℤ, (∑' m : ℤ, a m * q (k - m)) ^ 2 ≤ (∑' m : ℤ, a m ^ 2) * (∑' n : ℤ, q n) ^ 2 := by
  have hprod : Summable (fun p : ℤ × ℤ ↦ a p.1 ^ 2 * q p.2) :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (hq0 _)).2
      ⟨fun m ↦ hq.mul_left (a m ^ 2), by simpa only [tsum_mul_left] using ha.mul_right _⟩
  have hprod' : Summable (fun p : ℤ × ℤ ↦ a p.2 ^ 2 * q (p.1 - p.2)) :=
    convEquiv'.summable_iff.2 hprod
  have hsplit := (summable_prod_of_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (hq0 _)).1 hprod'
  have hpt (k : ℤ) : (∑' m : ℤ, a m * q (k - m)) ^ 2 ≤
      (∑' m : ℤ, a m ^ 2 * q (k - m)) * (∑' n : ℤ, q n) := by
    have hcs := summable_and_tsum_mul_le_sqrt'
      (a := fun m ↦ a m * Real.sqrt (q (k - m))) (b := fun m ↦ Real.sqrt (q (k - m)))
      (fun m ↦ mul_nonneg (ha0 m) (Real.sqrt_nonneg _)) (fun _ ↦ Real.sqrt_nonneg _)
      (by simpa only [mul_pow, Real.sq_sqrt (hq0 _)] using hsplit.1 k)
      (by simpa only [Real.sq_sqrt (hq0 _)] using
        show Summable (fun m : ℤ ↦ q (k - m)) from (Equiv.subLeft k).summable_iff.2 hq)
    simp_rw [mul_assoc, Real.mul_self_sqrt (hq0 _), mul_pow, Real.sq_sqrt (hq0 _)] at hcs
    have hsq := pow_le_pow_left₀ (tsum_nonneg fun m ↦ mul_nonneg (ha0 m) (hq0 _)) hcs.2 2
    have hq_eq : ∑' i : ℤ, q (k - i) = ∑' n : ℤ, q n := (Equiv.subLeft k).tsum_eq q
    rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun m ↦ mul_nonneg (sq_nonneg _) (hq0 _)),
      Real.sq_sqrt (tsum_nonneg fun _ ↦ hq0 _), hq_eq] at hsq
  have htsum_dbl : ∑' k : ℤ, ∑' m : ℤ, a m ^ 2 * q (k - m) =
      (∑' m : ℤ, a m ^ 2) * (∑' n : ℤ, q n) := by
    have h1 : ∑' p : ℤ × ℤ, a p.2 ^ 2 * q (p.1 - p.2) = ∑' p : ℤ × ℤ, a p.1 ^ 2 * q p.2 :=
      convEquiv'.tsum_eq fun p ↦ a p.1 ^ 2 * q p.2
    rw [← hprod'.tsum_prod, h1, hprod.tsum_prod]; simp_rw [tsum_mul_left, tsum_mul_right]
  have hsum_lhs := (hsplit.2.mul_right _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
  exact ⟨hsum_lhs, (hsum_lhs.tsum_mono (hsplit.2.mul_right _) hpt).trans_eq
    (by rw [tsum_mul_right, htsum_dbl]; ring)⟩

private theorem hasSum_iWt_mul_norm_sq {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (z : HPerZero ℓ) :
    HasSum (fun m : ℤ ↦ (jWt m * iMultiplier N ℓ m * ‖z.1.coeff m‖) ^ 2)
      (‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2) := by
  rw [HPerZero.norm_eq]
  convert hPer_hasSum_norm_sq_bessel (iOpZero N hN ℓ hℓ0 hℓ1 z).1 using 2 with m
  rw [iOpZero_coeff, Real.rpow_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (iMultiplier_nonneg (zero_lt_one.trans_le hN) ℓ m),
    mul_pow, mul_pow, jWt_sq]
  ring

private theorem summable_norm_coeff_sq_le {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (u : HPer ℓ) :
    Summable (fun m : ℤ ↦ ‖u.coeff m‖ ^ 2) ∧ ∑' m : ℤ, ‖u.coeff m‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h0 := hPer_hasSum_norm_sq_bessel (PeriodicSobolev.inclusion hℓ0 u)
  simp only [Real.rpow_zero, one_mul, PeriodicSobolev.coeff_inclusion] at h0
  refine ⟨h0.summable, h0.tsum_eq.le.trans ?_⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (PeriodicSobolev.norm_inclusion_le hℓ0 u) 2

private theorem summable_and_tsum_nat_tail_rpow_ge_three_halves {p : ℝ} (hp : 3 / 2 ≤ p)
    {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun j : ℕ ↦ ((K + j : ℕ) : ℝ) ^ (-p)) ∧
      ∑' j : ℕ, ((K + j : ℕ) : ℝ) ^ (-p) ≤ 3 * (K : ℝ) ^ (1 - p) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hnn : ∀ j : ℕ, 0 ≤ ((K + j : ℕ) : ℝ) ^ (-p) := fun _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpart (n : ℕ) : ∑ j ∈ Finset.range n, ((K + j : ℕ) : ℝ) ^ (-p) ≤
      3 * (K : ℝ) ^ (1 - p) := by
    cases n with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; positivity
    | succ m =>
      rw [Finset.sum_range_succ']
      have h0 : ((K + 0 : ℕ) : ℝ) ^ (-p) ≤ (K : ℝ) ^ (1 - p) := by
        simpa only [add_zero] using
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK : (1 : ℝ) ≤ (K : ℝ)) (by linarith)
      have htel : ∑ j ∈ Finset.range m,
          ((Real.sqrt ((K + j : ℕ) : ℝ))⁻¹ - (Real.sqrt ((K + (j + 1) : ℕ) : ℝ))⁻¹) =
          (Real.sqrt (K : ℝ))⁻¹ - (Real.sqrt ((K + m : ℕ) : ℝ))⁻¹ := by
        simpa only [add_zero] using
          Finset.sum_range_sub' (fun j ↦ (Real.sqrt ((K + j : ℕ) : ℝ))⁻¹) m
      have htail : ∑ j ∈ Finset.range m, ((K + (j + 1) : ℕ) : ℝ) ^ (-p) ≤
          2 * (K : ℝ) ^ (3 / 2 - p) * ∑ j ∈ Finset.range m,
            ((Real.sqrt ((K + j : ℕ) : ℝ))⁻¹ - (Real.sqrt ((K + (j + 1) : ℕ) : ℝ))⁻¹) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hKj : K ≤ K + j := Nat.le_add_right K j
        set x : ℝ := ((K + j : ℕ) : ℝ)
        set y : ℝ := ((K + (j + 1) : ℕ) : ℝ)
        have hx0 : 0 < x := by dsimp only [x]; exact_mod_cast hK.trans hKj
        have hy_eq : y = x + 1 := by dsimp only [x, y]; push_cast; ring
        have hy0 : 0 < y := by linarith
        have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
        have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
        have hsxy : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt (by linarith)
        have hdiff_id : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ =
            1 / (Real.sqrt x * Real.sqrt y * (Real.sqrt y + Real.sqrt x)) := by
          have hsum_pos : 0 < Real.sqrt y + Real.sqrt x := by positivity
          have hsq_diff : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = 1 := by
            nlinarith [Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le, hy_eq]
          rw [inv_sub_inv hsx.ne' hsy.ne', eq_div_iff (by positivity)]
          calc (Real.sqrt y - Real.sqrt x) / (Real.sqrt x * Real.sqrt y) *
                (Real.sqrt x * Real.sqrt y * (Real.sqrt y + Real.sqrt x))
              = (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by
                  field_simp [hsx.ne', hsy.ne']
            _ = 1 := hsq_diff
        have h32 : y ^ (-(3 / 2 : ℝ)) ≤ 2 * ((Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹) := by
          rw [hdiff_id, mul_one_div,
            show y ^ (-(3 / 2 : ℝ)) = 1 / (y * Real.sqrt y) by
              rw [Real.rpow_neg hy0.le, ← one_div,
                show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy0,
                Real.rpow_one, ← Real.sqrt_eq_rpow]]
          have hden_le : Real.sqrt x * Real.sqrt y * (Real.sqrt y + Real.sqrt x) ≤
              2 * (y * Real.sqrt y) := by
            have h1 : Real.sqrt x * Real.sqrt y ≤ y := by
              calc Real.sqrt x * Real.sqrt y ≤ Real.sqrt y * Real.sqrt y := by gcongr
                _ = y := Real.mul_self_sqrt hy0.le
            have h2 : Real.sqrt y + Real.sqrt x ≤ 2 * Real.sqrt y := by linarith
            nlinarith [mul_le_mul h1 h2 (by positivity) hy0.le]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hsplit : y ^ (-p) = y ^ (3 / 2 - p) * y ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hy0]; congr 1; ring
        have hmono : y ^ (3 / 2 - p) ≤ (K : ℝ) ^ (3 / 2 - p) :=
          Real.rpow_le_rpow_of_nonpos hK0
            (by dsimp only [y]; exact_mod_cast hKj.trans (Nat.le_succ _)) (by linarith)
        calc y ^ (-p)
            = y ^ (3 / 2 - p) * y ^ (-(3 / 2 : ℝ)) := hsplit
          _ ≤ (K : ℝ) ^ (3 / 2 - p) * (2 * ((Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹)) :=
              mul_le_mul hmono h32 (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hK0.le _)
          _ = 2 * (K : ℝ) ^ (3 / 2 - p) * ((Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹) := by ring
      rw [htel] at htail
      have hmul : 2 * (K : ℝ) ^ (3 / 2 - p) *
          ((Real.sqrt (K : ℝ))⁻¹ - (Real.sqrt ((K + m : ℕ) : ℝ))⁻¹) ≤
          2 * (K : ℝ) ^ (1 - p) := by
        have h1 : (Real.sqrt (K : ℝ))⁻¹ - (Real.sqrt ((K + m : ℕ) : ℝ))⁻¹ ≤
            (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hK0.le, ← Real.sqrt_eq_rpow]
          linarith [inv_nonneg.2 (Real.sqrt_nonneg ((K + m : ℕ) : ℝ))]
        calc 2 * (K : ℝ) ^ (3 / 2 - p) *
              ((Real.sqrt (K : ℝ))⁻¹ - (Real.sqrt ((K + m : ℕ) : ℝ))⁻¹)
            ≤ 2 * (K : ℝ) ^ (3 / 2 - p) * (K : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * ((K : ℝ) ^ (3 / 2 - p) * (K : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ = 2 * (K : ℝ) ^ (1 - p) := by rw [← Real.rpow_add hK0]; congr 2; ring
      linarith
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

private theorem summable_and_tsum_iMultiplier_sq_le {N ℓ : ℝ} (hN : 1 ≤ N)
    (hℓq : ℓ ≤ 1 / 4) :
    Summable (fun k : ℤ ↦ iMultiplier N ℓ k ^ 2) ∧
      ∑' k : ℤ, iMultiplier N ℓ k ^ 2 ≤ 10 * N := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  set M : ℕ := Nat.floor N
  have hM_le : (M : ℝ) ≤ N := Nat.floor_le hN0.le
  have hMN : N < ((M + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one N
  set p : ℝ := 2 * (1 - ℓ)
  have hp : 3 / 2 ≤ p := by dsimp only [p]; linarith
  obtain ⟨htail_sum, htail_le⟩ :=
    summable_and_tsum_nat_tail_rpow_ge_three_halves hp (Nat.succ_pos M)
  have hshift (j : ℕ) : iMultiplier N ℓ ((j + (M + 1) : ℕ) : ℤ) ^ 2 =
      N ^ p * ((M + 1 + j : ℕ) : ℝ) ^ (-p) := by
    have hk : N < |(((j + (M + 1) : ℕ) : ℤ) : ℝ)| := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hMN.trans_le (by exact_mod_cast Nat.le_add_left (M + 1) j)
    have hpos : (0 : ℝ) < ((M + 1 + j : ℕ) : ℝ) := by positivity
    rw [iMultiplier_of_gt hk, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
      ← Real.rpow_mul (div_nonneg hN0.le (hN0.trans hk).le),
      show (1 - ℓ) * 2 = p by dsimp only [p]; ring,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), add_comm j (M + 1),
      Real.div_rpow hN0.le hpos.le, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
  have htail_iM : Summable (fun j : ℕ ↦ iMultiplier N ℓ ((j + (M + 1) : ℕ) : ℤ) ^ 2) :=
    (htail_sum.mul_left (N ^ p)).congr fun j ↦ (hshift j).symm
  have hnat_sum : Summable (fun n : ℕ ↦ iMultiplier N ℓ (n : ℤ) ^ 2) :=
    (summable_nat_add_iff (M + 1)).1 htail_iM
  have hhead : ∑ n ∈ Finset.range (M + 1), iMultiplier N ℓ (n : ℤ) ^ 2 ≤ 2 * N := by
    have hcongr : ∑ n ∈ Finset.range (M + 1), iMultiplier N ℓ (n : ℤ) ^ 2 =
        ∑ _n ∈ Finset.range (M + 1), (1 : ℝ) := Finset.sum_congr rfl fun n hn ↦ by
      have hnM : (n : ℝ) ≤ N :=
        (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn) : (n : ℝ) ≤ M).trans hM_le
      rw [iMultiplier_of_le (by rwa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]),
        one_pow]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; linarith
  have htail_bd : ∑' j : ℕ, iMultiplier N ℓ ((j + (M + 1) : ℕ) : ℤ) ^ 2 ≤ 3 * N := by
    have hKpow : ((M + 1 : ℕ) : ℝ) ^ (1 - p) ≤ N ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos hN0 hMN.le (by linarith)
    calc ∑' j : ℕ, iMultiplier N ℓ ((j + (M + 1) : ℕ) : ℤ) ^ 2
        = N ^ p * ∑' j : ℕ, ((M + 1 + j : ℕ) : ℝ) ^ (-p) := by
          rw [← tsum_mul_left]; exact tsum_congr hshift
      _ ≤ N ^ p * (3 * ((M + 1 : ℕ) : ℝ) ^ (1 - p)) :=
          mul_le_mul_of_nonneg_left htail_le (Real.rpow_nonneg hN0.le p)
      _ ≤ N ^ p * (3 * N ^ (1 - p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKpow (by norm_num))
            (Real.rpow_nonneg hN0.le p)
      _ = 3 * (N ^ p * N ^ (1 - p)) := by ring
      _ = 3 * N := by rw [← Real.rpow_add hN0, show p + (1 - p) = 1 by ring, Real.rpow_one]
  have hnat_bd : ∑' n : ℕ, iMultiplier N ℓ (n : ℤ) ^ 2 ≤ 5 * N := by
    rw [← hnat_sum.sum_add_tsum_nat_add (M + 1)]
    linarith
  have heven (k : ℤ) : iMultiplier N ℓ (-k) ^ 2 = iMultiplier N ℓ k ^ 2 := by
    rw [iMultiplier_neg]
  have hneg_eq (n : ℕ) : iMultiplier N ℓ (-((n : ℤ) + 1)) ^ 2 =
      iMultiplier N ℓ ((n + 1 : ℕ) : ℤ) ^ 2 := by
    rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, heven]
  have hneg : Summable (fun n : ℕ ↦ iMultiplier N ℓ (-((n : ℤ) + 1)) ^ 2) :=
    ((summable_nat_add_iff 1).2 hnat_sum).congr fun n ↦ (hneg_eq n).symm
  refine ⟨summable_int_iff_summable_nat_and_neg.2
    ⟨hnat_sum, by simpa only [heven] using hnat_sum⟩, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hnat_sum hneg, tsum_congr hneg_eq]
  have htail1 : ∑' n : ℕ, iMultiplier N ℓ ((n + 1 : ℕ) : ℤ) ^ 2 ≤
      ∑' n : ℕ, iMultiplier N ℓ (n : ℤ) ^ 2 := by
    rw [← hnat_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    exact le_add_of_nonneg_left (sq_nonneg _)
  linarith

private theorem iOpBilin_L2_bound_of_ge_quarter {ℓ : ℝ} (hℓq : 1 / 4 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ C > 0, ∀ (N : ℝ) (hN : 1 ≤ N) (u w : HPer ℓ),
      ‖iOpBilin N hN ℓ (by linarith) hℓ1 u w‖ ≤ C * ‖u‖ * ‖w‖ := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have h4 : (2 : ℝ) ≤ 4 := by norm_num
  have hq : 1 / 2 - 1 / (4 : ℝ) = 1 / 4 := by norm_num
  obtain ⟨C₄, hC₄, hEmb⟩ := hPer_memLp_and_eLpNorm_le h4
  refine ⟨C₄ ^ 2, by positivity, fun N hN u w ↦ ?_⟩
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hL4 (x : HPer ℓ) :
      MemLp (hPerToL2 hℓ0 x : UnitAddCircle → ℂ) (ENNReal.ofReal 4)
          (AddCircle.haarAddCircle (T := 1)) ∧
        (eLpNorm (hPerToL2 hℓ0 x : UnitAddCircle → ℂ) (ENNReal.ofReal 4)
            (AddCircle.haarAddCircle (T := 1))).toReal ≤ C₄ * ‖x‖ := by
    have hle : 1 / 2 - 1 / (4 : ℝ) ≤ ℓ := by linarith
    have hx := hEmb (PeriodicSobolev.inclusion hle x)
    rw [hPerToL2_inclusion (by norm_num) hle x] at hx
    exact ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_left (PeriodicSobolev.norm_inclusion_le hle x)
      hC₄.le)⟩
  have hu4 := hL4 u
  have hw4 := hL4 w
  have hHT : ENNReal.HolderTriple (ENNReal.ofReal 4) (ENNReal.ofReal 4) 2 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (4 : ℝ)⁻¹ + (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]⟩
  let prod : UnitAddCircle → ℂ := fun x ↦
    (hPerToL2 hℓ0 u : UnitAddCircle → ℂ) x * (hPerToL2 hℓ0 w : UnitAddCircle → ℂ) x
  have hmem2 : MemLp prod 2 (AddCircle.haarAddCircle (T := 1)) := hu4.1.mul hw4.1 (hpqr := hHT)
  have hbd2 : (eLpNorm prod 2 (AddCircle.haarAddCircle (T := 1))).toReal ≤
      C₄ ^ 2 * ‖u‖ * ‖w‖ := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hu4.1.eLpNorm_ne_top hw4.1.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm hu4.1.aestronglyMeasurable hw4.1.aestronglyMeasurable
        (hpqr := hHT))
    rw [ENNReal.toReal_mul] at h1
    calc _ ≤ (C₄ * ‖u‖) * (C₄ * ‖w‖) :=
          h1.trans (mul_le_mul hu4.2 hw4.2 ENNReal.toReal_nonneg (by positivity))
      _ = C₄ ^ 2 * ‖u‖ * ‖w‖ := by ring
  have hP := hasSum_sq_fourierCoeff (hmem2.toLp prod)
  have hcoeff (k : ℤ) : fourierCoeff (hmem2.toLp prod : UnitAddCircle → ℂ) k =
      fourierCoeff prod k := fourierCoeff_congr_ae hmem2.coeFn_toLp |> fun h ↦ congr_fun h k
  simp_rw [hcoeff] at hP
  have hL2sq : ∫ x : UnitAddCircle, ‖(hmem2.toLp prod) x‖ ^ 2 ∂AddCircle.haarAddCircle =
      (eLpNorm prod 2 AddCircle.haarAddCircle).toReal ^ 2 := by
    rw [toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        hmem2.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ two_ne_zero,
      Real.rpow_one]
    refine integral_congr_ae ?_
    filter_upwards [hmem2.coeFn_toLp] with x hx
    rw [hx, Real.rpow_two]
  have hsum_le : ∑' k : ℤ, ‖fourierCoeff prod k‖ ^ 2 ≤ (C₄ ^ 2 * ‖u‖ * ‖w‖) ^ 2 := by
    rw [hP.tsum_eq, hL2sq]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hbd2 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [HPerZero.norm_eq, ← (hPer_hasSum_norm_sq_bessel _).tsum_eq]
  have hpt (k : ℤ) :
      besselWeight k ^ (1 : ℝ) * ‖(iOpBilin N hN ℓ hℓ0 hℓ1 u w).1.coeff k‖ ^ 2 ≤
        ‖fourierCoeff prod k‖ ^ 2 := by
    have hbw := besselWeight_pos k
    rw [iOpBilin_coeff_eq_fourierCoeff, Real.rpow_one, norm_mul, norm_mul, norm_div, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hbw.le,
      Real.norm_of_nonneg (iMultiplier_nonneg hN0 ℓ k), mul_pow, mul_pow, div_pow, sq_abs]
    have heq : besselWeight k * ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k ^ 2 *
        iMultiplier N ℓ k ^ 2 * ‖fourierCoeff prod k‖ ^ 2) =
        ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) * iMultiplier N ℓ k ^ 2 *
          ‖fourierCoeff prod k‖ ^ 2 := by field_simp [hbw.ne']
    rw [heq]
    have hfrac : (2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k ≤ 1 :=
      (div_le_one hbw).2 (by rw [besselWeight_apply]; linarith)
    have hm1 : iMultiplier N ℓ k ^ 2 ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (iMultiplier_nonneg hN0 ℓ k) (iMultiplier_le_one hN0 hℓ1 k) 2
    have hmul1 : ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) * iMultiplier N ℓ k ^ 2 ≤ 1 := by
      nlinarith [div_nonneg (sq_nonneg (2 * Real.pi * (k : ℝ))) hbw.le,
        sq_nonneg (iMultiplier N ℓ k)]
    exact mul_le_of_le_one_left (sq_nonneg _) hmul1
  exact ((hPer_hasSum_norm_sq_bessel _).summable.tsum_mono hP.summable hpt).trans hsum_le

private theorem iOpBilin_coeff_energy_le {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u w : HPer ℓ) (k : ℤ) :
    besselWeight k ^ (1 : ℝ) * ‖(iOpBilin N hN ℓ hℓ0 hℓ1 u w).1.coeff k‖ ^ 2 ≤
      (iMultiplier N ℓ k * ‖∑' m : ℤ, u.coeff m * w.coeff (k - m)‖) ^ 2 := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hbw := besselWeight_pos k
  rw [iOpBilin_coeff, Real.rpow_one, norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hbw.le, Real.norm_of_nonneg (iMultiplier_nonneg hN0 ℓ k),
    mul_pow, mul_pow, div_pow, sq_abs]
  rw [show besselWeight k * ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k ^ 2 *
      iMultiplier N ℓ k ^ 2 * ‖∑' m : ℤ, u.coeff m * w.coeff (k - m)‖ ^ 2) =
    ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) *
      (iMultiplier N ℓ k ^ 2 * ‖∑' m : ℤ, u.coeff m * w.coeff (k - m)‖ ^ 2) by
    field_simp [hbw.ne']]
  conv_rhs => rw [mul_pow]
  exact mul_le_of_le_one_left (by positivity)
    ((div_le_one hbw).2 (by rw [besselWeight_apply]; linarith))

/-- $N$-uniform mixed bilinear $I$-operator bound for all $0 \le \ell \le 1$ and $N \ge 1$:
$\|(I - \Delta)^{-1} I_N \partial_x (v z)\|_{H^1} \le C_B \|v\|_{H^\ell} \|I_N z\|_{H^1}$. -/
theorem norm_iOpBilin_mixed_le {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ C_B > 0, ∀ (N : ℝ) (hN : 1 ≤ N) (v z : HPerZero ℓ),
      ‖iOpBilin N hN ℓ hℓ0 hℓ1 v.1 z.1‖ ≤ C_B * ‖v‖ * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ := by
  rcases le_or_gt (1 / 4 : ℝ) ℓ with hge | hlt
  · obtain ⟨C, hC, hbd⟩ := iOpBilin_L2_bound_of_ge_quarter hge hℓ1
    refine ⟨C, hC, fun N hN v z ↦ ?_⟩
    have hz := (lemma5_1_norm_equiv_zero N hN ℓ hℓ0 hℓ1 z).1
    exact (hbd N hN v.1 z.1).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  · have hℓq : ℓ ≤ 1 / 4 := hlt.le
    set C_B : ℝ := Real.sqrt 2 * (Real.sqrt jWtInvSqSum + Real.sqrt 10 / (2 * Real.pi))
    have hCB_pos : 0 < C_B := by
      have := jWtInvSqSum_pos
      dsimp only [C_B]; positivity
    refine ⟨C_B, hCB_pos, fun N hN v z ↦ ?_⟩
    have hN0 : 0 < N := zero_lt_one.trans_le hN
    let a : ℤ → ℝ := fun m ↦ ‖v.1.coeff m‖
    let b : ℤ → ℝ := fun n ↦ jWt n * iMultiplier N ℓ n * ‖z.1.coeff n‖
    have ha0 : ∀ m, 0 ≤ a m := fun _ ↦ norm_nonneg _
    have hb0 : ∀ n, 0 ≤ b n := fun n ↦
      mul_nonneg (mul_nonneg (jWt_nonneg n) (iMultiplier_nonneg hN0 ℓ n)) (norm_nonneg _)
    obtain ⟨ha_sum, ha_le⟩ := summable_norm_coeff_sq_le hℓ0 v.1
    have hb_hs := hasSum_iWt_mul_norm_sq hN hℓ0 hℓ1 z
    have hqb := summable_and_tsum_mul_le_sqrt' hb0 (fun n ↦ inv_nonneg.2 (jWt_nonneg n))
      hb_hs.summable summable_jWt_inv_sq
    have hY := ell2_conv_ell1_sq_le' ha0
      (fun n ↦ mul_nonneg (hb0 n) (inv_nonneg.2 (jWt_nonneg n))) ha_sum hqb.1
    have hY_bd : ∑' k : ℤ, (∑' m : ℤ, a m * (b (k - m) * (jWt (k - m))⁻¹)) ^ 2 ≤
        jWtInvSqSum * (‖v‖ ^ 2 * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2) := by
      have hq_sq := pow_le_pow_left₀ (tsum_nonneg fun n ↦ mul_nonneg (hb0 n) (inv_nonneg.2
        (jWt_nonneg n))) hqb.2 2
      rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _), hb_hs.tsum_eq, tsum_jWt_inv_sq] at hq_sq
      calc _ ≤ (∑' m : ℤ, a m ^ 2) * (∑' n : ℤ, b n * (jWt n)⁻¹) ^ 2 := hY.2
        _ ≤ ‖v‖ ^ 2 * (‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2 * jWtInvSqSum) :=
            mul_le_mul ha_le hq_sq (sq_nonneg _) (sq_nonneg _)
        _ = jWtInvSqSum * (‖v‖ ^ 2 * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2) := by ring
    let T₁ : ℤ → ℝ := fun k ↦ ∑' m : ℤ, a m * (b (k - m) * (jWt (k - m))⁻¹)
    let T₂ : ℤ → ℝ := fun k ↦
      (iMultiplier N ℓ k / (2 * Real.pi * N)) * ∑' m : ℤ, a m * b (k - m)
    have hcs (k : ℤ) := summable_and_tsum_mul_le_sqrt' ha0 (fun m ↦ hb0 (k - m)) ha_sum
      ((Equiv.subLeft k).summable_iff.2 hb_hs.summable)
    have hT₂_pt (k : ℤ) : T₂ k ^ 2 ≤
        (iMultiplier N ℓ k ^ 2 / (4 * Real.pi ^ 2 * N ^ 2)) *
          (‖v‖ ^ 2 * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2) := by
      have hsh : ∑' m : ℤ, b (k - m) ^ 2 = ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2 :=
        ((Equiv.subLeft k).tsum_eq fun n ↦ b n ^ 2).trans hb_hs.tsum_eq
      have hc := (hcs k).2
      rw [hsh, Real.sqrt_sq (norm_nonneg _)] at hc
      have hsq : (∑' m : ℤ, a m * b (k - m)) ^ 2 ≤
          ‖v‖ ^ 2 * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (tsum_nonneg fun m ↦ mul_nonneg (ha0 m) (hb0 _)) hc 2
        rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right ha_le (sq_nonneg _))
      dsimp only [T₂]
      rw [mul_pow, div_pow, show (2 * Real.pi * N) ^ 2 = 4 * Real.pi ^ 2 * N ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    obtain ⟨hiM_sum, hiM_le⟩ := summable_and_tsum_iMultiplier_sq_le hN hℓq
    have hT₂_dom : Summable (fun k : ℤ ↦ (iMultiplier N ℓ k ^ 2 / (4 * Real.pi ^ 2 * N ^ 2)) *
        (‖v‖ ^ 2 * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2)) :=
      (hiM_sum.div_const (4 * Real.pi ^ 2 * N ^ 2)).mul_right _
    have hT₂_sum : Summable (fun k : ℤ ↦ T₂ k ^ 2) :=
      hT₂_dom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hT₂_pt
    have hT₂_bd : ∑' k : ℤ, T₂ k ^ 2 ≤
        (10 / (4 * Real.pi ^ 2)) * (‖v‖ ^ 2 * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2) := by
      have h1 := hT₂_sum.tsum_mono hT₂_dom hT₂_pt
      rw [tsum_mul_right, tsum_div_const] at h1
      have hfrac : (∑' k : ℤ, iMultiplier N ℓ k ^ 2) / (4 * Real.pi ^ 2 * N ^ 2) ≤
          10 / (4 * Real.pi ^ 2) := by
        calc (∑' k : ℤ, iMultiplier N ℓ k ^ 2) / (4 * Real.pi ^ 2 * N ^ 2)
            ≤ (10 * N) / (4 * Real.pi ^ 2 * N ^ 2) :=
              div_le_div_of_nonneg_right hiM_le (by positivity)
          _ = 10 / (4 * Real.pi ^ 2 * N) := by field_simp [hN0.ne', Real.pi_ne_zero]
          _ ≤ 10 / (4 * Real.pi ^ 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [Real.pi_pos])
      exact h1.trans (mul_le_mul_of_nonneg_right hfrac (by positivity))
    have hpw (k n : ℤ) :
        iMultiplier N ℓ k / (jWt n * iMultiplier N ℓ n) ≤
          (jWt n)⁻¹ + iMultiplier N ℓ k / (2 * Real.pi * N) := by
      have hjn := jWt_pos n
      have hmn := iMultiplier_pos hN0 ℓ n
      have hmk0 := iMultiplier_nonneg hN0 ℓ k
      by_cases hn : |(n : ℝ)| ≤ N
      · rw [iMultiplier_of_le hn, mul_one, div_eq_mul_inv]
        have h1 : iMultiplier N ℓ k * (jWt n)⁻¹ ≤ (jWt n)⁻¹ :=
          mul_le_of_le_one_left (inv_nonneg.2 hjn.le) (iMultiplier_le_one hN0 hℓ1 k)
        linarith [div_nonneg hmk0 (by positivity : (0 : ℝ) ≤ 2 * Real.pi * N)]
      · push Not at hn
        have hn0 : 0 < |(n : ℝ)| := hN0.trans hn
        have hlow : 2 * Real.pi * N ≤ jWt n * iMultiplier N ℓ n := by
          rw [iMultiplier_of_gt hn, Real.div_rpow hN0.le hn0.le]
          have h1 : 2 * Real.pi * |(n : ℝ)| * (N ^ (1 - ℓ) / |(n : ℝ)| ^ (1 - ℓ)) ≤
              jWt n * (N ^ (1 - ℓ) / |(n : ℝ)| ^ (1 - ℓ)) :=
            mul_le_mul_of_nonneg_right (two_pi_abs_le_jWt n) (by positivity)
          have h2 : |(n : ℝ)| * (N ^ (1 - ℓ) / |(n : ℝ)| ^ (1 - ℓ)) =
              N ^ (1 - ℓ) * |(n : ℝ)| ^ ℓ := by
            rw [mul_div_left_comm]
            congr 1
            rw [div_eq_iff (Real.rpow_pos_of_pos hn0 _).ne', ← Real.rpow_add hn0,
              show ℓ + (1 - ℓ) = 1 by ring, Real.rpow_one]
          have h3 : N ≤ N ^ (1 - ℓ) * |(n : ℝ)| ^ ℓ :=
            (by rw [← Real.rpow_add hN0, show 1 - ℓ + ℓ = 1 by ring, Real.rpow_one] :
              N = N ^ (1 - ℓ) * N ^ ℓ).trans_le
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN0.le hn.le hℓ0) (by positivity))
          nlinarith [Real.pi_pos]
        have hdiv : iMultiplier N ℓ k / (jWt n * iMultiplier N ℓ n) ≤
            iMultiplier N ℓ k / (2 * Real.pi * N) :=
          div_le_div_of_nonneg_left hmk0 (by positivity) hlow
        linarith [inv_nonneg.2 hjn.le]
    have hpt (k : ℤ) :
        besselWeight k ^ (1 : ℝ) * ‖(iOpBilin N hN ℓ hℓ0 hℓ1 v.1 z.1).1.coeff k‖ ^ 2 ≤
          2 * (T₁ k ^ 2 + T₂ k ^ 2) := by
      have hconv_n : Summable (fun m : ℤ ↦ ‖v.1.coeff m * z.1.coeff (k - m)‖) := by
        obtain ⟨hz_sum, _⟩ := summable_norm_coeff_sq_le hℓ0 z.1
        exact (summable_and_tsum_mul_le_sqrt' ha0 (fun _ ↦ norm_nonneg _) ha_sum
          ((Equiv.subLeft k).summable_iff.2 hz_sum)).1.congr fun m ↦ by simp [a]
      have hs1 : Summable (fun m : ℤ ↦ a m * (b (k - m) * (jWt (k - m))⁻¹)) := by
        refine (hcs k).1.of_nonneg_of_le
          (fun m ↦ mul_nonneg (ha0 m) (mul_nonneg (hb0 _) (inv_nonneg.2 (jWt_nonneg _)))) fun m ↦ ?_
        have hj1 : (jWt (k - m))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
          rw [jWt, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_besselWeight _)
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg (ha0 m) (hb0 _)) hj1
      have hs2 : Summable (fun m : ℤ ↦ (iMultiplier N ℓ k / (2 * Real.pi * N)) *
          (a m * b (k - m))) := (hcs k).1.mul_left _
      have hlin : iMultiplier N ℓ k * ‖∑' m : ℤ, v.1.coeff m * z.1.coeff (k - m)‖ ≤
          T₁ k + T₂ k := by
        calc _ ≤ ∑' m : ℤ, iMultiplier N ℓ k * ‖v.1.coeff m * z.1.coeff (k - m)‖ := by
              rw [tsum_mul_left]
              exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hconv_n)
                (iMultiplier_nonneg hN0 ℓ k)
          _ ≤ ∑' m : ℤ, (a m * (b (k - m) * (jWt (k - m))⁻¹) +
                (iMultiplier N ℓ k / (2 * Real.pi * N)) * (a m * b (k - m))) :=
              (hconv_n.mul_left _).tsum_mono (hs1.add hs2) fun m ↦ by
                dsimp only [a, b]; rw [norm_mul]
                have hjne : jWt (k - m) ≠ 0 := (jWt_pos _).ne'
                have hmne : iMultiplier N ℓ (k - m) ≠ 0 := (iMultiplier_pos hN0 ℓ _).ne'
                have hrew : iMultiplier N ℓ k * (‖v.1.coeff m‖ * ‖z.1.coeff (k - m)‖) =
                    (iMultiplier N ℓ k / (jWt (k - m) * iMultiplier N ℓ (k - m))) *
                      (‖v.1.coeff m‖ * (jWt (k - m) * iMultiplier N ℓ (k - m) *
                        ‖z.1.coeff (k - m)‖)) := by field_simp [hjne, hmne]
                rw [hrew]
                exact (mul_le_mul_of_nonneg_right (hpw k (k - m))
                  (mul_nonneg (norm_nonneg _) (hb0 _))).trans_eq (by ring)
          _ = T₁ k + T₂ k := by rw [hs1.tsum_add hs2]; dsimp only [T₁, T₂]; rw [tsum_mul_left]
      exact (iOpBilin_coeff_energy_le hN hℓ0 hℓ1 v.1 z.1 k).trans <|
        (pow_le_pow_left₀ (mul_nonneg (iMultiplier_nonneg hN0 ℓ k) (norm_nonneg _)) hlin 2).trans
          (by nlinarith [sq_nonneg (T₁ k - T₂ k)])
    have hsum_rhs := (hY.1.add hT₂_sum).mul_left 2
    have hsum_lhs := (hPer_hasSum_norm_sq_bessel (iOpBilin N hN ℓ hℓ0 hℓ1 v.1 z.1).1).summable
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [HPerZero.norm_eq, ← (hPer_hasSum_norm_sq_bessel _).tsum_eq]
    have htot := hsum_lhs.tsum_mono hsum_rhs hpt
    rw [tsum_mul_left, hY.1.tsum_add hT₂_sum] at htot
    have hCsq : 2 * (jWtInvSqSum + 10 / (4 * Real.pi ^ 2)) ≤ C_B ^ 2 := by
      dsimp only [C_B]
      rw [mul_pow, Real.sq_sqrt zero_le_two, add_sq, Real.sq_sqrt jWtInvSqSum_pos.le, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
        show (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring]
      nlinarith [mul_nonneg (Real.sqrt_nonneg jWtInvSqSum)
        (div_nonneg (Real.sqrt_nonneg 10) (by positivity : (0 : ℝ) ≤ 2 * Real.pi))]
    calc _ ≤ 2 * (jWtInvSqSum * (‖v‖ ^ 2 * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2) +
              (10 / (4 * Real.pi ^ 2)) * (‖v‖ ^ 2 * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2)) :=
            htot.trans (mul_le_mul_of_nonneg_left (add_le_add hY_bd hT₂_bd) zero_le_two)
      _ = 2 * (jWtInvSqSum + 10 / (4 * Real.pi ^ 2)) *
            (‖v‖ ^ 2 * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2) := by ring
      _ ≤ C_B ^ 2 * (‖v‖ ^ 2 * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hCsq (by positivity)
      _ = (C_B * ‖v‖ * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖) ^ 2 := by ring

/-- $N$-tracked self-forcing bilinear $I$-operator bound for all $0 \le \ell \le 1$ and $N \ge 1$:
$\|(I - \Delta)^{-1} I_N \partial_x (v^2)\|_{H^1} \le C_V \sqrt{N}\,\|v\|_{H^\ell}^2$. -/
theorem norm_iOpBilin_self_forcing_le {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ C_V > 0, ∀ (N : ℝ) (hN : 1 ≤ N) (v : HPerZero ℓ),
      ‖iOpBilin N hN ℓ hℓ0 hℓ1 v.1 v.1‖ ≤ C_V * Real.sqrt N * ‖v‖ ^ 2 := by
  rcases le_or_gt (1 / 4 : ℝ) ℓ with hge | hlt
  · obtain ⟨C, hC, hbd⟩ := iOpBilin_L2_bound_of_ge_quarter hge hℓ1
    refine ⟨C, hC, fun N hN v ↦ ?_⟩
    have h1N : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN
    calc ‖iOpBilin N hN ℓ hℓ0 hℓ1 v.1 v.1‖
        ≤ C * ‖v‖ * ‖v‖ := hbd N hN v.1 v.1
      _ = C * 1 * ‖v‖ ^ 2 := by ring
      _ ≤ C * Real.sqrt N * ‖v‖ ^ 2 := by gcongr
  · have hℓq : ℓ ≤ 1 / 4 := hlt.le
    refine ⟨Real.sqrt 10, by positivity, fun N hN v ↦ ?_⟩
    have hN0 : 0 < N := zero_lt_one.trans_le hN
    obtain ⟨hv_sum, hv_le⟩ := summable_norm_coeff_sq_le hℓ0 v.1
    obtain ⟨hiM_sum, hiM_le⟩ := summable_and_tsum_iMultiplier_sq_le hN hℓq
    have hconv (k : ℤ) : ‖∑' m : ℤ, v.1.coeff m * v.1.coeff (k - m)‖ ≤ ‖v‖ ^ 2 := by
      have hcs := summable_and_tsum_mul_le_sqrt' (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
        hv_sum ((Equiv.subLeft k).summable_iff.2 hv_sum)
      have hsh : ∑' m : ℤ, ‖v.1.coeff (k - m)‖ ^ 2 = ∑' m : ℤ, ‖v.1.coeff m‖ ^ 2 :=
        (Equiv.subLeft k).tsum_eq fun m ↦ ‖v.1.coeff m‖ ^ 2
      have hcn : Summable (fun m : ℤ ↦ ‖v.1.coeff m * v.1.coeff (k - m)‖) :=
        hcs.1.congr fun m ↦ (norm_mul _ _).symm
      calc ‖∑' m : ℤ, v.1.coeff m * v.1.coeff (k - m)‖
          ≤ ∑' m : ℤ, ‖v.1.coeff m * v.1.coeff (k - m)‖ := norm_tsum_le_tsum_norm hcn
        _ = ∑' m : ℤ, ‖v.1.coeff m‖ * ‖v.1.coeff (k - m)‖ := tsum_congr fun _ ↦ norm_mul _ _
        _ ≤ Real.sqrt (∑' m : ℤ, ‖v.1.coeff m‖ ^ 2) *
              Real.sqrt (∑' m : ℤ, ‖v.1.coeff (k - m)‖ ^ 2) := hcs.2
        _ = ∑' m : ℤ, ‖v.1.coeff m‖ ^ 2 := by
              rw [hsh, Real.mul_self_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
        _ ≤ ‖v‖ ^ 2 := hv_le
    have hpt (k : ℤ) :
        besselWeight k ^ (1 : ℝ) * ‖(iOpBilin N hN ℓ hℓ0 hℓ1 v.1 v.1).1.coeff k‖ ^ 2 ≤
          iMultiplier N ℓ k ^ 2 * ‖v‖ ^ 4 := by
      refine (iOpBilin_coeff_energy_le hN hℓ0 hℓ1 v.1 v.1 k).trans ?_
      rw [mul_pow, show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hconv k) 2) (sq_nonneg _)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [HPerZero.norm_eq, ← (hPer_hasSum_norm_sq_bessel _).tsum_eq]
    have hdom := hiM_sum.mul_right (‖v‖ ^ 4)
    have htot := (hPer_hasSum_norm_sq_bessel _).summable.tsum_mono hdom hpt
    rw [tsum_mul_right] at htot
    calc _ ≤ (10 * N) * ‖v‖ ^ 4 :=
          htot.trans (mul_le_mul_of_nonneg_right hiM_le (by positivity))
      _ = (Real.sqrt 10 * Real.sqrt N * ‖v‖ ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
            Real.sq_sqrt hN0.le]; ring

end NTrackedBilinear

/-! ### Section 3: Single-Stage $I_N$ Energy Bootstrap on $z = u - v$ -/

section SingleStageBootstrap

private theorem iOpZero_hasDerivAt_comp {N ℓ t : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {z : ℝ → HPerZero ℓ} {z' : HPerZero ℓ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (z s)) (iOpZero N hN ℓ hℓ0 hℓ1 z') t :=
  ((iOpZero N hN ℓ hℓ0 hℓ1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hz

private theorem iOp_single_stage_local_bootstrap {β γ ℓ C_comm C_B C_V δ₁ K_N C_eq : ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (hCcomm_pos : 0 < C_comm) (hCB_pos : 0 < C_B) (hCV_pos : 0 < C_V)
    (hcomm : ∀ (N : ℝ) (hN : 1 ≤ N) (z : HPerZero ℓ), z.IsReal →
      ‖inner ℂ (((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 z.1 z.1)
        (iOpZero N hN ℓ hℓ0 hℓ1 z)‖ ≤
        C_comm * N ^ (-(3 / 2 : ℝ)) * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖ ^ 3)
    (hmix : ∀ (N : ℝ) (hN : 1 ≤ N) (v z : HPerZero ℓ),
      ‖iOpBilin N hN ℓ hℓ0 hℓ1 v.1 z.1‖ ≤ C_B * ‖v‖ * ‖iOpZero N hN ℓ hℓ0 hℓ1 z‖)
    (hself : ∀ (N : ℝ) (hN : 1 ≤ N) (v : HPerZero ℓ),
      ‖iOpBilin N hN ℓ hℓ0 hℓ1 v.1 v.1‖ ≤ C_V * Real.sqrt N * ‖v‖ ^ 2)
    (hδ₁_mix : (2 * C_B / bbmDecayRate β γ) * δ₁ ≤ bbmDecayRate β γ / 4)
    (hδ₁_eq : C_eq * δ₁ ^ 4 < (bbmDecayRate β γ / (4 * C_comm)) ^ 2)
    (hKN_eq : K_N = 8 * Real.sqrt (1 + 4 * Real.pi ^ 2) * C_comm / bbmDecayRate β γ)
    (hCeq_eq : C_eq = C_V ^ 2 / bbmDecayRate β γ ^ 6)
    {M_f T : ℝ} (hM0 : 0 ≤ M_f) (hMδ : M_f ≤ δ₁) (hT : 0 ≤ T)
    {ϕ : HPerZero ℓ} {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hf_real : ∀ t ∈ Set.Icc 0 T, (f t).IsReal)
    (hf_bd : ∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ M_f)
    (hu : IsBBMMildSolOn hℓ0 β γ 0 T ϕ f u) (hu_real : ∀ t ∈ Set.Icc 0 T, (u t).IsReal) :
    let N : ℝ := max 1 ((K_N * ‖ϕ‖) ^ (1 / (1 / 2 + ℓ)))
    let hN : 1 ≤ N := le_max_left 1 _
    ∀ t ∈ Set.Icc 0 T,
      ‖iOpZero N hN ℓ hℓ0 hℓ1 (u t - linearMildSol β γ ℓ 0 f t)‖ ^ 2 <
          (bbmDecayRate β γ / (4 * C_comm)) ^ 2 * N ^ 3 ∧
      ‖iOpZero N hN ℓ hℓ0 hℓ1 (u t - linearMildSol β γ ℓ 0 f t)‖ ^ 2 ≤
          Real.exp (-bbmDecayRate β γ * t) * ‖iOpZero N hN ℓ hℓ0 hℓ1 ϕ‖ ^ 2 +
            C_eq * N * M_f ^ 4 := by
  intro N hN
  set ω : ℝ := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  set α : ℝ := (ω / (4 * C_comm)) ^ 2
  have hα : 0 < α := by dsimp only [α]; positivity
  set R : ℝ := α * N ^ 3
  set B : ℝ := C_eq * ω * N * M_f ^ 4
  have hCeq_nn : 0 ≤ C_eq := by rw [hCeq_eq]; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  let v : ℝ → HPerZero ℓ := linearMildSol β γ ℓ 0 f
  let z : ℝ → HPerZero ℓ := fun s ↦ u s - v s
  let y : ℝ → HPerZero 1 := fun s ↦ iOpZero N hN ℓ hℓ0 hℓ1 (z s)
  let E : ℝ → ℝ := fun s ↦ ‖y s‖ ^ 2
  have hu_parts := (isGenBBMMildSolOn_iff ..).1 hu
  rw [zero_add] at hu_parts
  have hv_cont : ContinuousOn v (Set.Icc 0 T) := linearMildSol_continuousOn hT 0 hf_cont
  have hE_cont : ContinuousOn E (Set.Icc 0 T) :=
    (((iOpZero N hN ℓ hℓ0 hℓ1).continuous.comp_continuousOn (hu_parts.1.sub hv_cont)).norm).pow 2
  have hz0 : z 0 = ϕ := by
    dsimp only [z, v]; rw [hu.at_left hT, linearMildSol_zero, sub_zero]
  have hE0 : E 0 = ‖iOpZero N hN ℓ hℓ0 hℓ1 ϕ‖ ^ 2 := by dsimp only [E, y]; rw [hz0]
  have hBdiv : B / ω = C_eq * N * M_f ^ 4 := by dsimp only [B]; field_simp [hω.ne']
  have hE0_lt : E 0 < R := by
    rw [hE0]
    set C₁ : ℝ := Real.sqrt (1 + 4 * Real.pi ^ 2)
    have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
    have hnorm := (lemma5_1_norm_equiv_zero N hN ℓ hℓ0 hℓ1 ϕ).2
    have hsq : ‖iOpZero N hN ℓ hℓ0 hℓ1 ϕ‖ ^ 2 ≤ C₁ ^ 2 * N ^ (2 * (1 - ℓ)) * ‖ϕ‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rwa [mul_pow, mul_pow, ← Real.rpow_natCast (N ^ (1 - ℓ)) 2, Nat.cast_ofNat,
        ← Real.rpow_mul hN0.le, mul_comm (1 - ℓ) 2] at h1
    rcases eq_or_lt_of_le (norm_nonneg ϕ) with hϕ0 | hϕ_pos
    · rw [← hϕ0, zero_pow two_ne_zero, mul_zero] at hsq
      exact hsq.trans_lt (by dsimp only [R]; positivity)
    · have hKN_pos : 0 < K_N := by rw [hKN_eq]; positivity
      have hexp_pos : 0 < 1 / 2 + ℓ := by linarith
      have hN_ge : (K_N * ‖ϕ‖) ^ (1 / (1 / 2 + ℓ)) ≤ N := le_max_right 1 _
      have hN_rpow : K_N * ‖ϕ‖ ≤ N ^ (1 / 2 + ℓ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hN_ge hexp_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
      have hstrict : C₁ * ‖ϕ‖ < (ω / (4 * C_comm)) * N ^ (1 / 2 + ℓ) := by
        have h2 : 2 * (C₁ * ‖ϕ‖) ≤ (ω / (4 * C_comm)) * N ^ (1 / 2 + ℓ) := by
          have := mul_le_mul_of_nonneg_left hN_rpow (by positivity : 0 ≤ ω / (4 * C_comm))
          rw [hKN_eq] at this
          have heq : ω / (4 * C_comm) * (8 * C₁ * C_comm / ω * ‖ϕ‖) = 2 * (C₁ * ‖ϕ‖) := by
            field_simp [hω.ne', hCcomm_pos.ne']; ring
          linarith
        linarith [mul_pos hC₁ hϕ_pos]
      have hsq_lt : (C₁ * ‖ϕ‖) ^ 2 < α * N ^ (2 * (1 / 2 + ℓ)) := by
        have h1 := pow_lt_pow_left₀ hstrict (by positivity) two_ne_zero
        rwa [mul_pow (ω / (4 * C_comm)), ← Real.rpow_natCast (N ^ (1 / 2 + ℓ)) 2, Nat.cast_ofNat,
          ← Real.rpow_mul hN0.le, mul_comm (1 / 2 + ℓ) 2] at h1
      have hmul_lt := mul_lt_mul_of_pos_right hsq_lt (Real.rpow_pos_of_pos hN0 (2 * (1 - ℓ)))
      have hN3 : N ^ (2 * (1 / 2 + ℓ)) * N ^ (2 * (1 - ℓ)) = N ^ 3 := by
        rw [← Real.rpow_add hN0,
          show 2 * (1 / 2 + ℓ) + 2 * (1 - ℓ) = ((3 : ℕ) : ℝ) by norm_num; ring,
          Real.rpow_natCast]
      calc ‖iOpZero N hN ℓ hℓ0 hℓ1 ϕ‖ ^ 2
          ≤ C₁ ^ 2 * N ^ (2 * (1 - ℓ)) * ‖ϕ‖ ^ 2 := hsq
        _ = (C₁ * ‖ϕ‖) ^ 2 * N ^ (2 * (1 - ℓ)) := by ring
        _ < α * N ^ (2 * (1 / 2 + ℓ)) * N ^ (2 * (1 - ℓ)) := hmul_lt
        _ = R := by rw [mul_assoc, hN3]
  have hBdiv_lt : B / ω < R := by
    rw [hBdiv]
    have hM4 : M_f ^ 4 ≤ δ₁ ^ 4 := pow_le_pow_left₀ hM0 hMδ 4
    have hN_le : N ≤ N ^ 3 := by nlinarith [sq_nonneg (N - 1)]
    calc C_eq * N * M_f ^ 4
        = (C_eq * M_f ^ 4) * N := by ring
      _ ≤ (C_eq * δ₁ ^ 4) * N := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM4 hCeq_nn) hN0.le
      _ < α * N := mul_lt_mul_of_pos_right hδ₁_eq hN0
      _ ≤ α * N ^ 3 := mul_le_mul_of_nonneg_left hN_le hα.le
  have hR_gt : max (E 0) (B / ω) < R := max_lt hE0_lt hBdiv_lt
  have hboot := bootstrap_inv_region_of_deriv (a := 0) (b := T) (c := ω) (B := B) (R := R)
    hT hω hB_nn hE_cont hR_gt fun t ht hEtR ↦ by
      have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
      have hdu := hu.hasDerivAt (by rwa [zero_add]) (by rwa [zero_add])
      have hdv := linearMildSol_hasDerivAt (β := β) (γ := γ) ht (0 : HPerZero ℓ) hf_cont
      have hdz : HasDerivAt z (bbmLinearOp β γ ℓ (z t) -
          bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (u t)) t := by
        refine (hdu.sub hdv).congr_deriv ?_
        rw [genBBMMildSolDeriv_apply, linearMildSolDeriv_def, map_sub]
        dsimp only [z, v]; abel
      have hdy := iOpZero_hasDerivAt_comp hN hℓ0 hℓ1 hdz
      have hdE := hasDerivAt_norm_sq_of_hasDerivAt hdy
      refine ⟨_, hdE, ?_⟩
      have hut : u t = v t + z t := by dsimp only [z]; abel
      have hnl_exp : iOpZero N hN ℓ hℓ0 hℓ1 (bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ0) (u t)) =
          ((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (v t).1 +
            iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (z t).1 +
            ((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 (z t).1 (z t).1 := by
        rw [hut, bbmNonlin_two_add hℓ0 (v t) (z t), map_add, map_add,
          iOpZero_bbmNonlin_two, iOpZero_bbmBilin, iOpZero_bbmNonlin_two]
      rw [map_sub, iOpZero_comm_bbmLinearOp, hnl_exp, inner_sub_left, inner_add_left,
        inner_add_left, Complex.sub_re, Complex.add_re, Complex.add_re]
      have hlin := bbmLinearOp_dissipative β γ 1 (y t)
      have hv_bd : ‖v t‖ ≤ M_f / ω := by
        have h1 := remark3_4_linfty_pointwise (β := β) (γ := γ) hγ htIcc.1 hM0 (0 : HPerZero ℓ)
          (hf_cont.mono (Set.Icc_subset_Icc_right htIcc.2))
          fun s hs ↦ hf_bd s (Set.Icc_subset_Icc_right htIcc.2 hs)
        simpa only [norm_zero, mul_zero, zero_add, one_div, inv_mul_eq_div] using h1
      have hv_real : (v t).IsReal := linearMildSol_isReal htIcc.1 HPerZero.isReal_zero
        (hf_cont.mono (Set.Icc_subset_Icc_right htIcc.2))
        fun s hs ↦ hf_real s (Set.Icc_subset_Icc_right htIcc.2 hs)
      have hz_real : (z t).IsReal := (hu_real t htIcc).sub hv_real
      have hterm_vv : -(inner ℂ (((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (v t).1) (y t)).re ≤
          (1 / 2) * (C_V * Real.sqrt N * (M_f / ω) ^ 2) * ‖y t‖ := by
        have h1 : ‖iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (v t).1‖ ≤
            C_V * Real.sqrt N * (M_f / ω) ^ 2 :=
          (hself N hN (v t)).trans <| mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hv_bd 2) (by positivity)
        calc -(inner ℂ (((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (v t).1) (y t)).re
            ≤ ‖inner ℂ (((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (v t).1) (y t)‖ :=
              (neg_le_abs _).trans (Complex.abs_re_le_norm _)
          _ ≤ ‖((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (v t).1‖ * ‖y t‖ :=
              norm_inner_le_norm _ _
          _ = (1 / 2) * ‖iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (v t).1‖ * ‖y t‖ := by
              rw [norm_smul, norm_inv, Complex.norm_ofNat, one_div]
          _ ≤ (1 / 2) * (C_V * Real.sqrt N * (M_f / ω) ^ 2) * ‖y t‖ := by gcongr
      have hyoung_vv : 2 * ((1 / 2) * (C_V * Real.sqrt N * (M_f / ω) ^ 2) * ‖y t‖) ≤
          (ω / 4) * E t + B := by
        set A_v : ℝ := C_V * Real.sqrt N * (M_f / ω) ^ 2
        have hsq : 0 ≤ ((ω / 2) * ‖y t‖ - A_v) ^ 2 / ω := div_nonneg (sq_nonneg _) hω.le
        have hAv_sq : A_v ^ 2 / ω = B := by
          dsimp only [A_v, B]; rw [hCeq_eq, mul_pow, mul_pow, Real.sq_sqrt hN0.le, div_pow]
          field_simp [hω.ne']
        have heq : ((ω / 2) * ‖y t‖ - A_v) ^ 2 / ω =
            (ω / 4) * E t - A_v * ‖y t‖ + B := by
          rw [← hAv_sq]; dsimp only [E]; field_simp [hω.ne']; ring
        linarith
      have hterm_vz : -(inner ℂ (iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (z t).1) (y t)).re ≤
          (C_B / ω) * M_f * E t := by
        calc -(inner ℂ (iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (z t).1) (y t)).re
            ≤ ‖inner ℂ (iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (z t).1) (y t)‖ :=
              (neg_le_abs _).trans (Complex.abs_re_le_norm _)
          _ ≤ ‖iOpBilin N hN ℓ hℓ0 hℓ1 (v t).1 (z t).1‖ * ‖y t‖ := norm_inner_le_norm _ _
          _ ≤ (C_B * ‖v t‖ * ‖y t‖) * ‖y t‖ :=
              mul_le_mul_of_nonneg_right (hmix N hN (v t) (z t)) (norm_nonneg _)
          _ ≤ (C_B * (M_f / ω) * ‖y t‖) * ‖y t‖ := by gcongr
          _ = (C_B / ω) * M_f * E t := by dsimp only [E]; ring
      have hvz_absorb : 2 * ((C_B / ω) * M_f * E t) ≤ (ω / 4) * E t := by
        have h1 : 2 * (C_B / ω) * M_f ≤ ω / 4 := by
          calc 2 * (C_B / ω) * M_f
              = (2 * C_B / ω) * M_f := by ring
            _ ≤ (2 * C_B / ω) * δ₁ := mul_le_mul_of_nonneg_left hMδ (by positivity)
            _ ≤ ω / 4 := hδ₁_mix
        calc 2 * ((C_B / ω) * M_f * E t)
            = (2 * (C_B / ω) * M_f) * E t := by ring
          _ ≤ (ω / 4) * E t := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hterm_zz : -(inner ℂ (((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 (z t).1 (z t).1) (y t)).re ≤
          (ω / 4) * E t := by
        have hc := hcomm N hN (z t) hz_real
        have hyn : ‖y t‖ ≤ Real.sqrt R := by
          rw [← Real.sqrt_sq (norm_nonneg (y t))]; exact Real.sqrt_le_sqrt hEtR
        have hsqrtR : Real.sqrt R = (ω / (4 * C_comm)) * N ^ (3 / 2 : ℝ) := by
          dsimp only [R, α]
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            Real.sqrt_eq_rpow, ← Real.rpow_natCast N 3, Nat.cast_ofNat,
            ← Real.rpow_mul hN0.le]
          congr 2; norm_num
        have hpow_cancel : N ^ (-(3 / 2 : ℝ)) * N ^ (3 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hN0, neg_add_cancel, Real.rpow_zero]
        have hprod : C_comm * N ^ (-(3 / 2 : ℝ)) * ‖y t‖ ≤ ω / 4 := by
          calc C_comm * N ^ (-(3 / 2 : ℝ)) * ‖y t‖
              ≤ C_comm * N ^ (-(3 / 2 : ℝ)) * ((ω / (4 * C_comm)) * N ^ (3 / 2 : ℝ)) := by
                rw [← hsqrtR]; gcongr
            _ = (C_comm * (ω / (4 * C_comm))) * (N ^ (-(3 / 2 : ℝ)) * N ^ (3 / 2 : ℝ)) := by ring
            _ = ω / 4 := by rw [hpow_cancel, mul_one]; field_simp [hCcomm_pos.ne']
        calc -(inner ℂ (((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 (z t).1 (z t).1) (y t)).re
            ≤ ‖inner ℂ (((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 (z t).1 (z t).1) (y t)‖ :=
              (neg_le_abs _).trans (Complex.abs_re_le_norm _)
          _ ≤ C_comm * N ^ (-(3 / 2 : ℝ)) * ‖y t‖ ^ 3 := hc
          _ = (C_comm * N ^ (-(3 / 2 : ℝ)) * ‖y t‖) * E t := by dsimp only [E]; ring
          _ ≤ (ω / 4) * E t := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
      dsimp only [E] at hlin hyoung_vv hvz_absorb hterm_zz ⊢
      linarith
  intro t ht
  have hbt := hboot t ht
  rw [sub_zero, hE0, hBdiv] at hbt
  exact hbt

/-- Single-stage $I_N$ energy bootstrap on $z = u - v$ for $0 \le \ell \le 1$ and $p = 2$:
there exist $\delta_1, K_N, C_{\mathrm{eq}} > 0$ depending only on $\beta, \gamma, \ell$ such that
for every $M_f \in [0, \delta_1]$, every continuous real-valued forcing $f$ with
$\|f(t)\|_{H^{\ell - 2}} \le M_f$, and every real-valued $\phi \in H^\ell_{\mathrm{per},0}$,
setting $N = \max(1, (K_N \|\phi\|_{H^\ell})^{1/(1/2 + \ell)})$, there exists a unique real-valued
global mild solution $u$ with
$\|I_N (u(t) - v(t))\|_{H^1}^2 \le e^{-\omega t} \|I_N \phi\|_{H^1}^2 + C_{\mathrm{eq}} N M_f^4$
for all $t \ge 0$. -/
theorem iOp_single_stage_bootstrap {β γ ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    ∃ δ₁ > 0, ∃ K_N > 0, ∃ C_eq > 0, ∀ (M_f : ℝ), 0 ≤ M_f → M_f ≤ δ₁ →
      ∀ (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Ici 0) →
        (∀ t ≥ 0, (f t).IsReal) → (∀ t ≥ 0, ‖f t‖ ≤ M_f) →
          ∀ (ϕ : HPerZero ℓ), ϕ.IsReal →
            let N : ℝ := max 1 ((K_N * ‖ϕ‖) ^ (1 / (1 / 2 + ℓ)))
            let hN : 1 ≤ N := le_max_left 1 _
            ∃ u : ℝ → HPerZero ℓ,
              IsBBMMildSol hℓ0 β γ ϕ f u ∧
              (∀ u', IsBBMMildSol hℓ0 β γ ϕ f u' → ∀ t ≥ 0, u' t = u t) ∧
              (∀ t ≥ 0, (u t).IsReal) ∧
              (∀ t ≥ 0,
                ‖iOpZero N hN ℓ hℓ0 hℓ1 (u t - linearMildSol β γ ℓ 0 f t)‖ ^ 2 ≤
                  Real.exp (-bbmDecayRate β γ * t) * ‖iOpZero N hN ℓ hℓ0 hℓ1 ϕ‖ ^ 2 +
                    C_eq * N * M_f ^ 4) := by
  set ω : ℝ := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  obtain ⟨C_comm, hCcomm, hcomm⟩ := iOp_cubic_commutator_bound hℓ0 hℓ1
  obtain ⟨C_B, hCB, hmix⟩ := norm_iOpBilin_mixed_le hℓ0 hℓ1
  obtain ⟨C_V, hCV, hself⟩ := norm_iOpBilin_self_forcing_le hℓ0 hℓ1
  set K_N : ℝ := 8 * Real.sqrt (1 + 4 * Real.pi ^ 2) * C_comm / ω
  set C_eq : ℝ := C_V ^ 2 / ω ^ 6
  set α : ℝ := (ω / (4 * C_comm)) ^ 2
  have hKN_pos : 0 < K_N := by dsimp only [K_N]; positivity
  have hCeq_pos : 0 < C_eq := by dsimp only [C_eq]; positivity
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set δ₁ : ℝ := min (ω ^ 2 / (8 * C_B)) (min 1 (α / (2 * C_eq)))
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; positivity
  have hδ₁_mix : (2 * C_B / ω) * δ₁ ≤ ω / 4 := by
    have h1 : δ₁ ≤ ω ^ 2 / (8 * C_B) := min_le_left _ _
    calc (2 * C_B / ω) * δ₁
        ≤ (2 * C_B / ω) * (ω ^ 2 / (8 * C_B)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ω / 4 := by field_simp [hω.ne', hCB.ne']; ring
  have hδ₁_eq : C_eq * δ₁ ^ 4 < α := by
    have h1 : δ₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ₁ ≤ α / (2 * C_eq) := (min_le_right _ _).trans (min_le_right _ _)
    have hpow : δ₁ ^ 4 ≤ δ₁ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hδ₁_pos.le h1 (by norm_num : 1 ≤ 4)
    calc C_eq * δ₁ ^ 4
        ≤ C_eq * δ₁ := mul_le_mul_of_nonneg_left hpow hCeq_pos.le
      _ ≤ C_eq * (α / (2 * C_eq)) := mul_le_mul_of_nonneg_left h2 hCeq_pos.le
      _ = α / 2 := by field_simp [hCeq_pos.ne']
      _ < α := by linarith
  refine ⟨δ₁, hδ₁_pos, K_N, hKN_pos, C_eq, hCeq_pos,
    fun M_f hM0 hMδ f hf_cont hf_real hf_bd ϕ hϕ ↦ ?_⟩
  intro N hN
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  set R_u : ℝ := Real.sqrt (α * N ^ 3) + M_f / ω
  have hRu_nn : 0 ≤ R_u := by dsimp only [R_u]; positivity
  have hϕ_Ru : ‖ϕ‖ ≤ R_u := by
    have hconst : IsBBMMildSolOn hℓ0 β γ 0 0 ϕ f (fun _ ↦ ϕ) :=
      (isGenBBMMildSolOn_iff ..).2 ⟨continuousOn_const, fun t ht ↦ by
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0; simp [duhamelInt_self]⟩
    have hloc0 := iOp_single_stage_local_bootstrap hℓ0 hℓ1 hγ hCcomm hCB hCV hcomm hmix hself
      hδ₁_mix hδ₁_eq rfl rfl hM0 hMδ le_rfl
      (hf_cont.mono fun _ hs ↦ hs.1) (fun t ht ↦ hf_real t ht.1) (fun t ht ↦ hf_bd t ht.1)
      hconst (fun _ _ ↦ hϕ) 0 ⟨le_rfl, le_rfl⟩
    rw [linearMildSol_zero, sub_zero] at hloc0
    have h1 : ‖ϕ‖ ≤ ‖iOpZero N hN ℓ hℓ0 hℓ1 ϕ‖ := (lemma5_1_norm_equiv_zero N hN ℓ hℓ0 hℓ1 ϕ).1
    have h2 : ‖iOpZero N hN ℓ hℓ0 hℓ1 ϕ‖ ≤ Real.sqrt (α * N ^ 3) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hloc0.1.le
    dsimp only [R_u]
    linarith [div_nonneg hM0 hω.le]
  obtain ⟨u, hu_sol, hu_uniq, _, hu_real_imp⟩ :=
    exists_genBBMMildSol_of_apriori_bound 2 le_rfl (kimKwakExp_two_le hℓ0) hγ hRu_nn hM0 hϕ_Ru
      hf_cont hf_bd fun T hT uloc huloc hreal t ht ↦ by
        have hloc := iOp_single_stage_local_bootstrap hℓ0 hℓ1 hγ hCcomm hCB hCV hcomm hmix hself
          hδ₁_mix hδ₁_eq rfl rfl hM0 hMδ hT
          (hf_cont.mono fun _ hs ↦ hs.1) (fun s hs ↦ hf_real s hs.1) (fun s hs ↦ hf_bd s hs.1)
          huloc (hreal hϕ hf_real) t ht
        have hz_le : ‖uloc t - linearMildSol β γ ℓ 0 f t‖ ≤ Real.sqrt (α * N ^ 3) := by
          have h1 := (lemma5_1_norm_equiv_zero N hN ℓ hℓ0 hℓ1
            (uloc t - linearMildSol β γ ℓ 0 f t)).1
          have h2 : ‖iOpZero N hN ℓ hℓ0 hℓ1 (uloc t - linearMildSol β γ ℓ 0 f t)‖ ≤
              Real.sqrt (α * N ^ 3) := by
            rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hloc.1.le
          exact h1.trans h2
        have hv_le : ‖linearMildSol β γ ℓ 0 f t‖ ≤ M_f / ω := by
          have h1 := remark3_4_linfty_pointwise (β := β) (γ := γ) hγ ht.1 hM0 (0 : HPerZero ℓ)
            (hf_cont.mono fun _ hs ↦ hs.1) (fun s hs ↦ hf_bd s hs.1)
          simpa only [norm_zero, mul_zero, zero_add, one_div, inv_mul_eq_div] using h1
        have hut : uloc t = (uloc t - linearMildSol β γ ℓ 0 f t) + linearMildSol β γ ℓ 0 f t := by
          abel
        rw [hut]
        exact (norm_add_le _ _).trans (add_le_add hz_le hv_le)
  have hu_real : ∀ t ≥ 0, (u t).IsReal := hu_real_imp hϕ hf_real
  refine ⟨u, hu_sol, hu_uniq, hu_real, fun t ht ↦ ?_⟩
  have hton := hu_sol.toOn (τ := 0) (T := t + 1) hf_cont le_rfl
  rw [hu_sol.at_zero] at hton
  exact (iOp_single_stage_local_bootstrap hℓ0 hℓ1 hγ hCcomm hCB hCV hcomm hmix hself
    hδ₁_mix hδ₁_eq rfl rfl hM0 hMδ (by linarith)
    (hf_cont.mono fun _ hs ↦ hs.1) (fun s hs ↦ hf_real s hs.1) (fun s hs ↦ hf_bd s hs.1)
    hton (fun s hs ↦ hu_real s hs.1) t ⟨ht, by linarith⟩).2

end SingleStageBootstrap

/-! ### Section 4: Iterated Step-Down Global Absorbing Ball for $0 \le \ell \le 1$ -/

section StepDownAbsorbing

private theorem exists_nat_exp_neg_mul_le {c A B : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ k : ℕ, Real.exp (-c * (k : ℝ)) * A ≤ B := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · exact ⟨0, by simp [hB.le]⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (A / B / c)
    refine ⟨k, ?_⟩
    have hck : A / B < c * (k : ℝ) := (div_lt_iff₀ hc).1 hk |> fun h ↦ by linarith
    have hexp : A / B ≤ Real.exp (c * (k : ℝ)) :=
      (by linarith : A / B ≤ c * (k : ℝ) + 1).trans (Real.add_one_le_exp (c * (k : ℝ)))
    rw [neg_mul, Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    have h1 := mul_le_mul_of_nonneg_left hexp hB.le
    rw [mul_div_cancel₀ _ hB.ne'] at h1
    linarith

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 <| by
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Iterated step-down global existence and absorbing ball in $H^\ell_{\mathrm{per},0}(\mathbb{T})$
for all $0 \le \ell \le 1$ and $p = 2$: there exist $\delta_{\mathrm{abs}}, C_{\mathrm{abs}} > 0$
depending only on $\beta, \gamma, \ell$ (independent of $\phi$ and $\theta$) such that for every
$\theta > 0$, every $M_f \in [0, \delta_{\mathrm{abs}}]$, every continuous real-valued forcing $f$
with $\|f(t)\|_{H^{\ell - 2}} \le M_f$, and every real-valued $\phi \in H^\ell_{\mathrm{per},0}$,
there exists a unique real-valued global mild solution $u$ such that for every $\varepsilon > 0$,
$\|u(k\theta)\|_{H^\ell} \le C_{\mathrm{abs}} M_f + \varepsilon$ for some $k \in \mathbb{N}$. -/
theorem hEll_lt_one_global_absorbing {β γ ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    ∃ δ_abs > 0, ∃ C_abs > 0, ∀ (θ : ℝ), 0 < θ →
      ∀ (M_f : ℝ), 0 ≤ M_f → M_f ≤ δ_abs →
        ∀ (f : ℝ → HPerZero (ℓ - 2)), ContinuousOn f (Set.Ici 0) →
          (∀ t ≥ 0, (f t).IsReal) → (∀ t ≥ 0, ‖f t‖ ≤ M_f) →
            ∀ (ϕ : HPerZero ℓ), ϕ.IsReal →
              ∃ u : ℝ → HPerZero ℓ,
                IsBBMMildSol hℓ0 β γ ϕ f u ∧
                (∀ u', IsBBMMildSol hℓ0 β γ ϕ f u' → ∀ t ≥ 0, u' t = u t) ∧
                (∀ t ≥ 0, (u t).IsReal) ∧
                (∀ ε > 0, ∃ k : ℕ, ‖u ((k : ℝ) * θ)‖ ≤ C_abs * M_f + ε) := by
  set ω : ℝ := bbmDecayRate β γ
  have hω : 0 < ω := bbmDecayRate_pos hγ
  obtain ⟨δ₁, hδ₁_pos, K_N, hKN_pos, C_eq, hCeq_pos, hstage⟩ :=
    iOp_single_stage_bootstrap (β := β) (γ := γ) hℓ0 hℓ1 hγ
  set M_cut : ℝ := 1 / K_N
  have hMcut_pos : 0 < M_cut := by dsimp only [M_cut]; positivity
  set δ_abs : ℝ :=
    min δ₁ (min 1 (min (1 / (4 * Real.sqrt C_eq * K_N + 1)) (ω * M_cut / 8)))
  have hδ_pos : 0 < δ_abs := by dsimp only [δ_abs]; positivity
  have hδ_le_δ₁ : δ_abs ≤ δ₁ := min_le_left _ _
  have hδ_le_one : δ_abs ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_quad : Real.sqrt C_eq * K_N * δ_abs ^ 2 ≤ 1 / 4 := by
    have h1 : δ_abs ≤ 1 / (4 * Real.sqrt C_eq * K_N + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : δ_abs ^ 2 ≤ δ_abs := by
      simpa only [pow_one] using pow_le_pow_of_le_one hδ_pos.le hδ_le_one one_le_two
    calc Real.sqrt C_eq * K_N * δ_abs ^ 2
        ≤ Real.sqrt C_eq * K_N * δ_abs := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ Real.sqrt C_eq * K_N * (1 / (4 * Real.sqrt C_eq * K_N + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hδ_lin : δ_abs / ω ≤ M_cut / 8 := by
    have h1 : δ_abs ≤ ω * M_cut / 8 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [div_le_iff₀ hω]; linarith
  set C_abs : ℝ := Real.sqrt C_eq * δ_abs + 1 / ω
  have hCabs_pos : 0 < C_abs := by dsimp only [C_abs]; positivity
  refine ⟨δ_abs, hδ_pos, C_abs, hCabs_pos,
    fun θ hθ M_f hM0 hMδ f hf_cont hf_real hf_bd ϕ hϕ ↦ ?_⟩
  obtain ⟨u, hu_sol, hu_uniq, hu_real, _⟩ :=
    hstage M_f hM0 (hMδ.trans hδ_le_δ₁) f hf_cont hf_real hf_bd ϕ hϕ
  refine ⟨u, hu_sol, hu_uniq, hu_real, ?_⟩
  have hstep_down : ∀ (n : ℕ) (ψ : HPerZero ℓ), ψ.IsReal → ‖ψ‖ ≤ (2 : ℝ) ^ n * M_cut →
      ∀ (g : ℝ → HPerZero (ℓ - 2)), ContinuousOn g (Set.Ici 0) →
        (∀ t ≥ 0, (g t).IsReal) → (∀ t ≥ 0, ‖g t‖ ≤ M_f) →
        ∀ (w : ℝ → HPerZero ℓ), IsBBMMildSol hℓ0 β γ ψ g w →
          ∃ m : ℕ, ‖w ((m : ℝ) * θ)‖ ≤ M_cut := by
    intro n
    induction n with
    | zero =>
      intro ψ _ hψ _ _ _ _ w hw
      refine ⟨0, ?_⟩
      simpa only [Nat.cast_zero, zero_mul, hw.at_zero, pow_zero, one_mul] using hψ
    | succ n ih =>
      intro ψ hψ hψ_bd g hg_cont hg_real hg_bd w hw
      rcases le_or_gt ‖ψ‖ M_cut with hsmall | hbig
      · refine ⟨0, ?_⟩
        simpa only [Nat.cast_zero, zero_mul, hw.at_zero] using hsmall
      · obtain ⟨w', hw'_sol, hw'_uniq, hw'_real, hw'_est⟩ :=
          hstage M_f hM0 (hMδ.trans hδ_le_δ₁) g hg_cont hg_real hg_bd ψ hψ
        have hw_eq : ∀ t ≥ 0, w t = w' t := fun t ht ↦ hw'_uniq w hw t ht
        set M : ℝ := ‖ψ‖
        have hM_pos : 0 < M := hMcut_pos.trans hbig
        have hKM_ge : 1 ≤ K_N * M := by
          have := mul_le_mul_of_nonneg_left hbig.le hKN_pos.le
          dsimp only [M_cut] at this
          rwa [mul_one_div_cancel hKN_pos.ne'] at this
        set N : ℝ := max 1 ((K_N * M) ^ (1 / (1 / 2 + ℓ)))
        have hN : 1 ≤ N := le_max_left 1 _
        have hsqrtN_le : Real.sqrt N ≤ K_N * M := by
          have hexp_pos : 0 < 1 / 2 + ℓ := by linarith
          have hrpow_ge : 1 ≤ (K_N * M) ^ (1 / (1 / 2 + ℓ)) :=
            Real.one_le_rpow hKM_ge (by positivity)
          have hNeq : N = (K_N * M) ^ (1 / (1 / 2 + ℓ)) := max_eq_right hrpow_ge
          rw [hNeq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          have hexp_le : 1 / (1 / 2 + ℓ) * (1 / 2) ≤ 1 := by
            rw [one_div, inv_mul_eq_div, div_le_one hexp_pos]; linarith
          exact (Real.rpow_le_rpow_of_exponent_le hKM_ge hexp_le).trans_eq (Real.rpow_one _)
        obtain ⟨k₁, hk₁⟩ := exists_nat_exp_neg_mul_le (c := ω * θ / 2)
          (A := ‖iOpZero N hN ℓ hℓ0 hℓ1 ψ‖) (B := M / 8)
          (by positivity) (norm_nonneg _) (by positivity)
        set t₁ : ℝ := (k₁ : ℝ) * θ
        have ht₁_nn : 0 ≤ t₁ := by dsimp only [t₁]; positivity
        have hw_t₁ : ‖w t₁‖ ≤ (2 : ℝ) ^ n * M_cut := by
          rw [hw_eq t₁ ht₁_nn]
          have h1 := hw'_est t₁ ht₁_nn
          have hz_le : ‖w' t₁ - linearMildSol β γ ℓ 0 g t₁‖ ≤
              Real.exp (-ω * t₁ / 2) * ‖iOpZero N hN ℓ hℓ0 hℓ1 ψ‖ +
                Real.sqrt C_eq * Real.sqrt N * M_f ^ 2 := by
            have hnorm := (lemma5_1_norm_equiv_zero N hN ℓ hℓ0 hℓ1
              (w' t₁ - linearMildSol β γ ℓ 0 g t₁)).1
            have hsq := Real.sqrt_le_sqrt h1
            rw [Real.sqrt_sq (norm_nonneg _)] at hsq
            refine hnorm.trans (hsq.trans ((sqrt_add_le_sqrt_add_sqrt (by positivity)
              (by positivity)).trans_eq ?_))
            have hleft : Real.sqrt (Real.exp (-ω * t₁) * ‖iOpZero N hN ℓ hℓ0 hℓ1 ψ‖ ^ 2) =
                Real.exp (-ω * t₁ / 2) * ‖iOpZero N hN ℓ hℓ0 hℓ1 ψ‖ := by
              rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq (norm_nonneg _)]
              conv_lhs =>
                rw [show -ω * t₁ = (-ω * t₁ / 2) + (-ω * t₁ / 2) by ring, Real.exp_add,
                  Real.sqrt_mul_self (Real.exp_pos _).le]
            have hright : Real.sqrt (C_eq * N * M_f ^ 4) =
                Real.sqrt C_eq * Real.sqrt N * M_f ^ 2 := by
              rw [Real.sqrt_mul (mul_nonneg hCeq_pos.le (zero_lt_one.trans_le hN).le),
                Real.sqrt_mul hCeq_pos.le,
                show M_f ^ 4 = (M_f ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg M_f)]
            rw [hleft, hright]
          have hv_le : ‖linearMildSol β γ ℓ 0 g t₁‖ ≤ M / 8 := by
            have hlin := remark3_4_linfty_pointwise (β := β) (γ := γ) hγ ht₁_nn hM0
              (0 : HPerZero ℓ) (hg_cont.mono fun _ hs ↦ hs.1) (fun s hs ↦ hg_bd s hs.1)
            simp only [norm_zero, mul_zero, zero_add, one_div, inv_mul_eq_div] at hlin
            calc ‖linearMildSol β γ ℓ 0 g t₁‖
                ≤ M_f / ω := hlin
              _ ≤ δ_abs / ω := div_le_div_of_nonneg_right hMδ hω.le
              _ ≤ M_cut / 8 := hδ_lin
              _ ≤ M / 8 := by linarith
          have hexp_term : Real.exp (-ω * t₁ / 2) * ‖iOpZero N hN ℓ hℓ0 hℓ1 ψ‖ ≤ M / 8 := by
            rwa [show -(ω * θ / 2) * (k₁ : ℝ) = -ω * t₁ / 2 by dsimp only [t₁]; ring] at hk₁
          have hforc_term : Real.sqrt C_eq * Real.sqrt N * M_f ^ 2 ≤ M / 4 := by
            have hM2 : M_f ^ 2 ≤ δ_abs ^ 2 := pow_le_pow_left₀ hM0 hMδ 2
            calc Real.sqrt C_eq * Real.sqrt N * M_f ^ 2
                ≤ Real.sqrt C_eq * (K_N * M) * δ_abs ^ 2 := by gcongr
              _ = (Real.sqrt C_eq * K_N * δ_abs ^ 2) * M := by ring
              _ ≤ (1 / 4) * M := mul_le_mul_of_nonneg_right hδ_quad hM_pos.le
              _ = M / 4 := by ring
          have hw_tri : ‖w' t₁‖ ≤
              ‖w' t₁ - linearMildSol β γ ℓ 0 g t₁‖ + ‖linearMildSol β γ ℓ 0 g t₁‖ := by
            have : w' t₁ = (w' t₁ - linearMildSol β γ ℓ 0 g t₁) + linearMildSol β γ ℓ 0 g t₁ := by
              abel
            conv_lhs => rw [this]
            exact norm_add_le _ _
          have hhalf : ‖w' t₁‖ ≤ M / 2 := by linarith
          have h2n : M / 2 ≤ (2 : ℝ) ^ n * M_cut := by
            rw [pow_succ'] at hψ_bd; linarith
          exact hhalf.trans h2n
        have hshift_sol := hw.shift hg_cont ht₁_nn
        have hg_shift_cont : ContinuousOn (fun s ↦ g (s + t₁)) (Set.Ici 0) :=
          hg_cont.comp (continuous_id.add continuous_const).continuousOn
            fun s hs ↦ by simp only [Set.mem_Ici] at hs ⊢; linarith
        have hw_t₁_real : (w t₁).IsReal := by
          rw [hw_eq t₁ ht₁_nn]; exact hw'_real t₁ ht₁_nn
        obtain ⟨k₂, hk₂⟩ := ih (w t₁) hw_t₁_real hw_t₁ (fun s ↦ g (s + t₁)) hg_shift_cont
          (fun s hs ↦ hg_real (s + t₁) (by linarith)) (fun s hs ↦ hg_bd (s + t₁) (by linarith))
          (fun s ↦ w (s + t₁)) hshift_sol
        refine ⟨k₂ + k₁, ?_⟩
        simpa only [t₁, Nat.cast_add, add_mul] using hk₂
  obtain ⟨n, hn⟩ := exists_nat_gt (‖ϕ‖ / M_cut)
  have hϕ_2n : ‖ϕ‖ ≤ (2 : ℝ) ^ n * M_cut := by
    have hlt2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have h1 := mul_le_mul_of_nonneg_right (hn.le.trans hlt2) hMcut_pos.le
    rwa [div_mul_cancel₀ _ hMcut_pos.ne'] at h1
  obtain ⟨m₁, hm₁⟩ := hstep_down n ϕ hϕ hϕ_2n f hf_cont hf_real hf_bd u hu_sol
  intro ε hε
  set t₁ : ℝ := (m₁ : ℝ) * θ
  have ht₁_nn : 0 ≤ t₁ := by dsimp only [t₁]; positivity
  let ϕ₁ : HPerZero ℓ := u t₁
  let f₁ : ℝ → HPerZero (ℓ - 2) := fun s ↦ f (s + t₁)
  let u₁ : ℝ → HPerZero ℓ := fun s ↦ u (s + t₁)
  have hf₁_cont : ContinuousOn f₁ (Set.Ici 0) :=
    hf_cont.comp (continuous_id.add continuous_const).continuousOn
      fun s hs ↦ by simp only [Set.mem_Ici] at hs ⊢; linarith
  have hf₁_real : ∀ s ≥ 0, (f₁ s).IsReal := fun s hs ↦ hf_real (s + t₁) (by linarith)
  have hf₁_bd : ∀ s ≥ 0, ‖f₁ s‖ ≤ M_f := fun s hs ↦ hf_bd (s + t₁) (by linarith)
  have hu₁_sol : IsBBMMildSol hℓ0 β γ ϕ₁ f₁ u₁ := hu_sol.shift hf_cont ht₁_nn
  obtain ⟨w₁, hw₁_sol, hw₁_uniq, _, hw₁_est⟩ :=
    hstage M_f hM0 (hMδ.trans hδ_le_δ₁) f₁ hf₁_cont hf₁_real hf₁_bd ϕ₁ (hu_real t₁ ht₁_nn)
  have hN1_eq : max 1 ((K_N * ‖ϕ₁‖) ^ (1 / (1 / 2 + ℓ))) = 1 := by
    refine max_eq_left ?_
    have hKM_le : K_N * ‖ϕ₁‖ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hm₁ hKN_pos.le
      dsimp only [M_cut] at this
      rwa [mul_one_div_cancel hKN_pos.ne'] at this
    exact Real.rpow_le_one (by positivity) hKM_le (by positivity)
  set N₁ : ℝ := max 1 ((K_N * ‖ϕ₁‖) ^ (1 / (1 / 2 + ℓ)))
  have hN₁ : 1 ≤ N₁ := le_max_left 1 _
  obtain ⟨k₂, hk₂⟩ := exists_nat_exp_neg_mul_le (c := ω * θ / 2)
    (A := ‖iOpZero N₁ hN₁ ℓ hℓ0 hℓ1 ϕ₁‖) (B := ε)
    (by positivity) (norm_nonneg _) hε
  refine ⟨k₂ + m₁, ?_⟩
  set t₂ : ℝ := (k₂ : ℝ) * θ
  have ht₂_nn : 0 ≤ t₂ := by dsimp only [t₂]; positivity
  have hu_at : u (((k₂ + m₁ : ℕ) : ℝ) * θ) = w₁ t₂ := by
    have h1 : (((k₂ + m₁ : ℕ) : ℝ) * θ) = t₂ + t₁ := by dsimp only [t₁, t₂]; push_cast; ring
    rw [h1]
    exact hw₁_uniq u₁ hu₁_sol t₂ ht₂_nn
  rw [hu_at]
  have h1 := hw₁_est t₂ ht₂_nn
  have hz_le : ‖w₁ t₂ - linearMildSol β γ ℓ 0 f₁ t₂‖ ≤
      Real.exp (-ω * t₂ / 2) * ‖iOpZero N₁ hN₁ ℓ hℓ0 hℓ1 ϕ₁‖ +
        Real.sqrt C_eq * M_f ^ 2 := by
    have hnorm := (lemma5_1_norm_equiv_zero N₁ hN₁ ℓ hℓ0 hℓ1
      (w₁ t₂ - linearMildSol β γ ℓ 0 f₁ t₂)).1
    have hsq := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (norm_nonneg _)] at hsq
    refine hnorm.trans (hsq.trans ((sqrt_add_le_sqrt_add_sqrt (by positivity)
      (by positivity)).trans_eq ?_))
    have hleft : Real.sqrt (Real.exp (-ω * t₂) * ‖iOpZero N₁ hN₁ ℓ hℓ0 hℓ1 ϕ₁‖ ^ 2) =
        Real.exp (-ω * t₂ / 2) * ‖iOpZero N₁ hN₁ ℓ hℓ0 hℓ1 ϕ₁‖ := by
      rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq (norm_nonneg _)]
      conv_lhs =>
        rw [show -ω * t₂ = (-ω * t₂ / 2) + (-ω * t₂ / 2) by ring, Real.exp_add,
          Real.sqrt_mul_self (Real.exp_pos _).le]
    have hright : Real.sqrt (C_eq * N₁ * M_f ^ 4) = Real.sqrt C_eq * M_f ^ 2 := by
      rw [show N₁ = 1 from hN1_eq, mul_one, Real.sqrt_mul hCeq_pos.le,
        show M_f ^ 4 = (M_f ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg M_f)]
    rw [hleft, hright]
  have hv_le : ‖linearMildSol β γ ℓ 0 f₁ t₂‖ ≤ (1 / ω) * M_f := by
    have hlin := remark3_4_linfty_pointwise (β := β) (γ := γ) hγ ht₂_nn hM0
      (0 : HPerZero ℓ) (hf₁_cont.mono fun _ hs ↦ hs.1) (fun s hs ↦ hf₁_bd s hs.1)
    simpa only [norm_zero, mul_zero, zero_add] using hlin
  have hexp_term : Real.exp (-ω * t₂ / 2) * ‖iOpZero N₁ hN₁ ℓ hℓ0 hℓ1 ϕ₁‖ ≤ ε := by
    rwa [show -(ω * θ / 2) * (k₂ : ℝ) = -ω * t₂ / 2 by dsimp only [t₂]; ring] at hk₂
  have hM2_le : Real.sqrt C_eq * M_f ^ 2 ≤ (Real.sqrt C_eq * δ_abs) * M_f := by
    calc Real.sqrt C_eq * M_f ^ 2
        = (Real.sqrt C_eq * M_f) * M_f := by ring
      _ ≤ (Real.sqrt C_eq * δ_abs) * M_f := by gcongr
  have hw_tri : ‖w₁ t₂‖ ≤
      ‖w₁ t₂ - linearMildSol β γ ℓ 0 f₁ t₂‖ + ‖linearMildSol β γ ℓ 0 f₁ t₂‖ := by
    have : w₁ t₂ = (w₁ t₂ - linearMildSol β γ ℓ 0 f₁ t₂) + linearMildSol β γ ℓ 0 f₁ t₂ := by abel
    conv_lhs => rw [this]
    exact norm_add_le _ _
  dsimp only [C_abs]
  linarith

end StepDownAbsorbing

end Papers.arxiv_2607_23431

end
