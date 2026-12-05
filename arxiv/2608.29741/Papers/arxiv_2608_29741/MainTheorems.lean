module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. E. Farrell, "Wallis-type products
   with polynomial exponents and the Dirichlet beta function at negative integers",
   arXiv:2608.29741, https://arxiv.org/abs/2608.29741. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29741.Defs
public import Papers.arxiv_2608_29741.QuarterIntClosure

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2608_29741.EulerianToolkit
import Papers.arxiv_2608_29741.Part1PolynomialPowers
import Papers.arxiv_2608_29741.Part1Products
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate

/-!
# Main Theorems: Finite Gamma Template and Odd-$n$ Wallis--Eulerian Product

This module formalizes the headline theorems and product-side sections of Part II of Farrell's
paper:

* `main_finite_template`, `main_finite_template_eq`, `main_finite_template_complex`:
  for every $n$, the finite multiple-gamma template $\mathcal{S}_n$ equals the Duke side
  $\mathcal{D}_n$ and evaluates $\beta'(-n) + (\log 4)\,\beta(-n)$.
* `eulerianProd_summable_abs_log_of_odd`, `eulerianProd_hasProd_of_odd`,
  `eulerianProd_multipliable_of_odd`, `eulerianProd_pos_of_odd`,
  `eulerianProd_log_eq_tsum_of_odd`: absolute convergence of the odd-$n$ Wallis--Eulerian
  product $P_n$ via logarithmic Taylor expansion and $T$-moment vanishing.
* `eulerianProd_log_series_diverges_of_even`, `eulerianProd_not_hasProd_ne_zero_of_even`:
  classical divergence of $P_n$ for even $n \ge 2$ via nonvanishing of the top-moment defect and
  even Euler numbers $E_{2m} \ne 0$.
* `typeN_product_odd`, `eulerianProd_eq_multGamma_prod_of_odd`,
  `log_eulerianProd_eq_finiteTemplate_of_odd`: evaluation of $P_n$ for odd $n$ via the shifted
  signed Type-$N$ criterion and identification $\log P_n = \mathcal{S}_n$.
* `main_odd_product`, `main_odd_product_eq`, `main_odd_product_complex`,
  `main_odd_one_eq_exponential_catalan`, `exponential_catalan_product_eq_exp_beta_deriv`:
  for odd $n$, $e^{\beta'(-n)} = P_n$, and at $n = 1$ this specializes to the exponential Catalan
  product $e^{2K/\pi}$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_29741

open Filter Topology
open scoped BigOperators

/-! ### Private combinatorial and logarithmic Taylor helpers -/

private lemma choose_add_le_pow (m k : ℕ) : Nat.choose (m + k) m ≤ (k + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (m + 1) * Nat.choose (m + 1 + k) (m + 1) =
        (m + 1 + k) * Nat.choose (m + k) m := by
      rw [show m + 1 + k = (m + k) + 1 by omega]
      linarith [Nat.add_one_mul_choose_eq (m + k) m]
    have hbound : m + 1 + k ≤ (m + 1) * (k + 1) := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
    rw [hmul, pow_succ', Nat.succ_eq_add_one]
    exact (Nat.mul_le_mul hbound ih).trans_eq (by ring)

private lemma pow_le_factorial_mul_choose (n k : ℕ) :
    (k : ℝ) ^ n ≤ (n.factorial : ℝ) * (Nat.choose (n + k) n : ℝ) := by
  have hnat : k ^ n ≤ n.factorial * Nat.choose (n + k) n := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc k ^ n = ∏ _i ∈ Finset.range n, k := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range n, (n + k - i) :=
        Finset.prod_le_prod fun i hi ↦ by
          have := Finset.mem_range.mp hi
          omega
  exact_mod_cast hnat

private lemma blockRatio_eq_prod_slots (n k : ℕ) :
    blockRatio n k =
      ∏ j ∈ Finset.range (n + 1),
        (((k : ℝ) + uSlot j) / ((k : ℝ) + vSlot n j)) ^ eulerianT n j := by
  rw [blockRatio_apply]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [uSlot_apply, vSlot_eq_of_le hjn]
  congr 1
  field_simp
  ring

private lemma blockLog_eq_sum_slots (n k : ℕ) :
    blockLog n k =
      ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℝ) *
        (Real.log ((k : ℝ) + uSlot j) - Real.log ((k : ℝ) + vSlot n j)) := by
  rw [blockLog_apply, blockRatio_eq_prod_slots, Real.log_prod]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hu : (k : ℝ) + uSlot j ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (uSlot_pos j)).ne'
    have hv : (k : ℝ) + vSlot n j ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (vSlot_pos hjn)).ne'
    rw [Real.log_pow, Real.log_div hu hv]
  · intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (pow_pos (div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (uSlot_pos j))
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (vSlot_pos hjn))) _).ne'

private lemma blockLog_eq_sum_one_add (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    blockLog n k =
      ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℝ) *
        (Real.log (1 + uSlot j / (k : ℝ)) - Real.log (1 + vSlot n j / (k : ℝ))) := by
  rw [blockLog_eq_sum_slots]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hu1 : (0 : ℝ) < 1 + uSlot j / (k : ℝ) := by positivity [uSlot_pos j]
  have hv1 : (0 : ℝ) < 1 + vSlot n j / (k : ℝ) := by positivity [vSlot_pos hjn]
  have hu_eq : (k : ℝ) + uSlot j = (k : ℝ) * (1 + uSlot j / (k : ℝ)) := by
    field_simp [hk_pos.ne']
  have hv_eq : (k : ℝ) + vSlot n j = (k : ℝ) * (1 + vSlot n j / (k : ℝ)) := by
    field_simp [hk_pos.ne']
  rw [hu_eq, hv_eq, Real.log_mul hk_pos.ne' hu1.ne', Real.log_mul hk_pos.ne' hv1.ne']
  ring

private lemma icc_one_eq_image_succ (m : ℕ) :
    Finset.Icc 1 m = (Finset.range m).image Nat.succ := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨a, _, h⟩ ↦ by omega⟩

private lemma abs_real_log_one_add_sub_sum_le (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |Real.log (1 + x) - ∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (j - 1) * x ^ j / (j : ℝ)| ≤
      2 * x ^ (m + 1) := by
  have hw_norm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have hw_lt : ‖(x : ℂ)‖ < 1 := by
    rw [hw_norm]
    linarith
  have hsum :
      ((∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (j - 1) * x ^ j / (j : ℝ) : ℝ) : ℂ) =
        Complex.logTaylor (m + 1) (x : ℂ) := by
    rw [Complex.logTaylor, Finset.sum_range_succ', pow_one, pow_zero, mul_one, Nat.cast_zero,
      div_zero, add_zero, icc_one_eq_image_succ,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Nat.succ_eq_add_one, show i + 1 + 1 = i + 2 by omega, pow_add]
  have hlog : ((Real.log (1 + x) : ℝ) : ℂ) = Complex.log (1 + (x : ℂ)) := by
    rw [Complex.ofReal_log (by linarith), Complex.ofReal_add, Complex.ofReal_one]
  have hbd := Complex.norm_log_sub_logTaylor_le m hw_lt
  rw [← hlog, ← hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hw_norm] at hbd
  have hinv : (1 - x)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc |Real.log (1 + x) - ∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (j - 1) * x ^ j / (j : ℝ)|
      ≤ x ^ (m + 1) * (1 - x)⁻¹ / ((m : ℝ) + 1) := hbd
    _ ≤ x ^ (m + 1) * 2 / 1 := by gcongr; linarith
    _ = 2 * x ^ (m + 1) := by ring

private noncomputable def blockLogLead (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (n.factorial : ℝ) * ((eulerNumber n : ℝ) / 2)

private lemma sum_eulerianT_top_slot_diff (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (eulerianT n j : ℝ) * (uSlot j ^ (n + 1) - vSlot n j ^ (n + 1)) =
      ((n + 1).factorial : ℝ) * ((eulerNumber n : ℝ) / 2) := by
  have hdef := eulerianT_top_power_defect_real n
  have h4 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  rw [← mul_right_inj' h4, Finset.mul_sum]
  calc ∑ j ∈ Finset.range (n + 1),
        (4 : ℝ) ^ (n + 1) * ((eulerianT n j : ℝ) * (uSlot j ^ (n + 1) - vSlot n j ^ (n + 1)))
      = ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℝ) *
          ((4 * (j : ℝ) + 3) ^ (n + 1) - (4 * ((n - j : ℕ) : ℝ) + 1) ^ (n + 1)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [uSlot_apply, vSlot_eq_of_le hjn, div_pow, div_pow, ← sub_div]
        field_simp [h4]
    _ = (4 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) * ((eulerNumber n : ℝ) / 2) := hdef
    _ = (4 : ℝ) ^ (n + 1) * (((n + 1).factorial : ℝ) * ((eulerNumber n : ℝ) / 2)) := by ring

private lemma abs_blockLog_sub_lead_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 * (n + 1) ≤ k →
      |blockLog n k - blockLogLead n / (k : ℝ) ^ (n + 1)| ≤ C / (k : ℝ) ^ (n + 2) := by
  let C : ℝ := 4 * ((n : ℝ) + 1) ^ (n + 2) * ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℝ)
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (by omega) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let Tpoly (x : ℝ) : ℝ := ∑ m ∈ Finset.Icc 1 (n + 1), (-1 : ℝ) ^ (m - 1) * x ^ m / (m : ℝ)
  have hpoly_sum :
      ∑ j ∈ Finset.range (n + 1),
          (eulerianT n j : ℝ) * (Tpoly (uSlot j / (k : ℝ)) - Tpoly (vSlot n j / (k : ℝ))) =
        blockLogLead n / (k : ℝ) ^ (n + 1) := by
    have hterm (j : ℕ) :
        (eulerianT n j : ℝ) * (Tpoly (uSlot j / (k : ℝ)) - Tpoly (vSlot n j / (k : ℝ))) =
          ∑ m ∈ Finset.Icc 1 (n + 1), ((-1 : ℝ) ^ (m - 1) / ((m : ℝ) * (k : ℝ) ^ m)) *
            ((eulerianT n j : ℝ) * (uSlot j ^ m - vSlot n j ^ m)) := by
      dsimp only [Tpoly]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [div_pow, div_pow]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hpull (m : ℕ) :
        ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ (m - 1) / ((m : ℝ) * (k : ℝ) ^ m)) *
            ((eulerianT n j : ℝ) * (uSlot j ^ m - vSlot n j ^ m)) =
          ((-1 : ℝ) ^ (m - 1) / ((m : ℝ) * (k : ℝ) ^ m)) *
            ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℝ) * (uSlot j ^ m - vSlot n j ^ m) := by
      rw [← Finset.mul_sum]
    simp_rw [hpull, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hlow :
        ∑ m ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (m - 1) / ((m : ℝ) * (k : ℝ) ^ m)) *
            ∑ j ∈ Finset.range (n + 1), (eulerianT n j : ℝ) * (uSlot j ^ m - vSlot n j ^ m) =
          0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmom := eulerianT_moment_eq_zero (n := n) (m := m) (Finset.mem_Icc.mp hm).2
      have hneg : ∑ j ∈ Finset.range (n + 1),
          (eulerianT n j : ℝ) * (uSlot j ^ m - vSlot n j ^ m) = 0 := by
        rw [show ∑ j ∈ Finset.range (n + 1),
            (eulerianT n j : ℝ) * (uSlot j ^ m - vSlot n j ^ m) =
          -(∑ j ∈ Finset.range (n + 1),
            (eulerianT n j : ℝ) * (vSlot n j ^ m - uSlot j ^ m)) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
          hmom, neg_zero]
      rw [hneg, mul_zero]
    rw [hlow, zero_add, Nat.add_sub_cancel, sum_eulerianT_top_slot_diff n, Nat.factorial_succ]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [blockLogLead]
    push_cast
    field_simp [hn1, hk_pos.ne']
  rw [blockLog_eq_sum_one_add n hk1, ← hpoly_sum, ← Finset.sum_sub_distrib]
  have herr_j : ∀ j ∈ Finset.range (n + 1),
      |(eulerianT n j : ℝ) *
          (Real.log (1 + uSlot j / (k : ℝ)) - Real.log (1 + vSlot n j / (k : ℝ))) -
        (eulerianT n j : ℝ) * (Tpoly (uSlot j / (k : ℝ)) - Tpoly (vSlot n j / (k : ℝ)))| ≤
        (eulerianT n j : ℝ) * (4 * ((n : ℝ) + 1) ^ (n + 2) / (k : ℝ) ^ (n + 2)) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hu0 : 0 ≤ uSlot j / (k : ℝ) := div_nonneg (uSlot_pos j).le hk_pos.le
    have hv0 : 0 ≤ vSlot n j / (k : ℝ) := div_nonneg (vSlot_pos hjn).le hk_pos.le
    have hu_le : uSlot j ≤ (n : ℝ) + 1 := by
      rw [uSlot_apply]
      have hjnR : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hjn
      linarith
    have hv_le : vSlot n j ≤ (n : ℝ) + 1 := by
      rw [vSlot_eq_of_le hjn]
      have hle : ((n - j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n j)
      linarith
    have hk_ge : 2 * ((n : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk
    have hu_half : uSlot j / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hk_pos]
      linarith
    have hv_half : vSlot n j / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hk_pos]
      linarith
    have hbu : |Real.log (1 + uSlot j / (k : ℝ)) - Tpoly (uSlot j / (k : ℝ))| ≤
        2 * (uSlot j / (k : ℝ)) ^ (n + 2) :=
      abs_real_log_one_add_sub_sum_le (n + 1) hu0 hu_half
    have hbv : |Real.log (1 + vSlot n j / (k : ℝ)) - Tpoly (vSlot n j / (k : ℝ))| ≤
        2 * (vSlot n j / (k : ℝ)) ^ (n + 2) :=
      abs_real_log_one_add_sub_sum_le (n + 1) hv0 hv_half
    have hu_pow : (uSlot j / (k : ℝ)) ^ (n + 2) ≤
        ((n : ℝ) + 1) ^ (n + 2) / (k : ℝ) ^ (n + 2) := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (uSlot_pos j).le hu_le _) (by positivity)
    have hv_pow : (vSlot n j / (k : ℝ)) ^ (n + 2) ≤
        ((n : ℝ) + 1) ^ (n + 2) / (k : ℝ) ^ (n + 2) := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (vSlot_pos hjn).le hv_le _) (by positivity)
    have htri :
        |(Real.log (1 + uSlot j / (k : ℝ)) - Real.log (1 + vSlot n j / (k : ℝ))) -
            (Tpoly (uSlot j / (k : ℝ)) - Tpoly (vSlot n j / (k : ℝ)))| ≤
          4 * ((n : ℝ) + 1) ^ (n + 2) / (k : ℝ) ^ (n + 2) := by
      rw [show (Real.log (1 + uSlot j / (k : ℝ)) - Real.log (1 + vSlot n j / (k : ℝ))) -
          (Tpoly (uSlot j / (k : ℝ)) - Tpoly (vSlot n j / (k : ℝ))) =
          (Real.log (1 + uSlot j / (k : ℝ)) - Tpoly (uSlot j / (k : ℝ))) -
            (Real.log (1 + vSlot n j / (k : ℝ)) - Tpoly (vSlot n j / (k : ℝ))) by ring]
      calc |(Real.log (1 + uSlot j / (k : ℝ)) - Tpoly (uSlot j / (k : ℝ))) -
              (Real.log (1 + vSlot n j / (k : ℝ)) - Tpoly (vSlot n j / (k : ℝ)))|
          ≤ |Real.log (1 + uSlot j / (k : ℝ)) - Tpoly (uSlot j / (k : ℝ))| +
              |Real.log (1 + vSlot n j / (k : ℝ)) - Tpoly (vSlot n j / (k : ℝ))| := abs_sub _ _
        _ ≤ 2 * (uSlot j / (k : ℝ)) ^ (n + 2) + 2 * (vSlot n j / (k : ℝ)) ^ (n + 2) :=
            add_le_add hbu hbv
        _ ≤ 2 * (((n : ℝ) + 1) ^ (n + 2) / (k : ℝ) ^ (n + 2)) +
              2 * (((n : ℝ) + 1) ^ (n + 2) / (k : ℝ) ^ (n + 2)) := by gcongr
        _ = 4 * ((n : ℝ) + 1) ^ (n + 2) / (k : ℝ) ^ (n + 2) := by ring
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum herr_j).trans_eq ?_)
  rw [← Finset.sum_mul]
  dsimp only [C]
  ring

private lemma blockLogLead_of_odd {n : ℕ} (hn : Odd n) : blockLogLead n = 0 := by
  have hodd := eulerianT_top_power_odd hn
  have hdef := eulerianT_top_power_defect_real n
  have h0 :
      ∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℝ) *
          ((4 * (k : ℝ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1)) = 0 := by
    rw [show ∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℝ) *
          ((4 * (k : ℝ) + 3) ^ (n + 1) - (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1)) =
        (∑ k ∈ Finset.range (n + 1), (4 * (k : ℝ) + 3) ^ (n + 1) * (eulerianT n k : ℝ)) -
          ∑ k ∈ Finset.range (n + 1),
            (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1) * (eulerianT n k : ℝ) by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring, hodd, sub_self]
  rw [h0] at hdef
  have heu : (eulerNumber n : ℝ) = 0 := by
    have hne : (4 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    rcases mul_eq_zero.mp hdef.symm with h4fac | heu2
    · exact absurd h4fac hne
    · linarith
  dsimp only [blockLogLead]
  rw [heu, zero_div, mul_zero]

private lemma blockLogLead_ne_zero_of_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    blockLogLead n ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * (m + 1) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k - 1, by omega⟩
  have heu : (eulerNumber (2 * (m + 1)) : ℝ) ≠ 0 := by
    exact_mod_cast eulerNumber_two_mul_ne_zero (m + 1)
  dsimp only [blockLogLead]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (div_ne_zero heu two_ne_zero)

private lemma summable_choose_mul_blockLog_sub_lead (n : ℕ) :
    Summable (fun k : ℕ ↦ (Nat.choose (n + k) n : ℝ) * blockLog n k -
      if 2 * (n + 1) ≤ k then
        (Nat.choose (n + k) n : ℝ) * (blockLogLead n / (k : ℝ) ^ (n + 1)) else 0) := by
  obtain ⟨C, hC, hbd⟩ := abs_blockLog_sub_lead_le n
  have hbase : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ n * C) / (k : ℝ) ^ 2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left ((2 : ℝ) ^ n * C)
  refine hbase.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (2 * (n + 1))] with k hk
  have hk1 : 1 ≤ k := le_trans (by omega) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), ← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hch : (Nat.choose (n + k) n : ℝ) ≤ (2 : ℝ) ^ n * (k : ℝ) ^ n := by
    have h1 : (Nat.choose (n + k) n : ℝ) ≤ ((k : ℝ) + 1) ^ n := by
      exact_mod_cast choose_add_le_pow n k
    have h2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    exact h1.trans ((pow_le_pow_left₀ (by positivity) h2 n).trans_eq (mul_pow _ _ _))
  calc (Nat.choose (n + k) n : ℝ) * |blockLog n k - blockLogLead n / (k : ℝ) ^ (n + 1)|
      ≤ ((2 : ℝ) ^ n * (k : ℝ) ^ n) * (C / (k : ℝ) ^ (n + 2)) :=
        mul_le_mul hch (hbd k hk) (abs_nonneg _) (by positivity)
    _ = ((2 : ℝ) ^ n * C) / (k : ℝ) ^ 2 := by
        rw [pow_add]
        field_simp [hk_pos.ne']

private lemma eulerianProd_slots_eq (n : ℕ) :
    let s : Finset (ℕ ⊕ ℕ) := (Finset.range (n + 1)).disjSum (Finset.range (n + 1))
    let w : ℕ ⊕ ℕ → ℤ := Sum.elim (fun j ↦ (eulerianT n j : ℤ)) (fun j ↦ -(eulerianT n j : ℤ))
    let c : ℕ ⊕ ℕ → ℝ := Sum.elim uSlot (vSlot n)
    (∀ l ∈ s, ∀ m : ℕ, c l ≠ -(m : ℝ)) ∧ (∑ l ∈ s, w l = 0) ∧
      (∀ k : ℕ, (∏ l ∈ s, ((k : ℝ) + c l) ^ w l) ^ Nat.choose (n + k) n =
        blockRatio n k ^ Nat.choose (n + k) n) ∧
      (∏ l ∈ s, Real.multGamma (n + 1) (c l) ^ (-w l) =
        ∏ k ∈ Finset.range (n + 1),
          (Real.multGamma (n + 1) (vSlot n k) / Real.multGamma (n + 1) (uSlot k)) ^
            eulerianT n k) := by
  intro s w c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl m hm
    rcases Finset.mem_disjSum.mp hl with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
    · dsimp only [c, Sum.elim_inl] at hm
      linarith [uSlot_pos j, Nat.cast_nonneg (α := ℝ) m]
    · have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [c, Sum.elim_inr] at hm
      linarith [vSlot_pos hjn, Nat.cast_nonneg (α := ℝ) m]
  · simp [s, w, Finset.sum_disjSum]
  · intro k
    congr 1
    rw [blockRatio_eq_prod_slots]
    simp only [s, w, c, Finset.prod_disjSum, Sum.elim_inl, Sum.elim_inr, zpow_neg,
      zpow_natCast, Finset.prod_inv_distrib, ← div_eq_mul_inv, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [div_pow]
  · simp only [s, w, c, Finset.prod_disjSum, Sum.elim_inl, Sum.elim_inr, neg_neg]
    simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib]
    rw [mul_comm, ← div_eq_mul_inv, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [div_pow]

/-! ### Finite gamma template main theorem (`thm:main-finite`) -/

/-- **Finite gamma template theorem** (`thm:main-finite`): for every $n \in \mathbb{N}$ (in
particular every $n \ge 1$), the finite template $\mathcal{S}_n$ agrees with the Duke side
$\mathcal{D}_n$ and equals $\mathrm{Re}\,\beta'(-n) + (\log 4)\,\mathrm{Re}\,\beta(-n)$. -/
theorem main_finite_template (n : ℕ) :
    finiteTemplate n = dukeSide n ∧
      dukeSide n =
        (deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n)).re +
          Real.log 4 *
            (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n)).re :=
  ⟨finiteTemplate_eq_dukeSide n, (dukeSide_eq_beta_deriv_add n).symm⟩

/-- Direct evaluation of the finite gamma template in terms of the Dirichlet beta function:
$\mathcal{S}_n = \mathrm{Re}\,\beta'(-n) + (\log 4)\,\mathrm{Re}\,\beta(-n)$ for all $n$. -/
theorem main_finite_template_eq (n : ℕ) :
    finiteTemplate n =
      (deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n)).re +
        Real.log 4 *
          (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n)).re := by
  rw [finiteTemplate_eq_dukeSide, ← dukeSide_eq_beta_deriv_add]

/-- Complex-valued identification of the finite gamma template for all $n \in \mathbb{N}$:
$\mathcal{S}_n = \beta'(-n) + (\log 4)\,\beta(-n)$. -/
theorem main_finite_template_complex (n : ℕ) :
    (finiteTemplate n : ℂ) =
      deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n) +
        Complex.log 4 *
          DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n) := by
  rw [finiteTemplate_eq_dukeSide, dukeSide_eq_beta_deriv_add_complex]

/-! ### Odd-$n$ convergence (`lem:Pn-converge`) and even-$n$ divergence (`rem:even-diverge`) -/

/-- **Absolute convergence of the odd-$n$ log series** (`lem:Pn-converge`): when $n$ is odd,
the binomial-weighted block-logarithm series converges absolutely. -/
theorem eulerianProd_summable_abs_log_of_odd {n : ℕ} (hn : Odd n) :
    Summable (fun k : ℕ ↦ ‖(Nat.choose (n + k) n : ℝ) * blockLog n k‖) := by
  have hs := summable_choose_mul_blockLog_sub_lead n
  simp_rw [blockLogLead_of_odd hn, zero_div, mul_zero, ite_self, sub_zero] at hs
  exact hs.norm

/-- Summability of the odd-$n$ binomial-weighted block-logarithm series. -/
theorem eulerianProd_summable_log_of_odd {n : ℕ} (hn : Odd n) :
    Summable (fun k : ℕ ↦ (Nat.choose (n + k) n : ℝ) * blockLog n k) :=
  (eulerianProd_summable_abs_log_of_odd hn).of_norm

private lemma hasProd_eulerianProd_exp_of_odd {n : ℕ} (hn : Odd n) :
    HasProd (fun k : ℕ ↦ blockRatio n k ^ Nat.choose (n + k) n)
      (Real.exp (∑' k : ℕ, (Nat.choose (n + k) n : ℝ) * blockLog n k)) := by
  have hlog_eq (k : ℕ) :
      Real.log (blockRatio n k ^ Nat.choose (n + k) n) =
        (Nat.choose (n + k) n : ℝ) * blockLog n k := by
    rw [Real.log_pow, blockLog_apply]
  have hs : Summable (fun k : ℕ ↦ Real.log (blockRatio n k ^ Nat.choose (n + k) n)) := by
    simp_rw [hlog_eq]
    exact eulerianProd_summable_log_of_odd hn
  have hprod := Real.hasProd_of_hasSum_log (fun k ↦ pow_pos (blockRatio_pos n k) _) hs.hasSum
  simpa only [hlog_eq] using hprod

/-- Multipliability of the Wallis--Eulerian product $P_n$ when $n$ is odd (`lem:Pn-converge`). -/
theorem eulerianProd_multipliable_of_odd {n : ℕ} (hn : Odd n) :
    Multipliable (fun k : ℕ ↦ blockRatio n k ^ Nat.choose (n + k) n) :=
  ⟨_, hasProd_eulerianProd_exp_of_odd hn⟩

/-- Convergence of the Wallis--Eulerian product to `eulerianProd n` when $n$ is odd
(`lem:Pn-converge`). -/
theorem eulerianProd_hasProd_of_odd {n : ℕ} (hn : Odd n) :
    HasProd (fun k : ℕ ↦ blockRatio n k ^ Nat.choose (n + k) n) (eulerianProd n) := by
  rw [eulerianProd_apply]
  exact (eulerianProd_multipliable_of_odd hn).hasProd

/-- Strict positivity $0 < P_n$ for odd $n$ (`lem:Pn-converge`). -/
theorem eulerianProd_pos_of_odd {n : ℕ} (hn : Odd n) : 0 < eulerianProd n := by
  have heq : eulerianProd n =
      Real.exp (∑' k : ℕ, (Nat.choose (n + k) n : ℝ) * blockLog n k) := by
    rw [eulerianProd_apply, (hasProd_eulerianProd_exp_of_odd hn).tprod_eq]
  rw [heq]
  exact Real.exp_pos _

/-- `HasSum` identification of $\log P_n$ with the binomial-weighted block-logarithm series when
$n$ is odd (`lem:Pn-converge`). -/
theorem eulerianProd_hasSum_log_of_odd {n : ℕ} (hn : Odd n) :
    HasSum (fun k : ℕ ↦ (Nat.choose (n + k) n : ℝ) * blockLog n k)
      (Real.log (eulerianProd n)) := by
  have heq : eulerianProd n =
      Real.exp (∑' k : ℕ, (Nat.choose (n + k) n : ℝ) * blockLog n k) := by
    rw [eulerianProd_apply, (hasProd_eulerianProd_exp_of_odd hn).tprod_eq]
  rw [heq, Real.log_exp]
  exact (eulerianProd_summable_log_of_odd hn).hasSum

/-- Equality $\log P_n = \sum_{k=0}^{\infty} \binom{n + k}{n} U_n(k)$ when $n$ is odd
(`lem:Pn-converge`). -/
theorem eulerianProd_log_eq_tsum_of_odd {n : ℕ} (hn : Odd n) :
    Real.log (eulerianProd n) =
      ∑' k : ℕ, (Nat.choose (n + k) n : ℝ) * blockLog n k :=
  (eulerianProd_hasSum_log_of_odd hn).tsum_eq.symm

private lemma not_summable_lead_div_of_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    ¬ Summable (fun k : ℕ ↦
      (if 2 * (n + 1) ≤ k then
        (Nat.choose (n + k) n : ℝ) * (blockLogLead n / (k : ℝ) ^ (n + 1)) else 0) /
        blockLogLead n) := by
  intro hs
  have hlead := blockLogLead_ne_zero_of_even hn hn2
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hs_shift :
      Summable (fun k : ℕ ↦
        (if 2 * (n + 1) ≤ k + 2 * (n + 1) then
          (Nat.choose (n + (k + 2 * (n + 1))) n : ℝ) *
            (blockLogLead n / ((k + 2 * (n + 1) : ℕ) : ℝ) ^ (n + 1))
        else 0) / blockLogLead n) :=
    (summable_nat_add_iff (2 * (n + 1))).mpr hs
  have hinv_shift :
      Summable (fun k : ℕ ↦ 1 / ((n.factorial : ℝ) * ((k + 2 * (n + 1) : ℕ) : ℝ))) := by
    refine hs_shift.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hk1 : 1 ≤ k + 2 * (n + 1) := by omega
    have hk_pos : (0 : ℝ) < ((k + 2 * (n + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left _ k) h), mul_div_assoc,
      div_div_cancel_left₀ hlead, ← div_eq_mul_inv]
    have hlow := pow_le_factorial_mul_choose n (k + 2 * (n + 1))
    rw [show 1 / ((n.factorial : ℝ) * ((k + 2 * (n + 1) : ℕ) : ℝ)) =
        ((k + 2 * (n + 1) : ℕ) : ℝ) ^ n /
          ((n.factorial : ℝ) * ((k + 2 * (n + 1) : ℕ) : ℝ) ^ (n + 1)) by
      rw [pow_succ]; field_simp [hfac_ne, hk_pos.ne']]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((k + 2 * (n + 1) : ℕ) : ℝ) ^ n * ((k + 2 * (n + 1) : ℕ) : ℝ) ^ (n + 1)
        ≤ ((n.factorial : ℝ) * (Nat.choose (n + (k + 2 * (n + 1))) n : ℝ)) *
            ((k + 2 * (n + 1) : ℕ) : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hlow (by positivity)
      _ = (Nat.choose (n + (k + 2 * (n + 1))) n : ℝ) *
            ((n.factorial : ℝ) * ((k + 2 * (n + 1) : ℕ) : ℝ) ^ (n + 1)) := by ring
  have hinv_full : Summable (fun k : ℕ ↦ 1 / ((n.factorial : ℝ) * (k : ℝ))) :=
    (summable_nat_add_iff (2 * (n + 1))).mp hinv_shift
  have hharm : Summable (fun k : ℕ ↦ 1 / (k : ℝ)) := by
    refine (hinv_full.mul_left (n.factorial : ℝ)).congr fun k ↦ ?_
    rw [mul_one_div, ← div_div, div_self hfac_ne]
  exact (by decide : ¬ (1 < 1))
    ((Real.summable_one_div_nat_pow (p := 1)).mp (by simpa only [pow_one] using hharm))

/-- **Divergence of the log series for even $n \ge 2$** (`rem:even-diverge`): when $n \ge 2$ is
even, the binomial-weighted block-logarithm series is not summable. -/
theorem eulerianProd_log_series_diverges_of_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    ¬ Summable (fun k : ℕ ↦ (Nat.choose (n + k) n : ℝ) * blockLog n k) := by
  intro hsum
  have hdiff := hsum.sub (summable_choose_mul_blockLog_sub_lead n)
  have hmain : Summable (fun k : ℕ ↦
      if 2 * (n + 1) ≤ k then
        (Nat.choose (n + k) n : ℝ) * (blockLogLead n / (k : ℝ) ^ (n + 1)) else 0) := by
    simpa only [sub_sub_cancel] using hdiff
  exact not_summable_lead_div_of_even hn hn2 (hmain.div_const (blockLogLead n))

/-- **Classical product divergence for even $n \ge 2$** (`rem:even-diverge`): when $n \ge 2$ is
even, the Wallis--Eulerian product does not converge to any nonzero real limit. -/
theorem eulerianProd_not_hasProd_ne_zero_of_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    ¬ ∃ L : ℝ, L ≠ 0 ∧ HasProd (fun k : ℕ ↦ blockRatio n k ^ Nat.choose (n + k) n) L := by
  rintro ⟨L, hL_ne, hprod⟩
  have hlog_lim :
      Tendsto (fun K : ℕ ↦
          ∑ k ∈ Finset.range K, (Nat.choose (n + k) n : ℝ) * blockLog n k)
        atTop (𝓝 (Real.log L)) := by
    have hcont := (Real.continuousAt_log hL_ne).tendsto.comp hprod.tendsto_prod_nat
    refine hcont.congr fun K ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.log_prod fun k _ ↦ (pow_pos (blockRatio_pos n k) _).ne']
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.log_pow, blockLog_apply]
  let mainTerm : ℕ → ℝ := fun k ↦
    if 2 * (n + 1) ≤ k then
      (Nat.choose (n + k) n : ℝ) * (blockLogLead n / (k : ℝ) ^ (n + 1)) else 0
  let errTerm : ℕ → ℝ := fun k ↦
    (Nat.choose (n + k) n : ℝ) * blockLog n k - mainTerm k
  have herr : Summable errTerm := summable_choose_mul_blockLog_sub_lead n
  have hmain_lim :
      Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, mainTerm k / blockLogLead n)
        atTop (𝓝 ((Real.log L - ∑' k : ℕ, errTerm k) / blockLogLead n)) := by
    have hsub := hlog_lim.sub herr.hasSum.tendsto_sum_nat
    refine (hsub.div_const (blockLogLead n)).congr fun K ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [errTerm]
    ring
  have hmain_nonneg : ∀ k : ℕ, 0 ≤ mainTerm k / blockLogLead n := by
    intro k
    dsimp only [mainTerm]
    split_ifs with h
    · rw [mul_div_assoc, div_div_cancel_left₀ (blockLogLead_ne_zero_of_even hn hn2)]
      positivity
    · rw [zero_div]
  have hhas :
      HasSum (fun k : ℕ ↦ mainTerm k / blockLogLead n)
        ((Real.log L - ∑' k : ℕ, errTerm k) / blockLogLead n) :=
    (hasSum_iff_tendsto_nat_of_nonneg hmain_nonneg _).mpr hmain_lim
  exact not_summable_lead_div_of_even hn hn2 ⟨_, hhas⟩

/-! ### Type-$N$ evaluation (`prop:typeN-odd`) and gamma normal form (`prop:Ln-odd`) -/

/-- **Odd-$n$ Type-$N$ product evaluation** (`prop:typeN-odd`): when $n$ is odd, the
Wallis--Eulerian product converges to the finite multiple-gamma ratio
$\prod_{k=0}^n (\Gamma_{n+1}(v_k)/\Gamma_{n+1}(u_k))^{T(n, k)}$. -/
theorem typeN_product_odd {n : ℕ} (hn : Odd n) :
    HasProd (fun k : ℕ ↦ blockRatio n k ^ Nat.choose (n + k) n)
      (∏ k ∈ Finset.range (n + 1),
        (Real.multGamma (n + 1) (vSlot n k) / Real.multGamma (n + 1) (uSlot k)) ^
          eulerianT n k) := by
  let s : Finset (ℕ ⊕ ℕ) := (Finset.range (n + 1)).disjSum (Finset.range (n + 1))
  let w : ℕ ⊕ ℕ → ℤ := Sum.elim (fun j ↦ (eulerianT n j : ℤ)) (fun j ↦ -(eulerianT n j : ℤ))
  let c : ℕ ⊕ ℕ → ℝ := Sum.elim uSlot (vSlot n)
  obtain ⟨hc, hw0, hlhs, hrhs⟩ := eulerianProd_slots_eq n
  have hsum : ∀ j ∈ Finset.Icc 1 (n + 1), ∑ l ∈ s, (w l : ℝ) * c l ^ j = 0 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn1⟩
    simp only [s, w, c, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Int.cast_natCast,
      Int.cast_neg, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rcases lt_or_eq_of_le hjn1 with hjn | rfl
    · have hmom := eulerianT_moment_eq_zero (n := n) (m := j) (Nat.lt_succ_iff.mp hjn)
      rw [← neg_eq_zero]
      rw [show -(∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℝ) * uSlot k ^ j -
          ∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℝ) * vSlot n k ^ j) =
        ∑ k ∈ Finset.range (n + 1), (eulerianT n k : ℝ) * (vSlot n k ^ j - uSlot k ^ j) by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring]
      exact hmom
    · have h4 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have htop := eulerianT_top_power_odd hn
      rw [← mul_eq_zero_iff_left h4, mul_sub, Finset.mul_sum, Finset.mul_sum]
      rw [show (∑ k ∈ Finset.range (n + 1), (4 : ℝ) ^ (n + 1) *
            ((eulerianT n k : ℝ) * uSlot k ^ (n + 1))) -
          ∑ k ∈ Finset.range (n + 1), (4 : ℝ) ^ (n + 1) *
            ((eulerianT n k : ℝ) * vSlot n k ^ (n + 1)) =
        (∑ k ∈ Finset.range (n + 1), (4 * (k : ℝ) + 3) ^ (n + 1) * (eulerianT n k : ℝ)) -
          ∑ k ∈ Finset.range (n + 1),
            (4 * ((n - k : ℕ) : ℝ) + 1) ^ (n + 1) * (eulerianT n k : ℝ) by
        congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
        · rw [uSlot_apply, div_pow]; field_simp [h4]
        · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [vSlot_eq_of_le hkn, div_pow]; field_simp [h4], htop, sub_self]
  have hN := typeN_product_shifted_weighted_real (n := n) hc hw0 hsum
  simpa only [hlhs, hrhs] using hN

/-- Direct `eulerianProd` equality for odd $n$ (`prop:typeN-odd`). -/
theorem eulerianProd_eq_multGamma_prod_of_odd {n : ℕ} (hn : Odd n) :
    eulerianProd n =
      ∏ k ∈ Finset.range (n + 1),
        (Real.multGamma (n + 1) (vSlot n k) / Real.multGamma (n + 1) (uSlot k)) ^
          eulerianT n k := by
  rw [eulerianProd_apply]
  exact (typeN_product_odd hn).tprod_eq

/-- **Odd-$n$ gamma normal form** (`prop:Ln-odd`): for every odd $n$,
$\log P_n = \mathcal{S}_n$. -/
theorem log_eulerianProd_eq_finiteTemplate_of_odd {n : ℕ} (hn : Odd n) :
    Real.log (eulerianProd n) = finiteTemplate n := by
  rw [eulerianProd_eq_multGamma_prod_of_odd hn, finiteTemplate_apply, Real.log_prod]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hu : Real.multGamma (n + 1) (uSlot k) ≠ 0 :=
      (Real.multGamma_pos (uSlot_pos k)).ne'
    have hv : Real.multGamma (n + 1) (vSlot n k) ≠ 0 :=
      (Real.multGamma_pos (vSlot_pos hkn)).ne'
    rw [Real.log_pow, Real.log_div hv hu]
  · intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (pow_pos (div_pos (Real.multGamma_pos (vSlot_pos hkn))
      (Real.multGamma_pos (uSlot_pos k))) _).ne'

/-! ### Odd-$n$ main theorem (`thm:main-odd`) and $n = 1$ Catalan specialization -/

/-- Direct equality $e^{\mathrm{Re}\,\beta'(-n)} = P_n$ for every odd $n$ (`thm:main-odd`). -/
theorem main_odd_product_eq {n : ℕ} (hn : Odd n) :
    Real.exp
        (deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n)).re =
      eulerianProd n := by
  have hbeta :
      (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n)).re = 0 := by
    rw [beta_neg_nat, ite_eq_left_iff.mpr (fun h ↦ absurd hn h), Complex.zero_re]
  have hS :
      (deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n)).re =
        Real.log (eulerianProd n) := by
    have hm := main_finite_template_eq n
    rw [hbeta, mul_zero, add_zero, ← log_eulerianProd_eq_finiteTemplate_of_odd hn] at hm
    exact hm.symm
  rw [hS, Real.exp_log (eulerianProd_pos_of_odd hn)]

/-- **Odd-$n$ product theorem** (`thm:main-odd`): for every odd $n$, the Wallis--Eulerian product
is multipliable and converges to $e^{\mathrm{Re}\,\beta'(-n)} = P_n$. -/
theorem main_odd_product {n : ℕ} (hn : Odd n) :
    Multipliable (fun k : ℕ ↦ blockRatio n k ^ Nat.choose (n + k) n) ∧
      HasProd (fun k : ℕ ↦ blockRatio n k ^ Nat.choose (n + k) n)
        (Real.exp
          (deriv (DirichletCharacter.LFunction
            (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n)).re) ∧
      Real.exp
          (deriv (DirichletCharacter.LFunction
            (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n)).re =
        eulerianProd n := by
  refine ⟨eulerianProd_multipliable_of_odd hn, ?_, main_odd_product_eq hn⟩
  rw [main_odd_product_eq hn]
  exact eulerianProd_hasProd_of_odd hn

/-- Complex-valued odd-$n$ product theorem (`thm:main-odd`):
$(P_n : \mathbb{C}) = e^{\beta'(-n)}$ for every odd $n$. -/
theorem main_odd_product_complex {n : ℕ} (hn : Odd n) :
    (eulerianProd n : ℂ) =
      Complex.exp
        (deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n)) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hq : MulChar.IsQuadratic χ := ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)
  have him :
      (deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n)).im =
        0 := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_natCast] using
      DirichletCharacter.deriv_LFunction_im_eq_zero_of_isQuadratic hq (-(n : ℝ))
  have hC :
      deriv (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n) =
        (((deriv (DirichletCharacter.LFunction
          (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-n)).re : ℝ) : ℂ) :=
    Complex.ext rfl him
  rw [hC, ← Complex.ofReal_exp, main_odd_product_eq hn]

/-- Specialization of `main_odd_product` at $n = 1$ (Remark `rem:catalan-beta`): `eulerianProd 1`
coincides factorwise with `exponential_catalan_product_tprod` and evaluates to
$\exp(2K/\pi)$. -/
theorem main_odd_one_eq_exponential_catalan :
    eulerianProd 1 =
        ∏' k : ℕ,
          (((4 * (k + 1 : ℝ) - 1) ^ 3 * (4 * (k + 1 : ℝ) + 3)) /
            ((4 * (k + 1 : ℝ) - 3) * (4 * (k + 1 : ℝ) + 1) ^ 3)) ^ (k + 1) ∧
      eulerianProd 1 = Real.exp (2 * (TauCeti.Polylog.polylog 2 Complex.I).im / Real.pi) := by
  have hterm :
      (fun k : ℕ ↦ blockRatio 1 k ^ Nat.choose (1 + k) 1) =
        fun k : ℕ ↦
          (((4 * (k + 1 : ℝ) - 1) ^ 3 * (4 * (k + 1 : ℝ) + 3)) /
            ((4 * (k + 1 : ℝ) - 3) * (4 * (k + 1 : ℝ) + 1) ^ 3)) ^ (k + 1) := by
    ext k
    have hch : Nat.choose (1 + k) 1 = k + 1 := by rw [add_comm, Nat.choose_one_right]
    have hT0 : eulerianT 1 0 = 3 := by rw [eulerianT_succ_zero, eulerianT_zero_zero, mul_one]
    have hT1 : eulerianT 1 1 = 1 := eulerianT_self 1
    have h1 : 4 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h5 : 4 * (k : ℝ) + 5 ≠ 0 := by positivity
    rw [hch, blockRatio_apply, Finset.prod_range_succ, Finset.prod_range_one, hT0, hT1]
    congr 1
    push_cast
    rw [show 4 * ((k : ℝ) + 1) - 3 = 4 * (k : ℝ) + 1 by ring,
      show 4 * ((k : ℝ) + 1) + 1 = 4 * (k : ℝ) + 5 by ring]
    field_simp [h1, h5]
    ring
  have heq :
      eulerianProd 1 =
        ∏' k : ℕ,
          (((4 * (k + 1 : ℝ) - 1) ^ 3 * (4 * (k + 1 : ℝ) + 3)) /
            ((4 * (k + 1 : ℝ) - 3) * (4 * (k + 1 : ℝ) + 1) ^ 3)) ^ (k + 1) := by
    rw [eulerianProd_apply, hterm]
  exact ⟨heq, heq.trans exponential_catalan_product_tprod⟩

/-- Identification of the Part I exponential Catalan product with $\exp(\mathrm{Re}\,\beta'(-1))$
(Remark `rem:catalan-beta`). -/
theorem exponential_catalan_product_eq_exp_beta_deriv :
    ∏' k : ℕ,
        (((4 * (k + 1 : ℝ) - 1) ^ 3 * (4 * (k + 1 : ℝ) + 3)) /
          ((4 * (k + 1 : ℝ) - 3) * (4 * (k + 1 : ℝ) + 1) ^ 3)) ^ (k + 1) =
      Real.exp
        (deriv (DirichletCharacter.LFunction
          (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))) (-1)).re := by
  rw [← main_odd_one_eq_exponential_catalan.1, ← main_odd_product_eq (n := 1) odd_one]
  norm_num

end Papers.arxiv_2608_29741
