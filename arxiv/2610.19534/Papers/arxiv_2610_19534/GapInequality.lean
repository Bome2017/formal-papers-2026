module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On a problem on
   partitions into distinct primes", arXiv:2610.19534, https://arxiv.org/abs/2610.19534, DOI:
   https://doi.org/10.1007/s40993-026-00795-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2610_19534.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Gap Inequality for Finite Integer Sets and Maximum-Product Prime Partitions

This module formalizes the arithmetic-geometric mean product-ratio inequality across a positive
gap between finite sets of integers and its application to uniquely identifying maximum-product
partitions into distinct primes of shifted primorial sums $\sigma_x - d$, proved under standard
Lean axioms.

## Main Results

* `Papers.arxiv_2610_19534.two_div_exp_three_gt_one_div_eleven` and
  `Papers.arxiv_2610_19534.two_div_exp_three_le_factorial_div_exp`: numerical bound
  $2 / e^3 > 1 / 11$ and sharp minimum $(\alpha - 1)! / e^\alpha \ge 2 / e^3$ for positive
  integers $\alpha$.
* `Papers.arxiv_2610_19534.setProd_div_setProd_ge_of_gap` and
  `Papers.arxiv_2610_19534.setProd_div_setProd_gt_nat`: the AM-GM gap inequality
  $v(U) / v(V) \ge (2 / e^3)(d + G) > (d + G) / 11$ for finite integer sets separated by $G > 0$
  with positive sum excess $d = s(U) - s(V) > 0$, together with a concrete non-degenerate witness.
* `Papers.arxiv_2610_19534.prime_nth_primeCounting`,
  `Papers.arxiv_2610_19534.lt_nth_primeCounting`,
  `Papers.arxiv_2610_19534.nth_primeCounting_le_of_prime_gt`, and
  `Papers.arxiv_2610_19534.eq_nth_primeCounting_iff`: characterization of
  $\mathrm{Nat.nth}\ \mathrm{Nat.Prime}\ (\mathrm{Nat.primeCounting}\ x)$ as the least prime
  strictly exceeding $x$.
* `Papers.arxiv_2610_19534.admits_and_maxProdPrimeSet_eq_primesLE_sdiff` and
  `Papers.arxiv_2610_19534.maxProdPrimeSet_primeSumLE_sub_of_isProductMinimal`: when $x > d$ is
  prime and the prime gap $y - x$ after $x$ strictly exceeds $11 M$ for the product-minimal prime
  set $A$ of sum $d$ and product $M = v(A)$, the integer $n = \sigma_x - d$ admits a
  distinct-prime partition and its unique maximum-product prime partition is
  $P_n = \mathcal{B}_x \setminus A$, verified non-vacuous on the concrete witness $d = 2$,
  $x = 1327$, $y = 1361$.

## Source Correspondence

* `PartitionPrimesV117.tex` (`arXiv:2610.19534`), Section 2
  (lines 488–582): Lemma 5 and Eqs. `\label{2lequleqx}`–
  `\label{fromratio}`.
* Section 2 (lines 584–670): Lemma 6 and Eqs. `\label{Gstrict}`–
  `\label{justifylast}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_19534

/-! ### Factorial-exponential lower bound and `2 / e^3 > 1 / 11` -/

private theorem exp_three_eq_exp_one_cubed : Real.exp 3 = Real.exp 1 ^ 3 := by
  have h3 : (3 : ℝ) = (3 : ℕ) * (1 : ℝ) := by norm_num
  rw [h3, Real.exp_nat_mul]

/-- Twice the reciprocal cube of Euler's number strictly exceeds `1 / 11`. -/
theorem two_div_exp_one_cubed_gt_one_div_eleven : (1 : ℝ) / 11 < 2 / Real.exp 1 ^ 3 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hcube_lt : Real.exp 1 ^ 3 < 22 := by
    have hpow : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hexp_lt hexp_pos.le (by decide)
    linarith [show (2.7182818286 : ℝ) ^ 3 < 22 by norm_num]
  have hcube_pos : 0 < Real.exp 1 ^ 3 := pow_pos hexp_pos 3
  rw [div_lt_div_iff₀ (by norm_num) hcube_pos]
  linarith

/-- Twice `e⁻³` strictly exceeds `1 / 11`. -/
theorem two_div_exp_three_gt_one_div_eleven : (1 : ℝ) / 11 < 2 / Real.exp 3 := by
  rw [exp_three_eq_exp_one_cubed]
  exact two_div_exp_one_cubed_gt_one_div_eleven

/-- For every positive integer `α`, `(α - 1)! / e^α` is at least `2 / e^3`, attaining equality at
`α = 3`. -/
theorem two_div_exp_three_le_factorial_div_exp {α : ℕ} (hα : 0 < α) :
    2 / Real.exp 3 ≤ ((α - 1).factorial : ℝ) / Real.exp α := by
  rcases eq_or_ne α 1 with rfl | hα1
  · simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
    rw [exp_three_eq_exp_one_cubed, div_le_div_iff₀ (pow_pos (Real.exp_pos 1) 3) (Real.exp_pos 1)]
    have hexp_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hsq : 2 < Real.exp 1 ^ 2 := by nlinarith
    have hcube : Real.exp 1 ^ 3 = Real.exp 1 ^ 2 * Real.exp 1 := by ring
    nlinarith
  · rcases eq_or_ne α 2 with rfl | hα2
    · simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, Nat.cast_ofNat]
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        have h : (2 : ℝ) = (2 : ℕ) * (1 : ℝ) := by norm_num
        rw [h, Real.exp_nat_mul]
      rw [exp_three_eq_exp_one_cubed, h2,
        div_le_div_iff₀ (pow_pos (Real.exp_pos 1) 3) (pow_pos (Real.exp_pos 1) 2)]
      have hexp_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hexp2_pos : 0 < Real.exp 1 ^ 2 := pow_pos (Real.exp_pos 1) 2
      have hcube : Real.exp 1 ^ 3 = Real.exp 1 * Real.exp 1 ^ 2 := by ring
      nlinarith
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, α = k + 3 := ⟨α - 3, by omega⟩
      induction k with
      | zero =>
        norm_num [Nat.factorial]
      | succ k ih =>
        have hkpos : 0 < k + 3 := by omega
        have ih' : 2 / Real.exp 3 ≤ ((k + 2).factorial : ℝ) / Real.exp ((k + 3 : ℕ) : ℝ) :=
          ih hkpos (by omega) (by omega)
        have hstep_fac : (k + 4 - 1).factorial = (k + 3) * (k + 2).factorial := by
          change (k + 3).factorial = (k + 3) * (k + 2).factorial
          exact Nat.factorial_succ (k + 2)
        have hstep_exp :
            Real.exp ((k + 4 : ℕ) : ℝ) = Real.exp 1 * Real.exp ((k + 3 : ℕ) : ℝ) := by
          have hcast : ((k + 4 : ℕ) : ℝ) = 1 + ((k + 3 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast, Real.exp_add]
        rw [hstep_fac, hstep_exp, Nat.cast_mul, mul_div_mul_comm]
        have hratio : 1 ≤ ((k + 3 : ℕ) : ℝ) / Real.exp 1 := by
          rw [one_le_div (Real.exp_pos 1)]
          have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 k
          linarith
        have hrhs_nonneg : 0 ≤ ((k + 2).factorial : ℝ) / Real.exp ((k + 3 : ℕ) : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
        calc
          2 / Real.exp 3 ≤ 1 * (((k + 2).factorial : ℝ) / Real.exp ((k + 3 : ℕ) : ℝ)) := by
            simpa using ih'
          _ ≤ (((k + 3 : ℕ) : ℝ) / Real.exp 1) *
                (((k + 2).factorial : ℝ) / Real.exp ((k + 3 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio hrhs_nonneg

/-! ### AM-GM gap inequality for finite sets of integers -/

private theorem add_two_le_of_strictMono {m : ℕ} (f : Fin m ↪o ℤ) (hf0 : ∀ i : Fin m, 2 ≤ f i) :
    ∀ i : Fin m, (i.1 + 2 : ℤ) ≤ f i := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    simpa using hf0 ⟨0, hk⟩
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hprev : (k + 2 : ℤ) ≤ f ⟨k, hk'⟩ := ih hk'
    have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := f.strictMono (Nat.lt_succ_self k)
    simp only [Nat.cast_add, Nat.cast_one]
    omega

private theorem prod_index_add_two_eq_factorial (m : ℕ) :
    (∏ j : Fin m, ((j.1 : ℤ) + 2)) = ((m + 1).factorial : ℤ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ (m + 1)]
    push_cast
    ring

private theorem factorial_mul_last_le_prod {m : ℕ} (g : Fin (m + 1) → ℤ)
    (hg : ∀ i : Fin (m + 1), (i.1 + 2 : ℤ) ≤ g i) :
    ((m + 1).factorial : ℤ) * g (Fin.last m) ≤ ∏ i : Fin (m + 1), g i := by
  rw [Fin.prod_univ_castSucc]
  have hprod : ((m + 1).factorial : ℤ) ≤ ∏ j : Fin m, g j.castSucc := by
    rw [← prod_index_add_two_eq_factorial m]
    gcongr with j
    simpa using hg j.castSucc
  have hlast_nonneg : 0 ≤ g (Fin.last m) := by
    have h := hg (Fin.last m)
    omega
  exact mul_le_mul_of_nonneg_right hprod hlast_nonneg

private theorem prod_pos_ratio_le_exp {b a : ℕ} (hb : 0 < b) (z : Fin b → ℝ)
    (hz : ∀ j : Fin b, 0 < z j) (hsum : ∑ j : Fin b, z j ≤ (b : ℝ) + (a : ℝ)) :
    ∏ j : Fin b, z j ≤ Real.exp (a : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hw_nonneg : ∀ _j ∈ (Finset.univ : Finset (Fin b)), 0 ≤ (1 : ℝ) / (b : ℝ) :=
    fun _ _ ↦ div_nonneg zero_le_one hbR.le
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin b)), (1 : ℝ) / (b : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hbR.ne']
  have hz_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin b)), 0 ≤ z j :=
    fun j _ ↦ (hz j).le
  have hamgm :
      ∏ j ∈ (Finset.univ : Finset (Fin b)), z j ^ ((1 : ℝ) / (b : ℝ)) ≤
        ∑ j ∈ (Finset.univ : Finset (Fin b)), ((1 : ℝ) / (b : ℝ)) * z j :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 : ℝ) / (b : ℝ)) z
      hw_nonneg hw_sum hz_nonneg
  rw [Real.finsetProd_rpow Finset.univ z hz_nonneg, ← Finset.mul_sum] at hamgm
  have hmean :
      ((1 : ℝ) / (b : ℝ)) * ∑ j : Fin b, z j ≤ 1 + (a : ℝ) / (b : ℝ) := by
    calc
      ((1 : ℝ) / (b : ℝ)) * ∑ j : Fin b, z j ≤ ((1 : ℝ) / (b : ℝ)) * ((b : ℝ) + (a : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hbR.le)
      _ = 1 + (a : ℝ) / (b : ℝ) := by
        field_simp [hbR.ne']
  have hrpow_le :
      (∏ j : Fin b, z j) ^ ((1 : ℝ) / (b : ℝ)) ≤ 1 + (a : ℝ) / (b : ℝ) :=
    hamgm.trans hmean
  have hprod_nonneg : 0 ≤ ∏ j : Fin b, z j := Finset.prod_nonneg hz_nonneg
  have hrpow_nonneg : 0 ≤ (∏ j : Fin b, z j) ^ ((1 : ℝ) / (b : ℝ)) :=
    Real.rpow_nonneg hprod_nonneg _
  have hpow_eq : (((∏ j : Fin b, z j) ^ ((1 : ℝ) / (b : ℝ))) ^ b) = ∏ j : Fin b, z j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nonneg, one_div_mul_cancel hbR.ne',
      Real.rpow_one]
  have hexp_bound : 1 + (a : ℝ) / (b : ℝ) ≤ Real.exp ((a : ℝ) / (b : ℝ)) := by
    linarith [Real.add_one_le_exp ((a : ℝ) / (b : ℝ))]
  have hbase_nonneg : 0 ≤ 1 + (a : ℝ) / (b : ℝ) := by positivity
  calc
    ∏ j : Fin b, z j = (((∏ j : Fin b, z j) ^ ((1 : ℝ) / (b : ℝ))) ^ b) := hpow_eq.symm
    _ ≤ (1 + (a : ℝ) / (b : ℝ)) ^ b := pow_le_pow_left₀ hrpow_nonneg hrpow_le b
    _ ≤ (Real.exp ((a : ℝ) / (b : ℝ))) ^ b := pow_le_pow_left₀ hbase_nonneg hexp_bound b
    _ = Real.exp ((b : ℝ) * ((a : ℝ) / (b : ℝ))) := (Real.exp_nat_mul _ b).symm
    _ = Real.exp (a : ℝ) := by
      congr 1
      exact mul_div_cancel₀ (a : ℝ) hbR.ne'

/-- For finite sets of integers `U` and `V` separated by a positive gap `G > 0` across `x ≥ 2`,
with `2 ≤ u ≤ x` on `U`, `x + G ≤ v` on nonempty `V`, and `d = s(U) - s(V) > 0`, the product
ratio satisfies `v(U) / v(V) ≥ (2 / e^3) * (d + G) > (d + G) / 11`. -/
theorem setProd_div_setProd_ge_of_gap {x G : ℝ} (hx : 2 ≤ x) (hG : 0 < G)
    {U V : Finset ℤ} (hU_lo : ∀ u ∈ U, 2 ≤ u) (hU_hi : ∀ u ∈ U, (u : ℝ) ≤ x)
    (hV : ∀ v ∈ V, x + G ≤ (v : ℝ)) (hVne : V.Nonempty)
    (hd : 0 < setSum U - setSum V) :
    2 / Real.exp 3 * (((setSum U - setSum V : ℤ) : ℝ) + G) ≤
        (↑(setProd U) : ℝ) / (↑(setProd V) : ℝ) ∧
      (((setSum U - setSum V : ℤ) : ℝ) + G) / 11 <
        2 / Real.exp 3 * (((setSum U - setSum V : ℤ) : ℝ) + G) := by
  let d : ℤ := setSum U - setSum V
  have hd_posR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have hv_gt_two : ∀ v ∈ V, (2 : ℝ) < (v : ℝ) := fun v hv ↦ by linarith [hx, hG, hV v hv]
  have hv_pos_int : ∀ v ∈ V, 0 < v := fun v hv ↦ by
    exact_mod_cast lt_trans (by norm_num : (0 : ℝ) < 2) (hv_gt_two v hv)
  have hprodV_pos : 0 < (↑(setProd V) : ℝ) := Int.cast_pos.mpr (setProd_pos_int hv_pos_int)
  have hb_pos : 0 < V.card := Finset.card_pos.mpr hVne
  have hcard_lt : V.card < U.card := by
    by_contra! hle
    have hUsum_le : (↑(setSum U) : ℝ) ≤ (U.card : ℝ) * x := by
      rw [intCast_setSum, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul U (fun u : ℤ ↦ (u : ℝ)) x hU_hi
    have hcard_mul_le : (U.card : ℝ) * x ≤ (V.card : ℝ) * x := by
      have hx_nonneg : 0 ≤ x := by linarith [hx]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hx_nonneg
    have hV_strict : (V.card : ℝ) * x < (V.card : ℝ) * (x + G) := by
      have hbR : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hb_pos
      nlinarith
    have hVsum_ge : (V.card : ℝ) * (x + G) ≤ (↑(setSum V) : ℝ) := by
      rw [intCast_setSum, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum V (fun v : ℤ ↦ (v : ℝ)) (x + G) hV
    have hsum_ltR : (↑(setSum U) : ℝ) < (↑(setSum V) : ℝ) := by
      linarith
    have hsum_lt : setSum U < setSum V := Int.cast_lt.mp hsum_ltR
    omega
  let b : ℕ := V.card
  let m : ℕ := U.card - b - 1
  let a : ℕ := m + 1
  have hUcard : U.card = a + b := by omega
  have hVcard : V.card = b := rfl
  let uEmb : Fin (a + b) ↪o ℤ := U.orderEmbOfFin hUcard
  let vEmb : Fin b ↪o ℤ := V.orderEmbOfFin hVcard
  have hu_mem : ∀ k : Fin (a + b), uEmb k ∈ U := Finset.orderEmbOfFin_mem U hUcard
  have hv_mem : ∀ j : Fin b, vEmb j ∈ V := Finset.orderEmbOfFin_mem V hVcard
  have hsumU_split :
      setSum U = (∑ i : Fin a, uEmb (Fin.castAdd b i)) + ∑ j : Fin b, uEmb (Fin.natAdd a j) := by
    rw [setSum_def, ← Finset.map_orderEmbOfFin_univ U hUcard, Finset.sum_map, Fin.sum_univ_add]
    rfl
  have hprodU_split :
      setProd U = (∏ i : Fin a, uEmb (Fin.castAdd b i)) * ∏ j : Fin b, uEmb (Fin.natAdd a j) := by
    rw [setProd_def, ← Finset.map_orderEmbOfFin_univ U hUcard, Finset.prod_map, Fin.prod_univ_add]
    rfl
  have hsumV_eq : setSum V = ∑ j : Fin b, vEmb j := by
    rw [setSum_def, ← Finset.map_orderEmbOfFin_univ V hVcard, Finset.sum_map]
    rfl
  have hprodV_eq : setProd V = ∏ j : Fin b, vEmb j := by
    rw [setProd_def, ← Finset.map_orderEmbOfFin_univ V hVcard, Finset.prod_map]
    rfl
  let τ : ℤ := ∑ i : Fin a, uEmb (Fin.castAdd b i)
  have hτ_sub_d_int : τ - d = ∑ j : Fin b, (vEmb j - uEmb (Fin.natAdd a j)) := by
    rw [Finset.sum_sub_distrib]
    change τ - (setSum U - setSum V) =
      (∑ j : Fin b, vEmb j) - ∑ j : Fin b, uEmb (Fin.natAdd a j)
    rw [hsumU_split, hsumV_eq]
    ring
  have hτ_sub_d :
      (τ : ℝ) - (d : ℝ) = ∑ j : Fin b, ((vEmb j : ℝ) - (uEmb (Fin.natAdd a j) : ℝ)) := by
    exact_mod_cast hτ_sub_d_int
  have hdiff_ge_G : ∀ j : Fin b, G ≤ (vEmb j : ℝ) - (uEmb (Fin.natAdd a j) : ℝ) := by
    intro j
    have hvj : x + G ≤ (vEmb j : ℝ) := hV _ (hv_mem j)
    have huj : (uEmb (Fin.natAdd a j) : ℝ) ≤ x := hU_hi _ (hu_mem (Fin.natAdd a j))
    linarith
  have hτ_sub_d_ge_bG : (b : ℝ) * G ≤ (τ : ℝ) - (d : ℝ) := by
    rw [hτ_sub_d, ← nsmul_eq_mul]
    simpa using Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin b))
      (fun j : Fin b ↦ (vEmb j : ℝ) - (uEmb (Fin.natAdd a j) : ℝ)) G (fun j _ ↦ hdiff_ge_G j)
  have hdG_le_τ : (d : ℝ) + G ≤ (τ : ℝ) := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
    nlinarith
  let ua : ℤ := uEmb (Fin.castAdd b (Fin.last m))
  have hua_ge_two : 2 ≤ ua := hU_lo _ (hu_mem _)
  have hua_posR : (0 : ℝ) < (ua : ℝ) := by
    have h2 : (2 : ℝ) ≤ (ua : ℝ) := by exact_mod_cast hua_ge_two
    linarith
  have hui_le_ua : ∀ i : Fin a, uEmb (Fin.castAdd b i) ≤ ua := by
    intro i
    apply uEmb.monotone
    change i.1 ≤ m
    exact Fin.le_last i
  have hτ_le_mul : τ ≤ (a : ℤ) * ua := by
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin a))
      (fun i : Fin a ↦ uEmb (Fin.castAdd b i)) ua (fun i _ ↦ hui_le_ua i)
    simpa [τ] using h
  have hτ_le_mulR : (τ : ℝ) ≤ (a : ℝ) * (ua : ℝ) := by exact_mod_cast hτ_le_mul
  have hua_le_uj : ∀ j : Fin b, ua ≤ uEmb (Fin.natAdd a j) := by
    intro j
    apply uEmb.monotone
    change m ≤ a + j.1
    omega
  let z : Fin b → ℝ := fun j ↦ (vEmb j : ℝ) / (uEmb (Fin.natAdd a j) : ℝ)
  have huj_posR : ∀ j : Fin b, (0 : ℝ) < (uEmb (Fin.natAdd a j) : ℝ) := by
    intro j
    have hle : (ua : ℝ) ≤ (uEmb (Fin.natAdd a j) : ℝ) := by exact_mod_cast hua_le_uj j
    linarith
  have hz_pos : ∀ j : Fin b, 0 < z j := by
    intro j
    have hvj_pos : (0 : ℝ) < (vEmb j : ℝ) := by exact_mod_cast hv_pos_int _ (hv_mem j)
    exact div_pos hvj_pos (huj_posR j)
  have hz_sum_le : ∑ j : Fin b, z j ≤ (b : ℝ) + (a : ℝ) := by
    have hterm_le : ∀ j : Fin b,
        z j ≤ 1 + ((vEmb j : ℝ) - (uEmb (Fin.natAdd a j) : ℝ)) / (ua : ℝ) := by
      intro j
      have huj_ne : (uEmb (Fin.natAdd a j) : ℝ) ≠ 0 := (huj_posR j).ne'
      have hsplit :
          z j = 1 + ((vEmb j : ℝ) - (uEmb (Fin.natAdd a j) : ℝ)) /
              (uEmb (Fin.natAdd a j) : ℝ) := by
        dsimp [z]
        field_simp [huj_ne]
        ring
      rw [hsplit]
      have hdiff_nonneg : 0 ≤ (vEmb j : ℝ) - (uEmb (Fin.natAdd a j) : ℝ) :=
        le_trans hG.le (hdiff_ge_G j)
      have hle_ua : (ua : ℝ) ≤ (uEmb (Fin.natAdd a j) : ℝ) := by exact_mod_cast hua_le_uj j
      gcongr
    have hsum1 :
        ∑ j : Fin b, z j ≤
          ∑ j : Fin b, (1 + ((vEmb j : ℝ) - (uEmb (Fin.natAdd a j) : ℝ)) / (ua : ℝ)) :=
      Finset.sum_le_sum (fun j _ ↦ hterm_le j)
    have hsum2 :
        (∑ j : Fin b, (1 + ((vEmb j : ℝ) - (uEmb (Fin.natAdd a j) : ℝ)) / (ua : ℝ))) =
          (b : ℝ) + ((τ : ℝ) - (d : ℝ)) / (ua : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_div, ← hτ_sub_d]
    have hdiv_le_a : ((τ : ℝ) - (d : ℝ)) / (ua : ℝ) ≤ (a : ℝ) := by
      rw [div_le_iff₀ hua_posR]
      linarith
    linarith
  have hprod_z_le_exp : ∏ j : Fin b, z j ≤ Real.exp (a : ℝ) :=
    prod_pos_ratio_le_exp hb_pos z hz_pos hz_sum_le
  have hprod_tail_pos : 0 < ∏ j : Fin b, (uEmb (Fin.natAdd a j) : ℝ) :=
    Finset.prod_pos (fun j _ ↦ huj_posR j)
  have hprodV_le :
      (↑(setProd V) : ℝ) ≤ Real.exp (a : ℝ) * ∏ j : Fin b, (uEmb (Fin.natAdd a j) : ℝ) := by
    have hz_prod :
        ∏ j : Fin b, z j =
          (∏ j : Fin b, (vEmb j : ℝ)) / ∏ j : Fin b, (uEmb (Fin.natAdd a j) : ℝ) := by
      simp [z, Finset.prod_div_distrib]
    have hVcast : (↑(setProd V) : ℝ) = ∏ j : Fin b, (vEmb j : ℝ) := by
      rw [hprodV_eq]
      push_cast
      rfl
    rw [hz_prod, ← hVcast, div_le_iff₀ hprod_tail_pos] at hprod_z_le_exp
    exact hprod_z_le_exp
  have hprod_quot :
      (∏ i : Fin a, (uEmb (Fin.castAdd b i) : ℝ)) / Real.exp (a : ℝ) ≤
        (↑(setProd U) : ℝ) / (↑(setProd V) : ℝ) := by
    have hUcast :
        (↑(setProd U) : ℝ) =
          (∏ i : Fin a, (uEmb (Fin.castAdd b i) : ℝ)) *
            ∏ j : Fin b, (uEmb (Fin.natAdd a j) : ℝ) := by
      rw [hprodU_split]
      push_cast
      rfl
    have hexp_pos : 0 < Real.exp (a : ℝ) := Real.exp_pos _
    have hhead_nonneg : 0 ≤ ∏ i : Fin a, (uEmb (Fin.castAdd b i) : ℝ) :=
      Finset.prod_nonneg (fun i _ ↦ by
        have h2 : 2 ≤ uEmb (Fin.castAdd b i) := hU_lo _ (hu_mem _)
        exact_mod_cast (by omega : 0 ≤ uEmb (Fin.castAdd b i)))
    rw [div_le_div_iff₀ hexp_pos hprodV_pos, hUcast]
    calc
      (∏ i : Fin a, (uEmb (Fin.castAdd b i) : ℝ)) * (↑(setProd V) : ℝ) ≤
          (∏ i : Fin a, (uEmb (Fin.castAdd b i) : ℝ)) *
            (Real.exp (a : ℝ) * ∏ j : Fin b, (uEmb (Fin.natAdd a j) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprodV_le hhead_nonneg
      _ = (∏ i : Fin a, (uEmb (Fin.castAdd b i) : ℝ)) *
            (∏ j : Fin b, (uEmb (Fin.natAdd a j) : ℝ)) * Real.exp (a : ℝ) := by ring
  let gEmb : Fin a ↪o ℤ := (Fin.castAddOrderEmb b).trans uEmb
  have hg_bound : ∀ i : Fin a, (i.1 + 2 : ℤ) ≤ gEmb i :=
    add_two_le_of_strictMono gEmb (fun i ↦ hU_lo _ (hu_mem (Fin.castAdd b i)))
  have hfac_int : (m.factorial : ℤ) * τ ≤ ∏ i : Fin a, uEmb (Fin.castAdd b i) := by
    have h1 : (a.factorial : ℤ) * ua ≤ ∏ i : Fin a, uEmb (Fin.castAdd b i) :=
      factorial_mul_last_le_prod gEmb hg_bound
    have hfac_a : (a.factorial : ℤ) = (m.factorial : ℤ) * (a : ℤ) := by
      change ((m + 1).factorial : ℤ) = (m.factorial : ℤ) * ((m + 1 : ℕ) : ℤ)
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    have hmfac_nonneg : (0 : ℤ) ≤ (m.factorial : ℤ) := Nat.cast_nonneg _
    calc
      (m.factorial : ℤ) * τ ≤ (m.factorial : ℤ) * ((a : ℤ) * ua) :=
        mul_le_mul_of_nonneg_left hτ_le_mul hmfac_nonneg
      _ = (a.factorial : ℤ) * ua := by rw [hfac_a, mul_assoc]
      _ ≤ ∏ i : Fin a, uEmb (Fin.castAdd b i) := h1
  have hfacR : (m.factorial : ℝ) * (τ : ℝ) ≤ ∏ i : Fin a, (uEmb (Fin.castAdd b i) : ℝ) := by
    exact_mod_cast hfac_int
  have hratio_min : 2 / Real.exp 3 ≤ (m.factorial : ℝ) / Real.exp (a : ℝ) := by
    simpa [a] using two_div_exp_three_le_factorial_div_exp (Nat.succ_pos m)
  have hτ_nonneg : 0 ≤ (τ : ℝ) := by linarith
  have hexp3_pos : 0 < 2 / Real.exp 3 := div_pos (by norm_num) (Real.exp_pos 3)
  have hmain_le :
      2 / Real.exp 3 * ((d : ℝ) + G) ≤ (↑(setProd U) : ℝ) / (↑(setProd V) : ℝ) := by
    calc
      2 / Real.exp 3 * ((d : ℝ) + G) ≤ 2 / Real.exp 3 * (τ : ℝ) :=
        mul_le_mul_of_nonneg_left hdG_le_τ hexp3_pos.le
      _ ≤ ((m.factorial : ℝ) / Real.exp (a : ℝ)) * (τ : ℝ) :=
        mul_le_mul_of_nonneg_right hratio_min hτ_nonneg
      _ = ((m.factorial : ℝ) * (τ : ℝ)) / Real.exp (a : ℝ) := div_mul_eq_mul_div _ _ _
      _ ≤ (∏ i : Fin a, (uEmb (Fin.castAdd b i) : ℝ)) / Real.exp (a : ℝ) :=
        div_le_div_of_nonneg_right hfacR (Real.exp_nonneg _)
      _ ≤ (↑(setProd U) : ℝ) / (↑(setProd V) : ℝ) := hprod_quot
  have hdG_pos : 0 < (d : ℝ) + G := by linarith
  have hstrict_const :
      ((d : ℝ) + G) / 11 < 2 / Real.exp 3 * ((d : ℝ) + G) := by
    have h11 := two_div_exp_three_gt_one_div_eleven
    calc
      ((d : ℝ) + G) / 11 = (1 / 11 : ℝ) * ((d : ℝ) + G) := by ring
      _ < 2 / Real.exp 3 * ((d : ℝ) + G) := mul_lt_mul_of_pos_right h11 hdG_pos
  exact ⟨hmain_le, hstrict_const⟩

/-- Strict natural-number specialization of the gap product-ratio inequality: for finite sets
`U, V : Finset ℕ` with `2 ≤ u ≤ x` on `U`, `x + G ≤ v` on nonempty `V`, and `s(V) < s(U)`, one
has `(s(U) - s(V) + G) / 11 < v(U) / v(V)`. -/
theorem setProd_div_setProd_gt_nat {x G : ℝ} (hx : 2 ≤ x) (hG : 0 < G)
    {U V : Finset ℕ} (hU_lo : ∀ u ∈ U, 2 ≤ u) (hU_hi : ∀ u ∈ U, (u : ℝ) ≤ x)
    (hV : ∀ v ∈ V, x + G ≤ (v : ℝ)) (hVne : V.Nonempty)
    (hd : setSum V < setSum U) :
    (((setSum U - setSum V : ℕ) : ℝ) + G) / 11 <
      (↑(setProd U) : ℝ) / (↑(setProd V) : ℝ) := by
  let Uℤ : Finset ℤ := U.map Nat.castEmbedding
  let Vℤ : Finset ℤ := V.map Nat.castEmbedding
  have hUℤ_lo : ∀ u ∈ Uℤ, 2 ≤ u := by
    intro u hu
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu
    simpa using hU_lo u₀ hu₀
  have hUℤ_hi : ∀ u ∈ Uℤ, (u : ℝ) ≤ x := by
    intro u hu
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu
    simpa using hU_hi u₀ hu₀
  have hVℤ : ∀ v ∈ Vℤ, x + G ≤ (v : ℝ) := by
    intro v hv
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv
    simpa using hV v₀ hv₀
  have hVℤ_ne : Vℤ.Nonempty := hVne.map
  have hsumUℤ : setSum Uℤ = ↑(setSum U) := by
    rw [setSum_def, cast_setSum]
    simp [Uℤ]
  have hsumVℤ : setSum Vℤ = ↑(setSum V) := by
    rw [setSum_def, cast_setSum]
    simp [Vℤ]
  have hprodUℤ : (↑(setProd Uℤ) : ℝ) = (↑(setProd U) : ℝ) := by
    rw [intCast_setProd, cast_setProd]
    simp [Uℤ]
  have hprodVℤ : (↑(setProd Vℤ) : ℝ) = (↑(setProd V) : ℝ) := by
    rw [intCast_setProd, cast_setProd]
    simp [Vℤ]
  have hdℤ : 0 < setSum Uℤ - setSum Vℤ := by
    rw [hsumUℤ, hsumVℤ]
    omega
  obtain ⟨hle, hlt⟩ :=
    setProd_div_setProd_ge_of_gap hx hG hUℤ_lo hUℤ_hi hVℤ hVℤ_ne hdℤ
  have hdiff_eq : ((setSum Uℤ - setSum Vℤ : ℤ) : ℝ) = ((setSum U - setSum V : ℕ) : ℝ) := by
    rw [hsumUℤ, hsumVℤ, ← Nat.cast_sub hd.le]
    norm_cast
  rw [hdiff_eq] at hlt hle
  rw [hprodUℤ, hprodVℤ] at hle
  exact lt_of_lt_of_le hlt hle

/-- Concrete non-degenerate witness for the gap product-ratio inequality: `U = {2, 3, 4}`,
`V = {6}`, `x = 4`, `G = 2`, and `d = 3`, giving `v(U) / v(V) = 4 ≥ (2 / e^3) * 5 > 5 / 11`. -/
theorem witness_setProd_div_setProd_ge_of_gap :
    let U : Finset ℤ := {2, 3, 4}
    let V : Finset ℤ := {6}
    setSum U - setSum V = 3 ∧
      2 / Real.exp 3 * 5 ≤ (↑(setProd U) : ℝ) / (↑(setProd V) : ℝ) ∧
      (5 : ℝ) / 11 < 2 / Real.exp 3 * 5 := by
  dsimp only
  have hU_lo : ∀ u ∈ ({2, 3, 4} : Finset ℤ), 2 ≤ u := by decide
  have hU_hi : ∀ u ∈ ({2, 3, 4} : Finset ℤ), (u : ℝ) ≤ 4 := by
    intro u hu
    have hu4 : u ≤ 4 := by decide +revert
    exact_mod_cast hu4
  have hV : ∀ v ∈ ({6} : Finset ℤ), (4 : ℝ) + 2 ≤ (v : ℝ) := by
    intro v hv
    have hv6 : v = 6 := Finset.mem_singleton.mp hv
    subst hv6
    norm_num
  have hVne : ({6} : Finset ℤ).Nonempty := Finset.singleton_nonempty 6
  have hd_eq : setSum ({2, 3, 4} : Finset ℤ) - setSum ({6} : Finset ℤ) = 3 := by
    simp [setSum_def]
  have hd_pos : 0 < setSum ({2, 3, 4} : Finset ℤ) - setSum ({6} : Finset ℤ) := by
    omega
  obtain ⟨hle, hlt⟩ :=
    setProd_div_setProd_ge_of_gap (by norm_num : (2 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 2)
      hU_lo hU_hi hV hVne hd_pos
  rw [hd_eq] at hle hlt
  have h5 : (((3 : ℤ) : ℝ) + 2) = 5 := by norm_num
  rw [h5] at hle hlt
  exact ⟨hd_eq, hle, hlt⟩

/-! ### Canonical next-prime characterization via `Nat.nth Nat.Prime ∘ Nat.primeCounting` -/

private theorem card_primesBelow_nth_primeCounting (x : ℕ) :
    (Nat.primesBelow (Nat.nth Nat.Prime (Nat.primeCounting x))).card =
      (Nat.primesLE x).card := by
  rw [Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting'_nth_eq,
    Nat.primesLE_card_eq_primeCounting]

/-- For every `x`, `Nat.nth Nat.Prime (Nat.primeCounting x)` is prime. -/
theorem prime_nth_primeCounting (x : ℕ) : (Nat.nth Nat.Prime (Nat.primeCounting x)).Prime :=
  Nat.prime_nth_prime (Nat.primeCounting x)

/-- For every `x`, `Nat.nth Nat.Prime (Nat.primeCounting x)` strictly exceeds `x`. -/
theorem lt_nth_primeCounting (x : ℕ) : x < Nat.nth Nat.Prime (Nat.primeCounting x) := by
  by_contra! hle
  let y := Nat.nth Nat.Prime (Nat.primeCounting x)
  have hy_prime : y.Prime := prime_nth_primeCounting x
  have hsub : insert y (Nat.primesBelow y) ⊆ Nat.primesLE x := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqb
    · exact Nat.mem_primesLE.mpr ⟨hle, hy_prime⟩
    · obtain ⟨hqlt, hqp⟩ := Nat.mem_primesBelow.mp hqb
      exact Nat.mem_primesLE.mpr ⟨hqlt.le.trans hle, hqp⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (Nat.notMem_primesBelow y),
    card_primesBelow_nth_primeCounting x] at hcard_le
  omega

/-- Every prime `p` strictly greater than `x` is at least
`Nat.nth Nat.Prime (Nat.primeCounting x)`. -/
theorem nth_primeCounting_le_of_prime_gt {x p : ℕ} (hxp : x < p) (hp : p.Prime) :
    Nat.nth Nat.Prime (Nat.primeCounting x) ≤ p := by
  by_contra! hlt
  let y := Nat.nth Nat.Prime (Nat.primeCounting x)
  have hnot_mem : p ∉ Nat.primesLE x := by
    rw [Nat.mem_primesLE]
    omega
  have hsub : insert p (Nat.primesLE x) ⊆ Nat.primesBelow y := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqx
    · exact Nat.mem_primesBelow.mpr ⟨hlt, hp⟩
    · obtain ⟨hqle, hqp⟩ := Nat.mem_primesLE.mp hqx
      exact Nat.mem_primesBelow.mpr ⟨lt_of_le_of_lt (hqle.trans hxp.le) hlt, hqp⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot_mem, card_primesBelow_nth_primeCounting x] at hcard_le
  omega

/-- Characterization of `Nat.nth Nat.Prime (Nat.primeCounting x)` as the unique least prime
strictly exceeding `x`. -/
theorem eq_nth_primeCounting_iff {x y : ℕ} :
    y = Nat.nth Nat.Prime (Nat.primeCounting x) ↔
      y.Prime ∧ x < y ∧ ∀ p : ℕ, x < p → p.Prime → y ≤ p := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨prime_nth_primeCounting x, lt_nth_primeCounting x,
      fun _ hxp hp ↦ nth_primeCounting_le_of_prime_gt hxp hp⟩
  · rintro ⟨hy_prime, hxy, hy_min⟩
    exact le_antisymm
      (hy_min _ (lt_nth_primeCounting x) (prime_nth_primeCounting x))
      (nth_primeCounting_le_of_prime_gt hxy hy_prime)

/-! ### Unique maximum-product prime partition of `σ_x - d` across a large prime gap -/

/-- If `d` admits a partition into distinct primes with product-minimal set
`A = minProdPrimeSet d` and product `M = v(A)`, and `x > d` is a prime whose gap to the next prime
strictly exceeds `11 M`, then `n = σ_x - d` admits a partition into distinct primes and its unique
maximum-product prime partition is `P_n = B_x \ A`. -/
theorem admits_and_maxProdPrimeSet_eq_primesLE_sdiff {d : ℕ}
    (hd : AdmitsDistinctPrimePartition d) {x : ℕ} (hx_gt : d < x) (hx_prime : x.Prime)
    (hG : 11 * setProd (minProdPrimeSet d) <
      Nat.nth Nat.Prime (Nat.primeCounting x) - x) :
    AdmitsDistinctPrimePartition (primeSumLE x - d) ∧
      (∀ E : Finset ℕ, IsPrimeFinset E → setSum E = primeSumLE x - d →
        E ≠ Nat.primesLE x \ minProdPrimeSet d →
          setProd E < setProd (Nat.primesLE x \ minProdPrimeSet d)) ∧
      maxProdPrimeSet (primeSumLE x - d) = Nat.primesLE x \ minProdPrimeSet d := by
  let A : Finset ℕ := minProdPrimeSet d
  let Bx : Finset ℕ := Nat.primesLE x
  let M : ℕ := setProd A
  let n : ℕ := primeSumLE x - d
  have hd_pos : 0 < d := hd.pos
  have hAp : IsPrimeFinset A := isPrimeFinset_minProdPrimeSet d
  have hAmin : IsProductMinimal A := isProductMinimal_minProdPrimeSet hd
  have hAsum : setSum A = d := setSum_minProdPrimeSet hd
  have hAsub : A ⊆ Bx := subset_primesLE_of_setSum_lt hAp (hAsum.trans_lt hx_gt)
  have hBxA_prime : IsPrimeFinset (Bx \ A) := (isPrimeFinset_primesLE x).sdiff
  have hBxA_sum : setSum (Bx \ A) = n := by
    rw [setSum_sdiff hAsub, ← primeSumLE_def, hAsum]
  have hx_mem_BxA : x ∈ Bx \ A := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl, hx_prime⟩, fun hxA ↦ ?_⟩
    have hle : x ≤ d := hAsum ▸ le_setSum_of_mem hxA
    omega
  have hBxA_ne : (Bx \ A).Nonempty := ⟨x, hx_mem_BxA⟩
  have hn_admits : AdmitsDistinctPrimePartition n := by
    rw [← hBxA_sum]
    exact admitsDistinctPrimePartition_of_isPrimeFinset hBxA_prime hBxA_ne
  have hBxA_prod_mul : setProd (Bx \ A) * M = primeProdLE x := by
    rw [primeProdLE_def]
    exact setProd_sdiff_mul hAsub
  have hBxA_sum_add : n + d = primeSumLE x := by
    have hadd := setSum_sdiff_add hAsub
    rw [hBxA_sum, hAsum, ← primeSumLE_def] at hadd
    exact hadd
  have hstrict :
      ∀ E : Finset ℕ, IsPrimeFinset E → setSum E = n → E ≠ Bx \ A →
        setProd E < setProd (Bx \ A) := by
    intro E hEp hEsum hEne
    let U : Finset ℕ := Bx \ E
    let V : Finset ℕ := E \ Bx
    have hUp : IsPrimeFinset U := (isPrimeFinset_primesLE x).sdiff
    have hVp : IsPrimeFinset V := hEp.sdiff
    have hU_eq : Bx \ (Bx ∩ E) = U := Finset.sdiff_inter_self_left Bx E
    have hV_eq : E \ (Bx ∩ E) = V := by
      ext q
      simp only [V, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hsum_Bx : setSum U + setSum (Bx ∩ E) = primeSumLE x := by
      rw [← hU_eq, primeSumLE_def]
      exact setSum_sdiff_add Finset.inter_subset_left
    have hsum_E : setSum V + setSum (Bx ∩ E) = n := by
      rw [← hV_eq, ← hEsum]
      exact setSum_sdiff_add Finset.inter_subset_right
    have hUsum_eq : setSum U = setSum V + d := by
      omega
    have hprod_Bx : setProd U * setProd (Bx ∩ E) = primeProdLE x := by
      rw [← hU_eq, primeProdLE_def]
      exact setProd_sdiff_mul Finset.inter_subset_left
    have hprod_E : setProd V * setProd (Bx ∩ E) = setProd E := by
      rw [← hV_eq]
      exact setProd_sdiff_mul Finset.inter_subset_right
    have hprod_rel : setProd E * setProd U = setProd (Bx \ A) * (M * setProd V) := by
      calc
        setProd E * setProd U = setProd V * (setProd U * setProd (Bx ∩ E)) := by
          rw [← hprod_E]
          ring
        _ = setProd V * primeProdLE x := by rw [hprod_Bx]
        _ = setProd (Bx \ A) * (M * setProd V) := by
          rw [← hBxA_prod_mul]
          ring
    rcases V.eq_empty_or_nonempty with hVemp | hVne
    · have hEsub : E ⊆ Bx := Finset.sdiff_eq_empty_iff_subset.mp hVemp
      have hUsum_d : setSum U = setSum A := by
        rw [hUsum_eq, hVemp, setSum_empty, zero_add, hAsum]
      have hM_le_U : M ≤ setProd U := hAmin.setProd_le hUp hUsum_d
      have hM_lt_U : M < setProd U := by
        refine lt_of_le_of_ne hM_le_U (fun heq ↦ hEne ?_)
        have hUA : U = A := hAmin.eq_of_setProd_le hUp hUsum_d heq.symm.le
        calc
          E = Bx \ U := (Finset.sdiff_sdiff_eq_self hEsub).symm
          _ = Bx \ A := by rw [hUA]
      have hVprod : setProd V = 1 := by simp [hVemp]
      rw [hVprod, mul_one] at hprod_rel
      have hE_pos : 0 < setProd E := hEp.setProd_pos
      have hlt_mul : setProd E * M < setProd (Bx \ A) * M := by
        calc
          setProd E * M < setProd E * setProd U := Nat.mul_lt_mul_of_pos_left hM_lt_U hE_pos
          _ = setProd (Bx \ A) * M := hprod_rel
      exact Nat.lt_of_mul_lt_mul_right hlt_mul
    · let y : ℕ := Nat.nth Nat.Prime (Nat.primeCounting x)
      let G : ℕ := y - x
      have hxy : x < y := lt_nth_primeCounting x
      have hG_pos : (0 : ℝ) < (G : ℝ) := by
        have h : 0 < G := by omega
        exact_mod_cast h
      have hx_ge_two : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_prime.two_le
      have hU_lo : ∀ u ∈ U, 2 ≤ u := fun u hu ↦
        Nat.two_le_of_mem_primesLE (Finset.mem_sdiff.mp hu).1
      have hU_hi : ∀ u ∈ U, (u : ℝ) ≤ (x : ℝ) := fun u hu ↦ by
        exact_mod_cast Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hu).1
      have hV_ge : ∀ v ∈ V, (x : ℝ) + (G : ℝ) ≤ (v : ℝ) := by
        intro v hv
        obtain ⟨hvE, hvnotBx⟩ := Finset.mem_sdiff.mp hv
        have hvp : v.Prime := isPrimeFinset_iff.mp hEp v hvE
        have hxv : x < v := by
          by_contra! hvx
          exact hvnotBx (Nat.mem_primesLE.mpr ⟨hvx, hvp⟩)
        have hyv : y ≤ v := nth_primeCounting_le_of_prime_gt hxv hvp
        have hxG_eq : x + G = y := by omega
        exact_mod_cast (hxG_eq.trans_le hyv)
      have hV_lt_U : setSum V < setSum U := by omega
      have hgap_ineq :=
        setProd_div_setProd_gt_nat hx_ge_two hG_pos hU_lo hU_hi hV_ge hVne hV_lt_U
      have hdiff_d : setSum U - setSum V = d := by omega
      rw [hdiff_d] at hgap_ineq
      have hM_lt_div : (M : ℝ) < ((d : ℝ) + (G : ℝ)) / 11 := by
        have h11M : (11 : ℝ) * (M : ℝ) < (G : ℝ) := by exact_mod_cast hG
        have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        linarith
      have hM_lt_ratio : (M : ℝ) < (↑(setProd U) : ℝ) / (↑(setProd V) : ℝ) :=
        hM_lt_div.trans hgap_ineq
      have hVprod_posR : (0 : ℝ) < (↑(setProd V) : ℝ) := Nat.cast_pos.mpr hVp.setProd_pos
      have hMV_lt_UR : (M : ℝ) * (↑(setProd V) : ℝ) < (↑(setProd U) : ℝ) :=
        (lt_div_iff₀ hVprod_posR).mp hM_lt_ratio
      have hMV_lt_U : M * setProd V < setProd U := by exact_mod_cast hMV_lt_UR
      have hBxA_pos : 0 < setProd (Bx \ A) := hBxA_prime.setProd_pos
      have hlt_mul : setProd E * setProd U < setProd (Bx \ A) * setProd U := by
        calc
          setProd E * setProd U = setProd (Bx \ A) * (M * setProd V) := hprod_rel
          _ < setProd (Bx \ A) * setProd U := Nat.mul_lt_mul_of_pos_left hMV_lt_U hBxA_pos
      exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hmax : maxProdPrimeSet n = Bx \ A := by
    refine maxProdPrimeSet_eq_of_forall_setProd_le hn_admits.pos hBxA_prime hBxA_sum ?_
    intro E hEp hEsum
    rcases eq_or_ne E (Bx \ A) with rfl | hne
    · exact le_rfl
    · exact (hstrict E hEp hEsum hne).le
  exact ⟨hn_admits, hstrict, hmax⟩

/-- Direct formulation of the prime-gap maximum-product theorem in terms of a nonempty
product-minimal prime set `A` with sum `d = setSum A`. -/
theorem maxProdPrimeSet_primeSumLE_sub_of_isProductMinimal {A : Finset ℕ}
    (hA : IsProductMinimal A) (hne : A.Nonempty) {x : ℕ} (hx_gt : setSum A < x)
    (hx_prime : x.Prime)
    (hG : 11 * setProd A < Nat.nth Nat.Prime (Nat.primeCounting x) - x) :
    AdmitsDistinctPrimePartition (primeSumLE x - setSum A) ∧
      (∀ E : Finset ℕ, IsPrimeFinset E → setSum E = primeSumLE x - setSum A →
        E ≠ Nat.primesLE x \ A → setProd E < setProd (Nat.primesLE x \ A)) ∧
      maxProdPrimeSet (primeSumLE x - setSum A) = Nat.primesLE x \ A := by
  have hd : AdmitsDistinctPrimePartition (setSum A) :=
    admitsDistinctPrimePartition_of_isPrimeFinset hA.isPrimeFinset hne
  have hminA : minProdPrimeSet (setSum A) = A := minProdPrimeSet_setSum_eq_self hA hne
  have hG' : 11 * setProd (minProdPrimeSet (setSum A)) <
      Nat.nth Nat.Prime (Nat.primeCounting x) - x := by
    rwa [hminA]
  simpa [hminA] using admits_and_maxProdPrimeSet_eq_primesLE_sdiff hd hx_gt hx_prime hG'

/-! ### Non-vacuity witness (`d = 2`, `x = 1327`, `y = 1361`) -/

/-- The unique product-minimal prime partition of `2` is `{2}`. -/
theorem minProdPrimeSet_two : minProdPrimeSet 2 = {2} := by
  have h2p : IsPrimeFinset ({2} : Finset ℕ) := isPrimeFinset_singleton.mpr Nat.prime_two
  have hmin : IsProductMinimal ({2} : Finset ℕ) := by
    rw [isProductMinimal_iff]
    refine ⟨h2p, fun B hBp hBsum ↦ ?_⟩
    rw [setSum_singleton] at hBsum
    have hBne : B.Nonempty := by
      rcases B.eq_empty_or_nonempty with rfl | hne
      · simp at hBsum
      · exact hne
    simpa using hBp.two_le_setProd hBne
  simpa using minProdPrimeSet_setSum_eq_self hmin (Finset.singleton_nonempty 2)

/-- The least prime strictly exceeding `1327` is `1361` (a prime gap of `34`). -/
theorem nth_primeCounting_1327 : Nat.nth Nat.Prime (Nat.primeCounting 1327) = 1361 := by
  symm
  refine eq_nth_primeCounting_iff.mpr ⟨by norm_num, by omega, fun p h1327 hp ↦ ?_⟩
  by_contra! hp_lt
  interval_cases p <;> exact absurd hp (by norm_num)

/-- Non-degenerate intended-domain witness verifying joint satisfiability of all hypotheses of
`admits_and_maxProdPrimeSet_eq_primesLE_sdiff` at `d = 2` and `x = 1327` (prime gap
`1361 - 1327 = 34 > 22 = 11 * v({2})`). -/
theorem witness_maxProdPrimeSet_primeSumLE_1327_sub_two :
    AdmitsDistinctPrimePartition (primeSumLE 1327 - 2) ∧
      maxProdPrimeSet (primeSumLE 1327 - 2) = Nat.primesLE 1327 \ {2} := by
  have hd : AdmitsDistinctPrimePartition 2 := by
    simpa using admitsDistinctPrimePartition_of_isPrimeFinset
      (isPrimeFinset_singleton.mpr Nat.prime_two) (Finset.singleton_nonempty 2)
  have hx_prime : (1327 : ℕ).Prime := by norm_num
  have hG : 11 * setProd (minProdPrimeSet 2) <
      Nat.nth Nat.Prime (Nat.primeCounting 1327) - 1327 := by
    rw [minProdPrimeSet_two, setProd_singleton, nth_primeCounting_1327]
    omega
  obtain ⟨hadm, _, hmax⟩ :=
    admits_and_maxProdPrimeSet_eq_primesLE_sdiff hd (by omega : 2 < 1327) hx_prime hG
  rw [minProdPrimeSet_two] at hmax
  exact ⟨hadm, hmax⟩

end Papers.arxiv_2610_19534
