module

/- Source paper attribution (adapted work):
   Adapted from: Aimin Guo, "Exceptional sets for compositions involving Euler's
   function, the sum-of-divisors function and Dedekind's function", arXiv:2608.19972,
   https://arxiv.org/abs/2608.19972. Copyright (c) 2026 Aimin Guo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2608_19972.Preliminaries

/-!
# Exceptional Sets for Compositions Involving Dedekind's Function

This module formalizes the lower-tail exceptional-set bounds for compositions involving Dedekind's
arithmetic function `ArithmeticFunction.dedekindPsi`, namely `{1 ≤ n ≤ x : ψ(ψ(n)) ≤ c * n}`,
`{1 ≤ n ≤ x : ψ(σ(n)) ≤ c * n}`, and `{1 ≤ n ≤ x : ψ^[k](n) ≤ c * n}` for `k ≥ 2`, together
with concrete non-vacuity and boundary witnesses.

## Main declarations

- `Papers.arxiv_2608_19972.smallPsi_exceptional_sets`: combined
  `O_c(x * (iterLog 2 x / iterLog 1 x) ^ (1 / zc))` and `o(x)` bounds for `smallPsiPsiSet c x` and
  `smallPsiSigmaSet c x`.
- `Papers.arxiv_2608_19972.card_smallPsiPsiSet_isBigO`,
  `Papers.arxiv_2608_19972.card_smallPsiSigmaSet_isBigO`:
  individual `O_c(x * (iterLog 2 x / iterLog 1 x) ^ (1 / zc))` bounds.
- `Papers.arxiv_2608_19972.card_smallPsiPsiSet_isLittleO`,
  `Papers.arxiv_2608_19972.card_smallPsiSigmaSet_isLittleO`: individual `o(x)` bounds.
- `Papers.arxiv_2608_19972.card_smallIterPsiSet_isLittleO`: `o(x)` bound for
  `smallIterPsiSet k c x` (`k ≥ 2`).
- `Papers.arxiv_2608_19972.mem_smallPsiPsiSet_three_five`,
  `Papers.arxiv_2608_19972.mem_smallPsiSigmaSet_two_one`,
  `Papers.arxiv_2608_19972.smallIterPsiSet_half_eq_empty`: concrete non-vacuity and boundary
  witnesses.

## Source correspondence

- `main.tex` (`arXiv:2608.19972`):
  - Section 1 (`\label{thm-4}`) and Section 5 (lines 1578–1673):
    `smallPsi_exceptional_sets`, `card_smallPsiPsiSet_isBigO`, `card_smallPsiSigmaSet_isBigO`,
    `card_smallPsiPsiSet_isLittleO`, `card_smallPsiSigmaSet_isLittleO`.
  - Section 1 (`\label{cor:iterations}`) and Section 5 (lines 1675–1682):
    `card_smallIterPsiSet_isLittleO`.
-/

@[expose] public section

namespace Papers.arxiv_2608_19972

open Asymptotics Filter Finset
open scoped Topology

/-! ### Helper lemmas -/

section Helpers

private lemma iterLog_two_div_one_tendsto_zero :
    Tendsto (fun x : ℝ ↦ iterLog 2 x / iterLog 1 x) atTop (𝓝 0) := by
  have hlo : (fun x : ℝ ↦ Real.log (iterLog 1 x)) =o[atTop] (fun x : ℝ ↦ iterLog 1 x) :=
    Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_iterLog_atTop 1)
  exact hlo.tendsto_div_nhds_zero.congr fun x ↦ by rw [← iterLog_succ 1 x]

private lemma mul_rpow_iterLog_isLittleO {r : ℝ} (hr : 0 < r) :
    (fun x : ℝ ↦ x * (iterLog 2 x / iterLog 1 x) ^ r) =o[atTop] (fun x : ℝ ↦ x) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ r) 0 :=
    Real.continuousAt_rpow_const 0 r (Or.inr hr.le)
  have hpow : Tendsto (fun x : ℝ ↦ (iterLog 2 x / iterLog 1 x) ^ r) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t ^ r) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hr.ne'] using hcont.tendsto
    exact h0.comp iterLog_two_div_one_tendsto_zero
  have hlo_one :
      (fun x : ℝ ↦ (iterLog 2 x / iterLog 1 x) ^ r) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr hpow
  simpa [mul_one] using (isBigO_refl (fun x : ℝ ↦ x) atTop).mul_isLittleO hlo_one

private lemma exists_prime_not_dvd_of_dedekindPsi_comp_le {c : ℝ} {z : ℕ}
    (hprod : c < ∏ p ∈ Nat.primesLE z, (1 + 1 / (p : ℝ)))
    {f : ℕ → ℕ} (hf : ∀ m : ℕ, m ≤ f m)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hle : (ArithmeticFunction.dedekindPsi (f n) : ℝ) ≤ c * (n : ℝ)) :
    ∃ p ∈ Nat.primesLE z, ¬ p ∣ f n := by
  by_contra hdiv
  push Not at hdiv
  have hfn_pos : 0 < f n := le_trans hn1 (hf n)
  have hmul := mul_prod_prime_le_dedekindPsi hfn_pos.ne' (z := (z : ℝ))
    (fun p hp hpz ↦ hdiv p (Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp hpz, hp⟩))
  rw [Nat.floor_natCast] at hmul
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE z, (1 + 1 / (p : ℝ)) :=
    Finset.prod_pos fun p _ ↦ by positivity
  have hn_le_f : (n : ℝ) ≤ (f n : ℝ) := Nat.cast_le.mpr (hf n)
  have hlt : c * (n : ℝ) < (ArithmeticFunction.dedekindPsi (f n) : ℝ) := by
    calc
      c * (n : ℝ) < (∏ p ∈ Nat.primesLE z, (1 + 1 / (p : ℝ))) * (n : ℝ) :=
        mul_lt_mul_of_pos_right hprod hn_pos
      _ ≤ (∏ p ∈ Nat.primesLE z, (1 + 1 / (p : ℝ))) * (f n : ℝ) :=
        mul_le_mul_of_nonneg_left hn_le_f hprod_pos.le
      _ = (f n : ℝ) * ∏ p ∈ Nat.primesLE z, (1 + 1 / (p : ℝ)) := mul_comm _ _
      _ ≤ (ArithmeticFunction.dedekindPsi (f n) : ℝ) := hmul
  linarith

private lemma card_le_sum_primesLE {c : ℝ} {z : ℕ}
    (hprod : c < ∏ p ∈ Nat.primesLE z, (1 + 1 / (p : ℝ)))
    {S : ℝ → Finset ℕ} {f : ℕ → ℕ} {count : ℕ → ℝ → ℕ}
    (hf : ∀ m : ℕ, m ≤ f m)
    (hS : ∀ (x : ℝ) (n : ℕ),
      n ∈ S x → 1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ (ArithmeticFunction.dedekindPsi (f n) : ℝ) ≤ c * (n : ℝ))
    (hcnt : ∀ (p : ℕ) (x : ℝ),
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ f n)).card = count p x)
    (x : ℝ) :
    (S x).card ≤ ∑ p ∈ Nat.primesLE z, count p x := by
  classical
  have hsub : S x ⊆ (Nat.primesLE z).biUnion
      (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ p ∣ f n)) := by
    intro n hn
    obtain ⟨hn1, hnx, hle⟩ := hS x n hn
    obtain ⟨p, hp, hndiv⟩ := exists_prime_not_dvd_of_dedekindPsi_comp_le hprod hf hn1 hle
    exact Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnx⟩, hndiv⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum fun p _ ↦ (hcnt p x).le

private lemma card_isBigO_of_le_sum_primesLE {S : ℝ → Finset ℕ}
    {count : ℕ → ℝ → ℕ} {z : ℕ}
    (hcard : ∀ x : ℝ, (S x).card ≤ ∑ p ∈ Nat.primesLE z, count p x)
    (hbound : ∃ C > 0, ∀ (p : ℕ), p.Prime → ∀ (x : ℝ), Real.exp (p : ℝ) ≤ x →
      (count p x : ℝ) ≤ C * x * (iterLog 2 x / iterLog 1 x) ^ (1 / ((p : ℝ) - 1))) :
    (fun x : ℝ ↦ ((S x).card : ℝ)) =O[atTop]
      (fun x : ℝ ↦ x * (iterLog 2 x / iterLog 1 x) ^ (1 / (z : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := hbound
  refine IsBigO.of_bound (((Nat.primesLE z).card : ℝ) * C) ?_
  filter_upwards [eventually_ge_atTop (max (Real.exp (z : ℝ)) (Real.exp (Real.exp 1)))] with x hx
  have hx_expz : Real.exp (z : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx_ee : Real.exp (Real.exp 1) ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx_ee
  have h2_pos : 0 < iterLog 2 x := zero_lt_one.trans_le (one_le_iterLog_two_of_exp_exp_le hx_ee)
  have he_lt_ee : Real.exp 1 < Real.exp (Real.exp 1) :=
    Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have h1_pos : 0 < iterLog 1 x :=
    zero_lt_one.trans (one_lt_iterLog_one_of_exp_lt (he_lt_ee.trans_le hx_ee))
  have hratio_pos : 0 < iterLog 2 x / iterLog 1 x := div_pos h2_pos h1_pos
  have hratio_le1 : iterLog 2 x / iterLog 1 x ≤ 1 :=
    (div_le_one h1_pos).mpr (iterLog_succ_lt h1_pos).le
  have hterm : ∀ p ∈ Nat.primesLE z,
      (count p x : ℝ) ≤ C * x * (iterLog 2 x / iterLog 1 x) ^ (1 / (z : ℝ)) := by
    intro p hp
    rcases Nat.mem_primesLE.mp hp with ⟨hp_le, hp_prime⟩
    have hp_le_z : (p : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hp_le
    have hexp_p : Real.exp (p : ℝ) ≤ x := (Real.exp_le_exp.mpr hp_le_z).trans hx_expz
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
    have hexp_le : 1 / (z : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
      one_div_le_one_div_of_le hp1_pos (by linarith)
    have hrpow_le :
        (iterLog 2 x / iterLog 1 x) ^ (1 / ((p : ℝ) - 1)) ≤
          (iterLog 2 x / iterLog 1 x) ^ (1 / (z : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hexp_le
    exact (hC p hp_prime x hexp_p).trans
      (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hC_pos.le hx_pos.le))
  have hsum_le :
      ((S x).card : ℝ) ≤
        ((Nat.primesLE z).card : ℝ) * C * (x * (iterLog 2 x / iterLog 1 x) ^ (1 / (z : ℝ))) := by
    calc
      ((S x).card : ℝ) ≤ ∑ p ∈ Nat.primesLE z, (count p x : ℝ) := by
        exact_mod_cast hcard x
      _ ≤ ∑ _p ∈ Nat.primesLE z, C * x * (iterLog 2 x / iterLog 1 x) ^ (1 / (z : ℝ)) :=
        Finset.sum_le_sum hterm
      _ = ((Nat.primesLE z).card : ℝ) * (C * x * (iterLog 2 x / iterLog 1 x) ^ (1 / (z : ℝ))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ = ((Nat.primesLE z).card : ℝ) * C * (x * (iterLog 2 x / iterLog 1 x) ^ (1 / (z : ℝ))) := by
        ring
  have hrhs_nn : 0 ≤ x * (iterLog 2 x / iterLog 1 x) ^ (1 / (z : ℝ)) :=
    mul_nonneg hx_pos.le (Real.rpow_nonneg hratio_pos.le _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact hsum_le

end Helpers

/-! ### Main exceptional-set bounds for Dedekind's function -/

section MainTheorems

/-- For every fixed `c > 0`, there exists `zc > 0` depending only on `c` such that both
`#(smallPsiPsiSet c x)` and `#(smallPsiSigmaSet c x)` are
`O(x * (iterLog 2 x / iterLog 1 x) ^ (1 / zc))` as `x → +∞`, and in particular both are `o(x)`. -/
theorem smallPsi_exceptional_sets {c : ℝ} (hc : 0 < c) :
    ∃ zc : ℝ, 0 < zc ∧
      ((fun x : ℝ ↦ ((smallPsiPsiSet c x).card : ℝ)) =O[atTop]
        (fun x : ℝ ↦ x * (iterLog 2 x / iterLog 1 x) ^ (1 / zc))) ∧
      ((fun x : ℝ ↦ ((smallPsiSigmaSet c x).card : ℝ)) =O[atTop]
        (fun x : ℝ ↦ x * (iterLog 2 x / iterLog 1 x) ^ (1 / zc))) ∧
      ((fun x : ℝ ↦ ((smallPsiPsiSet c x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x)) ∧
      ((fun x : ℝ ↦ ((smallPsiSigmaSet c x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x)) := by
  obtain ⟨X₀, _, hX₀⟩ := sieve1_log_lt_prod_one_add_inv
  let zc_nat : ℕ := max (Nat.floor (Real.exp c) + 1) (Nat.ceil X₀)
  have hzc_ge2 : 2 ≤ zc_nat := by
    have h1 : 1 ≤ Nat.floor (Real.exp c) :=
      Nat.le_floor (by simpa using (Real.one_lt_exp_iff.mpr hc).le)
    exact le_trans (Nat.succ_le_succ h1) (le_max_left _ _)
  have hzc_pos : (0 : ℝ) < (zc_nat : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX₀_le : X₀ ≤ (zc_nat : ℝ) := by
    refine (Nat.le_ceil X₀).trans ?_
    exact_mod_cast le_max_right (Nat.floor (Real.exp c) + 1) (Nat.ceil X₀)
  have hexp_lt : Real.exp c < (zc_nat : ℝ) := by
    have h1 : Real.exp c < (Nat.floor (Real.exp c) : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp c)
    have h2 : (Nat.floor (Real.exp c) + 1 : ℕ) ≤ zc_nat := le_max_left _ _
    have h3 : (Nat.floor (Real.exp c) : ℝ) + 1 ≤ (zc_nat : ℝ) := by exact_mod_cast h2
    exact h1.trans_le h3
  have hc_lt_log : c < Real.log (zc_nat : ℝ) := (Real.lt_log_iff_exp_lt hzc_pos).mpr hexp_lt
  have hprod : c < ∏ p ∈ Nat.primesLE zc_nat, (1 + 1 / (p : ℝ)) := by
    have hlog_lt := hX₀ (zc_nat : ℝ) hX₀_le
    rw [Nat.floor_natCast] at hlog_lt
    exact hc_lt_log.trans hlog_lt
  have hpsi_card :
      ∀ x : ℝ, (smallPsiPsiSet c x).card ≤ ∑ p ∈ Nat.primesLE zc_nat, nonDivPsiCount p x :=
    fun x ↦ card_le_sum_primesLE hprod self_le_dedekindPsi
      (fun _ _ hn ↦ mem_smallPsiPsiSet.mp hn) (fun p x ↦ (nonDivPsiCount_def p x).symm) x
  have hsigma_card :
      ∀ x : ℝ, (smallPsiSigmaSet c x).card ≤ ∑ p ∈ Nat.primesLE zc_nat, nonDivSigmaCount p x :=
    fun x ↦ card_le_sum_primesLE hprod self_le_sigma_one
      (fun _ _ hn ↦ mem_smallPsiSigmaSet.mp hn) (fun p x ↦ (nonDivSigmaCount_def p x).symm) x
  have hpsi_O :
      (fun x : ℝ ↦ ((smallPsiPsiSet c x).card : ℝ)) =O[atTop]
        (fun x : ℝ ↦ x * (iterLog 2 x / iterLog 1 x) ^ (1 / (zc_nat : ℝ))) :=
    card_isBigO_of_le_sum_primesLE hpsi_card nonDivPsiCount_bound
  have hsigma_O :
      (fun x : ℝ ↦ ((smallPsiSigmaSet c x).card : ℝ)) =O[atTop]
        (fun x : ℝ ↦ x * (iterLog 2 x / iterLog 1 x) ^ (1 / (zc_nat : ℝ))) :=
    card_isBigO_of_le_sum_primesLE hsigma_card nonDivSigmaCount_bound
  have hlo :
      (fun x : ℝ ↦ x * (iterLog 2 x / iterLog 1 x) ^ (1 / (zc_nat : ℝ))) =o[atTop]
        (fun x : ℝ ↦ x) :=
    mul_rpow_iterLog_isLittleO (one_div_pos.mpr hzc_pos)
  exact ⟨(zc_nat : ℝ), hzc_pos, hpsi_O, hsigma_O, hpsi_O.trans_isLittleO hlo,
    hsigma_O.trans_isLittleO hlo⟩

/-- For every fixed `c > 0`, there exists `zc > 0` such that
`#(smallPsiPsiSet c x) = O(x * (iterLog 2 x / iterLog 1 x) ^ (1 / zc))` as `x → +∞`. -/
theorem card_smallPsiPsiSet_isBigO {c : ℝ} (hc : 0 < c) :
    ∃ zc : ℝ, 0 < zc ∧
      (fun x : ℝ ↦ ((smallPsiPsiSet c x).card : ℝ)) =O[atTop]
        (fun x : ℝ ↦ x * (iterLog 2 x / iterLog 1 x) ^ (1 / zc)) := by
  obtain ⟨zc, hzc, hpsi_O, -, -, -⟩ := smallPsi_exceptional_sets hc
  exact ⟨zc, hzc, hpsi_O⟩

/-- For every fixed `c > 0`, there exists `zc > 0` such that
`#(smallPsiSigmaSet c x) = O(x * (iterLog 2 x / iterLog 1 x) ^ (1 / zc))` as `x → +∞`. -/
theorem card_smallPsiSigmaSet_isBigO {c : ℝ} (hc : 0 < c) :
    ∃ zc : ℝ, 0 < zc ∧
      (fun x : ℝ ↦ ((smallPsiSigmaSet c x).card : ℝ)) =O[atTop]
        (fun x : ℝ ↦ x * (iterLog 2 x / iterLog 1 x) ^ (1 / zc)) := by
  obtain ⟨zc, hzc, -, hsigma_O, -, -⟩ := smallPsi_exceptional_sets hc
  exact ⟨zc, hzc, hsigma_O⟩

/-- For every fixed `c > 0`, `#(smallPsiPsiSet c x) = o(x)` as `x → +∞`. -/
theorem card_smallPsiPsiSet_isLittleO {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ ((smallPsiPsiSet c x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨-, -, -, -, hpsi_o, -⟩ := smallPsi_exceptional_sets hc
  exact hpsi_o

/-- For every fixed `c > 0`, `#(smallPsiSigmaSet c x) = o(x)` as `x → +∞`. -/
theorem card_smallPsiSigmaSet_isLittleO {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ ((smallPsiSigmaSet c x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨-, -, -, -, -, hsigma_o⟩ := smallPsi_exceptional_sets hc
  exact hsigma_o

/-- For any fixed `k ≥ 2` and `c > 0`, `#(smallIterPsiSet k c x) = o(x)` as `x → +∞`. -/
theorem card_smallIterPsiSet_isLittleO {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ ((smallIterPsiSet k c x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) := by
  have hO :
      (fun x : ℝ ↦ ((smallIterPsiSet k c x).card : ℝ)) =O[atTop]
        (fun x : ℝ ↦ ((smallPsiPsiSet c x).card : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards with x
    have hcard : (smallIterPsiSet k c x).card ≤ (smallPsiPsiSet c x).card :=
      Finset.card_le_card (smallIterPsiSet_subset_smallPsiPsiSet hk c x)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast hcard
  exact hO.trans_isLittleO (card_smallPsiPsiSet_isLittleO hc)

end MainTheorems

/-! ### Concrete non-vacuity and boundary witnesses -/

section Witnesses

/-- Concrete membership witness for `smallPsiPsiSet`: `ψ(ψ(5)) = ψ(6) = 12 ≤ 3 * 5`, so
`5 ∈ smallPsiPsiSet 3 5`. -/
theorem mem_smallPsiPsiSet_three_five : 5 ∈ smallPsiPsiSet 3 5 := by
  rw [mem_smallPsiPsiSet]
  have h5 : ArithmeticFunction.dedekindPsi 5 = 6 :=
    ArithmeticFunction.dedekindPsi_apply_prime (by decide)
  have h6 : ArithmeticFunction.dedekindPsi 6 = 12 := by
    have hm := ArithmeticFunction.isMultiplicative_dedekindPsi
    have h2 : ArithmeticFunction.dedekindPsi 2 = 3 :=
      ArithmeticFunction.dedekindPsi_apply_prime Nat.prime_two
    have h3 : ArithmeticFunction.dedekindPsi 3 = 4 :=
      ArithmeticFunction.dedekindPsi_apply_prime Nat.prime_three
    rw [show (6 : ℕ) = 2 * 3 by norm_num, hm.map_mul_of_coprime (by decide), h2, h3]
    norm_num
  refine ⟨by norm_num, Nat.le_floor (by norm_num), ?_⟩
  rw [h5, h6]
  norm_num

/-- Concrete membership witness for `smallPsiSigmaSet`: `ψ(σ(1)) = ψ(1) = 1 ≤ 2 * 1`, so
`1 ∈ smallPsiSigmaSet 2 1`. -/
theorem mem_smallPsiSigmaSet_two_one : 1 ∈ smallPsiSigmaSet 2 1 := by
  rw [mem_smallPsiSigmaSet]
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 :=
    ArithmeticFunction.isMultiplicative_sigma.map_one
  have hp1 : ArithmeticFunction.dedekindPsi 1 = 1 :=
    ArithmeticFunction.isMultiplicative_dedekindPsi.map_one
  refine ⟨le_rfl, Nat.le_floor (by norm_num), ?_⟩
  rw [hs1, hp1]
  norm_num

/-- Boundary witness for `smallIterPsiSet`: for `k ≥ 2` and `c = 1 / 2`,
`smallIterPsiSet k (1 / 2) x` is empty since `n ≤ ψ^[k](n)` for every `n : ℕ`. -/
theorem smallIterPsiSet_half_eq_empty {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    smallIterPsiSet k (1 / 2) x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rw [mem_smallIterPsiSet] at hn
  have hiter : n ≤ (ArithmeticFunction.dedekindPsi^[k]) n :=
    (self_le_dedekindPsi n).trans
      ((self_le_dedekindPsi (ArithmeticFunction.dedekindPsi n)).trans
        (dedekindPsi_iterate_two_le hk n))
  have hcast : (n : ℝ) ≤ ((ArithmeticFunction.dedekindPsi^[k]) n : ℝ) := by exact_mod_cast hiter
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
  linarith [hn.2.2]

end Witnesses

end Papers.arxiv_2608_19972
