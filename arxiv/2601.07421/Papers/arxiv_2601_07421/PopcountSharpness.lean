module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "Resolution of Erdős
   Problem #728: a writeup of Aristotle's Lean proof", arXiv:2601.07421,
   https://arxiv.org/abs/2601.07421. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2601_07421.ValuationReduction

import PaperLib.Data.Nat.RadixCarry
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Sharpness of the Logarithmic Interval Product Threshold via Binary Popcount

This module formalizes Proposition 1 of
`main.tex`, showing that the threshold `c < 1 / (2 * log 2)` in
Corollary  is optimal, proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `kappa_two_eq_popcount`: identification `kappa 2 m = m.popcount` of the `2`-adic valuation of
  the central binomial coefficient `(2 * m).choose m` with binary Hamming weight.
* `hasAsymptoticDensity_popcount_gt_half_add_mul_log_two`: upper-tail zero-density theorem for
  `m.popcount > (1 / 2 + ε) * log_2 m` via uniform binary expansion on `Fin (2 ^ L)` and the
  multiplicative Chernoff bound for `Bin(L, 1 / 2)`.
* `hasAsymptoticDensity_popcount_le_half_add_mul_log_two`: density-`1` complement bound
  `m.popcount ≤ (1 / 2 + ε) * log_2 m`.
* `hasAsymptoticDensity_not_prod_Icc_dvd_central_binom`: sharpness result showing that for every
  `c > 1 / (2 * log 2)`, the non-divisibility `(m + 1) ... (m + ⌊c * log m⌋) ∤ (2 * m).choose m`
  holds on a set of natural numbers of asymptotic density `1`.

## Source correspondence

* `main.tex`:
  * Section `Appendix: beyond this proof`, Proposition  (lines 1097–1119):
    * `ν_2((2m).choose m) = s_2(m)` — `kappa_two_eq_popcount`
    * `s_2(m) ≤ (1 / 2 + ε) log_2 m` on density `1` —
      `hasAsymptoticDensity_popcount_gt_half_add_mul_log_two`,
      `hasAsymptoticDensity_popcount_le_half_add_mul_log_two`
    * Proposition  — `hasAsymptoticDensity_not_prod_Icc_dvd_central_binom`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07421

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Nat Topology

/-! ### Binary Valuation of Central Binomial Coefficients -/

/-- The `2`-adic valuation of `(2 * m).choose m` equals the binary popcount `m.popcount`. -/
theorem kappa_two_eq_popcount (m : ℕ) : kappa 2 m = m.popcount := by
  have h := Nat.popcount_add_add_factorization_choose_two m m
  rw [← Nat.two_mul m, Nat.popcount_two_mul] at h
  rw [kappa_def]
  omega

/-! ### Uniform Binary Expansions and Binomial Popcount Law -/

private lemma radixField_two_one_eq_ite_testBit (n i : ℕ) :
    Nat.radixField 2 1 n i = if n.testBit i then 1 else 0 := by
  rw [Nat.radixField_two]
  have hlt : Nat.bitField 1 n i < 2 := by
    simpa only [pow_one] using Nat.bitField_lt 1 n i
  have hbit : (Nat.bitField 1 n i).testBit 0 = n.testBit i := by
    simpa using Nat.testBit_bitField 1 n i 0
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
  · have hb : Nat.bitField 1 n i = 0 := Nat.lt_one_iff.mp h0
    rw [hb] at hbit ⊢
    simp [← hbit]
  · rw [h1] at hbit ⊢
    simp [← hbit]

private lemma popcount_eq_sum_radixField_of_lt_two_pow {L n : ℕ} (hn : n < 2 ^ L) :
    n.popcount = ∑ i : Fin L, Nat.radixField 2 1 n i.val := by
  rw [Nat.popcount_eq_card_filter_range]
  have hfilt :
      (Finset.range n).filter (fun i ↦ n.testBit i = true) =
        (Finset.range L).filter (fun i ↦ n.testBit i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, htest⟩
      refine ⟨?_, htest⟩
      by_contra hge
      have hle : L ≤ i := Nat.le_of_not_lt hge
      have hpow : n < 2 ^ i := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hle)
      have hfalse := Nat.testBit_lt_two_pow hpow
      rw [htest] at hfalse
      contradiction
    · rintro ⟨_, htest⟩
      refine ⟨?_, htest⟩
      by_contra hge
      have hle : n ≤ i := Nat.le_of_not_lt hge
      have hpow : n < 2 ^ i := lt_of_lt_of_le n.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide) hle)
      have hfalse := Nat.testBit_lt_two_pow hpow
      rw [htest] at hfalse
      contradiction
  rw [hfilt, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [radixField_two_one_eq_ite_testBit]

private noncomputable def halfUnit : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private lemma halfUnit_coe : (halfUnit : ℝ) = 1 / 2 := rfl

private def finTwoPowEquivFun (L : ℕ) : Fin (2 ^ L) ≃ (Fin L → Fin 2) :=
  (finCongr (by ring : 2 ^ L = 2 ^ (1 * L))).trans
    ((Nat.radixFieldEquiv Nat.two_pos 1 L).trans
      (Equiv.piCongrRight fun _ ↦ finCongr (pow_one 2)))

private lemma val_finTwoPowEquivFun (L : ℕ) (r : Fin (2 ^ L)) (i : Fin L) :
    (finTwoPowEquivFun L r i).val = Nat.radixField 2 1 r.val i.val := by
  simp [finTwoPowEquivFun]

private lemma uniformOn_finFun_eq_pi (L : ℕ) :
    uniformOn (Set.univ : Set (Fin L → Fin 2)) =
      Measure.pi (fun _ : Fin L ↦ uniformOn (Set.univ : Set (Fin 2))) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [Measure.pi_singleton]
  have hcoord : ∀ i : Fin L, uniformOn (Set.univ : Set (Fin 2)) {x i} = (2 : ℝ≥0∞)⁻¹ := by
    intro i
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]

private lemma map_val_uniformOn_finTwo_eq_bernoulli :
    (uniformOn (Set.univ : Set (Fin 2))).map (Fin.val : Fin 2 → ℕ) = Ber((1 : ℕ), 0, halfUnit) := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton n)]
  rcases eq_or_ne n 0 with rfl | hn0
  · have hpre : (Fin.val : Fin 2 → ℕ) ⁻¹' {0} = ({(0 : Fin 2)} : Set (Fin 2)) := by
      ext x; fin_cases x <;> simp
    rw [hpre, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    rw [bernoulliMeasure_apply_of_notMem_of_mem halfUnit (measurableSet_singleton 0)
      (by simp) rfl]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    simp [halfUnit_coe]
    norm_num
  · rcases eq_or_ne n 1 with rfl | hn1
    · have hpre : (Fin.val : Fin 2 → ℕ) ⁻¹' {1} = ({(1 : Fin 2)} : Set (Fin 2)) := by
        ext x; fin_cases x <;> simp
      rw [hpre, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      rw [bernoulliMeasure_apply_of_mem_of_notMem halfUnit (measurableSet_singleton 1)
        rfl (by simp)]
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
      simp [halfUnit_coe]
    · have hpre : (Fin.val : Fin 2 → ℕ) ⁻¹' {n} = (∅ : Set (Fin 2)) := by
        ext x; fin_cases x <;> simp [hn0.symm, hn1.symm]
      rw [hpre, measure_empty, bernoulliMeasure_apply_of_notMem_of_notMem halfUnit
        (measurableSet_singleton n) (by simp [hn1.symm]) (by simp [hn0.symm])]

private lemma hasLaw_popcount_uniformOn (L : ℕ) :
    HasLaw (fun r : Fin (2 ^ L) ↦ r.val.popcount) Bin(L, halfUnit)
      (uniformOn (Set.univ : Set (Fin (2 ^ L)))) := by
  let μ : Fin L → Measure (Fin 2) := fun _ ↦ uniformOn (Set.univ : Set (Fin 2))
  let Pπ : Measure (Fin L → Fin 2) := Measure.pi μ
  have he :
      (uniformOn (Set.univ : Set (Fin (2 ^ L)))).map (finTwoPowEquivFun L) = Pπ := by
    rw [Equiv.map_uniformOn_univ (finTwoPowEquivFun L), uniformOn_finFun_eq_pi]
  have hcoord : ∀ i : Fin L,
      HasLaw (fun x : Fin L → Fin 2 ↦ (x i).val) Ber((1 : ℕ), 0, halfUnit) Pπ := by
    intro i
    have heval : HasLaw (fun x : Fin L → Fin 2 ↦ x i) (μ i) Pπ :=
      (measurePreserving_eval μ i).hasLaw
    have hval : HasLaw (Fin.val : Fin 2 → ℕ) Ber((1 : ℕ), 0, halfUnit) (μ i) :=
      ⟨Measurable.of_discrete.aemeasurable, map_val_uniformOn_finTwo_eq_bernoulli⟩
    simpa only [Function.comp_def] using hval.comp heval
  have hindep_base : iIndepFun (fun i (x : Fin L → Fin 2) ↦ x i) Pπ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hindep : iIndepFun (fun i (x : Fin L → Fin 2) ↦ (x i).val) Pπ := by
    simpa only [Function.comp_def] using
      hindep_base.comp (fun _ ↦ (Fin.val : Fin 2 → ℕ)) (fun _ ↦ Measurable.of_discrete)
  have hsum :
      HasLaw (fun x : Fin L → Fin 2 ↦ ∑ i : Fin L, (x i).val) Bin(L, halfUnit) Pπ := by
    simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      hindep hcoord
  have heLaw : HasLaw (finTwoPowEquivFun L) Pπ (uniformOn (Set.univ : Set (Fin (2 ^ L)))) :=
    ⟨Measurable.of_discrete.aemeasurable, he⟩
  have hcomp :
      (fun r : Fin (2 ^ L) ↦ r.val.popcount) =
        (fun x : Fin L → Fin 2 ↦ ∑ i : Fin L, (x i).val) ∘ (finTwoPowEquivFun L) := by
    funext r
    simp only [Function.comp_def, val_finTwoPowEquivFun]
    exact popcount_eq_sum_radixField_of_lt_two_pow r.isLt
  rw [hcomp]
  exact hsum.comp heLaw

/-! ### Upper-Tail and Complement Density Bounds for `popcount` -/

private lemma real_log_le_two_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hsq : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hlog : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
  calc
    Real.log x = Real.log ((Real.sqrt x) ^ 2) := by rw [← hsq]
    _ = 2 * Real.log (Real.sqrt x) := Real.log_pow _ 2
    _ ≤ 2 * Real.sqrt x := by linarith

private lemma real_log_le_two_mul_div_of_sq_le {x : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hxK : (K : ℝ) ^ 2 ≤ x) :
    Real.log x ≤ 2 * x / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hx1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
      exact_mod_cast Nat.one_le_pow 2 K hK
    exact h1.trans hxK
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq hK_pos.le]
    exact Real.sqrt_le_sqrt hxK
  have hmul : (K : ℝ) * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
    mul_le_mul_of_nonneg_right hK_le_sqrt (Real.sqrt_nonneg x)
  rw [Real.mul_self_sqrt (by linarith)] at hmul
  have hdiv : Real.sqrt x ≤ x / (K : ℝ) := (le_div_iff₀' hK_pos).mpr hmul
  calc
    Real.log x ≤ 2 * Real.sqrt x := real_log_le_two_mul_sqrt hx1
    _ ≤ 2 * (x / (K : ℝ)) := by linarith
    _ = 2 * x / (K : ℝ) := by ring

private lemma log_div_log_two_ge_of_div_le {N L m : ℕ} (hNL : L ≤ N) (hL : 1 ≤ L)
    (hm_lo : N / L ≤ m) (hpow : 2 ^ (L - 1) ≤ N) :
    (L : ℝ) - 2 - Real.log (L : ℝ) / Real.log 2 ≤ Real.log (m : ℝ) / Real.log 2 := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hdiv_pos : 1 ≤ N / L := Nat.div_pos hNL hL
  have hm_pos_nat : 1 ≤ m := hdiv_pos.trans hm_lo
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_nat
  have hN_pos_nat : 1 ≤ N := hL.trans hNL
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
  have hN_lt_mul : N < L * (N / L + 1) := by
    have hdm := Nat.div_add_mod N L
    have hrem := Nat.mod_lt N hL
    nlinarith
  have hN_lt_two_mul : N < 2 * L * m := by
    have h1 : N / L + 1 ≤ 2 * m := by omega
    calc
      N < L * (N / L + 1) := hN_lt_mul
      _ ≤ L * (2 * m) := Nat.mul_le_mul_left L h1
      _ = 2 * L * m := by ring
  have hN_lt_real : (N : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) := by exact_mod_cast hN_lt_two_mul.le
  have hlog_N_le : Real.log (N : ℝ) ≤ Real.log 2 + Real.log (L : ℝ) + Real.log (m : ℝ) := by
    calc
      Real.log (N : ℝ) ≤ Real.log (2 * (L : ℝ) * (m : ℝ)) :=
        Real.log_le_log hN_pos hN_lt_real
      _ = Real.log (2 * (L : ℝ)) + Real.log (m : ℝ) :=
        Real.log_mul (by positivity) hm_pos.ne'
      _ = Real.log 2 + Real.log (L : ℝ) + Real.log (m : ℝ) := by
        rw [Real.log_mul (by norm_num) hL_pos.ne']
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_real : ((2 : ℝ) ^ (L - 1)) ≤ (N : ℝ) := by exact_mod_cast hpow
  have hlog_pow : ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    calc
      ((L - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (L - 1)) :=
        (Real.log_pow 2 (L - 1)).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hpow_real
  have hL_sub : (L : ℝ) - 1 ≤ Real.log (N : ℝ) / Real.log 2 := by
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub hL, Nat.cast_one]
    rw [← hcast]
    exact (le_div_iff₀ hlog2_pos).mpr hlog_pow
  have hdiv_log :
      Real.log (N : ℝ) / Real.log 2 ≤
        1 + Real.log (L : ℝ) / Real.log 2 + Real.log (m : ℝ) / Real.log 2 := by
    have h1 := div_le_div_of_nonneg_right hlog_N_le hlog2_pos.le
    have hrw : (Real.log 2 + Real.log (L : ℝ) + Real.log (m : ℝ)) / Real.log 2 =
        1 + Real.log (L : ℝ) / Real.log 2 + Real.log (m : ℝ) / Real.log 2 := by
      have hne := hlog2_pos.ne'
      field_simp
    rwa [hrw] at h1
  linarith

private lemma tendsto_nat_log_add_one_atTop :
    Tendsto (fun N : ℕ ↦ Nat.log 2 N + 1) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨2 ^ M, fun N hN ↦ ?_⟩
  have hle := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  omega

/-- Upper-tail density zero for `popcount`: for every `ε > 0`, the set of natural numbers
`m ≥ 2` with `m.popcount > (1 / 2 + ε) * (Real.log m / Real.log 2)` has asymptotic density `0`. -/
theorem hasAsymptoticDensity_popcount_gt_half_add_mul_log_two {ε : ℝ} (hε : 0 < ε) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 2 ≤ m ∧ (m.popcount : ℝ) > (1 / 2 + ε) * (Real.log m / Real.log 2)} 0 := by
  classical
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  let B : Set ℕ :=
    {m : ℕ | 2 ≤ m ∧ (m.popcount : ℝ) > (1 / 2 + ε) * (Real.log m / Real.log 2)}
  let η : ℝ := ε / (1 + 2 * ε)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hη_pos : 0 < η := by positivity
  have hη_lt_one : η < 1 := by
    dsimp [η]
    rw [div_lt_one (by linarith)]
    linarith
  have hcoeff_eq : (1 + ε) * (1 / 2 : ℝ) = (1 / 2 + ε) * (1 - η) := by
    dsimp [η]
    have hden : (1 + 2 * ε : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (4 / (η * Real.log 2))
  have hK_pos : 1 ≤ K := by
    by_contra hK0
    have hKz : K = 0 := by omega
    rw [hKz, Nat.cast_zero] at hK_gt
    have hpos : (0 : ℝ) < 4 / (η * Real.log 2) := by positivity
    linarith
  obtain ⟨M₂, hM₂_gt⟩ := exists_nat_gt (4 / η)
  let L₀ : ℕ := max (K ^ 2) (max M₂ 2)
  have hK_bound : 2 / ((K : ℝ) * Real.log 2) ≤ η / 2 := by
    have hK_real : 4 / (η * Real.log 2) < K := hK_gt
    have h1 : 4 < (K : ℝ) * (η * Real.log 2) := (div_lt_iff₀ (by positivity)).mp hK_real
    rw [div_le_iff₀ (by positivity)]
    linarith
  let c₀ : ℝ := (1 / 2 : ℝ) * ε ^ 2 / (2 + 2 * ε / 3)
  have hc₀_pos : 0 < c₀ := by positivity
  let bound : ℕ → ℝ := fun N ↦ 1 / ((Nat.log 2 N + 1 : ℕ) : ℝ) +
    2 * Real.exp (-c₀ * ((Nat.log 2 N + 1 : ℕ) : ℝ))
  have hbound_zero : Tendsto bound atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 / ((Nat.log 2 N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp tendsto_nat_log_add_one_atTop
    have h2 :
        Tendsto (fun N : ℕ ↦ 2 * Real.exp (-c₀ * ((Nat.log 2 N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hcast :
          Tendsto (fun N : ℕ ↦ ((Nat.log 2 N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp tendsto_nat_log_add_one_atTop
      have hneg :
          Tendsto (fun N : ℕ ↦ -c₀ * ((Nat.log 2 N + 1 : ℕ) : ℝ)) atTop atBot := by
        simpa only [Function.comp_def, neg_mul] using
          Filter.tendsto_neg_atTop_atBot.comp (hcast.const_mul_atTop hc₀_pos)
      have hexp :
          Tendsto (fun N : ℕ ↦ Real.exp (-c₀ * ((Nat.log 2 N + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa only [mul_zero] using hexp.const_mul 2
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦
    ProbabilityTheory.natInitialDensity_nonneg B N) ?_ hbound_zero
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ L₀, fun N hN ↦ ?_⟩
  let L : ℕ := Nat.log 2 N + 1
  have hL_ge : L₀ ≤ L := by
    have hle := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
    dsimp [L]
    omega
  have hL_pos : 1 ≤ L := by dsimp [L]; omega
  have hN_pos : 1 ≤ N := by
    have h1 : 1 ≤ 2 ^ L₀ := Nat.one_le_two_pow
    omega
  have hL_le_N : L ≤ N := by
    have hpow_le := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlt_pow := (Nat.log 2 N).lt_two_pow_self
    dsimp [L]
    omega
  have hN_lt_pow : N < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hpow_le_N : 2 ^ (L - 1) ≤ N := by
    have hsub : L - 1 = Nat.log 2 N := by dsimp [L]
    rw [hsub]
    exact Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hpow_le_twoN : 2 ^ L ≤ 2 * N := by
    have hL1 : L = (L - 1) + 1 := by omega
    have hpow_eq : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [hL1]
      rw [pow_succ']
    rw [hpow_eq]
    exact Nat.mul_le_mul_left 2 hpow_le_N
  have hL_eta : 2 + Real.log (L : ℝ) / Real.log 2 ≤ η * (L : ℝ) := by
    have hsq : (K : ℝ) ^ 2 ≤ (L : ℝ) := by
      have : K ^ 2 ≤ L := (le_max_left _ _).trans hL_ge
      exact_mod_cast this
    have hlogL : Real.log (L : ℝ) ≤ 2 * (L : ℝ) / (K : ℝ) :=
      real_log_le_two_mul_div_of_sq_le hK_pos hsq
    have hterm1 : Real.log (L : ℝ) / Real.log 2 ≤ (η / 2) * (L : ℝ) := by
      calc
        Real.log (L : ℝ) / Real.log 2
            ≤ (2 * (L : ℝ) / (K : ℝ)) / Real.log 2 :=
              div_le_div_of_nonneg_right hlogL hlog2_pos.le
        _ = (2 / ((K : ℝ) * Real.log 2)) * (L : ℝ) := by ring
        _ ≤ (η / 2) * (L : ℝ) :=
              mul_le_mul_of_nonneg_right hK_bound (Nat.cast_nonneg L)
    have hL_ge_M₂ : (M₂ : ℝ) ≤ (L : ℝ) := by
      have : M₂ ≤ L := ((le_max_left M₂ 2).trans (le_max_right _ _)).trans hL_ge
      exact_mod_cast this
    have hterm2 : (2 : ℝ) ≤ (η / 2) * (L : ℝ) := by
      have h1 : 4 < η * (M₂ : ℝ) := (div_lt_iff₀' hη_pos).mp hM₂_gt
      have h2 : η * (M₂ : ℝ) ≤ η * (L : ℝ) := mul_le_mul_of_nonneg_left hL_ge_M₂ hη_pos.le
      linarith
    linarith
  let E : Set (Fin (2 ^ L)) :=
    {r : Fin (2 ^ L) | (1 + ε) * ((halfUnit : ℝ) * (L : ℝ)) ≤ (r.val.popcount : ℝ)}
  have hm_tail : ∀ m, N / L ≤ m → m ∈ B → ∀ hm : m < 2 ^ L, (⟨m, hm⟩ : Fin (2 ^ L)) ∈ E := by
    intro m hm_lo hm_B _
    have hlogm := log_div_log_two_ge_of_div_le hL_le_N hL_pos hm_lo hpow_le_N
    have hlogm_eta : (1 - η) * (L : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
      linarith
    have hmul :
        (1 / 2 + ε) * ((1 - η) * (L : ℝ)) ≤
          (1 / 2 + ε) * (Real.log (m : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogm_eta (by linarith)
    have hgt : (1 / 2 + ε) * (Real.log (m : ℝ) / Real.log 2) < (m.popcount : ℝ) := hm_B.2
    dsimp [E]
    rw [halfUnit_coe]
    calc
      (1 + ε) * ((1 / 2 : ℝ) * (L : ℝ)) = ((1 + ε) * (1 / 2 : ℝ)) * (L : ℝ) := by ring
      _ = ((1 / 2 + ε) * (1 - η)) * (L : ℝ) := by rw [hcoeff_eq]
      _ = (1 / 2 + ε) * ((1 - η) * (L : ℝ)) := by ring
      _ ≤ (m.popcount : ℝ) := hmul.trans hgt.le
  let sTail : Finset ℕ := (Finset.range N).filter fun m ↦ N / L ≤ m ∧ m ∈ B
  let sHead : Finset ℕ := (Finset.range N).filter fun m ↦ m < N / L ∧ m ∈ B
  have hcount_split : ProbabilityTheory.natInitialCount B N ≤ sHead.card + sTail.card := by
    rw [ProbabilityTheory.natInitialCount_eq_card_filter]
    have hsub : (Finset.range N).filter (· ∈ B) ⊆ sHead ∪ sTail := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      simp only [Finset.mem_union, sHead, sTail, Finset.mem_filter, Finset.mem_range]
      by_cases hlt : m < N / L
      · exact Or.inl ⟨hm.1, hlt, hm.2⟩
      · exact Or.inr ⟨hm.1, Nat.le_of_not_lt hlt, hm.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le sHead sTail)
  have hhead_le : sHead.card ≤ N / L := by
    have hsub : sHead ⊆ Finset.range (N / L) := by
      intro m hm
      simp only [sHead, Finset.mem_filter, Finset.mem_range] at hm
      exact Finset.mem_range.mpr hm.2.1
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (N / L))
  let sEvt : Finset (Fin (2 ^ L)) := Finset.univ.filter fun r ↦ r ∈ E
  have htail_le : sTail.card ≤ sEvt.card := by
    refine Finset.card_le_card_of_injOn
      (fun m ↦ if hm : m < 2 ^ L then ⟨m, hm⟩ else ⟨0, Nat.two_pow_pos L⟩)
      (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    · simp only [sTail, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hm
      have hm_lt : m < 2 ^ L := hm.1.trans hN_lt_pow
      dsimp only
      split_ifs
      simp only [sEvt, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hm_tail m hm.2.1 hm.2.2 hm_lt
    · simp only [sTail, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hm₁ hm₂
      have hm₁_lt : m₁ < 2 ^ L := hm₁.1.trans hN_lt_pow
      have hm₂_lt : m₂ < 2 ^ L := hm₂.1.trans hN_lt_pow
      dsimp only at heq
      split_ifs at heq
      simp only [Fin.mk.injEq] at heq
      exact heq
  have hchernoff :=
    ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial
      (hasLaw_popcount_uniformOn L) hε.le
  have hprob_eq :
      (uniformOn (Set.univ : Set (Fin (2 ^ L)))).real E = (sEvt.card : ℝ) / ((2 ^ L : ℕ) : ℝ) := by
    have hset : E = (sEvt : Set (Fin (2 ^ L))) := by
      ext r
      simp [sEvt]
    rw [hset, Finset.uniformOn_univ_real_finset, Fintype.card_fin]
  have hsEvt_real : (sEvt.card : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-c₀ * (L : ℝ)) := by
    have hpow_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos L)
    rw [hprob_eq, div_le_iff₀' hpow_pos] at hchernoff
    have hexp_eq :
        Real.exp (-((halfUnit : ℝ) * (L : ℝ)) * ε ^ 2 / (2 + 2 * ε / 3)) =
          Real.exp (-c₀ * (L : ℝ)) := by
      rw [halfUnit_coe]
      congr 1
      dsimp [c₀]
      ring
    rw [hexp_eq] at hchernoff
    have h2N : ((2 ^ L : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hpow_le_twoN
    calc
      (sEvt.card : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) * Real.exp (-c₀ * (L : ℝ)) := hchernoff
      _ ≤ (2 * (N : ℝ)) * Real.exp (-c₀ * (L : ℝ)) :=
        mul_le_mul_of_nonneg_right h2N (Real.exp_pos _).le
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hL_real_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hdiv_real : ((N / L : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (L : ℝ) := by
    have hmul : ((N / L : ℕ) : ℝ) * (L : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N L
    have h1 : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := (le_div_iff₀ hL_real_pos).mpr hmul
    calc
      ((N / L : ℕ) : ℝ) / (N : ℝ) ≤ ((N : ℝ) / (L : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right h1 hN_real_pos.le
      _ = 1 / (L : ℝ) := by
        have hN_ne := hN_real_pos.ne'
        field_simp
  have hcount_real :
      (ProbabilityTheory.natInitialCount B N : ℝ) ≤
        ((N / L : ℕ) : ℝ) + 2 * (N : ℝ) * Real.exp (-c₀ * (L : ℝ)) := by
    have hc1 :
        (ProbabilityTheory.natInitialCount B N : ℝ) ≤ (sHead.card : ℝ) + (sTail.card : ℝ) := by
      exact_mod_cast hcount_split
    have hc2 : (sHead.card : ℝ) ≤ ((N / L : ℕ) : ℝ) := by exact_mod_cast hhead_le
    have hc3 : (sTail.card : ℝ) ≤ (sEvt.card : ℝ) := by exact_mod_cast htail_le
    linarith
  rw [ProbabilityTheory.natInitialDensity_def]
  calc
    (ProbabilityTheory.natInitialCount B N : ℝ) / (N : ℝ)
        ≤ (((N / L : ℕ) : ℝ) + 2 * (N : ℝ) * Real.exp (-c₀ * (L : ℝ))) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcount_real hN_real_pos.le
    _ = ((N / L : ℕ) : ℝ) / (N : ℝ) + 2 * Real.exp (-c₀ * (L : ℝ)) := by
          have hN_ne := hN_real_pos.ne'
          field_simp
    _ ≤ 1 / (L : ℝ) + 2 * Real.exp (-c₀ * (L : ℝ)) := by linarith

/-- Complement density-`1` bound for `popcount`: for every `ε > 0`, the set of natural numbers
`m ≥ 2` with `m.popcount ≤ (1 / 2 + ε) * (Real.log m / Real.log 2)` has asymptotic density `1`. -/
theorem hasAsymptoticDensity_popcount_le_half_add_mul_log_two {ε : ℝ} (hε : 0 < ε) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 2 ≤ m ∧ (m.popcount : ℝ) ≤ (1 / 2 + ε) * (Real.log m / Real.log 2)} 1 := by
  let S : Set ℕ :=
    {m : ℕ | 2 ≤ m ∧ (m.popcount : ℝ) ≤ (1 / 2 + ε) * (Real.log m / Real.log 2)}
  let B : Set ℕ :=
    {m : ℕ | 2 ≤ m ∧ (m.popcount : ℝ) > (1 / 2 + ε) * (Real.log m / Real.log 2)}
  let F : Set ℕ := {m : ℕ | m < 2}
  have hB : ProbabilityTheory.HasAsymptoticDensity B 0 :=
    hasAsymptoticDensity_popcount_gt_half_add_mul_log_two hε
  have hF : ProbabilityTheory.HasAsymptoticDensity F 0 :=
    (Set.finite_lt_nat 2).hasAsymptoticDensity_zero
  have hdisj : Disjoint F B := by
    rw [Set.disjoint_left]
    intro m hmF hmB
    have hlt : m < 2 := hmF
    have hge : 2 ≤ m := hmB.1
    omega
  have hcompl : Sᶜ = F ∪ B := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, S, F, B, gt_iff_lt, not_and,
      not_le]
    constructor
    · intro h
      by_cases h2 : 2 ≤ m
      · exact Or.inr ⟨h2, h h2⟩
      · exact Or.inl (Nat.lt_of_not_le h2)
    · rintro (hlt | ⟨_, hgt⟩) h2
      · omega
      · exact hgt
  have hSc : ProbabilityTheory.HasAsymptoticDensity Sᶜ 0 := by
    rw [hcompl]
    simpa only [add_zero] using hF.union_disjoint hdisj hB
  simpa only [compl_compl, sub_zero] using hSc.compl

/-! ### Sharpness of Corollary  -/

/-- Optimality of the constant `1 / (2 * log 2)`: for any
`c > 1 / (2 * Real.log 2)`, the consecutive product `∏ i ∈ Icc 1 ⌊c * Real.log m⌋₊, (m + i)`
fails to divide `(2 * m).choose m` on a set of natural numbers with asymptotic density `1`. -/
theorem hasAsymptoticDensity_not_prod_Icc_dvd_central_binom {c : ℝ}
    (hc : 1 / (2 * Real.log 2) < c) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | ¬ (∏ i ∈ Finset.Icc 1 ⌊c * Real.log m⌋₊, (m + i) ∣ (2 * m).choose m)} 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_mul : 1 / 2 < c * Real.log 2 := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * Real.log 2)).mp hc
    linarith
  have hc_pos : 0 < c := by nlinarith
  let ε : ℝ := (c * Real.log 2 - 1 / 2) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hc_eq : c * Real.log 2 = 1 / 2 + 3 * ε := by dsimp [ε]; ring
  let B : Set ℕ :=
    {m : ℕ | 2 ≤ m ∧ (m.popcount : ℝ) > (1 / 2 + ε) * (Real.log m / Real.log 2)}
  have hB : ProbabilityTheory.HasAsymptoticDensity B 0 :=
    hasAsymptoticDensity_popcount_gt_half_add_mul_log_two hε
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (2 / ε)
  have hK_pos : 1 ≤ K := by
    by_contra hK0
    have hKz : K = 0 := by omega
    rw [hKz, Nat.cast_zero] at hK_gt
    have : 0 < 2 / ε := by positivity
    linarith
  have hK_bound : 2 / (K : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)]
    have h1 := (div_lt_iff₀ hε).mp hK_gt
    linarith
  let x₀ : ℝ := max (max ((K : ℝ) ^ 2) 1)
    (max ((2 * Real.log 2 + Real.log c + 1) / ε) (1 / c))
  let m₀ : ℕ := max (Nat.ceil (Real.exp x₀) + 1) 2
  let S : Set ℕ :=
    {m : ℕ | ¬ (∏ i ∈ Finset.Icc 1 ⌊c * Real.log m⌋₊, (m + i) ∣ (2 * m).choose m)}
  let F : Set ℕ := {m : ℕ | m < m₀}
  have hSc_sub : Sᶜ ⊆ F ∪ B := by
    intro m hm
    by_cases hm_lt : m < m₀
    · exact Or.inl hm_lt
    · refine Or.inr ?_
      have hm_ge : m₀ ≤ m := Nat.le_of_not_lt hm_lt
      have hm2 : 2 ≤ m := (le_max_right _ 2).trans hm_ge
      have hceil_le : Real.exp x₀ ≤ (m : ℝ) := by
        have h1 : Nat.ceil (Real.exp x₀) ≤ m :=
          (Nat.le_succ _).trans ((le_max_left _ 2).trans hm_ge)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hx_ge : x₀ ≤ Real.log (m : ℝ) := by
        rw [← Real.log_exp x₀]
        exact Real.log_le_log (Real.exp_pos x₀) hceil_le
      let x : ℝ := Real.log (m : ℝ)
      have hx_sq : (K : ℝ) ^ 2 ≤ x :=
        ((le_max_left _ 1).trans (le_max_left _ _)).trans hx_ge
      have hx1 : 1 ≤ x :=
        ((le_max_right ((K : ℝ) ^ 2) 1).trans (le_max_left _ _)).trans hx_ge
      have hx_eps : (2 * Real.log 2 + Real.log c + 1) / ε ≤ x :=
        ((le_max_left _ (1 / c)).trans (le_max_right _ _)).trans hx_ge
      have hx_c : 1 / c ≤ x :=
        ((le_max_right _ (1 / c)).trans (le_max_right _ _)).trans hx_ge
      have hcx_ge_one : 1 ≤ c * x := by
        have h1 := mul_le_mul_of_nonneg_left hx_c hc_pos.le
        rwa [mul_one_div_cancel hc_pos.ne'] at h1
      let k : ℕ := ⌊c * x⌋₊
      have hk_pos : 1 ≤ k := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hcx_ge_one)
      have hk_dvd : k ! ∣ (2 * m).choose m := by
        have hm_dvd : ∏ i ∈ Finset.Icc 1 k, (m + i) ∣ (2 * m).choose m := by
          simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, S, k, x] using hm
        rw [prod_Icc_add_eq_choose_mul_factorial] at hm_dvd
        exact (dvd_mul_left k ! ((m + k).choose k)).trans hm_dvd
      have hfac_le : (k !).factorization 2 ≤ m.popcount := by
        have hc_ne : (2 * m).choose m ≠ 0 := Nat.choose_ne_zero (by omega : m ≤ 2 * m)
        have hle := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero k) hc_ne).mpr hk_dvd 2
        simpa only [← kappa_def, kappa_two_eq_popcount] using hle
      have hleg := Nat.factorization_factorial_two_add_popcount k
      have hpop_k := Nat.popcount_le_log_succ k
      have hk_le_pop : k ≤ m.popcount + Nat.log 2 k + 1 := by omega
      have hk_gt_real : c * x - 1 < (k : ℝ) := by
        have := Nat.lt_floor_add_one (c * x)
        linarith
      have hk_le_real : (k : ℝ) ≤ c * x := Nat.floor_le (by linarith)
      have hlogk_le : (Nat.log 2 k : ℝ) ≤ Real.log (c * x) / Real.log 2 := by
        have hpow_k : ((2 : ℝ) ^ (Nat.log 2 k)) ≤ (k : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
        have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
        have h1 : ((Nat.log 2 k : ℕ) : ℝ) * Real.log 2 ≤ Real.log (c * x) := by
          calc
            ((Nat.log 2 k : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 k)) :=
              (Real.log_pow 2 (Nat.log 2 k)).symm
            _ ≤ Real.log (k : ℝ) := Real.log_le_log (by positivity) hpow_k
            _ ≤ Real.log (c * x) := Real.log_le_log hk_pos_real hk_le_real
        exact (le_div_iff₀ hlog2_pos).mpr h1
      have hlogx_lt : Real.log x < ε * x := by
        have h1 := real_log_le_two_mul_div_of_sq_le hK_pos hx_sq
        have h2 : 2 * x / (K : ℝ) < ε * x := by
          have : 2 * x / (K : ℝ) = (2 / (K : ℝ)) * x := by ring
          rw [this]
          exact mul_lt_mul_of_pos_right hK_bound (by linarith)
        exact h1.trans_lt h2
      have hlog_cx_lt : 2 * Real.log 2 + Real.log (c * x) < 2 * ε * x := by
        rw [Real.log_mul hc_pos.ne' (by linarith)]
        have h1 : 2 * Real.log 2 + Real.log c < ε * x := by
          have := (div_le_iff₀ hε).mp hx_eps
          linarith
        linarith
      have hdiv_lt : 2 + Real.log (c * x) / Real.log 2 < 2 * ε * (x / Real.log 2) := by
        have h1 := div_lt_div_of_pos_right hlog_cx_lt hlog2_pos
        have hL : (2 * Real.log 2 + Real.log (c * x)) / Real.log 2 =
            2 + Real.log (c * x) / Real.log 2 := by
          have hne := hlog2_pos.ne'
          field_simp
        have hR : 2 * ε * x / Real.log 2 = 2 * ε * (x / Real.log 2) := by ring
        rwa [hL, hR] at h1
      have hm_pop_cast : (k : ℝ) - (Nat.log 2 k : ℝ) - 1 ≤ (m.popcount : ℝ) := by
        have hcast : (k : ℝ) ≤ (m.popcount : ℝ) + (Nat.log 2 k : ℝ) + 1 := by
          exact_mod_cast hk_le_pop
        linarith
      have hcx_eq : c * x = (1 / 2 + 3 * ε) * (x / Real.log 2) := by
        calc
          c * x = (c * Real.log 2) * (x / Real.log 2) := by
            have hne := hlog2_pos.ne'
            field_simp
          _ = (1 / 2 + 3 * ε) * (x / Real.log 2) := by rw [hc_eq]
      refine ⟨hm2, ?_⟩
      change (1 / 2 + ε) * (x / Real.log 2) < (m.popcount : ℝ)
      linarith
  have hF : ProbabilityTheory.HasAsymptoticDensity F 0 :=
    (Set.finite_lt_nat m₀).hasAsymptoticDensity_zero
  have hB_diff : ProbabilityTheory.HasAsymptoticDensity (B \ F) 0 := by
    rw [ProbabilityTheory.hasAsymptoticDensity_iff]
    exact squeeze_zero (ProbabilityTheory.natInitialDensity_nonneg (B \ F))
      (fun N ↦ ProbabilityTheory.natInitialDensity_mono_set Set.sdiff_subset N)
      ((ProbabilityTheory.hasAsymptoticDensity_iff).mp hB)
  have hFB : ProbabilityTheory.HasAsymptoticDensity (F ∪ B) 0 := by
    have hunion : F ∪ B = F ∪ (B \ F) := (Set.union_sdiff_self).symm
    rw [hunion]
    simpa only [add_zero] using hF.union_disjoint disjoint_sdiff_self_right hB_diff
  have hSc : ProbabilityTheory.HasAsymptoticDensity Sᶜ 0 := by
    rw [ProbabilityTheory.hasAsymptoticDensity_iff]
    exact squeeze_zero (ProbabilityTheory.natInitialDensity_nonneg Sᶜ)
      (fun N ↦ ProbabilityTheory.natInitialDensity_mono_set hSc_sub N)
      ((ProbabilityTheory.hasAsymptoticDensity_iff).mp hFB)
  simpa only [compl_compl, sub_zero] using hSc.compl

end Papers.arxiv_2601_07421
