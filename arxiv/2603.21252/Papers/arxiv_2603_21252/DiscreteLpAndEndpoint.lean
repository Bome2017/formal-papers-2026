module
/-
Source paper attribution (adapted work):
- Title: "A sharp logarithmic condition for the Hardy operator on L^1(0,\infty) and \ell^1"
- Creators: Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- Source: arXiv:2603.21252 (v1), https://arxiv.org/abs/2603.21252v1
- Copyright © 2026 Samson Owusu-Ensaw, Benoît F. Sehba, and Ransford T. Tweneboanah
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
  (see Section 5 disclaimer of warranties).
- Adaptation: AI-generated Lean 4 formalization adapted from the source preprint; modifications
  consist of formalizing definitions, statements, proofs, and statement-discrepancy repairs in
  Lean 4. No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2603_21252.Defs

import PaperLib.Analysis.SequenceSpace.DiscreteHardy
import Mathlib.Analysis.PSeries

/-!
# Discrete $\ell^p$ Hardy Inequality and Endpoint $\ell^1$ Obstruction for `arXiv:2603.21252v1`

This module formalizes the discrete sequence-space bridges, the sharp $\ell^p(\mathbb{N}_+)$
Hardy inequality ($1 < p < \infty$), the endpoint $p = 1$ counterexample
$\lambda_k = \frac{1}{k(k + 1)}$, and the zero-sum necessity condition for the discrete Hardy
operator from Section 3 of Owusu-Ensaw, Sehba, and Tweneboanah (`arXiv:2603.21252v1`), strictly
inside `namespace Papers.arxiv_2603_21252`.

## Main declarations

- Sequence-space bridges: `memℓp_one_iff_summable`, `memℓp_one_iff_summable_abs`,
  `memℓp_ofReal_iff_summable_abs_rpow`, `norm_lp_one_eq_tsum`, `discreteHardyOp_eq_zero_iff`
- Discrete $\ell^p$ Hardy inequality ($1 < p < \infty$) and sharpness:
  `memℓp_and_tsum_discreteHardyOp_rpow_le`, `memℓp_discreteHardyOp`,
  `exists_tsum_discreteHardyOp_rpow_gt_of_lt`, `discreteHardyCLM`, `discreteHardyCLM_apply`,
  `norm_discreteHardyCLM`
- Endpoint $p = 1$ counterexample: `discreteHardyOp_discretePerturbSeq`,
  `hasSum_discretePerturbSeq`, `memℓp_one_discretePerturbSeq`, `tsum_discretePerturbSeq`,
  `norm_lp_discretePerturbSeq`, `not_memℓp_one_discreteHardyOp_discretePerturbSeq`
- Mean-zero necessity for $\Gamma a \in \ell^1$: `tsum_eq_zero_of_memℓp_one_discreteHardyOp`,
  `memℓp_one_discreteHardyOp_iff_eq_zero_of_nonneg`
-/

public section

namespace Papers.arxiv_2603_21252

open Filter Finset SequenceSpace
open scoped BigOperators ENNReal NNReal Topology

/-! ### Helper bridges between `ℕ+` and `ℕ` -/

private lemma mem_Icc_one_pnat_iff {k n : ℕ+} : k ∈ Finset.Icc 1 n ↔ k ≤ n := by
  rw [Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨one_le, h⟩⟩

private lemma mem_Ico_one_pnat_iff {k n : ℕ+} : k ∈ Finset.Ico 1 n ↔ k < n := by
  rw [Finset.mem_Ico]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨one_le, h⟩⟩

private lemma sum_Icc_pnat_eq_sum_range_succPNat {M : Type*} [AddCommMonoid M]
    (f : ℕ+ → M) (n : ℕ+) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ j ∈ Finset.range (n : ℕ), f j.succPNat := by
  refine (Finset.sum_bij (fun j _ ↦ j.succPNat)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Nat.succPNat_injective h)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_range] at hj
    rw [mem_Icc_one_pnat_iff, ← PNat.coe_le_coe, Nat.succPNat_coe]
    omega
  · rw [mem_Icc_one_pnat_iff, ← PNat.coe_le_coe] at hk
    refine ⟨k.natPred, ?_, PNat.succPNat_natPred k⟩
    rw [Finset.mem_range, PNat.natPred]
    have hk_pos : 0 < (k : ℕ) := k.pos
    omega

private lemma sum_Ico_pnat_eq_sum_range_succPNat {M : Type*} [AddCommMonoid M]
    (f : ℕ+ → M) (k : ℕ+) :
    ∑ n ∈ Finset.Ico 1 k, f n = ∑ j ∈ Finset.range k.natPred, f j.succPNat := by
  refine (Finset.sum_bij (fun j _ ↦ j.succPNat)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Nat.succPNat_injective h)
    (fun n hn ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_range, PNat.natPred] at hj
    rw [mem_Ico_one_pnat_iff, ← PNat.coe_lt_coe, Nat.succPNat_coe]
    have hk_pos : 0 < (k : ℕ) := k.pos
    omega
  · rw [mem_Ico_one_pnat_iff, ← PNat.coe_lt_coe] at hn
    refine ⟨n.natPred, ?_, PNat.succPNat_natPred n⟩
    rw [Finset.mem_range, PNat.natPred, PNat.natPred]
    have hn_pos : 0 < (n : ℕ) := n.pos
    omega

/-! ### 1. Sequence Space Bridge & Discrete Hardy Operator -/

/-- A 1-indexed real sequence belongs to $\ell^1(\mathbb{N}_+)$ if and only if it is
unconditionally (equivalently, absolutely) summable. -/
theorem memℓp_one_iff_summable {a : ℕ+ → ℝ} : Memℓp a 1 ↔ Summable a := by
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, summable_abs_iff]

/-- A 1-indexed real sequence belongs to $\ell^1(\mathbb{N}_+)$ if and only if the series of its
absolute values is summable. -/
theorem memℓp_one_iff_summable_abs {a : ℕ+ → ℝ} :
    Memℓp a 1 ↔ Summable (fun k : ℕ+ ↦ |a k|) :=
  memℓp_one_iff_summable.trans summable_abs_iff.symm

/-- For $1 \le p < \infty$, a 1-indexed real sequence belongs to $\ell^p(\mathbb{N}_+)$ if and only
if $\sum_{k=1}^\infty |a_k|^p < \infty$. -/
theorem memℓp_ofReal_iff_summable_abs_rpow {p : ℝ} (hp : 1 ≤ p) {a : ℕ+ → ℝ} :
    Memℓp a (ENNReal.ofReal p) ↔ Summable (fun k : ℕ+ ↦ |a k| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [hto]; exact hp0
  rw [memℓp_gen_iff hpos, hto]
  simp only [Real.norm_eq_abs]

/-- The $\ell^1$ norm of an element $x \in \ell^1(\mathbb{N}_+, \mathbb{R})$ equals
$\sum_{k=1}^\infty |x_k|$. -/
theorem norm_lp_one_eq_tsum (x : lp (fun _ : ℕ+ ↦ ℝ) 1) :
    ‖x‖ = ∑' k : ℕ+, |x k| := by
  simpa [Real.norm_eq_abs] using
    lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x

/-- A sequence is annihilated by `discreteHardyOp` if and only if it is identically zero. -/
theorem discreteHardyOp_eq_zero_iff {a : ℕ+ → ℝ} :
    (∀ n, discreteHardyOp a n = 0) ↔ ∀ k, a k = 0 := by
  refine ⟨fun h k ↦ ?_, fun h n ↦ by simp [discreteHardyOp_def, h]⟩
  have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range m, a j.succPNat = 0 := by
    intro m
    cases m with
    | zero => simp
    | succ r =>
      have hr := mul_discreteHardyOp_eq_sum a r.succPNat
      rw [h r.succPNat, mul_zero, sum_Icc_pnat_eq_sum_range_succPNat, Nat.succPNat_coe] at hr
      exact hr.symm
  have hk := Finset.sum_range_succ (fun j : ℕ ↦ a j.succPNat) k.natPred
  rw [hsum (k.natPred + 1), hsum k.natPred, zero_add, PNat.succPNat_natPred] at hk
  exact hk.symm

/-! ### 2. Discrete $\ell^p$ Hardy Inequality ($1 < p < \infty$) and Sharpness -/

private lemma discreteHardyOp_succPNat_eq_div (a : ℕ+ → ℝ) (m : ℕ) :
    discreteHardyOp a m.succPNat =
      (∑ j ∈ Finset.range (m + 1), a j.succPNat) / ((m + 1 : ℕ) : ℝ) := by
  rw [discreteHardyOp_def, sum_Icc_pnat_eq_sum_range_succPNat, Nat.succPNat_coe, inv_mul_eq_div]

/-- **Discrete $\ell^p$ Hardy inequality**: for $1 < p < \infty$ and any nonnegative sequence
$a \in \ell^p(\mathbb{N}_+)$, the Cesàro mean sequence `discreteHardyOp a` belongs to
$\ell^p(\mathbb{N}_+)$ and satisfies
$\sum_{n=1}^\infty (\Gamma a)_n^p \le \left(\frac{p}{p - 1}\right)^p \sum_{n=1}^\infty a_n^p$. -/
theorem memℓp_and_tsum_discreteHardyOp_rpow_le {p : ℝ} (hp : 1 < p) {a : ℕ+ → ℝ}
    (ha_lp : Memℓp a (ENNReal.ofReal p)) (ha_nn : ∀ n, 0 ≤ a n) :
    Memℓp (discreteHardyOp a) (ENNReal.ofReal p) ∧
      ∑' n : ℕ+, (discreteHardyOp a n) ^ p ≤
        (p / (p - 1)) ^ p * ∑' n : ℕ+, (a n) ^ p := by
  have hp1 : 1 ≤ p := hp.le
  let b : ℕ → ℝ := fun j ↦ a j.succPNat
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ ha_nn j.succPNat
  have ha_sum_abs : Summable (fun k : ℕ+ ↦ |a k| ^ p) :=
    (memℓp_ofReal_iff_summable_abs_rpow hp1).mp ha_lp
  have hb_sum : Summable (fun j : ℕ ↦ (b j) ^ p) := by
    have h1 : Summable (fun j : ℕ ↦ |a j.succPNat| ^ p) :=
      Equiv.pnatEquivNat.symm.summable_iff.mpr ha_sum_abs
    exact h1.congr fun j ↦ by rw [abs_of_nonneg (ha_nn j.succPNat)]
  have hΓb_sum :
      Summable (fun m : ℕ ↦ ((∑ j ∈ Finset.range (m + 1), b j) / ((m + 1 : ℕ) : ℝ)) ^ p) :=
    summable_div_rpow_of_summable_rpow hp hb_nn hb_sum
  have hΓa_nn : ∀ n, 0 ≤ discreteHardyOp a n := discreteHardyOp_nonneg ha_nn
  have hΓa_sum_abs : Summable (fun n : ℕ+ ↦ |discreteHardyOp a n| ^ p) := by
    refine Equiv.pnatEquivNat.symm.summable_iff.mp (hΓb_sum.congr fun m ↦ ?_)
    change ((∑ j ∈ Finset.range (m + 1), b j) / ((m + 1 : ℕ) : ℝ)) ^ p =
      |discreteHardyOp a m.succPNat| ^ p
    rw [abs_of_nonneg (hΓa_nn m.succPNat), discreteHardyOp_succPNat_eq_div]
  refine ⟨(memℓp_ofReal_iff_summable_abs_rpow hp1).mpr hΓa_sum_abs, ?_⟩
  have htsum_Γ : ∑' n : ℕ+, (discreteHardyOp a n) ^ p =
      ∑' m : ℕ, ((∑ j ∈ Finset.range (m + 1), b j) / ((m + 1 : ℕ) : ℝ)) ^ p := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    exact tsum_congr fun m ↦ by
      change (discreteHardyOp a m.succPNat) ^ p = _
      rw [discreteHardyOp_succPNat_eq_div]
  have htsum_a : ∑' n : ℕ+, (a n) ^ p = ∑' j : ℕ, (b j) ^ p :=
    (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦ (a n) ^ p)).symm
  rw [htsum_Γ, htsum_a]
  exact tsum_div_rpow_le_hardy hp hb_nn hb_sum

/-- For $1 < p < \infty$, `discreteHardyOp` maps every (possibly signed) sequence in
$\ell^p(\mathbb{N}_+)$ into $\ell^p(\mathbb{N}_+)$. -/
theorem memℓp_discreteHardyOp {p : ℝ} (hp : 1 < p) {a : ℕ+ → ℝ}
    (ha_lp : Memℓp a (ENNReal.ofReal p)) :
    Memℓp (discreteHardyOp a) (ENNReal.ofReal p) := by
  have habs_lp : Memℓp (fun k : ℕ+ ↦ |a k|) (ENNReal.ofReal p) := ha_lp.norm
  have hΓabs :=
    (memℓp_and_tsum_discreteHardyOp_rpow_le hp habs_lp (fun k ↦ abs_nonneg (a k))).1
  exact hΓabs.mono fun n ↦ by simpa [Real.norm_eq_abs] using abs_discreteHardyOp_le a n

/-- **Sharpness of $(p / (p - 1))^p$ in the discrete $\ell^p$ Hardy inequality**: for every
$p > 1$ and $C < (p / (p - 1))^p$, there exists a nontrivial nonnegative sequence
$a \in \ell^p(\mathbb{N}_+)$ violating the inequality with constant $C$. -/
theorem exists_tsum_discreteHardyOp_rpow_gt_of_lt {p C : ℝ} (hp : 1 < p)
    (hC : C < (p / (p - 1)) ^ p) :
    ∃ a : ℕ+ → ℝ, Memℓp a (ENNReal.ofReal p) ∧ (∀ n, 0 ≤ a n) ∧ (∃ n, 0 < a n) ∧
      C * ∑' n : ℕ+, (a n) ^ p < ∑' n : ℕ+, (discreteHardyOp a n) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases le_or_gt C 0 with hC_le | hC_pos
  · let a : ℕ+ → ℝ := fun k ↦ if k = 1 then 1 else 0
    have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ by simp only [a]; split_ifs <;> norm_num
    have ha_sum : Summable (fun k : ℕ+ ↦ |a k| ^ p) :=
      summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk
        simp [a, hk, hp0.ne']
    have ha_lp : Memℓp a (ENNReal.ofReal p) :=
      (memℓp_ofReal_iff_summable_abs_rpow hp.le).mpr ha_sum
    have hΓ := memℓp_and_tsum_discreteHardyOp_rpow_le hp ha_lp ha_nn
    have htsum_a : ∑' n : ℕ+, (a n) ^ p = 1 := by
      rw [tsum_eq_single 1 fun k hk ↦ by simp [a, hk, hp0.ne']]
      simp [a]
    have hΓ_sum : Summable (fun n : ℕ+ ↦ (discreteHardyOp a n) ^ p) :=
      ((memℓp_ofReal_iff_summable_abs_rpow hp.le).mp hΓ.1).congr fun n ↦ by
        rw [abs_of_nonneg (discreteHardyOp_nonneg ha_nn n)]
    have h1_le : 1 ≤ ∑' n : ℕ+, (discreteHardyOp a n) ^ p := by
      have hle := hΓ_sum.le_tsum (1 : ℕ+)
        (fun n _ ↦ Real.rpow_nonneg (discreteHardyOp_nonneg ha_nn n) p)
      simpa [a] using hle
    refine ⟨a, ha_lp, ha_nn, ⟨1, by simp [a]⟩, ?_⟩
    rw [htsum_a, mul_one]
    linarith
  · have hq_pos : 0 < p / (p - 1) := div_pos hp0 hp1
    have hinv_lt : ((p - 1) / p) ^ p < C⁻¹ := by
      have h1 : ((p / (p - 1)) ^ p)⁻¹ < C⁻¹ :=
        (inv_lt_inv₀ (Real.rpow_pos_of_pos hq_pos p) hC_pos).mpr hC
      rwa [← Real.inv_rpow hq_pos.le, inv_div] at h1
    obtain ⟨φ, hφ0, hφ_lt⟩ := discrete_hardy_constant_sharp hp hinv_lt
    let a : ℕ+ → ℝ := fun k ↦ |φ ((k : ℕ) - 1) - φ (k : ℕ)|
    have ha_succ : ∀ m : ℕ, a m.succPNat = |φ m - φ (m + 1)| := fun m ↦ by
      simp [a, Nat.succPNat_coe]
    have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ abs_nonneg _
    have ha_sum_abs : Summable (fun k : ℕ+ ↦ |a k| ^ p) := by
      refine Equiv.pnatEquivNat.symm.summable_iff.mp
        ((summable_abs_sub_succ_rpow_of_finsupp hp0 φ).congr fun m ↦ ?_)
      change |φ m - φ (m + 1)| ^ p = |a m.succPNat| ^ p
      rw [abs_of_nonneg (ha_nn m.succPNat), ha_succ]
    have ha_lp : Memℓp a (ENNReal.ofReal p) :=
      (memℓp_ofReal_iff_summable_abs_rpow hp.le).mpr ha_sum_abs
    have ha_pos : ∃ n, 0 < a n := by
      by_contra! hle
      have ha_zero : ∀ m : ℕ, |φ m - φ (m + 1)| = 0 := fun m ↦
        le_antisymm (ha_succ m ▸ hle m.succPNat) (abs_nonneg _)
      have hφ_zero : ∀ m : ℕ, φ m = 0 := by
        intro m
        induction m with
        | zero => exact hφ0
        | succ r ih =>
          have hsub : φ r - φ (r + 1) = 0 := abs_eq_zero.mp (ha_zero r)
          linarith
      simp [hφ_zero, hp0.ne'] at hφ_lt
    have hpt : ∀ m : ℕ,
        |φ (m + 1)| ^ p / ((m + 1 : ℕ) : ℝ) ^ p ≤ (discreteHardyOp a m.succPNat) ^ p := by
      intro m
      have htel : φ (m + 1) = ∑ j ∈ Finset.range (m + 1), (φ (j + 1) - φ j) := by
        rw [Finset.sum_range_sub φ (m + 1), hφ0, sub_zero]
      have habs : |φ (m + 1)| ≤ ∑ j ∈ Finset.range (m + 1), a j.succPNat := by
        rw [htel]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ by rw [ha_succ, abs_sub_comm])
      rw [discreteHardyOp_succPNat_eq_div,
        ← Real.div_rpow (abs_nonneg _) (Nat.cast_nonneg (m + 1))]
      exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (Nat.cast_nonneg (m + 1)))
        (div_le_div_of_nonneg_right habs (Nat.cast_nonneg (m + 1))) hp0.le
    have hΓ := memℓp_and_tsum_discreteHardyOp_rpow_le hp ha_lp ha_nn
    have hΓ_sum_nat : Summable (fun m : ℕ ↦ (discreteHardyOp a m.succPNat) ^ p) := by
      have h1 := Equiv.pnatEquivNat.symm.summable_iff.mpr
        ((memℓp_ofReal_iff_summable_abs_rpow hp.le).mp hΓ.1)
      exact h1.congr fun m ↦ by
        change |discreteHardyOp a m.succPNat| ^ p = (discreteHardyOp a m.succPNat) ^ p
        rw [abs_of_nonneg (discreteHardyOp_nonneg ha_nn m.succPNat)]
    have htsum_le : ∑' m : ℕ, |φ (m + 1)| ^ p / ((m + 1 : ℕ) : ℝ) ^ p ≤
        ∑' n : ℕ+, (discreteHardyOp a n) ^ p := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      exact (summable_abs_succ_div_rpow_of_finsupp hp0 φ).tsum_le_tsum hpt hΓ_sum_nat
    have htsum_a : ∑' n : ℕ+, (a n) ^ p = ∑' m : ℕ, |φ m - φ (m + 1)| ^ p := by
      rw [← Equiv.pnatEquivNat.symm.tsum_eq]
      exact tsum_congr fun m ↦ by change (a m.succPNat) ^ p = _; rw [ha_succ]
    refine ⟨a, ha_lp, ha_nn, ha_pos, ?_⟩
    have hmul := mul_lt_mul_of_pos_left hφ_lt hC_pos
    rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul, ← htsum_a] at hmul
    exact hmul.trans_le htsum_le

private lemma memℓp_discreteHardyOp_lp {p : ℝ≥0∞} (hp : 1 < p.toReal)
    (x : lp (fun _ : ℕ+ ↦ ℝ) p) : Memℓp (discreteHardyOp x) p := by
  have hp_eq : ENNReal.ofReal p.toReal = p :=
    ENNReal.ofReal_toReal (by rintro rfl; norm_num at hp)
  have hx : Memℓp (x : ℕ+ → ℝ) (ENNReal.ofReal p.toReal) := by rw [hp_eq]; exact x.2
  have hΓ := memℓp_discreteHardyOp hp hx
  rwa [hp_eq] at hΓ

private lemma norm_discreteHardyOp_lp_le {p : ℝ≥0∞} (hp : 1 < p.toReal)
    (x : lp (fun _ : ℕ+ ↦ ℝ) p) :
    ‖(⟨discreteHardyOp x, memℓp_discreteHardyOp_lp hp x⟩ : lp (fun _ : ℕ+ ↦ ℝ) p)‖ ≤
      (p.toReal / (p.toReal - 1)) * ‖x‖ := by
  have hp0 : 0 < p.toReal := by linarith
  have hp1 : 0 < p.toReal - 1 := by linarith
  have hp_eq : ENNReal.ofReal p.toReal = p :=
    ENNReal.ofReal_toReal (by rintro rfl; norm_num at hp)
  have hnorm_nn : 0 ≤ (p.toReal / (p.toReal - 1)) * ‖x‖ :=
    mul_nonneg (div_nonneg hp0.le hp1.le) (lp.norm_nonneg' x)
  refine lp.norm_le_of_tsum_le hp0 hnorm_nn ?_
  have habs_lp : Memℓp (fun k : ℕ+ ↦ |x k|) (ENNReal.ofReal p.toReal) := by
    rw [hp_eq]; exact x.2.norm
  have hΓ := memℓp_and_tsum_discreteHardyOp_rpow_le hp habs_lp (fun k ↦ abs_nonneg (x k))
  have hle_pt : ∀ n : ℕ+, ‖discreteHardyOp x n‖ ^ p.toReal ≤
      (discreteHardyOp (fun k ↦ |x k|) n) ^ p.toReal := fun n ↦ by
    rw [Real.norm_eq_abs]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_discreteHardyOp_le x n) hp0.le
  have hsum_lhs : Summable (fun n : ℕ+ ↦ ‖discreteHardyOp x n‖ ^ p.toReal) :=
    (memℓp_discreteHardyOp_lp hp x).summable hp0
  have hsum_rhs : Summable (fun n : ℕ+ ↦ (discreteHardyOp (fun k ↦ |x k|) n) ^ p.toReal) :=
    ((memℓp_ofReal_iff_summable_abs_rpow hp.le).mp hΓ.1).congr fun n ↦ by
      rw [abs_of_nonneg (discreteHardyOp_nonneg (fun k ↦ abs_nonneg (x k)) n)]
  calc ∑' n : ℕ+, ‖discreteHardyOp x n‖ ^ p.toReal
      ≤ ∑' n : ℕ+, (discreteHardyOp (fun k ↦ |x k|) n) ^ p.toReal :=
        hsum_lhs.tsum_le_tsum hle_pt hsum_rhs
    _ ≤ (p.toReal / (p.toReal - 1)) ^ p.toReal * ∑' n : ℕ+, |x n| ^ p.toReal := hΓ.2
    _ = ((p.toReal / (p.toReal - 1)) * ‖x‖) ^ p.toReal := by
        rw [Real.mul_rpow (div_nonneg hp0.le hp1.le) (lp.norm_nonneg' x),
          lp.norm_rpow_eq_tsum hp0 x]
        simp only [Real.norm_eq_abs]

/-- The discrete Hardy operator bundled as a continuous linear operator on
$\ell^p(\mathbb{N}_+, \mathbb{R})$ for $1 < p < \infty$. -/
noncomputable def discreteHardyCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal) :
    lp (fun _ : ℕ+ ↦ ℝ) p →L[ℝ] lp (fun _ : ℕ+ ↦ ℝ) p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨discreteHardyOp x, memℓp_discreteHardyOp_lp hp x⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ discreteHardyOp_add x y n)
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ discreteHardyOp_smul c x n) }
    (p.toReal / (p.toReal - 1)) (norm_discreteHardyOp_lp_le hp)

@[simp]
theorem discreteHardyCLM_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    (x : lp (fun _ : ℕ+ ↦ ℝ) p) (n : ℕ+) :
    discreteHardyCLM hp x n = discreteHardyOp x n := by
  rfl

/-- The operator norm of `discreteHardyCLM` on $\ell^p(\mathbb{N}_+, \mathbb{R})$ ($1 < p < \infty$)
is exactly $p / (p - 1)$. -/
theorem norm_discreteHardyCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal) :
    ‖discreteHardyCLM hp‖ = p.toReal / (p.toReal - 1) := by
  have hp0 : 0 < p.toReal := by linarith
  have hp1 : 0 < p.toReal - 1 := by linarith
  have hp_eq : ENNReal.ofReal p.toReal = p :=
    ENNReal.ofReal_toReal (by rintro rfl; norm_num at hp)
  refine le_antisymm
    ((discreteHardyCLM hp).opNorm_le_bound (div_nonneg hp0.le hp1.le)
      (norm_discreteHardyOp_lp_le hp)) ?_
  by_contra! hlt
  have hpow_lt : ‖discreteHardyCLM hp‖ ^ p.toReal < (p.toReal / (p.toReal - 1)) ^ p.toReal :=
    Real.rpow_lt_rpow (norm_nonneg _) hlt hp0
  obtain ⟨a, ha_lp, ha_nn, -, ha_gt⟩ := exists_tsum_discreteHardyOp_rpow_gt_of_lt hp hpow_lt
  have ha_lp' : Memℓp a p := by rwa [hp_eq] at ha_lp
  let x : lp (fun _ : ℕ+ ↦ ℝ) p := ⟨a, ha_lp'⟩
  have hle := (discreteHardyCLM hp).le_opNorm x
  have hrpow := Real.rpow_le_rpow (norm_nonneg _) hle hp0.le
  rw [Real.mul_rpow (norm_nonneg _) (lp.norm_nonneg' x), lp.norm_rpow_eq_tsum hp0,
    lp.norm_rpow_eq_tsum hp0] at hrpow
  have hlhs : ∑' n : ℕ+, ‖(discreteHardyCLM hp x) n‖ ^ p.toReal =
      ∑' n : ℕ+, (discreteHardyOp a n) ^ p.toReal :=
    tsum_congr fun n ↦ by
      rw [discreteHardyCLM_apply, Real.norm_eq_abs, abs_of_nonneg (discreteHardyOp_nonneg ha_nn n)]
  have hrhs : ∑' n : ℕ+, ‖x n‖ ^ p.toReal = ∑' n : ℕ+, (a n) ^ p.toReal :=
    tsum_congr fun n ↦ by
      change ‖a n‖ ^ p.toReal = _
      rw [Real.norm_eq_abs, abs_of_nonneg (ha_nn n)]
  rw [hlhs, hrhs] at hrpow
  linarith

/-! ### 3. Endpoint $p = 1$ Counterexample: $\lambda_k = \frac{1}{k(k + 1)}$ -/

private lemma sum_range_discretePerturbSeq_succPNat (m : ℕ) :
    ∑ j ∈ Finset.range m, discretePerturbSeq j.succPNat = 1 - 1 / ((m : ℝ) + 1) := by
  have hcongr : ∑ j ∈ Finset.range m, discretePerturbSeq j.succPNat =
      ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [discretePerturbSeq_eq_sub]
      simp [Nat.succPNat_coe]
  rw [hcongr, Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) m]
  simp

@[simp]
theorem discreteHardyOp_discretePerturbSeq (n : ℕ+) :
    discreteHardyOp discretePerturbSeq n = 1 / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [discreteHardyOp_def, sum_Icc_pnat_eq_sum_range_succPNat,
    sum_range_discretePerturbSeq_succPNat]
  field_simp
  ring

/-- The telescoping series $\sum_{k=1}^\infty \frac{1}{k(k + 1)}$ converges to $1$. -/
theorem hasSum_discretePerturbSeq : HasSum discretePerturbSeq 1 := by
  rw [← Equiv.pnatEquivNat.symm.hasSum_iff, Function.comp_def]
  change HasSum (fun j : ℕ ↦ discretePerturbSeq j.succPNat) 1
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ discretePerturbSeq_nonneg j.succPNat)]
  have heq : (fun m : ℕ ↦ ∑ j ∈ Finset.range m, discretePerturbSeq j.succPNat) =
      fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1) :=
    funext sum_range_discretePerturbSeq_succPNat
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- `discretePerturbSeq` belongs to $\ell^1(\mathbb{N}_+)$. -/
theorem memℓp_one_discretePerturbSeq : Memℓp discretePerturbSeq 1 :=
  memℓp_one_iff_summable.mpr hasSum_discretePerturbSeq.summable

/-- The series $\sum_{k=1}^\infty \frac{1}{k(k + 1)}$ equals $1$. -/
theorem tsum_discretePerturbSeq : ∑' k : ℕ+, discretePerturbSeq k = 1 :=
  hasSum_discretePerturbSeq.tsum_eq

/-- Viewed as an element of $\ell^1(\mathbb{N}_+, \mathbb{R})$, `discretePerturbSeq` has norm $1$.
-/
theorem norm_lp_discretePerturbSeq :
    ‖(⟨discretePerturbSeq, memℓp_one_discretePerturbSeq⟩ : lp (fun _ : ℕ+ ↦ ℝ) 1)‖ = 1 := by
  rw [norm_lp_one_eq_tsum]
  have heq : (fun k : ℕ+ ↦ |discretePerturbSeq k|) = discretePerturbSeq :=
    funext fun k ↦ abs_of_pos (discretePerturbSeq_pos k)
  change ∑' k : ℕ+, |discretePerturbSeq k| = 1
  rw [heq, tsum_discretePerturbSeq]

/-- Endpoint $p = 1$ unboundedness: `discreteHardyOp discretePerturbSeq` is not in
$\ell^1(\mathbb{N}_+)$. -/
theorem not_memℓp_one_discreteHardyOp_discretePerturbSeq :
    ¬ Memℓp (discreteHardyOp discretePerturbSeq) 1 := by
  intro h
  have hsum : Summable (fun n : ℕ+ ↦ 1 / ((n : ℝ) + 1)) := by
    have h1 := memℓp_one_iff_summable.mp h
    exact h1.congr fun n ↦ discreteHardyOp_discretePerturbSeq n
  have hnat : Summable (fun m : ℕ ↦ 1 / (((m + 2 : ℕ) : ℝ))) := by
    have h2 := Equiv.pnatEquivNat.symm.summable_iff.mpr hsum
    exact h2.congr fun m ↦ by
      change 1 / ((m.succPNat : ℝ) + 1) = 1 / ((m + 2 : ℕ) : ℝ)
      push_cast [Nat.succPNat_coe]
      ring_nf
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp hnat)

/-! ### 4. Mean-Zero Necessity for $\Gamma a \in \ell^1$ -/

/-- If $a \in \ell^1(\mathbb{N}_+)$ and $\Gamma a \in \ell^1(\mathbb{N}_+)$, then
$\sum_{k=1}^\infty a_k = 0$. -/
theorem tsum_eq_zero_of_memℓp_one_discreteHardyOp {a : ℕ+ → ℝ}
    (ha : Memℓp a 1) (hΓa : Memℓp (discreteHardyOp a) 1) :
    ∑' k : ℕ+, a k = 0 := by
  by_contra hne
  set L : ℝ := ∑' k : ℕ+, a k
  have hLpos : 0 < |L| := abs_pos.mpr hne
  have ha_nat : HasSum (fun j : ℕ ↦ a j.succPNat) L :=
    Equiv.pnatEquivNat.symm.hasSum_iff.mpr (memℓp_one_iff_summable.mp ha).hasSum
  have htend : Tendsto (fun m : ℕ ↦ |∑ j ∈ Finset.range (m + 1), a j.succPNat|) atTop (𝓝 |L|) :=
    ((tendsto_add_atTop_iff_nat 1).mpr ha_nat.tendsto_sum_nat).abs
  have hev : ∀ᶠ m : ℕ in atTop, |L| / 2 < |∑ j ∈ Finset.range (m + 1), a j.succPNat| :=
    htend.eventually (Ioi_mem_nhds (half_lt_self hLpos))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hΓ_abs : Summable (fun m : ℕ ↦ |discreteHardyOp a m.succPNat|) :=
    Equiv.pnatEquivNat.symm.summable_iff.mpr (memℓp_one_iff_summable_abs.mp hΓa)
  have hΓ_shift : Summable (fun m : ℕ ↦ |discreteHardyOp a (m + N).succPNat|) :=
    (summable_nat_add_iff N).mpr hΓ_abs
  have hbound : Summable (fun m : ℕ ↦ (|L| / 2) * (1 / ((m + N + 1 : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hΓ_shift
    have hm := hN (m + N) (Nat.le_add_left N m)
    have hmul := mul_discreteHardyOp_eq_sum a (m + N).succPNat
    rw [sum_Icc_pnat_eq_sum_range_succPNat, Nat.succPNat_coe] at hmul
    have habs : |∑ j ∈ Finset.range (m + N + 1), a j.succPNat| =
        ((m + N + 1 : ℕ) : ℝ) * |discreteHardyOp a (m + N).succPNat| := by
      rw [← hmul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hpos_m : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [habs] at hm
    rw [mul_one_div]
    exact (div_le_iff₀' hpos_m).mpr hm.le
  have hharm_shift : Summable (fun m : ℕ ↦ 1 / ((m + (N + 1) : ℕ) : ℝ)) := by
    have h1 := hbound.mul_left (|L| / 2)⁻¹
    refine h1.congr fun m ↦ ?_
    have hhalf_ne : |L| / 2 ≠ 0 := by positivity
    rw [← mul_assoc, inv_mul_cancel₀ hhalf_ne, one_mul, Nat.add_assoc]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (N + 1)).mp hharm_shift)

/-- For a nonnegative sequence $a \in \ell^1(\mathbb{N}_+)$, its Cesàro mean `discreteHardyOp a`
belongs to $\ell^1(\mathbb{N}_+)$ if and only if $a = 0$. -/
theorem memℓp_one_discreteHardyOp_iff_eq_zero_of_nonneg {a : ℕ+ → ℝ}
    (ha : Memℓp a 1) (ha_nn : ∀ k, 0 ≤ a k) :
    Memℓp (discreteHardyOp a) 1 ↔ a = 0 := by
  refine ⟨fun hΓ ↦ ?_, fun h0 ↦ ?_⟩
  · have htsum := tsum_eq_zero_of_memℓp_one_discreteHardyOp ha hΓ
    have hhas : HasSum a 0 := htsum ▸ (memℓp_one_iff_summable.mp ha).hasSum
    exact (hasSum_zero_iff_of_nonneg ha_nn).mp hhas
  · rw [h0, show discreteHardyOp 0 = 0 from funext discreteHardyOp_zero]
    exact zero_memℓp

end Papers.arxiv_2603_21252
