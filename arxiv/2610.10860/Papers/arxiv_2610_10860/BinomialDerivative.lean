module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.BinomialTV

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Binomial Upper-Tail Equivalence and Derivative of $B_k$

Formalization of Supporting Lemmas `lem:h-equivalence` (`eq:Bk-binomial-tail`) and
`lem:binomial-equivalent-derivative` (`eq:Bk-derivative`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_10860

/-! ### 1. Equivalence of thresholds and binomial upper-tail identity (`lem:h-equivalence`) -/

section Equivalence

private lemma rademacherSignMeasure_zero_rnDeriv_eq (k : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (x : Fin k → Bool) :
    ((rademacherSignMeasure k a ha0 ha1).rnDeriv
      (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)) x).toReal =
      (1 + a) ^ rademacherPlusCount k x * (1 - a) ^ (k - rademacherPlusCount k x) := by
  have hP0_ne : (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)) {x} ≠ 0 := fun h0 ↦ by
    have hreal : (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)).real {x} = 0 := by
      simp [Measure.real, h0]
    rw [rademacherSignMeasure_zero_real_singleton] at hreal
    linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)))]
  rw [Measure.rnDeriv_eq_measure_singleton_div hP0_ne (measure_ne_top _ _), ENNReal.toReal_div,
    ← Measure.real_def, ← Measure.real_def, rademacherSignMeasure_real_singleton,
    rademacherSignMeasure_zero_real_singleton]
  field_simp [(by positivity : (2 : ℝ) ^ (-(k : ℤ)) ≠ 0)]

private lemma binomial_upperTail_eq_sum (k m : ℕ) (q : unitInterval) :
    (ProbabilityTheory.binomial k q).real {j : ℕ | m ≤ j} =
      ∑ j ∈ Finset.Icc m k, (k.choose j : ℝ) * (q : ℝ) ^ j * (1 - q : ℝ) ^ (k - j) := by
  have hae : ({j : ℕ | m ≤ j} : Set ℕ) =ᵐ[ProbabilityTheory.binomial k q]
      (Finset.Icc m k : Set ℕ) := by
    filter_upwards
      [ae_le_of_hasLaw_binomial (P := ProbabilityTheory.binomial k q) HasLaw.id] with j hj
    exact ⟨fun hm ↦ Finset.mem_Icc.mpr ⟨hm, hj⟩, fun hmem ↦ (Finset.mem_Icc.mp hmem).1⟩
  rw [measureReal_def, measure_congr hae, ← measureReal_def,
    show (Finset.Icc m k : Set ℕ) = ⋃ j ∈ Finset.Icc m k, ({j} : Set ℕ) by ext j; simp,
    measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun j _ ↦ measurableSet_singleton j]
  simp_rw [ProbabilityTheory.binomial_real_singleton]

/-- Likelihood-ratio event equivalence (`lem:h-equivalence`, first display):
for $k \ge 1$ and $0 < a < 1$,
$\{\frac{dP_a}{dP_0} > 1\} = \{S > k h(a)\} = \{S \ge r_k(a)\} = \{X \ge j_k(a)\}$. -/
theorem rademacherLikelihood_event_equiv {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) :
    ({x : Fin k → Bool |
      1 < ((rademacherSignMeasure k a ha0.le ha1).rnDeriv
        (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)) x).toReal} =
      {x : Fin k → Bool | (k : ℝ) * rademacherThresholdH a < (rademacherSignedSum k x : ℝ)}) ∧
    ({x : Fin k → Bool | (k : ℝ) * rademacherThresholdH a < (rademacherSignedSum k x : ℝ)} =
      {x : Fin k → Bool | rademacherLatticeThreshold k a ≤ rademacherSignedSum k x}) ∧
    ({x : Fin k → Bool | rademacherLatticeThreshold k a ≤ rademacherSignedSum k x} =
      {x : Fin k → Bool | rademacherBinomThreshold k a ≤ rademacherPlusCount k x}) := by
  have h1 : ∀ x : Fin k → Bool,
      1 < ((rademacherSignMeasure k a ha0.le ha1).rnDeriv
        (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)) x).toReal ↔
      (k : ℝ) * rademacherThresholdH a < (rademacherSignedSum k x : ℝ) := by
    intro x
    rw [rademacherSignMeasure_zero_rnDeriv_eq]
    have h1pa : 0 < 1 + a := by linarith
    have h1ma : 0 < 1 - a := by linarith
    rw [← Real.log_pos_iff (by positivity), Real.log_mul (pow_ne_zero _ h1pa.ne')
      (pow_ne_zero _ h1ma.ne'), Real.log_pow, Real.log_pow]
    have hS : (rademacherSignedSum k x : ℝ) = 2 * (rademacherPlusCount k x : ℝ) - (k : ℝ) := by
      exact_mod_cast rademacherSignedSum_eq k x
    have hX_eq : (rademacherPlusCount k x : ℝ) =
        ((k : ℝ) + (rademacherSignedSum k x : ℝ)) / 2 := by
      linarith
    have hk_sub : ((k - rademacherPlusCount k x : ℕ) : ℝ) =
        ((k : ℝ) - (rademacherSignedSum k x : ℝ)) / 2 := by
      rw [Nat.cast_sub (rademacherPlusCount_le k x), hX_eq]; ring
    have hlog_pos := log_one_add_div_one_sub_pos ha0 ha1
    have hlog_eq : ((k : ℝ) + (rademacherSignedSum k x : ℝ)) / 2 * Real.log (1 + a) +
        ((k : ℝ) - (rademacherSignedSum k x : ℝ)) / 2 * Real.log (1 - a) =
        1 / 2 * Real.log ((1 + a) / (1 - a)) *
          ((rademacherSignedSum k x : ℝ) - (k : ℝ) * rademacherThresholdH a) := by
      rw [rademacherThresholdH_of_pos ha0]; field_simp [hlog_pos.ne']
      rw [Real.log_div h1pa.ne' h1ma.ne', show (1 - a ^ 2 : ℝ) = (1 + a) * (1 - a) by ring,
        Real.log_mul h1pa.ne' h1ma.ne']; ring
    rw [hX_eq, hk_sub, hlog_eq, mul_pos_iff_of_pos_left (mul_pos (by norm_num) hlog_pos), sub_pos]
  have h2 : ∀ x : Fin k → Bool,
      (k : ℝ) * rademacherThresholdH a < (rademacherSignedSum k x : ℝ) ↔
      rademacherLatticeThreshold k a ≤ rademacherSignedSum k x := fun x ↦ ⟨fun hlt ↦ by
      rw [rademacherSignedSum_eq] at hlt ⊢
      exact (rademacherLatticeThreshold_least hk ha0.le ha1 (by exact_mod_cast hlt)).2,
    fun hle ↦ lt_of_lt_of_le (rademacherLatticeThreshold_gt hk ha0.le ha1)
      (by exact_mod_cast hle)⟩
  have h3 : ∀ x : Fin k → Bool, rademacherLatticeThreshold k a ≤ rademacherSignedSum k x ↔
      rademacherBinomThreshold k a ≤ rademacherPlusCount k x := fun x ↦ by
    rw [rademacherLatticeThreshold_def, rademacherSignedSum_eq]; omega
  exact ⟨Set.ext h1, Set.ext h2, Set.ext h3⟩

lemma rademacherBlockTV_eq_half_tvDist (k : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    rademacherBlockTV k a =
      (1 / 2 : ℝ) * MeasureTheory.tvDist
        (rademacherSignMeasure k a ha0 ha1)
        (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)) := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  have hterm (x : Fin k → Bool) :
      |(rademacherSignMeasure k a ha0 ha1).real {x} -
        (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)).real {x}| =
        (2 : ℝ) ^ (-(k : ℤ)) *
          |(1 + a) ^ rademacherPlusCount k x * (1 - a) ^ (k - rademacherPlusCount k x) - 1| := by
    rw [rademacherSignMeasure_real_singleton, rademacherSignMeasure_zero_real_singleton,
      show (2 : ℝ) ^ (-(k : ℤ)) * (1 + a) ^ rademacherPlusCount k x *
        (1 - a) ^ (k - rademacherPlusCount k x) - (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) *
        ((1 + a) ^ rademacherPlusCount k x * (1 - a) ^ (k - rademacherPlusCount k x) - 1) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
  have hcard (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      (Finset.univ.filter (fun x : Fin k → Bool ↦ rademacherPlusCount k x = j)).card =
        k.choose j := by
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbin :=
      (rademacherPlusCount_hasLaw_binomial k 0 (le_refl 0) (by norm_num)).measureReal_eq
        (p := (· = j)) (measurableSet_singleton j)
    have h1 : (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)).real
        {x : Fin k → Bool | rademacherPlusCount k x = j} =
        ((Finset.univ.filter (fun x : Fin k → Bool ↦ rademacherPlusCount k x = j)).card : ℝ) *
          (2 : ℝ) ^ (-(k : ℤ)) := by
      have hset : {x : Fin k → Bool | rademacherPlusCount k x = j} =
          ⋃ x ∈ Finset.univ.filter (fun x : Fin k → Bool ↦ rademacherPlusCount k x = j), {x} := by
        ext x; simp
      rw [hset, measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun x _ ↦ measurableSet_singleton x)]
      simp_rw [rademacherSignMeasure_zero_real_singleton, Finset.sum_const, nsmul_eq_mul]
    have h2 : (ProbabilityTheory.binomial k ⟨(1 + (0 : ℝ)) / 2,
        rademacherMeanUnit_mem_Icc (le_refl 0) (by norm_num)⟩).real {j} =
        (k.choose j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [ProbabilityTheory.binomial_real_singleton]
      have hhalf : ((⟨(1 + (0 : ℝ)) / 2, rademacherMeanUnit_mem_Icc (le_refl 0)
          (by norm_num)⟩ : unitInterval) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [hhalf, show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, mul_assoc, ← pow_add,
        Nat.add_sub_of_le hj_le, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact_mod_cast mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (-(k : ℤ)) ≠ 0)
      (h1.symm.trans (hbin.trans h2))
  have hfib : ∑ x : Fin k → Bool,
        |(1 + a) ^ rademacherPlusCount k x * (1 - a) ^ (k - rademacherPlusCount k x) - 1| =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * |(1 + a) ^ j * (1 - a) ^ (k - j) - 1| := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := rademacherPlusCount k) (t := Finset.range (k + 1))
      fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (rademacherPlusCount_le k x))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_congr rfl fun x hx ↦ by simp only [Finset.mem_filter] at hx; rw [hx.2],
      Finset.sum_const, nsmul_eq_mul, hcard j hj]
  simp_rw [hterm, ← Finset.mul_sum]; rw [hfib, rademacherBlockTV_def,
    show (2 : ℝ) ^ (-(k : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) by
      rw [show (-(k : ℤ) - 1 : ℤ) = (-1 : ℤ) + -(k : ℤ) by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; norm_num,
    mul_assoc]

/-- Binomial upper-tail difference identity for $B_k(a)$ (`eq:Bk-binomial-tail`):
$B_k(a) = \mathbb{P}\{\mathrm{Bin}(k,(1+a)/2) \ge j_k(a)\} -
\mathbb{P}\{\mathrm{Bin}(k,1/2) \ge j_k(a)\}$. -/
theorem rademacherBlockTV_eq_binomial_tail {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) :
    rademacherBlockTV k a =
      (ProbabilityTheory.binomial k ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0 ha1⟩).real
        {j : ℕ | rademacherBinomThreshold k a ≤ j} -
      (ProbabilityTheory.binomial k ⟨1 / 2, by norm_num⟩).real
        {j : ℕ | rademacherBinomThreshold k a ≤ j} := by
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · rw [show (⟨(1 + (0 : ℝ)) / 2, rademacherMeanUnit_mem_Icc (le_refl 0) ha1⟩ : unitInterval) =
      ⟨1 / 2, by norm_num⟩ from Subtype.ext (by norm_num), sub_self, rademacherBlockTV_zero]
  · have hpos_terms (x : Fin k → Bool) :
        (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)).real {x} <
          (rademacherSignMeasure k a ha0 ha1).real {x} ↔
        rademacherBinomThreshold k a ≤ rademacherPlusCount k x := by
      have hev := rademacherLikelihood_event_equiv hk ha0' ha1
      have h1 : (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)).real {x} <
          (rademacherSignMeasure k a ha0 ha1).real {x} ↔
          1 < ((rademacherSignMeasure k a ha0 ha1).rnDeriv
            (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)) x).toReal := by
        rw [rademacherSignMeasure_zero_real_singleton, rademacherSignMeasure_real_singleton,
          rademacherSignMeasure_zero_rnDeriv_eq]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
        constructor <;> intro hlt <;> nlinarith
      refine h1.trans ?_
      change x ∈ {x : Fin k → Bool |
          1 < ((rademacherSignMeasure k a ha0 ha1).rnDeriv
            (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)) x).toReal} ↔
        x ∈ {x : Fin k → Bool | rademacherBinomThreshold k a ≤ rademacherPlusCount k x}
      rw [hev.1, hev.2.1, hev.2.2]
    set μ := rademacherSignMeasure k a ha0 ha1
    set ν := rademacherSignMeasure k 0 (le_refl 0) (by norm_num)
    set A : Finset (Fin k → Bool) :=
      Finset.univ.filter (fun x ↦ rademacherBinomThreshold k a ≤ rademacherPlusCount k x)
    have hzero : ∑ x : Fin k → Bool, (μ.real {x} - ν.real {x}) = 0 := by
      rw [Finset.sum_sub_distrib]; simp
    have hpos : ∑ x ∈ A, |μ.real {x} - ν.real {x}| = ∑ x ∈ A, (μ.real {x} - ν.real {x}) :=
      Finset.sum_congr rfl fun x hx ↦ abs_of_nonneg (sub_nonneg.mpr ((hpos_terms x).mpr
        (by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx)).le)
    have hneg : ∑ x ∈ Aᶜ, |μ.real {x} - ν.real {x}| = -∑ x ∈ Aᶜ, (μ.real {x} - ν.real {x}) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ abs_of_nonpos (sub_nonpos.mpr (not_lt.mp
        ((hpos_terms x).not.mpr (by simp only [A, Finset.mem_compl, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx; exact hx))))
    have hsum_abs : ∑ x : Fin k → Bool, |μ.real {x} - ν.real {x}| =
        2 * ∑ x ∈ A, (μ.real {x} - ν.real {x}) := by
      rw [← Finset.sum_add_sum_compl A (fun x ↦ |μ.real {x} - ν.real {x}|), hpos, hneg]
      linarith [Finset.sum_add_sum_compl A (fun x ↦ μ.real {x} - ν.real {x})]
    have hmeas (ρ : Measure (Fin k → Bool)) [IsFiniteMeasure ρ] :
        ρ.real {x : Fin k → Bool | rademacherBinomThreshold k a ≤ rademacherPlusCount k x} =
          ∑ x ∈ A, ρ.real {x} := by
      rw [show {x : Fin k → Bool | rademacherBinomThreshold k a ≤ rademacherPlusCount k x} =
          ⋃ x ∈ A, {x} by ext x; simp [A],
        measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          fun _ _ ↦ measurableSet_singleton _]
    have htv_pos : rademacherBlockTV k a =
        μ.real {x : Fin k → Bool | rademacherBinomThreshold k a ≤ rademacherPlusCount k x} -
        ν.real {x : Fin k → Bool | rademacherBinomThreshold k a ≤ rademacherPlusCount k x} := by
      rw [rademacherBlockTV_eq_half_tvDist k a ha0 ha1,
        MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype,
        hsum_abs, hmeas μ, hmeas ν, Finset.sum_sub_distrib]; ring
    have hlaw_a := (rademacherPlusCount_hasLaw_binomial k a ha0 ha1).measureReal_eq
      (p := fun j ↦ rademacherBinomThreshold k a ≤ j) MeasurableSet.of_discrete
    have hlaw_0 :=
      (rademacherPlusCount_hasLaw_binomial k 0 (le_refl 0) (by norm_num)).measureReal_eq
        (p := fun j ↦ rademacherBinomThreshold k a ≤ j) MeasurableSet.of_discrete
    rw [htv_pos, hlaw_a, hlaw_0]; congr 2; ext; norm_num

/-- Binomial upper-tail sum form of $B_k(a)$ (`eq:Bk-binomial-tail`). -/
theorem rademacherBlockTV_eq_binomial_sum {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) :
    rademacherBlockTV k a =
      ∑ j ∈ Finset.Icc (rademacherBinomThreshold k a) k, (k.choose j : ℝ) *
        (((1 + a) / 2) ^ j * ((1 - a) / 2) ^ (k - j) - (2 : ℝ) ^ (-(k : ℤ))) := by
  rw [rademacherBlockTV_eq_binomial_tail hk ha0 ha1, binomial_upperTail_eq_sum,
    binomial_upperTail_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hpow2 : (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (k - j) = (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hj).2, inv_pow, ← zpow_natCast, ← zpow_neg]
  change (k.choose j : ℝ) * ((1 + a) / 2) ^ j * (1 - (1 + a) / 2) ^ (k - j) -
      (k.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (k - j) = _
  rw [show 1 - (1 + a) / 2 = (1 - a) / 2 by ring, mul_assoc (k.choose j : ℝ) ((1 / 2 : ℝ) ^ j),
    hpow2]; ring

/-- Full statement of `lem:h-equivalence`: combining the threshold properties, event
equivalences, total variation identity, and `ProbabilityTheory.binomial` upper-tail difference
formula. -/
theorem lem_h_equivalence {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (a / 2 ≤ rademacherThresholdH a ∧ rademacherThresholdH a < a) ∧
    ({x : Fin k → Bool |
      1 < ((rademacherSignMeasure k a ha0.le ha1).rnDeriv
        (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)) x).toReal} =
      {x : Fin k → Bool | (k : ℝ) * rademacherThresholdH a < (rademacherSignedSum k x : ℝ)}) ∧
    ({x : Fin k → Bool | (k : ℝ) * rademacherThresholdH a < (rademacherSignedSum k x : ℝ)} =
      {x : Fin k → Bool | rademacherLatticeThreshold k a ≤ rademacherSignedSum k x}) ∧
    ({x : Fin k → Bool | rademacherLatticeThreshold k a ≤ rademacherSignedSum k x} =
      {x : Fin k → Bool | rademacherBinomThreshold k a ≤ rademacherPlusCount k x}) ∧
    (rademacherBlockTV k a =
      (1 / 2 : ℝ) * MeasureTheory.tvDist
        (rademacherSignMeasure k a ha0.le ha1)
        (rademacherSignMeasure k 0 (le_refl 0) (by norm_num))) ∧
    (rademacherBlockTV k a =
      (ProbabilityTheory.binomial k
        ⟨(1 + a) / 2, rademacherMeanUnit_mem_Icc ha0.le ha1⟩).real
        {j : ℕ | rademacherBinomThreshold k a ≤ j} -
      (ProbabilityTheory.binomial k ⟨1 / 2, by norm_num⟩).real
        {j : ℕ | rademacherBinomThreshold k a ≤ j}) :=
  ⟨rademacherThresholdH_bounds ha0 ha1,
    (rademacherLikelihood_event_equiv hk ha0 ha1).1,
    (rademacherLikelihood_event_equiv hk ha0 ha1).2.1,
    (rademacherLikelihood_event_equiv hk ha0 ha1).2.2,
    rademacherBlockTV_eq_half_tvDist k a ha0.le ha1,
    rademacherBlockTV_eq_binomial_tail hk ha0.le ha1⟩

end Equivalence

/-! ### 2. Local Lipschitz regularity and derivative of $B_k$ -/

section Derivative

/-- For every $k \in \mathbb{N}$ and every $r < 1$, $B_k$ is Lipschitz on $[0, r]$. -/
theorem rademacherBlockTV_lipschitzOn (k : ℕ) {r : ℝ} (_hr : r < 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K (rademacherBlockTV k) (Set.Icc 0 r) := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨0, by rw [Set.Icc_eq_empty_of_lt hr0]; exact lipschitzOnWith_empty 0 _⟩
  · have hterm_lip : ∀ j : ℕ, ∃ Cj : ℝ≥0,
        LipschitzOnWith Cj (fun a : ℝ ↦ |(1 + a) ^ j * (1 - a) ^ (k - j) - 1|) (Set.Icc 0 r) := by
      intro j
      let g : ℝ → ℝ := fun a ↦ (1 + a) ^ j * (1 - a) ^ (k - j) - 1
      have hg_c1 : ContDiff ℝ 1 g :=
        (((contDiff_const.add contDiff_id).pow j).mul
          ((contDiff_const.sub contDiff_id).pow (k - j))).sub contDiff_const
      obtain ⟨a_max, _, ha_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hr0)
        (hg_c1.continuous_deriv le_rfl).nnNorm.continuousOn
      have hlip := lipschitzOnWith_iff_dist_le_mul.mp
        ((convex_Icc 0 r).lipschitzOnWith_of_nnNorm_deriv_le
          (fun x _ ↦ hg_c1.differentiable one_ne_zero x) fun _ hx ↦ ha_max hx)
      refine ⟨‖deriv g a_max‖₊, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
      calc dist |g x| |g y| = |(|g x| - |g y|)| := Real.dist_eq _ _
        _ ≤ |g x - g y| := abs_abs_sub_abs_le_abs_sub _ _
        _ ≤ (‖deriv g a_max‖₊ : ℝ) * dist x y := by rw [← Real.dist_eq]; exact hlip x hx y hy
    choose Cj hCj using hterm_lip
    let K : ℝ≥0 := ⟨(2 : ℝ) ^ (-(k : ℤ) - 1) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (Cj j : ℝ),
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Cj j).coe_nonneg)⟩
    refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, rademacherBlockTV_def, rademacherBlockTV_def, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ) - 1)),
      ← Finset.sum_sub_distrib]
    calc (2 : ℝ) ^ (-(k : ℤ) - 1) * |∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * |(1 + x) ^ j * (1 - x) ^ (k - j) - 1| -
           (k.choose j : ℝ) * |(1 + y) ^ j * (1 - y) ^ (k - j) - 1|)|
        ≤ (2 : ℝ) ^ (-(k : ℤ) - 1) * ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * (Cj j : ℝ) * dist x y) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((lipschitzOnWith_iff_dist_le_mul.mp (hCj j)) x hx y hy) (Nat.cast_nonneg _)
      _ = (K : ℝ) * dist x y := by rw [← Finset.sum_mul, ← mul_assoc]; rfl

private lemma hasDerivAt_binomial_upperTail (k m : ℕ) (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (a : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.Icc m k,
        (k.choose j : ℝ) * ((1 + x) / 2) ^ j * ((1 - x) / 2) ^ (k - j))
      ((k : ℝ) / 2 * ((Nat.choose (k - 1) (m - 1) : ℝ) *
        ((1 + a) / 2) ^ (m - 1) * ((1 - a) / 2) ^ ((k - 1) - (m - 1)))) a := by
  have hp_deriv : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) (1 / 2 : ℝ) a := by
    simpa using ((hasDerivAt_id a).const_add (1 : ℝ)).div_const 2
  have h1mp_deriv : HasDerivAt (fun x : ℝ ↦ (1 - x) / 2) (-1 / 2 : ℝ) a := by
    simpa [neg_div] using ((hasDerivAt_id a).const_sub (1 : ℝ)).div_const 2
  let term : ℕ → ℝ := fun t ↦
    if t < k then ((k - 1).choose t : ℝ) * ((1 + a) / 2) ^ t * ((1 - a) / 2) ^ (k - 1 - t)
    else 0
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc m k) :
      HasDerivAt (fun x : ℝ ↦ (k.choose j : ℝ) * ((1 + x) / 2) ^ j * ((1 - x) / 2) ^ (k - j))
        ((k : ℝ) / 2 * (term (j - 1) - term j)) a := by
    have hj_ge : 1 ≤ j := hm1.trans (Finset.mem_Icc.mp hj).1
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hpow1 : HasDerivAt (fun x : ℝ ↦ ((1 + x) / 2) ^ j)
        ((j : ℝ) * ((1 + a) / 2) ^ (j - 1) * (1 / 2)) a := by
      simpa [mul_assoc] using hp_deriv.fun_pow j
    have hpow2 : HasDerivAt (fun x : ℝ ↦ ((1 - x) / 2) ^ (k - j))
        (if j = k then 0 else ((k - j : ℕ) : ℝ) * ((1 - a) / 2) ^ (k - j - 1) * (-1 / 2)) a := by
      by_cases hjk : j = k
      · subst hjk; simp only [Nat.sub_self, pow_zero, ↓reduceIte]
        exact hasDerivAt_const a (1 : ℝ)
      · simp only [hjk, ↓reduceIte]; simpa [mul_assoc] using h1mp_deriv.fun_pow (k - j)
    have hmul := (hpow1.fun_mul hpow2).const_mul (k.choose j : ℝ)
    convert hmul using 1
    · funext x; ring
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
      have hid1 : ((k' + 1).choose (j' + 1) : ℝ) * ((j' + 1 : ℕ) : ℝ) =
          ((k' + 1 : ℕ) : ℝ) * (k'.choose j' : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq k' j').symm
      have hterm_prev : term (j' + 1 - 1) = (k'.choose j' : ℝ) * ((1 + a) / 2) ^ j' *
          ((1 - a) / 2) ^ (k' - j') := by
        have hlt : j' < k' + 1 := by omega
        simp only [term, Nat.add_sub_cancel, hlt, ↓reduceIte]
      rw [hterm_prev]
      by_cases hjk : j' + 1 = k' + 1
      · have hj'eq : j' = k' := by omega
        have hterm_k : term (j' + 1) = 0 := by
          have hnlt : ¬ (j' + 1 < k' + 1) := by omega
          simp only [term, hnlt, ↓reduceIte]
        rw [hterm_k]
        simp only [sub_zero, hj'eq, ↓reduceIte, mul_zero, Nat.sub_self, pow_zero, mul_one,
          add_zero, Nat.add_sub_cancel]
        rw [hj'eq] at hid1
        calc ((k' + 1 : ℕ) : ℝ) / 2 * ((k'.choose k' : ℝ) * ((1 + a) / 2) ^ k')
            = (((k' + 1 : ℕ) : ℝ) * (k'.choose k' : ℝ)) * ((1 + a) / 2) ^ k' / 2 := by ring
          _ = (((k' + 1).choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ)) *
                ((1 + a) / 2) ^ k' / 2 := by rw [← hid1]
          _ = ((k' + 1).choose (k' + 1) : ℝ) *
                (((k' + 1 : ℕ) : ℝ) * ((1 + a) / 2) ^ k' * (1 / 2)) := by ring
      · have hlt : j' + 1 < k' + 1 := lt_of_le_of_ne hj_le hjk
        have hterm_j : term (j' + 1) = (k'.choose (j' + 1) : ℝ) * ((1 + a) / 2) ^ (j' + 1) *
            ((1 - a) / 2) ^ (k' - (j' + 1)) := by
          simp only [term, hlt, ↓reduceIte, Nat.add_sub_cancel]
        have hid2 : ((k' + 1).choose (j' + 1) : ℝ) * ((k' - j' : ℕ) : ℝ) =
            ((k' + 1 : ℕ) : ℝ) * (k'.choose (j' + 1) : ℝ) := by
          have h1 := Nat.choose_succ_right_eq (k' + 1) (j' + 1)
          have h2 := Nat.add_one_mul_choose_eq k' (j' + 1)
          rw [show k' + 1 - (j' + 1) = k' - j' by omega] at h1
          exact_mod_cast h1.symm.trans h2.symm
        have hsub_jk : k' + 1 - (j' + 1) = k' - j' := by omega
        simp only [hjk, ↓reduceIte, hterm_j, hsub_jk, Nat.add_sub_cancel]
        calc ((k' + 1 : ℕ) : ℝ) / 2 *
              ((k'.choose j' : ℝ) * ((1 + a) / 2) ^ j' * ((1 - a) / 2) ^ (k' - j') -
                (k'.choose (j' + 1) : ℝ) * ((1 + a) / 2) ^ (j' + 1) *
                  ((1 - a) / 2) ^ (k' - (j' + 1)))
            = (((k' + 1 : ℕ) : ℝ) * (k'.choose j' : ℝ)) *
                ((1 + a) / 2) ^ j' * ((1 - a) / 2) ^ (k' - j') / 2 -
              (((k' + 1 : ℕ) : ℝ) * (k'.choose (j' + 1) : ℝ)) *
                ((1 + a) / 2) ^ (j' + 1) * ((1 - a) / 2) ^ (k' - (j' + 1)) / 2 := by ring
          _ = (((k' + 1).choose (j' + 1) : ℝ) * ((j' + 1 : ℕ) : ℝ)) *
                ((1 + a) / 2) ^ j' * ((1 - a) / 2) ^ (k' - j') / 2 -
              (((k' + 1).choose (j' + 1) : ℝ) * ((k' - j' : ℕ) : ℝ)) *
                ((1 + a) / 2) ^ (j' + 1) * ((1 - a) / 2) ^ (k' - (j' + 1)) / 2 := by
              rw [hid1, hid2]
          _ = ((k' + 1).choose (j' + 1) : ℝ) *
                (((j' + 1 : ℕ) : ℝ) * ((1 + a) / 2) ^ j' * (1 / 2) *
                  ((1 - a) / 2) ^ (k' - j') +
                  ((1 + a) / 2) ^ (j' + 1) * (((k' - j' : ℕ) : ℝ) *
                    ((1 - a) / 2) ^ (k' - j' - 1) * (-1 / 2))) := by
              rw [show k' - (j' + 1) = k' - j' - 1 by omega]; ring
  have htelesc : ∑ j ∈ Finset.Icc m k, (k : ℝ) / 2 * (term (j - 1) - term j) =
      (k : ℝ) / 2 * ((Nat.choose (k - 1) (m - 1) : ℝ) *
        ((1 + a) / 2) ^ (m - 1) * ((1 - a) / 2) ^ ((k - 1) - (m - 1))) := by
    rw [← Finset.mul_sum]; congr 1
    have hIcc : Finset.Icc m k = Finset.Ico m (k + 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_sub_distrib]
    have hreidx : ∑ j ∈ Finset.Ico m (k + 1), term (j - 1) =
        ∑ j ∈ Finset.Ico (m - 1) k, term j :=
      Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun i hi ↦ ⟨i + 1, by simp only [Finset.mem_Ico] at hi ⊢; omega, by omega⟩)
        (fun _ _ ↦ rfl)
    have h1 : Finset.Ico (m - 1) k = insert (m - 1) (Finset.Ico m k) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have h2 : Finset.Ico m (k + 1) = insert k (Finset.Ico m k) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hreidx, h1, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
      h2, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    have hk0 : term k = 0 := by simp only [term, lt_self_iff_false, ↓reduceIte]
    have hm0 : term (m - 1) = ((k - 1).choose (m - 1) : ℝ) * ((1 + a) / 2) ^ (m - 1) *
        ((1 - a) / 2) ^ ((k - 1) - (m - 1)) := by
      have hlt : m - 1 < k := by omega
      simp only [term, hlt, ↓reduceIte]
    rw [hk0, hm0]; ring
  exact htelesc ▸ HasDerivAt.fun_sum hterm

/-- At every $a \in (0, 1)$ where $j_k$ is locally constant, $B_k$ is differentiable with
derivative $\frac{k}{2} \mathbb{P}\{\mathrm{Bin}(k - 1, (1 + a)/2) = j_k(a) - 1\}$
(`lem:binomial-equivalent-derivative`). -/
theorem rademacherBlockTV_hasDerivAt_of_locallyConstant {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hloc : ∃ δ > 0, ∀ x ∈ Metric.ball a δ, rademacherBinomThreshold k x =
      rademacherBinomThreshold k a) :
    HasDerivAt (rademacherBlockTV k)
      ((k : ℝ) / 2 * ((Nat.choose (k - 1) (rademacherBinomThreshold k a - 1) : ℝ) *
        ((1 + a) / 2) ^ (rademacherBinomThreshold k a - 1) *
        ((1 - a) / 2) ^ ((k - 1) - (rademacherBinomThreshold k a - 1)))) a := by
  obtain ⟨δ, hδ0, hδ⟩ := hloc
  set m := rademacherBinomThreshold k a
  let g : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Icc m k,
    (k.choose j : ℝ) * (((1 + x) / 2) ^ j * ((1 - x) / 2) ^ (k - j) - (2 : ℝ) ^ (-(k : ℤ)))
  have hg_deriv : HasDerivAt g
      ((k : ℝ) / 2 * ((Nat.choose (k - 1) (m - 1) : ℝ) *
        ((1 + a) / 2) ^ (m - 1) * ((1 - a) / 2) ^ ((k - 1) - (m - 1)))) a := by
    have hsum := hasDerivAt_binomial_upperTail k m hk
      (rademacherBinomThreshold_ge_one hk ha0.le ha1)
      (rademacherBinomThreshold_le hk ha0.le ha1) a
    convert hsum.sub (hasDerivAt_const a
      (∑ j ∈ Finset.Icc m k, (k.choose j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))) using 1
    · funext x; simp only [g, mul_sub, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  have hev : rademacherBlockTV k =ᶠ[𝓝 a] g := by
    filter_upwards [Metric.ball_mem_nhds a (lt_min hδ0 (lt_min ha0 (sub_pos.mpr ha1)))] with x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hx_ball : x ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle := min_le_left δ (min a (1 - a)); constructor <;> linarith
    have hx0 : 0 ≤ x := by
      have hle := (min_le_right δ (min a (1 - a))).trans (min_le_left a (1 - a)); linarith
    have hx1 : x < 1 := by
      have hle := (min_le_right δ (min a (1 - a))).trans (min_le_right a (1 - a)); linarith
    rw [rademacherBlockTV_eq_binomial_sum hk hx0 hx1, hδ x hx_ball]
  exact hg_deriv.congr_of_eventuallyEq hev

/-- When $((k + k h(t))/2)$ is not an integer, $j_k$ is locally constant around $t$. -/
lemma rademacherBinomThreshold_locallyConstant_of_ne_int {k : ℕ} (_hk : 1 ≤ k) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hne : ((k : ℝ) + (k : ℝ) * rademacherThresholdH t) / 2 ≠
      (⌊((k : ℝ) + (k : ℝ) * rademacherThresholdH t) / 2⌋ : ℝ)) :
    ∃ δ > 0, ∀ z ∈ Metric.ball t δ,
      rademacherBinomThreshold k z = rademacherBinomThreshold k t := by
  let f : ℝ → ℝ := fun x ↦ ((k : ℝ) + (k : ℝ) * rademacherThresholdH x) / 2
  have hf_cont : ContinuousAt f t :=
    (continuousAt_const.add (continuousAt_const.mul ((rademacherThresholdH_continuousOn t
      ⟨ht0.le, ht1⟩).continuousAt (Ico_mem_nhds ht0 ht1)))).div_const 2
  have hgt : (⌊f t⌋ : ℝ) < f t := lt_of_le_of_ne (Int.floor_le (f t)) (Ne.symm hne)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp
    (hf_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hgt, Int.lt_floor_add_one (f t)⟩))
  refine ⟨δ, hδ0, fun z hz ↦ ?_⟩
  have hfz : f z ∈ Set.Ioo (⌊f t⌋ : ℝ) ((⌊f t⌋ : ℝ) + 1) := hδ hz
  rw [rademacherBinomThreshold_def, rademacherBinomThreshold_def]
  change Int.toNat (⌊f z⌋ + 1) = Int.toNat (⌊f t⌋ + 1)
  rw [Int.floor_eq_iff.mpr ⟨hfz.1.le, hfz.2⟩]

/-- Almost everywhere on $(0, 1)$, $B_k$ satisfies the derivative formula
`lem:binomial-equivalent-derivative`. -/
theorem rademacherBlockTV_ae_hasDerivAt {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ a ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      HasDerivAt (rademacherBlockTV k)
        ((k : ℝ) / 2 * ((Nat.choose (k - 1) (rademacherBinomThreshold k a - 1) : ℝ) *
          ((1 + a) / 2) ^ (rademacherBinomThreshold k a - 1) *
          ((1 - a) / 2) ^ ((k - 1) - (rademacherBinomThreshold k a - 1)))) a := by
  let f : ℝ → ℝ := fun x ↦ ((k : ℝ) + (k : ℝ) * rademacherThresholdH x) / 2
  have hf_mono : StrictMonoOn f (Set.Ico 0 1) := fun x hx y hy hxy ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hh := rademacherThresholdH_strictMonoOn hx hy hxy
    dsimp only [f]; nlinarith
  let S : Set ℝ := ⋃ j ∈ Finset.Icc 0 k, {a ∈ Set.Ioo (0 : ℝ) 1 | f a = (j : ℝ)}
  have hS_finite : S.Finite := Set.Finite.biUnion (Finset.Icc 0 k).finite_toSet fun j _ ↦
    Set.Subsingleton.finite fun a₁ ha₁ a₂ ha₂ ↦ hf_mono.injOn ⟨ha₁.1.1.le, ha₁.1.2⟩
      ⟨ha₂.1.1.le, ha₂.1.2⟩ (ha₁.2.trans ha₂.2.symm)
  have hS_null : volume.restrict (Set.Ioo (0 : ℝ) 1) S = 0 := by
    rw [Measure.restrict_apply₀ hS_finite.nullMeasurableSet]
    exact measure_mono_null Set.inter_subset_left (hS_finite.measure_zero volume)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hS_null] with a ha1 ha2
  have hne : f a ≠ (⌊f a⌋ : ℝ) := fun heq ↦ ha2 <| by
    have hfl_ge0 : 0 ≤ ⌊f a⌋ := Int.floor_nonneg.mpr
      (by have hh0 := rademacherThresholdH_nonneg ha1.1.le ha1.2; positivity)
    have hfl_lt_k : ⌊f a⌋ < (k : ℤ) := Int.floor_lt.mpr (by
      have hh1 := rademacherThresholdH_lt_one ha1.1.le ha1.2
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      dsimp only [f]; exact_mod_cast (by nlinarith))
    refine Set.mem_iUnion₂.mpr ⟨Int.toNat ⌊f a⌋, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ha1, ?_⟩
    have hcast : ((Int.toNat ⌊f a⌋ : ℕ) : ℝ) = (⌊f a⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_ge0
    linarith
  exact rademacherBlockTV_hasDerivAt_of_locallyConstant hk ha1.1 ha1.2
    (rademacherBinomThreshold_locallyConstant_of_ne_int hk ha1.1 ha1.2 hne)

/-- Combined statement of `lem:binomial-equivalent-derivative`: local Lipschitz continuity,
pointwise derivative where $j_k$ is locally constant, and a.e. derivative on $(0, 1)$. -/
theorem lem_binomial_equivalent_derivative {k : ℕ} (hk : 1 ≤ k) :
    (∀ r < 1, ∃ K : ℝ≥0, LipschitzOnWith K (rademacherBlockTV k) (Set.Icc 0 r)) ∧
    (∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (∃ δ > 0, ∀ x ∈ Metric.ball a δ, rademacherBinomThreshold k x =
        rademacherBinomThreshold k a) →
      HasDerivAt (rademacherBlockTV k)
        ((k : ℝ) / 2 * ((Nat.choose (k - 1) (rademacherBinomThreshold k a - 1) : ℝ) *
          ((1 + a) / 2) ^ (rademacherBinomThreshold k a - 1) *
          ((1 - a) / 2) ^ ((k - 1) - (rademacherBinomThreshold k a - 1)))) a) ∧
    (∀ᵐ a ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      HasDerivAt (rademacherBlockTV k)
        ((k : ℝ) / 2 * ((Nat.choose (k - 1) (rademacherBinomThreshold k a - 1) : ℝ) *
          ((1 + a) / 2) ^ (rademacherBinomThreshold k a - 1) *
          ((1 - a) / 2) ^ ((k - 1) - (rademacherBinomThreshold k a - 1)))) a) :=
  ⟨fun _ hr ↦ rademacherBlockTV_lipschitzOn k hr,
   fun _ ha hloc ↦ rademacherBlockTV_hasDerivAt_of_locallyConstant hk ha.1 ha.2 hloc,
   rademacherBlockTV_ae_hasDerivAt hk⟩

end Derivative

end Papers.arxiv_2610_10860
