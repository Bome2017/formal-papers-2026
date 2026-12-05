module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.MultiFormDensityBase
public import PaperLib.NumberTheory.Sieve.ErdosOnePower
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Form Squarefree Equidistribution and Complete Failure Densities (`arXiv:2610.07214`)

This module formalizes Section 4 (`thm:sf`, `rem:sfscope`, `thm:conditional`, `cor:infinitude`,
`rem:density`, and `rem:cofinite`) of Shen Harman and Dana Paquin, *"The One-Power Erdős
Conjecture for Primes $p \equiv 7 \pmod{36}$"* (`arXiv:2610.07214`).

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms).

## Main declarations

- `tendsto_admissible_window_squarefree_density` and
  `tendsto_admissible_window_squarefree_density_unrestricted`: joint squarefree relative density
  `eFactor A.card` for any finite set `A : Finset ℕ` of admissible exponents contained in a window
  of width at most `19` (`rem:sfscope`).
- `tendsto_fourForm_subset_squarefree_density`: squarefree equidistribution (`thm:sf`) for every
  subset `T : Finset (Fin 4)` of the four linear forms `fourFormNat (xCoord p) i`.
- `nthAdmissibleExponent`, `firstAdmissibleExponents`, and API lemmas (`nthAdmissibleExponent_def`,
  `nthAdmissibleExponent_strictMono`, `isAdmissibleExponent_nthAdmissibleExponent`,
  `firstAdmissibleExponents_def`, `card_firstAdmissibleExponents`,
  `firstAdmissibleExponents_four`, `firstAdmissibleExponents_admissible`,
  `firstAdmissibleExponents_window_le`).
- `tendsto_first_admissible_exponents_all_fail_density`: unconditional failure density
  `rhoFactor r` (`1 ≤ r ≤ 16`) for failing all of the first `r` admissible exponents
  (`thm:conditional`, `rem:sfscope`).
- `tendsto_representable_le_three_density` (`thm:conditional`) and
  `tendsto_complete_failure_density` (`cor:infinitude`): relative densities `1 - rhoFactor 4` and
  `rhoFactor 4`.
- `infinite_completeFailures` (`cor:infinitude`): infinitude of complete-failure primes
  `p ≡ 7 [MOD 36]`.
- `upper_density_cofinite_exceptional_le` and
  `upper_density_cofinite_exceptional_lt_ten_pow_neg_26` (`rem:cofinite`): unconditional upper
  density bounds `≤ rhoFactor r` (`1 ≤ r ≤ 16`) and `< 10 ^ (-26 : ℤ)` for the exceptional primes
  in the cofiniteness conjecture.

## Source correspondence

- `Harman-Paquin-arXiv.tex`, Section 4:
  `\label{thm:sf}`, and `\label{rem:cofinite}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_07214

public section

/-! ### 1. Truncated Good-Tuple Euler Product Limit -/

private noncomputable def tupleCoeff {t : ℕ} (d : Fin t → ℕ) : ℝ :=
  (∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) /
    ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ)

private lemma finset_lcm_eq_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (f i) (f j)) :
    s.lcm f = ∏ i ∈ s, f i := by
  refine Nat.dvd_antisymm
    (Finset.lcm_dvd fun i hi ↦ Finset.dvd_prod_of_mem f hi) ?_
  refine Finset.prod_dvd_of_isRelPrime (fun i hi j hj hij ↦
    Nat.coprime_iff_isRelPrime.mp (hcop hi hj hij)) fun i hi ↦
    Finset.dvd_lcm hi

private lemma abs_tupleCoeff_le {t : ℕ} {d : Fin t → ℕ} (hd : IsGoodDivisorTuple d) :
    |tupleCoeff d| ≤
      (2 : ℝ) ^ (Finset.univ.lcm d).primeFactors.card /
        ((Finset.univ.lcm d : ℕ) : ℝ) ^ 2 := by
  obtain ⟨hd_sq, _, hd_pair⟩ := isGoodDivisorTuple_iff.mp hd
  set L : ℕ := Finset.univ.lcm d
  have hL_eq : L = ∏ i : Fin t, d i :=
    finset_lcm_eq_prod_of_pairwise_coprime Finset.univ d fun i _ j _ hij ↦ hd_pair hij
  have hL_sq : Squarefree L := Nat.squarefree_lcm_univ_of_squarefree hd_sq
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL_sq.ne_zero
  have htot_eq : ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ) = (((L ^ 2).totient : ℕ) : ℝ) := by
    have hpair_sq : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).Pairwise
        fun i j ↦ Nat.Coprime (d i ^ 2) (d j ^ 2) :=
      fun i _ j _ hij ↦ (hd_pair hij).pow 2 2
    have htotN : ∏ i : Fin t, (d i ^ 2).totient = (L ^ 2).totient := by
      rw [← finset_prod_totient_of_pairwise_coprime Finset.univ (fun i ↦ d i ^ 2) hpair_sq,
        Finset.prod_pow, hL_eq]
    exact_mod_cast htotN
  have hL_pf_pr : ∀ q ∈ L.primeFactors, q.Prime :=
    fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have hL_pf_prod : ∏ q ∈ L.primeFactors, q = L := Nat.prod_primeFactors_of_squarefree hL_sq
  have htot_ge :
      (L : ℝ) ^ 2 / (2 : ℝ) ^ L.primeFactors.card ≤ (((L ^ 2).totient : ℕ) : ℝ) := by
    conv_rhs => rw [← hL_pf_prod, totient_sq_prod_primes L.primeFactors hL_pf_pr]
    have hL_r : (L : ℝ) = ∏ q ∈ L.primeFactors, (q : ℝ) := by
      conv_lhs => rw [← hL_pf_prod]
      push_cast
      rfl
    have h2_prod : (2 : ℝ) ^ L.primeFactors.card = ∏ _q ∈ L.primeFactors, (2 : ℝ) :=
      (Finset.prod_const (2 : ℝ)).symm
    rw [hL_r, ← Finset.prod_pow, h2_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q hq ↦ ?_
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hL_pf_pr q hq).two_le
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hmu_le : |∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rcases ArithmeticFunction.moebius_eq_or (d i) with h | h | h <;> rw [h] <;> norm_num
  have htot_pos : (0 : ℝ) < (((L ^ 2).totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hL_pos 2)
  rw [tupleCoeff, abs_div, htot_eq, abs_of_pos htot_pos]
  calc |∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)| / (((L ^ 2).totient : ℕ) : ℝ)
      ≤ 1 / (((L ^ 2).totient : ℕ) : ℝ) := div_le_div_of_nonneg_right hmu_le htot_pos.le
    _ ≤ 1 / ((L : ℝ) ^ 2 / (2 : ℝ) ^ L.primeFactors.card) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) htot_ge
    _ = (2 : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ 2 := by field_simp

private lemma tendsto_prod_primesLE_ge_five {t : ℕ} (ht : t ≤ 19) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ∏ q ∈ (Nat.primesLE M).filter (5 ≤ ·), (1 - (t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))))
      Filter.atTop (nhds (eFactor t)) := by
  let T := {q : Nat.Primes // 5 ≤ (q : ℕ)}
  let f : T → ℝ := fun q ↦ 1 - (t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
  have hq5 : ∀ q : T, (5 : ℝ) ≤ (q : ℝ) := fun q ↦ by exact_mod_cast q.2
  have hden_pos : ∀ q : T, 0 < (q : ℝ) * ((q : ℝ) - 1) := fun q ↦ by
    have hq := hq5 q
    nlinarith
  have hpos : ∀ q : T, 0 < f q := fun q ↦ by
    have hq := hq5 q
    have htr : (t : ℝ) ≤ 19 := by exact_mod_cast ht
    have hlt : (t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) < 1 := by
      rw [div_lt_one (hden_pos q)]
      nlinarith
    exact sub_pos.mpr hlt
  have hg_sum : Summable (fun q : T ↦ -((t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)))) := by
    have hinv2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by simp
    let toNat : T → ℕ := fun q ↦ (q.1 : ℕ)
    have htoNat_inj : Function.Injective toNat := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hq_inv : Summable (fun q : T ↦ (2 * (t : ℝ)) * ((q : ℝ) ^ 2)⁻¹) :=
      (hinv2.comp_injective htoNat_inj).mul_left (2 * (t : ℝ))
    refine (Summable.of_nonneg_of_le
      (fun q ↦ div_nonneg (Nat.cast_nonneg t) (hden_pos q).le) (fun q ↦ ?_) hq_inv).neg
    have hq := hq5 q
    have hq_sq : (q : ℝ) ^ 2 ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1)) := by nlinarith
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    rw [show (2 * (t : ℝ)) * ((q : ℝ) ^ 2)⁻¹ = (2 * (t : ℝ)) / (q : ℝ) ^ 2 by ring,
      div_le_div_iff₀ (hden_pos q) (by positivity)]
    nlinarith
  have hlog_sum : Summable (fun q : T ↦ Real.log (f q)) := by
    simpa [f, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg_sum
  let toNat : T → ℕ := fun q ↦ (q.1 : ℕ)
  let s : ℕ → Finset T := fun M ↦
    ((Nat.primesLE M).filter (5 ≤ ·)).preimage toNat fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hs_tendsto : Filter.Tendsto s Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup toNat, fun M hM q hqF ↦ ?_⟩
    exact Finset.mem_preimage.mpr
      (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Finset.le_sup (f := toNat) hqF).trans hM,
        q.1.2⟩, q.2⟩)
  have hsum_lim : Filter.Tendsto (fun M : ℕ ↦ ∑ q ∈ s M, Real.log (f q)) Filter.atTop
      (nhds (∑' q : T, Real.log (f q))) :=
    hlog_sum.hasSum.comp hs_tendsto
  have hexp_lim := (Real.continuous_exp.tendsto _).comp hsum_lim
  rw [Real.rexp_tsum_eq_tprod hpos hlog_sum, ← eFactor_def] at hexp_lim
  refine hexp_lim.congr fun M ↦ ?_
  dsimp only [Function.comp_def]
  rw [Real.exp_sum]
  have hprod_eq : ∏ q ∈ s M, Real.exp (Real.log (f q)) = ∏ q ∈ s M, f q :=
    Finset.prod_congr rfl fun q _ ↦ Real.exp_log (hpos q)
  rw [hprod_eq]
  refine Finset.prod_preimage toNat ((Nat.primesLE M).filter (5 ≤ ·))
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
    (fun p ↦ 1 - (t : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
    fun p hp hnot ↦ False.elim ?_
  obtain ⟨hp_le, hp_5⟩ := Finset.mem_filter.mp hp
  exact hnot ⟨⟨⟨p, (Nat.mem_primesLE.mp hp_le).2⟩, hp_5⟩, rfl⟩

private lemma tendsto_sum_goodTuplesUpTo {t : ℕ} (ht : t ≤ 19) :
    Filter.Tendsto (fun B : ℕ ↦ ∑ d ∈ goodTuplesUpTo t B, tupleCoeff d)
      Filter.atTop (nhds (eFactor t)) := by
  have hprod := tendsto_prod_primesLE_ge_five ht
  set C : ℝ := ((2 * (2 ^ t - 1) : ℕ) : ℝ)
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have htail : Filter.Tendsto (fun B : ℕ ↦ latticeSum C / Real.sqrt (B : ℝ))
      Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun B : ℕ ↦ Real.sqrt (B : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hsqrt
  rw [Metric.tendsto_atTop] at hprod htail ⊢
  intro ε hε
  obtain ⟨B₁, hB₁⟩ := hprod (ε / 2) (by linarith)
  obtain ⟨B₂, hB₂⟩ := htail (ε / 2) (by linarith)
  refine ⟨max 1 (max B₁ B₂), fun B hB ↦ ?_⟩
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
  have hB_le1 : B₁ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hB_le2 : B₂ ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB
  have hsub : goodTuplesUpTo t B ⊆ goodTuplesPrimeLE t B := by
    intro d hd
    obtain ⟨hd_Icc, hd_good⟩ := mem_goodTuplesUpTo.mp hd
    obtain ⟨_, hd_cop6, _⟩ := isGoodDivisorTuple_iff.mp hd_good
    refine mem_goodTuplesPrimeLE.mpr ⟨hd_good, fun i q hq ↦ ?_⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq_dvd := Nat.dvd_of_mem_primeFactors hq
    have hq_le : q ≤ B := (Nat.le_of_mem_primeFactors hq).trans (hd_Icc i).2
    have hq5 : 5 ≤ q := by
      have hq2 : q ≠ 2 := fun h ↦ by
        subst h; exact hq_pr.not_dvd_one ((hd_cop6 i) ▸ Nat.dvd_gcd hq_dvd (by decide : 2 ∣ 6))
      have hq3 : q ≠ 3 := fun h ↦ by
        subst h; exact hq_pr.not_dvd_one ((hd_cop6 i) ▸ Nat.dvd_gcd hq_dvd (by decide : 3 ∣ 6))
      have hq4 : q ≠ 4 := fun h ↦ (by decide : ¬ Nat.Prime 4) (h ▸ hq_pr)
      have hq2_le := hq_pr.two_le
      omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq_le, hq_pr⟩, hq5⟩
  set P := (Nat.primesLE B).filter (5 ≤ ·)
  have hP_pr : ∀ q ∈ P, q.Prime := fun q hq ↦ (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
  set M_prod : ℕ := ∏ q ∈ P, q
  have hM_pos : 0 < M_prod := Finset.prod_pos fun q hq ↦ (hP_pr q hq).pos
  set sL := (Finset.Icc 1 M_prod).filter (fun L : ℕ ↦ Squarefree L ∧ (B : ℝ) < (L : ℝ))
  have hdiff_sub : goodTuplesPrimeLE t B \ goodTuplesUpTo t B ⊆ sL.biUnion (tupleLcmFinset t) := by
    intro d hd
    rw [Finset.mem_sdiff, mem_goodTuplesPrimeLE, mem_goodTuplesUpTo] at hd
    rcases hd with ⟨⟨hd_good, hd_pf⟩, hd_not⟩
    obtain ⟨hd_sq, _, hd_pair⟩ := isGoodDivisorTuple_iff.mp hd_good
    set L : ℕ := Finset.univ.lcm d
    have hL_eq : L = ∏ i : Fin t, d i :=
      finset_lcm_eq_prod_of_pairwise_coprime Finset.univ d fun i _ j _ hij ↦ hd_pair hij
    have hL_sq : Squarefree L := Nat.squarefree_lcm_univ_of_squarefree hd_sq
    have hL_pos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL_sq.ne_zero
    have hL_pf_sub : L.primeFactors ⊆ P := by
      rw [hL_eq, primeFactors_finset_prod_of_ne_zero Finset.univ d fun i _ ↦ (hd_sq i).ne_zero]
      exact Finset.biUnion_subset.mpr fun i _ ↦ hd_pf i
    have hL_le_M : L ≤ M_prod := by
      calc L = ∏ q ∈ L.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hL_sq).symm
        _ ≤ ∏ q ∈ P, q := Finset.prod_le_prod_of_subset_of_one_le hL_pf_sub
            fun q hq _ ↦ (hP_pr q hq).one_le
    have hBL : B < L := by
      by_contra hle
      apply hd_not
      refine ⟨fun i ↦ ⟨Nat.one_le_iff_ne_zero.mpr (hd_sq i).ne_zero, ?_⟩, hd_good⟩
      exact (Nat.le_of_dvd hL_pos (Finset.dvd_lcm (Finset.mem_univ i))).trans (Nat.le_of_not_lt hle)
    refine Finset.mem_biUnion.mpr ⟨L, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hL_pos, hL_le_M⟩, hL_sq, by exact_mod_cast hBL⟩, ?_⟩
    exact mem_tupleLcmFinset.mpr ⟨fun i ↦ Nat.mem_divisors.mpr
      ⟨Finset.dvd_lcm (Finset.mem_univ i), hL_sq.ne_zero⟩, rfl⟩
  have hdisj : (sL : Set ℕ).PairwiseDisjoint (tupleLcmFinset t) := by
    intro L₁ _ L₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    exact hne ((mem_tupleLcmFinset.mp hd₁).2.symm.trans (mem_tupleLcmFinset.mp hd₂).2)
  have hdiff_eq : ∑ d ∈ goodTuplesUpTo t B, tupleCoeff d -
      ∏ q ∈ P, (1 - (t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) =
      -(∑ d ∈ goodTuplesPrimeLE t B \ goodTuplesUpTo t B, tupleCoeff d) := by
    have hprime_sum : ∑ d ∈ goodTuplesPrimeLE t B, tupleCoeff d =
        ∏ q ∈ P, (1 - (t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
      simpa only [tupleCoeff] using sum_goodTuplesPrimeLE_eq_prod t B
    rw [← hprime_sum, ← Finset.sum_sdiff hsub]
    ring
  have htail_bd : |∑ d ∈ goodTuplesPrimeLE t B \ goodTuplesUpTo t B, tupleCoeff d| ≤
      latticeSum C / Real.sqrt (B : ℝ) := by
    calc |∑ d ∈ goodTuplesPrimeLE t B \ goodTuplesUpTo t B, tupleCoeff d|
        ≤ ∑ d ∈ goodTuplesPrimeLE t B \ goodTuplesUpTo t B, |tupleCoeff d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ goodTuplesPrimeLE t B \ goodTuplesUpTo t B,
            (2 : ℝ) ^ (Finset.univ.lcm d).primeFactors.card /
              ((Finset.univ.lcm d : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun d hd ↦
            abs_tupleCoeff_le (mem_goodTuplesPrimeLE.mp (Finset.mem_sdiff.mp hd).1).1
      _ ≤ ∑ d ∈ sL.biUnion (tupleLcmFinset t),
            (2 : ℝ) ^ (Finset.univ.lcm d).primeFactors.card /
              ((Finset.univ.lcm d : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub fun _ _ _ ↦ by positivity
      _ = ∑ L ∈ sL, ∑ d ∈ tupleLcmFinset t L,
            (2 : ℝ) ^ (Finset.univ.lcm d).primeFactors.card /
              ((Finset.univ.lcm d : ℕ) : ℝ) ^ 2 :=
          Finset.sum_biUnion hdisj
      _ = ∑ L ∈ sL, ((tupleLcmFinset t L).card : ℝ) *
            ((2 : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun L _ ↦ ?_
          have hconst : ∀ d ∈ tupleLcmFinset t L,
              (2 : ℝ) ^ (Finset.univ.lcm d).primeFactors.card /
                ((Finset.univ.lcm d : ℕ) : ℝ) ^ 2 =
                (2 : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ 2 := fun d hd ↦ by
            rw [(mem_tupleLcmFinset.mp hd).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ L ∈ sL, C ^ L.primeFactors.card / (L : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun L hL ↦ ?_
          obtain ⟨hIcc, hL_sq, _⟩ := Finset.mem_filter.mp hL
          have hL_pos : 0 < L := (Finset.mem_Icc.mp hIcc).1
          rw [card_tupleLcmFinset_eq_of_squarefree t hL_pos hL_sq]
          have hCeq : C = ((2 ^ t - 1 : ℕ) : ℝ) * 2 := by
            simp only [C]; push_cast; ring
          rw [Nat.cast_pow, hCeq, mul_pow]; ring
      _ ≤ latticeSum C / Real.sqrt (B : ℝ) :=
          sum_pow_omega_div_sq_gt_le C hC0 (by exact_mod_cast hB1) M_prod
  have h1 := hB₁ B hB_le1
  have h2 := hB₂ B hB_le2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (latticeSum_nonneg C hC0)
    (Real.sqrt_nonneg _))] at h2
  rw [Real.dist_eq] at h1 ⊢
  calc |∑ d ∈ goodTuplesUpTo t B, tupleCoeff d - eFactor t|
      = |(-(∑ d ∈ goodTuplesPrimeLE t B \ goodTuplesUpTo t B, tupleCoeff d)) +
          (∏ q ∈ P, (1 - (t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) - eFactor t)| := by
          rw [← hdiff_eq]; congr 1; ring
    _ ≤ |-(∑ d ∈ goodTuplesPrimeLE t B \ goodTuplesUpTo t B, tupleCoeff d)| +
          |∏ q ∈ P, (1 - (t : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) - eFactor t| :=
          abs_add_le _ _
    _ < latticeSum C / Real.sqrt (B : ℝ) + ε / 2 := by
          rw [abs_neg]; exact add_lt_add_of_le_of_lt htail_bd h1
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-! ### 2. Master Multi-Form Squarefree Density Theorem -/

private noncomputable def truncMobius (c B p : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ d ^ 2 ∣ p - c), (ArithmeticFunction.moebius d : ℝ)

private noncomputable def tailMobius (c B p : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Ioc B (p - c)).filter (fun d ↦ d ^ 2 ∣ p - c),
    (ArithmeticFunction.moebius d : ℝ)

private lemma truncMobius_add_tailMobius {c B p : ℕ} (hcp : c < p) :
    truncMobius c B p + tailMobius c B p = if Squarefree (p - c) then 1 else 0 := by
  have h0 : 0 < p - c := Nat.sub_pos_of_lt hcp
  have hdisj : Disjoint ((Finset.Icc 1 B).filter (fun d ↦ d ^ 2 ∣ p - c))
      ((Finset.Ioc B (p - c)).filter (fun d ↦ d ^ 2 ∣ p - c)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd2).1).1
    omega
  have hunion : ((Finset.Icc 1 B).filter (fun d ↦ d ^ 2 ∣ p - c)) ∪
      ((Finset.Ioc B (p - c)).filter (fun d ↦ d ^ 2 ∣ p - c)) =
      (Finset.Icc 1 (max B (p - c))).filter (fun d ↦ d ^ 2 ∣ p - c) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsumZ := Nat.sum_moebius_sq_dvd_eq_ite h0 (s := Finset.Icc 1 (max B (p - c)))
    fun d hd ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0d ↦ by
        rw [h0d, zero_pow (by decide : 2 ≠ 0), zero_dvd_iff] at hd; omega,
      (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans
        ((Nat.le_of_dvd h0 hd).trans (le_max_right B (p - c)))⟩
  have hsumR : ∑ d ∈ (Finset.Icc 1 (max B (p - c))).filter (fun d ↦ d ^ 2 ∣ p - c),
      (ArithmeticFunction.moebius d : ℝ) = if Squarefree (p - c) then 1 else 0 := by
    have hcast : (∑ d ∈ (Finset.Icc 1 (max B (p - c))).filter (fun d ↦ d ^ 2 ∣ p - c),
        (ArithmeticFunction.moebius d : ℝ)) =
        ((∑ d ∈ (Finset.Icc 1 (max B (p - c))).filter (fun d ↦ d ^ 2 ∣ p - c),
          (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hsumZ]
    split_ifs <;> simp
  rw [truncMobius, tailMobius, ← Finset.sum_union hdisj, hunion, hsumR]

private lemma abs_truncMobius_le {c B p : ℕ} (hcp : c < p) :
    |truncMobius c B p| ≤ (sqfreeDivCount c p : ℝ) := by
  have h0 : 0 < p - c := Nat.sub_pos_of_lt hcp
  have hsplit : truncMobius c B p =
      ∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c),
        (ArithmeticFunction.moebius d : ℝ) := by
    rw [truncMobius, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hsq : Squarefree d
    · simp [hsq]
    · simp [hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  have hsub : (Finset.Icc 1 B).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c) ⊆
      (Finset.Icc 1 p).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c) := by
    intro d hd
    obtain ⟨hd_Icc, hd_sq, hd_dvd⟩ := Finset.mem_filter.mp hd
    have hd_le : d ≤ p := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans
      ((Nat.le_of_dvd h0 hd_dvd).trans (Nat.sub_le p c))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd_Icc).1, hd_le⟩, hd_sq, hd_dvd⟩
  rw [hsplit, sqfreeDivCount_def]
  calc |∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c),
          (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ (Finset.Icc 1 B).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c),
          |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ (Finset.Icc 1 B).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ by
          rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
    _ ≤ ∑ _d ∈ (Finset.Icc 1 p).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c), (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le_one
    _ = _ := by simp

private lemma abs_tailMobius_le (c B p : ℕ) :
    |tailMobius c B p| ≤ (sqfreeDivTailCount c (B : ℝ) p : ℝ) := by
  classical
  have hsplit : tailMobius c B p =
      ∑ d ∈ (Finset.Ioc B (p - c)).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c),
        (ArithmeticFunction.moebius d : ℝ) := by
    rw [tailMobius, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hsq : Squarefree d
    · simp [hsq]
    · simp [hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  have hsub : (Finset.Ioc B (p - c)).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c) ⊆
      (Finset.Icc 1 p).filter (fun d : ℕ ↦ (B : ℝ) < (d : ℝ) ∧ Squarefree d ∧ d ^ 2 ∣ p - c) := by
    intro d hd
    obtain ⟨hd_Ioc, hd_sq, hd_dvd⟩ := Finset.mem_filter.mp hd
    obtain ⟨hBd, hdp⟩ := Finset.mem_Ioc.mp hd_Ioc
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hdp.trans (Nat.sub_le p c)⟩,
        by exact_mod_cast hBd, hd_sq, hd_dvd⟩
  rw [hsplit, sqfreeDivTailCount_def]
  calc |∑ d ∈ (Finset.Ioc B (p - c)).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c),
          (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ (Finset.Ioc B (p - c)).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c),
          |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ (Finset.Ioc B (p - c)).filter (fun d ↦ Squarefree d ∧ d ^ 2 ∣ p - c), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ by
          rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
    _ ≤ ∑ _d ∈ (Finset.Icc 1 p).filter
          (fun d : ℕ ↦ (B : ℝ) < (d : ℝ) ∧ Squarefree d ∧ d ^ 2 ∣ p - c), (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le_one
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma cross_term_bound {t : ℕ} (ht1 : 1 ≤ t) (ht17 : t ≤ 17)
    (c : Fin t → ℕ) (c_max : ℕ) (hc : ∀ i : Fin t, c i ≤ c_max)
    {N : ℝ} (hN : Real.exp 36 ≤ N) (S : Finset (Fin t)) (hS : S ≠ Finset.univ) :
    let B := ⌊(Real.log N) ^ 128⌋₊
    let P_set := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
      p.Prime ∧ p ≡ 7 [MOD 36] ∧ c_max < p
    let Z : Fin t → ℕ → ℝ := fun i p ↦ if i ∈ S then truncMobius (c i) B p else tailMobius (c i) B p
    |∑ p ∈ P_set, ∏ i : Fin t, Z i p| ≤
      2 * latticeSum ((2 ^ 32 - 1 : ℕ) : ℝ) ^ 17 * (N / (Real.log N) ^ 2) := by
  intro B P_set Z
  have hlog36 : (36 : ℝ) ≤ Real.log N := by
    simpa using Real.log_le_log (Real.exp_pos 36) hN
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos 36) hN
  have hlog_pos : 0 < Real.log N := by linarith
  have hy_ge4 : (4 : ℝ) ≤ (Real.log N) ^ 128 := by
    have h1 : (2 : ℝ) ≤ Real.log N := by linarith
    have h2 : (2 : ℝ) ^ 128 ≤ (Real.log N) ^ 128 := pow_le_pow_left₀ (by positivity) h1 128
    linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ 128 by norm_num]
  have hB_pos : 0 < B := Nat.floor_pos.mpr (by linarith)
  have hB_ge_quarter : (Real.log N) ^ 128 / 4 ≤ (B : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log N) ^ 128)
    linarith
  have hsqrtB : (Real.log N) ^ 64 / 2 ≤ Real.sqrt (B : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq : ((Real.log N) ^ 64 / 2) ^ 2 = (Real.log N) ^ 128 / 4 := by ring
    rwa [hsq]
  have hsqrtB_inv : 1 / Real.sqrt (B : ℝ) ≤ 2 / ((Real.log N) ^ 2) ^ 32 := by
    have hpos64 : 0 < (Real.log N) ^ 64 / 2 := by positivity
    rw [show ((Real.log N) ^ 2) ^ 32 = (Real.log N) ^ 64 by ring]
    calc 1 / Real.sqrt (B : ℝ) ≤ 1 / ((Real.log N) ^ 64 / 2) :=
          div_le_div_of_nonneg_left zero_le_one hpos64 hsqrtB
      _ = 2 / (Real.log N) ^ 64 := by ring
  let F : Fin t → ℕ → ℝ := fun i n ↦
    if i ∈ S then (sqfreeDivCount (c i) n : ℝ) else (sqfreeDivTailCount (c i) (B : ℝ) n : ℝ)
  have hF0 : ∀ i n, 0 ≤ F i n := fun i n ↦ by dsimp only [F]; split_ifs <;> positivity
  have hP_sub : P_set ⊆ Finset.Ioc c_max ⌊N⌋₊ := fun p hp ↦ by
    obtain ⟨hIcc, _, _, hcmp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ioc.mpr ⟨hcmp, (Finset.mem_Icc.mp hIcc).2⟩
  have hZF : ∀ p ∈ P_set, |∏ i : Fin t, Z i p| ≤ ∏ i : Fin t, F i p := fun p hp ↦ by
    have hcp : ∀ i : Fin t, c i < p := fun i ↦
      lt_of_le_of_lt (hc i) (Finset.mem_filter.mp hp).2.2.2
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    dsimp only [Z, F]
    split_ifs
    · exact abs_truncMobius_le (hcp i)
    · exact abs_tailMobius_le (c i) B p
  have hsum_le : |∑ p ∈ P_set, ∏ i : Fin t, Z i p| ≤
      ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, ∏ i : Fin t, F i n := by
    calc |∑ p ∈ P_set, ∏ i : Fin t, Z i p|
        ≤ ∑ p ∈ P_set, |∏ i : Fin t, Z i p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P_set, ∏ i : Fin t, F i p := Finset.sum_le_sum hZF
      _ ≤ ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, ∏ i : Fin t, F i n :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦
            Finset.prod_nonneg fun i _ ↦ hF0 i _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin t, i₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hS (Finset.eq_univ_iff_forall.mpr hall)
  set L₀ : ℝ := latticeSum ((2 ^ 32 - 1 : ℕ) : ℝ)
  have hL₀_ge1 : 1 ≤ L₀ := one_le_latticeSum _ (Nat.cast_nonneg _)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀_ge1
  have hmom_i0 : ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, F i₀ n ^ 32 ≤
      (2 * L₀ / ((Real.log N) ^ 2) ^ 32) * N := by
    have hsub_i : Finset.Ioc c_max ⌊N⌋₊ ⊆ Finset.Ioc (c i₀) ⌊N⌋₊ :=
      Finset.Ioc_subset_Ioc_left (hc i₀)
    have hF_eq : ∀ n, F i₀ n = (sqfreeDivTailCount (c i₀) (B : ℝ) n : ℝ) := fun n ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hi₀
    simp_rw [hF_eq]
    calc ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, (sqfreeDivTailCount (c i₀) (B : ℝ) n : ℝ) ^ 32
        ≤ ∑ n ∈ Finset.Ioc (c i₀) ⌊N⌋₊, (sqfreeDivTailCount (c i₀) (B : ℝ) n : ℝ) ^ 32 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_i fun _ _ _ ↦ by positivity
      _ ≤ (L₀ / Real.sqrt (B : ℝ)) * (⌊N⌋₊ : ℝ) :=
          sum_Ioc_sqfreeDivTailCount_pow_le (by decide : 1 ≤ 32) (c i₀) ⌊N⌋₊
            (by exact_mod_cast hB_pos)
      _ ≤ (L₀ * (2 / ((Real.log N) ^ 2) ^ 32)) * N := by
          refine mul_le_mul ?_ (Nat.floor_le hN_pos.le) (Nat.cast_nonneg _)
            (mul_nonneg hL₀_pos.le (by positivity))
          rw [div_eq_mul_one_div L₀ (Real.sqrt (B : ℝ))]
          exact mul_le_mul_of_nonneg_left hsqrtB_inv hL₀_pos.le
      _ = (2 * L₀ / ((Real.log N) ^ 2) ^ 32) * N := by ring
  have hmom_other : ∀ j : Fin t, ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, F j n ^ 32 ≤ L₀ * N := by
    intro j
    have hsub_j : Finset.Ioc c_max ⌊N⌋₊ ⊆ Finset.Ioc (c j) ⌊N⌋₊ :=
      Finset.Ioc_subset_Ioc_left (hc j)
    have hFj_le : ∀ n, F j n ≤ (sqfreeDivCount (c j) n : ℝ) := fun n ↦ by
      dsimp only [F]
      split_ifs
      · exact le_rfl
      · exact Nat.cast_le.mpr (sqfreeDivTailCount_le_sqfreeDivCount (c j) (B : ℝ) n)
    calc ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, F j n ^ 32
        ≤ ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, (sqfreeDivCount (c j) n : ℝ) ^ 32 :=
          Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (hF0 j n) (hFj_le n) 32
      _ ≤ ∑ n ∈ Finset.Ioc (c j) ⌊N⌋₊, (sqfreeDivCount (c j) n : ℝ) ^ 32 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_j fun _ _ _ ↦ by positivity
      _ ≤ L₀ * (⌊N⌋₊ : ℝ) := sum_Ioc_sqfreeDivCount_pow_le (by decide : 1 ≤ 32) (c j) ⌊N⌋₊
      _ ≤ L₀ * N := mul_le_mul_of_nonneg_left (Nat.floor_le hN_pos.le) hL₀_pos.le
  have hdyadic := sum_prod_fin_le_of_le_two_pow (m := 5) (by omega : t ≤ 2 ^ 5)
    (Finset.Ioc c_max ⌊N⌋₊) F hF0
  rw [show (2 ^ 5 : ℕ) = 32 by decide] at hdyadic
  have hcard_le : ((Finset.Ioc c_max ⌊N⌋₊).card : ℝ) ≤ N := by
    calc ((Finset.Ioc c_max ⌊N⌋₊).card : ℝ) ≤ (⌊N⌋₊ : ℝ) := by
          exact_mod_cast (by rw [Nat.card_Ioc]; omega : (Finset.Ioc c_max ⌊N⌋₊).card ≤ ⌊N⌋₊)
      _ ≤ N := Nat.floor_le hN_pos.le
  have hprod_split : (∏ j : Fin t, ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, F j n ^ 32) =
      (∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, F i₀ n ^ 32) *
        ∏ j ∈ Finset.univ.erase i₀, ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, F j n ^ 32 :=
    (Finset.mul_prod_erase Finset.univ
      (fun j ↦ ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, F j n ^ 32) (Finset.mem_univ i₀)).symm
  have hother_prod : (∏ j ∈ Finset.univ.erase i₀,
      ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, F j n ^ 32) ≤ (L₀ * N) ^ (t - 1) := by
    calc (∏ j ∈ Finset.univ.erase i₀, ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, F j n ^ 32)
        ≤ ∏ _j ∈ Finset.univ.erase i₀, (L₀ * N) :=
          Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun n _ ↦ pow_nonneg (hF0 j n) 32)
            fun j _ ↦ hmom_other j
      _ = (L₀ * N) ^ (Finset.univ.erase i₀).card := Finset.prod_const (L₀ * N)
      _ = (L₀ * N) ^ (t - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hpow32 : (∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, ∏ i : Fin t, F i n) ^ 32 ≤
      (2 * L₀ ^ 17 * (N / (Real.log N) ^ 2)) ^ 32 := by
    calc (∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, ∏ i : Fin t, F i n) ^ 32
        ≤ (∏ i : Fin t, ∑ n ∈ Finset.Ioc c_max ⌊N⌋₊, F i n ^ 32) *
            ((Finset.Ioc c_max ⌊N⌋₊).card : ℝ) ^ (32 - t) := hdyadic
      _ ≤ ((2 * L₀ / ((Real.log N) ^ 2) ^ 32) * N) * (L₀ * N) ^ (t - 1) * N ^ (32 - t) := by
          rw [hprod_split]
          refine mul_le_mul
            (mul_le_mul hmom_i0 hother_prod
              (Finset.prod_nonneg fun j _ ↦ Finset.sum_nonneg fun n _ ↦ pow_nonneg (hF0 j n) 32)
              (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hL₀_pos.le)
                (pow_nonneg (sq_nonneg _) 32)) hN_pos.le))
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le (32 - t))
            (pow_nonneg (Nat.cast_nonneg _) (32 - t))
            (mul_nonneg
              (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hL₀_pos.le)
                (pow_nonneg (sq_nonneg _) 32)) hN_pos.le)
              (pow_nonneg (mul_nonneg hL₀_pos.le hN_pos.le) (t - 1)))
      _ = 2 * L₀ ^ t * (N / (Real.log N) ^ 2) ^ 32 := by
          have hN_pow : N * N ^ (t - 1) * N ^ (32 - t) = N ^ 32 := by
            rw [← pow_succ' N (t - 1), ← pow_add, show t - 1 + 1 + (32 - t) = 32 by omega]
          have hL_pow : L₀ * L₀ ^ (t - 1) = L₀ ^ t := by
            rw [← pow_succ' L₀ (t - 1), show t - 1 + 1 = t by omega]
          rw [mul_pow, div_pow]
          calc (2 * L₀ / ((Real.log N) ^ 2) ^ 32) * N * (L₀ ^ (t - 1) * N ^ (t - 1)) *
                N ^ (32 - t)
              = 2 * (L₀ * L₀ ^ (t - 1)) * (N * N ^ (t - 1) * N ^ (32 - t)) /
                  ((Real.log N) ^ 2) ^ 32 := by ring
            _ = 2 * L₀ ^ t * (N ^ 32 / ((Real.log N) ^ 2) ^ 32) := by
                rw [hL_pow, hN_pow]; ring
      _ ≤ (2 ^ 32 * (L₀ ^ 17) ^ 32) * (N / (Real.log N) ^ 2) ^ 32 := by
          have h2le : (2 : ℝ) ≤ 2 ^ 32 := by norm_num
          have hLle : L₀ ^ t ≤ (L₀ ^ 17) ^ 32 := by
            rw [← pow_mul]
            exact pow_le_pow_right₀ hL₀_ge1 (by omega)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h2le hLle (pow_nonneg hL₀_pos.le t) (by norm_num))
            (by positivity)
      _ = (2 * L₀ ^ 17 * (N / (Real.log N) ^ 2)) ^ 32 := by ring
  exact hsum_le.trans (le_of_pow_le_pow_left₀ (by decide : 32 ≠ 0)
    (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hL₀_pos.le 17))
      (div_nonneg hN_pos.le (sq_nonneg _))) hpow32)

private lemma main_term_error_bound {t : ℕ} (ht17 : t ≤ 17)
    (a c : Fin t → ℕ) (ha_adm : ∀ i : Fin t, IsAdmissibleExponent (a i))
    (ha_win : ∀ i j : Fin t, a i ≤ a j → a j - a i ≤ 19)
    (ha_inj : Function.Injective a) (hc_eq : ∀ i : Fin t, c i = 2 ^ a i)
    (c_max : ℕ) (hc_max : ∀ i : Fin t, c i ≤ c_max)
    {c₃ C_sw : ℝ}
    (hC_sw : ∀ (x : ℝ), 2 ≤ x → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ (4353 : ℝ) →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
          C_sw * x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
    {N : ℝ} (hN : Real.exp 36 ≤ N) :
    let B := ⌊(Real.log N) ^ 128⌋₊
    let P_set := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
      p.Prime ∧ p ≡ 7 [MOD 36] ∧ c_max < p
    |∑ p ∈ P_set, ∏ i : Fin t, truncMobius (c i) B p -
        (TauCeti.Real.logIntegral N / 12) * ∑ d ∈ goodTuplesUpTo t B, tupleCoeff d| ≤
      (Real.log N) ^ 2176 *
        ((c_max : ℝ) + C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N))) := by
  intro B P_set
  have hlog36 : (36 : ℝ) ≤ Real.log N := by
    simpa using Real.log_le_log (Real.exp_pos 36) hN
  have hN2 : 2 ≤ N :=
    (by linarith [Real.add_one_le_exp (36 : ℝ)] : (2 : ℝ) ≤ Real.exp 36).trans hN
  have hB_le_r : (B : ℝ) ≤ (Real.log N) ^ 128 := Nat.floor_le (by positivity)
  let g : Fin t → ℕ → ℕ → ℝ := fun i p d ↦
    if d ^ 2 ∣ p - c i then (ArithmeticFunction.moebius d : ℝ) else 0
  have hM_swap : ∑ p ∈ P_set, ∏ i : Fin t, truncMobius (c i) B p =
      ∑ d ∈ Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 1 B),
        (∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) *
          (((P_set.filter fun p ↦ ∀ i : Fin t, d i ^ 2 ∣ p - c i).card : ℕ) : ℝ) := by
    have hprod_sum : ∀ p : ℕ, ∏ i : Fin t, truncMobius (c i) B p =
        ∑ d ∈ Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 1 B),
          ∏ i : Fin t, g i p (d i) := fun p ↦ by
      have h1 : ∀ i : Fin t, truncMobius (c i) B p =
          ∑ d ∈ Finset.Icc 1 B, g i p d := fun i ↦ by
        rw [truncMobius, Finset.sum_filter]
      simp_rw [h1]
      exact Finset.prod_univ_sum (fun _ : Fin t ↦ Finset.Icc 1 B) (fun i d ↦ g i p d)
    rw [Finset.sum_congr rfl fun p _ ↦ hprod_sum p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hterm : ∀ p ∈ P_set, (∏ i : Fin t, g i p (d i)) =
        if ∀ i : Fin t, d i ^ 2 ∣ p - c i then
          ∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ) else 0 := fun p _ ↦ by
      by_cases hall : ∀ i : Fin t, d i ^ 2 ∣ p - c i
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hall hc]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [g]; exact ite_eq_left_iff.mpr fun hc ↦ absurd (hall i) hc
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hall]
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        dsimp only [g]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hi₀
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  have hgood_eq : (∑ d ∈ Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 1 B),
      (∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) *
        (((P_set.filter fun p ↦ ∀ i : Fin t, d i ^ 2 ∣ p - c i).card : ℕ) : ℝ)) =
      ∑ d ∈ goodTuplesUpTo t B,
        (∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) *
          (((P_set.filter fun p ↦ ∀ i : Fin t, d i ^ 2 ∣ p - c i).card : ℕ) : ℝ) := by
    rw [goodTuplesUpTo_def]
    symm
    refine Finset.sum_filter_of_ne fun d _ hne ↦ ?_
    by_contra hngood
    by_cases hsq : ∀ i : Fin t, Squarefree (d i)
    · have hempty : P_set.filter (fun p ↦ ∀ i : Fin t, d i ^ 2 ∣ p - c i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hdvd
        obtain ⟨_, _, hp36, hpc⟩ := Finset.mem_filter.mp hp
        have hlt : ∀ i : Fin t, 2 ^ a i < p := fun i ↦ by
          rw [← hc_eq i]; exact lt_of_le_of_lt (hc_max i) hpc
        have hdvd' : ∀ i : Fin t, d i ^ 2 ∣ p - 2 ^ a i := fun i ↦ by
          simpa only [← hc_eq i] using hdvd i
        exact hngood (isGoodDivisorTuple_of_dvd_sub_two_pow hp36 ha_adm ha_win ha_inj hlt
          hsq hdvd')
      rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero] at hne
      exact hne rfl
    · push Not at hsq
      obtain ⟨i₀, hi₀⟩ := hsq
      have hzero : ∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by
          simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hi₀])
      rw [hzero, zero_mul] at hne
      exact hne rfl
  have hli_eq : (TauCeti.Real.logIntegral N / 12) * ∑ d ∈ goodTuplesUpTo t B, tupleCoeff d =
      ∑ d ∈ goodTuplesUpTo t B, (∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) *
        (TauCeti.Real.logIntegral N / (12 * ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [tupleCoeff]
    ring
  rw [hM_swap, hgood_eq, hli_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ goodTuplesUpTo t B,
      |(∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) *
          (((P_set.filter fun p ↦ ∀ i : Fin t, d i ^ 2 ∣ p - c i).card : ℕ) : ℝ) -
        (∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) *
          (TauCeti.Real.logIntegral N / (12 * ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ)))| ≤
      (c_max : ℝ) + C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) := by
    intro d hd
    obtain ⟨hd_Icc, hd_good⟩ := mem_goodTuplesUpTo.mp hd
    obtain ⟨u, _, hu_cop, htot, hcrt⟩ := crt_goodTuple_exists a d hd_good
    set M : ℕ := 36 * ∏ i : Fin t, d i ^ 2
    have hM_ge1 : 1 ≤ M :=
      Nat.mul_pos (by decide) (Finset.prod_pos fun i _ ↦ pow_pos (hd_Icc i).1 2)
    have hM_le : (M : ℝ) ≤ (Real.log N) ^ (4353 : ℝ) := by
      have hlog1 : (1 : ℝ) ≤ Real.log N := by linarith
      have hprod_le : (∏ i : Fin t, (d i : ℝ) ^ 2) ≤ ((Real.log N) ^ 256) ^ t := by
        calc (∏ i : Fin t, (d i : ℝ) ^ 2)
            ≤ ∏ _i : Fin t, ((Real.log N) ^ 128) ^ 2 :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
                pow_le_pow_left₀ (Nat.cast_nonneg _)
                  ((Nat.cast_le.mpr (hd_Icc i).2).trans hB_le_r) 2
          _ = ((Real.log N) ^ 256) ^ t := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                show ((Real.log N) ^ 128) ^ 2 = (Real.log N) ^ 256 by ring]
      calc (M : ℝ) = 36 * ∏ i : Fin t, (d i : ℝ) ^ 2 := by push_cast [M]; rfl
        _ ≤ Real.log N * ((Real.log N) ^ 256) ^ t := by
            refine mul_le_mul hlog36 hprod_le (by positivity) (by positivity)
        _ = (Real.log N) ^ (1 + 256 * t) := by rw [← pow_mul, ← pow_succ', add_comm (256 * t) 1]
        _ ≤ (Real.log N) ^ 4353 := pow_le_pow_right₀ hlog1 (by omega)
        _ = (Real.log N) ^ (4353 : ℝ) := by norm_cast
    have hsw := hC_sw N hN2 M hM_ge1 hM_le (u : ℤ) hu_cop
    have hcrt_abs := abs_card_goodTuple_sub_primeCountingMod_le a d c_max
      (fun i ↦ by rw [← hc_eq i]; exact hc_max i) N M u hcrt
    have hfilt_eq : P_set.filter (fun p ↦ ∀ i : Fin t, d i ^ 2 ∣ p - c i) =
        (Finset.Ioc c_max ⌊N⌋₊).filter fun p : ℕ ↦
          p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ i : Fin t, d i ^ 2 ∣ p - 2 ^ a i := by
      ext p
      simp only [P_set, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, hc_eq]
      exact ⟨fun ⟨⟨⟨_, hpN⟩, hpr, hp36, hcmp⟩, hdvd⟩ ↦ ⟨⟨hcmp, hpN⟩, hpr, hp36, hdvd⟩,
        fun ⟨⟨hcmp, hpN⟩, hpr, hp36, hdvd⟩ ↦ ⟨⟨⟨by omega, hpN⟩, hpr, hp36, hcmp⟩, hdvd⟩⟩
    have htotR : (M.totient : ℝ) = 12 * ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ) := by
      exact_mod_cast htot
    rw [← mul_sub, abs_mul]
    have hmu_le : |∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)| ≤ 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      rcases ArithmeticFunction.moebius_eq_or (d i) with h | h | h <;> rw [h] <;> norm_num
    have htri := abs_add_le
      (((P_set.filter fun p ↦ ∀ i : Fin t, d i ^ 2 ∣ p - c i).card : ℝ) -
        (Nat.primeCountingMod N M (u : ℤ) : ℝ))
      ((Nat.primeCountingMod N M (u : ℤ) : ℝ) -
        TauCeti.Real.logIntegral N / (M.totient : ℝ))
    rw [sub_add_sub_cancel, hfilt_eq, htotR] at htri
    rw [htotR] at hsw
    rw [hfilt_eq]
    calc |∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)| *
          |(((Finset.Ioc c_max ⌊N⌋₊).filter fun p : ℕ ↦
              p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ i : Fin t, d i ^ 2 ∣ p - 2 ^ a i).card : ℝ) -
            TauCeti.Real.logIntegral N / (12 * ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ))|
        ≤ 1 * ((c_max : ℝ) + C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N))) := by
          refine mul_le_mul hmu_le (htri.trans (add_le_add hcrt_abs hsw)) (abs_nonneg _) zero_le_one
      _ = (c_max : ℝ) + C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) := one_mul _
  have hcard_bd : ((goodTuplesUpTo t B).card : ℝ) ≤ (Real.log N) ^ 2176 := by
    have hsub_pi : goodTuplesUpTo t B ⊆ Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 1 B) := by
      rw [goodTuplesUpTo_def]; exact Finset.filter_subset _ _
    have hcardN : (goodTuplesUpTo t B).card ≤ B ^ t := by
      calc (goodTuplesUpTo t B).card
          ≤ (Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 1 B)).card :=
            Finset.card_le_card hsub_pi
        _ = B ^ t := by simp
    have hlog1 : (1 : ℝ) ≤ Real.log N := by linarith
    calc ((goodTuplesUpTo t B).card : ℝ)
        ≤ (B : ℝ) ^ t := by exact_mod_cast hcardN
      _ ≤ ((Real.log N) ^ 128) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le_r t
      _ = (Real.log N) ^ (128 * t) := (pow_mul _ _ _).symm
      _ ≤ (Real.log N) ^ 2176 := pow_le_pow_right₀ hlog1 (by omega)
  calc |∑ d ∈ goodTuplesUpTo t B,
          ((∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) *
            (((P_set.filter fun p ↦ ∀ i : Fin t, d i ^ 2 ∣ p - c i).card : ℕ) : ℝ) -
          (∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) *
            (TauCeti.Real.logIntegral N / (12 * ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ))))|
      ≤ ∑ d ∈ goodTuplesUpTo t B,
          |(∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) *
              (((P_set.filter fun p ↦ ∀ i : Fin t, d i ^ 2 ∣ p - c i).card : ℕ) : ℝ) -
            (∏ i : Fin t, (ArithmeticFunction.moebius (d i) : ℝ)) *
              (TauCeti.Real.logIntegral N / (12 * ∏ i : Fin t, (((d i ^ 2).totient : ℕ) : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((goodTuplesUpTo t B).card : ℝ) *
          ((c_max : ℝ) + C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N))) := by
        calc ∑ d ∈ goodTuplesUpTo t B, _
            ≤ ∑ _d ∈ goodTuplesUpTo t B,
                ((c_max : ℝ) + C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N))) :=
              Finset.sum_le_sum hterm
          _ = ((goodTuplesUpTo t B).card : ℝ) *
                ((c_max : ℝ) + C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log N) ^ 2176 *
          ((c_max : ℝ) + C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N))) := by
        gcongr
        have : 0 ≤ C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) := by
          have := hC_sw N hN2 1 (le_refl 1) (by
            have : (1 : ℝ) ≤ Real.log N := by linarith
            simpa using Real.one_le_rpow this (by norm_num : (0 : ℝ) ≤ 4353)) 1 isCoprime_one_left
          exact (abs_nonneg _).trans this
        positivity

/-- Master multi-form squarefree density theorem (`thm:sf`, `rem:sfscope`): for any finite set
`A : Finset ℕ` of admissible exponents contained in a window of width at most `19`, the primes
`p ≡ 7 [MOD 36]` satisfying `2 ^ a < p` and `Squarefree (p - 2 ^ a)` for all `a ∈ A` have relative
density `eFactor A.card`. -/
theorem tendsto_admissible_window_squarefree_density {A : Finset ℕ}
    (hA_adm : ∀ a ∈ A, IsAdmissibleExponent a)
    (hA_win : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → b - a ≤ 19) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ a ∈ A, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (eFactor A.card)) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (7 : ℝ)] with N hN
    have hpos : (Nat.primeCountingMod N 36 7 : ℝ) ≠ 0 := by
      exact_mod_cast (primeCountingMod_36_7_pos hN).ne'
    have hcard : (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ a ∈ (∅ : Finset ℕ),
          2 ^ a < p ∧ Squarefree (p - 2 ^ a)).card : ℝ) = (Nat.primeCountingMod N 36 7 : ℝ) := by
      rw [Nat.primeCountingMod_def]
      have hmod : ∀ p : ℕ, (p ≡ 7 [MOD 36]) ↔ ((p : ℤ) ≡ (7 : ℤ) [ZMOD (36 : ℤ)]) := fun p ↦
        (Int.natCast_modEq_iff (a := p) (b := 7) (n := 36)).symm
      congr 2; ext p; simp [hmod]
    rw [Finset.card_empty, eFactor_zero, hcard, div_self hpos]
  set t : ℕ := A.card
  have ht1 : 1 ≤ t := hAne.card_pos
  have ht17 : t ≤ 17 := card_admissible_window_le_seventeen hA_adm hA_win
  let e : Fin t ≃ ↥A := A.equivFin.symm
  let a : Fin t → ℕ := fun i ↦ (e i).1
  let c : Fin t → ℕ := fun i ↦ 2 ^ a i
  have ha_adm : ∀ i : Fin t, IsAdmissibleExponent (a i) := fun i ↦ hA_adm (e i).1 (e i).2
  have ha_win : ∀ i j : Fin t, a i ≤ a j → a j - a i ≤ 19 :=
    fun i j hle ↦ hA_win (e i).1 (e i).2 (e j).1 (e j).2 hle
  have ha_inj : Function.Injective a := fun i j hij ↦ e.injective (Subtype.ext hij)
  let c_max : ℕ := Finset.univ.sup c
  have hc_max : ∀ i : Fin t, c i ≤ c_max := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  obtain ⟨c₃, hc₃, hsw⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C_sw, hC_sw_pos, hC_sw⟩ := hsw (4353 : ℝ) (by norm_num)
  let B : ℝ → ℕ := fun N ↦ ⌊(Real.log N) ^ 128⌋₊
  have hB_atTop : Filter.Tendsto B Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨Real.exp (M + 1), fun N hN ↦ ?_⟩
    have hlogM : (M : ℝ) + 1 ≤ Real.log N := by
      simpa using Real.log_le_log (Real.exp_pos _) hN
    have h1 : (M : ℝ) ≤ (Real.log N) ^ 128 := by
      have hM0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
      have hge1 : 1 ≤ Real.log N := by linarith
      exact (le_trans (by linarith) hlogM).trans (le_self_pow₀ hge1 (by decide : 128 ≠ 0))
    exact Nat.le_floor h1
  have hmain_lim : Filter.Tendsto
      (fun N : ℝ ↦ ((TauCeti.Real.logIntegral N / 12) / (Nat.primeCountingMod N 36 7 : ℝ)) *
        ∑ d ∈ goodTuplesUpTo t (B N), tupleCoeff d)
      Filter.atTop (nhds (1 * eFactor t)) :=
    tendsto_logIntegral_div_twelve_div_primeCountingMod_36_7.mul
      ((tendsto_sum_goodTuplesUpTo (ht17.trans (by decide : 17 ≤ 19))).comp hB_atTop)
  rw [one_mul] at hmain_lim
  let diff : ℝ → ℝ := fun N ↦
    (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ a ∈ A, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)).card : ℝ) /
      (Nat.primeCountingMod N 36 7 : ℝ) -
    ((TauCeti.Real.logIntegral N / 12) / (Nat.primeCountingMod N 36 7 : ℝ)) *
      ∑ d ∈ goodTuplesUpTo t (B N), tupleCoeff d
  let L₀ : ℝ := latticeSum ((2 ^ 32 - 1 : ℕ) : ℝ)
  let errBound : ℝ → ℝ := fun N ↦
    ((N / Real.log N) / (Nat.primeCountingMod N 36 7 : ℝ)) *
      ((2 ^ 18 * L₀ ^ 17) * (Real.log N)⁻¹ +
        (c_max : ℝ) * ((Real.log N) ^ 2177 / N) +
        C_sw * ((Real.log N) ^ 2177 * Real.exp (-c₃ * Real.sqrt (Real.log N))))
  have herr_lim : Filter.Tendsto errBound Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℝ ↦ (2 ^ 18 * L₀ ^ 17) * (Real.log N)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (2 ^ 18 * L₀ ^ 17)
    have h2 : Filter.Tendsto (fun N : ℝ ↦ (c_max : ℝ) * ((Real.log N) ^ 2177 / N))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_log_pow_div_self 2177).const_mul (c_max : ℝ)
    have h3 : Filter.Tendsto
        (fun N : ℝ ↦ C_sw * ((Real.log N) ^ 2177 * Real.exp (-c₃ * Real.sqrt (Real.log N))))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_log_pow_mul_exp_neg_sqrt_log 2177 hc₃).const_mul C_sw
    have hsum : Filter.Tendsto (fun N : ℝ ↦
        (2 ^ 18 * L₀ ^ 17) * (Real.log N)⁻¹ +
        (c_max : ℝ) * ((Real.log N) ^ 2177 / N) +
        C_sw * ((Real.log N) ^ 2177 * Real.exp (-c₃ * Real.sqrt (Real.log N))))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using (h1.add h2).add h3
    simpa only [mul_zero] using tendsto_div_log_div_primeCountingMod_36_7.mul hsum
  have hdiff_lim : Filter.Tendsto diff Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 36)] with N hN
    have hN7 : 7 ≤ N :=
      (by linarith [Real.add_one_le_exp (36 : ℝ)] : (7 : ℝ) ≤ Real.exp 36).trans hN
    have hpi_pos : (0 : ℝ) < (Nat.primeCountingMod N 36 7 : ℝ) := by
      exact_mod_cast primeCountingMod_36_7_pos hN7
    have hlog_pos : 0 < Real.log N := by
      have : (36 : ℝ) ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos 36) hN
      linarith
    have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos 36) hN
    let P_set := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p ≡ 7 [MOD 36] ∧ c_max < p
    have hc_max_mem : ∃ i₀ : Fin t, c i₀ = c_max := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin t))
        ⟨⟨0, ht1⟩, Finset.mem_univ _⟩ c
      exact ⟨i₀, hi₀.symm⟩
    have hcard_eq : (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ x ∈ A, 2 ^ x < p ∧ Squarefree (p - 2 ^ x)).card : ℝ) =
        ∑ p ∈ P_set, ∏ i : Fin t, (if Squarefree (p - c i) then (1 : ℝ) else 0) := by
      have hterm : ∀ p ∈ P_set,
          (∏ i : Fin t, (if Squarefree (p - c i) then (1 : ℝ) else 0)) =
            if ∀ i : Fin t, Squarefree (p - c i) then (1 : ℝ) else 0 := fun p _ ↦ by
        by_cases h : ∀ i : Fin t, Squarefree (p - c i)
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
          exact Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (h i) hc
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]; push Not at h; obtain ⟨i, hi⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (ite_eq_right_iff.mpr fun hc ↦ absurd hc hi)
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      congr 2
      ext p
      simp only [P_set, Finset.mem_filter]
      constructor
      · rintro ⟨hpI, hpr, hp36, hall⟩
        refine ⟨⟨hpI, hpr, hp36, ?_⟩, fun i ↦ (hall (e i).1 (e i).2).2⟩
        obtain ⟨i₀, hi₀⟩ := hc_max_mem
        rw [← hi₀]
        exact (hall (e i₀).1 (e i₀).2).1
      · rintro ⟨⟨hpI, hpr, hp36, hcmp⟩, hall⟩
        refine ⟨hpI, hpr, hp36, fun x hx ↦ ?_⟩
        obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
        have hxi : a i = x := congrArg Subtype.val hi
        rw [← hxi]
        exact ⟨lt_of_le_of_lt (hc_max i) hcmp, hall i⟩
    let Z : Fin t → ℕ → ℝ := fun i p ↦
      if i ∈ (Finset.univ : Finset (Fin t)) then truncMobius (c i) (B N) p
      else tailMobius (c i) (B N) p
    have hsplit_prod : ∑ p ∈ P_set, ∏ i : Fin t, (if Squarefree (p - c i) then (1 : ℝ) else 0) =
        (∑ p ∈ P_set, ∏ i : Fin t, truncMobius (c i) (B N) p) +
        ∑ S ∈ Finset.univ.powerset.erase Finset.univ,
          ∑ p ∈ P_set, ∏ i : Fin t,
            (if i ∈ S then truncMobius (c i) (B N) p else tailMobius (c i) (B N) p) := by
      have hprod_add : ∀ p ∈ P_set,
          (∏ i : Fin t, (if Squarefree (p - c i) then (1 : ℝ) else 0)) =
            (∏ i : Fin t, truncMobius (c i) (B N) p) +
            ∑ S ∈ Finset.univ.powerset.erase Finset.univ, ∏ i : Fin t,
              (if i ∈ S then truncMobius (c i) (B N) p else tailMobius (c i) (B N) p) := by
        intro p hp
        have hcp : ∀ i : Fin t, c i < p :=
          fun i ↦ lt_of_le_of_lt (hc_max i) (Finset.mem_filter.mp hp).2.2.2
        have h1 : ∀ i : Fin t, (if Squarefree (p - c i) then (1 : ℝ) else 0) =
            truncMobius (c i) (B N) p + tailMobius (c i) (B N) p :=
          fun i ↦ (truncMobius_add_tailMobius (hcp i)).symm
        simp_rw [h1]
        rw [Finset.prod_add (fun i ↦ truncMobius (c i) (B N) p)
          (fun i ↦ tailMobius (c i) (B N) p) (Finset.univ : Finset (Fin t))]
        have hsplit_univ := (Finset.add_sum_erase (Finset.univ : Finset (Fin t)).powerset
          (fun S ↦ (∏ i ∈ S, truncMobius (c i) (B N) p) *
            ∏ i ∈ Finset.univ \ S, tailMobius (c i) (B N) p)
          (Finset.mem_powerset.mpr Finset.Subset.rfl)).symm
        rw [hsplit_univ, Finset.sdiff_self, Finset.prod_empty, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sdiff_eq_filter]
      rw [Finset.sum_congr rfl hprod_add, Finset.sum_add_distrib, Finset.sum_comm]
    have hcross_all : |∑ S ∈ Finset.univ.powerset.erase Finset.univ,
        ∑ p ∈ P_set, ∏ i : Fin t,
          (if i ∈ S then truncMobius (c i) (B N) p else tailMobius (c i) (B N) p)| ≤
        (2 ^ 18 * L₀ ^ 17) * (N / (Real.log N) ^ 2) := by
      have hcard_cross : ((Finset.univ.powerset.erase Finset.univ : Finset (Finset (Fin t))).card :
          ℝ) ≤ (2 ^ 17 : ℝ) := by
        have hle : (Finset.univ.powerset.erase (Finset.univ : Finset (Fin t))).card ≤ 2 ^ t := by
          calc (Finset.univ.powerset.erase (Finset.univ : Finset (Fin t))).card
              ≤ (Finset.univ : Finset (Fin t)).powerset.card := Finset.card_erase_le
            _ = 2 ^ t := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast hle.trans (Nat.pow_le_pow_right (by decide) ht17)
      calc |∑ S ∈ Finset.univ.powerset.erase Finset.univ,
            ∑ p ∈ P_set, ∏ i : Fin t,
              (if i ∈ S then truncMobius (c i) (B N) p else tailMobius (c i) (B N) p)|
          ≤ ∑ S ∈ Finset.univ.powerset.erase Finset.univ,
              |∑ p ∈ P_set, ∏ i : Fin t,
                (if i ∈ S then truncMobius (c i) (B N) p else tailMobius (c i) (B N) p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _S ∈ Finset.univ.powerset.erase Finset.univ,
              (2 * L₀ ^ 17 * (N / (Real.log N) ^ 2)) :=
            Finset.sum_le_sum fun S hS ↦
              cross_term_bound ht1 ht17 c c_max hc_max hN S (Finset.mem_erase.mp hS).1
        _ ≤ (2 ^ 17 : ℝ) * (2 * L₀ ^ 17 * (N / (Real.log N) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_cross
              (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (one_le_latticeSum _
                (Nat.cast_nonneg _) |>.trans' zero_le_one) 17))
                (div_nonneg hN_pos.le (sq_nonneg _)))
        _ = (2 ^ 18 * L₀ ^ 17) * (N / (Real.log N) ^ 2) := by ring
    have hmain_err := main_term_error_bound ht17 a c ha_adm ha_win ha_inj
      (fun _ ↦ rfl) c_max hc_max hC_sw hN
    have hnum_diff : |∑ p ∈ P_set, ∏ i : Fin t, (if Squarefree (p - c i) then (1 : ℝ) else 0) -
        (TauCeti.Real.logIntegral N / 12) * ∑ d ∈ goodTuplesUpTo t (B N), tupleCoeff d| ≤
        (2 ^ 18 * L₀ ^ 17) * (N / (Real.log N) ^ 2) +
          (Real.log N) ^ 2176 *
            ((c_max : ℝ) + C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N))) := by
      rw [hsplit_prod]
      have hre : (∑ p ∈ P_set, ∏ i : Fin t, truncMobius (c i) (B N) p) +
          (∑ S ∈ Finset.univ.powerset.erase Finset.univ,
            ∑ p ∈ P_set, ∏ i : Fin t,
              (if i ∈ S then truncMobius (c i) (B N) p else tailMobius (c i) (B N) p)) -
          (TauCeti.Real.logIntegral N / 12) * ∑ d ∈ goodTuplesUpTo t (B N), tupleCoeff d =
          (∑ S ∈ Finset.univ.powerset.erase Finset.univ,
            ∑ p ∈ P_set, ∏ i : Fin t,
              (if i ∈ S then truncMobius (c i) (B N) p else tailMobius (c i) (B N) p)) +
          (∑ p ∈ P_set, ∏ i : Fin t, truncMobius (c i) (B N) p -
            (TauCeti.Real.logIntegral N / 12) * ∑ d ∈ goodTuplesUpTo t (B N), tupleCoeff d) := by
        ring
      rw [hre]
      exact (abs_add_le _ _).trans (add_le_add hcross_all hmain_err)
    rw [Real.norm_eq_abs]
    dsimp only [diff]
    rw [hcard_eq, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hpi_pos]
    have hden_eq : errBound N =
        ((2 ^ 18 * L₀ ^ 17) * (N / (Real.log N) ^ 2) +
          (Real.log N) ^ 2176 *
            ((c_max : ℝ) + C_sw * N * Real.exp (-c₃ * Real.sqrt (Real.log N)))) /
          (Nat.primeCountingMod N 36 7 : ℝ) := by
      dsimp only [errBound]
      have hlog0 : Real.log N ≠ 0 := hlog_pos.ne'
      have hN0 : N ≠ 0 := hN_pos.ne'
      field_simp
      ring
    rw [hden_eq]
    exact div_le_div_of_nonneg_right hnum_diff hpi_pos.le
  simpa [diff] using hdiff_lim.add hmain_lim

/-- Unrestricted variant of `tendsto_admissible_window_squarefree_density` without the explicit
positivity condition `2 ^ a < p` (implied automatically by `Squarefree (p - 2 ^ a)`). -/
theorem tendsto_admissible_window_squarefree_density_unrestricted {A : Finset ℕ}
    (hA_adm : ∀ a ∈ A, IsAdmissibleExponent a)
    (hA_win : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → b - a ≤ 19) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ a ∈ A, Squarefree (p - 2 ^ a)).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (eFactor A.card)) := by
  refine (tendsto_admissible_window_squarefree_density hA_adm hA_win).congr fun N ↦
    congrArg (fun S : Finset ℕ ↦ (S.card : ℝ) / (Nat.primeCountingMod N 36 7 : ℝ)) ?_
  ext p
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h a ha ↦ (h a ha).2, fun h a ha ↦ ⟨?_, h a ha⟩⟩
  by_contra hle
  push Not at hle
  have hsq := h a ha
  rw [Nat.sub_eq_zero_of_le hle] at hsq
  exact not_squarefree_zero hsq

/-! ### 3. Four-Form Equidistribution, Inclusion–Exclusion, and Cofiniteness Bounds -/

/-- Multi-form squarefree equidistribution (`thm:sf`): for any subset `T : Finset (Fin 4)` of the
four linear forms `fourFormNat (xCoord p) i`, the relative density of primes `p ≡ 7 [MOD 36]` at
which all forms in `T` are squarefree equals `eFactor T.card`. -/
theorem tendsto_fourForm_subset_squarefree_density (T : Finset (Fin 4)) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ i ∈ T, Squarefree (fourFormNat (xCoord p) i)).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (eFactor T.card)) := by
  let A : Finset ℕ := T.image (Fin.val : Fin 4 → ℕ)
  have hcard : A.card = T.card := Finset.card_image_of_injective T Fin.val_injective
  have hA_adm : ∀ a ∈ A, IsAdmissibleExponent a := fun a ha ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rw [isAdmissibleExponent_iff]
    omega
  have hA_win : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → b - a ≤ 19 := fun a ha b hb _ ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    omega
  rw [← hcard]
  refine (tendsto_admissible_window_squarefree_density_unrestricted hA_adm hA_win).congr fun N ↦
    congrArg (fun S : Finset ℕ ↦ (S.card : ℝ) / (Nat.primeCountingMod N 36 7 : ℝ)) ?_
  ext p
  dsimp only [A]
  simp only [Finset.mem_filter, Finset.mem_image]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hp36 ↦ ?_
  have hiff : ∀ i : Fin 4,
      Squarefree (fourFormNat (xCoord p) i) ↔ Squarefree (p - 2 ^ (i : ℕ)) := by
    intro i
    fin_cases i
    · simpa using (squarefree_sub_one_iff hp36).symm
    · simpa using (squarefree_sub_two_iff hp36).symm
    · simpa using (squarefree_sub_four_iff hp36).symm
    · by_cases hp8 : 8 < p
      · simpa using (squarefree_sub_eight_iff hp36 hp8).symm
      · obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp36
        have hk0 : k = 0 := by omega
        rw [hk0, xCoord_36_mul_add_7]
        simp
  exact ⟨fun h i hiT ↦ (hiff i).mpr (h (i : ℕ) ⟨i, hiT, rfl⟩),
    fun h a ⟨i, hiT, hai⟩ ↦ hai ▸ (hiff i).mp (h i hiT)⟩

/-- The `k`-th admissible exponent (`k = 0, 1, 2, ...`), skipping `4, 10, 16, ...`
(`a ≡ 4 [MOD 6]`). -/
def nthAdmissibleExponent (k : ℕ) : ℕ :=
  6 * (k / 5) + if k % 5 < 4 then k % 5 else 5

/-- Definitional equality for `nthAdmissibleExponent`. -/
theorem nthAdmissibleExponent_def (k : ℕ) :
    nthAdmissibleExponent k = 6 * (k / 5) + if k % 5 < 4 then k % 5 else 5 := by
  rfl

/-- `nthAdmissibleExponent` is strictly increasing. -/
theorem nthAdmissibleExponent_strictMono : StrictMono nthAdmissibleExponent := by
  intro k₁ k₂ hk
  simp only [nthAdmissibleExponent_def]
  have h1 : k₁ = 5 * (k₁ / 5) + k₁ % 5 := (Nat.div_add_mod k₁ 5).symm
  have h2 : k₂ = 5 * (k₂ / 5) + k₂ % 5 := (Nat.div_add_mod k₂ 5).symm
  have hr1 : k₁ % 5 < 5 := Nat.mod_lt k₁ (by decide)
  have hr2 : k₂ % 5 < 5 := Nat.mod_lt k₂ (by decide)
  split_ifs <;> omega

/-- Every value `nthAdmissibleExponent k` is an admissible exponent (`a % 6 ≠ 4`). -/
theorem isAdmissibleExponent_nthAdmissibleExponent (k : ℕ) :
    IsAdmissibleExponent (nthAdmissibleExponent k) := by
  rw [isAdmissibleExponent_iff, nthAdmissibleExponent_def]
  split_ifs <;> omega

/-- The finite set of the first `r` admissible exponents `nthAdmissibleExponent 0, ..., r - 1`. -/
def firstAdmissibleExponents (r : ℕ) : Finset ℕ :=
  (Finset.range r).image nthAdmissibleExponent

/-- Definitional equality for `firstAdmissibleExponents`. -/
theorem firstAdmissibleExponents_def (r : ℕ) :
    firstAdmissibleExponents r = (Finset.range r).image nthAdmissibleExponent := by
  rfl

/-- Cardinality of `firstAdmissibleExponents r`. -/
@[simp, grind =]
theorem card_firstAdmissibleExponents (r : ℕ) : (firstAdmissibleExponents r).card = r := by
  rw [firstAdmissibleExponents_def,
    Finset.card_image_of_injective (Finset.range r) nthAdmissibleExponent_strictMono.injective,
    Finset.card_range]

/-- For `r = 4`, `firstAdmissibleExponents 4 = {0, 1, 2, 3}`. -/
@[simp, grind =]
theorem firstAdmissibleExponents_four : firstAdmissibleExponents 4 = {0, 1, 2, 3} := by
  rw [firstAdmissibleExponents_def]
  decide

/-- Every element of `firstAdmissibleExponents r` is admissible. -/
theorem firstAdmissibleExponents_admissible (r : ℕ) :
    ∀ a ∈ firstAdmissibleExponents r, IsAdmissibleExponent a := by
  intro a ha
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (firstAdmissibleExponents_def r ▸ ha)
  exact isAdmissibleExponent_nthAdmissibleExponent k

/-- For `r ≤ 16`, `firstAdmissibleExponents r` lies in `{0, ..., 18}`, hence has window width
at most `19`. -/
theorem firstAdmissibleExponents_window_le {r : ℕ} (hr : r ≤ 16) :
    ∀ a ∈ firstAdmissibleExponents r, ∀ b ∈ firstAdmissibleExponents r, a ≤ b → b - a ≤ 19 := by
  intro a _ b hb _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (firstAdmissibleExponents_def r ▸ hb)
  have hkr : k < 16 := (Finset.mem_range.mp hk).trans_le hr
  have hle18 : nthAdmissibleExponent k ≤ 18 := by
    rw [nthAdmissibleExponent_def]
    split_ifs <;> omega
  omega

/-- Unconditional failure density (`thm:conditional`, `rem:sfscope`): for `1 ≤ r ≤ 16`, the
relative density of primes `p ≡ 7 [MOD 36]` for which none of the first `r` admissible exponents
`a ∈ firstAdmissibleExponents r` yields a positive squarefree remainder `p - 2 ^ a` equals
`rhoFactor r`. -/
theorem tendsto_first_admissible_exponents_all_fail_density {r : ℕ} (_hr1 : 1 ≤ r) (hr16 : r ≤ 16) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ 7 [MOD 36] ∧
              ∀ a ∈ firstAdmissibleExponents r, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a))).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (rhoFactor r)) := by
  classical
  let A := firstAdmissibleExponents r
  have hA_adm := firstAdmissibleExponents_admissible r
  have hA_win := firstAdmissibleExponents_window_le hr16
  let term : Finset ℕ → ℝ → ℝ := fun T N ↦
    (-1 : ℝ) ^ T.card *
      ((((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
          p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ a ∈ T, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)).card : ℝ) /
        (Nat.primeCountingMod N 36 7 : ℝ))
  have hsum_lim : Filter.Tendsto (fun N : ℝ ↦ ∑ T ∈ A.powerset, term T N)
      Filter.atTop (nhds (∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card * eFactor T.card)) := by
    refine tendsto_finsetSum A.powerset fun T hT ↦ ?_
    have hTA := Finset.mem_powerset.mp hT
    exact (tendsto_admissible_window_squarefree_density
      (fun a ha ↦ hA_adm a (hTA ha))
      (fun a ha b hb ↦ hA_win a (hTA ha) b (hTA hb))).const_mul ((-1 : ℝ) ^ T.card)
  have hlim_eq : ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card * eFactor T.card = rhoFactor r := by
    rw [Finset.sum_powerset_apply_card (fun k : ℕ ↦ (-1 : ℝ) ^ k * eFactor k),
      card_firstAdmissibleExponents r, rhoFactor_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [nsmul_eq_mul]
    ring
  rw [hlim_eq] at hsum_lim
  refine hsum_lim.congr fun N ↦ ?_
  let Q : Finset ℕ := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p ≡ 7 [MOD 36]
  let ind : ℕ → ℕ → ℝ := fun p a ↦ if 2 ^ a < p ∧ Squarefree (p - 2 ^ a) then 1 else 0
  have hid : ∀ p : ℕ,
      (if ∀ a ∈ A, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a)) then (1 : ℝ) else 0) =
        ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card *
          (if ∀ a ∈ T, 2 ^ a < p ∧ Squarefree (p - 2 ^ a) then (1 : ℝ) else 0) := by
    intro p
    have hprod_ind :
        (if ∀ a ∈ A, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a)) then (1 : ℝ) else 0) =
          ∏ a ∈ A, (-ind p a + 1) := by
      by_cases h : ∀ a ∈ A, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a))
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
        exact (Finset.prod_eq_one fun a ha ↦ by simp [ind, h a ha]).symm
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
        push Not at h
        obtain ⟨a, ha, hPa⟩ := h
        exact (Finset.prod_eq_zero ha (by simp [ind, hPa])).symm
    rw [hprod_ind, Finset.prod_add (fun a ↦ -ind p a) (fun _ ↦ (1 : ℝ)) A]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_const_one, mul_one]
    by_cases hT : ∀ a ∈ T, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hT hc, mul_one]
      have hterm : ∀ a ∈ T, -ind p a = (-1 : ℝ) := fun a ha ↦ by simp [ind, hT a ha]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hT, mul_zero]
      push Not at hT
      obtain ⟨a, ha, hna⟩ := hT
      have hna' : ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a)) := fun ⟨h1, h2⟩ ↦ hna h1 h2
      exact Finset.prod_eq_zero ha (by simp [ind, hna'])
  have hsum_Q :
      ∑ T ∈ A.powerset, term T N =
        (∑ p ∈ Q, ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card *
          (if ∀ a ∈ T, 2 ^ a < p ∧ Squarefree (p - 2 ^ a) then (1 : ℝ) else 0)) /
          (Nat.primeCountingMod N 36 7 : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hcardT : (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∀ a ∈ T, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)).card : ℝ) =
        ∑ p ∈ Q, if ∀ a ∈ T, 2 ^ a < p ∧ Squarefree (p - 2 ^ a) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext p; simp only [Q, Finset.mem_filter]; tauto
    dsimp only [term]
    rw [← Finset.mul_sum, hcardT, mul_div_assoc']
  have hlhs_Q :
      (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
          p.Prime ∧ p ≡ 7 [MOD 36] ∧
            ∀ a ∈ A, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a))).card : ℝ) =
        ∑ p ∈ Q, if ∀ a ∈ A, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a)) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext p; simp only [Q, Finset.mem_filter]; tauto
  rw [hsum_Q, ← Finset.sum_congr rfl fun p _ ↦ hid p, ← hlhs_Q]

/-- Main density theorem (`thm:conditional`): primes `p ≡ 7 [MOD 36]` admitting a representation
`p = 2 ^ a + m` with `a ≤ 3` and `m` positive squarefree have relative density `1 - rhoFactor 4`. -/
theorem tendsto_representable_le_three_density :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ 7 [MOD 36] ∧
              ∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (1 - rhoFactor 4)) := by
  have hfail := tendsto_first_admissible_exponents_all_fail_density (r := 4)
    (by decide) (by decide)
  have hcomp := (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (7 : ℝ)] with N hN
  have hpos : (Nat.primeCountingMod N 36 7 : ℝ) ≠ 0 := by
    exact_mod_cast (primeCountingMod_36_7_pos hN).ne'
  let Q : Finset ℕ := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p ≡ 7 [MOD 36]
  have hQ_card : (Q.card : ℝ) = (Nat.primeCountingMod N 36 7 : ℝ) := by
    rw [Nat.primeCountingMod_def]
    have hmod : ∀ p : ℕ, (p ≡ 7 [MOD 36]) ↔ ((p : ℤ) ≡ (7 : ℤ) [ZMOD (36 : ℤ)]) := fun p ↦
      (Int.natCast_modEq_iff (a := p) (b := 7) (n := 36)).symm
    congr 2; ext p; simp [Q, hmod]
  have hsplit : Q.card =
      ((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)).card +
      ((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧
          ∀ a ∈ firstAdmissibleExponents 4, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a))).card := by
    have h1 : (Finset.Icc 1 ⌊N⌋₊).filter (fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)) =
        Q.filter (fun p ↦ ∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)) := by
      ext p; simp only [Q, Finset.mem_filter]; tauto
    have h2 : (Finset.Icc 1 ⌊N⌋₊).filter (fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧
          ∀ a ∈ firstAdmissibleExponents 4, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a))) =
        Q.filter (fun p ↦ ¬ ∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)) := by
      ext p
      simp only [Q, Finset.mem_filter, firstAdmissibleExponents_four, Finset.mem_insert,
        Finset.mem_singleton]
      have heq : (∀ a : ℕ, (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) →
          ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a))) ↔
          ¬ ∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a) := by
        constructor
        · rintro h ⟨a, ha, hp⟩
          have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
          exact h a this hp
        · rintro h a (rfl | rfl | rfl | rfl) hp <;> exact h ⟨_, by omega, hp⟩
      simp only [heq, and_assoc]
    rw [h1, h2]
    exact (Finset.card_filter_add_card_filter_not
      (s := Q) (fun p ↦ ∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a))).symm
  have hsplitR : (Nat.primeCountingMod N 36 7 : ℝ) =
      (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧ ∃ a ≤ 3, 2 ^ a < p ∧ Squarefree (p - 2 ^ a)).card : ℝ) +
      (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧
          ∀ a ∈ firstAdmissibleExponents 4, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a))).card : ℝ) := by
    rw [← hQ_card]; exact_mod_cast hsplit
  field_simp [hpos]
  linarith

/-- Complete failure density (`cor:infinitude`): the relative density of complete-failure primes
`p ≡ 7 [MOD 36]` equals `rhoFactor 4`. -/
theorem tendsto_complete_failure_density :
    Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦ IsCompleteFailure p).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds (rhoFactor 4)) := by
  refine (tendsto_first_admissible_exponents_all_fail_density (r := 4)
    (by decide) (by decide)).congr fun N ↦
    congrArg (fun S : Finset ℕ ↦ (S.card : ℝ) / (Nat.primeCountingMod N 36 7 : ℝ)) ?_
  ext p
  simp only [Finset.mem_filter, firstAdmissibleExponents_four, Finset.mem_insert,
    Finset.mem_singleton]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hp, hp36, hall⟩
    refine (isCompleteFailure_iff_no_le_three hp hp36).mpr ?_
    rintro ⟨a, ha, hp2⟩
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    exact hall a this hp2
  · intro hcf
    refine ⟨hcf.prime, hcf.modEq, fun a ha hp2 ↦ ?_⟩
    have hno := (isCompleteFailure_iff_no_le_three hcf.prime hcf.modEq).mp hcf
    rcases ha with rfl | rfl | rfl | rfl <;> exact hno ⟨_, by omega, hp2⟩

/-- Infinitude of complete failures (`cor:infinitude`, `rem:density`): there are infinitely many
primes `p ≡ 7 [MOD 36]` for which none of `p - 1, p - 2, p - 4, p - 8` is squarefree. -/
theorem infinite_completeFailures : {p : ℕ | IsCompleteFailure p}.Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let F : Finset ℕ := hfin.toFinset
  have hzero : Filter.Tendsto
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦ IsCompleteFailure p).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop (nhds 0) := by
    have hmaj : Filter.Tendsto
        (fun N : ℝ ↦ (F.card : ℝ) / (Nat.primeCountingMod N 36 7 : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_primeCountingMod_36_7_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun N ↦ ?_)
    have hsub : (Finset.Icc 1 ⌊N⌋₊).filter (fun p : ℕ ↦ IsCompleteFailure p) ⊆ F :=
      fun p hp ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
    gcongr
  have heq : rhoFactor 4 = 0 := tendsto_nhds_unique tendsto_complete_failure_density hzero
  linarith [rhoFactor_four_pos]

/-- Unconditional upper-density bound (`rem:cofinite`): for every `1 ≤ r ≤ 16`, the exceptional
primes `p ≡ 7 [MOD 36]` lacking any representation `p = 2 ^ a + m` with `m` squarefree have
relative upper density at most `rhoFactor r`. -/
theorem upper_density_cofinite_exceptional_le
    {r : ℕ} (hr1 : 1 ≤ r) (hr16 : r ≤ 16) :
    Filter.limsup
      (fun N : ℝ ↦
        ({p : ℕ | 1 ≤ p ∧ p ≤ ⌊N⌋₊ ∧
            p.Prime ∧ p ≡ 7 [MOD 36] ∧ ¬ Nat.IsOnePowerSquarefree p}.ncard : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop ≤ rhoFactor r := by
  classical
  have hncard : ∀ N : ℝ,
      ({p : ℕ | 1 ≤ p ∧ p ≤ ⌊N⌋₊ ∧
          p.Prime ∧ p ≡ 7 [MOD 36] ∧ ¬ Nat.IsOnePowerSquarefree p}.ncard : ℝ) =
      (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
          p.Prime ∧ p ≡ 7 [MOD 36] ∧ ¬ Nat.IsOnePowerSquarefree p).card : ℝ) := by
    intro N
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [Finset.mem_Icc, and_assoc]
  simp_rw [hncard]
  have hv := tendsto_first_admissible_exponents_all_fail_density hr1 hr16
  have hle : ∀ N : ℝ,
      (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
          p.Prime ∧ p ≡ 7 [MOD 36] ∧ ¬ Nat.IsOnePowerSquarefree p).card : ℝ) /
        (Nat.primeCountingMod N 36 7 : ℝ) ≤
      (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
          p.Prime ∧ p ≡ 7 [MOD 36] ∧
            ∀ a ∈ firstAdmissibleExponents r, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a))).card : ℝ) /
        (Nat.primeCountingMod N 36 7 : ℝ) := by
    intro N
    have hsub : (Finset.Icc 1 ⌊N⌋₊).filter (fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧ ¬ Nat.IsOnePowerSquarefree p) ⊆
        (Finset.Icc 1 ⌊N⌋₊).filter (fun p : ℕ ↦
          p.Prime ∧ p ≡ 7 [MOD 36] ∧
            ∀ a ∈ firstAdmissibleExponents r, ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a))) := by
      intro p hp
      obtain ⟨hIcc, hpr, hp36, hnsq⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hIcc, hpr, hp36, fun a _ h2a ↦ ?_⟩
      exact hnsq (Nat.isOnePowerSquarefree_iff_sub.mpr ⟨a, h2a⟩)
    gcongr
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℝ ↦
        (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ p ≡ 7 [MOD 36] ∧ ¬ Nat.IsOnePowerSquarefree p).card : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0) fun _ ↦ by positivity
  calc Filter.limsup
        (fun N : ℝ ↦
          (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
              p.Prime ∧ p ≡ 7 [MOD 36] ∧ ¬ Nat.IsOnePowerSquarefree p).card : ℝ) /
            (Nat.primeCountingMod N 36 7 : ℝ))
        Filter.atTop
      ≤ Filter.limsup
          (fun N : ℝ ↦
            (((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
                p.Prime ∧ p ≡ 7 [MOD 36] ∧
                  ∀ a ∈ firstAdmissibleExponents r,
                    ¬ (2 ^ a < p ∧ Squarefree (p - 2 ^ a))).card : ℝ) /
              (Nat.primeCountingMod N 36 7 : ℝ))
          Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall hle) hcob hv.isBoundedUnder_le
    _ = rhoFactor r := hv.limsup_eq

/-- Explicit numerical upper-density bound (`rem:cofinite`): the exceptional primes
`p ≡ 7 [MOD 36]` in the cofiniteness conjecture have relative upper density strictly less than
`10 ^ (-26 : ℤ)` (via `r = 16`). -/
theorem upper_density_cofinite_exceptional_lt_ten_pow_neg_26 :
    Filter.limsup
      (fun N : ℝ ↦
        ({p : ℕ | 1 ≤ p ∧ p ≤ ⌊N⌋₊ ∧
            p.Prime ∧ p ≡ 7 [MOD 36] ∧ ¬ Nat.IsOnePowerSquarefree p}.ncard : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop < 10 ^ (-26 : ℤ) :=
  (upper_density_cofinite_exceptional_le (by decide) (le_refl 16)).trans_lt rhoFactor_sixteen_lt

end

end Papers.arxiv_2610_07214
