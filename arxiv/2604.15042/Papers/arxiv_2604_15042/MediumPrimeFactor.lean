module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_15042.SieveIntegral

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2604_15042.MediumPrimeSeries

/-!
# Medium-Prime Sieve Factorization and Subset-Sum Machinery

This module establishes the multivariate Fourier integral factorization identity for
`Papers.arxiv_2604_15042.sieveMainTerm` over squarefree medium-prime products `∏ p ∈ P, p` in
terms of `Papers.arxiv_2604_15042.mediumPrimeCoordIntegral` at the matching coordinate `kStar`
and `Papers.arxiv_2604_15042.coordIntegral` at all remaining coordinates, together with the
combinatorial subset-sum and asymptotic parameter lemmas shared by `MediumPrimeSieve` and
`MediumPrimeOne`.

## Main declarations

- `Papers.arxiv_2604_15042.sum_powersetCard_factorial_mul_prod_le`,
  `Papers.arxiv_2604_15042.sum_powersetCard_sum_powerset_eq`: combinatorial factorial-weighted
  and powerset-partitioning identities.
- `Papers.arxiv_2604_15042.eventually_log_x_setup`,
  `Papers.arxiv_2604_15042.eventually_medium_error_factors`: asymptotic error-factor controls for
  the medium-prime Dirichlet series expansion.
- `Papers.arxiv_2604_15042.coord_sieveMainTerm_medium_factor_eq`: exact subset-indexed series
  representation factoring `mediumPrimeCoordIntegral` at the matching coordinate `kStar` and
  `coordIntegral` at all other coordinates `i + 1 ≠ kStar`.

## Source correspondence

- `main__1_.tex` (v3), Subsection 6.4
  (Lemma `\label{lem:sieve-small-primes}`):
  `Papers.arxiv_2604_15042.coord_sieveMainTerm_medium_factor_eq`,
  `Papers.arxiv_2604_15042.sum_powersetCard_factorial_mul_prod_le`,
  `Papers.arxiv_2604_15042.sum_powersetCard_sum_powerset_eq`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

open Gevrey

/-! ### 1. Combinatorial and Asymptotic Helpers -/

section Helpers

private lemma natPrime_dvd_prod_primes_iff {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ ∏ q ∈ P, q ↔ p ∈ P := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert q t hqt ih =>
    rw [Finset.prod_insert hqt, hp.dvd_mul,
      ih (fun r hr ↦ hP r (Finset.mem_insert_of_mem hr)), Finset.mem_insert]
    refine ⟨fun h ↦ h.imp_left fun hpq ↦ ?_, fun h ↦ h.imp_left fun hpq : p = q ↦ hpq ▸ dvd_rfl⟩
    rcases (hP q (Finset.mem_insert_self q t)).eq_one_or_self_of_dvd p hpq with h1 | rfl
    · exact absurd h1 hp.ne_one
    · rfl

private lemma squarefree_prod_primes {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) :
    Squarefree (∏ q ∈ P, q) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert q t hqt ih =>
    have hq : q.Prime := hP q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, r.Prime := fun r hr ↦ hP r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime q (∏ r ∈ t, r) :=
      hq.coprime_iff_not_dvd.mpr (mt (natPrime_dvd_prod_primes_iff ht hq).mp hqt)
    rw [Finset.prod_insert hqt]
    exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, ih ht⟩

private lemma prod_primes_coprime_primorialW {x : ℝ} (hw0 : 0 ≤ wParam x)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ wParam x < (p : ℝ)) :
    Nat.Coprime (∏ p ∈ P, p) (primorialW x) :=
  Nat.Coprime.prod_left fun p hp ↦
    (prime_coprime_primorialW_iff hw0 (hP p hp).1).mpr (hP p hp).2

/-- Factorial-weighted sum over `j`-element subsets is bounded by `(∑ p ∈ S, f p)^j`. -/
lemma sum_powersetCard_factorial_mul_prod_le (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p) (j : ℕ) :
    ∑ P ∈ S.powersetCard j, (j.factorial : ℝ) * (∏ p ∈ P, f p) ≤ (∑ p ∈ S, f p) ^ j := by
  classical
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : ∑ P ∈ S.powersetCard (j + 1), ((j + 1).factorial : ℝ) * (∏ p ∈ P, f p) =
        ∑ P ∈ S.powersetCard (j + 1),
          ∑ p ∈ S, if p ∈ P then f p * ((j.factorial : ℝ) * ∏ q ∈ P.erase p, f q) else 0 :=
      Finset.sum_congr rfl fun P hP ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hP).1,
          Finset.sum_congr rfl fun p hp ↦ by rw [mul_left_comm, Finset.mul_prod_erase P f hp],
          Finset.sum_const, (Finset.mem_powersetCard.mp hP).2, nsmul_eq_mul,
          Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    have hswap : (∑ P ∈ S.powersetCard (j + 1),
            ∑ p ∈ S, if p ∈ P then f p * ((j.factorial : ℝ) * ∏ q ∈ P.erase p, f q) else 0) =
          ∑ p ∈ S, f p * ∑ Q ∈ (S.erase p).powersetCard j, (j.factorial : ℝ) * ∏ q ∈ Q, f q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_nbij' (fun P ↦ P.erase p) (fun Q ↦ insert p Q)
        (fun P hP ↦ by
          rcases Finset.mem_filter.mp hP with ⟨hPc, hpP⟩
          rcases Finset.mem_powersetCard.mp hPc with ⟨hPS, hc⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase p hPS, by
            rw [Finset.card_erase_of_mem hpP, hc]; omega⟩)
        (fun Q hQ ↦ by
          rcases Finset.mem_powersetCard.mp hQ with ⟨hQS, hc⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset hp (hQS.trans (Finset.erase_subset p S)),
              by rw [Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase p S (hQS h)), hc]⟩,
            Finset.mem_insert_self p Q⟩)
        (fun P hP ↦ Finset.insert_erase (Finset.mem_filter.mp hP).2)
        (fun Q hQ ↦ Finset.erase_insert fun h ↦
          Finset.notMem_erase p S ((Finset.mem_powersetCard.mp hQ).1 h))
        (fun _ _ ↦ rfl)
    rw [hstep, hswap, pow_succ']
    refine (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono (Finset.erase_subset p S)) fun Q hQ _ ↦
        mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun q hq ↦ hf q ((Finset.mem_powersetCard.mp hQ).1 hq)))
      (hf p hp)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)

/-- Bijective reindexing of nested powerset sums over `j`-element subsets of `S`. -/
lemma sum_powersetCard_sum_powerset_eq (S : Finset ℕ) (j : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    (∑ P ∈ S.powersetCard j, ∑ Q ∈ P.powerset, F Q (P \ Q)) =
      ∑ r ∈ Finset.range (j + 1), ∑ Q ∈ S.powersetCard r,
        ∑ P' ∈ (S \ Q).powersetCard (j - r), F Q P' := by
  classical
  let L := (S.powersetCard j).sigma fun P ↦ P.powerset
  let R := (Finset.range (j + 1)).sigma fun r ↦
    (S.powersetCard r).sigma fun Q ↦ (S \ Q).powersetCard (j - r)
  have hL : (∑ P ∈ S.powersetCard j, ∑ Q ∈ P.powerset, F Q (P \ Q)) =
      ∑ x ∈ L, F x.2 (x.1 \ x.2) :=
    Finset.sum_sigma' (S.powersetCard j) (fun P ↦ P.powerset) (fun P Q ↦ F Q (P \ Q))
  have hR : (∑ r ∈ Finset.range (j + 1), ∑ Q ∈ S.powersetCard r,
        ∑ P' ∈ (S \ Q).powersetCard (j - r), F Q P') =
      ∑ y ∈ R, F y.2.1 y.2.2 := by
    calc (∑ r ∈ Finset.range (j + 1), ∑ Q ∈ S.powersetCard r,
            ∑ P' ∈ (S \ Q).powersetCard (j - r), F Q P')
        = ∑ r ∈ Finset.range (j + 1),
            ∑ y ∈ (S.powersetCard r).sigma (fun Q ↦ (S \ Q).powersetCard (j - r)), F y.1 y.2 :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_sigma' _ _ _
      _ = ∑ y ∈ R, F y.2.1 y.2.2 := Finset.sum_sigma' _ _ _
  rw [hL, hR]
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2.card, ⟨x.2, x.1 \ x.2⟩⟩)
    (fun y ↦ ⟨y.2.1 ∪ y.2.2, y.2.1⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨P, Q⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨hP, hQ⟩
    dsimp only at hP hQ
    rcases Finset.mem_powersetCard.mp hP with ⟨hPS, hPc⟩
    have hQP : Q ⊆ P := Finset.mem_powerset.mp hQ
    have hQcard : Q.card ≤ j := (Finset.card_le_card hQP).trans_eq hPc
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hQcard),
      Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hQP.trans hPS, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hPS Subset.rfl, ?_⟩⟩⟩
    dsimp only
    rw [Finset.card_sdiff_of_subset hQP, hPc]
  · rintro ⟨r, ⟨Q, P'⟩⟩ hy
    rcases Finset.mem_sigma.mp hy with ⟨hr, hQP'⟩
    dsimp only at hr hQP'
    rcases Finset.mem_sigma.mp hQP' with ⟨hQ, hP'⟩
    dsimp only at hQ hP'
    rcases Finset.mem_powersetCard.mp hQ with ⟨hQS, hQc⟩
    rcases Finset.mem_powersetCard.mp hP' with ⟨hP'S, hP'c⟩
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hdisj : Disjoint Q P' :=
      Finset.disjoint_left.mpr fun q hqQ hqP' ↦ (Finset.mem_sdiff.mp (hP'S hqP')).2 hqQ
    have hPS : Q ∪ P' ⊆ S := Finset.union_subset hQS (hP'S.trans Finset.sdiff_subset)
    have hPc : (Q ∪ P').card = j := by
      rw [Finset.card_union_of_disjoint hdisj, hQc, hP'c]; omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hPS, hPc⟩,
      Finset.mem_powerset.mpr Finset.subset_union_left⟩
  · rintro ⟨P, Q⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hQ⟩
    dsimp only at hQ
    have hQP : Q ⊆ P := Finset.mem_powerset.mp hQ
    ext1
    · exact Finset.union_sdiff_of_subset hQP
    · rfl
  · rintro ⟨r, ⟨Q, P'⟩⟩ hy
    rcases Finset.mem_sigma.mp hy with ⟨_, hQP'⟩
    dsimp only at hQP'
    rcases Finset.mem_sigma.mp hQP' with ⟨hQ, hP'⟩
    dsimp only at hQ hP'
    have hQc : Q.card = r := (Finset.mem_powersetCard.mp hQ).2
    have hP'S : P' ⊆ S \ Q := (Finset.mem_powersetCard.mp hP').1
    have hdisj : Disjoint Q P' :=
      Finset.disjoint_left.mpr fun q hqQ hqP' ↦ (Finset.mem_sdiff.mp (hP'S hqP')).2 hqQ
    have hsdiff : (Q ∪ P') \ Q = P' := Finset.union_sdiff_cancel_left hdisj
    refine Sigma.ext hQc (heq_of_eq (Sigma.ext rfl ?_))
    rw [heq_eq_eq] at *
    exact hsdiff

/-- Eventual sieve-parameter setup bounds used across medium-prime sieve lemmas. -/
lemma eventually_log_x_setup {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      1 ≤ KParam x ∧ (KParam x : ℝ) < wParam x ∧ 2 ≤ wParam x ∧
      8 * (KParam x : ℝ) ≤ wParam x ∧
      (∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k) ∧
      (∀ k ∈ Finset.Icc 1 (KParam x), 0 < Real.log (RParam x A k)) := by
  have h8 : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) * (Real.log x) ^ (1 / 1000 : ℝ) ≤ (3 / 20 : ℝ) * Real.log x := by
    have ht : Tendsto (fun x : ℝ ↦ 8 * (Real.log x) ^ (-(999 / 1000 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 999 / 1000)).comp
          Real.tendsto_log_atTop).const_mul 8
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 20)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hL1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    have heq : (8 : ℝ) * (Real.log x) ^ (1 / 1000 : ℝ) =
        (8 * (Real.log x) ^ (-(999 / 1000 : ℝ))) * Real.log x := by
      rw [mul_assoc, ← Real.rpow_add_one hL0.ne']; congr 2; norm_num
    rw [heq]; exact mul_le_mul_of_nonneg_right hx.le hL0.le
  filter_upwards [eventually_one_le_KParam, eventually_KParam_lt_wParam, eventually_two_le_wParam,
    h8, eventually_ge_atTop (1 : ℝ), eventually_wParam_le_RParam hA, eventually_log_RParam_ge hA,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x hK1 hKw hw2 h8_x hx1 hwR hRge hL1
  have h8Kw : 8 * (KParam x : ℝ) ≤ wParam x := by
    rw [wParam_def]
    exact (mul_le_mul_of_nonneg_left (KParam_cast_le hx1) (by norm_num)).trans h8_x
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  exact ⟨hK1, hKw, hw2, h8Kw, fun k hk ↦ hw2.trans (hwR k hk), fun k hk ↦
    lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hL0 _)) (hRge k hk)⟩

/-- Eventual upper bounds for the cumulative medium-prime Dirichlet error factors. -/
lemma eventually_medium_error_factors {C₀ A : ℝ} (hC₀ : 0 ≤ C₀) (hA : 1 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
        (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) *
        (1 + 24 * (KParam x : ℝ) *
          (4 * Real.log 4 / (wParam x * Real.log (wParam x)))) ^ ⌊A * Real.log (Real.log x)⌋₊ ≤ 2 ∧
      Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
        (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) ≤ 2 ∧
      24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x))) ≤ 1 ∧
      Real.exp 1 < wParam x := by
  have h1 : ∀ᶠ x : ℝ in atTop,
      150 * (KParam x : ℝ) ^ 2 / wParam x ≤ 1 / 6 := by
    have ht : Tendsto (fun x : ℝ ↦ 1000 * (Real.log x) ^ (-(499 / 500 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 499 / 500)).comp
          Real.tendsto_log_atTop).const_mul 1000
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (1 : ℝ)] with x hx hL1 hx1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    have hle : 150 * (KParam x : ℝ) ^ 2 / wParam x ≤
        150 * ((Real.log x) ^ (1 / 1000 : ℝ)) ^ 2 / ((3 / 20 : ℝ) * Real.log x) := by
      rw [wParam_def]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (KParam_cast_le hx1) 2) (by norm_num))
        (by positivity)
    have heq : 150 * ((Real.log x) ^ (1 / 1000 : ℝ)) ^ 2 / ((3 / 20 : ℝ) * Real.log x) =
        1000 * (Real.log x) ^ (-(499 / 500 : ℝ)) := by
      have hpow : (Real.log x) ^ ((1 / 1000 : ℝ) * (2 : ℕ)) * (Real.log x)⁻¹ =
          (Real.log x) ^ (-(499 / 500 : ℝ)) := by
        rw [← Real.rpow_neg_one (Real.log x), ← Real.rpow_add hL0]
        congr 1; push_cast; norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, div_eq_mul_inv, mul_inv]
      calc 150 * (Real.log x) ^ ((1 / 1000 : ℝ) * (2 : ℕ)) * ((3 / 20 : ℝ)⁻¹ * (Real.log x)⁻¹)
          = (150 * (3 / 20 : ℝ)⁻¹) *
              ((Real.log x) ^ ((1 / 1000 : ℝ) * (2 : ℕ)) * (Real.log x)⁻¹) := by ring
        _ = 1000 * (Real.log x) ^ (-(499 / 500 : ℝ)) := by rw [hpow]; norm_num
    linarith
  have h2 : ∀ᶠ x : ℝ in atTop,
      (KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ≤ 1 / 6 := by
    have ht : Tendsto (fun x : ℝ ↦ C₀ * (Real.log x) ^ (-(699 / 1000 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 699 / 1000)).comp
          Real.tendsto_log_atTop).const_mul C₀
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (1 : ℝ)] with x hx hL1 hx1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    have hle : (KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ≤
        (Real.log x) ^ (1 / 1000 : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) :=
      mul_le_mul_of_nonneg_right (KParam_cast_le hx1) (by positivity)
    have heq : (Real.log x) ^ (1 / 1000 : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) =
        C₀ * (Real.log x) ^ (-(699 / 1000 : ℝ)) := by
      rw [mul_left_comm, ← Real.rpow_add hL0]; congr 2; norm_num
    linarith
  have hw_exp : ∀ᶠ x : ℝ in atTop, Real.exp 1 < wParam x ∧ 1 ≤ Real.log (wParam x) := by
    have htw : Tendsto wParam atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 20) Real.tendsto_log_atTop
    filter_upwards [htw.eventually (eventually_gt_atTop (Real.exp 1))] with x hx
    exact ⟨hx, (Real.le_log_iff_exp_le (lt_trans (Real.exp_pos 1) hx)).mpr hx.le⟩
  have hll_le : ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ (Real.log x) ^ (1 / 1000 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).bound zero_lt_one
    filter_upwards [Real.tendsto_log_atTop.eventually h,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hL1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _), one_mul] at hx
    exact hx
  let D₀ : ℝ := 640 * A * Real.log 4
  have h3 : ∀ᶠ x : ℝ in atTop,
      D₀ * (Real.log x) ^ (-(499 / 500 : ℝ)) ≤ 1 / 6 := by
    have ht : Tendsto (fun x : ℝ ↦ D₀ * (Real.log x) ^ (-(499 / 500 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 499 / 500)).comp
          Real.tendsto_log_atTop).const_mul D₀
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))] with x hx
    exact hx.le
  filter_upwards [h1, h2, h3, hw_exp, hll_le,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with x h1x h2x h3x ⟨hw_gt, hlogw1⟩ hll hL1 hx1
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  have hlog_ll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL1
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hw0 : 0 < wParam x := lt_trans (Real.exp_pos 1) hw_gt
  have hδ_nn : 0 ≤ 24 * (KParam x : ℝ) *
      (4 * Real.log 4 / (wParam x * Real.log (wParam x))) := by positivity
  have hs_le : (⌊A * Real.log (Real.log x)⌋₊ : ℝ) ≤ A * (Real.log x) ^ (1 / 1000 : ℝ) :=
    (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hll (by positivity))
  have hs_δ_le : (⌊A * Real.log (Real.log x)⌋₊ : ℝ) *
      (24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x)))) ≤ 1 / 6 := by
    have hden : (3 / 20 : ℝ) * Real.log x ≤ wParam x * Real.log (wParam x) := by
      rw [← wParam_def]; exact le_mul_of_one_le_right hw0.le hlogw1
    have hterm : 24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x))) ≤
        640 * Real.log 4 * (Real.log x) ^ (1 / 1000 : ℝ) / Real.log x := by
      have hdiv : 4 * Real.log 4 / (wParam x * Real.log (wParam x)) ≤
          4 * Real.log 4 / ((3 / 20 : ℝ) * Real.log x) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      calc 24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x)))
          ≤ 24 * (Real.log x) ^ (1 / 1000 : ℝ) *
              (4 * Real.log 4 / ((3 / 20 : ℝ) * Real.log x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (KParam_cast_le hx1) (by norm_num))
              hdiv (by positivity) (by positivity)
        _ = 640 * Real.log 4 * (Real.log x) ^ (1 / 1000 : ℝ) / Real.log x := by ring
    have hprod : (⌊A * Real.log (Real.log x)⌋₊ : ℝ) *
        (24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x)))) ≤
        (A * (Real.log x) ^ (1 / 1000 : ℝ)) *
          (640 * Real.log 4 * (Real.log x) ^ (1 / 1000 : ℝ) / Real.log x) :=
      mul_le_mul hs_le hterm hδ_nn (by positivity)
    have hpow : (Real.log x) ^ (1 / 1000 : ℝ) * (Real.log x) ^ (1 / 1000 : ℝ) / Real.log x =
        (Real.log x) ^ (-(499 / 500 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (Real.log x), ← Real.rpow_add hL0,
        ← Real.rpow_add hL0]
      congr 1; norm_num
    calc (⌊A * Real.log (Real.log x)⌋₊ : ℝ) *
          (24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x))))
        ≤ (A * (Real.log x) ^ (1 / 1000 : ℝ)) *
            (640 * Real.log 4 * (Real.log x) ^ (1 / 1000 : ℝ) / Real.log x) := hprod
      _ = D₀ * ((Real.log x) ^ (1 / 1000 : ℝ) * (Real.log x) ^ (1 / 1000 : ℝ) / Real.log x) := by
            dsimp only [D₀]; ring
      _ = D₀ * (Real.log x) ^ (-(499 / 500 : ℝ)) := by rw [hpow]
      _ ≤ 1 / 6 := h3x
  have hδ_le_one : 24 * (KParam x : ℝ) *
      (4 * Real.log 4 / (wParam x * Real.log (wParam x))) ≤ 1 := by
    have hden : (3 / 20 : ℝ) * Real.log x ≤ wParam x * Real.log (wParam x) := by
      rw [← wParam_def]; exact le_mul_of_one_le_right hw0.le hlogw1
    have hdiv : 4 * Real.log 4 / (wParam x * Real.log (wParam x)) ≤
        4 * Real.log 4 / ((3 / 20 : ℝ) * Real.log x) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have h1x : 24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x))) ≤
        640 * Real.log 4 * (Real.log x) ^ (-(999 / 1000 : ℝ)) := by
      have hp : (Real.log x) ^ (1 / 1000 : ℝ) * (Real.log x)⁻¹ =
          (Real.log x) ^ (-(999 / 1000 : ℝ)) := by
        rw [← Real.rpow_neg_one (Real.log x), ← Real.rpow_add hL0]; congr 1; norm_num
      have heq : 24 * (Real.log x) ^ (1 / 1000 : ℝ) *
          (4 * Real.log 4 / ((3 / 20 : ℝ) * Real.log x)) =
          640 * Real.log 4 * (Real.log x) ^ (-(999 / 1000 : ℝ)) := by
        calc _ = (640 * Real.log 4) * ((Real.log x) ^ (1 / 1000 : ℝ) * (Real.log x)⁻¹) := by ring
          _ = _ := by rw [hp]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (KParam_cast_le hx1) (by norm_num)) hdiv
        (by positivity) (by positivity)).trans_eq heq
    have hpow_le : (Real.log x) ^ (-(999 / 1000 : ℝ)) ≤ (Real.log x) ^ (-(499 / 500 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h640 : 640 * Real.log 4 ≤ D₀ := by
      dsimp only [D₀]; nlinarith
    calc _ ≤ 640 * Real.log 4 * (Real.log x) ^ (-(999 / 1000 : ℝ)) := h1x
      _ ≤ D₀ * (Real.log x) ^ (-(499 / 500 : ℝ)) :=
          mul_le_mul h640 hpow_le (by positivity) (by positivity)
      _ ≤ 1 / 6 := h3x
      _ ≤ 1 := by norm_num
  have hpowC₀ : (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) ≤
      Real.exp ((KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) := by
    have h1e : 1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10) ≤
        Real.exp (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) := by
      linarith [Real.add_one_le_exp (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))]
    calc (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1)
        ≤ (Real.exp (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) ^ (KParam x - 1) :=
          pow_le_pow_left₀ (by positivity) h1e _
      _ = Real.exp (((KParam x - 1 : ℕ) : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity))
  have hpowδ : (1 + 24 * (KParam x : ℝ) *
        (4 * Real.log 4 / (wParam x * Real.log (wParam x)))) ^ ⌊A * Real.log (Real.log x)⌋₊ ≤
      Real.exp ((⌊A * Real.log (Real.log x)⌋₊ : ℝ) *
        (24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x))))) := by
    have h1e : 1 + 24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x))) ≤
        Real.exp (24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x)))) := by
      linarith [Real.add_one_le_exp
        (24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x))))]
    calc (1 + 24 * (KParam x : ℝ) *
            (4 * Real.log 4 / (wParam x * Real.log (wParam x)))) ^ ⌊A * Real.log (Real.log x)⌋₊
        ≤ (Real.exp (24 * (KParam x : ℝ) *
            (4 * Real.log 4 / (wParam x * Real.log (wParam x))))) ^ ⌊A * Real.log (Real.log x)⌋₊ :=
          pow_le_pow_left₀ (by positivity) h1e _
      _ = _ := by rw [← Real.exp_nat_mul]
  have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hmid : Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
      (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) ≤ 2 := by
    calc _ ≤ Real.exp (1 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) :=
          mul_le_mul (Real.exp_le_exp.mpr h1x)
            (hpowC₀.trans (Real.exp_le_exp.mpr h2x)) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (1 / 3 : ℝ) := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 2 := hexp2
  refine ⟨?_, hmid, hδ_le_one, hw_gt⟩
  calc _ ≤ Real.exp (1 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) := by
        refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr h1x)
          (hpowC₀.trans (Real.exp_le_exp.mpr h2x)) (by positivity) (Real.exp_pos _).le)
          (hpowδ.trans (Real.exp_le_exp.mpr hs_δ_le)) (by positivity) (by positivity)
    _ = Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    _ ≤ 2 := hexp2

end Helpers

/-! ### 2. Exact Medium-Prime Coordinate-Integral Factorization -/

section MediumFactorization

/-- Exact multivariate factorization of
`sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)` for a shift `1 ≤ kStar ≤ KParam x`
and a subset `P` of primes `p > wParam x`, in terms of a subset-indexed Dirichlet family `D`
satisfying `exists_dirichletSeries_normEuler_medium_subset`. -/
theorem coord_sieveMainTerm_medium_factor_eq (x A : ℝ)
    (hK1 : 1 ≤ KParam x) (hKw : (KParam x : ℝ) < wParam x) (hw2 : 2 ≤ wParam x)
    (h8Kw : 8 * (KParam x : ℝ) ≤ wParam x)
    (hR2 : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k)
    (hlog : ∀ k ∈ Finset.Icc 1 (KParam x), 0 < Real.log (RParam x A k))
    (kStar : ℕ) (hk1 : 1 ≤ kStar) (hkK : kStar ≤ KParam x)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ wParam x < (p : ℝ))
    {D : Finset ℕ → (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ) → ℂ}
    (hD_pos : ∀ Q ∈ P.powerset, ∀ mm', D Q mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i)
    (hD_sum : ∀ Q ∈ P.powerset, Summable (fun mm' ↦ ‖D Q mm'‖))
    (hD_eval : ∀ w w' : Fin (KParam x) → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
      ∏' p : {p : ℕ // p.Prime ∧ wParam x < (p : ℝ)},
        normEulerLocalFactor (KParam x) kStar (∏ q ∈ P, q) p.1 w w' =
      (∏ p ∈ P, eulerLocalFactor (KParam x) kStar (∏ q ∈ P, q) p w w') *
        ∑ Q ∈ P.powerset, ∑' mm', D Q mm' *
          ∏ i : Fin (KParam x), (mm'.1 i : ℂ) ^ (-w i) * (mm'.2 i : ℂ) ^ (-w' i)) :
    (sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p) : ℂ) =
      ∑ Q ∈ P.powerset, ∑' mm', D Q mm' *
        ∏ i : Fin (KParam x),
          if i.1 + 1 = kStar then mediumPrimeCoordIntegral x A kStar (mm'.1 i) (mm'.2 i) P
          else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i) := by
  classical
  have hw0 : 0 ≤ wParam x := by linarith
  have hPp : ∀ p ∈ P, p.Prime := fun p hp ↦ (hP p hp).1
  let dStar : ℕ := ∏ p ∈ P, p
  have hd1 : 1 ≤ dStar := Finset.prod_pos fun p hp ↦ (hPp p hp).pos
  have hdsq : Squarefree dStar := squarefree_prod_primes hPp
  have hdP : Nat.Coprime dStar (primorialW x) := prod_primes_coprime_primorialW hw0 hP
  have hlogi (i : Fin (KParam x)) : 0 < Real.log (RParam x A (i.1 + 1)) :=
    hlog (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
  let iStar : Fin (KParam x) := ⟨kStar - 1, by omega⟩
  have hiStar_eq : iStar.1 + 1 = kStar := by dsimp [iStar]; omega
  have hi_iff (i : Fin (KParam x)) : i.1 + 1 = kStar ↔ i = iStar := by
    constructor
    · intro h; exact Fin.ext (by dsimp [iStar]; omega)
    · rintro rfl; exact hiStar_eq
  have heuler_match (tt : Fin (KParam x) → ℝ × ℝ) (p : ℕ) (hp : p ∈ P) :
      eulerLocalFactor (KParam x) kStar dStar p
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) =
        mediumPrimeLocalFactor x A kStar p (tt iStar).1 (tt iStar).2 := by
    have hKp : KParam x < p := by exact_mod_cast hKw.trans (hP p hp).2
    have hpd : p ∣ dStar := Finset.dvd_prod_of_mem _ hp
    have hdvd_iStar : p ∣ Int.natAbs ((kStar : ℤ) - ((iStar : ℕ) + 1 : ℤ)) := by
      have heqZ : ((iStar : ℕ) + 1 : ℤ) = (kStar : ℤ) := by exact_mod_cast hiStar_eq
      rw [heqZ, sub_self, Int.natAbs_zero]
      exact dvd_zero p
    have hm : matchFin (KParam x) kStar p = some iStar :=
      (matchFin_eq_some_iff hKp iStar).mpr hdvd_iStar
    rw [eulerLocalFactor_of_dvd_of_some hpd hm, mediumPrimeLocalFactor_def, hiStar_eq]
  let K_abs : (Fin (KParam x) → ℝ × ℝ) → ℝ := fun tt ↦
    (∏ p ∈ P, (4 / (p : ℝ))) * ∏ i : Fin (KParam x), ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖
  have hK_int : Integrable K_abs :=
    (Integrable.fintype_prod fun i ↦ (integrable_coordKernel_of_log_pos (hlogi i)).norm).const_mul _
  let G : Finset ℕ → (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ) →
      (Fin (KParam x) → ℝ × ℝ) → ℂ := fun Q mm' tt ↦
    D Q mm' * ∏ i : Fin (KParam x),
      ((if i = iStar then ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt i).1 (tt i).2 else 1) *
        (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1) *
        (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2) *
        coordKernel x A (i.1 + 1) (tt i).1 (tt i).2)
  have hG_norm (Q : Finset ℕ) (hQ : Q ∈ P.powerset)
      (mm' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ)) (tt : Fin (KParam x) → ℝ × ℝ) :
      ‖G Q mm' tt‖ ≤ ‖D Q mm'‖ * K_abs tt := by
    by_cases h0 : D Q mm' = 0
    · simp [G, h0]
    · have hm := hD_pos Q hQ mm' h0
      dsimp only [G, K_abs]
      have hprod_le :
          ∏ i : Fin (KParam x),
            ‖(if i = iStar then
                ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt i).1 (tt i).2 else 1) *
              (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1) *
              (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2) *
              coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖ ≤
            (∏ p ∈ P, (4 / (p : ℝ))) *
              ∏ i : Fin (KParam x), ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖ := by
        calc ∏ i : Fin (KParam x),
              ‖(if i = iStar then
                  ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt i).1 (tt i).2 else 1) *
                (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1) *
                (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2) *
                coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖
            ≤ ∏ i : Fin (KParam x), (if i = iStar then ∏ p ∈ P, (4 / (p : ℝ)) else 1) *
                ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖ := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
              rw [norm_mul, norm_mul, norm_mul]
              have h1 := norm_nat_cpow_neg_shift_le_one (hlogi i) (hm i).1 (tt i).1
              have h2 := norm_nat_cpow_neg_shift_le_one (hlogi i) (hm i).2 (tt i).2
              have hmed : ‖if i = iStar then
                  ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt i).1 (tt i).2 else (1 : ℂ)‖ ≤
                  if i = iStar then ∏ p ∈ P, (4 / (p : ℝ)) else 1 := by
                split_ifs with his
                · rw [norm_prod]
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
                  have hlk : 0 < Real.log (RParam x A kStar) :=
                    hlog kStar (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)
                  exact norm_mediumPrimeLocalFactor_le_four_div hlk (hPp p hp).one_le _ _
                · simp
              have hmed_nn :
                  0 ≤ (if i = iStar then ∏ p ∈ P, (4 / (p : ℝ)) else (1 : ℝ)) := by
                split_ifs
                · exact Finset.prod_nonneg fun _ _ ↦ by positivity
                · exact zero_le_one
              calc _ ≤ (if i = iStar then ∏ p ∈ P, (4 / (p : ℝ)) else 1) * 1 * 1 *
                    ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖ := by gcongr
                _ = (if i = iStar then ∏ p ∈ P, (4 / (p : ℝ)) else 1) *
                    ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖ := by ring
          _ = (∏ p ∈ P, (4 / (p : ℝ))) *
              ∏ i : Fin (KParam x), ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
              simp
      calc ‖D Q mm' * ∏ i : Fin (KParam x),
              ((if i = iStar then
                  ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt i).1 (tt i).2 else 1) *
                (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1) *
                (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2) *
                coordKernel x A (i.1 + 1) (tt i).1 (tt i).2)‖
          = ‖D Q mm'‖ * ∏ i : Fin (KParam x),
              ‖(if i = iStar then
                  ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt i).1 (tt i).2 else 1) *
                (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1) *
                (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2) *
                coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖ := by rw [norm_mul, norm_prod]
        _ ≤ ‖D Q mm'‖ * ((∏ p ∈ P, (4 / (p : ℝ))) *
              ∏ i : Fin (KParam x), ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖) :=
            mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
  have hG_cont (Q : Finset ℕ) (hQ : Q ∈ P.powerset)
      (mm' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ)) : Continuous (G Q mm') := by
    by_cases h0 : D Q mm' = 0
    · simpa [G, h0] using (continuous_const : Continuous fun _ : Fin (KParam x) → ℝ × ℝ ↦ (0 : ℂ))
    · have hm := hD_pos Q hQ mm' h0
      refine continuous_const.mul (continuous_finsetProd _ fun i _ ↦ ?_)
      have happ : Continuous fun tt : Fin (KParam x) → ℝ × ℝ ↦ tt i := continuous_apply i
      have hc1 := ((continuous_nat_cpow_neg_shift x A (i.1 + 1) (hm i).1).comp
        continuous_fst).comp happ
      have hc2 := ((continuous_nat_cpow_neg_shift x A (i.1 + 1) (hm i).2).comp
        continuous_snd).comp happ
      have hck := (continuous_coordKernel (hlogi i)).comp happ
      have hcm : Continuous (fun tt : Fin (KParam x) → ℝ × ℝ ↦
          if i = iStar then
            ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt i).1 (tt i).2
          else (1 : ℂ)) := by
        split_ifs
        · refine continuous_finsetProd P fun p hp ↦ ?_
          simp_rw [mediumPrimeLocalFactor_def]
          have hc1' := ((continuous_nat_cpow_neg_shift x A kStar (hPp p hp).one_le).comp
            continuous_fst).comp happ
          have hc2' := ((continuous_nat_cpow_neg_shift x A kStar (hPp p hp).one_le).comp
            continuous_snd).comp happ
          exact (continuous_const.mul (continuous_const.sub hc1')).mul
            (continuous_const.sub hc2')
        · exact continuous_const
      exact ((hcm.mul hc1).mul hc2).mul hck
  have hG_int (Q : Finset ℕ) (hQ : Q ∈ P.powerset)
      (mm' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ)) : Integrable (G Q mm') :=
    (hK_int.const_mul ‖D Q mm'‖).mono' (hG_cont Q hQ mm').aestronglyMeasurable
      (Eventually.of_forall fun tt ↦ hG_norm Q hQ mm' tt)
  have hG_sum (Q : Finset ℕ) (hQ : Q ∈ P.powerset) :
      Summable (fun mm' ↦ ∫ tt : Fin (KParam x) → ℝ × ℝ, ‖G Q mm' tt‖) :=
    ((hD_sum Q hQ).mul_right (∫ tt, K_abs tt)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun mm' ↦ (integral_mono (hG_int Q hQ mm').norm (hK_int.const_mul _)
        (hG_norm Q hQ mm')).trans_eq (integral_const_mul _ _)
  have hQ_int (Q : Finset ℕ) (hQ : Q ∈ P.powerset) :
      Integrable (fun tt : Fin (KParam x) → ℝ × ℝ ↦ ∑' mm', G Q mm' tt) := by
    have hmeas : Measurable (fun tt : Fin (KParam x) → ℝ × ℝ ↦ ∑' mm', G Q mm' tt) :=
      Measurable.tsum fun mm' ↦ (hG_cont Q hQ mm').measurable
    refine (hK_int.const_mul (∑' mm', ‖D Q mm'‖)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun tt ↦ ?_)
    have hsum_tt : Summable fun mm' ↦ ‖G Q mm' tt‖ :=
      ((hD_sum Q hQ).mul_right (K_abs tt)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun mm' ↦ hG_norm Q hQ mm' tt)
    calc ‖∑' mm', G Q mm' tt‖ ≤ ∑' mm', ‖G Q mm' tt‖ := norm_tsum_le_tsum_norm hsum_tt
      _ ≤ ∑' mm', ‖D Q mm'‖ * K_abs tt :=
          hsum_tt.tsum_le_tsum (fun mm' ↦ hG_norm Q hQ mm' tt) ((hD_sum Q hQ).mul_right _)
      _ = (∑' mm', ‖D Q mm'‖) * K_abs tt := tsum_mul_right
  rw [sieveMainTerm_eq_integral_normEuler x A hK1 hKw hw2 h8Kw hR2 hlog kStar dStar hd1 hdsq hdP]
  have hint_eq :
      (∫ tt : Fin (KParam x) → ℝ × ℝ,
        (∏ i : Fin (KParam x), coordKernel x A (i.1 + 1) (tt i).1 (tt i).2) *
          ∏' p : {p : ℕ // p.Prime ∧ wParam x < (p : ℝ)},
            normEulerLocalFactor (KParam x) kStar dStar p.1
              (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
              (fun i ↦ complexShift x A (i.1 + 1) (tt i).2)) =
        ∫ tt : Fin (KParam x) → ℝ × ℝ, ∑ Q ∈ P.powerset, ∑' mm', G Q mm' tt := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun tt ↦ ?_)
    dsimp only
    have hwa (i : Fin (KParam x)) : 0 < (complexShift x A (i.1 + 1) (tt i).1).re ∧
        0 < (complexShift x A (i.1 + 1) (tt i).2).re := by
      rw [complexShift_re, complexShift_re]
      exact ⟨one_div_pos.mpr (hlogi i), one_div_pos.mpr (hlogi i)⟩
    rw [hD_eval _ _ hwa]
    have heuler_prod :
        ∏ p ∈ P, eulerLocalFactor (KParam x) kStar dStar p
            (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
            (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) =
          ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt iStar).1 (tt iStar).2 :=
      Finset.prod_congr rfl fun p hp ↦ heuler_match tt p hp
    rw [show ∏ q ∈ P, q = dStar from rfl, heuler_prod]
    have hrew_Q : ∀ Q ∈ P.powerset,
        (∑' mm', G Q mm' tt) =
          (∏ i : Fin (KParam x), coordKernel x A (i.1 + 1) (tt i).1 (tt i).2) *
            (∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt iStar).1 (tt iStar).2) *
              ∑' mm', D Q mm' * ∏ i : Fin (KParam x),
                (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1) *
                (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2) := fun Q _ ↦ by
      rw [← tsum_mul_left]
      refine tsum_congr fun mm' ↦ ?_
      dsimp only [G]
      have hite_prod : (∏ i : Fin (KParam x),
          if i = iStar then ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt i).1 (tt i).2
          else (1 : ℂ)) =
          ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt iStar).1 (tt iStar).2 := by
        simp [Finset.prod_ite_eq']
      have hprod_eq :
          ∏ i : Fin (KParam x),
            ((if i = iStar then
                ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt i).1 (tt i).2 else (1 : ℂ)) *
              (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1) *
              (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2) *
              coordKernel x A (i.1 + 1) (tt i).1 (tt i).2) =
          ((∏ i : Fin (KParam x), coordKernel x A (i.1 + 1) (tt i).1 (tt i).2) *
            ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt iStar).1 (tt iStar).2) *
            ∏ i : Fin (KParam x),
              (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1) *
              (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2) := by
        calc _ = (∏ i : Fin (KParam x), if i = iStar then
                  ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (tt i).1 (tt i).2 else (1 : ℂ)) *
                (∏ i : Fin (KParam x),
                  (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1) *
                  (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2)) *
                ∏ i : Fin (KParam x), coordKernel x A (i.1 + 1) (tt i).1 (tt i).2 := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              ring
          _ = _ := by rw [hite_prod]; ring
      rw [hprod_eq]; ring
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ ↦ (hrew_Q Q hQ).symm
  rw [hint_eq, integral_finsetSum P.powerset hQ_int]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  rw [← integral_tsum_of_summable_integral_norm (fun mm' ↦ hG_int Q hQ mm') (hG_sum Q hQ)]
  refine tsum_congr fun mm' ↦ ?_
  by_cases h0 : D Q mm' = 0
  · simp [G, h0]
  · have hm := hD_pos Q hQ mm' h0
    dsimp only [G]
    let ψ : Fin (KParam x) → ℝ × ℝ → ℂ := fun i q ↦
      (if i = iStar then ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p q.1 q.2 else 1) *
        (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) q.1) *
        (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) q.2) *
        coordKernel x A (i.1 + 1) q.1 q.2
    rw [integral_const_mul,
      show (∫ a : Fin (KParam x) → ℝ × ℝ, ∏ i : Fin (KParam x),
          ((if i = iStar then
              ∏ p ∈ P, mediumPrimeLocalFactor x A kStar p (a i).1 (a i).2 else 1) *
            (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (a i).1) *
            (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (a i).2) *
            coordKernel x A (i.1 + 1) (a i).1 (a i).2)) =
        ∫ a : Fin (KParam x) → ℝ × ℝ, ∏ i : Fin (KParam x), ψ i (a i) from rfl,
      integral_fintype_prod_volume_eq_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases his : i = iStar
    · subst his
      have hint_ψ : Integrable (ψ iStar) (volume.prod volume) :=
        (integrable_mediumPrime_mul_coordKernel_of_log_pos (hlogi iStar)
          (hm iStar).1 (hm iStar).2 P (fun p hp ↦ (hPp p hp).one_le)).congr
          (Eventually.of_forall fun q ↦ by
            dsimp only [ψ]; simp only [↓reduceIte, hiStar_eq]; ring)
      rw [ite_eq_left hiStar_eq, mediumPrimeCoordIntegral_def, Measure.volume_eq_prod,
        integral_prod (ψ iStar) hint_ψ]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦
        MeasureTheory.integral_congr_ae (Eventually.of_forall fun t' ↦ ?_))
      dsimp only [ψ]; simp only [↓reduceIte, hiStar_eq]; ring
    · have hneq : i.1 + 1 ≠ kStar := mt (hi_iff i).mp his
      have hint_ψ : Integrable (ψ i) (volume.prod volume) :=
        (integrable_mediumPrime_mul_coordKernel_of_log_pos (hlogi i)
          (hm i).1 (hm i).2 ∅ (by simp)).congr
          (Eventually.of_forall fun q ↦ by dsimp only [ψ]; simp [his])
      rw [ite_eq_right hneq, coordIntegral_def, Measure.volume_eq_prod,
        integral_prod (ψ i) hint_ψ]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦
        MeasureTheory.integral_congr_ae (Eventually.of_forall fun t' ↦ ?_))
      dsimp only [ψ]; simp [his]

end MediumFactorization

end Papers.arxiv_2604_15042
