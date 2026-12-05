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

public import Papers.arxiv_2604_15042.MediumPrimeFactor

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2604_15042.MediumPrimeSeries

/-!
# Medium-Prime Factorial-Weighted Sieve Sum Bound (`lem:sieve-small-primes`)

This module combines `Papers.arxiv_2604_15042.coord_sieveMainTerm_medium_factor_eq` with the
uniform 2D integral estimates of `CoordIntegralAsymptotics.lean` to establish the factorial-weighted
medium-prime sieve main-term bound for $w(x) < p \le R_{k_\ast}(x, A)$ and
$2 \le k_\ast \le K(x)$, matching `arXiv:2604.15042v3`.

## Main declarations

- `Papers.arxiv_2604_15042.eventually_sum_sieveMainTerm_medium_le`: uniform factorial-weighted
  sum bound over $j$-element subsets of medium primes $w(x) < p \le R_{k_\ast}(x, A)$ for
  $2 \le k_\ast \le K(x)$ and $3 \le s \le A \log k_\ast$, $j \le s$.

## Source correspondence

- `main__1_.tex` (v3), Subsection 6.4 (Lemma
  `\label{lem:sieve-small-primes}`):
  `Papers.arxiv_2604_15042.eventually_sum_sieveMainTerm_medium_le`.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

open Gevrey

/-- Uniform factorial-weighted sum bound for
`|sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)|` over `j`-element subsets `P` of
medium primes `w(x) < p ≤ R_{kStar}(x, A)`, for `2 ≤ kStar ≤ K(x)` and `3 ≤ s`,
`j ≤ s ≤ A log kStar`. Both `C₃` and `C_M` are absolute constants independent of `A`. -/
theorem eventually_sum_sieveMainTerm_medium_le :
    ∃ C₃ : ℝ, 3 ≤ C₃ ∧ ∃ C_M > 0, ∀ {A : ℝ}, 1 ≤ A →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ kStar ∈ Finset.Icc 2 (KParam x),
        ∀ s j : ℕ, 3 ≤ s → j ≤ s → (s : ℝ) ≤ A * Real.log kStar →
          ∑ P ∈ ((Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))).powersetCard j,
            (j.factorial : ℝ) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| ≤
          C_M * (C₃ * Real.log s) ^ s * sieveMainProd x A := by
  obtain ⟨C₃, hC₃, C_C, hC_C, habs⟩ := eventually_sum_mediumPrimeAbsIntegral_le
  obtain ⟨C₀, hC₀, hci_bd⟩ := eventually_norm_coordIntegral_le
  refine ⟨C₃, hC₃, 2 * C_C, by positivity, fun {A} hA ↦ ?_⟩
  have hA0 : 0 ≤ A := by linarith
  filter_upwards [eventually_log_x_setup hA0, habs hA, hci_bd hA0,
    eventually_medium_error_factors hC₀.le hA,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (Real.exp 1)] with
    x ⟨hK1, hKw, hw2, h8Kw, hR2, hlog⟩ habs_x hbd_x ⟨hprod_two, _, _, hw_exp⟩ hL1 hx_exp
    kStar hkStar s j hs hjs hs_le
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx_exp
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  have hk1 : 1 ≤ kStar := by have := (Finset.mem_Icc.mp hkStar).1; omega
  have hkK : kStar ≤ KParam x := (Finset.mem_Icc.mp hkStar).2
  have hk_mem1 : kStar ∈ Finset.Icc 1 (KParam x) := Finset.mem_Icc.mpr ⟨hk1, hkK⟩
  have hW_pos : (0 : ℝ) < modulusW x := by exact_mod_cast modulusW_pos x
  have hφ_pos : (0 : ℝ) < Nat.totient (modulusW x) := by
    exact_mod_cast Nat.totient_pos.mpr (modulusW_pos x)
  have hlk_pos : 0 < Real.log (RParam x A kStar) := hlog kStar hk_mem1
  have hc_pos : 0 < gevreySieveConst := lt_of_lt_of_le zero_lt_one one_le_gevreySieveConst
  have hsp_nn : 0 ≤ sieveMainProd x A := (sieveMainProd_pos hlog).le
  have hlogw_pos : 0 < Real.log (wParam x) :=
    (Real.log_pos (Real.one_lt_exp_iff.mpr zero_lt_one)).trans
      (Real.log_lt_log (Real.exp_pos 1) hw_exp)
  have hw_pos : 0 < wParam x := (Real.exp_pos 1).trans hw_exp
  have hlogs_nn : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))
  let S : Finset ℕ := (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  have hS : ∀ p ∈ S, p.Prime ∧ wParam x < (p : ℝ) := fun p hp ↦ (Finset.mem_filter.mp hp).2
  obtain ⟨D, hD_pos, hD_sum, hD_le, hD_eval⟩ :=
    exists_dirichletSeries_normEuler_medium_subset (K := KParam x) (kStar := kStar)
      hK1 h8Kw hS
  let iStar : Fin (KParam x) := ⟨kStar - 1, by omega⟩
  have hiStar_eq : iStar.1 + 1 = kStar := by dsimp [iStar]; omega
  have hcmf_pos (i : Fin (KParam x)) :
      0 < (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
        gevreySieveConst := by
    have hl := hlog (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
    positivity
  have hprod_rest :
      (∏ i ∈ Finset.univ.erase iStar,
        ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
          gevreySieveConst * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)))) =
      (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) *
        (sieveMainProd x A /
          ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)) *
            gevreySieveConst)) := by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin (KParam x)))
      (fun i ↦ (modulusW x : ℝ) /
        ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
          gevreySieveConst) (Finset.mem_univ iStar)
    have hprod_full : (∏ i : Fin (KParam x),
        (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
          gevreySieveConst) = sieveMainProd x A := by
      rw [sieveMainProd_def]
      exact Finset.prod_bij (fun i _ ↦ i.1 + 1) (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
        (fun _ _ _ _ hij ↦ Fin.ext (by omega))
        (fun k hk ↦ ⟨⟨k - 1, by
          have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
          Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hprod_full, hiStar_eq] at hsplit
    have hcmf_k_ne : ((modulusW x : ℝ) /
        ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)) *
          gevreySieveConst) ≠ 0 := (hiStar_eq ▸ hcmf_pos iStar).ne'
    have hrest_eq : (∏ i ∈ Finset.univ.erase iStar,
        (modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
          gevreySieveConst) =
        sieveMainProd x A / ((modulusW x : ℝ) /
          ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)) * gevreySieveConst) :=
      (by rw [← hsplit, mul_div_cancel_left₀ _ hcmf_k_ne])
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, hrest_eq, mul_comm]
  let B_rest : ℝ := (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) *
    (sieveMainProd x A / ((modulusW x : ℝ) /
      ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)) * gevreySieveConst))
  have hB_rest_nn : 0 ≤ B_rest := by dsimp only [B_rest]; positivity
  have hpt_P : ∀ P ∈ S.powersetCard j,
      |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| ≤
        B_rest * mediumPrimeAbsIntegral x A kStar P *
          ∑ Q ∈ P.powerset, ∑' mm', ‖D Q mm'‖ := fun P hP ↦ by
    have hPS : P ⊆ S := (Finset.mem_powersetCard.mp hP).1
    have hPp : ∀ p ∈ P, p.Prime ∧ wParam x < (p : ℝ) := fun p hp ↦ hS p (hPS hp)
    have hfac := coord_sieveMainTerm_medium_factor_eq x A hK1 hKw hw2 h8Kw hR2 hlog
      kStar hk1 hkK P hPp (fun Q hQ ↦ hD_pos Q ((Finset.mem_powerset.mp hQ).trans hPS))
      (fun Q hQ ↦ hD_sum Q ((Finset.mem_powerset.mp hQ).trans hPS))
      (fun w w' hw ↦ hD_eval P hPS w w' hw)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hfac]
    refine (norm_sum_le _ _).trans ?_
    have hQ_term : ∀ Q ∈ P.powerset,
        ‖∑' mm', D Q mm' * ∏ i : Fin (KParam x),
          if i.1 + 1 = kStar then mediumPrimeCoordIntegral x A kStar (mm'.1 i) (mm'.2 i) P
          else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ ≤
          (B_rest * mediumPrimeAbsIntegral x A kStar P) * ∑' mm', ‖D Q mm'‖ := fun Q hQ ↦ by
      have hQS : Q ⊆ S := (Finset.mem_powerset.mp hQ).trans hPS
      have hD_Q := hD_sum Q hQS
      have hterm_le : ∀ mm',
          ‖D Q mm' * ∏ i : Fin (KParam x),
            if i.1 + 1 = kStar then mediumPrimeCoordIntegral x A kStar (mm'.1 i) (mm'.2 i) P
            else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ ≤
            ‖D Q mm'‖ * (B_rest * mediumPrimeAbsIntegral x A kStar P) := fun mm' ↦ by
        by_cases h0 : D Q mm' = 0
        · simp [h0]
        · have hm := hD_pos Q hQS mm' h0
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hprod_le : ∏ i : Fin (KParam x),
              ‖if i.1 + 1 = kStar then mediumPrimeCoordIntegral x A kStar (mm'.1 i) (mm'.2 i) P
                else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ ≤
              ∏ i : Fin (KParam x),
                if i = iStar then mediumPrimeAbsIntegral x A kStar P
                else (modulusW x : ℝ) /
                  ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
                    gevreySieveConst * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
            by_cases his : i = iStar
            · subst his
              rw [ite_eq_left hiStar_eq, ite_eq_left rfl]
              exact norm_mediumPrimeCoordIntegral_le_abs hlk_pos
                (hm iStar).1 (hm iStar).2 P (fun p hp ↦ (hPp p hp).1.one_le)
            · have hneq : i.1 + 1 ≠ kStar := fun h ↦
                his (Fin.ext (by dsimp [iStar]; omega))
              rw [ite_eq_right hneq, ite_eq_right his]
              exact hbd_x (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩) _ _ (hm i).1 (hm i).2
          refine hprod_le.trans_eq ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ iStar), ite_eq_left rfl]
          have heq : (∏ i ∈ Finset.univ.erase iStar,
              if i = iStar then mediumPrimeAbsIntegral x A kStar P else
                (modulusW x : ℝ) /
                  ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
                    gevreySieveConst * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) = B_rest := by
            dsimp only [B_rest]
            rw [← hprod_rest]
            exact Finset.prod_congr rfl fun i hi ↦ ite_eq_right fun h ↦ (Finset.mem_erase.mp hi).1 h
          rw [heq]; ring
      have hs_lhs : Summable (fun mm' ↦ ‖D Q mm' * ∏ i : Fin (KParam x),
          if i.1 + 1 = kStar then mediumPrimeCoordIntegral x A kStar (mm'.1 i) (mm'.2 i) P
          else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖) :=
        (hD_Q.mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      calc _ ≤ ∑' mm', ‖D Q mm' * ∏ i : Fin (KParam x),
              if i.1 + 1 = kStar then mediumPrimeCoordIntegral x A kStar (mm'.1 i) (mm'.2 i) P
              else coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ :=
            norm_tsum_le_tsum_norm hs_lhs
        _ ≤ ∑' mm', ‖D Q mm'‖ * (B_rest * mediumPrimeAbsIntegral x A kStar P) :=
            hs_lhs.tsum_le_tsum hterm_le (hD_Q.mul_right _)
        _ = (B_rest * mediumPrimeAbsIntegral x A kStar P) * ∑' mm', ‖D Q mm'‖ := by
            rw [tsum_mul_right, mul_comm]
    calc ∑ Q ∈ P.powerset, _ ≤ ∑ Q ∈ P.powerset,
          (B_rest * mediumPrimeAbsIntegral x A kStar P) * ∑' mm', ‖D Q mm'‖ :=
          Finset.sum_le_sum hQ_term
      _ = B_rest * mediumPrimeAbsIntegral x A kStar P * ∑ Q ∈ P.powerset, ∑' mm', ‖D Q mm'‖ := by
          rw [← Finset.mul_sum]
  let δ : ℝ := 24 * (KParam x : ℝ) * (4 * Real.log 4 / (wParam x * Real.log (wParam x)))
  have hδ0 : 0 ≤ δ := by
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp only [δ]; positivity
  have hsum_sq_le : ∑ p ∈ S, 24 * (KParam x : ℝ) / (p : ℝ) ^ 2 ≤ δ := by
    have hsum_inv : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        4 * Real.log 4 / (wParam x * Real.log (wParam x)) := by
      have hts := EulerProduct.tsum_prime_gt_one_div_sq_le hw_exp
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans ((EulerProduct.summable_prime_gt_one_div_sq
        (wParam x)).sum_le_tsum S (fun _ _ ↦ by split_ifs <;> positivity) |>.trans hts)
      rw [ite_eq_left (hS p hp)]
    calc ∑ p ∈ S, 24 * (KParam x : ℝ) / (p : ℝ) ^ 2
        = 24 * (KParam x : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ δ := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
  have hlog_k_le : Real.log (kStar : ℝ) ≤ Real.log (Real.log x) := by
    have hk_le_L : (kStar : ℝ) ≤ Real.log x := by
      have h1 : (kStar : ℝ) ≤ (Real.log x) ^ (1 / 1000 : ℝ) :=
        (Nat.cast_le.mpr hkK).trans (KParam_cast_le hx1.le)
      have h2 : (Real.log x) ^ (1 / 1000 : ℝ) ≤ Real.log x :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num) |>.trans_eq (Real.rpow_one _)
      linarith
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < kStar)) hk_le_L
  have hs_le_floor : s ≤ ⌊A * Real.log (Real.log x)⌋₊ :=
    Nat.le_floor (hs_le.trans (mul_le_mul_of_nonneg_left hlog_k_le (by positivity)))
  have hstep1 :
      ∑ P ∈ S.powersetCard j,
        (j.factorial : ℝ) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)| ≤
      ∑ r ∈ Finset.range (j + 1), ∑ Q ∈ S.powersetCard r, ∑ P' ∈ (S \ Q).powersetCard (j - r),
        (j.factorial : ℝ) * B_rest *
          ((∏ p ∈ Q, (4 / (p : ℝ))) * mediumPrimeAbsIntegral x A kStar P') *
          ((∏ p ∈ Q, (6 * (KParam x : ℝ) / (p : ℝ))) *
            Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x)) := by
    calc ∑ P ∈ S.powersetCard j,
          (j.factorial : ℝ) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)|
        ≤ ∑ P ∈ S.powersetCard j,
            (j.factorial : ℝ) * (B_rest * mediumPrimeAbsIntegral x A kStar P *
              ∑ Q ∈ P.powerset, ∑' mm', ‖D Q mm'‖) :=
          Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left (hpt_P P hP) (Nat.cast_nonneg _)
      _ = ∑ P ∈ S.powersetCard j, ∑ Q ∈ P.powerset,
            (j.factorial : ℝ) * (B_rest * mediumPrimeAbsIntegral x A kStar (Q ∪ (P \ Q)) *
              ∑' mm', ‖D Q mm'‖) :=
          Finset.sum_congr rfl fun P _ ↦ by
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun Q hQ ↦ ?_
            rw [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hQ), mul_assoc]
      _ = ∑ r ∈ Finset.range (j + 1), ∑ Q ∈ S.powersetCard r,
            ∑ P' ∈ (S \ Q).powersetCard (j - r),
              (j.factorial : ℝ) * (B_rest * mediumPrimeAbsIntegral x A kStar (Q ∪ P') *
                ∑' mm', ‖D Q mm'‖) :=
          sum_powersetCard_sum_powerset_eq S j
            (fun Q P' ↦ (j.factorial : ℝ) * (B_rest * mediumPrimeAbsIntegral x A kStar (Q ∪ P') *
              ∑' mm', ‖D Q mm'‖))
      _ ≤ _ := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun Q hQ ↦
            Finset.sum_le_sum fun P' hP' ↦ ?_
          have hQS : Q ⊆ S := (Finset.mem_powersetCard.mp hQ).1
          have hP'S : P' ⊆ S \ Q := (Finset.mem_powersetCard.mp hP').1
          have hdisj : Disjoint Q P' :=
            Finset.disjoint_left.mpr fun p hpQ hpP' ↦ (Finset.mem_sdiff.mp (hP'S hpP')).2 hpQ
          have hmed_le : mediumPrimeAbsIntegral x A kStar (Q ∪ P') ≤
              (∏ p ∈ Q, (4 / (p : ℝ))) * mediumPrimeAbsIntegral x A kStar P' :=
            mediumPrimeAbsIntegral_union_le hlk_pos hdisj
              (fun p hp ↦ (hS p (hQS hp)).1.one_le)
              (fun p hp ↦ (hS p (Finset.sdiff_subset (hP'S hp))).1.one_le)
          have hD_Q_le := hD_le Q hQS
          have hnn1 : 0 ≤ (j.factorial : ℝ) * B_rest := by positivity
          have hnn2 : 0 ≤ (j.factorial : ℝ) * B_rest *
              ((∏ p ∈ Q, (4 / (p : ℝ))) * mediumPrimeAbsIntegral x A kStar P') :=
            mul_nonneg hnn1 (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
              (mediumPrimeAbsIntegral_nonneg _ _ _ _))
          calc (j.factorial : ℝ) * (B_rest * mediumPrimeAbsIntegral x A kStar (Q ∪ P') *
                  ∑' mm', ‖D Q mm'‖)
              = (j.factorial : ℝ) * B_rest * mediumPrimeAbsIntegral x A kStar (Q ∪ P') *
                  (∑' mm', ‖D Q mm'‖) := by ring
            _ ≤ (j.factorial : ℝ) * B_rest *
                  ((∏ p ∈ Q, (4 / (p : ℝ))) * mediumPrimeAbsIntegral x A kStar P') *
                  ((∏ p ∈ Q, (6 * (KParam x : ℝ) / (p : ℝ))) *
                    Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hmed_le hnn1) hD_Q_le
                  (tsum_nonneg fun _ ↦ norm_nonneg _) hnn2
  have hinner_r (r : ℕ) (hr : r ∈ Finset.range (j + 1)) :
      ∑ Q ∈ S.powersetCard r, ∑ P' ∈ (S \ Q).powersetCard (j - r),
        (j.factorial : ℝ) * B_rest *
          ((∏ p ∈ Q, (4 / (p : ℝ))) * mediumPrimeAbsIntegral x A kStar P') *
          ((∏ p ∈ Q, (6 * (KParam x : ℝ) / (p : ℝ))) *
            Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x)) ≤
        B_rest * Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          (C_C * (C₃ * Real.log s) ^ s *
            ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)))) *
          ((Nat.choose j r : ℝ) * δ ^ r) := by
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hfac_eq : (j.factorial : ℝ) =
        (Nat.choose j r : ℝ) * (r.factorial : ℝ) * ((j - r).factorial : ℝ) := by
      exact_mod_cast (by
        have hc := Nat.choose_mul_factorial_mul_factorial hrj
        nlinarith : j.factorial = j.choose r * r.factorial * (j - r).factorial)
    have hrew : ∀ Q ∈ S.powersetCard r, ∑ P' ∈ (S \ Q).powersetCard (j - r),
        (j.factorial : ℝ) * B_rest *
          ((∏ p ∈ Q, (4 / (p : ℝ))) * mediumPrimeAbsIntegral x A kStar P') *
          ((∏ p ∈ Q, (6 * (KParam x : ℝ) / (p : ℝ))) *
            Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x)) =
        B_rest * Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) * (Nat.choose j r : ℝ) *
          ((r.factorial : ℝ) * ∏ p ∈ Q, (24 * (KParam x : ℝ) / (p : ℝ) ^ 2)) *
          ∑ P' ∈ (S \ Q).powersetCard (j - r),
            ((j - r).factorial : ℝ) * mediumPrimeAbsIntegral x A kStar P' := fun Q _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P' _ ↦ ?_
      have hprod_mul : (∏ p ∈ Q, (4 / (p : ℝ))) * (∏ p ∈ Q, (6 * (KParam x : ℝ) / (p : ℝ))) =
          ∏ p ∈ Q, (24 * (KParam x : ℝ) / (p : ℝ) ^ 2) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ by ring
      rw [hfac_eq]
      calc (Nat.choose j r : ℝ) * (r.factorial : ℝ) * ((j - r).factorial : ℝ) * B_rest *
              ((∏ p ∈ Q, (4 / (p : ℝ))) * mediumPrimeAbsIntegral x A kStar P') *
              ((∏ p ∈ Q, (6 * (KParam x : ℝ) / (p : ℝ))) *
                Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x))
          = B_rest * Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) * (Nat.choose j r : ℝ) *
              ((r.factorial : ℝ) * ((∏ p ∈ Q, (4 / (p : ℝ))) *
                (∏ p ∈ Q, (6 * (KParam x : ℝ) / (p : ℝ))))) *
              (((j - r).factorial : ℝ) * mediumPrimeAbsIntegral x A kStar P') := by ring
        _ = _ := by rw [hprod_mul]
    rw [Finset.sum_congr rfl hrew]
    have hP'_bd : ∀ Q ∈ S.powersetCard r,
        ∑ P' ∈ (S \ Q).powersetCard (j - r),
          ((j - r).factorial : ℝ) * mediumPrimeAbsIntegral x A kStar P' ≤
          C_C * (C₃ * Real.log s) ^ s *
            ((modulusW x : ℝ) /
              ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar))) :=
      fun Q _ ↦ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono Finset.sdiff_subset) fun P' _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (mediumPrimeAbsIntegral_nonneg _ _ _ _)).trans
        (habs_x kStar hkStar s (j - r) hs (by omega) hs_le)
    have hQ_bd : ∑ Q ∈ S.powersetCard r,
        (r.factorial : ℝ) * ∏ p ∈ Q, (24 * (KParam x : ℝ) / (p : ℝ) ^ 2) ≤ δ ^ r :=
      (sum_powersetCard_factorial_mul_prod_le S (fun p ↦ 24 * (KParam x : ℝ) / (p : ℝ) ^ 2)
        (fun _ _ ↦ by positivity) r).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_sq_le r)
    have hnn_outer : 0 ≤ B_rest * Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
        (C_C * (C₃ * Real.log s) ^ s *
          ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)))) *
        (Nat.choose j r : ℝ) := by positivity
    calc ∑ Q ∈ S.powersetCard r, _ ≤ ∑ Q ∈ S.powersetCard r,
          B_rest * Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) * (Nat.choose j r : ℝ) *
            ((r.factorial : ℝ) * ∏ p ∈ Q, (24 * (KParam x : ℝ) / (p : ℝ) ^ 2)) *
            (C_C * (C₃ * Real.log s) ^ s *
              ((modulusW x : ℝ) /
                ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)))) :=
          Finset.sum_le_sum fun Q hQ ↦ mul_le_mul_of_nonneg_left (hP'_bd Q hQ) (by positivity)
      _ = B_rest * Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
            (C_C * (C₃ * Real.log s) ^ s *
              ((modulusW x : ℝ) /
                ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)))) *
            (Nat.choose j r : ℝ) *
            (∑ Q ∈ S.powersetCard r,
              (r.factorial : ℝ) * ∏ p ∈ Q, (24 * (KParam x : ℝ) / (p : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ B_rest * Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
            (C_C * (C₃ * Real.log s) ^ s *
              ((modulusW x : ℝ) /
                ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)))) *
            (Nat.choose j r : ℝ) * δ ^ r :=
          mul_le_mul_of_nonneg_left hQ_bd hnn_outer
      _ = _ := by ring
  have hchoose_sum : ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * δ ^ r = (1 + δ) ^ j := by
    have h := (add_pow δ (1 : ℝ) j).symm
    rw [add_comm δ 1] at h
    simpa only [one_pow, mul_one, one_mul, mul_comm] using h
  have h1δ_pow : (1 + δ) ^ j ≤ (1 + δ) ^ ⌊A * Real.log (Real.log x)⌋₊ :=
    pow_le_pow_right₀ (by linarith) (j.le_trans hjs hs_le_floor)
  have h1δ_j_nn : 0 ≤ (1 + δ) ^ j := pow_nonneg (by linarith) j
  have hM_div : B_rest * ((modulusW x : ℝ) /
      ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar))) ≤
      (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A := by
    dsimp only [B_rest]
    have hpos : 0 < (modulusW x : ℝ) /
        ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)) := by positivity
    have hdiv_le : ((modulusW x : ℝ) /
        ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar))) /
        ((modulusW x : ℝ) /
          ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)) * gevreySieveConst) ≤
            1 := by
      rw [div_mul_eq_div_div, div_self hpos.ne', one_div]
      exact inv_le_one_of_one_le₀ one_le_gevreySieveConst
    calc _ = (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A *
            (((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar))) /
              ((modulusW x : ℝ) /
                ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)) *
                gevreySieveConst)) := by ring
      _ ≤ (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A * 1 :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = _ := mul_one _
  calc ∑ P ∈ S.powersetCard j,
          (j.factorial : ℝ) * |sieveMainTerm gevreyAutoconvBumpTilted x A kStar (∏ p ∈ P, p)|
      ≤ ∑ r ∈ Finset.range (j + 1),
          B_rest * Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
            (C_C * (C₃ * Real.log s) ^ s *
              ((modulusW x : ℝ) /
                ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)))) *
            ((Nat.choose j r : ℝ) * δ ^ r) :=
        hstep1.trans (Finset.sum_le_sum hinner_r)
    _ = (Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          (B_rest * ((modulusW x : ℝ) /
            ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)))) *
          (1 + δ) ^ j) * (C_C * (C₃ * Real.log s) ^ s) := by
        rw [← Finset.mul_sum, hchoose_sum]; ring
    _ ≤ (Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          ((1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A) *
          (1 + δ) ^ ⌊A * Real.log (Real.log x)⌋₊) * (C_C * (C₃ * Real.log s) ^ s) := by
        have hmid_mul :
            Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
              (B_rest * ((modulusW x : ℝ) /
                ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A kStar)))) *
              (1 + δ) ^ j ≤
            Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
              ((1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) * sieveMainProd x A) *
              (1 + δ) ^ ⌊A * Real.log (Real.log x)⌋₊ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_div (Real.exp_pos _).le) h1δ_pow h1δ_j_nn
            (by positivity)
        exact mul_le_mul_of_nonneg_right hmid_mul (by positivity)
    _ = (Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ (KParam x - 1) *
          (1 + δ) ^ ⌊A * Real.log (Real.log x)⌋₊) *
          (C_C * (C₃ * Real.log s) ^ s * sieveMainProd x A) := by ring
    _ ≤ 2 * (C_C * (C₃ * Real.log s) ^ s * sieveMainProd x A) :=
        mul_le_mul_of_nonneg_right hprod_two (by positivity)
    _ = 2 * C_C * (C₃ * Real.log s) ^ s * sieveMainProd x A := by ring

end Papers.arxiv_2604_15042
