module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Papers.arxiv_2611_13753.PrimeSums
public import Papers.arxiv_2611_13753.KubiliusModel
public import Papers.arxiv_2611_13753.OutputTruncation

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Truncation Estimates for Arithmetic Occupancy Counts

Formalizes Lemma `lem:trunc` from `arXiv:2611.13753v1`: first- and second-moment $L^1$/$L^2$
approximations between the full arithmetic occupancy counts $\mathcal{C}_h(n)$ and the
doubly-truncated occupancy counts $\mathcal{C}_h(n; y(x), Q(x))$ under the uniform integer
measure $\mathbb{P}_x$, under standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ArithmeticFunction.omega

namespace ProbabilityTheory
open ArithmeticFunction

private lemma truncProd_primeFactors_eq (y : ℝ) (n : ℕ) :
    (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p).primeFactors =
      n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y) := by
  let S := n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y)
  have hs : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hs p hp)).mp hqp]
  · intro hq
    exact ⟨hs q hq, dvd_prod_of_mem _ hq, (prod_pos fun p hp ↦ (hs p hp).pos).ne'⟩

private lemma occupancyIndicator_truncProd_le {K : ℕ} (y : ℝ) (h : Fin K ⊕ Unit) (q n : ℕ) :
    occupancyIndicator h q
      (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p) ≤
      occupancyIndicator h q n := by
  classical
  let nY := ∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p
  have hsub : nY.primeFactors ⊆ n.primeFactors := by
    rw [truncProd_primeFactors_eq]; exact filter_subset _ _
  have hpos_le : posClassWitnessCount q nY ≤ posClassWitnessCount q n :=
    card_le_card (filter_subset_filter _ hsub)
  have hneg_le : negClassWitnessCount q nY ≤ negClassWitnessCount q n :=
    card_le_card (filter_subset_filter _ hsub)
  cases h with
  | inl i =>
    rw [occupancyIndicator_inl, occupancyIndicator_inl]
    split_ifs with h1 h2 <;> try omega
    exact absurd (h1.trans hpos_le) h2
  | inr _ =>
    rw [occupancyIndicator_inr, occupancyIndicator_inr]
    split_ifs with h1 h2 <;> try omega
    exact absurd ⟨h1.1.trans hpos_le, h1.2.trans hneg_le⟩ h2

private lemma truncOccupancyCount_le_outputTrunc {K : ℕ} (y Q : ℝ) (h : Fin K ⊕ Unit)
    (n : ℕ) : truncOccupancyCount K y Q h n ≤ outputTruncOccupancyCount K Q h n := by
  classical
  rw [truncOccupancyCount_def, outputTruncOccupancyCount_def]
  dsimp only
  convert sum_le_sum fun q _ ↦ occupancyIndicator_truncProd_le y h q n

private lemma inputTrunc_witness_pair {K : ℕ} (y : ℝ) (h : Fin K ⊕ Unit) {q n : ℕ}
    (hq5 : 5 ≤ q)
    (hdiff : occupancyIndicator h q n ≠
      occupancyIndicator h q (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p)) :
    ∃ p ∈ n.primeFactors, ∃ t ∈ n.primeFactors,
      p ≠ t ∧ y < (p : ℝ) ∧
      (((p : ℤ) ≡ 1 [ZMOD (q : ℤ)] ∧
        (t : ℤ) ≡ (match h with | Sum.inl _ => 1 | Sum.inr () => -1) [ZMOD (q : ℤ)]) ∨
       ((p : ℤ) ≡ (match h with | Sum.inl _ => 1 | Sum.inr () => -1) [ZMOD (q : ℤ)] ∧
        (t : ℤ) ≡ 1 [ZMOD (q : ℤ)])) := by
  classical
  let nY := ∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ y), p
  have hsub : nY.primeFactors ⊆ n.primeFactors := by
    rw [truncProd_primeFactors_eq]; exact filter_subset _ _
  have hle_ind : occupancyIndicator h q nY ≤ occupancyIndicator h q n :=
    occupancyIndicator_truncProd_le y h q n
  have hdiff' : occupancyIndicator h q n ≠ occupancyIndicator h q nY := hdiff
  have hle1 : occupancyIndicator h q n ≤ 1 := occupancyIndicator_le_one h q n
  have hn1 : occupancyIndicator h q n = 1 := by omega
  have hnY0 : occupancyIndicator h q nY = 0 := by omega
  cases h with
  | inl i =>
    rw [occupancyIndicator_inl] at hn1 hnY0
    have hge : i.1 + 2 ≤ posClassWitnessCount q n := by
      split_ifs at hn1 with hi; exact hi
    have hlt : posClassWitnessCount q nY < i.1 + 2 := by
      split_ifs at hnY0 with hi; omega
    have hssub : (nY.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])) ⊂
        (n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])) := by
      rw [ssubset_iff_of_subset (filter_subset_filter _ hsub)]
      by_contra hnot; push Not at hnot
      have : posClassWitnessCount q n ≤ posClassWitnessCount q nY := card_le_card hnot
      omega
    obtain ⟨p, hpn, hpnY⟩ := exists_of_ssubset hssub
    rcases mem_filter.mp hpn with ⟨hp_pf, hp_mod⟩
    have hpy : y < (p : ℝ) := by
      by_contra hle; push Not at hle
      apply hpnY; rw [mem_filter, truncProd_primeFactors_eq, mem_filter]
      exact ⟨⟨hp_pf, hle⟩, hp_mod⟩
    have h2 : 1 < (n.primeFactors.filter (fun r ↦ r ≡ 1 [MOD q])).card := by
      change 1 < posClassWitnessCount q n; omega
    obtain ⟨t, ht_mem, htp⟩ := exists_mem_ne h2 p
    rcases mem_filter.mp ht_mem with ⟨ht_pf, ht_mod⟩
    exact ⟨p, hp_pf, t, ht_pf, htp.symm, hpy,
      Or.inl ⟨Int.natCast_modEq_iff.mpr hp_mod, Int.natCast_modEq_iff.mpr ht_mod⟩⟩
  | inr _ =>
    rw [occupancyIndicator_inr] at hn1 hnY0
    have hge : 1 ≤ posClassWitnessCount q n ∧ 1 ≤ negClassWitnessCount q n := by
      split_ifs at hn1 with hi; exact hi
    have hzero : posClassWitnessCount q nY = 0 ∨ negClassWitnessCount q nY = 0 := by
      split_ifs at hnY0 with hi
      by_contra hnot; push Not at hnot; exact hi ⟨by omega, by omega⟩
    obtain ⟨p₁, hp₁⟩ := card_pos.mp hge.1
    obtain ⟨p₂, hp₂⟩ := card_pos.mp hge.2
    rcases mem_filter.mp hp₁ with ⟨hp₁_pf, hp₁_mod⟩
    rcases mem_filter.mp hp₂ with ⟨hp₂_pf, hp₂_mod⟩
    rcases hzero with hp0 | hn0
    · have hssub : (nY.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])) ⊂
          (n.primeFactors.filter (fun p ↦ p ≡ 1 [MOD q])) := by
        rw [ssubset_iff_of_subset (filter_subset_filter _ hsub)]
        by_contra hnot; push Not at hnot
        have : posClassWitnessCount q n ≤ posClassWitnessCount q nY := card_le_card hnot
        omega
      obtain ⟨p, hpn, hpnY⟩ := exists_of_ssubset hssub
      rcases mem_filter.mp hpn with ⟨hp_pf, hp_mod⟩
      have hpy : y < (p : ℝ) := by
        by_contra hle; push Not at hle
        apply hpnY; rw [mem_filter, truncProd_primeFactors_eq, mem_filter]
        exact ⟨⟨hp_pf, hle⟩, hp_mod⟩
      have hne : p ≠ p₂ := by
        intro heq; subst heq
        have h12 : (1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] :=
          (Int.natCast_modEq_iff.mpr hp_mod).symm.trans hp₂_mod
        have hqn : q ∣ 2 := Int.natCast_dvd_natCast.mp
          (by simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp h12.symm)
        have := Nat.le_of_dvd (by decide) hqn; omega
      exact ⟨p, hp_pf, p₂, hp₂_pf, hne, hpy,
        Or.inl ⟨Int.natCast_modEq_iff.mpr hp_mod, hp₂_mod⟩⟩
    · have hssub : (nY.primeFactors.filter (fun (p : ℕ) ↦ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)])) ⊂
          (n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)])) := by
        rw [ssubset_iff_of_subset (filter_subset_filter _ hsub)]
        by_contra hnot; push Not at hnot
        have : negClassWitnessCount q n ≤ negClassWitnessCount q nY := card_le_card hnot
        omega
      obtain ⟨p, hpn, hpnY⟩ := exists_of_ssubset hssub
      rcases mem_filter.mp hpn with ⟨hp_pf, hp_mod⟩
      have hpy : y < (p : ℝ) := by
        by_contra hle; push Not at hle
        apply hpnY; rw [mem_filter, truncProd_primeFactors_eq, mem_filter]
        exact ⟨⟨hp_pf, hle⟩, hp_mod⟩
      have hne : p ≠ p₁ := by
        intro heq; subst heq
        have h12 : (1 : ℤ) ≡ -1 [ZMOD (q : ℤ)] :=
          (Int.natCast_modEq_iff.mpr hp₁_mod).symm.trans hp_mod
        have hqn : q ∣ 2 := Int.natCast_dvd_natCast.mp
          (by simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp h12.symm)
        have := Nat.le_of_dvd (by decide) hqn; omega
      exact ⟨p, hp_pf, p₁, hp₁_pf, hne, hpy,
        Or.inr ⟨hp_mod, Int.natCast_modEq_iff.mpr hp₁_mod⟩⟩

private lemma mertensSecondSum_cutoffQ_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      EulerProduct.mertensSecondSum (cutoffQ x) ≤ C * (1 + Real.iterLog 4 x) := by
  refine ⟨1 + |EulerProduct.meisselMertensConstant| + 15 / Real.log 2 + Real.log 5,
    by positivity, ?_⟩
  filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 2,
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 2,
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 0] with x hl2 hl3 hl4
  have hQ2 : 2 ≤ cutoffQ x := by
    rw [cutoffQ_def]; exact hl2.trans (le_self_pow₀ (by linarith) (by omega))
  have hm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hQ2
  have hlogQ_ge : Real.log 2 ≤ Real.log (cutoffQ x) := Real.log_le_log two_pos hQ2
  have hlogQ_eq : Real.log (cutoffQ x) = 5 * Real.iterLog 3 x := by
    rw [cutoffQ_def, Real.log_pow, Real.iterLog_three, Real.iterLog_succ]; norm_num
  have hllQ : Real.log (Real.log (cutoffQ x)) = Real.log 5 + Real.iterLog 4 x := by
    rw [hlogQ_eq, Real.log_mul (by norm_num) (by linarith), Real.iterLog_four,
      Real.iterLog_three]
  have h1 : 15 / Real.log (cutoffQ x) ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two) hlogQ_ge
  have hB : EulerProduct.meisselMertensConstant ≤ |EulerProduct.meisselMertensConstant| :=
    le_abs_self _
  have hm' : EulerProduct.mertensSecondSum (cutoffQ x) ≤
      Real.iterLog 4 x +
        (|EulerProduct.meisselMertensConstant| + 15 / Real.log 2 + Real.log 5) := by
    linarith [(abs_le.mp hm).2, hllQ, h1, hB]
  nlinarith [hl4, show 0 ≤ |EulerProduct.meisselMertensConstant| + 15 / Real.log 2 + Real.log 5 by
    positivity]

private lemma mertensSecondSum_iterLog_two_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      EulerProduct.mertensSecondSum (Real.iterLog 2 x) ≤ C * (1 + Real.iterLog 4 x) := by
  refine ⟨1 + |EulerProduct.meisselMertensConstant| + 15 / Real.log 2, by positivity, ?_⟩
  filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 2,
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 0] with x hl2 hl4
  have hm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hl2
  have hlog_ge : Real.log 2 ≤ Real.log (Real.iterLog 2 x) := Real.log_le_log two_pos hl2
  have h1 : 15 / Real.log (Real.iterLog 2 x) ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two) hlog_ge
  have hll : Real.log (Real.log (Real.iterLog 2 x)) = Real.iterLog 4 x := by
    rw [Real.iterLog_four, Real.iterLog_two]
  have hm' : EulerProduct.mertensSecondSum (Real.iterLog 2 x) ≤
      Real.iterLog 4 x + (|EulerProduct.meisselMertensConstant| + 15 / Real.log 2) := by
    linarith [(abs_le.mp hm).2, hll, h1, le_abs_self EulerProduct.meisselMertensConstant]
  nlinarith [hl4, show 0 ≤ |EulerProduct.meisselMertensConstant| + 15 / Real.log 2 by positivity]

private lemma sum_sq_indicator_split (P : Finset ℕ) (w : ℕ → ℝ) (n : ℕ)
    (hp_pr : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, if p ∣ n then w p else 0) ^ 2 =
      (∑ p ∈ P, if p ∣ n then w p ^ 2 else 0) +
        ∑ p ∈ P, ∑ t ∈ P.erase p, if p * t ∣ n then w p * w t else 0 := by
  rw [sq, sum_mul]
  have h1 : (∑ p ∈ P, (if p ∣ n then w p else 0) * ∑ t ∈ P, if t ∣ n then w t else 0) =
      ∑ p ∈ P, ((if p ∣ n then w p ^ 2 else 0) +
        ∑ t ∈ P.erase p, if p * t ∣ n then w p * w t else 0) := by
    refine sum_congr rfl fun p hp ↦ ?_
    rw [mul_sum, ← add_sum_erase P _ hp]
    congr 1
    · split_ifs <;> ring
    · refine sum_congr rfl fun t ht ↦ ?_
      have hne : p ≠ t := (ne_of_mem_erase ht).symm
      have hcop := (Nat.coprime_primes (hp_pr p hp) (hp_pr t (mem_of_mem_erase ht))).mpr hne
      by_cases hpn : p ∣ n <;> by_cases htn : t ∣ n
      · simp [hpn, htn, hcop.mul_dvd_of_dvd_of_dvd hpn htn]
      · have hpt : ¬ p * t ∣ n := fun h ↦ htn ((dvd_mul_left t p).trans h)
        simp [hpn, htn, hpt]
      · have hpt : ¬ p * t ∣ n := fun h ↦ hpn ((dvd_mul_right p t).trans h)
        simp [hpn, htn, hpt]
      · have hpt : ¬ p * t ∣ n := fun h ↦ hpn ((dvd_mul_right p t).trans h)
        simp [hpn, htn, hpt]
  rw [h1, sum_add_distrib]

private lemma exists_modEq_crt {q ℓ : ℕ} (hq : q.Prime) (hℓ : ℓ.Prime) (hne : q ≠ ℓ)
    (a b : ℤ) : ∃ c : ℤ, ∀ p : ℕ,
      ((p : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ (p : ℤ) ≡ b [ZMOD (ℓ : ℤ)]) →
        (p : ℤ) ≡ c [ZMOD ((q * ℓ : ℕ) : ℤ)] := by
  have hcop : q.Coprime ℓ := (Nat.coprime_primes hq hℓ).mpr hne
  let e := ZMod.chineseRemainder hcop
  let c₀ : ZMod (q * ℓ) := e.symm ((a : ZMod q), (b : ZMod ℓ))
  refine ⟨(c₀.val : ℤ), fun p ⟨hpa, hpb⟩ ↦ ?_⟩
  have ha' : (p : ZMod q) = (a : ZMod q) := by
    simpa [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff (p : ℤ) a q).mpr hpa
  have hb' : (p : ZMod ℓ) = (b : ZMod ℓ) := by
    simpa [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff (p : ℤ) b ℓ).mpr hpb
  have he : e (p : ZMod (q * ℓ)) = ((a : ZMod q), (b : ZMod ℓ)) := by
    ext <;> simp [e, ZMod.chineseRemainder, ha', hb']
  have hp_eq : (p : ZMod (q * ℓ)) = c₀ := by
    calc (p : ZMod (q * ℓ)) = e.symm (e (p : ZMod (q * ℓ))) := (e.symm_apply_apply _).symm
      _ = e.symm ((a : ZMod q), (b : ZMod ℓ)) := congrArg e.symm he
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using congrArg ZMod.val hp_eq |> fun hval ↦ by
    simpa using congrArg (Nat.cast : ℕ → ZMod (q * ℓ)) hval

private lemma integral_outputTrunc_sub_trunc_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (K : ℕ) (h : Fin K ⊕ Unit),
      ∫ n, ((outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
            truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ∂unifIntMeasure x ≤
        C * (1 + Real.iterLog 4 x) ^ 2 := by
  obtain ⟨C₁, hC₁, hAP⟩ := reciprocalPrimeClassSum_le_all
  obtain ⟨C₂, hC₂, htail⟩ := sum_inv_primesMod_Ioc_le_tail
  obtain ⟨C₃, hC₃, hmert⟩ := mertensSecondSum_iterLog_two_le
  let C_sm : ℝ := 16 * C₂ * C₃
  let C_lg : ℝ := 512 * C₁ * C₂ * Real.log 4
  refine ⟨C_sm + C_lg + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), htail, hmert,
    (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop (Real.exp 1),
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1,
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 0]
    with x hx3 htail_x hmert_x hl2 hl3 hl4
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hl2_pos : 0 < Real.iterLog 2 x := lt_trans (Real.exp_pos 1) hl2
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx1)
  have hdiv_fl : x / (⌊x⌋₊ : ℝ) ≤ 2 := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx1)
    rw [div_le_iff₀ hfl_pos]; linarith
  have hQ_ge1 : 1 ≤ cutoffQ x := by
    rw [cutoffQ_def]
    exact one_le_pow₀ (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hlog3x : 1 + Real.log (Real.log (3 * x)) ≤ 2 * Real.iterLog 2 x := by
    have hexpx : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have hlogx : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexpx
    have hlog3_le : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx3
    have hx_ne : x ≠ 0 := by linarith
    have hll : Real.log (Real.log (3 * x)) ≤ Real.log 2 + Real.iterLog 2 x := by
      have hl3x : Real.log (3 * x) = Real.log 3 + Real.log x := Real.log_mul (by norm_num) hx_ne
      have hle := Real.log_le_log (Real.log_pos (by linarith : 1 < 3 * x))
        (by linarith : Real.log (3 * x) ≤ 2 * Real.log x)
      rwa [Real.log_mul two_ne_zero (by linarith), ← Real.iterLog_two] at hle
    have h2l2 : 2 ≤ Real.iterLog 2 x := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith [Real.log_two_le_one]
  intro K h
  let Qset := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)
  let Qsmall := Qset.filter (fun q : ℕ ↦ (q : ℝ) ≤ Real.iterLog 2 x)
  let Qlarge := Qset.filter (fun q : ℕ ↦ Real.iterLog 2 x < (q : ℝ))
  let nY (n : ℕ) := ∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p
  let ind_diff (q n : ℕ) : ℝ :=
    (occupancyIndicator h q n : ℝ) - (occupancyIndicator h q (nY n) : ℝ)
  let a : ℤ := match h with | Sum.inl _ => 1 | Sum.inr () => -1
  have ha : a = 1 ∨ a = -1 := by cases h <;> simp [a]
  have hQ_sub : ∀ q ∈ Qset, (q : ℝ) ≤ (cutoffQ x) ^ 2 := fun q hq ↦
    ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE (mem_filter.mp hq).1)).trans
      (Nat.floor_le (by positivity))).trans (le_self_pow₀ hQ_ge1 (by omega))
  have hind_small : ∀ q ∈ Qsmall,
      (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ) ≤
        8 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqQset, _⟩
    rcases mem_filter.mp hqQset with ⟨hqP, hq5⟩
    have hqp : q.Prime := (Nat.mem_primesLE.mp hqP).2
    have hqp_pos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hq_le_Q2 := hQ_sub q hqQset
    have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n ≤
        (∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
            if p ∣ n then (1 : ℝ) else 0) +
          (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
            if p ∣ n then (1 : ℝ) else 0) := fun n hn ↦ by
      have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hx0)
      by_cases heq : occupancyIndicator h q n = occupancyIndicator h q (nY n)
      · dsimp [ind_diff]; rw [heq, sub_self]
        exact add_nonneg (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
          (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      · obtain ⟨p, hp_pf, _, _, _, hpy, hmods⟩ := inputTrunc_witness_pair (cutoffY x) h hq5 heq
        have hp_le : (p : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp hn).1
          (Nat.dvd_of_mem_primeFactors hp_pf))).trans hn_le
        have hdiff_le : ind_diff q n ≤ 1 := by
          dsimp [ind_diff]
          have h1 : (occupancyIndicator h q n : ℝ) ≤ 1 :=
            by exact_mod_cast occupancyIndicator_le_one h q n
          have h0 : (0 : ℝ) ≤ occupancyIndicator h q (nY n) := Nat.cast_nonneg _
          linarith
        refine hdiff_le.trans ?_
        let f (r : ℕ) : ℝ := if r ∣ n then 1 else 0
        rcases hmods with ⟨hp1, _⟩ | ⟨hpa, _⟩
        · have hmem : p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)) :=
            mem_filter.mpr ⟨Nat.mem_primesMod_iff.mpr
              ⟨Nat.prime_of_mem_primeFactors hp_pf, hp_le, hp1⟩, hpy⟩
          have hf1 : f p = 1 := by simp [f, Nat.dvd_of_mem_primeFactors hp_pf]
          have hsing : f p ≤ ∑ r ∈ (Nat.primesMod q 1 x).filter
              (fun r : ℕ ↦ cutoffY x < (r : ℝ)), f r :=
            single_le_sum (fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num) hmem
          have hother : 0 ≤ ∑ r ∈ (Nat.primesMod q a x).filter
              (fun r : ℕ ↦ cutoffY x < (r : ℝ)), f r :=
            sum_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
          linarith
        · have hpa' : (p : ℤ) ≡ a [ZMOD (q : ℤ)] := by cases h <;> simpa [a] using hpa
          have hmem : p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)) :=
            mem_filter.mpr ⟨Nat.mem_primesMod_iff.mpr
              ⟨Nat.prime_of_mem_primeFactors hp_pf, hp_le, hpa'⟩, hpy⟩
          have hf1 : f p = 1 := by simp [f, Nat.dvd_of_mem_primeFactors hp_pf]
          have hsing : f p ≤ ∑ r ∈ (Nat.primesMod q a x).filter
              (fun r : ℕ ↦ cutoffY x < (r : ℝ)), f r :=
            single_le_sum (fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num) hmem
          have hother : 0 ≤ ∑ r ∈ (Nat.primesMod q 1 x).filter
              (fun r : ℕ ↦ cutoffY x < (r : ℝ)), f r :=
            sum_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
          linarith
    have hsum_bd : (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) ≤
        x * ((∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
            (1 / (p : ℝ))) +
          (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
            (1 / (p : ℝ)))) := by
      have hswap (b : ℤ) : (∑ n ∈ Icc 1 ⌊x⌋₊,
          ∑ p ∈ (Nat.primesMod q b x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
            if p ∣ n then (1 : ℝ) else 0) ≤
          x * ∑ p ∈ (Nat.primesMod q b x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
            (1 / (p : ℝ)) := by
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun p hp ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, mul_one_div]
        exact Nat.card_filter_dvd_Icc_le (Nat.mem_primesMod_iff.mp (mem_filter.mp hp).1).1.one_le
          hx0
      calc (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n)
          ≤ ∑ n ∈ Icc 1 ⌊x⌋₊,
              ((∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
                  if p ∣ n then (1 : ℝ) else 0) +
                (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
                  if p ∣ n then (1 : ℝ) else 0)) := sum_le_sum hpt
        _ = _ := sum_add_distrib
        _ ≤ _ := by rw [mul_add]; exact add_le_add (hswap 1) (hswap a)
    have htot_ge : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
      have : (5 : ℝ) ≤ q := by exact_mod_cast hq5
      linarith
    have hdiv_tot : C₂ * (1 + Real.iterLog 4 x) / (q.totient : ℝ) ≤
        2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) htot_ge).trans_eq (by ring)
    have ht1 : (∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
        (1 / (p : ℝ))) ≤ 2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) :=
      (htail_x q (by omega) hq_le_Q2 1).trans hdiv_tot
    have hta : (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
        (1 / (p : ℝ))) ≤ 2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) :=
      (htail_x q (by omega) hq_le_Q2 a).trans hdiv_tot
    have hsum_nn : 0 ≤ (∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
        (1 / (p : ℝ))) +
        (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
          (1 / (p : ℝ))) :=
      add_nonneg (sum_nonneg fun _ _ ↦ by positivity) (sum_nonneg fun _ _ ↦ by positivity)
    calc (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ)
        ≤ (x * ((∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
              (1 / (p : ℝ))) +
            (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
              (1 / (p : ℝ))))) / (⌊x⌋₊ : ℝ) :=
          div_le_div_of_nonneg_right hsum_bd hfl_pos.le
      _ = (x / (⌊x⌋₊ : ℝ)) *
            ((∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
                (1 / (p : ℝ))) +
              (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
                (1 / (p : ℝ)))) := by ring
      _ ≤ 2 * (2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) +
            2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ)) :=
          mul_le_mul hdiv_fl (add_le_add ht1 hta) hsum_nn (by positivity)
      _ = 8 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) := by ring
  have hind_large : ∀ q ∈ Qlarge,
      (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ) ≤
        64 * C₁ * C₂ * (1 + Real.iterLog 4 x) * Real.iterLog 2 x / (q : ℝ) ^ 2 := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqQset, _⟩
    rcases mem_filter.mp hqQset with ⟨hqP, hq5⟩
    have hqp : q.Prime := (Nat.mem_primesLE.mp hqP).2
    have hqp_pos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hq_le_Q2 := hQ_sub q hqQset
    have htot_ge : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
      have : (5 : ℝ) ≤ q := by exact_mod_cast hq5
      linarith
    have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqp.pos
    have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n ≤
        (∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
          ∑ t ∈ Nat.primesMod q a x, if p * t ∣ n then (1 : ℝ) else 0) +
        (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
          ∑ t ∈ Nat.primesMod q 1 x, if p * t ∣ n then (1 : ℝ) else 0) := fun n hn ↦ by
      have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hx0)
      by_cases heq : occupancyIndicator h q n = occupancyIndicator h q (nY n)
      · dsimp [ind_diff]; rw [heq, sub_self]
        exact add_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
          (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      · obtain ⟨p, hp_pf, t, ht_pf, hpt_ne, hpy, hmods⟩ :=
          inputTrunc_witness_pair (cutoffY x) h hq5 heq
        have hp_le : (p : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp hn).1
          (Nat.dvd_of_mem_primeFactors hp_pf))).trans hn_le
        have ht_le : (t : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp hn).1
          (Nat.dvd_of_mem_primeFactors ht_pf))).trans hn_le
        have hdvd : p * t ∣ n :=
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp_pf)
            (Nat.prime_of_mem_primeFactors ht_pf)).mpr hpt_ne).mul_dvd_of_dvd_of_dvd
            (Nat.dvd_of_mem_primeFactors hp_pf) (Nat.dvd_of_mem_primeFactors ht_pf)
        have hdiff_le : ind_diff q n ≤ 1 := by
          dsimp [ind_diff]
          have h1 : (occupancyIndicator h q n : ℝ) ≤ 1 :=
            by exact_mod_cast occupancyIndicator_le_one h q n
          have h0 : (0 : ℝ) ≤ occupancyIndicator h q (nY n) := Nat.cast_nonneg _
          linarith
        refine hdiff_le.trans ?_
        let f (r s : ℕ) : ℝ := if r * s ∣ n then 1 else 0
        rcases hmods with ⟨hp1, hta⟩ | ⟨hpa, ht1⟩
        · have hta' : (t : ℤ) ≡ a [ZMOD (q : ℤ)] := by cases h <;> simpa [a] using hta
          have hmem_p : p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)) :=
            mem_filter.mpr ⟨Nat.mem_primesMod_iff.mpr
              ⟨Nat.prime_of_mem_primeFactors hp_pf, hp_le, hp1⟩, hpy⟩
          have hmem_t : t ∈ Nat.primesMod q a x :=
            Nat.mem_primesMod_iff.mpr ⟨Nat.prime_of_mem_primeFactors ht_pf, ht_le, hta'⟩
          have hf1 : f p t = 1 := by simp [f, hdvd]
          have hsing : (1 : ℝ) ≤ ∑ r ∈ (Nat.primesMod q 1 x).filter
              (fun r : ℕ ↦ cutoffY x < (r : ℝ)), ∑ s ∈ Nat.primesMod q a x, f r s := by
            have h1 : f p t ≤ ∑ s ∈ Nat.primesMod q a x, f p s :=
              single_le_sum (fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num) hmem_t
            have h2 : (∑ s ∈ Nat.primesMod q a x, f p s) ≤
                ∑ r ∈ (Nat.primesMod q 1 x).filter (fun r : ℕ ↦ cutoffY x < (r : ℝ)),
                  ∑ s ∈ Nat.primesMod q a x, f r s :=
              single_le_sum
                (fun _ _ ↦ sum_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num) hmem_p
            calc (1 : ℝ) = f p t := hf1.symm
              _ ≤ _ := h1.trans h2
          have hother : 0 ≤ ∑ r ∈ (Nat.primesMod q a x).filter
              (fun r : ℕ ↦ cutoffY x < (r : ℝ)), ∑ s ∈ Nat.primesMod q 1 x, f r s :=
            sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
          linarith
        · have hpa' : (p : ℤ) ≡ a [ZMOD (q : ℤ)] := by cases h <;> simpa [a] using hpa
          have hmem_p : p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)) :=
            mem_filter.mpr ⟨Nat.mem_primesMod_iff.mpr
              ⟨Nat.prime_of_mem_primeFactors hp_pf, hp_le, hpa'⟩, hpy⟩
          have hmem_t : t ∈ Nat.primesMod q 1 x :=
            Nat.mem_primesMod_iff.mpr ⟨Nat.prime_of_mem_primeFactors ht_pf, ht_le, ht1⟩
          have hf1 : f p t = 1 := by simp [f, hdvd]
          have hsing : (1 : ℝ) ≤ ∑ r ∈ (Nat.primesMod q a x).filter
              (fun r : ℕ ↦ cutoffY x < (r : ℝ)), ∑ s ∈ Nat.primesMod q 1 x, f r s := by
            have h1 : f p t ≤ ∑ s ∈ Nat.primesMod q 1 x, f p s :=
              single_le_sum (fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num) hmem_t
            have h2 : (∑ s ∈ Nat.primesMod q 1 x, f p s) ≤
                ∑ r ∈ (Nat.primesMod q a x).filter (fun r : ℕ ↦ cutoffY x < (r : ℝ)),
                  ∑ s ∈ Nat.primesMod q 1 x, f r s :=
              single_le_sum
                (fun _ _ ↦ sum_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num) hmem_p
            calc (1 : ℝ) = f p t := hf1.symm
              _ ≤ _ := h1.trans h2
          have hother : 0 ≤ ∑ r ∈ (Nat.primesMod q 1 x).filter
              (fun r : ℕ ↦ cutoffY x < (r : ℝ)), ∑ s ∈ Nat.primesMod q a x, f r s :=
            sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
          linarith
    have hswap2 (b₁ b₂ : ℤ) : (∑ n ∈ Icc 1 ⌊x⌋₊,
        ∑ p ∈ (Nat.primesMod q b₁ x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
          ∑ t ∈ Nat.primesMod q b₂ x, if p * t ∣ n then (1 : ℝ) else 0) ≤
        x * (∑ p ∈ (Nat.primesMod q b₁ x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
            (1 / (p : ℝ))) *
          reciprocalPrimeClassSum q b₂ x := by
      rw [sum_comm]
      calc (∑ p ∈ (Nat.primesMod q b₁ x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
              ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ t ∈ Nat.primesMod q b₂ x, if p * t ∣ n then (1 : ℝ) else 0)
          = ∑ p ∈ (Nat.primesMod q b₁ x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
              ∑ t ∈ Nat.primesMod q b₂ x,
                (((Icc 1 ⌊x⌋₊).filter (fun n ↦ p * t ∣ n)).card : ℝ) := by
            refine sum_congr rfl fun p _ ↦ ?_
            rw [sum_comm]; refine sum_congr rfl fun t _ ↦ ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ p ∈ (Nat.primesMod q b₁ x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
              ∑ t ∈ Nat.primesMod q b₂ x, x / ((p : ℝ) * (t : ℝ)) := by
            refine sum_le_sum fun p hp ↦ sum_le_sum fun t ht ↦ ?_
            have hp_pos := (Nat.mem_primesMod_iff.mp (mem_filter.mp hp).1).1.pos
            have ht_pos := (Nat.mem_primesMod_iff.mp ht).1.pos
            simpa [Nat.cast_mul] using
              Nat.card_filter_dvd_Icc_le (Nat.succ_le_of_lt (mul_pos hp_pos ht_pos)) hx0
        _ = x * (∑ p ∈ (Nat.primesMod q b₁ x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
              (1 / (p : ℝ))) * reciprocalPrimeClassSum q b₂ x := by
            rw [reciprocalPrimeClassSum_def, mul_assoc, sum_mul, mul_sum]
            simp_rw [mul_sum]
            refine sum_congr rfl fun p _ ↦ sum_congr rfl fun t _ ↦ by ring
    have htail1 : (∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
        (1 / (p : ℝ))) ≤ 2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) :=
      (htail_x q (by omega) hq_le_Q2 1).trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) htot_ge).trans_eq (by ring))
    have htaila : (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
        (1 / (p : ℝ))) ≤ 2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) :=
      (htail_x q (by omega) hq_le_Q2 a).trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) htot_ge).trans_eq (by ring))
    have hAP_bd (b : ℤ) (hb : b = 1 ∨ b = -1) :
        reciprocalPrimeClassSum q b x ≤ 4 * C₁ * Real.iterLog 2 x / (q : ℝ) := by
      have hnum : C₁ * (1 + Real.log (Real.log (3 * x))) ≤ 2 * C₁ * Real.iterLog 2 x := by
        nlinarith [hC₁, hlog3x]
      have h1 := ((hAP q (by omega) b hb x hx3).trans
        (div_le_div_of_nonneg_right hnum htot_pos.le)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) htot_ge)
      linarith [show 2 * C₁ * Real.iterLog 2 x / ((q : ℝ) / 2) =
        4 * C₁ * Real.iterLog 2 x / (q : ℝ) by ring]
    have hL1 := hAP_bd 1 (Or.inl rfl)
    have hLa := hAP_bd a ha
    have ht1_nn : 0 ≤ ∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
        (1 / (p : ℝ)) := sum_nonneg fun _ _ ↦ by positivity
    have hta_nn : 0 ≤ ∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
        (1 / (p : ℝ)) := sum_nonneg fun _ _ ↦ by positivity
    have hL1_nn : 0 ≤ reciprocalPrimeClassSum q 1 x := sum_nonneg fun _ _ ↦ by positivity
    have hLa_nn : 0 ≤ reciprocalPrimeClassSum q a x := sum_nonneg fun _ _ ↦ by positivity
    have hsum_all := (sum_le_sum hpt).trans_eq sum_add_distrib |>.trans
      (add_le_add (hswap2 1 a) (hswap2 a 1))
    calc (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ)
        ≤ ((x * (∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
              (1 / (p : ℝ))) * reciprocalPrimeClassSum q a x) +
            (x * (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
              (1 / (p : ℝ))) * reciprocalPrimeClassSum q 1 x)) / (⌊x⌋₊ : ℝ) :=
          div_le_div_of_nonneg_right hsum_all hfl_pos.le
      _ = (x / (⌊x⌋₊ : ℝ)) *
            ((∑ p ∈ (Nat.primesMod q 1 x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
                (1 / (p : ℝ))) * reciprocalPrimeClassSum q a x +
              (∑ p ∈ (Nat.primesMod q a x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)),
                (1 / (p : ℝ))) * reciprocalPrimeClassSum q 1 x) := by ring
      _ ≤ 2 * ((2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ)) *
              (4 * C₁ * Real.iterLog 2 x / (q : ℝ)) +
            (2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ)) *
              (4 * C₁ * Real.iterLog 2 x / (q : ℝ))) := by
          refine mul_le_mul hdiv_fl (add_le_add
            (mul_le_mul htail1 hLa hLa_nn (by positivity))
            (mul_le_mul htaila hL1 hL1_nn (by positivity)))
            (add_nonneg (mul_nonneg ht1_nn hLa_nn) (mul_nonneg hta_nn hL1_nn)) (by positivity)
      _ = 32 * C₁ * C₂ * (1 + Real.iterLog 4 x) * Real.iterLog 2 x / (q : ℝ) ^ 2 := by ring
      _ ≤ 64 * C₁ * C₂ * (1 + Real.iterLog 4 x) * Real.iterLog 2 x / (q : ℝ) ^ 2 := by
          have hnn :
              0 ≤ C₁ * C₂ * (1 + Real.iterLog 4 x) * Real.iterLog 2 x := by positivity
          exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hQsmall_sum : (∑ q ∈ Qsmall, (1 / (q : ℝ))) ≤ C₃ * (1 + Real.iterLog 4 x) := by
    have hsub : Qsmall ⊆ Nat.primesLE ⌊Real.iterLog 2 x⌋₊ := fun q hq ↦ by
      rcases mem_filter.mp hq with ⟨hqQ, hql2⟩
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith [Real.exp_pos 1])).mpr hql2,
        (Nat.mem_primesLE.mp (mem_filter.mp hqQ).1).2⟩
    have hle_m : (∑ q ∈ Qsmall, (1 / (q : ℝ))) ≤
        EulerProduct.mertensSecondSum (Real.iterLog 2 x) := by
      rw [EulerProduct.mertensSecondSum_eq]
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    exact hle_m.trans hmert_x
  have hQlarge_sum : (∑ q ∈ Qlarge, (1 / (q : ℝ) ^ 2)) ≤ 4 * Real.log 4 / Real.iterLog 2 x := by
    have htail_l2 := EulerProduct.tsum_prime_gt_one_div_sq_le hl2
    have h1 : (∑ q ∈ Qlarge, (1 / (q : ℝ) ^ 2)) ≤
        4 * Real.log 4 / (Real.iterLog 2 x * Real.log (Real.iterLog 2 x)) := by
      calc (∑ q ∈ Qlarge, (1 / (q : ℝ) ^ 2))
          = ∑ q ∈ Qlarge, if q.Prime ∧ Real.iterLog 2 x < (q : ℝ) then
              1 / (q : ℝ) ^ 2 else 0 := by
            refine sum_congr rfl fun q hq ↦ ?_
            rcases mem_filter.mp hq with ⟨hqQ, hgt⟩
            rw [ite_eq_left_iff.mpr fun hnot ↦
              False.elim (hnot ⟨(Nat.mem_primesLE.mp (mem_filter.mp hqQ).1).2, hgt⟩)]
        _ ≤ ∑' q : ℕ, if q.Prime ∧ Real.iterLog 2 x < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0 :=
            (EulerProduct.summable_prime_gt_one_div_sq (Real.iterLog 2 x)).sum_le_tsum Qlarge
              fun _ _ ↦ by split_ifs <;> positivity
        _ ≤ 4 * Real.log 4 / (Real.iterLog 2 x * Real.log (Real.iterLog 2 x)) := htail_l2
    rw [show Real.log (Real.iterLog 2 x) = Real.iterLog 3 x
      from (Real.iterLog_three x).symm] at h1
    refine h1.trans (div_le_div_of_nonneg_left (by positivity) (by linarith [Real.exp_pos 1]) ?_)
    exact le_mul_of_one_le_right (by linarith [Real.exp_pos 1]) hl3
  have hsplit_Q : (∑ q ∈ Qset, (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ)) =
      (∑ q ∈ Qsmall, (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ)) +
        (∑ q ∈ Qlarge, (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not Qset (fun q : ℕ ↦ (q : ℝ) ≤ Real.iterLog 2 x)]
    congr 1; simp only [Qlarge, not_le]
  have hsm_bd : (∑ q ∈ Qsmall, (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ)) ≤
      C_sm * (1 + Real.iterLog 4 x) ^ 2 := by
    calc (∑ q ∈ Qsmall, (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ))
        ≤ ∑ q ∈ Qsmall, 8 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) := sum_le_sum hind_small
      _ = 8 * C₂ * (1 + Real.iterLog 4 x) * ∑ q ∈ Qsmall, (1 / (q : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 8 * C₂ * (1 + Real.iterLog 4 x) * (C₃ * (1 + Real.iterLog 4 x)) := by gcongr
      _ = 8 * C₂ * C₃ * (1 + Real.iterLog 4 x) ^ 2 := by ring
      _ ≤ C_sm * (1 + Real.iterLog 4 x) ^ 2 := by
          gcongr; dsimp [C_sm]; linarith [show 0 ≤ C₂ * C₃ by positivity]
  have hlg_bd : (∑ q ∈ Qlarge, (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ)) ≤
      C_lg * (1 + Real.iterLog 4 x) ^ 2 := by
    have hl2_ne : Real.iterLog 2 x ≠ 0 := hl2_pos.ne'
    calc (∑ q ∈ Qlarge, (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ))
        ≤ ∑ q ∈ Qlarge,
            64 * C₁ * C₂ * (1 + Real.iterLog 4 x) * Real.iterLog 2 x / (q : ℝ) ^ 2 :=
          sum_le_sum hind_large
      _ = 64 * C₁ * C₂ * (1 + Real.iterLog 4 x) * Real.iterLog 2 x *
            ∑ q ∈ Qlarge, (1 / (q : ℝ) ^ 2) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 64 * C₁ * C₂ * (1 + Real.iterLog 4 x) * Real.iterLog 2 x *
            (4 * Real.log 4 / Real.iterLog 2 x) :=
          mul_le_mul_of_nonneg_left hQlarge_sum (by positivity)
      _ = 256 * C₁ * C₂ * Real.log 4 * (1 + Real.iterLog 4 x) := by
          field_simp [hl2_ne]; ring
      _ ≤ C_lg * (1 + Real.iterLog 4 x) ^ 2 := by
          have h14 : 1 + Real.iterLog 4 x ≤ (1 + Real.iterLog 4 x) ^ 2 := by nlinarith
          have hclg : 256 * C₁ * C₂ * Real.log 4 ≤ C_lg := by
            dsimp [C_lg]; linarith [show 0 ≤ C₁ * C₂ * Real.log 4 by positivity]
          nlinarith [show 0 ≤ 256 * C₁ * C₂ * Real.log 4 by positivity]
  rw [integral_unifIntMeasure hx1]
  have hrew : (∑ n ∈ Icc 1 ⌊x⌋₊,
      ((outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
        truncOccupancyCount K (cutoffY x) (cutoffQ x) h n)) / (⌊x⌋₊ : ℝ) =
      ∑ q ∈ Qset, (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ) := by
    rw [← sum_div]; congr 1; rw [Finset.sum_comm]
    refine sum_congr rfl fun n _ ↦ ?_
    dsimp only [ind_diff, nY]
    rw [outputTruncOccupancyCount_def, truncOccupancyCount_def]
    dsimp only
    rw [Nat.cast_sum, Nat.cast_sum]
    convert (sum_sub_distrib (s := Qset) (f := fun q ↦ (occupancyIndicator h q n : ℝ))
      (g := fun q ↦ (occupancyIndicator h q
        (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) : ℝ))).symm
  rw [hrew, hsplit_Q]
  calc (∑ q ∈ Qsmall, (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ)) +
        (∑ q ∈ Qlarge, (∑ n ∈ Icc 1 ⌊x⌋₊, ind_diff q n) / (⌊x⌋₊ : ℝ))
      ≤ C_sm * (1 + Real.iterLog 4 x) ^ 2 + C_lg * (1 + Real.iterLog 4 x) ^ 2 :=
        add_le_add hsm_bd hlg_bd
    _ ≤ (C_sm + C_lg + 1) * (1 + Real.iterLog 4 x) ^ 2 := by
        nlinarith [sq_nonneg (1 + Real.iterLog 4 x)]

private lemma sum_sq_J_bound (Ptail : Finset ℕ) (κ : ℕ → ℕ)
    (hP_pr : ∀ p ∈ Ptail, p.Prime) {x C_J1 C_J2 L4 : ℝ}
    (hx0 : 0 ≤ x) (hfl_pos : (0 : ℝ) < ⌊x⌋₊) (hdiv_fl : x / (⌊x⌋₊ : ℝ) ≤ 2)
    (hL4 : 1 ≤ L4) (_hCJ1 : 0 ≤ C_J1) (hCJ2 : 0 ≤ C_J2)
    (hJ1 : (∑ p ∈ Ptail, (κ p : ℝ) / (p : ℝ)) ≤ C_J1 * L4 ^ 2)
    (hJ2_diag : (∑ p ∈ Ptail, (κ p : ℝ) ^ 2 / (p : ℝ)) ≤ C_J2 * L4 ^ 3) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (∑ p ∈ Ptail, if p ∣ n then (κ p : ℝ) else 0) ^ 2) / (⌊x⌋₊ : ℝ) ≤
      (2 * C_J2 + 2 * C_J1 ^ 2) * L4 ^ 4 := by
  let J : ℕ → ℝ := fun n ↦ ∑ p ∈ Ptail, if p ∣ n then (κ p : ℝ) else 0
  have hsplit_J2 : ∀ n : ℕ, J n ^ 2 =
      (∑ p ∈ Ptail, if p ∣ n then (κ p : ℝ) ^ 2 else 0) +
        ∑ p ∈ Ptail, ∑ t ∈ Ptail.erase p,
          if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0 := fun n ↦
    sum_sq_indicator_split Ptail (fun p ↦ (κ p : ℝ)) n hP_pr
  have hdiag_sum : (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ Ptail, if p ∣ n then (κ p : ℝ) ^ 2 else 0) /
      (⌊x⌋₊ : ℝ) ≤ 2 * C_J2 * L4 ^ 3 := by
    rw [sum_comm]
    have hs : (∑ p ∈ Ptail, ∑ n ∈ Icc 1 ⌊x⌋₊, if p ∣ n then (κ p : ℝ) ^ 2 else 0) ≤
        x * ∑ p ∈ Ptail, (κ p : ℝ) ^ 2 / (p : ℝ) := by
      rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard := Nat.card_filter_dvd_Icc_le (hP_pr p hp).one_le hx0
      calc (((Icc 1 ⌊x⌋₊).filter (p ∣ ·)).card : ℝ) * (κ p : ℝ) ^ 2
          ≤ (x / (p : ℝ)) * (κ p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        _ = x * ((κ p : ℝ) ^ 2 / (p : ℝ)) := by ring
    calc (∑ p ∈ Ptail, ∑ n ∈ Icc 1 ⌊x⌋₊, if p ∣ n then (κ p : ℝ) ^ 2 else 0) / (⌊x⌋₊ : ℝ)
        ≤ (x / (⌊x⌋₊ : ℝ)) * ∑ p ∈ Ptail, (κ p : ℝ) ^ 2 / (p : ℝ) := by
          rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right hs hfl_pos.le
      _ ≤ 2 * (C_J2 * L4 ^ 3) :=
          mul_le_mul hdiv_fl hJ2_diag (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 2 * C_J2 * L4 ^ 3 := by ring
  have hoff_sum : (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ Ptail, ∑ t ∈ Ptail.erase p,
        if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0) / (⌊x⌋₊ : ℝ) ≤
      2 * C_J1 ^ 2 * L4 ^ 4 := by
    rw [sum_comm]
    have hcomm : (∑ p ∈ Ptail, ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ t ∈ Ptail.erase p,
          if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0) =
        ∑ p ∈ Ptail, ∑ t ∈ Ptail.erase p, ∑ n ∈ Icc 1 ⌊x⌋₊,
          if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0 :=
      sum_congr rfl fun _ _ ↦ sum_comm
    rw [hcomm]
    have hs : (∑ p ∈ Ptail, ∑ t ∈ Ptail.erase p, ∑ n ∈ Icc 1 ⌊x⌋₊,
          if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0) ≤
        x * (∑ p ∈ Ptail, (κ p : ℝ) / (p : ℝ)) ^ 2 := by
      calc (∑ p ∈ Ptail, ∑ t ∈ Ptail.erase p, ∑ n ∈ Icc 1 ⌊x⌋₊,
              if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0)
          ≤ ∑ p ∈ Ptail, ∑ t ∈ Ptail.erase p,
              x * (((κ p : ℝ) / (p : ℝ)) * ((κ t : ℝ) / (t : ℝ))) := by
            refine sum_le_sum fun p hp ↦ sum_le_sum fun t ht ↦ ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            have hcard := Nat.card_filter_dvd_Icc_le
              (Nat.succ_le_of_lt (mul_pos (hP_pr p hp).pos
                (hP_pr t (mem_of_mem_erase ht)).pos)) hx0
            rw [Nat.cast_mul] at hcard
            calc (((Icc 1 ⌊x⌋₊).filter (p * t ∣ ·)).card : ℝ) * ((κ p : ℝ) * (κ t : ℝ))
                ≤ (x / ((p : ℝ) * (t : ℝ))) * ((κ p : ℝ) * (κ t : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = x * (((κ p : ℝ) / (p : ℝ)) * ((κ t : ℝ) / (t : ℝ))) := by ring
        _ ≤ ∑ p ∈ Ptail, ∑ t ∈ Ptail,
              x * (((κ p : ℝ) / (p : ℝ)) * ((κ t : ℝ) / (t : ℝ))) :=
            sum_le_sum fun p _ ↦ sum_le_sum_of_subset_of_nonneg (erase_subset p Ptail)
              fun _ _ _ ↦ by positivity
        _ = x * (∑ p ∈ Ptail, (κ p : ℝ) / (p : ℝ)) ^ 2 := by
            rw [sq, sum_mul, mul_sum]; simp_rw [mul_sum]
    calc (∑ p ∈ Ptail, ∑ t ∈ Ptail.erase p, ∑ n ∈ Icc 1 ⌊x⌋₊,
            if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0) / (⌊x⌋₊ : ℝ)
        ≤ (x / (⌊x⌋₊ : ℝ)) * (∑ p ∈ Ptail, (κ p : ℝ) / (p : ℝ)) ^ 2 := by
          rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right hs hfl_pos.le
      _ ≤ 2 * (C_J1 * L4 ^ 2) ^ 2 :=
          mul_le_mul hdiv_fl (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hJ1 2)
            (sq_nonneg _) (by positivity)
      _ = 2 * C_J1 ^ 2 * L4 ^ 4 := by ring
  have hsum_rew : (∑ n ∈ Icc 1 ⌊x⌋₊, J n ^ 2) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ Ptail, if p ∣ n then (κ p : ℝ) ^ 2 else 0) +
        ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ Ptail, ∑ t ∈ Ptail.erase p,
          if p * t ∣ n then (κ p : ℝ) * (κ t : ℝ) else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ hsplit_J2 n
  change (∑ n ∈ Icc 1 ⌊x⌋₊, J n ^ 2) / (⌊x⌋₊ : ℝ) ≤ _
  rw [hsum_rew, add_div]
  have h14 : L4 ^ 3 ≤ L4 ^ 4 := by
    have : 0 ≤ L4 ^ 3 := by positivity
    nlinarith
  nlinarith [hdiag_sum, hoff_sum]

private lemma integral_sq_outputTrunc_sub_trunc_le :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (K : ℕ) (h : Fin K ⊕ Unit),
      ∫ n, ((outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
            truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ^ 2 ∂unifIntMeasure x ≤
        C * (1 + Real.iterLog 4 x) ^ 4 := by
  obtain ⟨C₂, hC₂, htail⟩ := sum_inv_primesMod_Ioc_le_tail
  obtain ⟨Cm, hCm, hmertQ⟩ := mertensSecondSum_cutoffQ_le
  let C_J1 : ℝ := 4 * C₂ * Cm
  let C_J2 : ℝ := 4 * C₂ * Cm + 16 * C₂ * Cm ^ 2
  let C : ℝ := 2 * C_J2 + 2 * C_J1 ^ 2 + 1
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), htail, hmertQ,
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 1,
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 0]
    with x hx1 htail_x hmertQ_x hl2 hl4
  have hx0 : 0 ≤ x := by linarith
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx1)
  have hdiv_fl : x / (⌊x⌋₊ : ℝ) ≤ 2 := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx1)
    rw [div_le_iff₀ hfl_pos]; linarith
  have hQ_ge1 : 1 ≤ cutoffQ x := by
    rw [cutoffQ_def]; exact one_le_pow₀ hl2
  let Qset := (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)
  let Ptail := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ))
  let κ (p : ℕ) : ℕ := (Qset.filter (fun q ↦ q ∣ p - 1 ∨ q ∣ p + 1)).card
  let J (n : ℕ) : ℝ := ∑ p ∈ Ptail, if p ∣ n then (κ p : ℝ) else 0
  have hQset_inv : (∑ q ∈ Qset, (1 / (q : ℝ))) ≤ Cm * (1 + Real.iterLog 4 x) := by
    rw [EulerProduct.mertensSecondSum_eq (cutoffQ x)] at hmertQ_x
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans
      hmertQ_x
  have hQ_sub : ∀ q ∈ Qset, (q : ℝ) ≤ (cutoffQ x) ^ 2 := fun q hq ↦
    ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE (mem_filter.mp hq).1)).trans
      (Nat.floor_le (by positivity))).trans (le_self_pow₀ hQ_ge1 (by omega))
  have hsum_tail_pm (d : ℕ) (hd5 : 5 ≤ d) (hdQ2 : (d : ℝ) ≤ (cutoffQ x) ^ 2)
      (htot : (d : ℝ) / 4 ≤ (d.totient : ℝ)) (b : ℤ) :
      (∑ p ∈ Ptail, if (p : ℤ) ≡ b [ZMOD (d : ℤ)] then (1 / (p : ℝ)) else 0) ≤
        4 * C₂ * (1 + Real.iterLog 4 x) / (d : ℝ) := by
    have hflt : Ptail.filter (fun p : ℕ ↦ (p : ℤ) ≡ b [ZMOD (d : ℤ)]) =
        (Nat.primesMod d b x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)) := by
      ext p; simp only [Ptail, mem_filter, Nat.mem_primesLE, Nat.mem_primesMod_iff,
        Nat.le_floor_iff hx0]
      tauto
    rw [← sum_filter, hflt]
    exact (htail_x d (by omega) hdQ2 b).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) htot).trans_eq (by ring))
  have hκ1 : ∀ q ∈ Qset,
      (∑ p ∈ Ptail, if q ∣ p - 1 ∨ q ∣ p + 1 then (1 / (p : ℝ)) else 0) ≤
        4 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqP, hq5⟩
    have hqp := (Nat.mem_primesLE.mp hqP).2
    have htot : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
      have : (5 : ℝ) ≤ q := by exact_mod_cast hq5
      linarith
    have hle : ∀ p ∈ Ptail, (if q ∣ p - 1 ∨ q ∣ p + 1 then (1 / (p : ℝ)) else 0) ≤
        (if (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] then (1 / (p : ℝ)) else 0) +
          (if (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] then (1 / (p : ℝ)) else 0) := fun p hp ↦ by
      have hp_pr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hnn : 0 ≤ 1 / (p : ℝ) := by positivity
      by_cases h1 : q ∣ p - 1 ∨ q ∣ p + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        have h23 : (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] ∨ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] := by
          rcases h1 with hd | hd
          · exact Or.inl
              (Int.natCast_modEq_iff.mpr ((Nat.modEq_iff_dvd' hp_pr.one_le).mpr hd).symm)
          · have hdz : (q : ℤ) ∣ (p : ℤ) - (-1 : ℤ) := by
              simpa [sub_neg_eq_add] using (Int.natCast_dvd_natCast.mpr hd)
            exact Or.inr (Int.modEq_iff_dvd.mpr hdz).symm
        rcases h23 with h2 | h3
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          exact le_add_of_le_of_nonneg le_rfl (by split_ifs <;> positivity)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
          exact le_add_of_nonneg_of_le (by split_ifs <;> positivity) le_rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    have hb (b : ℤ) :
        (∑ p ∈ Ptail, if (p : ℤ) ≡ b [ZMOD (q : ℤ)] then (1 / (p : ℝ)) else 0) ≤
          2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) := by
      have hflt : Ptail.filter (fun p : ℕ ↦ (p : ℤ) ≡ b [ZMOD (q : ℤ)]) =
          (Nat.primesMod q b x).filter (fun p : ℕ ↦ cutoffY x < (p : ℝ)) := by
        ext p; simp only [Ptail, mem_filter, Nat.mem_primesLE, Nat.mem_primesMod_iff,
          Nat.le_floor_iff hx0]
        tauto
      rw [← sum_filter, hflt]
      exact (htail_x q (by omega) (hQ_sub q hq) b).trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) htot).trans_eq (by ring))
    calc (∑ p ∈ Ptail, if q ∣ p - 1 ∨ q ∣ p + 1 then (1 / (p : ℝ)) else 0)
        ≤ ∑ p ∈ Ptail, ((if (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] then (1 / (p : ℝ)) else 0) +
            (if (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] then (1 / (p : ℝ)) else 0)) := sum_le_sum hle
      _ = _ := sum_add_distrib
      _ ≤ 2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) +
            2 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) := add_le_add (hb 1) (hb (-1))
      _ = 4 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) := by ring
  have hJ1 : (∑ p ∈ Ptail, (κ p : ℝ) / (p : ℝ)) ≤ C_J1 * (1 + Real.iterLog 4 x) ^ 2 := by
    have hswap : (∑ p ∈ Ptail, (κ p : ℝ) / (p : ℝ)) =
        ∑ q ∈ Qset, ∑ p ∈ Ptail, if q ∣ p - 1 ∨ q ∣ p + 1 then (1 / (p : ℝ)) else 0 := by
      have hterm : ∀ p ∈ Ptail, (κ p : ℝ) / (p : ℝ) =
          ∑ q ∈ Qset, if q ∣ p - 1 ∨ q ∣ p + 1 then (1 / (p : ℝ)) else 0 := fun p _ ↦ by
        simp only [κ, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          sum_div, one_div]
        refine sum_congr rfl fun q _ ↦ by split_ifs <;> simp
      rw [sum_congr rfl hterm, sum_comm]
    rw [hswap]
    calc (∑ q ∈ Qset, ∑ p ∈ Ptail, if q ∣ p - 1 ∨ q ∣ p + 1 then (1 / (p : ℝ)) else 0)
        ≤ ∑ q ∈ Qset, 4 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) := sum_le_sum hκ1
      _ = 4 * C₂ * (1 + Real.iterLog 4 x) * ∑ q ∈ Qset, (1 / (q : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 4 * C₂ * (1 + Real.iterLog 4 x) * (Cm * (1 + Real.iterLog 4 x)) := by gcongr
      _ = C_J1 * (1 + Real.iterLog 4 x) ^ 2 := by dsimp [C_J1]; ring
  have hJ2_diag : (∑ p ∈ Ptail, (κ p : ℝ) ^ 2 / (p : ℝ)) ≤
      C_J2 * (1 + Real.iterLog 4 x) ^ 3 := by
    have hexp : ∀ p ∈ Ptail, (κ p : ℝ) ^ 2 / (p : ℝ) =
        ∑ q ∈ Qset, ∑ ℓ ∈ Qset,
          if (q ∣ p - 1 ∨ q ∣ p + 1) ∧ (ℓ ∣ p - 1 ∨ ℓ ∣ p + 1) then
            (1 / (p : ℝ)) else 0 := fun p _ ↦ by
      simp only [κ, sq, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        sum_mul, mul_sum, sum_div, one_div]
      refine sum_congr rfl fun q _ ↦ sum_congr rfl fun ℓ _ ↦ by
        split_ifs with h1 h2 h3 <;> simp_all
    rw [sum_congr rfl hexp, sum_comm]
    have hcomm : (∑ q ∈ Qset, ∑ p ∈ Ptail, ∑ ℓ ∈ Qset,
        if (q ∣ p - 1 ∨ q ∣ p + 1) ∧ (ℓ ∣ p - 1 ∨ ℓ ∣ p + 1) then (1 / (p : ℝ)) else 0) =
        ∑ q ∈ Qset, ∑ ℓ ∈ Qset, ∑ p ∈ Ptail,
          if (q ∣ p - 1 ∨ q ∣ p + 1) ∧ (ℓ ∣ p - 1 ∨ ℓ ∣ p + 1) then (1 / (p : ℝ)) else 0 :=
      sum_congr rfl fun _ _ ↦ sum_comm
    rw [hcomm]
    have hdiag_split : ∀ q ∈ Qset,
        (∑ ℓ ∈ Qset, ∑ p ∈ Ptail,
          if (q ∣ p - 1 ∨ q ∣ p + 1) ∧ (ℓ ∣ p - 1 ∨ ℓ ∣ p + 1) then (1 / (p : ℝ)) else 0) ≤
          (∑ p ∈ Ptail, if q ∣ p - 1 ∨ q ∣ p + 1 then (1 / (p : ℝ)) else 0) +
            ∑ ℓ ∈ Qset.erase q, 16 * C₂ * (1 + Real.iterLog 4 x) / ((q : ℝ) * (ℓ : ℝ)) := by
      intro q hq
      rw [← add_sum_erase Qset _ hq]
      refine add_le_add (sum_le_sum fun p _ ↦ by simp only [and_self]; exact le_rfl)
        (sum_le_sum fun ℓ hℓ ↦ ?_)
      have hne : q ≠ ℓ := (ne_of_mem_erase hℓ).symm
      have hℓQ := mem_of_mem_erase hℓ
      have hqp := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
      have hℓp := (Nat.mem_primesLE.mp (mem_filter.mp hℓQ).1).2
      have hq5 := (mem_filter.mp hq).2
      have hℓ5 := (mem_filter.mp hℓQ).2
      obtain ⟨c11, hc11⟩ := exists_modEq_crt hqp hℓp hne 1 1
      obtain ⟨c1m, hc1m⟩ := exists_modEq_crt hqp hℓp hne 1 (-1)
      obtain ⟨cm1, hcm1⟩ := exists_modEq_crt hqp hℓp hne (-1) 1
      obtain ⟨cmm, hcmm⟩ := exists_modEq_crt hqp hℓp hne (-1) (-1)
      have hqℓ_le : ((q * ℓ : ℕ) : ℝ) ≤ (cutoffQ x) ^ 2 := by
        push_cast; rw [sq]; exact mul_le_mul ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE
          (mem_filter.mp hq).1)).trans (Nat.floor_le (by positivity)))
          ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE (mem_filter.mp hℓQ).1)).trans
            (Nat.floor_le (by positivity))) (Nat.cast_nonneg _) (by positivity)
      have htot_qℓ : ((q * ℓ : ℕ) : ℝ) / 4 ≤ ((q * ℓ).totient : ℝ) := by
        rw [Nat.totient_mul ((Nat.coprime_primes hqp hℓp).mpr hne),
          Nat.totient_prime hqp, Nat.totient_prime hℓp]
        push_cast [hqp.one_le, hℓp.one_le]
        have : (5 : ℝ) ≤ q := by exact_mod_cast hq5
        have : (5 : ℝ) ≤ ℓ := by exact_mod_cast hℓ5
        nlinarith
      have hpt_le : ∀ p ∈ Ptail,
          (if (q ∣ p - 1 ∨ q ∣ p + 1) ∧ (ℓ ∣ p - 1 ∨ ℓ ∣ p + 1) then (1 / (p : ℝ)) else 0) ≤
            (if (p : ℤ) ≡ c11 [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) +
            (if (p : ℤ) ≡ c1m [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) +
            (if (p : ℤ) ≡ cm1 [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) +
            (if (p : ℤ) ≡ cmm [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) :=
        fun p hp ↦ by
          have hp_pr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
          have hpos_mod : ∀ {r : ℕ}, r ∣ p - 1 → (p : ℤ) ≡ 1 [ZMOD (r : ℤ)] := fun {r} hd ↦
            Int.natCast_modEq_iff.mpr ((Nat.modEq_iff_dvd' hp_pr.one_le).mpr hd).symm
          have hneg_mod : ∀ {r : ℕ}, r ∣ p + 1 → (p : ℤ) ≡ -1 [ZMOD (r : ℤ)] := fun {r} hd ↦ by
            have hdz : (r : ℤ) ∣ (p : ℤ) - (-1 : ℤ) := by
              simpa [sub_neg_eq_add] using (Int.natCast_dvd_natCast.mpr hd)
            exact (Int.modEq_iff_dvd.mpr hdz).symm
          by_cases hcond : (q ∣ p - 1 ∨ q ∣ p + 1) ∧ (ℓ ∣ p - 1 ∨ ℓ ∣ p + 1)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
            rcases hcond with ⟨hqd | hqd, hℓd | hℓd⟩
            · have hc := hc11 p ⟨hpos_mod hqd, hpos_mod hℓd⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
              linarith [show (0 : ℝ) ≤ (if (p : ℤ) ≡ c1m [ZMOD ((q * ℓ : ℕ) : ℤ)]
                then 1 / (p : ℝ) else 0) + (if (p : ℤ) ≡ cm1 [ZMOD ((q * ℓ : ℕ) : ℤ)] then
                1 / (p : ℝ) else 0) + (if (p : ℤ) ≡ cmm [ZMOD ((q * ℓ : ℕ) : ℤ)] then
                1 / (p : ℝ) else 0) by positivity]
            · have hc := hc1m p ⟨hpos_mod hqd, hneg_mod hℓd⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
              linarith [show (0 : ℝ) ≤ (if (p : ℤ) ≡ c11 [ZMOD ((q * ℓ : ℕ) : ℤ)]
                then 1 / (p : ℝ) else 0) + (if (p : ℤ) ≡ cm1 [ZMOD ((q * ℓ : ℕ) : ℤ)] then
                1 / (p : ℝ) else 0) + (if (p : ℤ) ≡ cmm [ZMOD ((q * ℓ : ℕ) : ℤ)] then
                1 / (p : ℝ) else 0) by positivity]
            · have hc := hcm1 p ⟨hneg_mod hqd, hpos_mod hℓd⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
              linarith [show (0 : ℝ) ≤ (if (p : ℤ) ≡ c11 [ZMOD ((q * ℓ : ℕ) : ℤ)]
                then 1 / (p : ℝ) else 0) + (if (p : ℤ) ≡ c1m [ZMOD ((q * ℓ : ℕ) : ℤ)] then
                1 / (p : ℝ) else 0) + (if (p : ℤ) ≡ cmm [ZMOD ((q * ℓ : ℕ) : ℤ)] then
                1 / (p : ℝ) else 0) by positivity]
            · have hc := hcmm p ⟨hneg_mod hqd, hneg_mod hℓd⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
              linarith [show (0 : ℝ) ≤ (if (p : ℤ) ≡ c11 [ZMOD ((q * ℓ : ℕ) : ℤ)]
                then 1 / (p : ℝ) else 0) + (if (p : ℤ) ≡ c1m [ZMOD ((q * ℓ : ℕ) : ℤ)] then
                1 / (p : ℝ) else 0) + (if (p : ℤ) ≡ cm1 [ZMOD ((q * ℓ : ℕ) : ℤ)] then
                1 / (p : ℝ) else 0) by positivity]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]; positivity
      have hc_bd (c : ℤ) :
          (∑ p ∈ Ptail, if (p : ℤ) ≡ c [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) ≤
            4 * C₂ * (1 + Real.iterLog 4 x) / ((q : ℝ) * (ℓ : ℝ)) := by
        simpa [Nat.cast_mul] using hsum_tail_pm (q * ℓ) (by nlinarith) hqℓ_le htot_qℓ c
      calc (∑ p ∈ Ptail, if (q ∣ p - 1 ∨ q ∣ p + 1) ∧ (ℓ ∣ p - 1 ∨ ℓ ∣ p + 1) then
              (1 / (p : ℝ)) else 0)
          ≤ ∑ p ∈ Ptail,
              ((if (p : ℤ) ≡ c11 [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) +
              (if (p : ℤ) ≡ c1m [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) +
              (if (p : ℤ) ≡ cm1 [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) +
              (if (p : ℤ) ≡ cmm [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0)) :=
            sum_le_sum hpt_le
        _ = (∑ p ∈ Ptail, if (p : ℤ) ≡ c11 [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) +
            (∑ p ∈ Ptail, if (p : ℤ) ≡ c1m [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) +
            (∑ p ∈ Ptail, if (p : ℤ) ≡ cm1 [ZMOD ((q * ℓ : ℕ) : ℤ)] then (1 / (p : ℝ)) else 0) +
            (∑ p ∈ Ptail, if (p : ℤ) ≡ cmm [ZMOD ((q * ℓ : ℕ) : ℤ)] then
              (1 / (p : ℝ)) else 0) :=
            by simp only [sum_add_distrib]
        _ ≤ 4 * (4 * C₂ * (1 + Real.iterLog 4 x) / ((q : ℝ) * (ℓ : ℝ))) := by
            linarith [hc_bd c11, hc_bd c1m, hc_bd cm1, hc_bd cmm]
        _ = 16 * C₂ * (1 + Real.iterLog 4 x) / ((q : ℝ) * (ℓ : ℝ)) := by ring
    calc (∑ q ∈ Qset, ∑ ℓ ∈ Qset, ∑ p ∈ Ptail,
            if (q ∣ p - 1 ∨ q ∣ p + 1) ∧ (ℓ ∣ p - 1 ∨ ℓ ∣ p + 1) then (1 / (p : ℝ)) else 0)
        ≤ ∑ q ∈ Qset,
            ((∑ p ∈ Ptail, if q ∣ p - 1 ∨ q ∣ p + 1 then (1 / (p : ℝ)) else 0) +
              ∑ ℓ ∈ Qset.erase q, 16 * C₂ * (1 + Real.iterLog 4 x) / ((q : ℝ) * (ℓ : ℝ))) :=
          sum_le_sum hdiag_split
      _ ≤ ∑ q ∈ Qset, (4 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ) +
            ∑ ℓ ∈ Qset, 16 * C₂ * (1 + Real.iterLog 4 x) / ((q : ℝ) * (ℓ : ℝ))) := by
          refine sum_le_sum fun q hq ↦ add_le_add (hκ1 q hq)
            (sum_le_sum_of_subset_of_nonneg (erase_subset q Qset) fun _ _ _ ↦ by positivity)
      _ = (∑ q ∈ Qset, 4 * C₂ * (1 + Real.iterLog 4 x) / (q : ℝ)) +
            (∑ q ∈ Qset, ∑ ℓ ∈ Qset,
              16 * C₂ * (1 + Real.iterLog 4 x) / ((q : ℝ) * (ℓ : ℝ))) := sum_add_distrib
      _ = 4 * C₂ * (1 + Real.iterLog 4 x) * (∑ q ∈ Qset, (1 / (q : ℝ))) +
            16 * C₂ * (1 + Real.iterLog 4 x) * (∑ q ∈ Qset, (1 / (q : ℝ))) ^ 2 := by
          congr 1
          · rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
          · rw [sq, sum_mul, mul_sum]; simp_rw [mul_sum]
            refine sum_congr rfl fun q _ ↦ sum_congr rfl fun ℓ _ ↦ by ring
      _ ≤ 4 * C₂ * (1 + Real.iterLog 4 x) * (Cm * (1 + Real.iterLog 4 x)) +
            16 * C₂ * (1 + Real.iterLog 4 x) * (Cm * (1 + Real.iterLog 4 x)) ^ 2 := by gcongr
      _ ≤ (4 * C₂ * Cm) * (1 + Real.iterLog 4 x) ^ 3 +
            (16 * C₂ * Cm ^ 2) * (1 + Real.iterLog 4 x) ^ 3 := by
          have h14 : (1 + Real.iterLog 4 x) ^ 2 ≤ (1 + Real.iterLog 4 x) ^ 3 := by
            nlinarith [sq_nonneg (1 + Real.iterLog 4 x)]
          have hc : 0 ≤ 4 * C₂ * Cm := by positivity
          nlinarith [show 16 * C₂ * (1 + Real.iterLog 4 x) * (Cm * (1 + Real.iterLog 4 x)) ^ 2 =
            16 * C₂ * Cm ^ 2 * (1 + Real.iterLog 4 x) ^ 3 by ring]
      _ = C_J2 * (1 + Real.iterLog 4 x) ^ 3 := by dsimp [C_J2]; ring
  intro K h
  have hdiff_le_J : ∀ n ∈ Icc 1 ⌊x⌋₊,
      ((outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
        truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ≤ J n := fun n hn ↦ by
    have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hx0)
    have hrew : (outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
        truncOccupancyCount K (cutoffY x) (cutoffQ x) h n =
        ∑ q ∈ Qset, ((occupancyIndicator h q n : ℝ) -
          (occupancyIndicator h q
            (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) : ℝ)) := by
      rw [outputTruncOccupancyCount_def, truncOccupancyCount_def]
      dsimp only
      rw [Nat.cast_sum, Nat.cast_sum]
      convert (sum_sub_distrib (s := Qset) (f := fun q ↦ (occupancyIndicator h q n : ℝ))
        (g := fun q ↦ (occupancyIndicator h q
          (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) : ℝ))).symm
    have hq_le : ∀ q ∈ Qset,
        ((occupancyIndicator h q n : ℝ) -
          (occupancyIndicator h q
            (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) : ℝ)) ≤
          ∑ p ∈ Ptail, if p ∣ n ∧ (q ∣ p - 1 ∨ q ∣ p + 1) then (1 : ℝ) else 0 := fun q hq ↦ by
      have hq5 := (mem_filter.mp hq).2
      by_cases heq : occupancyIndicator h q n = occupancyIndicator h q
          (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p)
      · rw [heq, sub_self]; exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      · obtain ⟨p, hp_pf, _, _, _, hpy, hmods⟩ := inputTrunc_witness_pair (cutoffY x) h hq5 heq
        have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp_pf
        have hp_le : (p : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp hn).1
          hp_dvd)).trans hn_le
        have hp_mem : p ∈ Ptail :=
          mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx0).mpr hp_le, hp_pr⟩, hpy⟩
        have hq_div : q ∣ p - 1 ∨ q ∣ p + 1 := by
          have hp_pos_mod : (p : ℤ) ≡ 1 [ZMOD (q : ℤ)] → q ∣ p - 1 := fun hm ↦
            (Nat.modEq_iff_dvd' hp_pr.one_le).mp (Int.natCast_modEq_iff.mp hm).symm
          have hp_neg_mod : (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] → q ∣ p + 1 := fun hm ↦ by
            have hdz : (q : ℤ) ∣ (p : ℤ) + 1 := by
              simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp hm.symm
            exact Int.natCast_dvd_natCast.mp hdz
          cases h with
          | inl _ =>
            rcases hmods with ⟨hm, _⟩ | ⟨hm, _⟩ <;> exact Or.inl (hp_pos_mod hm)
          | inr _ =>
            rcases hmods with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact Or.inl (hp_pos_mod hm)
            · exact Or.inr (hp_neg_mod hm)
        have h1 : ((occupancyIndicator h q n : ℝ) -
            (occupancyIndicator h q
              (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) : ℝ)) ≤ 1 := by
          have := occupancyIndicator_le_one h q n
          have : (0 : ℝ) ≤ occupancyIndicator h q
            (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) :=
            Nat.cast_nonneg _
          linarith [show (occupancyIndicator h q n : ℝ) ≤ 1 by exact_mod_cast ‹_›]
        let f (r : ℕ) : ℝ := if r ∣ n ∧ (q ∣ r - 1 ∨ q ∣ r + 1) then 1 else 0
        have hf1 : f p = 1 := by simp [f, hp_dvd, hq_div]
        have hsing : f p ≤ ∑ r ∈ Ptail, f r :=
          single_le_sum (fun _ _ ↦ by dsimp [f]; split_ifs <;> norm_num) hp_mem
        calc ((occupancyIndicator h q n : ℝ) -
              (occupancyIndicator h q
                (∏ p ∈ n.primeFactors.filter (fun (p : ℕ) ↦ (p : ℝ) ≤ cutoffY x), p) : ℝ))
            ≤ 1 := h1
          _ = f p := hf1.symm
          _ ≤ ∑ r ∈ Ptail, f r := hsing
    rw [hrew]
    calc (∑ q ∈ Qset, _)
        ≤ ∑ q ∈ Qset, ∑ p ∈ Ptail, if p ∣ n ∧ (q ∣ p - 1 ∨ q ∣ p + 1) then (1 : ℝ) else 0 :=
          sum_le_sum hq_le
      _ = ∑ p ∈ Ptail, ∑ q ∈ Qset, if p ∣ n ∧ (q ∣ p - 1 ∨ q ∣ p + 1) then (1 : ℝ) else 0 :=
          sum_comm
      _ = J n := by
          refine sum_congr rfl fun p _ ↦ ?_
          by_cases hdvd : p ∣ n
          · simp only [hdvd, true_and, ite_true, κ, card_filter, Nat.cast_sum, Nat.cast_ite,
              Nat.cast_one, Nat.cast_zero]
          · simp [hdvd]
  have hP_pr : ∀ p ∈ Ptail, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hJ_sq : (∑ n ∈ Icc 1 ⌊x⌋₊, J n ^ 2) / (⌊x⌋₊ : ℝ) ≤
      (2 * C_J2 + 2 * C_J1 ^ 2) * (1 + Real.iterLog 4 x) ^ 4 :=
    sum_sq_J_bound Ptail κ hP_pr hx0 hfl_pos hdiv_fl (by linarith) (by positivity)
      (by positivity) hJ1 hJ2_diag
  rw [integral_unifIntMeasure hx1]
  have hpt_sq : ∀ n ∈ Icc 1 ⌊x⌋₊,
      ((outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
        truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ^ 2 ≤ J n ^ 2 := fun n hn ↦ by
    have hle : truncOccupancyCount K (cutoffY x) (cutoffQ x) h n ≤
        outputTruncOccupancyCount K (cutoffQ x) h n :=
      truncOccupancyCount_le_outputTrunc (cutoffY x) (cutoffQ x) h n
    have hnn : 0 ≤ (outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
        truncOccupancyCount K (cutoffY x) (cutoffQ x) h n := sub_nonneg.mpr (Nat.cast_le.mpr hle)
    exact pow_le_pow_left₀ hnn (hdiff_le_J n hn) 2
  calc (∑ n ∈ Icc 1 ⌊x⌋₊,
          ((outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
            truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ^ 2) / (⌊x⌋₊ : ℝ)
      ≤ (∑ n ∈ Icc 1 ⌊x⌋₊, J n ^ 2) / (⌊x⌋₊ : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hpt_sq) hfl_pos.le
    _ ≤ (2 * C_J2 + 2 * C_J1 ^ 2) * (1 + Real.iterLog 4 x) ^ 4 := hJ_sq
    _ ≤ C * (1 + Real.iterLog 4 x) ^ 4 := by
        gcongr; dsimp [C]; linarith

/-! ### Main truncation theorems (`lem:trunc`) -/

/-- First-moment truncation bound (`lem:trunc`):
`𝔼_x |C_h(n) - C_h(n; y(x), Q(x))| ≤ C * (1 + log_4 x)^2`. -/
theorem integral_abs_occupancyCount_sub_trunc_le (K : ℕ) (_hK : 1 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (h : Fin K ⊕ Unit),
      ∫ n, |(occupancyCount K h n : ℝ) -
            truncOccupancyCount K (cutoffY x) (cutoffQ x) h n| ∂unifIntMeasure x ≤
        C * (1 + Real.iterLog 4 x) ^ 2 := by
  obtain ⟨C₁, hC₁, hout⟩ := integral_occupancyCount_sub_outputTrunc_le
  obtain ⟨C₂, hC₂, hin⟩ := integral_outputTrunc_sub_trunc_le
  refine ⟨C₁ + C₂ + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hout, hin,
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 1,
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1,
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 0]
    with x hx1 hout_x hin_x hl2 hl3 hl4
  intro h
  have h1 : ∀ n : ℕ,
      |(occupancyCount K h n : ℝ) - truncOccupancyCount K (cutoffY x) (cutoffQ x) h n| =
        ((occupancyCount K h n : ℝ) - outputTruncOccupancyCount K (cutoffQ x) h n) +
          ((outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
            truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) := fun n ↦ by
    have hle1 : outputTruncOccupancyCount K (cutoffQ x) h n ≤ occupancyCount K h n :=
      outputTruncOccupancyCount_le_occupancyCount (cutoffQ x) h n
    have hle2 : truncOccupancyCount K (cutoffY x) (cutoffQ x) h n ≤
        outputTruncOccupancyCount K (cutoffQ x) h n :=
      truncOccupancyCount_le_outputTrunc (cutoffY x) (cutoffQ x) h n
    have hnn : (0 : ℝ) ≤ (occupancyCount K h n : ℝ) -
        truncOccupancyCount K (cutoffY x) (cutoffQ x) h n := by
      have : truncOccupancyCount K (cutoffY x) (cutoffQ x) h n ≤ occupancyCount K h n :=
        hle2.trans hle1
      exact sub_nonneg.mpr (by exact_mod_cast this)
    rw [abs_of_nonneg hnn]; ring
  simp_rw [h1]
  rw [integral_add (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _)]
  have hden : 1 ≤ (Real.iterLog 2 x) ^ 3 * Real.iterLog 3 x :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl2) hl3
  have hout_bd : C₁ / ((Real.iterLog 2 x) ^ 3 * Real.iterLog 3 x) ≤
      C₁ * (1 + Real.iterLog 4 x) ^ 2 := by
    calc C₁ / ((Real.iterLog 2 x) ^ 3 * Real.iterLog 3 x)
        ≤ C₁ := div_le_self hC₁.le hden
      _ ≤ C₁ * (1 + Real.iterLog 4 x) ^ 2 := by
          have : 1 ≤ (1 + Real.iterLog 4 x) ^ 2 := by nlinarith
          nlinarith
  have hsum := add_le_add ((hout_x K h).trans hout_bd) (hin_x K h)
  linarith [show 0 ≤ (1 + Real.iterLog 4 x) ^ 2 by positivity]

/-- Second-moment truncation bound (`lem:trunc`):
`𝔼_x (C_h(n) - C_h(n; y(x), Q(x)))^2 ≤ C * ((1 + log_4 x)^4 + (log_2 x / log_3 x)^(2/3))`. -/
theorem integral_sq_occupancyCount_sub_trunc_le (K : ℕ) (_hK : 1 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (h : Fin K ⊕ Unit),
      ∫ n, ((occupancyCount K h n : ℝ) -
            truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ^ 2 ∂unifIntMeasure x ≤
        C * ((1 + Real.iterLog 4 x) ^ 4 +
          (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C₁, hC₁, hout⟩ := integral_sq_occupancyCount_sub_outputTrunc_le
  obtain ⟨C₂, hC₂, hin⟩ := integral_sq_outputTrunc_sub_trunc_le
  refine ⟨2 * max C₁ C₂ + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hout, hin,
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1,
    (Real.tendsto_iterLog_atTop 4).eventually_ge_atTop 0]
    with x hx1 hout_x hin_x hl2 hl3 hl4
  intro h
  have hpt : ∀ n : ℕ,
      ((occupancyCount K h n : ℝ) - truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ^ 2 ≤
        2 * ((occupancyCount K h n : ℝ) - outputTruncOccupancyCount K (cutoffQ x) h n) ^ 2 +
          2 * ((outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
            truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ^ 2 := fun n ↦ by
    set a : ℝ := (occupancyCount K h n : ℝ) - outputTruncOccupancyCount K (cutoffQ x) h n
    set b : ℝ := (outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
      truncOccupancyCount K (cutoffY x) (cutoffQ x) h n
    have hab : (occupancyCount K h n : ℝ) -
        truncOccupancyCount K (cutoffY x) (cutoffQ x) h n = a + b := by dsimp [a, b]; ring
    rw [hab]; nlinarith [sq_nonneg (a - b)]
  have hint_le : ∫ n, ((occupancyCount K h n : ℝ) -
        truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ^ 2 ∂unifIntMeasure x ≤
      2 * ∫ n, ((occupancyCount K h n : ℝ) -
          outputTruncOccupancyCount K (cutoffQ x) h n) ^ 2 ∂unifIntMeasure x +
        2 * ∫ n, ((outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
          truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ^ 2 ∂unifIntMeasure x := by
    have h1 := integral_mono (integrable_unifIntMeasure x _) (integrable_unifIntMeasure x _) hpt
    rw [integral_add ((integrable_unifIntMeasure x _).const_mul 2)
      ((integrable_unifIntMeasure x _).const_mul 2), integral_const_mul, integral_const_mul] at h1
    exact h1
  have h1 : 2 * ∫ n, ((occupancyCount K h n : ℝ) -
        outputTruncOccupancyCount K (cutoffQ x) h n) ^ 2 ∂unifIntMeasure x ≤
      2 * max C₁ C₂ * (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ) := by
    have hle := hout_x K h
    have hC : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hrp : 0 ≤ (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg (div_nonneg hl2 (by linarith)) _
    nlinarith
  have h2 : 2 * ∫ n, ((outputTruncOccupancyCount K (cutoffQ x) h n : ℝ) -
        truncOccupancyCount K (cutoffY x) (cutoffQ x) h n) ^ 2 ∂unifIntMeasure x ≤
      2 * max C₁ C₂ * (1 + Real.iterLog 4 x) ^ 4 := by
    have hle := hin_x K h
    have hC : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have h4 : 0 ≤ (1 + Real.iterLog 4 x) ^ 4 := by positivity
    nlinarith
  have hnn : 0 ≤ (1 + Real.iterLog 4 x) ^ 4 +
      (Real.iterLog 2 x / Real.iterLog 3 x) ^ (2 / 3 : ℝ) :=
    add_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg hl2 (by linarith)) _)
  nlinarith [hint_le, h1, h2]

end ProbabilityTheory

end
