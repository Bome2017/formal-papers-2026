module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Hui Yan, Ya-Ting Xu, "A necessary
   condition for a Romanoff type theorem", arXiv:2610.28237, https://arxiv.org/abs/2610.28237.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RomanoffSumset.Basic
public import Papers.arxiv_2610_28237.PrimeSquareBounds

import PaperLib.NumberTheory.RomanoffSumset.DaiPanTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Necessary Conditions for the Dai–Pan Romanoff Prime-Square Theorem

Proves the main results of Xiao-Hui Yan and Ya-Ting Xu (*A necessary condition for a Romanoff type
theorem*, `arXiv:2610.28237`):

* `Nat.primeSquareSumset_hasAsymptoticDensity_zero`: for any strictly increasing sequence of
  positive integers $\{a_k\}_{k \ge 1}$ with $a_k \mid a_{k+1}$ for all $k \ge 1$ and
  $\sup_{k \ge 1} \sum_{d \mid a_k} 1 / d = \infty$, the sumset
  $\mathcal{S}(A) = \{p^2 + q^2 + a_k + a_l : p, q \text{ prime},\; k, l \ge 1\}$ has
  asymptotic density zero (proved under standard Lean axioms).
* `Nat.pos_lowerAsymptoticDensity_primeSquareSumset_iff`: combining the density-zero theorem,
  the counting bound for $\limsup_{k \to \infty} (\log a_k) / k < \infty$, and the Dai–Pan
  theorem `Nat.daiPan_pos_lowerAsymptoticDensity_primeSquareSumset`, $\underline{d}(\mathcal{S}(A))
  > 0$ holds if and only if both $\limsup_{k \to \infty} (\log a_k) / k < \infty$ and
  $\sup_{k \ge 1} \sum_{d \mid a_k} 1 / d < \infty$.
* Intended-domain verification checks:
  `Nat.witness_divSeq_hasAsymptoticDensity_zero`,
  `Nat.pos_lowerAsymptoticDensity_two_pow_iff_holds`, and
  `Nat.not_pos_lowerAsymptoticDensity_two_pow_sq`.

## Main declarations

- `Nat.primeSquareSumset_hasAsymptoticDensity_zero`.
- `Nat.pos_lowerAsymptoticDensity_primeSquareSumset_iff`.
- `Nat.witness_divSeq_hasAsymptoticDensity_zero`,
  `Nat.pos_lowerAsymptoticDensity_two_pow_iff_holds`,
  `Nat.not_pos_lowerAsymptoticDensity_two_pow_sq`.

## Source correspondence

- `romanoff_necessity_final_noAI.tex`:
  - `\label{thm:zero}`: `Nat.primeSquareSumset_hasAsymptoticDensity_zero`.
  - `\label{cor:criterion}`: `Nat.pos_lowerAsymptoticDensity_primeSquareSumset_iff`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

/-! ### 1. Structural Helpers on Divisibility Sequences and Prime-Square Cutoffs -/

private lemma divSeq_dvd_of_le {a : ℕ → ℕ} {K : ℕ} (hK : 1 ≤ K)
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1)) :
    ∀ k : ℕ, K ≤ k → a K ∣ a k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact dvd_rfl
  | succ m hm ih => exact dvd_trans ih (hdvd m (le_trans hK hm))

private lemma divSeq_le_of_le {a : ℕ → ℕ} {j : ℕ} (hj : 1 ≤ j)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1)) :
    ∀ k : ℕ, j ≤ k → a j ≤ a k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (hmono m (le_trans hj hm)).le

private lemma prod_dvd_of_prime_dvd {s : Finset ℕ} {n : ℕ}
    (hs : ∀ q ∈ s, q.Prime ∧ q ∣ n) : (∏ q ∈ s, q) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q t hqt ih =>
    rw [Finset.prod_insert hqt]
    have hq_pr : q.Prime := (hs q (Finset.mem_insert_self q t)).1
    have hq_dvd : q ∣ n := (hs q (Finset.mem_insert_self q t)).2
    have ht_dvd : (∏ r ∈ t, r) ∣ n := ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
    have hcop : q.Coprime (∏ r ∈ t, r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hr_pr : r.Prime := (hs r (Finset.mem_insert_of_mem hr)).1
      exact hq_pr.coprime_iff_not_dvd.mpr fun hd ↦
        hqt ((Nat.prime_dvd_prime_iff_eq hq_pr hr_pr).mp hd ▸ hr)
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd ht_dvd

private lemma exists_sieve_finset_of_unbounded {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k) (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    (hdiv : sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) = ⊤)
    {M : ℝ} (hM : 1 ≤ M) :
    ∃ (F : Finset ℕ) (K : ℕ),
      1 ≤ K ∧ F.Nonempty ∧ (∀ q ∈ F, q.Prime ∧ Odd q) ∧
        M < sieveRecipSum F ∧ ∀ k : ℕ, K ≤ k → sieveModulus F ∣ a k := by
  obtain ⟨K, hK1, hK_gt⟩ :=
    (sSup_divisorRecipSum_eq_top_iff a).mp hdiv (Real.exp (2 * (M + 1)))
  have hlog_gt : 2 * (M + 1) < Real.log (divisorRecipSum (a K)) := by
    calc 2 * (M + 1) = Real.log (Real.exp (2 * (M + 1))) := (Real.log_exp _).symm
      _ < Real.log (divisorRecipSum (a K)) := Real.log_lt_log (Real.exp_pos _) hK_gt
  have hlog_le : Real.log (divisorRecipSum (a K)) ≤
      2 * ∑ q ∈ (a K).primeFactors, (q : ℝ)⁻¹ :=
    Nat.log_divisorRecipSum_le_two_mul_sum_inv_primeFactors (hpos K hK1)
  have hsum_gt : M + 1 < ∑ q ∈ (a K).primeFactors, (q : ℝ)⁻¹ := by linarith
  let F : Finset ℕ := (a K).primeFactors.erase 2
  have hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hq2, hqpf⟩
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    exact ⟨hq_pr, Nat.odd_iff.mpr (hq_pr.eq_two_or_odd.resolve_left hq2)⟩
  have hsum_le : ∑ q ∈ (a K).primeFactors, (q : ℝ)⁻¹ ≤ sieveRecipSum F + (2 : ℝ)⁻¹ := by
    by_cases h2 : 2 ∈ (a K).primeFactors
    · have heq : insert 2 F = (a K).primeFactors := Finset.insert_erase h2
      rw [← heq, Finset.sum_insert (Finset.notMem_erase 2 _), sieveRecipSum_def]
      linarith
    · have hsub : (a K).primeFactors ⊆ F := fun q hq ↦
        Finset.mem_erase.mpr ⟨fun hq2 ↦ h2 (hq2 ▸ hq), hq⟩
      have hle : ∑ q ∈ (a K).primeFactors, (q : ℝ)⁻¹ ≤ sieveRecipSum F := by
        rw [sieveRecipSum_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num]
  have hH_gt : M < sieveRecipSum F := by linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have hH_gt1 : 1 < sieveRecipSum F := lt_of_le_of_lt hM hH_gt
  have hF_ne : F.Nonempty := by
    by_contra! hne
    rw [hne, sieveRecipSum_empty] at hH_gt1
    linarith
  have hdvd_aK : sieveModulus F ∣ a K := by
    rw [sieveModulus_def]
    refine prod_dvd_of_prime_dvd fun q hq ↦ ?_
    have hqpf : q ∈ (a K).primeFactors := Finset.mem_of_mem_erase hq
    exact ⟨Nat.prime_of_mem_primeFactors hqpf, Nat.dvd_of_mem_primeFactors hqpf⟩
  exact ⟨F, K, hK1, hF_ne, hF_pr, hH_gt, fun k hk ↦
    dvd_trans hdvd_aK (divSeq_dvd_of_le hK1 hdvd k hk)⟩

private lemma mem_primesLE_and_divSeq_of_sum_le {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    {X : ℝ} (hX : 1 ≤ X) {n p q k l : ℕ}
    (hn : n ≤ ⌊X⌋₊) (hp : p.Prime) (hq : q.Prime) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (heq : n = p ^ 2 + q ^ 2 + a k + a l) :
    p ∈ Nat.primesLE ⌊Real.sqrt X⌋₊ ∧
    q ∈ Nat.primesLE ⌊Real.sqrt X⌋₊ ∧
    k ∈ (Finset.Icc 1 (⌊Real.log X / Real.log 2⌋₊ + 1)).filter (fun i ↦ (a i : ℝ) ≤ X) ∧
    l ∈ (Finset.Icc 1 (⌊Real.log X / Real.log 2⌋₊ + 1)).filter (fun i ↦ (a i : ℝ) ≤ X) := by
  have hX_nn : 0 ≤ X := by linarith
  have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_nn
  have hp2 : p ^ 2 ≤ ⌊X⌋₊ := (by omega : p ^ 2 ≤ n).trans hn
  have hq2 : q ^ 2 ≤ ⌊X⌋₊ := (by omega : q ^ 2 ≤ n).trans hn
  have hak_le_nat : a k ≤ ⌊X⌋₊ := (by omega : a k ≤ n).trans hn
  have hal_le_nat : a l ≤ ⌊X⌋₊ := (by omega : a l ≤ n).trans hn
  have hp_le : p ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor <| Real.le_sqrt_of_sq_le <|
    (by exact_mod_cast hp2 : (p : ℝ) ^ 2 ≤ (⌊X⌋₊ : ℝ)).trans hfl_le
  have hq_le : q ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor <| Real.le_sqrt_of_sq_le <|
    (by exact_mod_cast hq2 : (q : ℝ) ^ 2 ≤ (⌊X⌋₊ : ℝ)).trans hfl_le
  have hak_le : (a k : ℝ) ≤ X := (Nat.cast_le.mpr hak_le_nat).trans hfl_le
  have hal_le : (a l : ℝ) ≤ X := (Nat.cast_le.mpr hal_le_nat).trans hfl_le
  have hfilt := (Nat.card_filter_pos_divSeq_le hpos hmono hdvd hX).2
  exact ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp⟩, Nat.mem_primesLE.mpr ⟨hq_le, hq⟩,
    hfilt k hk hak_le, hfilt l hl hal_le⟩

/-! ### 2. Asymptotic-Density-Zero Theorem -/

private lemma prefix_sumset_div_tendsto_zero {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1)) (K : ℕ) :
    ∃ gpre : ℝ → ℝ, Filter.Tendsto gpre Filter.atTop (nhds 0) ∧
      ∀ X : ℝ, 16 ≤ X →
        ∀ S_pre : Finset ℕ,
          (∀ n ∈ S_pre, ∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ k ∧ 1 ≤ l ∧
            (k < K ∨ l < K) ∧ n ≤ ⌊X⌋₊ ∧ n = p ^ 2 + q ^ 2 + a k + a l) →
          (S_pre.card : ℝ) / X ≤ gpre X := by
  classical
  let gpre : ℝ → ℝ := fun X ↦
    512 * ((K - 1 : ℕ) : ℝ) * (1 + Real.log X / Real.log 2) / (Real.log X) ^ 2
  have hinv_log : Filter.Tendsto (fun X : ℝ ↦ (Real.log X)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlim : Filter.Tendsto gpre Filter.atTop (nhds 0) := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hrewrite :
        Filter.Tendsto
          (fun X : ℝ ↦ 512 * ((K - 1 : ℕ) : ℝ) *
            ((Real.log X)⁻¹ ^ 2 + (Real.log 2)⁻¹ * (Real.log X)⁻¹))
          Filter.atTop (nhds 0) := by
      have h0 : 512 * ((K - 1 : ℕ) : ℝ) * ((0 : ℝ) ^ 2 + (Real.log 2)⁻¹ * 0) = 0 := by ring
      rw [← h0]
      exact tendsto_const_nhds.mul
        ((hinv_log.pow 2).add (tendsto_const_nhds.mul hinv_log))
    refine hrewrite.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with X hX
    have hlogX_ne : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp [gpre]
    field_simp [hlogX_ne, hlog2_ne]
  refine ⟨gpre, hlim, fun X hX S_pre hS ↦ ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  let P : Finset ℕ := Nat.primesLE ⌊Real.sqrt X⌋₊
  let I_a : Finset ℕ :=
    (Finset.Icc 1 (⌊Real.log X / Real.log 2⌋₊ + 1)).filter (fun i ↦ (a i : ℝ) ≤ X)
  let K_pre : Finset ℕ := Finset.Icc 1 (K - 1)
  let img : (ℕ × ℕ) × (ℕ × ℕ) → ℕ :=
    fun pqkl ↦ pqkl.1.1 ^ 2 + pqkl.1.2 ^ 2 + a pqkl.2.1 + a pqkl.2.2
  let T : Finset ℕ :=
    (((P ×ˢ P) ×ˢ (K_pre ×ˢ I_a)) ∪ ((P ×ˢ P) ×ˢ (I_a ×ˢ K_pre))).image img
  have hsub : S_pre ⊆ T := by
    intro n hn
    rcases hS n hn with ⟨p, q, k, l, hp, hq, hk, hl, hlt, hn_le, heq⟩
    obtain ⟨hpP, hqP, hkI, hlI⟩ :=
      mem_primesLE_and_divSeq_of_sum_le hpos hmono hdvd hX1 hn_le hp hq hk hl heq
    refine Finset.mem_image.mpr ⟨((p, q), (k, l)), ?_, heq.symm⟩
    rcases hlt with hkK | hlK
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hpP, hqP⟩,
         Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk, Nat.le_sub_one_of_lt hkK⟩, hlI⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hpP, hqP⟩,
         Finset.mem_product.mpr ⟨hkI, Finset.mem_Icc.mpr ⟨hl, Nat.le_sub_one_of_lt hlK⟩⟩⟩)
  have hnat : S_pre.card ≤ 2 * (K - 1) * I_a.card * P.card ^ 2 := by
    calc S_pre.card ≤ T.card := Finset.card_le_card hsub
      _ ≤ (((P ×ˢ P) ×ˢ (K_pre ×ˢ I_a)) ∪ ((P ×ˢ P) ×ˢ (I_a ×ˢ K_pre))).card :=
          Finset.card_image_le
      _ ≤ ((P ×ˢ P) ×ˢ (K_pre ×ˢ I_a)).card + ((P ×ˢ P) ×ˢ (I_a ×ˢ K_pre)).card :=
          Finset.card_union_le _ _
      _ = 2 * (K - 1) * I_a.card * P.card ^ 2 := by
          simp only [Finset.card_product, K_pre, Nat.card_Icc, Nat.add_sub_cancel]
          ring
  have hIa_le : (I_a.card : ℝ) ≤ 1 + Real.log X / Real.log 2 :=
    (Nat.card_filter_pos_divSeq_le hpos hmono hdvd hX1).1
  have hP_card : (P.card : ℝ) ^ 2 = (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 := by
    dsimp [P]; rw [Nat.primesLE_card_eq_primeCounting]
  have hpi_sq : (P.card : ℝ) ^ 2 ≤ 256 * X / (Real.log X) ^ 2 :=
    hP_card ▸ Nat.primeCounting_floor_sqrt_sq_le hX
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1log_nn : 0 ≤ 1 + Real.log X / Real.log 2 := by
    have : 0 ≤ Real.log X := Real.log_nonneg hX1
    positivity
  have hcast : (S_pre.card : ℝ) ≤
      2 * ((K - 1 : ℕ) : ℝ) * (1 + Real.log X / Real.log 2) *
        (256 * X / (Real.log X) ^ 2) := by
    have h0 : (S_pre.card : ℝ) ≤ 2 * ((K - 1 : ℕ) : ℝ) * (I_a.card : ℝ) * (P.card : ℝ) ^ 2 := by
      exact_mod_cast hnat
    refine h0.trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left hIa_le (by positivity)) hpi_sq (by positivity)
      (by positivity)
  calc (S_pre.card : ℝ) / X
      ≤ (2 * ((K - 1 : ℕ) : ℝ) * (1 + Real.log X / Real.log 2) *
          (256 * X / (Real.log X) ^ 2)) / X := div_le_div_of_nonneg_right hcast hX_pos.le
    _ = gpre X := by dsimp [gpre]; field_simp [hX_pos.ne']; ring

private lemma case2_sumset_div_tendsto_le {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    (F : Finset ℕ) (hF_ne : F.Nonempty) (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q)
    (K : ℕ) (hQ_tail : ∀ k : ℕ, K ≤ k → sieveModulus F ∣ a k) :
    ∃ g2 : ℝ → ℝ,
      Filter.Tendsto g2 Filter.atTop
        (nhds (2560 / (Real.log 2) ^ 2 / sieveRecipSum F)) ∧
      ∀ᶠ X : ℝ in Filter.atTop,
        ∀ S₂ : Finset ℕ,
          (∀ n ∈ S₂, ∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧ K ≤ k ∧ K ≤ l ∧
            1 ≤ k ∧ 1 ≤ l ∧ sieveDeviation F n < sieveRecipSum F / 2 ∧
            n ≤ ⌊X⌋₊ ∧ n = p ^ 2 + q ^ 2 + a k + a l) →
          (S₂.card : ℝ) / X ≤ g2 X := by
  classical
  let Q : ℕ := sieveModulus F
  let H : ℝ := sieveRecipSum F
  obtain ⟨err, herr, hpair_ev⟩ := Nat.sieve_prime_pair_count_bound F hF_ne hF_pr
  let g2 : ℝ → ℝ := fun X ↦
    (10 / H + err X) * (256 * ((Real.log X)⁻¹ + (Real.log 2)⁻¹) ^ 2)
  have hinv_log : Filter.Tendsto (fun X : ℝ ↦ (Real.log X)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlim : Filter.Tendsto g2 Filter.atTop
      (nhds (2560 / (Real.log 2) ^ 2 / H)) := by
    have hval : (10 / H + 0) * (256 * (0 + (Real.log 2)⁻¹) ^ 2) =
        2560 / (Real.log 2) ^ 2 / H := by ring
    rw [← hval]
    exact ((tendsto_const_nhds (x := 10 / H)).add herr).mul
      (tendsto_const_nhds.mul ((hinv_log.add tendsto_const_nhds).pow 2))
  refine ⟨g2, hlim, ?_⟩
  filter_upwards [hpair_ev, Filter.eventually_ge_atTop (16 : ℝ)] with X hpair hX S₂ hS₂
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  let P : Finset ℕ := Nat.primesLE ⌊Real.sqrt X⌋₊
  let I_a : Finset ℕ :=
    (Finset.Icc 1 (⌊Real.log X / Real.log 2⌋₊ + 1)).filter (fun i ↦ (a i : ℝ) ≤ X)
  let Bad : Finset (ℕ × ℕ) :=
    (P ×ˢ P).filter (fun pq ↦ sieveDeviation F (pq.1 ^ 2 + pq.2 ^ 2) < H / 2)
  let img : (ℕ × ℕ) × (ℕ × ℕ) → ℕ :=
    fun pqkl ↦ pqkl.1.1 ^ 2 + pqkl.1.2 ^ 2 + a pqkl.2.1 + a pqkl.2.2
  have hsub : S₂ ⊆ (Bad ×ˢ (I_a ×ˢ I_a)).image img := by
    intro n hn
    rcases hS₂ n hn with ⟨p, q, k, l, hp, hq, hkK, hlK, hk, hl, hT, hn_le, heq⟩
    obtain ⟨hpP, hqP, hkI, hlI⟩ :=
      mem_primesLE_and_divSeq_of_sum_le hpos hmono hdvd hX1 hn_le hp hq hk hl heq
    have hmod_n : n ≡ p ^ 2 + q ^ 2 [MOD Q] := by
      rcases hQ_tail k hkK with ⟨c1, hc1⟩
      rcases hQ_tail l hlK with ⟨c2, hc2⟩
      rw [heq, Nat.ModEq,
        show p ^ 2 + q ^ 2 + a k + a l = (p ^ 2 + q ^ 2) + Q * (c1 + c2) by rw [hc1, hc2]; ring,
        Nat.add_mul_mod_self_left]
    have hT_pq : sieveDeviation F (p ^ 2 + q ^ 2) < H / 2 := by
      rwa [sieveDeviation_eq_of_modEq F hmod_n] at hT
    exact Finset.mem_image.mpr ⟨((p, q), (k, l)), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpP, hqP⟩, hT_pq⟩,
       Finset.mem_product.mpr ⟨hkI, hlI⟩⟩, heq.symm⟩
  have hnat : S₂.card ≤ Bad.card * I_a.card ^ 2 := by
    calc S₂.card ≤ ((Bad ×ˢ (I_a ×ˢ I_a)).image img).card := Finset.card_le_card hsub
      _ ≤ (Bad ×ˢ (I_a ×ˢ I_a)).card := Finset.card_image_le
      _ = Bad.card * I_a.card ^ 2 := by simp [Finset.card_product, pow_two]
  have hIa_le : (I_a.card : ℝ) ≤ 1 + Real.log X / Real.log 2 :=
    (Nat.card_filter_pos_divSeq_le hpos hmono hdvd hX1).1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have h1log_nn : 0 ≤ 1 + Real.log X / Real.log 2 := by positivity
  have hIa_sq : (I_a.card : ℝ) ^ 2 ≤ (1 + Real.log X / Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hIa_le 2
  have hBad_nn : (0 : ℝ) ≤ Bad.card := Nat.cast_nonneg _
  have hcast : (S₂.card : ℝ) ≤ (Bad.card : ℝ) * (I_a.card : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hstep1 : (S₂.card : ℝ) ≤
      (10 / H + err X) * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 *
        (1 + Real.log X / Real.log 2) ^ 2 := by
    refine hcast.trans (mul_le_mul hpair hIa_sq (by positivity) ?_)
    exact hBad_nn.trans hpair
  have hfac_nonneg : 0 ≤ 10 / H + err X := by
    have hsqrt2 : 2 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
    have hpi_pos : (0 : ℝ) < Nat.primeCounting ⌊Real.sqrt X⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨2, Nat.mem_primesLE.mpr ⟨Nat.le_floor hsqrt2, Nat.prime_two⟩⟩)
    exact nonneg_of_mul_nonneg_left (hBad_nn.trans hpair) (sq_pos_of_pos hpi_pos)
  have hstep2 : (S₂.card : ℝ) ≤
      (10 / H + err X) * (256 * X / (Real.log X) ^ 2) *
        (1 + Real.log X / Real.log 2) ^ 2 := by
    refine hstep1.trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.primeCounting_floor_sqrt_sq_le hX) hfac_nonneg)
      (by positivity)
  have hid : ((10 / H + err X) * (256 * X / (Real.log X) ^ 2) *
      (1 + Real.log X / Real.log 2) ^ 2) / X = g2 X := by
    dsimp [g2]
    field_simp [hX_pos.ne', hlogX_pos.ne', hlog2_pos.ne']
  exact (div_le_div_of_nonneg_right hstep2 hX_pos.le).trans_eq hid

private lemma upperNaturalDensity_primeSquareSumset_le_of_pos {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    (hdiv : sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    Dynamics.upperNaturalDensity (primeSquareSumset a) ≤ ε := by
  classical
  let L0 : ℝ := 4 + 2560 / (Real.log 2) ^ 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0_pos : 0 < L0 := by dsimp [L0]; positivity
  let M : ℝ := max (L0 / ε) 1
  obtain ⟨F, K, hK1, hF_ne, hF_pr, hH_gt, hQ_tail⟩ :=
    exists_sieve_finset_of_unbounded hpos hdvd hdiv (le_max_right (L0 / ε) 1)
  let H : ℝ := sieveRecipSum F
  have hH_pos : 0 < H := sieveRecipSum_pos hF_ne fun q hq ↦ (hF_pr q hq).1.pos
  obtain ⟨C, hC_pos, hord_ev⟩ := Nat.sieve_ordinary_count_bound F hF_ne hF_pr
  obtain ⟨gpre, hgpre, hpre_all⟩ := prefix_sumset_div_tendsto_zero hpos hmono hdvd K
  obtain ⟨g2, hg2, h2_ev⟩ := case2_sumset_div_tendsto_le hpos hmono hdvd F hF_ne hF_pr K hQ_tail
  let g1 : ℝ → ℝ := fun X ↦ 4 / H + C / X
  have hg1 : Filter.Tendsto g1 Filter.atTop (nhds (4 / H)) := by
    have h0 : 4 / H + 0 = 4 / H := add_zero _
    rw [← h0]
    exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  let g : ℝ → ℝ := fun X ↦ gpre X + g1 X + g2 X
  have hg : Filter.Tendsto g Filter.atTop (nhds (0 + 4 / H + 2560 / (Real.log 2) ^ 2 / H)) :=
    (hgpre.add hg1).add hg2
  have hev : (fun X : ℝ ↦ (Dynamics.prefixCardIcc (primeSquareSumset a) ⌊X⌋₊ : ℝ) / X) ≤ᶠ[atTop]
      g := by
    filter_upwards [hord_ev, h2_ev, Filter.eventually_ge_atTop (16 : ℝ)]
      with X hord h2 hX
    have hX_pos : 0 < X := by linarith
    let All : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ primeSquareSumset a)
    let S_pre : Finset ℕ := All.filter fun n ↦
      ∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ k ∧ 1 ≤ l ∧ (k < K ∨ l < K) ∧
        n = p ^ 2 + q ^ 2 + a k + a l
    let S₁ : Finset ℕ :=
      (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ H / 2 ≤ sieveDeviation F n)
    let S₂ : Finset ℕ := All.filter fun n ↦
      sieveDeviation F n < H / 2 ∧
        ∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧ K ≤ k ∧ K ≤ l ∧ 1 ≤ k ∧ 1 ≤ l ∧
          n = p ^ 2 + q ^ 2 + a k + a l
    have hsub : All ⊆ S_pre ∪ S₁ ∪ S₂ := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hmem⟩
      by_cases hT : H / 2 ≤ sieveDeviation F n
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, hT⟩))
      · have hTlt : sieveDeviation F n < H / 2 := lt_of_not_ge hT
        rcases mem_primeSquareSumset.mp hmem with ⟨p, q, k, l, hp, hq, hk, hl, heq⟩
        by_cases hkl : k < K ∨ l < K
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hn, ⟨p, q, k, l, hp, hq, hk, hl, hkl, heq⟩⟩))
        · push Not at hkl
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hn, hTlt, ⟨p, q, k, l, hp, hq, hkl.1, hkl.2, hk, hl, heq⟩⟩)
    have hcard_le : All.card ≤ S_pre.card + S₁.card + S₂.card :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hb_pre : (S_pre.card : ℝ) / X ≤ gpre X := by
      refine hpre_all X hX S_pre fun n hn ↦ ?_
      rcases Finset.mem_filter.mp hn with ⟨hnA, p, q, k, l, hp, hq, hk, hl, hlt, heq⟩
      exact ⟨p, q, k, l, hp, hq, hk, hl, hlt,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hnA).1).2, heq⟩
    have hb_1 : (S₁.card : ℝ) / X ≤ g1 X := by
      have hdiv_le := div_le_div_of_nonneg_right hord hX_pos.le
      refine hdiv_le.trans_eq ?_
      dsimp [g1, H]; field_simp [hX_pos.ne']
    have hb_2 : (S₂.card : ℝ) / X ≤ g2 X := by
      refine h2 S₂ fun n hn ↦ ?_
      rcases Finset.mem_filter.mp hn with ⟨hnA, hTlt, p, q, k, l, hp, hq, hkK, hlK, hk, hl, heq⟩
      exact ⟨p, q, k, l, hp, hq, hkK, hlK, hk, hl, hTlt,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hnA).1).2, heq⟩
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    have hdiv_all : ((All.card : ℝ) / X) ≤
        (S_pre.card : ℝ) / X + (S₁.card : ℝ) / X + (S₂.card : ℝ) / X := by
      have hcast : (All.card : ℝ) ≤ (S_pre.card : ℝ) + (S₁.card : ℝ) + (S₂.card : ℝ) := by
        exact_mod_cast hcard_le
      calc (All.card : ℝ) / X
          ≤ ((S_pre.card : ℝ) + (S₁.card : ℝ) + (S₂.card : ℝ)) / X :=
              div_le_div_of_nonneg_right hcast hX_pos.le
        _ = (S_pre.card : ℝ) / X + (S₁.card : ℝ) / X + (S₂.card : ℝ) / X := by ring
    exact hdiv_all.trans (_root_.add_le_add (_root_.add_le_add hb_pre hb_1) hb_2)
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun X : ℝ ↦ (Dynamics.prefixCardIcc (primeSquareSumset a) ⌊X⌋₊ : ℝ) / X) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := (0 : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hlimsup_le :
      Filter.limsup
        (fun X : ℝ ↦ (Dynamics.prefixCardIcc (primeSquareSumset a) ⌊X⌋₊ : ℝ) / X)
        Filter.atTop ≤ L0 / H := by
    have hls := Filter.limsup_le_limsup hev hcob hg.isBoundedUnder_le
    have hlim_eq : (0 : ℝ) + 4 / H + 2560 / (Real.log 2) ^ 2 / H = L0 / H := by
      dsimp [L0]; ring
    rwa [hg.limsup_eq, hlim_eq] at hls
  have hLH_le : L0 / H ≤ ε := by
    have hM_le : L0 / ε ≤ H := (le_max_left (L0 / ε) 1).trans hH_gt.le
    calc L0 / H ≤ L0 / (L0 / ε) :=
          div_le_div_of_nonneg_left hL0_pos.le (_root_.div_pos hL0_pos hε) hM_le
      _ = ε := by field_simp [hL0_pos.ne']
  rw [Dynamics.upperNaturalDensity_eq_limsup_prefixCardIcc_div]
  exact hlimsup_le.trans hLH_le

/-- **Asymptotic-Density-Zero Theorem**: if $\{a_k\}_{k \ge 1}$ is a strictly increasing
sequence of positive integers satisfying $a_k \mid a_{k+1}$ for all $k \ge 1$ and
$\sup_{k \ge 1} \sum_{d \mid a_k} 1 / d = \infty$, then
$\mathcal{S}(a) = \{p^2 + q^2 + a_k + a_l : p, q \text{ prime},\; k, l \ge 1\}$ has
asymptotic density zero. -/
theorem primeSquareSumset_hasAsymptoticDensity_zero (a : ℕ → ℕ)
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    (hdiv : sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) = ⊤) :
    ProbabilityTheory.HasAsymptoticDensity (primeSquareSumset a) 0 := by
  have hu_nn : 0 ≤ Dynamics.upperNaturalDensity (primeSquareSumset a) :=
    (ProbabilityTheory.lowerAsymptoticDensity_nonneg _).trans
      (ProbabilityTheory.lowerAsymptoticDensity_le_upperNaturalDensity _)
  have hu_le : Dynamics.upperNaturalDensity (primeSquareSumset a) ≤ 0 := by
    by_contra! hgt
    have hle := upperNaturalDensity_primeSquareSumset_le_of_pos hpos hmono hdvd hdiv
      (by linarith : 0 < Dynamics.upperNaturalDensity (primeSquareSumset a) / 2)
    linarith
  exact ProbabilityTheory.hasAsymptoticDensity_zero_of_upper_eq_zero (le_antisymm hu_le hu_nn)

/-! ### 3. Full Necessary and Sufficient Criterion -/

private lemma limsup_log_div_lt_top_of_pos_lowerAsymptoticDensity {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    (hδ : 0 < ProbabilityTheory.lowerAsymptoticDensity (primeSquareSumset a)) :
    Filter.limsup
      (fun k : ℕ ↦ ((Real.log (a k : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤ := by
  let δ : ℝ := ProbabilityTheory.lowerAsymptoticDensity (primeSquareSumset a)
  have hliminf :
      δ / 2 < Filter.liminf
        (fun x : ℝ ↦ (Dynamics.prefixCardIcc (primeSquareSumset a) ⌊x⌋₊ : ℝ) / x)
        Filter.atTop := by
    rw [← ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div]
    linarith
  have hcob_ge :
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun x : ℝ ↦ (Dynamics.prefixCardIcc (primeSquareSumset a) ⌊x⌋₊ : ℝ) / x) := by
    refine Filter.isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hliminf hcob_ge)
  by_contra hnot
  have hnot_bdd : ¬ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → Real.log (a k : ℝ) / (k : ℝ) ≤ C := by
    intro hC
    exact hnot ((Nat.limsup_log_div_lt_top_iff a).mpr hC)
  push Not at hnot_bdd
  let C : ℝ :=
    max (Real.log (max X₀ 16 + 2)) (max (Real.sqrt (2048 / δ)) (Real.log (a 1 : ℝ)))
  obtain ⟨j, hj1, hjC⟩ := hnot_bdd C
  have ha1_ge1 : (1 : ℝ) ≤ (a 1 : ℝ) := by exact_mod_cast hpos 1 le_rfl
  have hC_nn : 0 ≤ C :=
    (Real.log_nonneg ha1_ge1).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlog_aj_div_pos : 0 < Real.log (a j : ℝ) / (j : ℝ) := lt_of_le_of_lt hC_nn hjC
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hlog_aj_pos : 0 < Real.log (a j : ℝ) := (div_pos_iff_of_pos_right hj_pos).mp hlog_aj_div_pos
  have hj1_le : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hlog_aj_gt : Real.log (max X₀ 16 + 2) < Real.log (a j : ℝ) := by
    have h1 : Real.log (max X₀ 16 + 2) < Real.log (a j : ℝ) / (j : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hjC
    have h2 : Real.log (a j : ℝ) / (j : ℝ) ≤ Real.log (a j : ℝ) :=
      _root_.div_le_self hlog_aj_pos.le hj1_le
    exact h1.trans_le h2
  have haj_gt : max X₀ 16 + 2 < (a j : ℝ) := by
    by_contra! hle
    exact not_lt_of_ge (Real.log_le_log (by exact_mod_cast hpos j hj1) hle) hlog_aj_gt
  let X : ℝ := (a j : ℝ) - 1
  have hX_gt : max X₀ 16 + 1 < X := by dsimp [X]; linarith
  have hX_X₀ : X₀ ≤ X := le_trans (le_max_left _ _) (by linarith)
  have hX_16 : 16 ≤ X := le_trans (le_max_right _ _) (by linarith)
  have hX_pos : 0 < X := by linarith
  have haj_ge4 : (4 : ℝ) ≤ (a j : ℝ) := by linarith [le_max_right X₀ 16]
  have hlogX_ge : Real.log (a j : ℝ) / 2 ≤ Real.log X := by
    have hsq : (a j : ℝ) ≤ X ^ 2 := by
      dsimp [X]
      nlinarith
    have hlog2 := Real.log_le_log (by linarith) hsq
    rw [Real.log_pow] at hlog2
    norm_num at hlog2
    linarith
  have hfl_eq : ⌊X⌋₊ = a j - 1 := by
    have haj1 : 1 ≤ a j := hpos j hj1
    have hcast : X = ((a j - 1 : ℕ) : ℝ) := by
      dsimp [X]; rw [Nat.cast_sub haj1]; norm_num
    rw [hcast, Nat.floor_natCast]
  have hcard_le : (Dynamics.prefixCardIcc (primeSquareSumset a) ⌊X⌋₊ : ℝ) ≤
      (j : ℝ) ^ 2 * (256 * X / (Real.log X) ^ 2) := by
    classical
    let P : Finset ℕ := Nat.primesLE ⌊Real.sqrt X⌋₊
    let J : Finset ℕ := Finset.Icc 1 (j - 1)
    let img : (ℕ × ℕ) × (ℕ × ℕ) → ℕ :=
      fun pqkl ↦ pqkl.1.1 ^ 2 + pqkl.1.2 ^ 2 + a pqkl.2.1 + a pqkl.2.2
    have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ primeSquareSumset a) ⊆
        ((P ×ˢ P) ×ˢ (J ×ˢ J)).image img := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hmem⟩
      have hn_le_nat : n ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hnI).2
      rcases mem_primeSquareSumset.mp hmem with ⟨p, q, k, l, hp, hq, hk, hl, heq⟩
      obtain ⟨hpP, hqP, _, _⟩ :=
        mem_primesLE_and_divSeq_of_sum_le hpos hmono hdvd (by linarith) hn_le_nat hp hq hk hl heq
      have hna : n < a j := by rw [hfl_eq] at hn_le_nat; have := hpos j hj1; omega
      have hk_lt : k < j := by
        by_contra! hkj
        have hle := divSeq_le_of_le hj1 hmono k hkj
        omega
      have hl_lt : l < j := by
        by_contra! hlj
        have hle := divSeq_le_of_le hj1 hmono l hlj
        omega
      exact Finset.mem_image.mpr ⟨((p, q), (k, l)), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hpP, hqP⟩, Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk, Nat.le_sub_one_of_lt hk_lt⟩,
           Finset.mem_Icc.mpr ⟨hl, Nat.le_sub_one_of_lt hl_lt⟩⟩⟩, heq.symm⟩
    have hnat : ((Finset.Icc 1 ⌊X⌋₊).filter (· ∈ primeSquareSumset a)).card ≤
        (j - 1) ^ 2 * Nat.primeCounting ⌊Real.sqrt X⌋₊ ^ 2 := by
      calc _ ≤ (((P ×ˢ P) ×ˢ (J ×ˢ J)).image img).card := Finset.card_le_card hsub
        _ ≤ ((P ×ˢ P) ×ˢ (J ×ˢ J)).card := Finset.card_image_le
        _ = (j - 1) ^ 2 * Nat.primeCounting ⌊Real.sqrt X⌋₊ ^ 2 := by
            simp only [Finset.card_product, J, P, Nat.primesLE_card_eq_primeCounting,
              Nat.card_Icc, Nat.add_sub_cancel]
            ring
    have hcast : (Dynamics.prefixCardIcc (primeSquareSumset a) ⌊X⌋₊ : ℝ) ≤
        ((j - 1 : ℕ) : ℝ) ^ 2 * (Nat.primeCounting ⌊Real.sqrt X⌋₊ : ℝ) ^ 2 := by
      rw [Dynamics.prefixCardIcc_eq_card_filter]
      exact_mod_cast hnat
    have hj_sub_le : ((j - 1 : ℕ) : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le j 1)) 2
    exact hcast.trans (mul_le_mul hj_sub_le (Nat.primeCounting_floor_sqrt_sq_le hX_16)
      (by positivity) (by positivity))
  have hdiv_lt : (Dynamics.prefixCardIcc (primeSquareSumset a) ⌊X⌋₊ : ℝ) / X < δ / 2 := by
    have hsqrt_lt : Real.sqrt (2048 / δ) < Real.log (a j : ℝ) / (j : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hjC
    have hsq_gt : 2048 / δ < (Real.log (a j : ℝ) / (j : ℝ)) ^ 2 := by
      have hpow := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at hpow
    have h1 : (Dynamics.prefixCardIcc (primeSquareSumset a) ⌊X⌋₊ : ℝ) / X ≤
        256 * (j : ℝ) ^ 2 / (Real.log X) ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hcard_le hX_pos.le
      refine hdiv.trans_eq ?_
      field_simp [hX_pos.ne']
    have h2 : 256 * (j : ℝ) ^ 2 / (Real.log X) ^ 2 ≤
        1024 / (Real.log (a j : ℝ) / (j : ℝ)) ^ 2 := by
      have hlogX_sq : (Real.log (a j : ℝ) / 2) ^ 2 ≤ (Real.log X) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlogX_ge 2
      have hdiv_inv := one_div_le_one_div_of_le (by positivity : 0 < (Real.log (a j : ℝ) / 2) ^ 2)
        hlogX_sq
      have hmul := mul_le_mul_of_nonneg_left hdiv_inv (by positivity : 0 ≤ 256 * (j : ℝ) ^ 2)
      calc 256 * (j : ℝ) ^ 2 / (Real.log X) ^ 2
          = 256 * (j : ℝ) ^ 2 * (1 / (Real.log X) ^ 2) := by ring
        _ ≤ 256 * (j : ℝ) ^ 2 * (1 / (Real.log (a j : ℝ) / 2) ^ 2) := hmul
        _ = 1024 / (Real.log (a j : ℝ) / (j : ℝ)) ^ 2 := by
            field_simp [hlog_aj_pos.ne', hj_pos.ne']
            ring
    have h3 : 1024 / (Real.log (a j : ℝ) / (j : ℝ)) ^ 2 < δ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < 2)]
      have hmul := (div_lt_iff₀ hδ).mp hsq_gt
      linarith
    exact (h1.trans h2).trans_lt h3
  exact not_lt_of_ge hdiv_lt.le (hX₀ X hX_X₀)

/-- **Necessary and sufficient criterion for positive lower asymptotic density**: for any strictly
increasing sequence of positive integers $\{a_k\}_{k \ge 1}$ satisfying $a_k \mid a_{k+1}$ for
all $k \ge 1$, the sumset
$\mathcal{S}(a) = \{p^2 + q^2 + a_k + a_l : p, q \text{ prime},\; k, l \ge 1\}$ has positive
lower asymptotic density if and only if $\limsup_{k \to \infty} (\log a_k) / k < \infty$ and
$\sup_{k \ge 1} \sum_{d \mid a_k} 1 / d < \infty$. -/
theorem pos_lowerAsymptoticDensity_primeSquareSumset_iff (a : ℕ → ℕ)
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1)) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (primeSquareSumset a) ↔
      Filter.limsup
        (fun k : ℕ ↦ ((Real.log (a k : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤ ∧
      sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) < ⊤ := by
  constructor
  · intro hδ
    have hdiv_lt :
        sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) < ⊤ := by
      by_contra! hge
      have htop :
          sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) = ⊤ :=
        top_le_iff.mp hge
      have hzero := primeSquareSumset_hasAsymptoticDensity_zero a hpos hmono hdvd htop
      rw [hzero.lowerAsymptoticDensity_eq] at hδ
      exact lt_irrefl _ hδ
    exact ⟨limsup_log_div_lt_top_of_pos_lowerAsymptoticDensity hpos hmono hdvd hδ, hdiv_lt⟩
  · rintro ⟨hgrowth, hdiv⟩
    exact daiPan_pos_lowerAsymptoticDensity_primeSquareSumset a hpos hmono hdvd hgrowth hdiv

/-! ### 4. Intended-Domain Non-Vacuity and Joint-Hypothesis Checks -/

/-- Non-vacuity check for `Nat.primeSquareSumset_hasAsymptoticDensity_zero`: there exists a
strictly increasing positive divisibility sequence satisfying $\limsup (\log b_k) / k < \infty$
and $\sup_{k \ge 1} \sigma_{-1}(b_k) = \infty$, so $\mathcal{S}(b)$ has asymptotic density
zero (proved under standard Lean axioms). -/
theorem witness_divSeq_hasAsymptoticDensity_zero :
    ∃ b : ℕ → ℕ,
      (∀ k : ℕ, 1 ≤ k → 0 < b k) ∧
      (∀ k : ℕ, 1 ≤ k → b k < b (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → b k ∣ b (k + 1)) ∧
      Filter.limsup
        (fun k : ℕ ↦ ((Real.log (b k : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤ ∧
      sSup ((fun k : ℕ ↦ ((divisorRecipSum (b k) : ℝ) : EReal)) '' Set.Ici 1) = ⊤ ∧
      ProbabilityTheory.HasAsymptoticDensity (primeSquareSumset b) 0 := by
  obtain ⟨b, hpos, hmono, hdvd, hgrowth, hdiv⟩ :=
    witness_divSeq_growth_and_unbounded_divisorRecipSum
  exact ⟨b, hpos, hmono, hdvd, hgrowth, hdiv,
    primeSquareSumset_hasAsymptoticDensity_zero b hpos hmono hdvd hdiv⟩

/-- Benchmark check for `Nat.pos_lowerAsymptoticDensity_primeSquareSumset_iff` on $a_k = 2^k$. -/
theorem pos_lowerAsymptoticDensity_two_pow_iff_holds :
    (∀ k : ℕ, 1 ≤ k → 0 < (2 ^ k : ℕ)) ∧
    (∀ k : ℕ, 1 ≤ k → (2 ^ k : ℕ) < 2 ^ (k + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → (2 ^ k : ℕ) ∣ 2 ^ (k + 1)) ∧
    0 < ProbabilityTheory.lowerAsymptoticDensity (primeSquareSumset fun k : ℕ ↦ 2 ^ k) := by
  obtain ⟨hpos, hmono, hdvd, hgrowth, hdiv⟩ := divSeq_two_pow_hypotheses
  exact ⟨hpos, hmono, hdvd,
    (pos_lowerAsymptoticDensity_primeSquareSumset_iff (fun k : ℕ ↦ 2 ^ k) hpos hmono hdvd).mpr
      ⟨hgrowth, hdiv⟩⟩

/-- Benchmark check for `Nat.pos_lowerAsymptoticDensity_primeSquareSumset_iff` on the
super-exponential sequence $a_k = 2^{k^2}$, which fails the growth condition and yields density
zero. -/
theorem not_pos_lowerAsymptoticDensity_two_pow_sq :
    ¬ 0 < ProbabilityTheory.lowerAsymptoticDensity
      (primeSquareSumset fun k : ℕ ↦ 2 ^ (k ^ 2)) := by
  obtain ⟨hpos, hmono, hdvd, hgrowth, _hdiv, hdens⟩ :=
    hasAsymptoticDensity_primeSquareSumset_two_pow_sq_zero
  rw [(pos_lowerAsymptoticDensity_primeSquareSumset_iff (fun k ↦ 2 ^ (k ^ 2)) hpos hmono hdvd)]
  intro ⟨hlt, _⟩
  rw [hgrowth] at hlt
  exact lt_irrefl _ hlt

end Nat
