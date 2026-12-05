module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "Divergent series in Gauss's
   diary and their extensions", arXiv:2601.08456, https://arxiv.org/abs/2601.08456. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Papers.arxiv_2601_08456.Defs

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Polygonal Number Series, Gauss's First Formula, and Theorem 1

Formalization of Section 1 (eqs. (1.1), (1.4), (1.7)) and Section 2.1 (eqs. (2.1)–(2.15),
Theorem 1) of Kiyoshi Sogo, *Divergent series in Gauss's diary and their extensions*
(`arXiv:2601.08456`), under standard Lean axioms.

## Main results

1. **Gauss's Entry 7 first formula**: `gauss1CFCoeff_two`, `gauss1CF_eq_ramanujanCF`, and
   `tendsto_convs_gauss1CF` proving convergence of Gauss's continued fraction to the trigonal
   series $S_3^{(1)}(q) = \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}$ for $\|q\| < 1$.
2. **Scaled Rogers--Fine substitution and Theorem 1**: `rogersFine_scaled`,
   `summable_polygonalSeries`, `summable_polygonalAltTerm`, `summable_polygonalInvTerm`,
   `polygonalAltTerm_eq_invTerm`, `polygonalAltSeries_eq_one_add`, `polygonalInvSeries_eq_one_add`,
   `theorem_1_lt_one`, `summable_polygonalAltTerm_of_one_lt_norm`, `theorem_1_gt_one`,
   `theorem_1_trigonal`, and analyticity `analyticOnNhd_polygonalSeries`,
   `analyticOnNhd_polygonalInvSeries`, `analyticOnNhd_polygonalAltSeries_gt_one`.
3. **Trigonal ($\rho = 3$) oscillation and Cesàro limit**: `hasProd_trigonalQInf`,
   `trigonalQInf_eq_tprod`, `tendsto_trigonalProdFactor`, `summable_trigonalProdFactor_sub`,
   `tendsto_trigonalPartialSum_even`, `tendsto_trigonalPartialSum_odd`,
   `tendsto_trigonalPartialSum_sub`, `tendsto_trigonalPartialSum_midpoint`, and
   `tendsto_trigonalPartialSum_cesaro`.
4. **Special cases and $\rho \to \infty$ limits**: `polygonalAltTerm_four_eq_invTerm`,
   `polygonalAltSeries_four_self_dual`, `polygonalSeries_four_self_dual`,
   `polygonalSeries_five_eq`, `tendsto_polygonalSeries_atTop`,
   `tendsto_polygonalInvSeries_atTop`, `tendsto_polygonalAltSeries_atTop_of_one_lt_norm`, and
   `theorem_1_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2601_08456

open Filter Topology

/-! ### Private Arithmetic and Norm-Bound Helpers -/

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_pred_tri (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))

private lemma le_tri (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    have h := two_mul_tri (k + 1)
    have h1 : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
    omega

private lemma tri_le_polygonalExp {ρ : ℕ} (hρ : 3 ≤ ρ) (n : ℕ) :
    n * (n + 1) / 2 ≤ polygonalExp ρ n := by
  rw [polygonalExp_def]
  have hmul : n * (n - 1) / 2 ≤ (ρ - 2) * n * (n - 1) / 2 := by
    apply Nat.div_le_div_right
    calc n * (n - 1) = 1 * n * (n - 1) := by ring
      _ ≤ (ρ - 2) * n * (n - 1) := by gcongr; omega
  have htri : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
    cases n with
    | zero => simp
    | succ k =>
      have ha := two_mul_tri (k + 1)
      have hb := two_mul_pred_tri (k + 1)
      have hc : (k + 1) * (k + 1 - 1) = (k + 1) * k := by rw [Nat.add_sub_cancel]
      rw [hc] at hb
      have hd : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [hd] at ha
      rw [hc]
      omega
  omega

private lemma le_polygonalExp (ρ n : ℕ) : n ≤ polygonalExp ρ n := by
  rw [polygonalExp_def]; omega

private lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have h2 : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t := by gcongr
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : Real.exp t ≤ 1 / (1 - t) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h4 : 1 / (1 - t) - 1 ≤ 2 * t := by
    rw [div_sub_one (by linarith : (1 : ℝ) - t ≠ 0),
      show (1 : ℝ) - (1 - t) = t by ring, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - t)]
    nlinarith
  linarith

section NormedFieldHelpers

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_pow_lt_one_of_pos {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

private lemma qPochhammer_self_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer q q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ h
  have h1 : ‖q * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hq
  rw [h, norm_one] at h1
  exact lt_irrefl 1 h1

private lemma prod_one_mul_pow_range (q : 𝕜) (n : ℕ) :
    (∏ k ∈ Finset.range n, (0 + (1 : 𝕜) * q ^ k)) = q ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, zero_add, one_mul, ← pow_add]
    congr 1
    have h1 := two_mul_pred_tri m
    have h2 := two_mul_pred_tri (m + 1)
    rw [Nat.add_sub_cancel] at h2 ⊢
    cases m with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel] at h1 ⊢
      have h3 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      omega

private lemma norm_qPochhammer_le_exp {a q : 𝕜} {r s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ha : ‖a‖ ≤ r) (hq : ‖q‖ ≤ s) (n : ℕ) :
    ‖TauCeti.qPochhammer a q n‖ ≤ Real.exp (r / (1 - s)) := by
  have hr0 : 0 ≤ r := (norm_nonneg a).trans ha
  rw [TauCeti.qPochhammer_def, norm_prod]
  calc (∏ k ∈ Finset.range n, ‖1 - a * q ^ k‖)
      ≤ ∏ k ∈ Finset.range n, Real.exp (r * s ^ k) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        calc ‖1 - a * q ^ k‖ ≤ ‖(1 : 𝕜)‖ + ‖a * q ^ k‖ := norm_sub_le _ _
          _ = 1 + ‖a‖ * ‖q‖ ^ k := by rw [norm_one, norm_mul, norm_pow]
          _ ≤ 1 + r * s ^ k := by gcongr
          _ = r * s ^ k + 1 := add_comm _ _
          _ ≤ Real.exp (r * s ^ k) := Real.add_one_le_exp _
    _ = Real.exp (∑ k ∈ Finset.range n, r * s ^ k) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (r / (1 - s)) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        calc r * (∑ k ∈ Finset.range n, s ^ k)
            ≤ r * (∑' k : ℕ, s ^ k) := by
              gcongr
              exact (summable_geometric_of_lt_one hs0 hs1).sum_le_tsum _ fun k _ ↦ pow_nonneg hs0 k
          _ = r * (1 - s)⁻¹ := by rw [tsum_geometric_of_lt_one hs0 hs1]
          _ = r / (1 - s) := by rw [div_eq_mul_inv]

private lemma qPochhammerInf_pos_and_le_norm_qPochhammer {a q : 𝕜} {r s : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ha : ‖a‖ ≤ r) (hq : ‖q‖ ≤ s) (n : ℕ) :
    0 < TauCeti.qPochhammerInf r s ∧ TauCeti.qPochhammerInf r s ≤ ‖TauCeti.qPochhammer a q n‖ := by
  have hs_norm : ‖s‖ < 1 := by rwa [Real.norm_of_nonneg hs0]
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hpos_m : ∀ m : ℕ, 0 < TauCeti.qPochhammer r s m :=
    fun m ↦ TauCeti.qPochhammer_pos hr1 hs0 hs1.le m
  have hanti : Antitone (TauCeti.qPochhammer r s) := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    have hle1 : 1 - r * s ^ m ≤ 1 := by
      have : 0 ≤ r * s ^ m := mul_nonneg hr0 (pow_nonneg hs0 m)
      linarith
    exact mul_le_of_le_one_right (hpos_m m).le hle1
  have hlim : Tendsto (TauCeti.qPochhammer r s) atTop (𝓝 (TauCeti.qPochhammerInf r s)) :=
    TauCeti.tendsto_qPochhammer hs_norm r
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf r s :=
    ge_of_tendsto' hlim fun m ↦ (hpos_m m).le
  have hne : TauCeti.qPochhammerInf r s ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs_norm hr_norm
  have hpos_inf : 0 < TauCeti.qPochhammerInf r s := lt_of_le_of_ne hnonneg hne.symm
  have hle_n : TauCeti.qPochhammerInf r s ≤ TauCeti.qPochhammer r s n := by
    have hlim_shift : Tendsto (fun m ↦ TauCeti.qPochhammer r s (n + m)) atTop
        (𝓝 (TauCeti.qPochhammerInf r s)) :=
      (hlim.comp (tendsto_add_atTop_nat n)).congr fun m ↦ by
        simp only [Function.comp_apply, add_comm]
    exact le_of_tendsto' hlim_shift fun m ↦ hanti (Nat.le_add_right n m)
  refine ⟨hpos_inf, hle_n.trans ?_⟩
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
  have h1 : ∀ k ∈ Finset.range n, 0 ≤ 1 - r * s ^ k := fun k _ ↦ by
    have : r * s ^ k ≤ 1 := (mul_le_of_le_one_right hr0 (pow_le_one₀ hs0 hs1.le)).trans hr1.le
    linarith
  have h2 : ∀ k ∈ Finset.range n, 1 - r * s ^ k ≤ ‖1 - a * q ^ k‖ := fun k _ ↦ by
    calc 1 - r * s ^ k ≤ 1 - ‖a‖ * ‖q‖ ^ k := by gcongr
      _ = ‖(1 : 𝕜)‖ - ‖a * q ^ k‖ := by rw [norm_one, norm_mul, norm_pow]
      _ ≤ ‖1 - a * q ^ k‖ := norm_sub_norm_le _ _
  exact Finset.prod_le_prod₀ h1 h2

end NormedFieldHelpers

/-! ### 1. Gauss's Entry 7 First Formula (eqs. (1.1) and (1.4)) -/

/-- Explicit partial numerators of Gauss's first trigonal continued fraction at $q = 2$:
$1, 2, 2, 8, 12, 32, 56, 128$. -/
theorem gauss1CFCoeff_two :
    gauss1CFCoeff (2 : ℤ) 0 = 1 ∧
      gauss1CFCoeff (2 : ℤ) 1 = 2 ∧
      gauss1CFCoeff (2 : ℤ) 2 = 2 ∧
      gauss1CFCoeff (2 : ℤ) 3 = 8 ∧
      gauss1CFCoeff (2 : ℤ) 4 = 12 ∧
      gauss1CFCoeff (2 : ℤ) 5 = 32 ∧
      gauss1CFCoeff (2 : ℤ) 6 = 56 ∧
      gauss1CFCoeff (2 : ℤ) 7 = 128 := by
  refine ⟨gauss1CFCoeff_zero _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using gauss1CFCoeff_two_mul_add_one (2 : ℤ) 0
  · simpa using gauss1CFCoeff_two_mul_succ (2 : ℤ) 0
  · simpa using gauss1CFCoeff_two_mul_add_one (2 : ℤ) 1
  · simpa using gauss1CFCoeff_two_mul_succ (2 : ℤ) 1
  · simpa using gauss1CFCoeff_two_mul_add_one (2 : ℤ) 2
  · simpa using gauss1CFCoeff_two_mul_succ (2 : ℤ) 2
  · simpa using gauss1CFCoeff_two_mul_add_one (2 : ℤ) 3

/-- Gauss's first trigonal continued fraction coincides with Ramanujan's continued fraction
at parameters $a = 0$, $\lambda = 1$, $b = -1$ over any commutative ring. -/
theorem gauss1CF_eq_ramanujanCF {R : Type*} [CommRing R] (q : R) :
    gauss1CF q = GenContFract.ramanujanCF 0 1 (-1) q := by
  rw [gauss1CF_def, GenContFract.ramanujanCF_def]
  congr 1
  refine congrArg (Stream'.Seq.ofStream (α := GenContFract.Pair R)) ?_
  funext n
  congr 1
  rcases n with _ | n
  · rw [gauss1CFCoeff_zero, GenContFract.ramanujanCFCoeff_zero]
  · rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rcases m with _ | m
      · omega
      · have hidx : n + 1 = 2 * (m + 1) := by omega
        rw [hidx, gauss1CFCoeff_two_mul_succ, GenContFract.ramanujanCFCoeff_two_mul_succ]
        ring
    · rw [hm, gauss1CFCoeff_two_mul_add_one, GenContFract.ramanujanCFCoeff_two_mul_add_one]
      ring

section CompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma ramanujanG_zero_one_neg_one {q : 𝕜} (hq : ‖q‖ < 1) :
    QCalculus.ramanujanG 0 1 (-1) q = 1 / TauCeti.qPochhammerInf q q := by
  have hne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [QCalculus.ramanujanG_def, ← QCalculus.tsum_durfee hq hne]
  refine tsum_congr fun n ↦ ?_
  rw [prod_one_mul_pow_range q n, neg_neg, one_mul]
  have hexp : n * (n + 1) / 2 + n * (n - 1) / 2 = n * (n - 1) + n := by
    have h1 := two_mul_tri n
    have h2 := two_mul_pred_tri n
    cases n with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel] at h2 ⊢; nlinarith
  have hpow : q ^ (n * (n + 1) / 2) * q ^ (n * (n - 1) / 2) = q ^ (n * (n - 1)) * q ^ n := by
    rw [← pow_add, hexp, pow_add]
  calc q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n *
          (q ^ (n * (n - 1) / 2) / TauCeti.qPochhammer q q n)
      = (q ^ (n * (n + 1) / 2) * q ^ (n * (n - 1) / 2)) /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q n) := by ring
    _ = q ^ (n * (n - 1)) * q ^ n / (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q n) := by
        rw [hpow]

private lemma ramanujanF_zero_self_neg_one_eq_polygonalThree {q : 𝕜} (hq : ‖q‖ < 1) :
    QCalculus.ramanujanF 0 q (-1) q = polygonalSeries 3 q := by
  have hF_rew : QCalculus.ramanujanF 0 q (-1) q =
      ∑' k : ℕ, q ^ (k ^ 2 + k) / TauCeti.qPochhammer q q k *
        TauCeti.qPochhammerInf (q ^ (k + 1)) q := by
    rw [QCalculus.ramanujanF_def]
    refine tsum_congr fun k ↦ ?_
    have hprod : (∏ j ∈ Finset.range k, (0 + q * q ^ j)) = q ^ k * q ^ (k * (k - 1) / 2) := by
      have hmul : (∏ j ∈ Finset.range k, (0 + q * q ^ j)) =
          ∏ j ∈ Finset.range k, (q * (0 + (1 : 𝕜) * q ^ j)) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      rw [hmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        prod_one_mul_pow_range]
    have hexp : k * (k + 1) / 2 + k + k * (k - 1) / 2 = k ^ 2 + k := by
      have h1 := two_mul_tri k
      have h2 := two_mul_pred_tri k
      cases k with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel] at h2 ⊢
        have h3 :
            (m + 1) * (m + 1 + 1) + 2 * (m + 1) + (m + 1) * m = 2 * ((m + 1) ^ 2 + (m + 1)) := by
          ring
        omega
    rw [hprod, neg_neg, one_mul]
    have hpow : q ^ (k * (k + 1) / 2) * (q ^ k * q ^ (k * (k - 1) / 2)) = q ^ (k ^ 2 + k) := by
      rw [← mul_assoc, ← pow_add, ← pow_add, hexp]
    calc q ^ (k * (k + 1) / 2) / TauCeti.qPochhammer q q k *
            (q ^ k * q ^ (k * (k - 1) / 2)) * TauCeti.qPochhammerInf (q ^ (k + 1)) q
        = (q ^ (k * (k + 1) / 2) * (q ^ k * q ^ (k * (k - 1) / 2))) /
            TauCeti.qPochhammer q q k * TauCeti.qPochhammerInf (q ^ (k + 1)) q := by ring
      _ = q ^ (k ^ 2 + k) / TauCeti.qPochhammer q q k *
            TauCeti.qPochhammerInf (q ^ (k + 1)) q := by rw [hpow]
  rw [hF_rew]
  let f : ℕ × ℕ → 𝕜 := fun p ↦
    q ^ (p.1 ^ 2 + p.1) / TauCeti.qPochhammer q q p.1 *
      ((-1 : 𝕜) ^ p.2 * q ^ (p.2.choose 2) * (q ^ (p.1 + 1)) ^ p.2 / TauCeti.qPochhammer q q p.2)
  have hf_norm_le : ∀ p : ℕ × ℕ,
      ‖f p‖ ≤ ‖q ^ (p.1 ^ 2 + p.1) / TauCeti.qPochhammer q q p.1‖ *
        ‖(-1 : 𝕜) ^ p.2 * q ^ (p.2.choose 2) * (1 : 𝕜) ^ p.2 / TauCeti.qPochhammer q q p.2‖ := by
    intro p
    dsimp only [f]
    rw [norm_mul]
    gcongr
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_one]
    have hle : (‖q‖ ^ (p.1 + 1)) ^ p.2 ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg q) _) (pow_le_one₀ (norm_nonneg q) hq.le)
    calc ‖q‖ ^ p.2.choose 2 * (‖q‖ ^ (p.1 + 1)) ^ p.2 / ‖TauCeti.qPochhammer q q p.2‖
        ≤ ‖q‖ ^ p.2.choose 2 * 1 / ‖TauCeti.qPochhammer q q p.2‖ := by gcongr
      _ = ‖q‖ ^ p.2.choose 2 / ‖TauCeti.qPochhammer q q p.2‖ := by rw [mul_one]
  have hs1 : Summable fun k : ℕ ↦ ‖q ^ (k ^ 2 + k) / TauCeti.qPochhammer q q k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (QCalculus.summable_norm_euler_qPochhammerInf hq (1 : 𝕜))
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_one]
    have hle : k.choose 2 ≤ k ^ 2 + k := by
      rw [Nat.choose_two_right]
      have h2 := two_mul_pred_tri k
      have hk : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      nlinarith
    have hp : ‖q‖ ^ (k ^ 2 + k) ≤ ‖q‖ ^ k.choose 2 :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
    gcongr
  have hs2 : Summable fun m : ℕ ↦
      ‖(-1 : 𝕜) ^ m * q ^ (m.choose 2) * (1 : 𝕜) ^ m / TauCeti.qPochhammer q q m‖ :=
    QCalculus.summable_norm_euler_qPochhammerInf hq (1 : 𝕜)
  have hf_summable_norm : Summable fun p : ℕ × ℕ ↦ ‖f p‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_norm_le
      (hs1.mul_of_nonneg hs2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  have hf_summable : Summable f := hf_summable_norm.of_norm
  have hf_row : ∀ k : ℕ, Summable fun m : ℕ ↦ f (k, m) := fun k ↦ by
    have hk := (QCalculus.summable_norm_euler_qPochhammerInf hq (q ^ (k + 1))).of_norm
    exact hk.mul_left (q ^ (k ^ 2 + k) / TauCeti.qPochhammer q q k)
  have h1 : (∑' k : ℕ, q ^ (k ^ 2 + k) / TauCeti.qPochhammer q q k *
        TauCeti.qPochhammerInf (q ^ (k + 1)) q) = ∑' p : ℕ × ℕ, f p := by
    rw [hf_summable.tsum_prod' hf_row]
    refine tsum_congr fun k ↦ ?_
    rw [← QCalculus.tsum_euler_qPochhammerInf hq (q ^ (k + 1)), ← tsum_mul_left]
  rw [h1]
  have hsig : Summable fun x : Σ N : ℕ, Finset.antidiagonal N ↦
      f (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hf_summable
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f,
    hsig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  rw [polygonalSeries_def]
  refine tsum_congr fun N ↦ ?_
  have hcoe : (∑' c : Finset.antidiagonal N,
      f (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd ⟨N, c⟩)) =
      ∑ kl ∈ Finset.antidiagonal N, f kl := by
    rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal N)]
    rfl
  rw [hcoe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ f (k, m)),
    polygonalExp_three_left]
  have hqN : TauCeti.qPochhammer q q N ≠ 0 := qPochhammer_self_ne_zero hq N
  have hbin := QCalculus.sum_qBinomial_finite q hqN
  rw [div_self hqN] at hbin
  calc (∑ k ∈ Finset.range (N + 1), f (k, N - k))
      = (-1 : 𝕜) ^ N * q ^ (N * (N + 1) / 2) *
          (∑ k ∈ Finset.range (N + 1),
            (-1 : 𝕜) ^ k * q ^ (k.choose 2) * q ^ k /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (N - k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        dsimp only [f]
        have hsign : (-1 : 𝕜) ^ (N - k) = (-1 : 𝕜) ^ N * (-1 : 𝕜) ^ k := by
          have hadd : (-1 : 𝕜) ^ (N - k) * (-1 : 𝕜) ^ k = (-1 : 𝕜) ^ N := by
            rw [← pow_add, Nat.sub_add_cancel hkn]
          calc (-1 : 𝕜) ^ (N - k) = (-1 : 𝕜) ^ (N - k) * ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) := by
                rw [← mul_pow]; norm_num
            _ = ((-1 : 𝕜) ^ (N - k) * (-1 : 𝕜) ^ k) * (-1 : 𝕜) ^ k := by ring
            _ = (-1 : 𝕜) ^ N * (-1 : 𝕜) ^ k := by rw [hadd]
        have hexp :
            k ^ 2 + k + (N - k).choose 2 + (k + 1) * (N - k) =
              N * (N + 1) / 2 + k.choose 2 + k := by
          set m := N - k
          have hN : N = k + m := (Nat.add_sub_of_le hkn).symm
          rw [hN, Nat.choose_two_right, Nat.choose_two_right]
          have hm := two_mul_pred_tri m
          have hk' := two_mul_pred_tri k
          have hkm := two_mul_tri (k + m)
          have hm_sq : m * (m - 1) + m = m * m := by cases m <;> simp; ring
          have hk_sq : k * (k - 1) + k = k * k := by cases k <;> simp; ring
          nlinarith
        have hpow : q ^ (k ^ 2 + k) * q ^ (N - k).choose 2 * (q ^ (k + 1)) ^ (N - k) =
            q ^ (N * (N + 1) / 2) * q ^ k.choose 2 * q ^ k := by
          rw [← pow_mul, ← pow_add, ← pow_add, hexp, pow_add, pow_add]
        rw [hsign]
        calc q ^ (k ^ 2 + k) / TauCeti.qPochhammer q q k *
                ((-1 : 𝕜) ^ N * (-1 : 𝕜) ^ k * q ^ (N - k).choose 2 * (q ^ (k + 1)) ^ (N - k) /
                  TauCeti.qPochhammer q q (N - k))
            = (-1 : 𝕜) ^ N * (-1 : 𝕜) ^ k *
                (q ^ (k ^ 2 + k) * q ^ (N - k).choose 2 * (q ^ (k + 1)) ^ (N - k)) /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (N - k)) := by ring
          _ = (-1 : 𝕜) ^ N * (-1 : 𝕜) ^ k *
                (q ^ (N * (N + 1) / 2) * q ^ k.choose 2 * q ^ k) /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (N - k)) := by rw [hpow]
          _ = (-1 : 𝕜) ^ N * q ^ (N * (N + 1) / 2) *
                ((-1 : 𝕜) ^ k * q ^ k.choose 2 * q ^ k /
                  (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (N - k))) := by ring
    _ = (-1 : 𝕜) ^ N * q ^ (N * (N + 1) / 2) * 1 := by rw [hbin]
    _ = (-1 : 𝕜) ^ N * q ^ (N * (N + 1) / 2) := mul_one _

/-- Gauss's first trigonal continued fraction formula: for $\|q\| < 1$ over any complete normed
field `𝕜`, the convergents of `gauss1CF q` converge to the trigonal series
$S_3^{(1)}(q) = \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2}$. -/
theorem tendsto_convs_gauss1CF {q : 𝕜} (hq : ‖q‖ < 1) :
    Tendsto (gauss1CF q).convs atTop (𝓝 (polygonalSeries 3 q)) := by
  have hb : ∀ k : ℕ, (-(-1 : 𝕜) * q) * q ^ k ≠ 1 := by
    intro k hk
    have h1 : ‖q * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hq
    simp only [neg_neg, one_mul] at hk
    rw [hk, norm_one] at h1
    exact lt_irrefl 1 h1
  have hF0 : QCalculus.ramanujanF 0 1 (-1) q = 1 := by
    rw [QCalculus.ramanujanF_eq_qPochhammerInf_mul_ramanujanG 0 1 hq hb,
      ramanujanG_zero_one_neg_one hq, neg_neg, one_mul,
      mul_one_div_cancel (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)]
  have hconv := GenContFract.tendsto_convs_ramanujanCF_F (0 : 𝕜) 1 (-1) hq
    (by rw [hF0]; exact one_ne_zero)
  rw [← gauss1CF_eq_ramanujanCF, zero_mul, one_mul, hF0, div_one,
    ramanujanF_zero_self_neg_one_eq_polygonalThree hq] at hconv
  exact hconv

/-! ### 2. Scaled Rogers--Fine Substitution and Theorem 1 -/

/-- Scaled Rogers--Fine substitution: for $\|q\| < 1$, $1 \le a$, $b \le a$, and
$\|x q^{a - b}\| < 1$,
$\sum_{n=0}^\infty x^n q^{a n(n+1)/2 - n b} =
\sum_{n=0}^\infty x^n q^{(a-b)n} \frac{(x q^{a-b}; q^{2a})_n}{(x q^{2a-b}; q^{2a})_n}$. -/
theorem rogersFine_scaled {x q : 𝕜} (hq : ‖q‖ < 1) {a b : ℕ} (ha : 1 ≤ a) (hba : b ≤ a)
    (hxb : ‖x * q ^ (a - b)‖ < 1) :
    (∑' n : ℕ, x ^ n * q ^ (a * (n * (n + 1) / 2) - n * b)) =
      ∑' n : ℕ, x ^ n * q ^ ((a - b) * n) *
        (TauCeti.qPochhammer (x * q ^ (a - b)) (q ^ (2 * a)) n /
          TauCeti.qPochhammer (x * q ^ (2 * a - b)) (q ^ (2 * a)) n) := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hab : a = b
    · subst hab
      have hxb' : ‖x‖ < 1 := by simpa using hxb
      have h1x : (1 : 𝕜) - x ≠ 0 := by
        intro h
        have hx1 : x = 1 := (sub_eq_zero.mp h).symm
        rw [hx1, norm_one] at hxb'
        exact lt_irrefl 1 hxb'
      have hL : (∑' n : ℕ, x ^ n * (0 : 𝕜) ^ (a * (n * (n + 1) / 2) - n * a)) = 1 + x := by
        rw [tsum_eq_sum (s := {0, 1})]
        · simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        · intro n hn
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          have hge2 : 2 ≤ n := by omega
          have hlt : n < n * (n + 1) / 2 := by
            have htri := two_mul_tri n
            nlinarith
          have hpos : n * a < a * (n * (n + 1) / 2) := by
            rw [mul_comm n a]
            exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
          rw [zero_pow (by omega : a * (n * (n + 1) / 2) - n * a ≠ 0), mul_zero]
      have hR : (∑' n : ℕ, x ^ n * (0 : 𝕜) ^ ((a - a) * n) *
            (TauCeti.qPochhammer (x * (0 : 𝕜) ^ (a - a)) ((0 : 𝕜) ^ (2 * a)) n /
              TauCeti.qPochhammer (x * (0 : 𝕜) ^ (2 * a - a)) ((0 : 𝕜) ^ (2 * a)) n)) =
            1 + x := by
        have h2a : (0 : 𝕜) ^ (2 * a) = 0 := zero_pow (by omega)
        have h2aa : (0 : 𝕜) ^ (2 * a - a) = 0 := zero_pow (by omega)
        simp only [Nat.sub_self, zero_mul, pow_zero, mul_one, h2a, h2aa, mul_zero,
          TauCeti.qPochhammer_zero_left, div_one]
        have hs : Summable fun n : ℕ ↦ x ^ n * TauCeti.qPochhammer x 0 n := by
          refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (1 + ‖1 - x‖) * ‖x‖ ^ n)
            ((summable_geometric_of_lt_one (norm_nonneg x) hxb').mul_left _) fun n ↦ ?_
          rw [norm_mul, norm_pow, mul_comm (‖x‖ ^ n)]
          gcongr
          cases n with
          | zero => simp [norm_nonneg]
          | succ m =>
            rw [TauCeti.qPochhammer_zero_right_succ]
            linarith [norm_nonneg (1 - x)]
        rw [hs.tsum_eq_zero_add]
        simp only [pow_zero, TauCeti.qPochhammer_zero, mul_one, TauCeti.qPochhammer_zero_right_succ]
        have htail : (∑' n : ℕ, x ^ (n + 1) * (1 - x)) = x := by
          have hrew : (fun n : ℕ ↦ x ^ (n + 1) * (1 - x)) =
              fun n : ℕ ↦ (x * (1 - x)) * x ^ n := by
            funext n; rw [pow_succ']; ring
          rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hxb',
            mul_assoc, mul_inv_cancel₀ h1x, mul_one]
        rw [htail]
      rw [hL, hR]
    · rw [tsum_eq_single 0, tsum_eq_single 0]
      · simp
      · intro n hn
        have hpos : (a - b) * n ≠ 0 := Nat.mul_ne_zero (by omega) hn
        rw [zero_pow hpos, mul_zero, zero_mul]
      · intro n hn
        have h1 : n * b < n * a := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero hn)
        have h2 : n * a ≤ a * (n * (n + 1) / 2) := by
          rw [mul_comm n a]; exact Nat.mul_le_mul_left a (le_tri n)
        rw [zero_pow (by omega : a * (n * (n + 1) / 2) - n * b ≠ 0), mul_zero]
  · have hqa : ‖q ^ a‖ < 1 := norm_pow_lt_one_of_pos hq ha
    have hrew1 : (x / q ^ b) * q ^ a = x * q ^ (a - b) := by
      have hpow : q ^ a = q ^ (a - b) * q ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]
      rw [hpow, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero b hq0)]
    have hrew2 : (x / q ^ b) * (q ^ a) ^ 2 = x * q ^ (2 * a - b) := by
      have hpow : (q ^ a) ^ 2 = q ^ (2 * a - b) * q ^ b := by
        rw [← pow_mul, mul_comm a 2, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero b hq0)]
    have hrew3 : (q ^ a) ^ 2 = q ^ (2 * a) := by rw [← pow_mul, mul_comm]
    have hxqa : ‖(x / q ^ b) * q ^ a‖ < 1 := by rwa [hrew1]
    have hrf := QCalculus.tsum_rogersFine_triangular (x := x / q ^ b) (q := q ^ a) hqa hxqa
    calc (∑' n : ℕ, x ^ n * q ^ (a * (n * (n + 1) / 2) - n * b))
        = ∑' n : ℕ, (x / q ^ b) ^ n * (q ^ a) ^ (n * (n + 1) / 2) := by
          refine tsum_congr fun n ↦ ?_
          have hle : n * b ≤ a * (n * (n + 1) / 2) := calc
            n * b ≤ n * a := Nat.mul_le_mul_left n hba
            _ = a * n := mul_comm n a
            _ ≤ a * (n * (n + 1) / 2) := Nat.mul_le_mul_left a (le_tri n)
          rw [div_pow, ← pow_mul, ← pow_mul, mul_comm b n]
          have hpow : q ^ (a * (n * (n + 1) / 2)) =
              q ^ (a * (n * (n + 1) / 2) - n * b) * q ^ (n * b) := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          rw [hpow, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hq0)]
      _ = ∑' n : ℕ, TauCeti.qPochhammer ((x / q ^ b) * q ^ a) ((q ^ a) ^ 2) n /
            TauCeti.qPochhammer ((x / q ^ b) * (q ^ a) ^ 2) ((q ^ a) ^ 2) n *
            ((x / q ^ b) * q ^ a) ^ n := hrf
      _ = ∑' n : ℕ, x ^ n * q ^ ((a - b) * n) *
            (TauCeti.qPochhammer (x * q ^ (a - b)) (q ^ (2 * a)) n /
              TauCeti.qPochhammer (x * q ^ (2 * a - b)) (q ^ (2 * a)) n) := by
          refine tsum_congr fun n ↦ ?_
          rw [hrew1, hrew2, hrew3, mul_pow, ← pow_mul]; ring

/-- Summability of the $\rho$-polygonal series $S_\rho^{(1)}(q)$ for $\rho \ge 3$ and
$\|q\| < 1$. -/
theorem summable_polygonalSeries {ρ : ℕ} (hρ : 3 ≤ ρ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ polygonalExp ρ n := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun n ↦ ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le ((le_tri n).trans (tri_le_polygonalExp hρ n))

/-- Summability of the Rogers--Fine alternative series terms `polygonalAltTerm ρ q` for
$\rho \ge 3$ and $\|q\| < 1$. -/
theorem summable_polygonalAltTerm {ρ : ℕ} (hρ : 3 ≤ ρ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (polygonalAltTerm ρ q) := by
  have hq2 : ‖q ^ (2 * ρ - 4)‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
  have hq1 : ‖-q‖ < 1 := by simpa using hq
  have hb : ∀ k : ℕ, (-q ^ (ρ - 1)) * (q ^ (2 * ρ - 4)) ^ k ≠ 1 := by
    intro k hk
    have hlt : ‖(-q ^ (ρ - 1)) * (q ^ (2 * ρ - 4)) ^ k‖ < 1 := by
      have h1 : ‖q ^ (ρ - 1)‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
      calc ‖(-q ^ (ρ - 1)) * (q ^ (2 * ρ - 4)) ^ k‖
          = ‖q ^ (ρ - 1)‖ * ‖q ^ (2 * ρ - 4)‖ ^ k := by
            rw [norm_mul, norm_neg, norm_pow (q ^ (2 * ρ - 4))]
        _ ≤ ‖q ^ (ρ - 1)‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq2.le) (norm_nonneg _)
        _ < 1 := by simpa using h1
    rw [hk, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hs := QCalculus.summable_rogersFine_lhs' (-q) hq2 hq1 hb
  refine hs.congr fun n ↦ ?_
  rw [polygonalAltTerm_def, neg_eq_neg_one_mul q, mul_pow]
  ring

/-- Summability of the inverted $p$-series terms `polygonalInvTerm ρ p` for $\rho \ge 4$ and
$\|p\| < 1$. -/
theorem summable_polygonalInvTerm {ρ : ℕ} (hρ : 4 ≤ ρ) {p : 𝕜} (hp : ‖p‖ < 1) :
    Summable (polygonalInvTerm ρ p) := by
  have hp2 : ‖p ^ (2 * ρ - 4)‖ < 1 := norm_pow_lt_one_of_pos hp (by omega)
  have ht : ‖-(p ^ (ρ - 3))‖ < 1 := by
    rw [norm_neg]; exact norm_pow_lt_one_of_pos hp (by omega)
  have hb : ∀ k : ℕ, (-p ^ (ρ - 1)) * (p ^ (2 * ρ - 4)) ^ k ≠ 1 := by
    intro k hk
    have hlt : ‖(-p ^ (ρ - 1)) * (p ^ (2 * ρ - 4)) ^ k‖ < 1 := by
      have h1 : ‖p ^ (ρ - 1)‖ < 1 := norm_pow_lt_one_of_pos hp (by omega)
      calc ‖(-p ^ (ρ - 1)) * (p ^ (2 * ρ - 4)) ^ k‖
          = ‖p ^ (ρ - 1)‖ * ‖p ^ (2 * ρ - 4)‖ ^ k := by
            rw [norm_mul, norm_neg, norm_pow (p ^ (2 * ρ - 4))]
        _ ≤ ‖p ^ (ρ - 1)‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hp2.le) (norm_nonneg _)
        _ < 1 := by simpa using h1
    rw [hk, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hs := QCalculus.summable_rogersFine_lhs' (-p) hp2 ht hb
  refine hs.congr fun n ↦ ?_
  rw [polygonalInvTerm_def, neg_eq_neg_one_mul (p ^ (ρ - 3)), mul_pow, ← pow_mul]
  ring

omit [CompleteSpace 𝕜] in
/-- Termwise $p = q^{-1}$ inversion identity between `polygonalAltTerm` and `polygonalInvTerm`,
valid for all $\rho \ge 3$, $q \ne 0$, and $n \in \mathbb{N}$. -/
theorem polygonalAltTerm_eq_invTerm {ρ : ℕ} (hρ : 3 ≤ ρ) {q : 𝕜} (hq : q ≠ 0) (n : ℕ) :
    polygonalAltTerm ρ q n = polygonalInvTerm ρ q⁻¹ n := by
  rw [polygonalAltTerm_def, polygonalInvTerm_def]
  have hnum : TauCeti.qPochhammer (-q) (q ^ (2 * ρ - 4)) n =
      (∏ k ∈ Finset.range n, q ^ (1 + (2 * ρ - 4) * k)) *
        TauCeti.qPochhammer (-q⁻¹) ((q⁻¹) ^ (2 * ρ - 4)) n := by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hfac : q ^ (1 + (2 * ρ - 4) * k) * (q⁻¹ * (q⁻¹) ^ ((2 * ρ - 4) * k)) = 1 := by
      have h1 : q⁻¹ * (q⁻¹) ^ ((2 * ρ - 4) * k) = (q ^ (1 + (2 * ρ - 4) * k))⁻¹ := by
        rw [pow_add, pow_one, mul_inv, inv_pow, mul_comm]
      rw [h1, mul_inv_cancel₀ (pow_ne_zero _ hq)]
    have hpow1 : q * q ^ ((2 * ρ - 4) * k) = q ^ (1 + (2 * ρ - 4) * k) := by
      rw [pow_add, pow_one]
    rw [← pow_mul, ← pow_mul, neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add,
      mul_add, mul_one, hfac, hpow1, add_comm]
  have hden : TauCeti.qPochhammer (-q ^ (ρ - 1)) (q ^ (2 * ρ - 4)) n =
      (∏ k ∈ Finset.range n, q ^ ((ρ - 1) + (2 * ρ - 4) * k)) *
        TauCeti.qPochhammer (-(q⁻¹) ^ (ρ - 1)) ((q⁻¹) ^ (2 * ρ - 4)) n := by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_mul, neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add,
      mul_add, mul_one, ← pow_add, inv_pow, inv_pow, ← mul_inv, ← pow_add,
      mul_inv_cancel₀ (pow_ne_zero _ hq), add_comm]
  have hrat : q ^ n * ((∏ k ∈ Finset.range n, q ^ (1 + (2 * ρ - 4) * k)) /
        (∏ k ∈ Finset.range n, q ^ ((ρ - 1) + (2 * ρ - 4) * k))) = (q⁻¹) ^ ((ρ - 3) * n) := by
    have hqn : q ^ n = ∏ _k ∈ Finset.range n, q := by simp
    have hpn : (q⁻¹) ^ ((ρ - 3) * n) = ∏ _k ∈ Finset.range n, (q⁻¹) ^ (ρ - 3) := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul]
    rw [hqn, hpn, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hexp : (ρ - 1) + (2 * ρ - 4) * k = (1 + (1 + (2 * ρ - 4) * k)) + (ρ - 3) := by omega
    have hden_eq : q ^ ((ρ - 1) + (2 * ρ - 4) * k) =
        (q * q ^ (1 + (2 * ρ - 4) * k)) * q ^ (ρ - 3) := by
      rw [hexp, pow_add, pow_add q 1 (1 + (2 * ρ - 4) * k), pow_one]
    rw [hden_eq, mul_div_assoc', inv_pow, div_mul_eq_div_div,
      div_self (mul_ne_zero hq (pow_ne_zero _ hq)), one_div]
  rw [hnum, hden, mul_div_mul_comm, mul_assoc ((-1 : 𝕜) ^ n), ← mul_assoc (q ^ n), hrat,
    ← mul_assoc]

/-- Splitting the $n = 0$ term out of `polygonalAltSeries ρ q` for $\rho \ge 3$ and $\|q\| < 1$. -/
theorem polygonalAltSeries_eq_one_add {ρ : ℕ} (hρ : 3 ≤ ρ) {q : 𝕜} (hq : ‖q‖ < 1) :
    polygonalAltSeries ρ q = 1 + ∑' n : ℕ, polygonalAltTerm ρ q (n + 1) := by
  rw [polygonalAltSeries_def, (summable_polygonalAltTerm hρ hq).tsum_eq_zero_add,
    polygonalAltTerm_zero]

/-- Splitting the $n = 0$ term out of `polygonalInvSeries ρ p` for $\rho \ge 4$ and $\|p\| < 1$. -/
theorem polygonalInvSeries_eq_one_add {ρ : ℕ} (hρ : 4 ≤ ρ) {p : 𝕜} (hp : ‖p‖ < 1) :
    polygonalInvSeries ρ p = 1 + ∑' n : ℕ, polygonalInvTerm ρ p (n + 1) := by
  rw [polygonalInvSeries_def, (summable_polygonalInvTerm hρ hp).tsum_eq_zero_add,
    polygonalInvTerm_zero]

/-- Interior Rogers--Fine representation of the $\rho$-polygonal series: for $\rho \ge 3$ and
$\|q\| < 1$,
$S_\rho^{(1)}(q) =
\sum_{n=0}^\infty (-1)^n q^n \frac{(-q; q^{2\rho-4})_n}{(-q^{\rho-1}; q^{2\rho-4})_n}$. -/
theorem theorem_1_lt_one {ρ : ℕ} (hρ : 3 ≤ ρ) {q : 𝕜} (hq : ‖q‖ < 1) :
    polygonalSeries ρ q = polygonalAltSeries ρ q := by
  have ha : 1 ≤ ρ - 2 := by omega
  have hba : ρ - 3 ≤ ρ - 2 := by omega
  have hab : (ρ - 2) - (ρ - 3) = 1 := by omega
  have h2a : 2 * (ρ - 2) = 2 * ρ - 4 := by omega
  have h2ab : 2 * (ρ - 2) - (ρ - 3) = ρ - 1 := by omega
  have hxb : ‖(-1 : 𝕜) * q ^ ((ρ - 2) - (ρ - 3))‖ < 1 := by
    rw [hab, pow_one, norm_mul, norm_neg, norm_one, one_mul]; exact hq
  have hrf := rogersFine_scaled (x := (-1 : 𝕜)) hq ha hba hxb
  rw [polygonalSeries_def, polygonalAltSeries_def]
  calc (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ polygonalExp ρ n)
      = ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ ((ρ - 2) * (n * (n + 1) / 2) - n * (ρ - 3)) := by
        refine tsum_congr fun n ↦ ?_
        have hsc := polygonalExp_eq_scaled hρ n
        have hsub : polygonalExp ρ n = (ρ - 2) * (n * (n + 1) / 2) - n * (ρ - 3) := by omega
        rw [hsub]
    _ = ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (((ρ - 2) - (ρ - 3)) * n) *
          (TauCeti.qPochhammer ((-1 : 𝕜) * q ^ ((ρ - 2) - (ρ - 3))) (q ^ (2 * (ρ - 2))) n /
            TauCeti.qPochhammer ((-1 : 𝕜) * q ^ (2 * (ρ - 2) - (ρ - 3)))
              (q ^ (2 * (ρ - 2))) n) :=
        hrf
    _ = ∑' n : ℕ, polygonalAltTerm ρ q n := by
        refine tsum_congr fun n ↦ ?_
        rw [polygonalAltTerm_def, hab, h2ab, h2a, one_mul, pow_one, neg_one_mul, neg_one_mul]

/-- Summability of `polygonalAltTerm ρ q` in the exterior domain $\|q\| > 1$ for $\rho \ge 4$. -/
theorem summable_polygonalAltTerm_of_one_lt_norm {ρ : ℕ} (hρ : 4 ≤ ρ) {q : 𝕜} (hq : 1 < ‖q‖) :
    Summable (polygonalAltTerm ρ q) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqinv : ‖q⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hq
  refine (summable_polygonalInvTerm hρ hqinv).congr fun n ↦ ?_
  exact (polygonalAltTerm_eq_invTerm (by omega) hq0 n).symm

omit [CompleteSpace 𝕜] in
/-- Exterior representation of the Rogers--Fine alternative series: for $\rho \ge 4$ and
$\|q\| > 1$, `polygonalAltSeries ρ q` equals the inverted $p = q^{-1}$ series. -/
theorem theorem_1_gt_one {ρ : ℕ} (hρ : 4 ≤ ρ) {q : 𝕜} (hq : 1 < ‖q‖) :
    polygonalAltSeries ρ q = polygonalInvSeries ρ q⁻¹ := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  rw [polygonalAltSeries_def, polygonalInvSeries_def]
  exact tsum_congr fun n ↦ polygonalAltTerm_eq_invTerm (by omega) hq0 n

/-- Splitting the $n = 0$ term out of `polygonalAltSeries ρ q` in the exterior domain $\|q\| > 1$
for $\rho \ge 4$. -/
theorem polygonalAltSeries_eq_one_add_of_one_lt_norm {ρ : ℕ} (hρ : 4 ≤ ρ) {q : 𝕜} (hq : 1 < ‖q‖) :
    polygonalAltSeries ρ q = 1 + ∑' n : ℕ, polygonalAltTerm ρ q (n + 1) := by
  rw [polygonalAltSeries_def, (summable_polygonalAltTerm_of_one_lt_norm hρ hq).tsum_eq_zero_add,
    polygonalAltTerm_zero]

/-- Explicit specialization of the polygonal Rogers--Fine identity to the trigonal case $\rho = 3$:
the interior representation for $\|q\| < 1$ together with the termwise $p = q^{-1}$ inversion
formula for $q \ne 0$. -/
theorem theorem_1_trigonal :
    (∀ q : 𝕜, ‖q‖ < 1 →
      polygonalSeries 3 q =
        1 + ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ (n + 1) *
          (TauCeti.qPochhammer (-q) (q ^ 2) (n + 1) /
            TauCeti.qPochhammer (-q ^ 2) (q ^ 2) (n + 1))) ∧
      (∀ q : 𝕜, q ≠ 0 → ∀ n : ℕ,
        polygonalAltTerm 3 q n = (-1 : 𝕜) ^ n * trigonalProdFactor q⁻¹ n) := by
  refine ⟨fun q hq ↦ ?_, fun q hq n ↦ ?_⟩
  · rw [theorem_1_lt_one (by decide) hq, polygonalAltSeries_eq_one_add (by decide) hq]
    congr 1
    exact tsum_congr fun n ↦ by rw [polygonalAltTerm_def]
  · rw [polygonalAltTerm_eq_invTerm (by decide) hq n, polygonalInvTerm_def, trigonalProdFactor_def]
    simp

end CompleteNormedField

/-! ### 3. Analyticity on the Interior and Exterior Disks -/

private lemma differentiable_finset_range_prod (f : ℕ → ℂ → ℂ)
    (hf : ∀ k : ℕ, Differentiable ℂ (f k)) (n : ℕ) :
    Differentiable ℂ fun w : ℂ ↦ ∏ k ∈ Finset.range n, f k w := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hfun : (fun w : ℂ ↦ ∏ k ∈ Finset.range (m + 1), f k w) =
        fun w : ℂ ↦ (∏ k ∈ Finset.range m, f k w) * f m w :=
      funext fun w ↦ Finset.prod_range_succ (fun k ↦ f k w) m
    rw [hfun]
    exact ih.mul (hf m)

/-- Analyticity of $S_\rho^{(1)}(q)$ on the open unit disk $\{q \in \mathbb{C} \mid \|q\| < 1\}$
for every $\rho \ge 3$. -/
theorem analyticOnNhd_polygonalSeries {ρ : ℕ} (hρ : 3 ≤ ρ) :
    AnalyticOnNhd ℂ (polygonalSeries ρ) {q : ℂ | ‖q‖ < 1} := by
  have hopen : IsOpen {q : ℂ | ‖q‖ < 1} := isOpen_lt continuous_norm continuous_const
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro q hq
  have hq' : ‖q‖ < 1 := hq
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith [norm_nonneg q]
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hqr : q ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith
  have hdiff_ball : DifferentiableOn ℂ (polygonalSeries ρ) (Metric.ball (0 : ℂ) r) := by
    have hfun : polygonalSeries ρ = fun w : ℂ ↦ ∑' n : ℕ, (-1 : ℂ) ^ n * w ^ polygonalExp ρ n :=
      funext fun w ↦ polygonalSeries_def ρ w
    rw [hfun]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_geometric_of_lt_one hr0 hr1) (fun n ↦ ?_) Metric.isOpen_ball (fun n w hw ↦ ?_)
    · exact ((differentiable_pow (polygonalExp ρ n)).const_mul _).differentiableOn
    · rw [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      calc ‖w‖ ^ polygonalExp ρ n ≤ r ^ polygonalExp ρ n := by gcongr
        _ ≤ r ^ n := pow_le_pow_of_le_one hr0 hr1.le ((le_tri n).trans (tri_le_polygonalExp hρ n))
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hqr)).differentiableWithinAt

/-- Analyticity of the inverted series `polygonalInvSeries ρ` on the open unit disk
$\{p \in \mathbb{C} \mid \|p\| < 1\}$ for every $\rho \ge 4$. -/
theorem analyticOnNhd_polygonalInvSeries {ρ : ℕ} (hρ : 4 ≤ ρ) :
    AnalyticOnNhd ℂ (polygonalInvSeries ρ) {p : ℂ | ‖p‖ < 1} := by
  have hopen : IsOpen {p : ℂ | ‖p‖ < 1} := isOpen_lt continuous_norm continuous_const
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro p hp
  have hp' : ‖p‖ < 1 := hp
  let r : ℝ := (‖p‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith [norm_nonneg p]
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hpr : p ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith
  have hr_num : r ^ (ρ - 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hr_step : r ^ (2 * ρ - 4) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hr_pref : r ^ (ρ - 3) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hden_pos : 0 < TauCeti.qPochhammerInf (r ^ (ρ - 1)) (r ^ (2 * ρ - 4)) :=
    (qPochhammerInf_pos_and_le_norm_qPochhammer (a := (0 : ℂ)) (q := (0 : ℂ))
      (pow_nonneg hr0 _) hr_num (pow_nonneg hr0 _) hr_step
      (by simp [pow_nonneg hr0]) (by simp [pow_nonneg hr0]) 0).1
  let C : ℝ := Real.exp (r / (1 - r ^ (2 * ρ - 4))) /
    TauCeti.qPochhammerInf (r ^ (ρ - 1)) (r ^ (2 * ρ - 4))
  have hdiff_ball : DifferentiableOn ℂ (polygonalInvSeries ρ) (Metric.ball (0 : ℂ) r) := by
    have hfun : polygonalInvSeries ρ = fun w : ℂ ↦ ∑' n : ℕ, polygonalInvTerm ρ w n :=
      funext fun w ↦ polygonalInvSeries_def ρ w
    rw [hfun]
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one (pow_nonneg hr0 _) hr_pref).mul_left C)
      (fun n ↦ ?_) Metric.isOpen_ball (fun n w hw ↦ ?_)
    · have hterm : (fun w : ℂ ↦ polygonalInvTerm ρ w n) =
          fun w : ℂ ↦ (-1 : ℂ) ^ n * w ^ ((ρ - 3) * n) *
            ((∏ k ∈ Finset.range n, (1 - (-w) * (w ^ (2 * ρ - 4)) ^ k)) /
              (∏ k ∈ Finset.range n, (1 - (-w ^ (ρ - 1)) * (w ^ (2 * ρ - 4)) ^ k))) := by
        funext w
        rw [polygonalInvTerm_def, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
      rw [hterm]
      have hd1 : DifferentiableOn ℂ (fun w : ℂ ↦ (-1 : ℂ) ^ n * w ^ ((ρ - 3) * n))
          (Metric.ball (0 : ℂ) r) :=
        ((differentiable_pow _).const_mul _).differentiableOn
      have hd2 : DifferentiableOn ℂ
          (fun w : ℂ ↦ ∏ k ∈ Finset.range n, (1 - (-w) * (w ^ (2 * ρ - 4)) ^ k))
          (Metric.ball (0 : ℂ) r) :=
        (differentiable_finset_range_prod _ (fun k ↦
          (differentiable_const 1).sub
            (differentiable_id.neg.mul ((differentiable_pow _).pow k))) n).differentiableOn
      have hd3 : DifferentiableOn ℂ
          (fun w : ℂ ↦ ∏ k ∈ Finset.range n, (1 - (-w ^ (ρ - 1)) * (w ^ (2 * ρ - 4)) ^ k))
          (Metric.ball (0 : ℂ) r) :=
        (differentiable_finset_range_prod _ (fun k ↦
          (differentiable_const 1).sub
            ((differentiable_pow _).neg.mul ((differentiable_pow _).pow k))) n).differentiableOn
      refine hd1.mul (hd2.div hd3 fun w hw ↦ ?_)
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [← TauCeti.qPochhammer_def, TauCeti.qPochhammer_ne_zero_iff]
      intro k _ hk
      have hlt : ‖(-w ^ (ρ - 1)) * (w ^ (2 * ρ - 4)) ^ k‖ < 1 := by
        rw [norm_mul, norm_neg, norm_pow, norm_pow, norm_pow]
        calc ‖w‖ ^ (ρ - 1) * (‖w‖ ^ (2 * ρ - 4)) ^ k
            ≤ r ^ (ρ - 1) * (r ^ (2 * ρ - 4)) ^ k := by gcongr
          _ ≤ r ^ (ρ - 1) * 1 := by gcongr; exact pow_le_one₀ (pow_nonneg hr0 _) hr_step.le
          _ < 1 := by simpa using hr_num
      rw [hk, norm_one] at hlt
      exact lt_irrefl 1 hlt
    · rw [Metric.mem_ball, dist_zero_right] at hw
      rw [polygonalInvTerm_def, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, norm_pow]
      have hnum_le : ‖TauCeti.qPochhammer (-w) (w ^ (2 * ρ - 4)) n‖ ≤
          Real.exp (r / (1 - r ^ (2 * ρ - 4))) :=
        norm_qPochhammer_le_exp (pow_nonneg hr0 _) hr_step
          (by rw [norm_neg]; exact hw.le) (by rw [norm_pow]; gcongr) n
      have hden_ge : TauCeti.qPochhammerInf (r ^ (ρ - 1)) (r ^ (2 * ρ - 4)) ≤
          ‖TauCeti.qPochhammer (-w ^ (ρ - 1)) (w ^ (2 * ρ - 4)) n‖ :=
        (qPochhammerInf_pos_and_le_norm_qPochhammer (pow_nonneg hr0 _) hr_num
          (pow_nonneg hr0 _) hr_step (by rw [norm_neg, norm_pow]; gcongr)
          (by rw [norm_pow]; gcongr) n).2
      have hdiv_le : ‖TauCeti.qPochhammer (-w) (w ^ (2 * ρ - 4)) n‖ /
          ‖TauCeti.qPochhammer (-w ^ (ρ - 1)) (w ^ (2 * ρ - 4)) n‖ ≤ C := by
        dsimp only [C]
        exact div_le_div₀ (Real.exp_nonneg _) hnum_le hden_pos hden_ge
      have hpow_le : ‖w‖ ^ ((ρ - 3) * n) ≤ (r ^ (ρ - 3)) ^ n := by
        rw [pow_mul]; gcongr
      calc ‖w‖ ^ ((ρ - 3) * n) *
              (‖TauCeti.qPochhammer (-w) (w ^ (2 * ρ - 4)) n‖ /
                ‖TauCeti.qPochhammer (-w ^ (ρ - 1)) (w ^ (2 * ρ - 4)) n‖)
          ≤ (r ^ (ρ - 3)) ^ n * C :=
            mul_le_mul hpow_le hdiv_le (div_nonneg (norm_nonneg _) (norm_nonneg _))
              (pow_nonneg (pow_nonneg hr0 _) n)
        _ = C * (r ^ (ρ - 3)) ^ n := mul_comm _ _
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hpr)).differentiableWithinAt

/-- Analyticity of `polygonalAltSeries ρ` on the exterior domain
$\{q \in \mathbb{C} \mid 1 < \|q\|\}$ for every $\rho \ge 4$. -/
theorem analyticOnNhd_polygonalAltSeries_gt_one {ρ : ℕ} (hρ : 4 ≤ ρ) :
    AnalyticOnNhd ℂ (polygonalAltSeries ρ) {q : ℂ | 1 < ‖q‖} := by
  have hopen : IsOpen {q : ℂ | 1 < ‖q‖} := isOpen_lt continuous_const continuous_norm
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  have hinv_diff : DifferentiableOn ℂ (fun q : ℂ ↦ polygonalInvSeries ρ q⁻¹) {q : ℂ | 1 < ‖q‖} := by
    have hD := (analyticOnNhd_polygonalInvSeries hρ).differentiableOn
    refine hD.comp (differentiableOn_inv.mono fun q hq ↦ ?_) fun q hq ↦ ?_
    · exact norm_pos_iff.mp (zero_lt_one.trans hq)
    · change ‖q⁻¹‖ < 1
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hq
  exact hinv_diff.congr fun q hq ↦ theorem_1_gt_one hρ hq

/-! ### 4. Trigonal ($\rho = 3$) Oscillation and Cesàro Limit -/

section TrigonalAnalysis

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Infinite-product representation of $Q_\infty(p)$:
$Q_\infty(p) = \prod_{n=0}^\infty \frac{1 + p^{2n+1}}{1 + p^{2n+2}}$ for $\|p\| < 1$. -/
theorem hasProd_trigonalQInf {p : 𝕜} (hp : ‖p‖ < 1) :
    HasProd (fun n : ℕ ↦ (1 + p ^ (2 * n + 1)) / (1 + p ^ (2 * n + 2))) (trigonalQInf p) := by
  have hp2 : ‖p ^ 2‖ < 1 := norm_pow_lt_one_of_pos hp (by decide)
  have hm1 : Multipliable fun n : ℕ ↦ 1 - (p ^ 2) ^ (n + 1) * (-p) :=
    TauCeti.multipliable_one_sub_pow_mul hp2 (-p)
  have hm2 : Multipliable fun n : ℕ ↦ 1 - (p ^ 2) ^ (n + 1) * (-p ^ 2) :=
    TauCeti.multipliable_one_sub_pow_mul hp2 (-p ^ 2)
  have hnum : HasProd (fun n : ℕ ↦ 1 + p ^ (2 * n + 1)) (TauCeti.qPochhammerInf (-p) (p ^ 2)) := by
    rw [TauCeti.qPochhammerInf_def]
    have hshift : HasProd (fun n : ℕ ↦ 1 + p ^ (2 * (n + 1) + 1))
        (∏' n : ℕ, (1 - (p ^ 2) ^ (n + 1) * (-p))) := by
      convert hm1.hasProd using 1
      funext n
      rw [← pow_mul, mul_neg, sub_neg_eq_add, ← pow_succ]
    have h0 : (1 - (-p)) = 1 + p ^ (2 * 0 + 1) := by ring
    rw [h0]
    exact hshift.zero_mul
  have hden : HasProd (fun n : ℕ ↦ 1 + p ^ (2 * n + 2))
      (TauCeti.qPochhammerInf (-p ^ 2) (p ^ 2)) := by
    rw [TauCeti.qPochhammerInf_def]
    have hshift : HasProd (fun n : ℕ ↦ 1 + p ^ (2 * (n + 1) + 2))
        (∏' n : ℕ, (1 - (p ^ 2) ^ (n + 1) * (-p ^ 2))) := by
      convert hm2.hasProd using 1
      funext n
      rw [← pow_mul, mul_neg, sub_neg_eq_add, ← pow_add]
    have h0 : (1 - (-p ^ 2)) = 1 + p ^ (2 * 0 + 2) := by ring
    rw [h0]
    exact hshift.zero_mul
  have hden_ne : TauCeti.qPochhammerInf (-p ^ 2) (p ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hp2 (by rw [norm_neg]; exact hp2)
  rw [trigonalQInf_def]
  exact hnum.div₀ hden hden_ne

/-- `tprod` form of $Q_\infty(p) = \prod_{n=0}^\infty \frac{1 + p^{2n+1}}{1 + p^{2n+2}}$. -/
theorem trigonalQInf_eq_tprod {p : 𝕜} (hp : ‖p‖ < 1) :
    trigonalQInf p = ∏' n : ℕ, ((1 + p ^ (2 * n + 1)) / (1 + p ^ (2 * n + 2))) :=
  (hasProd_trigonalQInf hp).tprod_eq.symm

/-- Convergence of the finite product ratios `trigonalProdFactor p n` to `trigonalQInf p`. -/
theorem tendsto_trigonalProdFactor {p : 𝕜} (hp : ‖p‖ < 1) :
    Tendsto (trigonalProdFactor p) atTop (𝓝 (trigonalQInf p)) := by
  have hp2 : ‖p ^ 2‖ < 1 := norm_pow_lt_one_of_pos hp (by decide)
  have h1 := TauCeti.tendsto_qPochhammer hp2 (-p)
  have h2 := TauCeti.tendsto_qPochhammer hp2 (-p ^ 2)
  have hne : TauCeti.qPochhammerInf (-p ^ 2) (p ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hp2 (by rw [norm_neg]; exact hp2)
  have hfun : trigonalProdFactor p =
      fun n ↦ TauCeti.qPochhammer (-p) (p ^ 2) n / TauCeti.qPochhammer (-p ^ 2) (p ^ 2) n :=
    funext fun n ↦ trigonalProdFactor_def p n
  rw [hfun, trigonalQInf_def]
  exact h1.div h2 hne

omit [CompleteSpace 𝕜] in
private lemma norm_qPochhammerInf_sub_one_le {q w : 𝕜} (hq : ‖q‖ < 1)
    (hw : ‖q‖ * ‖w‖ / (1 - ‖q‖) ≤ 1 / 2) :
    ‖TauCeti.qPochhammerInf w q - 1‖ ≤ (2 * ‖q‖ / (1 - ‖q‖) + Real.exp (1 / 2)) * ‖w‖ := by
  set P := ∏' n : ℕ, (1 - q ^ (n + 1) * w)
  have hdecomp : TauCeti.qPochhammerInf w q - 1 = (P - 1) - w * P := by
    rw [TauCeti.qPochhammerInf_def]; ring
  have hP_le : ‖P‖ ≤ Real.exp (1 / 2) :=
    (TauCeti.norm_tprod_one_sub_pow_mul_le hq w).trans (Real.exp_le_exp.mpr hw)
  have hP1_le : ‖P - 1‖ ≤ 2 * (‖q‖ * ‖w‖ / (1 - ‖q‖)) :=
    (TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hq w).trans
      (exp_sub_one_le_two_mul
        (div_nonneg (mul_nonneg (norm_nonneg q) (norm_nonneg w)) (by linarith)) hw)
  rw [hdecomp]
  calc ‖(P - 1) - w * P‖ ≤ ‖P - 1‖ + ‖w * P‖ := norm_sub_le _ _
    _ = ‖P - 1‖ + ‖w‖ * ‖P‖ := by rw [norm_mul]
    _ ≤ 2 * (‖q‖ * ‖w‖ / (1 - ‖q‖)) + ‖w‖ * Real.exp (1 / 2) := by gcongr
    _ = (2 * ‖q‖ / (1 - ‖q‖) + Real.exp (1 / 2)) * ‖w‖ := by ring

/-- Geometric decay and absolute summability of `trigonalProdFactor p n - trigonalQInf p`
for $\|p\| < 1$. -/
theorem summable_trigonalProdFactor_sub {p : 𝕜} (hp : ‖p‖ < 1) :
    Summable fun n : ℕ ↦ ‖trigonalProdFactor p n - trigonalQInf p‖ := by
  have hp2 : ‖p ^ 2‖ < 1 := norm_pow_lt_one_of_pos hp (by decide)
  have hden_ne : TauCeti.qPochhammerInf (-p ^ 2) (p ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hp2 (by rw [norm_neg]; exact hp2)
  set U : ℕ → 𝕜 := fun n ↦ TauCeti.qPochhammerInf (-p * (p ^ 2) ^ n) (p ^ 2)
  set V : ℕ → 𝕜 := fun n ↦ TauCeti.qPochhammerInf (-p ^ 2 * (p ^ 2) ^ n) (p ^ 2)
  have hU_arg : Tendsto (fun n : ℕ ↦ -p * (p ^ 2) ^ n) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -p)).mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp2)
    rwa [mul_zero] at h
  have hV_arg : Tendsto (fun n : ℕ ↦ -p ^ 2 * (p ^ 2) ^ n) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -p ^ 2)).mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp2)
    rwa [mul_zero] at h
  have hU_lim : Tendsto U atTop (𝓝 1) := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hp2 hU_arg
  have hV_lim : Tendsto V atTop (𝓝 1) := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hp2 hV_arg
  have hratio_lim : Tendsto (fun n : ℕ ↦ trigonalProdFactor p n / V n) atTop
      (𝓝 (trigonalQInf p / 1)) :=
    (tendsto_trigonalProdFactor hp).div hV_lim one_ne_zero
  have hratio_bdd : ∀ᶠ n : ℕ in atTop, ‖trigonalProdFactor p n / V n‖ ≤ ‖trigonalQInf p‖ + 1 := by
    have hnorm := hratio_lim.norm
    rw [div_one] at hnorm
    exact hnorm.eventually (ge_mem_nhds (by linarith))
  have hU_small : ∀ᶠ n : ℕ in atTop,
      ‖p ^ 2‖ * ‖-p * (p ^ 2) ^ n‖ / (1 - ‖p ^ 2‖) ≤ 1 / 2 := by
    have hlim0 :
        Tendsto (fun n : ℕ ↦ ‖p ^ 2‖ * ‖-p * (p ^ 2) ^ n‖ / (1 - ‖p ^ 2‖)) atTop (𝓝 0) := by
      have hw : Tendsto (fun n : ℕ ↦ ‖-p * (p ^ 2) ^ n‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hU_arg.norm
      have hmul := (hw.const_mul ‖p ^ 2‖).div_const (1 - ‖p ^ 2‖)
      rwa [mul_zero, zero_div] at hmul
    exact hlim0.eventually (ge_mem_nhds (by norm_num))
  have hV_small : ∀ᶠ n : ℕ in atTop,
      ‖p ^ 2‖ * ‖-p ^ 2 * (p ^ 2) ^ n‖ / (1 - ‖p ^ 2‖) ≤ 1 / 2 := by
    have hlim0 :
        Tendsto (fun n : ℕ ↦ ‖p ^ 2‖ * ‖-p ^ 2 * (p ^ 2) ^ n‖ / (1 - ‖p ^ 2‖)) atTop (𝓝 0) := by
      have hw : Tendsto (fun n : ℕ ↦ ‖-p ^ 2 * (p ^ 2) ^ n‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hV_arg.norm
      have hmul := (hw.const_mul ‖p ^ 2‖).div_const (1 - ‖p ^ 2‖)
      rwa [mul_zero, zero_div] at hmul
    exact hlim0.eventually (ge_mem_nhds (by norm_num))
  let K : ℝ := 2 * ‖p ^ 2‖ / (1 - ‖p ^ 2‖) + Real.exp (1 / 2)
  let M : ℝ := (‖trigonalQInf p‖ + 1) * K * (‖p‖ + ‖p ^ 2‖)
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (norm_nonneg (p ^ 2)) hp2).mul_left M) ?_
  filter_upwards [hratio_bdd, hU_small, hV_small] with n hrb hUs hVs
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hfac1 : TauCeti.qPochhammerInf (-p) (p ^ 2) =
      TauCeti.qPochhammer (-p) (p ^ 2) n * U n :=
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hp2 (-p) n
  have hfac2 : TauCeti.qPochhammerInf (-p ^ 2) (p ^ 2) =
      TauCeti.qPochhammer (-p ^ 2) (p ^ 2) n * V n :=
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hp2 (-p ^ 2) n
  have hVn : V n ≠ 0 := right_ne_zero_of_mul (hfac2 ▸ hden_ne)
  have hBn : TauCeti.qPochhammer (-p ^ 2) (p ^ 2) n ≠ 0 :=
    left_ne_zero_of_mul (hfac2 ▸ hden_ne)
  have hdiff : trigonalProdFactor p n - trigonalQInf p =
      (trigonalProdFactor p n / V n) * ((V n - 1) - (U n - 1)) := by
    rw [trigonalProdFactor_def, trigonalQInf_def, hfac1, hfac2]
    field_simp [hBn, hVn]
    ring
  have hU_bd : ‖U n - 1‖ ≤ K * (‖p‖ * ‖p ^ 2‖ ^ n) := by
    simpa only [K, norm_mul, norm_neg, norm_pow] using norm_qPochhammerInf_sub_one_le hp2 hUs
  have hV_bd : ‖V n - 1‖ ≤ K * (‖p ^ 2‖ * ‖p ^ 2‖ ^ n) := by
    simpa only [K, norm_mul, norm_neg, norm_pow] using norm_qPochhammerInf_sub_one_le hp2 hVs
  rw [hdiff, norm_mul]
  have hsub_le : ‖(V n - 1) - (U n - 1)‖ ≤ K * (‖p‖ + ‖p ^ 2‖) * ‖p ^ 2‖ ^ n := calc
    ‖(V n - 1) - (U n - 1)‖ ≤ ‖V n - 1‖ + ‖U n - 1‖ := norm_sub_le _ _
    _ ≤ K * (‖p ^ 2‖ * ‖p ^ 2‖ ^ n) + K * (‖p‖ * ‖p ^ 2‖ ^ n) := add_le_add hV_bd hU_bd
    _ = K * (‖p‖ + ‖p ^ 2‖) * ‖p ^ 2‖ ^ n := by ring
  calc ‖trigonalProdFactor p n / V n‖ * ‖(V n - 1) - (U n - 1)‖
      ≤ (‖trigonalQInf p‖ + 1) * (K * (‖p‖ + ‖p ^ 2‖) * ‖p ^ 2‖ ^ n) :=
        mul_le_mul hrb hsub_le (norm_nonneg _) (by positivity)
    _ = M * ‖p ^ 2‖ ^ n := by dsimp only [M]; ring

omit [CompleteSpace 𝕜] in
private lemma sum_neg_one_pow_range_even (k : ℕ) :
    (∑ n ∈ Finset.range (2 * k + 1), (-1 : 𝕜) ^ n) = 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have hodd : (-1 : 𝕜) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have heven : (-1 : 𝕜) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
    rw [hodd, heven]; ring

omit [CompleteSpace 𝕜] in
private lemma sum_neg_one_pow_range_odd (k : ℕ) :
    (∑ n ∈ Finset.range (2 * k + 2), (-1 : 𝕜) ^ n) = 0 := by
  rw [Finset.sum_range_succ, sum_neg_one_pow_range_even]
  have hodd : (-1 : 𝕜) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hodd]; ring

private lemma summable_trigonal_alt_sub {p : 𝕜} (hp : ‖p‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p) := by
  refine Summable.of_norm ?_
  refine (summable_trigonalProdFactor_sub hp).congr fun n ↦ ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

omit [CompleteSpace 𝕜] in
private lemma trigonalPartialSum_decomp (p : 𝕜) (N : ℕ) :
    trigonalPartialSum p N =
      (∑ n ∈ Finset.range (N + 1), (-1 : 𝕜) ^ n) * trigonalQInf p +
        ∑ n ∈ Finset.range (N + 1), (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p) := by
  rw [trigonalPartialSum_def, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Even partial sums of the trigonal inverted series converge to $L(p) + \frac{1}{2} Q_\infty(p)$
for $\|p\| < 1$. -/
theorem tendsto_trigonalPartialSum_even [CharZero 𝕜] {p : 𝕜} (hp : ‖p‖ < 1) :
    Tendsto (fun k : ℕ ↦ trigonalPartialSum p (2 * k)) atTop
      (𝓝 (trigonalCesaroLimit p + trigonalQInf p / 2)) := by
  have hsum := (summable_trigonal_alt_sub hp).hasSum.tendsto_sum_nat
  have hcomp : Tendsto
      (fun k : ℕ ↦ ∑ n ∈ Finset.range (2 * k + 1),
        (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p))
      atTop (𝓝 (∑' n : ℕ, (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p))) :=
    hsum.comp (tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id)
  have hlim : trigonalQInf p +
      (∑' n : ℕ, (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p)) =
      trigonalCesaroLimit p + trigonalQInf p / 2 := by
    rw [trigonalCesaroLimit_def]; ring
  rw [← hlim]
  refine (tendsto_const_nhds.add hcomp).congr fun k ↦ ?_
  rw [trigonalPartialSum_decomp, sum_neg_one_pow_range_even, one_mul]

/-- Odd partial sums of the trigonal inverted series converge to $L(p) - \frac{1}{2} Q_\infty(p)$
for $\|p\| < 1$. -/
theorem tendsto_trigonalPartialSum_odd {p : 𝕜} (hp : ‖p‖ < 1) :
    Tendsto (fun k : ℕ ↦ trigonalPartialSum p (2 * k + 1)) atTop
      (𝓝 (trigonalCesaroLimit p - trigonalQInf p / 2)) := by
  have hsum := (summable_trigonal_alt_sub hp).hasSum.tendsto_sum_nat
  have hcomp : Tendsto
      (fun k : ℕ ↦ ∑ n ∈ Finset.range (2 * k + 2),
        (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p))
      atTop (𝓝 (∑' n : ℕ, (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p))) :=
    hsum.comp (tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id)
  have hlim : (∑' n : ℕ, (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p)) =
      trigonalCesaroLimit p - trigonalQInf p / 2 := by
    rw [trigonalCesaroLimit_def]; ring
  rw [← hlim]
  refine hcomp.congr fun k ↦ ?_
  rw [trigonalPartialSum_decomp, sum_neg_one_pow_range_odd, zero_mul, zero_add]

/-- Consecutive even-minus-odd partial-sum differences converge to $Q_\infty(p)$ for $\|p\| < 1$. -/
theorem tendsto_trigonalPartialSum_sub {p : 𝕜} (hp : ‖p‖ < 1) :
    Tendsto (fun k : ℕ ↦ trigonalPartialSum p (2 * k) - trigonalPartialSum p (2 * k + 1))
      atTop (𝓝 (trigonalQInf p)) := by
  have hcomp : Tendsto (fun k : ℕ ↦ trigonalProdFactor p (2 * k + 1)) atTop (𝓝 (trigonalQInf p)) :=
    (tendsto_trigonalProdFactor hp).comp (tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id)
  refine hcomp.congr fun k ↦ ?_
  rw [trigonalPartialSum_def, trigonalPartialSum_def]
  have hsplit : (∑ n ∈ Finset.range (2 * k + 1 + 1), (-1 : 𝕜) ^ n * trigonalProdFactor p n) =
      (∑ n ∈ Finset.range (2 * k + 1), (-1 : 𝕜) ^ n * trigonalProdFactor p n) +
        (-1 : 𝕜) ^ (2 * k + 1) * trigonalProdFactor p (2 * k + 1) :=
    Finset.sum_range_succ _ (2 * k + 1)
  have hodd : (-1 : 𝕜) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hsplit, hodd]; ring

/-- Midpoints of consecutive even and odd partial sums converge to the Cesàro limit $L(p)$
for $\|p\| < 1$. -/
theorem tendsto_trigonalPartialSum_midpoint [CharZero 𝕜] {p : 𝕜} (hp : ‖p‖ < 1) :
    Tendsto (fun k : ℕ ↦ (trigonalPartialSum p (2 * k) + trigonalPartialSum p (2 * k + 1)) / 2)
      atTop (𝓝 (trigonalCesaroLimit p)) := by
  have h := ((tendsto_trigonalPartialSum_even hp).add
    (tendsto_trigonalPartialSum_odd hp)).div_const (2 : 𝕜)
  have hlim : (trigonalCesaroLimit p + trigonalQInf p / 2 +
      (trigonalCesaroLimit p - trigonalQInf p / 2)) / 2 = trigonalCesaroLimit p := by ring
  rwa [hlim] at h

/-- Cesàro summability of the trigonal inverted series: the arithmetic means of the partial sums
$S_0(p), \dots, S_{N-1}(p)$ converge to `trigonalCesaroLimit p` for $\|p\| < 1$. -/
theorem tendsto_trigonalPartialSum_cesaro [NormedAlgebra ℝ 𝕜] {p : 𝕜} (hp : ‖p‖ < 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ m ∈ Finset.range N, trigonalPartialSum p m)
      atTop (𝓝 (trigonalCesaroLimit p)) := by
  let u : ℕ → 𝕜 := fun m ↦
    ∑ n ∈ Finset.range (m + 1), (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p)
  have hu_lim : Tendsto u atTop
      (𝓝 (∑' n : ℕ, (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p))) :=
    (summable_trigonal_alt_sub hp).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hu_ces : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ m ∈ Finset.range N, u m) atTop
      (𝓝 (∑' n : ℕ, (-1 : 𝕜) ^ n * (trigonalProdFactor p n - trigonalQInf p))) := by
    have h := Filter.IsRegularMatrix.tendsto_toeplitzTransform (W := Filter.cesaroKernel) hu_lim
    exact h.congr fun N ↦ Filter.toeplitzTransform_cesaroKernel u N
  have heven_count : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range (m + 1), (-1 : 𝕜) ^ n) =
        (((N + 1) / 2 : ℕ) : ℝ) • (1 : 𝕜) := by
    intro N
    induction N with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd M with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hM : M = 2 * k := by omega
        rw [hM, sum_neg_one_pow_range_even]
        have h1 : (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 := by omega
        rw [h1, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      · rw [hk, sum_neg_one_pow_range_odd, add_zero]
        have h1 : (2 * k + 1 + 1 + 1) / 2 = (2 * k + 1 + 1) / 2 := by omega
        rw [h1]
  have hhalf : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (((N + 1) / 2 : ℕ) : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) + (2 * (N : ℝ))⁻¹) atTop (𝓝 (1 / 2 : ℝ)) by
        have h2top : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        have h0 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ))⁻¹) atTop (𝓝 0) :=
          h2top.inv_tendsto_atTop
        simpa only [add_zero] using tendsto_const_nhds.add h0) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hle : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ≤ 2 * ((N + 1) / 2))
      rw [inv_mul_eq_div, le_div_iff₀ hNpos]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hle : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * ((N + 1) / 2) ≤ N + 1)
      have hrhs : (1 / 2 : ℝ) + (2 * (N : ℝ))⁻¹ = ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
        field_simp [hNpos.ne']
      rw [inv_mul_eq_div, hrhs, div_le_div_iff₀ hNpos (by positivity)]
      nlinarith
  have hQ_ces : Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ •
        ∑ m ∈ Finset.range N, (∑ n ∈ Finset.range (m + 1), (-1 : 𝕜) ^ n) * trigonalQInf p)
      atTop (𝓝 (trigonalQInf p / 2)) := by
    have hsmul : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ * (((N + 1) / 2 : ℕ) : ℝ)) • trigonalQInf p)
        atTop (𝓝 ((1 / 2 : ℝ) • trigonalQInf p)) := hhalf.smul_const (trigonalQInf p)
    have hQhalf : (1 / 2 : ℝ) • trigonalQInf p = trigonalQInf p / 2 := by
      rw [Algebra.smul_def, map_div₀, map_one, map_ofNat]
      ring
    rw [hQhalf] at hsmul
    refine hsmul.congr fun N ↦ ?_
    rw [← Finset.sum_mul, heven_count N, smul_mul_assoc, one_mul, smul_smul]
  rw [trigonalCesaroLimit_def]
  refine (hQ_ces.add hu_ces).congr fun N ↦ ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact (trigonalPartialSum_decomp p m).symm

end TrigonalAnalysis

/-! ### 5. Explicit $\rho = 4$ Self-Duality, $\rho = 5$ Case, and $\rho \to \infty$ Limits -/

section SpecialCasesAndLimits

variable {𝕜 : Type*} [NormedField 𝕜]

/-- At $\rho = 4$ (square numbers), the alternative series terms and inverted series terms are
identical. -/
theorem polygonalAltTerm_four_eq_invTerm (q : 𝕜) (n : ℕ) :
    polygonalAltTerm 4 q n = polygonalInvTerm 4 q n := by
  simp [polygonalAltTerm_def, polygonalInvTerm_def]

/-- Self-duality of the square-number alternative series under $q \mapsto q^{-1}$ for every
$q \ne 0$. -/
theorem polygonalAltSeries_four_self_dual {q : 𝕜} (hq : q ≠ 0) :
    polygonalAltSeries 4 q = polygonalAltSeries 4 q⁻¹ := by
  rw [polygonalAltSeries_def, polygonalAltSeries_def]
  refine tsum_congr fun n ↦ ?_
  rw [polygonalAltTerm_eq_invTerm (by decide) hq n, ← polygonalAltTerm_four_eq_invTerm]

/-- Self-duality of $S_4^{(1)}$: for $q \ne 0$ with $\|q\| < 1$,
$S_4^{(1)}(q)$ equals the exterior series `polygonalAltSeries 4 q⁻¹`. -/
theorem polygonalSeries_four_self_dual [CompleteSpace 𝕜] {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    polygonalSeries 4 q = polygonalAltSeries 4 q⁻¹ := by
  rw [theorem_1_lt_one (by decide) hq, polygonalAltSeries_four_self_dual hq0]

/-- Explicit pentagonal ($\rho = 5$) identities for interior $\|q\| < 1$ and exterior
$\|q\| > 1$. -/
theorem polygonalSeries_five_eq [CompleteSpace 𝕜] :
    (∀ q : 𝕜, ‖q‖ < 1 →
      (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (3 * n - 1) / 2)) =
        1 + ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ (n + 1) *
          (TauCeti.qPochhammer (-q) (q ^ 6) (n + 1) /
            TauCeti.qPochhammer (-q ^ 4) (q ^ 6) (n + 1))) ∧
      (∀ q : 𝕜, 1 < ‖q‖ →
        polygonalAltSeries 5 q =
          1 + ∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * (q⁻¹) ^ (2 * (n + 1)) *
            (TauCeti.qPochhammer (-q⁻¹) ((q⁻¹) ^ 6) (n + 1) /
              TauCeti.qPochhammer (-(q⁻¹) ^ 4) ((q⁻¹) ^ 6) (n + 1))) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have h := theorem_1_lt_one (ρ := 5) (by decide) hq
    rw [polygonalSeries_def, polygonalAltSeries_eq_one_add (by decide) hq] at h
    calc (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (3 * n - 1) / 2))
        = ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ polygonalExp 5 n :=
          tsum_congr fun n ↦ by rw [polygonalExp_five_left]
      _ = 1 + ∑' n : ℕ, polygonalAltTerm 5 q (n + 1) := h
      _ = _ := by
          congr 1; exact tsum_congr fun n ↦ by rw [polygonalAltTerm_def]
  · have hqinv : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
    rw [theorem_1_gt_one (by decide) hq, polygonalInvSeries_eq_one_add (by decide) hqinv]
    congr 1
    exact tsum_congr fun n ↦ by rw [polygonalInvTerm_def]

/-- Asymptotic limit as $\rho \to \infty$ in the interior disk: $S_\rho^{(1)}(q) \to 1 - q$
for $\|q\| < 1$. -/
theorem tendsto_polygonalSeries_atTop [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Tendsto (fun ρ : ℕ ↦ polygonalSeries ρ q) atTop (𝓝 (1 - q)) := by
  let g : ℕ → 𝕜 := fun n ↦ if n = 0 then 1 else if n = 1 then -q else 0
  have hg_tsum : (∑' n : ℕ, g n) = 1 - q := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [g, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), sub_eq_add_neg]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [g, hn.1, hn.2]
  rw [← hg_tsum]
  have hfun : (fun ρ : ℕ ↦ polygonalSeries ρ q) =
      fun ρ : ℕ ↦ ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ polygonalExp ρ n :=
    funext fun ρ ↦ polygonalSeries_def ρ q
  rw [hfun]
  refine tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one (norm_nonneg q) hq) (fun n ↦ ?_)
    (Eventually.of_forall fun ρ n ↦ ?_)
  · rcases n with _ | _ | m
    · simp [g]
    · simp [g]
    · simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hge : ∀ ρ : ℕ, ρ - 2 ≤ polygonalExp ρ (m + 2) := fun ρ ↦ by
        rw [polygonalExp_def]
        have h1 : (ρ - 2) * 2 ≤ (ρ - 2) * (m + 2) * (m + 2 - 1) := by
          have : 2 ≤ (m + 2) * (m + 1) := by nlinarith
          have hsub : m + 2 - 1 = m + 1 := by omega
          calc (ρ - 2) * 2 ≤ (ρ - 2) * ((m + 2) * (m + 1)) := Nat.mul_le_mul_left _ this
            _ = (ρ - 2) * (m + 2) * (m + 2 - 1) := by rw [hsub]; ring
        have h2 : ρ - 2 ≤ (ρ - 2) * (m + 2) * (m + 2 - 1) / 2 := by
          calc ρ - 2 = (ρ - 2) * 2 / 2 := by rw [Nat.mul_div_left _ (by decide)]
            _ ≤ (ρ - 2) * (m + 2) * (m + 2 - 1) / 2 := Nat.div_le_div_right h1
        omega
      have hexp_top : Tendsto (fun ρ : ℕ ↦ polygonalExp ρ (m + 2)) atTop atTop :=
        tendsto_atTop_mono hge (tendsto_sub_atTop_nat 2)
      have hq0 : Tendsto (fun ρ : ℕ ↦ q ^ polygonalExp ρ (m + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hexp_top
      simpa using tendsto_const_nhds.mul hq0
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_polygonalExp ρ n)

/-- Asymptotic limit as $\rho \to \infty$ of the inverted series: `polygonalInvSeries ρ p → 1`
for $\|p\| < 1$. -/
theorem tendsto_polygonalInvSeries_atTop [CompleteSpace 𝕜] {p : 𝕜} (hp : ‖p‖ < 1) :
    Tendsto (fun ρ : ℕ ↦ polygonalInvSeries ρ p) atTop (𝓝 1) := by
  have hp0 : 0 ≤ ‖p‖ := norm_nonneg p
  have hp3 : ‖p‖ ^ 3 < 1 := pow_lt_one₀ hp0 hp (by decide)
  have hp4 : ‖p‖ ^ 4 < 1 := pow_lt_one₀ hp0 hp (by decide)
  have hden_pos : 0 < TauCeti.qPochhammerInf (‖p‖ ^ 3) (‖p‖ ^ 4) :=
    (qPochhammerInf_pos_and_le_norm_qPochhammer (a := (0 : 𝕜)) (q := (0 : 𝕜))
      (pow_nonneg hp0 3) hp3 (pow_nonneg hp0 4) hp4
      (by simp [pow_nonneg hp0]) (by simp [pow_nonneg hp0]) 0).1
  let C : ℝ := Real.exp (‖p‖ / (1 - ‖p‖ ^ 4)) / TauCeti.qPochhammerInf (‖p‖ ^ 3) (‖p‖ ^ 4)
  have hterm_bd : ∀ ρ : ℕ, 4 ≤ ρ → ∀ n : ℕ,
      ‖polygonalInvTerm ρ p n‖ ≤ C * ‖p‖ ^ ((ρ - 3) * n) := by
    intro ρ hρ n
    rw [polygonalInvTerm_def, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_pow]
    have hnum_le : ‖TauCeti.qPochhammer (-p) (p ^ (2 * ρ - 4)) n‖ ≤
        Real.exp (‖p‖ / (1 - ‖p‖ ^ 4)) :=
      norm_qPochhammer_le_exp (pow_nonneg hp0 4) hp4 (by rw [norm_neg])
        (by rw [norm_pow]; exact pow_le_pow_of_le_one hp0 hp.le (by omega)) n
    have hden_ge : TauCeti.qPochhammerInf (‖p‖ ^ 3) (‖p‖ ^ 4) ≤
        ‖TauCeti.qPochhammer (-p ^ (ρ - 1)) (p ^ (2 * ρ - 4)) n‖ :=
      (qPochhammerInf_pos_and_le_norm_qPochhammer (pow_nonneg hp0 3) hp3 (pow_nonneg hp0 4) hp4
        (by rw [norm_neg, norm_pow]; exact pow_le_pow_of_le_one hp0 hp.le (by omega))
        (by rw [norm_pow]; exact pow_le_pow_of_le_one hp0 hp.le (by omega)) n).2
    have hdiv_le : ‖TauCeti.qPochhammer (-p) (p ^ (2 * ρ - 4)) n‖ /
        ‖TauCeti.qPochhammer (-p ^ (ρ - 1)) (p ^ (2 * ρ - 4)) n‖ ≤ C :=
      div_le_div₀ (Real.exp_nonneg _) hnum_le hden_pos hden_ge
    calc ‖p‖ ^ ((ρ - 3) * n) *
            (‖TauCeti.qPochhammer (-p) (p ^ (2 * ρ - 4)) n‖ /
              ‖TauCeti.qPochhammer (-p ^ (ρ - 1)) (p ^ (2 * ρ - 4)) n‖)
        ≤ ‖p‖ ^ ((ρ - 3) * n) * C :=
          mul_le_mul_of_nonneg_left hdiv_le (pow_nonneg hp0 _)
      _ = C * ‖p‖ ^ ((ρ - 3) * n) := mul_comm _ _
  let g : ℕ → 𝕜 := fun n ↦ if n = 0 then 1 else 0
  have hg_tsum : (∑' n : ℕ, g n) = 1 := by
    rw [tsum_eq_single 0]
    · simp [g]
    · intro n hn; simp [g, hn]
  rw [← hg_tsum]
  have hfun : (fun ρ : ℕ ↦ polygonalInvSeries ρ p) =
      fun ρ : ℕ ↦ ∑' n : ℕ, polygonalInvTerm ρ p n :=
    funext fun ρ ↦ polygonalInvSeries_def ρ p
  rw [hfun]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hp0 hp).mul_left C) (fun n ↦ ?_) ?_
  · rcases n with _ | m
    · simp [g]
    · simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (show Tendsto (fun ρ : ℕ ↦ C * ‖p‖ ^ (ρ - 3)) atTop (𝓝 0) by
          have h0 : Tendsto (fun ρ : ℕ ↦ ‖p‖ ^ (ρ - 3)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp).comp (tendsto_sub_atTop_nat 3)
          simpa using h0.const_mul C)
      filter_upwards [eventually_ge_atTop 4] with ρ hρ
      have hC0 : 0 ≤ C := div_nonneg (Real.exp_nonneg _) hden_pos.le
      calc ‖polygonalInvTerm ρ p (m + 1)‖ ≤ C * ‖p‖ ^ ((ρ - 3) * (m + 1)) := hterm_bd ρ hρ (m + 1)
        _ ≤ C * ‖p‖ ^ (ρ - 3) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hp0 hp.le (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))) hC0
  · filter_upwards [eventually_ge_atTop 4] with ρ hρ
    intro n
    have hC0 : 0 ≤ C := div_nonneg (Real.exp_nonneg _) hden_pos.le
    calc ‖polygonalInvTerm ρ p n‖ ≤ C * ‖p‖ ^ ((ρ - 3) * n) := hterm_bd ρ hρ n
      _ ≤ C * ‖p‖ ^ n :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hp0 hp.le (Nat.le_mul_of_pos_left n (by omega))) hC0

/-- Asymptotic limit as $\rho \to \infty$ in the exterior domain: `polygonalAltSeries ρ q → 1`
for $\|q\| > 1$. -/
theorem tendsto_polygonalAltSeries_atTop_of_one_lt_norm [CompleteSpace 𝕜] {q : 𝕜} (hq : 1 < ‖q‖) :
    Tendsto (fun ρ : ℕ ↦ polygonalAltSeries ρ q) atTop (𝓝 1) := by
  have hqinv : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  refine (tendsto_polygonalInvSeries_atTop hqinv).congr' ?_
  filter_upwards [eventually_ge_atTop 4] with ρ hρ
  exact (theorem_1_gt_one hρ hq).symm

/-- Non-vacuity witness for the polygonal Rogers--Fine representation and $\rho = 4$ self-duality
on $\mathbb{C}$ at $q = 1 / 2$ and $q = 2$, witnessing equality across the interior and exterior
representations together with nonvanishing of $S_4^{(1)}(1 / 2)$. -/
theorem theorem_1_nonvacuity_witness :
    polygonalSeries 4 (1 / 2 : ℂ) = polygonalAltSeries 4 (1 / 2 : ℂ) ∧
      polygonalAltSeries 4 (2 : ℂ) = polygonalInvSeries 4 (1 / 2 : ℂ) ∧
      polygonalSeries 4 (1 / 2 : ℂ) = polygonalAltSeries 4 (2 : ℂ) ∧
      polygonalSeries 4 (1 / 2 : ℂ) ≠ 0 := by
  have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have htwo : 1 < ‖(2 : ℂ)‖ := by norm_num
  have h1 : polygonalSeries 4 (1 / 2 : ℂ) = polygonalAltSeries 4 (1 / 2 : ℂ) :=
    theorem_1_lt_one (by decide) hhalf
  have h2 : polygonalAltSeries 4 (2 : ℂ) = polygonalInvSeries 4 (1 / 2 : ℂ) := by
    simpa only [one_div] using theorem_1_gt_one (ρ := 4) (by decide) htwo
  have h3 : polygonalSeries 4 (1 / 2 : ℂ) = polygonalAltSeries 4 (2 : ℂ) := by
    simpa using polygonalSeries_four_self_dual (q := (1 / 2 : ℂ)) (by norm_num) hhalf
  have hne : polygonalSeries 4 (1 / 2 : ℂ) ≠ 0 := by
    have hs := summable_polygonalSeries (ρ := 4) (by decide) hhalf
    set T : ℂ := ∑' m : ℕ, (-1 : ℂ) ^ (m + 2) * (1 / 2 : ℂ) ^ polygonalExp 4 (m + 2)
    have hsplit : polygonalSeries 4 (1 / 2 : ℂ) = (1 / 2 : ℂ) + T := by
      have hs1 : Summable fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * (1 / 2 : ℂ) ^ polygonalExp 4 (m + 1) :=
        hs.comp_injective Nat.succ_injective
      rw [polygonalSeries_def, hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
      have h01 : (-1 : ℂ) ^ 0 * (1 / 2 : ℂ) ^ polygonalExp 4 0 +
          (-1 : ℂ) ^ (0 + 1) * (1 / 2 : ℂ) ^ polygonalExp 4 (0 + 1) = (1 / 2 : ℂ) := by
        norm_num
      have hshift :
          (∑' b : ℕ, (-1 : ℂ) ^ (b + 1 + 1) * (1 / 2 : ℂ) ^ polygonalExp 4 (b + 1 + 1)) = T := rfl
      rw [← add_assoc, h01, hshift]
    have htail_le : ‖T‖ ≤ (1 / 8 : ℝ) := by
      have hbd : ∀ m : ℕ,
          ‖(-1 : ℂ) ^ (m + 2) * (1 / 2 : ℂ) ^ polygonalExp 4 (m + 2)‖ ≤
            (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m := fun m ↦ by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          polygonalExp_four_left]
        have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hnorm]
        have h4 : 4 + m ≤ (m + 2) ^ 2 := by nlinarith
        calc (1 / 2 : ℝ) ^ ((m + 2) ^ 2) ≤ (1 / 2 : ℝ) ^ (4 + m) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
          _ = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m := by rw [pow_add]; norm_num
      have hgeom : Summable fun m : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      calc ‖T‖ ≤ ∑' m : ℕ, ‖(-1 : ℂ) ^ (m + 2) * (1 / 2 : ℂ) ^ polygonalExp 4 (m + 2)‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hgeom)
        _ ≤ ∑' m : ℕ, (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m :=
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hgeom).tsum_le_tsum hbd hgeom
        _ = 1 / 8 := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    intro h0
    rw [h0] at hsplit
    have hTeq : (1 / 2 : ℂ) = -T := eq_neg_of_add_eq_zero_left hsplit.symm
    have hnorm0 : ‖(1 / 2 : ℂ)‖ = ‖T‖ := by rw [hTeq, norm_neg]
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  exact ⟨h1, h2, h3, hne⟩

end SpecialCasesAndLimits

end Papers.arxiv_2601_08456
