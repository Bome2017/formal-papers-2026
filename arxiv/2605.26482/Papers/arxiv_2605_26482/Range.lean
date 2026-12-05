module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Zhu, "Connected components of the
   ranges of twisted divisor functions on number fields", arXiv:2605.26482v1,
   https://arxiv.org/abs/2605.26482v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.SetTheory.Cardinal.ENat
public import Papers.arxiv_2605_26482.Defs
public import Papers.arxiv_2605_26482.FinitenessSetup
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Papers.arxiv_2605_26482.ComplexRatFiniteness
import Papers.arxiv_2605_26482.Finiteness
import Papers.arxiv_2605_26482.FinitenessThreshold
import Papers.arxiv_2605_26482.LowerBoundRat
import Papers.arxiv_2605_26482.PrimePower
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Range of connected component counts over the rationals

This module formalizes Section 3 (`range_clemma`, Theorem 1.3, and Theorem 1.4) of Sophie Zhu's
paper *Connected components of the ranges of twisted divisor functions on number fields*, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_26482.rangeEll`: the index `\ell = \max(2, j_1)` for the unique unramified
  small prime `p_\ell` in the modulus construction.
* `Papers.arxiv_2605_26482.rangeThresholdIndex`: the threshold index `i_0` satisfying
  `rangeEll r \le rangeThresholdIndex r` and `\zeta_{\Q, i_0}(r) < 1 + p_\ell^{-r}`.
* `Papers.arxiv_2605_26482.rangeModulus`: the modulus `m_i = p_\ell^{-1} \prod_{k \le i} p_k`.
* `Papers.arxiv_2605_26482.range_clemma`: monotonicity, unboundedness, and exact ceiling-logarithm
  formula for `C_{r, \Q, \chi_{m_i}}` when `i \ge i_0`.
* `Papers.arxiv_2605_26482.range_c1`: for any `r > 1`, every sufficiently large positive integer
  is realized as `C_{r, \Q, \chi}` for some positive modulus `m` and Dirichlet character `\chi`.
* `Papers.arxiv_2605_26482.range_c2`: for all sufficiently large `r > 0`, the set of realized
  values `C_{r, \Q, \chi}` equals the set of all positive finite cardinalities `{c | 0 < c < \top}`.

## Source correspondence

* Section 3 (`arXiv:2605.26482`, definitions and Lemma 3.1): `rangeEll`, `rangeThresholdIndex`,
  `rangeModulus`, `finitenessThreshold_rangeModulus_eq`, `range_clemma_eq`, `range_clemma_mono`,
  `range_clemma_unbounded`, and `range_clemma`.
* Section 1 and Section 3 (`arXiv:2605.26482`, Theorem 1.3): `range_c1`.
* Section 1 and Section 3 (`arXiv:2605.26482`, Theorem 1.4): `range_c2`.
-/

@[expose] public section

open Filter Topology IsDedekindDomain
open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2605_26482

/-! ### Auxiliary rational prime and tail-zeta estimates -/

private lemma primeOrder_rat_prime (k : ℕ+) :
    Nat.Prime (Ideal.absNorm (primeOrder ℚ k).asIdeal) := by
  rw [primeOrder_rat_absNorm]
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime ((k : ℕ) - 1)

private lemma primeOrder_rat_pos (k : ℕ+) :
    0 < Ideal.absNorm (primeOrder ℚ k).asIdeal :=
  (primeOrder_rat_prime k).pos

private lemma one_lt_tailZeta {i : ℕ} {r : ℝ} (hr : 1 < r) : 1 < tailZeta ℚ i r := by
  rw [tailZeta_eq_coprimeTailZeta_one]
  exact one_lt_coprimeTailZeta i Nat.one_ne_zero hr

private lemma tailZeta_pos {i : ℕ} {r : ℝ} (hr : 1 < r) : 0 < tailZeta ℚ i r :=
  zero_lt_one.trans (one_lt_tailZeta hr)

private lemma tailZeta_antitone {r : ℝ} (hr : 1 < r) :
    Antitone (fun i : ℕ ↦ tailZeta ℚ i r) := by
  intro i j hij; dsimp only
  rw [tailZeta_eq_coprimeTailZeta_one, tailZeta_eq_coprimeTailZeta_one]
  exact coprimeTailZeta_antitone ℚ 1 hr hij

private lemma tendsto_tailZeta_atTop_one {r : ℝ} (hr : 1 < r) :
    Tendsto (fun i : ℕ ↦ tailZeta ℚ i r) atTop (𝓝 1) := by
  simpa only [← tailZeta_eq_coprimeTailZeta_one] using tendsto_coprimeTailZeta_atTop_one ℚ 1 hr

private lemma tailZeta_succ (i : ℕ) {r : ℝ} (hr : 1 < r) :
    tailZeta ℚ i r =
      (1 - (Ideal.absNorm (primeOrder ℚ i.succPNat).asIdeal : ℝ) ^ (-r))⁻¹ *
        tailZeta ℚ (i + 1) r := by
  rw [tailZeta_eq_coprimeTailZeta_one, tailZeta_eq_coprimeTailZeta_one]
  exact coprimeTailZeta_succ_of_notMem (by simp) hr

private lemma exists_tailZeta_lt_one_add_three_rpow {r : ℝ} (hr : 1 < r) :
    ∃ n : ℕ, tailZeta ℚ (n.succPNat : ℕ) r < 1 + (3 : ℝ) ^ (-r) := by
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) (-r)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_tailZeta_atTop_one hr).eventually_lt_const (lt_add_of_pos_right 1 hpos))
  refine ⟨N, hN (N.succPNat : ℕ) ?_⟩
  simp only [Nat.succPNat, PNat.mk_coe]; omega

private lemma absNorm_primeOrder_succ_le_two_mul (k : ℕ+) :
    Ideal.absNorm (primeOrder ℚ (k + 1)).asIdeal ≤
      2 * Ideal.absNorm (primeOrder ℚ k).asIdeal := by
  let p := Ideal.absNorm (primeOrder ℚ k).asIdeal
  obtain ⟨q, hq_prime, hqp, hq2p⟩ :=
    Nat.exists_prime_lt_and_le_two_mul p (primeOrder_rat_prime k).ne_zero
  have hcnt_lt : (k : ℕ) - 1 < Nat.count Nat.Prime q := by
    rw [← Nat.nth_lt_nth Nat.infinite_setOfPred_prime, Nat.nth_count hq_prime,
      ← primeOrder_rat_absNorm]
    exact hqp
  have hle_cnt : ((k + 1 : ℕ+) : ℕ) - 1 ≤ Nat.count Nat.Prime q := by
    change (k : ℕ) + 1 - 1 ≤ Nat.count Nat.Prime q
    have hk_pos : 0 < (k : ℕ) := k.pos; omega
  calc Ideal.absNorm (primeOrder ℚ (k + 1)).asIdeal
      = Nat.nth Nat.Prime (((k + 1 : ℕ+) : ℕ) - 1) := primeOrder_rat_absNorm (k + 1)
    _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle_cnt
    _ = q := Nat.nth_count hq_prime
    _ ≤ 2 * p := hq2p

private lemma chi_one_apply_eq_one_of_coprime {m n : ℕ} (hcop : Nat.Coprime n m) :
    (1 : DirichletCharacter ℂ m) n = 1 :=
  MulChar.one_apply ((ZMod.isUnit_iff_coprime n m).mpr hcop)

private lemma chi_one_apply_eq_zero_of_not_coprime {m n : ℕ} (hncop : ¬ Nat.Coprime n m) :
    (1 : DirichletCharacter ℂ m) n = 0 :=
  MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n m).mp hncop)

private lemma chi_one_ne_neg_one {m : ℕ} (n : ℕ) : (1 : DirichletCharacter ℂ m) n ≠ -1 := by
  by_cases hu : IsUnit ((n : ℕ) : ZMod m)
  · rw [MulChar.one_apply hu]; norm_num
  · rw [MulChar.map_nonunit _ hu]; norm_num

private lemma mem_badPrimeIndices_iff_dvd (m : ℕ) (k : ℕ+) :
    k ∈ badPrimeIndices ℚ m ↔ Ideal.absNorm (primeOrder ℚ k).asIdeal ∣ m := by
  rw [mem_badPrimeIndices_iff, (primeOrder_rat_prime k).coprime_iff_not_dvd, not_not]

private lemma mem_badPrimeIndices_prod_Icc_filter {j : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (k : ℕ+) :
    k ∈ badPrimeIndices ℚ
        (∏ t ∈ (Finset.Icc 1 j).filter P,
          Ideal.absNorm (primeOrder ℚ (t - 1).succPNat).asIdeal) ↔
      (k : ℕ) ≤ j ∧ P (k : ℕ) := by
  rw [mem_badPrimeIndices_iff_dvd]
  constructor
  · intro hdvd
    obtain ⟨t, ht, hkt⟩ :=
      ((Nat.prime_iff.mp (primeOrder_rat_prime k)).dvd_finsetProd_iff _).mp hdvd
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have heq_norm : Ideal.absNorm (primeOrder ℚ k).asIdeal =
        Ideal.absNorm (primeOrder ℚ (t - 1).succPNat).asIdeal :=
      (Nat.prime_dvd_prime_iff_eq (primeOrder_rat_prime k)
        (primeOrder_rat_prime (t - 1).succPNat)).mp hkt
    have heq_k : k = (t - 1).succPNat := primeOrder_rat_strictMono.injective heq_norm
    have hkt_val : (k : ℕ) = t := by
      rw [heq_k]; simp only [Nat.succPNat, PNat.mk_coe]; omega
    rw [hkt_val]; exact ⟨ht.1.2, ht.2⟩
  · rintro ⟨hkj, hPk⟩
    have hmem : (k : ℕ) ∈ (Finset.Icc 1 j).filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨k.pos, hkj⟩, hPk⟩
    have hkeq : ((k : ℕ) - 1).succPNat = k := PNat.coe_injective (by
      simp only [Nat.succPNat, PNat.mk_coe]; have hkpos := k.pos; omega)
    simpa only [hkeq] using Finset.dvd_prod_of_mem
      (fun t ↦ Ideal.absNorm (primeOrder ℚ (t - 1).succPNat).asIdeal) hmem

/-! ### Parameters `rangeEll`, `rangeThresholdIndex`, and `rangeModulus` -/

/-- The index `\ell = \max(2, j_1)` of the unique prime `p_\ell` left outside `m_i`. -/
noncomputable def rangeEll (r : ℝ) : ℕ+ :=
  max 2 (finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r)

theorem rangeEll_def (r : ℝ) :
    rangeEll r = max 2 (finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r) :=
  rfl

theorem two_le_rangeEll (r : ℝ) : 2 ≤ rangeEll r :=
  le_max_left _ _

theorem finitenessThreshold_one_le_rangeEll (r : ℝ) :
    finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r ≤ rangeEll r :=
  le_max_right _ _

private lemma finitenessThreshold_one_eq_one_of_lt_two {r : ℝ}
    (hj : finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r < 2) :
    finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r = 1 := by
  apply PNat.coe_injective
  change (finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r : ℕ) = 1
  have hpos : 0 < (finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r : ℕ) :=
    (finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r).pos
  have hlt : (finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r : ℕ) < 2 := hj
  omega

/-- The threshold index `i_0`: equal to `finitenessThreshold ℚ 1 r` when it is at least `2`, and
otherwise the least positive integer `i` such that `\zeta_{\Q, i}(r) < 1 + 3^{-r}`. -/
noncomputable def rangeThresholdIndex (r : ℝ) : ℕ+ := by
  classical
  exact if 2 ≤ finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r then
    finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r
  else if h : ∃ n : ℕ, tailZeta ℚ (n.succPNat : ℕ) r < 1 + (3 : ℝ) ^ (-r) then
    (Nat.find h).succPNat
  else 2

theorem rangeThresholdIndex_eq_of_two_le {r : ℝ}
    (hj : 2 ≤ finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r) :
    rangeThresholdIndex r = finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r := by
  classical
  rw [rangeThresholdIndex, ite_eq_left_iff]
  exact fun hnot ↦ absurd hj hnot

theorem rangeThresholdIndex_lt_of_lt_two {r : ℝ} (hr : 1 < r)
    (hj : finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r < 2) :
    tailZeta ℚ (rangeThresholdIndex r : ℕ) r < 1 + (3 : ℝ) ^ (-r) := by
  classical
  have hex := exists_tailZeta_lt_one_add_three_rpow hr
  rw [rangeThresholdIndex, ite_eq_right_iff.mpr fun h ↦ absurd h hj.not_ge, dite_eq_left hex]
  exact Nat.find_spec hex

theorem rangeThresholdIndex_le_of_lt_two {r : ℝ}
    (hj : finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r < 2)
    {i : ℕ+} (hi : tailZeta ℚ (i : ℕ) r < 1 + (3 : ℝ) ^ (-r)) :
    rangeThresholdIndex r ≤ i := by
  classical
  have hipos : 0 < (i : ℕ) := i.pos
  have hi' : tailZeta ℚ (((i : ℕ) - 1).succPNat : ℕ) r < 1 + (3 : ℝ) ^ (-r) := by
    have hsucc : (((i : ℕ) - 1).succPNat : ℕ) = (i : ℕ) := by
      simp only [Nat.succPNat, PNat.mk_coe]; omega
    rwa [hsucc]
  have hex : ∃ n : ℕ, tailZeta ℚ (n.succPNat : ℕ) r < 1 + (3 : ℝ) ^ (-r) := ⟨(i : ℕ) - 1, hi'⟩
  rw [rangeThresholdIndex, ite_eq_right_iff.mpr fun h ↦ absurd h hj.not_ge, dite_eq_left hex]
  change Nat.find hex + 1 ≤ (i : ℕ)
  have hle : Nat.find hex ≤ (i : ℕ) - 1 := Nat.find_min' hex hi'
  omega

theorem rangeEll_le_rangeThresholdIndex {r : ℝ} (hr : 1 < r) :
    rangeEll r ≤ rangeThresholdIndex r := by
  let j₁ := finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r
  by_cases hj : 2 ≤ j₁
  · rw [rangeThresholdIndex_eq_of_two_le hj, rangeEll_def]; exact max_le hj le_rfl
  · have hj_lt : j₁ < 2 := not_le.mp hj
    have hj_eq : j₁ = 1 := finitenessThreshold_one_eq_one_of_lt_two hj_lt
    have hell_eq : rangeEll r = 2 := by
      rw [rangeEll_def, show finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r = j₁ from rfl,
        hj_eq]; rfl
    have hlt_zeta := rangeThresholdIndex_lt_of_lt_two hr hj_lt
    have hcond1 :
        1 + (maxGoodNormBelow ℚ (1 : DirichletCharacter ℂ 1) 2 : ℝ) ^ (-r) ≤
          coprimeTailZeta ℚ 2 1 r := by
      refine finitenessThreshold_cond1 hr ℚ Nat.one_pos (1 : DirichletCharacter ℂ 1) (by simp) ?_
      rw [show finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r = j₁ from rfl, hj_eq]
      decide
    rw [maxGoodNormBelow_one_eq, primeOrder_rat_absNorm_two,
      ← tailZeta_eq_coprimeTailZeta_one] at hcond1
    norm_num at hcond1
    have h2_lt : 2 < (rangeThresholdIndex r : ℕ) := by
      by_contra hle
      exact (hlt_zeta.trans_le hcond1).not_ge (tailZeta_antitone hr (not_lt.mp hle))
    rw [hell_eq]; exact h2_lt.le

private lemma tailZeta_finitenessThreshold_lt_of_two_le {r : ℝ} (hr : 1 < r)
    (hj : 2 ≤ finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r) :
    tailZeta ℚ (finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r : ℕ) r <
      1 + (Ideal.absNorm (primeOrder ℚ
        (finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r)).asIdeal : ℝ) ^ (-r) := by
  let j₁ := finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r
  let jprev : ℕ+ := ⟨(j₁ : ℕ) - 1, by have h2 : 2 ≤ (j₁ : ℕ) := hj; omega⟩
  have hjprev_lt : jprev < j₁ := by
    change (j₁ : ℕ) - 1 < (j₁ : ℕ); have h2 : 2 ≤ (j₁ : ℕ) := hj; omega
  have hnot_thresh : ¬ IsFinitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r jprev := by
    intro hmem
    exact hjprev_lt.not_ge ((finitenessThreshold_isLeast hr ℚ Nat.one_pos 1).2 hmem)
  rw [isFinitenessThreshold_iff] at hnot_thresh
  have hnot3 : ¬ ∀ j : ℕ+, j ∉ badPrimeIndices ℚ 1 → jprev < j →
      1 + (maxGoodNormBelow ℚ (1 : DirichletCharacter ℂ 1) j : ℝ) ^ (-r) ≤
        coprimeTailZeta ℚ j 1 r := by
    intro h3
    refine hnot_thresh ⟨by simp, ?_, h3, fun j _ hchi ↦ absurd hchi (chi_one_ne_neg_one _)⟩
    rw [leastGoodPrimeIndex_eq_one_of_chi_one]; exact one_le
  push Not at hnot3
  obtain ⟨j, _, hj_gt, hj_lt⟩ := hnot3
  have hj_le : j₁ ≤ j := by
    change (j₁ : ℕ) ≤ (j : ℕ); have hgt' : (j₁ : ℕ) - 1 < (j : ℕ) := hj_gt
    have h2' : 2 ≤ (j₁ : ℕ) := hj; omega
  have hj_eq : j = j₁ := by
    rcases eq_or_lt_of_le hj_le with rfl | hj_gt'
    · rfl
    · exact absurd (finitenessThreshold_cond1 hr ℚ Nat.one_pos 1 (by simp) hj_gt') hj_lt.not_ge
  subst hj_eq
  rw [maxGoodNormBelow_one_eq, ← tailZeta_eq_coprimeTailZeta_one] at hj_lt
  exact hj_lt

theorem tailZeta_rangeThresholdIndex_lt {r : ℝ} (hr : 1 < r) :
    tailZeta ℚ (rangeThresholdIndex r : ℕ) r <
      1 + (Ideal.absNorm (primeOrder ℚ (rangeEll r)).asIdeal : ℝ) ^ (-r) := by
  let j₁ := finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r
  by_cases hj : 2 ≤ j₁
  · have hell_eq : rangeEll r = j₁ := by rw [rangeEll_def]; exact max_eq_right hj
    rw [rangeThresholdIndex_eq_of_two_le hj, hell_eq]
    exact tailZeta_finitenessThreshold_lt_of_two_le hr hj
  · have hj_lt : j₁ < 2 := not_le.mp hj
    have hell_eq : rangeEll r = 2 := by
      rw [rangeEll_def, finitenessThreshold_one_eq_one_of_lt_two hj_lt]; rfl
    rw [hell_eq, primeOrder_rat_absNorm_two]
    exact_mod_cast rangeThresholdIndex_lt_of_lt_two hr hj_lt

/-- The modulus `m_i = p_\ell^{-1} \prod_{k=1}^i p_k`. -/
noncomputable def rangeModulus (r : ℝ) (i : ℕ+) : ℕ :=
  ∏ k ∈ (Finset.Icc 1 (i : ℕ)).filter (· ≠ (rangeEll r : ℕ)),
    Ideal.absNorm (primeOrder ℚ (k - 1).succPNat).asIdeal

theorem rangeModulus_def (r : ℝ) (i : ℕ+) :
    rangeModulus r i =
      ∏ k ∈ (Finset.Icc 1 (i : ℕ)).filter (· ≠ (rangeEll r : ℕ)),
        Ideal.absNorm (primeOrder ℚ (k - 1).succPNat).asIdeal :=
  rfl

theorem rangeModulus_pos (r : ℝ) (i : ℕ+) : 0 < rangeModulus r i :=
  Finset.prod_pos fun k _ ↦ primeOrder_rat_pos (k - 1).succPNat

private lemma mem_badPrimeIndices_rangeModulus_iff (r : ℝ) (i k : ℕ+) :
    k ∈ badPrimeIndices ℚ (rangeModulus r i) ↔ (k : ℕ) ≤ (i : ℕ) ∧ k ≠ rangeEll r := by
  rw [rangeModulus_def, mem_badPrimeIndices_prod_Icc_filter]
  exact and_congr_right fun _ ↦ PNat.coe_injective.ne_iff

private lemma notMem_badPrimeIndices_rangeModulus_iff (r : ℝ) (i k : ℕ+) :
    k ∉ badPrimeIndices ℚ (rangeModulus r i) ↔ (i : ℕ) < (k : ℕ) ∨ k = rangeEll r := by
  rw [mem_badPrimeIndices_rangeModulus_iff, not_and_or, not_le, not_ne_iff]

private lemma finitenessLowerEndpoint_one_eq {r : ℝ} (m j : ℕ) :
    finitenessLowerEndpoint r ℚ (1 : DirichletCharacter ℂ m) j = 1 := by
  rw [finitenessLowerEndpoint_def]
  have heq : (fun k : {k : ℕ+ // j < (k : ℕ)} ↦
      if ((1 : DirichletCharacter ℂ m)
          (Ideal.absNorm (primeOrder ℚ k.1).asIdeal)).re = -1 then
        1 - (Ideal.absNorm (primeOrder ℚ k.1).asIdeal : ℝ) ^ (-r)
      else 1) = fun _ ↦ 1 := by
    ext k; rw [ite_eq_right_iff]; intro hre; exfalso
    rcases isRealCharacter_one (m := m)
        ((Ideal.absNorm (primeOrder ℚ k.1).asIdeal : ℕ) : ZMod m) with hc | hc | hc
    · exact chi_one_ne_neg_one (Ideal.absNorm (primeOrder ℚ k.1).asIdeal) hc
    · rw [hc, Complex.zero_re] at hre; norm_num at hre
    · rw [hc, Complex.one_re] at hre; norm_num at hre
  rw [heq, tprod_one]

private lemma finitenessUpperEndpoint_one_eq_tailZeta {r : ℝ} (hr : 1 < r) {m : ℕ}
    (j i : ℕ) (hji : j ≤ i)
    (hbad : ∀ k : ℕ+, j < (k : ℕ) → (k ∉ badPrimeIndices ℚ m ↔ i < (k : ℕ))) :
    finitenessUpperEndpoint r ℚ (1 : DirichletCharacter ℂ m) j = tailZeta ℚ i r := by
  let f : ℕ+ → ℝ := fun k ↦ (1 - (Ideal.absNorm (primeOrder ℚ k).asIdeal : ℝ) ^ (-r))⁻¹
  let g : ℕ+ → ℝ := fun k ↦
    if ((1 : DirichletCharacter ℂ m) (Ideal.absNorm (primeOrder ℚ k).asIdeal)).re = 1 then
      f k
    else 1
  have hr0 := zero_lt_one.trans hr
  have hf_pos : ∀ k : ℕ+, 0 < f k := fun k ↦
    inv_pos.mpr (sub_pos.mpr (absNorm_primeOrder_rpow_lt_one ℚ hr0 k))
  have hg_pos : ∀ k : ℕ+, 0 < g k := fun k ↦ by
    dsimp only [g]
    split_ifs
    · exact hf_pos k
    · exact zero_lt_one
  have hf_log : Summable fun k : ℕ+ ↦ Real.log (f k) :=
    summable_log_inv_one_sub_absNorm_rpow ℚ hr
  have hg_log : Summable fun k : ℕ+ ↦ Real.log (g k) := by
    refine hf_log.norm.of_norm_bounded fun k ↦ ?_
    dsimp only [g]
    split_ifs
    · exact le_rfl
    · simp [Real.log_one]
  let U : Set ℕ+ := {k : ℕ+ | j < (k : ℕ)}
  let V : Set ℕ+ := {k : ℕ+ | i < (k : ℕ)}
  have hsupp : Function.support (fun k : U ↦ Real.log (g k.1)) ⊆ {k : U | k.1 ∈ V} := by
    intro k hk; by_contra hnotV; apply hk
    have hbad_k : k.1 ∈ badPrimeIndices ℚ m := not_not.mp (mt (hbad k.1 k.2).mp hnotV)
    rw [mem_badPrimeIndices_iff] at hbad_k
    have hchi0 : (1 : DirichletCharacter ℂ m) (Ideal.absNorm (primeOrder ℚ k.1).asIdeal) = 0 :=
      chi_one_apply_eq_zero_of_not_coprime hbad_k
    have hg1 : g k.1 = 1 := by
      dsimp only [g]; rw [hchi0, Complex.zero_re, ite_eq_right_iff]; intro h; norm_num at h
    dsimp only; rw [hg1, Real.log_one]
  let eqv : {k : U | k.1 ∈ V} ≃ V :=
    { toFun := fun k ↦ ⟨k.1.1, k.2⟩
      invFun := fun k ↦ ⟨⟨k.1, hji.trans_lt k.2⟩, k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htsum_eq : ∑' k : U, Real.log (g k.1) = ∑' k : V, Real.log (f k.1) := by
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    have hcongr : (∑' k : {k : U | k.1 ∈ V}, Real.log (g k.1.1)) =
        ∑' k : {k : U | k.1 ∈ V}, Real.log (f k.1.1) := by
      refine tsum_congr fun k ↦ ?_
      have hnbad : k.1.1 ∉ badPrimeIndices ℚ m := (hbad k.1.1 k.1.2).mpr k.2
      have hcop : Nat.Coprime (Ideal.absNorm (primeOrder ℚ k.1.1).asIdeal) m := by
        simpa [mem_badPrimeIndices_iff] using hnbad
      have hg_eq : g k.1.1 = f k.1.1 := by
        dsimp only [g]
        rw [chi_one_apply_eq_one_of_coprime hcop, Complex.one_re, ite_eq_left_iff]
        exact fun h ↦ absurd rfl h
      rw [hg_eq]
    rw [hcongr]; exact eqv.tsum_eq fun k : V ↦ Real.log (f k.1)
  have hexp_U := Real.rexp_tsum_eq_tprod (f := fun k : U ↦ g k.1)
    (fun k ↦ hg_pos k.1) (hg_log.subtype (· ∈ U))
  have hexp_V := Real.rexp_tsum_eq_tprod (f := fun k : V ↦ f k.1)
    (fun k ↦ hf_pos k.1) (hf_log.subtype (· ∈ V))
  rw [finitenessUpperEndpoint_def, tailZeta_def]
  change ∏' k : U, g k.1 = ∏' k : V, f k.1
  rw [← hexp_U, ← hexp_V, htsum_eq]

private lemma leastGoodPrimeIndex_of_badPrimes {m : ℕ} (hm : 0 < m) (k₀ : ℕ+)
    (hk₀ : k₀ ∉ badPrimeIndices ℚ m)
    (hbelow : ∀ k : ℕ+, k < k₀ → k ∈ badPrimeIndices ℚ m) :
    leastGoodPrimeIndex ℚ (1 : DirichletCharacter ℂ m) = k₀ := by
  have hcop : Nat.Coprime (Ideal.absNorm (primeOrder ℚ k₀).asIdeal) m := by
    simpa [mem_badPrimeIndices_iff] using hk₀
  have hle : leastGoodPrimeIndex ℚ (1 : DirichletCharacter ℂ m) ≤ k₀ :=
    leastGoodPrimeIndex_le hm (chi_one_apply_eq_one_of_coprime hcop)
  have hge : k₀ ≤ leastGoodPrimeIndex ℚ (1 : DirichletCharacter ℂ m) := by
    by_contra hlt
    exact leastGoodPrimeIndex_notMem hm (1 : DirichletCharacter ℂ m) (hbelow _ (not_le.mp hlt))
  exact le_antisymm hle hge

private lemma finitenessThreshold_of_tail_eq {r : ℝ} (hr : 1 < r) {m : ℕ} (hm : 0 < m)
    (k₀ : ℕ+) (hk₀ : k₀ ∉ badPrimeIndices ℚ m)
    (hbelow : ∀ k : ℕ+, k < k₀ → k ∈ badPrimeIndices ℚ m)
    (hcond : ∀ j : ℕ+, j ∉ badPrimeIndices ℚ m → k₀ < j →
      1 + (maxGoodNormBelow ℚ (1 : DirichletCharacter ℂ m) j : ℝ) ^ (-r) ≤
        coprimeTailZeta ℚ j m r) :
    finitenessThreshold ℚ (1 : DirichletCharacter ℂ m) r = k₀ := by
  have hleast := leastGoodPrimeIndex_of_badPrimes hm k₀ hk₀ hbelow
  have hthresh : IsFinitenessThreshold ℚ (1 : DirichletCharacter ℂ m) r k₀ := by
    rw [isFinitenessThreshold_iff]
    refine ⟨hk₀, hleast.le, hcond, fun j _ hchi ↦ absurd hchi (chi_one_ne_neg_one _)⟩
  exact le_antisymm
    ((finitenessThreshold_isLeast hr ℚ hm (1 : DirichletCharacter ℂ m)).2 hthresh)
    (hleast ▸ finitenessThreshold_ge hr ℚ hm (1 : DirichletCharacter ℂ m))

/-- For `1 < r` and `rangeThresholdIndex r ≤ i`, the finiteness threshold of the principal
character modulo `rangeModulus r i` equals `rangeEll r`. -/
theorem finitenessThreshold_rangeModulus_eq {r : ℝ} (hr : 1 < r) {i : ℕ+}
    (hi : rangeThresholdIndex r ≤ i) :
    finitenessThreshold ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) r = rangeEll r := by
  have hell_le : rangeEll r ≤ i := (rangeEll_le_rangeThresholdIndex hr).trans hi
  refine finitenessThreshold_of_tail_eq hr (rangeModulus_pos r i) (rangeEll r)
    (by rw [notMem_badPrimeIndices_rangeModulus_iff]; exact Or.inr rfl)
    (fun k hk ↦ (mem_badPrimeIndices_rangeModulus_iff r i k).mpr ⟨hk.le.trans hell_le, hk.ne⟩)
    fun j hj_notMem hj_gt ↦ ?_
  have hi_lt : (i : ℕ) < (j : ℕ) :=
    ((notMem_badPrimeIndices_rangeModulus_iff r i j).mp hj_notMem).resolve_right hj_gt.ne'
  have hcop_j : Nat.Coprime (Ideal.absNorm (primeOrder ℚ j).asIdeal) (rangeModulus r i) := by
    simpa [mem_badPrimeIndices_iff] using hj_notMem
  rw [maxGoodNormBelow_eq_self_of_chi_eq_one (chi_one_apply_eq_one_of_coprime hcop_j)]
  have htail_eq : coprimeTailZeta ℚ (j : ℕ) (rangeModulus r i) r = tailZeta ℚ (j : ℕ) r := by
    rw [coprimeTailZeta_def, tailZeta_def]
    refine tprod_congr_subtype
      (fun k : ℕ+ ↦ (1 - (Ideal.absNorm (primeOrder ℚ k).asIdeal : ℝ) ^ (-r))⁻¹) fun k ↦ ?_
    simp only [and_iff_left_iff_imp]
    intro hjk
    rw [notMem_badPrimeIndices_rangeModulus_iff]
    exact Or.inl (hi_lt.trans hjk)
  rw [htail_eq, tailZeta_eq_coprimeTailZeta_one, ← maxGoodNormBelow_one_eq (K := ℚ) j]
  exact finitenessThreshold_cond1 hr ℚ Nat.one_pos (1 : DirichletCharacter ℂ 1) (by simp)
    ((finitenessThreshold_one_le_rangeEll r).trans_lt (hell_le.trans_lt hi_lt))

/-! ### Lemma 3.1 (`range_clemma`) -/

private lemma closure_range_eq_closure_coprimeFromIdeals {r : ℝ} (hr : 1 < r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (hχ : IsRealCharacter χ) (K₀ : ℕ)
    (hbad : ∀ k : ℕ+, (k : ℕ) ≤ K₀ → k ∈ badPrimeIndices ℚ m) :
    closure (Set.range (idealDivisorSumReal r ℚ χ)) =
      closure (idealDivisorSumReal r ℚ χ '' coprimeFromIdeals ℚ K₀) := by
  induction K₀ with
  | zero => rw [coprimeFromIdeals_zero, Set.image_univ]
  | succ K₀ ih =>
      rw [ih fun k hk ↦ hbad k (hk.trans (Nat.le_succ K₀))]
      let j : ℕ+ := K₀.succPNat
      have hj_pred : (j : ℕ) - 1 = K₀ := by simp only [j, Nat.succPNat, PNat.mk_coe]; omega
      have hj_val : (j : ℕ) = K₀ + 1 := rfl
      have hchi0 : χ (Ideal.absNorm (primeOrder ℚ j).asIdeal) = 0 := by
        refine χ.map_nonunit ?_
        rw [ZMod.isUnit_iff_coprime]
        simpa [mem_badPrimeIndices_iff] using hbad j (by rw [hj_val])
      have hchi0_re : (χ (Ideal.absNorm (primeOrder ℚ j).asIdeal)).re = 0 := by
        rw [hchi0, Complex.zero_re]
      have hval1 : ∀ a : ℕ∞, primePowerValue r ℚ χ (primeOrder ℚ j) a = 1 := by
        intro a; rcases eq_or_ne a ⊤ with rfl | ha_ne
        · rw [primePowerValue_top, primePowerLimit_of_chi_re_eq_zero r ℚ hchi0_re]
        · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha_ne
          rw [primePowerValue_coe, primePowerSum_of_chi_re_eq_zero r ℚ hχ hchi0_re]
      rw [← hj_pred, closure_coprimeFromIdeals_pred hr ℚ hχ j, hj_val]
      ext x; simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨a, y, hy, rfl⟩
        rwa [hval1 a, one_mul]
      · intro hx
        exact ⟨0, x, hx, by rw [hval1 0, one_mul]⟩

private lemma primePowerSum_ratio_one_eq {r : ℝ} (hr : 0 < r) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (hχ : IsRealCharacter χ) (j : ℕ+)
    (h1 : (χ (Ideal.absNorm (primeOrder ℚ j).asIdeal)).re = 1) (a : ℕ) :
    primePowerSum r ℚ χ (primeOrder ℚ j) (a + 1) /
        primePowerSum r ℚ χ (primeOrder ℚ j) a =
      (1 - ((Ideal.absNorm (primeOrder ℚ j).asIdeal : ℝ) ^ (-r)) ^ (a + 2)) /
        (1 - ((Ideal.absNorm (primeOrder ℚ j).asIdeal : ℝ) ^ (-r)) ^ (a + 1)) := by
  have hx1 : (Ideal.absNorm (primeOrder ℚ j).asIdeal : ℝ) ^ (-r) < 1 :=
    absNorm_primeOrder_rpow_lt_one ℚ hr j
  rw [primePowerSum_of_chi_re_eq_one hr ℚ hχ h1 (a + 1),
    primePowerSum_of_chi_re_eq_one hr ℚ hχ h1 a, div_div_div_cancel_right₀ (sub_pos.mpr hx1).ne']

private lemma exists_least_primePowerSum_ratio_le_ceil_logb {r : ℝ} (hr : 1 < r)
    {m : ℕ} (χ : DirichletCharacter ℂ m) (hχ : IsRealCharacter χ) (j : ℕ+)
    (h1 : (χ (Ideal.absNorm (primeOrder ℚ j).asIdeal)).re = 1)
    {y : ℝ} (hy1 : 1 < y)
    (hy_lt : y < 1 + (Ideal.absNorm (primeOrder ℚ j).asIdeal : ℝ) ^ (-r)) :
    let x : ℝ := (Ideal.absNorm (primeOrder ℚ j).asIdeal : ℝ) ^ (-r)
    let L : ℝ := Real.logb x ((y - 1) / (y - x))
    1 < L ∧
      IsLeast {a : ℕ |
        primePowerSum r ℚ χ (primeOrder ℚ j) (a + 1) /
          primePowerSum r ℚ χ (primeOrder ℚ j) a ≤ y} (Nat.ceil L - 1) ∧
      (Nat.ceil L - 1) + 1 = Nat.ceil L := by
  have hr0 := zero_lt_one.trans hr
  let x : ℝ := (Ideal.absNorm (primeOrder ℚ j).asIdeal : ℝ) ^ (-r)
  have hx0 : 0 < x := Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
  have hx1 : x < 1 := absNorm_primeOrder_rpow_lt_one ℚ hr0 j
  have hyx_pos : 0 < y - x := by linarith
  have harg_pos : 0 < (y - 1) / (y - x) := div_pos (by linarith) hyx_pos
  have harg_lt : (y - 1) / (y - x) < x := by
    rw [div_lt_iff₀ hyx_pos]
    have hmul : (1 - x) * y < (1 - x) * (1 + x) := mul_lt_mul_of_pos_left hy_lt (sub_pos.mpr hx1)
    linarith
  let L : ℝ := Real.logb x ((y - 1) / (y - x))
  have hL_gt1 : 1 < L := by
    rw [show L = Real.logb x ((y - 1) / (y - x)) from rfl,
      Real.lt_logb_iff_rpow_lt_of_base_lt_one hx0 hx1 harg_pos, Real.rpow_one]
    exact harg_lt
  have hceil_pos : 1 ≤ Nat.ceil L := (Nat.one_lt_cast.mp (hL_gt1.trans_le (Nat.le_ceil L))).le
  have hiff : ∀ a : ℕ,
      (primePowerSum r ℚ χ (primeOrder ℚ j) (a + 1) /
        primePowerSum r ℚ χ (primeOrder ℚ j) a ≤ y) ↔ Nat.ceil L - 1 ≤ a := by
    intro a
    have hden_pos : 0 < 1 - x ^ (a + 1) :=
      sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero a))
    rw [primePowerSum_ratio_one_eq hr0 χ hχ j h1 a, div_le_iff₀ hden_pos]
    have hmul_iff : 1 - x ^ (a + 2) ≤ y * (1 - x ^ (a + 1)) ↔
        x ^ ((a + 1 : ℕ) : ℝ) ≤ (y - 1) / (y - x) := by
      rw [Real.rpow_natCast, le_div_iff₀ hyx_pos, pow_succ]
      constructor <;> intro h <;> linarith
    rw [hmul_iff, ← Real.logb_le_iff_le_rpow_of_base_lt_one hx0 hx1 harg_pos,
      show Real.logb x ((y - 1) / (y - x)) = L from rfl, ← Nat.ceil_le]
    exact ⟨fun h ↦ Nat.sub_le_of_le_add h, fun h ↦ by omega⟩
  refine ⟨hL_gt1, ⟨(hiff _).mpr le_rfl, fun a ha ↦ (hiff a).mp ha⟩, Nat.sub_add_cancel hceil_pos⟩

/-- Explicit ceiling-logarithm formula for the connected-component count of the principal
character modulo `rangeModulus r i` when `1 < r` and `rangeThresholdIndex r ≤ i`. -/
theorem range_clemma_eq {r : ℝ} (hr : 1 < r) {i : ℕ+} (hi : rangeThresholdIndex r ≤ i) :
    connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) =
      (Nat.ceil (Real.logb
        ((Ideal.absNorm (primeOrder ℚ (rangeEll r)).asIdeal : ℝ) ^ (-r))
        ((tailZeta ℚ (i : ℕ) r - 1) /
          (tailZeta ℚ (i : ℕ) r -
            (Ideal.absNorm (primeOrder ℚ (rangeEll r)).asIdeal : ℝ) ^ (-r)))) : ℕ∞) := by
  let m := rangeModulus r i
  let χ : DirichletCharacter ℂ m := 1
  let ℓ := rangeEll r
  have hm_pos := rangeModulus_pos r i
  have hell_le : ℓ ≤ i := (rangeEll_le_rangeThresholdIndex hr).trans hi
  have hbad_below : ∀ k : ℕ+, (k : ℕ) ≤ (ℓ : ℕ) - 1 → k ∈ badPrimeIndices ℚ m := by
    intro k hk; rw [mem_badPrimeIndices_rangeModulus_iff]
    have hℓ_pos : 0 < (ℓ : ℕ) := ℓ.pos; have hk_lt : (k : ℕ) < (ℓ : ℕ) := by omega
    exact ⟨hk_lt.le.trans hell_le, fun heq ↦ hk_lt.ne (congrArg PNat.val heq)⟩
  have hcl_eq := closure_range_eq_closure_coprimeFromIdeals hr χ isRealCharacter_one
    ((ℓ : ℕ) - 1) hbad_below
  have hthresh : finitenessThreshold ℚ χ r = ℓ := finitenessThreshold_rangeModulus_eq hr hi
  have hcl_tail : closure (idealDivisorSumReal r ℚ χ '' coprimeFromIdeals ℚ (ℓ : ℕ)) =
      Set.Icc 1 (tailZeta ℚ (i : ℕ) r) := by
    rw [← hthresh, closure_coprimeFromIdeals_threshold hr ℚ hm_pos isRealCharacter_one, hthresh,
      finitenessLowerEndpoint_one_eq]
    congr 1
    refine finitenessUpperEndpoint_one_eq_tailZeta hr (ℓ : ℕ) (i : ℕ) hell_le fun k hjk ↦ ?_
    rw [notMem_badPrimeIndices_rangeModulus_iff]
    exact ⟨fun h ↦ h.resolve_right fun heq ↦ hjk.ne' (congrArg PNat.val heq), Or.inl⟩
  have hcl_union : closure (Set.range (idealDivisorSumReal r ℚ χ)) =
      ⋃ a : ℕ∞, (fun y ↦ primePowerValue r ℚ χ (primeOrder ℚ ℓ) a * y) ''
        Set.Icc 1 (tailZeta ℚ (i : ℕ) r) := by
    rw [hcl_eq, closure_coprimeFromIdeals_pred hr ℚ isRealCharacter_one ℓ, hcl_tail]
  have hy_gt1 : 1 < tailZeta ℚ (i : ℕ) r := one_lt_tailZeta hr
  have hy_lt : tailZeta ℚ (i : ℕ) r <
      1 + (Ideal.absNorm (primeOrder ℚ ℓ).asIdeal : ℝ) ^ (-r) :=
    (tailZeta_antitone hr hi).trans_lt (tailZeta_rangeThresholdIndex_lt hr)
  have hcop_ell : Nat.Coprime (Ideal.absNorm (primeOrder ℚ ℓ).asIdeal) m := by
    have hnb : ℓ ∉ badPrimeIndices ℚ m :=
      (notMem_badPrimeIndices_rangeModulus_iff r i ℓ).mpr (Or.inr rfl)
    simpa [mem_badPrimeIndices_iff] using hnb
  have h1_ell : (χ (Ideal.absNorm (primeOrder ℚ ℓ).asIdeal)).re = 1 := by
    rw [chi_one_apply_eq_one_of_coprime hcop_ell, Complex.one_re]
  obtain ⟨_, ha₀, hadd1⟩ :=
    exists_least_primePowerSum_ratio_le_ceil_logb hr χ isRealCharacter_one ℓ h1_ell hy_gt1 hy_lt
  rw [connectedComponentCount_eq_real χ isRealCharacter_one, hcl_union,
    enatCard_connectedComponents_biUnion_primePower_Icc_of_chi_re_eq_one hr ℚ
      isRealCharacter_one ℓ h1_ell zero_lt_one hy_gt1 (by simpa only [div_one] using ha₀)]
  exact congrArg Nat.cast hadd1

/-- For `1 < r` and `rangeThresholdIndex r ≤ i`, the principal character modulo
`rangeModulus r i` produces at least `2` connected components. -/
theorem two_le_connectedComponentCount_rangeModulus {r : ℝ} (hr : 1 < r) {i : ℕ+}
    (hi : rangeThresholdIndex r ≤ i) :
    (2 : ℕ∞) ≤
      connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) := by
  rw [range_clemma_eq hr hi]; norm_cast
  let x : ℝ := (Ideal.absNorm (primeOrder ℚ (rangeEll r)).asIdeal : ℝ) ^ (-r)
  let y : ℝ := tailZeta ℚ (i : ℕ) r
  have hx0 : 0 < x := Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
  have hx1 : x < 1 := absNorm_primeOrder_rpow_lt_one ℚ (zero_lt_one.trans hr) (rangeEll r)
  have hy1 : 1 < y := one_lt_tailZeta hr
  have hy_lt : y < 1 + x := (tailZeta_antitone hr hi).trans_lt (tailZeta_rangeThresholdIndex_lt hr)
  have harg_pos : 0 < (y - 1) / (y - x) := div_pos (by linarith) (by linarith)
  have harg_lt : (y - 1) / (y - x) < x := by
    rw [div_lt_iff₀ (by linarith)]
    have hmul : (1 - x) * y < (1 - x) * (1 + x) := mul_lt_mul_of_pos_left hy_lt (sub_pos.mpr hx1)
    linarith
  have hL1 : 1 < Real.logb x ((y - 1) / (y - x)) := by
    rw [Real.lt_logb_iff_rpow_lt_of_base_lt_one hx0 hx1 harg_pos, Real.rpow_one]; exact harg_lt
  exact Nat.one_lt_cast.mp (hL1.trans_le (Nat.le_ceil _))

/-- For `1 < r` and `rangeThresholdIndex r ≤ i ≤ j`, the connected-component count for
`rangeModulus r i` is at most that for `rangeModulus r j`. -/
theorem range_clemma_mono {r : ℝ} (hr : 1 < r) {i j : ℕ+}
    (hi : rangeThresholdIndex r ≤ i) (hij : i ≤ j) :
    connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) ≤
      connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r j)) := by
  rw [range_clemma_eq hr hi, range_clemma_eq hr (hi.trans hij)]; norm_cast; apply Nat.ceil_mono
  let x : ℝ := (Ideal.absNorm (primeOrder ℚ (rangeEll r)).asIdeal : ℝ) ^ (-r)
  let yi : ℝ := tailZeta ℚ (i : ℕ) r; let yj : ℝ := tailZeta ℚ (j : ℕ) r
  have hx0 : 0 < x := Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
  have hx1 : x < 1 := absNorm_primeOrder_rpow_lt_one ℚ (zero_lt_one.trans hr) (rangeEll r)
  have hyi1 : 1 < yi := one_lt_tailZeta hr; have hyj1 : 1 < yj := one_lt_tailZeta hr
  have harg_i_pos : 0 < (yi - 1) / (yi - x) := div_pos (by linarith) (by linarith)
  have harg_j_pos : 0 < (yj - 1) / (yj - x) := div_pos (by linarith) (by linarith)
  have harg_le : (yj - 1) / (yj - x) ≤ (yi - 1) / (yi - x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hmul : (1 - x) * yj ≤ (1 - x) * yi :=
      mul_le_mul_of_nonneg_left (tailZeta_antitone hr hij) (by linarith)
    linarith
  exact (Real.logb_le_logb_of_base_lt_one hx0 hx1 harg_i_pos harg_j_pos).mpr harg_le

/-- For `1 < r` and any `M : ℕ`, there exists `i ≥ rangeThresholdIndex r` whose principal
character modulo `rangeModulus r i` exceeds `M` connected components. -/
theorem range_clemma_unbounded {r : ℝ} (hr : 1 < r) (M : ℕ) :
    ∃ i : ℕ+, rangeThresholdIndex r ≤ i ∧
      (M : ℕ∞) <
        connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) := by
  let x : ℝ := (Ideal.absNorm (primeOrder ℚ (rangeEll r)).asIdeal : ℝ) ^ (-r)
  have hx0 : 0 < x := Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
  have hx1 : x < 1 := absNorm_primeOrder_rpow_lt_one ℚ (zero_lt_one.trans hr) (rangeEll r)
  have harg_lim : Tendsto (fun i : ℕ ↦ (tailZeta ℚ i r - 1) / (tailZeta ℚ i r - x))
      atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun i ↦ ?_⟩
    · have hnum : Tendsto (fun i : ℕ ↦ tailZeta ℚ i r - 1) atTop (𝓝 (1 - 1)) :=
        (tendsto_tailZeta_atTop_one hr).sub_const 1
      have hden : Tendsto (fun i : ℕ ↦ tailZeta ℚ i r - x) atTop (𝓝 (1 - x)) :=
        (tendsto_tailZeta_atTop_one hr).sub_const x
      rw [sub_self] at hnum
      have hdiv : Tendsto (fun i : ℕ ↦ (tailZeta ℚ i r - 1) / (tailZeta ℚ i r - x))
          atTop (𝓝 (0 / (1 - x))) := hnum.div hden (sub_ne_zero.mpr hx1.ne')
      simpa only [zero_div] using hdiv
    · have hy1 : 1 < tailZeta ℚ i r := one_lt_tailZeta hr
      exact div_pos (by linarith) (by linarith)
  have hcomp := (Real.tendsto_logb_nhdsGT_zero_of_base_lt_one hx0 hx1).comp harg_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcomp.eventually_gt_atTop (M : ℝ))
  let i : ℕ+ := max (rangeThresholdIndex r) N.succPNat
  have hi_ge : rangeThresholdIndex r ≤ i := le_max_left _ _
  have hN_le : N ≤ (i : ℕ) := by
    have h1 : (N.succPNat : ℕ) ≤ (i : ℕ) := le_max_right _ _
    simp only [Nat.succPNat, PNat.mk_coe] at h1; omega
  refine ⟨i, hi_ge, ?_⟩
  rw [range_clemma_eq hr hi_ge]; norm_cast
  exact Nat.lt_ceil.mpr (hN (i : ℕ) hN_le)

/-- For `r > 1`, the sequence `(C_{r, \Q, \chi_{m_i}})_{i \ge i_0}` is non-decreasing, not
eventually constant, and given by `\lceil \log_{p_\ell^{-r}} \dots \rceil`. -/
theorem range_clemma {r : ℝ} (hr : 1 < r) :
    Monotone (fun i : {i : ℕ+ // rangeThresholdIndex r ≤ i} ↦
      connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r i.1))) ∧
    (∀ (i₁ : ℕ+) (C : ℕ∞), ∃ i : ℕ+, max (rangeThresholdIndex r) i₁ ≤ i ∧
      connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) ≠ C) ∧
    (∀ {i : ℕ+}, rangeThresholdIndex r ≤ i →
      connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) =
        (Nat.ceil (Real.logb
          ((Ideal.absNorm (primeOrder ℚ (rangeEll r)).asIdeal : ℝ) ^ (-r))
          ((tailZeta ℚ (i : ℕ) r - 1) /
            (tailZeta ℚ (i : ℕ) r -
              (Ideal.absNorm (primeOrder ℚ (rangeEll r)).asIdeal : ℝ) ^ (-r)))) : ℕ∞)) := by
  refine ⟨fun i j hij ↦ range_clemma_mono hr i.2 hij, fun i₁ C ↦ ?_, fun {i} hi ↦
    range_clemma_eq hr hi⟩
  rcases eq_or_ne C ⊤ with rfl | hC_ne
  · exact ⟨max (rangeThresholdIndex r) i₁, le_rfl, (connectedComponentCount_lt_top_of_rat hr _).ne⟩
  · obtain ⟨M, rfl⟩ := ENat.ne_top_iff_exists.mp hC_ne
    obtain ⟨i, hi_ge, hi_gt⟩ := range_clemma_unbounded hr M
    by_cases hle : i₁ ≤ i
    · exact ⟨i, max_le hi_ge hle, hi_gt.ne'⟩
    · have hi_lt : i ≤ i₁ := (not_le.mp hle).le
      exact ⟨i₁, max_le (hi_ge.trans hi_lt) le_rfl,
        (hi_gt.trans_le (range_clemma_mono hr hi_ge hi_lt)).ne'⟩

/-! ### Theorem 1.3 (`range_c1`) -/

private lemma three_rpow_neg_lt_two_rpow_neg_mul {r : ℝ} (hr : 1 < r) :
    (3 : ℝ) ^ (-r) < (2 : ℝ) ^ (-r) * (1 - (3 : ℝ) ^ (-r)) := by
  have h1 : (2 / 3 : ℝ) ^ r < 2 / 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hr
  have h2 : (1 / 3 : ℝ) ^ r < 1 / 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hr
  have hmul : (2 : ℝ) ^ (-r) * ((2 / 3 : ℝ) ^ r + (1 / 3 : ℝ) ^ r) < (2 : ℝ) ^ (-r) := by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (by linarith : (2 / 3 : ℝ) ^ r + (1 / 3 : ℝ) ^ r < 1)
        (Real.rpow_pos_of_pos (by norm_num) (-r))
  have heq1 : (2 : ℝ) ^ (-r) * (2 / 3 : ℝ) ^ r = (3 : ℝ) ^ (-r) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_neg (by norm_num)]
    have h2r : (2 : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) r).ne'
    field_simp [h2r]
  have heq2 : (2 : ℝ) ^ (-r) * (1 / 3 : ℝ) ^ r = (2 : ℝ) ^ (-r) * (3 : ℝ) ^ (-r) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  rw [mul_add, heq1, heq2] at hmul
  linarith

private lemma tailZeta_diff_step_lt {r : ℝ} (hr : 1 < r) (j : ℕ) (hj : 1 ≤ j) :
    (3 : ℝ) ^ (-r) * (tailZeta ℚ j r - tailZeta ℚ (j + 1) r) <
      tailZeta ℚ (j + 1) r - tailZeta ℚ (j + 2) r := by
  have hr0 := zero_lt_one.trans hr
  let p₁ := j.succPNat; let p₂ := (j + 1).succPNat
  let x₁ : ℝ := (Ideal.absNorm (primeOrder ℚ p₁).asIdeal : ℝ) ^ (-r)
  let x₂ : ℝ := (Ideal.absNorm (primeOrder ℚ p₂).asIdeal : ℝ) ^ (-r)
  have hx₁_pos : 0 < x₁ := Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
  have hx₁_lt1 : x₁ < 1 := absNorm_primeOrder_rpow_lt_one ℚ hr0 p₁
  have hx₂_lt1 : x₂ < 1 := absNorm_primeOrder_rpow_lt_one ℚ hr0 p₂
  have hz₁ : tailZeta ℚ j r = (1 - x₁)⁻¹ * tailZeta ℚ (j + 1) r := tailZeta_succ j hr
  have hz₂ : tailZeta ℚ (j + 1) r = (1 - x₂)⁻¹ * tailZeta ℚ (j + 2) r := tailZeta_succ (j + 1) hr
  have hd₁ : tailZeta ℚ j r - tailZeta ℚ (j + 1) r =
      (x₁ / (1 - x₁)) * (1 - x₂)⁻¹ * tailZeta ℚ (j + 2) r := by
    rw [hz₁, hz₂]; field_simp [(sub_pos.mpr hx₁_lt1).ne']; ring
  have hd₂ : tailZeta ℚ (j + 1) r - tailZeta ℚ (j + 2) r =
      (x₂ / (1 - x₂)) * tailZeta ℚ (j + 2) r := by
    rw [hz₂]; field_simp [(sub_pos.mpr hx₂_lt1).ne']; ring
  have hp₁_ge3 : (3 : ℝ) ≤ Ideal.absNorm (primeOrder ℚ p₁).asIdeal := by
    have hnat : 3 ≤ Ideal.absNorm (primeOrder ℚ p₁).asIdeal := by
      rw [← primeOrder_rat_absNorm_two]
      exact primeOrder_rat_strictMono.monotone (show (2 : ℕ+) ≤ p₁ by change 2 ≤ j + 1; omega)
    exact_mod_cast hnat
  have hx₁_le3 : x₁ ≤ (3 : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp₁_ge3 (neg_nonpos.mpr hr0.le)
  have hx₂_ge : (2 : ℝ) ^ (-r) * x₁ ≤ x₂ := by
    have hle : (Ideal.absNorm (primeOrder ℚ p₂).asIdeal : ℝ) ≤
        2 * Ideal.absNorm (primeOrder ℚ p₁).asIdeal := by
      exact_mod_cast absNorm_primeOrder_succ_le_two_mul p₁
    have hrpow := Real.rpow_le_rpow_of_nonpos (TauCeti.absNorm_asIdeal_real_pos _) hle
      (neg_nonpos.mpr hr0.le)
    rwa [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hrpow
  have hcoeff : (3 : ℝ) ^ (-r) * (x₁ / (1 - x₁)) < x₂ := by
    have h1 : (2 : ℝ) ^ (-r) * (1 - (3 : ℝ) ^ (-r)) * (x₁ / (1 - x₁)) ≤
        (2 : ℝ) ^ (-r) * (1 - x₁) * (x₁ / (1 - x₁)) := by
      have hnonneg : 0 ≤ (2 : ℝ) ^ (-r) * (x₁ / (1 - x₁)) :=
        mul_nonneg (by positivity) (div_nonneg hx₁_pos.le (sub_pos.mpr hx₁_lt1).le)
      calc (2 : ℝ) ^ (-r) * (1 - (3 : ℝ) ^ (-r)) * (x₁ / (1 - x₁))
          = (1 - (3 : ℝ) ^ (-r)) * ((2 : ℝ) ^ (-r) * (x₁ / (1 - x₁))) := by ring
        _ ≤ (1 - x₁) * ((2 : ℝ) ^ (-r) * (x₁ / (1 - x₁))) :=
            mul_le_mul_of_nonneg_right (by linarith) hnonneg
        _ = (2 : ℝ) ^ (-r) * (1 - x₁) * (x₁ / (1 - x₁)) := by ring
    have hcancel : (2 : ℝ) ^ (-r) * (1 - x₁) * (x₁ / (1 - x₁)) = (2 : ℝ) ^ (-r) * x₁ := by
      field_simp [(sub_pos.mpr hx₁_lt1).ne']
    have hstrict := mul_lt_mul_of_pos_right (three_rpow_neg_lt_two_rpow_neg_mul hr)
      (div_pos hx₁_pos (sub_pos.mpr hx₁_lt1))
    exact hstrict.trans_le (h1.trans (hcancel ▸ hx₂_ge))
  rw [hd₁, hd₂]
  have hmul_pos : 0 < (1 - x₂)⁻¹ * tailZeta ℚ (j + 2) r :=
    mul_pos (inv_pos.mpr (sub_pos.mpr hx₂_lt1)) (tailZeta_pos hr)
  calc (3 : ℝ) ^ (-r) * ((x₁ / (1 - x₁)) * (1 - x₂)⁻¹ * tailZeta ℚ (j + 2) r)
      = ((3 : ℝ) ^ (-r) * (x₁ / (1 - x₁))) * ((1 - x₂)⁻¹ * tailZeta ℚ (j + 2) r) := by ring
    _ < x₂ * ((1 - x₂)⁻¹ * tailZeta ℚ (j + 2) r) := mul_lt_mul_of_pos_right hcoeff hmul_pos
    _ = (x₂ / (1 - x₂)) * tailZeta ℚ (j + 2) r := by ring

private lemma tailZeta_sub_one_step_lt {r : ℝ} (hr : 1 < r) (i : ℕ) (hi : 1 ≤ i) :
    (3 : ℝ) ^ (-r) * (tailZeta ℚ i r - 1) < tailZeta ℚ (i + 1) r - 1 := by
  let y : ℕ → ℝ := fun n ↦ tailZeta ℚ n r
  let q : ℝ := (3 : ℝ) ^ (-r)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) (-r)
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hstep : ∀ k : ℕ, q ^ (k + 1) * (y i - y (i + 1)) ≤ y (i + k + 1) - y (i + k + 2) := by
    intro k; induction k with
    | zero => rw [zero_add, pow_one, add_zero]; exact (tailZeta_diff_step_lt hr i hi).le
    | succ k ih =>
        have h1 := tailZeta_diff_step_lt hr (i + k + 1) (by omega)
        have h2 := mul_le_mul_of_nonneg_left ih hq_pos.le
        rw [show q ^ (k + 1 + 1) * (y i - y (i + 1)) =
          q * (q ^ (k + 1) * (y i - y (i + 1))) by rw [pow_succ']; ring]
        exact h2.trans (by simpa only [add_assoc] using h1.le)
  let δ : ℝ := (y (i + 1) - y (i + 2)) - q * (y i - y (i + 1))
  have hδ_pos : 0 < δ := sub_pos.mpr (tailZeta_diff_step_lt hr i hi)
  have hpart : ∀ K : ℕ,
      (∑ k ∈ Finset.range (K + 1), q ^ (k + 1)) * (y i - y (i + 1)) + δ ≤
        y (i + 1) - y (i + (K + 1) + 1) := by
    intro K
    have hsum_terms : (∑ k ∈ Finset.range (K + 1), q ^ (k + 1)) * (y i - y (i + 1)) + δ ≤
        ∑ k ∈ Finset.range (K + 1), (y (i + k + 1) - y (i + k + 2)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', add_mul]
      simp only [zero_add, pow_one]
      have hrest : (∑ k ∈ Finset.range K, q ^ (k + 1 + 1)) * (y i - y (i + 1)) ≤
          ∑ k ∈ Finset.range K, (y (i + (k + 1) + 1) - y (i + (k + 1) + 2)) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ hstep (k + 1)
      have h0 : q * (y i - y (i + 1)) + δ = y (i + 1) - y (i + 2) := by dsimp only [δ]; ring
      have hbase_le : y (i + 0 + 1) - y (i + 0 + 2) = y (i + 1) - y (i + 2) := by simp
      linarith
    have htele : ∑ k ∈ Finset.range (K + 1), (y (i + k + 1) - y (i + k + 2)) =
        y (i + 1) - y (i + (K + 1) + 1) := by
      simpa only [add_zero, add_assoc] using
        Finset.sum_range_sub' (fun k : ℕ ↦ y (i + k + 1)) (K + 1)
    linarith
  have hgeom_lim : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range (K + 1), q ^ (k + 1)) atTop
      (𝓝 (q / (1 - q))) := by
    have hmul := (((hasSum_geometric_of_lt_one hq_pos.le hq_lt1).tendsto_sum_nat).const_mul q).comp
      (tendsto_add_atTop_nat 1)
    rw [← div_eq_mul_inv] at hmul
    refine hmul.congr fun K ↦ ?_
    dsimp only [Function.comp_apply]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
  have hlhs_lim := ((hgeom_lim.mul_const (y i - y (i + 1))).add_const δ)
  have hrhs_lim : Tendsto (fun K : ℕ ↦ y (i + 1) - y (i + (K + 1) + 1)) atTop
      (𝓝 (y (i + 1) - 1)) := by
    refine tendsto_const_nhds.sub
      (((tendsto_tailZeta_atTop_one hr).comp (tendsto_add_atTop_nat (i + 2))).congr fun K ↦ ?_)
    dsimp only [Function.comp_apply, y]
    rw [show K + (i + 2) = i + (K + 1) + 1 by omega]
  have hlim_le := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hpart)
  have hstrict : (q / (1 - q)) * (y i - y (i + 1)) < y (i + 1) - 1 := by linarith
  have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hadd : (q / (1 - q)) * (y i - 1) < (1 / (1 - q)) * (y (i + 1) - 1) := by
    have h1 : (q / (1 - q)) * (y i - 1) =
        (q / (1 - q)) * (y i - y (i + 1)) + (q / (1 - q)) * (y (i + 1) - 1) := by ring
    have h2 : (1 / (1 - q)) * (y (i + 1) - 1) =
        (y (i + 1) - 1) + (q / (1 - q)) * (y (i + 1) - 1) := by
      field_simp [h1mq.ne']; ring
    linarith
  have hmul_1mq := mul_lt_mul_of_pos_left hadd h1mq
  have hlhs_eq : (1 - q) * ((q / (1 - q)) * (y i - 1)) = q * (y i - 1) := by field_simp [h1mq.ne']
  have hrhs_eq : (1 - q) * ((1 / (1 - q)) * (y (i + 1) - 1)) = y (i + 1) - 1 := by
    field_simp [h1mq.ne']
  linarith

private lemma connectedComponentCount_rangeModulus_succ_le {r : ℝ} (hr : 1 < r)
    {i : ℕ+} (hi : rangeThresholdIndex r ≤ i) :
    connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r (i + 1))) ≤
      connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) + 1 := by
  have hr0 := zero_lt_one.trans hr
  let ℓ := rangeEll r
  let x : ℝ := (Ideal.absNorm (primeOrder ℚ ℓ).asIdeal : ℝ) ^ (-r)
  have hx0 : 0 < x := Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
  have hx1 : x < 1 := absNorm_primeOrder_rpow_lt_one ℚ hr0 ℓ
  have hx_le3 : x ≤ (3 : ℝ) ^ (-r) := by
    have h3 : 3 ≤ Ideal.absNorm (primeOrder ℚ ℓ).asIdeal := by
      rw [← primeOrder_rat_absNorm_two]
      exact primeOrder_rat_strictMono.monotone (two_le_rangeEll r)
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast h3) (neg_nonpos.mpr hr0.le)
  let ratio : ℕ → ℝ := fun k ↦ (1 - x ^ (k + 2)) / (1 - x ^ (k + 1))
  have hratio_step : ∀ k : ℕ, ratio (k + 1) - 1 < (3 : ℝ) ^ (-r) * (ratio k - 1) := by
    intro k
    have h1 : 0 < 1 - x ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero k))
    have h2 : 0 < 1 - x ^ (k + 2) := sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero (k + 1)))
    have h1mx : 0 < 1 - x := sub_pos.mpr hx1
    have hd_k : ratio k - 1 = x ^ (k + 1) * (1 - x) / (1 - x ^ (k + 1)) := by
      dsimp only [ratio]; field_simp [h1.ne']; ring
    have hd_k1 : ratio (k + 1) - 1 = x ^ (k + 2) * (1 - x) / (1 - x ^ (k + 2)) := by
      dsimp only [ratio]; field_simp [h2.ne']; ring
    have hpow_lt : x ^ (k + 2) < x ^ (k + 1) := by
      rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hx0 _) hx1
    have hfrac_lt : (1 - x ^ (k + 1)) / (1 - x ^ (k + 2)) < 1 := (div_lt_one h2).mpr (by linarith)
    have hprod_lt : x * ((1 - x ^ (k + 1)) / (1 - x ^ (k + 2))) < (3 : ℝ) ^ (-r) :=
      (mul_lt_of_lt_one_right hx0 hfrac_lt).trans_le hx_le3
    have hd_k_pos : 0 < ratio k - 1 := by
      rw [hd_k]; exact div_pos (mul_pos (pow_pos hx0 _) h1mx) h1
    rw [show ratio (k + 1) - 1 = (x * ((1 - x ^ (k + 1)) / (1 - x ^ (k + 2)))) * (ratio k - 1) by
      rw [hd_k, hd_k1]; field_simp [h1.ne', h2.ne']; ring]
    exact mul_lt_mul_of_pos_right hprod_lt hd_k_pos
  have hy_step := tailZeta_sub_one_step_lt hr (i : ℕ) i.pos
  let yi := tailZeta ℚ (i : ℕ) r; let yi1 := tailZeta ℚ ((i + 1 : ℕ+) : ℕ) r
  have hyi_gt1 : 1 < yi := one_lt_tailZeta hr; have hyi1_gt1 : 1 < yi1 := one_lt_tailZeta hr
  have hyi_lt : yi < 1 + x :=
    (tailZeta_antitone hr hi).trans_lt (tailZeta_rangeThresholdIndex_lt hr)
  have hyi1_lt : yi1 < 1 + x :=
    (tailZeta_antitone hr (hi.trans (Nat.le_succ i))).trans_lt (tailZeta_rangeThresholdIndex_lt hr)
  have h1_ell : ∀ j : ℕ+,
      ((1 : DirichletCharacter ℂ (rangeModulus r j))
        (Ideal.absNorm (primeOrder ℚ ℓ).asIdeal)).re = 1 := by
    intro j
    have hnb : ℓ ∉ badPrimeIndices ℚ (rangeModulus r j) :=
      (notMem_badPrimeIndices_rangeModulus_iff r j ℓ).mpr (Or.inr rfl)
    have hcop : Nat.Coprime (Ideal.absNorm (primeOrder ℚ ℓ).asIdeal) (rangeModulus r j) := by
      simpa [mem_badPrimeIndices_iff] using hnb
    rw [chi_one_apply_eq_one_of_coprime hcop, Complex.one_re]
  obtain ⟨_, ha₀_i, hadd_i⟩ := exists_least_primePowerSum_ratio_le_ceil_logb hr
    (1 : DirichletCharacter ℂ (rangeModulus r i)) isRealCharacter_one ℓ (h1_ell i) hyi_gt1 hyi_lt
  obtain ⟨_, ha₀_i1, hadd_i1⟩ := exists_least_primePowerSum_ratio_le_ceil_logb hr
    (1 : DirichletCharacter ℂ (rangeModulus r (i + 1))) isRealCharacter_one ℓ
    (h1_ell (i + 1)) hyi1_gt1 hyi1_lt
  let ai : ℕ := Nat.ceil (Real.logb x ((yi - 1) / (yi - x))) - 1
  let ai1 : ℕ := Nat.ceil (Real.logb x ((yi1 - 1) / (yi1 - x))) - 1
  have hai_mem : ratio ai ≤ yi := by
    have hspec := ha₀_i.1
    change primePowerSum r ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) (primeOrder ℚ ℓ)
        (ai + 1) /
      primePowerSum r ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) (primeOrder ℚ ℓ) ai ≤
        yi at hspec
    rwa [primePowerSum_ratio_one_eq hr0 _ isRealCharacter_one ℓ (h1_ell i) ai] at hspec
  have hai1_le : ai1 ≤ ai + 1 := by
    by_contra hgt
    have hnot_mem : ¬ ratio (ai + 1) ≤ yi1 := by
      intro hmem
      have hmem' : primePowerSum r ℚ (1 : DirichletCharacter ℂ (rangeModulus r (i + 1)))
            (primeOrder ℚ ℓ) (ai + 2) /
          primePowerSum r ℚ (1 : DirichletCharacter ℂ (rangeModulus r (i + 1)))
            (primeOrder ℚ ℓ) (ai + 1) ≤ yi1 := by
        rw [primePowerSum_ratio_one_eq hr0 _ isRealCharacter_one ℓ (h1_ell (i + 1)) (ai + 1)]
        exact hmem
      exact (not_le.mp hgt).not_ge (ha₀_i1.2 hmem')
    have h3pos : 0 < (3 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) (-r)
    have hchain : yi1 - 1 < yi1 - 1 := calc
      yi1 - 1 < ratio (ai + 1) - 1 := sub_lt_sub_right (not_le.mp hnot_mem) 1
      _ < (3 : ℝ) ^ (-r) * (ratio ai - 1) := hratio_step ai
      _ ≤ (3 : ℝ) ^ (-r) * (yi - 1) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hai_mem 1) h3pos.le
      _ < yi1 - 1 := hy_step
    exact (lt_irrefl _) hchain
  have hc_i : connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r i)) =
      ((ai + 1 : ℕ) : ℕ∞) := by
    rw [range_clemma_eq hr hi]; exact congrArg Nat.cast hadd_i.symm
  have hc_i1 :
      connectedComponentCount (r : ℂ) ℚ (1 : DirichletCharacter ℂ (rangeModulus r (i + 1))) =
      ((ai1 + 1 : ℕ) : ℕ∞) := by
    rw [range_clemma_eq hr (hi.trans (Nat.le_succ i))]; exact congrArg Nat.cast hadd_i1.symm
  rw [hc_i, hc_i1]; norm_cast; omega

private lemma discrete_ivt_of_step_le_one (f : ℕ → ℕ)
    (hstep : ∀ k : ℕ, f (k + 1) ≤ f k + 1)
    (hunbdd : ∀ M : ℕ, ∃ k : ℕ, M < f k) :
    ∀ n : ℕ, f 0 ≤ n → ∃ k : ℕ, f k = n := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact ⟨0, rfl⟩
  · have hex : ∃ k : ℕ, n ≤ f k := by obtain ⟨k, hk⟩ := hunbdd n; exact ⟨k, hk.le⟩
    classical
    let k₀ := Nat.find hex
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hz : k₀ = 0 := by omega
      have hspec : n ≤ f k₀ := Nat.find_spec hex
      rw [hz] at hspec; omega
    have hprev_lt : f (k₀ - 1) < n := not_le.mp (Nat.find_min hex (Nat.sub_lt hk₀_pos zero_lt_one))
    have hk₀_le : f k₀ ≤ f (k₀ - 1) + 1 := by
      simpa only [Nat.sub_add_cancel hk₀_pos] using hstep (k₀ - 1)
    have hk₀_ge : n ≤ f k₀ := Nat.find_spec hex
    exact ⟨k₀, by omega⟩

private lemma exists_realized_ge_of_step_le_one {r : ℝ} (hr : 1 < r)
    (i₀ : ℕ+) (hi₀ : rangeThresholdIndex r ≤ i₀) {n : ℕ}
    (hn : connectedComponentCount (r : ℂ) ℚ
      (1 : DirichletCharacter ℂ (rangeModulus r i₀)) ≤ n) :
    ∃ (m : ℕ) (_ : 0 < m) (χ : DirichletCharacter ℂ m),
      connectedComponentCount (r : ℂ) ℚ χ = n := by
  let idx : ℕ → ℕ+ := fun k ↦ ((i₀ : ℕ) + k - 1).succPNat
  have hidx_val : ∀ k : ℕ, (idx k : ℕ) = (i₀ : ℕ) + k := fun k ↦ by
    simp only [idx, Nat.succPNat, PNat.mk_coe]; have := i₀.pos; omega
  let f : ℕ → ℕ := fun k ↦
    (connectedComponentCount (r : ℂ) ℚ
      (1 : DirichletCharacter ℂ (rangeModulus r (idx k)))).toNat
  have hf_coe : ∀ k : ℕ,
      (f k : ℕ∞) =
        connectedComponentCount (r : ℂ) ℚ
          (1 : DirichletCharacter ℂ (rangeModulus r (idx k))) :=
    fun k ↦ ENat.natCast_toNat (connectedComponentCount_lt_top_of_rat hr _).ne
  have h0eq : idx 0 = i₀ := PNat.coe_injective (by rw [hidx_val 0, add_zero])
  have hf_step : ∀ k : ℕ, f (k + 1) ≤ f k + 1 := by
    intro k
    have hik : rangeThresholdIndex r ≤ idx k :=
      hi₀.trans (show (i₀ : ℕ) ≤ (idx k : ℕ) by rw [hidx_val]; omega)
    have hsucc : idx (k + 1) = idx k + 1 := PNat.coe_injective (by
      change (idx (k + 1) : ℕ) = (idx k : ℕ) + 1; rw [hidx_val, hidx_val]; omega)
    have hle' : ((f (k + 1) : ℕ) : ℕ∞) ≤ ((f k + 1 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one, hf_coe (k + 1), hf_coe k, hsucc]
      exact connectedComponentCount_rangeModulus_succ_le hr hik
    exact_mod_cast hle'
  have hf_unbdd : ∀ M : ℕ, ∃ k : ℕ, M < f k := by
    intro M
    obtain ⟨i, hi_ge, hi_gt⟩ := range_clemma_unbounded hr M
    by_cases hle : i ≤ i₀
    · refine ⟨0, ?_⟩
      exact_mod_cast (by
        rw [hf_coe 0, h0eq]; exact hi_gt.trans_le (range_clemma_mono hr hi_ge hle) :
        (M : ℕ∞) < (f 0 : ℕ∞))
    · have hi₀_le : i₀ ≤ i := (not_le.mp hle).le
      let k : ℕ := (i : ℕ) - (i₀ : ℕ)
      have hik : idx k = i := PNat.coe_injective (by
        rw [hidx_val]; have hi_val : (i₀ : ℕ) ≤ (i : ℕ) := hi₀_le; omega)
      refine ⟨k, ?_⟩
      exact_mod_cast (by rw [hf_coe k, hik]; exact hi_gt : (M : ℕ∞) < (f k : ℕ∞))
  have hf0_le : f 0 ≤ n := by
    exact_mod_cast (by rw [hf_coe 0, h0eq]; exact hn : (f 0 : ℕ∞) ≤ n)
  obtain ⟨k, hk⟩ := discrete_ivt_of_step_le_one f hf_step hf_unbdd n hf0_le
  refine ⟨rangeModulus r (idx k), rangeModulus_pos r (idx k), 1, ?_⟩
  rw [← hf_coe k, hk]

/-- For every real `r > 1`, there exists `N > 0` such that every integer `n \ge N` is realized
as `C_{r, \Q, \chi}` for some positive modulus `m` and Dirichlet character `\chi` modulo `m`. -/
theorem range_c1 {r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∃ (m : ℕ) (_ : 0 < m) (χ : DirichletCharacter ℂ m),
        connectedComponentCount (r : ℂ) ℚ χ = n := by
  let i₀ := rangeThresholdIndex r
  let N := (connectedComponentCount (r : ℂ) ℚ
    (1 : DirichletCharacter ℂ (rangeModulus r i₀))).toNat
  have hN_coe : (N : ℕ∞) = connectedComponentCount (r : ℂ) ℚ
      (1 : DirichletCharacter ℂ (rangeModulus r i₀)) :=
    ENat.natCast_toNat (connectedComponentCount_lt_top_of_rat hr _).ne
  have hN_pos : 0 < N := by
    have hc2 : (2 : ℕ∞) ≤ (N : ℕ∞) := hN_coe ▸ two_le_connectedComponentCount_rangeModulus hr le_rfl
    have h2 : 2 ≤ N := by exact_mod_cast hc2
    omega
  refine ⟨N, hN_pos, fun n hn ↦ exists_realized_ge_of_step_le_one hr i₀ le_rfl ?_⟩
  rw [← hN_coe]; exact_mod_cast hn

/-! ### Theorem 1.4 (`range_c2`) -/

private lemma tailZeta_zero_eq_tsum_rpow {r : ℝ} (hr : 1 < r) :
    tailZeta ℚ 0 r = ∑' n : ℕ, (n : ℝ) ^ (-r) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n ↦ (n : ℝ) ^ (-r)
      map_zero' := by simp [Real.zero_rpow (by linarith : -r ≠ 0)]
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)] }
  have hsum_rpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-r)) :=
    Real.summable_nat_rpow.mpr (by linarith : -r < -1)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖f n‖) :=
    hsum_rpow.congr fun n ↦ (Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-r))).symm
  have heuler := EulerProduct.eulerProduct_completely_multiplicative_tprod hsum_norm
  let e : {k : ℕ+ // 0 < (k : ℕ)} ≃ Nat.Primes :=
    { toFun := fun k ↦ ⟨Ideal.absNorm (primeOrder ℚ k.1).asIdeal, primeOrder_rat_prime k.1⟩
      invFun := fun p ↦ ⟨(Nat.count Nat.Prime (p : ℕ)).succPNat, Nat.succ_pos _⟩
      left_inv := fun k ↦ Subtype.ext (PNat.coe_injective (by
        change ((Nat.count Nat.Prime (Ideal.absNorm (primeOrder ℚ k.1).asIdeal)).succPNat : ℕ) =
          (k.1 : ℕ)
        rw [primeOrder_rat_absNorm, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
        simp only [Nat.succPNat, PNat.mk_coe]; have hk := k.1.pos; omega))
      right_inv := fun p ↦ Subtype.ext (by
        change Ideal.absNorm (primeOrder ℚ (Nat.count Nat.Prime (p : ℕ)).succPNat).asIdeal =
          (p : ℕ)
        rw [primeOrder_rat_absNorm]
        simp only [Nat.succPNat, PNat.mk_coe, Nat.add_one_sub_one]
        exact Nat.nth_count p.prop) }
  rw [tailZeta_def]
  exact (e.tprod_eq (fun p : Nat.Primes ↦ (1 - ((p : ℕ) : ℝ) ^ (-r))⁻¹)).trans heuler

private lemma tailZeta_two_lt_of_four_lt {r : ℝ} (hr : 4 < r) :
    tailZeta ℚ 2 r < 1 + (3 : ℝ) ^ (-r) := by
  have hr1 : 1 < r := by linarith
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-r)) :=
    Real.summable_nat_rpow.mpr (by linarith : -r < -1)
  have hfin4 : ∑ n ∈ Finset.range 4, (n : ℝ) ^ (-r) = 1 + (2 : ℝ) ^ (-r) + (3 : ℝ) ^ (-r) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num; rw [Real.zero_rpow (by linarith : -r ≠ 0)]
  have htail := rpow_inv_gt_tsum_tail hr1 (d := 3) (by omega) (by norm_num; linarith)
  rw [Nat.cast_ofNat] at htail
  have htail_eq : ∑' k : ℕ, ((k + 4 : ℕ) : ℝ) ^ (-r) =
      ∑' k : ℕ, ((3 + 1 + k : ℕ) : ℝ) ^ (-r) :=
    tsum_congr fun k ↦ by congr 2; omega
  have hz0_lt : tailZeta ℚ 0 r < 1 + (2 : ℝ) ^ (-r) + 2 * (3 : ℝ) ^ (-r) := by
    rw [tailZeta_zero_eq_tsum_rpow hr1, ← hsum.sum_add_tsum_nat_add 4, hfin4, htail_eq]; linarith
  have hz_rel : tailZeta ℚ 2 r = (1 - (2 : ℝ) ^ (-r)) * (1 - (3 : ℝ) ^ (-r)) * tailZeta ℚ 0 r := by
    have hz0 := tailZeta_succ 0 hr1; have hz1 := tailZeta_succ 1 hr1
    change tailZeta ℚ 0 r = (1 - (Ideal.absNorm (primeOrder ℚ 1).asIdeal : ℝ) ^ (-r))⁻¹ *
      tailZeta ℚ 1 r at hz0
    change tailZeta ℚ 1 r = (1 - (Ideal.absNorm (primeOrder ℚ 2).asIdeal : ℝ) ^ (-r))⁻¹ *
      tailZeta ℚ 2 r at hz1
    rw [primeOrder_rat_absNorm_one] at hz0; rw [primeOrder_rat_absNorm_two] at hz1
    have h1m2 : 1 - (2 : ℝ) ^ (-r) ≠ 0 :=
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).ne'
    have h1m3 : 1 - (3 : ℝ) ^ (-r) ≠ 0 :=
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).ne'
    rw [hz0, hz1]; norm_num; field_simp [h1m2, h1m3]
  let a : ℝ := (2 : ℝ) ^ (-r); let b : ℝ := (3 : ℝ) ^ (-r)
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have halg : (1 - a) * (1 - b) * (1 + a + 2 * b) ≤ 1 + b := by
    have hdiff : (1 + b) - (1 - a) * (1 - b) * (1 + a + 2 * b) =
        a ^ 2 * (1 - b) + 2 * a * b * (1 - b) + 2 * b ^ 2 := by ring
    have hrhs : 0 ≤ a ^ 2 * (1 - b) + 2 * a * b * (1 - b) + 2 * b ^ 2 := by
      have h1 : 0 ≤ a ^ 2 * (1 - b) := mul_nonneg (sq_nonneg a) (sub_pos.mpr hb1).le
      have h2 : 0 ≤ 2 * a * b * (1 - b) := mul_nonneg (by positivity) (sub_pos.mpr hb1).le
      have h3 : 0 ≤ 2 * b ^ 2 := by positivity
      linarith
    linarith
  rw [hz_rel]
  exact (mul_lt_mul_of_pos_left hz0_lt (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1))).trans_le halg

private lemma two_le_finitenessThreshold_one_of_four_lt {r : ℝ} (hr : 4 < r) :
    2 ≤ finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r := by
  by_contra hlt
  have hr1 : 1 < r := by linarith
  have hj₁_eq := finitenessThreshold_one_eq_one_of_lt_two (not_le.mp hlt)
  have hcond1 :
      1 + (maxGoodNormBelow ℚ (1 : DirichletCharacter ℂ 1) 2 : ℝ) ^ (-r) ≤
        coprimeTailZeta ℚ 2 1 r := by
    refine finitenessThreshold_cond1 hr1 ℚ Nat.one_pos (1 : DirichletCharacter ℂ 1) (by simp) ?_
    rw [hj₁_eq]; decide
  rw [maxGoodNormBelow_one_eq, primeOrder_rat_absNorm_two, ← tailZeta_eq_coprimeTailZeta_one]
    at hcond1
  have hz2 := tailZeta_two_lt_of_four_lt hr
  norm_num at hcond1; linarith

private lemma quadratic_pos_of_le_two_rpow_neg {r x : ℝ} (hx0 : 0 < x)
    (hx_le : x ≤ (2 : ℝ) ^ (-r)) :
    0 < x ^ 2 + (2 - (2 : ℝ) ^ r) * x + 2 := by
  by_cases hr2 : r < 2
  · have hpow : (2 : ℝ) ^ r < 4 :=
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hr2).trans_eq (by norm_num)
    have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
    nlinarith
  · have h2r_ge4 : 4 ≤ (2 : ℝ) ^ r :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (not_lt.mp hr2))
    have h2nr_le : (2 : ℝ) ^ (-r) ≤ 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]
      exact (inv_anti₀ (by norm_num) h2r_ge4).trans_eq (by norm_num)
    have hprod_ge : 0 ≤ (x - (2 : ℝ) ^ (-r)) * (x + (2 : ℝ) ^ (-r) + 2 - (2 : ℝ) ^ r) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx_le) (by linarith)
    have hval : ((2 : ℝ) ^ (-r)) ^ 2 + (2 - (2 : ℝ) ^ r) * (2 : ℝ) ^ (-r) + 2 =
        ((2 : ℝ) ^ (-r) + 1) ^ 2 := by
      have hmul : (2 : ℝ) ^ r * (2 : ℝ) ^ (-r) = 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) r).ne'
      linarith
    have hdiff : x ^ 2 + (2 - (2 : ℝ) ^ r) * x + 2 =
        ((2 : ℝ) ^ (-r)) ^ 2 + (2 - (2 : ℝ) ^ r) * (2 : ℝ) ^ (-r) + 2 +
          (x - (2 : ℝ) ^ (-r)) * (x + (2 : ℝ) ^ (-r) + 2 - (2 : ℝ) ^ r) := by ring
    have hsq_pos : 0 < ((2 : ℝ) ^ (-r) + 1) ^ 2 := sq_pos_of_pos (by positivity)
    linarith

private lemma connectedComponentCount_rangeModulus_finitenessThreshold_eq_two {r : ℝ}
    (hr : 4 < r) :
    connectedComponentCount (r : ℂ) ℚ
        (1 : DirichletCharacter ℂ
          (rangeModulus r (finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r))) = 2 := by
  have hr1 : 1 < r := by linarith
  have hj₂ : 2 ≤ finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r :=
    two_le_finitenessThreshold_one_of_four_lt hr
  let j₁ := finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r
  have hell_eq : rangeEll r = j₁ := by rw [rangeEll_def]; exact max_eq_right hj₂
  have hi₀_eq : rangeThresholdIndex r = j₁ := rangeThresholdIndex_eq_of_two_le hj₂
  rw [range_clemma_eq hr1 hi₀_eq.le, hell_eq]; norm_cast
  let q := Ideal.absNorm (primeOrder ℚ j₁).asIdeal
  let q₁ := Ideal.absNorm (primeOrder ℚ (j₁ + 1)).asIdeal
  let x : ℝ := (q : ℝ) ^ (-r); let y : ℝ := tailZeta ℚ (j₁ : ℕ) r
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast two_le_absNorm_primeOrder ℚ j₁
  have hx0 : 0 < x := Real.rpow_pos_of_pos (TauCeti.absNorm_asIdeal_real_pos _) (-r)
  have hx1 : x < 1 := absNorm_primeOrder_rpow_lt_one ℚ (zero_lt_one.trans hr1) j₁
  have hx_le_two : x ≤ (2 : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hq_ge2 (neg_nonpos.mpr (zero_lt_one.trans hr1).le)
  have hy1 : 1 < y := one_lt_tailZeta hr1
  have hy_lt : y < 1 + x := by
    simpa only [hi₀_eq, hell_eq] using tailZeta_rangeThresholdIndex_lt hr1
  have harg_pos : 0 < (y - 1) / (y - x) := div_pos (by linarith) (by linarith)
  have harg_lt : (y - 1) / (y - x) < x := by
    rw [div_lt_iff₀ (by linarith)]
    have hmul : (1 - x) * y < (1 - x) * (1 + x) := mul_lt_mul_of_pos_left hy_lt (sub_pos.mpr hx1)
    linarith
  have hL_gt1 : 1 < Real.logb x ((y - 1) / (y - x)) := by
    rw [Real.lt_logb_iff_rpow_lt_of_base_lt_one hx0 hx1 harg_pos, Real.rpow_one]; exact harg_lt
  have h2qr_le_q₁ : (2 * (q : ℝ)) ^ (-r) ≤ (q₁ : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos (TauCeti.absNorm_asIdeal_real_pos _)
      (by exact_mod_cast absNorm_primeOrder_succ_le_two_mul j₁)
      (neg_nonpos.mpr (zero_lt_one.trans hr1).le)
  have hq₁_lt1 : (q₁ : ℝ) ^ (-r) < 1 :=
    absNorm_primeOrder_rpow_lt_one ℚ (zero_lt_one.trans hr1) (j₁ + 1)
  have h2qr_lt1 : (2 * (q : ℝ)) ^ (-r) < 1 := h2qr_le_q₁.trans_lt hq₁_lt1
  have hy_ge_tail : (1 + (q₁ : ℝ) ^ (-r)) / (1 - (q₁ : ℝ) ^ (-r)) ≤ y := by
    have hsucc : y = (1 - (q₁ : ℝ) ^ (-r))⁻¹ * tailZeta ℚ ((j₁ + 1 : ℕ+) : ℕ) r := by
      simpa only [show (j₁ : ℕ).succPNat = j₁ + 1 from rfl,
        show ((j₁ + 1 : ℕ+) : ℕ) = (j₁ : ℕ) + 1 from rfl] using tailZeta_succ (j₁ : ℕ) hr1
    have hcond1 :
        1 + (maxGoodNormBelow ℚ (1 : DirichletCharacter ℂ 1) (j₁ + 1) : ℝ) ^ (-r) ≤
          coprimeTailZeta ℚ ((j₁ + 1 : ℕ+) : ℕ) 1 r :=
      finitenessThreshold_cond1 hr1 ℚ Nat.one_pos 1 (by simp) (Nat.lt_succ_self (j₁ : ℕ))
    rw [maxGoodNormBelow_one_eq, ← tailZeta_eq_coprimeTailZeta_one] at hcond1
    rw [hsucc, div_eq_mul_inv, mul_comm _ (1 - (q₁ : ℝ) ^ (-r))⁻¹]
    exact mul_le_mul_of_nonneg_left hcond1 (inv_nonneg.mpr (sub_pos.mpr hq₁_lt1).le)
  have hfrac_le : (1 + (2 * (q : ℝ)) ^ (-r)) / (1 - (2 * (q : ℝ)) ^ (-r)) ≤
      (1 + (q₁ : ℝ) ^ (-r)) / (1 - (q₁ : ℝ) ^ (-r)) := by
    rw [div_le_div_iff₀ (sub_pos.mpr h2qr_lt1) (sub_pos.mpr hq₁_lt1)]; nlinarith
  have hstrict_frac : (1 + x + x ^ 2) / (1 + x) <
      (1 + (2 * (q : ℝ)) ^ (-r)) / (1 - (2 * (q : ℝ)) ^ (-r)) := by
    have h2qx : (2 * (q : ℝ)) ^ (-r) = (2 : ℝ) ^ (-r) * x := by
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg q)]
    rw [h2qx, div_lt_div_iff₀ (by positivity) (by rw [← h2qx]; exact sub_pos.mpr h2qr_lt1)]
    have hmul : 0 < x * (2 : ℝ) ^ (-r) * (x ^ 2 + (2 - (2 : ℝ) ^ r) * x + 2) :=
      mul_pos (mul_pos hx0 (Real.rpow_pos_of_pos (by norm_num) (-r)))
        (quadratic_pos_of_le_two_rpow_neg hx0 hx_le_two)
    have h2id : (2 : ℝ) ^ (-r) * (2 : ℝ) ^ r = 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) r).ne'
    have hid : (1 + (2 : ℝ) ^ (-r) * x) * (1 + x) -
        (1 + x + x ^ 2) * (1 - (2 : ℝ) ^ (-r) * x) =
        x * (2 : ℝ) ^ (-r) * (x ^ 2 + (2 - (2 : ℝ) ^ r) * x + 2) := by
      calc (1 + (2 : ℝ) ^ (-r) * x) * (1 + x) - (1 + x + x ^ 2) * (1 - (2 : ℝ) ^ (-r) * x)
          = (2 : ℝ) ^ (-r) * x ^ 3 + 2 * (2 : ℝ) ^ (-r) * x ^ 2 - x ^ 2 +
              2 * (2 : ℝ) ^ (-r) * x := by ring
        _ = x * (2 : ℝ) ^ (-r) * (x ^ 2 + 2 * x + 2) - x ^ 2 * ((2 : ℝ) ^ (-r) * (2 : ℝ) ^ r) := by
            rw [h2id]; ring
        _ = x * (2 : ℝ) ^ (-r) * (x ^ 2 + (2 - (2 : ℝ) ^ r) * x + 2) := by ring
    linarith
  have hy_gt_frac : (1 + x + x ^ 2) / (1 + x) < y :=
    hstrict_frac.trans_le (hfrac_le.trans hy_ge_tail)
  have harg_gt_x2 : x ^ 2 < (y - 1) / (y - x) := by
    rw [lt_div_iff₀ (by linarith)]
    have hmul := mul_lt_mul_of_pos_left hy_gt_frac (by nlinarith : 0 < 1 - x ^ 2)
    have hcancel : (1 - x ^ 2) * ((1 + x + x ^ 2) / (1 + x)) = 1 - x ^ 3 := by
      field_simp [(by positivity : (1 + x) ≠ 0)]; ring
    rw [hcancel] at hmul; linarith
  have hL_lt2 : Real.logb x ((y - 1) / (y - x)) < 2 := by
    rw [Real.logb_lt_iff_lt_rpow_of_base_lt_one hx0 hx1 harg_pos]
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using harg_gt_x2
  have hceil_le2 : Nat.ceil (Real.logb x ((y - 1) / (y - x))) ≤ 2 :=
    Nat.ceil_le.mpr (by exact_mod_cast hL_lt2.le)
  have hceil_ge2 : 2 ≤ Nat.ceil (Real.logb x ((y - 1) / (y - x))) :=
    Nat.one_lt_cast.mp (hL_gt1.trans_le (Nat.le_ceil _))
  change Nat.ceil (Real.logb x ((y - 1) / (y - x))) = 2; omega

private lemma exists_connectedComponentCount_eq_one {r : ℝ} (hr : 1 < r) :
    ∃ (m : ℕ) (_ : 0 < m) (χ : DirichletCharacter ℂ m),
      connectedComponentCount (r : ℂ) ℚ χ = 1 := by
  let j₁ := finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r
  let m : ℕ := ∏ k ∈ (Finset.Icc 1 (j₁ : ℕ)).filter (fun _ ↦ True),
    Ideal.absNorm (primeOrder ℚ (k - 1).succPNat).asIdeal
  have hm_pos : 0 < m := Finset.prod_pos fun k _ ↦ primeOrder_rat_pos (k - 1).succPNat
  have hbad_iff : ∀ k : ℕ+, k ∈ badPrimeIndices ℚ m ↔ (k : ℕ) ≤ (j₁ : ℕ) := by
    intro k; simpa only [and_true] using
      mem_badPrimeIndices_prod_Icc_filter (j := (j₁ : ℕ)) (fun _ ↦ True) k
  let χ : DirichletCharacter ℂ m := 1
  have hthresh : finitenessThreshold ℚ χ r = j₁ + 1 := by
    refine finitenessThreshold_of_tail_eq hr hm_pos (j₁ + 1) ?_ ?_ ?_
    · rw [hbad_iff]; change ¬ (j₁ : ℕ) + 1 ≤ (j₁ : ℕ); omega
    · intro k hk; rw [hbad_iff]; change (k : ℕ) < (j₁ : ℕ) + 1 at hk; omega
    · intro j hj_notMem hj_gt
      have hcop_j : Nat.Coprime (Ideal.absNorm (primeOrder ℚ j).asIdeal) m := by
        simpa [mem_badPrimeIndices_iff] using hj_notMem
      rw [maxGoodNormBelow_eq_self_of_chi_eq_one (chi_one_apply_eq_one_of_coprime hcop_j)]
      have htail_eq : coprimeTailZeta ℚ (j : ℕ) m r = tailZeta ℚ (j : ℕ) r := by
        rw [coprimeTailZeta_def, tailZeta_def]
        refine tprod_congr_subtype
          (fun k : ℕ+ ↦ (1 - (Ideal.absNorm (primeOrder ℚ k).asIdeal : ℝ) ^ (-r))⁻¹) fun k ↦ ?_
        simp only [and_iff_left_iff_imp]; intro hjk; rw [hbad_iff]
        have hj_gt' : (j₁ : ℕ) + 1 < (j : ℕ) := hj_gt; omega
      rw [htail_eq, tailZeta_eq_coprimeTailZeta_one, ← maxGoodNormBelow_one_eq (K := ℚ) j]
      exact finitenessThreshold_cond1 hr ℚ Nat.one_pos 1 (by simp)
        (lt_trans (Nat.lt_succ_self (j₁ : ℕ)) hj_gt)
  have hcl_eq := closure_range_eq_closure_coprimeFromIdeals hr χ isRealCharacter_one (j₁ : ℕ)
    fun k hk ↦ (hbad_iff k).mpr hk
  have hcl_tail : closure (idealDivisorSumReal r ℚ χ '' coprimeFromIdeals ℚ ((j₁ + 1 : ℕ+) : ℕ)) =
      Set.Icc 1 (tailZeta ℚ ((j₁ + 1 : ℕ+) : ℕ) r) := by
    rw [← hthresh, closure_coprimeFromIdeals_threshold hr ℚ hm_pos isRealCharacter_one, hthresh,
      finitenessLowerEndpoint_one_eq]
    congr 1
    refine finitenessUpperEndpoint_one_eq_tailZeta hr ((j₁ + 1 : ℕ+) : ℕ)
      ((j₁ + 1 : ℕ+) : ℕ) le_rfl fun k hk ↦ ?_
    rw [hbad_iff]; change (j₁ : ℕ) + 1 < (k : ℕ) at hk
    exact ⟨fun _ ↦ hk, fun _ ↦ by omega⟩
  have hcl_union : closure (Set.range (idealDivisorSumReal r ℚ χ)) =
      ⋃ a : ℕ∞, (fun y ↦ primePowerValue r ℚ χ (primeOrder ℚ (j₁ + 1)) a * y) ''
        Set.Icc 1 (tailZeta ℚ ((j₁ + 1 : ℕ+) : ℕ) r) := by
    have hpred : ((j₁ + 1 : ℕ+) : ℕ) - 1 = (j₁ : ℕ) := rfl
    rw [hcl_eq, ← hpred, closure_coprimeFromIdeals_pred hr ℚ isRealCharacter_one (j₁ + 1), hcl_tail]
  have h1_succ : (χ (Ideal.absNorm (primeOrder ℚ (j₁ + 1)).asIdeal)).re = 1 := by
    have hnb : j₁ + 1 ∉ badPrimeIndices ℚ m := by
      rw [hbad_iff]; change ¬ (j₁ : ℕ) + 1 ≤ (j₁ : ℕ); omega
    have hcop : Nat.Coprime (Ideal.absNorm (primeOrder ℚ (j₁ + 1)).asIdeal) m := by
      simpa [mem_badPrimeIndices_iff] using hnb
    rw [chi_one_apply_eq_one_of_coprime hcop, Complex.one_re]
  have ha₀_0 : IsLeast {a : ℕ |
      primePowerSum r ℚ χ (primeOrder ℚ (j₁ + 1)) (a + 1) /
        primePowerSum r ℚ χ (primeOrder ℚ (j₁ + 1)) a ≤
          tailZeta ℚ ((j₁ + 1 : ℕ+) : ℕ) r / 1} 0 := by
    refine ⟨?_, fun a _ ↦ Nat.zero_le a⟩
    dsimp only [Set.mem_ofPred_eq]
    have hcond1 :
        1 + (maxGoodNormBelow ℚ (1 : DirichletCharacter ℂ 1) (j₁ + 1) : ℝ) ^ (-r) ≤
          coprimeTailZeta ℚ ((j₁ + 1 : ℕ+) : ℕ) 1 r :=
      finitenessThreshold_cond1 hr ℚ Nat.one_pos 1 (by simp) (Nat.lt_succ_self (j₁ : ℕ))
    rw [maxGoodNormBelow_one_eq, ← tailZeta_eq_coprimeTailZeta_one] at hcond1
    have hs1 : primePowerSum r ℚ χ (primeOrder ℚ (j₁ + 1)) 1 =
        1 + (Ideal.absNorm (primeOrder ℚ (j₁ + 1)).asIdeal : ℝ) ^ (-r) := by
      rw [primePowerSum_succ_of_chi_re_eq_one r ℚ isRealCharacter_one h1_succ 0,
        primePowerSum_zero, pow_one]
    rw [primePowerSum_zero, div_one, hs1, div_one]
    exact hcond1
  refine ⟨m, hm_pos, χ, ?_⟩
  rw [connectedComponentCount_eq_real χ isRealCharacter_one, hcl_union,
    enatCard_connectedComponents_biUnion_primePower_Icc_of_chi_re_eq_one hr ℚ
      isRealCharacter_one (j₁ + 1) h1_succ zero_lt_one (one_lt_tailZeta hr) ha₀_0]
  norm_cast

/-- There exists `r₀ > 0` such that for every `r > r₀`, the set of connected component counts
`{C_{r, \Q, \chi} : \chi}` equals `{c : ℕ∞ | 0 < c ∧ c < ⊤}`. -/
theorem range_c2 :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r₀ < r →
      {c : ℕ∞ | ∃ (m : ℕ) (_ : 0 < m) (χ : DirichletCharacter ℂ m),
        connectedComponentCount (r : ℂ) ℚ χ = c} = {c : ℕ∞ | 0 < c ∧ c < ⊤} := by
  refine ⟨4, by norm_num, fun r hr ↦ ?_⟩
  have hr1 : 1 < r := by linarith
  ext c; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨m, _, χ, rfl⟩
    refine ⟨?_, connectedComponentCount_lt_top_of_rat hr1 χ⟩
    have hne : Nonempty (ConnectedComponents (closure (Set.range (idealDivisorSum (r : ℂ) ℚ χ)))) :=
      ⟨ConnectedComponents.mk ⟨1, subset_closure ⟨1, idealDivisorSum_one (r : ℂ) ℚ χ⟩⟩⟩
    exact lt_of_lt_of_le zero_lt_one ((ENat.one_le_card_iff_nonempty _).mpr hne)
  · rintro ⟨hc_pos, hc_lt_top⟩
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hc_lt_top.ne
    have hn_pos : 0 < n := by exact_mod_cast hc_pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with h1 | h2
    · rw [← h1, Nat.cast_one]; exact exists_connectedComponentCount_eq_one hr1
    · have hj₂ := two_le_finitenessThreshold_one_of_four_lt hr
      let j₁ := finitenessThreshold ℚ (1 : DirichletCharacter ℂ 1) r
      refine exists_realized_ge_of_step_le_one hr1 j₁ (rangeThresholdIndex_eq_of_two_le hj₂).le ?_
      rw [connectedComponentCount_rangeModulus_finitenessThreshold_eq_two hr]
      exact_mod_cast h2

end Papers.arxiv_2605_26482
