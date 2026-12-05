module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Rishav Gupta, Li Zeyong,
   "Hardness Amplification for (Sparse) LPN", arXiv:2605.10056,
   https://arxiv.org/abs/2605.10056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.IID
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming
public import PaperLib.InformationTheory.Coding.CoveringRate

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.ZMod.Basic
import PaperLib.InformationTheory.Coding.EntropyTail
import PaperLib.InformationTheory.Coding.GeneralizedCovering.EntropyStirling
import PaperLib.InformationTheory.Coding.GilbertVarshamov

/-!
# Preliminaries: Entropy, Chernoff, Bernoulli Distributions, Statistical Distance, and Stirling

This module formalizes Sections 2.1–2.2 (`prelims.tex:19-198`) and Appendix A (`appendix.tex`) of
"Hardness Amplification for (Sparse) LPN" (`arXiv:2605.10056`).

## Main definitions

* `Papers.arxiv_2605_10056.qaryEntropy`: the $q$-ary entropy function $H_q(\rho)$
  (`prelims.tex:21-26`), reusing `Real.qaryEntropyBase`.
* `Papers.arxiv_2605_10056.bernoulliZMod2`: the binary Bernoulli distribution $\mathrm{Ber}(\eta)$
  on `ZMod 2` (`prelims.tex:55-63`).
* `Papers.arxiv_2605_10056.theta`: the $k$-fold binary Bernoulli parity rate
  $\theta_k(\eta) = (1 - (1 - 2\eta)^k) / 2$ (`prelims.tex:74`).
* `Papers.arxiv_2605_10056.bernoulliField`: the $q$-ary Bernoulli distribution
  $\mathrm{Ber}_q(\eta)$ on any finite additive group `F` (`prelims.tex:96-106`).
* `Papers.arxiv_2605_10056.phi`: the $k$-fold $q$-ary Bernoulli sum rate
  $\phi_k(\eta) = 1 - (1 - \eta)^k$ (`prelims.tex:121`).
* `Papers.arxiv_2605_10056.statDist`: statistical (total variation) distance on finite `PMF`s
  (`prelims.tex:150-158`), reusing `Cslib.Probability.StatisticalDistance`.

## Main results

* `Papers.arxiv_2605_10056.entropy_bound_upper`, `entropy_bound_lower`,
  `entropy_bound_lower_asymp`: volume bounds for Hamming balls (`prelims.tex:28-39`).
* `Papers.arxiv_2605_10056.chernoff_lower`, `chernoff_upper`: multiplicative Chernoff bounds
  (`prelims.tex:41-50`).
* `Papers.arxiv_2605_10056.sum_bernoulliZMod2_eq`: parity of $k$ i.i.d. $\mathrm{Ber}(\eta)$
  variables follows $\mathrm{Ber}(\theta_k(\eta))$ (`prelims.tex:65-94`, Lemma `ber_2`).
* `Papers.arxiv_2605_10056.sum_bernoulliField_eq`: sum of $k$ i.i.d. $\mathrm{Ber}_q(\eta)$
  variables follows $\mathrm{Ber}_q(\phi_k(\eta))$ (`prelims.tex:111-141`, Lemma `ber_q`).
* `Papers.arxiv_2605_10056.data_processing_inequality`: data processing inequality for randomized
  kernels (`prelims.tex:162-167`, Lemma `lem:data_processing`).
* `Papers.arxiv_2605_10056.stirling_robbins_bound`: strict Stirling–Robbins factorial bounds
  (`prelims.tex:170-180`, Lemma `Rob`).
* `Papers.arxiv_2605_10056.stirling_binom_bounds`: Stirling binomial coefficient bounds for
  $1 \le s < n$ (`prelims.tex:183-196`, Corollary `lem:aprox_bion`, and `appendix.tex`).
-/

public section

namespace Papers.arxiv_2605_10056

open Filter Real
open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF

/-! ### Section 2.1: $q$-ary Entropy and Hamming Ball Volume Bounds -/

/-- The $q$-ary entropy function
$H_q(\rho) = \rho \log_q(q - 1) - \rho \log_q \rho - (1 - \rho) \log_q(1 - \rho)$
(`prelims.tex:21-26`), defined directly as `Real.qaryEntropyBase`. -/
noncomputable abbrev qaryEntropy (q : ℕ) (ρ : ℝ) : ℝ :=
  Real.qaryEntropyBase q ρ

/-- Explicit base-$q$ logarithmic formula for `qaryEntropy` (`prelims.tex:24`). -/
theorem qaryEntropy_eq_logb (q : ℕ) (ρ : ℝ) :
    qaryEntropy q ρ =
      ρ * Real.logb q ((q : ℝ) - 1) - ρ * Real.logb q ρ - (1 - ρ) * Real.logb q (1 - ρ) :=
  Real.qaryEntropyBase_eq_logb q ρ

/-- Strict upper bound `qaryEntropy q ρ < 1` away from the maximum `1 - 1 / q`. -/
theorem qaryEntropy_lt_one {q : ℕ} (hq : 2 ≤ q) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hne : ρ ≠ 1 - 1 / (q : ℝ)) : qaryEntropy q ρ < 1 :=
  Real.qaryEntropyBase_lt_one hq h0 h1 hne

/-- The cardinality of the Hamming ball of radius `k` in `Fin n → F`, i.e., $B_q(k, n)$
(`prelims.tex:29`). -/
@[expose] noncomputable def hammingBallCard (F : Type*) [Fintype F] [Zero F] (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : Fin n → F ↦ hammingNorm v ≤ k).card

/-- Filter-cardinality characterization of `hammingBallCard`. -/
theorem hammingBallCard_eq_card_filter (F : Type*) [Fintype F] [Zero F] [DecidableEq F]
    (n k : ℕ) :
    hammingBallCard F n k = (Finset.univ.filter fun v : Fin n → F ↦ hammingNorm v ≤ k).card := by
  classical
  simp only [hammingBallCard]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  convert Iff.rfl

/-- The cardinality of the Hamming sphere of exact weight `s` in `Fin n → F`. -/
@[expose] noncomputable def hammingSphereCard (F : Type*) [Fintype F] [Zero F] (n s : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : Fin n → F ↦ hammingNorm v = s).card

/-- Exact formula for the number of vectors in `Fin n → F` of Hamming weight exactly `s`. -/
theorem hammingSphereCard_eq (F : Type*) [Fintype F] [Zero F] (n s : ℕ) :
    hammingSphereCard F n s = n.choose s * (Fintype.card F - 1) ^ s := by
  classical
  let nonzeros : Finset F := Finset.univ.erase 0
  have hcard_nz : nonzeros.card = Fintype.card F - 1 := by
    simp [nonzeros]
  have hfilter :
      (Finset.univ.filter fun v : Fin n → F ↦ hammingNorm v = s) =
        (Finset.powersetCard s (Finset.univ : Finset (Fin n))).biUnion fun S ↦
          Finset.univ.filter fun v : Fin n → F ↦ (Finset.univ.filter fun i ↦ v i ≠ 0) = S := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hv
      refine ⟨Finset.univ.filter fun i ↦ v i ≠ 0, ?_, rfl⟩
      simpa [hammingNorm] using hv
    · rintro ⟨S, hS, rfl⟩
      simpa [hammingNorm] using hS
  rw [hammingSphereCard, hfilter, Finset.card_biUnion]
  · have hterm : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun v : Fin n → F ↦
          (Finset.univ.filter fun i ↦ v i ≠ 0) = S).card =
          (Fintype.card F - 1) ^ s := by
      intro S hS
      have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      let e : {v : Fin n → F // (Finset.univ.filter fun i ↦ v i ≠ 0) = S} ≃
          (S → {x : F // x ≠ 0}) :=
        { toFun := fun v i ↦ ⟨v.1 i.1, by
            have hi : i.1 ∈ Finset.univ.filter (fun j ↦ v.1 j ≠ 0) := by
              rw [v.2]; exact i.2
            exact (Finset.mem_filter.mp hi).2⟩
          invFun := fun f ↦ ⟨fun i ↦ if h : i ∈ S then (f ⟨i, h⟩).1 else 0, by
            ext i
            by_cases hi : i ∈ S
            · simp [hi, (f ⟨i, hi⟩).2]
            · simp [hi]⟩
          left_inv := fun v ↦ by
            apply Subtype.ext
            funext i
            by_cases hi : i ∈ S
            · simp [hi]
            · simp only [hi, ↓reduceDIte]
              by_contra hne
              have : i ∈ S := by
                rw [← v.2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩
              exact hi this
          right_inv := fun f ↦ by
            funext i
            simp [i.2] }
      have hcard_eq :
          (Finset.univ.filter fun v : Fin n → F ↦
            (Finset.univ.filter fun i ↦ v i ≠ 0) = S).card =
            Fintype.card {v : Fin n → F // (Finset.univ.filter fun i ↦ v i ≠ 0) = S} := by
        rw [Fintype.card_subtype]
      rw [hcard_eq, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, hScard]
      have hsub : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
        rw [Fintype.card_subtype, ← hcard_nz]
        congr 1
        ext x
        simp [nonzeros]
      rw [hsub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro S₁ _ S₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

/-- `hammingBallCard F n k` equals `TauCeti.hammingBallVolume (Fintype.card F) n k`. -/
theorem hammingBallCard_eq_hammingBallVolume (F : Type*) [Fintype F] [Zero F] (n k : ℕ) :
    hammingBallCard F n k = TauCeti.hammingBallVolume (Fintype.card F) n k := by
  classical
  have hpart :
      (Finset.univ.filter fun v : Fin n → F ↦ hammingNorm v ≤ k) =
        (Finset.range (k + 1)).biUnion fun j ↦
          Finset.univ.filter fun v : Fin n → F ↦ hammingNorm v = j := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun hv ↦ ⟨hammingNorm v, hv, rfl⟩, fun ⟨j, hj, hv⟩ ↦ hv ▸ hj⟩
  rw [hammingBallCard, hpart, Finset.card_biUnion]
  · rw [TauCeti.hammingBallVolume_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [hammingSphereCard] using hammingSphereCard_eq F n j
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

/-- Upper entropy bound for Hamming balls (`prelims.tex:28-39`, Lemma Entropy Bound):
for $q \ge 2$, $n \ge 1$, $\rho \in [0, 1 - 1/q]$, and $k \le \rho n$,
$B_q(k, n) \le q^{n H_q(\rho)}$. -/
theorem entropy_bound_upper {F : Type*} [Fintype F] [Zero F]
    (hq : 2 ≤ Fintype.card F) {n k : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 - 1 / (Fintype.card F : ℝ)) (hk : (k : ℝ) ≤ ρ * n) :
    (hammingBallCard F n k : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((n : ℝ) * qaryEntropy (Fintype.card F) ρ) := by
  rw [hammingBallCard_eq_hammingBallVolume]
  have hρ1' : ρ ≤ 1 - (Fintype.card F : ℝ)⁻¹ := by rwa [← one_div]
  exact Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le hq hρ0 hρ1' hk

/-- Non-asymptotic lower entropy bound for Hamming balls (`prelims.tex:28-39`):
for $q \ge 2$, $n \ge 1$, and $k / n \le 1 - 1 / q$, $q^{n H_q(k/n)} / (n + 1) \le B_q(k, n)$. -/
theorem entropy_bound_lower {F : Type*} [Fintype F] [Zero F]
    (hq : 2 ≤ Fintype.card F) {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (hα : (k : ℝ) / n ≤ 1 - 1 / (Fintype.card F : ℝ)) :
    (Fintype.card F : ℝ) ^ ((n : ℝ) * qaryEntropy (Fintype.card F) ((k : ℝ) / n)) /
        (n + 1 : ℝ) ≤
      (hammingBallCard F n k : ℝ) := by
  rw [hammingBallCard_eq_hammingBallVolume]
  set q := Fintype.card F
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, zero_div, qaryEntropy, Real.qaryEntropyBase_zero, mul_zero,
      Real.rpow_zero, TauCeti.hammingBallVolume_zero_right, Nat.cast_one]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · have hst := CodingTheory.div_sqrt_eight_mul_rpow_qaryEntropyBase_le_hammingBallVolume
      hq hk_pos hk hα
    have hrad : Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) ≤ (n + 1 : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      set x : ℝ := (k : ℝ) / n
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hk)
      have hquad : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have h8 : 8 * (n : ℝ) * x * (1 - x) ≤ 2 * (n : ℝ) := by
        calc 8 * (n : ℝ) * x * (1 - x) = 8 * (n : ℝ) * (x * (1 - x)) := by ring
          _ ≤ 8 * (n : ℝ) * (1 / 4) := by gcongr
          _ = 2 * (n : ℝ) := by ring
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hkn_lt : k < n := by
      have h1 : (k : ℝ) / n < 1 := lt_of_le_of_lt hα (by
        have : (0 : ℝ) < 1 / (q : ℝ) := by positivity
        linarith)
      have h2 : (k : ℝ) < (n : ℝ) := (div_lt_one hn0).mp h1
      exact_mod_cast h2
    have hsqrt_pos : 0 < Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) := by
      apply Real.sqrt_pos.mpr
      have h1 : 0 < (k : ℝ) / n := by positivity
      have h2 : 0 < 1 - (k : ℝ) / n := sub_pos.mpr ((div_lt_one hn0).mpr (by exact_mod_cast hkn_lt))
      positivity
    have hinv : 1 / ((n : ℝ) + 1) ≤
        1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) :=
      one_div_le_one_div_of_le hsqrt_pos hrad
    have hrpow_nonneg : 0 ≤ (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((k : ℝ) / n)) :=
      Real.rpow_nonneg hq0.le _
    calc (q : ℝ) ^ ((n : ℝ) * qaryEntropy q ((k : ℝ) / n)) / (n + 1 : ℝ)
        = (1 / ((n : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((k : ℝ) / n)) := by
          rw [div_eq_mul_inv, one_div, mul_comm]
      _ ≤ 1 / Real.sqrt (8 * (n : ℝ) * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) *
            (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((k : ℝ) / n)) :=
          mul_le_mul_of_nonneg_right hinv hrpow_nonneg
      _ ≤ (TauCeti.hammingBallVolume q n k : ℝ) := hst

/-- Asymptotic $q^{n H_q(\rho) - o(n)}$ lower (and exact rate) bound for Hamming balls
(`prelims.tex:28-39`): $\frac{1}{n} \log_q B_q(\lfloor \rho n \rfloor, n) \to H_q(\rho)$
as $n \to \infty$, for every $\rho \in [0, 1 - 1/q]$. -/
theorem entropy_bound_lower_asymp {F : Type*} [Fintype F] [Zero F]
    (hq : 2 ≤ Fintype.card F) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 - 1 / (Fintype.card F : ℝ)) :
    Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (Fintype.card F) (hammingBallCard F n ⌊ρ * n⌋₊))
      atTop (nhds (qaryEntropy (Fintype.card F) ρ)) := by
  set q := Fintype.card F
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by positivity
  have hlim := TauCeti.tendsto_logb_binomLeTailProb_div (s := q) (δ := ρ) hq hρ0 hρ1
  have hadd : Tendsto
      (fun n : ℕ ↦ (1 : ℝ) + (1 / (n : ℝ)) *
        Real.logb q (TauCeti.binomLeTailProb n (1 - 1 / (q : ℝ)) ρ))
      atTop (nhds (qaryEntropy q ρ)) := by
    simpa [qaryEntropy] using (tendsto_const_nhds (x := (1 : ℝ))).add hlim
  refine hadd.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hball_pos : (0 : ℝ) < TauCeti.hammingBallVolume q n ⌊ρ * n⌋₊ :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n ⌊ρ * n⌋₊)
  rw [hammingBallCard_eq_hammingBallVolume,
    TauCeti.binomLeTailProb_eq_hammingBallVolume_div (by omega) hρ0
      (hρ1.trans (by linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity])),
    Real.logb_div hball_pos.ne' (pow_ne_zero n hq0.ne'),
    Real.logb_pow, Real.logb_self_eq_one hq1]
  field_simp [hn0]
  ring

/-! ### Section 2.1: Multiplicative Chernoff Bounds -/

/-- Lower-tail multiplicative Chernoff bound (`prelims.tex:41-45`):
for independent $[0, 1]$-valued random variables $X_i$ with $\mathbb{E}[\sum X_i] \ge \mu$ and
$\delta \in (0, 1)$, $\Pr[\sum X_i \le (1 - \delta)\mu] \le \exp(-\delta^2 \mu / 2)$. -/
theorem chernoff_lower {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, a ∈ (p i).support → X i a ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : μ ≤ ∑ i, ∑ a, (p i a).toReal * X i a) (hδ0 : 0 ≤ δ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ∑ i, X i (ω i) ≤ (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 2)) :=
  Cslib.Probability.PMF.pi_sum_le_one_sub_mul p X hX hμ hδ0

/-- Upper-tail multiplicative Chernoff bound (`prelims.tex:46-50`):
for independent $[0, 1]$-valued random variables $X_i$ with $\mathbb{E}[\sum X_i] \le \mu$ and
$\delta \ge 0$, $\Pr[\sum X_i \ge (1 + \delta)\mu] \le \exp(-\delta^2 \mu / (2 + \delta))$. -/
theorem chernoff_upper {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, a ∈ (p i).support → X i a ∈ Set.Icc 0 1) {μ δ : ℝ}
    (hμ : ∑ i, ∑ a, (p i a).toReal * X i a ≤ μ) (hδ0 : 0 ≤ δ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | (1 + δ) * μ ≤ ∑ i, X i (ω i)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / (2 + δ))) :=
  Cslib.Probability.PMF.pi_sum_ge_one_add_mul p X hX hμ hδ0

/-! ### Section 2.1: Binary and General $q$-ary Bernoulli Distributions -/

/-- Binary Bernoulli distribution $\mathrm{Ber}(\eta)$ on `ZMod 2` (`prelims.tex:55-63`):
returns `1` with probability `η` and `0` with probability `1 - η`. -/
noncomputable def bernoulliZMod2 (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : PMF (ZMod 2) :=
  PMF.ofFintype (fun x : ZMod 2 ↦ if x = 1 then ENNReal.ofReal η else ENNReal.ofReal (1 - η))
    (by
      change ∑ x : Fin 2,
          (if (x : ZMod 2) = 1 then ENNReal.ofReal η else ENNReal.ofReal (1 - η)) = 1
      rw [Fin.sum_univ_two]
      have h01 : ((0 : Fin 2) : ZMod 2) ≠ 1 := by decide
      simp only [h01, ↓reduceIte]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one])

/-- Mass of `bernoulliZMod2` at `1`. -/
@[simp]
theorem bernoulliZMod2_apply_one {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    bernoulliZMod2 η h0 h1 1 = ENNReal.ofReal η := by
  simp [bernoulliZMod2]

/-- Mass of `bernoulliZMod2` at `0`. -/
@[simp]
theorem bernoulliZMod2_apply_zero {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    bernoulliZMod2 η h0 h1 0 = ENNReal.ofReal (1 - η) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [bernoulliZMod2, h01]

/-- Real mass of `bernoulliZMod2` at `1`. -/
theorem bernoulliZMod2_toReal_one {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (bernoulliZMod2 η h0 h1 1).toReal = η := by
  rw [bernoulliZMod2_apply_one, ENNReal.toReal_ofReal h0]

/-- Real mass of `bernoulliZMod2` at `0`. -/
theorem bernoulliZMod2_toReal_zero {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (bernoulliZMod2 η h0 h1 0).toReal = 1 - η := by
  rw [bernoulliZMod2_apply_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]

/-- Noise rate of the XOR of $k$ independent $\mathrm{Ber}(\eta)$ variables:
$\theta_k(\eta) = \frac{1 - (1 - 2\eta)^k}{2}$ (`prelims.tex:74`). -/
@[expose] noncomputable def theta (k : ℕ) (η : ℝ) : ℝ :=
  (1 - (1 - 2 * η) ^ k) / 2

/-- For $\eta \in [0, 1]$, $\theta_k(\eta)$ lies in $[0, 1]$. -/
theorem theta_mem_Icc (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    theta k η ∈ Set.Icc 0 1 := by
  have habs : |1 - 2 * η| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow : |(1 - 2 * η) ^ k| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) habs
  rcases abs_le.mp hpow with ⟨hl, hu⟩
  exact ⟨by dsimp [theta]; linarith, by dsimp [theta]; linarith⟩

/-- One-step recurrence for `theta`. -/
theorem theta_succ (k : ℕ) (η : ℝ) :
    theta (k + 1) η = theta k η * (1 - η) + (1 - theta k η) * η := by
  dsimp [theta]
  ring

/-- Upper bound $\theta_k(\eta) \le k \eta$ for $\eta \in [0, 1/2]$ (`prelims.tex:146`). -/
theorem theta_le_mul (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    theta k η ≤ k * η := by
  induction k with
  | zero => simp [theta]
  | succ k ih =>
    have hθ0 : 0 ≤ theta k η := (theta_mem_Icc k h0 (by linarith)).1
    rw [theta_succ]
    push_cast
    nlinarith

/-- Lower bound $\eta \le \theta_k(\eta)$ for $k \ge 1$ and $\eta \in [0, 1/2]$. -/
theorem theta_ge_self {k : ℕ} (hk : 0 < k) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    η ≤ theta k η := by
  dsimp [theta]
  have hpow : (1 - 2 * η) ^ k ≤ (1 - 2 * η) ^ 1 :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  rw [pow_one] at hpow
  linarith

private theorem bernoulliZMod2_add_bernoulliZMod2 {η₁ η₂ : ℝ}
    (h₁0 : 0 ≤ η₁) (h₁1 : η₁ ≤ 1) (h₂0 : 0 ≤ η₂) (h₂1 : η₂ ≤ 1) :
    ((bernoulliZMod2 η₁ h₁0 h₁1).bind fun x ↦
      (bernoulliZMod2 η₂ h₂0 h₂1).map fun y ↦ x + y) =
      bernoulliZMod2 (η₁ * (1 - η₂) + (1 - η₁) * η₂)
        (by nlinarith) (by nlinarith) := by
  ext z
  have hsum : (bernoulliZMod2 η₁ h₁0 h₁1).bind
      (fun x ↦ (bernoulliZMod2 η₂ h₂0 h₂1).map fun y ↦ x + y) z =
      ∑ x : ZMod 2, bernoulliZMod2 η₁ h₁0 h₁1 x * bernoulliZMod2 η₂ h₂0 h₂1 (z - x) := by
    rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (z - x)]
    · simp
    · intro y _ hy
      have hne : ¬(z = x + y) := fun hzx ↦ hy (eq_sub_of_add_eq' hzx.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hsum2 :
      (∑ x : ZMod 2, bernoulliZMod2 η₁ h₁0 h₁1 x * bernoulliZMod2 η₂ h₂0 h₂1 (z - x)) =
      bernoulliZMod2 η₁ h₁0 h₁1 0 * bernoulliZMod2 η₂ h₂0 h₂1 (z - 0) +
      bernoulliZMod2 η₁ h₁0 h₁1 1 * bernoulliZMod2 η₂ h₂0 h₂1 (z - 1) := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
  rw [hsum2]
  have h1m : 1 - (η₁ * (1 - η₂) + (1 - η₁) * η₂) = (1 - η₁) * (1 - η₂) + η₁ * η₂ := by ring
  have hz : z = 0 ∨ z = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z
  rcases hz with rfl | rfl
  · have h01 : (0 : ZMod 2) - 1 = 1 := by decide
    simp only [sub_zero, h01, bernoulliZMod2_apply_zero, bernoulliZMod2_apply_one, h1m]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul h₁0,
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  · simp only [sub_zero, sub_self, bernoulliZMod2_apply_zero, bernoulliZMod2_apply_one]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul h₁0,
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith), add_comm]

/-- Lemma `ber_2` (`prelims.tex:65-94`): the sum (XOR) of $k$ independent $\mathrm{Ber}(\eta)$
random variables over $\mathbb{F}_2$ follows $\mathrm{Ber}(\theta_k(\eta))$. -/
theorem sum_bernoulliZMod2_eq (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (Cslib.Probability.PMF.iid (bernoulliZMod2 η h0 h1) k).map (fun x ↦ ∑ i, x i) =
      bernoulliZMod2 (theta k η) (theta_mem_Icc k h0 h1).1 (theta_mem_Icc k h0 h1).2 := by
  induction k with
  | zero =>
    ext z
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (Fin.elim0 : Fin 0 → ZMod 2)
      (fun b _ hb ↦ absurd (Subsingleton.elim b _) hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have h0_eq : theta 0 η = 0 := by simp [theta]
    have hz : z = 0 ∨ z = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z
    rcases hz with rfl | rfl
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, ↓reduceIte,
        h0_eq, Cslib.Probability.PMF.iid, PMF.pure_apply, bernoulliZMod2_apply_zero, sub_zero,
        ENNReal.ofReal_one]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [Finset.univ_eq_empty, Finset.sum_empty, h10, ↓reduceIte,
        h0_eq, bernoulliZMod2_apply_one, ENNReal.ofReal_zero]
  | succ k ih =>
    have hsplit :
        (Cslib.Probability.PMF.iid (bernoulliZMod2 η h0 h1) (k + 1)).map (fun x ↦ ∑ i, x i) =
          ((Cslib.Probability.PMF.iid (bernoulliZMod2 η h0 h1) k).map (fun x ↦ ∑ i, x i)).bind
            fun s ↦ (bernoulliZMod2 η h0 h1).map fun y ↦ s + y := by
      have hiid : Cslib.Probability.PMF.iid (bernoulliZMod2 η h0 h1) (k + 1) =
          (Cslib.Probability.PMF.iid (bernoulliZMod2 η h0 h1) k).bind fun v ↦
            (bernoulliZMod2 η h0 h1).map fun y ↦ Fin.snoc v y := by
        ext x
        rw [Cslib.Probability.PMF.iid_apply, PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_eq_single (Fin.init x)]
        · rw [Cslib.Probability.PMF.iid_apply, PMF.map_apply, tsum_fintype,
            Finset.sum_eq_single (x (Fin.last k))]
          · simp [Fin.snoc_init_self, Fin.prod_univ_castSucc, Fin.init]
          · intro y _ hy
            have hne : ¬(x = Fin.snoc (Fin.init x) y) := fun hEq ↦ by
              have hlast := congrArg (fun f ↦ f (Fin.last k)) hEq
              simp only [Fin.snoc_last] at hlast
              exact hy hlast.symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv
          have hzero : (bernoulliZMod2 η h0 h1).map (fun y ↦ Fin.snoc v y) x = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hne : ¬(x = Fin.snoc v y) := fun hEq ↦ by
              apply hv
              funext i
              have hi := congrArg (fun f ↦ f i.castSucc) hEq
              simpa [Fin.init] using hi.symm
            simp [hne]
          simp [hzero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hiid, PMF.map_bind, PMF.bind_map]
      congr 1
      funext v
      rw [PMF.map_comp]
      congr 1
      funext y
      simp only [Function.comp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsplit, ih, bernoulliZMod2_add_bernoulliZMod2]
    congr 1
    exact (theta_succ k η).symm

/-- The general $q$-ary Bernoulli distribution $\mathrm{Ber}_q(\eta)$ (`prelims.tex:96-106`) on any
finite type `F` with `0 : F`: puts mass `(1 - η) + η / q` on `0` and `η / q` on each nonzero
element of `F`. -/
noncomputable def bernoulliField (F : Type*) [Fintype F] [Zero F]
    (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : PMF F := by
  classical
  exact PMF.ofFintype
    (fun x : F ↦ if x = 0 then ENNReal.ofReal ((1 - η) + η / Fintype.card F)
      else ENNReal.ofReal (η / Fintype.card F))
    (by
      have hcard_one : 1 ≤ Fintype.card F := Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
      have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr hcard_one
      have hsum :
          (∑ x : F, if x = 0 then ENNReal.ofReal ((1 - η) + η / Fintype.card F)
            else ENNReal.ofReal (η / Fintype.card F)) =
          ENNReal.ofReal ((1 - η) + η / Fintype.card F) +
            ∑ x ∈ Finset.univ.erase (0 : F), ENNReal.ofReal (η / Fintype.card F) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [Finset.ne_of_mem_erase hx]
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
        Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
        rw [Nat.cast_sub hcard_one, Nat.cast_one]
      rw [hcast]
      have heq : (1 - η) + η / (Fintype.card F : ℝ) +
          ((Fintype.card F : ℝ) - 1) * (η / (Fintype.card F : ℝ)) = 1 := by
        field_simp [hcard_pos.ne']
        ring
      rw [heq, ENNReal.ofReal_one])

/-- Exact pointwise mass of `bernoulliField` (`prelims.tex:99-105`). -/
theorem bernoulliField_apply {F : Type*} [Fintype F] [Zero F] [DecidableEq F]
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (x : F) :
    bernoulliField F η h0 h1 x =
      if x = 0 then ENNReal.ofReal ((1 - η) + η / Fintype.card F)
      else ENNReal.ofReal (η / Fintype.card F) := by
  classical
  simp only [bernoulliField, PMF.ofFintype_apply]
  by_cases hx : x = 0 <;> simp [hx]

/-- Real pointwise mass of `bernoulliField` at `0`. -/
@[simp]
theorem bernoulliField_toReal_zero {F : Type*} [Fintype F] [Zero F]
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (bernoulliField F η h0 h1 0).toReal = (1 - η) + η / Fintype.card F := by
  classical
  rw [bernoulliField_apply]
  simp only [↓reduceIte, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 - η) + η / Fintype.card F)]

/-- Real pointwise mass of `bernoulliField` at any nonzero `x : F`. -/
theorem bernoulliField_toReal_ne_zero {F : Type*} [Fintype F] [Zero F]
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {x : F} (hx : x ≠ 0) :
    (bernoulliField F η h0 h1 x).toReal = η / Fintype.card F := by
  classical
  rw [bernoulliField_apply]
  simp only [hx, ↓reduceIte, ENNReal.toReal_ofReal (by positivity : 0 ≤ η / Fintype.card F)]

/-- Probability that a $\mathrm{Ber}_q(\eta)$ sample is nonzero equals $(1 - 1/q)\eta$. -/
theorem bernoulliField_prob_ne_zero {F : Type*} [Fintype F] [Zero F]
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ((bernoulliField F η h0 h1).toOuterMeasure {x | x ≠ 0}).toReal =
      (1 - 1 / (Fintype.card F : ℝ)) * η := by
  have hcomp : ({x : F | x ≠ 0} : Set F)ᶜ = {0} := by
    ext x; simp
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (bernoulliField F η h0 h1) {x : F | x ≠ 0}
  rw [hcomp, PMF.toOuterMeasure_apply_singleton, bernoulliField_toReal_zero] at hadd
  linarith [show (1 - 1 / (Fintype.card F : ℝ)) * η = η - η / Fintype.card F by ring]

/-- Equivalence of binary $\mathrm{Ber}(\eta)$ and $\mathrm{Ber}_2(2\eta)$ for $\eta \in [0, 1/2]$
(`prelims.tex:107`). -/
theorem bernoulliField_zmod2_eq_bernoulliZMod2 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    bernoulliField (ZMod 2) (2 * η) (by linarith) (by linarith) =
      bernoulliZMod2 η h0 (by linarith) := by
  ext x
  rw [bernoulliField_apply]
  fin_cases x
  · change (if (0 : ZMod 2) = 0 then
        ENNReal.ofReal ((1 - 2 * η) + 2 * η / (Fintype.card (ZMod 2) : ℝ))
      else ENNReal.ofReal (2 * η / (Fintype.card (ZMod 2) : ℝ))) =
      bernoulliZMod2 η h0 (by linarith) 0
    simp only [↓reduceIte, ZMod.card, Nat.cast_ofNat, bernoulliZMod2_apply_zero]
    congr 1; ring
  · have hne : (1 : ZMod 2) ≠ 0 := by decide
    change (if (1 : ZMod 2) = 0 then
        ENNReal.ofReal ((1 - 2 * η) + 2 * η / (Fintype.card (ZMod 2) : ℝ))
      else ENNReal.ofReal (2 * η / (Fintype.card (ZMod 2) : ℝ))) =
      bernoulliZMod2 η h0 (by linarith) 1
    simp only [hne, ↓reduceIte, ZMod.card, Nat.cast_ofNat, bernoulliZMod2_apply_one]
    congr 1; ring

/-- Noise rate of the sum of $k$ independent $\mathrm{Ber}_q(\eta)$ variables:
$\phi_k(\eta) = 1 - (1 - \eta)^k$ (`prelims.tex:121`). -/
@[expose] noncomputable def phi (k : ℕ) (η : ℝ) : ℝ :=
  1 - (1 - η) ^ k

/-- For $\eta \in [0, 1]$, $\phi_k(\eta) \in [0, 1]$. -/
theorem phi_mem_Icc (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    phi k η ∈ Set.Icc 0 1 := by
  have hpow0 : 0 ≤ (1 - η) ^ k := pow_nonneg (by linarith) k
  have hpow1 : (1 - η) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact ⟨by dsimp [phi]; linarith, by dsimp [phi]; linarith⟩

/-- One-step recurrence for `phi`. -/
theorem phi_succ (k : ℕ) (η : ℝ) :
    phi (k + 1) η = phi k η + (1 - phi k η) * η := by
  dsimp [phi]
  ring

/-- Upper bound $\phi_k(\eta) \le k \eta$ for $\eta \in [0, 1]$ (`prelims.tex:146`). -/
theorem phi_le_mul (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    phi k η ≤ k * η := by
  induction k with
  | zero => simp [phi]
  | succ k ih =>
    have hφ0 : 0 ≤ phi k η := (phi_mem_Icc k h0 h1).1
    rw [phi_succ]
    push_cast
    nlinarith

/-- Lower bound $\eta \le \phi_k(\eta)$ for $k \ge 1$ and $\eta \in [0, 1]$. -/
theorem phi_ge_self {k : ℕ} (hk : 0 < k) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    η ≤ phi k η := by
  dsimp [phi]
  have hpow : (1 - η) ^ k ≤ (1 - η) ^ 1 :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  rw [pow_one] at hpow
  linarith

/-- Convolution of two general Bernoulli distributions on a finite additive group. -/
private theorem bernoulliField_add_bernoulliField {F : Type*} [AddGroup F] [Fintype F]
    {η₁ η₂ : ℝ} (h₁0 : 0 ≤ η₁) (h₁1 : η₁ ≤ 1) (h₂0 : 0 ≤ η₂) (h₂1 : η₂ ≤ 1) :
    ((bernoulliField F η₁ h₁0 h₁1).bind fun x ↦
      (bernoulliField F η₂ h₂0 h₂1).map fun y ↦ x + y) =
      bernoulliField F (η₁ + (1 - η₁) * η₂) (by nlinarith) (by nlinarith) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  ext z
  rw [PMF.bind_apply, tsum_fintype]
  have hinner : ∀ x : F,
      ((bernoulliField F η₂ h₂0 h₂1).map fun y ↦ x + y) z =
        bernoulliField F η₂ h₂0 h₂1 (-x + z) := fun x ↦ by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (-x + z)]
    · simp
    · intro y _ hy
      have hne : ¬(z = x + y) := fun hEq ↦ hy (by rw [hEq, neg_add_cancel_left])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  -- Split the mass of `bernoulliField F η₁` as `(1 - η₁) δ_0 + (η₁ / q) * 1`
  have hsplit : ∀ x : F,
      bernoulliField F η₁ h₁0 h₁1 x * bernoulliField F η₂ h₂0 h₂1 (-x + z) =
        (if x = 0 then ENNReal.ofReal (1 - η₁) * bernoulliField F η₂ h₂0 h₂1 z else 0) +
        ENNReal.ofReal (η₁ / Fintype.card F) * bernoulliField F η₂ h₂0 h₂1 (-x + z) := fun x ↦ by
    rw [bernoulliField_apply]
    by_cases hx : x = 0
    · subst hx
      simp only [↓reduceIte, neg_zero, zero_add]
      rw [ENNReal.ofReal_add (sub_nonneg.mpr h₁1) (by positivity), add_mul]
    · simp [hx]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hfirst :
      (∑ x : F, if x = 0 then ENNReal.ofReal (1 - η₁) * bernoulliField F η₂ h₂0 h₂1 z else 0) =
        ENNReal.ofReal (1 - η₁) * bernoulliField F η₂ h₂0 h₂1 z := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsecond :
      (∑ x : F, ENNReal.ofReal (η₁ / Fintype.card F) * bernoulliField F η₂ h₂0 h₂1 (-x + z)) =
        ENNReal.ofReal (η₁ / Fintype.card F) := by
    rw [← Finset.mul_sum]
    have hbij : (∑ x : F, bernoulliField F η₂ h₂0 h₂1 (-x + z)) =
        ∑ y : F, bernoulliField F η₂ h₂0 h₂1 y := by
      refine Fintype.sum_equiv ((Equiv.neg F).trans (Equiv.addRight z)) _ _ fun x ↦ rfl
    have hsum1 : ∑ y : F, bernoulliField F η₂ h₂0 h₂1 y = 1 := by
      simpa [tsum_fintype] using (bernoulliField F η₂ h₂0 h₂1).tsum_coe
    rw [hbij, hsum1, mul_one]
  rw [hfirst, hsecond, bernoulliField_apply, bernoulliField_apply]
  by_cases hz : z = 0
  · simp only [hz, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h₁1),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp [hcard_pos.ne']
    ring
  · simp only [hz, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h₁1),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp [hcard_pos.ne']
    ring

/-- Lemma `ber_q` (`prelims.tex:111-141`): the sum of $k$ independent $\mathrm{Ber}_q(\eta)$
random variables over any finite additive group `F` follows $\mathrm{Ber}_q(\phi_k(\eta))$. -/
theorem sum_bernoulliField_eq {F : Type*} [AddCommGroup F] [Fintype F]
    (k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (Cslib.Probability.PMF.iid (bernoulliField F η h0 h1) k).map (fun x ↦ ∑ i, x i) =
      bernoulliField F (phi k η) (phi_mem_Icc k h0 h1).1 (phi_mem_Icc k h0 h1).2 := by
  classical
  induction k with
  | zero =>
    ext z
    rw [PMF.map_apply, tsum_fintype, bernoulliField_apply]
    have h0_eq : phi 0 η = 0 := by simp [phi]
    have hdef : (default : Fin 0 → F) = Fin.elim0 := Subsingleton.elim _ _
    by_cases hz : z = 0
    · subst hz
      simp [h0_eq, hdef, Cslib.Probability.PMF.iid]
    · simp [hz, h0_eq]
  | succ k ih =>
    have hsplit :
        (Cslib.Probability.PMF.iid (bernoulliField F η h0 h1) (k + 1)).map (fun x ↦ ∑ i, x i) =
          ((Cslib.Probability.PMF.iid (bernoulliField F η h0 h1) k).map (fun x ↦ ∑ i, x i)).bind
            fun s ↦ (bernoulliField F η h0 h1).map fun y ↦ s + y := by
      have hiid : Cslib.Probability.PMF.iid (bernoulliField F η h0 h1) (k + 1) =
          (Cslib.Probability.PMF.iid (bernoulliField F η h0 h1) k).bind fun v ↦
            (bernoulliField F η h0 h1).map fun y ↦ Fin.snoc v y := by
        ext x
        rw [Cslib.Probability.PMF.iid_apply, PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_eq_single (Fin.init x)]
        · rw [Cslib.Probability.PMF.iid_apply, PMF.map_apply, tsum_fintype,
            Finset.sum_eq_single (x (Fin.last k))]
          · simp [Fin.snoc_init_self, Fin.prod_univ_castSucc, Fin.init]
          · intro y _ hy
            have hne : ¬(x = Fin.snoc (Fin.init x) y) := fun hEq ↦ by
              have hlast := congrArg (fun f ↦ f (Fin.last k)) hEq
              simp only [Fin.snoc_last] at hlast
              exact hy hlast.symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro v _ hv
          have hzero : (bernoulliField F η h0 h1).map (fun y ↦ Fin.snoc v y) x = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hne : ¬(x = Fin.snoc v y) := fun hEq ↦ by
              apply hv
              funext i
              have hi := congrArg (fun f ↦ f i.castSucc) hEq
              simpa [Fin.init] using hi.symm
            simp [hne]
          simp [hzero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hiid, PMF.map_bind, PMF.bind_map]
      congr 1
      funext v
      rw [PMF.map_comp]
      congr 1
      funext y
      simp only [Function.comp_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsplit, ih, bernoulliField_add_bernoulliField]
    congr 1
    exact (phi_succ k η).symm

/-- Scaling a $\mathrm{Ber}_q(\eta)$ random variable by a nonzero element of a finite field leaves
its distribution invariant. -/
theorem bernoulliField_map_mul_left {F : Type*} [Field F] [Fintype F]
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {c : F} (hc : c ≠ 0) :
    (bernoulliField F η h0 h1).map (fun x ↦ c * x) = bernoulliField F η h0 h1 := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (c⁻¹ * y)]
  · rw [mul_inv_cancel_left₀ hc y]
    simp only [↓reduceIte]
    rw [bernoulliField_apply, bernoulliField_apply]
    have hiff : c⁻¹ * y = 0 ↔ y = 0 := by simp [hc]
    simp [hiff]
  · intro x _ hx
    have hne : ¬(y = c * x) := fun hEq ↦ hx (by rw [hEq, inv_mul_cancel_left₀ hc])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 2.1: Statistical Distance and Data Processing Inequality -/

/-- Statistical (total variation) distance $\Delta(\mathcal{D}_1, \mathcal{D}_2) =
\frac{1}{2} \sum_x |\Pr_{\mathcal{D}_1}[x] - \Pr_{\mathcal{D}_2}[x]|$ (`prelims.tex:150-158`),
reusing `Cslib.Probability.StatisticalDistance`. -/
noncomputable abbrev statDist {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  dist p q

/-- Explicit $\ell_1 / 2$ formula for `statDist` (`prelims.tex:155-157`). -/
theorem statDist_eq {α : Type*} [Fintype α] (p q : PMF α) :
    statDist p q = (∑ x : α, |(p x).toReal - (q x).toReal|) / 2 :=
  Cslib.Probability.PMF.dist_eq p q

/-- Lemma `lem:data_processing` (`prelims.tex:162-167`): data processing inequality for any
randomized function (Markov kernel) `f : α → PMF β`. -/
theorem data_processing_inequality {α β : Type*} [Fintype α] [Fintype β]
    (p q : PMF α) (f : α → PMF β) :
    statDist (p.bind f) (q.bind f) ≤ statDist p q :=
  Cslib.Probability.PMF.dist_bind_le p q f

/-- Deterministic specialization of the data processing inequality (`prelims.tex:162-167`). -/
theorem data_processing_inequality_det {α β : Type*} [Fintype α] [Fintype β]
    (p q : PMF α) (f : α → β) :
    statDist (p.map f) (q.map f) ≤ statDist p q :=
  Cslib.Probability.PMF.dist_map_le p q f

/-! ### Section 2.2 & Appendix A: Stirling–Robbins and Binomial Coefficient Bounds -/

private lemma stirling_sdiff_strict_lower {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) <
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + 1)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum l
  have h0 : 1 / (3 * (2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
      Real.log (Stirling.stirlingSeq (l + 1)) - Real.log (Stirling.stirlingSeq (l + 2)) := by
    have hsingle := sum_le_hasSum ({0} : Finset ℕ) (fun k _ ↦ by positivity) hsum
    rw [Finset.sum_singleton] at hsingle
    refine (le_of_eq ?_).trans hsingle
    have hden_ne : (2 * ((l + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    push_cast at hden_ne ⊢
    field_simp [hden_ne]
    ring
  refine lt_of_lt_of_le ?_ h0
  set u : ℝ := ((l + 1 : ℕ) : ℝ)
  have hu1 : (1 : ℝ) ≤ u := by
    dsimp [u]
    exact_mod_cast (by omega : 1 ≤ l + 1)
  have hd1 : 0 < 12 * u + 1 := by linarith
  have hd2 : 0 < 12 * (u + 1) + 1 := by linarith
  have hd3 : 0 < 3 * (2 * u + 1) ^ 2 := by positivity
  rw [show ((l + 1 + 1 : ℕ) : ℝ) = u + 1 by dsimp [u]; push_cast; ring,
    div_sub_div 1 1 hd1.ne' hd2.ne', div_lt_div_iff₀ (mul_pos hd1 hd2) hd3]
  nlinarith

private lemma stirling_sdiff_strict_upper {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + 1)) <
      1 / (12 * (n : ℝ)) - 1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum l
  set a : ℝ := 2 * ((l + 1 : ℕ) : ℝ) + 1
  have ha : 3 ≤ a := by
    dsimp [a]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) l]
  have ha_pos : 0 < a := by linarith
  have hr_nonneg : 0 ≤ (1 / a) ^ 2 := by positivity
  have hr_lt : (1 / a) ^ 2 < 1 := by
    have h1 : 1 / a < 1 := (div_lt_one ha_pos).mpr (by linarith)
    nlinarith [show 0 < 1 / a by positivity]
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 3 : ℝ) * ((1 / a) ^ 2) ^ (k + 1))
      (((1 / 3 : ℝ) * (1 / a) ^ 2) * (1 - (1 / a) ^ 2)⁻¹) := by
    have h0 := (hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left ((1 / 3 : ℝ) * (1 / a) ^ 2)
    refine h0.congr_fun fun k ↦ ?_
    rw [pow_succ']
    ring
  have hlt : Real.log (Stirling.stirlingSeq (l + 1)) - Real.log (Stirling.stirlingSeq (l + 2)) <
      ((1 / 3 : ℝ) * (1 / a) ^ 2) * (1 - (1 / a) ^ 2)⁻¹ := by
    refine hasSum_lt (i := 1) ?_ ?_ hsum hgeom
    · intro k
      have hk1 : (3 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by norm_num) hk1) (by positivity)
    · have hpos : 0 < ((1 / a) ^ 2) ^ (1 + 1) := by positivity
      have h53 : 1 / (2 * ((1 + 1 : ℕ) : ℝ) + 1) < (1 / 3 : ℝ) := by norm_num
      exact mul_lt_mul_of_pos_right h53 hpos
  refine hlt.trans_eq ?_
  have h1 : (1 : ℝ) - (1 / a) ^ 2 ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
  have ha2 : a ^ 2 - 1 ≠ 0 := by nlinarith
  have hstep : (1 / 3 : ℝ) * (1 / a) ^ 2 * (1 - (1 / a) ^ 2)⁻¹ = 1 / (3 * (a ^ 2 - 1)) := by
    field_simp [ha_pos.ne', h1, ha2]
  rw [hstep]
  have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
  have hl2 : (l : ℝ) + 2 ≠ 0 := by positivity
  have ha_eq : a = 2 * (l : ℝ) + 3 := by dsimp [a]; push_cast; ring
  rw [ha_eq] at ha2 ⊢
  push_cast
  field_simp [ha2, hl1, hl2]
  ring

/-- Lemma `Rob` (`prelims.tex:170-180`, Stirling–Robbins bound): for every integer $n \ge 1$,
$\sqrt{2\pi n} (n/e)^n e^{1/(12n+1)} < n! < \sqrt{2\pi n} (n/e)^n e^{1/(12n)}$. -/
theorem stirling_robbins_bound {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
        Real.exp (1 / (12 * (n : ℝ) + 1)) < (n.factorial : ℝ) ∧
      (n.factorial : ℝ) <
        Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hbase_pos : 0 < Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hlog_base :
      Real.log (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) =
        ((n : ℝ) + 1 / 2) * Real.log n - n + 1 / 2 * Real.log (2 * Real.pi) := by
    rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul (by positivity) hn0.ne',
      Real.log_pow, Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hlog_diff :
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + 1)) =
        (Real.log (n.factorial : ℝ) - ((n : ℝ) + 1 / 2) * Real.log n + n -
          1 / 2 * Real.log (2 * Real.pi)) -
        (Real.log ((n + 1).factorial : ℝ) - (((n + 1 : ℕ) : ℝ) + 1 / 2) *
          Real.log ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) - 1 / 2 * Real.log (2 * Real.pi)) := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Stirling.log_stirlingSeq_formula n,
      Stirling.log_stirlingSeq_formula (n + 1),
      Real.log_mul two_ne_zero hn0.ne', Real.log_mul two_ne_zero hn1_pos.ne',
      Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_div hn1_pos.ne' (Real.exp_pos 1).ne',
      Real.log_exp]
    ring
  have hlo_next := Real.one_div_twelve_mul_add_one_le_log_factorial_sub (m := n + 1) (by omega)
  have hhi_next := Real.log_factorial_sub_le_one_div_twelve_mul (m := n + 1) (by omega)
  have hlo_log : 1 / (12 * (n : ℝ) + 1) <
      Real.log (n.factorial : ℝ) - ((n : ℝ) + 1 / 2) * Real.log n + n -
        1 / 2 * Real.log (2 * Real.pi) := by
    linarith [stirling_sdiff_strict_lower hn]
  have hhi_log :
      Real.log (n.factorial : ℝ) - ((n : ℝ) + 1 / 2) * Real.log n + n -
        1 / 2 * Real.log (2 * Real.pi) < 1 / (12 * (n : ℝ)) := by
    linarith [stirling_sdiff_strict_upper hn]
  constructor
  · rw [← Real.log_lt_log_iff (by positivity) hfac_pos,
      Real.log_mul hbase_pos.ne' (Real.exp_pos _).ne', hlog_base, Real.log_exp]
    linarith
  · rw [← Real.log_lt_log_iff hfac_pos (by positivity),
      Real.log_mul hbase_pos.ne' (Real.exp_pos _).ne', hlog_base, Real.log_exp]
    linarith

private lemma two_rpow_qaryEntropyBase_two_eq {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((s : ℝ) / n)) =
      (n : ℝ) ^ n / ((s : ℝ) ^ s * ((n - s : ℕ) : ℝ) ^ (n - s)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hns0 : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : 1 - (s : ℝ) / n = ((n - s : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hsn.le]
    field_simp [hn0.ne']
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.qaryEntropyBase_def,
    Real.qaryEntropy_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, hsub, Nat.cast_ofNat]
  have hexp :
      Real.log 2 * ((n : ℝ) * ((-(s / n : ℝ) * Real.log ((s : ℝ) / n) +
          -(((n - s : ℕ) : ℝ) / n) * Real.log (((n - s : ℕ) : ℝ) / n)) / Real.log 2)) =
        Real.log ((n : ℝ) ^ n / ((s : ℝ) ^ s * ((n - s : ℕ) : ℝ) ^ (n - s))) := by
    rw [Real.log_div (pow_pos hn0 n).ne' (mul_pos (pow_pos hs0 s) (pow_pos hns0 (n - s))).ne',
      Real.log_mul (pow_pos hs0 s).ne' (pow_pos hns0 (n - s)).ne',
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div hs0.ne' hn0.ne', Real.log_div hns0.ne' hn0.ne']
    have hns_cast : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn.le
    field_simp [hlog2, hn0.ne']
    rw [hns_cast]
    ring
  rw [hexp, Real.exp_log (by positivity)]

/-- Corollary `lem:aprox_bion` (`prelims.tex:183-196`, `appendix.tex`):
for integers $1 \le s < n$,
$$\frac{1}{\sqrt{8 s (1 - s/n)}} \cdot \frac{n^n}{s^s (n-s)^{n-s}} \le \binom{n}{s} \le
  \frac{1}{\sqrt{2\pi s (1 - s/n)}} \cdot \frac{n^n}{s^s (n-s)^{n-s}}.$$
Note that $s < n$ avoids the $1/0$ singularity at $s = n$. -/
theorem stirling_binom_bounds {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    1 / Real.sqrt (8 * (s : ℝ) * (1 - (s : ℝ) / n)) *
        ((n : ℝ) ^ n / ((s : ℝ) ^ s * ((n - s : ℕ) : ℝ) ^ (n - s))) ≤ (n.choose s : ℝ) ∧
      (n.choose s : ℝ) ≤
        1 / Real.sqrt (2 * Real.pi * (s : ℝ) * (1 - (s : ℝ) / n)) *
          ((n : ℝ) ^ n / ((s : ℝ) ^ s * ((n - s : ℕ) : ℝ) ^ (n - s))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : 8 * (n : ℝ) * ((s : ℝ) / n) * (1 - (s : ℝ) / n) =
      8 * (s : ℝ) * (1 - (s : ℝ) / n) := by
    field_simp [hn0.ne']
  have h2 : 2 * Real.pi * (n : ℝ) * ((s : ℝ) / n) * (1 - (s : ℝ) / n) =
      2 * Real.pi * (s : ℝ) * (1 - (s : ℝ) / n) := by
    field_simp [hn0.ne']
  have hpow := two_rpow_qaryEntropyBase_two_eq hs hsn
  refine ⟨?_, ?_⟩
  · have hlo := Real.div_sqrt_eight_mul_rpow_le_natChoose hs hsn
    rwa [h1, hpow] at hlo
  · have hhi := Real.natChoose_le_div_sqrt_two_pi_mul_rpow hs hsn
    rwa [h2, hpow] at hhi

end Papers.arxiv_2605_10056
