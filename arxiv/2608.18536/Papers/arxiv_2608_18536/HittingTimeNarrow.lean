module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.HittingTimeLow
public import Papers.arxiv_2608_18536.StationaryTail

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Hitting Time to a Narrow Weight Range and Rare Downcrossings (Lemmas 3.10–3.12)

This module formalizes Section 3.3's three building-block lemmas from Emile Anand, Elia
Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford
Circuits with Random Matchings* (`arXiv:2608.18536v1`):

* `weightChainMarkovKernel_contraction_le`: Lemma 3.10, one-step $(1 + \sigma)/2$-contraction
  toward $3n/4$ from
  $w \in [n/2, n]$ outside $[(3/4 - \delta)n, (3/4 + \delta)n]$.
* `weightChainHittingTail_nearStationary_highWeight_le`: Lemma 3.11, constant-step hitting bound
  into
  $[(3/4 - \delta)n, (3/4 + \delta)n]$ from $w \in [n/2, n]$.
* `weightChainMarkovKernel_downcross_le`: Lemma 3.12, exponential tail bound on one-step
  downcrossings from
  $[n/2, n]$ to $[0, n/2)$.

## Source correspondence

* `arxiv_ver.tex`, Section 3.3 (lines 971–1036).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. Lemma 3.10: One-Step Contraction Toward $3n / 4$ -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp_sq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp_lt : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [hexp_sq]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- **Lemma 3.10 (Contraction toward $3n/4$ from high weight,
lines 971–994)**: for a reversible two-bit kernel $K$ with $\sigma = \max\{p_{11 \to 11},
1 - p_{11 \to 11}\} < 1$, sufficiently large even $n$ depending only on $K$, $\delta > 0$, and
$w \in [n / 2, n]$ with $|w - 3n/4| > \delta n$,
$\Pr[|X_{t+1} - 3n/4| > \frac{1 + \sigma}{2}|w - 3n/4| \mid X_t = w] \le
2 \exp(-(1 - \sigma)^2 \delta^2 n / 128)$. -/
theorem weightChainMarkovKernel_contraction_le
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    let σ : ℝ := max (K (true, true) (true, true)) (1 - K (true, true) (true, true))
    ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      ∀ {δ : ℝ}, 0 < δ → ∀ (w : Fin (n + 1)), n ≤ 2 * w.1 →
        δ * (n : ℝ) < |(w.1 : ℝ) - 3 * (n : ℝ) / 4| →
        (weightChainMarkovKernel hn hK w).real
            {ℓ | ((1 + σ) / 2) * |(w.1 : ℝ) - 3 * (n : ℝ) / 4| <
              |(ℓ.1 : ℝ) - 3 * (n : ℝ) / 4|} ≤
          2 * Real.exp (-((1 - σ) ^ 2 * δ ^ 2 * (n : ℝ) / 128)) := by
  let p11 : ℝ := K (true, true) (true, true)
  let q : ℝ := 1 - p11
  let σ : ℝ := max p11 q
  change ∃ N : ℕ, _
  have hp11_pos : 0 < p11 := hK.p11_pos
  have hp11_lt : p11 < 1 := hK.p11_lt_one
  have hq_pos : 0 < q := sub_pos.mpr hp11_lt
  have hσ_ge_half : (1 / 2 : ℝ) ≤ σ := by
    have h1 : p11 + q = 1 := by dsimp [q]; ring
    linarith [le_max_left p11 q, le_max_right p11 q]
  have hσ_lt1 : σ < 1 := max_lt hp11_lt (by dsimp [q]; linarith)
  have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt1
  have h1mσ_le_half : 1 - σ ≤ 1 / 2 := by linarith
  have h1mσ_le_p11 : 1 - σ ≤ p11 := by
    dsimp [σ, q]
    have h := le_max_right p11 (1 - p11)
    linarith
  have h1mσ_le_q : 1 - σ ≤ q := by
    dsimp [σ, q]
    have h := le_max_left p11 (1 - p11)
    linarith
  refine ⟨max 16 (Nat.ceil (8 / p11) + 2), fun {n} hn hnN {δ} hδ w hw_lo hdist ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hnN
  have hn_p11 : 8 / p11 + 1 ≤ (n : ℝ) - 1 := by
    have hceil : 8 / p11 + 2 ≤ (n : ℝ) := by
      have h1 : 8 / p11 + 2 ≤ (Nat.ceil (8 / p11) + 2 : ℕ) := by
        push_cast; linarith [Nat.le_ceil (8 / p11)]
      exact h1.trans (by exact_mod_cast le_trans (le_max_right _ _) hnN)
    linarith
  by_cases hsmall : (1 - σ) ^ 2 * δ ^ 2 * (n : ℝ) / 128 ≤ Real.log 2
  · have hexp_ge : 1 / 2 ≤ Real.exp (-((1 - σ) ^ 2 * δ ^ 2 * (n : ℝ) / 128)) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
      exact Real.exp_le_exp.mpr (neg_le_neg hsmall)
    exact measureReal_le_one.trans (by linarith)
  · rw [not_le] at hsmall
    have hnr : (0 : ℝ) < n := by positivity
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      linarith
    have hw_le : w.1 ≤ n := Nat.lt_succ_iff.mp w.2
    have hwr_lo : (n : ℝ) / 2 ≤ (w.1 : ℝ) := by
      have : (n : ℝ) ≤ 2 * (w.1 : ℝ) := by exact_mod_cast hw_lo
      linarith
    have hwr_le : (w.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw_le
    let d : ℝ := (w.1 : ℝ) - 3 * (n : ℝ) / 4
    have hd_abs_le : |d| ≤ (n : ℝ) / 4 := abs_le.mpr
      ⟨by dsimp [d]; linarith only [hwr_lo], by dsimp [d]; linarith only [hwr_le]⟩
    have hδ_lt : δ < 1 / 4 := by
      have : δ * (n : ℝ) < (1 / 4) * (n : ℝ) := by
        calc
          δ * (n : ℝ) < |d| := hdist
          _ ≤ (n : ℝ) / 4 := hd_abs_le
          _ = (1 / 4) * (n : ℝ) := by ring
      nlinarith only [this, hnr]
    have hbig : 512 < (1 - σ) * |d| := by
      have h64 : 64 < (1 - σ) ^ 2 * δ ^ 2 * (n : ℝ) := by
        linarith only [hsmall, half_lt_log_two]
      have hprod_lt : (1 - σ) * δ < 1 / 8 := by
        have h1 : (1 - σ) * δ < (1 / 2) * (1 / 4) :=
          mul_lt_mul' h1mσ_le_half hδ_lt hδ.le (by norm_num)
        linarith only [h1]
      have hpos_rhs : 0 < (1 - σ) * δ * (n : ℝ) := by positivity
      have hmul : (1 - σ) ^ 2 * δ ^ 2 * (n : ℝ) =
          ((1 - σ) * δ) * ((1 - σ) * δ * (n : ℝ)) := by ring
      have h8 : 64 < (1 / 8 : ℝ) * ((1 - σ) * δ * (n : ℝ)) := by
        rw [hmul] at h64
        exact h64.trans (mul_lt_mul_of_pos_right hprod_lt hpos_rhs)
      have hmul_d : (1 - σ) * (δ * (n : ℝ)) < (1 - σ) * |d| :=
        mul_lt_mul_of_pos_left hdist h1mσ_pos
      linarith only [h8, hmul_d]
    let μ : ℝ := oneStepExpectedWeight n K w.1
    let α : ℝ := 1 - 2 * q * (w.1 : ℝ) / ((n : ℝ) - 1)
    let rem : ℝ := ((w.1 : ℝ) / (2 * ((n : ℝ) - 1))) * q
    have hμ_eq : μ - 3 * (n : ℝ) / 4 = α * d + rem := by
      have hsub := oneStepExpectedWeight_sub_eq hn (by omega) hK hw_le
      dsimp only [μ, α, d, rem, q, p11]
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := hnm1.ne'
      have h1 : oneStepExpectedWeight n K w.1 =
          (w.1 : ℝ) + ((w.1 : ℝ) / (2 * ((n : ℝ) - 1))) *
            (1 - K (true, true) (true, true)) * (3 * (n : ℝ) - 4 * (w.1 : ℝ) + 1) := by
        linarith only [hsub]
      rw [h1]
      field_simp [hn1_ne]
      ring
    have hrem_nonneg : 0 ≤ rem := by dsimp [rem]; positivity
    have hrem_le : rem ≤ 1 := by
      dsimp [rem]
      have hdiv : (w.1 : ℝ) / (2 * ((n : ℝ) - 1)) ≤ 1 := by
        rw [div_le_one (by linarith only [hnm1])]
        have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
        linarith only [hwr_le, this]
      have hq1 : q ≤ 1 := by dsimp [q]; linarith only [hp11_pos]
      exact (mul_le_of_le_one_left hq_pos.le hdiv).trans hq1
    have h2q_div_le : 2 * q / ((n : ℝ) - 1) ≤ p11 / 4 := by
      have h8 : 8 / p11 ≤ (n : ℝ) - 1 := by linarith only [hn_p11]
      have hinv : ((n : ℝ) - 1)⁻¹ ≤ p11 / 8 := by
        rw [inv_eq_one_div, div_le_div_iff₀ hnm1 (by norm_num)]
        have := (div_le_iff₀ hp11_pos).mp h8
        linarith only [this]
      have hq_le1 : q ≤ 1 := by dsimp [q]; linarith only [hp11_pos]
      calc
        2 * q / ((n : ℝ) - 1) = (2 * q) * ((n : ℝ) - 1)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (2 * 1) * (p11 / 8) :=
            mul_le_mul (by linarith only [hq_le1]) hinv (by positivity) (by norm_num)
        _ = p11 / 4 := by ring
    have hα_lo : -(σ - 3 / 4 * (1 - σ)) ≤ α := by
      have hdiv_le : 2 * q * (w.1 : ℝ) / ((n : ℝ) - 1) ≤ 2 * q + 2 * q / ((n : ℝ) - 1) := by
        have hstep : 2 * q * (w.1 : ℝ) ≤ 2 * q * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hwr_le (by positivity)
        have hstep2 : 2 * q * (w.1 : ℝ) / ((n : ℝ) - 1) ≤ 2 * q * (n : ℝ) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_right hstep hnm1.le
        have hsplit : 2 * q * (n : ℝ) / ((n : ℝ) - 1) = 2 * q + 2 * q / ((n : ℝ) - 1) := by
          have hn1_ne : (n : ℝ) - 1 ≠ 0 := hnm1.ne'
          field_simp [hn1_ne]; ring
        linarith only [hstep2, hsplit]
      dsimp only [α, q] at hdiv_le h2q_div_le ⊢
      have hσ_q : q ≤ σ := le_max_right p11 q
      dsimp only [q] at hσ_q
      linarith only [hdiv_le, h2q_div_le, h1mσ_le_p11, hσ_q]
    have hα_ub_all : α ≤ σ := by
      have h2w_gt : (n : ℝ) - 1 ≤ 2 * (w.1 : ℝ) := by linarith only [hwr_lo]
      have hdiv_ge : q ≤ 2 * q * (w.1 : ℝ) / ((n : ℝ) - 1) := by
        rw [le_div_iff₀ hnm1]
        have h := mul_le_mul_of_nonneg_left h2w_gt hq_pos.le
        linarith only [h]
      dsimp only [α]
      have hσ_p11 : p11 ≤ σ := le_max_left p11 q
      dsimp only [q] at hdiv_ge ⊢
      linarith only [hdiv_ge, hσ_p11]
    have hcontract_mean : |μ - 3 * (n : ℝ) / 4| ≤ σ * |d| := by
      rw [hμ_eq]
      by_cases hw58 : 5 * (n : ℝ) ≤ 8 * (w.1 : ℝ)
      · have hdiv_ge54 : (5 / 4 : ℝ) * q ≤ 2 * q * (w.1 : ℝ) / ((n : ℝ) - 1) := by
          rw [le_div_iff₀ hnm1]
          have h5n : 5 * ((n : ℝ) - 1) ≤ 8 * (w.1 : ℝ) := by linarith only [hw58]
          have hmul := mul_le_mul_of_nonneg_left h5n hq_pos.le
          linarith only [hmul]
        have hα_hi : α ≤ σ - (1 - σ) / 4 := by
          have hσ_p11 : p11 ≤ σ := le_max_left p11 q
          dsimp only [α, q] at hdiv_ge54 ⊢
          linarith only [hdiv_ge54, hσ_p11, h1mσ_le_q]
        have hα_lo' : -(σ - (1 - σ) / 4) ≤ α := by linarith only [hα_lo, h1mσ_pos]
        have hα_abs : |α| ≤ σ - (1 - σ) / 4 := abs_le.mpr ⟨hα_lo', hα_hi⟩
        calc
          |α * d + rem| ≤ |α * d| + |rem| := abs_add_le _ _
          _ = |α| * |d| + rem := by rw [abs_mul, abs_of_nonneg hrem_nonneg]
          _ ≤ (σ - (1 - σ) / 4) * |d| + 1 :=
              add_le_add (mul_le_mul_of_nonneg_right hα_abs (abs_nonneg _)) hrem_le
          _ = σ * |d| - ((1 - σ) * |d| / 4 - 1) := by ring
          _ ≤ σ * |d| := by linarith only [hbig]
      · rw [not_le] at hw58
        have hd_neg : d < 0 := by dsimp [d]; linarith only [hw58]
        have hd_abs : |d| = -d := abs_of_neg hd_neg
        have hhi : α * d + rem ≤ σ * |d| := by
          have hneg_le : -α ≤ σ - 3 / 4 * (1 - σ) := by linarith only [hα_lo]
          have hαd : α * d ≤ (σ - 3 / 4 * (1 - σ)) * |d| := by
            have hmul := mul_le_mul_of_nonneg_right hneg_le (abs_nonneg d)
            rw [hd_abs, neg_mul_neg] at hmul
            rw [hd_abs]
            exact hmul
          calc
            α * d + rem ≤ (σ - 3 / 4 * (1 - σ)) * |d| + 1 := add_le_add hαd hrem_le
            _ = σ * |d| - (3 / 4 * ((1 - σ) * |d|) - 1) := by ring
            _ ≤ σ * |d| := by linarith only [hbig]
        have hlo : -(σ * |d|) ≤ α * d + rem := by
          have hαd : -(σ * |d|) ≤ α * d := by
            have hmul := mul_le_mul_of_nonneg_right hα_ub_all (abs_nonneg d)
            rw [hd_abs, mul_neg] at hmul
            rw [hd_abs, mul_neg]
            linarith only [hmul]
          linarith only [hαd, hrem_nonneg]
        exact abs_le.mpr ⟨hlo, hhi⟩
    let lam : ℝ := (1 - σ) * δ * (n : ℝ) / 2
    have hlam_pos : 0 < lam := by positivity
    have hw_pos : 0 < w.1 := by
      have : (8 : ℝ) ≤ (w.1 : ℝ) := by
        have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
        linarith only [hwr_lo, this]
      exact_mod_cast (by linarith only [this] : (0 : ℝ) < (w.1 : ℝ))
    have hwr_pos : (0 : ℝ) < (w.1 : ℝ) := by exact_mod_cast hw_pos
    have hsub :
        {ℓ : Fin (n + 1) | ((1 + σ) / 2) * |d| < |(ℓ.1 : ℝ) - 3 * (n : ℝ) / 4|} ⊆
          {ℓ : Fin (n + 1) | lam < (ℓ.1 : ℝ) - μ} ∪
            {ℓ : Fin (n + 1) | (ℓ.1 : ℝ) - μ < -lam} := by
      intro ℓ hℓ
      change ((1 + σ) / 2) * |d| < |(ℓ.1 : ℝ) - 3 * (n : ℝ) / 4| at hℓ
      have htri : |(ℓ.1 : ℝ) - 3 * (n : ℝ) / 4| ≤ |(ℓ.1 : ℝ) - μ| + |μ - 3 * (n : ℝ) / 4| := by
        simpa [sub_add_sub_cancel] using abs_add_le ((ℓ.1 : ℝ) - μ) (μ - 3 * (n : ℝ) / 4)
      have hlam_lt : lam < |(ℓ.1 : ℝ) - μ| := by
        have h1 : ((1 - σ) / 2) * (δ * (n : ℝ)) < ((1 - σ) / 2) * |d| :=
          mul_lt_mul_of_pos_left hdist (by linarith only [h1mσ_pos])
        have hlam_eq : lam = ((1 - σ) / 2) * (δ * (n : ℝ)) := by dsimp [lam]; ring
        linarith only [htri, hℓ, hcontract_mean, h1, hlam_eq]
      rcases lt_abs.mp hlam_lt with hlt | hlt
      · exact Or.inl hlt
      · exact Or.inr (by change (ℓ.1 : ℝ) - μ < -lam; linarith only [hlt])
    have hup := weightChainMarkovKernel_upper_tail_lt hn hK w hlam_pos.le
    have hlo := weightChainMarkovKernel_lower_tail_lt hn hK w hlam_pos.le
    have hexp_le : -lam ^ 2 / (32 * (w.1 : ℝ)) ≤ -((1 - σ) ^ 2 * δ ^ 2 * (n : ℝ) / 128) := by
      have hlam_sq : lam ^ 2 / (32 * (n : ℝ)) = (1 - σ) ^ 2 * δ ^ 2 * (n : ℝ) / 128 := by
        dsimp [lam]; field_simp [hnr.ne']; ring
      have hw_div : lam ^ 2 / (32 * (n : ℝ)) ≤ lam ^ 2 / (32 * (w.1 : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hwr_le])
      rw [neg_div]; linarith only [hlam_sq, hw_div]
    have hbound := (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add hup hlo))
    refine hbound.trans ?_
    have hexp_mon := Real.exp_le_exp.mpr hexp_le
    linarith

/-! ### 2. Lemma 3.11: Constant-Step Hitting Time into $[(3/4 - \delta)n, (3/4 + \delta)n]$ -/

private lemma hittingAfter_zero_gt_iff {α : Type*} (S : Set α) (ω : ℕ → α) (T : ℕ) :
    (T : WithTop ℕ) < MeasureTheory.hittingAfter (fun k (ω : ℕ → α) ↦ ω k) S 0 ω ↔
      ∀ k ≤ T, ω k ∉ S := by
  constructor
  · intro h k hk
    exact MeasureTheory.notMem_of_lt_hittingAfter
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hk) h) (Nat.zero_le k)
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hne : MeasureTheory.hittingAfter (fun k (ω : ℕ → α) ↦ ω k) S 0 ω ≠ ⊤ :=
      fun htop ↦ by simp [htop] at hle
    have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
    obtain ⟨s, hs_eq⟩ := WithTop.ne_top_iff_exists.mp hne
    have hst : s ≤ T := by
      rw [← hs_eq] at hle
      exact WithTop.coe_le_coe.mp hle
    rw [← hs_eq] at hmem
    exact h s hst hmem

/-- **Lemma 3.11 (Constant-step hitting time into $[(3/4 - \delta)n, (3/4 + \delta)n]$, lines
998–1006)**: for a reversible two-bit kernel $K$ and any
$\delta > 0$, there exist $N_{\mathrm{step}} \ge 1$ and $N \in \mathbb{N}$ such that for all even
$n \ge N$ and all $w_0 \in [n / 2, n]$,
$\Pr_{w_0}[T_{\mathrm{hit}}([(3/4 - \delta)n, (3/4 + \delta)n]) > N_{\mathrm{step}}] \le
2 N_{\mathrm{step}} \exp(-(1 - \sigma)^2 \delta^2 n / 128)$. -/
theorem weightChainHittingTail_nearStationary_highWeight_le
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K)
    {δ : ℝ} (hδ : 0 < δ) :
    let σ : ℝ := max (K (true, true) (true, true)) (1 - K (true, true) (true, true))
    ∃ N_step : ℕ, 1 ≤ N_step ∧ ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      ∀ (w₀ : Fin (n + 1)), w₀ ∈ highWeightSet n →
        weightChainHittingTailProb hn hK w₀ (nearStationarySet n δ) N_step ≤
          2 * (N_step : ℝ) * Real.exp (-((1 - σ) ^ 2 * δ ^ 2 * (n : ℝ) / 128)) := by
  let p11 : ℝ := K (true, true) (true, true)
  let σ : ℝ := max p11 (1 - p11)
  change ∃ N_step : ℕ, 1 ≤ N_step ∧ _
  have hσ_ge_half : (1 / 2 : ℝ) ≤ σ := by
    linarith [le_max_left p11 (1 - p11), le_max_right p11 (1 - p11)]
  have hσ_lt1 : σ < 1 := max_lt hK.p11_lt_one (sub_lt_self 1 hK.p11_pos)
  let r : ℝ := (1 + σ) / 2
  have hr_ge : (3 / 4 : ℝ) ≤ r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt1
  let N_step : ℕ :=
    if δ < 1 / 4 then Nat.ceil (Real.log (δ / 4) / Real.log r) + 1 else 1
  have hN_pos : 1 ≤ N_step := by
    dsimp [N_step]; split_ifs
    · exact Nat.le_add_left 1 _
    · exact le_rfl
  obtain ⟨N₀, hN₀⟩ := weightChainMarkovKernel_contraction_le hK
  refine ⟨N_step, hN_pos, max N₀ 2, fun {n} hn hnN w₀ hw₀ ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hnN
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  rw [weightChainHittingTailProb_def]
  let E_hit : Set (ℕ → Fin (n + 1)) :=
    {ω | (N_step : WithTop ℕ) <
      MeasureTheory.hittingAfter (fun k (ω : ℕ → Fin (n + 1)) ↦ ω k)
        (nearStationarySet n δ) 0 ω}
  change (weightChainPathLaw hn hK w₀).real E_hit ≤ _
  by_cases hδ_quarter : 1 / 4 ≤ δ
  · have hmem_w₀ : w₀ ∈ nearStationarySet n δ := by
      rw [mem_nearStationarySet]
      have hw₀_ge : (n : ℝ) / 2 ≤ (w₀.1 : ℝ) := by
        have : (n : ℝ) ≤ 2 * (w₀.1 : ℝ) := by
          exact_mod_cast (mem_highWeightSet n w₀).mp hw₀
        linarith
      have hw₀_le : (w₀.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp w₀.2
      have habs : |(w₀.1 : ℝ) - 3 * (n : ℝ) / 4| ≤ (n : ℝ) / 4 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact habs.trans (by nlinarith [show (0 : ℝ) ≤ n by positivity])
    have hnull : (weightChainPathLaw hn hK w₀) {ω | ω 0 ≠ w₀} = 0 := by
      have hpre : {ω : ℕ → Fin (n + 1) | ω 0 ≠ w₀} = (fun ω ↦ ω 0) ⁻¹' {w₀}ᶜ := rfl
      change (markovChainLaw (Measure.dirac w₀) (weightChainMarkovKernel hn hK)) _ = 0
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0)
        (measurableSet_singleton w₀).compl, markovChainLaw_map_eval_zero]
      simp
    have hsub_null : E_hit ⊆ {ω | ω 0 ≠ w₀} := by
      intro ω hω h0
      have hnot := (hittingAfter_zero_gt_iff (nearStationarySet n δ) ω N_step).mp hω 0
        (Nat.zero_le N_step)
      exact hnot (h0 ▸ hmem_w₀)
    have hzero : (weightChainPathLaw hn hK w₀).real E_hit = 0 := by
      rw [Measure.real_def, measure_mono_null hsub_null hnull, ENNReal.toReal_zero]
    rw [hzero]
    positivity
  · rw [not_le] at hδ_quarter
    have hrN_lt : r ^ N_step < δ / 4 := by
      have hceil : Real.log (δ / 4) / Real.log r < (N_step : ℝ) := by
        have hN_eq : N_step = Nat.ceil (Real.log (δ / 4) / Real.log r) + 1 := by
          dsimp [N_step]; simp only [hδ_quarter, ↓reduceIte]
        rw [hN_eq]; push_cast
        linarith [Nat.le_ceil (Real.log (δ / 4) / Real.log r)]
      have hmul_log : (N_step : ℝ) * Real.log r < Real.log (δ / 4) :=
        (div_lt_iff_of_neg hlogr_neg).mp hceil
      rw [← Real.log_pow r N_step] at hmul_log
      exact (Real.log_lt_log_iff (pow_pos hr_pos _) (by positivity)).mp hmul_log
    let badU : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun u : Fin (n + 1) ↦ n ≤ 2 * u.1 ∧ δ * (n : ℝ) < |(u.1 : ℝ) - 3 * n / 4|
    let BadNext (u : Fin (n + 1)) : Set (Fin (n + 1)) :=
      {ℓ | r * |(u.1 : ℝ) - 3 * (n : ℝ) / 4| < |(ℓ.1 : ℝ) - 3 * (n : ℝ) / 4|}
    let E_step (s : ℕ) : Set (ℕ → Fin (n + 1)) :=
      ⋃ u ∈ badU, ({ω : ℕ → Fin (n + 1) | ω s = u} ∩ (fun ω ↦ ω (s + 1)) ⁻¹' BadNext u)
    have hsub_ev : E_hit ∩ {ω | ω 0 = w₀} ⊆ ⋃ s ∈ Finset.range N_step, E_step s := by
      rintro ω ⟨hω_hit, hω0⟩
      by_contra hnone
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and] at hnone
      have hno_step : ∀ s < N_step, ∀ u ∈ badU, ω s = u → ω (s + 1) ∉ BadNext u := by
        intro s hs u hu hsu hbad
        apply hnone s hs
        exact Set.mem_iUnion₂.mpr ⟨u, hu, hsu, hbad⟩
      have hnot_near : ∀ s ≤ N_step, ω s ∉ nearStationarySet n δ :=
        (hittingAfter_zero_gt_iff (nearStationarySet n δ) ω N_step).mp hω_hit
      have hind : ∀ s ≤ N_step,
          ω s ∈ highWeightSet n ∧ |(ω s).1 - 3 * (n : ℝ) / 4| ≤ r ^ s * ((n : ℝ) / 4) := by
        intro s
        induction s with
        | zero =>
          intro _
          refine ⟨hω0 ▸ hw₀, ?_⟩
          have hw₀_ge : (n : ℝ) / 2 ≤ ((ω 0).1 : ℝ) := by
            have : (n : ℝ) ≤ 2 * ((ω 0).1 : ℝ) := by
              exact_mod_cast (mem_highWeightSet n (ω 0)).mp (hω0 ▸ hw₀)
            linarith
          have hw₀_le : ((ω 0).1 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (ω 0).2
          simpa using abs_le.mpr ⟨by linarith, by linarith⟩
        | succ s ih =>
          intro hs_le
          obtain ⟨hs_hi, hs_dist⟩ := ih (Nat.le_of_succ_le hs_le)
          have hs_lt : s < N_step := Nat.lt_of_succ_le hs_le
          have hs_not : ω s ∉ nearStationarySet n δ := hnot_near s (Nat.le_of_succ_le hs_le)
          have hs_gt : δ * (n : ℝ) < |((ω s).1 : ℝ) - 3 * (n : ℝ) / 4| := by
            rwa [mem_nearStationarySet, not_le] at hs_not
          have hu_mem : ω s ∈ badU :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_highWeightSet n _).mp hs_hi, hs_gt⟩
          have hstep_le : |((ω (s + 1)).1 : ℝ) - 3 * (n : ℝ) / 4| ≤
              r * |((ω s).1 : ℝ) - 3 * (n : ℝ) / 4| := by
            have hnot_bad := hno_step s hs_lt (ω s) hu_mem rfl
            simpa only [BadNext, Set.mem_ofPred_eq, not_lt] using hnot_bad
          have hdist_succ :
              |((ω (s + 1)).1 : ℝ) - 3 * (n : ℝ) / 4| ≤ r ^ (s + 1) * ((n : ℝ) / 4) := by
            calc
              |((ω (s + 1)).1 : ℝ) - 3 * (n : ℝ) / 4|
                  ≤ r * |((ω s).1 : ℝ) - 3 * (n : ℝ) / 4| := hstep_le
              _ ≤ r * (r ^ s * ((n : ℝ) / 4)) := mul_le_mul_of_nonneg_left hs_dist hr_pos.le
              _ = r ^ (s + 1) * ((n : ℝ) / 4) := by rw [pow_succ']; ring
          have hr_pow_le : r ^ (s + 1) ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
          have hquarter : |((ω (s + 1)).1 : ℝ) - 3 * (n : ℝ) / 4| ≤ (n : ℝ) / 4 := by
            have hnn : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
            calc
              |((ω (s + 1)).1 : ℝ) - 3 * (n : ℝ) / 4| ≤ r ^ (s + 1) * ((n : ℝ) / 4) := hdist_succ
              _ ≤ 1 * ((n : ℝ) / 4) := mul_le_mul_of_nonneg_right hr_pow_le hnn
              _ = (n : ℝ) / 4 := one_mul _
          have hlo_n : (n : ℝ) / 2 ≤ ((ω (s + 1)).1 : ℝ) := by
            linarith [(abs_le.mp hquarter).1]
          have hhi_n : n ≤ 2 * (ω (s + 1)).1 := by
            exact_mod_cast (show (n : ℝ) ≤ 2 * ((ω (s + 1)).1 : ℝ) by linarith)
          exact ⟨(mem_highWeightSet n _).mpr hhi_n, hdist_succ⟩
      have hN_dist := (hind N_step le_rfl).2
      have hN_in : ω N_step ∈ nearStationarySet n δ := by
        rw [mem_nearStationarySet]
        have hnn : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
        calc
          |((ω N_step).1 : ℝ) - 3 * (n : ℝ) / 4| ≤ r ^ N_step * ((n : ℝ) / 4) := hN_dist
          _ ≤ (δ / 4) * ((n : ℝ) / 4) := mul_le_mul_of_nonneg_right hrN_lt.le hnn
          _ ≤ δ * (n : ℝ) := by nlinarith
      exact hnot_near N_step le_rfl hN_in
    let q_step : ℝ := 2 * Real.exp (-((1 - σ) ^ 2 * δ ^ 2 * (n : ℝ) / 128))
    have hq_nonneg : 0 ≤ q_step := by dsimp [q_step]; positivity
    have hnull0 : (weightChainPathLaw hn hK w₀) {ω | ω 0 ≠ w₀} = 0 := by
      have hpre : {ω : ℕ → Fin (n + 1) | ω 0 ≠ w₀} = (fun ω ↦ ω 0) ⁻¹' {w₀}ᶜ := rfl
      change (markovChainLaw (Measure.dirac w₀) (weightChainMarkovKernel hn hK)) _ = 0
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0)
        (measurableSet_singleton w₀).compl, markovChainLaw_map_eval_zero]
      simp
    have hstep_meas (s : ℕ) :
        (weightChainPathLaw hn hK w₀) (E_step s) ≤ ENNReal.ofReal q_step := by
      let P := weightChainPathLaw hn hK w₀
      let κ := weightChainMarkovKernel hn hK
      have hP_eq : P = markovChainLaw (Measure.dirac w₀) κ := rfl
      calc
        P (E_step s) ≤ ∑ u ∈ badU, P ({ω | ω s = u} ∩ (fun ω ↦ ω (s + 1)) ⁻¹' BadNext u) :=
          measure_biUnion_finset_le _ _
        _ = ∑ u ∈ badU, P {ω | ω s = u} * κ u (BadNext u) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hBu : MeasurableSet[Filtration.piLE s] {ω : ℕ → Fin (n + 1) | ω s = u} :=
            (MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ ↦ Fin (n + 1)) s)
              (measurableSet_singleton u)
          have hCu : MeasurableSet (BadNext u) := (Set.toFinite _).measurableSet
          rw [hP_eq,
            Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac w₀) κ s hBu hCu]
          have hcon : ∫⁻ ω in {ω : ℕ → Fin (n + 1) | ω s = u}, κ (ω s) (BadNext u)
                ∂markovChainLaw (Measure.dirac w₀) κ =
              ∫⁻ _ in {ω : ℕ → Fin (n + 1) | ω s = u}, κ u (BadNext u)
                ∂markovChainLaw (Measure.dirac w₀) κ :=
            setLIntegral_congr_fun (Filtration.le _ s _ hBu) fun ω hω ↦ by
              rw [show ω s = u from hω]
          rw [hcon, setLIntegral_const, mul_comm]
        _ ≤ ∑ u ∈ badU, P {ω | ω s = u} * ENNReal.ofReal q_step := by
          refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ bot_le
          have hu' := Finset.mem_filter.mp hu
          have hcon := hN₀ hn hnN₀ hδ u hu'.2.1 hu'.2.2
          have hmeas : (κ u (BadNext u)).toReal ≤ q_step := by
            simpa only [Measure.real_def] using hcon
          have hne_top : κ u (BadNext u) ≠ ⊤ := measure_ne_top _ _
          rw [← ENNReal.ofReal_toReal hne_top]
          exact ENNReal.ofReal_le_ofReal hmeas
        _ = (∑ u ∈ badU, P {ω | ω s = u}) * ENNReal.ofReal q_step := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ENNReal.ofReal q_step := by
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          have hdisj : (badU : Set (Fin (n + 1))).PairwiseDisjoint
              (fun u ↦ {ω : ℕ → Fin (n + 1) | ω s = u}) := by
            intro u₁ _ u₂ _ hne
            rw [Function.onFun, Set.disjoint_left]
            intro ω h1 h2; exact hne (h1.symm.trans h2)
          rw [← MeasureTheory.measure_biUnion_finset hdisj
            (fun u _ ↦ (measurableSet_singleton u).preimage (measurable_pi_apply s))]
          change (markovChainLaw (Measure.dirac w₀) κ) _ ≤ 1
          exact prob_le_one
        _ = ENNReal.ofReal q_step := one_mul _
    have hE_le : (weightChainPathLaw hn hK w₀) E_hit ≤
        (N_step : ENNReal) * ENNReal.ofReal q_step := by
      have h1 : (weightChainPathLaw hn hK w₀) E_hit ≤
          (weightChainPathLaw hn hK w₀) (E_hit ∩ {ω | ω 0 = w₀}) +
            (weightChainPathLaw hn hK w₀) {ω | ω 0 ≠ w₀} := by
        refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
        by_cases h0 : ω 0 = w₀
        · exact Or.inl ⟨hω, h0⟩
        · exact Or.inr h0
      rw [hnull0, add_zero] at h1
      calc
        (weightChainPathLaw hn hK w₀) E_hit
            ≤ (weightChainPathLaw hn hK w₀) (E_hit ∩ {ω | ω 0 = w₀}) := h1
        _ ≤ (weightChainPathLaw hn hK w₀) (⋃ s ∈ Finset.range N_step, E_step s) :=
            measure_mono hsub_ev
        _ ≤ ∑ s ∈ Finset.range N_step, (weightChainPathLaw hn hK w₀) (E_step s) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _s ∈ Finset.range N_step, ENNReal.ofReal q_step :=
            Finset.sum_le_sum fun s _ ↦ hstep_meas s
        _ = (N_step : ENNReal) * ENNReal.ofReal q_step := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Measure.real_def]
    have hmul_eq : (N_step : ENNReal) * ENNReal.ofReal q_step =
        ENNReal.ofReal ((N_step : ℝ) * q_step) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg N_step), ENNReal.ofReal_natCast]
    have hle_real := ENNReal.toReal_mono (hmul_eq ▸ ENNReal.ofReal_ne_top) hE_le
    rw [hmul_eq, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hq_nonneg)] at hle_real
    exact hle_real.trans_eq (by dsimp [q_step]; ring)

/-! ### 3. Lemma 3.12: Rare Downcrossings from $[n/2, n]$ -/

/-- **Lemma 3.12 (Rare downcrossings from $[n/2, n]$,
lines 1010–1036)**: for a reversible two-bit kernel $K$ and sufficiently large even $n$ depending
only on $K$, uniformly over all $w \in [n / 2, n]$,
$\Pr[X_{t+1} < n / 2 \mid X_t = w] \le \exp(-(1 - \sigma)^2 n / 512)$. -/
theorem weightChainMarkovKernel_downcross_le
    {K : (Bool × Bool) → (Bool × Bool) → ℝ} (hK : IsReversibleTwoBitKernel K) :
    let σ : ℝ := max (K (true, true) (true, true)) (1 - K (true, true) (true, true))
    ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      ∀ (w : Fin (n + 1)), n ≤ 2 * w.1 →
        (weightChainMarkovKernel hn hK w).real {ℓ | 2 * ℓ.1 < n} ≤
          Real.exp (-((1 - σ) ^ 2 * (n : ℝ) / 512)) := by
  let p11 : ℝ := K (true, true) (true, true)
  let q : ℝ := 1 - p11
  let σ : ℝ := max p11 q
  change ∃ N : ℕ, _
  have hp11_pos : 0 < p11 := hK.p11_pos
  have hp11_lt : p11 < 1 := hK.p11_lt_one
  have hq_pos : 0 < q := sub_pos.mpr hp11_lt
  have hσ_lt1 : σ < 1 := max_lt hp11_lt (by dsimp [q]; linarith)
  have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt1
  have h1mσ_le_p11 : 1 - σ ≤ p11 := by
    dsimp [σ, q]; linarith [le_max_right p11 (1 - p11)]
  have h1mσ_le_q : 1 - σ ≤ q := by
    dsimp [σ, q]; linarith [le_max_left p11 (1 - p11)]
  refine ⟨max 4 (Nat.ceil (2 / p11) + 2), fun {n} hn hnN w hw_lo ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hnN
  have hnr : (0 : ℝ) < n := by positivity
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    linarith
  have hw_le : w.1 ≤ n := Nat.lt_succ_iff.mp w.2
  have hwr_ge : (n : ℝ) / 2 ≤ (w.1 : ℝ) := by
    have : (n : ℝ) ≤ 2 * (w.1 : ℝ) := by exact_mod_cast hw_lo
    linarith
  have hwr_le : (w.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw_le
  have hn_p11 : 2 / p11 ≤ (n : ℝ) := by
    have h1 : 2 / p11 ≤ (Nat.ceil (2 / p11) + 2 : ℕ) := by
      push_cast; linarith [Nat.le_ceil (2 / p11)]
    exact h1.trans (by exact_mod_cast le_trans (le_max_right _ _) hnN)
  have hexp_ge := n_mul_driftPoly_le_oneStepExpectedWeight hn (by omega) hK hw_le
  let f : ℝ → ℝ := fun x ↦
    (x - (n : ℝ) / 2) + 2 * q / ((n : ℝ) - 1) * x * (3 * (n : ℝ) / 4 - x)
  have hf_eq : f (w.1 : ℝ) = (n : ℝ) * driftPoly n p11 ((w.1 : ℝ) / n) - (n : ℝ) / 2 := by
    dsimp [f, q]
    rw [driftPoly_def]
    field_simp [hnr.ne', hnm1.ne']
    ring
  let L_val : ℝ :=
    ((n : ℝ) - (w.1 : ℝ)) / ((n : ℝ) / 2) * f ((n : ℝ) / 2) +
      ((w.1 : ℝ) - (n : ℝ) / 2) / ((n : ℝ) / 2) * f (n : ℝ)
  have hconcave : L_val ≤ f (w.1 : ℝ) := by
    have hdiff : f (w.1 : ℝ) - L_val =
        2 * q / ((n : ℝ) - 1) * ((w.1 : ℝ) - (n : ℝ) / 2) * ((n : ℝ) - (w.1 : ℝ)) := by
      dsimp [L_val, f]
      field_simp [hnr.ne', hnm1.ne']
      ring
    have hnonneg : 0 ≤ 2 * q / ((n : ℝ) - 1) * ((w.1 : ℝ) - (n : ℝ) / 2) *
        ((n : ℝ) - (w.1 : ℝ)) := by
      refine mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith
  have hf_half : (n : ℝ) * (1 - σ) / 4 ≤ f ((n : ℝ) / 2) := by
    have hf_val : f ((n : ℝ) / 2) = q * (n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1)) := by
      dsimp [f]; field_simp [hnm1.ne']; ring
    rw [hf_val]
    have hge_q : (n : ℝ) * q / 4 ≤ q * (n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have hge_sig : (n : ℝ) * (1 - σ) / 4 ≤ (n : ℝ) * q / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1mσ_le_q hnr.le) (by norm_num)
    exact hge_sig.trans hge_q
  have hf_full : (n : ℝ) * (1 - σ) / 4 ≤ f (n : ℝ) := by
    have hf_val : f (n : ℝ) = (n : ℝ) * ((n : ℝ) * p11 - 1) / (2 * ((n : ℝ) - 1)) := by
      dsimp [f, q]
      field_simp [hnm1.ne']
      ring
    rw [hf_val]
    have hnp_ge2 : 2 ≤ (n : ℝ) * p11 := (div_le_iff₀ hp11_pos).mp hn_p11
    have hge_p11 : (n : ℝ) * p11 / 4 ≤ (n : ℝ) * ((n : ℝ) * p11 - 1) / (2 * ((n : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have hge_sig : (n : ℝ) * (1 - σ) / 4 ≤ (n : ℝ) * p11 / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1mσ_le_p11 hnr.le) (by norm_num)
    exact hge_sig.trans hge_p11
  have hL_ge : (n : ℝ) * (1 - σ) / 4 ≤ L_val := by
    let c₁ : ℝ := ((n : ℝ) - (w.1 : ℝ)) / ((n : ℝ) / 2)
    let c₂ : ℝ := ((w.1 : ℝ) - (n : ℝ) / 2) / ((n : ℝ) / 2)
    have hc₁ : 0 ≤ c₁ := div_nonneg (by linarith) (by linarith)
    have hc₂ : 0 ≤ c₂ := div_nonneg (by linarith) (by linarith)
    have hsum : c₁ + c₂ = 1 := by dsimp [c₁, c₂]; field_simp [hnr.ne']; ring
    have hstep1 : c₁ * ((n : ℝ) * (1 - σ) / 4) ≤ c₁ * f ((n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hf_half hc₁
    have hstep2 : c₂ * ((n : ℝ) * (1 - σ) / 4) ≤ c₂ * f (n : ℝ) :=
      mul_le_mul_of_nonneg_left hf_full hc₂
    have hcomb : (c₁ + c₂) * ((n : ℝ) * (1 - σ) / 4) ≤ L_val := by
      dsimp [L_val, c₁, c₂] at hstep1 hstep2 ⊢
      linarith
    rwa [hsum, one_mul] at hcomb
  let lam : ℝ := (n : ℝ) * (1 - σ) / 4
  have hlam_nonneg : 0 ≤ lam := by dsimp [lam]; positivity
  have hmean_ge : (n : ℝ) / 2 + lam ≤ oneStepExpectedWeight n K w.1 := by
    change (n : ℝ) / 2 + (n : ℝ) * (1 - σ) / 4 ≤ _
    linarith
  have hsub : {ℓ : Fin (n + 1) | 2 * ℓ.1 < n} ⊆
      {ℓ : Fin (n + 1) | (ℓ.1 : ℝ) - oneStepExpectedWeight n K w.1 < -lam} := by
    intro ℓ hℓ
    change 2 * ℓ.1 < n at hℓ
    have hℓr : (ℓ.1 : ℝ) < (n : ℝ) / 2 := by
      have : 2 * (ℓ.1 : ℝ) < (n : ℝ) := by exact_mod_cast hℓ
      linarith
    change (ℓ.1 : ℝ) - oneStepExpectedWeight n K w.1 < -lam
    linarith
  have htail := (measureReal_mono hsub).trans (weightChainMarkovKernel_lower_tail_lt hn hK w
    hlam_nonneg)
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hw_pos : (0 : ℝ) < (w.1 : ℝ) := by linarith
  have hsq : lam ^ 2 / (32 * (n : ℝ)) ≤ lam ^ 2 / (32 * (w.1 : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hsimp : lam ^ 2 / (32 * (n : ℝ)) = (1 - σ) ^ 2 * (n : ℝ) / 512 := by
    dsimp [lam]; field_simp [hnr.ne']; ring
  change -lam ^ 2 / (32 * (w.1 : ℝ)) ≤ -((1 - σ) ^ 2 * (n : ℝ) / 512)
  rw [neg_div]
  linarith only [hsq, hsimp]

end Papers.arxiv_2608_18536
