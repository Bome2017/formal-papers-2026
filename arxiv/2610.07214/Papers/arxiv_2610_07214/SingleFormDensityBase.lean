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

public import Papers.arxiv_2610_07214.Numerics
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import Papers.arxiv_2610_07214.Moments
import PaperLib.NumberTheory.Sieve.ErdosOnePower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler-Product, Asymptotic, and Small-Divisor Sieve Foundations for Single-Form Densities

This module provides the Euler-product truncation limits, logarithmic-exponential decay lemmas,
inclusion--exclusion Möbius identities, and small-divisor Siegel--Walfisz estimates used in the
proofs of Mirsky's theorem and the single-form squarefree density theorems in
`Papers.arxiv_2610_07214.SingleFormDensity`.

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms).

## Main declarations

- `singleForm_tendsto_sum_moebius_div_totient_sq`: convergence of the restricted Möbius series
  $\sum_{d \le M,\; p \mid d \implies p \ge m_0} \mu(d) / \varphi(d^2)$ to the Euler product
  $\prod_{q \ge m_0} (1 - 1 / (q(q - 1)))$.
- `singleForm_artinConstant_eq_tprod_ge_two`, `singleForm_eFactor_one_eq_tprod_ge_five`:
  identifications with `artinConstant` and `eFactor 1`.
- `singleForm_tendsto_log_pow_mul_exp_neg_sqrt_log`, `singleForm_tendsto_log_pow_div_self`,
  `singleForm_tendsto_log_div_sqrt`: analytic decay limits.
- `singleForm_sum_Ioc_inv_sq_le`, `singleForm_card_squarefree_sub_eq_sum_moebius`,
  `singleForm_mirsky_small_d_bound`: telescoping tail bound, squarefree Möbius sum identity, and
  small-divisor Siegel--Walfisz error bound.

## Source correspondence

- `Harman-Paquin-arXiv.tex`:
  - Section 2.2 and Section 4: supporting
    Euler-product, asymptotic, and small-divisor estimates.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_07214

public section

/-! ### 1. Finite Euler-Product / Möbius Identities and Euler-Product Limits -/

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hdvd : p ∣ ∏ q ∈ s, q) : ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.dvd_one] at hdvd
    exact absurd hdvd hp.ne_one
  | @insert a s hns ih =>
    rw [Finset.prod_insert hns] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hqs, hpq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩

private lemma coprime_finset_prod_of_notMem {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hns : p ∉ s) (hs : ∀ q ∈ s, q.Prime) :
    Nat.Coprime p (∏ q ∈ s, q) := by
  refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  obtain ⟨q, hqs, hpq⟩ := prime_dvd_finset_prod hp hdvd
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hs q hqs)).mp hpq
  exact hns (hpeq ▸ hqs)

private lemma prod_primes_props (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 < (∏ p ∈ s, p) ∧ Squarefree (∏ p ∈ s, p) ∧ (∏ p ∈ s, p).primeFactors = s ∧
      ArithmeticFunction.moebius (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card ∧
      (((∏ p ∈ s, p) ^ 2).totient : ℝ) = ∏ p ∈ s, ((p : ℝ) * ((p : ℝ) - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hns ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨hd_pos, hd_sq, hd_pf, hd_mu, hd_tot⟩ := ih hs'
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := coprime_finset_prod_of_notMem hp hns hs'
    rw [Finset.prod_insert hns, Finset.card_insert_of_notMem hns, Finset.prod_insert hns]
    refine ⟨Nat.mul_pos hp.pos hd_pos, ?_, ?_, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hd_sq⟩
    · rw [Nat.primeFactors_mul hp.ne_zero hd_pos.ne', hp.primeFactors, hd_pf,
        Finset.insert_eq]
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp, hd_mu, pow_succ']
    · rw [mul_pow, Nat.totient_mul (hcop.pow 2 2), Nat.totient_prime_pow hp (by decide : 0 < 2)]
      push_cast
      rw [Nat.cast_sub hp.one_le, hd_tot]
      push_cast
      ring

private lemma finset_prod_one_sub_eq_sum_smooth (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) =
      ∑ d ∈ P.powerset.image (fun s ↦ ∏ p ∈ s, p),
        (ArithmeticFunction.moebius d : ℝ) / (((d ^ 2).totient : ℕ) : ℝ) := by
  have hadd : ∏ p ∈ P, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) =
      ∑ s ∈ P.powerset, ∏ p ∈ s, (-1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have h1 : ∀ p ∈ P, 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) =
        1 + (-1 / ((p : ℝ) * ((p : ℝ) - 1))) := fun p _ ↦ by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_one_add]
  have hsum : ∑ s ∈ P.powerset, ∏ p ∈ s, (-1 / ((p : ℝ) * ((p : ℝ) - 1))) =
      ∑ s ∈ P.powerset,
        (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ) /
          ((((∏ p ∈ s, p) ^ 2).totient : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsP : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_powerset.mp hs hp)
    obtain ⟨_, _, _, hmu, htot⟩ := prod_primes_props s hsP
    rw [hmu, htot]
    have hprod : ∏ p ∈ s, (-1 / ((p : ℝ) * ((p : ℝ) - 1))) =
        (∏ _p ∈ s, (-1 : ℝ)) / ∏ p ∈ s, ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hdiv : ∀ p ∈ s, -1 / ((p : ℝ) * ((p : ℝ) - 1)) =
          (-1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := fun p _ ↦ rfl
      rw [Finset.prod_congr rfl hdiv, Finset.prod_div_distrib]
    rw [hprod, Finset.prod_const]
    push_cast
    rfl
  rw [hadd, hsum]
  symm
  refine Finset.sum_image fun s₁ hs₁ s₂ hs₂ heq ↦ ?_
  have hs1P : ∀ p ∈ s₁, p.Prime := fun p hp ↦ hP p (Finset.mem_powerset.mp hs₁ hp)
  have hs2P : ∀ p ∈ s₂, p.Prime := fun p hp ↦ hP p (Finset.mem_powerset.mp hs₂ hp)
  have hpf1 := (prod_primes_props s₁ hs1P).2.2.1
  have hpf2 := (prod_primes_props s₂ hs2P).2.2.1
  rw [← hpf1, ← hpf2, heq]

private lemma mem_smooth_iff (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (d : ℕ) :
    d ∈ P.powerset.image (fun s ↦ ∏ p ∈ s, p) ↔ Squarefree d ∧ d.primeFactors ⊆ P := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsP : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_powerset.mp hs hp)
    obtain ⟨_, hsq, hpf, _, _⟩ := prod_primes_props s hsP
    rw [hpf]
    exact ⟨hsq, Finset.mem_powerset.mp hs⟩
  · rintro ⟨hsq, hsub⟩
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, Nat.prod_primeFactors_of_squarefree hsq⟩

private lemma abs_moebius_div_totient_sq_le {d : ℕ} (hd : Squarefree d) :
    |(ArithmeticFunction.moebius d : ℝ) / (((d ^ 2).totient : ℕ) : ℝ)| ≤
      (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2 := by
  have hd_pf : ∀ p ∈ d.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  obtain ⟨hd_pos, _, _, _, htot⟩ := prod_primes_props d.primeFactors hd_pf
  rw [hd_prod] at hd_pos htot
  have htot_pos : (0 : ℝ) < (((d ^ 2).totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hd_pos 2)
  have hmu_le : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
  have htot_ge : (d : ℝ) ^ 2 / (2 : ℝ) ^ d.primeFactors.card ≤ (((d ^ 2).totient : ℕ) : ℝ) := by
    rw [htot]
    have hd_r : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← hd_prod]
      push_cast
      rfl
    have h2_prod : (2 : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (2 : ℝ) :=
      (Finset.prod_const (2 : ℝ)).symm
    rw [hd_r, ← Finset.prod_pow, h2_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hd_pf p hp).two_le
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hd_sq_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [abs_div, abs_of_pos htot_pos]
  calc |(ArithmeticFunction.moebius d : ℝ)| / (((d ^ 2).totient : ℕ) : ℝ)
      ≤ 1 / (((d ^ 2).totient : ℕ) : ℝ) := div_le_div_of_nonneg_right hmu_le htot_pos.le
    _ ≤ 1 / ((d : ℝ) ^ 2 / (2 : ℝ) ^ d.primeFactors.card) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) htot_ge
    _ = (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2 := by field_simp

private lemma tendsto_prod_primesLE_filter_ge (m₀ : ℕ) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∏ p ∈ (Nat.primesLE M).filter (m₀ ≤ ·),
        (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))))
      Filter.atTop
      (nhds (∏' q : {q : Nat.Primes // m₀ ≤ (q : ℕ)},
        (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))))) := by
  let T := {q : Nat.Primes // m₀ ≤ (q : ℕ)}
  let f : T → ℝ := fun q ↦ 1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))
  have hq2 : ∀ q : T, (2 : ℝ) ≤ (q : ℝ) := fun q ↦ by exact_mod_cast q.1.2.two_le
  have hden_pos : ∀ q : T, 0 < (q : ℝ) * ((q : ℝ) - 1) := fun q ↦ by
    have hq := hq2 q
    nlinarith
  have hpos : ∀ q : T, 0 < f q := fun q ↦ by
    have hq := hq2 q
    have hlt : 1 / ((q : ℝ) * ((q : ℝ) - 1)) < 1 := by
      rw [div_lt_one (hden_pos q)]
      nlinarith
    exact sub_pos.mpr hlt
  have hg_sum : Summable (fun q : T ↦ -(1 / ((q : ℝ) * ((q : ℝ) - 1)))) := by
    have hinv2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
      simp
    let toNat : T → ℕ := fun q ↦ (q.1 : ℕ)
    have htoNat_inj : Function.Injective toNat := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hq_inv : Summable (fun q : T ↦ (2 : ℝ) * ((q : ℝ) ^ 2)⁻¹) :=
      (hinv2.comp_injective htoNat_inj).mul_left 2
    refine (Summable.of_nonneg_of_le
      (fun q ↦ div_nonneg zero_le_one (hden_pos q).le) (fun q ↦ ?_) hq_inv).neg
    have hq := hq2 q
    have hq_sq : (q : ℝ) ^ 2 ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1)) := by nlinarith
    rw [show (2 : ℝ) * ((q : ℝ) ^ 2)⁻¹ = 2 / (q : ℝ) ^ 2 by ring,
      div_le_div_iff₀ (hden_pos q) (by positivity)]
    linarith
  have hlog_sum : Summable (fun q : T ↦ Real.log (f q)) := by
    simpa [f, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg_sum
  let toNat : T → ℕ := fun q ↦ (q.1 : ℕ)
  let s : ℕ → Finset T := fun M ↦
    ((Nat.primesLE M).filter (m₀ ≤ ·)).preimage toNat fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hs_tendsto : Filter.Tendsto s Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup toNat, fun M hM q hqF ↦ ?_⟩
    dsimp only [s]
    exact Finset.mem_preimage.mpr
      (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Finset.le_sup (f := toNat) hqF).trans hM,
        q.1.2⟩, q.2⟩)
  have hsum_lim : Filter.Tendsto (fun M : ℕ ↦ ∑ q ∈ s M, Real.log (f q)) Filter.atTop
      (nhds (∑' q : T, Real.log (f q))) :=
    hlog_sum.hasSum.comp hs_tendsto
  have hexp_lim := (Real.continuous_exp.tendsto _).comp hsum_lim
  rw [Real.rexp_tsum_eq_tprod hpos hlog_sum] at hexp_lim
  refine hexp_lim.congr fun M ↦ ?_
  dsimp only [Function.comp_def]
  rw [Real.exp_sum]
  have hprod_eq : ∏ q ∈ s M, Real.exp (Real.log (f q)) = ∏ q ∈ s M, f q :=
    Finset.prod_congr rfl fun q _ ↦ Real.exp_log (hpos q)
  rw [hprod_eq]
  refine Finset.prod_preimage toNat ((Nat.primesLE M).filter (m₀ ≤ ·))
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
    (fun p ↦ 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))
    fun p hp hnot ↦ False.elim ?_
  obtain ⟨hp_le, hp_m⟩ := Finset.mem_filter.mp hp
  exact hnot ⟨⟨⟨p, (Nat.mem_primesLE.mp hp_le).2⟩, hp_m⟩, rfl⟩

/-- Convergence of the truncated squarefree Möbius series over integers whose prime factors are at
least `m₀` to the prime Euler product `∏' q ≥ m₀, (1 - 1 / (q * (q - 1)))`. -/
theorem singleForm_tendsto_sum_moebius_div_totient_sq (m₀ : ℕ) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ Squarefree d ∧ ∀ q ∈ d.primeFactors, m₀ ≤ q),
          (ArithmeticFunction.moebius d : ℝ) / (((d ^ 2).totient : ℕ) : ℝ))
      Filter.atTop
      (nhds (∏' q : {q : Nat.Primes // m₀ ≤ (q : ℕ)},
        (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))))) := by
  have hprod := tendsto_prod_primesLE_filter_ge m₀
  have htail : Filter.Tendsto (fun M : ℕ ↦ latticeSum 2 / Real.sqrt (M : ℝ))
      Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun M : ℕ ↦ Real.sqrt (M : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hsqrt
  rw [Metric.tendsto_atTop] at hprod htail ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hprod (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := htail (ε / 2) (by linarith)
  refine ⟨max 1 (max M₁ M₂), fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hM_le1 : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM_le2 : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  set P := (Nat.primesLE M).filter (m₀ ≤ ·)
  have hP_pr : ∀ p ∈ P, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  set S := P.powerset.image (fun s ↦ ∏ p ∈ s, p)
  set D := (Finset.Icc 1 M).filter (fun d ↦ Squarefree d ∧ ∀ q ∈ d.primeFactors, m₀ ≤ q)
  have hDS : D ⊆ S := by
    intro d hd
    rw [mem_smooth_iff P hP_pr]
    obtain ⟨hd_Icc, hd_sq, hd_m⟩ := Finset.mem_filter.mp hd
    have hd_M : d ≤ M := (Finset.mem_Icc.mp hd_Icc).2
    refine ⟨hd_sq, fun q hq ↦ Finset.mem_filter.mpr ⟨?_, hd_m q hq⟩⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq_le : q ≤ d := Nat.le_of_mem_primeFactors hq
    exact Nat.mem_primesLE.mpr ⟨hq_le.trans hd_M, hq_pr⟩
  let f : ℕ → ℝ := fun d ↦ (ArithmeticFunction.moebius d : ℝ) / (((d ^ 2).totient : ℕ) : ℝ)
  have hdiff : ∑ d ∈ D, f d - ∑ d ∈ S, f d = -(∑ d ∈ S \ D, f d) := by
    rw [← Finset.sum_sdiff hDS]
    ring
  have hK_pos : 0 < ∏ p ∈ P, p := (prod_primes_props P hP_pr).1
  have hSD_sub : S \ D ⊆
      (Finset.Icc 1 (∏ p ∈ P, p)).filter (fun d : ℕ ↦ Squarefree d ∧ (M : ℝ) < (d : ℝ)) := by
    intro d hd
    rw [Finset.mem_sdiff, mem_smooth_iff P hP_pr] at hd
    rcases hd with ⟨⟨hd_sq, hd_sub⟩, hd_not⟩
    have hd_pos : 1 ≤ d := hd_sq.ne_zero |> Nat.pos_of_ne_zero
    have hd_dvd : d ∣ ∏ p ∈ P, p := by
      rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
      exact Finset.prod_dvd_prod_of_subset _ _ id hd_sub
    have hd_le : d ≤ ∏ p ∈ P, p := Nat.le_of_dvd hK_pos hd_dvd
    have hd_gt : M < d := by
      by_contra hle
      push Not at hle
      apply hd_not
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hle⟩, hd_sq, fun q hq ↦ ?_⟩
      exact (Finset.mem_filter.mp (hd_sub hq)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_sq, by exact_mod_cast hd_gt⟩
  have hbound_SD : |∑ d ∈ D, f d - ∑ d ∈ S, f d| ≤ latticeSum 2 / Real.sqrt (M : ℝ) := by
    rw [hdiff, abs_neg]
    calc |∑ d ∈ S \ D, f d|
        ≤ ∑ d ∈ S \ D, |f d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ S \ D, (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_sq : Squarefree d := ((mem_smooth_iff P hP_pr d).mp (Finset.sdiff_subset hd)).1
          exact abs_moebius_div_totient_sq_le hd_sq
      _ ≤ ∑ d ∈ (Finset.Icc 1 (∏ p ∈ P, p)).filter
            (fun d : ℕ ↦ Squarefree d ∧ (M : ℝ) < (d : ℝ)),
            (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hSD_sub fun _ _ _ ↦ by positivity
      _ ≤ latticeSum 2 / Real.sqrt (M : ℝ) :=
          sum_pow_omega_div_sq_gt_le 2 (by norm_num) (by exact_mod_cast hM1) _
  have hS_eq : ∑ d ∈ S, f d = ∏ p ∈ P, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
    (finset_prod_one_sub_eq_sum_smooth P hP_pr).symm
  have h1 := hM₁ M hM_le1
  have h2 := hM₂ M hM_le2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (latticeSum_nonneg 2 (by norm_num))
    (Real.sqrt_nonneg _))] at h2
  rw [Real.dist_eq] at h1 ⊢
  calc |∑ d ∈ D, f d - ∏' q : {q : Nat.Primes // m₀ ≤ (q : ℕ)},
          (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))|
      ≤ |∑ d ∈ D, f d - ∑ d ∈ S, f d| +
          |∑ d ∈ S, f d - ∏' q : {q : Nat.Primes // m₀ ≤ (q : ℕ)},
            (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))| := abs_sub_le _ _ _
    _ ≤ latticeSum 2 / Real.sqrt (M : ℝ) +
          |∏ p ∈ P, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) -
            ∏' q : {q : Nat.Primes // m₀ ≤ (q : ℕ)},
              (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))| := by
        rw [← hS_eq]
        exact add_le_add hbound_SD le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h2.le h1
    _ = ε := add_halves ε

/-- Identification of `artinConstant` with the Euler product over primes `q ≥ 2`. -/
theorem singleForm_artinConstant_eq_tprod_ge_two :
    artinConstant =
      ∏' q : {q : Nat.Primes // 2 ≤ (q : ℕ)}, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))) := by
  rw [artinConstant_def]
  let e : {q : Nat.Primes // 2 ≤ (q : ℕ)} ≃ Nat.Primes :=
    { toFun := fun q ↦ q.1
      invFun := fun q ↦ ⟨q, q.2.two_le⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Equiv.tprod_eq e (fun q : Nat.Primes ↦ 1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))).symm

/-- Identification of `eFactor 1` with the Euler product over primes `q ≥ 5`. -/
theorem singleForm_eFactor_one_eq_tprod_ge_five :
    eFactor 1 =
      ∏' q : {q : Nat.Primes // 5 ≤ (q : ℕ)}, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))) := by
  rw [eFactor_def]
  simp

/-! ### 2. Asymptotic Helper Limits -/

/-- Decay `(Real.log N) ^ k * Real.exp (-c₃ * Real.sqrt (Real.log N)) → 0` for `c₃ > 0`. -/
theorem singleForm_tendsto_log_pow_mul_exp_neg_sqrt_log {c₃ : ℝ} (hc₃ : 0 < c₃) (k : ℕ) :
    Filter.Tendsto
      (fun N : ℝ ↦ (Real.log N) ^ k * Real.exp (-c₃ * Real.sqrt (Real.log N)))
      Filter.atTop (nhds 0) := by
  have hu : Filter.Tendsto (fun N : ℝ ↦ c₃ * Real.sqrt (Real.log N)) Filter.atTop Filter.atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc₃
  have hlim : Filter.Tendsto
      (fun N : ℝ ↦ (1 / c₃ ^ (2 * k)) *
        ((c₃ * Real.sqrt (Real.log N)) ^ (2 * k) * Real.exp (-(c₃ * Real.sqrt (Real.log N)))))
      Filter.atTop (nhds 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k)).comp hu
    simpa using h0.const_mul (1 / c₃ ^ (2 * k))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  have hsq : Real.sqrt (Real.log N) ^ 2 = Real.log N := Real.sq_sqrt hlog
  have hpow : (Real.sqrt (Real.log N)) ^ (2 * k) = (Real.log N) ^ k := by
    rw [pow_mul, hsq]
  rw [mul_pow, hpow, ← mul_assoc]
  have hc_ne : c₃ ^ (2 * k) ≠ 0 := pow_ne_zero _ hc₃.ne'
  field_simp

/-- Decay `(Real.log N) ^ k / N → 0` as `N → ∞`. -/
theorem singleForm_tendsto_log_pow_div_self (k : ℕ) :
    Filter.Tendsto (fun N : ℝ ↦ (Real.log N) ^ k / N) Filter.atTop (nhds 0) := by
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp Real.tendsto_log_atTop
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN
  have hpos : 0 < N := by linarith
  dsimp only [Function.comp_def]
  rw [Real.exp_neg, Real.exp_log hpos, div_eq_mul_inv]

/-- Decay `Real.log N / Real.sqrt N → 0` as `N → ∞`. -/
theorem singleForm_tendsto_log_div_sqrt :
    Filter.Tendsto (fun N : ℝ ↦ Real.log N / Real.sqrt N) Filter.atTop (nhds 0) := by
  have ht : Filter.Tendsto (fun N : ℝ ↦ (1 / 2 : ℝ) * Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul (2 : ℝ)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with N hN
  have hpos : 0 < N := by linarith
  have hsqrt : Real.sqrt N = Real.exp ((1 / 2 : ℝ) * Real.log N) := by
    rw [← Real.sqrt_sq (Real.exp_pos ((1 / 2 : ℝ) * Real.log N)).le, ← Real.exp_nat_mul]
    simp [Real.exp_log hpos]
  dsimp only [Function.comp_def]
  rw [hsqrt, pow_one, Real.exp_neg, div_eq_mul_inv]
  ring

/-! ### 3. Telescoping Tail, Möbius Expansion, and Small-Divisor Sieve Bound -/

/-- Telescoping upper bound `∑ d ∈ Finset.Ioc M K, 1 / (d : ℝ) ^ 2 ≤ 1 / (M : ℝ)` for `1 ≤ M`. -/
theorem singleForm_sum_Ioc_inv_sq_le {M K : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Ioc M K, 1 / (d : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  by_cases hMK : K ≤ M
  · rw [Finset.Ioc_eq_empty_of_le hMK, Finset.sum_empty]
    positivity
  · push Not at hMK
    have hIoc : Finset.Ioc M K = Finset.Ico (M + 1) (K + 1) := by
      ext d
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hIoc]
    have hle_diff : ∀ d ∈ Finset.Ico (M + 1) (K + 1),
        1 / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
      intro d hd
      have hd_mem := Finset.mem_Ico.mp hd
      have hd1R : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
      have heq : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) = 1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
        rw [hcast]
        field_simp [hdm1, hdR.ne']
        ring
      rw [heq]
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos hd1R hdR) ?_
      rw [hcast, sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hdR.le
    calc ∑ d ∈ Finset.Ico (M + 1) (K + 1), 1 / (d : ℝ) ^ 2
        ≤ ∑ d ∈ Finset.Ico (M + 1) (K + 1), (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
          Finset.sum_le_sum hle_diff
      _ = ∑ i ∈ Finset.range (K + 1 - (M + 1)),
            (1 / ((M : ℝ) + (i : ℝ)) - 1 / ((M : ℝ) + ((i + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : ((M + 1 + i - 1 : ℕ) : ℝ) = (M : ℝ) + (i : ℝ) := by
            have : M + 1 + i - 1 = M + i := by omega
            rw [this]
            push_cast
            rfl
          have h2 : ((M + 1 + i : ℕ) : ℝ) = (M : ℝ) + ((i + 1 : ℕ) : ℝ) := by
            push_cast
            ring
          rw [h1, h2]
      _ = 1 / (M : ℝ) - 1 / ((M : ℝ) + ((K + 1 - (M + 1) : ℕ) : ℝ)) := by
          simpa using Finset.sum_range_sub' (fun i : ℕ ↦ 1 / ((M : ℝ) + (i : ℝ)))
            (K + 1 - (M + 1))
      _ ≤ 1 / (M : ℝ) := sub_le_self _ (by positivity)

/-- Inclusion--exclusion over square divisors `d ^ 2 ∣ p - c` with primes `≥ m₀`. -/
theorem singleForm_card_squarefree_sub_eq_sum_moebius
    {m r c m₀ : ℕ} (N : ℝ)
    (hexcl : ∀ p d : ℕ, p.Prime → p ≡ r [MOD m] → c < p →
      Squarefree d → d ^ 2 ∣ p - c → ∀ q ∈ d.primeFactors, m₀ ≤ q) :
    let A := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p ≡ r [MOD m] ∧ c < p
    let Sf := A.filter fun p : ℕ ↦ Squarefree (p - c)
    (Sf.card : ℝ) =
      ∑ d ∈ (Finset.Icc 1 (Nat.sqrt ⌊N⌋₊)).filter
        (fun d ↦ Squarefree d ∧ ∀ q ∈ d.primeFactors, m₀ ≤ q),
        (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) := by
  intro A Sf
  set K := Nat.sqrt ⌊N⌋₊
  have h_each : ∀ p ∈ A, (if Squarefree (p - c) then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 K, if d ^ 2 ∣ p - c then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_le : p ≤ ⌊N⌋₊ := (Finset.mem_Icc.mp hp_mem.1).2
    have hpc_pos : 0 < p - c := Nat.sub_pos_of_lt hp_mem.2.2.2
    have hs : ∀ d : ℕ, d ^ 2 ∣ p - c → d ∈ Finset.Icc 1 K := fun d hd ↦ by
      have hd_sq_le : d ^ 2 ≤ p - c := Nat.le_of_dvd hpc_pos hd
      have hd_pos : 1 ≤ d := by
        rcases eq_or_ne d 0 with rfl | hd0
        · simp at hd
          omega
        · exact Nat.pos_of_ne_zero hd0
      have hd_le : d ≤ K := Nat.le_sqrt.mpr (by rw [← sq]; omega)
      exact Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩
    have hmob := congrArg (Int.cast (R := ℝ)) (Nat.sum_moebius_sq_dvd_eq_ite hpc_pos hs)
    push_cast at hmob
    rw [Finset.sum_filter] at hmob
    exact hmob.symm
  have hSf_sum : (Sf.card : ℝ) = ∑ p ∈ A, if Squarefree (p - c) then (1 : ℝ) else 0 := by
    simp only [Sf, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hSf_sum]
  calc (∑ p ∈ A, if Squarefree (p - c) then (1 : ℝ) else 0)
      = ∑ p ∈ A, ∑ d ∈ Finset.Icc 1 K,
          if d ^ 2 ∣ p - c then (ArithmeticFunction.moebius d : ℝ) else 0 :=
        Finset.sum_congr rfl h_each
    _ = ∑ d ∈ Finset.Icc 1 K, ∑ p ∈ A,
          if d ^ 2 ∣ p - c then (ArithmeticFunction.moebius d : ℝ) else 0 := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 K,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ d ∈ (Finset.Icc 1 K).filter (fun d ↦ Squarefree d ∧ ∀ q ∈ d.primeFactors, m₀ ≤ q),
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd ↦ ?_
        rw [Finset.mem_filter] at hnd
        push Not at hnd
        by_cases hsq : Squarefree d
        · obtain ⟨q, hq, hq_lt⟩ := hnd hd hsq
          have hemp : A.filter (fun p ↦ d ^ 2 ∣ p - c) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro p hp
            obtain ⟨hpA, hdvd⟩ := Finset.mem_filter.mp hp
            have hp_mem := (Finset.mem_filter.mp hpA).2
            have := hexcl p d hp_mem.1 hp_mem.2.1 hp_mem.2.2 hsq hdvd q hq
            omega
          rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          simp

/-- Small-divisor Siegel--Walfisz error bound for `d ≤ ⌊(Real.log N) ^ 2⌋₊`. -/
theorem singleForm_mirsky_small_d_bound
    {m r c m₀ : ℕ} (hm : 1 ≤ m) {N C c₃ : ℝ} (hN_pos : 0 < N)
    (hlog_pos : 0 < Real.log N) (hlog_m : (m : ℝ) ≤ Real.log N)
    (hsw : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log N) ^ (5 : ℝ) → ∀ b : ℤ,
      IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod N q b : ℝ) - TauCeti.Real.logIntegral N / (q.totient : ℝ)| ≤
          C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)))
    (hC_nn : 0 ≤ C) (res : ℕ → ℤ)
    (hcop : ∀ d : ℕ, Squarefree d → 1 ≤ d → (∀ q ∈ d.primeFactors, m₀ ≤ q) →
      Nat.Coprime m d ∧ IsCoprime (res d) ((m * d ^ 2 : ℕ) : ℤ))
    (hcrt : ∀ p d : ℕ, c < p → Squarefree d → 1 ≤ d → (∀ q ∈ d.primeFactors, m₀ ≤ q) →
      ((p ≡ r [MOD m] ∧ d ^ 2 ∣ p - c) ↔ (p : ℤ) ≡ res d [ZMOD ((m * d ^ 2 : ℕ) : ℤ)])) :
    let M := ⌊(Real.log N) ^ 2⌋₊
    let A := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p ≡ r [MOD m] ∧ c < p
    let I_small := (Finset.Icc 1 M).filter (fun d ↦ Squarefree d ∧ ∀ q ∈ d.primeFactors, m₀ ≤ q)
    let coef := ∑ d ∈ I_small, (ArithmeticFunction.moebius d : ℝ) / (((d ^ 2).totient : ℕ) : ℝ)
    |∑ d ∈ I_small,
        (ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) -
      (TauCeti.Real.logIntegral N / (m.totient : ℝ)) * coef| ≤
      (Real.log N) ^ 2 * (C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ)) := by
  intro M A I_small coef
  have hM_le_y : (M : ℝ) ≤ (Real.log N) ^ 2 := Nat.floor_le (by positivity)
  have hmain_eq : (TauCeti.Real.logIntegral N / (m.totient : ℝ)) * coef =
      ∑ d ∈ I_small, (ArithmeticFunction.moebius d : ℝ) *
        (TauCeti.Real.logIntegral N / (((m * d ^ 2).totient : ℕ) : ℝ)) := by
    simp only [coef]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hd_Icc, hd_sq, hd_m⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_Icc).1
    have hcop_md := (hcop d hd_sq hd1 hd_m).1
    rw [Nat.totient_mul (hcop_md.pow_right 2)]
    push_cast
    ring
  rw [hmain_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ I_small,
      |(ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) -
        (ArithmeticFunction.moebius d : ℝ) *
          (TauCeti.Real.logIntegral N / (((m * d ^ 2).totient : ℕ) : ℝ))| ≤
      C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ) := by
    intro d hd
    obtain ⟨hd_Icc, hd_sq, hd_m⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd_Icc
    have hcop_res := (hcop d hd_sq hd1 hd_m).2
    have hmu_le : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
    let B := (Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
      p.Prime ∧ (p : ℤ) ≡ res d [ZMOD ((m * d ^ 2 : ℕ) : ℤ)]
    have hAB_sub : A.filter (fun p ↦ d ^ 2 ∣ p - c) ⊆ B := by
      intro p hp
      obtain ⟨hpA, hdvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_Icc, hp_pr, hp_r, hp_c⟩ := Finset.mem_filter.mp hpA
      exact Finset.mem_filter.mpr
        ⟨hp_Icc, hp_pr, (hcrt p d hp_c hd_sq hd1 hd_m).mp ⟨hp_r, hdvd⟩⟩
    have hBA_sub : B \ (A.filter fun p ↦ d ^ 2 ∣ p - c) ⊆ Finset.Icc 1 c := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      rcases hp with ⟨hpB, hp_not⟩
      obtain ⟨hp_Icc, hp_pr, hp_mod⟩ := Finset.mem_filter.mp hpB
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_Icc).1
      have hpc : p ≤ c := by
        by_contra hlt
        push Not at hlt
        obtain ⟨hp_r, hdvd⟩ := (hcrt p d hlt hd_sq hd1 hd_m).mpr hp_mod
        exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_Icc, hp_pr, hp_r, hlt⟩,
          hdvd⟩)
      exact Finset.mem_Icc.mpr ⟨hp1, hpc⟩
    have hcard_diff :
        |((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) -
          (Nat.primeCountingMod N (m * d ^ 2) (res d) : ℝ)| ≤ (c : ℝ) := by
      rw [Nat.primeCountingMod_def]
      change |((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) - (B.card : ℝ)| ≤ (c : ℝ)
      have hle_B : (A.filter fun p ↦ d ^ 2 ∣ p - c).card ≤ B.card := Finset.card_le_card hAB_sub
      have hsdiff : B.card - (A.filter fun p ↦ d ^ 2 ∣ p - c).card ≤ c := by
        rw [← Finset.card_sdiff_of_subset hAB_sub]
        exact (Finset.card_le_card hBA_sub).trans (by simp)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle_B))]
      exact_mod_cast show (B.card - (A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℕ) ≤ c from hsdiff
    have hmod_le : ((m * d ^ 2 : ℕ) : ℝ) ≤ (Real.log N) ^ (5 : ℝ) := by
      have hd_le : (d : ℝ) ≤ (Real.log N) ^ 2 := (Nat.cast_le.mpr hdM).trans hM_le_y
      have h5 : (Real.log N) ^ (5 : ℝ) = Real.log N * ((Real.log N) ^ 2) ^ 2 := by
        rw [Real.rpow_ofNat]
        ring
      push_cast
      rw [h5]
      exact mul_le_mul hlog_m (pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le 2)
        (by positivity) hlog_pos.le
    have hsw_d := hsw (m * d ^ 2) (Nat.mul_pos hm (pow_pos hd1 2)) hmod_le (res d) hcop_res
    rw [← mul_sub, abs_mul]
    calc |(ArithmeticFunction.moebius d : ℝ)| *
          |((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) -
            TauCeti.Real.logIntegral N / (((m * d ^ 2).totient : ℕ) : ℝ)|
        ≤ 1 * |((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) -
            TauCeti.Real.logIntegral N / (((m * d ^ 2).totient : ℕ) : ℝ)| :=
          mul_le_mul_of_nonneg_right hmu_le (abs_nonneg _)
      _ ≤ |((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) -
            (Nat.primeCountingMod N (m * d ^ 2) (res d) : ℝ)| +
          |(Nat.primeCountingMod N (m * d ^ 2) (res d) : ℝ) -
            TauCeti.Real.logIntegral N / (((m * d ^ 2).totient : ℕ) : ℝ)| := by
          rw [one_mul]
          exact abs_sub_le _ _ _
      _ ≤ (c : ℝ) + C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) :=
          add_le_add hcard_diff hsw_d
      _ = C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ) := add_comm _ _
  have hcard_I : (I_small.card : ℝ) ≤ (Real.log N) ^ 2 := by
    have hsub : I_small.card ≤ M := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    exact (Nat.cast_le.mpr hsub).trans hM_le_y
  calc |∑ d ∈ I_small,
          ((ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) *
              (TauCeti.Real.logIntegral N / (((m * d ^ 2).totient : ℕ) : ℝ)))|
      ≤ ∑ d ∈ I_small,
          |(ArithmeticFunction.moebius d : ℝ) * ((A.filter fun p ↦ d ^ 2 ∣ p - c).card : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) *
              (TauCeti.Real.logIntegral N / (((m * d ^ 2).totient : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ I_small, (C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (I_small.card : ℝ) * (C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log N) ^ 2 * (C * N * Real.exp (-c₃ * Real.sqrt (Real.log N)) + (c : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_I (by positivity)

end

end Papers.arxiv_2610_07214
