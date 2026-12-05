module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Subset sums of power values over
   Galois rings", arXiv:2610.28837, https://arxiv.org/abs/2610.28837. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28837.MajorantComparison
public import Papers.arxiv_2610_28837.SmallSizeExact

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Uniform Relative-Error Rates, Positivity, and Fixed-Size Classification

This module formalizes the uniform relative-error estimates, explicit positivity criteria, and
fixed-positive-size equidistribution classification from Sections 8 and 9 of
`manuscript.tex` (`arXiv:2610.28837`). Combining the majorant
bound $\mathcal{M}_n(q) \le D_{m,g,n} q^{-\gamma}$ with the universal exponent bound
$\gamma \ge n/2 - 1$ yields the explicit uniform rate
$\rho_n(q) \le D_{m,d,n} q^{1 - n/2}$, the sharper index-one rates $O_{m,n}(q^{1-n})$ for
$m \ge 2$ and $O_n(q^{1 - n + \lfloor n/p \rfloor})$ for $m = 1$, and explicit positivity criteria
guaranteeing $N_P(n, b) > 0$ at every target $b \in \mathrm{GR}(p^m, p^{mf})$. Together with the
exact target-zero small-size obstructions for $n = 1$ and $n = 2$, these bounds establish the
complete fixed-positive-size classification of uniform relative equidistribution along admissible
prime-power sequences $q_j = p_j^{f_j} \to \infty$, along with the all-extension-degrees failure
and even-exponent failure corollaries at $n = 2$. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_28837.explicitRateConst`:
  the explicit prefactor $D_{m, g, n} = m(n + 1)n!(4g)^n$.
- `Papers.arxiv_2610_28837.uniformRelError_le_explicit`:
  explicit comparison $n \le N$ and $\rho_n(q) \le \mathcal{M}_n(q) \le D_{m,g,n} q^{-\gamma}$.
- `Papers.arxiv_2610_28837.uniformRelError_le_universal`,
  `Papers.arxiv_2610_28837.abs_subsetSumCount_sub_mainTerm_le_universal`:
  universal uniform rate $\rho_n(q) \le D_{m,d,n} q^{1 - n/2}$ and its targetwise form.
- `Papers.arxiv_2610_28837.uniformRelError_le_of_subgroupIndex_eq_one_of_two_le`,
  `Papers.arxiv_2610_28837.uniformRelError_le_of_subgroupIndex_eq_one_field`:
  sharper $g = 1$ rates for $m \ge 2$ and $m = 1$.
- `Papers.arxiv_2610_28837.subsetSumCount_pos_of_explicit_lt_one`,
  `Papers.arxiv_2610_28837.subsetSumCount_pos_universal`:
  explicit positivity criteria ensuring $N_P(n, b) > 0$ for all targets $b$.
- `Papers.arxiv_2610_28837.eventually_le_numPowerValues`,
  `Papers.arxiv_2610_28837.uniformRelEquidistributed_of_three_le`,
  `Papers.arxiv_2610_28837.uniformRelEquidistributed_two_iff`,
  `Papers.arxiv_2610_28837.uniformRelError_two_rate_of_equidistributed`,
  `Papers.arxiv_2610_28837.fixed_positive_size_classification`:
  fixed-positive-size classification of uniform relative equidistribution.
- `Papers.arxiv_2610_28837.not_uniformRelEquidistributed_two_all_degrees`,
  `Papers.arxiv_2610_28837.not_uniformRelEquidistributed_two_of_even`:
  failure at $n = 2$ along all extension degrees and for even exponents $d$.
- `Papers.arxiv_2610_28837.witness_universal_positivity_ring`,
  `Papers.arxiv_2610_28837.witness_equidistributed_two_binary_ring`:
  concrete non-vacuity witnesses on Galois rings of characteristic $4$.

## Source correspondence

- Section 8 (, `\eqref{eq:explicit}`, `\eqref{eq:universal}`, lines 579--633):
  `explicitRateConst`, `uniformRelError_le_explicit`, `uniformRelError_le_universal`,
  `abs_subsetSumCount_sub_mainTerm_le_universal`,
  `uniformRelError_le_of_subgroupIndex_eq_one_of_two_le`,
  `uniformRelError_le_of_subgroupIndex_eq_one_field`,
  `subsetSumCount_pos_of_explicit_lt_one`, `subsetSumCount_pos_universal`.
- Section 9 (, Remark 10, and the even-$d$ discussion,
  lines 683--719):
  `eventually_le_numPowerValues`, `uniformRelEquidistributed_of_three_le`,
  `uniformRelEquidistributed_two_iff`, `uniformRelError_two_rate_of_equidistributed`,
  `fixed_positive_size_classification`, `not_uniformRelEquidistributed_two_all_degrees`,
  `not_uniformRelEquidistributed_two_of_even`.

## Formalization Notes

None.
-/

public section

open scoped Finset Papers.arxiv_2610_28837

namespace Papers.arxiv_2610_28837

/-! ### Section 1: Explicit uniform relative-error rates and positivity criteria -/

/-- Explicit prefactor $D_{m, g, n} = m(n + 1)n!(4g)^n$ in the uniform relative-error bounds. -/
noncomputable def explicitRateConst (m g n : ℕ) : ℝ :=
  (m : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ) * (4 * (g : ℝ)) ^ n

/-- Explicit unfolding of `explicitRateConst m g n`. -/
theorem explicitRateConst_def (m g n : ℕ) :
    explicitRateConst m g n =
      (m : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ) * (4 * (g : ℝ)) ^ n := by rfl

/-- Positivity of `explicitRateConst m g n` whenever `1 ≤ m` and `1 ≤ g`. -/
theorem explicitRateConst_pos {m g n : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) :
    0 < explicitRateConst m g n := by
  rw [explicitRateConst_def]
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-- Monotonicity of `explicitRateConst m g n` in the subgroup-index parameter `g`. -/
theorem explicitRateConst_mono_left {m g₁ g₂ n : ℕ} (hg : g₁ ≤ g₂) :
    explicitRateConst m g₁ n ≤ explicitRateConst m g₂ n := by
  rw [explicitRateConst_def, explicitRateConst_def]
  gcongr

private lemma prime_pow_real_ge_one {p f : ℕ} [hp : Fact p.Prime] :
    (1 : ℝ) ≤ (p ^ f : ℝ) := by
  exact_mod_cast Nat.one_le_pow f p hp.out.pos

private lemma prime_pow_real_pos {p f : ℕ} [hp : Fact p.Prime] :
    (0 : ℝ) < (p ^ f : ℝ) :=
  lt_of_lt_of_le zero_lt_one (prime_pow_real_ge_one (p := p) (f := f))

/-- Explicit uniform relative-error bound: under $4 g n \le q^m$, one has $n \le N$ and
$\rho_n(q) \le \mathcal{M}_n(q) \le D_{m, g, n} q^{-\gamma}$. -/
theorem uniformRelError_le_explicit {p m f d n : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (hn : 1 ≤ n)
    (hq : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m) :
    n ≤ numPowerValues p m f d ∧
      uniformRelError p m f d n ≤ errorMajorant p m f d n ∧
      errorMajorant p m f d n ≤
        explicitRateConst m (subgroupIndex p f d) n *
          (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) := by
  have h2n := two_mul_le_numPowerValues hm hf hd hpd hq
  have hnN : n ≤ numPowerValues p m f d := by omega
  refine ⟨hnN, uniformRelError_le_errorMajorant hm hf hd hpd hnN, ?_⟩
  rw [explicitRateConst_def]
  exact errorMajorant_le_explicit hm hf hd hpd hn hq

/-- Universal uniform relative-error bound $\rho_n(q) \le D_{m, d, n} q^{1 - n / 2}$, valid
whenever $4 d n \le q^m$. -/
theorem uniformRelError_le_universal {p m f d n : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (hn : 1 ≤ n)
    (hq : 4 * (d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m) :
    uniformRelError p m f d n ≤
      explicitRateConst m d n * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2) := by
  have hg_le : subgroupIndex p f d ≤ d := subgroupIndex_le (by omega)
  have hg_le_real : (subgroupIndex p f d : ℝ) ≤ (d : ℝ) := by exact_mod_cast hg_le
  have hqg : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m := by
    have hmul : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ 4 * (d : ℝ) * (n : ℝ) := by gcongr
    exact hmul.trans hq
  obtain ⟨_, hρM, hMD⟩ := uniformRelError_le_explicit hm hf hd hpd hn hqg
  have hgap : -minSupportedGap p m f d n ≤ 1 - (n : ℝ) / 2 := by
    linarith [half_sub_one_le_minSupportedGap p m f d n]
  have hrpow :
      (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) ≤ (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (prime_pow_real_ge_one (p := p) (f := f)) hgap
  have hconst : explicitRateConst m (subgroupIndex p f d) n ≤ explicitRateConst m d n :=
    explicitRateConst_mono_left hg_le
  have hD_nn : 0 ≤ explicitRateConst m (subgroupIndex p f d) n :=
    (explicitRateConst_pos hm (subgroupIndex_pos (by omega))).le
  have hpow_nn : 0 ≤ (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2) :=
    Real.rpow_nonneg (prime_pow_real_pos (p := p) (f := f)).le _
  exact (hρM.trans hMD).trans (mul_le_mul hconst hrpow (Real.rpow_nonneg
    (prime_pow_real_pos (p := p) (f := f)).le _) (hD_nn.trans hconst))

/-- Targetwise form of the universal uniform relative-error bound: for every target
$b \in \mathrm{GR}(p^m, p^{mf})$,
$|N_P(n, b) - q^{-m}\binom{N}{n}| \le q^{-m}\binom{N}{n} \cdot D_{m, d, n} q^{1 - n / 2}$. -/
theorem abs_subsetSumCount_sub_mainTerm_le_universal {p m f d n : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (hn : 1 ≤ n)
    (hq : 4 * (d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m) (b : GaloisRing p m f) :
    |(subsetSumCount p m f d n b : ℝ) -
        ((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)| ≤
      (((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)) *
        (explicitRateConst m d n * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2)) := by
  have hg_le_real : (subgroupIndex p f d : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast subgroupIndex_le (by omega)
  have hqg : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m := by
    have hmul : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ 4 * (d : ℝ) * (n : ℝ) := by gcongr
    exact hmul.trans hq
  have hnN : n ≤ numPowerValues p m f d := by
    have h2n := two_mul_le_numPowerValues hm hf hd hpd hqg
    omega
  set M : ℝ := ((p ^ f : ℝ) ^ m)⁻¹ * ((numPowerValues p m f d).choose n : ℝ)
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) ^ m := pow_pos (prime_pow_real_pos (p := p) (f := f)) m
  have hch_pos : (0 : ℝ) < ((numPowerValues p m f d).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hnN)
  have hM_pos : 0 < M := mul_pos (inv_pos.mpr hq_pos) hch_pos
  have hrel :
      |(subsetSumCount p m f d n b : ℝ) / M - 1| ≤
        explicitRateConst m d n * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2) :=
    (le_uniformRelError p m f d n b).trans
      (uniformRelError_le_universal hm hf hd hpd hn hq)
  rw [div_sub_one hM_pos.ne', abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos] at hrel
  linarith [mul_comm (explicitRateConst m d n * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2)) M]

/-- Sharper relative-error rate $\rho_n(q) \le D_{m, 1, n} q^{1 - n}$ when the subgroup index
equals $1$ and $m \ge 2$. -/
theorem uniformRelError_le_of_subgroupIndex_eq_one_of_two_le {p m f d n : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (hn : 1 ≤ n)
    (hg : subgroupIndex p f d = 1) (hq : 4 * (n : ℝ) ≤ (p ^ f : ℝ) ^ m) :
    uniformRelError p m f d n ≤
      explicitRateConst m 1 n * (p ^ f : ℝ) ^ (1 - (n : ℝ)) := by
  have hqg : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m := by
    simpa [hg] using hq
  obtain ⟨_, hρM, hMD⟩ := uniformRelError_le_explicit (by omega) hf hd hpd hn hqg
  have hbound := hρM.trans hMD
  rw [hg, minSupportedGap_of_eq_one_of_two_le hg hm] at hbound
  simpa [show -((n : ℝ) - 1) = 1 - (n : ℝ) by ring] using hbound

/-- Sharper field-case relative-error rate
$\rho_n(q) \le D_{1, 1, n} q^{1 - n + \lfloor n / p \rfloor}$ when the subgroup index equals $1$
and $m = 1$. -/
theorem uniformRelError_le_of_subgroupIndex_eq_one_field {p f d n : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (hn : 1 ≤ n)
    (hg : subgroupIndex p f d = 1) (hq : 4 * (n : ℝ) ≤ (p ^ f : ℝ)) :
    uniformRelError p 1 f d n ≤
      explicitRateConst 1 1 n * (p ^ f : ℝ) ^ (1 - (n : ℝ) + ((n / p : ℕ) : ℝ)) := by
  have hqg : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ 1 := by
    simpa [hg] using hq
  obtain ⟨_, hρM, hMD⟩ := uniformRelError_le_explicit le_rfl hf hd hpd hn hqg
  have hbound := hρM.trans hMD
  rw [hg, minSupportedGap_of_eq_one_field hg] at hbound
  simpa [show -((n : ℝ) - 1 - ((n / p : ℕ) : ℝ)) = 1 - (n : ℝ) + ((n / p : ℕ) : ℝ) by ring]
    using hbound

private lemma subsetSumCount_pos_of_uniformRelError_lt_one {p m f d n : ℕ} [Fact p.Prime]
    (hlt : uniformRelError p m f d n < 1) (b : GaloisRing p m f) :
    0 < subsetSumCount p m f d n b := by
  by_contra h0
  have hzero : subsetSumCount p m f d n b = 0 := by omega
  have hle := le_uniformRelError p m f d n b
  rw [hzero, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_one] at hle
  linarith

/-- Explicit positivity criterion: whenever $4 g n \le q^m$ and $D_{m, g, n} q^{-\gamma} < 1$,
every target $b \in \mathrm{GR}(p^m, p^{mf})$ has a positive subset-sum count $N_P(n, b) > 0$. -/
theorem subsetSumCount_pos_of_explicit_lt_one {p m f d n : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (hn : 1 ≤ n)
    (hq : 4 * (subgroupIndex p f d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m)
    (hlt : explicitRateConst m (subgroupIndex p f d) n *
      (p ^ f : ℝ) ^ (-minSupportedGap p m f d n) < 1)
    (b : GaloisRing p m f) :
    0 < subsetSumCount p m f d n b := by
  obtain ⟨_, hρM, hMD⟩ := uniformRelError_le_explicit hm hf hd hpd hn hq
  exact subsetSumCount_pos_of_uniformRelError_lt_one ((hρM.trans hMD).trans_lt hlt) b

/-- Universal positivity criterion for $n \ge 3$: whenever $4 d n \le q^m$ and
$D_{m, d, n} < q^{n / 2 - 1}$, every target $b \in \mathrm{GR}(p^m, p^{mf})$ has a positive
subset-sum count $N_P(n, b) > 0$. -/
theorem subsetSumCount_pos_universal {p m f d n : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) (hn : 3 ≤ n)
    (hq : 4 * (d : ℝ) * (n : ℝ) ≤ (p ^ f : ℝ) ^ m)
    (hlt : explicitRateConst m d n < (p ^ f : ℝ) ^ ((n : ℝ) / 2 - 1))
    (b : GaloisRing p m f) :
    0 < subsetSumCount p m f d n b := by
  have hq_pos : (0 : ℝ) < (p ^ f : ℝ) := prime_pow_real_pos (p := p) (f := f)
  have hneg_pos : (0 : ℝ) < (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2) := Real.rpow_pos_of_pos hq_pos _
  have hprod_lt : explicitRateConst m d n * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2) < 1 := by
    calc
      explicitRateConst m d n * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2)
          < (p ^ f : ℝ) ^ ((n : ℝ) / 2 - 1) * (p ^ f : ℝ) ^ (1 - (n : ℝ) / 2) :=
        mul_lt_mul_of_pos_right hlt hneg_pos
      _ = (p ^ f : ℝ) ^ (((n : ℝ) / 2 - 1) + (1 - (n : ℝ) / 2)) :=
        (Real.rpow_add hq_pos _ _).symm
      _ = 1 := by
        rw [show ((n : ℝ) / 2 - 1) + (1 - (n : ℝ) / 2) = 0 by ring, Real.rpow_zero]
  have hρ := uniformRelError_le_universal hm hf hd hpd (by omega) hq
  exact subsetSumCount_pos_of_uniformRelError_lt_one (hρ.trans_lt hprod_lt) b

/-! ### Section 2: Fixed-positive-size equidistribution classification and corollaries -/

private lemma eventually_le_prime_pow_real_pow {m : ℕ} (hm : 1 ≤ m) (C : ℕ)
    {p f : ℕ → ℕ} [∀ j, Fact ((p j).Prime)]
    (htend : Filter.Tendsto (fun j ↦ (p j) ^ (f j)) Filter.atTop Filter.atTop) :
    ∀ᶠ j in Filter.atTop, (C : ℝ) ≤ ((p j ^ f j : ℝ) ^ m) := by
  filter_upwards [htend.eventually (Filter.eventually_ge_atTop C)] with j hj
  have hC : (C : ℝ) ≤ (p j ^ f j : ℝ) := by exact_mod_cast hj
  have h1 : (1 : ℝ) ≤ (p j ^ f j : ℝ) := prime_pow_real_ge_one (p := p j) (f := f j)
  exact hC.trans (le_self_pow₀ h1 (by omega))

private lemma tendsto_prime_pow_real {p f : ℕ → ℕ}
    (htend : Filter.Tendsto (fun j ↦ (p j) ^ (f j)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun j ↦ ((p j ^ f j : ℝ))) Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun j ↦ (((p j) ^ (f j) : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp htend
  simpa [Function.comp_def, Nat.cast_pow] using h

/-- Along any admissible sequence $q_j = p_j^{f_j} \to \infty$, the subset-size constraint
$n \le N_j$ holds for all sufficiently large $j$. -/
theorem eventually_le_numPowerValues {m d n : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d)
    {p f : ℕ → ℕ} [∀ j, Fact ((p j).Prime)]
    (hf : ∀ j, 1 ≤ f j) (hpd : ∀ j, ¬ p j ∣ d)
    (htend : Filter.Tendsto (fun j ↦ (p j) ^ (f j)) Filter.atTop Filter.atTop) :
    ∀ᶠ j in Filter.atTop, n ≤ numPowerValues (p j) m (f j) d := by
  filter_upwards [eventually_le_prime_pow_real_pow hm (4 * d * n) htend] with j hj
  have hqg : 4 * (subgroupIndex (p j) (f j) d : ℝ) * (n : ℝ) ≤ ((p j ^ f j : ℝ) ^ m) := by
    have hg_le : (subgroupIndex (p j) (f j) d : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast subgroupIndex_le (p := p j) (f := f j) (by omega)
    have hmul : 4 * (subgroupIndex (p j) (f j) d : ℝ) * (n : ℝ) ≤
        ((4 * d * n : ℕ) : ℝ) := by
      push_cast
      gcongr
    exact hmul.trans hj
  have h2n := two_mul_le_numPowerValues hm (hf j) hd (hpd j) hqg
  omega

/-- For every fixed $n \ge 3$, uniform relative equidistribution holds along every admissible
sequence $q_j = p_j^{f_j} \to \infty$, with the explicit universal rate
$\rho_n(q_j) \le D_{m, d, n} q_j^{1 - n / 2}$. -/
theorem uniformRelEquidistributed_of_three_le {m d n : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d) (hn : 3 ≤ n)
    {p f : ℕ → ℕ} [∀ j, Fact ((p j).Prime)]
    (hf : ∀ j, 1 ≤ f j) (hpd : ∀ j, ¬ p j ∣ d)
    (htend : Filter.Tendsto (fun j ↦ (p j) ^ (f j)) Filter.atTop Filter.atTop) :
    UniformRelEquidistributed m d n p f ∧
      ∀ᶠ j in Filter.atTop,
        uniformRelError (p j) m (f j) d n ≤
          explicitRateConst m d n * ((p j ^ f j : ℝ) ^ (1 - (n : ℝ) / 2)) := by
  have hbound :
      ∀ᶠ j in Filter.atTop,
        uniformRelError (p j) m (f j) d n ≤
          explicitRateConst m d n * ((p j ^ f j : ℝ) ^ (1 - (n : ℝ) / 2)) := by
    filter_upwards [eventually_le_prime_pow_real_pow hm (4 * d * n) htend] with j hj
    have hq : 4 * (d : ℝ) * (n : ℝ) ≤ (p j ^ f j : ℝ) ^ m := by
      simpa [Nat.cast_mul] using hj
    exact uniformRelError_le_universal hm (hf j) hd (hpd j) (by omega) hq
  refine ⟨?_, hbound⟩
  rw [uniformRelEquidistributed_def]
  have hy_pos : (0 : ℝ) < (n : ℝ) / 2 - 1 := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrpow_tend :
      Filter.Tendsto (fun j ↦ ((p j ^ f j : ℝ) ^ (1 - (n : ℝ) / 2)))
        Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop hy_pos).comp (tendsto_prime_pow_real htend)
    simpa [Function.comp_def, show -((n : ℝ) / 2 - 1) = 1 - (n : ℝ) / 2 by ring] using h
  have htop_tend :
      Filter.Tendsto
        (fun j ↦ explicitRateConst m d n * ((p j ^ f j : ℝ) ^ (1 - (n : ℝ) / 2)))
        Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hrpow_tend.const_mul (explicitRateConst m d n)
  exact squeeze_zero'
    (Filter.Eventually.of_forall fun j ↦ uniformRelError_nonneg (p j) m (f j) d n)
    hbound htop_tend

private lemma eventually_uniformRelError_two_le_of_condition {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d)
    {p f : ℕ → ℕ} [hp : ∀ j, Fact ((p j).Prime)]
    (hf : ∀ j, 1 ≤ f j) (hpd : ∀ j, ¬ p j ∣ d)
    (htend : Filter.Tendsto (fun j ↦ (p j) ^ (f j)) Filter.atTop Filter.atTop)
    (hcond : ∀ᶠ j in Filter.atTop, subgroupIndex (p j) (f j) d = 1 ∧ (2 ≤ m ∨ p j ≠ 2)) :
    ∀ᶠ j in Filter.atTop,
      uniformRelError (p j) m (f j) d 2 ≤
        explicitRateConst m 1 2 * ((p j ^ f j : ℝ))⁻¹ := by
  filter_upwards [hcond, eventually_le_prime_pow_real_pow hm 8 htend] with j ⟨hg, hmp⟩ hq8
  have hq : 4 * ((2 : ℕ) : ℝ) ≤ (p j ^ f j : ℝ) ^ m := by norm_num; exact hq8
  by_cases hm2 : 2 ≤ m
  · have hbound := uniformRelError_le_of_subgroupIndex_eq_one_of_two_le (n := 2)
      hm2 (hf j) hd (hpd j) (by omega) hg hq
    have hexp : (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one] at hbound
    exact hbound
  · have hm1 : m = 1 := by omega
    subst hm1
    have hp2 : p j ≠ 2 := hmp.resolve_left hm2
    have hp3 : 3 ≤ p j := by
      have h2le : 2 ≤ p j := (hp j).out.two_le
      omega
    have hdiv : 2 / p j = 0 := Nat.div_eq_of_lt (by omega)
    have hq1 : 4 * ((2 : ℕ) : ℝ) ≤ (p j ^ f j : ℝ) := by simpa [pow_one] using hq
    have hbound := uniformRelError_le_of_subgroupIndex_eq_one_field (n := 2)
      (hf j) hd (hpd j) (by omega) hg hq1
    have hexp : (1 : ℝ) - ((2 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) = -1 := by norm_num
    rw [hdiv, hexp, Real.rpow_neg_one] at hbound
    exact hbound

/-- Necessary and sufficient characterization of uniform relative equidistribution at subset size
$n = 2$: it holds if and only if eventually $g_j = 1$ and $(m \ge 2 \text{ or } p_j \ne 2)$. -/
theorem uniformRelEquidistributed_two_iff {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d)
    {p f : ℕ → ℕ} [hp : ∀ j, Fact ((p j).Prime)]
    (hf : ∀ j, 1 ≤ f j) (hpd : ∀ j, ¬ p j ∣ d)
    (htend : Filter.Tendsto (fun j ↦ (p j) ^ (f j)) Filter.atTop Filter.atTop) :
    UniformRelEquidistributed m d 2 p f ↔
      ∀ᶠ j in Filter.atTop, subgroupIndex (p j) (f j) d = 1 ∧ (2 ≤ m ∨ p j ≠ 2) := by
  classical
  constructor
  · intro heq
    have hhalf : ∀ᶠ j in Filter.atTop, uniformRelError (p j) m (f j) d 2 < 1 / 2 :=
      (uniformRelEquidistributed_iff m d 2 p f).mp heq (1 / 2) (by norm_num)
    have hq_large : ∀ᶠ j in Filter.atTop, 8 * d + 32 * d ^ 2 + 1 ≤ (p j) ^ (f j) :=
      htend.eventually (Filter.eventually_ge_atTop (8 * d + 32 * d ^ 2 + 1))
    filter_upwards [hhalf, hq_large] with j hj hqj
    have hq_8d : 8 * d ≤ (p j) ^ (f j) := by omega
    have hq_pos : (0 : ℝ) < (p j ^ f j : ℝ) := prime_pow_real_pos (p := p j) (f := f j)
    have h0 : |(subsetSumCount (p j) m (f j) d 2 0 : ℝ) /
        (((p j ^ f j : ℝ) ^ m)⁻¹ * ((numPowerValues (p j) m (f j) d).choose 2 : ℝ)) - 1| <
        1 / 2 :=
      (le_uniformRelError (p j) m (f j) d 2 0).trans_lt hj
    have hcount_ne : subsetSumCount (p j) m (f j) d 2 0 ≠ 0 := by
      intro hzero
      rw [hzero, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_one] at h0
      linarith
    have hneg : (-1 : GaloisField (p j) (f j)) ∈
        Units.nthPowerFinset (GaloisField (p j) (f j)) d := by
      by_contra hnot
      have hsub := subsetSumCount_two_zero (p := p j) (m := m) (f := f j) (d := d)
        hm (hf j) hd (hpd j)
      split_ifs at hsub
      exact hcount_ne hsub
    have hmp : 2 ≤ m ∨ p j ≠ 2 := by
      by_contra hfail
      push Not at hfail
      have hm1 : m = 1 := by omega
      have hp2 : p j = 2 := hfail.2
      have hsub := subsetSumCount_two_zero (p := p j) (m := m) (f := f j) (d := d)
        hm (hf j) hd (hpd j)
      split_ifs at hsub
      have hT : twoTorsionCount (p j) m (f j) d = numPowerValues (p j) m (f j) d := by
        rw [twoTorsionCount_eq hm (hf j) hd (hpd j),
          ite_eq_right_iff.mpr fun h ↦ (h hp2).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hm1).elim]
      rw [hT, Nat.sub_self, Nat.zero_div] at hsub
      exact hcount_ne hsub
    have hpm : ¬ (p j = 2 ∧ m = 1) := by
      rintro ⟨hp2, hm1⟩
      rcases hmp with hm2 | hne
      · omega
      · exact hne hp2
    have hratio := abs_pairZeroRatio_sub_subgroupIndex_le hm (hf j) hd (hpd j) hq_8d hneg hpm
    have herr_lt : (4 * (d : ℝ) + 16 * (d : ℝ) ^ 2) * (p j ^ f j : ℝ)⁻¹ < 1 / 2 := by
      have hqj_real : (8 * (d : ℝ) + 32 * (d : ℝ) ^ 2 + 1) ≤ (p j ^ f j : ℝ) := by
        exact_mod_cast hqj
      rw [mul_inv_lt_iff₀ hq_pos]
      linarith
    have hratio_lt : |(subsetSumCount (p j) m (f j) d 2 0 : ℝ) /
        (((p j ^ f j : ℝ) ^ m)⁻¹ * ((numPowerValues (p j) m (f j) d).choose 2 : ℝ)) -
        (subgroupIndex (p j) (f j) d : ℝ)| < 1 / 2 :=
      hratio.trans_lt herr_lt
    have hg_sub_lt : |(subgroupIndex (p j) (f j) d : ℝ) - 1| < 1 := by
      set r : ℝ := (subsetSumCount (p j) m (f j) d 2 0 : ℝ) /
        (((p j ^ f j : ℝ) ^ m)⁻¹ * ((numPowerValues (p j) m (f j) d).choose 2 : ℝ))
      have heq_sub : (subgroupIndex (p j) (f j) d : ℝ) - 1 =
          (r - 1) - (r - (subgroupIndex (p j) (f j) d : ℝ)) := by ring
      rw [heq_sub]
      calc
        |(r - 1) - (r - (subgroupIndex (p j) (f j) d : ℝ))|
            ≤ |r - 1| + |r - (subgroupIndex (p j) (f j) d : ℝ)| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h0 hratio_lt
        _ = 1 := by norm_num
    have hg_pos : 1 ≤ subgroupIndex (p j) (f j) d := subgroupIndex_pos (by omega)
    have hg_eq : subgroupIndex (p j) (f j) d = 1 := by
      by_contra hne
      have hg2 : 2 ≤ subgroupIndex (p j) (f j) d := by omega
      have hg2_real : (2 : ℝ) ≤ (subgroupIndex (p j) (f j) d : ℝ) := by exact_mod_cast hg2
      have h1le : (1 : ℝ) ≤ |(subgroupIndex (p j) (f j) d : ℝ) - 1| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      linarith
    exact ⟨hg_eq, hmp⟩
  · intro hcond
    have hbound := eventually_uniformRelError_two_le_of_condition hm hd hf hpd htend hcond
    rw [uniformRelEquidistributed_def]
    have hinv_tend :
        Filter.Tendsto (fun j ↦ ((p j ^ f j : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_prime_pow_real htend)
    have htop_tend :
        Filter.Tendsto (fun j ↦ explicitRateConst m 1 2 * ((p j ^ f j : ℝ))⁻¹)
          Filter.atTop (nhds 0) := by
      simpa [mul_zero] using hinv_tend.const_mul (explicitRateConst m 1 2)
    exact squeeze_zero'
      (Filter.Eventually.of_forall fun j ↦ uniformRelError_nonneg (p j) m (f j) d 2)
      hbound htop_tend

/-- In the equidistributed $n = 2$ regime, the uniform relative error decays at the explicit
rate $\rho_2(q_j) \le D_{m, 1, 2} q_j^{-1}$. -/
theorem uniformRelError_two_rate_of_equidistributed {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d)
    {p f : ℕ → ℕ} [∀ j, Fact ((p j).Prime)]
    (hf : ∀ j, 1 ≤ f j) (hpd : ∀ j, ¬ p j ∣ d)
    (htend : Filter.Tendsto (fun j ↦ (p j) ^ (f j)) Filter.atTop Filter.atTop)
    (heq : UniformRelEquidistributed m d 2 p f) :
    ∀ᶠ j in Filter.atTop,
      uniformRelError (p j) m (f j) d 2 ≤
        explicitRateConst m 1 2 * ((p j ^ f j : ℝ))⁻¹ :=
  eventually_uniformRelError_two_le_of_condition hm hd hf hpd htend
    ((uniformRelEquidistributed_two_iff hm hd hf hpd htend).mp heq)

/-- Complete fixed-positive-size classification of uniform relative equidistribution along an
admissible prime-power sequence $q_j = p_j^{f_j} \to \infty$: eventually $1 \le n \le N_j$,
$n = 1$ always fails, $n \ge 3$ always holds with the universal rate, and $n = 2$ holds if and
only if eventually $g_j = 1$ and $(m \ge 2 \text{ or } p_j \ne 2)$, in which case the error is
bounded by $D_{m, 1, 2} q_j^{-1}$. -/
theorem fixed_positive_size_classification {m d n : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d) (hn : 1 ≤ n)
    {p f : ℕ → ℕ} [∀ j, Fact ((p j).Prime)]
    (hf : ∀ j, 1 ≤ f j) (hpd : ∀ j, ¬ p j ∣ d)
    (htend : Filter.Tendsto (fun j ↦ (p j) ^ (f j)) Filter.atTop Filter.atTop) :
    (∀ᶠ j in Filter.atTop, 1 ≤ n ∧ n ≤ numPowerValues (p j) m (f j) d) ∧
      (n = 1 → ¬ UniformRelEquidistributed m d n p f) ∧
      (3 ≤ n → UniformRelEquidistributed m d n p f ∧
        ∀ᶠ j in Filter.atTop,
          uniformRelError (p j) m (f j) d n ≤
            explicitRateConst m d n * ((p j ^ f j : ℝ) ^ (1 - (n : ℝ) / 2))) ∧
      (n = 2 →
        (UniformRelEquidistributed m d n p f ↔
          ∀ᶠ j in Filter.atTop, subgroupIndex (p j) (f j) d = 1 ∧ (2 ≤ m ∨ p j ≠ 2)) ∧
        (UniformRelEquidistributed m d n p f →
          ∀ᶠ j in Filter.atTop,
            uniformRelError (p j) m (f j) d n ≤
              explicitRateConst m 1 2 * ((p j ^ f j : ℝ))⁻¹)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (eventually_le_numPowerValues hm hd hf hpd htend).mono fun j hj ↦ ⟨hn, hj⟩
  · rintro rfl
    exact not_uniformRelEquidistributed_one hm p f
  · intro hn3
    exact uniformRelEquidistributed_of_three_le hm hd hn3 hf hpd htend
  · rintro rfl
    exact ⟨uniformRelEquidistributed_two_iff hm hd hf hpd htend,
      uniformRelError_two_rate_of_equidistributed hm hd hf hpd htend⟩

/-- For a fixed admissible prime $p$ and exponent $d \ge 2$, uniform relative equidistribution at
subset size $n = 2$ fails along the sequence of all extension degrees $f = 1, 2, 3, \dots$. -/
theorem not_uniformRelEquidistributed_two_all_degrees {m d p : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) :
    ¬ UniformRelEquidistributed m d 2 (fun _ ↦ p) (fun j ↦ j + 1) := by
  have htend : Filter.Tendsto (fun j ↦ p ^ (j + 1)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun j ↦ ?_) Filter.tendsto_id
    calc
      j ≤ 2 ^ j := (Nat.lt_two_pow_self (n := j)).le
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
      _ ≤ p ^ (j + 1) := Nat.pow_le_pow_left hp.out.two_le (j + 1)
  intro heq
  have hcond := (uniformRelEquidistributed_two_iff hm hd (fun _ ↦ Nat.succ_pos _)
    (fun _ ↦ hpd) htend).mp heq
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcond
  obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hcop : Nat.Coprime p ℓ :=
    (Nat.coprime_primes hp.out hℓ).mpr fun hpeq ↦ hpd (hpeq ▸ hℓd)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let u : (ZMod ℓ)ˣ := ZMod.unitOfCoprime p hcop
  let k : ℕ := orderOf u
  have hk_pos : 0 < k := orderOf_pos u
  let j₀ : ℕ := (N + 1) * k - 1
  have hj₀_ge : N ≤ j₀ := by
    have hmul : N + 1 ≤ (N + 1) * k := Nat.le_mul_of_pos_right (N + 1) hk_pos
    omega
  have hj₀_succ : j₀ + 1 = (N + 1) * k := by
    have hmul : 1 ≤ (N + 1) * k := Nat.mul_pos (Nat.succ_pos N) hk_pos
    omega
  have hu_pow : u ^ (j₀ + 1) = 1 := by
    rw [hj₀_succ, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hcast_eq : ((p ^ (j₀ + 1) : ℕ) : ZMod ℓ) = 1 := by
    have h1 : ((u ^ (j₀ + 1) : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 := by
      rw [hu_pow, Units.val_one]
    simpa [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_pow] using h1
  have hpow_ge : 1 ≤ p ^ (j₀ + 1) := Nat.one_le_pow _ _ hp.out.pos
  have hcast_sub : (((p ^ (j₀ + 1) - 1 : ℕ) : ZMod ℓ)) = 0 := by
    rw [Nat.cast_sub hpow_ge, hcast_eq, Nat.cast_one, sub_self]
  have hℓ_sub : ℓ ∣ p ^ (j₀ + 1) - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hcast_sub
  have hℓ_gcd : ℓ ∣ subgroupIndex p (j₀ + 1) d := by
    rw [subgroupIndex_def]
    exact Nat.dvd_gcd hℓd hℓ_sub
  rw [(hN j₀ hj₀_ge).1] at hℓ_gcd
  exact absurd (Nat.le_of_dvd one_pos hℓ_gcd) (by linarith [hℓ.two_le])

/-- For every even exponent $d \ge 2$, uniform relative equidistribution at subset size $n = 2$
fails along every admissible sequence $q_j = p_j^{f_j} \to \infty$. -/
theorem not_uniformRelEquidistributed_two_of_even {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d)
    (heven : 2 ∣ d) {p f : ℕ → ℕ} [hp : ∀ j, Fact ((p j).Prime)]
    (hf : ∀ j, 1 ≤ f j) (hpd : ∀ j, ¬ p j ∣ d)
    (htend : Filter.Tendsto (fun j ↦ (p j) ^ (f j)) Filter.atTop Filter.atTop) :
    ¬ UniformRelEquidistributed m d 2 p f := by
  intro heq
  have hcond := (uniformRelEquidistributed_two_iff hm hd hf hpd htend).mp heq
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcond
  have hp_ne : p N ≠ 2 := fun h2 ↦ hpd N (h2 ▸ heven)
  have hodd_p : Odd (p N) := (hp N).out.odd_of_ne_two hp_ne
  obtain ⟨r, hr⟩ := hodd_p.pow (n := f N)
  have h2_sub : 2 ∣ (p N) ^ (f N) - 1 := ⟨r, by omega⟩
  have h2_gcd : 2 ∣ subgroupIndex (p N) (f N) d := by
    rw [subgroupIndex_def]
    exact Nat.dvd_gcd heven h2_sub
  rw [(hN N le_rfl).1] at h2_gcd
  omega

/-! ### Section 3: Concrete intended-domain non-vacuity witnesses -/

/-- Concrete intended-domain witness for the universal positivity criterion on
$\mathrm{GR}(4, 2^{68})$ with $d = 3$ and $n = 3$: every target $b \in \mathrm{GR}(2^2, 2^{68})$
has strictly positive subset-sum count $N_P(3, b) > 0$. -/
theorem witness_universal_positivity_ring (b : GaloisRing 2 2 34) :
    0 < subsetSumCount 2 2 34 3 3 b := by
  have hq : 4 * (3 : ℝ) * (3 : ℝ) ≤ (2 ^ 34 : ℝ) ^ 2 := by norm_num
  have hlt : explicitRateConst 2 3 3 < (2 ^ 34 : ℝ) ^ ((3 : ℝ) / 2 - 1) := by
    rw [explicitRateConst_def]
    have hpow : (2 ^ 34 : ℝ) ^ ((3 : ℝ) / 2 - 1) = (2 : ℝ) ^ (17 : ℕ) := by
      have h1 : (2 ^ 34 : ℝ) = (2 : ℝ) ^ (34 : ℝ) := by norm_num
      rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hpow]
    norm_num [Nat.factorial]
  exact subsetSumCount_pos_universal (p := 2) (m := 2) (f := 34) (d := 3) (n := 3)
    (by omega) (by omega) (by omega) (by decide) (by omega) hq hlt b

/-- Concrete intended-domain witness for successful $n = 2$ equidistribution in residue
characteristic $2$ and length $m = 2$: cubes ($d = 3$) over $\mathrm{GR}(4, 2^{2(2j + 1)})$
satisfy uniform relative equidistribution at subset size $n = 2$. -/
theorem witness_equidistributed_two_binary_ring :
    UniformRelEquidistributed 2 3 2 (fun _ ↦ 2) (fun j ↦ 2 * j + 1) := by
  have htend : Filter.Tendsto (fun j ↦ 2 ^ (2 * j + 1)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun j ↦ ?_) Filter.tendsto_id
    calc
      j ≤ 2 ^ j := (Nat.lt_two_pow_self (n := j)).le
      _ ≤ 2 ^ (2 * j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine (uniformRelEquidistributed_two_iff (m := 2) (d := 3) (by omega) (by omega)
    (fun j ↦ by omega) (fun _ ↦ by decide) htend).mpr ?_
  refine Filter.Eventually.of_forall fun j ↦ ⟨?_, Or.inl le_rfl⟩
  rw [subgroupIndex_def]
  have hmod : 2 ^ (2 * j + 1) % 3 = 2 := by
    induction j with
    | zero => decide
    | succ k ih =>
      have hmul : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
      omega
  have hnotdvd : ¬ 3 ∣ (2 ^ (2 * j + 1) - 1) := by
    have hpow_ge : 1 ≤ 2 ^ (2 * j + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnotdvd

end Papers.arxiv_2610_28837
