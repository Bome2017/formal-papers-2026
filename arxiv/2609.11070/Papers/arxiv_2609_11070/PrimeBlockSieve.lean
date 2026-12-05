module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11070.MaximalFourier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Effective Prime-Block Sieve Estimates

Effective maximal prime-block bounds via Brun–Titchmarsh prime-mass upper bounds and
compact-interval $C^1$ Sobolev variation, arbitrary-prefix bilinear prime-block estimates, dyadic
prime-block corollaries in the Montgomery–Vaughan class $\mathcal{F}_A$, and sub-Brun–Titchmarsh
prime-block estimates under standard Lean axioms for Nicolas Robles, *Effective estimates for
exponential sums with multiplicative coefficients* (`arXiv:2609.11070`).

## Main declarations

- `Papers.«arxiv-2609.11070».primeBlock`, `Papers.«arxiv-2609.11070».mem_primeBlock_iff`,
  `Papers.«arxiv-2609.11070».primeBlock_natCast`
- `Papers.«arxiv-2609.11070».primeBlockMaximalSum`,
  `Papers.«arxiv-2609.11070».arbitraryPrefixBlockSum`,
  `Papers.«arxiv-2609.11070».dyadicPrimeBlockSum`,
  `Papers.«arxiv-2609.11070».dyadicPrimeBlockSum_eq_arbitraryPrefixBlockSum`
- `Papers.«arxiv-2609.11070».exists_effective_prime_mass_le`,
  `Papers.«arxiv-2609.11070».exists_positive_sieve_transfer_le`,
  `Papers.«arxiv-2609.11070».exists_effective_maximal_prime_le`,
  `Papers.«arxiv-2609.11070».exists_effective_maximal_prime_short_le`
- `Papers.«arxiv-2609.11070».exists_arbitrary_prefix_block_le`,
  `Papers.«arxiv-2609.11070».exists_arbitrary_prefix_short_block_le`,
  `Papers.«arxiv-2609.11070».exists_dyadic_prime_block_le`,
  `Papers.«arxiv-2609.11070».exists_dyadic_prime_short_block_le`
- `Papers.«arxiv-2609.11070».exists_sub_bt_primeBlockMaximalSum_le`,
  `Papers.«arxiv-2609.11070».exists_sub_bt_dyadicPrimeBlockSum_le`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{sec:effective-sieve}`, `\label{eq:Qstar-def}`, `\label{eq:T-def}`: `primeBlock`,
  `primeBlock_def`, `mem_primeBlock_iff`, `primeBlock_natCast`, `primeBlockMaximalSum`,
  `primeBlockMaximalSum_def`, `primeBlockMaximalSum_nonneg`, `arbitraryPrefixBlockSum`,
  `arbitraryPrefixBlockSum_def`, `dyadicPrimeBlockSum`, `dyadicPrimeBlockSum_def`,
  `dyadicPrimeBlockSum_eq_arbitraryPrefixBlockSum`.
- `\label{prop:effective-maximal-prime}`, `\label{eq:interval-parameters}`,
  `\label{eq:effective-prime-mass}`, `\label{eq:positive-sieve-transfer}`,
  `\label{eq:effective-prime-general}`, `\label{eq:effective-prime-short}`:
  `exists_effective_prime_mass_le`, `exists_positive_sieve_transfer_le`,
  `exists_effective_maximal_prime_le`, `exists_effective_maximal_prime_short_le`.
- `\label{prop:arbitrary-prefixes}`, `\label{eq:arbitrary-block}`,
  `\label{eq:arbitrary-short-block}`, `\label{eq:block}`, `\label{eq:large-block}`:
  `exists_arbitrary_prefix_block_le`, `exists_arbitrary_prefix_short_block_le`,
  `exists_dyadic_prime_block_le`, `exists_dyadic_prime_short_block_le`.
- Section 9 sub-Brun–Titchmarsh prime-block estimates (L1734–1765):
  `exists_sub_bt_primeBlockMaximalSum_le`, `exists_sub_bt_dyadicPrimeBlockSum_le`.

-/

public section

namespace Papers.arxiv_2609_11070

open MeasureTheory CircleMethod
open scoped Finset

/-! ### Prime blocks and block exponential sums -/

/-- The dyadic prime block $\{p \in \mathbb{P} : P < p \le 2P\}$. -/
noncomputable def primeBlock (P : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * P⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ P < (p : ℝ))

/-- Definitional equality for `primeBlock`. -/
theorem primeBlock_def (P : ℝ) :
    primeBlock P = (Finset.Icc 1 ⌊2 * P⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ P < (p : ℝ)) := by rfl

/-- Membership characterization for `primeBlock`. -/
@[simp, grind =]
theorem mem_primeBlock_iff {P : ℝ} {p : ℕ} :
    p ∈ primeBlock P ↔ p.Prime ∧ P < (p : ℝ) ∧ (p : ℝ) ≤ 2 * P := by
  rw [primeBlock_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hp1, hp2⟩, hp_prime, hP_lt⟩ ↦ ⟨hp_prime, hP_lt, ?_⟩,
    fun ⟨hp_prime, hP_lt, hp_le⟩ ↦ ⟨⟨hp_prime.one_le, ?_⟩, hp_prime, hP_lt⟩⟩
  · have h2P_nn : 0 ≤ 2 * P := by
      by_contra! hneg
      have hfl : ⌊2 * P⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
      omega
    exact (Nat.cast_le.mpr hp2).trans (Nat.floor_le h2P_nn)
  · exact Nat.le_floor hp_le

/-- At natural-number endpoints $P = m$, `primeBlock` coincides with the primes in $(m, 2m]$. -/
theorem primeBlock_natCast (m : ℕ) :
    primeBlock (m : ℝ) = (Finset.Ioc m (2 * m)).filter Nat.Prime := by
  ext p
  simp only [mem_primeBlock_iff, Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨fun ⟨hp, hgt, hle⟩ ↦ ⟨⟨by exact_mod_cast hgt, ?_⟩, hp⟩,
    fun ⟨⟨hgt, hle⟩, hp⟩ ↦ ⟨hp, by exact_mod_cast hgt, ?_⟩⟩
  · exact_mod_cast (show (p : ℝ) ≤ ((2 * m : ℕ) : ℝ) by push_cast; exact hle)
  · exact (show (p : ℝ) ≤ ((2 * m : ℕ) : ℝ) by exact_mod_cast hle).trans_eq (by push_cast; rfl)

/-- The log-weighted maximal prime-block sum
$$Q_P^*(c) = \sum_{P < p \le 2P} M_c(\alpha p)^2 \log p.$$ -/
noncomputable def primeBlockMaximalSum (U : ℕ) (c : ℕ → ℂ) (α P : ℝ) : ℝ :=
  ∑ p ∈ primeBlock P, prefixMaximal U c (α * (p : ℝ)) ^ 2 * Real.log (p : ℝ)

/-- Definitional equality for `primeBlockMaximalSum`. -/
theorem primeBlockMaximalSum_def (U : ℕ) (c : ℕ → ℂ) (α P : ℝ) :
    primeBlockMaximalSum U c α P =
      ∑ p ∈ primeBlock P, prefixMaximal U c (α * (p : ℝ)) ^ 2 * Real.log (p : ℝ) := by rfl

/-- Nonnegativity $0 \le Q_P^*(c)$ of `primeBlockMaximalSum`. -/
theorem primeBlockMaximalSum_nonneg (U : ℕ) (c : ℕ → ℂ) (α P : ℝ) :
    0 ≤ primeBlockMaximalSum U c α P := by
  rw [primeBlockMaximalSum_def]
  refine Finset.sum_nonneg fun p hp ↦ mul_nonneg (sq_nonneg _) ?_
  exact Real.log_nonneg (by exact_mod_cast (mem_primeBlock_iff.mp hp).1.one_le)

/-- The arbitrary-prefix bilinear prime-block sum
$$\mathcal{T}_{a, c, K}(P) =
  \sum_{P < p \le 2P} a_p \log p \sum_{1 \le n \le K(p)} c_n e(\alpha p n).$$ -/
noncomputable def arbitraryPrefixBlockSum (a_coeff c : ℕ → ℂ) (K : ℕ → ℕ) (α P : ℝ) : ℂ :=
  ∑ p ∈ primeBlock P, a_coeff p * (Real.log (p : ℝ) : ℂ) *
    ∑ n ∈ Finset.Icc 1 (K p), c n * CircleMethod.stdExp (α * (p : ℝ) * (n : ℝ))

/-- Definitional equality for `arbitraryPrefixBlockSum`. -/
theorem arbitraryPrefixBlockSum_def (a_coeff c : ℕ → ℂ) (K : ℕ → ℕ) (α P : ℝ) :
    arbitraryPrefixBlockSum a_coeff c K α P =
      ∑ p ∈ primeBlock P, a_coeff p * (Real.log (p : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc 1 (K p), c n * CircleMethod.stdExp (α * (p : ℝ) * (n : ℝ)) := by rfl

/-- The dyadic prime-block sum
$$T(P) = \sum_{P < p \le 2P} f(p) \log p \, S_f(N / p, p \alpha).$$ -/
noncomputable def dyadicPrimeBlockSum (f : ℕ → ℂ) (N α P : ℝ) : ℂ :=
  ∑ p ∈ primeBlock P, f p * (Real.log (p : ℝ) : ℂ) * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α)

/-- Definitional equality for `dyadicPrimeBlockSum`. -/
theorem dyadicPrimeBlockSum_def (f : ℕ → ℂ) (N α P : ℝ) :
    dyadicPrimeBlockSum f N α P =
      ∑ p ∈ primeBlock P,
        f p * (Real.log (p : ℝ) : ℂ) * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) := by rfl

/-- Representation of `dyadicPrimeBlockSum` as a special case of `arbitraryPrefixBlockSum` with
$a_p = f(p)$, $c_n = f(n)$, and $K(p) = \lfloor N / p \rfloor_+$. -/
theorem dyadicPrimeBlockSum_eq_arbitraryPrefixBlockSum (f : ℕ → ℂ) (N α P : ℝ) :
    dyadicPrimeBlockSum f N α P =
      arbitraryPrefixBlockSum f f (fun p ↦ ⌊N / (p : ℝ)⌋₊) α P := by
  rw [dyadicPrimeBlockSum_def, arbitraryPrefixBlockSum_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [multExpSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  ring

/-! ### Positive sieve transfer and effective maximal prime-block bounds -/

private noncomputable def primeSubblock (P h : ℝ) (j r b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊P + (j : ℝ) * h⌋₊).filter (fun p : ℕ ↦
    p.Prime ∧ (P + (j : ℝ) * h) - h < (p : ℝ) ∧ (p : ℤ) ≡ (b : ℤ) [ZMOD (r : ℤ)])

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {g : β → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, g x ≤ ∑ x ∈ t a, g x + ∑ x ∈ s.biUnion t, g x := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x := Finset.sum_nonneg fun x _ ↦ hg x
      linarith
    linarith

private lemma primeBlock_subset_biUnion_primeSubblock {P : ℝ} {J r : ℕ}
    (hr : 1 ≤ r) (hJ : 1 ≤ J) (hrP : (r : ℝ) ≤ P) :
    primeBlock P ⊆
      (Finset.Icc 1 J ×ˢ reducedResidues r).biUnion
        (fun jb ↦ primeSubblock P (P / (J : ℝ)) jb.1 r jb.2) := by
  intro p hp
  obtain ⟨hp_prime, hP_lt, hp_le⟩ := mem_primeBlock_iff.mp hp
  set h : ℝ := P / (J : ℝ)
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hJh : (J : ℝ) * h = P := mul_div_cancel₀ P hJ_pos.ne'
  let S : Finset ℕ := (Finset.Icc 1 J).filter (fun j : ℕ ↦ (p : ℝ) ≤ P + (j : ℝ) * h)
  have hJ_mem : J ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hJ, le_rfl⟩, by linarith⟩
  let j₀ : ℕ := S.min' ⟨J, hJ_mem⟩
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S ⟨J, hJ_mem⟩
  obtain ⟨hj₀_Icc, hj₀_hi⟩ := Finset.mem_filter.mp hj₀_mem
  obtain ⟨hj₀_1, hj₀_J⟩ := Finset.mem_Icc.mp hj₀_Icc
  have hj₀_lo : (P + (j₀ : ℝ) * h) - h < (p : ℝ) := by
    rcases eq_or_lt_of_le hj₀_1 with hj₀_eq | hj₀_gt1
    · rw [← hj₀_eq]; simpa using hP_lt
    · by_contra! hle
      have hprev_Icc : j₀ - 1 ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hprev_hi : (p : ℝ) ≤ P + ((j₀ - 1 : ℕ) : ℝ) * h := by
        rw [Nat.cast_sub hj₀_1, Nat.cast_one]
        linarith
      have hmin := Finset.min'_le S (j₀ - 1) (Finset.mem_filter.mpr ⟨hprev_Icc, hprev_hi⟩)
      omega
  have hr_lt_p : r < p := by
    have : (r : ℝ) < (p : ℝ) := hrP.trans_lt hP_lt
    exact_mod_cast this
  have hcop_pr : p.Coprime r :=
    hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr hr_lt_p)
  let b₀ : ℕ := p % r
  have hb₀_mem : b₀ ∈ reducedResidues r := by
    rw [mem_reducedResidues_iff]
    refine ⟨Nat.mod_lt p hr, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec r p, Nat.gcd_comm]
    exact hcop_pr.gcd_eq_one
  refine Finset.mem_biUnion.mpr ⟨(j₀, b₀), Finset.mem_product.mpr ⟨hj₀_Icc, hb₀_mem⟩, ?_⟩
  simp only [primeSubblock, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hp_prime.one_le, Nat.le_floor hj₀_hi⟩, hp_prime, hj₀_lo, ?_⟩
  rw [Int.ModEq, ← Int.natCast_emod,
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast Nat.mod_lt p hr)]

private lemma hasDerivAt_prefixTrigPoly (K : ℕ) (c : ℕ → ℂ) (θ₀ β t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ ∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * (θ₀ + β * u)))
      ((2 * Real.pi * Complex.I * (β : ℂ)) *
        ∑ n ∈ Finset.Icc 1 K, ((n : ℂ) * c n) * stdExp ((n : ℝ) * (θ₀ + β * t))) t := by
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have hlin : HasDerivAt (fun u : ℝ ↦ (n : ℝ) * (θ₀ + β * u)) ((n : ℝ) * β) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ θ₀ + β * u) β t := by
      simpa using ((hasDerivAt_id t).const_mul β).const_add θ₀
    simpa [mul_comm] using h1.const_mul (n : ℝ)
  have hexp := ((CircleMethod.hasDerivAt_stdExp ((n : ℝ) * (θ₀ + β * t))).scomp t hlin).const_mul
    (c n)
  refine hexp.congr_deriv ?_
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private lemma prefixMaximal_sq_le_variation_on_Icc {U : ℕ} (c : ℕ → ℂ) {x₀ h : ℝ} (hh : 0 < h)
    (θ₀ β : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (x₀ - h) x₀) :
    let d : ℕ → ℂ := fun n ↦ (n : ℂ) * c n
    prefixMaximal U c (θ₀ + β * t) ^ 2 ≤
      (2 / h) * (∫ u in (x₀ - h)..x₀, prefixMaximal U c (θ₀ + β * u) ^ 2) +
        8 * Real.pi ^ 2 * h * β ^ 2 *
          (∫ u in (x₀ - h)..x₀, prefixMaximal U d (θ₀ + β * u) ^ 2) := by
  intro d
  have hab : x₀ - h < x₀ := sub_lt_self x₀ hh
  have hlen : x₀ - (x₀ - h) = h := sub_sub_cancel x₀ h
  obtain ⟨K, hK, hKeq⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le U)⟩
    (fun K ↦ ‖∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * (θ₀ + β * t))‖)
  have hKU : K ≤ U := (Finset.mem_Icc.mp hK).2
  let F : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 K, c n * stdExp ((n : ℝ) * (θ₀ + β * u))
  let F' : ℝ → ℂ := fun u ↦ (2 * Real.pi * Complex.I * (β : ℂ)) *
    ∑ n ∈ Finset.Icc 1 K, d n * stdExp ((n : ℝ) * (θ₀ + β * u))
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hF'_cont : Continuous F' := by dsimp [F']; fun_prop
  have hvar := sup_norm_sq_le_of_hasDerivAt hab
    (fun u _ ↦ hasDerivAt_prefixTrigPoly K c θ₀ β u) hF'_cont.continuousOn ht
  rw [hlen] at hvar
  have hint1 : (∫ u in (x₀ - h)..x₀, ‖F u‖ ^ 2) ≤
      ∫ u in (x₀ - h)..x₀, prefixMaximal U c (θ₀ + β * u) ^ 2 := by
    refine intervalIntegral.integral_mono_on hab.le
      ((hF_cont.norm.pow 2).intervalIntegrable _ _)
      ((((continuous_prefixMaximal U c).comp
        (continuous_const.add (continuous_const.mul continuous_id))).pow 2
        ).intervalIntegrable _ _)
      fun u _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_prefixMaximal hKU c _) 2
  have hint2 : (∫ u in (x₀ - h)..x₀, ‖F' u‖ ^ 2) ≤
      4 * Real.pi ^ 2 * β ^ 2 *
        ∫ u in (x₀ - h)..x₀, prefixMaximal U d (θ₀ + β * u) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab.le
      ((hF'_cont.norm.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (((continuous_prefixMaximal U d).comp
        (continuous_const.add (continuous_const.mul continuous_id))).pow 2)
        ).intervalIntegrable _ _)
      fun u _ ↦ ?_
    have hnormF' : ‖F' u‖ ≤ (2 * Real.pi * |β|) * prefixMaximal U d (θ₀ + β * u) := by
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_sum_le_prefixMaximal hKU d _) (by positivity)
    calc ‖F' u‖ ^ 2
        ≤ ((2 * Real.pi * |β|) * prefixMaximal U d (θ₀ + β * u)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnormF' 2
      _ = 4 * Real.pi ^ 2 * β ^ 2 * prefixMaximal U d (θ₀ + β * u) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
  rw [prefixMaximal_def]
  change ((Finset.Icc 0 U).sup' _ _) ^ 2 ≤ _
  rw [hKeq]
  change ‖F t‖ ^ 2 ≤ _
  have h1 := mul_le_mul_of_nonneg_left hint1 (by positivity : 0 ≤ 2 / h)
  have h2 := mul_le_mul_of_nonneg_left hint2 (by positivity : 0 ≤ 2 * h)
  linarith

private lemma coeffEnergy_mul_natCast_le (U : ℕ) (c : ℕ → ℂ) :
    coeffEnergy U (fun n ↦ (n : ℂ) * c n) ≤ (U : ℝ) ^ 2 * coeffEnergy U c := by
  rw [coeffEnergy_def, coeffEnergy_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hnU : (n : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  rw [norm_mul, Complex.norm_natCast, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hnU 2) (sq_nonneg _)

private lemma positive_sieve_transfer_of_mass_bound {N P : ℝ} {a : ℤ} {r : ℕ} {β M_mass : ℝ}
    (c : ℕ → ℂ) (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P)
    (hmass : ∀ j ∈ Finset.Icc 1 ⌈max 1 (N * |β|)⌉₊, ∀ b ∈ reducedResidues r,
      ∑ p ∈ primeSubblock P (P / (⌈max 1 (N * |β|)⌉₊ : ℝ)) j r b, Real.log (p : ℝ) ≤ M_mass) :
    let J : ℕ := ⌈max 1 (N * |β|)⌉₊
    let h : ℝ := P / (J : ℝ)
    let U : ℕ := ⌊N / P⌋₊
    let d : ℕ → ℂ := fun n ↦ (n : ℂ) * c n
    primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P ≤
      M_mass * ∑ b ∈ reducedResidues r,
        ((2 / h) *
            (∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
          8 * Real.pi ^ 2 * h * β ^ 2 *
            (∫ t in P..(2 * P),
              prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) := by
  intro J h U d
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hP_pos : 0 < P := hr_pos.trans_le hrP
  have hB_ge1 : 1 ≤ max 1 (N * |β|) := le_max_left _ _
  have hJ1 : 1 ≤ J := Nat.ceil_pos.mpr (zero_lt_one.trans_le hB_ge1)
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ1
  have hh_pos : 0 < h := div_pos hP_pos hJ_pos
  let g : ℕ → ℝ := fun p ↦
    prefixMaximal U c (((a : ℝ) / (r : ℝ) + β) * (p : ℝ)) ^ 2 * Real.log (p : ℝ)
  have hg_nn : ∀ p : ℕ, 0 ≤ g p := fun p ↦ by
    dsimp [g]
    rcases le_or_gt 1 p with hp1 | hp0
    · exact mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hp1))
    · interval_cases p; simp
  have hcover : primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P ≤
      ∑ b ∈ reducedResidues r, ∑ j ∈ Finset.Icc 1 J, ∑ p ∈ primeSubblock P h j r b, g p := by
    rw [primeBlockMaximalSum_def]
    calc ∑ p ∈ primeBlock P, g p
        ≤ ∑ p ∈ (Finset.Icc 1 J ×ˢ reducedResidues r).biUnion
            (fun jb ↦ primeSubblock P h jb.1 r jb.2), g p :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (primeBlock_subset_biUnion_primeSubblock hr hJ1 hrP) (fun p _ _ ↦ hg_nn p)
      _ ≤ ∑ jb ∈ Finset.Icc 1 J ×ˢ reducedResidues r,
            ∑ p ∈ primeSubblock P h jb.1 r jb.2, g p :=
          sum_biUnion_le_of_nonneg _ _ hg_nn
      _ = ∑ b ∈ reducedResidues r, ∑ j ∈ Finset.Icc 1 J,
            ∑ p ∈ primeSubblock P h j r b, g p := by
          rw [Finset.sum_product, Finset.sum_comm]
  have hsub_bd : ∀ b ∈ reducedResidues r, ∀ j ∈ Finset.Icc 1 J,
      ∑ p ∈ primeSubblock P h j r b, g p ≤
        M_mass * ((2 / h) * (∫ u in (P + (j : ℝ) * h - h)..(P + (j : ℝ) * h),
            prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * u) ^ 2) +
          8 * Real.pi ^ 2 * h * β ^ 2 * (∫ u in (P + (j : ℝ) * h - h)..(P + (j : ℝ) * h),
            prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * u) ^ 2)) := by
    intro b hb j hj
    set x₀ : ℝ := P + (j : ℝ) * h
    set I_jb : ℝ := (2 / h) * (∫ u in (x₀ - h)..x₀,
        prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * u) ^ 2) +
      8 * Real.pi ^ 2 * h * β ^ 2 * (∫ u in (x₀ - h)..x₀,
        prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * u) ^ 2)
    have hI_nn : 0 ≤ I_jb := add_nonneg
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ ↦ sq_nonneg _))
    have hp_le : ∀ p ∈ primeSubblock P h j r b, g p ≤ I_jb * Real.log (p : ℝ) := by
      intro p hp
      obtain ⟨hp_Icc, hp_prime, hp_gt, hp_mod⟩ := Finset.mem_filter.mp hp
      have hx₀_nn : 0 ≤ x₀ := by dsimp [x₀]; positivity
      have hp_hi : (p : ℝ) ≤ x₀ :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_Icc).2).trans (Nat.floor_le hx₀_nn)
      obtain ⟨k, hk⟩ := Int.ModEq.dvd hp_mod.symm
      have hp_eq : (p : ℝ) = (b : ℝ) + (r : ℝ) * (k : ℝ) := by
        have hZ : (p : ℤ) = (b : ℤ) + (r : ℤ) * k := by linarith
        exact_mod_cast hZ
      have hper : prefixMaximal U c (((a : ℝ) / (r : ℝ) + β) * (p : ℝ)) =
          prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * (p : ℝ)) := by
        rw [show ((a : ℝ) / (r : ℝ) + β) * (p : ℝ) =
            ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * (p : ℝ)) + ((a * k : ℤ) : ℝ) by
          conv_lhs => rw [add_mul, hp_eq]
          rw [show β * ((b : ℝ) + (r : ℝ) * (k : ℝ)) = β * (p : ℝ) by rw [← hp_eq]]
          push_cast; field_simp [hr_pos.ne']; ring,
          prefixMaximal_add_intCast]
      dsimp only [g]
      rw [hper]
      exact mul_le_mul_of_nonneg_right
        (prefixMaximal_sq_le_variation_on_Icc c hh_pos ((a : ℝ) * (b : ℝ) / (r : ℝ)) β
          ⟨hp_gt.le, hp_hi⟩)
        (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
    calc ∑ p ∈ primeSubblock P h j r b, g p
        ≤ ∑ p ∈ primeSubblock P h j r b, I_jb * Real.log (p : ℝ) := Finset.sum_le_sum hp_le
      _ = I_jb * ∑ p ∈ primeSubblock P h j r b, Real.log (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ I_jb * M_mass := mul_le_mul_of_nonneg_left (hmass j hj b hb) hI_nn
      _ = M_mass * I_jb := mul_comm _ _
  have hadj_sum : ∀ f_int : ℝ → ℝ, Continuous f_int →
      (∑ j ∈ Finset.Icc 1 J, ∫ u in (P + (j : ℝ) * h - h)..(P + (j : ℝ) * h), f_int u) =
        ∫ u in P..(2 * P), f_int u := by
    intro f_int hf_cont
    have hbij : (∑ j ∈ Finset.Icc 1 J, ∫ u in (P + (j : ℝ) * h - h)..(P + (j : ℝ) * h), f_int u) =
        ∑ k ∈ Finset.range J,
          ∫ u in (P + (k : ℝ) * h)..(P + ((k + 1 : ℕ) : ℝ) * h), f_int u := by
      refine Finset.sum_nbij' (· - 1) (· + 1)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
        (fun _ _ ↦ by omega)
        (fun j hj ↦ ?_)
      obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
      have hlo : P + (j : ℝ) * h - h = P + ((j - 1 : ℕ) : ℝ) * h := by
        rw [Nat.cast_sub hj1, Nat.cast_one]; ring
      have hhi : P + (j : ℝ) * h = P + ((j - 1 + 1 : ℕ) : ℝ) * h := by
        rw [Nat.sub_add_cancel hj1]
      rw [hlo, hhi]
    rw [hbij]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ P + (k : ℝ) * h) (n := J) (f := f_int) (μ := volume)
      (fun _ _ ↦ hf_cont.intervalIntegrable _ _)
    rw [hadj]
    have htop : P + (J : ℝ) * h = 2 * P := by
      dsimp [h]; rw [mul_div_cancel₀ P hJ_pos.ne']; ring
    simp [htop]
  calc primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P
      ≤ ∑ b ∈ reducedResidues r, ∑ j ∈ Finset.Icc 1 J, ∑ p ∈ primeSubblock P h j r b, g p :=
        hcover
    _ ≤ ∑ b ∈ reducedResidues r, ∑ j ∈ Finset.Icc 1 J,
          M_mass * ((2 / h) * (∫ u in (P + (j : ℝ) * h - h)..(P + (j : ℝ) * h),
              prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * u) ^ 2) +
            8 * Real.pi ^ 2 * h * β ^ 2 * (∫ u in (P + (j : ℝ) * h - h)..(P + (j : ℝ) * h),
              prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * u) ^ 2)) :=
        Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun j hj ↦ hsub_bd b hb j hj
    _ = M_mass * ∑ b ∈ reducedResidues r,
          ((2 / h) *
              (∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
            8 * Real.pi ^ 2 * h * β ^ 2 *
              (∫ t in P..(2 * P),
                prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hadj_sum (fun u ↦ prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * u) ^ 2)
            (((continuous_prefixMaximal U c).comp
              (continuous_const.add (continuous_const.mul continuous_id))).pow 2),
          hadj_sum (fun u ↦ prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * u) ^ 2)
            (((continuous_prefixMaximal U d).comp
              (continuous_const.add (continuous_const.mul continuous_id))).pow 2)]

private lemma interval_params_of_sixteen_mul_sq_le {N P : ℝ} {r : ℕ} {β : ℝ}
    (hPN : P < N) (hr : 1 ≤ r) (hP : 16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P) :
    let B : ℝ := max 1 (N * |β|)
    let J : ℕ := ⌈B⌉₊
    let h : ℝ := P / (J : ℝ)
    let U : ℕ := ⌊N / P⌋₊
    0 < P ∧ 1 ≤ U ∧ P * (U : ℝ) ≤ N ∧ (r : ℝ) ≤ P ∧
      P / (2 * B) ≤ h ∧ |β| * h * (U : ℝ) ≤ 1 ∧
      2 * Real.sqrt P ≤ h / (r : ℝ) ∧ (r : ℝ) ≤ h ∧
      Real.log (2 * P) ≤ 2 * Real.log (2 * h / (r : ℝ)) := by
  intro B J h U
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hB1 : 1 ≤ B := le_max_left _ _
  have hD1 : 1 ≤ (r : ℝ) * B := one_le_mul_of_one_le_of_one_le hr1 hB1
  have hP16 : 16 ≤ P := by nlinarith
  have hP_pos : 0 < P := by linarith
  have hN_pos : 0 < N := hP_pos.trans hPN
  have hU1 : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr <| by
    have : 1 ≤ N / P := (one_le_div hP_pos).mpr hPN.le
    exact (Nat.floor_pos.mpr this).ne'
  have hPU : P * (U : ℝ) ≤ N := by
    have hfl : (U : ℝ) ≤ N / P := Nat.floor_le (div_nonneg hN_pos.le hP_pos.le)
    exact (le_div_iff₀' hP_pos).mp hfl
  have hrP : (r : ℝ) ≤ P := by
    have hrB : (r : ℝ) ≤ (r : ℝ) * B := le_mul_of_one_le_right (by positivity) hB1
    nlinarith
  have hJ_ge : B ≤ (J : ℝ) := Nat.le_ceil B
  have hJ_pos : 0 < (J : ℝ) := (zero_lt_one.trans_le hB1).trans_le hJ_ge
  have hJ_le : (J : ℝ) ≤ 2 * B := by
    have hlt := Nat.ceil_lt_add_one (zero_le_one.trans hB1)
    linarith
  have hh_ge : P / (2 * B) ≤ h := div_le_div_of_nonneg_left hP_pos.le hJ_pos hJ_le
  have hβhU : |β| * h * (U : ℝ) ≤ 1 := by
    have hNβ : N * |β| ≤ B := le_max_right _ _
    have hmul : |β| * (P * (U : ℝ)) ≤ (J : ℝ) := by
      calc |β| * (P * (U : ℝ)) ≤ |β| * N :=
            mul_le_mul_of_nonneg_left hPU (abs_nonneg β)
        _ = N * |β| := mul_comm _ _
        _ ≤ B := hNβ
        _ ≤ (J : ℝ) := hJ_ge
    calc |β| * h * (U : ℝ) = (|β| * (P * (U : ℝ))) / (J : ℝ) := by dsimp [h]; ring
      _ ≤ (J : ℝ) / (J : ℝ) := div_le_div_of_nonneg_right hmul hJ_pos.le
      _ = 1 := div_self hJ_pos.ne'
  have h4D_le_sqrt : 4 * ((r : ℝ) * B) ≤ Real.sqrt P := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * ((r : ℝ) * B))]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_le : 2 * Real.sqrt P ≤ h / (r : ℝ) := by
    have h2D_pos : 0 < 2 * ((r : ℝ) * B) := by positivity
    calc 2 * Real.sqrt P
        = (4 * ((r : ℝ) * B) * Real.sqrt P) / (2 * ((r : ℝ) * B)) := by
          field_simp [h2D_pos.ne']; ring
      _ ≤ (Real.sqrt P * Real.sqrt P) / (2 * ((r : ℝ) * B)) := by
          refine div_le_div_of_nonneg_right ?_ h2D_pos.le
          exact mul_le_mul_of_nonneg_right h4D_le_sqrt (Real.sqrt_nonneg P)
      _ = (P / (2 * B)) / (r : ℝ) := by
          rw [Real.mul_self_sqrt hP_pos.le]; ring
      _ ≤ h / (r : ℝ) := div_le_div_of_nonneg_right hh_ge (by positivity)
  have hsqrt4 : 4 ≤ Real.sqrt P := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrh : (r : ℝ) ≤ h := by
    have h1 : 1 ≤ h / (r : ℝ) := by linarith
    exact (one_le_div (by positivity)).mp h1
  have hlog_cmp : Real.log (2 * P) ≤ 2 * Real.log (2 * h / (r : ℝ)) := by
    have hsq_ge : 2 * P ≤ (2 * h / (r : ℝ)) ^ (2 : ℕ) := by
      have h4sqrt : 4 * Real.sqrt P ≤ 2 * h / (r : ℝ) := by
        rw [show 2 * h / (r : ℝ) = 2 * (h / (r : ℝ)) by ring]
        linarith
      calc 2 * P ≤ 16 * P := by linarith
        _ = (4 * Real.sqrt P) ^ (2 : ℕ) := by
            rw [mul_pow, Real.sq_sqrt hP_pos.le]; norm_num
        _ ≤ (2 * h / (r : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (by positivity) h4sqrt 2
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq_ge
  exact ⟨hP_pos, hU1, hPU, hrP, hh_ge, hβhU, hsqrt_le, hrh, hlog_cmp⟩

/-- **Effective Brun–Titchmarsh prime-mass bound on subintervals**: there exists an absolute
constant $C > 0$ such that under $P \ge 16 (r B)^2$, every progression slice in each subinterval
$I_j = (P + (j - 1) h, P + j h]$ ($1 \le j \le \lceil B \rceil$, $h = P / \lceil B \rceil$) has
logarithmic prime weight at most $C h / \varphi(r)$. -/
theorem exists_effective_prime_mass_le :
    ∃ C > 0, ∀ ⦃N P : ℝ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      P < N → 1 ≤ r → 16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P →
      ∀ j ∈ Finset.Icc 1 ⌈max 1 (N * |β|)⌉₊, ∀ b ∈ reducedResidues r,
        (∑ p ∈ (Finset.Icc 1 ⌊P + (j : ℝ) * (P / (⌈max 1 (N * |β|)⌉₊ : ℝ))⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧
              (P + (j : ℝ) * (P / (⌈max 1 (N * |β|)⌉₊ : ℝ))) -
                (P / (⌈max 1 (N * |β|)⌉₊ : ℝ)) < (p : ℝ) ∧
              (p : ℤ) ≡ (b : ℤ) [ZMOD (r : ℤ)]),
          Real.log (p : ℝ)) ≤
          C * ((P / (⌈max 1 (N * |β|)⌉₊ : ℝ)) / (r.totient : ℝ)) := by
  obtain ⟨C_BT, hCBT_pos, hCBT⟩ := exists_brun_titchmarsh_interval_le
  refine ⟨2 * C_BT, by positivity, fun {N P r β} hPN hr hP j hj b hb ↦ ?_⟩
  obtain ⟨hP_pos, _, _, hrP, _, _, _, hrh, hlog_cmp⟩ :=
    interval_params_of_sixteen_mul_sq_le hPN hr hP
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set J : ℕ := ⌈max 1 (N * |β|)⌉₊
  set h : ℝ := P / (J : ℝ)
  obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.mp hj
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := div_pos hP_pos hJ_pos
  have hx_ge_h : h ≤ P + (j : ℝ) * h := by
    have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    nlinarith
  have hx_le_2P : P + (j : ℝ) * h ≤ 2 * P := by
    have hjJR : (j : ℝ) ≤ J := by exact_mod_cast hjJ
    have hJh : (J : ℝ) * h = P := mul_div_cancel₀ P hJ_pos.ne'
    nlinarith
  have hcop_b : IsCoprime (b : ℤ) (r : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (mem_reducedResidues_iff.mp hb).2
  have hcard := hCBT hr hrh hx_ge_h hcop_b
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have h2hr_ge2 : 2 ≤ 2 * h / (r : ℝ) := (le_div_iff₀ hr_pos).mpr (by linarith)
  have hlog_pos : 0 < Real.log (2 * h / (r : ℝ)) := Real.log_pos (by linarith)
  have hlog2P_nn : 0 ≤ Real.log (2 * P) := Real.log_nonneg (by linarith)
  let S := primeSubblock P h j r b
  change ∑ p ∈ S, Real.log (p : ℝ) ≤ _
  have hp_log : ∀ p ∈ S, Real.log (p : ℝ) ≤ Real.log (2 * P) := by
    intro p hp
    obtain ⟨hp_Icc, hp_prime, _, _⟩ := Finset.mem_filter.mp hp
    have hp_le : (p : ℝ) ≤ 2 * P :=
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp_Icc).2).trans
        (Nat.floor_le (by linarith))).trans hx_le_2P
    exact Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) hp_le
  calc ∑ p ∈ S, Real.log (p : ℝ)
      ≤ ∑ _p ∈ S, Real.log (2 * P) := Finset.sum_le_sum hp_log
    _ = (S.card : ℝ) * Real.log (2 * P) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_BT * (h / ((r.totient : ℝ) * Real.log (2 * h / (r : ℝ))))) * Real.log (2 * P) :=
        mul_le_mul_of_nonneg_right hcard hlog2P_nn
    _ ≤ (C_BT * (h / ((r.totient : ℝ) * Real.log (2 * h / (r : ℝ))))) *
          (2 * Real.log (2 * h / (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_cmp (by positivity)
    _ = 2 * C_BT * (h / (r.totient : ℝ)) := by
        rw [show (C_BT * (h / ((r.totient : ℝ) * Real.log (2 * h / (r : ℝ))))) *
              (2 * Real.log (2 * h / (r : ℝ))) =
            2 * C_BT * (h / (r.totient : ℝ)) *
              (Real.log (2 * h / (r : ℝ)) / Real.log (2 * h / (r : ℝ))) by ring,
          div_self hlog_pos.ne', mul_one]

/-- **Positive sieve transfer inequality**: under $P \ge 16 (r B)^2$, the log-weighted maximal
prime-block sum $Q_P^*(c)$ is bounded by an effective multiple of the reduced-residue integral
average of $M_c(ab/r + \beta t)^2 + h^2 \beta^2 M_d(ab/r + \beta t)^2$ over $[P, 2P]$, where
$d_n = n c_n$ and $h = P / \lceil B \rceil$. -/
theorem exists_positive_sieve_transfer_le :
    ∃ C > 0, ∀ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄ (c : ℕ → ℂ),
      P < N → 1 ≤ r → 16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P →
      let h : ℝ := P / (⌈max 1 (N * |β|)⌉₊ : ℝ)
      let U : ℕ := ⌊N / P⌋₊
      let d : ℕ → ℂ := fun n ↦ (n : ℂ) * c n
      primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P ≤
        C * ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
          ((∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
            h ^ 2 * β ^ 2 *
              (∫ t in P..(2 * P),
                prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) := by
  obtain ⟨C_m, hCm_pos, hCm⟩ := exists_effective_prime_mass_le
  refine ⟨8 * Real.pi ^ 2 * C_m, by positivity, fun {N P a r β} c hPN hr hP ↦ ?_⟩
  obtain ⟨hP_pos, _, _, hrP, _, _, _, _, _⟩ := interval_params_of_sixteen_mul_sq_le hPN hr hP
  set J : ℕ := ⌈max 1 (N * |β|)⌉₊
  set h : ℝ := P / (J : ℝ)
  set U : ℕ := ⌊N / P⌋₊
  let d : ℕ → ℂ := fun n ↦ (n : ℂ) * c n
  have hJ_pos : (0 : ℝ) < J :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)))
  have hh_pos : 0 < h := div_pos hP_pos hJ_pos
  have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have htr := positive_sieve_transfer_of_mass_bound (a := a) c hr hrP
    (fun j hj b hb ↦ hCm hPN hr hP j hj b hb)
  have h2_le_8pi : (2 : ℝ) ≤ 8 * Real.pi ^ 2 := by
    have := Real.two_le_pi
    nlinarith
  calc primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P
      ≤ (C_m * (h / (r.totient : ℝ))) * ∑ b ∈ reducedResidues r,
          ((2 / h) *
              (∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
            8 * Real.pi ^ 2 * h * β ^ 2 *
              (∫ t in P..(2 * P),
                prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) := htr
    _ = C_m * ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
          (2 * (∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
            8 * Real.pi ^ 2 * (h ^ 2 * β ^ 2 *
              (∫ t in P..(2 * P),
                prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2))) := by
        rw [show C_m * (h / (r.totient : ℝ)) = C_m * ((r.totient : ℝ)⁻¹) * h by ring,
          mul_assoc (C_m * (r.totient : ℝ)⁻¹), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        field_simp [hh_pos.ne']
    _ ≤ 8 * Real.pi ^ 2 * C_m * ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
          ((∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
            h ^ 2 * β ^ 2 *
              (∫ t in P..(2 * P),
                prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) := by
        rw [show 8 * Real.pi ^ 2 * C_m * ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r, _ =
            C_m * ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r, 8 * Real.pi ^ 2 * _ by
          rw [← Finset.mul_sum]; ring]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ ?_) (by positivity)
        have hi1 : 0 ≤ ∫ t in P..(2 * P),
            prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
        have hi2 : 0 ≤ h ^ 2 * β ^ 2 * ∫ t in P..(2 * P),
            prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2 :=
          mul_nonneg (by positivity)
            (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
        nlinarith

private lemma sum_residue_mul_prefixMaximal_eq (U : ℕ) {r : ℕ} (hr : 1 ≤ r) {a : ℤ}
    (hcop : IsCoprime a (r : ℤ)) (c : ℕ → ℂ) (θ : ℝ) :
    (∑ b ∈ Finset.range r, prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + θ) ^ 2 =
        ∑ k ∈ Finset.range r, prefixMaximal U c (θ + (k : ℝ) / (r : ℝ)) ^ 2) ∧
      (∑ b ∈ reducedResidues r, prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + θ) ^ 2 =
        ∑ k ∈ reducedResidues r, prefixMaximal U c (θ + (k : ℝ) / (r : ℝ)) ^ 2) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrZ_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  let ψ : ℕ → ℕ := fun b ↦ Int.toNat ((a * (b : ℤ)) % (r : ℤ))
  have hψ_lt : ∀ b : ℕ, ψ b < r := fun b ↦ by
    dsimp [ψ]
    have := Int.emod_nonneg (a * (b : ℤ)) hrZ_pos.ne'
    have := Int.emod_lt_of_pos (a * (b : ℤ)) hrZ_pos
    omega
  have hψ_inj : Set.InjOn ψ ↑(Finset.range r) := fun b₁ hb₁ b₂ hb₂ hEq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hb₁ hb₂
    dsimp [ψ] at hEq
    have := Int.emod_nonneg (a * (b₁ : ℤ)) hrZ_pos.ne'
    have := Int.emod_nonneg (a * (b₂ : ℤ)) hrZ_pos.ne'
    have hmod : (a * (b₁ : ℤ)) % (r : ℤ) = (a * (b₂ : ℤ)) % (r : ℤ) := by omega
    obtain ⟨q, hq⟩ := hcop.symm.dvd_of_dvd_mul_left
      (show (r : ℤ) ∣ a * ((b₁ : ℤ) - (b₂ : ℤ)) by rw [mul_sub]; exact Int.ModEq.dvd hmod.symm)
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  have hψ_val : ∀ b : ℕ, prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + θ) =
      prefixMaximal U c (θ + (ψ b : ℝ) / (r : ℝ)) := fun b ↦ by
    set q : ℤ := (a * (b : ℤ)) / (r : ℤ)
    have hdivR : (ψ b : ℝ) + (r : ℝ) * (q : ℝ) = (a : ℝ) * (b : ℝ) := by
      exact_mod_cast (show (ψ b : ℤ) + (r : ℤ) * q = a * (b : ℤ) by
        dsimp only [ψ]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hrZ_pos.ne')]
        linarith [Int.emod_add_mul_ediv (a * (b : ℤ)) (r : ℤ)])
    rw [show (a : ℝ) * (b : ℝ) / (r : ℝ) + θ =
        (θ + (ψ b : ℝ) / (r : ℝ)) + (q : ℝ) by rw [← hdivR]; field_simp [hr_pos.ne']; ring,
      prefixMaximal_add_intCast]
  have himg_range : (Finset.range r).image ψ = Finset.range r :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun b _ ↦ Finset.mem_range.mpr (hψ_lt b))
      (by rw [Finset.card_image_of_injOn hψ_inj])
  have hψ_red : ∀ b ∈ reducedResidues r, ψ b ∈ reducedResidues r := fun b hb ↦ by
    rw [mem_reducedResidues_iff]
    refine ⟨hψ_lt b, Nat.isCoprime_iff_coprime.mp ?_⟩
    have hcop_b : IsCoprime (b : ℤ) (r : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (mem_reducedResidues_iff.mp hb).2
    obtain ⟨u, v, huv⟩ := hcop.mul_left hcop_b
    refine ⟨u, v + u * ((a * (b : ℤ)) / (r : ℤ)), ?_⟩
    have hqr : (ψ b : ℤ) + (r : ℤ) * ((a * (b : ℤ)) / (r : ℤ)) = a * (b : ℤ) := by
      dsimp only [ψ]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hrZ_pos.ne')]
      exact Int.emod_add_mul_ediv (a * (b : ℤ)) (r : ℤ)
    calc u * (ψ b : ℤ) + (v + u * ((a * (b : ℤ)) / (r : ℤ))) * (r : ℤ)
        = u * ((ψ b : ℤ) + (r : ℤ) * ((a * (b : ℤ)) / (r : ℤ))) + v * (r : ℤ) := by ring
      _ = u * (a * (b : ℤ)) + v * (r : ℤ) := by rw [hqr]
      _ = 1 := huv
  have himg_red : (reducedResidues r).image ψ = reducedResidues r := by
    have hsub_range : (reducedResidues r : Set ℕ) ⊆ ↑(Finset.range r) := by
      intro b hb; rw [Finset.mem_coe, mem_reducedResidues_iff] at hb
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hb.1)
    exact Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hψ_red)
      (by rw [Finset.card_image_of_injOn (hψ_inj.mono hsub_range)])
  constructor
  · conv_rhs => rw [← himg_range, Finset.sum_image hψ_inj]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hψ_val b]
  · have hsub_range : (reducedResidues r : Set ℕ) ⊆ ↑(Finset.range r) := by
      intro b hb; rw [Finset.mem_coe, mem_reducedResidues_iff] at hb
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hb.1)
    conv_rhs => rw [← himg_red, Finset.sum_image (hψ_inj.mono hsub_range)]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hψ_val b]

private lemma sum_intervalIntegral_eq {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∑ i ∈ s, ∫ t in a..b, f i t) = ∫ t in a..b, ∑ i ∈ s, f i t := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (integral_finsetSum s fun i hi ↦ (hf i hi).integrableOn_Ioc).symm

/-- **Effective maximal prime-block bound (general case)**: there exists an absolute constant
$C > 0$ such that for $P < N$, $r \ge 1$, $\gcd(a, r) = 1$, $B = \max(1, N |\beta|)$, and
$P \ge 16 (r B)^2$, every coefficient vector $c : \mathbb{N} \to \mathbb{C}$ satisfies
$$Q_P^*(c) \le C \frac{r P + N / B}{\varphi(r)} E(c)$$
at $\alpha = a / r + \beta$ and $U = \lfloor N / P \rfloor_+$. -/
theorem exists_effective_maximal_prime_le :
    ∃ C > 0, ∀ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄ (c : ℕ → ℂ),
      P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P →
      primeBlockMaximalSum ⌊N / P⌋₊ c ((a : ℝ) / (r : ℝ) + β) P ≤
        C * (((r : ℝ) * P + N / max 1 (N * |β|)) / (r.totient : ℝ)) *
          coeffEnergy ⌊N / P⌋₊ c := by
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := exists_positive_sieve_transfer_le
  obtain ⟨C_cov, hCcov_pos, hCcov⟩ := exists_covering_integral_le
  obtain ⟨C_all, hCall_pos, hCall⟩ := exists_maximal_sampling_all_residues_le
  refine ⟨2 * C_tr * max C_cov C_all, by positivity,
    fun {N P a r β} c hPN hr hcop hP ↦ ?_⟩
  obtain ⟨hP_pos, hU1, hPU, _, _, hβhU, _, _, _⟩ :=
    interval_params_of_sixteen_mul_sq_le hPN hr hP
  set B : ℝ := max 1 (N * |β|)
  set h : ℝ := P / (⌈B⌉₊ : ℝ)
  set U : ℕ := ⌊N / P⌋₊
  let d : ℕ → ℂ := fun n ↦ (n : ℂ) * c n
  have hN_pos : 0 < N := hP_pos.trans hPN
  have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have hEd : h ^ 2 * β ^ 2 * coeffEnergy U d ≤ coeffEnergy U c := by
    calc h ^ 2 * β ^ 2 * coeffEnergy U d
        ≤ h ^ 2 * β ^ 2 * ((U : ℝ) ^ 2 * coeffEnergy U c) :=
          mul_le_mul_of_nonneg_left (coeffEnergy_mul_natCast_le U c) (by positivity)
      _ = (|β| * h * (U : ℝ)) ^ 2 * coeffEnergy U c := by rw [← sq_abs β]; ring
      _ ≤ 1 ^ 2 * coeffEnergy U c :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hβhU 2) (coeffEnergy_nonneg U c)
      _ = coeffEnergy U c := by ring
  have hsub_range : reducedResidues r ⊆ Finset.range r :=
    fun b hb ↦ Finset.mem_range.mpr (mem_reducedResidues_iff.mp hb).1
  have htr : primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P ≤
      C_tr * ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
        ((∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
          h ^ 2 * β ^ 2 *
            (∫ t in P..(2 * P), prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) :=
    hCtr (a := a) c hPN hr hP
  have hsum_enlarge : ∑ b ∈ reducedResidues r,
        ((∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
          h ^ 2 * β ^ 2 *
            (∫ t in P..(2 * P), prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) ≤
      (∑ b ∈ Finset.range r,
          ∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
        h ^ 2 * β ^ 2 * ∑ b ∈ Finset.range r,
          ∫ t in P..(2 * P), prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun b _ _ ↦ add_nonneg
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _))
  rcases lt_or_ge 1 B with hB_gt1 | hB_le1
  · have hNβ_gt1 : 1 < N * |β| := by
      by_contra! hle
      have : B = 1 := max_eq_left hle
      linarith
    have hB_eq : B = N * |β| := max_eq_right hNβ_gt1.le
    have hβ_pos : 0 < |β| := pos_of_mul_pos_right (zero_lt_one.trans hNβ_gt1) hN_pos.le
    have hβ_ne : β ≠ 0 := abs_pos.mp hβ_pos
    have hinvβ : |β|⁻¹ = N / B := by
      rw [hB_eq]; field_simp [hN_pos.ne', hβ_pos.ne']
    have hcov_c := hCcov hU1 hr hP_pos hcop hβ_ne c
    have hcov_d := hCcov hU1 hr hP_pos hcop hβ_ne d
    rw [hinvβ] at hcov_c hcov_d
    have hcomb : (∑ b ∈ Finset.range r,
          ∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
        h ^ 2 * β ^ 2 * ∑ b ∈ Finset.range r,
          ∫ t in P..(2 * P), prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2 ≤
        2 * max C_cov C_all * ((r : ℝ) * P + N / B) * coeffEnergy U c := by
      have h2 := mul_le_mul_of_nonneg_left hcov_d (by positivity : 0 ≤ h ^ 2 * β ^ 2)
      calc _ ≤ C_cov * ((r : ℝ) * P + N / B) * coeffEnergy U c +
              C_cov * ((r : ℝ) * P + N / B) * (h ^ 2 * β ^ 2 * coeffEnergy U d) := by linarith
        _ ≤ C_cov * ((r : ℝ) * P + N / B) * (2 * coeffEnergy U c) := by
            have : 0 ≤ C_cov * ((r : ℝ) * P + N / B) := by positivity
            nlinarith
        _ ≤ max C_cov C_all * ((r : ℝ) * P + N / B) * (2 * coeffEnergy U c) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              (mul_nonneg zero_le_two (coeffEnergy_nonneg U c))
        _ = 2 * max C_cov C_all * ((r : ℝ) * P + N / B) * coeffEnergy U c := by ring
    calc primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P
        ≤ C_tr * ((r.totient : ℝ)⁻¹) *
            (2 * max C_cov C_all * ((r : ℝ) * P + N / B) * coeffEnergy U c) :=
          htr.trans (mul_le_mul_of_nonneg_left (hsum_enlarge.trans hcomb) (by positivity))
      _ = 2 * C_tr * max C_cov C_all * (((r : ℝ) * P + N / B) / (r.totient : ℝ)) *
            coeffEnergy U c := by ring
  · have hB_eq1 : B = 1 := le_antisymm hB_le1 (le_max_left _ _)
    have hall_int : ∀ c' : ℕ → ℂ,
        (∑ b ∈ Finset.range r,
          ∫ t in P..(2 * P), prefixMaximal U c' ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) ≤
          C_all * ((r : ℝ) * P + N / B) * coeffEnergy U c' := fun c' ↦ by
      have hcont_b : ∀ b ∈ Finset.range r, Continuous (fun t : ℝ ↦
          prefixMaximal U c' ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) := fun b _ ↦
        (((continuous_prefixMaximal U c').comp
          (continuous_const.add (continuous_const.mul continuous_id))).pow 2)
      have hcont_sum : Continuous (fun t : ℝ ↦ ∑ b ∈ Finset.range r,
          prefixMaximal U c' ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) := by fun_prop
      rw [sum_intervalIntegral_eq (Finset.range r)
        (f := fun b t ↦ prefixMaximal U c' ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)
        (by linarith) hcont_b]
      have hpt : ∀ t ∈ Set.Icc P (2 * P),
          (∑ b ∈ Finset.range r, prefixMaximal U c' ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) ≤
            C_all * ((U : ℝ) + (r : ℝ)) * coeffEnergy U c' := fun t _ ↦ by
        rw [(sum_residue_mul_prefixMaximal_eq U hr hcop c' (β * t)).1]
        exact hCall hU1 hr c' (β * t)
      have hint := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        (hcont_sum.intervalIntegrable _ _) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * P - P = P by ring] at hint
      have hUP_le : P * ((U : ℝ) + (r : ℝ)) ≤ (r : ℝ) * P + N / B := by
        rw [hB_eq1, div_one]; linarith
      calc _ ≤ P * (C_all * ((U : ℝ) + (r : ℝ)) * coeffEnergy U c') := hint
        _ = C_all * (P * ((U : ℝ) + (r : ℝ))) * coeffEnergy U c' := by ring
        _ ≤ C_all * ((r : ℝ) * P + N / B) * coeffEnergy U c' :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hUP_le hCall_pos.le) (coeffEnergy_nonneg U c')
    have hcomb : (∑ b ∈ Finset.range r,
          ∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
        h ^ 2 * β ^ 2 * ∑ b ∈ Finset.range r,
          ∫ t in P..(2 * P), prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2 ≤
        2 * max C_cov C_all * ((r : ℝ) * P + N / B) * coeffEnergy U c := by
      have hc1 := hall_int c
      have hd1 := mul_le_mul_of_nonneg_left (hall_int d) (by positivity : 0 ≤ h ^ 2 * β ^ 2)
      calc _ ≤ C_all * ((r : ℝ) * P + N / B) * coeffEnergy U c +
              C_all * ((r : ℝ) * P + N / B) * (h ^ 2 * β ^ 2 * coeffEnergy U d) := by linarith
        _ ≤ C_all * ((r : ℝ) * P + N / B) * (2 * coeffEnergy U c) := by
            have : 0 ≤ C_all * ((r : ℝ) * P + N / B) := by positivity
            nlinarith
        _ ≤ max C_cov C_all * ((r : ℝ) * P + N / B) * (2 * coeffEnergy U c) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
              (mul_nonneg zero_le_two (coeffEnergy_nonneg U c))
        _ = 2 * max C_cov C_all * ((r : ℝ) * P + N / B) * coeffEnergy U c := by ring
    calc primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P
        ≤ C_tr * ((r.totient : ℝ)⁻¹) *
            (2 * max C_cov C_all * ((r : ℝ) * P + N / B) * coeffEnergy U c) :=
          htr.trans (mul_le_mul_of_nonneg_left (hsum_enlarge.trans hcomb) (by positivity))
      _ = 2 * C_tr * max C_cov C_all * (((r : ℝ) * P + N / B) / (r.totient : ℝ)) *
            coeffEnergy U c := by ring

/-- **Effective maximal prime-block bound (short-prefix regime $U \le r$)**: there exists an
absolute constant $C > 0$ such that for $P < N$, $1 \le U = \lfloor N / P \rfloor_+ \le r$,
$\gcd(a, r) = 1$, and $P \ge 16 (r \max(1, N |\beta|))^2$, every coefficient vector
$c : \mathbb{N} \to \mathbb{C}$ satisfies
$$Q_P^*(c) \le C P \log\log(3 U) E(c).$$ -/
theorem exists_effective_maximal_prime_short_le :
    ∃ C > 0, ∀ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄ (c : ℕ → ℂ),
      P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P → ⌊N / P⌋₊ ≤ r →
      primeBlockMaximalSum ⌊N / P⌋₊ c ((a : ℝ) / (r : ℝ) + β) P ≤
        C * P * Real.log (Real.log (3 * (⌊N / P⌋₊ : ℝ))) * coeffEnergy ⌊N / P⌋₊ c := by
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := exists_positive_sieve_transfer_le
  obtain ⟨C_red, hCred_pos, hCred⟩ := exists_maximal_sampling_reduced_residues_le
  refine ⟨2 * C_tr * C_red, by positivity, fun {N P a r β} c hPN hr hcop hP hUr ↦ ?_⟩
  obtain ⟨hP_pos, hU1, _, _, _, hβhU, _, _, _⟩ :=
    interval_params_of_sixteen_mul_sq_le hPN hr hP
  set h : ℝ := P / (⌈max 1 (N * |β|)⌉₊ : ℝ); set U : ℕ := ⌊N / P⌋₊
  let d : ℕ → ℂ := fun n ↦ (n : ℂ) * c n
  have hU1R : (1 : ℝ) ≤ U := by exact_mod_cast hU1
  have hll_pos : 0 < Real.log (Real.log (3 * (U : ℝ))) := log_log_three_mul_pos hU1R
  have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have hEd : h ^ 2 * β ^ 2 * coeffEnergy U d ≤ coeffEnergy U c := by
    calc h ^ 2 * β ^ 2 * coeffEnergy U d
        ≤ h ^ 2 * β ^ 2 * ((U : ℝ) ^ 2 * coeffEnergy U c) :=
          mul_le_mul_of_nonneg_left (coeffEnergy_mul_natCast_le U c) (by positivity)
      _ = (|β| * h * (U : ℝ)) ^ 2 * coeffEnergy U c := by rw [← sq_abs β]; ring
      _ ≤ 1 ^ 2 * coeffEnergy U c :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hβhU 2) (coeffEnergy_nonneg U c)
      _ = coeffEnergy U c := by ring
  have hred_int : ∀ c' : ℕ → ℂ,
      ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
        (∫ t in P..(2 * P), prefixMaximal U c' ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) ≤
        C_red * P * Real.log (Real.log (3 * (U : ℝ))) * coeffEnergy U c' := fun c' ↦ by
    have hcont_b : ∀ b ∈ reducedResidues r, Continuous (fun t : ℝ ↦
        prefixMaximal U c' ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) := fun b _ ↦
      (((continuous_prefixMaximal U c').comp
        (continuous_const.add (continuous_const.mul continuous_id))).pow 2)
    have hcont_sum : Continuous (fun t : ℝ ↦ ∑ b ∈ reducedResidues r,
        prefixMaximal U c' ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) := by fun_prop
    rw [sum_intervalIntegral_eq (reducedResidues r)
      (f := fun b t ↦ prefixMaximal U c' ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)
      (by linarith) hcont_b, ← intervalIntegral.integral_const_mul]
    have hpt : ∀ t ∈ Set.Icc P (2 * P),
        ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
          prefixMaximal U c' ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2 ≤
          C_red * Real.log (Real.log (3 * (U : ℝ))) * coeffEnergy U c' := fun t _ ↦ by
      rw [(sum_residue_mul_prefixMaximal_eq U hr hcop c' (β * t)).2]
      exact hCred hU1 hUr c' (β * t)
    have hint := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
      ((continuous_const.mul hcont_sum).intervalIntegrable _ _) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * P - P = P by ring] at hint
    exact hint.trans_eq (by ring)
  have htr : primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P ≤
      C_tr * ((r.totient : ℝ)⁻¹ * ∑ b ∈ reducedResidues r,
        ((∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
          h ^ 2 * β ^ 2 *
            (∫ t in P..(2 * P),
              prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2))) := by
    simpa only [mul_assoc] using hCtr (a := a) c hPN hr hP
  have hsplit : ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
        ((∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
          h ^ 2 * β ^ 2 *
            (∫ t in P..(2 * P), prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) =
      ((r.totient : ℝ)⁻¹ * ∑ b ∈ reducedResidues r,
          ∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
        h ^ 2 * β ^ 2 * ((r.totient : ℝ)⁻¹ * ∑ b ∈ reducedResidues r,
          ∫ t in P..(2 * P), prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hc1 := hred_int c
  have hd1 := mul_le_mul_of_nonneg_left (hred_int d) (by positivity : 0 ≤ h ^ 2 * β ^ 2)
  have hcomb : ((r.totient : ℝ)⁻¹) * ∑ b ∈ reducedResidues r,
        ((∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
          h ^ 2 * β ^ 2 *
            (∫ t in P..(2 * P), prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) ≤
      2 * C_red * P * Real.log (Real.log (3 * (U : ℝ))) * coeffEnergy U c := by
    rw [hsplit]
    have : 0 ≤ C_red * P * Real.log (Real.log (3 * (U : ℝ))) := by positivity
    nlinarith
  calc primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P
      ≤ C_tr * (2 * C_red * P * Real.log (Real.log (3 * (U : ℝ))) * coeffEnergy U c) :=
        htr.trans (mul_le_mul_of_nonneg_left hcomb hCtr_pos.le)
    _ = 2 * C_tr * C_red * P * Real.log (Real.log (3 * (U : ℝ))) * coeffEnergy U c := by ring

/-! ### Arbitrary-prefix and dyadic prime-block estimates -/

private lemma norm_arbitraryPrefixBlockSum_sq_le {U : ℕ} (a_coeff c : ℕ → ℂ) (K : ℕ → ℕ)
    (α P : ℝ) (hK : ∀ p ∈ primeBlock P, K p ≤ U) :
    ‖arbitraryPrefixBlockSum a_coeff c K α P‖ ^ 2 ≤
      (∑ p ∈ primeBlock P, ‖a_coeff p‖ ^ 2 * Real.log (p : ℝ)) *
        primeBlockMaximalSum U c α P := by
  rw [arbitraryPrefixBlockSum_def, primeBlockMaximalSum_def]
  have htri : ‖∑ p ∈ primeBlock P, a_coeff p * (Real.log (p : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc 1 (K p), c n * stdExp (α * (p : ℝ) * (n : ℝ))‖ ≤
      ∑ p ∈ primeBlock P, (‖a_coeff p‖ * Real.sqrt (Real.log (p : ℝ))) *
        (prefixMaximal U c (α * (p : ℝ)) * Real.sqrt (Real.log (p : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (mem_primeBlock_iff.mp hp).1.one_le)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    have hpref : ‖∑ n ∈ Finset.Icc 1 (K p), c n * stdExp (α * (p : ℝ) * (n : ℝ))‖ ≤
        prefixMaximal U c (α * (p : ℝ)) := by
      have heq : (∑ n ∈ Finset.Icc 1 (K p), c n * stdExp (α * (p : ℝ) * (n : ℝ))) =
          ∑ n ∈ Finset.Icc 1 (K p), c n * stdExp ((n : ℝ) * (α * (p : ℝ))) :=
        Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring
      rw [heq]
      exact norm_sum_le_prefixMaximal (hK p hp) c (α * (p : ℝ))
    calc ‖a_coeff p‖ * Real.log (p : ℝ) *
          ‖∑ n ∈ Finset.Icc 1 (K p), c n * stdExp (α * (p : ℝ) * (n : ℝ))‖
        ≤ ‖a_coeff p‖ * Real.log (p : ℝ) * prefixMaximal U c (α * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hpref (by positivity)
      _ = (‖a_coeff p‖ * Real.sqrt (Real.log (p : ℝ))) *
            (prefixMaximal U c (α * (p : ℝ)) * Real.sqrt (Real.log (p : ℝ))) := by
          have hsq := Real.mul_self_sqrt hlog_nn
          linear_combination ‖a_coeff p‖ * prefixMaximal U c (α * (p : ℝ)) * hsq.symm
  calc ‖∑ p ∈ primeBlock P, _‖ ^ 2
      ≤ (∑ p ∈ primeBlock P, (‖a_coeff p‖ * Real.sqrt (Real.log (p : ℝ))) *
          (prefixMaximal U c (α * (p : ℝ)) * Real.sqrt (Real.log (p : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ p ∈ primeBlock P, (‖a_coeff p‖ * Real.sqrt (Real.log (p : ℝ))) ^ 2) *
          ∑ p ∈ primeBlock P,
            (prefixMaximal U c (α * (p : ℝ)) * Real.sqrt (Real.log (p : ℝ))) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ p ∈ primeBlock P, ‖a_coeff p‖ ^ 2 * Real.log (p : ℝ)) *
          ∑ p ∈ primeBlock P, prefixMaximal U c (α * (p : ℝ)) ^ 2 * Real.log (p : ℝ) := by
        congr 1 <;> refine Finset.sum_congr rfl fun p hp ↦ ?_ <;>
          rw [mul_pow, Real.sq_sqrt (Real.log_nonneg
            (by exact_mod_cast (mem_primeBlock_iff.mp hp).1.one_le))]

/-- **Arbitrary-prefix bilinear prime-block bound (general case)**: there exists an absolute
constant $C > 0$ such that for $P < N$, $r \ge 1$, $\gcd(a, r) = 1$, $B = \max(1, N |\beta|)$,
$P \ge 16 (r B)^2$, and arbitrary prefix lengths $0 \le K(p) \le \lfloor N / P \rfloor_+$,
$$|\mathcal{T}_{a, c, K}(P)| \le C A_1 A_2
  \left(\frac{N}{\sqrt{\varphi(r) B}} + \sqrt{\frac{r N P}{\varphi(r)}}\right).$$ -/
theorem exists_arbitrary_prefix_block_le :
    ∃ C > 0, ∀ ⦃N P A₁ A₂ : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄
      (a_coeff c : ℕ → ℂ) (K : ℕ → ℕ),
      P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P →
      0 ≤ A₁ → 0 ≤ A₂ →
      (∑ p ∈ primeBlock P, ‖a_coeff p‖ ^ 2 * Real.log (p : ℝ)) ≤ A₁ ^ 2 * P →
      coeffEnergy ⌊N / P⌋₊ c ≤ A₂ ^ 2 * (⌊N / P⌋₊ : ℝ) →
      (∀ p ∈ primeBlock P, K p ≤ ⌊N / P⌋₊) →
      ‖arbitraryPrefixBlockSum a_coeff c K ((a : ℝ) / (r : ℝ) + β) P‖ ≤
        C * A₁ * A₂ *
          (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|)) +
            Real.sqrt ((r : ℝ) * N * P / (r.totient : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_effective_maximal_prime_le
  refine ⟨Real.sqrt C₁, Real.sqrt_pos.mpr hC₁_pos,
    fun {N P A₁ A₂ a r β} a_coeff c K hPN hr hcop hP hA₁ hA₂ ha_bd hc_bd hK ↦ ?_⟩
  obtain ⟨hP_pos, _, hPU, _, _, _, _, _, _⟩ := interval_params_of_sixteen_mul_sq_le hPN hr hP
  set B : ℝ := max 1 (N * |β|); set U : ℕ := ⌊N / P⌋₊
  have hN_pos : 0 < N := hP_pos.trans hPN
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have hcs := norm_arbitraryPrefixBlockSum_sq_le a_coeff c K ((a : ℝ) / (r : ℝ) + β) P hK
  have hQ := hC₁ (a := a) (β := β) c hPN hr hcop hP
  set X : ℝ := N / Real.sqrt ((r.totient : ℝ) * B)
  set Y : ℝ := Real.sqrt ((r : ℝ) * N * P / (r.totient : ℝ))
  have hX_nn : 0 ≤ X := by dsimp [X]; positivity
  have hY_nn : 0 ≤ Y := by dsimp [Y]; positivity
  have hXY_sq : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by nlinarith
  have hX_sq : X ^ 2 = N ^ 2 / ((r.totient : ℝ) * B) := by
    dsimp [X]; rw [div_pow, Real.sq_sqrt (by positivity)]
  have hY_sq : Y ^ 2 = (r : ℝ) * N * P / (r.totient : ℝ) := by
    dsimp [Y]; rw [Real.sq_sqrt (by positivity)]
  have hsq_le : ‖arbitraryPrefixBlockSum a_coeff c K ((a : ℝ) / (r : ℝ) + β) P‖ ^ 2 ≤
      (Real.sqrt C₁ * A₁ * A₂ * (X + Y)) ^ 2 := by
    calc ‖arbitraryPrefixBlockSum a_coeff c K ((a : ℝ) / (r : ℝ) + β) P‖ ^ 2
        ≤ (A₁ ^ 2 * P) *
            (C₁ * (((r : ℝ) * P + N / B) / (r.totient : ℝ)) * (A₂ ^ 2 * (U : ℝ))) :=
          hcs.trans (mul_le_mul ha_bd
            (hQ.trans (mul_le_mul_of_nonneg_left hc_bd (by positivity)))
            (primeBlockMaximalSum_nonneg U c _ P) (by positivity))
      _ = C₁ * A₁ ^ 2 * A₂ ^ 2 *
            ((((r : ℝ) * P + N / B) * (P * (U : ℝ))) / (r.totient : ℝ)) := by ring
      _ ≤ C₁ * A₁ ^ 2 * A₂ ^ 2 * ((((r : ℝ) * P + N / B) * N) / (r.totient : ℝ)) := by gcongr
      _ = C₁ * A₁ ^ 2 * A₂ ^ 2 * (X ^ 2 + Y ^ 2) := by
          rw [hX_sq, hY_sq]; congr 1; field_simp [htot_pos.ne', hB_pos.ne']; ring
      _ ≤ C₁ * A₁ ^ 2 * A₂ ^ 2 * (X + Y) ^ 2 :=
          mul_le_mul_of_nonneg_left hXY_sq (by positivity)
      _ = (Real.sqrt C₁ * A₁ * A₂ * (X + Y)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₁_pos.le]
  have hrhs_nn : 0 ≤ Real.sqrt C₁ * A₁ * A₂ * (X + Y) := by positivity
  nlinarith [norm_nonneg (arbitraryPrefixBlockSum a_coeff c K ((a : ℝ) / (r : ℝ) + β) P)]

/-- **Arbitrary-prefix bilinear prime-block bound (short-prefix regime $U \le r$)**: there exists
an absolute constant $C > 0$ such that when additionally $U = \lfloor N / P \rfloor_+ \le r$,
$$|\mathcal{T}_{a, c, K}(P)| \le C A_1 A_2 N \sqrt{\frac{\log\log(3 U)}{U}}.$$ -/
theorem exists_arbitrary_prefix_short_block_le :
    ∃ C > 0, ∀ ⦃N P A₁ A₂ : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄
      (a_coeff c : ℕ → ℂ) (K : ℕ → ℕ),
      P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P → ⌊N / P⌋₊ ≤ r →
      0 ≤ A₁ → 0 ≤ A₂ →
      (∑ p ∈ primeBlock P, ‖a_coeff p‖ ^ 2 * Real.log (p : ℝ)) ≤ A₁ ^ 2 * P →
      coeffEnergy ⌊N / P⌋₊ c ≤ A₂ ^ 2 * (⌊N / P⌋₊ : ℝ) →
      (∀ p ∈ primeBlock P, K p ≤ ⌊N / P⌋₊) →
      ‖arbitraryPrefixBlockSum a_coeff c K ((a : ℝ) / (r : ℝ) + β) P‖ ≤
        C * A₁ * A₂ * N *
          Real.sqrt (Real.log (Real.log (3 * (⌊N / P⌋₊ : ℝ))) / (⌊N / P⌋₊ : ℝ)) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_effective_maximal_prime_short_le
  refine ⟨Real.sqrt C₂, Real.sqrt_pos.mpr hC₂_pos,
    fun {N P A₁ A₂ a r β} a_coeff c K hPN hr hcop hP hUr hA₁ hA₂ ha_bd hc_bd hK ↦ ?_⟩
  obtain ⟨hP_pos, hU1, hPU, _, _, _, _, _, _⟩ := interval_params_of_sixteen_mul_sq_le hPN hr hP
  set U : ℕ := ⌊N / P⌋₊
  have hN_pos : 0 < N := hP_pos.trans hPN
  have hU_pos : (0 : ℝ) < U := Nat.cast_pos.mpr hU1
  have hU1R : (1 : ℝ) ≤ U := by exact_mod_cast hU1
  have hll_pos : 0 < Real.log (Real.log (3 * (U : ℝ))) := log_log_three_mul_pos hU1R
  have hcs := norm_arbitraryPrefixBlockSum_sq_le a_coeff c K ((a : ℝ) / (r : ℝ) + β) P hK
  have hQ := hC₂ (a := a) (β := β) c hPN hr hcop hP hUr
  set Z : ℝ := Real.sqrt (Real.log (Real.log (3 * (U : ℝ))) / (U : ℝ))
  have hZ_sq : Z ^ 2 = Real.log (Real.log (3 * (U : ℝ))) / (U : ℝ) := Real.sq_sqrt (by positivity)
  have hPU_sq : P ^ 2 * (U : ℝ) ≤ N ^ 2 / (U : ℝ) := by
    rw [le_div_iff₀ hU_pos]
    calc P ^ 2 * (U : ℝ) * (U : ℝ) = (P * (U : ℝ)) ^ 2 := by ring
      _ ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hPU 2
  have hsq_le : ‖arbitraryPrefixBlockSum a_coeff c K ((a : ℝ) / (r : ℝ) + β) P‖ ^ 2 ≤
      (Real.sqrt C₂ * A₁ * A₂ * N * Z) ^ 2 := by
    calc ‖arbitraryPrefixBlockSum a_coeff c K ((a : ℝ) / (r : ℝ) + β) P‖ ^ 2
        ≤ (A₁ ^ 2 * P) *
            (C₂ * P * Real.log (Real.log (3 * (U : ℝ))) * (A₂ ^ 2 * (U : ℝ))) :=
          hcs.trans (mul_le_mul ha_bd
            (hQ.trans (mul_le_mul_of_nonneg_left hc_bd (by positivity)))
            (primeBlockMaximalSum_nonneg U c _ P) (by positivity))
      _ = C₂ * A₁ ^ 2 * A₂ ^ 2 * (P ^ 2 * (U : ℝ)) * Real.log (Real.log (3 * (U : ℝ))) := by ring
      _ ≤ C₂ * A₁ ^ 2 * A₂ ^ 2 * (N ^ 2 / (U : ℝ)) * Real.log (Real.log (3 * (U : ℝ))) := by
          gcongr
      _ = C₂ * A₁ ^ 2 * A₂ ^ 2 * N ^ 2 * Z ^ 2 := by rw [hZ_sq]; ring
      _ = (Real.sqrt C₂ * A₁ * A₂ * N * Z) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₂_pos.le]
  have hrhs_nn : 0 ≤ Real.sqrt C₂ * A₁ * A₂ * N * Z := by dsimp [Z]; positivity
  nlinarith [norm_nonneg (arbitraryPrefixBlockSum a_coeff c K ((a : ℝ) / (r : ℝ) + β) P)]

private lemma mv_primeBlock_coeff_bounds {A : ℝ} {f : ℕ → ℂ} (hf : IsMontgomeryVaughanClass A f)
    {N P : ℝ} (hP_pos : 0 < P) (hPN : P < N) :
    (∑ p ∈ primeBlock P, ‖f p‖ ^ 2 * Real.log (p : ℝ)) ≤ (2 * A) ^ 2 * P ∧
      coeffEnergy ⌊N / P⌋₊ f ≤ A ^ 2 * (⌊N / P⌋₊ : ℝ) ∧
      (∀ p ∈ primeBlock P, ⌊N / (p : ℝ)⌋₊ ≤ ⌊N / P⌋₊) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsub : primeBlock P ⊆ (Finset.Icc 1 ⌊2 * P⌋₊).filter Nat.Prime := by
      rw [primeBlock_def]
      exact fun p hp ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    calc ∑ p ∈ primeBlock P, ‖f p‖ ^ 2 * Real.log (p : ℝ)
        ≤ ∑ p ∈ primeBlock P, A ^ 2 * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_prime := (mem_primeBlock_iff.mp hp).1
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hf.norm_prime_le hp_prime) 2)
            (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
      _ = A ^ 2 * ∑ p ∈ primeBlock P, Real.log (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ A ^ 2 * ∑ p ∈ (Finset.Icc 1 ⌊2 * P⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_) (sq_nonneg A)
          exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      _ ≤ A ^ 2 * (2 * (2 * P)) :=
          mul_le_mul_of_nonneg_left (sum_prime_log_le_two_mul (by positivity)) (sq_nonneg A)
      _ = (2 * A) ^ 2 * P := by ring
  · have hU1 : 1 ≤ ⌊N / P⌋₊ := Nat.floor_pos.mpr ((one_le_div hP_pos).mpr hPN.le)
    rw [coeffEnergy_def]
    simpa [Nat.floor_natCast] using
      hf.sum_norm_sq_le (x := (⌊N / P⌋₊ : ℝ)) (by exact_mod_cast hU1)
  · intro p hp
    have hp_gt : P < (p : ℝ) := (mem_primeBlock_iff.mp hp).2.1
    exact Nat.floor_mono (div_le_div_of_nonneg_left (hP_pos.trans hPN).le hP_pos hp_gt.le)

/-- **Dyadic prime-block bound in $\mathcal{F}_A$ (general case)**: for every $A \ge 1$, there
exists an effective constant $C > 0$ such that for every $f \in \mathcal{F}_A$, $P < N$,
$r \ge 1$, $\gcd(a, r) = 1$, $B = \max(1, N |\beta|)$, and $P \ge 16 (r B)^2$,
$$|T(P)| \le C \left(\frac{N}{\sqrt{\varphi(r) B}} + \sqrt{\frac{r N P}{\varphi(r)}}\right).$$ -/
theorem exists_dyadic_prime_block_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass A f → P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P →
      ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) P‖ ≤
        C * (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|)) +
          Real.sqrt ((r : ℝ) * N * P / (r.totient : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_arbitrary_prefix_block_le
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨2 * C₀ * A ^ 2, by positivity, fun {f N P a r β} hf hPN hr hcop hP ↦ ?_⟩
  obtain ⟨hP_pos, _, _, _, _, _, _, _, _⟩ := interval_params_of_sixteen_mul_sq_le hPN hr hP
  obtain ⟨h1, h2, h3⟩ := mv_primeBlock_coeff_bounds hf hP_pos hPN
  rw [dyadicPrimeBlockSum_eq_arbitraryPrefixBlockSum]
  exact (hC₀ f f (fun p ↦ ⌊N / (p : ℝ)⌋₊) hPN hr hcop hP (by positivity) hA_pos.le
    h1 h2 h3).trans_eq (by ring)

/-- **Dyadic prime-block bound in $\mathcal{F}_A$ (short-prefix regime $U \le r$)**: for every
$A \ge 1$, there exists an effective constant $C > 0$ such that for every $f \in \mathcal{F}_A$,
$P < N$, $1 \le U = \lfloor N / P \rfloor_+ \le r$, $\gcd(a, r) = 1$, and
$P \ge 16 (r \max(1, N |\beta|))^2$,
$$|T(P)| \le C N \sqrt{\frac{\log\log(3 U)}{U}}.$$ -/
theorem exists_dyadic_prime_short_block_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass A f → P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P → ⌊N / P⌋₊ ≤ r →
      ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) P‖ ≤
        C * N * Real.sqrt (Real.log (Real.log (3 * (⌊N / P⌋₊ : ℝ))) / (⌊N / P⌋₊ : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_arbitrary_prefix_short_block_le
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨2 * C₀ * A ^ 2, by positivity, fun {f N P a r β} hf hPN hr hcop hP hUr ↦ ?_⟩
  obtain ⟨hP_pos, _, _, _, _, _, _, _, _⟩ := interval_params_of_sixteen_mul_sq_le hPN hr hP
  obtain ⟨h1, h2, h3⟩ := mv_primeBlock_coeff_bounds hf hP_pos hPN
  rw [dyadicPrimeBlockSum_eq_arbitraryPrefixBlockSum]
  exact (hC₀ f f (fun p ↦ ⌊N / (p : ℝ)⌋₊) hPN hr hcop hP hUr (by positivity) hA_pos.le
    h1 h2 h3).trans_eq (by ring)

/-! ### Sub-Brun–Titchmarsh prime-block estimates -/

private lemma card_primeSubblock_le_one_of_lt {P h : ℝ} {j r b : ℕ}
    (hh_pos : 0 < h) (hP_pos : 0 < P) (hhr : h < (r : ℝ)) :
    (primeSubblock P h j r b).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  obtain ⟨hp₁_Icc, _, hp₁_gt, hp₁_mod⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨hp₂_Icc, _, hp₂_gt, hp₂_mod⟩ := Finset.mem_filter.mp hp₂
  have hx_nn : 0 ≤ P + (j : ℝ) * h := by positivity
  have hp₁_hi : (p₁ : ℝ) ≤ P + (j : ℝ) * h :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hp₁_Icc).2).trans (Nat.floor_le hx_nn)
  have hp₂_hi : (p₂ : ℝ) ≤ P + (j : ℝ) * h :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hp₂_Icc).2).trans (Nat.floor_le hx_nn)
  have hdiff_abs : |(p₁ : ℝ) - (p₂ : ℝ)| < (r : ℝ) := by
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨k, hk⟩ := Int.ModEq.dvd (hp₂_mod.trans hp₁_mod.symm)
  have hkR : (p₁ : ℝ) - (p₂ : ℝ) = (r : ℝ) * (k : ℝ) := by exact_mod_cast hk
  rw [hkR, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)] at hdiff_abs
  have hr_pos : 0 < (r : ℝ) := hh_pos.trans hhr
  have hk_lt1 : |(k : ℝ)| < 1 := by by_contra! hk1; nlinarith
  have hk0 : k = 0 := by
    have hk_abs : |k| < 1 := by exact_mod_cast (show (|(k : ℤ)| : ℝ) < 1 by simpa using hk_lt1)
    have := abs_lt.mp hk_abs
    omega
  rw [hk0, mul_zero] at hk
  omega

/-- **Sub-Brun–Titchmarsh maximal prime-block bound**: there exists an absolute constant $C > 0$
such that for $B = \max(1, N |\beta|) > 1$, $r \ge 1$, $\gcd(a, r) = 1$,
$r \le P < r \lceil B \rceil$, and $P < N$, every vector $c : \mathbb{N} \to \mathbb{C}$
satisfies
$$Q_P^*(c) \le C \log(2 P) \left(r B + \frac{N}{P}\right) E(c)$$
at $\alpha = a / r + \beta$ and $U = \lfloor N / P \rfloor_+$. -/
theorem exists_sub_bt_primeBlockMaximalSum_le :
    ∃ C > 0, ∀ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄ (c : ℕ → ℂ),
      P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      1 < max 1 (N * |β|) → (r : ℝ) ≤ P →
      P < (r : ℝ) * (⌈max 1 (N * |β|)⌉₊ : ℝ) →
      primeBlockMaximalSum ⌊N / P⌋₊ c ((a : ℝ) / (r : ℝ) + β) P ≤
        C * Real.log (2 * P) * ((r : ℝ) * max 1 (N * |β|) + N / P) *
          coeffEnergy ⌊N / P⌋₊ c := by
  obtain ⟨C_cov, hCcov_pos, hCcov⟩ := exists_covering_integral_le
  refine ⟨24 * Real.pi ^ 2 * C_cov, by positivity,
    fun {N P a r β} c hPN hr hcop hB1 hrP hPJ ↦ ?_⟩
  set B : ℝ := max 1 (N * |β|); set D : ℝ := (r : ℝ) * B
  set J : ℕ := ⌈B⌉₊; set h : ℝ := P / (J : ℝ); set U : ℕ := ⌊N / P⌋₊
  let d : ℕ → ℂ := fun n ↦ (n : ℂ) * c n
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hP1 : 1 ≤ P := hr1.trans hrP
  have hP_pos : 0 < P := zero_lt_one.trans_le hP1
  have hN_pos : 0 < N := hP_pos.trans hPN
  have hNβ_gt1 : 1 < N * |β| := by by_contra! hle; have : B = 1 := max_eq_left hle; linarith
  have hB_eq : B = N * |β| := max_eq_right hNβ_gt1.le
  have hB_pos : 0 < B := zero_lt_one.trans hB1
  have hβ_pos : 0 < |β| := pos_of_mul_pos_right (zero_lt_one.trans hNβ_gt1) hN_pos.le
  have hβ_ne : β ≠ 0 := abs_pos.mp hβ_pos
  have hinvβ : |β|⁻¹ = N / B := by rw [hB_eq]; field_simp [hN_pos.ne', hβ_pos.ne']
  have hJ_ge : B ≤ (J : ℝ) := Nat.le_ceil B
  have hJ_pos : 0 < (J : ℝ) := hB_pos.trans_le hJ_ge
  have hJ_le : (J : ℝ) ≤ 2 * B := by linarith [Nat.ceil_lt_add_one hB_pos.le]
  have hh_pos : 0 < h := div_pos hP_pos hJ_pos
  have hhr : h < (r : ℝ) := (div_lt_iff₀ hJ_pos).mpr hPJ
  have hU1 : 1 ≤ U := Nat.floor_pos.mpr ((one_le_div hP_pos).mpr hPN.le)
  have hU_le : (U : ℝ) ≤ N / P := Nat.floor_le (div_nonneg hN_pos.le hP_pos.le)
  have hPU : P * (U : ℝ) ≤ N := (le_div_iff₀' hP_pos).mp hU_le
  have hlog2P_pos : 0 < Real.log (2 * P) := Real.log_pos (by linarith)
  have hmass : ∀ j ∈ Finset.Icc 1 J, ∀ b ∈ reducedResidues r,
      ∑ p ∈ primeSubblock P h j r b, Real.log (p : ℝ) ≤ Real.log (2 * P) := by
    intro j hj b _
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hx_le_2P : P + (j : ℝ) * h ≤ 2 * P := by
      have hJh : (J : ℝ) * h = P := mul_div_cancel₀ P hJ_pos.ne'
      nlinarith
    have hcard : ((primeSubblock P h j r b).card : ℝ) ≤ 1 := by
      exact_mod_cast card_primeSubblock_le_one_of_lt hh_pos hP_pos hhr
    calc ∑ p ∈ primeSubblock P h j r b, Real.log (p : ℝ)
        ≤ ∑ _p ∈ primeSubblock P h j r b, Real.log (2 * P) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨hp_Icc, hp_prime, _, _⟩ := Finset.mem_filter.mp hp
          have hp_le : (p : ℝ) ≤ 2 * P :=
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp_Icc).2).trans
              (Nat.floor_le (by positivity))).trans hx_le_2P
          exact Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) hp_le
      _ = ((primeSubblock P h j r b).card : ℝ) * Real.log (2 * P) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * Real.log (2 * P) := mul_le_mul_of_nonneg_right hcard hlog2P_pos.le
      _ = Real.log (2 * P) := one_mul _
  have htr := positive_sieve_transfer_of_mass_bound (a := a) c hr hrP hmass
  have hsub_range : reducedResidues r ⊆ Finset.range r :=
    fun b hb ↦ Finset.mem_range.mpr (mem_reducedResidues_iff.mp hb).1
  have hcov_c := hCcov hU1 hr hP_pos hcop hβ_ne c
  have hcov_d := hCcov hU1 hr hP_pos hcop hβ_ne d
  rw [hinvβ] at hcov_c hcov_d
  have hEd := coeffEnergy_mul_natCast_le U c
  have hβhU : h * |β| * (U : ℝ) ≤ 1 := by
    have hmul : P * |β| * (U : ℝ) ≤ (J : ℝ) := by
      calc P * |β| * (U : ℝ) = (P * (U : ℝ)) * |β| := by ring
        _ ≤ N * |β| := mul_le_mul_of_nonneg_right hPU hβ_pos.le
        _ = B := hB_eq.symm
        _ ≤ (J : ℝ) := hJ_ge
    calc h * |β| * (U : ℝ) = (P * |β| * (U : ℝ)) / (J : ℝ) := by dsimp [h]; ring
      _ ≤ (J : ℝ) / (J : ℝ) := div_le_div_of_nonneg_right hmul hJ_pos.le
      _ = 1 := div_self hJ_pos.ne'
  have hcross : ((r : ℝ) * P + N / B) * (1 / h + h * β ^ 2 * (U : ℝ) ^ 2) ≤ 3 * (D + N / P) := by
    have ht1 : (r : ℝ) * P * (1 / h) ≤ 2 * D := by
      have heq : (r : ℝ) * P * (1 / h) = (r : ℝ) * (J : ℝ) := by
        dsimp [h]; field_simp [hP_pos.ne', hJ_pos.ne']
      rw [heq]; dsimp [D]; nlinarith
    have ht2 : (N / B) * (1 / h) ≤ 2 * (N / P) := by
      have heq : (N / B) * (1 / h) = (N / P) * ((J : ℝ) / B) := by
        dsimp [h]; field_simp [hP_pos.ne', hJ_pos.ne', hB_pos.ne']
      have hJB : (J : ℝ) / B ≤ 2 := (div_le_iff₀ hB_pos).mpr hJ_le
      rw [heq]; nlinarith [div_nonneg hN_pos.le hP_pos.le]
    have hsq_step : h * β ^ 2 * (U : ℝ) ^ 2 ≤ |β| * (U : ℝ) := by
      calc h * β ^ 2 * (U : ℝ) ^ 2 = (h * |β| * (U : ℝ)) * (|β| * (U : ℝ)) := by
            rw [← sq_abs β]; ring
        _ ≤ 1 * (|β| * (U : ℝ)) := mul_le_mul_of_nonneg_right hβhU (by positivity)
        _ = |β| * (U : ℝ) := one_mul _
    have ht3 : (r : ℝ) * P * (h * β ^ 2 * (U : ℝ) ^ 2) ≤ D := by
      calc (r : ℝ) * P * (h * β ^ 2 * (U : ℝ) ^ 2)
          ≤ (r : ℝ) * P * (|β| * (U : ℝ)) := mul_le_mul_of_nonneg_left hsq_step (by positivity)
        _ = (r : ℝ) * ((P * (U : ℝ)) * |β|) := by ring
        _ ≤ (r : ℝ) * (N * |β|) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hPU hβ_pos.le) (Nat.cast_nonneg r)
        _ = D := by dsimp [D]; rw [hB_eq]
    have ht4 : (N / B) * (h * β ^ 2 * (U : ℝ) ^ 2) ≤ N / P := by
      calc (N / B) * (h * β ^ 2 * (U : ℝ) ^ 2)
          ≤ (N / B) * (|β| * (U : ℝ)) := mul_le_mul_of_nonneg_left hsq_step (by positivity)
        _ = (U : ℝ) := by rw [hB_eq]; field_simp [hN_pos.ne', hβ_pos.ne']
        _ ≤ N / P := hU_le
    linarith
  have h2_le_8pi : (2 : ℝ) ≤ 8 * Real.pi ^ 2 := by have := Real.two_le_pi; nlinarith
  have hsum_bd : ∑ b ∈ reducedResidues r,
        ((2 / h) *
            (∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
          8 * Real.pi ^ 2 * h * β ^ 2 *
            (∫ t in P..(2 * P), prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) ≤
      24 * Real.pi ^ 2 * C_cov * (D + N / P) * coeffEnergy U c := by
    have henlarge : ∑ b ∈ reducedResidues r,
          ((2 / h) *
              (∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
            8 * Real.pi ^ 2 * h * β ^ 2 *
              (∫ t in P..(2 * P),
                prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2)) ≤
        (2 / h) * (∑ b ∈ Finset.range r,
            ∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) +
          8 * Real.pi ^ 2 * h * β ^ 2 * (∑ b ∈ Finset.range r,
            ∫ t in P..(2 * P),
              prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun b _ _ ↦ add_nonneg
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _))
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _))
    have hc_part : (2 / h) * (∑ b ∈ Finset.range r,
          ∫ t in P..(2 * P), prefixMaximal U c ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) ≤
        8 * Real.pi ^ 2 * C_cov * ((r : ℝ) * P + N / B) * (1 / h) * coeffEnergy U c := by
      calc (2 / h) * (∑ b ∈ Finset.range r, _)
          ≤ (2 / h) * (C_cov * ((r : ℝ) * P + N / B) * coeffEnergy U c) :=
            mul_le_mul_of_nonneg_left hcov_c (by positivity)
        _ = 2 * (C_cov * ((r : ℝ) * P + N / B) * (1 / h) * coeffEnergy U c) := by ring
        _ ≤ 8 * Real.pi ^ 2 * (C_cov * ((r : ℝ) * P + N / B) * (1 / h) * coeffEnergy U c) :=
            mul_le_mul_of_nonneg_right h2_le_8pi
              (mul_nonneg (by positivity) (coeffEnergy_nonneg U c))
        _ = 8 * Real.pi ^ 2 * C_cov * ((r : ℝ) * P + N / B) * (1 / h) * coeffEnergy U c := by ring
    have hd_part : 8 * Real.pi ^ 2 * h * β ^ 2 * (∑ b ∈ Finset.range r,
          ∫ t in P..(2 * P), prefixMaximal U d ((a : ℝ) * (b : ℝ) / (r : ℝ) + β * t) ^ 2) ≤
        8 * Real.pi ^ 2 * C_cov * ((r : ℝ) * P + N / B) * (h * β ^ 2 * (U : ℝ) ^ 2) *
          coeffEnergy U c := by
      calc 8 * Real.pi ^ 2 * h * β ^ 2 * (∑ b ∈ Finset.range r, _)
          ≤ 8 * Real.pi ^ 2 * h * β ^ 2 *
              (C_cov * ((r : ℝ) * P + N / B) * ((U : ℝ) ^ 2 * coeffEnergy U c)) :=
            mul_le_mul_of_nonneg_left
              (hcov_d.trans (mul_le_mul_of_nonneg_left hEd (by positivity))) (by positivity)
        _ = 8 * Real.pi ^ 2 * C_cov * ((r : ℝ) * P + N / B) * (h * β ^ 2 * (U : ℝ) ^ 2) *
              coeffEnergy U c := by ring
    calc _ ≤ 8 * Real.pi ^ 2 * C_cov *
            (((r : ℝ) * P + N / B) * (1 / h + h * β ^ 2 * (U : ℝ) ^ 2)) * coeffEnergy U c := by
          linarith [henlarge, hc_part, hd_part]
      _ ≤ 8 * Real.pi ^ 2 * C_cov * (3 * (D + N / P)) * coeffEnergy U c :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcross (by positivity)) (coeffEnergy_nonneg U c)
      _ = 24 * Real.pi ^ 2 * C_cov * (D + N / P) * coeffEnergy U c := by ring
  calc primeBlockMaximalSum U c ((a : ℝ) / (r : ℝ) + β) P
      ≤ Real.log (2 * P) * (24 * Real.pi ^ 2 * C_cov * (D + N / P) * coeffEnergy U c) :=
        htr.trans (mul_le_mul_of_nonneg_left hsum_bd hlog2P_pos.le)
    _ = 24 * Real.pi ^ 2 * C_cov * Real.log (2 * P) * (D + N / P) * coeffEnergy U c := by ring

/-- **Sub-Brun–Titchmarsh dyadic prime-block bound in $\mathcal{F}_A$**: for every $A \ge 1$,
there exists an effective constant $C > 0$ such that for every $f \in \mathcal{F}_A$,
$B = \max(1, N |\beta|) > 1$, $r \ge 1$, $\gcd(a, r) = 1$, $r \le P < r \lceil B \rceil$, and
$P < N$,
$$|T(P)| \le C \left(\sqrt{N (r B) \log(2 P)} + N \sqrt{\frac{\log(2 P)}{P}}\right).$$ -/
theorem exists_sub_bt_dyadicPrimeBlockSum_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass A f →
      P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      1 < max 1 (N * |β|) → (r : ℝ) ≤ P →
      P < (r : ℝ) * (⌈max 1 (N * |β|)⌉₊ : ℝ) →
      ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) P‖ ≤
        C * (Real.sqrt (N * ((r : ℝ) * max 1 (N * |β|)) * Real.log (2 * P)) +
          N * Real.sqrt (Real.log (2 * P) / P)) := by
  obtain ⟨C_sub, hCsub_pos, hCsub⟩ := exists_sub_bt_primeBlockMaximalSum_le
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨2 * Real.sqrt C_sub * A ^ 2, by positivity,
    fun {f N P a r β} hf hPN hr hcop hB1 hrP hPJ ↦ ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hP1 : 1 ≤ P := hr1.trans hrP
  have hP_pos : 0 < P := zero_lt_one.trans_le hP1
  have hN_pos : 0 < N := hP_pos.trans hPN
  have hlog2P_pos : 0 < Real.log (2 * P) := Real.log_pos (by linarith)
  obtain ⟨h1, h2, h3⟩ := mv_primeBlock_coeff_bounds hf hP_pos hPN
  set D : ℝ := (r : ℝ) * max 1 (N * |β|); set U : ℕ := ⌊N / P⌋₊
  have hU_le : (U : ℝ) ≤ N / P := Nat.floor_le (div_nonneg hN_pos.le hP_pos.le)
  have hE_le : coeffEnergy U f ≤ A ^ 2 * (N / P) :=
    h2.trans (mul_le_mul_of_nonneg_left hU_le (sq_nonneg A))
  rw [dyadicPrimeBlockSum_eq_arbitraryPrefixBlockSum]
  have hcs := norm_arbitraryPrefixBlockSum_sq_le f f (fun p ↦ ⌊N / (p : ℝ)⌋₊)
    ((a : ℝ) / (r : ℝ) + β) P h3
  have hQ := hCsub (a := a) f hPN hr hcop hB1 hrP hPJ
  set X : ℝ := Real.sqrt (N * D * Real.log (2 * P))
  set Y : ℝ := N * Real.sqrt (Real.log (2 * P) / P)
  have hX_nn : 0 ≤ X := by dsimp [X]; positivity
  have hY_nn : 0 ≤ Y := by dsimp [Y]; positivity
  have hXY_sq : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by nlinarith
  have hX_sq : X ^ 2 = N * D * Real.log (2 * P) := Real.sq_sqrt (by dsimp [D]; positivity)
  have hY_sq : Y ^ 2 = N ^ 2 * (Real.log (2 * P) / P) := by
    dsimp [Y]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsq_le : ‖arbitraryPrefixBlockSum f f (fun p ↦ ⌊N / (p : ℝ)⌋₊)
        ((a : ℝ) / (r : ℝ) + β) P‖ ^ 2 ≤
      (2 * Real.sqrt C_sub * A ^ 2 * (X + Y)) ^ 2 := by
    calc ‖arbitraryPrefixBlockSum f f (fun p ↦ ⌊N / (p : ℝ)⌋₊)
            ((a : ℝ) / (r : ℝ) + β) P‖ ^ 2
        ≤ ((2 * A) ^ 2 * P) *
            (C_sub * Real.log (2 * P) * (D + N / P) * (A ^ 2 * (N / P))) :=
          hcs.trans (mul_le_mul h1
            (hQ.trans (mul_le_mul_of_nonneg_left hE_le (by positivity)))
            (primeBlockMaximalSum_nonneg U f _ P) (by positivity))
      _ = 4 * C_sub * A ^ 4 * (X ^ 2 + Y ^ 2) := by
          rw [hX_sq, hY_sq]; field_simp [hP_pos.ne']; ring
      _ ≤ 4 * C_sub * A ^ 4 * (X + Y) ^ 2 :=
          mul_le_mul_of_nonneg_left hXY_sq (by positivity)
      _ = (2 * Real.sqrt C_sub * A ^ 2 * (X + Y)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCsub_pos.le]; ring
  have hrhs_nn : 0 ≤ 2 * Real.sqrt C_sub * A ^ 2 * (X + Y) := by positivity
  nlinarith [norm_nonneg
    (arbitraryPrefixBlockSum f f (fun p ↦ ⌊N / (p : ℝ)⌋₊) ((a : ℝ) / (r : ℝ) + β) P)]

end Papers.arxiv_2609_11070
