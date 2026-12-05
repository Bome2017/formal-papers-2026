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

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Papers.arxiv_2605_26482.Defs
public import Papers.arxiv_2605_26482.Finiteness
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Lattice.Nat
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.SplitsCompletely
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Exponential lower bound on connected components for Galois number fields

This module proves, under standard Lean axioms, the exponential lower bound on the number of
connected components `C_{r,K} = connectedComponentCount (r : ℂ) K 1` for a finite Galois
extension `K / ℚ` and large real `r`.

## Main declarations

* `Papers.arxiv_2605_26482.idealNormCount`: count `a_K(n)` of nonzero integral ideals of `𝓞 K`
  of absolute norm `n`.
* `Papers.arxiv_2605_26482.idealPrimeNormCount`: count `b_K(n)` of height-one prime ideals of
  `𝓞 K` of absolute norm `n`.
* `Papers.arxiv_2605_26482.divisorNormCount`: count `m_I(n)` of integral divisors of `I` of
  absolute norm `n`.
* `Papers.arxiv_2605_26482.thresholdH`: the tail-domination threshold `h_K(r)`.
* `Papers.arxiv_2605_26482.prod_idealPrimeNormCount_add_one_le_connectedComponentCount`: the
  partition lower bound `∏_{n=2}^{h_K(r)} (b_K(n) + 1) ≤ C_{r,K}`.
* `Papers.arxiv_2605_26482.divisorTupleCount`: count `d_s(n)` of `s`-tuples of positive integers
  whose product is `n`.
* `Papers.arxiv_2605_26482.idealNormCount_le_divisorTupleCount`: `a_K(n) ≤ d_{[K:ℚ]}(n)`.
* `Papers.arxiv_2605_26482.exists_divisorTupleCount_le_mul_rpow`: `d_s(n) ≤ η n^ε`.
* `Papers.arxiv_2605_26482.approxThresholdH` and
  `Papers.arxiv_2605_26482.approxThresholdH_le_thresholdH`: explicit lower bound `h_{K,ε}(r)`
  for `h_K(r)`.
* `Papers.arxiv_2605_26482.exists_lowerBound_connectedComponentCount_galois`,
  `Papers.arxiv_2605_26482.log_connectedComponentCount_gt_of_eq`, and
  `Papers.arxiv_2605_26482.log_connectedComponentCount_gt`: the asymptotic lower bound
  `\log C_{r,K} > μ_{K,ε} r^{1/(1+ε)} / \log r` for Galois extensions `K / ℚ` (with finiteness
  of `C_{r,K}` established unconditionally in `log_connectedComponentCount_gt`).
* `Papers.arxiv_2605_26482.unbounded_connectedComponentCount_of_isGalois`: `sup_{r > 1} C_{r,K}`
  is infinite for Galois extensions `K / ℚ`.

## Source correspondence

* Section 5 (`arXiv:2605.26482`, Theorem 1.6 and Section 5): all counting functions, tail
  threshold, partition bound, `d_s(n)` domination, and Chebotarev-based lower bound
  (`log_connectedComponentCount_gt`).
-/

@[expose] public section

open Filter Topology
open IsDedekindDomain (HeightOneSpectrum)
open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2605_26482

/-! ### Ideal, prime, and divisor norm counting functions -/

/-- The number `a_K(n)` of nonzero integral ideals of `𝓞 K` with absolute norm `n`. -/
noncomputable def idealNormCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  (TauCeti.normFiber K n).card

theorem idealNormCount_def (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    idealNormCount K n = (TauCeti.normFiber K n).card :=
  rfl

@[simp]
theorem idealNormCount_zero (K : Type*) [Field K] [NumberField K] :
    idealNormCount K 0 = 0 := by
  rw [idealNormCount_def, TauCeti.normFiber_zero, Finset.card_empty]

@[simp]
theorem idealNormCount_one (K : Type*) [Field K] [NumberField K] :
    idealNormCount K 1 = 1 := by
  rw [idealNormCount_def, TauCeti.normFiber_one, Finset.card_singleton]

theorem idealNormCount_eq_dedekindZetaCoeff (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : n ≠ 0) :
    idealNormCount K n = TauCeti.dedekindZetaCoeff K n := by
  rw [idealNormCount_def, TauCeti.card_normFiber_eq_dedekindZetaCoeff K hn]

theorem idealNormCount_eq_norm_normCoeff_one (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (idealNormCount K n : ℝ) =
      ‖TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n‖ := by
  rw [idealNormCount_def, TauCeti.norm_normCoeff_one]

/-- The number `b_K(n)` of height-one prime ideals of `𝓞 K` with absolute norm `n`. -/
noncomputable def idealPrimeNormCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  ((TauCeti.primesLE K n).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n)).card

theorem idealPrimeNormCount_def (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    idealPrimeNormCount K n =
      ((TauCeti.primesLE K n).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n)).card :=
  rfl

theorem idealPrimeNormCount_eq_zero_of_lt_two (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : n < 2) :
    idealPrimeNormCount K n = 0 := by
  rw [idealPrimeNormCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro 𝔭 _ hnorm
  have h2 := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  omega

theorem idealPrimeNormCount_eq_natCard (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    idealPrimeNormCount K n =
      Nat.card {𝔭 : HeightOneSpectrum (𝓞 K) // Ideal.absNorm 𝔭.asIdeal = n} := by
  rw [idealPrimeNormCount_def, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquivRight fun 𝔭 ↦ ?_
  simp only [Finset.mem_filter, TauCeti.mem_normLE]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h], h⟩⟩

theorem idealPrimeNormCount_eq_card_completelySplit (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime)
    (hsplit : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K) :
    idealPrimeNormCount K p = Module.finrank ℚ K := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  rw [idealPrimeNormCount_def, ← hsplit, ← Nat.card_coe_set_eq, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (fun 𝔭 ↦ ⟨𝔭.1.asIdeal, ?_⟩) ⟨?_, ?_⟩
  · have hmem := Finset.mem_filter.mp 𝔭.2
    have hnorm_eq : Ideal.absNorm 𝔭.1.asIdeal = p := hmem.2
    have hpQ : ((p : ℕ) : 𝓞 K) ∈ 𝔭.1.asIdeal := by
      simpa [hnorm_eq] using Ideal.absNorm_mem 𝔭.1.asIdeal
    have hle : Ideal.span {(p : ℤ)} ≤ 𝔭.1.asIdeal.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
      simpa using hpQ
    have hover : 𝔭.1.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff]
      exact (Int.ideal_span_isMaximal_of_prime p).eq_of_le
        (Ideal.comap_ne_top _ 𝔭.1.isPrime.ne_top) hle
    exact ⟨𝔭.1.isPrime, hover⟩
  · intro a b hab
    exact Subtype.ext (HeightOneSpectrum.asIdeal_injective (congrArg Subtype.val hab))
  · rintro ⟨P, hPprime, hPover⟩
    have hPne : P ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot, ← mem_nonZeroDivisors_iff_ne_zero]
      exact NumberField.mem_nonZeroDivisors_of_prime_of_liesOver hp P
    let 𝔭 : HeightOneSpectrum (𝓞 K) := ⟨P, hPprime, hPne⟩
    have hnorm : Ideal.absNorm 𝔭.asIdeal = p :=
      Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank P hsplit
    refine ⟨⟨𝔭, Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE _).mpr ?_, hnorm⟩⟩, rfl⟩
    rw [hnorm]

/-- The number `m_I(n)` of nonzero integral divisors of `I` with absolute norm `n`. -/
noncomputable def divisorNormCount (K : Type*) [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) (n : ℕ) : ℕ :=
  ((divisorIdeals K I).filter
    (fun J : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (J : Ideal (𝓞 K)) = n)).card

theorem divisorNormCount_def (K : Type*) [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) (n : ℕ) :
    divisorNormCount K I n =
      ((divisorIdeals K I).filter
        (fun J : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (J : Ideal (𝓞 K)) = n)).card :=
  rfl

@[simp]
theorem divisorNormCount_zero (K : Type*) [Field K] [NumberField K] (I : (Ideal (𝓞 K))⁰) :
    divisorNormCount K I 0 = 0 := by
  rw [divisorNormCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun J _ hnorm ↦ (Ideal.absNorm_pos_of_nonZeroDivisors J).ne' hnorm

@[simp]
theorem divisorNormCount_one (K : Type*) [Field K] [NumberField K] (I : (Ideal (𝓞 K))⁰) :
    divisorNormCount K I 1 = 1 := by
  rw [divisorNormCount_def, Finset.card_eq_one]
  refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · rw [Finset.mem_filter, mem_divisorIdeals]
    refine ⟨?_, by rw [Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top]⟩
    rw [Submonoid.coe_one]; exact one_dvd _
  · intro J hJ
    ext1; rw [Submonoid.coe_one, Ideal.one_eq_top]
    exact Ideal.absNorm_eq_one_iff.mp (Finset.mem_filter.mp hJ).2

theorem divisorNormCount_eq_zero_of_lt (K : Type*) [Field K] [NumberField K]
    {I : (Ideal (𝓞 K))⁰} {n : ℕ} (hn : Ideal.absNorm (I : Ideal (𝓞 K)) < n) :
    divisorNormCount K I n = 0 := by
  rw [divisorNormCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro J hJ hnorm
  have hle := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (mem_divisorIdeals.mp hJ)))
  omega

theorem divisorNormCount_le_idealNormCount (K : Type*) [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) (n : ℕ) :
    divisorNormCount K I n ≤ idealNormCount K n := by
  rw [divisorNormCount_def, idealNormCount_def]
  exact Finset.card_le_card fun J hJ ↦ (TauCeti.mem_normFiber K).mpr (Finset.mem_filter.mp hJ).2

theorem idealDivisorSumReal_eq_sum_divisorNormCount (r : ℝ) (K : Type*) [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) :
    idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1) I =
      ∑ n ∈ Finset.Icc 1 (Ideal.absNorm (I : Ideal (𝓞 K))),
        (divisorNormCount K I n : ℝ) * (n : ℝ) ^ (-r) := by
  rw [idealDivisorSumReal_def]
  have hchar : ∀ n : ℕ, ((1 : DirichletCharacter ℂ 1) (n : ZMod 1)).re = 1 := fun n ↦ by
    have hz : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hz, map_one, Complex.one_re]
  simp_rw [hchar, mul_one]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := divisorIdeals K I)
    (g := fun J : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (J : Ideal (𝓞 K)))
    (t := Finset.Icc 1 (Ideal.absNorm (I : Ideal (𝓞 K))))]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hconst : ∀ J ∈ (divisorIdeals K I).filter
        (fun J : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (J : Ideal (𝓞 K)) = n),
        (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-r) = (n : ℝ) ^ (-r) := by
      intro J hJ
      rw [(Finset.mem_filter.mp hJ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, divisorNormCount_def]
  · intro J hJ
    rw [mem_divisorIdeals] at hJ
    refine Finset.mem_Icc.mpr ⟨Ideal.absNorm_pos_of_nonZeroDivisors J, ?_⟩
    exact Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I)
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hJ))

theorem summable_idealNormCount_mul_rpow (K : Type*) [Field K] [NumberField K]
    {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ ↦ (idealNormCount K n : ℝ) * (n : ℝ) ^ (-r)) := by
  have hL : LSeriesSummable (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K))
      (r : ℂ) :=
    (TauCeti.LSeriesSummable_normCoeff_one_iff K).mpr (by simpa using hr)
  have hnorm : Summable (fun n : ℕ ↦
      ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) (r : ℂ) n‖) :=
    hL.norm
  refine hnorm.congr fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [idealNormCount_zero]
  · rw [ite_eq_right hn, ← idealNormCount_eq_norm_normCoeff_one, Complex.ofReal_re,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

theorem summable_idealNormCount_add_mul_rpow (K : Type*) [Field K] [NumberField K]
    {r : ℝ} (hr : 1 < r) (d : ℕ) :
    Summable (fun k : ℕ ↦
      (idealNormCount K (d + 1 + k) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-r)) :=
  (summable_idealNormCount_mul_rpow K hr).comp_injective
    (show Function.Injective (fun k : ℕ ↦ d + 1 + k) from
      fun _ _ hab ↦ by dsimp only at hab; omega)

theorem sum_Ioc_idealNormCount_mul_rpow_le_tsum (K : Type*) [Field K] [NumberField K]
    {r : ℝ} (hr : 1 < r) (d M : ℕ) :
    ∑ n ∈ Finset.Ioc d M, (idealNormCount K n : ℝ) * (n : ℝ) ^ (-r) ≤
      ∑' k : ℕ, (idealNormCount K (d + 1 + k) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-r) := by
  rcases le_or_gt M d with hMd | hdM
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact tsum_nonneg fun _ ↦ by positivity
  · have hIoc : Finset.Ioc d M = (Finset.range (M - d)).image (fun k ↦ d + 1 + k) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hn ↦ ⟨n - (d + 1), by omega, by omega⟩, fun ⟨k, hk, he⟩ ↦ by omega⟩
    rw [hIoc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    exact (summable_idealNormCount_add_mul_rpow K hr d).sum_le_tsum
      (Finset.range (M - d)) (fun k _ ↦ by positivity)

/-! ### Tail-domination threshold -/

private theorem exists_tail_ge_rpow (K : Type*) [Field K] [NumberField K] {r : ℝ} (hr : 1 < r) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      (d₀ : ℝ) ^ (-r) ≤
        ∑' k : ℕ, (idealNormCount K (d₀ + 1 + k) : ℝ) * ((d₀ + 1 + k : ℕ) : ℝ) ^ (-r) := by
  obtain ⟨b⟩ := TauCeti.idealCount_linearBounds K
  let m : ℕ := ⌈b.upper / b.lower⌉₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real : b.upper < b.lower * (m : ℝ) := by
    have hm1 : b.upper / b.lower < (m : ℝ) := by
      dsimp [m]; push_cast; linarith [Nat.le_ceil (b.upper / b.lower)]
    linarith [(div_lt_iff₀ b.lower_pos).mp hm1]
  let c : ℝ := (b.lower * (m : ℝ) - b.upper) * (m : ℝ) ^ (-r)
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hm_real) (Real.rpow_pos_of_pos (mod_cast hm_pos) _)
  let d₀ : ℕ := max 2 (⌈1 / c⌉₊ + 1)
  have hd₀_two : 2 ≤ d₀ := le_max_left _ _
  have hd₀_one : 1 ≤ d₀ := by omega
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
  have hcd₀ : 1 ≤ c * (d₀ : ℝ) := by
    have hle : 1 / c ≤ (d₀ : ℝ) :=
      (show 1 / c ≤ (⌈1 / c⌉₊ + 1 : ℕ) by push_cast; linarith [Nat.le_ceil (1 / c)]).trans
        (by exact_mod_cast le_max_right 2 (⌈1 / c⌉₊ + 1))
    simpa [one_div, mul_inv_cancel₀ hc_pos.ne'] using mul_le_mul_of_nonneg_left hle hc_pos.le
  have hsum_card : ∀ N : ℕ, ∑ k ∈ Finset.Ioc 0 N, (idealNormCount K k : ℝ) =
      (Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} : ℝ) :=
    fun N ↦ by
      have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
        simpa only [Nat.succ_eq_succ] using Finset.Icc_succ_left_eq_Ioc 0 N
      rw [← hIcc, ← TauCeti.sum_norm_normCoeff_one K N]
      exact Finset.sum_congr rfl fun k _ ↦ idealNormCount_eq_norm_normCoeff_one K k
  have hmd : d₀ ≤ m * d₀ := Nat.le_mul_of_pos_left d₀ hm_pos
  have hblock_count : (b.lower * (m : ℝ) - b.upper) * (d₀ : ℝ) ≤
      ∑ k ∈ Finset.Ioc d₀ (m * d₀), (idealNormCount K k : ℝ) := by
    have hsplit := Finset.sum_Ioc_consecutive (fun k ↦ (idealNormCount K k : ℝ))
      (Nat.zero_le d₀) hmd
    have hlow : b.lower * ((m * d₀ : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Ioc 0 (m * d₀), (idealNormCount K k : ℝ) :=
      hsum_card (m * d₀) ▸ b.le_card _ (by exact_mod_cast Nat.lt_of_lt_of_le hd₀_one hmd)
    have hup : ∑ k ∈ Finset.Ioc 0 d₀, (idealNormCount K k : ℝ) ≤ b.upper * (d₀ : ℝ) :=
      hsum_card d₀ ▸ b.card_le _ (by exact_mod_cast hd₀_one)
    rw [show ((m * d₀ : ℕ) : ℝ) = (m : ℝ) * (d₀ : ℝ) by push_cast; ring] at hlow
    linarith
  have hmd_pos : (0 : ℝ) < ((m * d₀ : ℕ) : ℝ) := mod_cast Nat.mul_pos hm_pos (by omega : 0 < d₀)
  have hblock_rpow : c * (d₀ : ℝ) * (d₀ : ℝ) ^ (-r) ≤
      ∑ k ∈ Finset.Ioc d₀ (m * d₀), (idealNormCount K k : ℝ) * (k : ℝ) ^ (-r) := by
    have hfactor : c * (d₀ : ℝ) * (d₀ : ℝ) ^ (-r) =
        ((b.lower * (m : ℝ) - b.upper) * (d₀ : ℝ)) * ((m * d₀ : ℕ) : ℝ) ^ (-r) := by
      rw [show ((m * d₀ : ℕ) : ℝ) ^ (-r) = (m : ℝ) ^ (-r) * (d₀ : ℝ) ^ (-r) by
        push_cast; exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg d₀)]
      dsimp [c]; ring
    rw [hfactor]
    calc ((b.lower * (m : ℝ) - b.upper) * (d₀ : ℝ)) * ((m * d₀ : ℕ) : ℝ) ^ (-r)
        ≤ (∑ k ∈ Finset.Ioc d₀ (m * d₀), (idealNormCount K k : ℝ)) *
            ((m * d₀ : ℕ) : ℝ) ^ (-r) := by gcongr
      _ = ∑ k ∈ Finset.Ioc d₀ (m * d₀),
            (idealNormCount K k : ℝ) * ((m * d₀ : ℕ) : ℝ) ^ (-r) := Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ Finset.Ioc d₀ (m * d₀), (idealNormCount K k : ℝ) * (k : ℝ) ^ (-r) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hkmem := Finset.mem_Ioc.mp hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hrpow : ((m * d₀ : ℕ) : ℝ) ^ (-r) ≤ (k : ℝ) ^ (-r) :=
              Real.rpow_le_rpow_of_nonpos hk_pos
                (show (k : ℝ) ≤ ((m * d₀ : ℕ) : ℝ) from mod_cast hkmem.2) (by linarith)
            gcongr
  refine ⟨d₀, hd₀_two, ?_⟩
  calc (d₀ : ℝ) ^ (-r) = 1 * (d₀ : ℝ) ^ (-r) := (one_mul _).symm
    _ ≤ (c * (d₀ : ℝ)) * (d₀ : ℝ) ^ (-r) := by gcongr
    _ ≤ ∑ k ∈ Finset.Ioc d₀ (m * d₀), (idealNormCount K k : ℝ) * (k : ℝ) ^ (-r) := hblock_rpow
    _ ≤ ∑' k : ℕ, (idealNormCount K (d₀ + 1 + k) : ℝ) * ((d₀ + 1 + k : ℕ) : ℝ) ^ (-r) :=
        sum_Ioc_idealNormCount_mul_rpow_le_tsum K hr d₀ (m * d₀)

private theorem one_mem_thresholdSet (K : Type*) [Field K] [NumberField K] (r : ℝ) :
    1 ∈ {h : ℕ | 1 ≤ h ∧ ∀ d : ℕ, 2 ≤ d → d ≤ h →
      ∑' k : ℕ, (idealNormCount K (d + 1 + k) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-r) <
        (d : ℝ) ^ (-r)} :=
  ⟨le_rfl, fun d hd2 hd1 ↦ by omega⟩

private theorem bddAbove_thresholdSet (K : Type*) [Field K] [NumberField K]
    {r : ℝ} (hr : 1 < r) :
    BddAbove {h : ℕ | 1 ≤ h ∧ ∀ d : ℕ, 2 ≤ d → d ≤ h →
      ∑' k : ℕ, (idealNormCount K (d + 1 + k) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-r) <
        (d : ℝ) ^ (-r)} := by
  obtain ⟨d₀, hd₀_two, hd₀_ge⟩ := exists_tail_ge_rpow K hr
  refine ⟨d₀, fun h hh ↦ ?_⟩
  by_contra! hgt
  have hlt := hh.2 d₀ hd₀_two hgt.le
  linarith

/-- The tail-domination threshold `h_K(r)`, the largest `h ≥ 1` such that `d^{-r}` strictly
dominates `∑_{n > d} a_K(n) n^{-r}` for all `2 ≤ d ≤ h`, defaulting to `1` when none exists. -/
noncomputable def thresholdH (K : Type*) [Field K] [NumberField K] (r : ℝ) : ℕ :=
  if 1 < r then
    sSup {h : ℕ | 1 ≤ h ∧ ∀ d : ℕ, 2 ≤ d → d ≤ h →
      ∑' k : ℕ, (idealNormCount K (d + 1 + k) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-r) <
        (d : ℝ) ^ (-r)}
  else 1

theorem thresholdH_def (K : Type*) [Field K] [NumberField K] (r : ℝ) :
    thresholdH K r =
      if 1 < r then
        sSup {h : ℕ | 1 ≤ h ∧ ∀ d : ℕ, 2 ≤ d → d ≤ h →
          ∑' k : ℕ, (idealNormCount K (d + 1 + k) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-r) <
            (d : ℝ) ^ (-r)}
      else 1 :=
  rfl

theorem thresholdH_ge_one (K : Type*) [Field K] [NumberField K] (r : ℝ) :
    1 ≤ thresholdH K r := by
  rw [thresholdH_def]
  split_ifs with hr
  · exact (Nat.sSup_mem ⟨1, one_mem_thresholdSet K r⟩ (bddAbove_thresholdSet K hr)).1
  · exact le_rfl

theorem thresholdH_spec {K : Type*} [Field K] [NumberField K] {r : ℝ} (hr : 1 < r)
    {d : ℕ} (hd2 : 2 ≤ d) (hdh : d ≤ thresholdH K r) :
    ∑' k : ℕ, (idealNormCount K (d + 1 + k) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-r) <
      (d : ℝ) ^ (-r) := by
  rw [thresholdH_def, ite_eq_left hr] at hdh
  exact (Nat.sSup_mem ⟨1, one_mem_thresholdSet K r⟩ (bddAbove_thresholdSet K hr)).2 d hd2 hdh

theorem le_thresholdH_of_forall {K : Type*} [Field K] [NumberField K] {r : ℝ} (hr : 1 < r)
    {h : ℕ} (hh : 1 ≤ h)
    (hspec : ∀ d : ℕ, 2 ≤ d → d ≤ h →
      ∑' k : ℕ, (idealNormCount K (d + 1 + k) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-r) <
        (d : ℝ) ^ (-r)) :
    h ≤ thresholdH K r := by
  rw [thresholdH_def, ite_eq_left hr]
  exact le_csSup (bddAbove_thresholdSet K hr) ⟨hh, hspec⟩

/-! ### Partition lower bound on connected components -/

private noncomputable def prodOfPrimeSet (K : Type*) [Field K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : (Ideal (𝓞 K))⁰ :=
  ∏ 𝔭 ∈ S, ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩

private theorem coe_prodOfPrimeSet (K : Type*) [Field K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (prodOfPrimeSet K S : Ideal (𝓞 K)) = ∏ 𝔭 ∈ S, 𝔭.asIdeal := by
  simp [prodOfPrimeSet]

private theorem dvd_prodOfPrimeSet_iff {K : Type*} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭.asIdeal ∣ (prodOfPrimeSet K S : Ideal (𝓞 K)) ↔ 𝔭 ∈ S := by
  classical
  rw [coe_prodOfPrimeSet]
  constructor
  · intro hdvd
    have hprime : Prime 𝔭.asIdeal := Ideal.prime_of_isPrime 𝔭.ne_bot 𝔭.isPrime
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty] at hdvd
      exact absurd (Ideal.isUnit_iff.mp (isUnit_of_dvd_one hdvd)) 𝔭.isPrime.ne_top
    | insert 𝔮 S h𝔮 ih =>
      rw [Finset.prod_insert h𝔮] at hdvd
      rcases hprime.dvd_mul.mp hdvd with h𝔭𝔮 | h𝔭S
      · have hle : 𝔮.asIdeal ≤ 𝔭.asIdeal := Ideal.dvd_iff_le.mp h𝔭𝔮
        have heq := (𝔮.isPrime.isMaximal 𝔮.ne_bot).eq_of_le 𝔭.isPrime.ne_top hle
        exact Finset.mem_insert.mpr (Or.inl (HeightOneSpectrum.ext heq.symm))
      · exact Finset.mem_insert_of_mem (ih h𝔭S)
  · intro h𝔭S
    exact Finset.dvd_prod_of_mem (fun 𝔮 : HeightOneSpectrum (𝓞 K) ↦ 𝔮.asIdeal) h𝔭S

private theorem divisorIdeals_filter_prime_eq {K : Type*} [Field K] [NumberField K]
    [DecidablePred (fun J : (Ideal (𝓞 K))⁰ ↦ Prime (J : Ideal (𝓞 K)))]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n₀ : ℕ) :
    ((divisorIdeals K (prodOfPrimeSet K S)).filter (fun J : (Ideal (𝓞 K))⁰ ↦
      Ideal.absNorm (J : Ideal (𝓞 K)) = n₀ ∧ Prime (J : Ideal (𝓞 K)))).card =
      (S.filter (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm 𝔭.asIdeal = n₀)).card := by
  classical
  refine Finset.card_bij
    (fun J hJ ↦ (⟨(J : Ideal (𝓞 K)), Ideal.isPrime_of_prime (Finset.mem_filter.mp hJ).2.2,
      by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.coe_ne_zero J⟩ :
      HeightOneSpectrum (𝓞 K)))
    ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hJdiv, hJnorm, hJprime⟩ := Finset.mem_filter.mp hJ
    rw [mem_divisorIdeals] at hJdiv
    have hmem : (⟨(J : Ideal (𝓞 K)), Ideal.isPrime_of_prime hJprime,
        by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.coe_ne_zero J⟩ :
        HeightOneSpectrum (𝓞 K)) ∈ S :=
      (dvd_prodOfPrimeSet_iff (K := K)).mp hJdiv
    exact Finset.mem_filter.mpr ⟨hmem, hJnorm⟩
  · exact fun _ _ _ _ h ↦ Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)
  · intro 𝔭 h𝔭
    obtain ⟨h𝔭S, h𝔭norm⟩ := Finset.mem_filter.mp h𝔭
    let J : (Ideal (𝓞 K))⁰ := ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩
    refine ⟨J, Finset.mem_filter.mpr ⟨mem_divisorIdeals.mpr
      ((dvd_prodOfPrimeSet_iff (K := K)).mpr h𝔭S), h𝔭norm,
      Ideal.prime_of_isPrime 𝔭.ne_bot 𝔭.isPrime⟩, HeightOneSpectrum.ext rfl⟩

private theorem prodOfPrimeSet_eq_mul_split {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n₀ : ℕ) :
    prodOfPrimeSet K S =
      prodOfPrimeSet K (S.filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal < n₀)) *
        prodOfPrimeSet K (S.filter (fun 𝔭 ↦ n₀ ≤ Ideal.absNorm 𝔭.asIdeal)) := by
  classical
  have hdisj : Disjoint (S.filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal < n₀))
      (S.filter (fun 𝔭 ↦ n₀ ≤ Ideal.absNorm 𝔭.asIdeal)) := by
    rw [Finset.disjoint_left]; intro 𝔭 h1 h2
    have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; omega
  have hunion : S.filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal < n₀) ∪
      S.filter (fun 𝔭 ↦ n₀ ≤ Ideal.absNorm 𝔭.asIdeal) = S := by
    ext 𝔭; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
    rcases lt_or_ge (Ideal.absNorm 𝔭.asIdeal) n₀ with hlt | hge
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, hge⟩
  rw [prodOfPrimeSet, prodOfPrimeSet, prodOfPrimeSet, ← Finset.prod_union hdisj, hunion]

private theorem divisorIdeals_filter_not_prime_eq {K : Type*} [Field K] [NumberField K]
    [DecidablePred (fun J : (Ideal (𝓞 K))⁰ ↦ Prime (J : Ideal (𝓞 K)))]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    (divisorIdeals K (prodOfPrimeSet K S)).filter (fun J : (Ideal (𝓞 K))⁰ ↦
      Ideal.absNorm (J : Ideal (𝓞 K)) = n₀ ∧ ¬ Prime (J : Ideal (𝓞 K))) =
      (divisorIdeals K (prodOfPrimeSet K
        (S.filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal < n₀)))).filter
          (fun J : (Ideal (𝓞 K))⁰ ↦
            Ideal.absNorm (J : Ideal (𝓞 K)) = n₀ ∧ ¬ Prime (J : Ideal (𝓞 K))) := by
  classical
  let S_lt := S.filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal < n₀)
  let S_ge := S.filter (fun 𝔭 ↦ n₀ ≤ Ideal.absNorm 𝔭.asIdeal)
  have hsplit : (prodOfPrimeSet K S : Ideal (𝓞 K)) =
      (prodOfPrimeSet K S_lt : Ideal (𝓞 K)) * (prodOfPrimeSet K S_ge : Ideal (𝓞 K)) := by
    rw [← Submonoid.coe_mul, prodOfPrimeSet_eq_mul_split S n₀]
  ext J; simp only [Finset.mem_filter, mem_divisorIdeals]
  refine ⟨fun ⟨hdvd, hnorm, hnprime⟩ ↦ ⟨?_, hnorm, hnprime⟩,
    fun ⟨hdvd, hnorm, hnprime⟩ ↦ ⟨hsplit ▸ dvd_mul_of_dvd_left hdvd _, hnorm, hnprime⟩⟩
  rw [hsplit] at hdvd
  have hcop : IsCoprime (J : Ideal (𝓞 K)) (prodOfPrimeSet K S_ge : Ideal (𝓞 K)) := by
    rw [coe_prodOfPrimeSet]
    refine IsCoprime.prod_right fun 𝔭 h𝔭 ↦ ?_
    have hge : n₀ ≤ Ideal.absNorm 𝔭.asIdeal := (Finset.mem_filter.mp h𝔭).2
    by_contra hncop
    have hmax := 𝔭.isPrime.isMaximal 𝔭.ne_bot
    have hle : (J : Ideal (𝓞 K)) ≤ 𝔭.asIdeal := le_sup_left.trans
      (hmax.eq_of_le (fun h ↦ hncop (Ideal.isCoprime_iff_sup_eq.mpr h)) le_sup_right).symm.le
    obtain ⟨M, hJM⟩ := Ideal.dvd_iff_le.mpr hle
    have hnorm_eq : Ideal.absNorm 𝔭.asIdeal = n₀ :=
      le_antisymm (hnorm ▸ Nat.le_of_dvd (by omega) (Ideal.absNorm_dvd_absNorm_of_le hle)) hge
    have hmul : n₀ = n₀ * Ideal.absNorm M := by
      calc n₀ = Ideal.absNorm (J : Ideal (𝓞 K)) := hnorm.symm
        _ = Ideal.absNorm (𝔭.asIdeal * M) := by rw [hJM]
        _ = n₀ * Ideal.absNorm M := by rw [map_mul Ideal.absNorm, hnorm_eq]
    have hM_norm : Ideal.absNorm M = 1 := by
      simpa [Nat.div_self (by omega : 0 < n₀), Nat.mul_div_cancel_left _ (by omega : 0 < n₀)]
        using (congrArg (· / n₀) hmul).symm
    have hJ_eq : (J : Ideal (𝓞 K)) = 𝔭.asIdeal := by
      rw [hJM, Ideal.absNorm_eq_one_iff.mp hM_norm, Ideal.mul_top]
    exact hnprime (hJ_eq ▸ Ideal.prime_of_isPrime 𝔭.ne_bot 𝔭.isPrime)
  exact hcop.dvd_of_dvd_mul_right hdvd

private theorem divisorNormCount_prodOfPrimeSet_ne {K : Type*} [Field K] [NumberField K]
    {S₁ S₂ : Finset (HeightOneSpectrum (𝓞 K))} {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    (h_lt : S₁.filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal < n₀) =
      S₂.filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal < n₀))
    (h_ne : (S₁.filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n₀)).card ≠
      (S₂.filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n₀)).card) :
    divisorNormCount K (prodOfPrimeSet K S₁) n₀ ≠
      divisorNormCount K (prodOfPrimeSet K S₂) n₀ := by
  classical
  have hsplit : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      divisorNormCount K (prodOfPrimeSet K S) n₀ =
        ((divisorIdeals K (prodOfPrimeSet K S)).filter (fun J : (Ideal (𝓞 K))⁰ ↦
          Ideal.absNorm (J : Ideal (𝓞 K)) = n₀ ∧ Prime (J : Ideal (𝓞 K)))).card +
        ((divisorIdeals K (prodOfPrimeSet K S)).filter (fun J : (Ideal (𝓞 K))⁰ ↦
          Ideal.absNorm (J : Ideal (𝓞 K)) = n₀ ∧ ¬ Prime (J : Ideal (𝓞 K)))).card := by
    intro S; rw [divisorNormCount_def, ← Finset.card_union_of_disjoint]
    · congr 1; ext J; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]
      exact fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  rw [hsplit S₁, hsplit S₂, divisorIdeals_filter_prime_eq S₁ n₀,
    divisorIdeals_filter_prime_eq S₂ n₀, divisorIdeals_filter_not_prime_eq S₁ hn₀,
    divisorIdeals_filter_not_prime_eq S₂ hn₀, h_lt]
  omega

/-- Partition lower bound on `C_{r,K}`: for `r > 1`, `C_{r,K} ≥ ∏_{n=2}^{h_K(r)} (b_K(n) + 1)`. -/
theorem prod_idealPrimeNormCount_add_one_le_connectedComponentCount {r : ℝ} (hr : 1 < r)
    (K : Type*) [Field K] [NumberField K] :
    ((∏ n ∈ Finset.Icc 2 (thresholdH K r), (idealPrimeNormCount K n + 1) : ℕ) : ℕ∞) ≤
      connectedComponentCount (r : ℂ) K (1 : DirichletCharacter ℂ 1) := by
  classical
  rw [connectedComponentCount_eq_real 1 isRealCharacter_one]
  let h : ℕ := thresholdH K r
  let Sig := ↥(Finset.Icc 2 h) → ℕ
  let sig : (Ideal (𝓞 K))⁰ → Sig := fun I n ↦ divisorNormCount K I n.1
  let ι := Set.range sig
  have hfinite : Finite ι := by
    let B := (n : ↥(Finset.Icc 2 h)) → Fin (idealNormCount K n.1 + 1)
    let f : ι → B := fun s n ↦ ⟨s.1 n, Nat.lt_succ_of_le (by
      obtain ⟨I, hI⟩ := s.2; rw [← hI]; exact divisorNormCount_le_idealNormCount K I n.1)⟩
    exact Finite.of_injective f fun s₁ s₂ h12 ↦
      Subtype.ext (funext fun n ↦ congrArg Fin.val (congrFun h12 n))
  let U : ι → Set ℝ := fun s ↦ {x : ℝ | ∃ I : (Ideal (𝓞 K))⁰,
    sig I = s.1 ∧ idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1) I = x}
  have hcov : Set.range (idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1)) = ⋃ s : ι, U s := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion, U, Set.mem_ofPred_eq]
    exact ⟨fun ⟨I, hI⟩ ↦ ⟨⟨sig I, I, rfl⟩, I, rfl, hI⟩, fun ⟨_, I, _, hI⟩ ↦ ⟨I, hI⟩⟩
  have hne : ∀ s : ι, (U s).Nonempty := fun s ↦
    let ⟨I, hI⟩ := s.2; ⟨idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1) I, I, hI, rfl⟩
  have hdisj : Pairwise fun s₁ s₂ : ι ↦ Disjoint (closure (U s₁)) (closure (U s₂)) := by
    intro s₁ s₂ hsne
    have hdiff : ∃ n : ↥(Finset.Icc 2 h), s₁.1 n ≠ s₂.1 n := by
      by_contra! hall; exact hsne (Subtype.ext (funext hall))
    let D : Finset ℕ := (Finset.Icc 2 h).filter (fun d ↦
      ∃ hd : d ∈ Finset.Icc 2 h, s₁.1 ⟨d, hd⟩ ≠ s₂.1 ⟨d, hd⟩)
    have hD_ne : D.Nonempty := let ⟨⟨d, hd⟩, hne⟩ := hdiff; ⟨d, Finset.mem_filter.mpr ⟨hd, hd, hne⟩⟩
    let d₀ : ℕ := D.min' hD_ne
    obtain ⟨_, hd₀_Icc', hd₀_ne⟩ := Finset.mem_filter.mp (D.min'_mem hD_ne)
    have hlt_eq : ∀ d : ℕ, (hd : d ∈ Finset.Icc 2 h) → d < d₀ → s₁.1 ⟨d, hd⟩ = s₂.1 ⟨d, hd⟩ := by
      intro d hd hlt; by_contra hne
      exact absurd (D.min'_le d (Finset.mem_filter.mpr ⟨hd, hd, hne⟩)) (not_le.mpr hlt)
    have hsep_gap : ∀ (a b : ι), ∀ d₀ : ℕ, (hd₀ : d₀ ∈ Finset.Icc 2 h) →
        (∀ d, (hd : d ∈ Finset.Icc 2 h) → d < d₀ → a.1 ⟨d, hd⟩ = b.1 ⟨d, hd⟩) →
        b.1 ⟨d₀, hd₀⟩ < a.1 ⟨d₀, hd₀⟩ → Disjoint (closure (U a)) (closure (U b)) := by
      intro a b d₀ hd₀ hprev hba
      have hd₀_b := Finset.mem_Icc.mp hd₀
      let δ : ℝ := (d₀ : ℝ) ^ (-r) - ∑' k : ℕ,
        (idealNormCount K (d₀ + 1 + k) : ℝ) * ((d₀ + 1 + k : ℕ) : ℝ) ^ (-r)
      have hδ_pos : 0 < δ := sub_pos.mpr (thresholdH_spec hr hd₀_b.1 hd₀_b.2)
      have hgap_pts : ∀ x₁ ∈ U a, ∀ x₂ ∈ U b, x₂ + δ ≤ x₁ := by
        rintro x₁ ⟨I₁, hI₁, rfl⟩ x₂ ⟨I₂, hI₂, rfl⟩
        rw [idealDivisorSumReal_eq_sum_divisorNormCount,
          idealDivisorSumReal_eq_sum_divisorNormCount]
        let M : ℕ := max (max (Ideal.absNorm (I₁ : Ideal (𝓞 K)))
          (Ideal.absNorm (I₂ : Ideal (𝓞 K)))) d₀
        have hext : ∀ I : (Ideal (𝓞 K))⁰, Ideal.absNorm (I : Ideal (𝓞 K)) ≤ M →
            ∑ n ∈ Finset.Icc 1 (Ideal.absNorm (I : Ideal (𝓞 K))),
              (divisorNormCount K I n : ℝ) * (n : ℝ) ^ (-r) =
            ∑ n ∈ Finset.Icc 1 M, (divisorNormCount K I n : ℝ) * (n : ℝ) ^ (-r) := by
          intro I hIM
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right hIM) fun n hn hnot ↦ ?_
          have hlt : Ideal.absNorm (I : Ideal (𝓞 K)) < n := by
            by_contra! hle; exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hle⟩)
          rw [divisorNormCount_eq_zero_of_lt K hlt, Nat.cast_zero, zero_mul]
        rw [hext I₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
          hext I₂ (le_trans (le_max_right _ _) (le_max_left _ _))]
        have hIcc_split : Finset.Icc 1 M =
            insert 1 (Finset.Ico 2 d₀ ∪ insert d₀ (Finset.Ioc d₀ M)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
            Finset.mem_Ico, Finset.mem_Ioc]; omega
        have hsum_split : ∀ I : (Ideal (𝓞 K))⁰,
            ∑ n ∈ Finset.Icc 1 M, (divisorNormCount K I n : ℝ) * (n : ℝ) ^ (-r) =
              (divisorNormCount K I 1 : ℝ) * ((1 : ℕ) : ℝ) ^ (-r) +
                (∑ n ∈ Finset.Ico 2 d₀, (divisorNormCount K I n : ℝ) * (n : ℝ) ^ (-r)) +
                ((divisorNormCount K I d₀ : ℝ) * (d₀ : ℝ) ^ (-r) +
                  ∑ n ∈ Finset.Ioc d₀ M, (divisorNormCount K I n : ℝ) * (n : ℝ) ^ (-r)) := by
          intro I
          rw [hIcc_split, Finset.sum_insert, Finset.sum_union, Finset.sum_insert]
          · ring
          · simp
          · rw [Finset.disjoint_left]; intro n h1 h2
            simp only [Finset.mem_Ico] at h1; simp only [Finset.mem_insert, Finset.mem_Ioc] at h2
            omega
          · simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hsum_split I₁, hsum_split I₂]
        have h1 : (divisorNormCount K I₁ 1 : ℝ) * ((1 : ℕ) : ℝ) ^ (-r) =
            (divisorNormCount K I₂ 1 : ℝ) * ((1 : ℕ) : ℝ) ^ (-r) := by
          rw [divisorNormCount_one, divisorNormCount_one]
        have hprev_sum : ∑ n ∈ Finset.Ico 2 d₀, (divisorNormCount K I₁ n : ℝ) * (n : ℝ) ^ (-r) =
            ∑ n ∈ Finset.Ico 2 d₀, (divisorNormCount K I₂ n : ℝ) * (n : ℝ) ^ (-r) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn_b := Finset.mem_Ico.mp hn
          have hn_Icc : n ∈ Finset.Icc 2 h := Finset.mem_Icc.mpr ⟨hn_b.1, by omega⟩
          have h1' : divisorNormCount K I₁ n = a.1 ⟨n, hn_Icc⟩ := congrFun hI₁ ⟨n, hn_Icc⟩
          have h2' : divisorNormCount K I₂ n = b.1 ⟨n, hn_Icc⟩ := congrFun hI₂ ⟨n, hn_Icc⟩
          rw [h1', h2', hprev n hn_Icc hn_b.2]
        have hd₀_diff : (d₀ : ℝ) ^ (-r) ≤
            (divisorNormCount K I₁ d₀ : ℝ) * (d₀ : ℝ) ^ (-r) -
              (divisorNormCount K I₂ d₀ : ℝ) * (d₀ : ℝ) ^ (-r) := by
          have ha1 : divisorNormCount K I₁ d₀ = a.1 ⟨d₀, hd₀⟩ := congrFun hI₁ ⟨d₀, hd₀⟩
          have hb2 : divisorNormCount K I₂ d₀ = b.1 ⟨d₀, hd₀⟩ := congrFun hI₂ ⟨d₀, hd₀⟩
          have hge1 : (1 : ℝ) ≤
              (divisorNormCount K I₁ d₀ : ℝ) - (divisorNormCount K I₂ d₀ : ℝ) := by
            have hle : (divisorNormCount K I₂ d₀ : ℝ) + 1 ≤ (divisorNormCount K I₁ d₀ : ℝ) := by
              exact_mod_cast (by omega : divisorNormCount K I₂ d₀ + 1 ≤ divisorNormCount K I₁ d₀)
            linarith
          rw [← sub_mul]
          calc (d₀ : ℝ) ^ (-r) = 1 * (d₀ : ℝ) ^ (-r) := (one_mul _).symm
            _ ≤ ((divisorNormCount K I₁ d₀ : ℝ) - (divisorNormCount K I₂ d₀ : ℝ)) *
                  (d₀ : ℝ) ^ (-r) := by gcongr
        have htail1 : 0 ≤ ∑ n ∈ Finset.Ioc d₀ M,
            (divisorNormCount K I₁ n : ℝ) * (n : ℝ) ^ (-r) :=
          Finset.sum_nonneg fun n _ ↦ by positivity
        have htail2 : ∑ n ∈ Finset.Ioc d₀ M, (divisorNormCount K I₂ n : ℝ) * (n : ℝ) ^ (-r) ≤
            ∑' k : ℕ, (idealNormCount K (d₀ + 1 + k) : ℝ) * ((d₀ + 1 + k : ℕ) : ℝ) ^ (-r) := by
          calc ∑ n ∈ Finset.Ioc d₀ M, (divisorNormCount K I₂ n : ℝ) * (n : ℝ) ^ (-r)
              ≤ ∑ n ∈ Finset.Ioc d₀ M, (idealNormCount K n : ℝ) * (n : ℝ) ^ (-r) :=
                Finset.sum_le_sum fun n _ ↦ by
                  gcongr
                  exact divisorNormCount_le_idealNormCount K I₂ n
            _ ≤ ∑' k : ℕ, (idealNormCount K (d₀ + 1 + k) : ℝ) *
                  ((d₀ + 1 + k : ℕ) : ℝ) ^ (-r) :=
                sum_Ioc_idealNormCount_mul_rpow_le_tsum K hr d₀ M
        dsimp [δ]; linarith
      rw [Set.disjoint_left]; intro y hy_a hy_b
      have hcl_a : ∀ x₂ ∈ U b, closure (U a) ⊆ Set.Ici (x₂ + δ) := fun x₂ hx₂ ↦
        closure_minimal (fun x₁ hx₁ ↦ hgap_pts x₁ hx₁ x₂ hx₂) isClosed_Ici
      have hcl_b : closure (U b) ⊆ Set.Iic (y - δ) := closure_minimal
        (fun x₂ hx₂ ↦ le_sub_iff_add_le.mpr (hcl_a x₂ hx₂ hy_a)) isClosed_Iic
      have hy_le : y ≤ y - δ := hcl_b hy_b
      linarith
    rcases lt_or_gt_of_ne hd₀_ne with h12 | h21
    · exact (hsep_gap s₂ s₁ d₀ hd₀_Icc' (fun d hd hlt ↦ (hlt_eq d hd hlt).symm) h12).symm
    · exact hsep_gap s₁ s₂ d₀ hd₀_Icc' hlt_eq h21
  have hpart : (Nat.card ι : ℕ∞) ≤ ENat.card (ConnectedComponents
      (closure (Set.range (idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1))))) :=
    enatCard_connectedComponents_ge_of_finite_partition U hcov hne hdisj
  refine le_trans ?_ hpart
  rw [Nat.cast_le]
  let T := (n : ↥(Finset.Icc 2 h)) → Fin (idealPrimeNormCount K n.1 + 1)
  have hT_card : Fintype.card T = ∏ n ∈ Finset.Icc 2 h, (idealPrimeNormCount K n + 1) := by
    rw [Fintype.card_pi]; simp_rw [Fintype.card_fin]
    exact Finset.prod_coe_sort (Finset.Icc 2 h) (fun n ↦ idealPrimeNormCount K n + 1)
  let primeBin (n : ↥(Finset.Icc 2 h)) : Finset (HeightOneSpectrum (𝓞 K)) :=
    (TauCeti.primesLE K n.1).filter
      (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm 𝔭.asIdeal = n.1)
  have hprimeBin_card (n : ↥(Finset.Icc 2 h)) :
      (primeBin n).card = idealPrimeNormCount K n.1 := by rw [idealPrimeNormCount_def]
  let primeFin (n : ↥(Finset.Icc 2 h)) : Fin (idealPrimeNormCount K n.1) ≃ primeBin n :=
    (finCongr (hprimeBin_card n).symm).trans (primeBin n).equivFin.symm
  let primeSetOfTuple (t : T) : Finset (HeightOneSpectrum (𝓞 K)) :=
    (Finset.Icc 2 h).attach.biUnion fun n ↦
      ((Finset.univ : Finset (Fin (idealPrimeNormCount K n.1))).filter
        (fun j : Fin (idealPrimeNormCount K n.1) ↦ (j : ℕ) < (t n : ℕ))).image
          (fun j ↦ (primeFin n j).1)
  have hmem_primeSetOfTuple : ∀ t : T, ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      𝔭 ∈ primeSetOfTuple t ↔ ∃ n : ↥(Finset.Icc 2 h), ∃ j : Fin (idealPrimeNormCount K n.1),
        (j : ℕ) < (t n : ℕ) ∧ (primeFin n j).1 = 𝔭 := by
    intro t 𝔭; simp only [primeSetOfTuple, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
  have hprimeSet_filter_eq : ∀ (t : T) (n : ↥(Finset.Icc 2 h)),
      ((primeSetOfTuple t).filter
        (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm 𝔭.asIdeal = n.1)).card = (t n : ℕ) := by
    intro t n
    have hbij : ((primeSetOfTuple t).filter
          (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm 𝔭.asIdeal = n.1)) =
        ((Finset.univ : Finset (Fin (idealPrimeNormCount K n.1))).filter
          (fun j : Fin (idealPrimeNormCount K n.1) ↦ (j : ℕ) < (t n : ℕ))).image
            (fun j ↦ (primeFin n j).1) := by
      ext 𝔭
      simp only [Finset.mem_filter, hmem_primeSetOfTuple, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨m, j, hj, rfl⟩, hnorm⟩
        have hmn : m = n := Subtype.ext
          ((Finset.mem_filter.mp (primeFin m j).2).2.symm.trans hnorm)
        subst hmn; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨n, j, hj, rfl⟩, (Finset.mem_filter.mp (primeFin n j).2).2⟩
    rw [hbij, Finset.card_image_of_injective _ fun j₁ j₂ h12 ↦
      (primeFin n).injective (Subtype.ext h12), ← Fintype.card_subtype]
    have hlt : (t n : ℕ) ≤ idealPrimeNormCount K n.1 := Nat.lt_succ_iff.mp (t n).isLt
    let e : {j : Fin (idealPrimeNormCount K n.1) // j.val < (t n : ℕ)} ≃ Fin (t n : ℕ) :=
      ⟨fun j ↦ ⟨j.1.val, j.2⟩, fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hlt⟩, k.isLt⟩,
        fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin]
  let g : T → ι := fun t ↦ ⟨sig (prodOfPrimeSet K (primeSetOfTuple t)), _, rfl⟩
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h12; by_contra hne
    have hdiff_t : ∃ n : ↥(Finset.Icc 2 h), t₁ n ≠ t₂ n := by
      by_contra! hall; exact hne (funext hall)
    let Dt : Finset ℕ := (Finset.Icc 2 h).filter (fun d ↦
      ∃ hd : d ∈ Finset.Icc 2 h, t₁ ⟨d, hd⟩ ≠ t₂ ⟨d, hd⟩)
    have hDt_ne : Dt.Nonempty :=
      let ⟨⟨d, hd⟩, hne'⟩ := hdiff_t; ⟨d, Finset.mem_filter.mpr ⟨hd, hd, hne'⟩⟩
    let n₀ : ℕ := Dt.min' hDt_ne
    obtain ⟨hn₀_Icc, hn₀_Icc', hn₀_ne⟩ := Finset.mem_filter.mp (Dt.min'_mem hDt_ne)
    have h_lt : (primeSetOfTuple t₁).filter
          (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm 𝔭.asIdeal < n₀) =
        (primeSetOfTuple t₂).filter
          (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm 𝔭.asIdeal < n₀) := by
      have hsym : ∀ a b : T, ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
          (∀ m, m.1 < n₀ → a m = b m) →
          (𝔭 ∈ primeSetOfTuple a ∧ Ideal.absNorm 𝔭.asIdeal < n₀) →
          (𝔭 ∈ primeSetOfTuple b ∧ Ideal.absNorm 𝔭.asIdeal < n₀) := by
        rintro a b 𝔭 hab ⟨hmem, hnorm⟩
        obtain ⟨m, j, hj, rfl⟩ := (hmem_primeSetOfTuple a 𝔭).mp hmem
        have hmn₀ : m.1 < n₀ := (Finset.mem_filter.mp (primeFin m j).2).2 ▸ hnorm
        exact ⟨(hmem_primeSetOfTuple b _).mpr ⟨m, j, hab m hmn₀ ▸ hj, rfl⟩, hnorm⟩
      have heq_lt : ∀ m : ↥(Finset.Icc 2 h), m.1 < n₀ → t₁ m = t₂ m := fun m hm ↦ by
        by_contra hne_m
        exact absurd (Dt.min'_le m.1 (Finset.mem_filter.mpr ⟨m.2, m.2, hne_m⟩)) (not_le.mpr hm)
      ext 𝔭; simp only [Finset.mem_filter]
      exact ⟨hsym t₁ t₂ 𝔭 heq_lt, hsym t₂ t₁ 𝔭 fun m hm ↦ (heq_lt m hm).symm⟩
    have hcard_ne :
        ((primeSetOfTuple t₁).filter
          (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm 𝔭.asIdeal = n₀)).card ≠
          ((primeSetOfTuple t₂).filter
            (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm 𝔭.asIdeal = n₀)).card := by
      have h1 := hprimeSet_filter_eq t₁ ⟨n₀, hn₀_Icc'⟩
      have h2 := hprimeSet_filter_eq t₂ ⟨n₀, hn₀_Icc'⟩
      dsimp only at h1 h2; rw [h1, h2]
      exact fun hval ↦ hn₀_ne (Fin.ext hval)
    exact divisorNormCount_prodOfPrimeSet_ne (Finset.mem_Icc.mp hn₀_Icc).1 h_lt hcard_ne
      (congrFun (congrArg Subtype.val h12) ⟨n₀, hn₀_Icc'⟩)
  calc ∏ n ∈ Finset.Icc 2 h, (idealPrimeNormCount K n + 1)
      = Fintype.card T := hT_card.symm
    _ = Nat.card T := (Nat.card_eq_fintype_card).symm
    _ ≤ Nat.card ι := Nat.card_le_card_of_injective g hg_inj

/-! ### Divisor tuple count and ideal norm domination -/

/-- The number `d_s(n)` of `s`-tuples of positive integers whose product is `n` (and `0` at `0`). -/
def divisorTupleCount (s n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 n).filter
      (fun f ↦ ∏ i, f i = n)).card

theorem divisorTupleCount_def (s n : ℕ) :
    divisorTupleCount s n =
      if n = 0 then 0 else
        ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 n).filter
          (fun f ↦ ∏ i, f i = n)).card :=
  rfl

@[simp]
theorem divisorTupleCount_zero (s : ℕ) : divisorTupleCount s 0 = 0 := by
  simp [divisorTupleCount_def]

/-- `d_s` equals the `s`-fold Dirichlet convolution power of `ArithmeticFunction.zeta`. -/
theorem divisorTupleCount_eq_pow_zeta (s n : ℕ) :
    divisorTupleCount s n = ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ s) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  induction s generalizing n with
  | zero =>
    rw [pow_zero, ArithmeticFunction.one_apply, divisorTupleCount_def, ite_eq_right hn]
    by_cases hn1 : n = 1
    · subst hn1; rw [ite_eq_left rfl, Finset.card_eq_one]
      refine ⟨Fin.elim0, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ i.elim0, by simp⟩,
          fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    · rw [ite_eq_right hn1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hprod; simp at hprod; exact hn1 hprod.symm
  | succ s ih =>
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, divisorTupleCount_def, ite_eq_right hn]
    have hsum : ∑ d ∈ n.divisors, ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ s) d =
        ∑ d ∈ n.divisors, ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 d).filter
          (fun g ↦ ∏ i, g i = d)).card := Finset.sum_congr rfl fun d hd ↦ by
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      rw [← ih d hd0, divisorTupleCount_def, ite_eq_right hd0]
    rw [hsum, ← Finset.card_sigma]
    refine Finset.card_bij
      (fun f _ ↦ ⟨∏ i : Fin s, f i.castSucc, fun i ↦ f i.castSucc⟩) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hfpi, hprod⟩ := Finset.mem_filter.mp hf
      have hfmem := Fintype.mem_piFinset.mp hfpi
      have hcast_prod : (∏ i : Fin s, f i.castSucc) * f (Fin.last s) = n := by
        simpa [Fin.prod_univ_castSucc] using hprod
      have hd_mem : ∏ i : Fin s, f i.castSucc ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨⟨f (Fin.last s), hcast_prod.symm⟩, hn⟩
      refine Finset.mem_sigma.mpr ⟨hd_mem, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
        fun i ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hfmem i.castSucc)).1,
          Nat.le_of_dvd (Nat.pos_of_mem_divisors hd_mem)
            (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩, rfl⟩⟩
    · intro f₁ hf₁ f₂ hf₂ h12
      have hfst : ∏ i : Fin s, f₁ i.castSucc = ∏ i : Fin s, f₂ i.castSucc := congrArg Sigma.fst h12
      have hsnd : (fun i : Fin s ↦ f₁ i.castSucc) = fun i : Fin s ↦ f₂ i.castSucc :=
        eq_of_heq (Sigma.ext_iff.mp h12).2
      have hprod₁ : (∏ i : Fin s, f₁ i.castSucc) * f₁ (Fin.last s) = n := by
        simpa [Fin.prod_univ_castSucc] using (Finset.mem_filter.mp hf₁).2
      have hprod₂ : (∏ i : Fin s, f₂ i.castSucc) * f₂ (Fin.last s) = n := by
        simpa [Fin.prod_univ_castSucc] using (Finset.mem_filter.mp hf₂).2
      have hd_pos : 0 < ∏ i : Fin s, f₂ i.castSucc := by
        by_contra h0; have hz : ∏ i : Fin s, f₂ i.castSucc = 0 := by omega
        rw [hz, zero_mul] at hprod₂; exact hn hprod₂.symm
      rw [hfst] at hprod₁
      exact funext <| Fin.lastCases
        (mul_left_cancel₀ hd_pos.ne' (hprod₁.trans hprod₂.symm)) (fun j ↦ congrFun hsnd j)
    · rintro ⟨d, g⟩ hdg
      rw [Finset.mem_sigma, Finset.mem_filter] at hdg
      obtain ⟨hd_div, hg_pi, hprod_g⟩ := hdg
      have hgmem := Fintype.mem_piFinset.mp hg_pi
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_div
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
      have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd
      let f : Fin (s + 1) → ℕ := Fin.snoc g (n / d)
      have hf_mem : f ∈ (Fintype.piFinset fun _ : Fin (s + 1) ↦ Finset.Icc 1 n).filter
          (fun f ↦ ∏ i, f i = n) := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp only [f, Fin.snoc_last,
            Fin.snoc_castSucc, Finset.mem_Icc]
          · exact ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_self n d⟩
          · exact ⟨(Finset.mem_Icc.mp (hgmem j)).1,
              (Finset.mem_Icc.mp (hgmem j)).2.trans hd_le⟩, ?_⟩
        rw [Fin.prod_univ_castSucc]
        have hcast : ∀ j : Fin s, f j.castSucc = g j := fun j ↦ by simp [f]
        simp_rw [hcast, f, Fin.snoc_last, hprod_g]; exact Nat.mul_div_cancel' hd_dvd
      have hcast : (fun j : Fin s ↦ f j.castSucc) = g := by ext j; simp [f]
      exact ⟨f, hf_mem, Sigma.ext (by simp [hcast, hprod_g]) (heq_of_eq hcast)⟩

@[simp]
theorem divisorTupleCount_one (s : ℕ) : divisorTupleCount s 1 = 1 := by
  rw [divisorTupleCount_eq_pow_zeta]
  exact ArithmeticFunction.IsMultiplicative.map_one ArithmeticFunction.isMultiplicative_zeta.pow

theorem divisorTupleCount_mul_of_coprime (s : ℕ) {m n : ℕ} (h : m.Coprime n) :
    divisorTupleCount s (m * n) = divisorTupleCount s m * divisorTupleCount s n := by
  simp_rw [divisorTupleCount_eq_pow_zeta]
  exact ArithmeticFunction.isMultiplicative_zeta.pow.map_mul_of_coprime h

private theorem sum_range_add_choose_eq (e k : ℕ) :
    ∑ i ∈ Finset.range (e + 1), Nat.choose (i + k) k = Nat.choose (e + k + 1) (k + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, show e + 1 + k = e + k + 1 by ring,
      add_comm ((e + k + 1).choose (k + 1)), ← Nat.choose_succ_succ (e + k + 1) k]

/-- Closed-form prime-power evaluation: `d_s(p^e) = \binom{e + s - 1}{s - 1}` for `s ≥ 1`. -/
theorem divisorTupleCount_prime_pow {p : ℕ} (hp : p.Prime) {s : ℕ} (hs : 1 ≤ s) (e : ℕ) :
    divisorTupleCount s (p ^ e) = Nat.choose (e + s - 1) (s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs; clear hs
  induction k generalizing e with
  | zero =>
    rw [zero_add, Nat.sub_self, Nat.choose_zero_right, divisorTupleCount_eq_pow_zeta, pow_one,
      ArithmeticFunction.zeta_apply_ne (pow_ne_zero e hp.ne_zero)]
  | succ k ih =>
    rw [divisorTupleCount_eq_pow_zeta, pow_succ, ArithmeticFunction.mul_zeta_apply,
      Nat.sum_divisors_prime_pow hp]
    have hsum : ∑ i ∈ Finset.range (e + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) (p ^ i) =
        ∑ i ∈ Finset.range (e + 1), Nat.choose (i + k) k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← divisorTupleCount_eq_pow_zeta, ih i]; simp
    rw [hsum, sum_range_add_choose_eq]; congr 1

private noncomputable def idealNormCountFun (K : Type*) [Field K] [NumberField K] :
    ArithmeticFunction ℕ :=
  ⟨idealNormCount K, idealNormCount_zero K⟩

private theorem isMultiplicative_idealNormCountFun (K : Type*) [Field K] [NumberField K] :
    (idealNormCountFun K).IsMultiplicative := by
  have hnorm := TauCeti.IdealArithmeticFunction.isMultiplicative_one (K := K) |>.normCoeff
  have hcast : ∀ n : ℕ, TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n =
      (idealNormCountFun K n : ℂ) := fun n ↦ by
    change TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n = (idealNormCount K n : ℂ)
    rw [TauCeti.normCoeff_eq_sum_normFiber, idealNormCount_def]; simp
  refine ⟨Nat.cast_injective (R := ℂ) (by simp [← hcast, hnorm.map_one]), fun hcop ↦
    Nat.cast_injective (R := ℂ) (by simp [← hcast, Nat.cast_mul, hnorm.map_mul_of_coprime hcop])⟩

private noncomputable def localNatFactor {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℕ := by
  classical
  exact ⟨fun m ↦ if ∃ e : ℕ, Ideal.absNorm P.asIdeal ^ e = m then 1 else 0, by
    have h2 := NumberField.HeightOneSpectrum.one_lt_absNorm P
    exact ite_eq_right (by rintro ⟨e, he⟩; exact pow_ne_zero e (by omega) he)⟩

private theorem coe_localNatFactor {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) :
    (localNatFactor P : ArithmeticFunction ℂ) =
      TauCeti.IdealArithmeticFunction.localArithmeticFactor
        (1 : TauCeti.IdealArithmeticFunction K) P := by
  ext m
  rw [ArithmeticFunction.natCoe_apply, localNatFactor, ArithmeticFunction.coe_mk]
  split_ifs with hm
  · obtain ⟨e, rfl⟩ := hm
    rw [Nat.cast_one, TauCeti.IdealArithmeticFunction.localArithmeticFactor_one_apply_pow rfl e]
  · rw [Nat.cast_zero,
      TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq
        _ P hm]

private theorem localNatFactor_le_zeta {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    localNatFactor P m ≤ (ArithmeticFunction.zeta : ArithmeticFunction ℕ) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [localNatFactor, ArithmeticFunction.coe_mk, ArithmeticFunction.zeta_apply_ne hm]
    split_ifs <;> decide

private theorem arithmeticFunction_mul_le_mul {f₁ g₁ f₂ g₂ : ArithmeticFunction ℕ}
    (h1 : ∀ m, f₁ m ≤ g₁ m) (h2 : ∀ m, f₂ m ≤ g₂ m) (m : ℕ) :
    (f₁ * f₂) m ≤ (g₁ * g₂) m := by
  simp only [ArithmeticFunction.mul_apply]
  exact Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul (h1 x.1) (h2 x.2)

private theorem pow_zeta_le_pow_zeta_of_le {a b : ℕ} (hab : a ≤ b) (m : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ a) m ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ b) m := by
  have hone : ∀ k : ℕ,
      (1 : ArithmeticFunction ℕ) k ≤ (ArithmeticFunction.zeta : ArithmeticFunction ℕ) k :=
    fun k ↦ by rcases eq_or_ne k 0 with rfl | hk <;> [simp;
      (rw [ArithmeticFunction.zeta_apply_ne hk, ArithmeticFunction.one_apply]
       split_ifs <;> decide)]
  induction hab with
  | refl => exact le_rfl
  | @step b _ ih =>
    rw [pow_succ]
    calc ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ a) m
        ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ b) m := ih
      _ = (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ b) *
            (1 : ArithmeticFunction ℕ)) m := by rw [mul_one]
      _ ≤ (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ b) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℕ)) m :=
          arithmeticFunction_mul_le_mul (fun _ ↦ le_rfl) hone m

/-- Ideal norm count domination: `a_K(n) ≤ d_{[K:ℚ]}(n)` for all `n`. -/
theorem idealNormCount_le_divisorTupleCount (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    idealNormCount K n ≤ divisorTupleCount (Module.finrank ℚ K) n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [divisorTupleCount_eq_pow_zeta]
  change idealNormCountFun K n ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^
    Module.finrank ℚ K) n
  have hf := isMultiplicative_idealNormCountFun K
  have hg : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^
      Module.finrank ℚ K).IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.pow
  rw [hf.multiplicative_factorization (idealNormCountFun K) hn,
    hg.multiplicative_factorization _ hn]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  have _ : Fact p.Prime := ⟨hpp⟩
  let T := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hpp.ne_zero
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    T.attach.image fun Q ↦ by
      have hQ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).mp Q.2
      have _ : Q.1.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
      exact ⟨Q.1, hQ.1, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q.1⟩
  have hS_card : S.card ≤ Module.finrank ℚ K :=
    Finset.card_image_le.trans (Finset.card_attach.trans_le
      TauCeti.NumberField.card_primesOverFinset_le_finrank)
  have hS_cover : ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal → P ∈ S := fun P hP ↦ by
    have hPT : P.asIdeal ∈ T := by
      rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
      refine ⟨P.isPrime, (Ideal.liesOver_iff _ _).mpr ?_⟩
      exact (Int.ideal_span_isMaximal_of_prime p).eq_of_le (Ideal.comap_ne_top _ P.isPrime.ne_top)
        (by rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]; simpa using hP)
    exact Finset.mem_image.mpr ⟨⟨P.asIdeal, hPT⟩, Finset.mem_attach _ _, HeightOneSpectrum.ext rfl⟩
  let k := n.factorization p
  have hcoeff_eq : (idealNormCountFun K (p ^ k) : ℂ) =
      ((∏ P ∈ S, localNatFactor P) (p ^ k) : ℂ) := by
    have h1 : (idealNormCountFun K (p ^ k) : ℂ) =
        TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) (p ^ k) := by
      change (idealNormCount K (p ^ k) : ℂ) =
        TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) (p ^ k)
      rw [TauCeti.normCoeff_eq_sum_normFiber, idealNormCount_def]; simp
    have hprod_coe : ∏ P ∈ S, TauCeti.IdealArithmeticFunction.localArithmeticFactor
        (1 : TauCeti.IdealArithmeticFunction K) P =
        ((∏ P ∈ S, localNatFactor P : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
      calc ∏ P ∈ S, TauCeti.IdealArithmeticFunction.localArithmeticFactor
            (1 : TauCeti.IdealArithmeticFunction K) P
          = ∏ P ∈ S, (localNatFactor P : ArithmeticFunction ℂ) :=
            Finset.prod_congr rfl fun P _ ↦ (coe_localNatFactor P).symm
        _ = ((∏ P ∈ S, localNatFactor P : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
            clear h1; induction S using Finset.induction_on with
            | empty => simp
            | insert P S hPS ih =>
              rw [Finset.prod_insert hPS, Finset.prod_insert hPS, ArithmeticFunction.natCoe_mul, ih]
    rw [h1, TauCeti.IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
      TauCeti.IdealArithmeticFunction.isMultiplicative_one hpp S hS_cover k, hprod_coe,
      ArithmeticFunction.natCoe_apply]
  have hnat_eq : idealNormCountFun K (p ^ k) = (∏ P ∈ S, localNatFactor P) (p ^ k) :=
    Nat.cast_injective hcoeff_eq
  have hprod_le : ∀ m, (∏ P ∈ S, localNatFactor P) m ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ S.card) m := by
    induction S using Finset.induction_on with
    | empty => intro m; simp
    | insert P S hPS ih =>
      intro m; rw [Finset.prod_insert hPS, Finset.card_insert_of_notMem hPS, pow_succ']
      exact arithmeticFunction_mul_le_mul (localNatFactor_le_zeta P) ih m
  exact (hnat_eq ▸ hprod_le (p ^ k)).trans (pow_zeta_le_pow_zeta_of_le hS_card (p ^ k))

/-- Divisor-tuple growth bound: for `s ≥ 1` and `ε > 0`, `d_s(n) ≤ η n^ε` for all `n ≥ 1`. -/
theorem exists_divisorTupleCount_le_mul_rpow {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ n : ℕ, 1 ≤ n → (divisorTupleCount s n : ℝ) ≤ η * (n : ℝ) ^ ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs; clear hs
  induction k generalizing ε with
  | zero =>
    refine ⟨1, one_pos, fun n hn ↦ ?_⟩
    rw [zero_add, divisorTupleCount_eq_pow_zeta, pow_one,
      ArithmeticFunction.zeta_apply_ne (by omega), Nat.cast_one, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le
  | succ k ih =>
    obtain ⟨C₁, hC₁, hih⟩ := ih (half_pos hε)
    obtain ⟨C₂, hC₂, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε)
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hrec : divisorTupleCount (k + 1 + 1) n =
        ∑ d ∈ n.divisors, divisorTupleCount (k + 1) d := by
      rw [divisorTupleCount_eq_pow_zeta, pow_succ, ArithmeticFunction.mul_zeta_apply]
      exact Finset.sum_congr rfl fun d _ ↦ (divisorTupleCount_eq_pow_zeta (k + 1) d).symm
    rw [hrec, Nat.cast_sum]
    calc ∑ d ∈ n.divisors, (divisorTupleCount (k + 1) d : ℝ)
        ≤ ∑ _d ∈ n.divisors, C₁ * (n : ℝ) ^ (ε / 2) := Finset.sum_le_sum fun d hd ↦ by
          have hd_le : d ≤ n := Nat.divisor_le hd
          exact (hih d (Nat.pos_of_mem_divisors hd)).trans (by gcongr)
      _ = (n.divisors.card : ℝ) * (C₁ * (n : ℝ) ^ (ε / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₂ * (n : ℝ) ^ (ε / 2)) * (C₁ * (n : ℝ) ^ (ε / 2)) := by gcongr; exact hdiv n
      _ = (C₁ * C₂) * (n : ℝ) ^ ε := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos, add_halves]; ring

/-- Ideal-norm-count growth bound: `a_K(n) ≤ η n^ε` for all `n ≥ 1`. -/
theorem exists_eta_idealNormCount_le (K : Type*) [Field K] [NumberField K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ n : ℕ, 1 ≤ n → (idealNormCount K n : ℝ) ≤ η * (n : ℝ) ^ ε := by
  obtain ⟨η, hη, hbound⟩ :=
    exists_divisorTupleCount_le_mul_rpow (Module.finrank_pos (R := ℚ) (M := K)) hε
  exact ⟨η, hη, fun n hn ↦ (Nat.cast_le.mpr (idealNormCount_le_divisorTupleCount K n)).trans
    (hbound n hn)⟩

/-! ### Explicit lower bound for Galois number fields -/

/-- The explicit lower-bound approximation `h_{K,ε}(r) = ⌊((r - ε - 1) / η)^{1 / (1 + ε)}⌋`
for the tail-domination threshold `h_K(r)`. -/
noncomputable def approxThresholdH (ε η r : ℝ) : ℕ :=
  Nat.floor (((r - ε - 1) / η) ^ (1 / (1 + ε)))

theorem approxThresholdH_def (ε η r : ℝ) :
    approxThresholdH ε η r = Nat.floor (((r - ε - 1) / η) ^ (1 / (1 + ε))) :=
  rfl

private theorem sum_rpow_add_lt_integral_Ioi {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : q < -1) :
    ∑' k : ℕ, ((d + 1 + k : ℕ) : ℝ) ^ q < ∫ x in Set.Ioi (d : ℝ), x ^ q := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  let f : ℝ → ℝ := fun x ↦ x ^ q
  have hanti_d1 : AntitoneOn f (Set.Ici ((d + 1 : ℕ) : ℝ)) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hd1_pos hx) hxy (by linarith)
  have hint_d : MeasureTheory.IntegrableOn f (Set.Ioi (d : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hq hd_pos
  have hint_d1 : MeasureTheory.IntegrableOn f (Set.Ioi ((d + 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hq hd1_pos
  have hs_nat : Summable (fun k : ℕ ↦ f ((d + 1 + k : ℕ) : ℝ)) :=
    ((Real.summable_nat_rpow (p := q)).mpr hq).comp_injective
      (show Function.Injective (fun k : ℕ ↦ d + 1 + k) from fun _ _ hab ↦ by dsimp at hab; omega)
  have hsplit_sum : ∑' k : ℕ, ((d + 1 + k : ℕ) : ℝ) ^ q =
      ((d + 1 : ℕ) : ℝ) ^ q + ∑' k : ℕ, f ((k + (d + 1) + 1 : ℕ) : ℝ) := by
    rw [hs_nat.tsum_eq_zero_add]
    congr 1; refine tsum_congr fun k ↦ ?_; congr 1
    exact_mod_cast show d + 1 + (k + 1) = k + (d + 1) + 1 by omega
  have htail_le : ∑' k : ℕ, f ((k + (d + 1) + 1 : ℕ) : ℝ) ≤
      ∫ x in Set.Ioi ((d + 1 : ℕ) : ℝ), f x :=
    AntitoneOn.tsum_comp_add_le_integral (d + 1) hanti_d1 hint_d1 fun t ht ↦
      Real.rpow_nonneg (le_of_lt (lt_trans hd1_pos ht)) _
  have hint_Ioc : MeasureTheory.IntegrableOn f (Set.Ioc (d : ℝ) ((d + 1 : ℕ) : ℝ)) :=
    hint_d.mono_set Set.Ioc_subset_Ioi_self
  have hIoc_lt : ((d + 1 : ℕ) : ℝ) ^ q <
      ∫ x in Set.Ioc (d : ℝ) ((d + 1 : ℕ) : ℝ), f x := by
    have hle1 : (d : ℝ) ≤ (d : ℝ) + 1 / 2 := by linarith
    have hle2 : (d : ℝ) + 1 / 2 ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hint1 : IntervalIntegrable f MeasureTheory.volume (d : ℝ) ((d : ℝ) + 1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle1).mpr
        (hint_d.mono_set Set.Ioc_subset_Ioi_self)
    have hint2 : IntervalIntegrable f MeasureTheory.volume ((d : ℝ) + 1 / 2) ((d + 1 : ℕ) : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle2).mpr
        (hint_d.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith))))
    rw [← intervalIntegral.integral_of_le (hle1.trans hle2),
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hm1 : (1 / 2 : ℝ) * f ((d : ℝ) + 1 / 2) ≤ ∫ x in (d : ℝ)..((d : ℝ) + 1 / 2), f x := by
      have hconst : ∫ _x in (d : ℝ)..((d : ℝ) + 1 / 2), f ((d : ℝ) + 1 / 2) =
          (1 / 2 : ℝ) * f ((d : ℝ) + 1 / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
      exact hconst ▸ intervalIntegral.integral_mono_on hle1 intervalIntegrable_const hint1
        fun x hx ↦ Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
    have hm2 : (1 / 2 : ℝ) * f ((d + 1 : ℕ) : ℝ) ≤
        ∫ x in ((d : ℝ) + 1 / 2)..((d + 1 : ℕ) : ℝ), f x := by
      have hconst : ∫ _x in ((d : ℝ) + 1 / 2)..((d + 1 : ℕ) : ℝ), f ((d + 1 : ℕ) : ℝ) =
          (1 / 2 : ℝ) * f ((d + 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show (((d + 1 : ℕ) : ℝ) - ((d : ℝ) + 1 / 2)) = 1 / 2 by push_cast; ring]
      exact hconst ▸ intervalIntegral.integral_mono_on hle2 intervalIntegrable_const hint2
        fun x hx ↦ Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
    have hstrict : f ((d + 1 : ℕ) : ℝ) < f ((d : ℝ) + 1 / 2) :=
      Real.rpow_lt_rpow_of_neg (by linarith) (by push_cast; linarith) (by linarith)
    linarith
  have hint_union : (∫ x in Set.Ioc (d : ℝ) ((d + 1 : ℕ) : ℝ), f x) +
      (∫ x in Set.Ioi ((d + 1 : ℕ) : ℝ), f x) = ∫ x in Set.Ioi (d : ℝ), f x := by
    rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_Ioc hint_d1, Set.Ioc_union_Ioi_eq_Ioi (by push_cast; linarith)]
  linarith

/-- Whenever `a_K(n) ≤ η n^ε` and `r > ε + 1`, the explicit threshold `h_{K,ε}(r)` is a lower
bound for `h_K(r)`. -/
theorem approxThresholdH_le_thresholdH {K : Type*} [Field K] [NumberField K]
    {ε η r : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hbound : ∀ n : ℕ, 1 ≤ n → (idealNormCount K n : ℝ) ≤ η * (n : ℝ) ^ ε)
    (hr : ε + 1 < r) :
    approxThresholdH ε η r ≤ thresholdH K r := by
  have hr1 : 1 < r := by linarith
  rcases le_or_gt (approxThresholdH ε η r) 1 with hle1 | hge2
  · exact hle1.trans (thresholdH_ge_one K r)
  refine le_thresholdH_of_forall hr1 (by omega) fun d hd2 hdh ↦ ?_
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hq : -r + ε < -1 := by linarith
  have hs_rpow : Summable (fun k : ℕ ↦ ((d + 1 + k : ℕ) : ℝ) ^ (-r + ε)) :=
    ((Real.summable_nat_rpow (p := -r + ε)).mpr hq).comp_injective
      (show Function.Injective (fun k : ℕ ↦ d + 1 + k) from fun _ _ hab ↦ by dsimp at hab; omega)
  have htsum_bound :
      ∑' k : ℕ, (idealNormCount K (d + 1 + k) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-r) ≤
        η * ∑' k : ℕ, ((d + 1 + k : ℕ) : ℝ) ^ (-r + ε) := by
    rw [← tsum_mul_left]
    refine (summable_idealNormCount_add_mul_rpow K hr1 d).tsum_le_tsum (fun k ↦ ?_)
      (hs_rpow.mul_left η)
    have hk_pos : (0 : ℝ) < ((d + 1 + k : ℕ) : ℝ) := by positivity
    calc (idealNormCount K (d + 1 + k) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-r)
        ≤ (η * ((d + 1 + k : ℕ) : ℝ) ^ ε) * ((d + 1 + k : ℕ) : ℝ) ^ (-r) := by
          gcongr; exact hbound (d + 1 + k) (by omega)
      _ = η * ((d + 1 + k : ℕ) : ℝ) ^ (-r + ε) := by
          rw [mul_assoc, mul_comm (((d + 1 + k : ℕ) : ℝ) ^ ε), ← Real.rpow_add hk_pos,
            add_comm (-r) ε]
  have hint_strict : ∑' k : ℕ, ((d + 1 + k : ℕ) : ℝ) ^ (-r + ε) <
      (d : ℝ) ^ (-r + ε + 1) / (r - ε - 1) := by
    calc ∑' k : ℕ, ((d + 1 + k : ℕ) : ℝ) ^ (-r + ε)
        < ∫ x in Set.Ioi (d : ℝ), x ^ (-r + ε) := sum_rpow_add_lt_integral_Ioi hd1 hq
      _ = -(d : ℝ) ^ (-r + ε + 1) / (-r + ε + 1) := integral_Ioi_rpow_of_lt hq hd_pos
      _ = (d : ℝ) ^ (-r + ε + 1) / (r - ε - 1) := by
          rw [show -r + ε + 1 = -(r - ε - 1) by ring, div_neg, neg_div, neg_neg]
  have hr_sub : 0 < r - ε - 1 := by linarith
  have hbase_pos : 0 < (r - ε - 1) / η := div_pos hr_sub hη
  have hfloor : (d : ℝ) ≤ ((r - ε - 1) / η) ^ (1 / (1 + ε)) :=
    (show (d : ℝ) ≤ (approxThresholdH ε η r : ℝ) from mod_cast hdh).trans
      (Nat.floor_le (Real.rpow_nonneg hbase_pos.le _))
  have hpow_le : (d : ℝ) ^ (1 + ε) ≤ (r - ε - 1) / η :=
    (Real.rpow_le_rpow hd_pos.le hfloor (by linarith)).trans_eq
      (by rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one])
  have hrhs_le : η * ((d : ℝ) ^ (-r + ε + 1) / (r - ε - 1)) ≤ (d : ℝ) ^ (-r) := by
    have hrpow_split : (d : ℝ) ^ (-r + ε + 1) = (d : ℝ) ^ (1 + ε) * (d : ℝ) ^ (-r) := by
      rw [← Real.rpow_add hd_pos]; congr 1; ring
    have hmul : η / (r - ε - 1) * (d : ℝ) ^ (1 + ε) ≤ 1 := by
      calc η / (r - ε - 1) * (d : ℝ) ^ (1 + ε)
          ≤ η / (r - ε - 1) * ((r - ε - 1) / η) := by gcongr
        _ = 1 := by field_simp [hr_sub.ne', hη.ne']
    calc η * ((d : ℝ) ^ (-r + ε + 1) / (r - ε - 1))
        = (η / (r - ε - 1) * (d : ℝ) ^ (1 + ε)) * (d : ℝ) ^ (-r) := by rw [hrpow_split]; ring
      _ ≤ 1 * (d : ℝ) ^ (-r) := by gcongr
      _ = (d : ℝ) ^ (-r) := one_mul _
  exact (htsum_bound.trans_lt (mul_lt_mul_of_pos_left hint_strict hη)).trans_le hrhs_le

private theorem idealPrimeNormCount_absNorm_of_mem_frobeniusPrimeSet_one
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K 1) :
    idealPrimeNormCount K (Ideal.absNorm v.asIdeal) = Module.finrank ℚ K := by
  have hp : (Ideal.absNorm v.asIdeal).Prime := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]; exact Rat.HeightOneSpectrum.prime_natGenerator v
  have hncard_v : (v.asIdeal.primesOver (𝓞 K)).ncard = Module.finrank ℚ K :=
    (NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank).mp hv
  have hv_span : (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 K) =
      v.asIdeal.primesOver (𝓞 K) := by
    ext Q; simp only [Ideal.primesOver, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hQp, hQo⟩ ↦ ⟨hQp, (Ideal.liesOver_iff Q v.asIdeal).mpr ?_⟩,
      fun ⟨hQp, _⟩ ↦ ⟨hQp, Rat.HeightOneSpectrum.liesOver_span_absNorm v Q⟩⟩
    have hunder : Q.under (𝓞 ℚ) = v.asIdeal := by
      rw [Ideal.under_ringOfIntegers_rat_eq_map Q, ((Ideal.liesOver_iff Q _).mp hQo).symm,
        Ideal.map_span, Set.image_singleton, eq_intCast, Int.cast_natCast,
        Rat.RingOfIntegers.ideal_span_absNorm_eq_self]
    exact hunder.symm
  exact idealPrimeNormCount_eq_card_completelySplit K hp (hv_span ▸ hncard_v)

private theorem pow_finrank_add_one_le_prod_idealPrimeNormCount
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] {h : ℕ} {x : ℝ} (hx : x ≤ h) :
    (Module.finrank ℚ K + 1) ^ Nat.card {v : HeightOneSpectrum (𝓞 ℚ) //
        (Ideal.absNorm v.asIdeal : ℝ) ≤ x ∧
          v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K 1} ≤
      ∏ n ∈ Finset.Icc 2 h, (idealPrimeNormCount K n + 1) := by
  classical
  let Pset := (TauCeti.primesLE ℚ x).filter
    (· ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K 1)
  have hPset_card : Pset.card = Nat.card {v : HeightOneSpectrum (𝓞 ℚ) //
      (Ideal.absNorm v.asIdeal : ℝ) ≤ x ∧
        v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K 1} := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
    rw [Finset.mem_filter,
      TauCeti.mem_normLE (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal)]
  let Nset := Pset.image (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal)
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal)
      (Pset : Set (HeightOneSpectrum (𝓞 ℚ))) := fun v₁ _ v₂ _ h12 ↦ by
    dsimp only at h12
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at h12
    exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h12)
  have hN_sub : Nset ⊆ Finset.Icc 2 h := fun n hn ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
    have hv_le : (Ideal.absNorm v.asIdeal : ℝ) ≤ x :=
      (TauCeti.mem_normLE (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal)).mp
        (Finset.mem_filter.mp hv).1
    exact Finset.mem_Icc.mpr ⟨NumberField.HeightOneSpectrum.one_lt_absNorm v,
      by exact_mod_cast hv_le.trans hx⟩
  have hprod_eq : ∏ n ∈ Nset, (idealPrimeNormCount K n + 1) =
      (Module.finrank ℚ K + 1) ^ Nset.card := by
    rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun n hn ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
    rw [idealPrimeNormCount_absNorm_of_mem_frobeniusPrimeSet_one K (Finset.mem_filter.mp hv).2]
  rw [← hPset_card, ← Finset.card_image_of_injOn hinj, ← hprod_eq]
  exact Finset.prod_le_prod_of_subset_of_one_le hN_sub fun n _ _ ↦ by omega

/-- Asymptotic exponential lower bound on `C_{r,K}` for a finite Galois extension `K / ℚ`. -/
theorem exists_lowerBound_connectedComponentCount_galois
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] {ε : ℝ} (hε : 0 < ε) :
    ∃ μ > 0, ∃ r₀ > 0, ∀ r : ℝ, r₀ < r →
      ∃ N : ℕ, (N : ℕ∞) ≤ connectedComponentCount (r : ℂ) K (1 : DirichletCharacter ℂ 1) ∧
        μ * (r ^ (1 / (1 + ε)) / Real.log r) < Real.log (N : ℝ) := by
  classical
  obtain ⟨η, hη, hbound⟩ := exists_eta_idealNormCount_le K hε
  let s : ℕ := Module.finrank ℚ K
  have hs_pos : 1 ≤ s := Module.finrank_pos
  have hs_real : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hlog_s1 : 0 < Real.log ((s : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < s + 1))
  have hdens : Tendsto
      (fun x : ℝ ↦ TauCeti.primeCount ℚ (NumberField.Chebotarev.frobeniusPrimeSet ℚ K 1) x /
        (x / Real.log x)) atTop (𝓝 (1 / (s : ℝ))) :=
    NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log.mp
      (NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet_one ℚ K)
  have hev_dens : ∀ᶠ x : ℝ in atTop, (1 / (2 * (s : ℝ))) * (x / Real.log x) ≤
      TauCeti.primeCount ℚ (NumberField.Chebotarev.frobeniusPrimeSet ℚ K 1) x := by
    have hlt : 1 / (2 * (s : ℝ)) < 1 / (s : ℝ) := one_div_lt_one_div_of_lt hs_real (by linarith)
    filter_upwards [(tendsto_order.1 hdens).1 _ hlt, eventually_gt_atTop (2 : ℝ)] with x hx hx2
    exact (le_div_iff₀ (div_pos (by linarith) (Real.log_pos (by linarith)))).mp hx.le
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev_dens
  let g : ℝ → ℝ := fun r ↦ ((r - ε - 1) / η) ^ (1 / (1 + ε))
  have hg_tendsto : Tendsto g atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (1 + ε))).comp
      (((tendsto_atTop_add_const_right atTop (-(ε + 1)) tendsto_id).congr
        fun r ↦ by dsimp; ring).atTop_div_const hη)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hg_tendsto.eventually_ge_atTop (max 4 (2 * max X₀ 2)))
  let r₀ : ℝ := max (max (2 * (ε + 1)) (max 2 (Real.exp |Real.log η|))) R₁
  have hr₀_pos : 0 < r₀ := by
    have : 2 ≤ r₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith
  let c₁ : ℝ := (1 / 2) * (2 * η) ^ (-(1 / (1 + ε)))
  have hc₁_pos : 0 < c₁ := by positivity
  let μ : ℝ := (1 / 2) * ((1 / (2 * (s : ℝ))) * Real.log ((s : ℝ) + 1) * (c₁ * (1 + ε) / 2))
  refine ⟨μ, by positivity, r₀, hr₀_pos, fun r hr ↦ ?_⟩
  have hr_2eps : 2 * (ε + 1) ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr.le)
  have hr_2 : 2 ≤ r :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr.le))
  have hr_exp : Real.exp |Real.log η| ≤ r :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr.le))
  have hr_gt : ε + 1 < r := by linarith
  have hr1 : 1 < r := by linarith
  have hr_pos : 0 < r := by linarith
  have hg_ge : max 4 (2 * max X₀ 2) ≤ g r := hR₁ r ((le_max_right _ _).trans hr.le)
  have hg4 : 4 ≤ g r := (le_max_left _ _).trans hg_ge
  have hg2X : 2 * max X₀ 2 ≤ g r := (le_max_right _ _).trans hg_ge
  let h' : ℕ := approxThresholdH ε η r
  have hh'_fl : g r < (h' : ℝ) + 1 := Nat.lt_floor_add_one (g r)
  have hh'_ge_half : (1 / 2 : ℝ) * g r ≤ (h' : ℝ) := by linarith
  have hh'_ge_X₀ : X₀ ≤ (h' : ℝ) := (le_max_left X₀ 2).trans (by linarith)
  have hh'_ge_2 : (2 : ℝ) ≤ (h' : ℝ) := (le_max_right X₀ 2).trans (by linarith)
  have hh'_le_g : (h' : ℝ) ≤ g r := Nat.floor_le (by linarith)
  have hg_low : (2 * η) ^ (-(1 / (1 + ε))) * r ^ (1 / (1 + ε)) ≤ g r := by
    have hrpow_le := Real.rpow_le_rpow (by positivity)
      (show r / (2 * η) ≤ (r - ε - 1) / η by
        rw [show r / (2 * η) = (r / 2) / η by ring]; gcongr; linarith)
      (by positivity : 0 ≤ 1 / (1 + ε))
    rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm] at hrpow_le
    exact hrpow_le
  have hh'_low : c₁ * r ^ (1 / (1 + ε)) ≤ (h' : ℝ) :=
    (show c₁ * r ^ (1 / (1 + ε)) =
        (1 / 2) * ((2 * η) ^ (-(1 / (1 + ε))) * r ^ (1 / (1 + ε))) by dsimp [c₁]; ring).symm ▸
      (mul_le_mul_of_nonneg_left hg_low (by positivity)).trans hh'_ge_half
  have hlogh'_pos : 0 < Real.log (h' : ℝ) := Real.log_pos (by linarith)
  have hlogh'_up : Real.log (h' : ℝ) ≤ (2 / (1 + ε)) * Real.log r := by
    have h_abs : |Real.log η| ≤ Real.log r :=
      (Real.log_exp |Real.log η|).symm ▸ Real.log_le_log (Real.exp_pos _) hr_exp
    have hneg_log : -Real.log η ≤ Real.log r := (neg_le_abs _).trans h_abs
    have hg_up : g r ≤ (r / η) ^ (1 / (1 + ε)) :=
      Real.rpow_le_rpow (div_nonneg (by linarith) hη.le) (by gcongr; linarith) (by positivity)
    calc Real.log (h' : ℝ) ≤ Real.log ((r / η) ^ (1 / (1 + ε))) :=
          Real.log_le_log (by linarith) (hh'_le_g.trans hg_up)
      _ = (1 / (1 + ε)) * (Real.log r - Real.log η) := by
          rw [Real.log_rpow (by positivity), Real.log_div hr_pos.ne' hη.ne']
      _ ≤ (1 / (1 + ε)) * (2 * Real.log r) := by gcongr; linarith
      _ = (2 / (1 + ε)) * Real.log r := by ring
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  have hcount_lb : (1 / (2 * (s : ℝ))) * ((c₁ * (1 + ε) / 2) *
      (r ^ (1 / (1 + ε)) / Real.log r)) ≤
      TauCeti.primeCount ℚ (NumberField.Chebotarev.frobeniusPrimeSet ℚ K 1) (h' : ℝ) := by
    have hq_lb : (c₁ * (1 + ε) / 2) * (r ^ (1 / (1 + ε)) / Real.log r) ≤
        (h' : ℝ) / Real.log (h' : ℝ) := by
      calc (c₁ * (1 + ε) / 2) * (r ^ (1 / (1 + ε)) / Real.log r)
          = (c₁ * r ^ (1 / (1 + ε))) / ((2 / (1 + ε)) * Real.log r) := by field_simp
        _ ≤ (h' : ℝ) / Real.log (h' : ℝ) := div_le_div₀ (by positivity) hh'_low hlogh'_pos hlogh'_up
    exact (mul_le_mul_of_nonneg_left hq_lb (by positivity)).trans (hX₀ (h' : ℝ) hh'_ge_X₀)
  let N : ℕ := ∏ n ∈ Finset.Icc 2 (thresholdH K r), (idealPrimeNormCount K n + 1)
  let cnt : ℕ := Nat.card {v : HeightOneSpectrum (𝓞 ℚ) //
    (Ideal.absNorm v.asIdeal : ℝ) ≤ (h' : ℝ) ∧
      v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K 1}
  have hcnt_cast : (cnt : ℝ) =
      TauCeti.primeCount ℚ (NumberField.Chebotarev.frobeniusPrimeSet ℚ K 1) (h' : ℝ) := by
    rw [TauCeti.primeCount_eq_card, ← Nat.card_eq_finsetCard]
    congr 1; refine Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
    rw [Finset.mem_filter,
      TauCeti.mem_normLE (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal)]
  have hpow_le_N : (s + 1) ^ cnt ≤ N := pow_finrank_add_one_le_prod_idealPrimeNormCount K
    (by exact_mod_cast approxThresholdH_le_thresholdH hε hη hbound hr_gt)
  have hlogN : (cnt : ℝ) * Real.log ((s : ℝ) + 1) ≤ Real.log (N : ℝ) := by
    calc (cnt : ℝ) * Real.log ((s : ℝ) + 1)
        = Real.log (((s + 1 : ℕ) : ℝ) ^ cnt) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hpow_le_N)
  have hterm_pos : 0 < μ * (r ^ (1 / (1 + ε)) / Real.log r) := by positivity
  have hfinal_le : 2 * (μ * (r ^ (1 / (1 + ε)) / Real.log r)) ≤ Real.log (N : ℝ) := by
    calc 2 * (μ * (r ^ (1 / (1 + ε)) / Real.log r))
        = (1 / (2 * (s : ℝ)) * (c₁ * (1 + ε) / 2 * (r ^ (1 / (1 + ε)) / Real.log r))) *
            Real.log ((s : ℝ) + 1) := by dsimp [μ]; ring
      _ ≤ (cnt : ℝ) * Real.log ((s : ℝ) + 1) := by rw [hcnt_cast]; gcongr
      _ ≤ Real.log (N : ℝ) := hlogN
  exact ⟨N, prod_idealPrimeNormCount_add_one_le_connectedComponentCount hr1 K, by linarith⟩

/-- If `C_{r,K} = c` as a natural number for `r > r₀`, then
`\log c > μ_{K,ε} r^{1/(1+ε)} / \log r` for Galois extensions `K / ℚ`. -/
theorem log_connectedComponentCount_gt_of_eq
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] {ε : ℝ} (hε : 0 < ε) :
    ∃ μ > 0, ∃ r₀ > 0, ∀ r : ℝ, r₀ < r → ∀ c : ℕ,
      connectedComponentCount (r : ℂ) K (1 : DirichletCharacter ℂ 1) = c →
        μ * (r ^ (1 / (1 + ε)) / Real.log r) < Real.log (c : ℝ) := by
  obtain ⟨μ, hμ, r₀, hr₀, hbound⟩ := exists_lowerBound_connectedComponentCount_galois K hε
  refine ⟨μ, hμ, max r₀ 1, by positivity, fun r hr c hc ↦ ?_⟩
  obtain ⟨N, hN_conn, hlogN⟩ := hbound r ((le_max_left r₀ 1).trans_lt hr)
  have hN_le_c : N ≤ c := by rw [hc] at hN_conn; exact Nat.cast_le.mp hN_conn
  have hr1 : 1 < r := (le_max_right r₀ 1).trans_lt hr
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) hlogN.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    by_contra! h0
    have hN0 : N = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg N)
    rw [hN0, Nat.cast_zero, Real.log_zero] at hlog_pos; linarith
  exact hlogN.trans_le (Real.log_le_log hN_pos (by exact_mod_cast hN_le_c))

/-- For every finite Galois extension `K / ℚ` and `ε > 0`, there exist `μ, r₀ > 0` such that
for all `r > r₀`, `C_{r,K}` is finite and
`μ * (r ^ (1 / (1 + ε)) / Real.log r) < Real.log ((C_{r,K}).toNat : ℝ)`. -/
theorem log_connectedComponentCount_gt
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] {ε : ℝ} (hε : 0 < ε) :
    ∃ μ > 0, ∃ r₀ > 0, ∀ r : ℝ, r₀ < r →
      connectedComponentCount (r : ℂ) K (1 : DirichletCharacter ℂ 1) < ⊤ ∧
      μ * (r ^ (1 / (1 + ε)) / Real.log r) <
        Real.log ((connectedComponentCount (r : ℂ) K (1 : DirichletCharacter ℂ 1)).toNat : ℝ) := by
  obtain ⟨μ, hμ, r₀, _, hbound⟩ := log_connectedComponentCount_gt_of_eq K hε
  refine ⟨μ, hμ, max r₀ 1, by positivity, fun r hr ↦ ?_⟩
  have hlt := connectedComponentCount_lt_top_of_isRealCharacter
    ((le_max_right r₀ 1).trans_lt hr) K (isRealCharacter_one (m := 1))
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  refine ⟨hlt, ?_⟩
  rw [← hc, ENat.toNat_natCast]
  exact hbound r ((le_max_left r₀ 1).trans_lt hr) c hc.symm

/-- Fixing a finite Galois extension `K / ℚ`, `C_{r,K}` is unbounded as `r > 1` grows. -/
theorem unbounded_connectedComponentCount_of_isGalois
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (M : ℕ) :
    ∃ r : ℝ, 1 < r ∧ (M : ℕ∞) < connectedComponentCount (r : ℂ) K (1 : DirichletCharacter ℂ 1) := by
  obtain ⟨μ, hμ, r₀, _, hbound⟩ := exists_lowerBound_connectedComponentCount_galois K one_pos
  have hlog_rpow : ∀ᶠ r : ℝ in atTop, Real.log r ≤ r ^ (1 / 4 : ℝ) := by
    have h := (_root_.isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).bound zero_lt_one
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with r hr_bd hr1
    rw [Real.norm_of_nonneg (Real.log_pos hr1).le, Real.norm_of_nonneg (by positivity), one_mul]
      at hr_bd
    exact hr_bd
  have htend : Tendsto (fun r : ℝ ↦ μ * r ^ (1 / 4 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hμ (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4))
  obtain ⟨r, ⟨hlog_le, hmul_gt⟩, hr_gt⟩ := ((hlog_rpow.and
    (htend.eventually_gt_atTop (Real.log ((M + 1 : ℕ) : ℝ)))).and
      (eventually_gt_atTop (max r₀ 1))).exists
  have hr1 : 1 < r := (le_max_right r₀ 1).trans_lt hr_gt
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  obtain ⟨N, hN_conn, hlogN⟩ := hbound r ((le_max_left r₀ 1).trans_lt hr_gt)
  have hpow_le : r ^ (1 / 4 : ℝ) ≤ r ^ (1 / (1 + (1 : ℝ))) / Real.log r := by
    rw [le_div_iff₀ hlogr_pos]
    calc r ^ (1 / 4 : ℝ) * Real.log r ≤ r ^ (1 / 4 : ℝ) * r ^ (1 / 4 : ℝ) := by gcongr
      _ = r ^ (1 / 4 + 1 / 4 : ℝ) := (Real.rpow_add hr_pos _ _).symm
      _ = r ^ (1 / (1 + (1 : ℝ))) := by norm_num
  have hlog_lt : Real.log ((M + 1 : ℕ) : ℝ) < Real.log (N : ℝ) :=
    hmul_gt.trans ((mul_le_mul_of_nonneg_left hpow_le hμ.le).trans_lt hlogN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    by_contra! h0
    have hN0 : N = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg N)
    rw [hN0, Nat.cast_zero, Real.log_zero] at hlog_lt
    linarith [Real.log_natCast_nonneg (M + 1)]
  have hM_lt_N : M < N := by
    have : ((M + 1 : ℕ) : ℝ) < (N : ℝ) := (Real.log_lt_log_iff (by positivity) hN_pos).mp hlog_lt
    exact Nat.lt_of_succ_le (by exact_mod_cast this.le)
  exact ⟨r, hr1, lt_of_lt_of_le (Nat.cast_lt.mpr hM_lt_N) hN_conn⟩

end Papers.arxiv_2605_26482
