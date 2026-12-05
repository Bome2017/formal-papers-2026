module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, "Asymptotics of the d'Arcais
   Numbers at Small $k$", arXiv:2601.18599, https://arxiv.org/abs/2601.18599. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Weighted Divisor-Sum Convolutions and Asymptotics

This module formalizes the real-exponent divisor power sums, weighted divisor convolutions,
the real Beta integral and real Riemann zeta function on `(1, ∞)`, the arithmetic progression
Beta-integral approximation, the coprime double zeta series identity, and the main asymptotic
formula for weighted convolutions of negative-exponent divisor sums.

## Main declarations

* `Papers.arxiv_2601_18599.realSigma`: real divisor power sum `σ_p(n) = ∑_{d ∣ n} d^p`.
* `Papers.arxiv_2601_18599.weightedSigma`: weighted divisor sum `σ_p^{(q)}(n) = n^q σ_p(n)`.
* `Papers.arxiv_2601_18599.divisorConv`: additive convolution `S_{r,s}^{(a,b)}(n)`.
* `Papers.arxiv_2601_18599.unweightedDivisorConv`: unweighted additive convolution `S_{r,s}(n)`.
* `Papers.arxiv_2601_18599.realBeta`: real Euler Beta integral on `[0, 1]`.
* `Papers.arxiv_2601_18599.realZeta`: real part of `riemannZeta` for real arguments.
* `Papers.arxiv_2601_18599.abs_sum_Icc_modEq_rpow_sub_realBeta_le`: uniform explicit error bound
  for Beta-type sums along arithmetic progressions.
* `Papers.arxiv_2601_18599.isBigO_sum_Icc_modEq_rpow_sub_realBeta`: asymptotic Beta-integral
  estimate along arithmetic progressions.
* `Papers.arxiv_2601_18599.tsum_coprime_rpow_neg_mul`: coprime double Dirichlet series identity
  `∑_{(m,n)=1} m^{-r} n^{-s} = ζ(r) ζ(s) / ζ(r + s)`.
* `Papers.arxiv_2601_18599.isEquivalent_divisorConv`: main asymptotic equivalence for
  `S_{-r,-s}^{(a,b)}(n)` as `n → ∞`.
* `Papers.arxiv_2601_18599.isEquivalent_unweightedDivisorConv`: Ramanujan's asymptotic formula
  for unweighted divisor convolutions `S_{r,s}(n)`.

## Source correspondence

* `dArcaisSmall.tex`, Section 2: definitions of
  `\sigma_p(n)`, `\sigma_p^{(q)}(n)`, `S_{r,s}^{(a,b)}(n)`, `S_{r,s}(n)`, main asymptotic theorem,
  and Ramanujan's unweighted specialization.
* `dArcaisSmall.tex`, Section 4: progression Beta-integral lemma,
  coprime double zeta series lemma, Chinese remainder congruence reduction, and proof of the main
  asymptotic formula.

## Formalization Notes

None.
-/

public section

open Filter Asymptotics MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2601_18599

/-! ### Real divisor power sums and weighted divisor convolutions -/

/-- The real-exponent divisor power sum `σ_p(n) = ∑_{d ∣ n} d^p`, vanishing at `n = 0`. -/
noncomputable def realSigma (p : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ) ^ p

theorem realSigma_def (p : ℝ) (n : ℕ) : realSigma p n = ∑ d ∈ n.divisors, (d : ℝ) ^ p := by rfl

@[simp, grind =] theorem realSigma_zero (p : ℝ) : realSigma p 0 = 0 := by simp [realSigma]

@[simp, grind =] theorem realSigma_one (p : ℝ) : realSigma p 1 = 1 := by simp [realSigma]

@[simp]
theorem realSigma_natCast (k n : ℕ) :
    realSigma (k : ℝ) n = (ArithmeticFunction.sigma k n : ℝ) := by
  simp [realSigma, ArithmeticFunction.sigma_apply]

/-- For `p = -1`, `realSigma (-1) n` is the sum of reciprocals of divisors of `n`. -/
theorem realSigma_neg_one_eq_sum_inv {n : ℕ} :
    realSigma (-1) n = ∑ d ∈ n.divisors, 1 / (d : ℝ) := by
  rw [realSigma]; exact Finset.sum_congr rfl fun d _ ↦ by rw [Real.rpow_neg_one, one_div]

/-- Reciprocity identity `σ_{-p}(n) = σ_p(n) / n^p` for `n ≥ 1`. -/
theorem realSigma_neg {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    realSigma (-p) n = realSigma p n / (n : ℝ) ^ p := by
  have hcast_pos : 0 < (n : ℝ) := by positivity
  rw [realSigma, realSigma, Finset.sum_div, ← Nat.sum_div_divisors n (fun d ↦ (d : ℝ) ^ (-p))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd_pos.ne',
    Real.rpow_neg (div_nonneg hcast_pos.le hd_pos.le), Real.div_rpow hcast_pos.le hd_pos.le,
    inv_div]

/-- Relation `σ_{-1}(n) = σ_1(n) / n` for `n ≥ 1`. -/
theorem realSigma_neg_one {n : ℕ} (hn : 1 ≤ n) :
    realSigma (-1) n = (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) := by
  have h1 : realSigma (1 : ℝ) n = (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast realSigma_natCast 1 n
  simpa [h1] using realSigma_neg hn 1

theorem realSigma_nonneg (p : ℝ) (n : ℕ) : 0 ≤ realSigma p n :=
  Finset.sum_nonneg fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) p

/-- Every real divisor power sum satisfies `1 ≤ σ_p(n)` for `n ≥ 1`, since `1 ∣ n`. -/
theorem one_le_realSigma {n : ℕ} (hn : 1 ≤ n) (p : ℝ) : 1 ≤ realSigma p n := by
  rw [realSigma]
  simpa using Finset.single_le_sum (fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) p)
    (Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩)

/-- Positivity `0 < σ_p(n)` for `n ≥ 1`. -/
theorem realSigma_pos {n : ℕ} (hn : 1 ≤ n) (p : ℝ) : 0 < realSigma p n :=
  lt_of_lt_of_le one_pos (one_le_realSigma hn p)

/-- Multiplicativity of `realSigma p` on coprime natural numbers. -/
theorem realSigma_mul_of_coprime {m n : ℕ} (h : m.Coprime n) (p : ℝ) :
    realSigma p (m * n) = realSigma p m * realSigma p n := by
  let f : ArithmeticFunction ℝ := ⟨fun k ↦ if k = 0 then 0 else (k : ℝ) ^ p, by simp⟩
  have hf_mult : f.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [f], fun {a b} ha hb _ ↦ ?_⟩
    simp only [f, ArithmeticFunction.coe_mk, ha, hb, mul_ne_zero ha hb, ite_false, Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  have h_eq : ∀ k : ℕ, ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * f) k =
      realSigma p k := fun k ↦ by
    rw [ArithmeticFunction.coe_zeta_mul_apply, realSigma]
    exact Finset.sum_congr rfl fun d hd ↦ by simp [f, (Nat.pos_of_mem_divisors hd).ne']
  simpa only [h_eq] using
    (ArithmeticFunction.isMultiplicative_zeta.natCast.mul hf_mult).map_mul_of_coprime h

/-- Closed-form geometric evaluation of `realSigma d (p ^ a)` at a prime power for `d ≠ 0`. -/
theorem realSigma_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) {d : ℝ} (hd : d ≠ 0) :
    realSigma d (p ^ a) = ((p : ℝ) ^ (d * (a + 1 : ℝ)) - 1) / ((p : ℝ) ^ d - 1) := by
  have hp_gt1 : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hpd_ne : (p : ℝ) ^ d ≠ 1 := fun h1 ↦ by
    have := congr_arg Real.log h1
    rw [Real.log_rpow hp_pos, Real.log_one] at this
    exact (mul_ne_zero hd (Real.log_pos hp_gt1).ne') this
  rw [realSigma, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp_rw [Function.Embedding.coeFn_mk, show ∀ k : ℕ, ((p ^ k : ℕ) : ℝ) ^ d = ((p : ℝ) ^ d) ^ k
    from fun k ↦ by rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm,
      Real.rpow_mul hp_pos.le, Real.rpow_natCast]]
  rw [geom_sum_eq hpd_ne, ← Real.rpow_natCast ((p : ℝ) ^ d) (a + 1), ← Real.rpow_mul hp_pos.le,
    Nat.cast_add, Nat.cast_one]

/-- Weighted divisor power sum `σ_p^{(q)}(n) = n^q σ_p(n)`. -/
noncomputable def weightedSigma (p q : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ q * realSigma p n

theorem weightedSigma_def (p q : ℝ) (n : ℕ) :
    weightedSigma p q n = (n : ℝ) ^ q * realSigma p n := by rfl

@[simp]
theorem weightedSigma_zero_exp (p : ℝ) (n : ℕ) : weightedSigma p 0 n = realSigma p n := by
  simp [weightedSigma]

/-- When `n ≥ 1`, `σ_{-p}^{(p)}(n) = n^p σ_{-p}(n) = σ_p(n)`. -/
theorem weightedSigma_neg_self {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    weightedSigma (-p) p n = realSigma p n := by
  rw [weightedSigma, realSigma_neg hn p,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by positivity : 0 < (n : ℝ)) p).ne']

/-- Additive convolution `S_{r,s}^{(a,b)}(n) = ∑_{k=1}^{n-1} σ_r^{(a)}(k) σ_s^{(b)}(n - k)`
of weighted divisor sums. -/
noncomputable def divisorConv (a b r s : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (n - 1), weightedSigma r a k * weightedSigma s b (n - k)

theorem divisorConv_def (a b r s : ℝ) (n : ℕ) :
    divisorConv a b r s n =
      ∑ k ∈ Finset.Icc 1 (n - 1), weightedSigma r a k * weightedSigma s b (n - k) := by rfl

/-- Expanded representation `S_{r,s}^{(a,b)}(n) = ∑_{k=1}^{n-1} k^a σ_r(k) (n-k)^b σ_s(n-k)`. -/
theorem divisorConv_eq_sum (a b r s : ℝ) (n : ℕ) :
    divisorConv a b r s n =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (k : ℝ) ^ a * realSigma r k * ((n - k : ℕ) : ℝ) ^ b * realSigma s (n - k) := by
  rw [divisorConv]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [weightedSigma]; ring

/-- Unweighted additive divisor convolution `S_{r,s}(n) = ∑_{k=1}^{n-1} σ_r(k) σ_s(n - k)`. -/
noncomputable def unweightedDivisorConv (r s : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (n - 1), realSigma r k * realSigma s (n - k)

theorem unweightedDivisorConv_def (r s : ℝ) (n : ℕ) :
    unweightedDivisorConv r s n =
      ∑ k ∈ Finset.Icc 1 (n - 1), realSigma r k * realSigma s (n - k) := by rfl

/-- Specializing `(a, b) = (r, s)` in `S_{-r,-s}^{(a,b)}(n)` recovers `S_{r,s}(n)`. -/
theorem divisorConv_eq_unweightedDivisorConv (r s : ℝ) (n : ℕ) :
    divisorConv r s (-r) (-s) n = unweightedDivisorConv r s n := by
  rw [divisorConv, unweightedDivisorConv]
  exact Finset.sum_congr rfl fun k hk ↦ by
    simp only [Finset.mem_Icc] at hk
    rw [weightedSigma_neg_self hk.1 r, weightedSigma_neg_self (by omega) s]

/-! ### Real Euler Beta integral and real Riemann zeta function -/

/-- The real Euler Beta integral `B(α, β) = ∫_{0}^{1} x^{α - 1} (1 - x)^{β - 1} dx`. -/
noncomputable def realBeta (α β : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (β - 1)

theorem realBeta_def (α β : ℝ) :
    realBeta α β = ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (β - 1) := by rfl

/-- Gamma quotient identity `B(α, β) = Γ(α) Γ(β) / Γ(α + β)` for `α, β > 0`. -/
theorem realBeta_eq_gamma_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    realBeta α β = Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
  rw [realBeta, TauCeti.integral_rpow_mul_one_sub_rpow hα hβ, ProbabilityTheory.beta]

/-- Positivity of `realBeta α β` for `α, β > 0`. -/
theorem realBeta_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < realBeta α β := by
  rw [realBeta_eq_gamma_div hα hβ]; exact ProbabilityTheory.beta_pos hα hβ

/-- The real Riemann zeta function `ζ(s) = Re(ζ(s))` for real arguments `s : ℝ`. -/
noncomputable def realZeta (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

theorem realZeta_def (s : ℝ) : realZeta s = (riemannZeta (s : ℂ)).re := by rfl

/-- For `1 < s`, `hasSum_realZeta` expresses `realZeta s` as the real `p`-series over `ℕ+`. -/
theorem hasSum_realZeta {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-s)) (realZeta s) := by
  have hs_re : 1 < ((s : ℂ)).re := by simpa using hs
  have hsum_nat : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-s))) :=
    ((_root_.summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)).congr fun n ↦ by
      push_cast; rw [Real.rpow_neg (by positivity)]
  have hcast : riemannZeta (s : ℂ) = ↑(∑' n : ℕ, (n + 1 : ℝ) ^ (-s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hn_pos : 0 ≤ (n + 1 : ℝ) := by positivity
    rw [show (n + 1 : ℂ) = ↑(n + 1 : ℝ) by push_cast; rfl,
      ← Complex.ofReal_cpow hn_pos, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg hn_pos]
  rw [realZeta, hcast, Complex.ofReal_re]
  refine ((Equiv.pnatEquivNat).hasSum_iff.mpr hsum_nat.hasSum).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.pnatEquivNat_apply]
  rw [show ((n.natPred : ℝ) + 1) = ((n : ℕ) : ℝ) by exact_mod_cast Nat.sub_add_cancel n.pos]

/-- For `1 < s`, `riemannZeta (s : ℂ)` is real and equals `(realZeta s : ℂ)`. -/
theorem ofReal_realZeta {s : ℝ} (hs : 1 < s) :
    (realZeta s : ℂ) = riemannZeta (s : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs),
    (hasSum_realZeta hs).tsum_eq.symm, Complex.ofReal_tsum,
    ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  refine tsum_congr fun n ↦ ?_
  have hn_pos : 0 ≤ (n + 1 : ℝ) := by positivity
  rw [show ((Equiv.pnatEquivNat.symm n : ℕ) : ℝ) = (n : ℝ) + 1 by simp [Equiv.pnatEquivNat],
    Real.rpow_neg hn_pos, Complex.ofReal_inv, Complex.ofReal_cpow hn_pos, one_div]
  push_cast; rfl

/-- Series formula `realZeta s = ∑' n : ℕ+, n^{-s}` for `1 < s`. -/
theorem realZeta_eq_tsum {s : ℝ} (hs : 1 < s) :
    realZeta s = ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-s) := (hasSum_realZeta hs).tsum_eq.symm

/-- Strict lower bound `1 < ζ(s)` for `1 < s`. -/
theorem one_lt_realZeta {s : ℝ} (hs : 1 < s) : 1 < realZeta s := by
  rw [realZeta_eq_tsum hs]
  have h12 := (hasSum_realZeta hs).summable.sum_le_tsum ({1, 2} : Finset ℕ+) fun _ _ ↦ by positivity
  rw [Finset.sum_pair (by decide : (1 : ℕ+) ≠ 2)] at h12
  have h2pos : 0 < (((2 : ℕ+) : ℕ) : ℝ) ^ (-s) := by positivity
  have h1eq : (((1 : ℕ+) : ℕ) : ℝ) ^ (-s) = 1 := by simp
  linarith

/-- Positivity `0 < ζ(s)` for `1 < s`. -/
theorem realZeta_pos {s : ℝ} (hs : 1 < s) : 0 < realZeta s :=
  lt_trans zero_lt_one (one_lt_realZeta hs)

theorem realZeta_ne_zero {s : ℝ} (hs : 1 < s) : realZeta s ≠ 0 := (realZeta_pos hs).ne'

/-- Evaluation `ζ(2) = π^2 / 6`. -/
theorem realZeta_two : realZeta 2 = Real.pi ^ 2 / 6 := by
  rw [realZeta, show ((2 : ℝ) : ℂ) = 2 by norm_num, riemannZeta_two]; norm_cast

/-- Evaluation `ζ(4) = π^4 / 90`. -/
theorem realZeta_four : realZeta 4 = Real.pi ^ 4 / 90 := by
  rw [realZeta, show ((4 : ℝ) : ℂ) = 4 by norm_num, riemannZeta_four]; norm_cast

/-- Divisor reciprocal-power bound `σ_{-s}(n) ≤ ζ(s)` for `1 < s` and `n ≥ 1`. -/
theorem realSigma_le_realZeta {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 1 ≤ n) :
    realSigma (-s) n ≤ realZeta s := by
  rw [realSigma, realZeta_eq_tsum hs]
  let emb : { d // d ∈ n.divisors } ↪ ℕ+ :=
    ⟨fun d ↦ ⟨d.1, Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.2) (by omega)⟩,
      fun _ _ hab ↦ Subtype.ext (congrArg PNat.val hab)⟩
  rw [show ∑ d ∈ n.divisors, (d : ℝ) ^ (-s) =
      ∑ d ∈ n.divisors.attach.map emb, ((d : ℕ) : ℝ) ^ (-s) by
    rw [Finset.sum_map, ← Finset.sum_attach n.divisors]; rfl]
  exact (hasSum_realZeta hs).summable.sum_le_tsum _ fun _ _ ↦ by positivity

/-- Logarithmic upper bound `σ_{-1}(n) ≤ 1 + log n` for `n ≥ 1`. -/
theorem realSigma_neg_one_le {n : ℕ} (hn : 1 ≤ n) : realSigma (-1) n ≤ 1 + Real.log n := by
  calc realSigma (-1) n = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
        simp_rw [realSigma_neg_one_eq_sum_inv, one_div]
    _ ≤ ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun d hd ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
            Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩) fun _ _ _ ↦ by positivity
    _ ≤ 1 + Real.log n := by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log n

/-! ### Coprime double Dirichlet series (Section 4, second lemma) -/

private def gcdFactorEquiv :
    (ℕ+ × { p : ℕ+ × ℕ+ // (p.1 : ℕ).Coprime (p.2 : ℕ) }) ≃ (ℕ+ × ℕ+) where
  toFun x := (x.1 * x.2.1.1, x.1 * x.2.1.2)
  invFun p :=
    let g : ℕ := Nat.gcd (p.1 : ℕ) (p.2 : ℕ)
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ p.1.pos
    (⟨g, hg⟩, ⟨(⟨(p.1 : ℕ) / g, Nat.div_pos (Nat.le_of_dvd p.1.pos (Nat.gcd_dvd_left _ _)) hg⟩,
      ⟨(p.2 : ℕ) / g, Nat.div_pos (Nat.le_of_dvd p.2.pos (Nat.gcd_dvd_right _ _)) hg⟩),
      Nat.coprime_div_gcd_div_gcd hg⟩)
  left_inv := by
    rintro ⟨w, ⟨⟨i, j⟩, hij⟩⟩
    have hg : Nat.gcd ((w * i : ℕ+) : ℕ) ((w * j : ℕ+) : ℕ) = (w : ℕ) := by
      rw [PNat.mul_coe, PNat.mul_coe, Nat.gcd_mul_left, hij.gcd_eq_one, mul_one]
    exact Prod.ext (PNat.eq hg) (Subtype.ext (Prod.ext
      (PNat.eq (by
        change ((w * i : ℕ+) : ℕ) / _ = _; rw [hg, PNat.mul_coe, Nat.mul_div_right _ w.pos]))
      (PNat.eq (by
        change ((w * j : ℕ+) : ℕ) / _ = _; rw [hg, PNat.mul_coe, Nat.mul_div_right _ w.pos]))))
  right_inv := fun ⟨a, b⟩ ↦ Prod.ext
    (PNat.eq (Nat.mul_div_cancel' (Nat.gcd_dvd_left (a : ℕ) (b : ℕ))))
    (PNat.eq (Nat.mul_div_cancel' (Nat.gcd_dvd_right (a : ℕ) (b : ℕ))))

/-- Evaluation of the coprime double Dirichlet series: for `1 < r` and `1 < s`,
`∑_{m=1}^∞ ∑_{n=1, (m,n)=1}^∞ m^{-r} n^{-s} = ζ(r) ζ(s) / ζ(r + s)`. -/
theorem tsum_coprime_rpow_neg_mul {r s : ℝ} (hr : 1 < r) (hs : 1 < s) :
    (∑' m : ℕ+, ∑' n : ℕ+,
      if (m : ℕ).Coprime (n : ℕ) then ((m : ℕ) : ℝ) ^ (-r) * ((n : ℕ) : ℝ) ^ (-s) else 0) =
      realZeta r * realZeta s / realZeta (r + s) := by
  have hrs : 1 < r + s := by linarith
  have hsum_r : Summable (fun m : ℕ+ ↦ ((m : ℕ) : ℝ) ^ (-r)) := (hasSum_realZeta hr).summable
  have hsum_s : Summable (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-s)) := (hasSum_realZeta hs).summable
  have hsum_rs : Summable (fun w : ℕ+ ↦ ((w : ℕ) : ℝ) ^ (-(r + s))) :=
    (hasSum_realZeta hrs).summable
  let f : ℕ+ × ℕ+ → ℝ := fun p ↦ ((p.1 : ℕ) : ℝ) ^ (-r) * ((p.2 : ℕ) : ℝ) ^ (-s)
  let fc : ℕ+ × ℕ+ → ℝ := fun p ↦ if (p.1 : ℕ).Coprime (p.2 : ℕ) then f p else 0
  have hf_nonneg : ∀ p, 0 ≤ f p := fun _ ↦ by positivity
  have hfc_nonneg : ∀ p, 0 ≤ fc p := fun p ↦ by
    dsimp only [fc]; split_ifs <;> [exact hf_nonneg p; exact le_rfl]
  have hf_sum : Summable f :=
    Summable.mul_of_nonneg hsum_r hsum_s (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hfc_sum : Summable fc := Summable.of_nonneg_of_le hfc_nonneg
    (fun p ↦ by dsimp [fc]; split_ifs <;> [exact le_rfl; exact hf_nonneg p]) hf_sum
  have hsub_sum : Summable (fun q : { p : ℕ+ × ℕ+ // (p.1 : ℕ).Coprime (p.2 : ℕ) } ↦ f q.1) :=
    hf_sum.subtype _
  have h_prod_zeta : realZeta (r + s) *
      (∑' q : { p : ℕ+ × ℕ+ // (p.1 : ℕ).Coprime (p.2 : ℕ) }, f q.1) =
      realZeta r * realZeta s := by
    have h_prod_sum : Summable (fun x : ℕ+ × { p : ℕ+ × ℕ+ // (p.1 : ℕ).Coprime (p.2 : ℕ) } ↦
        ((x.1 : ℕ) : ℝ) ^ (-(r + s)) * f x.2.1) :=
      Summable.mul_of_nonneg hsum_rs hsub_sum (fun _ ↦ by positivity) (fun q ↦ hf_nonneg q.1)
    rw [realZeta_eq_tsum hrs, realZeta_eq_tsum hr, realZeta_eq_tsum hs,
      hsum_rs.tsum_mul_tsum hsub_sum h_prod_sum, hsum_r.tsum_mul_tsum hsum_s hf_sum,
      ← gcdFactorEquiv.tsum_eq]
    refine tsum_congr fun ⟨w, ⟨⟨i, j⟩, _⟩⟩ ↦ ?_
    dsimp only [gcdFactorEquiv, Equiv.coe_fn_mk, f]
    rw [PNat.mul_coe, PNat.mul_coe]; push_cast
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      show -(r + s) = -r + -s by ring, Real.rpow_add (Nat.cast_pos.mpr w.pos)]; ring
  have h_sub_eq : (∑' p : ℕ+ × ℕ+, fc p) =
      ∑' q : { p : ℕ+ × ℕ+ // (p.1 : ℕ).Coprime (p.2 : ℕ) }, f q.1 :=
    Eq.trans (tsum_congr fun p ↦ by simp only [Set.indicator_apply, Set.mem_ofPred_eq, fc])
      (tsum_subtype { p : ℕ+ × ℕ+ | (p.1 : ℕ).Coprime (p.2 : ℕ) } f).symm
  change (∑' m : ℕ+, ∑' n : ℕ+, fc (m, n)) = _
  rw [(Summable.tsum_prod' hfc_sum (fun m ↦ Summable.of_nonneg_of_le (fun n ↦ hfc_nonneg (m, n))
      (fun _ ↦ by dsimp [fc, f]; split_ifs <;> [exact le_rfl; positivity])
      (hsum_s.mul_left _))).symm,
    h_sub_eq, eq_div_iff (realZeta_ne_zero hrs), mul_comm, h_prod_zeta]

/-! ### Progression Beta-integral estimate (Section 4, first lemma) -/

private noncomputable def betaKernel (α β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  t ^ (α - 1) * ((n : ℝ) - t) ^ (β - 1)

private lemma betaKernel_nonneg {α β : ℝ} {n : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (htn : t ≤ (n : ℝ)) : 0 ≤ betaKernel α β n t :=
  mul_nonneg (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg (sub_nonneg.mpr htn) _)

private lemma betaKernel_le {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht0 : 0 ≤ t) (htn : t ≤ (n : ℝ)) :
    betaKernel α β n t ≤ (n : ℝ) ^ (α + β - 2) := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hnt : 0 ≤ (n : ℝ) - t := sub_nonneg.mpr htn
  calc betaKernel α β n t
      ≤ (n : ℝ) ^ (α - 1) * (n : ℝ) ^ (β - 1) :=
        mul_le_mul (Real.rpow_le_rpow ht0 htn (by linarith))
          (Real.rpow_le_rpow hnt (by linarith) (by linarith)) (Real.rpow_nonneg hnt _)
          (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (α + β - 2) := by rw [← Real.rpow_add hn_pos]; congr 1; ring

private lemma continuousOn_betaKernel {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (n : ℕ) :
    ContinuousOn (betaKernel α β n) (Icc 0 (n : ℝ)) :=
  (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith))

private lemma integral_betaKernel_eq {α β : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..(n : ℝ), betaKernel α β n t = (n : ℝ) ^ (α + β - 1) * realBeta α β := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hsub := intervalIntegral.smul_integral_comp_mul_left (fun t ↦ betaKernel α β n t)
    (n : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [← hsub]
  have hlhs : ∫ x in (0 : ℝ)..1, betaKernel α β n ((n : ℝ) * x) =
      (n : ℝ) ^ (α + β - 2) * realBeta α β := by
    rw [realBeta, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only [betaKernel]
    rw [show (n : ℝ) - (n : ℝ) * x = (n : ℝ) * (1 - x) by ring,
      Real.mul_rpow hn_pos.le hx.1, Real.mul_rpow hn_pos.le (sub_nonneg.mpr hx.2),
      show (n : ℝ) ^ (α + β - 2) = (n : ℝ) ^ (α - 1) * (n : ℝ) ^ (β - 1) by
        rw [← Real.rpow_add hn_pos]; congr 1; ring]; ring
  rw [hlhs, ← mul_assoc]; congr 1
  have h1 : (n : ℝ) * (n : ℝ) ^ (α + β - 2) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (α + β - 2) := by
    rw [Real.rpow_one]
  rw [h1, ← Real.rpow_add hn_pos]; congr 1; ring

private lemma hasDerivAt_betaKernel {α β : ℝ} {n : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (n : ℝ)) :
    HasDerivAt (betaKernel α β n)
      ((α - 1) * t ^ (α - 2) * ((n : ℝ) - t) ^ (β - 1) -
        (β - 1) * t ^ (α - 1) * ((n : ℝ) - t) ^ (β - 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (α - 1)) ((α - 1) * t ^ (α - 1 - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := α - 1) (Or.inl ht.1.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ ((n : ℝ) - x) ^ (β - 1))
      ((β - 1) * ((n : ℝ) - t) ^ (β - 1 - 1) * (-1)) t :=
    (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl (sub_pos.mpr ht.2).ne')).comp t
      ((hasDerivAt_id t).const_sub (n : ℝ))
  refine (h1.mul h2).congr_deriv ?_
  rw [show α - 1 - 1 = α - 2 by ring, show β - 1 - 1 = β - 2 by ring]; ring

private lemma unimodal_betaKernel {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    ∃ c ∈ Icc (0 : ℝ) (n : ℝ),
      MonotoneOn (betaKernel α β n) (Icc 0 c) ∧ AntitoneOn (betaKernel α β n) (Icc c (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  by_cases hsum : α + β = 2
  · obtain ⟨rfl, rfl⟩ : α = 1 ∧ β = 1 := ⟨by linarith, by linarith⟩
    exact ⟨0, ⟨le_rfl, hn_pos.le⟩, fun _ _ _ _ _ ↦ by simp [betaKernel],
      fun _ _ _ _ _ ↦ by simp [betaKernel]⟩
  · have hden : 0 < α + β - 2 := lt_of_le_of_ne (by linarith) (Ne.symm fun h ↦ hsum (by linarith))
    let c : ℝ := (α - 1) / (α + β - 2) * (n : ℝ)
    let g' : ℝ → ℝ := fun t ↦ (α - 1) * t ^ (α - 2) * ((n : ℝ) - t) ^ (β - 1) -
      (β - 1) * t ^ (α - 1) * ((n : ℝ) - t) ^ (β - 2)
    have hc0 : 0 ≤ c := mul_nonneg (div_nonneg (by linarith) hden.le) hn_pos.le
    have hcn : c ≤ (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right ((div_le_one hden).mpr (by linarith)) hn_pos.le
    have hcmul : c * (α + β - 2) = (α - 1) * (n : ℝ) := by dsimp [c]; field_simp [hden.ne']
    have hg'_eq : ∀ {t : ℝ}, 0 < t → 0 < (n : ℝ) - t →
        g' t = ((α - 1) * ((n : ℝ) - t) - (β - 1) * t) *
          (t ^ (α - 2) * ((n : ℝ) - t) ^ (β - 2)) := fun {t} ht0 hnt ↦ by
      dsimp only [g']
      rw [show t ^ (α - 1) = t * t ^ (α - 2) by
            rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add ht0, Real.rpow_one],
          show ((n : ℝ) - t) ^ (β - 1) = ((n : ℝ) - t) * ((n : ℝ) - t) ^ (β - 2) by
            rw [show β - 1 = 1 + (β - 2) by ring, Real.rpow_add hnt, Real.rpow_one]]; ring
    refine ⟨c, ⟨hc0, hcn⟩, ?_, ?_⟩
    · refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc 0 c)
        ((continuousOn_betaKernel hα hβ n).mono (Icc_subset_Icc_right hcn))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hasDerivAt_betaKernel ⟨ht.1, lt_of_lt_of_le ht.2 hcn⟩).hasDerivWithinAt) ?_
      intro t ht; rw [interior_Icc] at ht
      have hnt : 0 < (n : ℝ) - t := sub_pos.mpr (lt_of_lt_of_le ht.2 hcn)
      rw [hg'_eq ht.1 hnt]; have htc := mul_le_mul_of_nonneg_right ht.2.le hden.le
      exact mul_nonneg (by linarith)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg hnt.le _))
    · refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc c (n : ℝ))
        ((continuousOn_betaKernel hα hβ n).mono (Icc_subset_Icc_left hc0))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hasDerivAt_betaKernel ⟨lt_of_le_of_lt hc0 ht.1, ht.2⟩).hasDerivWithinAt) ?_
      intro t ht; rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_of_le_of_lt hc0 ht.1
      have hnt : 0 < (n : ℝ) - t := sub_pos.mpr ht.2
      rw [hg'_eq ht0 hnt]; have htc := mul_le_mul_of_nonneg_right ht.1.le hden.le
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg hnt.le _))

private lemma abs_sub_inv_len_integral_le {g : ℝ → ℝ} {a b x L U : ℝ}
    (hab : a < b) (hcont : ContinuousOn g (Icc a b))
    (hL : ∀ t ∈ Icc a b, L ≤ g t) (hU : ∀ t ∈ Icc a b, g t ≤ U) (hx : x ∈ Icc a b) :
    |g x - (b - a)⁻¹ * ∫ t in a..b, g t| ≤ U - L := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hint : IntervalIntegrable g volume a b := hcont.intervalIntegrable_of_Icc hab.le
  have hlow : (b - a) * L ≤ ∫ t in a..b, g t := by
    simpa [smul_eq_mul] using
      intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint hL
  have hhigh : ∫ t in a..b, g t ≤ (b - a) * U := by
    simpa [smul_eq_mul] using
      intervalIntegral.integral_mono_on hab.le hint intervalIntegrable_const hU
  have havg_L : L ≤ (b - a)⁻¹ * ∫ t in a..b, g t := by
    have := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hlen.le)
    rwa [inv_mul_cancel_left₀ hlen.ne'] at this
  have havg_U : (b - a)⁻¹ * ∫ t in a..b, g t ≤ U := by
    have := mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr hlen.le)
    rwa [inv_mul_cancel_left₀ hlen.ne'] at this
  rw [abs_le]; exact ⟨by linarith [hL x hx], by linarith [hU x hx]⟩

private lemma abs_sum_range_sub_integral_le_of_unimodal
    {g : ℝ → ℝ} {M c : ℝ} {q m r : ℕ} (hm : 1 ≤ m) (hrm : r ≤ m)
    (hM0 : 0 ≤ M) (hc : c ∈ Icc (0 : ℝ) ((q * m : ℕ) : ℝ))
    (hcont : ContinuousOn g (Icc 0 ((q * m : ℕ) : ℝ)))
    (h0 : ∀ t ∈ Icc 0 ((q * m : ℕ) : ℝ), 0 ≤ g t)
    (hM : ∀ t ∈ Icc 0 ((q * m : ℕ) : ℝ), g t ≤ M)
    (hmono : MonotoneOn g (Icc 0 c)) (hanti : AntitoneOn g (Icc c ((q * m : ℕ) : ℝ))) :
    |(∑ j ∈ Finset.range q, g ((j * m + r : ℕ) : ℝ)) -
      (m : ℝ)⁻¹ * ∫ t in (0 : ℝ)..((q * m : ℕ) : ℝ), g t| ≤ 3 * M := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hint_sub : ∀ j < q, IntervalIntegrable g volume ((j * m : ℕ) : ℝ)
      (((j + 1) * m : ℕ) : ℝ) := fun j hj ↦
    (hcont.mono (Icc_subset_Icc (by positivity)
      (by exact_mod_cast Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)))).intervalIntegrable_of_Icc
      (by exact_mod_cast Nat.mul_le_mul_right m (Nat.le_succ j))
  rw [show ∫ t in (0 : ℝ)..((q * m : ℕ) : ℝ), g t =
        ∑ j ∈ Finset.range q, ∫ t in ((j * m : ℕ) : ℝ)..(((j + 1) * m : ℕ) : ℝ), g t by
      simpa using (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ ↦ ((j * m : ℕ) : ℝ)) (n := q) (μ := volume) (f := g) hint_sub).symm,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [hM0]
  let j₀ : ℕ := min (q - 1) ⌊c / (m : ℝ)⌋₊
  have hj₀_lt : j₀ < q :=
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hq0) zero_lt_one)
  let cellB : ℕ → ℝ := fun j ↦
    if j < j₀ then g (((j + 1) * m : ℕ) : ℝ) - g ((j * m : ℕ) : ℝ)
    else if j = j₀ then M else g ((j * m : ℕ) : ℝ) - g (((j + 1) * m : ℕ) : ℝ)
  have hcell : ∀ j < q,
      |g ((j * m + r : ℕ) : ℝ) -
        (m : ℝ)⁻¹ * ∫ t in ((j * m : ℕ) : ℝ)..(((j + 1) * m : ℕ) : ℝ), g t| ≤ cellB j := by
    intro j hj; dsimp only [cellB]
    have ha_lt_b : ((j * m : ℕ) : ℝ) < (((j + 1) * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) (by omega)
    have hsub_Icc : Icc (((j * m : ℕ) : ℝ)) (((j + 1) * m : ℕ) : ℝ) ⊆ Icc 0 ((q * m : ℕ) : ℝ) :=
      Icc_subset_Icc (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj))
    have hx_mem : ((j * m + r : ℕ) : ℝ) ∈ Icc (((j * m : ℕ) : ℝ)) (((j + 1) * m : ℕ) : ℝ) :=
      ⟨by exact_mod_cast Nat.le_add_right (j * m) r,
       by exact_mod_cast (show j * m + r ≤ (j + 1) * m by nlinarith)⟩
    rw [← show (((j + 1) * m : ℕ) : ℝ) - ((j * m : ℕ) : ℝ) = (m : ℝ) by push_cast; ring]
    split_ifs with hlt heq
    · have hj1_le_fl : j + 1 ≤ ⌊c / (m : ℝ)⌋₊ :=
        Nat.succ_le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))
      have hsub_c : Icc (((j * m : ℕ) : ℝ)) (((j + 1) * m : ℕ) : ℝ) ⊆ Icc 0 c :=
        Icc_subset_Icc (by positivity) (by
          have := (le_div_iff₀ hm_pos).mp
            ((Nat.cast_le.mpr hj1_le_fl).trans (Nat.floor_le (div_nonneg hc.1 hm_pos.le)))
          simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using this)
      exact abs_sub_inv_len_integral_le ha_lt_b (hcont.mono hsub_Icc)
        (fun t ht ↦ hmono (hsub_c ⟨le_rfl, ha_lt_b.le⟩) (hsub_c ht) ht.1)
        (fun t ht ↦ hmono (hsub_c ht) (hsub_c ⟨ha_lt_b.le, le_rfl⟩) ht.2) hx_mem
    · simpa using abs_sub_inv_len_integral_le ha_lt_b (hcont.mono hsub_Icc)
        (fun t ht ↦ h0 t (hsub_Icc ht)) (fun t ht ↦ hM t (hsub_Icc ht)) hx_mem
    · have hfl_lt_j : ⌊c / (m : ℝ)⌋₊ < j := by
        by_contra hge; push Not at hge; have : j ≤ j₀ := le_min (by omega) hge; omega
      have hsub_c : Icc (((j * m : ℕ) : ℝ)) (((j + 1) * m : ℕ) : ℝ) ⊆ Icc c ((q * m : ℕ) : ℝ) :=
        Icc_subset_Icc
          (le_of_lt (by simpa [Nat.cast_mul] using
            (div_lt_iff₀ hm_pos).mp (Nat.lt_of_floor_lt hfl_lt_j)))
          (hsub_Icc ⟨ha_lt_b.le, le_rfl⟩).2
      exact abs_sub_inv_len_integral_le ha_lt_b (hcont.mono hsub_Icc)
        (fun t ht ↦ hanti (hsub_c ht) (hsub_c ⟨ha_lt_b.le, le_rfl⟩) ht.2)
        (fun t ht ↦ hanti (hsub_c ⟨le_rfl, ha_lt_b.le⟩) (hsub_c ht) ht.1) hx_mem
  refine (Finset.sum_le_sum fun j hj ↦ hcell j (Finset.mem_range.mp hj)).trans ?_
  have hsplit_range : Finset.range q = Finset.range j₀ ∪ (insert j₀ (Finset.Ico (j₀ + 1) q)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range j₀) (insert j₀ (Finset.Ico (j₀ + 1) q)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit_range, Finset.sum_union hdisj1, Finset.sum_insert (by simp)]
  have hsum1 : ∑ j ∈ Finset.range j₀, cellB j ≤ M := by
    rw [Finset.sum_congr rfl (fun j hj ↦ by
        rw [Finset.mem_range] at hj; simp [cellB, hj] :
        ∀ j ∈ Finset.range j₀,
          cellB j = g (((j + 1) * m : ℕ) : ℝ) - g ((j * m : ℕ) : ℝ)),
      Finset.sum_range_sub (fun j ↦ g ((j * m : ℕ) : ℝ))]
    have hbot : 0 ≤ g ((0 * m : ℕ) : ℝ) := by simpa using h0 0 ⟨le_rfl, by positivity⟩
    linarith [hM ((j₀ * m : ℕ) : ℝ)
      ⟨by positivity, by exact_mod_cast Nat.mul_le_mul_right m hj₀_lt.le⟩]
  have hsum3 : ∑ j ∈ Finset.Ico (j₀ + 1) q, cellB j ≤ M := by
    rw [Finset.sum_congr rfl (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have h1 : ¬ j < j₀ := by omega
        have h2 : j ≠ j₀ := by omega
        simp [cellB, h1, h2]; ring :
        ∀ j ∈ Finset.Ico (j₀ + 1) q,
          cellB j = (-g (((j + 1) * m : ℕ) : ℝ)) - (-g ((j * m : ℕ) : ℝ))),
      Finset.sum_Ico_sub (fun j ↦ -g ((j * m : ℕ) : ℝ)) (Nat.succ_le_of_lt hj₀_lt)]
    linarith [hM (((j₀ + 1) * m : ℕ) : ℝ)
      ⟨by positivity, by exact_mod_cast Nat.mul_le_mul_right m hj₀_lt⟩,
      h0 ((q * m : ℕ) : ℝ) ⟨by positivity, le_rfl⟩]
  have hj₀_val : cellB j₀ = M := by simp [cellB]
  linarith

private lemma exists_rep_Icc_modEq {m : ℕ} (hm : 1 ≤ m) (k₀ : ℤ) :
    ∃ r ∈ Finset.Icc 1 m, (r : ℤ) ≡ k₀ [ZMOD (m : ℤ)] := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  let a : ℤ := k₀ % (m : ℤ)
  have ha0 : 0 ≤ a := Int.emod_nonneg k₀ hm_pos.ne'
  have ham : a < (m : ℤ) := Int.emod_lt_of_pos k₀ hm_pos
  by_cases ha_eq : a = 0
  · exact ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, by rw [Int.ModEq, Int.emod_self]; exact ha_eq.symm⟩
  · exact ⟨a.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by rw [Int.toNat_of_nonneg ha0]; exact Int.mod_modEq k₀ (m : ℤ)⟩

private lemma card_filter_Icc_modEq_le_one {a b m : ℕ} (hab : b - a < m) (k₀ : ℤ) :
    ((Finset.Icc a b).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)])).card ≤ 1 := by
  rw [Finset.card_le_one_iff]; intro x y hx hy
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
  rcases Int.modEq_iff_dvd.mp (hx.2.trans hy.2.symm) with ⟨t, ht⟩
  have hlt1 : (y : ℤ) - (x : ℤ) < (m : ℤ) := by omega
  have hlt2 : -((m : ℤ)) < (y : ℤ) - (x : ℤ) := by omega
  rw [ht] at hlt1 hlt2; have ht0 : t = 0 := by nlinarith
  rw [ht0, mul_zero] at ht; omega

private lemma sum_le_of_card_le_one {s : Finset ℕ} {g : ℕ → ℝ} {M : ℝ}
    (hcard : s.card ≤ 1) (hM0 : 0 ≤ M) (hM : ∀ k ∈ s, g k ≤ M) : ∑ k ∈ s, g k ≤ M :=
  (Finset.sum_le_sum hM).trans <| by
    simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (s.card : ℝ) ≤ 1) hM0

/-- Uniform explicit error bound for Beta-type sums along an arithmetic progression:
for `α, β ≥ 1`, `m ≥ 1`, `n ≥ 1`, and any residue class `k₀ : ℤ`,
`|∑_{k ∈ [1, n], k ≡ k₀ (mod m)} k^{α - 1} (n - k)^{β - 1} - (n^{α + β - 1} / m) B(α, β)|
  ≤ 6 n^{α + β - 2}`. -/
theorem abs_sum_Icc_modEq_rpow_sub_realBeta_le {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (k₀ : ℤ) :
    |(∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
        (k : ℝ) ^ (α - 1) * ((n : ℝ) - (k : ℝ)) ^ (β - 1)) -
      (n : ℝ) ^ (α + β - 1) / (m : ℝ) * realBeta α β| ≤ 6 * (n : ℝ) ^ (α + β - 2) := by
  let g : ℝ → ℝ := betaKernel α β n
  let M : ℝ := (n : ℝ) ^ (α + β - 2)
  have hM0 : 0 ≤ M := by positivity
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hcont : ContinuousOn g (Icc 0 (n : ℝ)) := continuousOn_betaKernel hα hβ n
  have hg0 : ∀ t ∈ Icc 0 (n : ℝ), 0 ≤ g t := fun _ ht ↦ betaKernel_nonneg ht.1 ht.2
  have hgM : ∀ t ∈ Icc 0 (n : ℝ), g t ≤ M := fun _ ht ↦ betaKernel_le hα hβ hn ht.1 ht.2
  rw [show (n : ℝ) ^ (α + β - 1) / (m : ℝ) * realBeta α β =
      (m : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n : ℝ), g t by rw [integral_betaKernel_eq hn]; ring]
  change |(∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]), g (k : ℝ)) -
      (m : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(n : ℝ), g t| ≤ 6 * M
  have htail_bound : ∀ {a : ℕ}, 1 ≤ a → a - 1 ≤ n → n - a < m →
      |(∑ k ∈ (Finset.Icc a n).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]), g (k : ℝ)) -
        (m : ℝ)⁻¹ * ∫ t in ((a - 1 : ℕ) : ℝ)..(n : ℝ), g t| ≤ M := by
    intro a ha ha_le hlen
    have ha1_le : ((a - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_le
    have hsum_nn := Finset.sum_nonneg fun k (hk : k ∈ (Finset.Icc a n).filter
        (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)])) ↦
      hg0 (k : ℝ) ⟨by positivity,
        by simp only [Finset.mem_filter, Finset.mem_Icc] at hk; exact_mod_cast hk.1.2⟩
    have hsum_le : (∑ k ∈ (Finset.Icc a n).filter
        (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]), g (k : ℝ)) ≤ M :=
      sum_le_of_card_le_one (card_filter_Icc_modEq_le_one hlen k₀) hM0 fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        exact hgM _ ⟨by positivity, by exact_mod_cast hk.1.2⟩
    have hint_nn : 0 ≤ (m : ℝ)⁻¹ * ∫ t in ((a - 1 : ℕ) : ℝ)..(n : ℝ), g t :=
      mul_nonneg (inv_nonneg.mpr hm_pos.le) (intervalIntegral.integral_nonneg ha1_le
        fun t ht ↦ hg0 t ⟨le_trans (by positivity) ht.1, ht.2⟩)
    have hint_a : IntervalIntegrable g volume ((a - 1 : ℕ) : ℝ) (n : ℝ) :=
      (hcont.mono (Icc_subset_Icc_left (by positivity))).intervalIntegrable_of_Icc ha1_le
    have hi : ∫ t in ((a - 1 : ℕ) : ℝ)..(n : ℝ), g t ≤ ((n : ℝ) - ((a - 1 : ℕ) : ℝ)) * M := by
      simpa [smul_eq_mul] using intervalIntegral.integral_mono_on ha1_le hint_a
        intervalIntegrable_const (fun t ht ↦ hgM t ⟨le_trans (by positivity) ht.1, ht.2⟩)
    have hlen_r : (n : ℝ) - ((a - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [← Nat.cast_sub ha_le]; exact_mod_cast (show n - (a - 1) ≤ m by omega)
    have hint_le : (m : ℝ)⁻¹ * ∫ t in ((a - 1 : ℕ) : ℝ)..(n : ℝ), g t ≤ M := by
      have := mul_le_mul_of_nonneg_left
        (hi.trans (mul_le_mul_of_nonneg_right hlen_r hM0)) (inv_nonneg.mpr hm_pos.le)
      rwa [inv_mul_cancel_left₀ hm_pos.ne'] at this
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  by_cases hnm : n < m
  · have hb := htail_bound (a := 1) le_rfl (by omega) (by omega)
    simp only [Nat.sub_self, Nat.cast_zero] at hb; linarith
  · push Not at hnm
    let q : ℕ := n / m
    have hqm_le : q * m ≤ n := Nat.div_mul_le_self n m
    have hn_lt_qm : n < q * m + m := by
      have h1 : n < m * (q + 1) := Nat.lt_mul_div_succ n (by omega : 0 < m)
      linarith [show m * (q + 1) = q * m + m by ring]
    obtain ⟨r, hr_mem, hr_mod⟩ := exists_rep_Icc_modEq hm k₀
    rw [Finset.mem_Icc] at hr_mem
    have hsplit_set : Finset.Icc 1 n = Finset.Icc 1 (q * m) ∪ Finset.Icc (q * m + 1) n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_set : Disjoint (Finset.Icc 1 (q * m)) (Finset.Icc (q * m + 1) n) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hsum_split :
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]), g (k : ℝ)) =
        (∑ k ∈ (Finset.Icc 1 (q * m)).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
            g (k : ℝ)) +
        (∑ k ∈ (Finset.Icc (q * m + 1) n).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
            g (k : ℝ)) := by
      rw [hsplit_set, Finset.filter_union,
        Finset.sum_union (hdisj_set.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hmain_sum :
        (∑ k ∈ (Finset.Icc 1 (q * m)).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
            g (k : ℝ)) = ∑ j ∈ Finset.range q, g ((j * m + r : ℕ) : ℝ) := by
      symm; refine Finset.sum_nbij (fun j ↦ j * m + r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by nlinarith⟩, Int.ModEq.trans ?_ hr_mod⟩
        rw [Int.modEq_iff_dvd]; exact ⟨-(j : ℤ), by push_cast; ring⟩
      · exact fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel heq)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_image, Finset.mem_coe,
          Finset.mem_range] at hk ⊢
        rcases Int.modEq_iff_dvd.mp (hk.2.trans hr_mod.symm) with ⟨t, ht⟩
        have ht_le : t ≤ 0 := by
          by_contra hpos; push Not at hpos; have : (m : ℤ) ≤ (r : ℤ) - (k : ℤ) := by nlinarith
          omega
        let j : ℕ := (-t).toNat
        have hj_cast : (j : ℤ) = -t := Int.toNat_of_nonneg (by omega)
        have hkr : k = j * m + r := by
          exact_mod_cast (show (k : ℤ) = (j : ℤ) * (m : ℤ) + (r : ℤ) by nlinarith [ht, hj_cast])
        exact ⟨j, by
          by_contra hge; push Not at hge
          have := Nat.add_le_add_right (Nat.mul_le_mul_right m hge) r; omega, hkr.symm⟩
    have hint_split : ∫ t in (0 : ℝ)..(n : ℝ), g t =
        (∫ t in (0 : ℝ)..((q * m : ℕ) : ℝ), g t) + (∫ t in ((q * m : ℕ) : ℝ)..(n : ℝ), g t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (Icc_subset_Icc_right (by exact_mod_cast hqm_le))).intervalIntegrable_of_Icc
          (by positivity))
        ((hcont.mono (Icc_subset_Icc_left (by positivity))).intervalIntegrable_of_Icc
          (by exact_mod_cast hqm_le))).symm
    obtain ⟨c, hc_mem, hmono_c, hanti_c⟩ := unimodal_betaKernel hα hβ hn
    let c' : ℝ := min c ((q * m : ℕ) : ℝ)
    have hanti_c' : AntitoneOn g (Icc c' ((q * m : ℕ) : ℝ)) := by
      rcases le_total c ((q * m : ℕ) : ℝ) with hle | hge
      · rw [show c' = c from min_eq_left hle]
        exact hanti_c.mono (Icc_subset_Icc_right (by exact_mod_cast hqm_le))
      · rw [show c' = ((q * m : ℕ) : ℝ) from min_eq_right hge]
        intro x hx y hy _; rw [show x = y by linarith [hx.1, hx.2, hy.1, hy.2]]
    have hmain_err := abs_sum_range_sub_integral_le_of_unimodal hm hr_mem.2 hM0
      ⟨le_min hc_mem.1 (by positivity), min_le_right _ _⟩
      (hcont.mono (Icc_subset_Icc_right (by exact_mod_cast hqm_le)))
      (fun t ht ↦ hg0 t ⟨ht.1, ht.2.trans (by exact_mod_cast hqm_le)⟩)
      (fun t ht ↦ hgM t ⟨ht.1, ht.2.trans (by exact_mod_cast hqm_le)⟩)
      (hmono_c.mono (Icc_subset_Icc_right (min_le_left _ _))) hanti_c'
    have htail_err :
        |(∑ k ∈ (Finset.Icc (q * m + 1) n).filter
            (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]), g (k : ℝ)) -
          (m : ℝ)⁻¹ * ∫ t in ((q * m : ℕ) : ℝ)..(n : ℝ), g t| ≤ M := by
      simpa using htail_bound (a := q * m + 1) (by omega) (by omega) (by omega)
    rw [hsum_split, hmain_sum, hint_split, mul_add,
      show ∀ x₁ x₂ y₁ y₂ : ℝ, (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂)
        from fun _ _ _ _ ↦ by ring]
    exact (abs_add_le _ _).trans (by linarith)

/-- Uniform explicit error bound on `Icc 1 (n - 1)` for Beta-type sums along a progression. -/
theorem abs_sum_Icc_sub_one_modEq_rpow_sub_realBeta_le {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (k₀ : ℤ) :
    |(∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
        (k : ℝ) ^ (α - 1) * ((n - k : ℕ) : ℝ) ^ (β - 1)) -
      (n : ℝ) ^ (α + β - 1) / (m : ℝ) * realBeta α β| ≤ 7 * (n : ℝ) ^ (α + β - 2) := by
  rw [Finset.sum_congr rfl (fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Nat.cast_sub (by omega : k ≤ n)] :
    ∀ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
      (k : ℝ) ^ (α - 1) * ((n - k : ℕ) : ℝ) ^ (β - 1) =
        (k : ℝ) ^ (α - 1) * ((n : ℝ) - (k : ℝ)) ^ (β - 1))]
  have hdiff :
      |(∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
          (k : ℝ) ^ (α - 1) * ((n : ℝ) - (k : ℝ)) ^ (β - 1)) -
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
          (k : ℝ) ^ (α - 1) * ((n : ℝ) - (k : ℝ)) ^ (β - 1))| ≤ (n : ℝ) ^ (α + β - 2) := by
    rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.filter_insert]
    split_ifs
    · rw [Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega),
        sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, abs_neg]
      change |betaKernel α β n (n : ℝ)| ≤ (n : ℝ) ^ (α + β - 2)
      rw [abs_of_nonneg (betaKernel_nonneg (by positivity) le_rfl)]
      exact betaKernel_le hα hβ hn (by positivity) le_rfl
    · simp only [sub_self, abs_zero]; positivity
  have hmain := abs_sum_Icc_modEq_rpow_sub_realBeta_le hα hβ hm hn k₀
  have htri := abs_add_le
    ((∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
        (k : ℝ) ^ (α - 1) * ((n : ℝ) - (k : ℝ)) ^ (β - 1)) -
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
        (k : ℝ) ^ (α - 1) * ((n : ℝ) - (k : ℝ)) ^ (β - 1)))
    ((∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
        (k : ℝ) ^ (α - 1) * ((n : ℝ) - (k : ℝ)) ^ (β - 1)) -
      (n : ℝ) ^ (α + β - 1) / (m : ℝ) * realBeta α β)
  rw [sub_add_sub_cancel] at htri; linarith

/-- Asymptotic Beta-integral estimate along an arithmetic progression: for `α, β ≥ 1`,
`m ≥ 1`, and `k₀ : ℤ`,
`∑_{k ∈ [1, n], k ≡ k₀ (mod m)} k^{α - 1} (n - k)^{β - 1}
  = (n^{α + β - 1} / m) B(α, β) + O(n^{α + β - 2})` as `n → ∞`. -/
theorem isBigO_sum_Icc_modEq_rpow_sub_realBeta {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {m : ℕ} (hm : 1 ≤ m) (k₀ : ℤ) :
    (fun n : ℕ ↦
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m : ℤ)]),
        (k : ℝ) ^ (α - 1) * ((n : ℝ) - (k : ℝ)) ^ (β - 1)) -
        (n : ℝ) ^ (α + β - 1) / (m : ℝ) * realBeta α β)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α + β - 2)) := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_sum_Icc_modEq_rpow_sub_realBeta_le hα hβ hm hn k₀

/-! ### Main asymptotic theorem for weighted divisor convolutions -/

private lemma sum_Icc_rpow_neg_le_one_add_log {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 (n - 1), (d : ℝ) ^ (-r) ≤ 1 + Real.log (n : ℝ) := by
  calc ∑ d ∈ Finset.Icc 1 (n - 1), (d : ℝ) ^ (-r)
      ≤ ∑ d ∈ Finset.Icc 1 (n - 1), (d : ℝ)⁻¹ := Finset.sum_le_sum fun d hd ↦ by
        rw [Finset.mem_Icc] at hd
        exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd.1) (by linarith)).trans_eq
          (Real.rpow_neg_one (d : ℝ))
    _ ≤ ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.sub_le n 1)) fun _ _ _ ↦ by positivity
    _ = (harmonic n : ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n

private lemma tsum_shift_rpow_neg_le {r : ℝ} (hr : 0 < r) {M : ℕ} (hM : 1 ≤ M) :
    (∑' k : ℕ, ((k + M : ℕ) : ℝ) ^ (-(r + 1))) ≤ (M : ℝ) ^ (-r) * (1 + 1 / r) := by
  have hM_pos : 0 < (M : ℝ) := by positivity
  have hsum : Summable (fun k : ℕ ↦ ((k + M : ℕ) : ℝ) ^ (-(r + 1))) :=
    ((_root_.summable_nat_add_iff M).mpr
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < r + 1))).congr fun k ↦ by
      rw [Real.rpow_neg (by positivity)]
  rw [hsum.tsum_eq_zero_add]; simp only [zero_add]
  have h0_term : (M : ℝ) ^ (-(r + 1)) ≤ (M : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)
  have hpart : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, ((k + 1 + M : ℕ) : ℝ) ^ (-(r + 1)) ≤ (M : ℝ) ^ (-r) / r := by
    intro K
    have hint_sub : ∀ k < K,
        IntervalIntegrable (fun x : ℝ ↦ x ^ (-(r + 1))) volume
          ((M + k : ℕ) : ℝ) ((M + (k + 1) : ℕ) : ℝ) := fun k _ ↦
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl <| by
        have : (M : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.le_add_right M k) hx.1
        change x ≠ 0; linarith).intervalIntegrable_of_Icc (by exact_mod_cast (by omega))
    have hle_int : ∑ k ∈ Finset.range K, ((k + 1 + M : ℕ) : ℝ) ^ (-(r + 1)) ≤
        ∫ x in ((M : ℕ) : ℝ)..((M + K : ℕ) : ℝ), x ^ (-(r + 1)) := by
      have hsplit := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ ((M + k : ℕ) : ℝ)) (n := K) (μ := volume)
        (f := fun x : ℝ ↦ x ^ (-(r + 1))) hint_sub
      simp only [add_zero] at hsplit; rw [← hsplit]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      calc ((k + 1 + M : ℕ) : ℝ) ^ (-(r + 1))
          = ∫ _ in ((M + k : ℕ) : ℝ)..((M + (k + 1) : ℕ) : ℝ),
              ((k + 1 + M : ℕ) : ℝ) ^ (-(r + 1)) := by simp [smul_eq_mul, Nat.cast_add]
        _ ≤ ∫ x in ((M + k : ℕ) : ℝ)..((M + (k + 1) : ℕ) : ℝ), x ^ (-(r + 1)) :=
            intervalIntegral.integral_mono_on (by exact_mod_cast (by omega))
              intervalIntegrable_const (hint_sub k (Finset.mem_range.mp hk)) fun x hx ↦
                Real.rpow_le_rpow_of_nonpos
                  (lt_of_lt_of_le hM_pos (le_trans (by exact_mod_cast Nat.le_add_right M k) hx.1))
                  (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hx.2)
                  (by linarith)
    have hint_val : ∫ x in ((M : ℕ) : ℝ)..((M + K : ℕ) : ℝ), x ^ (-(r + 1)) =
        (((M + K : ℕ) : ℝ) ^ (-r) - (M : ℝ) ^ (-r)) / (-r) := by
      rw [integral_rpow]
      · rw [show -(r + 1) + 1 = -r by ring]
      · refine Or.inr ⟨by linarith, fun h0 ↦ ?_⟩
        rw [uIcc_of_le (by exact_mod_cast Nat.le_add_right M K)] at h0; linarith [h0.1]
    have hval_le : (((M + K : ℕ) : ℝ) ^ (-r) - (M : ℝ) ^ (-r)) / (-r) ≤ (M : ℝ) ^ (-r) / r := by
      rw [show (((M + K : ℕ) : ℝ) ^ (-r) - (M : ℝ) ^ (-r)) / (-r) =
        ((M : ℝ) ^ (-r) - ((M + K : ℕ) : ℝ) ^ (-r)) / r by ring]
      exact div_le_div_of_nonneg_right
        (by linarith [show 0 ≤ ((M + K : ℕ) : ℝ) ^ (-r) by positivity]) hr.le
    exact hle_int.trans (hint_val.le.trans hval_le)
  have htsum_le := ((_root_.summable_nat_add_iff 1).mpr hsum).tsum_le_of_sum_range_le hpart
  calc (M : ℝ) ^ (-(r + 1)) + ∑' k : ℕ, ((k + 1 + M : ℕ) : ℝ) ^ (-(r + 1))
      ≤ (M : ℝ) ^ (-r) + (M : ℝ) ^ (-r) / r := add_le_add h0_term htsum_le
    _ = (M : ℝ) ^ (-r) * (1 + 1 / r) := by ring

private lemma coprime_double_tail_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {M : ℕ} (hM : 1 ≤ M) :
    |(∑ i ∈ Finset.Icc 1 (M - 1), ∑ j ∈ Finset.Icc 1 (M - 1),
        if i.Coprime j then (i : ℝ) ^ (-(r + 1)) * (j : ℝ) ^ (-(s + 1)) else 0) -
      (∑' i : ℕ+, ∑' j : ℕ+,
        if (i : ℕ).Coprime (j : ℕ) then
          ((i : ℕ) : ℝ) ^ (-(r + 1)) * ((j : ℕ) : ℝ) ^ (-(s + 1))
        else 0)| ≤
      realZeta (s + 1) * (1 + 1 / r) * (M : ℝ) ^ (-r) +
        realZeta (r + 1) * (1 + 1 / s) * (M : ℝ) ^ (-s) := by
  have hr1 : 1 < r + 1 := by linarith
  have hs1 : 1 < s + 1 := by linarith
  have hsum_i := (hasSum_realZeta hr1).summable
  have hsum_j := (hasSum_realZeta hs1).summable
  let fc : ℕ+ × ℕ+ → ℝ := fun p ↦ if (p.1 : ℕ).Coprime (p.2 : ℕ) then
    ((p.1 : ℕ) : ℝ) ^ (-(r + 1)) * ((p.2 : ℕ) : ℝ) ^ (-(s + 1)) else 0
  have hfc_nonneg : ∀ p, 0 ≤ fc p := fun _ ↦ by
    dsimp only [fc]; split_ifs <;> [positivity; exact le_rfl]
  have hf_sum :=
    Summable.mul_of_nonneg hsum_i hsum_j (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hfc_sum : Summable fc := Summable.of_nonneg_of_le hfc_nonneg
    (fun _ ↦ by dsimp [fc]; split_ifs <;> [exact le_rfl; positivity]) hf_sum
  let embM : { x // x ∈ Finset.Icc 1 (M - 1) } ↪ ℕ+ :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩, fun _ _ hab ↦ Subtype.ext (congrArg PNat.val hab)⟩
  let S₁ : Finset ℕ+ := (Finset.Icc 1 (M - 1)).attach.map embM
  let B : Finset (ℕ+ × ℕ+) := S₁ ×ˢ S₁
  rw [show (∑ i ∈ Finset.Icc 1 (M - 1), ∑ j ∈ Finset.Icc 1 (M - 1),
        if i.Coprime j then (i : ℝ) ^ (-(r + 1)) * (j : ℝ) ^ (-(s + 1)) else 0) =
      ∑ p ∈ B, fc p by
    change _ = ∑ p ∈ S₁ ×ˢ S₁, fc p
    rw [Finset.sum_product]; simp only [S₁, embM, Finset.sum_map, fc]
    rw [← Finset.sum_attach (Finset.Icc 1 (M - 1))]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_attach (Finset.Icc 1 (M - 1)) _).symm]
  change |(∑ p ∈ B, fc p) - ∑' i : ℕ+, ∑' j : ℕ+, fc (i, j)| ≤ _
  rw [(Summable.tsum_prod' hfc_sum (fun i ↦ Summable.of_nonneg_of_le (fun j ↦ hfc_nonneg (i, j))
      (fun _ ↦ by dsimp [fc]; split_ifs <;> [exact le_rfl; positivity]) (hsum_j.mul_left _))).symm,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hfc_sum.sum_le_tsum B fun p _ ↦ hfc_nonneg p))]
  have hsum_compl : Summable (fun p : ℕ+ × ℕ+ ↦ if p ∈ B then 0 else fc p) :=
    Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> [exact le_rfl; exact hfc_nonneg p])
      (fun p ↦ by split_ifs <;> [exact hfc_nonneg p; exact le_rfl]) hfc_sum
  have hsum_B : Summable (fun p : ℕ+ × ℕ+ ↦ if p ∈ B then fc p else 0) :=
    (hasSum_sum_of_ne_finset_zero (f := fun p ↦ if p ∈ B then fc p else 0)
      (s := B) (fun p hp ↦ by simp [hp])).summable
  have htsum_B : (∑' p : ℕ+ × ℕ+, if p ∈ B then fc p else 0) = ∑ p ∈ B, fc p := by
    rw [(hasSum_sum_of_ne_finset_zero (f := fun p ↦ if p ∈ B then fc p else 0)
      (s := B) (fun p hp ↦ by simp [hp])).tsum_eq]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]
  have htot : (∑' p : ℕ+ × ℕ+, fc p) =
      (∑ p ∈ B, fc p) + ∑' p : ℕ+ × ℕ+, (if p ∈ B then 0 else fc p) := by
    conv_lhs => rw [show fc = fun p ↦ (if p ∈ B then fc p else 0) + (if p ∈ B then 0 else fc p)
      from funext fun p ↦ by split_ifs <;> simp]
    rw [hsum_B.tsum_add hsum_compl, htsum_B]
  rw [show (∑' p : ℕ+ × ℕ+, fc p) - ∑ p ∈ B, fc p =
    ∑' p : ℕ+ × ℕ+, (if p ∈ B then 0 else fc p) by linarith]
  let t₁ : ℕ+ × ℕ+ → ℝ := fun p ↦
    if M ≤ (p.1 : ℕ) then ((p.1 : ℕ) : ℝ) ^ (-(r + 1)) * ((p.2 : ℕ) : ℝ) ^ (-(s + 1)) else 0
  let t₂ : ℕ+ × ℕ+ → ℝ := fun p ↦
    if M ≤ (p.2 : ℕ) then ((p.1 : ℕ) : ℝ) ^ (-(r + 1)) * ((p.2 : ℕ) : ℝ) ^ (-(s + 1)) else 0
  have ht₁_sum : Summable t₁ := Summable.of_nonneg_of_le
    (fun _ ↦ by dsimp [t₁]; split_ifs <;> [positivity; exact le_rfl])
    (fun _ ↦ by dsimp [t₁]; split_ifs <;> [exact le_rfl; positivity]) hf_sum
  have ht₂_sum : Summable t₂ := Summable.of_nonneg_of_le
    (fun _ ↦ by dsimp [t₂]; split_ifs <;> [positivity; exact le_rfl])
    (fun _ ↦ by dsimp [t₂]; split_ifs <;> [exact le_rfl; positivity]) hf_sum
  have hp_le : ∀ p : ℕ+ × ℕ+, (if p ∈ B then 0 else fc p) ≤ t₁ p + t₂ p := by
    rintro ⟨i, j⟩
    by_cases hmem : (i, j) ∈ B
    · simp only [hmem, ite_true]
      exact add_nonneg (by dsimp [t₁]; split_ifs <;> [positivity; exact le_rfl])
        (by dsimp [t₂]; split_ifs <;> [positivity; exact le_rfl])
    · simp only [hmem, ite_false]
      have hnot : M ≤ (i : ℕ) ∨ M ≤ (j : ℕ) := by
        by_contra hlt; push Not at hlt; apply hmem
        exact Finset.mem_product.mpr
          ⟨Finset.mem_map.mpr ⟨⟨i, Finset.mem_Icc.mpr ⟨i.pos, by omega⟩⟩,
             Finset.mem_attach _ _, PNat.eq rfl⟩,
           Finset.mem_map.mpr ⟨⟨j, Finset.mem_Icc.mpr ⟨j.pos, by omega⟩⟩,
             Finset.mem_attach _ _, PNat.eq rfl⟩⟩
      have hfc_le : fc (i, j) ≤ ((i : ℕ) : ℝ) ^ (-(r + 1)) * ((j : ℕ) : ℝ) ^ (-(s + 1)) := by
        dsimp [fc]; split_ifs <;> [exact le_rfl; positivity]
      rcases hnot with hiM | hjM
      · have ht2_nn : 0 ≤ t₂ (i, j) := by dsimp [t₂]; split_ifs <;> [positivity; exact le_rfl]
        linarith [show t₁ (i, j) = ((i : ℕ) : ℝ) ^ (-(r + 1)) * ((j : ℕ) : ℝ) ^ (-(s + 1))
          by simp [t₁, hiM]]
      · have ht1_nn : 0 ≤ t₁ (i, j) := by dsimp [t₁]; split_ifs <;> [positivity; exact le_rfl]
        linarith [show t₂ (i, j) = ((i : ℕ) : ℝ) ^ (-(r + 1)) * ((j : ℕ) : ℝ) ^ (-(s + 1))
          by simp [t₂, hjM]]
  have htsum_bound : (∑' p : ℕ+ × ℕ+, if p ∈ B then 0 else fc p) ≤
      (∑' p : ℕ+ × ℕ+, t₁ p) + (∑' p : ℕ+ × ℕ+, t₂ p) := by
    rw [← ht₁_sum.tsum_add ht₂_sum]
    exact Summable.tsum_le_tsum hp_le hsum_compl (ht₁_sum.add ht₂_sum)
  have hpnat_tail : ∀ {p : ℝ}, 0 < p →
      (∑' i : ℕ+, if M ≤ (i : ℕ) then ((i : ℕ) : ℝ) ^ (-(p + 1)) else 0) ≤
        (M : ℝ) ^ (-p) * (1 + 1 / p) := fun {p} hp ↦ by
    let emb : ℕ → ℕ+ := fun k ↦ ⟨k + M, by omega⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦ by
      have := congrArg PNat.val h; dsimp [emb] at this; omega
    rw [← Function.Injective.tsum_eq hemb_inj (fun i hi ↦ by
        rw [Function.mem_support] at hi
        by_cases hMi : M ≤ (i : ℕ)
        · exact ⟨(i : ℕ) - M, PNat.eq (Nat.sub_add_cancel hMi)⟩
        · simp [hMi] at hi),
      show (fun k : ℕ ↦ if M ≤ ((emb k : ℕ+) : ℕ) then ((emb k : ℕ) : ℝ) ^ (-(p + 1)) else 0) =
        fun k : ℕ ↦ ((k + M : ℕ) : ℝ) ^ (-(p + 1)) from funext fun k ↦ by
        simp [emb, Nat.le_add_left M k]]
    exact tsum_shift_rpow_neg_le hp hM
  have ht_val : ∀ (r' s' : ℝ) (hr' : 0 < r') (hs' : 1 < s' + 1)
      (hsum_r' : Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ (-(r' + 1))))
      (hsum_s' : Summable (fun j : ℕ+ ↦ ((j : ℕ) : ℝ) ^ (-(s' + 1)))),
      (∑' p : ℕ+ × ℕ+,
        (if M ≤ (p.1 : ℕ) then ((p.1 : ℕ) : ℝ) ^ (-(r' + 1)) else 0) *
          ((p.2 : ℕ) : ℝ) ^ (-(s' + 1))) ≤
      realZeta (s' + 1) * (1 + 1 / r') * (M : ℝ) ^ (-r') := by
    intro r' s' hr' hs' hsum_r' hsum_s'
    have h1d : Summable (fun i : ℕ+ ↦ if M ≤ (i : ℕ) then ((i : ℕ) : ℝ) ^ (-(r' + 1)) else 0) :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [positivity; exact le_rfl])
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) hsum_r'
    have h2d := Summable.mul_of_nonneg h1d hsum_s'
      (fun _ ↦ by split_ifs <;> [positivity; exact le_rfl]) (fun _ ↦ by positivity)
    rw [← h1d.tsum_mul_tsum hsum_s' h2d, ← realZeta_eq_tsum hs']
    calc _ ≤ ((M : ℝ) ^ (-r') * (1 + 1 / r')) * realZeta (s' + 1) :=
          mul_le_mul_of_nonneg_right (hpnat_tail hr') (realZeta_pos hs').le
      _ = _ := by ring
  have ht₁_val : (∑' p : ℕ+ × ℕ+, t₁ p) ≤ realZeta (s + 1) * (1 + 1 / r) * (M : ℝ) ^ (-r) := by
    rw [show t₁ = fun p : ℕ+ × ℕ+ ↦
      (if M ≤ (p.1 : ℕ) then ((p.1 : ℕ) : ℝ) ^ (-(r + 1)) else 0) *
        ((p.2 : ℕ) : ℝ) ^ (-(s + 1)) by ext p; dsimp [t₁]; split_ifs <;> ring]
    exact ht_val r s hr hs1 hsum_i hsum_j
  have ht₂_val : (∑' p : ℕ+ × ℕ+, t₂ p) ≤ realZeta (r + 1) * (1 + 1 / s) * (M : ℝ) ^ (-s) := by
    rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq t₂, show (fun p : ℕ+ × ℕ+ ↦ t₂ (Equiv.prodComm ℕ+ ℕ+ p)) =
      fun p : ℕ+ × ℕ+ ↦ (if M ≤ (p.1 : ℕ) then ((p.1 : ℕ) : ℝ) ^ (-(s + 1)) else 0) *
        ((p.2 : ℕ) : ℝ) ^ (-(r + 1)) by ext p; dsimp [t₂]; split_ifs <;> ring]
    exact ht_val s r hs hr1 hsum_j hsum_i
  linarith

private lemma dvd_and_dvd_sub_iff_modEq {d₁ d₂ n k : ℕ}
    (hd₁ : 1 ≤ d₁) (_hd₂ : 1 ≤ d₂) (hk : k ≤ n) :
    (d₁ ∣ k ∧ d₂ ∣ n - k) ↔
      (Nat.gcd d₁ d₂ ∣ n ∧
        (k : ℤ) ≡ (n : ℤ) * ((d₁ / Nat.gcd d₁ d₂ : ℕ) : ℤ) *
          Nat.gcdA (d₁ / Nat.gcd d₁ d₂) (d₂ / Nat.gcd d₁ d₂)
          [ZMOD (((d₁ * (d₂ / Nat.gcd d₁ d₂) : ℕ)) : ℤ)]) := by
  let g : ℕ := Nat.gcd d₁ d₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (by omega)
  let i : ℕ := d₁ / g
  let j : ℕ := d₂ / g
  have hd₁_eq : g * i = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
  have hd₂_eq : g * j = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
  let u : ℤ := Nat.gcdA i j
  let v : ℤ := Nat.gcdB i j
  have hbezout : (i : ℤ) * u + (j : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab i j
    rw [(Nat.coprime_div_gcd_div_gcd hg_pos).gcd_eq_one, Nat.cast_one] at h; exact h.symm
  change (d₁ ∣ k ∧ d₂ ∣ n - k) ↔
    (g ∣ n ∧ (k : ℤ) ≡ (n : ℤ) * (i : ℤ) * u [ZMOD (((d₁ * j : ℕ)) : ℤ)])
  constructor
  · rintro ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
    have hn_sum : n = d₁ * q₁ + d₂ * q₂ := by have := (Nat.add_sub_of_le hk).symm; omega
    refine ⟨by rw [hn_sum, ← hd₁_eq, ← hd₂_eq]; exact ⟨i * q₁ + j * q₂, by ring⟩, ?_⟩
    rw [Int.modEq_iff_dvd]
    have hn_int : (n : ℤ) = (g : ℤ) * (i : ℤ) * (q₁ : ℤ) + (g : ℤ) * (j : ℤ) * (q₂ : ℤ) := by
      exact_mod_cast (show n = g * i * q₁ + g * j * q₂ by rw [hd₁_eq, hd₂_eq, ← hn_sum])
    have hk_int : (k : ℤ) = (g : ℤ) * (i : ℤ) * (q₁ : ℤ) := by
      exact_mod_cast (show k = g * i * q₁ by rw [hd₁_eq, ← hq₁])
    refine ⟨(q₂ : ℤ) * u - (q₁ : ℤ) * v, ?_⟩
    rw [show (((d₁ * j : ℕ)) : ℤ) = (g : ℤ) * (i : ℤ) * (j : ℤ) by rw [← hd₁_eq]; push_cast; ring,
      hn_int]
    calc ((g : ℤ) * (i : ℤ) * (q₁ : ℤ) + (g : ℤ) * (j : ℤ) * (q₂ : ℤ)) * (i : ℤ) * u - (k : ℤ)
        = ((g : ℤ) * (i : ℤ) * (q₁ : ℤ) + (g : ℤ) * (j : ℤ) * (q₂ : ℤ)) * (i : ℤ) * u -
            (k : ℤ) * ((i : ℤ) * u + (j : ℤ) * v) := by rw [hbezout, mul_one]
      _ = (g : ℤ) * (i : ℤ) * (j : ℤ) * ((q₂ : ℤ) * u - (q₁ : ℤ) * v) := by rw [hk_int]; ring
  · rintro ⟨⟨w, hw⟩, hmod⟩
    rcases Int.modEq_iff_dvd.mp hmod with ⟨t, ht⟩
    have hd₁_int : ((d₁ : ℕ) : ℤ) = (g : ℤ) * (i : ℤ) := by exact_mod_cast hd₁_eq.symm
    have hd₂_int : ((d₂ : ℕ) : ℤ) = (g : ℤ) * (j : ℤ) := by exact_mod_cast hd₂_eq.symm
    have hn_int : (n : ℤ) = (g : ℤ) * (w : ℤ) := by exact_mod_cast hw
    rw [show (((d₁ * j : ℕ)) : ℤ) = (d₁ : ℤ) * (j : ℤ) by push_cast; rfl] at ht
    have hk_eq : (k : ℤ) = (n : ℤ) * (i : ℤ) * u - (d₁ : ℤ) * (j : ℤ) * t := by linarith [ht]
    refine ⟨Int.ofNat_dvd.mp ⟨(w : ℤ) * u - (j : ℤ) * t, by rw [hk_eq, hn_int, hd₁_int]; ring⟩,
      Int.ofNat_dvd.mp ?_⟩
    rw [Nat.cast_sub hk]
    refine ⟨(w : ℤ) * v + (i : ℤ) * t, ?_⟩
    rw [show (n : ℤ) - (k : ℤ) = (n : ℤ) * ((i : ℤ) * u + (j : ℤ) * v) -
        ((n : ℤ) * (i : ℤ) * u - (d₁ : ℤ) * (j : ℤ) * t) by rw [hbezout, mul_one, hk_eq],
      hn_int, hd₁_int, hd₂_int]; ring

private lemma divisorConv_eq_sum_divisors_filter (a b r s : ℝ) (n : ℕ) :
    divisorConv a b (-r) (-s) n =
      ∑ d₁ ∈ Finset.Icc 1 (n - 1), (d₁ : ℝ) ^ (-r) *
        ∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s) *
          ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k ↦ d₁ ∣ k ∧ d₂ ∣ n - k),
            (k : ℝ) ^ a * ((n - k : ℕ) : ℝ) ^ b := by
  rw [divisorConv_eq_sum]
  have hsigma_eq : ∀ {q : ℝ} {m : ℕ}, 1 ≤ m → m ≤ n - 1 →
      realSigma (-q) m = ∑ d ∈ Finset.Icc 1 (n - 1), if d ∣ m then (d : ℝ) ^ (-q) else 0 := by
    intro q m hm1 hmn; rw [realSigma, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hm1, (Nat.le_of_dvd hm1 hd).trans hmn⟩, hd⟩,
      fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩
  calc ∑ k ∈ Finset.Icc 1 (n - 1),
        (k : ℝ) ^ a * realSigma (-r) k * ((n - k : ℕ) : ℝ) ^ b * realSigma (-s) (n - k)
      = ∑ k ∈ Finset.Icc 1 (n - 1), ∑ d₁ ∈ Finset.Icc 1 (n - 1), ∑ d₂ ∈ Finset.Icc 1 (n - 1),
          if d₁ ∣ k ∧ d₂ ∣ n - k then
            (d₁ : ℝ) ^ (-r) * ((d₂ : ℝ) ^ (-s) * ((k : ℝ) ^ a * ((n - k : ℕ) : ℝ) ^ b))
          else 0 := Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [hsigma_eq hk.1 hk.2, hsigma_eq (by omega) (by omega),
          show ((k : ℝ) ^ a * ∑ d₁ ∈ Finset.Icc 1 (n - 1), if d₁ ∣ k then (d₁ : ℝ) ^ (-r) else 0) *
              ((n - k : ℕ) : ℝ) ^ b *
              (∑ d₂ ∈ Finset.Icc 1 (n - 1), if d₂ ∣ n - k then (d₂ : ℝ) ^ (-s) else 0) =
            ((k : ℝ) ^ a * ((n - k : ℕ) : ℝ) ^ b) *
              ((∑ d₁ ∈ Finset.Icc 1 (n - 1), if d₁ ∣ k then (d₁ : ℝ) ^ (-r) else 0) *
               (∑ d₂ ∈ Finset.Icc 1 (n - 1), if d₂ ∣ n - k then (d₂ : ℝ) ^ (-s) else 0)) by ring,
          Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        by_cases hd₁ : d₁ ∣ k <;> by_cases hd₂ : d₂ ∣ n - k
        · simp only [hd₁, hd₂, and_self, ite_true]; ring
        · simp only [hd₁, hd₂, and_false, ite_true, ite_false, mul_zero]
        · simp only [hd₁, hd₂, false_and, ite_true, ite_false, mul_zero, zero_mul]
        · simp only [hd₁, hd₂, false_and, ite_false, mul_zero]
    _ = ∑ d₁ ∈ Finset.Icc 1 (n - 1), ∑ d₂ ∈ Finset.Icc 1 (n - 1), ∑ k ∈ Finset.Icc 1 (n - 1),
          if d₁ ∣ k ∧ d₂ ∣ n - k then
            (d₁ : ℝ) ^ (-r) * ((d₂ : ℝ) ^ (-s) * ((k : ℝ) ^ a * ((n - k : ℕ) : ℝ) ^ b))
          else 0 := Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl fun d₁ _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma sum_gcd_dvd_eq_sum_divisors_coprime {r s : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (∑ d₁ ∈ Finset.Icc 1 (n - 1), (d₁ : ℝ) ^ (-r) *
      ∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s) *
        (if Nat.gcd d₁ d₂ ∣ n then ((Nat.gcd d₁ d₂ : ℕ) : ℝ) / ((d₁ * d₂ : ℕ) : ℝ) else 0)) =
      ∑ w ∈ n.divisors, (w : ℝ) ^ (-r - s - 1) *
        ∑ i ∈ Finset.Icc 1 (n / w - 1), ∑ j ∈ Finset.Icc 1 (n / w - 1),
          if i.Coprime j then (i : ℝ) ^ (-(r + 1)) * (j : ℝ) ^ (-(s + 1)) else 0 := by
  let LHS_set := ((Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
    (fun p : ℕ × ℕ ↦ Nat.gcd p.1 p.2 ∣ n))
  let embW : ℕ → (ℕ × ℕ) ↪ (ℕ × ℕ × ℕ) :=
    fun w ↦ ⟨fun q ↦ (w, q), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let RHS_set := n.divisors.biUnion (fun w ↦
    ((Finset.Icc 1 (n / w - 1) ×ˢ Finset.Icc 1 (n / w - 1)).filter
      (fun q : ℕ × ℕ ↦ q.1.Coprime q.2)).map (embW w))
  rw [show (∑ d₁ ∈ Finset.Icc 1 (n - 1), (d₁ : ℝ) ^ (-r) *
        ∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s) *
          (if Nat.gcd d₁ d₂ ∣ n then ((Nat.gcd d₁ d₂ : ℕ) : ℝ) / ((d₁ * d₂ : ℕ) : ℝ) else 0)) =
      ∑ p ∈ LHS_set, (p.1 : ℝ) ^ (-r) * (p.2 : ℝ) ^ (-s) *
        (((Nat.gcd p.1 p.2 : ℕ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)) by
    simp_rw [Finset.mul_sum, ← Finset.sum_product']; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
    show (∑ w ∈ n.divisors, (w : ℝ) ^ (-r - s - 1) *
        ∑ i ∈ Finset.Icc 1 (n / w - 1), ∑ j ∈ Finset.Icc 1 (n / w - 1),
          if i.Coprime j then (i : ℝ) ^ (-(r + 1)) * (j : ℝ) ^ (-(s + 1)) else 0) =
      ∑ x ∈ RHS_set,
        (x.1 : ℝ) ^ (-r - s - 1) * ((x.2.1 : ℝ) ^ (-(r + 1)) * (x.2.2 : ℝ) ^ (-(s + 1))) by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_map, ← Finset.sum_product', Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [show embW w q = (w, q) from rfl]; dsimp only; split_ifs <;> ring
    · intro w₁ _ w₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨_, _, hq₁⟩; rcases Finset.mem_map.mp hx₂ with ⟨_, _, hq₂⟩
      exact hne ((congrArg Prod.fst hq₁).trans (congrArg Prod.fst hq₂).symm)]
  refine Finset.sum_nbij'
    (fun p : ℕ × ℕ ↦ (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)))
    (fun x : ℕ × ℕ × ℕ ↦ (x.1 * x.2.1, x.1 * x.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    simp only [LHS_set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hd₁1, hd₁n⟩, ⟨hd₂1, hd₂n⟩⟩, hgdvd⟩
    let w := Nat.gcd d₁ d₂
    have hw_pos : 0 < w := Nat.gcd_pos_of_pos_left d₂ (by omega)
    have hw_eq1 : w * (d₁ / w) = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
    have hw_eq2 : w * (d₂ / w) = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
    have hw_nw : w * (n / w) = n := Nat.mul_div_cancel' hgdvd
    have hi_lt : d₁ / w < n / w := (Nat.mul_lt_mul_left hw_pos).mp (by omega)
    have hj_lt : d₂ / w < n / w := (Nat.mul_lt_mul_left hw_pos).mp (by omega)
    simp only [RHS_set, Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_map, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    exact ⟨w, ⟨hgdvd, by omega⟩, (d₁ / w, d₂ / w),
      ⟨⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d₁ d₂)) hw_pos, by omega⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d₁ d₂)) hw_pos, by omega⟩⟩,
        Nat.coprime_div_gcd_div_gcd hw_pos⟩, rfl⟩
  · rintro ⟨w, ⟨i, j⟩⟩ hx
    simp only [RHS_set, Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_map, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc] at hx
    rcases hx with ⟨w', ⟨hw'_dvd, _⟩, ⟨i', j'⟩, ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hcop⟩, heq⟩
    change (w', (i', j')) = (w, (i, j)) at heq
    injection heq with hw_eq hpair_eq; subst hw_eq; injection hpair_eq with hi_eq hj_eq
    subst hi_eq hj_eq
    have hw_pos : 1 ≤ w' := Nat.pos_of_dvd_of_pos hw'_dvd hn
    have hnw := Nat.mul_div_cancel' hw'_dvd
    have hwi_lt : w' * i' < w' * (n / w') := (Nat.mul_lt_mul_left hw_pos).mpr (by omega)
    have hwj_lt : w' * j' < w' * (n / w') := (Nat.mul_lt_mul_left hw_pos).mpr (by omega)
    have hgcd_eq : Nat.gcd (w' * i') (w' * j') = w' := by
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    simp only [LHS_set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨Nat.mul_pos hw_pos hi1, by omega⟩, ⟨Nat.mul_pos hw_pos hj1, by omega⟩⟩,
      hgcd_eq.symm ▸ hw'_dvd⟩
  · rintro ⟨d₁, d₂⟩ _
    exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂))
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂))
  · rintro ⟨w, ⟨i, j⟩⟩ hx
    simp only [RHS_set, Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_map, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc] at hx
    rcases hx with ⟨w', ⟨hw'_dvd, _⟩, ⟨i', j'⟩, ⟨_, hcop⟩, heq⟩
    change (w', (i', j')) = (w, (i, j)) at heq
    injection heq with hw_eq hpair_eq; subst hw_eq; injection hpair_eq with hi_eq hj_eq
    subst hi_eq hj_eq
    have hw_pos : 0 < w' := Nat.pos_of_dvd_of_pos hw'_dvd hn
    have hgcd : Nat.gcd (w' * i') (w' * j') = w' := by
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    dsimp only; rw [hgcd, Nat.mul_div_right _ hw_pos, Nat.mul_div_right _ hw_pos]
  · rintro ⟨d₁, d₂⟩ hp
    simp only [LHS_set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    let w := Nat.gcd d₁ d₂; let i := d₁ / w; let j := d₂ / w
    have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left d₂ (by omega))
    have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (Nat.div_pos
      (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d₁ d₂)) (Nat.gcd_pos_of_pos_left d₂ (by omega)))
    have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (Nat.div_pos
      (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d₁ d₂)) (Nat.gcd_pos_of_pos_left d₂ (by omega)))
    change (d₁ : ℝ) ^ (-r) * (d₂ : ℝ) ^ (-s) * ((w : ℝ) / ((d₁ * d₂ : ℕ) : ℝ)) =
      (w : ℝ) ^ (-r - s - 1) * ((i : ℝ) ^ (-(r + 1)) * (j : ℝ) ^ (-(s + 1)))
    rw [Nat.cast_mul, show (d₁ : ℝ) = (w : ℝ) * (i : ℝ) by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)).symm,
      show (d₂ : ℝ) = (w : ℝ) * (j : ℝ) by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)).symm,
      Real.mul_rpow hw_pos.le hi_pos.le, Real.mul_rpow hw_pos.le hj_pos.le,
      show -r - s - 1 = -r + -s + -1 by ring, Real.rpow_add hw_pos, Real.rpow_add hw_pos,
      Real.rpow_neg_one, show -(r + 1) = -r + -1 by ring, Real.rpow_add hi_pos, Real.rpow_neg_one,
      show -(s + 1) = -s + -1 by ring, Real.rpow_add hj_pos, Real.rpow_neg_one]
    have hw_ne := hw_pos.ne'; have hi_ne := hi_pos.ne'; have hj_ne := hj_pos.ne'
    field_simp

/-- Main asymptotic theorem for weighted divisor-sum convolutions: for any real numbers
`a, b ≥ 0` and `r, s ≥ 1`,
`S_{-r,-s}^{(a,b)}(n) ~ (Γ(a+1) Γ(b+1) / Γ(a+b+2)) * (ζ(r+1) ζ(s+1) / ζ(r+s+2)) *
  σ_{-r-s-1}^{(a+b+1)}(n)` as `n → ∞`. -/
theorem isEquivalent_divisorConv {a b r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    divisorConv a b (-r) (-s) ~[Filter.atTop]
      fun n : ℕ ↦
        (Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2)) *
          (realZeta (r + 1) * realZeta (s + 1) / realZeta (r + s + 2)) *
          weightedSigma (-r - s - 1) (a + b + 1) n := by
  have ha1 : 1 ≤ a + 1 := by linarith
  have hb1 : 1 ≤ b + 1 := by linarith
  have hr_pos : 0 < r := by linarith
  have hs_pos : 0 < s := by linarith
  have hr1 : 1 < r + 1 := by linarith
  have hs1 : 1 < s + 1 := by linarith
  have hrs2 : 1 < r + s + 2 := by linarith
  simp_rw [show Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2) =
      realBeta (a + 1) (b + 1) by
    rw [realBeta_eq_gamma_div (by linarith) (by linarith)]; congr 2; ring]
  let Z : ℝ := realZeta (r + 1) * realZeta (s + 1) / realZeta (r + s + 2)
  have hZ_pos : 0 < Z := div_pos (mul_pos (realZeta_pos hr1) (realZeta_pos hs1)) (realZeta_pos hrs2)
  have hB_pos : 0 < realBeta (a + 1) (b + 1) := realBeta_pos (by linarith) (by linarith)
  let rhs : ℕ → ℝ := fun n ↦
    realBeta (a + 1) (b + 1) * Z * weightedSigma (-r - s - 1) (a + b + 1) n
  rw [Asymptotics.IsEquivalent]
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |divisorConv a b (-r) (-s) n - rhs n| ≤
        7 * (n : ℝ) ^ (a + b) * (1 + Real.log (n : ℝ)) ^ 2 + realBeta (a + 1) (b + 1) *
          (realZeta (s + 1) ^ 2 * (1 + 1 / r) * (n : ℝ) ^ (a + b + 1 - r) +
            realZeta (r + 1) ^ 2 * (1 + 1 / s) * (n : ℝ) ^ (a + b + 1 - s)) := by
    intro n hn
    have hn_pos : 0 < (n : ℝ) := by positivity
    let mid : ℝ := realBeta (a + 1) (b + 1) * (n : ℝ) ^ (a + b + 1) *
      ∑ d₁ ∈ Finset.Icc 1 (n - 1), (d₁ : ℝ) ^ (-r) * ∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s) *
        (if Nat.gcd d₁ d₂ ∣ n then ((Nat.gcd d₁ d₂ : ℕ) : ℝ) / ((d₁ * d₂ : ℕ) : ℝ) else 0)
    have herr₁ : |divisorConv a b (-r) (-s) n - mid| ≤
        7 * (n : ℝ) ^ (a + b) * (1 + Real.log (n : ℝ)) ^ 2 := by
      rw [divisorConv_eq_sum_divisors_filter]; dsimp only [mid]
      rw [Finset.mul_sum]; simp_rw [← mul_assoc]
      rw [show (∑ x ∈ Finset.Icc 1 (n - 1),
            realBeta (a + 1) (b + 1) * (n : ℝ) ^ (a + b + 1) * (x : ℝ) ^ (-r) *
              ∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s) *
                if x.gcd d₂ ∣ n then ((x.gcd d₂ : ℕ) : ℝ) / ((x * d₂ : ℕ) : ℝ) else 0) =
          ∑ d₁ ∈ Finset.Icc 1 (n - 1), (d₁ : ℝ) ^ (-r) *
            ∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s) *
              (if d₁.gcd d₂ ∣ n then (n : ℝ) ^ (a + b + 1) /
                (((d₁ * (d₂ / d₁.gcd d₂) : ℕ)) : ℝ) * realBeta (a + 1) (b + 1) else 0) by
        refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_; rw [Finset.mem_Icc] at hd₁
        rw [show realBeta (a + 1) (b + 1) * (n : ℝ) ^ (a + b + 1) * (d₁ : ℝ) ^ (-r) =
            (d₁ : ℝ) ^ (-r) * (realBeta (a + 1) (b + 1) * (n : ℝ) ^ (a + b + 1)) by ring,
          mul_assoc, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_; rw [Finset.mem_Icc] at hd₂; split_ifs with hgd
        · have hg_eq : (d₁.gcd d₂ : ℝ) * ((d₂ / d₁.gcd d₂ : ℕ) : ℝ) = (d₂ : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
          have hg_ne : ((d₁.gcd d₂ : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left d₂ (by omega)).ne'
          have hd₁_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hj_ne : ((d₂ / d₁.gcd d₂ : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d₁ d₂))
              (Nat.gcd_pos_of_pos_left d₂ (by omega))).ne'
          push_cast; rw [← hg_eq]; field_simp
        · ring, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_d₁ : ∀ d₁ ∈ Finset.Icc 1 (n - 1),
          |(d₁ : ℝ) ^ (-r) * (∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s) *
                ∑ k ∈ (Finset.Icc 1 (n - 1)).filter (fun k ↦ d₁ ∣ k ∧ d₂ ∣ n - k),
                  (k : ℝ) ^ a * ((n - k : ℕ) : ℝ) ^ b) -
            (d₁ : ℝ) ^ (-r) * (∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s) *
                if d₁.gcd d₂ ∣ n then (n : ℝ) ^ (a + b + 1) /
                  (((d₁ * (d₂ / d₁.gcd d₂) : ℕ)) : ℝ) * realBeta (a + 1) (b + 1) else 0)| ≤
          (d₁ : ℝ) ^ (-r) *
            ((∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s)) * (7 * (n : ℝ) ^ (a + b))) := by
        intro d₁ hd₁; rw [Finset.mem_Icc] at hd₁
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d₁ : ℝ) ^ (-r)),
          ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun d₂ hd₂ ↦ ?_)) (by positivity)
        rw [Finset.mem_Icc] at hd₂
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d₂ : ℝ) ^ (-s))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hgd : d₁.gcd d₂ ∣ n
        · simp only [hgd, ite_true]
          let m_step : ℕ := d₁ * (d₂ / d₁.gcd d₂)
          let k₀ : ℤ := (n : ℤ) * ((d₁ / d₁.gcd d₂ : ℕ) : ℤ) *
            Nat.gcdA (d₁ / d₁.gcd d₂) (d₂ / d₁.gcd d₂)
          have hm_pos : 1 ≤ m_step :=
            Nat.mul_pos hd₁.1 (Nat.div_pos (Nat.le_of_dvd hd₂.1 (Nat.gcd_dvd_right d₁ d₂))
              (Nat.gcd_pos_of_pos_left d₂ hd₁.1))
          rw [show (Finset.Icc 1 (n - 1)).filter (fun k ↦ d₁ ∣ k ∧ d₂ ∣ n - k) =
              (Finset.Icc 1 (n - 1)).filter (fun k : ℕ ↦ (k : ℤ) ≡ k₀ [ZMOD (m_step : ℤ)]) by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
            exact and_congr_right fun hk ↦ by
              rw [dvd_and_dvd_sub_iff_modEq hd₁.1 hd₂.1 (by omega)]; simp [hgd, k₀, m_step]]
          have hb_est := abs_sum_Icc_sub_one_modEq_rpow_sub_realBeta_le ha1 hb1 hm_pos hn k₀
          rwa [add_sub_cancel_right, add_sub_cancel_right,
            show a + 1 + (b + 1) - 1 = a + b + 1 by ring,
            show a + 1 + (b + 1) - 2 = a + b by ring] at hb_est
        · simp only [hgd, ite_false, sub_zero]
          rw [Finset.filter_eq_empty_iff.mpr fun k hk hdiv ↦ hgd
            ((dvd_and_dvd_sub_iff_modEq hd₁.1 hd₂.1
              (by rw [Finset.mem_Icc] at hk; omega)).mp hdiv).1,
            Finset.sum_empty, abs_zero]; positivity
      calc _ ≤ ∑ d₁ ∈ Finset.Icc 1 (n - 1), (d₁ : ℝ) ^ (-r) *
              ((∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s)) * (7 * (n : ℝ) ^ (a + b))) :=
            Finset.sum_le_sum hterm_d₁
        _ = 7 * (n : ℝ) ^ (a + b) * (∑ d₁ ∈ Finset.Icc 1 (n - 1), (d₁ : ℝ) ^ (-r)) *
              (∑ d₂ ∈ Finset.Icc 1 (n - 1), (d₂ : ℝ) ^ (-s)) := by rw [← Finset.sum_mul]; ring
        _ ≤ 7 * (n : ℝ) ^ (a + b) * (1 + Real.log (n : ℝ)) * (1 + Real.log (n : ℝ)) := by
            have h1 := mul_le_mul (sum_Icc_rpow_neg_le_one_add_log hr n)
              (sum_Icc_rpow_neg_le_one_add_log hs n) (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hn)))
            linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 7 * (n : ℝ) ^ (a + b))]
        _ = 7 * (n : ℝ) ^ (a + b) * (1 + Real.log (n : ℝ)) ^ 2 := by ring
    have herr₂ : |mid - rhs n| ≤ realBeta (a + 1) (b + 1) *
          (realZeta (s + 1) ^ 2 * (1 + 1 / r) * (n : ℝ) ^ (a + b + 1 - r) +
            realZeta (r + 1) ^ 2 * (1 + 1 / s) * (n : ℝ) ^ (a + b + 1 - s)) := by
      dsimp only [mid, rhs]; rw [sum_gcd_dvd_eq_sum_divisors_coprime hn, weightedSigma, realSigma]
      have hZ_tsum : Z = ∑' i : ℕ+, ∑' j : ℕ+,
          if (i : ℕ).Coprime (j : ℕ) then
            ((i : ℕ) : ℝ) ^ (-(r + 1)) * ((j : ℕ) : ℝ) ^ (-(s + 1)) else 0 := by
        have h := (tsum_coprime_rpow_neg_mul hr1 hs1).symm
        rwa [show r + 1 + (s + 1) = r + s + 2 by ring] at h
      rw [show realBeta (a + 1) (b + 1) * (n : ℝ) ^ (a + b + 1) *
            (∑ w ∈ n.divisors, (w : ℝ) ^ (-r - s - 1) *
              ∑ i ∈ Finset.Icc 1 (n / w - 1), ∑ j ∈ Finset.Icc 1 (n / w - 1),
                if i.Coprime j then (i : ℝ) ^ (-(r + 1)) * (j : ℝ) ^ (-(s + 1)) else 0) -
          realBeta (a + 1) (b + 1) * Z *
            ((n : ℝ) ^ (a + b + 1) * ∑ d ∈ n.divisors, (d : ℝ) ^ (-r - s - 1)) =
          realBeta (a + 1) (b + 1) * (n : ℝ) ^ (a + b + 1) *
            ∑ w ∈ n.divisors, (w : ℝ) ^ (-r - s - 1) *
              ((∑ i ∈ Finset.Icc 1 (n / w - 1), ∑ j ∈ Finset.Icc 1 (n / w - 1),
                  if i.Coprime j then (i : ℝ) ^ (-(r + 1)) * (j : ℝ) ^ (-(s + 1)) else 0) - Z) by
          simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; ring,
        abs_mul, abs_of_nonneg (mul_nonneg hB_pos.le (by positivity))]
      have hsum_w :
          |∑ w ∈ n.divisors, (w : ℝ) ^ (-r - s - 1) *
              ((∑ i ∈ Finset.Icc 1 (n / w - 1), ∑ j ∈ Finset.Icc 1 (n / w - 1),
                  if i.Coprime j then (i : ℝ) ^ (-(r + 1)) * (j : ℝ) ^ (-(s + 1)) else 0) - Z)| ≤
          realZeta (s + 1) ^ 2 * (1 + 1 / r) * (n : ℝ) ^ (-r) +
            realZeta (r + 1) ^ 2 * (1 + 1 / s) * (n : ℝ) ^ (-s) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hw_term : ∀ w ∈ n.divisors,
            |(w : ℝ) ^ (-r - s - 1) *
              ((∑ i ∈ Finset.Icc 1 (n / w - 1), ∑ j ∈ Finset.Icc 1 (n / w - 1),
                  if i.Coprime j then (i : ℝ) ^ (-(r + 1)) * (j : ℝ) ^ (-(s + 1)) else 0) - Z)| ≤
            realZeta (s + 1) * (1 + 1 / r) * (n : ℝ) ^ (-r) * (w : ℝ) ^ (-(s + 1)) +
              realZeta (r + 1) * (1 + 1 / s) * (n : ℝ) ^ (-s) * (w : ℝ) ^ (-(r + 1)) := by
          intro w hw
          have hw_dvd : w ∣ n := Nat.dvd_of_mem_divisors hw
          have hw_pos : 0 < (w : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hw)
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ (-r - s - 1)), hZ_tsum]
          have htail := coprime_double_tail_le hr_pos hs_pos
            (Nat.div_pos (Nat.le_of_dvd hn hw_dvd) (Nat.pos_of_mem_divisors hw))
          have hw_id : ∀ p q : ℝ, -r - s - 1 + p = q →
              (w : ℝ) ^ (-r - s - 1) * (((n / w : ℕ) : ℝ) ^ (-p)) =
              (n : ℝ) ^ (-p) * (w : ℝ) ^ q := fun p q hpq ↦ by
            rw [Nat.cast_div hw_dvd hw_pos.ne', Real.div_rpow hn_pos.le hw_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hw_pos.le, neg_neg, ← mul_assoc,
              mul_comm ((w : ℝ) ^ (-r - s - 1)), mul_assoc, ← Real.rpow_add hw_pos, hpq]
          calc _ ≤ (w : ℝ) ^ (-r - s - 1) *
                (realZeta (s + 1) * (1 + 1 / r) * ((n / w : ℕ) : ℝ) ^ (-r) +
                  realZeta (r + 1) * (1 + 1 / s) * ((n / w : ℕ) : ℝ) ^ (-s)) :=
                mul_le_mul_of_nonneg_left htail (by positivity)
            _ = realZeta (s + 1) * (1 + 1 / r) *
                  ((w : ℝ) ^ (-r - s - 1) * ((n / w : ℕ) : ℝ) ^ (-r)) +
                realZeta (r + 1) * (1 + 1 / s) *
                  ((w : ℝ) ^ (-r - s - 1) * ((n / w : ℕ) : ℝ) ^ (-s)) := by ring
            _ = _ := by rw [hw_id r (-(s + 1)) (by ring), hw_id s (-(r + 1)) (by ring)]; ring
        calc _ ≤ ∑ w ∈ n.divisors,
                (realZeta (s + 1) * (1 + 1 / r) * (n : ℝ) ^ (-r) * (w : ℝ) ^ (-(s + 1)) +
                  realZeta (r + 1) * (1 + 1 / s) * (n : ℝ) ^ (-s) * (w : ℝ) ^ (-(r + 1))) :=
              Finset.sum_le_sum hw_term
          _ = realZeta (s + 1) * (1 + 1 / r) * (n : ℝ) ^ (-r) * realSigma (-(s + 1)) n +
                realZeta (r + 1) * (1 + 1 / s) * (n : ℝ) ^ (-s) * realSigma (-(r + 1)) n := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, realSigma, realSigma]
          _ ≤ realZeta (s + 1) * (1 + 1 / r) * (n : ℝ) ^ (-r) * realZeta (s + 1) +
                realZeta (r + 1) * (1 + 1 / s) * (n : ℝ) ^ (-s) * realZeta (r + 1) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (realSigma_le_realZeta hs1 hn)
                  (mul_nonneg (mul_nonneg (realZeta_pos hs1).le (by positivity)) (by positivity)))
                (mul_le_mul_of_nonneg_left (realSigma_le_realZeta hr1 hn)
                  (mul_nonneg (mul_nonneg (realZeta_pos hr1).le (by positivity)) (by positivity)))
          _ = _ := by ring
      calc _ ≤ realBeta (a + 1) (b + 1) * (n : ℝ) ^ (a + b + 1) *
              (realZeta (s + 1) ^ 2 * (1 + 1 / r) * (n : ℝ) ^ (-r) +
                realZeta (r + 1) ^ 2 * (1 + 1 / s) * (n : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_left hsum_w (mul_nonneg hB_pos.le (by positivity))
        _ = realBeta (a + 1) (b + 1) *
              (realZeta (s + 1) ^ 2 * (1 + 1 / r) * ((n : ℝ) ^ (a + b + 1) * (n : ℝ) ^ (-r)) +
                realZeta (r + 1) ^ 2 * (1 + 1 / s) * ((n : ℝ) ^ (a + b + 1) * (n : ℝ) ^ (-s))) := by
            ring
        _ = _ := by rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← sub_eq_add_neg,
            ← sub_eq_add_neg]
    have htri := abs_add_le (divisorConv a b (-r) (-s) n - mid) (mid - rhs n)
    rw [sub_add_sub_cancel] at htri; linarith
  have hrhs_ge : ∀ n : ℕ, 1 ≤ n →
      realBeta (a + 1) (b + 1) * Z * (n : ℝ) ^ (a + b + 1) ≤ rhs n := fun n hn ↦ by
    dsimp only [rhs, weightedSigma]
    simpa using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (one_le_realSigma hn _) (by positivity))
      (mul_nonneg hB_pos.le hZ_pos.le)
  have ho_pow : (fun n : ℕ ↦ divisorConv a b (-r) (-s) n - rhs n)
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (a + b + 1)) := by
    refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (Real.rpow_pos_of_pos (by positivity : 0 < (n : ℝ)) _).ne'
    · let u : ℕ → ℝ := fun n ↦ 7 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) +
        realBeta (a + 1) (b + 1) *
          (realZeta (s + 1) ^ 2 * (1 + 1 / r) * (n : ℝ) ^ (-r) +
            realZeta (r + 1) ^ 2 * (1 + 1 / s) * (n : ℝ) ^ (-s))
      have hu_lim : Tendsto u Filter.atTop (𝓝 0) := by
        have hlog_div :=
          (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
        have hone_div : Tendsto (fun x : ℝ ↦ 1 / x ^ ((1 : ℝ) / 2)) Filter.atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' <| by
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
            rw [Real.rpow_neg hx.le, inv_eq_one_div]
        have hterm1_real : Tendsto (fun x : ℝ ↦ (1 + Real.log x) ^ 2 / x) Filter.atTop (𝓝 0) := by
          have h1 := hone_div.add hlog_div; simp only [add_zero, ← add_div] at h1
          refine (by simpa using h1.pow 2 :
            Tendsto (fun x : ℝ ↦ ((1 + Real.log x) / x ^ ((1 : ℝ) / 2)) ^ 2)
              Filter.atTop (𝓝 0)).congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
          rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hx.le]; norm_num
        have hterm1 : Tendsto (fun n : ℕ ↦ 7 * ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
            Filter.atTop (𝓝 0) := by
          simpa using (hterm1_real.comp tendsto_natCast_atTop_atTop).const_mul 7
        have hr_lim := (tendsto_rpow_neg_atTop hr_pos).comp tendsto_natCast_atTop_atTop
        have hs_lim := (tendsto_rpow_neg_atTop hs_pos).comp tendsto_natCast_atTop_atTop
        have hterm2 : Tendsto (fun n : ℕ ↦ realBeta (a + 1) (b + 1) *
            (realZeta (s + 1) ^ 2 * (1 + 1 / r) * (n : ℝ) ^ (-r) +
              realZeta (r + 1) ^ 2 * (1 + 1 / s) * (n : ℝ) ^ (-s))) Filter.atTop (𝓝 0) := by
          simpa using (((hr_lim.const_mul (realZeta (s + 1) ^ 2 * (1 + 1 / r))).add
            (hs_lim.const_mul (realZeta (r + 1) ^ 2 * (1 + 1 / s)))).const_mul
            (realBeta (a + 1) (b + 1)))
        simpa [u] using hterm1.add hterm2
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hu_lim
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : 0 < (n : ℝ) := by positivity
      have hpow_pos : 0 < (n : ℝ) ^ (a + b + 1) := Real.rpow_pos_of_pos hn_pos _
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos]
      refine (hbound n hn).trans_eq ?_; dsimp only [u]
      have h3 : ((1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (n : ℝ) ^ (a + b + 1) =
          (n : ℝ) ^ (a + b) * (1 + Real.log (n : ℝ)) ^ 2 := by
        rw [show (n : ℝ) ^ (a + b + 1) = (n : ℝ) * (n : ℝ) ^ (a + b) by
          rw [show a + b + 1 = 1 + (a + b) by ring, Real.rpow_add hn_pos, Real.rpow_one]]
        field_simp
      rw [show (n : ℝ) ^ (a + b + 1 - r) = (n : ℝ) ^ (-r) * (n : ℝ) ^ (a + b + 1) by
          rw [← Real.rpow_add hn_pos]; congr 1; ring,
        show (n : ℝ) ^ (a + b + 1 - s) = (n : ℝ) ^ (-s) * (n : ℝ) ^ (a + b + 1) by
          rw [← Real.rpow_add hn_pos]; congr 1; ring]
      linear_combination -7 * h3
  have hO_rhs : (fun n : ℕ ↦ (n : ℝ) ^ (a + b + 1)) =O[Filter.atTop] rhs := by
    have hc_pos : 0 < realBeta (a + 1) (b + 1) * Z := mul_pos hB_pos hZ_pos
    refine Asymptotics.IsBigO.of_bound ((realBeta (a + 1) (b + 1) * Z)⁻¹) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hge := hrhs_ge n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (le_trans (by positivity) hge)]
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hc_pos.le)
    rwa [inv_mul_cancel_left₀ hc_pos.ne'] at hmul
  exact ho_pow.trans_isBigO hO_rhs

/-- Ramanujan's asymptotic formula for unweighted divisor-sum convolutions: for `r, s ≥ 1`,
`S_{r,s}(n) ~ (Γ(r+1) Γ(s+1) / Γ(r+s+2)) * (ζ(r+1) ζ(s+1) / ζ(r+s+2)) * σ_{r+s+1}(n)`
as `n → ∞`. -/
theorem isEquivalent_unweightedDivisorConv {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    unweightedDivisorConv r s ~[Filter.atTop]
      fun n : ℕ ↦
        (Real.Gamma (r + 1) * Real.Gamma (s + 1) / Real.Gamma (r + s + 2)) *
          (realZeta (r + 1) * realZeta (s + 1) / realZeta (r + s + 2)) *
          realSigma (r + s + 1) n := by
  refine ((isEquivalent_divisorConv (a := r) (b := s)
    (by linarith) (by linarith) hr hs).congr_left ?_).congr_right ?_
  · exact Eventually.of_forall fun n ↦ divisorConv_eq_unweightedDivisorConv r s n
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [show -r - s - 1 = -(r + s + 1) by ring, weightedSigma_neg_self hn (r + s + 1)]

end Papers.arxiv_2601_18599
