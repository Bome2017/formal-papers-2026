module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, Biswajyoti Saha,
   "Ramaswami Type translation formulae for the polylogarithm functions", arXiv:2601.02921,
   https://arxiv.org/abs/2601.02921, DOI: https://doi.org/10.1007/s11139-026-01436-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Continuation
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Core Definitions for Polylogarithm Translation Formulae

This module establishes the foundational definitions and algebraic evaluation lemmas for the
formalization of `arXiv:2601.02921` under standard Lean axioms, built on canonical `Mathlib` and
`PaperLib` carriers (`riemannZeta`, `LSeries.entireExtension`, `bernoulli`,
`Polynomial.bernoulli`, `ascPochhammer`, and `IsPrimitiveRoot`).

## Main declarations

- `Papers.arxiv_2601_02921.pochhammerCoeff`: normalized rising factorial polynomial
  $P_n(s) = s(s+1)\cdots(s+n-1)/n!$.
- `Papers.arxiv_2601_02921.deltaIntPart`: integer part $\delta_q = \lfloor 1/q \rfloor$ for a
  root-of-unity order $q \ge 1$.
- `Papers.arxiv_2601_02921.generalizedEulerPoly`: generalized Euler polynomial $E_{q,n}(X)$ over
  $\mathbb{Q}$.
- `Papers.arxiv_2601_02921.lerchPhi`: Lerch zeta Dirichlet series
  $\phi(s, a, z) = \sum_{n=0}^{\infty} z^n / (n + a)^s$ for $a > 0$.
- `Papers.arxiv_2601_02921.polylogMeromorphic`: meromorphic continuation of $\mathrm{Li}_z(s)$
  across $\mathbb{C}$ (equal to `riemannZeta` at $z = 1$ and `LSeries.entireExtension (z ^ ·)`
  for $z \ne 1$).
- `Papers.arxiv_2601_02921.altPowerSum`, `Papers.arxiv_2601_02921.altPowerSumRat`: alternating
  finite power sums $T(s, k) = \sum_{h=1}^{k-1} (-1)^h h^s$ over $\mathbb{C}$ and $\mathbb{Q}$.
- `Papers.arxiv_2601_02921.HasZetaSeriesRep`, `Papers.arxiv_2601_02921.HasOddZetaSeriesRep`:
  rational $\zeta$-series and odd-$\zeta$-series representations of real numbers.
- `Papers.arxiv_2601_02921.tangentNumberRat`, `Papers.arxiv_2601_02921.tangentNumber`: tangent
  numbers $T_n = (-1)^n 2^{2n}(1 - 2^{2n}) B_{2n} / (2n)$.

## Source correspondence

- `Ramaswami-type-submission.tex` (`arXiv:2601.02921`):
  - Rising factorial coefficients $P_n(s)$ (lines 97–100, 613–621): `pochhammerCoeff`,
    `pochhammerCoeff_neg_nat`, `pochhammerCoeff_neg_nat_of_lt`
  - $\zeta$-series representations (lines 175–184): `HasZetaSeriesRep`, `HasOddZetaSeriesRep`
  - Root-of-unity indicator $\delta_q = \lfloor 1/q \rfloor$ (lines 190, 400): `deltaIntPart`,
    `sum_range_inv_pow_eq_cpow_deltaIntPart`, `sum_Icc_pow_eq_cpow_deltaIntPart_sub_one`
  - Generalized Euler polynomials $E_{q,n}(x)$ (, lines 212–216):
    `generalizedEulerPoly`
  - Lerch zeta series $\phi(s, a, z)$ (, lines 300–305): `lerchPhi`
  - Meromorphic polylogarithm $\mathrm{Li}_z(s)$ (lines 133–141, 576–588): `polylogMeromorphic`
  - Alternating power sums $T(s, k)$ (lines 591–594, 605–607, 678): `altPowerSum`,
    `altPowerSumRat`
  - Tangent numbers $T_n$ (lines 154–157, 705–708): `tangentNumberRat`, `tangentNumber`

## Formalization Notes

None in this module (see `README.md#formalization-notes` for `LerchSeries.lean`).
-/

public section

open Filter
open scoped BigOperators Nat Topology Polynomial

namespace Papers.arxiv_2601_02921

/-! ### Normalized Rising Factorial Polynomials $P_n(s)$ -/

/-- Normalized rising factorial coefficient $P_n(s) = \frac{s(s+1)\cdots(s+n-1)}{n!}$ for
$n \in \mathbb{N}$ and $s \in \mathbb{C}$, with $P_0(s) = 1$. -/
noncomputable def pochhammerCoeff (n : ℕ) (s : ℂ) : ℂ :=
  (ascPochhammer ℂ n).eval s / (n.factorial : ℂ)

/-- Definitional unfolding of `pochhammerCoeff`. -/
theorem pochhammerCoeff_def (n : ℕ) (s : ℂ) :
    pochhammerCoeff n s = (ascPochhammer ℂ n).eval s / (n.factorial : ℂ) := by
  rfl

@[simp, grind =]
theorem pochhammerCoeff_zero (s : ℂ) : pochhammerCoeff 0 s = 1 := by
  simp [pochhammerCoeff]

@[simp, grind =]
theorem pochhammerCoeff_one (s : ℂ) : pochhammerCoeff 1 s = s := by
  simp [pochhammerCoeff]

/-- Multiplicative step recurrence $P_{n+1}(s) = P_n(s) \cdot \frac{s + n}{n + 1}$. -/
theorem pochhammerCoeff_succ (n : ℕ) (s : ℂ) :
    pochhammerCoeff (n + 1) s = pochhammerCoeff n s * (s + (n : ℂ)) / ((n : ℂ) + 1) := by
  rw [pochhammerCoeff, pochhammerCoeff, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [h1, hn]

/-- Evaluation $P_n(2) = n + 1$ for all $n \in \mathbb{N}$. -/
@[simp]
theorem pochhammerCoeff_two_right (n : ℕ) : pochhammerCoeff n 2 = (n : ℂ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammerCoeff_succ, ih]
    have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [h1]
    push_cast
    ring

private lemma ascPochhammer_eval_neg_nat (m n : ℕ) :
    (ascPochhammer ℂ m).eval (-(n : ℂ)) =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) * (n.choose m : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    have hchooseC :
        ((n.choose (m + 1) : ℂ) * ((m : ℂ) + 1)) =
          (n.choose m : ℂ) * (if m ≤ n then (n : ℂ) - (m : ℂ) else 0) := by
      have hnat := Nat.choose_succ_right_eq n m
      by_cases hmn : m ≤ n
      · simp only [hmn, ↓reduceIte]
        have hcast : ((n.choose (m + 1) * (m + 1) : ℕ) : ℂ) = ((n.choose m * (n - m) : ℕ) : ℂ) :=
          congrArg Nat.cast hnat
        simpa [Nat.cast_sub hmn] using hcast
      · have hzero : n - m = 0 := Nat.sub_eq_zero_of_le (by omega)
        have hc0 : n.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hmn, hc0]
    by_cases hmn : m ≤ n
    · simp only [hmn, ↓reduceIte] at hchooseC
      push_cast
      calc
        (-1 : ℂ) ^ m * (m.factorial : ℂ) * (n.choose m : ℂ) * (-(n : ℂ) + (m : ℂ))
            = (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) *
                ((n.choose m : ℂ) * ((n : ℂ) - (m : ℂ))) := by
              rw [pow_succ]
              ring
        _ = (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) *
              ((n.choose (m + 1) : ℂ) * ((m : ℂ) + 1)) := by
              rw [hchooseC]
        _ = (-1 : ℂ) ^ (m + 1) * (((m : ℂ) + 1) * (m.factorial : ℂ)) *
              (n.choose (m + 1) : ℂ) := by ring
    · have hc0 : n.choose m = 0 ∨ m = n := by
        by_cases hlt : n < m
        · exact Or.inl (Nat.choose_eq_zero_of_lt hlt)
        · omega
      rcases hc0 with hc0 | rfl
      · have hc1 : n.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc0, hc1]
      · omega

/-- Evaluation of $P_m(-n)$ at nonpositive integers: $P_m(-n) = (-1)^m \binom{n}{m}$ (which
vanishes for $n < m$). -/
theorem pochhammerCoeff_neg_nat (m n : ℕ) :
    pochhammerCoeff m (-(n : ℂ)) = (-1 : ℂ) ^ m * (n.choose m : ℂ) := by
  rw [pochhammerCoeff, ascPochhammer_eval_neg_nat]
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hm]

/-- Vanishing $P_m(-n) = 0$ when $n < m$. -/
theorem pochhammerCoeff_neg_nat_of_lt {m n : ℕ} (h : n < m) :
    pochhammerCoeff m (-(n : ℂ)) = 0 := by
  rw [pochhammerCoeff_neg_nat, Nat.choose_eq_zero_of_lt h]
  simp

/-! ### Integer Part $\delta_q = \lfloor 1/q \rfloor$ and Root-of-Unity Sums -/

/-- The integer part $\delta_q = \lfloor 1 / q \rfloor$ for $q \in \mathbb{N}$. -/
noncomputable def deltaIntPart (q : ℕ) : ℤ :=
  ⌊(1 : ℝ) / (q : ℝ)⌋

/-- Definitional unfolding of `deltaIntPart`. -/
theorem deltaIntPart_def (q : ℕ) : deltaIntPart q = ⌊(1 : ℝ) / (q : ℝ)⌋ := by
  rfl

@[simp, grind =]
theorem deltaIntPart_one : deltaIntPart 1 = 1 := by
  simp [deltaIntPart]

/-- For $q \ge 2$, the integer part $\delta_q = \lfloor 1 / q \rfloor$ vanishes. -/
theorem deltaIntPart_of_two_le {q : ℕ} (hq : 2 ≤ q) : deltaIntPart q = 0 := by
  rw [deltaIntPart, Int.floor_eq_iff]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  refine ⟨?_, ?_⟩
  · simp only [Int.cast_zero]
    exact div_nonneg zero_le_one hq_pos.le
  · simp only [Int.cast_zero, zero_add]
    exact (div_lt_one hq_pos).mpr hq_gt

/-- For a primitive $q$-th root of unity $z$ ($q \ge 1$) and $k = bq + 1$, the geometric sum
$\sum_{h=0}^{k-1} z^{-h}$ equals $k^{\delta_q}$. -/
theorem sum_range_inv_pow_eq_cpow_deltaIntPart {z : ℂ} {q b k : ℕ} (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) :
    ∑ h ∈ Finset.range k, (z⁻¹) ^ h = (k : ℂ) ^ (deltaIntPart q : ℂ) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hz1 : z = 1 := IsPrimitiveRoot.one_right_iff.mp hz
    simp [hz1, Complex.cpow_one]
  · have hwinv : IsPrimitiveRoot z⁻¹ q := hz.inv
    have hw_ne : z⁻¹ ≠ 1 := hwinv.ne_one (by omega)
    have hpow : (z⁻¹) ^ k = z⁻¹ := by
      rw [hk, pow_add, pow_one, mul_comm b q, pow_mul, hwinv.pow_eq_one, one_pow, one_mul]
    rw [geom_sum_eq hw_ne k, hpow, deltaIntPart_of_two_le hq2]
    simp [sub_ne_zero.mpr hw_ne]

/-- For a primitive $q$-th root of unity $z$ ($q \ge 1$) and $k = bq + 1$, the truncated sum
$\sum_{h=1}^{k-1} z^h$ equals $k^{\delta_q} - 1$. -/
theorem sum_Icc_pow_eq_cpow_deltaIntPart_sub_one {z : ℂ} {q b k : ℕ} (hq : 1 ≤ q)
    (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) :
    ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h = (k : ℂ) ^ (deltaIntPart q : ℂ) - 1 := by
  have hk1 : 1 ≤ k := by omega
  have hsplit : ∑ h ∈ Finset.range k, z ^ h = 1 + ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h := by
    have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  have htot : ∑ h ∈ Finset.range k, z ^ h = (k : ℂ) ^ (deltaIntPart q : ℂ) := by
    have hinv := sum_range_inv_pow_eq_cpow_deltaIntPart hq hz.inv hk
    simpa using hinv
  linear_combination htot - hsplit

/-! ### Generalized Euler Polynomials $E_{q,n}(X)$ -/

/-- The generalized Euler polynomial $E_{q,n}(X) \in \mathbb{Q}[X]$, given for $q \ge 1$ by
$\frac{q^{n+1}}{n+1}\bigl(B_{n+1}(\frac{X+1}{q}) - B_{n+1}(\frac{X}{q})\bigr)$ and $0$ at
$q = 0$. -/
noncomputable def generalizedEulerPoly (q n : ℕ) : ℚ[X] :=
  if q = 0 then 0
  else
    Polynomial.C ((q : ℚ) ^ (n + 1) / ((n : ℚ) + 1)) *
      ((Polynomial.bernoulli (n + 1)).comp (Polynomial.C (1 / (q : ℚ)) * (Polynomial.X + 1)) -
        (Polynomial.bernoulli (n + 1)).comp (Polynomial.C (1 / (q : ℚ)) * Polynomial.X))

/-- Definitional unfolding of `generalizedEulerPoly`. -/
theorem generalizedEulerPoly_def (q n : ℕ) :
    generalizedEulerPoly q n =
      if q = 0 then 0
      else
        Polynomial.C ((q : ℚ) ^ (n + 1) / ((n : ℚ) + 1)) *
          ((Polynomial.bernoulli (n + 1)).comp
              (Polynomial.C (1 / (q : ℚ)) * (Polynomial.X + 1)) -
            (Polynomial.bernoulli (n + 1)).comp
              (Polynomial.C (1 / (q : ℚ)) * Polynomial.X)) := by
  rfl

@[simp, grind =]
theorem generalizedEulerPoly_zero_left (n : ℕ) : generalizedEulerPoly 0 n = 0 := by
  simp [generalizedEulerPoly]

/-- Unfolding of `generalizedEulerPoly q n` for nonzero $q$. -/
theorem generalizedEulerPoly_of_ne_zero {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    generalizedEulerPoly q n =
      Polynomial.C ((q : ℚ) ^ (n + 1) / ((n : ℚ) + 1)) *
        ((Polynomial.bernoulli (n + 1)).comp (Polynomial.C (1 / (q : ℚ)) * (Polynomial.X + 1)) -
          (Polynomial.bernoulli (n + 1)).comp (Polynomial.C (1 / (q : ℚ)) * Polynomial.X)) := by
  simp [generalizedEulerPoly, hq]

/-! ### Lerch Zeta Series $\phi(s, a, z)$ and Meromorphic Polylogarithm $\mathrm{Li}_z(s)$ -/

/-- The Lerch zeta Dirichlet series $\phi(s, a, z) = \sum_{n=0}^{\infty} z^n / (n + a)^s$ for
$a > 0$ (guarded to $0$ when $a \le 0$). -/
noncomputable def lerchPhi (s : ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  if 0 < a then ∑' n : ℕ, z ^ n / (((n : ℝ) + a : ℝ) : ℂ) ^ s else 0

/-- Definitional unfolding of `lerchPhi`. -/
theorem lerchPhi_def (s : ℂ) (a : ℝ) (z : ℂ) :
    lerchPhi s a z = if 0 < a then ∑' n : ℕ, z ^ n / (((n : ℝ) + a : ℝ) : ℂ) ^ s else 0 := by
  rfl

/-- Series evaluation of `lerchPhi s a z` for $a > 0$. -/
theorem lerchPhi_of_pos (s : ℂ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    lerchPhi s a z = ∑' n : ℕ, z ^ n / (((n : ℝ) + a : ℝ) : ℂ) ^ s := by
  simp [lerchPhi, ha]

/-- Guarded evaluation of `lerchPhi s a z` for $a \le 0$. -/
theorem lerchPhi_of_nonpos (s : ℂ) {a : ℝ} (ha : a ≤ 0) (z : ℂ) :
    lerchPhi s a z = 0 := by
  rw [lerchPhi, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ha)]

/-- Meromorphic continuation of the polylogarithm $\mathrm{Li}_z(s)$ in the complex $s$-plane:
`riemannZeta s` when $z = 1$, and `LSeries.entireExtension (fun n ↦ z ^ n) s` when $z \ne 1$. -/
noncomputable def polylogMeromorphic (s z : ℂ) : ℂ :=
  if z = 1 then riemannZeta s else LSeries.entireExtension (fun n ↦ z ^ n) s

/-- Definitional unfolding of `polylogMeromorphic`. -/
theorem polylogMeromorphic_def (s z : ℂ) :
    polylogMeromorphic s z =
      if z = 1 then riemannZeta s else LSeries.entireExtension (fun n ↦ z ^ n) s := by
  rfl

@[simp, grind =]
theorem polylogMeromorphic_one (s : ℂ) : polylogMeromorphic s 1 = riemannZeta s := by
  simp [polylogMeromorphic]

/-- Evaluation of `polylogMeromorphic s z` for $z \ne 1$. -/
theorem polylogMeromorphic_of_ne_one (s : ℂ) {z : ℂ} (hz : z ≠ 1) :
    polylogMeromorphic s z = LSeries.entireExtension (fun n ↦ z ^ n) s := by
  simp [polylogMeromorphic, hz]

/-! ### Alternating Finite Power Sums $T(s, k)$ -/

/-- Complex alternating finite power sum $T(s, k) = \sum_{h=1}^{k-1} (-1)^h h^s$. -/
noncomputable def altPowerSum (s : ℂ) (k : ℕ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 (k - 1), (-1 : ℂ) ^ h * (h : ℂ) ^ s

/-- Definitional unfolding of `altPowerSum`. -/
theorem altPowerSum_def (s : ℂ) (k : ℕ) :
    altPowerSum s k = ∑ h ∈ Finset.Icc 1 (k - 1), (-1 : ℂ) ^ h * (h : ℂ) ^ s := by
  rfl

/-- Rational alternating finite power sum $T(m, k) = \sum_{h=1}^{k-1} (-1)^h h^m \in \mathbb{Q}$
for integer exponents $m \in \mathbb{Z}$. -/
def altPowerSumRat (m : ℤ) (k : ℕ) : ℚ :=
  ∑ h ∈ Finset.Icc 1 (k - 1), (-1 : ℚ) ^ h * (h : ℚ) ^ m

/-- Definitional unfolding of `altPowerSumRat`. -/
theorem altPowerSumRat_def (m : ℤ) (k : ℕ) :
    altPowerSumRat m k = ∑ h ∈ Finset.Icc 1 (k - 1), (-1 : ℚ) ^ h * (h : ℚ) ^ m := by
  rfl

/-- Compatibility between `altPowerSumRat` and `altPowerSum` at integer exponents. -/
@[simp, grind =]
theorem cast_altPowerSumRat (m : ℤ) (k : ℕ) :
    (altPowerSumRat m k : ℂ) = altPowerSum (m : ℂ) k := by
  simp only [altPowerSumRat, altPowerSum, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_zpow, Rat.cast_natCast]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Complex.cpow_intCast]

/-- Evaluation $T(s, 3) = 2^s - 1$ for all $s \in \mathbb{C}$. -/
@[simp]
theorem altPowerSum_three (s : ℂ) : altPowerSum s 3 = (2 : ℂ) ^ s - 1 := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [altPowerSum, show 3 - 1 = 2 from rfl, hIcc]
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp [Complex.one_cpow]
  ring

/-- Rational evaluation $T(m, 3) = 2^m - 1$ for all $m \in \mathbb{Z}$. -/
@[simp]
theorem altPowerSumRat_three (m : ℤ) : altPowerSumRat m 3 = (2 : ℚ) ^ m - 1 := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [altPowerSumRat, show 3 - 1 = 2 from rfl, hIcc]
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp
  ring

/-! ### $\zeta$-Series Representations and Tangent Numbers -/

/-- A real number $x$ has a $\zeta$-series representation if $x = \sum_{n=2}^{\infty} r_n \zeta(n)$
for some rational sequence $(r_n)_{n \ge 2}$. -/
def HasZetaSeriesRep (x : ℝ) : Prop :=
  ∃ r : ℕ → ℚ, HasSum (fun m : ℕ ↦ (r (m + 2) : ℝ) * (riemannZeta ((m + 2 : ℕ) : ℂ)).re) x

/-- Definitional unfolding of `HasZetaSeriesRep`. -/
theorem hasZetaSeriesRep_def (x : ℝ) :
    HasZetaSeriesRep x =
      ∃ r : ℕ → ℚ, HasSum (fun m : ℕ ↦ (r (m + 2) : ℝ) * (riemannZeta ((m + 2 : ℕ) : ℂ)).re) x := by
  rfl

@[simp, grind =]
theorem hasZetaSeriesRep_iff (x : ℝ) :
    HasZetaSeriesRep x ↔
      ∃ r : ℕ → ℚ, HasSum (fun m : ℕ ↦ (r (m + 2) : ℝ) * (riemannZeta ((m + 2 : ℕ) : ℂ)).re) x :=
  Iff.rfl

/-- A real number $x$ has an odd-$\zeta$-series representation if it admits a rational
$\zeta$-series representation supported strictly on odd arguments $n \ge 3$. -/
def HasOddZetaSeriesRep (x : ℝ) : Prop :=
  ∃ r : ℕ → ℚ, (∀ m : ℕ, Even (m + 2) → r (m + 2) = 0) ∧
    HasSum (fun m : ℕ ↦ (r (m + 2) : ℝ) * (riemannZeta ((m + 2 : ℕ) : ℂ)).re) x

/-- Definitional unfolding of `HasOddZetaSeriesRep`. -/
theorem hasOddZetaSeriesRep_def (x : ℝ) :
    HasOddZetaSeriesRep x =
      (∃ r : ℕ → ℚ, (∀ m : ℕ, Even (m + 2) → r (m + 2) = 0) ∧
        HasSum (fun m : ℕ ↦ (r (m + 2) : ℝ) * (riemannZeta ((m + 2 : ℕ) : ℂ)).re) x) := by
  rfl

@[simp, grind =]
theorem hasOddZetaSeriesRep_iff (x : ℝ) :
    HasOddZetaSeriesRep x ↔
      ∃ r : ℕ → ℚ, (∀ m : ℕ, Even (m + 2) → r (m + 2) = 0) ∧
        HasSum (fun m : ℕ ↦ (r (m + 2) : ℝ) * (riemannZeta ((m + 2 : ℕ) : ℂ)).re) x :=
  Iff.rfl

/-- Every odd-$\zeta$-series representation is in particular a $\zeta$-series representation. -/
theorem HasOddZetaSeriesRep.hasZetaSeriesRep {x : ℝ} (hx : HasOddZetaSeriesRep x) :
    HasZetaSeriesRep x := by
  rcases hx with ⟨r, -, hr⟩
  exact ⟨r, hr⟩

/-- The $n$-th tangent number as a rational Bernoulli expression
$T_n = (-1)^n 2^{2n}(1 - 2^{2n}) B_{2n} / (2n)$ for $n \ge 1$ (and $0$ at $n = 0$). -/
def tangentNumberRat (n : ℕ) : ℚ :=
  if n = 0 then 0
  else (-1 : ℚ) ^ n * (2 : ℚ) ^ (2 * n) * (1 - (2 : ℚ) ^ (2 * n)) * bernoulli (2 * n) /
    (2 * (n : ℚ))

/-- Definitional unfolding of `tangentNumberRat`. -/
theorem tangentNumberRat_def (n : ℕ) :
    tangentNumberRat n =
      if n = 0 then 0
      else (-1 : ℚ) ^ n * (2 : ℚ) ^ (2 * n) * (1 - (2 : ℚ) ^ (2 * n)) * bernoulli (2 * n) /
        (2 * (n : ℚ)) := by
  rfl

@[simp, grind =]
theorem tangentNumberRat_zero : tangentNumberRat 0 = 0 := by
  simp [tangentNumberRat]

/-- Bernoulli formula for `tangentNumberRat n` when $n \ge 1$. -/
theorem tangentNumberRat_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    tangentNumberRat n =
      (-1 : ℚ) ^ n * (2 : ℚ) ^ (2 * n) * (1 - (2 : ℚ) ^ (2 * n)) * bernoulli (2 * n) /
        (2 * (n : ℚ)) := by
  simp [tangentNumberRat, show n ≠ 0 by omega]

/-- The $n$-th integer tangent number $T_n \in \mathbb{Z}$ (proved in `TangentNumbers.lean` to
satisfy `(tangentNumber n : ℚ) = tangentNumberRat n` for every $n \in \mathbb{N}$). -/
def tangentNumber (n : ℕ) : ℤ :=
  (tangentNumberRat n).num

/-- Definitional unfolding of `tangentNumber`. -/
theorem tangentNumber_def (n : ℕ) : tangentNumber n = (tangentNumberRat n).num := by
  rfl

@[simp, grind =]
theorem tangentNumber_zero : tangentNumber 0 = 0 := by
  simp [tangentNumber]

end Papers.arxiv_2601_02921
