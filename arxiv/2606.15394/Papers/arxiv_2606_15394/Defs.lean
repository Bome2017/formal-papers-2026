module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, with an
   appendix by Ken Ono, "Dominant Zeros of Nekrasov--Okounkov Polynomials", arXiv:2606.15394,
   https://arxiv.org/abs/2606.15394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FinCases

/-!
# Core Definitions and Matrix Carriers for Generalized D'Arcais Polynomials

This module defines the algebraic and spectral objects used in the analysis of dominant zeros of
generalized D'Arcais polynomials and Nekrasov--Okounkov polynomials, formalized under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2606_15394.IsNormalizedPosSeq`, `powerSeq`, `dArcaisSeq`, `volterraSeq`:
  normalized positive weight sequences $h = (h(n))_{n \ge 1}$ with $h(1) = 1$ and standard
  power-law specializations $h_s(n) = n^s$.
* `Papers.arxiv_2606_15394.genDArcaisPoly`: generalized D'Arcais polynomials $\mathrm{P}_n^h(z)$
  defined recursively via divisor sums $\sigma(k)$, together with evaluation, degree, and leading
  coefficient formulas.
* `Papers.arxiv_2606_15394.coeffC`, `divisorAltSeriesZ`, `reciprocalDivisorSeriesZ`: the integer
  sequence $(c_m)_{m \ge 0}$ and the mutually inverse formal power series
  $S(t) = \sum_{m \ge 0} \sigma(m + 1)(-t)^m$ and $C(t) = \sum_{m \ge 0} c_m t^m$ in
  $\mathbb{Z}⟦X⟧$.
* `Papers.arxiv_2606_15394.diagWeightMatrix`, `signDiagMatrix`, `lowerDivisorMatrix`,
  `invLowerDivisorMatrix`, `eigenMatrixA`, `conjugatedMatrixB`, `hessenbergM`, `spectralRadiusM`:
  the Toeplitz, diagonal, and Hessenberg matrices $H_n, D_n, L_n, L_n^{-1}, A_n^h, B_n^h, M_n^h$
  and the Perron root $\rho_n^h = \rho(M_n^h)$.

## Source correspondence

* Source: Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono,
  *Dominant Zeros of Nekrasov--Okounkov Polynomials*, `arXiv:2606.15394`
  (`HN_Frobenius_13062026.tex`, Sections 2–4, `\eqref{cm}`, `\eqref{det:formula}`, `\eqref{Mn}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15394

open Polynomial Matrix
open scoped ArithmeticFunction PowerSeries

/-! ### Normalized positive weight sequences -/

/-- A sequence $h : \mathbb{N} \to \mathbb{R}$ is a normalized positive sequence on
$\{n \in \mathbb{N} : n \ge 1\}$ if $h(1) = 1$ and $h(n) > 0$ for every $n \ge 1$. -/
def IsNormalizedPosSeq (h : ℕ → ℝ) : Prop :=
  h 1 = 1 ∧ ∀ n ≥ 1, 0 < h n

theorem isNormalizedPosSeq_def :
    IsNormalizedPosSeq = fun h : ℕ → ℝ ↦ h 1 = 1 ∧ ∀ n ≥ 1, 0 < h n := by
  rfl

@[simp]
theorem isNormalizedPosSeq_iff (h : ℕ → ℝ) :
    IsNormalizedPosSeq h ↔ h 1 = 1 ∧ ∀ n ≥ 1, 0 < h n := by
  rfl

theorem IsNormalizedPosSeq.one {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) : h 1 = 1 := by
  exact hh.1

theorem IsNormalizedPosSeq.pos {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 1 ≤ n) :
    0 < h n := by
  exact hh.2 n hn

theorem IsNormalizedPosSeq.nonneg {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ h n := by
  exact (hh.pos hn).le

theorem IsNormalizedPosSeq.ne_zero {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 1 ≤ n) :
    h n ≠ 0 := by
  exact (hh.pos hn).ne'

/-- For a normalized positive sequence $h$, the finite product $\prod_{k=1}^n h(k)$ is strictly
positive for every $n \in \mathbb{N}$. -/
theorem IsNormalizedPosSeq.prod_Icc_pos {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ) :
    0 < ∏ k ∈ Finset.Icc 1 n, h k := by
  exact Finset.prod_pos fun _ hk ↦ hh.pos (Finset.mem_Icc.mp hk).1

theorem IsNormalizedPosSeq.prod_Icc_ne_zero {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, h k ≠ 0 := by
  exact (hh.prod_Icc_pos n).ne'

/-- The power weight sequence $h_s(n) = n^s$ for $s \in \mathbb{R}$. -/
noncomputable def powerSeq (s : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ s

theorem powerSeq_def (s : ℝ) : powerSeq s = fun n : ℕ ↦ (n : ℝ) ^ s := by
  rfl

@[simp]
theorem powerSeq_apply (s : ℝ) (n : ℕ) : powerSeq s n = (n : ℝ) ^ s := by
  rfl

/-- Every real power sequence $h_s(n) = n^s$ is a normalized positive sequence. -/
theorem isNormalizedPosSeq_powerSeq (s : ℝ) : IsNormalizedPosSeq (powerSeq s) := by
  refine ⟨by simp, fun n hn ↦ ?_⟩
  rw [powerSeq_apply]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)) s

/-- The standard D'Arcais weight sequence $h_1(n) = n$. -/
def dArcaisSeq (n : ℕ) : ℝ :=
  (n : ℝ)

theorem dArcaisSeq_def : dArcaisSeq = fun n : ℕ ↦ (n : ℝ) := by
  rfl

@[simp]
theorem dArcaisSeq_apply (n : ℕ) : dArcaisSeq n = (n : ℝ) := by
  rfl

/-- The D'Arcais weight sequence agrees with the power sequence $h_s$ at $s = 1$. -/
theorem dArcaisSeq_eq_powerSeq_one : dArcaisSeq = powerSeq 1 := by
  funext n
  exact (Real.rpow_one (n : ℝ)).symm

/-- The D'Arcais weight sequence $h_1(n) = n$ is a normalized positive sequence. -/
theorem isNormalizedPosSeq_dArcaisSeq : IsNormalizedPosSeq dArcaisSeq := by
  rw [dArcaisSeq_eq_powerSeq_one]
  exact isNormalizedPosSeq_powerSeq 1

/-- The Volterra-type constant weight sequence $h_0(n) = 1$. -/
def volterraSeq : ℕ → ℝ :=
  fun _ ↦ 1

theorem volterraSeq_def : volterraSeq = fun _ ↦ 1 := by
  rfl

@[simp]
theorem volterraSeq_apply (n : ℕ) : volterraSeq n = 1 := by
  rfl

/-- The Volterra weight sequence agrees with the power sequence $h_s$ at $s = 0$. -/
theorem volterraSeq_eq_powerSeq_zero : volterraSeq = powerSeq 0 := by
  funext n
  exact (Real.rpow_zero (n : ℝ)).symm

/-- The Volterra weight sequence $h_0(n) = 1$ is a normalized positive sequence. -/
theorem isNormalizedPosSeq_volterraSeq : IsNormalizedPosSeq volterraSeq := by
  exact ⟨rfl, fun _ _ ↦ zero_lt_one⟩

/-! ### Generalized D'Arcais polynomials -/

/-- The generalized D'Arcais polynomial $\mathrm{P}_n^h(z) \in \mathbb{R}[X]$ associated to a
sequence $h : \mathbb{N} \to \mathbb{R}$, defined by $\mathrm{P}_0^h(z) = 1$ and
$\mathrm{P}_n^h(z) = \frac{z}{h(n)} \sum_{k=1}^n \sigma(k)\,\mathrm{P}_{n-k}^h(z)$
for $n \ge 1$. -/
noncomputable def genDArcaisPoly (h : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
      Polynomial.C (h (n + 1))⁻¹ * Polynomial.X *
        ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
          Polynomial.C (ArithmeticFunction.sigma 1 k.1 : ℝ) * genDArcaisPoly h (n + 1 - k.1)
  termination_by n => n
  decreasing_by
    have hk := (Finset.mem_Icc.mp k.2).1
    omega

@[simp]
theorem genDArcaisPoly_zero (h : ℕ → ℝ) : genDArcaisPoly h 0 = 1 := by
  rw [genDArcaisPoly]

/-- Recursive step for $\mathrm{P}_{n+1}^h(z)$. -/
theorem genDArcaisPoly_succ (h : ℕ → ℝ) (n : ℕ) :
    genDArcaisPoly h (n + 1) =
      Polynomial.C (h (n + 1))⁻¹ * Polynomial.X *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          Polynomial.C (ArithmeticFunction.sigma 1 k : ℝ) * genDArcaisPoly h (n + 1 - k) := by
  conv_lhs => rw [genDArcaisPoly]
  exact congrArg _ (Finset.sum_attach (Finset.Icc 1 (n + 1)) fun k ↦
    Polynomial.C (ArithmeticFunction.sigma 1 k : ℝ) * genDArcaisPoly h (n + 1 - k))

/-- Recursive formula for $\mathrm{P}_n^h(z)$ for every $n \ge 1$. -/
theorem genDArcaisPoly_of_pos (h : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    genDArcaisPoly h n =
      Polynomial.C (h n)⁻¹ * Polynomial.X *
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C (ArithmeticFunction.sigma 1 k : ℝ) * genDArcaisPoly h (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact genDArcaisPoly_succ h m

/-- For a normalized positive sequence $h$, the first generalized D'Arcais polynomial is
$\mathrm{P}_1^h(z) = z$. -/
theorem genDArcaisPoly_one {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) :
    genDArcaisPoly h 1 = Polynomial.X := by
  have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  rw [genDArcaisPoly_succ, hh.one, Finset.Icc_self, Finset.sum_singleton, hsig1]
  simp

/-- For a normalized positive sequence $h$, the second generalized D'Arcais polynomial is
$\mathrm{P}_2^h(z) = h(2)^{-1} z (z + 3)$. -/
theorem genDArcaisPoly_two {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) :
    genDArcaisPoly h 2 = Polynomial.C (h 2)⁻¹ * Polynomial.X * (Polynomial.X + 3) := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have hsig2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [genDArcaisPoly_of_pos h (by decide : 1 ≤ 2), hIcc,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp [hsig1, hsig2, genDArcaisPoly_one hh, map_ofNat]

@[simp]
theorem eval_zero_genDArcaisPoly (h : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (genDArcaisPoly h n).eval 0 = 0 := by
  rw [genDArcaisPoly_of_pos h hn]
  simp

/-- Evaluation of $\mathrm{P}_n^h$ in any $\mathbb{R}$-algebra satisfies the defining recurrence
for $n \ge 1$. -/
theorem aeval_genDArcaisPoly_of_pos {A : Type*} [CommRing A] [Algebra ℝ A] (h : ℕ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (z : A) :
    Polynomial.aeval z (genDArcaisPoly h n) =
      algebraMap ℝ A (h n)⁻¹ * z *
        ∑ k ∈ Finset.Icc 1 n,
          algebraMap ℝ A (ArithmeticFunction.sigma 1 k : ℝ) *
            Polynomial.aeval z (genDArcaisPoly h (n - k)) := by
  rw [genDArcaisPoly_of_pos h hn]
  simp [map_sum]

/-- Real evaluation of $\mathrm{P}_n^h$ satisfies the defining recurrence for $n \ge 1$. -/
theorem eval_genDArcaisPoly_of_pos (h : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    (genDArcaisPoly h n).eval z =
      (h n)⁻¹ * z *
        ∑ k ∈ Finset.Icc 1 n,
          (ArithmeticFunction.sigma 1 k : ℝ) * (genDArcaisPoly h (n - k)).eval z := by
  simpa [Polynomial.aeval_def] using aeval_genDArcaisPoly_of_pos h hn z

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp

private lemma coeff_genDArcaisPoly_eq_zero_of_lt (h : ℕ → ℝ) :
    ∀ n m : ℕ, n < m → (genDArcaisPoly h n).coeff m = 0
  | 0, m, hm => by
      rw [genDArcaisPoly_zero, Polynomial.coeff_one]
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hm.ne'
  | n + 1, 0, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, m + 1, hm => by
      have hnm : n < m := Nat.lt_of_succ_lt_succ hm
      rw [genDArcaisPoly_succ, mul_assoc, Polynomial.coeff_C_mul, mul_comm Polynomial.X,
        Polynomial.coeff_mul_X, poly_finset_sum_coeff]
      have hsum : ∑ k ∈ Finset.Icc 1 (n + 1),
          (Polynomial.C (ArithmeticFunction.sigma 1 k : ℝ) *
            genDArcaisPoly h (n + 1 - k)).coeff m = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [Polynomial.coeff_C_mul,
          coeff_genDArcaisPoly_eq_zero_of_lt h (n + 1 - k) m (by omega), mul_zero]
      rw [hsum, mul_zero]

private lemma coeff_genDArcaisPoly_self (h : ℕ → ℝ) :
    ∀ n : ℕ, (genDArcaisPoly h n).coeff n = (∏ k ∈ Finset.Icc 1 n, h k)⁻¹
  | 0 => by simp
  | n + 1 => by
      have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
      rw [genDArcaisPoly_succ, mul_assoc, Polynomial.coeff_C_mul,
        mul_comm Polynomial.X, Polynomial.coeff_mul_X, poly_finset_sum_coeff]
      have hsum : ∑ k ∈ Finset.Icc 1 (n + 1),
          (Polynomial.C (ArithmeticFunction.sigma 1 k : ℝ) *
            genDArcaisPoly h (n + 1 - k)).coeff n = (genDArcaisPoly h n).coeff n := by
        rw [Finset.sum_eq_single 1]
        · simp [hsig1]
        · intro k hk hk1
          rcases Finset.mem_Icc.mp hk with ⟨hkle, hkne⟩
          rw [Polynomial.coeff_C_mul,
            coeff_genDArcaisPoly_eq_zero_of_lt h (n + 1 - k) n (by omega), mul_zero]
        · intro h1
          exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 n⟩) h1
      rw [hsum, coeff_genDArcaisPoly_self h n]
      have hIcc : Finset.Icc 1 (n + 1) = Insert.insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert (by simp), mul_inv]

/-- For a normalized positive sequence $h$, $\mathrm{P}_n^h(z)$ has exact degree $n$. -/
theorem natDegree_genDArcaisPoly {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ) :
    (genDArcaisPoly h n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact coeff_genDArcaisPoly_eq_zero_of_lt h n
  · rw [coeff_genDArcaisPoly_self]
    exact inv_ne_zero (hh.prod_Icc_ne_zero n)

/-- For a normalized positive sequence $h$, the leading coefficient of $\mathrm{P}_n^h(z)$ is
$\left(\prod_{k=1}^n h(k)\right)^{-1}$. -/
theorem leadingCoeff_genDArcaisPoly {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ) :
    (genDArcaisPoly h n).leadingCoeff = (∏ k ∈ Finset.Icc 1 n, h k)⁻¹ := by
  rw [Polynomial.leadingCoeff, natDegree_genDArcaisPoly hh n, coeff_genDArcaisPoly_self]

/-- For a normalized positive sequence $h$, $\mathrm{P}_n^h(z)$ is nonzero for every $n$. -/
theorem genDArcaisPoly_ne_zero {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ) :
    genDArcaisPoly h n ≠ 0 := by
  rw [← Polynomial.leadingCoeff_ne_zero, leadingCoeff_genDArcaisPoly hh n]
  exact inv_ne_zero (hh.prod_Icc_ne_zero n)

/-! ### Reciprocal divisor-sum coefficients and formal power series -/

/-- The integer sequence $(c_m)_{m \ge 0}$ defined by $c_0 = 1$ and
$c_n = \sum_{k=0}^{n-1} (-1)^{n-k+1} \sigma(n-k+1) c_k$ for $n \ge 1$. -/
def coeffC : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
      ∑ k ∈ (Finset.range (n + 1)).attach,
        (-1 : ℤ) ^ ((n + 1) - k.1 + 1) *
          (ArithmeticFunction.sigma 1 ((n + 1) - k.1 + 1) : ℤ) * coeffC k.1
  termination_by n => n
  decreasing_by exact Finset.mem_range.mp k.2

@[simp]
theorem coeffC_zero : coeffC 0 = 1 := by
  rw [coeffC]

/-- Recursive step for $c_{n+1}$. -/
theorem coeffC_succ (n : ℕ) :
    coeffC (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ ((n + 1) - k + 1) *
          (ArithmeticFunction.sigma 1 ((n + 1) - k + 1) : ℤ) * coeffC k := by
  conv_lhs => rw [coeffC]
  exact Finset.sum_attach (Finset.range (n + 1)) fun k ↦
    (-1 : ℤ) ^ ((n + 1) - k + 1) *
      (ArithmeticFunction.sigma 1 ((n + 1) - k + 1) : ℤ) * coeffC k

/-- Recursive formula for $c_n$ for every $n \ge 1$. -/
theorem coeffC_of_pos {n : ℕ} (hn : 1 ≤ n) :
    coeffC n =
      ∑ k ∈ Finset.range n,
        (-1 : ℤ) ^ (n - k + 1) * (ArithmeticFunction.sigma 1 (n - k + 1) : ℤ) * coeffC k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact coeffC_succ m

@[simp]
theorem coeffC_one : coeffC 1 = 3 := by
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [coeffC_succ, Finset.sum_range_one]
  simp [h2]

@[simp]
theorem coeffC_two : coeffC 2 = 5 := by
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have h3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  rw [coeffC_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [h2, h3]

@[simp]
theorem coeffC_three : coeffC 3 = 10 := by
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have h3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  have h4 : ArithmeticFunction.sigma 1 4 = 7 := by decide
  rw [coeffC_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [h2, h3, h4]

/-- The alternating divisor-sum formal power series
$S(t) = \sum_{m=0}^{\infty} \sigma(m + 1)(-t)^m \in \mathbb{Z}⟦X⟧$. -/
noncomputable def divisorAltSeriesZ : ℤ⟦X⟧ :=
  PowerSeries.mk fun m ↦ (-1 : ℤ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℤ)

theorem divisorAltSeriesZ_def :
    divisorAltSeriesZ =
      PowerSeries.mk fun m ↦ (-1 : ℤ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℤ) := by
  rfl

@[simp]
theorem coeff_divisorAltSeriesZ (m : ℕ) :
    PowerSeries.coeff m divisorAltSeriesZ =
      (-1 : ℤ) ^ m * (ArithmeticFunction.sigma 1 (m + 1) : ℤ) := by
  exact PowerSeries.coeff_mk m _

@[simp]
theorem constantCoeff_divisorAltSeriesZ : PowerSeries.constantCoeff divisorAltSeriesZ = 1 := by
  have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_divisorAltSeriesZ]
  simp [hsig1]

/-- The formal power series $C(t) = \sum_{m=0}^{\infty} c_m t^m \in \mathbb{Z}⟦X⟧$ reciprocal to
$S(t)$. -/
noncomputable def reciprocalDivisorSeriesZ : ℤ⟦X⟧ :=
  PowerSeries.mk coeffC

theorem reciprocalDivisorSeriesZ_def : reciprocalDivisorSeriesZ = PowerSeries.mk coeffC := by
  rfl

@[simp]
theorem coeff_reciprocalDivisorSeriesZ (m : ℕ) :
    PowerSeries.coeff m reciprocalDivisorSeriesZ = coeffC m := by
  exact PowerSeries.coeff_mk m _

@[simp]
theorem constantCoeff_reciprocalDivisorSeriesZ :
    PowerSeries.constantCoeff reciprocalDivisorSeriesZ = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_reciprocalDivisorSeriesZ,
    coeffC_zero]

/-- Convolution orthogonality between the alternating divisor sums and $(c_m)_{m \ge 0}$:
for every $k \ge 1$, $\sum_{m=0}^k (-1)^{k-m} \sigma(k - m + 1) c_m = 0$. -/
theorem sum_sigma_alt_mul_coeffC {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k - m) * (ArithmeticFunction.sigma 1 (k - m + 1) : ℤ) * coeffC m = 0 := by
  have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, zero_add, hsig1, Nat.cast_one, one_mul,
    one_mul, coeffC_of_pos hk, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [pow_succ (-1 : ℤ) (k - m)]
  ring

/-- The formal power series $C(t)$ is a left inverse to $S(t)$ in $\mathbb{Z}⟦X⟧$. -/
theorem reciprocalDivisorSeriesZ_mul_divisorAltSeriesZ :
    reciprocalDivisorSeriesZ * divisorAltSeriesZ = 1 := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
    PowerSeries.coeff i reciprocalDivisorSeriesZ * PowerSeries.coeff j divisorAltSeriesZ]
  rcases eq_or_ne k 0 with rfl | hk
  · have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
    simp [hsig1]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk]
    have hcongr : ∑ m ∈ Finset.range (k + 1),
        PowerSeries.coeff m reciprocalDivisorSeriesZ *
          PowerSeries.coeff (k - m) divisorAltSeriesZ =
        ∑ m ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - m) * (ArithmeticFunction.sigma 1 (k - m + 1) : ℤ) * coeffC m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [coeff_reciprocalDivisorSeriesZ, coeff_divisorAltSeriesZ, mul_comm]
    rw [hcongr, sum_sigma_alt_mul_coeffC hk1]

/-- The formal power series $C(t)$ is a right inverse to $S(t)$ in $\mathbb{Z}⟦X⟧$. -/
theorem divisorAltSeriesZ_mul_reciprocalDivisorSeriesZ :
    divisorAltSeriesZ * reciprocalDivisorSeriesZ = 1 := by
  rw [mul_comm, reciprocalDivisorSeriesZ_mul_divisorAltSeriesZ]

/-! ### Diagonal, Toeplitz, and Hessenberg matrices -/

/-- The diagonal weight matrix $H_n = \mathrm{diag}(h(1), h(2), \ldots, h(n))$. -/
def diagWeightMatrix (h : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ h (i.1 + 1)

theorem diagWeightMatrix_def (h : ℕ → ℝ) (n : ℕ) :
    diagWeightMatrix h n = Matrix.diagonal fun i : Fin n ↦ h (i.1 + 1) := by
  rfl

@[simp]
theorem diagWeightMatrix_apply (h : ℕ → ℝ) {n : ℕ} (i j : Fin n) :
    diagWeightMatrix h n i j = if i = j then h (i.1 + 1) else 0 := by
  rw [diagWeightMatrix_def, Matrix.diagonal_apply]

theorem diagWeightMatrix_apply_same (h : ℕ → ℝ) {n : ℕ} (i : Fin n) :
    diagWeightMatrix h n i i = h (i.1 + 1) := by
  simp

theorem diagWeightMatrix_apply_of_ne (h : ℕ → ℝ) {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    diagWeightMatrix h n i j = 0 := by
  simp [hij]

/-- The determinant of $H_n$ equals $\prod_{k=1}^n h(k)$. -/
theorem det_diagWeightMatrix (h : ℕ → ℝ) (n : ℕ) :
    (diagWeightMatrix h n).det = ∏ k ∈ Finset.Icc 1 n, h k := by
  rw [diagWeightMatrix_def, Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun m ↦ h (m + 1)) n]
  refine Finset.prod_nbij (fun m ↦ m + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm
    rw [Finset.mem_Icc]
    have hmr : m < n := Finset.mem_range.mp hm
    omega
  · intro a _ b _ hab
    dsimp at hab
    omega
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩

/-- For a normalized positive sequence $h$, $H_n$ has invertible determinant. -/
theorem isUnit_det_diagWeightMatrix {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ) :
    IsUnit (diagWeightMatrix h n).det := by
  rw [det_diagWeightMatrix]
  exact Ne.isUnit (hh.prod_Icc_ne_zero n)

/-- For a normalized positive sequence $h$, the inverse of $H_n$ is the diagonal matrix with
entries $h(1)^{-1}, \ldots, h(n)^{-1}$. -/
theorem inv_diagWeightMatrix {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) (n : ℕ) :
    (diagWeightMatrix h n)⁻¹ = Matrix.diagonal fun i : Fin n ↦ (h (i.1 + 1))⁻¹ := by
  have hmul : diagWeightMatrix h n * Matrix.diagonal (fun i : Fin n ↦ (h (i.1 + 1))⁻¹) = 1 := by
    rw [diagWeightMatrix_def, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : Fin n ↦ h (i.1 + 1) * (h (i.1 + 1))⁻¹) = fun _ ↦ 1 := by
      funext i
      exact mul_inv_cancel₀ (hh.ne_zero (Nat.le_add_left 1 i.1))
    rw [hdiag, Matrix.diagonal_one]
  exact Matrix.inv_eq_right_inv hmul

/-- The alternating sign diagonal matrix $D_n = \mathrm{diag}(1, -1, \ldots, (-1)^{n-1})$. -/
def signDiagMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ (-1 : ℝ) ^ i.1

theorem signDiagMatrix_def (n : ℕ) :
    signDiagMatrix n = Matrix.diagonal fun i : Fin n ↦ (-1 : ℝ) ^ i.1 := by
  rfl

@[simp]
theorem signDiagMatrix_apply {n : ℕ} (i j : Fin n) :
    signDiagMatrix n i j = if i = j then (-1 : ℝ) ^ i.1 else 0 := by
  rw [signDiagMatrix_def, Matrix.diagonal_apply]

theorem signDiagMatrix_apply_same {n : ℕ} (i : Fin n) :
    signDiagMatrix n i i = (-1 : ℝ) ^ i.1 := by
  simp

/-- The sign diagonal matrix $D_n$ is involutory: $D_n^2 = I_n$. -/
@[simp]
theorem signDiagMatrix_mul_self (n : ℕ) : signDiagMatrix n * signDiagMatrix n = 1 := by
  rw [signDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i : Fin n ↦ (-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ i.1) = fun _ ↦ 1 := by
    funext i
    rw [← mul_pow]
    simp
  rw [hdiag, Matrix.diagonal_one]

/-- The lower-triangular Toeplitz divisor-sum matrix $L_n$ with entries
$(L_n)_{ij} = \sigma(i - j + 1)$ for $i \ge j$ and $0$ for $i < j$. -/
def lowerDivisorMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if j.1 ≤ i.1 then (ArithmeticFunction.sigma 1 (i.1 - j.1 + 1) : ℝ) else 0

theorem lowerDivisorMatrix_def (n : ℕ) :
    lowerDivisorMatrix n =
      Matrix.of fun i j : Fin n ↦
        if j.1 ≤ i.1 then (ArithmeticFunction.sigma 1 (i.1 - j.1 + 1) : ℝ) else 0 := by
  rfl

@[simp]
theorem lowerDivisorMatrix_apply {n : ℕ} (i j : Fin n) :
    lowerDivisorMatrix n i j =
      if j.1 ≤ i.1 then (ArithmeticFunction.sigma 1 (i.1 - j.1 + 1) : ℝ) else 0 := by
  rfl

theorem lowerDivisorMatrix_apply_same {n : ℕ} (i : Fin n) :
    lowerDivisorMatrix n i i = 1 := by
  have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  simp [hsig1]

/-- The explicit lower-triangular Toeplitz matrix for $L_n^{-1}$, with entries
$(-1)^{i - j} c_{i - j}$ for $i \ge j$ and $0$ for $i < j$. -/
def invLowerDivisorMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if j.1 ≤ i.1 then (-1 : ℝ) ^ (i.1 - j.1) * (coeffC (i.1 - j.1) : ℝ) else 0

theorem invLowerDivisorMatrix_def (n : ℕ) :
    invLowerDivisorMatrix n =
      Matrix.of fun i j : Fin n ↦
        if j.1 ≤ i.1 then (-1 : ℝ) ^ (i.1 - j.1) * (coeffC (i.1 - j.1) : ℝ) else 0 := by
  rfl

@[simp]
theorem invLowerDivisorMatrix_apply {n : ℕ} (i j : Fin n) :
    invLowerDivisorMatrix n i j =
      if j.1 ≤ i.1 then (-1 : ℝ) ^ (i.1 - j.1) * (coeffC (i.1 - j.1) : ℝ) else 0 := by
  rfl

theorem invLowerDivisorMatrix_apply_same {n : ℕ} (i : Fin n) :
    invLowerDivisorMatrix n i i = 1 := by
  simp

/-- The $n \times n$ eigenvalue-realizing matrix $A_n^h = L_n^{-1} H_n U_n$. -/
def eigenMatrixA (h : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  invLowerDivisorMatrix n * diagWeightMatrix h n *
    (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)

theorem eigenMatrixA_def (h : ℕ → ℝ) (n : ℕ) :
    eigenMatrixA h n =
      invLowerDivisorMatrix n * diagWeightMatrix h n *
        (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

@[simp]
theorem eigenMatrixA_apply (h : ℕ → ℝ) {n : ℕ} (i j : Fin n) :
    eigenMatrixA h n i j =
      if j.1 = 0 then 0
      else if j.1 ≤ i.1 + 1 then
        (-1 : ℝ) ^ (i.1 + 1 - j.1) * (coeffC (i.1 + 1 - j.1) : ℝ) * h j.1
      else 0 := by
  rw [eigenMatrixA_def, Matrix.mul_apply]
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · simp only [hj0, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [TauCeti.superdiagonalShift_apply, hj0]
    simp
  · simp only [hjpos.ne', ↓reduceIte]
    let k₀ : Fin n := ⟨j.1 - 1, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : (j : ℕ) = k₀.1 + 1 := by
        dsimp [k₀]
        omega
      rw [TauCeti.superdiagonalShift_apply, ite_eq_left_iff.mpr fun hne ↦ absurd hk₀ hne, mul_one,
        Matrix.mul_apply, Finset.sum_eq_single k₀]
      · simp only [invLowerDivisorMatrix_apply, diagWeightMatrix_apply, ↓reduceIte, k₀]
        by_cases hij : j.1 ≤ i.1 + 1
        · have hk₀i : j.1 - 1 ≤ i.1 := by omega
          have hsub : i.1 - (j.1 - 1) = i.1 + 1 - j.1 := by omega
          have hsub1 : j.1 - 1 + 1 = j.1 := by omega
          simp only [hk₀i, hij, ↓reduceIte, hsub, hsub1]
        · have hk₀i : ¬ j.1 - 1 ≤ i.1 := by omega
          simp only [hk₀i, hij, ↓reduceIte, zero_mul]
      · intro m _ hmk₀
        rw [diagWeightMatrix_apply]
        simp only [hmk₀, ↓reduceIte, mul_zero]
      · intro hk₀u
        exact absurd (Finset.mem_univ k₀) hk₀u
    · intro k _ hkk₀
      have hjk : (j : ℕ) ≠ k.1 + 1 := by
        intro hjk
        apply hkk₀
        ext
        dsimp [k₀]
        omega
      rw [TauCeti.superdiagonalShift_apply]
      simp only [hjk, ↓reduceIte, mul_zero]
    · intro hk₀u
      exact absurd (Finset.mem_univ k₀) hk₀u

/-- The sign-conjugated matrix $B_n^h = -D_n A_n^h D_n$. -/
def conjugatedMatrixB (h : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  -(signDiagMatrix n * eigenMatrixA h n * signDiagMatrix n)

theorem conjugatedMatrixB_def (h : ℕ → ℝ) (n : ℕ) :
    conjugatedMatrixB h n = -(signDiagMatrix n * eigenMatrixA h n * signDiagMatrix n) := by
  rfl

@[simp]
theorem conjugatedMatrixB_apply (h : ℕ → ℝ) {n : ℕ} (i j : Fin n) :
    conjugatedMatrixB h n i j =
      if j.1 = 0 then 0
      else if j.1 ≤ i.1 + 1 then (coeffC (i.1 + 1 - j.1) : ℝ) * h j.1 else 0 := by
  rw [conjugatedMatrixB_def, Matrix.neg_apply, signDiagMatrix_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul, eigenMatrixA_apply]
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · simp [hj0]
  · simp only [hjpos.ne', ↓reduceIte]
    by_cases hij : j.1 ≤ i.1 + 1
    · simp only [hij, ↓reduceIte]
      have hexp : (-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ (i.1 + 1 - j.1) * (-1 : ℝ) ^ j.1 = -1 := by
        rw [← pow_add, ← pow_add]
        have hsum : i.1 + (i.1 + 1 - j.1) + j.1 = 2 * i.1 + 1 := by omega
        rw [hsum, pow_add, pow_mul]
        norm_num
      calc
        -((-1 : ℝ) ^ i.1 * ((-1 : ℝ) ^ (i.1 + 1 - j.1) * (coeffC (i.1 + 1 - j.1) : ℝ) * h j.1) *
            (-1 : ℝ) ^ j.1) =
            -((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ (i.1 + 1 - j.1) * (-1 : ℝ) ^ j.1) *
              ((coeffC (i.1 + 1 - j.1) : ℝ) * h j.1) := by ring
        _ = (coeffC (i.1 + 1 - j.1) : ℝ) * h j.1 := by rw [hexp]; ring
    · simp [hij]

/-- The $(n - 1) \times (n - 1)$ upper-Hessenberg matrix $M_n^h$ with entries
$(M_n^h)_{ij} = c_{i - j + 1} h(j)$ for $j \le i + 1$ and $0$ for $j > i + 1$. -/
def hessenbergM (h : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j : Fin (n - 1) ↦
    if j.1 ≤ i.1 + 1 then (coeffC (i.1 + 1 - j.1) : ℝ) * h (j.1 + 1) else 0

theorem hessenbergM_def (h : ℕ → ℝ) (n : ℕ) :
    hessenbergM h n =
      Matrix.of fun i j : Fin (n - 1) ↦
        if j.1 ≤ i.1 + 1 then (coeffC (i.1 + 1 - j.1) : ℝ) * h (j.1 + 1) else 0 := by
  rfl

@[simp]
theorem hessenbergM_apply (h : ℕ → ℝ) {n : ℕ} (i j : Fin (n - 1)) :
    hessenbergM h n i j =
      if j.1 ≤ i.1 + 1 then (coeffC (i.1 + 1 - j.1) : ℝ) * h (j.1 + 1) else 0 := by
  rfl

/-- The first column of $B_{d+1}^h$ vanishes identically. -/
theorem conjugatedMatrixB_col_zero (h : ℕ → ℝ) (d : ℕ) (i : Fin (d + 1)) :
    conjugatedMatrixB h (d + 1) i 0 = 0 := by
  simp

/-- The first row of $B_{d+1}^h$ has entry $h(1)$ at column $1$ and $0$ elsewhere. -/
theorem conjugatedMatrixB_row_zero (h : ℕ → ℝ) (d : ℕ) (j : Fin (d + 1)) :
    conjugatedMatrixB h (d + 1) 0 j = if j.1 = 1 then h 1 else 0 := by
  rw [conjugatedMatrixB_apply, Fin.val_zero]
  rcases eq_or_ne j.1 1 with hj1 | hj1
  · simp [hj1]
  · by_cases hj0 : j.1 = 0
    · simp [hj0]
    · have hjgt : ¬ j.1 ≤ 0 + 1 := by omega
      simp [hj0, hj1, hjgt]

/-- Removing the first row and first column of $B_{d+1}^h$ yields $M_{d+1}^h$. -/
theorem conjugatedMatrixB_succ_succ (h : ℕ → ℝ) {d : ℕ} (i j : Fin d) :
    conjugatedMatrixB h (d + 1) i.succ j.succ = hessenbergM h (d + 1) i j := by
  simp [Fin.val_succ]

/-- Explicit $3 \times 3$ form of $M_4^h$ for any normalized positive sequence $h$. -/
theorem hessenbergM_four_entries {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) :
    hessenbergM h 4 =
      Matrix.of
        ![![(coeffC 1 : ℝ), h 2, 0],
          ![(coeffC 2 : ℝ), (coeffC 1 : ℝ) * h 2, h 3],
          ![(coeffC 3 : ℝ), (coeffC 2 : ℝ) * h 2, (coeffC 1 : ℝ) * h 3]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hh.one]

/-- The spectral radius (Perron root) $\rho_n^h = \rho(M_n^h)$ of the Hessenberg matrix
$M_n^h$. -/
noncomputable def spectralRadiusM (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  (hessenbergM h n).perronRoot

theorem spectralRadiusM_def (h : ℕ → ℝ) (n : ℕ) :
    spectralRadiusM h n = (hessenbergM h n).perronRoot := by
  rfl

theorem spectralRadiusM_nonneg (h : ℕ → ℝ) (n : ℕ) : 0 ≤ spectralRadiusM h n := by
  exact Matrix.perronRoot_nonneg (hessenbergM h n)

end Papers.arxiv_2606_15394

end
