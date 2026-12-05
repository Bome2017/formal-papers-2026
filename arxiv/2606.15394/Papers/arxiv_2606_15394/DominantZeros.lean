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

public import Papers.arxiv_2606_15394.PerronFrobenius
public import PaperLib.Combinatorics.Young.HookPolynomial
public import PaperLib.RingTheory.PowerSeries.BinomialEuler
public import PaperLib.NumberTheory.ModularForms.EtaPartition

import PaperLib.Combinatorics.Young.NekrasovOkounkovFormula
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.Tactic.Ring

/-!
# Dominant Zeros, Euler Products, Volterra--Eisenstein $E_2$, and Spectral Gap

This module formalizes the main dominant-zero theorems and applications of Heim, Neuhauser, and
Ono (Sections 2, 7, and 9.2):

1. **Theorem 2.1 (`th:Darcais`)**: For every normalized positive sequence $h$ and every $n \ge 2$,
   $\mathrm{P}_n^h(z)$ has a unique zero of maximal modulus, namely $-\rho_n^h$, which is real,
   negative, and algebraically simple (proved under standard Lean axioms).
2. **D'Arcais Euler product and Volterra--Eisenstein $E_2$ identity**: The formal generating
   series $\sum_{n=0}^\infty \mathrm{P}_n^{h_1}(z) q^n = \prod_{m=1}^\infty (1 - q^m)^{-z}$ and
   the formal and analytic Volterra--Eisenstein identities
   $\sum_{n=0}^\infty \mathrm{P}_n^{h_0}(24) q^n = E_2(\tau)^{-1}$ for
   $\mathrm{Im} \tau \ge 1$ (proved under standard Lean axioms).
3. **Shift identity and Corollary 2.2 (`NO`)**: Using the Nekrasov--Okounkov hook-length
   formula `Nat.Partition.nekrasov_okounkov_hookLength_formula`, establishes
   $\mathrm{NO}_n(z) = \mathrm{P}_n^{h_1}(z + 1)$ and proves that for every $n \ge 1$,
   $\mathrm{NO}_n(z)$ has the unique, simple, real, negative dominant zero $-(\rho_n^{h_1} + 1)$.
4. **Relative spectral gap (Section 9.2)**: Defines the subdominant spectral modulus $\mu_n^h$ and
   relative spectral gap $\Delta_n^h = 1 - \mu_n^h / \rho_n^h$, proving $\Delta_n^h > 0$ for all
   $n \ge 2$ and $\Delta_2^h = 1$ (proved under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2606_15394.IsUniqueSimpleNegDominantZero`,
  `Papers.arxiv_2606_15394.genDArcaisPoly_dominantZero`,
  `Papers.arxiv_2606_15394.genDArcaisPoly_dominantZero_unique`: Theorem 2.1 (`th:Darcais`).
* `Papers.arxiv_2606_15394.dArcais_eulerProdBinomial`,
  `Papers.arxiv_2606_15394.eval_genDArcaisPoly_dArcaisSeq_eq_coeff_eulerProdBinomial`,
  `Papers.arxiv_2606_15394.powerSeries_eval_dArcais_eq_eulerProdBinomial`: D'Arcais Euler
  product identity.
* `Papers.arxiv_2606_15394.volterra_poly_series_mul_qExpansion_E2`,
  `Papers.arxiv_2606_15394.volterra_poly_eval_24_nonneg_and_le`,
  `Papers.arxiv_2606_15394.hasSum_volterra_poly_mul_E2`: formal and analytic Volterra--Eisenstein
  $E_2$ identities.
* `Papers.arxiv_2606_15394.eval_nekrasovOkounkovPoly_eq_eval_genDArcaisPoly`,
  `Papers.arxiv_2606_15394.nekrasovOkounkovPoly_eq_comp_genDArcaisPoly`,
  `Papers.arxiv_2606_15394.nekrasovOkounkovPoly_dominantZero`,
  `Papers.arxiv_2606_15394.nekrasovOkounkovPoly_dominantZero_unique`: Corollary 2.2 (`NO`).
* `Papers.arxiv_2606_15394.subdominantSpectralModulus`, `Papers.arxiv_2606_15394.spectralGap`,
  `Papers.arxiv_2606_15394.subdominantSpectralModulus_lt_spectralRadiusM`,
  `Papers.arxiv_2606_15394.spectralGap_pos`, `Papers.arxiv_2606_15394.spectralGap_two`:
  Section 9.2 relative spectral gap $\Delta_n^h > 0$.

## Source correspondence

* Source: Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono,
  *Dominant Zeros of Nekrasov--Okounkov Polynomials*, `arXiv:2606.15394`
  (`HN_Frobenius_13062026.tex`, Sections 2, 7 `sec:proof-main`, and 9.2, Theorem 2.1
  `\label{th:Darcais}`, Corollary 2.2 `\label{NO}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15394

open Polynomial Matrix Filter UpperHalfPlane
open scoped ArithmeticFunction PowerSeries Topology

/-! ### 1. Dominant zero predicate and Theorem 2.1 (`th:Darcais`) -/

/-- A real polynomial $p \in \mathbb{R}[X]$ has unique simple negative dominant zero $-r$ ($r > 0$)
if $r > 0$, $p(-r) = 0$, the multiplicity of $-r$ as a root of $p$ (over both $\mathbb{R}$ and
$\mathbb{C}$) is $1$, and every other complex zero $z \ne -r$ satisfies $\|z\| < r$. -/
def IsUniqueSimpleNegDominantZero (p : ℝ[X]) (r : ℝ) : Prop :=
  0 < r ∧ p.eval (-r) = 0 ∧ p.rootMultiplicity (-r) = 1 ∧
    (p.map (algebraMap ℝ ℂ)).rootMultiplicity (-r : ℂ) = 1 ∧
    ∀ z : ℂ, Polynomial.aeval z p = 0 → z ≠ (-r : ℂ) → ‖z‖ < r

theorem isUniqueSimpleNegDominantZero_def :
    IsUniqueSimpleNegDominantZero = fun p : ℝ[X] ↦ fun r : ℝ ↦
      0 < r ∧ p.eval (-r) = 0 ∧ p.rootMultiplicity (-r) = 1 ∧
        (p.map (algebraMap ℝ ℂ)).rootMultiplicity (-r : ℂ) = 1 ∧
        ∀ z : ℂ, Polynomial.aeval z p = 0 → z ≠ (-r : ℂ) → ‖z‖ < r := by
  rfl

@[simp]
theorem isUniqueSimpleNegDominantZero_iff (p : ℝ[X]) (r : ℝ) :
    IsUniqueSimpleNegDominantZero p r ↔
      0 < r ∧ p.eval (-r) = 0 ∧ p.rootMultiplicity (-r) = 1 ∧
        (p.map (algebraMap ℝ ℂ)).rootMultiplicity (-r : ℂ) = 1 ∧
        ∀ z : ℂ, Polynomial.aeval z p = 0 → z ≠ (-r : ℂ) → ‖z‖ < r := by
  rfl

theorem IsUniqueSimpleNegDominantZero.pos {p : ℝ[X]} {r : ℝ}
    (hp : IsUniqueSimpleNegDominantZero p r) : 0 < r :=
  hp.1

theorem IsUniqueSimpleNegDominantZero.eval_neg {p : ℝ[X]} {r : ℝ}
    (hp : IsUniqueSimpleNegDominantZero p r) : p.eval (-r) = 0 :=
  hp.2.1

theorem IsUniqueSimpleNegDominantZero.aeval_neg {p : ℝ[X]} {r : ℝ}
    (hp : IsUniqueSimpleNegDominantZero p r) : Polynomial.aeval (-r : ℂ) p = 0 := by
  have hcast : (-r : ℂ) = algebraMap ℝ ℂ (-r) := by simp
  rw [hcast, Polynomial.aeval_algebraMap_apply]
  simpa [Polynomial.aeval_def] using congrArg (algebraMap ℝ ℂ) hp.2.1

/-- Any complex root attaining the maximum modulus among all complex zeros of a polynomial with
unique simple negative dominant zero $-r$ must equal $(-r : \mathbb{C})$. -/
theorem IsUniqueSimpleNegDominantZero.unique_max_modulus {p : ℝ[X]} {r : ℝ}
    (hp : IsUniqueSimpleNegDominantZero p r) {w : ℂ} (hw : Polynomial.aeval w p = 0)
    (hmax : ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≤ ‖w‖) :
    w = (-r : ℂ) := by
  by_contra hne
  have hlt : ‖w‖ < r := hp.2.2.2.2 w hw hne
  have hle : ‖(-r : ℂ)‖ ≤ ‖w‖ := hmax (-r : ℂ) hp.aeval_neg
  have hnorm : ‖(-r : ℂ)‖ = r := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hp.pos.le]
  linarith

/-- Any complex root attaining maximum modulus has modulus $r$, imaginary part $0$, and negative
real part. -/
theorem IsUniqueSimpleNegDominantZero.unique_max_modulus_real_neg {p : ℝ[X]} {r : ℝ}
    (hp : IsUniqueSimpleNegDominantZero p r) {w : ℂ} (hw : Polynomial.aeval w p = 0)
    (hmax : ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≤ ‖w‖) :
    ‖w‖ = r ∧ w.im = 0 ∧ w.re < 0 := by
  have heq := hp.unique_max_modulus hw hmax
  rw [heq]
  refine ⟨?_, by simp, ?_⟩
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hp.pos.le]
  · simpa using hp.pos

private lemma dvd_comp_neg_X_iff {R : Type*} [CommRing R] (p q : R[X]) :
    q ∣ p.comp (-Polynomial.X) ↔ q.comp (-Polynomial.X) ∣ p := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d.comp (-Polynomial.X), ?_⟩
    have hcomp := congrArg (fun f : R[X] ↦ f.comp (-Polynomial.X)) hd
    simpa [Polynomial.mul_comp, Polynomial.comp_assoc] using hcomp
  · rintro ⟨d, hd⟩
    refine ⟨d.comp (-Polynomial.X), ?_⟩
    have hcomp := congrArg (fun f : R[X] ↦ f.comp (-Polynomial.X)) hd
    simpa [Polynomial.mul_comp, Polynomial.comp_assoc] using hcomp

private lemma pow_X_sub_C_dvd_comp_neg_X_iff {R : Type*} [CommRing R] (p : R[X]) (a : R)
    (k : ℕ) :
    (Polynomial.X - Polynomial.C a) ^ k ∣ p.comp (-Polynomial.X) ↔
      (Polynomial.X - Polynomial.C (-a)) ^ k ∣ p := by
  rw [dvd_comp_neg_X_iff, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp]
  have hsub : -Polynomial.X - Polynomial.C a = -(Polynomial.X - Polynomial.C (-a)) := by
    rw [map_neg]
    ring
  rw [hsub, neg_pow]
  have hu : IsUnit ((-1 : R[X]) ^ k) := (isUnit_one.neg).pow k
  exact hu.mul_left_dvd

private lemma rootMultiplicity_comp_neg {R : Type*} [CommRing R] (p : R[X])
    (a : R) :
    (p.comp (-Polynomial.X)).rootMultiplicity a = p.rootMultiplicity (-a) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · have hpc : p.comp (-Polynomial.X) ≠ 0 := by
      intro hc
      apply hp
      have h := congrArg (fun f : R[X] ↦ f.comp (-Polynomial.X)) hc
      simpa [Polynomial.comp_assoc] using h
    refine Nat.le_antisymm ?_ ?_
    · rw [Polynomial.le_rootMultiplicity_iff hp, ← pow_X_sub_C_dvd_comp_neg_X_iff,
        ← Polynomial.le_rootMultiplicity_iff hpc]
    · rw [Polynomial.le_rootMultiplicity_iff hpc, pow_X_sub_C_dvd_comp_neg_X_iff,
        ← Polynomial.le_rootMultiplicity_iff hp]

/-- **Theorem 2.1 (`th:Darcais`)**: For every normalized positive sequence $h$ and every $n \ge 2$,
$\mathrm{P}_n^h(z)$ has unique simple negative dominant zero $-\rho_n^h$. -/
theorem genDArcaisPoly_dominantZero {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ}
    (hn : 2 ≤ n) :
    IsUniqueSimpleNegDominantZero (genDArcaisPoly h n) (spectralRadiusM h n) := by
  obtain ⟨_, hr_pos, hmultR, _, _, hrootC, _⟩ := hessenbergM_perronFrobenius hh hn
  set r := spectralRadiusM h n
  set c := (-1 : ℝ) ^ n / ∏ k ∈ Finset.Icc 1 n, h k
  have hc_ne : c ≠ 0 := div_ne_zero (pow_ne_zero n (by norm_num)) (hh.prod_Icc_ne_zero n)
  have hcomp := genDArcaisPoly_comp_neg_X_eq_charpoly_hessenbergM hh (by omega : 1 ≤ n)
  have hχ_ne : (hessenbergM h n).charpoly ≠ 0 := (hessenbergM h n).charpoly_monic.ne_zero
  have hχ_root : (hessenbergM h n).charpoly.eval r = 0 := by
    rw [← Polynomial.IsRoot.def, ← Polynomial.rootMultiplicity_pos hχ_ne, hmultR]
    exact one_pos
  have heval_neg : (genDArcaisPoly h n).eval (-r) = 0 := by
    have hneg : (-r : ℝ) = (-Polynomial.X : ℝ[X]).eval r := by simp
    rw [hneg, ← Polynomial.eval_comp, hcomp]
    simp [hχ_root]
  have hmult_negR : (genDArcaisPoly h n).rootMultiplicity (-r) = 1 := by
    rw [← rootMultiplicity_comp_neg, hcomp]
    have hC_ne : (Polynomial.C c : ℝ[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hc_ne
    have hmul_ne : Polynomial.C c * Polynomial.X * (hessenbergM h n).charpoly ≠ 0 :=
      mul_ne_zero (mul_ne_zero hC_ne Polynomial.X_ne_zero) hχ_ne
    rw [Polynomial.rootMultiplicity_mul hmul_ne,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hC_ne Polynomial.X_ne_zero)]
    have hmC : (Polynomial.C c : ℝ[X]).rootMultiplicity r = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [hc_ne])
    have hmX : (Polynomial.X : ℝ[X]).rootMultiplicity r = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [hr_pos.ne'])
    rw [hmC, hmX, hmultR]
  have hmult_negC :
      ((genDArcaisPoly h n).map (algebraMap ℝ ℂ)).rootMultiplicity (-r : ℂ) = 1 := by
    have hcast : (-r : ℂ) = algebraMap ℝ ℂ (-r) := by simp
    rw [hcast, ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective (-r), hmult_negR]
  refine ⟨hr_pos, heval_neg, hmult_negR, hmult_negC, fun z hz hzne ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using hr_pos
  · let β : ℂ := -z
    have hβ0 : β ≠ 0 := neg_ne_zero.mpr hz0
    have hβr : β ≠ (r : ℂ) := by
      intro hEq
      apply hzne
      simpa [β] using congrArg Neg.neg hEq
    have hnegβ : Polynomial.aeval (-β) (genDArcaisPoly h n) = 0 := by
      simpa [β] using hz
    have haeval := aeval_complex_neg_genDArcaisPoly_eq_det_hessenbergM hh (by omega : 1 ≤ n) β
    rw [hnegβ] at haeval
    have hcβ_ne : ((c : ℝ) : ℂ) * β ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_ne) hβ0
    have hdet0 : (Matrix.scalar (Fin (n - 1)) β -
        (hessenbergM h n).map Complex.ofRealHom).det = 0 :=
      (mul_eq_zero.mp (by simpa [c] using haeval.symm)).resolve_left hcβ_ne
    have hroot : ((hessenbergM h n).charpoly.map (algebraMap ℝ ℂ)).IsRoot β := by
      rw [Polynomial.IsRoot.def, ← Matrix.charpoly_map, Matrix.eval_charpoly]
      exact hdet0
    have hlt := hrootC β hroot hβr
    simpa [β, norm_neg] using hlt

/-- **Theorem 2.1 (`th:Darcais`), uniqueness form**: any complex zero of $\mathrm{P}_n^h(z)$
($n \ge 2$) of maximal modulus equals $-\rho_n^h$. -/
theorem genDArcaisPoly_dominantZero_unique {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ}
    (hn : 2 ≤ n) {w : ℂ} (hw : Polynomial.aeval w (genDArcaisPoly h n) = 0)
    (hmax : ∀ z : ℂ, Polynomial.aeval z (genDArcaisPoly h n) = 0 → ‖z‖ ≤ ‖w‖) :
    w = (-(spectralRadiusM h n) : ℂ) :=
  (genDArcaisPoly_dominantZero hh hn).unique_max_modulus hw hmax

/-- Boundary sharpness for Theorem 2.1: at $n = 1$, $\mathrm{P}_1^h(z) = z$ has unique root $0$ and
therefore does not have a negative dominant zero. -/
theorem not_isUniqueSimpleNegDominantZero_genDArcaisPoly_one {h : ℕ → ℝ}
    (hh : IsNormalizedPosSeq h) (r : ℝ) :
    ¬ IsUniqueSimpleNegDominantZero (genDArcaisPoly h 1) r := by
  intro hr
  have hev := hr.eval_neg
  rw [genDArcaisPoly_one hh, Polynomial.eval_X] at hev
  linarith [hr.pos]

/-! ### 2. D'Arcais Euler-product identity and Volterra--Eisenstein $E_2$ -/

/-- Formal generating-series identity for the D'Arcais polynomials in
$\mathbb{R}[X]\llbracket q \rrbracket$:
$\sum_{n=0}^\infty \mathrm{P}_n^{h_1}(X)\, q^n = \prod_{m=1}^\infty (1 - q^m)^{-X}$. -/
theorem dArcais_eulerProdBinomial :
    PowerSeries.mk (genDArcaisPoly dArcaisSeq) =
      PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (Polynomial.X : ℝ[X])) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [genDArcaisPoly_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_eulerProdBinomial]
    | succ m =>
      have hrec := PowerSeries.mul_coeff_succ_eulerProdBinomial_const (Polynomial.X : ℝ[X]) m
      have hLHS : ((m + 1 : ℕ) : ℝ[X]) * genDArcaisPoly dArcaisSeq (m + 1) =
          Polynomial.X * ∑ k ∈ Finset.Icc 1 (m + 1),
            (ArithmeticFunction.sigma 1 k : ℝ[X]) * genDArcaisPoly dArcaisSeq (m + 1 - k) := by
        rw [genDArcaisPoly_succ, dArcaisSeq_apply]
        have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hmC : ((m + 1 : ℕ) : ℝ[X]) * Polynomial.C (((m + 1 : ℕ) : ℝ))⁻¹ = 1 := by
          rw [← Polynomial.C_eq_natCast, ← Polynomial.C_mul, mul_inv_cancel₀ hm0,
            Polynomial.C_1]
        have hsum_cast :
            (∑ k ∈ Finset.Icc 1 (m + 1),
              Polynomial.C (ArithmeticFunction.sigma 1 k : ℝ) *
                genDArcaisPoly dArcaisSeq (m + 1 - k)) =
            ∑ k ∈ Finset.Icc 1 (m + 1),
              (ArithmeticFunction.sigma 1 k : ℝ[X]) * genDArcaisPoly dArcaisSeq (m + 1 - k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Polynomial.C_eq_natCast]
        rw [hsum_cast]
        calc
          ((m + 1 : ℕ) : ℝ[X]) *
              (Polynomial.C (((m + 1 : ℕ) : ℝ))⁻¹ * Polynomial.X *
                ∑ k ∈ Finset.Icc 1 (m + 1),
                  (ArithmeticFunction.sigma 1 k : ℝ[X]) *
                    genDArcaisPoly dArcaisSeq (m + 1 - k))
              = (((m + 1 : ℕ) : ℝ[X]) * Polynomial.C (((m + 1 : ℕ) : ℝ))⁻¹) * Polynomial.X *
                  ∑ k ∈ Finset.Icc 1 (m + 1),
                    (ArithmeticFunction.sigma 1 k : ℝ[X]) *
                      genDArcaisPoly dArcaisSeq (m + 1 - k) := by ring
          _ = Polynomial.X * ∑ k ∈ Finset.Icc 1 (m + 1),
                (ArithmeticFunction.sigma 1 k : ℝ[X]) *
                  genDArcaisPoly dArcaisSeq (m + 1 - k) := by
              rw [hmC, one_mul]
      have hsum :
          (∑ k ∈ Finset.Icc 1 (m + 1),
            (ArithmeticFunction.sigma 1 k : ℝ[X]) * genDArcaisPoly dArcaisSeq (m + 1 - k)) =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (ArithmeticFunction.sigma 1 k : ℝ[X]) *
              PowerSeries.coeff (m + 1 - k)
                (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (Polynomial.X : ℝ[X]))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [ih (m + 1 - k) (by omega)]
      rw [hsum, ← hrec] at hLHS
      have hmX_ne : ((m + 1 : ℕ) : ℝ[X]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact mul_left_cancel₀ hmX_ne hLHS

/-- Coefficientwise scalar evaluation of the D'Arcais Euler-product identity at
$z \in \mathbb{R}$. -/
theorem eval_genDArcaisPoly_dArcaisSeq_eq_coeff_eulerProdBinomial (n : ℕ) (z : ℝ) :
    (genDArcaisPoly dArcaisSeq n).eval z =
      PowerSeries.coeff n (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ z)) := by
  have hcoeff := congrArg (fun f : ℝ[X]⟦X⟧ ↦ Polynomial.evalRingHom z (PowerSeries.coeff n f))
    dArcais_eulerProdBinomial
  rw [PowerSeries.coeff_mk, ← PowerSeries.coeff_map, PowerSeries.map_eulerProdBinomial] at hcoeff
  simpa [Polynomial.coe_evalRingHom, Function.comp_def] using hcoeff

/-- Scalar generating-series identity for D'Arcais polynomials at $z \in \mathbb{R}$. -/
theorem powerSeries_eval_dArcais_eq_eulerProdBinomial (z : ℝ) :
    PowerSeries.mk (fun n ↦ (genDArcaisPoly dArcaisSeq n).eval z) =
      PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ z) := by
  ext n
  rw [PowerSeries.coeff_mk, eval_genDArcaisPoly_dArcaisSeq_eq_coeff_eulerProdBinomial]

/-- Formal Volterra--Eisenstein $E_2$ identity in $\mathbb{C}\llbracket q \rrbracket$:
$\left(\sum_{n=0}^\infty \mathrm{P}_n^{h_0}(24)\, q^n\right) \cdot q\text{-exp}(E_2) = 1$. -/
theorem volterra_poly_series_mul_qExpansion_E2 :
    PowerSeries.mk (fun n : ℕ ↦ Complex.ofReal ((genDArcaisPoly volterraSeq n).eval 24)) *
      UpperHalfPlane.qExpansion 1 EisensteinSeries.E2 = 1 := by
  ext m
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases m with _ | n
  · rw [Finset.sum_range_one, PowerSeries.coeff_mk, genDArcaisPoly_zero, Polynomial.eval_one,
      Complex.ofReal_one, ModularForm.qExpansion_E2_coeff]
    simp
  · rw [Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_mk, ModularForm.qExpansion_E2_coeff,
      ite_eq_left rfl, mul_one, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k
              (PowerSeries.mk fun j ↦
                Complex.ofReal ((genDArcaisPoly volterraSeq j).eval 24)) *
            (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff (n + 1 - k) =
        -((24 : ℂ) * ∑ k ∈ Finset.Icc 1 (n + 1),
          (ArithmeticFunction.sigma 1 k : ℂ) *
            Complex.ofReal ((genDArcaisPoly volterraSeq (n + 1 - k)).eval 24)) := by
      have hbij :
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k
                (PowerSeries.mk fun j ↦
                  Complex.ofReal ((genDArcaisPoly volterraSeq j).eval 24)) *
              (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff (n + 1 - k) =
          ∑ k ∈ Finset.Icc 1 (n + 1),
            -(24 : ℂ) * ((ArithmeticFunction.sigma 1 k : ℂ) *
              Complex.ofReal ((genDArcaisPoly volterraSeq (n + 1 - k)).eval 24)) := by
        refine Finset.sum_bij (fun i _ ↦ n + 1 - i)
          (fun i hi ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hi; omega, by omega⟩)
          (fun a ha b hb hab ↦ by
            have := Finset.mem_range.mp ha
            have := Finset.mem_range.mp hb
            omega)
          (fun k hk ↦ ⟨n + 1 - k,
            Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
            by have := Finset.mem_Icc.mp hk; omega⟩)
          (fun i hi ↦ ?_)
        have hi_lt : i < n + 1 := Finset.mem_range.mp hi
        have hne : n + 1 - i ≠ 0 := by omega
        have hsub : n + 1 - (n + 1 - i) = i := by omega
        rw [PowerSeries.coeff_mk, ModularForm.qExpansion_E2_coeff, ite_eq_right hne, hsub]
        ring
      rw [hbij, ← Finset.mul_sum]
      simp [Finset.mul_sum]
    have heval :
        Complex.ofReal ((genDArcaisPoly volterraSeq (n + 1)).eval 24) =
          (24 : ℂ) * ∑ k ∈ Finset.Icc 1 (n + 1),
            (ArithmeticFunction.sigma 1 k : ℂ) *
              Complex.ofReal ((genDArcaisPoly volterraSeq (n + 1 - k)).eval 24) := by
      have hr := eval_genDArcaisPoly_of_pos volterraSeq (Nat.succ_pos n) 24
      rw [volterraSeq_apply, inv_one, one_mul] at hr
      have hc := congrArg Complex.ofReal hr
      push_cast at hc
      exact hc
    rw [hsum, heval]
    ring

private lemma nat_sq_le_three_pow : ∀ k : ℕ, k ^ 2 ≤ 3 ^ k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
    have ih := nat_sq_le_three_pow (k + 2)
    have h1 : (k + 3) ^ 2 ≤ 3 * (k + 2) ^ 2 := by nlinarith [Nat.zero_le k]
    have h2 : 3 * (k + 2) ^ 2 ≤ 3 * 3 ^ (k + 2) := Nat.mul_le_mul_left 3 ih
    simpa [pow_succ'] using h1.trans h2

private lemma sigma_one_le_three_pow (k : ℕ) :
    ArithmeticFunction.sigma 1 k ≤ 3 ^ k := by
  have h1 : ArithmeticFunction.sigma 1 k ≤ k ^ 2 := ArithmeticFunction.sigma_le_pow_succ 1 k
  exact h1.trans (nat_sq_le_three_pow k)

private lemma geom_Icc_three_300 : ∀ N : ℕ,
    99 * (∑ k ∈ Finset.Icc 1 N, 3 ^ k * 300 ^ (N - k)) + 3 ^ N = 300 ^ N
  | 0 => by simp
  | N + 1 => by
    have ih := geom_Icc_three_300 N
    have hsplit :
        ∑ k ∈ Finset.Icc 1 (N + 1), 3 ^ k * 300 ^ (N + 1 - k) =
          (∑ k ∈ Finset.Icc 1 N, 3 ^ k * 300 ^ (N + 1 - k)) + 3 ^ (N + 1) := by
      have hIcc : Finset.Icc 1 (N + 1) = Insert.insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, mul_one, add_comm]
    have hcongr :
        ∑ k ∈ Finset.Icc 1 N, 3 ^ k * 300 ^ (N + 1 - k) =
          300 * ∑ k ∈ Finset.Icc 1 N, 3 ^ k * 300 ^ (N - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      have hsub : N + 1 - k = (N - k) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    rw [hsplit, hcongr]
    calc
      99 * (300 * (∑ k ∈ Finset.Icc 1 N, 3 ^ k * 300 ^ (N - k)) + 3 ^ (N + 1)) + 3 ^ (N + 1)
          = 300 * (99 * (∑ k ∈ Finset.Icc 1 N, 3 ^ k * 300 ^ (N - k)) + 3 ^ N) -
              300 * 3 ^ N + 100 * 3 ^ (N + 1) := by omega
      _ = 300 * 300 ^ N - 300 * 3 ^ N + 100 * (3 * 3 ^ N) := by
          rw [ih, pow_succ']
      _ = 300 ^ (N + 1) := by
          rw [pow_succ']
          omega

/-- Uniform geometric growth bound $0 \le \mathrm{P}_n^{h_0}(24) \le 300^n$ for all
$n \in \mathbb{N}$. -/
theorem volterra_poly_eval_24_nonneg_and_le :
    ∀ n : ℕ, 0 ≤ (genDArcaisPoly volterraSeq n).eval 24 ∧
      (genDArcaisPoly volterraSeq n).eval 24 ≤ (300 : ℝ) ^ n
  | 0 => by
    rw [genDArcaisPoly_zero, Polynomial.eval_one, pow_zero]
    exact ⟨zero_le_one, le_rfl⟩
  | n + 1 => by
    have ih : ∀ k ∈ Finset.Icc 1 (n + 1),
        0 ≤ (genDArcaisPoly volterraSeq (n + 1 - k)).eval 24 ∧
          (genDArcaisPoly volterraSeq (n + 1 - k)).eval 24 ≤ (300 : ℝ) ^ (n + 1 - k) := by
      intro k hk
      have _hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact volterra_poly_eval_24_nonneg_and_le (n + 1 - k)
    have heval :
        (genDArcaisPoly volterraSeq (n + 1)).eval 24 =
          24 * ∑ k ∈ Finset.Icc 1 (n + 1),
            (ArithmeticFunction.sigma 1 k : ℝ) *
              (genDArcaisPoly volterraSeq (n + 1 - k)).eval 24 := by
      rw [eval_genDArcaisPoly_of_pos volterraSeq (Nat.succ_pos n) 24, volterraSeq_apply,
        inv_one, one_mul]
    rw [heval]
    constructor
    · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_)
      exact mul_nonneg (Nat.cast_nonneg _) (ih k hk).1
    · have hsum_le :
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (ArithmeticFunction.sigma 1 k : ℝ) *
              (genDArcaisPoly volterraSeq (n + 1 - k)).eval 24 ≤
          ∑ k ∈ Finset.Icc 1 (n + 1), (3 : ℝ) ^ k * (300 : ℝ) ^ (n + 1 - k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hsig : (ArithmeticFunction.sigma 1 k : ℝ) ≤ (3 : ℝ) ^ k := by
          exact_mod_cast sigma_one_le_three_pow k
        exact mul_le_mul hsig (ih k hk).2 (ih k hk).1 (by positivity)
      have hgeom :
          24 * ∑ k ∈ Finset.Icc 1 (n + 1), (3 : ℝ) ^ k * (300 : ℝ) ^ (n + 1 - k) ≤
            (300 : ℝ) ^ (n + 1) := by
        have hnat : 99 * (∑ k ∈ Finset.Icc 1 (n + 1), 3 ^ k * 300 ^ (n + 1 - k)) ≤
            300 ^ (n + 1) :=
          Nat.le_of_add_right_le (geom_Icc_three_300 (n + 1)).le
        have hreal : (99 : ℝ) * ∑ k ∈ Finset.Icc 1 (n + 1), (3 : ℝ) ^ k * (300 : ℝ) ^ (n + 1 - k) ≤
            (300 : ℝ) ^ (n + 1) := by
          exact_mod_cast hnat
        have hsum_nn :
            0 ≤ ∑ k ∈ Finset.Icc 1 (n + 1), (3 : ℝ) ^ k * (300 : ℝ) ^ (n + 1 - k) :=
          Finset.sum_nonneg fun k _ ↦ by positivity
        linarith
      exact (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans hgeom
termination_by n => n
decreasing_by
  have : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  omega

/-- On the upper half-plane region $\mathrm{Im} \tau \ge 1$, the nome satisfies
$\|\mathbf{q}(\tau)\| < 1 / 300$. -/
theorem norm_qParam_lt_of_one_le_im {τ : UpperHalfPlane} (hτ : 1 ≤ τ.im) :
    ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 / 300 := by
  rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, div_one]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hexp_le : Real.exp (-2 * Real.pi * τ.im) < Real.exp (-6) := by
    rw [Real.exp_lt_exp]
    nlinarith
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp6 : (300 : ℝ) < Real.exp 6 := by
    have hpow : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
    have h6 : (Real.exp 1) ^ 6 = Real.exp 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h6] at hpow
    linarith [show (300 : ℝ) < (2.7 : ℝ) ^ 6 by norm_num]
  have hinv : Real.exp (-6) < 1 / 300 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact div_lt_div_of_pos_left one_pos (by norm_num) hexp6
  exact hexp_le.trans hinv

private lemma summable_norm_volterra_poly_mul_qParam {q : ℂ} (hq : ‖q‖ < 1 / 300) :
    Summable fun n : ℕ ↦ ‖Complex.ofReal ((genDArcaisPoly volterraSeq n).eval 24) * q ^ n‖ := by
  have h0 : 0 ≤ 300 * ‖q‖ := mul_nonneg (by norm_num) (norm_nonneg q)
  have h1 : 300 * ‖q‖ < 1 := by linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hasSum_geometric_of_lt_one h0 h1).summable
  have hval := volterra_poly_eval_24_nonneg_and_le n
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hval.1, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right hval.2 (pow_nonneg (norm_nonneg q) n)

private lemma summable_norm_E2_coeff_mul_qParam {q : ℂ} (hq : ‖q‖ < 1 / 300) :
    Summable fun n : ℕ ↦
      ‖(UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff n * q ^ n‖ := by
  have h0 : 0 ≤ 3 * ‖q‖ := mul_nonneg (by norm_num) (norm_nonneg q)
  have h1 : 3 * ‖q‖ < 1 := by linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hasSum_geometric_of_lt_one h0 h1).summable.mul_left (24 : ℝ))
  rw [ModularForm.qExpansion_E2_coeff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_natCast]
    have hsig : (ArithmeticFunction.sigma 1 n : ℝ) ≤ (3 : ℝ) ^ n := by
      exact_mod_cast sigma_one_le_three_pow n
    calc
      24 * (ArithmeticFunction.sigma 1 n : ℝ) * ‖q‖ ^ n
          ≤ 24 * (3 : ℝ) ^ n * ‖q‖ ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsig (by norm_num))
          (pow_nonneg (norm_nonneg q) n)
      _ = 24 * (3 * ‖q‖) ^ n := by rw [mul_pow]; ring

/-- Analytic Volterra--Eisenstein $E_2$ product identity whenever $\|\mathbf{q}(\tau)\| < 1 / 300$:
$\left(\sum_{n=0}^\infty \mathrm{P}_n^{h_0}(24)\, \mathbf{q}(\tau)^n\right) \cdot E_2(\tau) = 1$. -/
theorem tsum_volterra_poly_mul_E2_of_norm_lt {τ : UpperHalfPlane}
    (hτ : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 / 300) :
    (∑' n : ℕ, Complex.ofReal ((genDArcaisPoly volterraSeq n).eval 24) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n) *
      EisensteinSeries.E2 τ = 1 := by
  let q : ℂ := Function.Periodic.qParam 1 (τ : ℂ)
  let f : ℕ → ℂ := fun n ↦ Complex.ofReal ((genDArcaisPoly volterraSeq n).eval 24) * q ^ n
  let g : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff n * q ^ n
  have hf_norm := summable_norm_volterra_poly_mul_qParam hτ
  have hg_norm := summable_norm_E2_coeff_mul_qParam hτ
  have hg_has : HasSum g (EisensteinSeries.E2 τ) := by
    have hE := EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
    refine hE.congr_fun fun m ↦ ?_
    dsimp only [g, q]
    rw [ModularForm.qExpansion_E2_coeff]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    · simp [hm, Function.Periodic.qParam, Complex.ofReal_one, div_one, smul_eq_mul]
  have hconv := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  have hcongr : (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), f k * g (m - k)) =
      fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0 := by
    funext m
    have hcoeff :
        ∑ k ∈ Finset.range (m + 1), f k * g (m - k) =
          (PowerSeries.coeff m
            (PowerSeries.mk (fun n ↦ Complex.ofReal ((genDArcaisPoly volterraSeq n).eval 24)) *
              UpperHalfPlane.qExpansion 1 EisensteinSeries.E2)) * q ^ m := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : q ^ k * q ^ (m - k) = q ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hkm]
      simp only [f, g, PowerSeries.coeff_mk]
      calc
        (Complex.ofReal ((genDArcaisPoly volterraSeq k).eval 24) * q ^ k) *
            ((UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff (m - k) * q ^ (m - k))
            = (Complex.ofReal ((genDArcaisPoly volterraSeq k).eval 24) *
                (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff (m - k)) *
                (q ^ k * q ^ (m - k)) := by ring
        _ = (Complex.ofReal ((genDArcaisPoly volterraSeq k).eval 24) *
              (UpperHalfPlane.qExpansion 1 EisensteinSeries.E2).coeff (m - k)) * q ^ m := by
            rw [hpow]
    rw [hcoeff, volterra_poly_series_mul_qExpansion_E2, PowerSeries.coeff_one]
    split_ifs with hm
    · subst hm; simp
    · simp
  rw [hcongr, hg_has.tsum_eq] at hconv
  have hsum1 : HasSum (fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0) 1 := by
    simpa [eq_comm] using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
  exact hconv.unique hsum1

/-- Analytic Volterra--Eisenstein $E_2$ `HasSum` identity whenever $\|\mathbf{q}(\tau)\| < 1 / 300$:
$\sum_{n=0}^\infty \mathrm{P}_n^{h_0}(24)\, \mathbf{q}(\tau)^n = E_2(\tau)^{-1}$. -/
theorem hasSum_volterra_poly_mul_E2_of_norm_lt {τ : UpperHalfPlane}
    (hτ : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 / 300) :
    HasSum (fun n : ℕ ↦ Complex.ofReal ((genDArcaisPoly volterraSeq n).eval 24) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (EisensteinSeries.E2 τ)⁻¹ := by
  have hs := (summable_norm_volterra_poly_mul_qParam hτ).of_norm
  have hmul := tsum_volterra_poly_mul_E2_of_norm_lt hτ
  have htsum : (∑' n : ℕ, Complex.ofReal ((genDArcaisPoly volterraSeq n).eval 24) *
      Function.Periodic.qParam 1 (τ : ℂ) ^ n) = (EisensteinSeries.E2 τ)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rw [← htsum]
  exact hs.hasSum

/-- Section 2 analytic Volterra--Eisenstein $E_2$ identity for every $\tau \in \mathbb{H}$ with
$\mathrm{Im} \tau \ge 1$:
$\sum_{n=0}^\infty \mathrm{P}_n^{h_0}(24)\, q^n = E_2(\tau)^{-1}$. -/
theorem hasSum_volterra_poly_mul_E2 {τ : UpperHalfPlane} (hτ : 1 ≤ τ.im) :
    HasSum (fun n : ℕ ↦ Complex.ofReal ((genDArcaisPoly volterraSeq n).eval 24) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (EisensteinSeries.E2 τ)⁻¹ :=
  hasSum_volterra_poly_mul_E2_of_norm_lt (norm_qParam_lt_of_one_le_im hτ)

/-- Pointwise `tsum` form of the Volterra--Eisenstein $E_2$ identity for
$\mathrm{Im} \tau \ge 1$. -/
theorem tsum_volterra_poly_mul_E2 {τ : UpperHalfPlane} (hτ : 1 ≤ τ.im) :
    (∑' n : ℕ, Complex.ofReal ((genDArcaisPoly volterraSeq n).eval 24) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n) =
      (EisensteinSeries.E2 τ)⁻¹ :=
  (hasSum_volterra_poly_mul_E2 hτ).tsum_eq

/-- Nonvanishing of $E_2(\tau)$ for $\mathrm{Im} \tau \ge 1$. -/
theorem E2_ne_zero_of_one_le_im {τ : UpperHalfPlane} (hτ : 1 ≤ τ.im) :
    EisensteinSeries.E2 τ ≠ 0 := by
  intro h0
  have hmul := tsum_volterra_poly_mul_E2_of_norm_lt (norm_qParam_lt_of_one_le_im hτ)
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

/-- Concrete Volterra--Eisenstein $E_2$ witness at $\tau = i \in \mathbb{H}$. -/
theorem hasSum_volterra_poly_mul_E2_I :
    HasSum (fun n : ℕ ↦ Complex.ofReal ((genDArcaisPoly volterraSeq n).eval 24) *
        Function.Periodic.qParam 1 (UpperHalfPlane.I : ℂ) ^ n)
      (EisensteinSeries.E2 UpperHalfPlane.I)⁻¹ :=
  hasSum_volterra_poly_mul_E2 (by simp)

/-! ### 3. Shift identity and Corollary 2.2 (`NO`) -/

/-- At $n = 1$, $M_1^h$ is the $0 \times 0$ matrix and therefore has spectral radius
$\rho_1^h = 0$. -/
theorem spectralRadiusM_one (h : ℕ → ℝ) : spectralRadiusM h 1 = 0 := by
  rw [spectralRadiusM_def, Matrix.perronRoot_eq_gelfandRadius]
  let _ : NormedRing (Matrix (Fin (1 - 1)) (Fin (1 - 1)) ℂ) := Matrix.linftyOpNormedRing
  have h0 : (hessenbergM h 1).map Complex.ofReal = 0 := by
    ext i
    exact absurd i.isLt (by omega)
  rw [h0]
  exact le_antisymm ((gelfandRadius_le_norm _).trans_eq norm_zero) (gelfandRadius_nonneg _)

/-- Scalar shift identity relating Nekrasov--Okounkov and D'Arcais polynomials:
$\mathrm{NO}_n(z) = \mathrm{P}_n^{h_1}(z + 1)$ for all $n \in \mathbb{N}$ and $z \in \mathbb{R}$. -/
theorem eval_nekrasovOkounkovPoly_eq_eval_genDArcaisPoly (n : ℕ) (z : ℝ) :
    (Nat.Partition.nekrasovOkounkovPoly ℝ n).eval z =
      (genDArcaisPoly dArcaisSeq n).eval (z + 1) := by
  rw [Nat.Partition.eval_nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial ℝ n z,
    eval_genDArcaisPoly_dArcaisSeq_eq_coeff_eulerProdBinomial n (z + 1)]

/-- Polynomial shift identity $\mathrm{NO}_n(X) = \mathrm{P}_n^{h_1}(X + 1)$ in $\mathbb{R}[X]$ for
every $n \in \mathbb{N}$. -/
theorem nekrasovOkounkovPoly_eq_comp_genDArcaisPoly (n : ℕ) :
    Nat.Partition.nekrasovOkounkovPoly ℝ n =
      (genDArcaisPoly dArcaisSeq n).comp (Polynomial.X + 1) := by
  refine Polynomial.funext fun z ↦ ?_
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    eval_nekrasovOkounkovPoly_eq_eval_genDArcaisPoly]

private lemma dvd_comp_X_add_one_iff {R : Type*} [CommRing R] (p q : R[X]) :
    q ∣ p.comp (Polynomial.X + 1) ↔ q.comp (Polynomial.X - 1) ∣ p := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d.comp (Polynomial.X - 1), ?_⟩
    have hcomp := congrArg (fun f : R[X] ↦ f.comp (Polynomial.X - 1)) hd
    simpa [Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.sub_comp] using hcomp
  · rintro ⟨d, hd⟩
    refine ⟨d.comp (Polynomial.X + 1), ?_⟩
    have hcomp := congrArg (fun f : R[X] ↦ f.comp (Polynomial.X + 1)) hd
    simpa [Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.sub_comp] using hcomp

private lemma pow_X_sub_C_dvd_comp_X_add_one_iff {R : Type*} [CommRing R] (p : R[X]) (a : R)
    (k : ℕ) :
    (Polynomial.X - Polynomial.C a) ^ k ∣ p.comp (Polynomial.X + 1) ↔
      (Polynomial.X - Polynomial.C (a + 1)) ^ k ∣ p := by
  rw [dvd_comp_X_add_one_iff, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp]
  have hsub : Polynomial.X - 1 - Polynomial.C a = Polynomial.X - Polynomial.C (a + 1) := by
    rw [map_add, map_one]
    ring
  rw [hsub]

private lemma rootMultiplicity_comp_X_add_one {R : Type*} [CommRing R] (p : R[X])
    (a : R) :
    (p.comp (Polynomial.X + 1)).rootMultiplicity a = p.rootMultiplicity (a + 1) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · have hpc : p.comp (Polynomial.X + 1) ≠ 0 := by
      intro hc
      apply hp
      have h := congrArg (fun f : R[X] ↦ f.comp (Polynomial.X - 1)) hc
      simpa [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.sub_comp] using h
    refine Nat.le_antisymm ?_ ?_
    · rw [Polynomial.le_rootMultiplicity_iff hp, ← pow_X_sub_C_dvd_comp_X_add_one_iff,
        ← Polynomial.le_rootMultiplicity_iff hpc]
    · rw [Polynomial.le_rootMultiplicity_iff hpc, pow_X_sub_C_dvd_comp_X_add_one_iff,
        ← Polynomial.le_rootMultiplicity_iff hp]

/-- **Corollary 2.2 (`NO`)**: For every $n \ge 1$, the Nekrasov--Okounkov polynomial
$\mathrm{NO}_n(z)$ has a unique zero of maximal modulus, equal to $-(\rho_n^{h_1} + 1)$, which is
real, negative, and simple (where $\rho_1^{h_1} = 0$, giving $-1$ at $n = 1$). -/
theorem nekrasovOkounkovPoly_dominantZero {n : ℕ} (hn : 1 ≤ n) :
    IsUniqueSimpleNegDominantZero (Nat.Partition.nekrasovOkounkovPoly ℝ n)
      (spectralRadiusM dArcaisSeq n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [spectralRadiusM_one, zero_add, Nat.Partition.nekrasovOkounkovPoly_one]
    have hsub : (1 + Polynomial.X : ℝ[X]) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
      rw [map_neg, map_one]
      ring
    have hmultR : (1 + Polynomial.X : ℝ[X]).rootMultiplicity (-1 : ℝ) = 1 := by
      rw [hsub, Polynomial.rootMultiplicity_X_sub_C, ite_eq_left rfl]
    have hmultC :
        ((1 + Polynomial.X : ℝ[X]).map (algebraMap ℝ ℂ)).rootMultiplicity (-1 : ℂ) = 1 := by
      have hcast : (-1 : ℂ) = algebraMap ℝ ℂ (-1 : ℝ) := by simp
      rw [hcast, ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective (-1 : ℝ), hmultR]
    refine ⟨one_pos, by norm_num, hmultR, hmultC, fun z hz hzne ↦ ?_⟩
    exfalso
    apply hzne
    have hz1 : 1 + z = 0 := by simpa using hz
    exact eq_neg_of_add_eq_zero_right hz1
  · have hn_ge : 2 ≤ n := hn2
    have hD := genDArcaisPoly_dominantZero isNormalizedPosSeq_dArcaisSeq hn_ge
    set r := spectralRadiusM dArcaisSeq n
    have hr_pos : 0 < r + 1 := by linarith [hD.pos]
    have heval_neg : (Nat.Partition.nekrasovOkounkovPoly ℝ n).eval (-(r + 1)) = 0 := by
      rw [nekrasovOkounkovPoly_eq_comp_genDArcaisPoly, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      have hneg : -(r + 1) + 1 = -r := by ring
      rw [hneg, hD.eval_neg]
    have hmult_negR : (Nat.Partition.nekrasovOkounkovPoly ℝ n).rootMultiplicity (-(r + 1)) = 1 := by
      rw [nekrasovOkounkovPoly_eq_comp_genDArcaisPoly, rootMultiplicity_comp_X_add_one]
      have hneg : -(r + 1) + 1 = -r := by ring
      rw [hneg, hD.2.2.1]
    have hmult_negC : ((Nat.Partition.nekrasovOkounkovPoly ℝ n).map
        (algebraMap ℝ ℂ)).rootMultiplicity (-(r + 1 : ℝ) : ℂ) = 1 := by
      have hcast : (-(r + 1 : ℝ) : ℂ) = algebraMap ℝ ℂ (-(r + 1)) := by simp
      rw [hcast, ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective (-(r + 1)),
        hmult_negR]
    refine ⟨hr_pos, heval_neg, hmult_negR, hmult_negC, fun z hz hzne ↦ ?_⟩
    let β : ℂ := z + 1
    have hβ_root : Polynomial.aeval β (genDArcaisPoly dArcaisSeq n) = 0 := by
      rw [nekrasovOkounkovPoly_eq_comp_genDArcaisPoly] at hz
      simpa [β, Polynomial.aeval_comp] using hz
    have hβ_ne : β ≠ (-r : ℂ) := by
      intro hEq
      apply hzne
      have h1 : z + 1 = -(r : ℂ) := hEq
      have h2 : z = -((r : ℂ) + 1) := eq_sub_iff_add_eq.mpr h1 |>.trans (by ring)
      simpa using h2
    have hlt : ‖β‖ < r := hD.2.2.2.2 β hβ_root hβ_ne
    calc
      ‖z‖ = ‖(z + 1) - 1‖ := by ring_nf
      _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖β‖ + 1 := by simp [β]
      _ < r + 1 := by linarith

/-- **Corollary 2.2 (`NO`), uniqueness form**: any complex zero of $\mathrm{NO}_n(z)$ ($n \ge 1$)
attaining the maximum modulus equals $-(\rho_n^{h_1} + 1)$. -/
theorem nekrasovOkounkovPoly_dominantZero_unique {n : ℕ} (hn : 1 ≤ n) {w : ℂ}
    (hw : Polynomial.aeval w (Nat.Partition.nekrasovOkounkovPoly ℝ n) = 0)
    (hmax : ∀ z : ℂ, Polynomial.aeval z (Nat.Partition.nekrasovOkounkovPoly ℝ n) = 0 →
      ‖z‖ ≤ ‖w‖) :
    w = (-(spectralRadiusM dArcaisSeq n + 1) : ℂ) := by
  simpa using (nekrasovOkounkovPoly_dominantZero hn).unique_max_modulus hw hmax

/-- Boundary sharpness for Corollary 2.2: at $n = 0$, $\mathrm{NO}_0(z) = 1$ has no complex zeros
and therefore no dominant zero. -/
theorem not_isUniqueSimpleNegDominantZero_nekrasovOkounkovPoly_zero (r : ℝ) :
    ¬ IsUniqueSimpleNegDominantZero (Nat.Partition.nekrasovOkounkovPoly ℝ 0) r := by
  intro hr
  have hev := hr.eval_neg
  rw [Nat.Partition.nekrasovOkounkovPoly_zero, Polynomial.eval_one] at hev
  exact one_ne_zero hev

/-! ### 4. Section 9.2 relative spectral gap $\Delta_n^h > 0$ -/

/-- The subdominant spectral modulus
$\mu_n^h = \max \{ |\beta| : \beta \in \mathrm{spec}(M_n^h),\ \beta \ne \rho_n^h \}$, equal to $0$
via `Real.sSup_empty` when $\rho_n^h$ is the unique eigenvalue (e.g. $n \le 2$). -/
noncomputable def subdominantSpectralModulus (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ β : ℂ, β ∈ spectrum ℂ ((hessenbergM h n).map Complex.ofReal) ∧
    β ≠ (spectralRadiusM h n : ℂ) ∧ x = ‖β‖}

theorem subdominantSpectralModulus_def (h : ℕ → ℝ) (n : ℕ) :
    subdominantSpectralModulus h n =
      sSup {x : ℝ | ∃ β : ℂ, β ∈ spectrum ℂ ((hessenbergM h n).map Complex.ofReal) ∧
        β ≠ (spectralRadiusM h n : ℂ) ∧ x = ‖β‖} := by
  rfl

/-- The relative spectral gap $\Delta_n^h = 1 - \mu_n^h / \rho_n^h$ of the Hessenberg matrix
$M_n^h$. -/
noncomputable def spectralGap (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - subdominantSpectralModulus h n / spectralRadiusM h n

theorem spectralGap_def (h : ℕ → ℝ) (n : ℕ) :
    spectralGap h n = 1 - subdominantSpectralModulus h n / spectralRadiusM h n := by
  rfl

private lemma finite_spectrum_map_ofReal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (spectrum ℂ (A.map Complex.ofReal)).Finite := by
  classical
  let M : Matrix (Fin d) (Fin d) ℂ := A.map Complex.ofReal
  have hne : M.charpoly ≠ 0 := M.charpoly_monic.ne_zero
  refine (M.charpoly.roots.toFinset.finite_toSet).subset fun β hβ ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact hβ

private lemma finite_subdominantNormSet (h : ℕ → ℝ) (n : ℕ) :
    {x : ℝ | ∃ β : ℂ, β ∈ spectrum ℂ ((hessenbergM h n).map Complex.ofReal) ∧
      β ≠ (spectralRadiusM h n : ℂ) ∧ x = ‖β‖}.Finite := by
  refine ((finite_spectrum_map_ofReal (hessenbergM h n)).image norm).subset ?_
  rintro x ⟨β, hβ, _, rfl⟩
  exact ⟨β, hβ, rfl⟩

/-- The subdominant spectral modulus $\mu_n^h$ is always nonnegative. -/
theorem subdominantSpectralModulus_nonneg (h : ℕ → ℝ) (n : ℕ) :
    0 ≤ subdominantSpectralModulus h n := by
  rw [subdominantSpectralModulus_def]
  refine Real.sSup_nonneg ?_
  rintro x ⟨β, _, _, rfl⟩
  exact norm_nonneg β

/-- For every normalized positive sequence $h$ and every $n \ge 2$, the subdominant spectral modulus
satisfies $\mu_n^h < \rho_n^h$. -/
theorem subdominantSpectralModulus_lt_spectralRadiusM {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h)
    {n : ℕ} (hn : 2 ≤ n) :
    subdominantSpectralModulus h n < spectralRadiusM h n := by
  classical
  obtain ⟨_, hr_pos, _, _, hspec, _, _⟩ := hessenbergM_perronFrobenius hh hn
  rw [subdominantSpectralModulus_def]
  set S : Set ℝ := {x : ℝ | ∃ β : ℂ, β ∈ spectrum ℂ ((hessenbergM h n).map Complex.ofReal) ∧
    β ≠ (spectralRadiusM h n : ℂ) ∧ x = ‖β‖}
  by_cases hne : S.Nonempty
  · have hfin := finite_subdominantNormSet h n
    let T : Finset ℝ := hfin.toFinset
    have hTne : T.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hne
      exact ⟨x₀, hfin.mem_toFinset.mpr hx₀⟩
    have hmax_mem : T.max' hTne ∈ S := hfin.mem_toFinset.mp (Finset.max'_mem T hTne)
    have hsSup_eq : sSup S = T.max' hTne := by
      refine le_antisymm ?_ ?_
      · exact csSup_le hne fun x hx ↦ Finset.le_max' T x (hfin.mem_toFinset.mpr hx)
      · exact le_csSup hfin.bddAbove hmax_mem
    obtain ⟨β, hβ, hneβ, heq⟩ := hmax_mem
    rw [hsSup_eq, heq]
    exact hspec β hβ hneβ
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hS0, Real.sSup_empty]
    exact hr_pos

/-- **Section 9.2 (`\spektral_n^h > 0`)**: For every normalized positive sequence $h$ and every
$n \ge 2$, the relative spectral gap $\Delta_n^h = 1 - \mu_n^h / \rho_n^h$ is strictly positive. -/
theorem spectralGap_pos {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) {n : ℕ} (hn : 2 ≤ n) :
    0 < spectralGap h n := by
  rw [spectralGap_def, sub_pos, div_lt_one (spectralRadiusM_pos hh hn)]
  exact subdominantSpectralModulus_lt_spectralRadiusM hh hn

/-- The relative spectral gap always satisfies $\Delta_n^h \le 1$. -/
theorem spectralGap_le_one (h : ℕ → ℝ) (n : ℕ) : spectralGap h n ≤ 1 := by
  rw [spectralGap_def]
  have hdiv : 0 ≤ subdominantSpectralModulus h n / spectralRadiusM h n :=
    div_nonneg (subdominantSpectralModulus_nonneg h n) (spectralRadiusM_nonneg h n)
  linarith

/-- At $n = 2$, $M_2^h$ is the $1 \times 1$ matrix $(3)$, so $\rho_2^h = 3$, $\mu_2^h = 0$, and
$\Delta_2^h = 1$. -/
theorem spectralRadiusM_two {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) :
    spectralRadiusM h 2 = 3 := by
  obtain ⟨_, _, _, hmultC, _, _, _⟩ := hessenbergM_perronFrobenius hh (le_refl 2)
  have hmap : (hessenbergM h 2).map Complex.ofReal =
      (hessenbergM h 2).map (algebraMap ℝ ℂ) := rfl
  have hroot :
      ((hessenbergM h 2).map Complex.ofReal).charpoly.IsRoot (spectralRadiusM h 2 : ℂ) := by
    rw [hmap, Matrix.charpoly_map, ← Polynomial.rootMultiplicity_pos
      ((hessenbergM h 2).charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero, hmultC]
    exact one_pos
  have hchar : ((hessenbergM h 2).map Complex.ofReal).charpoly =
      Polynomial.X - Polynomial.C (3 : ℂ) := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    simp [hessenbergM_apply, hh.one]
  rw [hchar, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hroot
  exact_mod_cast hroot

/-- At $n = 2$, the subdominant spectral modulus vanishes: $\mu_2^h = 0$. -/
theorem subdominantSpectralModulus_two {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) :
    subdominantSpectralModulus h 2 = 0 := by
  rw [subdominantSpectralModulus_def]
  have hS0 : {x : ℝ | ∃ β : ℂ, β ∈ spectrum ℂ ((hessenbergM h 2).map Complex.ofReal) ∧
      β ≠ (spectralRadiusM h 2 : ℂ) ∧ x = ‖β‖} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro β hβ hne _
    apply hne
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly, Matrix.det_fin_one,
      Matrix.charmatrix_apply_eq] at hβ
    have hβ' : β = (3 : ℂ) := by
      simpa [hessenbergM_apply, hh.one, sub_eq_zero] using hβ
    rw [hβ', spectralRadiusM_two hh]
    norm_num
  rw [hS0, Real.sSup_empty]

/-- At $n = 2$, the relative spectral gap equals $1$. -/
theorem spectralGap_two {h : ℕ → ℝ} (hh : IsNormalizedPosSeq h) :
    spectralGap h 2 = 1 := by
  rw [spectralGap_def, subdominantSpectralModulus_two hh, zero_div, sub_zero]

end Papers.arxiv_2606_15394

end
