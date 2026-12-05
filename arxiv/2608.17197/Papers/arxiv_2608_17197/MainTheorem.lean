module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Reno S. Cantuba, "Sufficient
   Conditions for Strong Natural Boundaries involving Lacunary Sequences", arXiv:2608.17197,
   https://arxiv.org/abs/2608.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17197.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2608_17197.BoundedCoeffs
import Papers.arxiv_2608_17197.FactorialHarmonicDensity
import Papers.arxiv_2608_17197.HarmonicGap

/-!
# Main Strong Natural Boundary Theorem and Sharpness Examples

Formalizes the sound zero-harmonic-density branch of the main theorem and the sharpness examples
from Section 6 (`\label{ThmSec}`, `main.tex:298-300`) of `arXiv:2608.17197`, together with the
`limsup` characterization of `HasZeroSetDensity`:

* `hasStrongNaturalBoundary_of_hasZeroHarmonicDensity` and
  `hasClassicalNaturalBoundary_of_hasZeroHarmonicDensity`: if `(n_k)` has zero harmonic density and
  `(a_k)` is unbounded, then `Circle` is a strong (hence classical) natural boundary of
  `seriesEval a n`.
* `hasZeroSetDensity_iff_limsup_eq_zero`: equivalence between `HasZeroSetDensity n` and the
  `Filter.limsup = 0` formulation in Section 5 (`main.tex:281`).
* Sharpness example 1 (`linearSeqCoeff`, `linearSeqExp`, `main.tex:300`): $a_k = k = n_k$ has
  unbounded coefficients, neither zero harmonic density nor zero density, `-1` as a regular (hence
  weak regular) point, and therefore no strong natural boundary.
* Sharpness example 2 (`breuerSimonCoeff`, `factorialExp`, `main.tex:300`):
  $f(z) = \sum_{m=1}^\infty z^{m!} / (m!)^m$ has bounded coefficients, both zero harmonic density
  and zero density, every point of `Circle` weak regular, and no strong natural boundary.

## Source correspondence

* `main.tex` (`arXiv:2608.17197`):
  * Section 5 (`\label{GapSec}`, `main.tex:281`): `hasZeroSetDensity_iff_limsup_eq_zero`.
  * Section 6 (`\label{ThmSec}`, `main.tex:298-299`, zero-harmonic-density branch):
    `hasStrongNaturalBoundary_of_hasZeroHarmonicDensity`,
    `hasClassicalNaturalBoundary_of_hasZeroHarmonicDensity`.
  * Section 6 (`\label{ThmSec}`, `main.tex:300`): `linearSeq_*` and `breuerSimon_*` sharpness
    examples.

## Formalization Notes

The literal Section 6 `Theorem` (`main.tex:298-299`) also includes a zero-density disjunct, which
is refuted under all standing hypotheses by `mainTheorem_literal_refuted` in
`Papers/arxiv_2608_17197/ZeroDensityCounterexample.lean`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_17197

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

/-! ### Main strong natural boundary theorem under zero harmonic density -/

/-- **Main theorem (zero-harmonic-density branch)**: if `(n_k)` is strictly increasing with zero
harmonic density, `seriesEval a n` converges on the open unit disc, and the coefficients `(a_k)`
are unbounded, then `Circle` is a strong natural boundary of `seriesEval a n`. -/
theorem hasStrongNaturalBoundary_of_hasZeroHarmonicDensity
    {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    (hzhd : HasZeroHarmonicDensity n)
    (hunbdd : ¬ BddAbove (Set.range fun k : ℕ ↦ ‖a k‖)) :
    HasStrongNaturalBoundary a n := by
  rw [hasStrongNaturalBoundary_def]
  intro w₀ hw₀
  have h1 : IsWeakRegularPoint (rotatedCoeff a n w₀) n 1 :=
    isWeakRegularPoint_iff_rotatedCoeff.mp hw₀
  have hconv' : HasUnitDiscConvergence (rotatedCoeff a n w₀) n :=
    hasUnitDiscConvergence_rotatedCoeff hconv w₀
  have hall : ∀ w : Circle, IsWeakRegularPoint (rotatedCoeff a n w₀) n w :=
    forall_isWeakRegularPoint_of_hasZeroHarmonicDensity hn hconv' hzhd h1
  have hbdd' : BddAbove (Set.range fun k : ℕ ↦ ‖rotatedCoeff a n w₀ k‖) :=
    bddAbove_norm_coeff_of_forall_isWeakRegularPoint hn hconv' hall
  apply hunbdd
  simpa only [norm_rotatedCoeff] using hbdd'

/-- Under the hypotheses of `hasStrongNaturalBoundary_of_hasZeroHarmonicDensity`, `Circle` is also
a classical natural boundary of `seriesEval a n`. -/
theorem hasClassicalNaturalBoundary_of_hasZeroHarmonicDensity
    {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    (hzhd : HasZeroHarmonicDensity n)
    (hunbdd : ¬ BddAbove (Set.range fun k : ℕ ↦ ‖a k‖)) :
    HasClassicalNaturalBoundary a n :=
  hasClassicalNaturalBoundary_of_hasStrongNaturalBoundary hn hconv
    (hasStrongNaturalBoundary_of_hasZeroHarmonicDensity hn hconv hzhd hunbdd)

/-! ### `limsup` equivalence for symmetric set density -/

/-- `HasZeroSetDensity n` is equivalent to the `Filter.limsup = 0` formulation for the symmetric
counting ratio `|range n ∩ [-N, N]| / (2N + 1)`. -/
theorem hasZeroSetDensity_iff_limsup_eq_zero (n : ℕ → ℕ) :
    HasZeroSetDensity n ↔
      Filter.limsup
        (fun N : ℕ ↦
          ((by classical exact
              ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
                fun m ↦ ∃ k : ℕ, (n k : ℤ) = m).card : ℕ) : ℝ) /
            ((2 * N + 1 : ℕ) : ℝ))
        atTop = 0 := by
  classical
  let f : ℕ → ℝ := fun N ↦
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
        fun m ↦ ∃ k : ℕ, (n k : ℤ) = m).card : ℝ) /
      ((2 * N + 1 : ℕ) : ℝ)
  have hf_nonneg : ∀ N : ℕ, 0 ≤ f N := fun N ↦ by dsimp only [f]; positivity
  have hf_le_one : ∀ N : ℕ, f N ≤ 1 := fun N ↦ by
    dsimp only [f]
    have hcard :
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
            fun m ↦ ∃ k : ℕ, (n k : ℤ) = m).card ≤
          (Finset.Icc (-(N : ℤ)) (N : ℤ)).card :=
      Finset.card_filter_le _ _
    have hicc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    have hle :
        (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
            fun m ↦ ∃ k : ℕ, (n k : ℤ) = m).card : ℝ) ≤
          ((2 * N + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard.trans_eq hicc
    have hden : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
    exact (div_le_one hden).mpr hle
  have hbd_above : IsBoundedUnder (· ≤ ·) atTop f := Filter.isBoundedUnder_of ⟨1, hf_le_one⟩
  have hbd_below : IsBoundedUnder (· ≥ ·) atTop f := Filter.isBoundedUnder_of ⟨0, hf_nonneg⟩
  rw [hasZeroSetDensity_def]
  change Tendsto f atTop (𝓝 0) ↔ Filter.limsup f atTop = 0
  constructor
  · intro h
    exact h.limsup_eq
  · intro hsup
    have h0_le_inf : (0 : ℝ) ≤ Filter.liminf f atTop :=
      Filter.le_liminf_of_le hbd_above.isCoboundedUnder_flip (Eventually.of_forall hf_nonneg)
    exact tendsto_of_le_liminf_of_limsup_le h0_le_inf hsup.le hbd_above hbd_below

/-! ### Sharpness example 1: `a_k = k = n_k` -/

/-- Coefficients `a_k = k + 1` (0-indexed) of the sharpness example `∑ (k + 1) z^{k + 1}`. -/
def linearSeqCoeff (k : ℕ) : ℂ :=
  ((k + 1 : ℕ) : ℂ)

/-- Definitional unfolding of `linearSeqCoeff`. -/
theorem linearSeqCoeff_def (k : ℕ) : linearSeqCoeff k = ((k + 1 : ℕ) : ℂ) := by
  rw [linearSeqCoeff]

/-- Pointwise evaluation formula for `linearSeqCoeff`. -/
@[simp]
theorem linearSeqCoeff_apply (k : ℕ) : linearSeqCoeff k = ((k + 1 : ℕ) : ℂ) := by
  rw [linearSeqCoeff]

/-- Exponents `n_k = k + 1` (0-indexed) of the sharpness example `∑ (k + 1) z^{k + 1}`. -/
def linearSeqExp (k : ℕ) : ℕ :=
  k + 1

/-- Definitional unfolding of `linearSeqExp`. -/
theorem linearSeqExp_def (k : ℕ) : linearSeqExp k = k + 1 := by
  rw [linearSeqExp]

/-- Pointwise evaluation formula for `linearSeqExp`. -/
@[simp]
theorem linearSeqExp_apply (k : ℕ) : linearSeqExp k = k + 1 := by
  rw [linearSeqExp]

/-- The exponent sequence `linearSeqExp` is strictly increasing. -/
theorem linearSeqExp_strictMono : StrictMono linearSeqExp :=
  fun _ _ h ↦ Nat.add_lt_add_right h 1

/-- Every exponent `linearSeqExp k` is strictly positive. -/
theorem linearSeqExp_pos (k : ℕ) : 0 < linearSeqExp k :=
  Nat.succ_pos k

private theorem hasSum_linearSeq {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ linearSeqCoeff k * z ^ linearSeqExp k) (z / (1 - z) ^ 2) := by
  have hw := hasSum_coe_mul_geometric_of_norm_lt_one hz
  have hshift :
      HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * z ^ (k + 1)) (z / (1 - z) ^ 2) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hw
    simpa using hs
  refine hshift.congr_fun fun k ↦ ?_
  rw [linearSeqCoeff_apply, linearSeqExp_apply]

/-- The series `∑ (k + 1) z^{k + 1}` converges on the open unit disc. -/
theorem linearSeqCoeff_hasUnitDiscConvergence :
    HasUnitDiscConvergence linearSeqCoeff linearSeqExp :=
  hasUnitDiscConvergence_iff.mpr fun _ hz ↦ (hasSum_linearSeq hz).summable

/-- On the open unit disc, `seriesEval linearSeqCoeff linearSeqExp z = z / (1 - z)^2`. -/
theorem linearSeq_seriesEval_eq {z : ℂ} (hz : ‖z‖ < 1) :
    seriesEval linearSeqCoeff linearSeqExp z = z / (1 - z) ^ 2 := by
  rw [seriesEval_def]
  exact (hasSum_linearSeq hz).tsum_eq

/-- The coefficients `linearSeqCoeff` are unbounded. -/
theorem linearSeqCoeff_unbounded :
    ¬ BddAbove (Set.range fun k : ℕ ↦ ‖linearSeqCoeff k‖) := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hle : ‖linearSeqCoeff k‖ ≤ C := hC ⟨k, rfl⟩
  have hval : ‖linearSeqCoeff k‖ = ((k + 1 : ℕ) : ℝ) := by
    rw [linearSeqCoeff_apply, Complex.norm_natCast]
  have hk' : C < ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  linarith

/-- The exponent sequence `linearSeqExp` does not have zero density. -/
theorem linearSeqExp_not_hasZeroDensity : ¬ HasZeroDensity linearSeqExp := by
  rw [hasZeroDensity_def]
  intro h
  have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (linearSeqExp k : ℝ)) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext k
    rw [linearSeqExp_apply, div_self (by positivity)]
  rw [heq] at h
  have h10 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique (a := (1 : ℝ)) (b := (0 : ℝ)) tendsto_const_nhds h
  norm_num at h10

/-- `-1 : Circle` is a classical regular point of `seriesEval linearSeqCoeff linearSeqExp`. -/
theorem linearSeq_isRegularPoint_neg_one :
    IsRegularPoint linearSeqCoeff linearSeqExp (-1) := by
  rw [isRegularPoint_def]
  refine ⟨1, one_pos, fun z ↦ z / (1 - z) ^ 2, ?_, ?_⟩
  · refine analyticOnNhd_id.div ((analyticOnNhd_const.sub analyticOnNhd_id).pow 2) fun z hz ↦ ?_
    rw [Metric.mem_ball, Circle.coe_neg, Circle.coe_one, dist_eq_norm] at hz
    intro hzero
    have h1z : 1 - z = 0 := sq_eq_zero_iff.mp hzero
    have hz1 : z = 1 := (sub_eq_zero.mp h1z).symm
    rw [hz1] at hz
    norm_num at hz
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
    exact (linearSeq_seriesEval_eq hz1).symm

/-- `-1 : Circle` is a weak regular point of `seriesEval linearSeqCoeff linearSeqExp`. -/
theorem linearSeq_isWeakRegularPoint_neg_one :
    IsWeakRegularPoint linearSeqCoeff linearSeqExp (-1) :=
  isWeakRegularPoint_of_isRegularPoint linearSeqExp_strictMono
    linearSeqCoeff_hasUnitDiscConvergence linearSeq_isRegularPoint_neg_one

/-- `Circle` is not a strong natural boundary of `seriesEval linearSeqCoeff linearSeqExp`. -/
theorem linearSeq_not_hasStrongNaturalBoundary :
    ¬ HasStrongNaturalBoundary linearSeqCoeff linearSeqExp := by
  rw [hasStrongNaturalBoundary_def]
  exact fun h ↦ h (-1) linearSeq_isWeakRegularPoint_neg_one

/-- The exponent sequence `linearSeqExp` does not have zero harmonic density. -/
theorem linearSeqExp_not_hasZeroHarmonicDensity : ¬ HasZeroHarmonicDensity linearSeqExp :=
  fun hzhd ↦ linearSeq_not_hasStrongNaturalBoundary
    (hasStrongNaturalBoundary_of_hasZeroHarmonicDensity linearSeqExp_strictMono
      linearSeqCoeff_hasUnitDiscConvergence hzhd linearSeqCoeff_unbounded)

/-! ### Sharpness example 2: `∑ z^{m!} / (m!)^m` -/

/-- Coefficients `a_k = ((k + 1)! ^ (k + 1))⁻¹` (0-indexed) of the bounded-coefficient example
`∑_{m=1}^\infty z^{m!} / (m!)^m`. -/
def breuerSimonCoeff (k : ℕ) : ℂ :=
  ((Nat.factorial (k + 1) : ℂ) ^ (k + 1))⁻¹

/-- Definitional unfolding of `breuerSimonCoeff`. -/
theorem breuerSimonCoeff_def (k : ℕ) :
    breuerSimonCoeff k = ((Nat.factorial (k + 1) : ℂ) ^ (k + 1))⁻¹ := by
  rw [breuerSimonCoeff]

/-- Pointwise evaluation formula for `breuerSimonCoeff`. -/
@[simp]
theorem breuerSimonCoeff_apply (k : ℕ) :
    breuerSimonCoeff k = ((Nat.factorial (k + 1) : ℂ) ^ (k + 1))⁻¹ := by
  rw [breuerSimonCoeff]

/-- Exponents `n_k = (k + 1)!` (0-indexed) of the factorial lacunary series. -/
def factorialExp (k : ℕ) : ℕ :=
  Nat.factorial (k + 1)

/-- Definitional unfolding of `factorialExp`. -/
theorem factorialExp_def (k : ℕ) : factorialExp k = Nat.factorial (k + 1) := by
  rw [factorialExp]

/-- Pointwise evaluation formula for `factorialExp`. -/
@[simp]
theorem factorialExp_apply (k : ℕ) : factorialExp k = Nat.factorial (k + 1) := by
  rw [factorialExp]

/-- The factorial exponent sequence `factorialExp` is strictly increasing. -/
theorem factorialExp_strictMono : StrictMono factorialExp := by
  intro i j hij
  rw [factorialExp_apply, factorialExp_apply]
  exact factorialSeq_strictMono hij

/-- Every exponent `factorialExp k` is strictly positive. -/
theorem factorialExp_pos (k : ℕ) : 0 < factorialExp k :=
  Nat.factorial_pos (k + 1)

/-- The factorial exponent sequence `factorialExp` has zero harmonic density. -/
theorem factorialExp_hasZeroHarmonicDensity : HasZeroHarmonicDensity factorialExp := by
  rw [hasZeroHarmonicDensity_def]
  simp_rw [factorialExp_apply]
  exact (hasZeroHarmonicDensity_def (fun k : ℕ ↦ Nat.factorial (k + 1))).mp
    factorial_hasZeroHarmonicDensity

/-- The factorial exponent sequence `factorialExp` has zero density. -/
theorem factorialExp_hasZeroDensity : HasZeroDensity factorialExp := by
  rw [hasZeroDensity_def]
  have hfac_top : Tendsto (fun k : ℕ ↦ (Nat.factorial k : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun M ↦ ?_)
    exact ⟨M, fun k hk ↦ hk.trans (Nat.self_le_factorial k)⟩
  have hdom : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (Nat.factorial k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hfac_top
  refine hdom.congr fun k ↦ ?_
  rw [factorialExp_apply, Nat.factorial_succ]
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hk_ne, hfac_ne]

private theorem norm_breuerSimonCoeff_le_half_pow (k : ℕ) :
    ‖breuerSimonCoeff k‖ ≤ (1 / 2 : ℝ) ^ k := by
  rw [breuerSimonCoeff_apply, norm_inv, norm_pow, Complex.norm_natCast]
  cases k with
  | zero => norm_num
  | succ m =>
    have h2_le : 2 ≤ Nat.factorial (m + 2) := by
      have := Nat.self_le_factorial (m + 2)
      omega
    have hpow : 2 ^ (m + 1) ≤ (Nat.factorial (m + 2)) ^ (m + 2) := by
      have h1 : 2 ^ (m + 1) ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact h1.trans (Nat.pow_le_pow_left h2_le (m + 2))
    have hpowR : (2 : ℝ) ^ (m + 1) ≤ ((Nat.factorial (m + 2) : ℝ) ^ (m + 2)) := by
      exact_mod_cast hpow
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    rw [one_div, inv_pow]
    exact inv_anti₀ hpos hpowR

/-- The coefficients `breuerSimonCoeff` are bounded above (by `1`). -/
theorem breuerSimonCoeff_bddAbove :
    BddAbove (Set.range fun k : ℕ ↦ ‖breuerSimonCoeff k‖) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (norm_breuerSimonCoeff_le_half_pow k).trans (pow_le_one₀ (by norm_num) (by norm_num))

/-- The series `∑ z^{m!} / (m!)^m` converges on the open unit disc. -/
theorem breuerSimonCoeff_hasUnitDiscConvergence :
    HasUnitDiscConvergence breuerSimonCoeff factorialExp := by
  rw [hasUnitDiscConvergence_iff]
  intro z hz
  have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [norm_mul, norm_pow]
  have hzpow : ‖z‖ ^ factorialExp k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
  calc ‖breuerSimonCoeff k‖ * ‖z‖ ^ factorialExp k
      ≤ ‖breuerSimonCoeff k‖ * 1 := mul_le_mul_of_nonneg_left hzpow (norm_nonneg _)
    _ = ‖breuerSimonCoeff k‖ := mul_one _
    _ ≤ (1 / 2 : ℝ) ^ k := norm_breuerSimonCoeff_le_half_pow k

/-- Every point `w : Circle` is a weak regular point of `∑ z^{m!} / (m!)^m`. -/
theorem breuerSimon_isWeakRegularPoint (w : Circle) :
    IsWeakRegularPoint breuerSimonCoeff factorialExp w := by
  rw [isWeakRegularPoint_iff]
  refine ⟨1, one_pos, 2, fun r hr0 hr1 ↦ ?_⟩
  have hcont : Continuous fun u : Circle ↦
      ‖seriesEval breuerSimonCoeff factorialExp ((r : ℂ) * (u : ℂ))‖ := by
    refine ((continuousOn_seriesEval factorialExp_strictMono
      breuerSimonCoeff_hasUnitDiscConvergence).comp_continuous
      (by fun_prop : Continuous fun u : Circle ↦ (r : ℂ) * (u : ℂ)) fun u ↦ ?_).norm
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
    exact hr1
  have hint : Integrable
      (fun u : Circle ↦ ‖seriesEval breuerSimonCoeff factorialExp ((r : ℂ) * (u : ℂ))‖)
      (TauCeti.haarProb Circle) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbd : ∀ u ∈ circleArc w 1,
      ‖seriesEval breuerSimonCoeff factorialExp ((r : ℂ) * (u : ℂ))‖ ≤ 2 := fun u _ ↦ by
    rw [seriesEval_def]
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hterm : ∀ k : ℕ,
        ‖breuerSimonCoeff k * ((r : ℂ) * (u : ℂ)) ^ factorialExp k‖ ≤ (1 / 2 : ℝ) ^ k := by
      intro k
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Circle.norm_coe, mul_one]
      have hrpow : r ^ factorialExp k ≤ 1 := pow_le_one₀ hr0.le hr1.le
      calc ‖breuerSimonCoeff k‖ * r ^ factorialExp k
          ≤ ‖breuerSimonCoeff k‖ * 1 := mul_le_mul_of_nonneg_left hrpow (norm_nonneg _)
        _ = ‖breuerSimonCoeff k‖ := mul_one _
        _ ≤ (1 / 2 : ℝ) ^ k := norm_breuerSimonCoeff_le_half_pow k
    have hsum_norm : Summable fun k : ℕ ↦
        ‖breuerSimonCoeff k * ((r : ℂ) * (u : ℂ)) ^ factorialExp k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
    have htsum_two : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hterm hgeom).trans_eq htsum_two)
  refine (MeasureTheory.setIntegral_mono_on hint.integrableOn
    (integrable_const (2 : ℝ)).integrableOn (isOpen_circleArc w 1).measurableSet hbd).trans ?_
  rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  have hmeas_le : (TauCeti.haarProb Circle).real (circleArc w 1) ≤ 1 := measureReal_le_one
  linarith

/-- `Circle` is not a strong natural boundary of `∑ z^{m!} / (m!)^m`, despite `(m!)` having
both zero harmonic density and zero density. -/
theorem breuerSimon_not_hasStrongNaturalBoundary :
    ¬ HasStrongNaturalBoundary breuerSimonCoeff factorialExp := by
  rw [hasStrongNaturalBoundary_def]
  exact fun h ↦ h 1 (breuerSimon_isWeakRegularPoint 1)

end

end Papers.arxiv_2608_17197
