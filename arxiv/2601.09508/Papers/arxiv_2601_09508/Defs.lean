module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Peyen, "Oracle-free Boltzmann Sampling
   for Powersets", arXiv:2601.09508 (v3), https://arxiv.org/abs/2601.09508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Core Definitions for Boltzmann Powersets and Occupancy Models

This module formalizes Section 1 (Equations (1)–(2)) and Section 2 (Definitions 1–3,
Equations (3)–(6)) of Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets*
(`arXiv:2601.09508v3`).

## Main declarations

* `Papers.arxiv_2601_09508.combGenFun`,
  `Papers.arxiv_2601_09508.boltzmannWeight`,
  `Papers.arxiv_2601_09508.boltzmannExpectedSize`,
  `Papers.arxiv_2601_09508.combGenFunDerivSeries`,
  `Papers.arxiv_2601_09508.boltzmannExpectedSize_eq_mul_combGenFunDerivSeries_div`,
  `Papers.arxiv_2601_09508.boltzmannExpectedSize_eq_mul_deriv_div`:
  general Boltzmann distribution and expected-size calibration formula (Equations (1)–(2)).
* `Papers.arxiv_2601_09508.combLevelSet`,
  `Papers.arxiv_2601_09508.combCountingSeq`,
  `Papers.arxiv_2601_09508.powersetSize`,
  `Papers.arxiv_2601_09508.powersetLogGenFun`,
  `Papers.arxiv_2601_09508.powersetGenFun`,
  `Papers.arxiv_2601_09508.powersetBoltzmannPMF`,
  `Papers.arxiv_2601_09508.powersetGenFun_eq_tprod`,
  `Papers.arxiv_2601_09508.powersetLogGenFun_eq_tsum_combCountingSeq`,
  `Papers.arxiv_2601_09508.prod_powerset_bern_eq_powersetBoltzmannPMF`:
  combinatorial level sets, counting sequence, and powerset Boltzmann generating functions
  (Definition 1, Equation (3)).
* `Papers.arxiv_2601_09508.occupancyMult`,
  `Papers.arxiv_2601_09508.occupancyInd`,
  `Papers.arxiv_2601_09508.occupancyFinset`,
  `Papers.arxiv_2601_09508.IsOccupancyModel`,
  `Papers.arxiv_2601_09508.DiscreteBox`,
  `Papers.arxiv_2601_09508.DiscreteDrawSeq`,
  `Papers.arxiv_2601_09508.OccupancySpace`,
  `Papers.arxiv_2601_09508.occupancyPMF`:
  random occupancy multiplicities, truncated `0`–`1` indicators, realized finite subset,
  occupancy model specification, and canonical sample space types (Definitions 2–3,
  Equations (4)–(6)).

## Source correspondence

* Section 1, Equation (1) (`main.tex`, lines 60–62) ↔ `combGenFun`, `boltzmannWeight`,
  `tsum_boltzmannWeight_eq_one`.
* Section 1, Equation (2) (`main.tex`, lines 64–66) ↔ `boltzmannExpectedSize`,
  `boltzmannExpectedSize_eq_mul_combGenFunDerivSeries_div`,
  `boltzmannExpectedSize_eq_mul_deriv_div`.
* Section 2, Definition 1, Equation (3) (`main.tex`, lines 76–81, 196–198) ↔
  `combLevelSet`, `combCountingSeq`, `powersetSize`, `powersetLogGenFun`,
  `powersetGenFun`, `powersetGenFun_eq_tprod`, `powersetBoltzmannPMF`.
* Section 2, Definition 2, Equations (4)–(5) (`main.tex`, lines 82–91) ↔
  `occupancyMult`, `IsOccupancyModel`, `DiscreteBox`, `OccupancySpace`.
* Section 2, Definition 3, Equation (6) (`main.tex`, lines 93–98) ↔
  `occupancyInd`, `occupancyFinset`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09508

/-! ### Section 1: General Boltzmann distribution on a combinatorial structure -/

section GeneralBoltzmann

variable {C : Type*}

/-- The ordinary generating function `C(z) = ∑' γ : C, z ^ N γ` of a combinatorial class `C`
endowed with size function `N : C → ℕ`. -/
def combGenFun (N : C → ℕ) (z : ℝ) : ℝ :=
  ∑' γ : C, z ^ N γ

theorem combGenFun_def (N : C → ℕ) (z : ℝ) :
    combGenFun N z = ∑' γ : C, z ^ N γ := (rfl)

/-- For `0 ≤ z`, the generating function `combGenFun N z` is nonnegative. -/
theorem combGenFun_nonneg (N : C → ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ combGenFun N z :=
  tsum_nonneg fun γ ↦ pow_nonneg hz (N γ)

/-- The Boltzmann probability weight `ℙ(γ) = z ^ N(γ) / C(z)` of an object `γ : C` at parameter
`z`. -/
def boltzmannWeight (N : C → ℕ) (z : ℝ) (γ : C) : ℝ :=
  z ^ N γ / combGenFun N z

theorem boltzmannWeight_def (N : C → ℕ) (z : ℝ) (γ : C) :
    boltzmannWeight N z γ = z ^ N γ / combGenFun N z := (rfl)

/-- For `0 ≤ z`, every Boltzmann weight `boltzmannWeight N z γ` is nonnegative. -/
theorem boltzmannWeight_nonneg (N : C → ℕ) {z : ℝ} (hz : 0 ≤ z) (γ : C) :
    0 ≤ boltzmannWeight N z γ :=
  div_nonneg (pow_nonneg hz (N γ)) (combGenFun_nonneg N hz)

/-- When the generating series is summable and `combGenFun N z ≠ 0`, the Boltzmann weights have
total sum `1`. -/
theorem hasSum_boltzmannWeight_eq_one (N : C → ℕ) {z : ℝ}
    (hsum : Summable (fun γ : C ↦ z ^ N γ)) (hC : combGenFun N z ≠ 0) :
    HasSum (boltzmannWeight N z) 1 := by
  have h1 : HasSum (fun γ : C ↦ z ^ N γ / combGenFun N z)
      (combGenFun N z / combGenFun N z) :=
    hsum.hasSum.div_const (combGenFun N z)
  rwa [div_self hC] at h1

/-- When the generating series is summable and `combGenFun N z ≠ 0`, the Boltzmann weights sum
to `1`. -/
theorem tsum_boltzmannWeight_eq_one (N : C → ℕ) {z : ℝ}
    (hsum : Summable (fun γ : C ↦ z ^ N γ)) (hC : combGenFun N z ≠ 0) :
    ∑' γ : C, boltzmannWeight N z γ = 1 :=
  (hasSum_boltzmannWeight_eq_one N hsum hC).tsum_eq

/-- The expected size `𝔼(N) = ∑' γ : C, N(γ) * ℙ(γ)` under the Boltzmann distribution at
parameter `z`. -/
def boltzmannExpectedSize (N : C → ℕ) (z : ℝ) : ℝ :=
  ∑' γ : C, (N γ : ℝ) * boltzmannWeight N z γ

theorem boltzmannExpectedSize_def (N : C → ℕ) (z : ℝ) :
    boltzmannExpectedSize N z = ∑' γ : C, (N γ : ℝ) * boltzmannWeight N z γ := (rfl)

/-- The formal termwise derivative series `C'(z) = ∑' γ : C, N(γ) * z ^ (N(γ) - 1)` of the
ordinary generating function `combGenFun N`. -/
def combGenFunDerivSeries (N : C → ℕ) (z : ℝ) : ℝ :=
  ∑' γ : C, (N γ : ℝ) * z ^ (N γ - 1)

theorem combGenFunDerivSeries_def (N : C → ℕ) (z : ℝ) :
    combGenFunDerivSeries N z = ∑' γ : C, (N γ : ℝ) * z ^ (N γ - 1) := (rfl)

private lemma natCast_mul_pow_eq_mul_pow_sub_one (n : ℕ) (z : ℝ) :
    (n : ℝ) * z ^ n = z * ((n : ℝ) * z ^ (n - 1)) := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- When the derivative series `∑' γ, N(γ) * z ^ (N(γ) - 1)` is summable, the Boltzmann
expected-size series `∑' γ, N(γ) * boltzmannWeight N z γ` is summable. -/
theorem summable_mul_boltzmannWeight (N : C → ℕ) {z : ℝ}
    (hsum' : Summable (fun γ : C ↦ (N γ : ℝ) * z ^ (N γ - 1))) :
    Summable (fun γ : C ↦ (N γ : ℝ) * boltzmannWeight N z γ) := by
  have hterm : (fun γ : C ↦ (N γ : ℝ) * boltzmannWeight N z γ) =
      fun γ : C ↦ (z / combGenFun N z) * ((N γ : ℝ) * z ^ (N γ - 1)) := by
    funext γ
    rw [boltzmannWeight_def, mul_div_assoc', natCast_mul_pow_eq_mul_pow_sub_one]
    ring
  rw [hterm]
  exact hsum'.mul_left (z / combGenFun N z)

/-- When `C` is nonempty, `0 < z`, and `∑' γ, z ^ N γ` is summable, `combGenFun N z` is strictly
positive. -/
theorem combGenFun_pos [Nonempty C] (N : C → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun γ : C ↦ z ^ N γ)) :
    0 < combGenFun N z := by
  obtain ⟨γ₀⟩ := ‹Nonempty C›
  rw [combGenFun_def]
  exact lt_of_lt_of_le (pow_pos hz (N γ₀)) (hsum.le_tsum γ₀ fun γ _ ↦ pow_nonneg hz.le (N γ))

/-- When the derivative series is summable, the expected size under the Boltzmann distribution
satisfies the calibration identity `𝔼(N) = z * C'(z) / C(z)` in terms of
`combGenFunDerivSeries N z`. -/
theorem boltzmannExpectedSize_eq_mul_combGenFunDerivSeries_div (N : C → ℕ) {z : ℝ}
    (hsum' : Summable (fun γ : C ↦ (N γ : ℝ) * z ^ (N γ - 1))) :
    boltzmannExpectedSize N z = z * combGenFunDerivSeries N z / combGenFun N z := by
  have hhas : HasSum (fun γ : C ↦ (z / combGenFun N z) * ((N γ : ℝ) * z ^ (N γ - 1)))
      ((z / combGenFun N z) * combGenFunDerivSeries N z) := by
    rw [combGenFunDerivSeries_def]
    exact hsum'.hasSum.mul_left (z / combGenFun N z)
  have hterm : (fun γ : C ↦ (N γ : ℝ) * boltzmannWeight N z γ) =
      fun γ : C ↦ (z / combGenFun N z) * ((N γ : ℝ) * z ^ (N γ - 1)) := by
    funext γ
    rw [boltzmannWeight_def, mul_div_assoc', natCast_mul_pow_eq_mul_pow_sub_one]
    ring
  rw [boltzmannExpectedSize_def, hterm, hhas.tsum_eq]
  ring

/-- If the derivative series is summable and `combGenFun N` has derivative
`combGenFunDerivSeries N z` at `z`, then the expected Boltzmann size is
`𝔼(N) = z * deriv (combGenFun N) z / combGenFun N z`. -/
theorem boltzmannExpectedSize_eq_mul_deriv_div (N : C → ℕ) {z : ℝ}
    (hsum' : Summable (fun γ : C ↦ (N γ : ℝ) * z ^ (N γ - 1)))
    (hderiv : HasDerivAt (combGenFun N) (combGenFunDerivSeries N z) z) :
    boltzmannExpectedSize N z = z * deriv (combGenFun N) z / combGenFun N z := by
  rw [hderiv.deriv, boltzmannExpectedSize_eq_mul_combGenFunDerivSeries_div N hsum']

end GeneralBoltzmann

/-! ### Section 2, Definition 1: Level sets and powerset generating functions -/

section PowersetClass

variable {A : Type*}

/-- The `n`-th level set `𝒜_n = {ℓ ∈ A | N ℓ = n}` of a combinatorial class `A` with size
function `N : A → ℕ`. -/
def combLevelSet (N : A → ℕ) (n : ℕ) : Set A :=
  {ℓ : A | N ℓ = n}

theorem combLevelSet_def (N : A → ℕ) (n : ℕ) :
    combLevelSet N n = {ℓ : A | N ℓ = n} := (rfl)

@[simp, grind =]
theorem mem_combLevelSet_iff (N : A → ℕ) (n : ℕ) (ℓ : A) :
    ℓ ∈ combLevelSet N n ↔ N ℓ = n := Iff.rfl

/-- The counting sequence `a_n = #𝒜_n` giving the cardinality of the `n`-th level set
`combLevelSet N n`. -/
def combCountingSeq (N : A → ℕ) (n : ℕ) : ℕ :=
  (combLevelSet N n).ncard

theorem combCountingSeq_def (N : A → ℕ) (n : ℕ) :
    combCountingSeq N n = (combLevelSet N n).ncard := (rfl)

@[simp]
theorem combCountingSeq_eq_ncard (N : A → ℕ) (n : ℕ) :
    combCountingSeq N n = (combLevelSet N n).ncard := (rfl)

/-- The additive size function `N(γ) = ∑ ℓ ∈ γ, N(ℓ)` on the powerset class `PSet(A) = Finset A`. -/
def powersetSize (N : A → ℕ) (γ : Finset A) : ℕ :=
  ∑ ℓ ∈ γ, N ℓ

theorem powersetSize_def (N : A → ℕ) (γ : Finset A) :
    powersetSize N γ = ∑ ℓ ∈ γ, N ℓ := (rfl)

@[simp]
theorem powersetSize_empty (N : A → ℕ) :
    powersetSize N ∅ = 0 :=
  Finset.sum_empty

@[simp]
theorem powersetSize_singleton (N : A → ℕ) (ℓ : A) :
    powersetSize N {ℓ} = N ℓ := by
  simp [powersetSize_def]

theorem powersetSize_insert [DecidableEq A] (N : A → ℕ) {ℓ : A} {γ : Finset A} (hℓ : ℓ ∉ γ) :
    powersetSize N (insert ℓ γ) = N ℓ + powersetSize N γ :=
  Finset.sum_insert hℓ

theorem powersetSize_union_of_disjoint [DecidableEq A] (N : A → ℕ) {γ₁ γ₂ : Finset A}
    (h : Disjoint γ₁ γ₂) :
    powersetSize N (γ₁ ∪ γ₂) = powersetSize N γ₁ + powersetSize N γ₂ :=
  Finset.sum_union h

/-- The logarithmic generating function `ln C(z) = ∑' ℓ : A, ln (1 + z ^ N(ℓ))` of the powerset
class `PSet(A)` at parameter `z`. -/
def powersetLogGenFun (N : A → ℕ) (z : ℝ) : ℝ :=
  ∑' ℓ : A, Real.log (1 + z ^ N ℓ)

theorem powersetLogGenFun_def (N : A → ℕ) (z : ℝ) :
    powersetLogGenFun N z = ∑' ℓ : A, Real.log (1 + z ^ N ℓ) := (rfl)

/-- For `0 ≤ z`, each logarithmic factor `Real.log (1 + z ^ N ℓ)` is nonnegative, so
`powersetLogGenFun N z ≥ 0`. -/
theorem powersetLogGenFun_nonneg (N : A → ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ powersetLogGenFun N z :=
  tsum_nonneg fun ℓ ↦ Real.log_nonneg (by linarith [pow_nonneg hz (N ℓ)])

/-- The generating function `C(z) = exp (∑' ℓ : A, ln (1 + z ^ N(ℓ))) = ∏' ℓ : A, (1 + z ^ N(ℓ))`
of the powerset class `PSet(A)`. -/
def powersetGenFun (N : A → ℕ) (z : ℝ) : ℝ :=
  Real.exp (powersetLogGenFun N z)

theorem powersetGenFun_def (N : A → ℕ) (z : ℝ) :
    powersetGenFun N z = Real.exp (powersetLogGenFun N z) := (rfl)

theorem powersetGenFun_eq_exp_powersetLogGenFun (N : A → ℕ) (z : ℝ) :
    powersetGenFun N z = Real.exp (powersetLogGenFun N z) := (rfl)

/-- The logarithm of `powersetGenFun N z` is `powersetLogGenFun N z`. -/
@[simp]
theorem log_powersetGenFun (N : A → ℕ) (z : ℝ) :
    Real.log (powersetGenFun N z) = powersetLogGenFun N z :=
  Real.log_exp (powersetLogGenFun N z)

/-- The powerset generating function `powersetGenFun N z` is strictly positive. -/
theorem powersetGenFun_pos (N : A → ℕ) (z : ℝ) :
    0 < powersetGenFun N z :=
  Real.exp_pos (powersetLogGenFun N z)

theorem powersetGenFun_ne_zero (N : A → ℕ) (z : ℝ) :
    powersetGenFun N z ≠ 0 :=
  (powersetGenFun_pos N z).ne'

/-- For `0 ≤ z`, we have `1 ≤ powersetGenFun N z`. -/
theorem one_le_powersetGenFun (N : A → ℕ) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ powersetGenFun N z :=
  Real.one_le_exp (powersetLogGenFun_nonneg N hz)

/-- When the logarithmic series `∑' ℓ : A, Real.log (1 + z ^ N ℓ)` is summable and `0 ≤ z`,
the infinite product `∏' ℓ : A, (1 + z ^ N ℓ)` converges to `powersetGenFun N z`. -/
theorem hasProd_powersetGenFun (N : A → ℕ) {z : ℝ}
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) (hz : 0 ≤ z) :
    HasProd (fun ℓ : A ↦ 1 + z ^ N ℓ) (powersetGenFun N z) := by
  have hexp : HasProd (fun ℓ : A ↦ Real.exp (Real.log (1 + z ^ N ℓ)))
      (powersetGenFun N z) := by
    simpa only [← Real.exp_eq_exp_ℝ, Function.comp_def, ← powersetLogGenFun_def,
      ← powersetGenFun_def] using hsum.hasSum.exp
  have hfg : (fun ℓ : A ↦ Real.exp (Real.log (1 + z ^ N ℓ))) =
      fun ℓ : A ↦ 1 + z ^ N ℓ :=
    funext fun ℓ ↦ Real.exp_log (by linarith [pow_nonneg hz (N ℓ)])
  rwa [hfg] at hexp

/-- When the logarithmic series `∑' ℓ : A, Real.log (1 + z ^ N ℓ)` is summable and `0 ≤ z`,
`powersetGenFun N z` coincides with the infinite product `∏' ℓ : A, (1 + z ^ N ℓ)`. -/
theorem powersetGenFun_eq_tprod (N : A → ℕ) {z : ℝ}
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) (hz : 0 ≤ z) :
    powersetGenFun N z = ∏' ℓ : A, (1 + z ^ N ℓ) :=
  (hasProd_powersetGenFun N hsum hz).tprod_eq.symm

/-- The Boltzmann probability mass function `z ^ N(γ) / C(z)` on `PSet(A) = Finset A`
with additive size `powersetSize N γ` and normalizing constant `powersetGenFun N z`. -/
def powersetBoltzmannPMF (N : A → ℕ) (z : ℝ) (γ : Finset A) : ℝ :=
  z ^ powersetSize N γ / powersetGenFun N z

theorem powersetBoltzmannPMF_def (N : A → ℕ) (z : ℝ) (γ : Finset A) :
    powersetBoltzmannPMF N z γ = z ^ powersetSize N γ / powersetGenFun N z := (rfl)

/-- For `0 ≤ z`, the powerset Boltzmann probability mass function is nonnegative. -/
theorem powersetBoltzmannPMF_nonneg (N : A → ℕ) {z : ℝ} (hz : 0 ≤ z) (γ : Finset A) :
    0 ≤ powersetBoltzmannPMF N z γ :=
  div_nonneg (pow_nonneg hz (powersetSize N γ)) (powersetGenFun_pos N z).le

/-- Grouping `powersetLogGenFun N z` by level sets `combLevelSet N n` expresses the logarithmic
generating function as the level-set series `∑' n : ℕ, a_n * ln (1 + z ^ n)`. -/
theorem powersetLogGenFun_eq_tsum_combCountingSeq (N : A → ℕ) {z : ℝ}
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    powersetLogGenFun N z =
      ∑' n : ℕ, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) := by
  rw [powersetLogGenFun_def]
  have hsum_sigma : Summable (fun p : Σ n : ℕ, {ℓ : A // N ℓ = n} ↦
      Real.log (1 + z ^ N ((Equiv.sigmaFiberEquiv N) p))) :=
    (Equiv.sigmaFiberEquiv N).summable_iff.mpr hsum
  have hsum_fiber : ∀ n : ℕ,
      Summable (fun x : {ℓ : A // N ℓ = n} ↦
        Real.log (1 + z ^ N ((Equiv.sigmaFiberEquiv N) ⟨n, x⟩))) := by
    intro n
    have hF : Finite {ℓ : A // N ℓ = n} := (hfin n).to_subtype
    exact Summable.of_finite
  rw [← (Equiv.sigmaFiberEquiv N).tsum_eq, hsum_sigma.tsum_sigma' hsum_fiber]
  refine tsum_congr fun n ↦ ?_
  have hF : Finite {ℓ : A // N ℓ = n} := (hfin n).to_subtype
  cases nonempty_fintype {ℓ : A // N ℓ = n}
  simp only [tsum_fintype, Equiv.sigmaFiberEquiv_apply]
  have hconst : (∑ x : {ℓ : A // N ℓ = n}, Real.log (1 + z ^ N x.1)) =
      ∑ _x : {ℓ : A // N ℓ = n}, Real.log (1 + z ^ n) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [x.2]
  rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [combCountingSeq_def, combLevelSet_def, Set.ncard_def, ← ENat.card_coe_set_eq]
  have hfin_set : Finite {ℓ : A | N ℓ = n} := hF
  rw [ENat.card_eq_coe_natCard, ENat.toNat_natCast, Nat.card_eq_fintype_card]
  rfl

/-- The product of independent Bernoulli inclusion probabilities `z ^ N(ℓ) / (1 + z ^ N(ℓ))`
for `ℓ ∈ γ` and non-inclusion probabilities `(1 + z ^ N(ℓ))⁻¹` for `ℓ ∉ γ` equals the powerset
Boltzmann probability mass `powersetBoltzmannPMF N z γ = z ^ N(γ) / C(z)`. -/
theorem prod_powerset_bern_eq_powersetBoltzmannPMF (N : A → ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)))
    (γ : Finset A) :
    (∏ ℓ ∈ γ, (z ^ N ℓ / (1 + z ^ N ℓ))) *
      Real.exp (- ∑' ℓ : {x : A // x ∉ γ}, Real.log (1 + z ^ N ℓ.1)) =
      powersetBoltzmannPMF N z γ := by
  classical
  have hpos : ∀ ℓ : A, 0 < 1 + z ^ N ℓ := fun ℓ ↦ by linarith [pow_nonneg hz (N ℓ)]
  have hcompl_eq : (∑' ℓ : ↑(↑γ : Set A)ᶜ, Real.log (1 + z ^ N ℓ.1)) =
      ∑' ℓ : {x : A // x ∉ γ}, Real.log (1 + z ^ N ℓ.1) := by
    refine Equiv.tsum_eq (Equiv.subtypeEquivRight fun x ↦ by simp)
      (fun ℓ : {x : A // x ∉ γ} ↦ Real.log (1 + z ^ N ℓ.1))
  have hsplit : (∑ ℓ ∈ γ, Real.log (1 + z ^ N ℓ)) +
      (∑' ℓ : {x : A // x ∉ γ}, Real.log (1 + z ^ N ℓ.1)) = powersetLogGenFun N z := by
    rw [← hcompl_eq, hsum.sum_add_tsum_compl (s := γ), powersetLogGenFun_def]
  have hcompl : - (∑' ℓ : {x : A // x ∉ γ}, Real.log (1 + z ^ N ℓ.1)) =
      (∑ ℓ ∈ γ, Real.log (1 + z ^ N ℓ)) - powersetLogGenFun N z := by
    linarith
  have hexp_sum : Real.exp (∑ ℓ ∈ γ, Real.log (1 + z ^ N ℓ)) = ∏ ℓ ∈ γ, (1 + z ^ N ℓ) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun ℓ _ ↦ Real.exp_log (hpos ℓ)
  have hprod_ne : (∏ ℓ ∈ γ, (1 + z ^ N ℓ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ (hpos ℓ).ne'
  have hnum : (∏ ℓ ∈ γ, z ^ N ℓ) = z ^ powersetSize N γ := by
    rw [powersetSize_def, Finset.prod_pow_eq_pow_sum]
  rw [hcompl, Real.exp_sub, hexp_sum, ← powersetGenFun_def, Finset.prod_div_distrib, hnum,
    powersetBoltzmannPMF_def, div_mul_div_cancel₀ hprod_ne]

end PowersetClass

/-! ### Section 2, Definitions 2 & 3: Occupancy model, multiplicities, and truncated indicators -/

section OccupancyDefs

variable {Ω A : Type*}

/-- The multiplicity `ν_ℓ(ω) = ∑_{k < M(ω)} 1_{X_k(ω) = ℓ}` of element `ℓ : A` in an occupancy
configuration with random ball count `M : Ω → ℕ` and box draws `X : ℕ → Ω → A`. -/
def occupancyMult (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) : ℕ := by
  classical
  exact ∑ k ∈ Finset.range (M ω), if X k ω = ℓ then 1 else 0

theorem occupancyMult_def [DecidableEq A] (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    occupancyMult M X ℓ ω = ∑ k ∈ Finset.range (M ω), if X k ω = ℓ then 1 else 0 := by
  rw [occupancyMult]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : X k ω = ℓ <;> simp [h]

/-- The truncated `0`–`1` occupancy indicator `ν'_ℓ(ω) ∈ {0, 1}`, equal to `1` when
`occupancyMult M X ℓ ω ≠ 0` and `0` otherwise. -/
def occupancyInd (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) : ℝ :=
  if occupancyMult M X ℓ ω = 0 then 0 else 1

theorem occupancyInd_def (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    occupancyInd M X ℓ ω = if occupancyMult M X ℓ ω = 0 then 0 else 1 := (rfl)

/-- The random finite subset `ν'(ω) ∈ Finset A` of occupied boxes `{X_k(ω) | k < M(ω)}`
obtained by omitting repetitions. -/
def occupancyFinset (M : Ω → ℕ) (X : ℕ → Ω → A) (ω : Ω) : Finset A := by
  classical
  exact (Finset.range (M ω)).image (fun k ↦ X k ω)

theorem occupancyFinset_def [DecidableEq A] (M : Ω → ℕ) (X : ℕ → Ω → A) (ω : Ω) :
    occupancyFinset M X ω = (Finset.range (M ω)).image (fun k ↦ X k ω) := by
  ext a
  simp [occupancyFinset]

/-- The multiplicity `occupancyMult M X ℓ ω` vanishes if and only if none of the first `M ω`
draws equals `ℓ`. -/
@[simp, grind =]
theorem occupancyMult_eq_zero_iff (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    occupancyMult M X ℓ ω = 0 ↔ ∀ k < M ω, X k ω ≠ ℓ := by
  classical
  rw [occupancyMult_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_range, ite_eq_right_iff, one_ne_zero, imp_false]

/-- The multiplicity `occupancyMult M X ℓ ω` is nonzero if and only if some draw `k < M ω`
lands in box `ℓ`. -/
theorem occupancyMult_ne_zero_iff (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    occupancyMult M X ℓ ω ≠ 0 ↔ ∃ k < M ω, X k ω = ℓ := by
  rw [Ne, occupancyMult_eq_zero_iff]
  push Not
  rfl

/-- An element `ℓ` belongs to the realized finite subset `occupancyFinset M X ω` if and only if
its occupancy multiplicity is nonzero. -/
@[simp, grind =]
theorem mem_occupancyFinset_iff (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    ℓ ∈ occupancyFinset M X ω ↔ occupancyMult M X ℓ ω ≠ 0 := by
  classical
  rw [occupancyFinset_def, Finset.mem_image, occupancyMult_ne_zero_iff]
  simp only [Finset.mem_range]

/-- The realized finite subset `occupancyFinset M X ω` is contained in `T` if and only if all
draws `k < M ω` land in `T`. -/
theorem occupancyFinset_subset_iff (M : Ω → ℕ) (X : ℕ → Ω → A) (T : Finset A) (ω : Ω) :
    occupancyFinset M X ω ⊆ T ↔ ∀ k < M ω, X k ω ∈ T := by
  classical
  rw [occupancyFinset_def, Finset.image_subset_iff]
  simp only [Finset.mem_range]

@[simp, grind =]
theorem occupancyInd_eq_zero_iff (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    occupancyInd M X ℓ ω = 0 ↔ occupancyMult M X ℓ ω = 0 := by
  simp [occupancyInd_def]

@[simp, grind =]
theorem occupancyInd_eq_one_iff (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    occupancyInd M X ℓ ω = 1 ↔ occupancyMult M X ℓ ω ≠ 0 := by
  simp [occupancyInd_def]

theorem occupancyInd_eq_zero_or_one (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    occupancyInd M X ℓ ω = 0 ∨ occupancyInd M X ℓ ω = 1 := by
  by_cases h : occupancyMult M X ℓ ω = 0 <;> simp [occupancyInd_def, h]

@[simp]
theorem occupancyInd_nonneg (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    0 ≤ occupancyInd M X ℓ ω := by
  rcases occupancyInd_eq_zero_or_one M X ℓ ω with h | h <;> linarith

@[simp]
theorem occupancyInd_le_one (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    occupancyInd M X ℓ ω ≤ 1 := by
  rcases occupancyInd_eq_zero_or_one M X ℓ ω with h | h <;> linarith

@[simp]
theorem occupancyInd_sq (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    (occupancyInd M X ℓ ω) ^ 2 = occupancyInd M X ℓ ω := by
  rcases occupancyInd_eq_zero_or_one M X ℓ ω with h | h <;> simp [h]

@[simp]
theorem occupancyInd_mul_self (M : Ω → ℕ) (X : ℕ → Ω → A) (ℓ : A) (ω : Ω) :
    occupancyInd M X ℓ ω * occupancyInd M X ℓ ω = occupancyInd M X ℓ ω := by
  rcases occupancyInd_eq_zero_or_one M X ℓ ω with h | h <;> simp [h]

end OccupancyDefs

/-! ### Occupancy model specification and canonical sample space types -/

section OccupancyTypes

variable {Ω A : Type*} [MeasurableSpace Ω]

/-- `IsOccupancyModel M X f P` states that under the probability measure `P` on `Ω`, `M : Ω → ℕ`
is a measurable random ball count, `f : A → ℝ` is a discrete probability distribution on `A`,
each draw `X k` has marginal law `ℙ(X_k = ℓ) = f_ℓ`, and conditionally on `M = m`, the first `m`
draws `X_0, …, X_{m-1}` are mutually independent of `M` with finite-set avoidance and inclusion
cylinder laws given by products of `1 - ∑_{ℓ ∈ S_k} f_ℓ` and `∑_{ℓ ∈ S_k} f_ℓ`. -/
structure IsOccupancyModel (M : Ω → ℕ) (X : ℕ → Ω → A) (f : A → ℝ) (P : Measure Ω) : Prop where
  /-- The underlying measure `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The random ball count `M` is measurable. -/
  measurable_M : Measurable M
  /-- Every single-box hit event `{ω | X k ω = ℓ}` is measurable. -/
  measurableSet_X_eq : ∀ (k : ℕ) (ℓ : A), MeasurableSet {ω | X k ω = ℓ}
  /-- The box frequencies `f ℓ` are nonnegative. -/
  freq_nonneg : ∀ ℓ : A, 0 ≤ f ℓ
  /-- The box frequencies `f ℓ` sum to `1`. -/
  hasSum_freq : HasSum f 1
  /-- Each draw `X k` hits box `ℓ` with probability `f ℓ`. -/
  prob_X_eq : ∀ (k : ℕ) (ℓ : A), P.real {ω | X k ω = ℓ} = f ℓ
  /-- Joint probability of `M = m` and finite-set avoidance `X k ∉ S k` across `k < m`. -/
  prob_M_and_avoid :
    ∀ (m : ℕ) (S : Fin m → Finset A),
      P.real ({ω | M ω = m} ∩ {ω | ∀ k : Fin m, X k ω ∉ S k}) =
        P.real {ω | M ω = m} * ∏ k : Fin m, (1 - ∑ ℓ ∈ S k, f ℓ)
  /-- Joint probability of `M = m` and finite-set membership `X k ∈ S k` across `k < m`. -/
  prob_M_and_mem :
    ∀ (m : ℕ) (S : Fin m → Finset A),
      P.real ({ω | M ω = m} ∩ {ω | ∀ k : Fin m, X k ω ∈ S k}) =
        P.real {ω | M ω = m} * ∏ k : Fin m, (∑ ℓ ∈ S k, f ℓ)

/-- Wrapper equipping an element type `A` with the discrete σ-algebra `⊤` without altering
any ambient measurable-space instance on `A`. -/
@[ext]
structure DiscreteBox (A : Type*) : Type _ where
  /-- Underlying element of `A`. -/
  val : A

/-- Natural coercion from `DiscreteBox A` back to `A`. -/
instance instCoeDiscreteBox (A : Type*) : Coe (DiscreteBox A) A :=
  ⟨DiscreteBox.val⟩

/-- Discrete σ-algebra `⊤` on `DiscreteBox A`. -/
instance instMeasurableSpaceDiscreteBox (A : Type*) :
    MeasurableSpace (DiscreteBox A) := ⊤

/-- The sequence space `ℕ → DiscreteBox A` of countable box draws equipped with the product
discrete σ-algebra, requiring no ambient measurable-space structure on `A`. -/
abbrev DiscreteDrawSeq (A : Type*) : Type _ := ℕ → DiscreteBox A

/-- The canonical sample space `ℕ × DiscreteDrawSeq A` for the occupancy model over `A`, pairing
the ball count `ω.1 : ℕ` with the sequence of box draws `ω.2 : ℕ → DiscreteBox A`. -/
abbrev OccupancySpace (A : Type*) : Type _ := ℕ × DiscreteDrawSeq A

/-- The probability mass function on `A` associated with nonnegative frequencies `f : A → ℝ`
summing to `1`. -/
def occupancyPMF {A : Type*} (f : A → ℝ) (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ)
    (hf_sum : HasSum f 1) : PMF A :=
  ⟨fun ℓ ↦ ENNReal.ofReal (f ℓ), by
    have htsum : (∑' ℓ : A, ENNReal.ofReal (f ℓ)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_sum.summable, hf_sum.tsum_eq,
        ENNReal.ofReal_one]
    exact htsum ▸ CompleteLattice.summable.hasSum⟩

@[simp]
theorem occupancyPMF_apply {A : Type*} (f : A → ℝ) (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ)
    (hf_sum : HasSum f 1) (ℓ : A) :
    occupancyPMF f hf_nonneg hf_sum ℓ = ENNReal.ofReal (f ℓ) := (rfl)

end OccupancyTypes

end Papers.arxiv_2601_09508
