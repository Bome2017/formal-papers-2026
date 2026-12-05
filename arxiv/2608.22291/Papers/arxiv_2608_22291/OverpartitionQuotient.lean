module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Papers.arxiv_2608_22291.JointPairing
public import Papers.arxiv_2608_22291.RankParity

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# The Overpartition Quotient of the Pairing Kernel

This module formalizes the overpartition quotient identities in Section 5 of Andrews--Dastidar
("The overpartition quotient and even principal hooks"):

- The bivariate overpartition part-parity statistics `e(π)` (`overpartitionEvenPartCount`) and
  `o(π)` (`overpartitionOddPartCount`) and the generating function
  `bivariateOverpartitionGF R y z = ∑_{π ∈ \overline{P}} y^{e(π)} z^{o(π)} q^{|π|}`.
- **Theorem (`thm:pairing-quotient`)**: over any commutative ring `R`,
  `bivariateOverpartitionGF R y z * pairingKernel (-y) (-z) = pairingKernel y z`, together with
  unit/inverse quotient forms (`Ring.inverse` over any commutative ring and `⁻¹` over a field),
  and infinite-product quotient identities for `J(y, z; q)` in `PowerSeries.WithPiTopology`.
- **Corollary (`cor:overpartition-pairing-quotient`)**: specializing at `y = z = 1` gives
  `overpartitionSeries R * signedSelfConjugateSeries R = partitionSeries R` and the corresponding
  quotient representations of `∑_{m ≥ 0} \overline{p}(m) q^m`.

## Main declarations

- `overpartitionEvenPartCount`, `overpartitionOddPartCount`: even and odd part counts of an
  overpartition `π : Nat.Partition m × Finset ℕ` (independent of overlining).
- `bivariateOverpartitionGF`: bivariate generating function of overpartitions weighted by
  `y ^ overpartitionEvenPartCount π * z ^ overpartitionOddPartCount π`.
- `bivariateOverpartitionGF_eq_genFun`: `Nat.Partition.genFun` representation of
  `bivariateOverpartitionGF`.
- `pairingKernel_eq_ringInverse_tprod`, `pairingKernel_eq_inv_tprod`: inverse infinite-product
  representations of the pairing kernel `J(y, z; q)`.
- `bivariateOverpartitionGF_mul_pairingKernel`,
  `bivariateOverpartitionGF_eq_pairingKernel_mul_ringInverse`,
  `bivariateOverpartitionGF_eq_pairingKernel_mul_inv`,
  `bivariateOverpartitionGF_mul_tprod_sub_eq_tprod_add`: main overpartition quotient identities.
- `overpartitionSeries_mul_signedSelfConjugateSeries`,
  `overpartitionSeries_eq_partitionSeries_mul_ringInverse`,
  `overpartitionSeries_eq_partitionSeries_mul_inv`: univariate `y = z = 1` specialization.

## Source correspondence

Formalizes Equations `(eq:J-kernel)`, `(eq:pairing-quotient)`,
`(eq:overpartition-pairing-quotient)`, Theorem `thm:pairing-quotient`, and Corollary
`cor:overpartition-pairing-quotient` of `main.tex` under standard
Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2608_22291

/-! ### Overpartition Part-Parity Statistics and Bivariate Generating Function -/

/-- Number `e(π)` of even parts of an overpartition `π`, counted with multiplicity and
independently of overlining. -/
def overpartitionEvenPartCount {m : ℕ} (π : Nat.Partition m × Finset ℕ) : ℕ :=
  evenPartCount π.1

/-- Definitional unfolding of `overpartitionEvenPartCount`. -/
theorem overpartitionEvenPartCount_def {m : ℕ} (π : Nat.Partition m × Finset ℕ) :
    overpartitionEvenPartCount π = evenPartCount π.1 := by rfl

/-- Evaluation of `overpartitionEvenPartCount`. -/
@[simp, grind =]
theorem overpartitionEvenPartCount_apply {m : ℕ} (π : Nat.Partition m × Finset ℕ) :
    overpartitionEvenPartCount π = evenPartCount π.1 := by rfl

/-- Any overpartition of `0` has zero even parts. -/
theorem overpartitionEvenPartCount_zero (π : Nat.Partition 0 × Finset ℕ) :
    overpartitionEvenPartCount π = 0 := by
  simp

/-- Number `o(π)` of odd parts of an overpartition `π`, counted with multiplicity and
independently of overlining. -/
def overpartitionOddPartCount {m : ℕ} (π : Nat.Partition m × Finset ℕ) : ℕ :=
  oddPartCount π.1

/-- Definitional unfolding of `overpartitionOddPartCount`. -/
theorem overpartitionOddPartCount_def {m : ℕ} (π : Nat.Partition m × Finset ℕ) :
    overpartitionOddPartCount π = oddPartCount π.1 := by rfl

/-- Evaluation of `overpartitionOddPartCount`. -/
@[simp, grind =]
theorem overpartitionOddPartCount_apply {m : ℕ} (π : Nat.Partition m × Finset ℕ) :
    overpartitionOddPartCount π = oddPartCount π.1 := by rfl

/-- Any overpartition of `0` has zero odd parts. -/
theorem overpartitionOddPartCount_zero (π : Nat.Partition 0 × Finset ℕ) :
    overpartitionOddPartCount π = 0 := by
  simp

/-- Bivariate generating function `∑_{π ∈ \overline{P}} y^{e(π)} z^{o(π)} q^{|π|}` of
overpartitions weighted by even and odd part counts. -/
noncomputable def bivariateOverpartitionGF (R : Type*) [Semiring R] (y z : R) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ∑ π ∈ Nat.Partition.overpartitions m,
      y ^ overpartitionEvenPartCount π * z ^ overpartitionOddPartCount π

/-- Definitional unfolding of `bivariateOverpartitionGF`. -/
theorem bivariateOverpartitionGF_def (R : Type*) [Semiring R] (y z : R) :
    bivariateOverpartitionGF R y z = PowerSeries.mk fun m ↦
      ∑ π ∈ Nat.Partition.overpartitions m,
        y ^ overpartitionEvenPartCount π * z ^ overpartitionOddPartCount π := by rfl

/-- Coefficient extraction for `bivariateOverpartitionGF`. -/
@[simp, grind =]
theorem coeff_bivariateOverpartitionGF (R : Type*) [Semiring R] (y z : R) (m : ℕ) :
    (bivariateOverpartitionGF R y z).coeff m =
      ∑ π ∈ Nat.Partition.overpartitions m,
        y ^ overpartitionEvenPartCount π * z ^ overpartitionOddPartCount π := by
  exact PowerSeries.coeff_mk m _

/-- Fiberwise expression for the `m`-th coefficient of `bivariateOverpartitionGF R y z` over
`p : Nat.Partition m`, weighting each underlying partition by `2 ^ p.parts.toFinset.card`. -/
theorem coeff_bivariateOverpartitionGF_eq_sum_two_pow {R : Type*} [CommSemiring R]
    (y z : R) (m : ℕ) :
    (bivariateOverpartitionGF R y z).coeff m =
      ∑ p : Nat.Partition m,
        (2 : R) ^ p.parts.toFinset.card * (y ^ evenPartCount p * z ^ oddPartCount p) := by
  rw [coeff_bivariateOverpartitionGF, Nat.Partition.overpartitions_def, Finset.sum_map,
    Finset.sum_sigma]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  trans ∑ _x ∈ p.parts.toFinset.powerset, (y ^ evenPartCount p * z ^ oddPartCount p)
  · exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Constant coefficient of `bivariateOverpartitionGF R y z` is `1`. -/
@[simp]
theorem constantCoeff_bivariateOverpartitionGF (R : Type*) [Semiring R] (y z : R) :
    (bivariateOverpartitionGF R y z).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_bivariateOverpartitionGF]
  have h1 : ∀ π ∈ Nat.Partition.overpartitions 0,
      y ^ overpartitionEvenPartCount π * z ^ overpartitionOddPartCount π = 1 := by
    intro π _; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Nat.Partition.overpartitionCount_def, Nat.Partition.overpartitionCount_zero, Nat.cast_one]

/-- Ring homomorphisms commute coefficientwise with `bivariateOverpartitionGF`. -/
@[simp]
theorem map_bivariateOverpartitionGF {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (y z : R) :
    PowerSeries.map φ (bivariateOverpartitionGF R y z) =
      bivariateOverpartitionGF S (φ y) (φ z) := by
  ext m
  simp [map_sum]

/-- Specializing `bivariateOverpartitionGF R y z` at `y = 1` and `z = 1` recovers
`Nat.Partition.overpartitionSeries R`. -/
@[simp]
theorem bivariateOverpartitionGF_one_one (R : Type*) [Semiring R] :
    bivariateOverpartitionGF R 1 1 = Nat.Partition.overpartitionSeries R := by
  ext m
  simp [Nat.Partition.overpartitionCount_def]

private theorem prod_even_odd_weight_eq {R : Type*} [CommSemiring R] (y z : R) {n : ℕ}
    (μ : Nat.Partition n) :
    μ.parts.toFinsupp.prod (fun i c ↦ (if Even i then y else z) ^ c) =
      y ^ evenPartCount μ * z ^ oddPartCount μ := by
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp_rw [Multiset.toFinsupp_apply]
  have hsplit := Finset.prod_filter_mul_prod_filter_not μ.parts.toFinset Even
    (fun i ↦ (if Even i then y else z) ^ μ.parts.count i)
  rw [← hsplit]
  have hsum_filter (P : ℕ → Prop) [DecidablePred P] :
      ∑ i ∈ μ.parts.toFinset.filter P, μ.parts.count i = (μ.parts.filter P).card := by
    have hsub : ∀ a ∈ μ.parts.filter P, a ∈ μ.parts.toFinset.filter P := by simp
    rw [← Multiset.sum_count_eq_card hsub]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (Multiset.count_filter_of_pos (Finset.mem_filter.mp hi).2).symm
  have h1 : ∏ i ∈ μ.parts.toFinset.filter Even,
        (if Even i then y else z) ^ μ.parts.count i = y ^ evenPartCount μ := by
    have hc : ∏ i ∈ μ.parts.toFinset.filter Even,
          (if Even i then y else z) ^ μ.parts.count i =
        ∏ i ∈ μ.parts.toFinset.filter Even, y ^ μ.parts.count i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hc, Finset.prod_pow_eq_pow_sum, evenPartCount_def, hsum_filter]
  have h2 : ∏ i ∈ μ.parts.toFinset.filter (fun i ↦ ¬ Even i),
        (if Even i then y else z) ^ μ.parts.count i = z ^ oddPartCount μ := by
    have hc : ∏ i ∈ μ.parts.toFinset.filter (fun i ↦ ¬ Even i),
          (if Even i then y else z) ^ μ.parts.count i =
        ∏ i ∈ μ.parts.toFinset.filter (fun i ↦ ¬ Even i), z ^ μ.parts.count i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hc, Finset.prod_pow_eq_pow_sum, oddPartCount_def]
    have hflt : μ.parts.filter Odd = μ.parts.filter fun i ↦ ¬ Even i :=
      Multiset.filter_congr fun i _ ↦ by simp [Nat.not_even_iff_odd]
    rw [hflt, hsum_filter]
  rw [h1, h2]

/-- Over any commutative semiring `R`, `bivariateOverpartitionGF R y z` equals
`Nat.Partition.genFun` with multiplicity-`c ≥ 1` local weight `2 * (if Even i then y else z)^c`. -/
theorem bivariateOverpartitionGF_eq_genFun {R : Type*} [CommSemiring R] (y z : R) :
    bivariateOverpartitionGF R y z =
      Nat.Partition.genFun fun i c ↦ if c = 0 then 1 else 2 * (if Even i then y else z) ^ c := by
  ext m
  rw [coeff_bivariateOverpartitionGF_eq_sum_two_pow, Nat.Partition.coeff_genFun]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hprod : p.parts.toFinsupp.prod
        (fun i c ↦ if c = 0 then (1 : R) else 2 * (if Even i then y else z) ^ c) =
      p.parts.toFinsupp.prod (fun _ _ ↦ (2 : R)) *
        p.parts.toFinsupp.prod (fun i c ↦ (if Even i then y else z) ^ c) := by
    rw [← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun i hi ↦ ?_
    have hne : p.parts.toFinsupp i ≠ 0 := Finsupp.mem_support_iff.mp hi
    simp only [hne, ↓reduceIte]
  rw [hprod, prod_even_odd_weight_eq]
  congr 1
  rw [Finsupp.prod, Multiset.toFinsupp_support, Finset.prod_const]

/-! ### Pairing Kernel Product Representation and Overpartition Quotient Theorem -/

private theorem coeff_tprod_one_sub_mul_pow_eq_qPochhammer {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (a : R⟦X⟧) (n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣
      (∏' j : ℕ, (1 - a * (PowerSeries.X ^ 2) ^ j)) -
        TauCeti.qPochhammer a (PowerSeries.X ^ 2) (n + 1) := by
  have hprod := PowerSeries.hasProd_one_sub_mul_pow a (q := (PowerSeries.X ^ 2 : R⟦X⟧)) (by simp)
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, hprod.tprod_eq, PowerSeries.coeff_mk, sub_eq_zero, TauCeti.qPochhammer_def]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : k + 1 ≤ n + 1)) fun j hj ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
  rw [sub_sub_cancel_left]
  refine dvd_neg.mpr (dvd_mul_of_dvd_right ?_ a)
  rw [← pow_mul]
  exact pow_dvd_pow PowerSeries.X (by omega)

private theorem prod_range_two_mul {M : Type*} [CommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m), g i =
      (∏ j ∈ Finset.range m, g (2 * j + 1)) * (∏ j ∈ Finset.range m, g (2 * j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ac_rfl

private theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {m n : ℕ}
    {f g : R⟦X⟧} (h : PowerSeries.X ^ (m + 1) ∣ f - g) (hn : n ≤ m) :
    f.coeff n = g.coeff n := by
  have hc := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_of_le hn)
  rw [map_sub, sub_eq_zero] at hc
  exact hc

private theorem tprod_even_mul_tprod_odd_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (y z : R) :
    (∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1))) =
      ∏' i : ℕ,
        (1 - PowerSeries.C (if Even (i + 1) then y else z) * PowerSeries.X ^ (i + 1)) := by
  let g : ℕ → R⟦X⟧ := fun i ↦
    1 - PowerSeries.C (if Even (i + 1) then y else z) * PowerSeries.X ^ (i + 1)
  have hg_dvd : ∀ m i, i ∉ Finset.range m → PowerSeries.X ^ (m + 1) ∣ g i - 1 := by
    intro m i hi
    have hmi : m ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    rw [show g i - 1 = -(PowerSeries.C (if Even (i + 1) then y else z) *
      PowerSeries.X ^ (i + 1)) by simp [g]]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _)
  have hg_tprod : ∏' i : ℕ, g i =
      PowerSeries.mk fun k ↦ (∏ i ∈ Finset.range k, g i).coeff k :=
    (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range hg_dvd).tprod_eq
  ext n
  have h1 : ∀ j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)) : R⟦X⟧) =
      1 - (PowerSeries.C y * PowerSeries.X ^ 2) * (PowerSeries.X ^ 2) ^ j := by
    intro j; rw [← pow_mul, mul_assoc, ← pow_add, show 2 + 2 * j = 2 * (j + 1) by omega]
  have h2 : ∀ j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1) : R⟦X⟧) =
      1 - (PowerSeries.C z * PowerSeries.X) * (PowerSeries.X ^ 2) ^ j := by
    intro j; rw [← pow_mul, mul_assoc, ← pow_succ']
  simp_rw [h1, h2]
  let ay : R⟦X⟧ := PowerSeries.C y * PowerSeries.X ^ 2
  let az : R⟦X⟧ := PowerSeries.C z * PowerSeries.X
  have hPy := coeff_tprod_one_sub_mul_pow_eq_qPochhammer ay n
  have hPz := coeff_tprod_one_sub_mul_pow_eq_qPochhammer az n
  set Py := ∏' j : ℕ, (1 - ay * (PowerSeries.X ^ 2) ^ j)
  set Pz := ∏' j : ℕ, (1 - az * (PowerSeries.X ^ 2) ^ j)
  set Qy := TauCeti.qPochhammer ay (PowerSeries.X ^ 2) (n + 1)
  set Qz := TauCeti.qPochhammer az (PowerSeries.X ^ 2) (n + 1)
  have hQg : ∏ i ∈ Finset.range (2 * (n + 1)), g i = Qy * Qz := by
    rw [prod_range_two_mul]
    congr 1
    · dsimp only [Qy]
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hev : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
      dsimp only [g, ay]
      rw [← pow_mul, mul_assoc, ← pow_add, show 2 + 2 * j = 2 * j + 1 + 1 by omega]
      simp [hev]
    · dsimp only [Qz]
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hodd : ¬ Even (2 * j + 1) := by simp
      dsimp only [g, az]
      rw [← pow_mul, mul_assoc, ← pow_succ']
      simp [hodd]
  have hPg : PowerSeries.X ^ (n + 1) ∣
      (∏' i : ℕ, g i) - ∏ i ∈ Finset.range (2 * (n + 1)), g i := by
    rw [PowerSeries.X_pow_dvd_iff]; intro k hk
    rw [map_sub, hg_tprod, PowerSeries.coeff_mk, sub_eq_zero]
    refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k ≤ 2 * (n + 1))) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    exact hg_dvd k i (by simp [hi.2])
  have hdiff : PowerSeries.X ^ (n + 1) ∣ Py * Pz - ∏' i : ℕ, g i := by
    rw [show Py * Pz - ∏' i : ℕ, g i =
      (Py - Qy) * Pz + Qy * (Pz - Qz) -
        ((∏' i : ℕ, g i) - ∏ i ∈ Finset.range (2 * (n + 1)), g i) by rw [hQg]; ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hPy _) (dvd_mul_of_dvd_right hPz _)) hPg
  exact coeff_eq_of_X_pow_dvd_sub hdiff le_rfl

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

/-- Every `pairingKernel y z` is a unit in `R⟦X⟧` over any commutative ring `R`. -/
theorem isUnit_pairingKernel {R : Type*} [CommRing R] (y z : R) :
    IsUnit (pairingKernel y z) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Over any Hausdorff commutative topological ring `R`, `pairingKernel y z` is the `Ring.inverse`
of `(y q^2; q^2)_∞ (z q; q^2)_∞`. -/
theorem pairingKernel_eq_ringInverse_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (y z : R) :
    pairingKernel y z =
      Ring.inverse
        ((∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
          (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))) :=
  (eq_ringInverse_of_mul_eq_one (pairingKernel_mul_qPochhammerInf y z)).symm

/-- Over any Hausdorff topological field `K`, `pairingKernel y z` equals the inverse
`((y q^2; q^2)_∞ (z q; q^2)_∞)⁻¹`. -/
theorem pairingKernel_eq_inv_tprod {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]
    (y z : K) :
    pairingKernel y z =
      ((∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1))))⁻¹ := by
  have hmul := pairingKernel_mul_qPochhammerInf y z
  have hc : PowerSeries.constantCoeff
      ((∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))) ≠ 0 := by
    intro h0
    have hmul0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, h0, mul_zero, map_one] at hmul0
    exact zero_ne_one hmul0
  exact ((PowerSeries.inv_eq_iff_mul_eq_one hc).mpr hmul).symm

/-- **Overpartition quotient theorem** (cleared-denominator form): over any commutative ring `R`,
`bivariateOverpartitionGF R y z * pairingKernel (-y) (-z) = pairingKernel y z`. -/
theorem bivariateOverpartitionGF_mul_pairingKernel {R : Type*} [CommRing R] (y z : R) :
    bivariateOverpartitionGF R y z * pairingKernel (-y) (-z) = pairingKernel y z := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have _ : ContinuousAdd R := ⟨continuous_of_discreteTopology⟩
  let f : ℕ → ℕ → R := fun i c ↦ if c = 0 then 1 else 2 * (if Even i then y else z) ^ c
  let gSub : ℕ → R⟦X⟧ := fun i ↦
    1 - PowerSeries.C (if Even (i + 1) then y else z) * PowerSeries.X ^ (i + 1)
  let gAdd : ℕ → R⟦X⟧ := fun i ↦
    1 + PowerSeries.C (if Even (i + 1) then y else z) * PowerSeries.X ^ (i + 1)
  have hgSub_dvd : ∀ n i, i ∉ Finset.range n → PowerSeries.X ^ (n + 1) ∣ gSub i - 1 := by
    intro n i hi
    have hni : n ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    rw [show gSub i - 1 = -(PowerSeries.C (if Even (i + 1) then y else z) *
      PowerSeries.X ^ (i + 1)) by simp [gSub]]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _)
  have hgAdd_dvd : ∀ n i, i ∉ Finset.range n → PowerSeries.X ^ (n + 1) ∣ gAdd i - 1 := by
    intro n i hi
    have hni : n ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    rw [show gAdd i - 1 = PowerSeries.C (if Even (i + 1) then y else z) *
      PowerSeries.X ^ (i + 1) by simp [gAdd]]
    exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _
  have hgSub_prod : HasProd gSub (∏' i : ℕ, gSub i) :=
    (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
      Finset.range hgSub_dvd).multipliable.hasProd
  have hgAdd_prod : HasProd gAdd (∏' i : ℕ, gAdd i) :=
    (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
      Finset.range hgAdd_dvd).multipliable.hasProd
  have hgen : HasProd
      (fun i : ℕ ↦ 1 + ∑' j : ℕ,
        f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1)))
      (bivariateOverpartitionGF R y z) := by
    rw [bivariateOverpartitionGF_eq_genFun]
    exact Nat.Partition.hasProd_genFun f
  have hmul : HasProd (fun i : ℕ ↦ gAdd i)
      (bivariateOverpartitionGF R y z * ∏' i : ℕ, gSub i) := by
    have h := hgen.mul hgSub_prod
    have hfac : (fun i : ℕ ↦
        (1 + ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) *
          gSub i) = gAdd := by
      ext1 i
      let a : R⟦X⟧ := PowerSeries.C (if Even (i + 1) then y else z) * PowerSeries.X ^ (i + 1)
      have ha0 : PowerSeries.constantCoeff a = 0 := by simp [a]
      have hsum := PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero ha0
      have hsum_succ : Summable fun j : ℕ ↦ a ^ (j + 1) :=
        (summable_nat_add_iff 1).mpr hsum
      have hsum1 :
          (∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
            2 * ∑' j : ℕ, a ^ (j + 1) := by
        have hterm :
            (fun j : ℕ ↦ f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
              fun j : ℕ ↦ a ^ (j + 1) + a ^ (j + 1) := by
          ext1 j
          rw [PowerSeries.smul_eq_C_mul]
          simp only [f, a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            map_mul, map_ofNat, map_pow, mul_pow, ← pow_mul]
          ring
        rw [hterm, hsum_succ.tsum_add hsum_succ, two_mul]
      have hsum_tail : (∑' j : ℕ, a ^ j) = 1 + ∑' j : ℕ, a ^ (j + 1) := by
        rw [hsum.tsum_eq_zero_add, pow_zero]
      have hmul_sub : (∑' j : ℕ, a ^ j) * (1 - a) = 1 :=
        PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero ha0
      have hg : gSub i = 1 - a := rfl
      have hga : gAdd i = 1 + a := rfl
      calc (1 + ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) *
            gSub i
          = (1 + 2 * ∑' j : ℕ, a ^ (j + 1)) * (1 - a) := by rw [hsum1, hg]
        _ = (2 * (1 + ∑' j : ℕ, a ^ (j + 1)) - 1) * (1 - a) := by ring
        _ = 2 * ((∑' j : ℕ, a ^ j) * (1 - a)) - (1 - a) := by rw [← hsum_tail]; ring
        _ = 2 * 1 - (1 - a) := by rw [hmul_sub]
        _ = gAdd i := by rw [hga]; ring
    rwa [hfac] at h
  have hprod_eq : bivariateOverpartitionGF R y z * ∏' i : ℕ, gSub i = ∏' i : ℕ, gAdd i :=
    hmul.unique hgAdd_prod
  have htprodSub :
      (∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
          (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1))) =
        ∏' i : ℕ, gSub i :=
    tprod_even_mul_tprod_odd_eq y z
  have hneg : ∀ (u : R) (k : ℕ),
      (1 - PowerSeries.C (-u) * PowerSeries.X ^ k : R⟦X⟧) =
        1 + PowerSeries.C u * PowerSeries.X ^ k := by
    intro u k; simp only [map_neg, neg_mul, sub_neg_eq_add]
  have htprodAdd :
      (∏' j : ℕ, (1 + PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
          (∏' j : ℕ, (1 + PowerSeries.C z * PowerSeries.X ^ (2 * j + 1))) =
        ∏' i : ℕ, gAdd i := by
    have hl :
        (∏' j : ℕ, (1 + PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
            (∏' j : ℕ, (1 + PowerSeries.C z * PowerSeries.X ^ (2 * j + 1))) =
          (∏' j : ℕ, (1 - PowerSeries.C (-y) * PowerSeries.X ^ (2 * (j + 1)))) *
            (∏' j : ℕ, (1 - PowerSeries.C (-z) * PowerSeries.X ^ (2 * j + 1))) := by
      congr 1 <;> refine congrArg tprod (funext fun j ↦ ?_)
      · exact (hneg y (2 * (j + 1))).symm
      · exact (hneg z (2 * j + 1)).symm
    have hr :
        (∏' i : ℕ,
            (1 - PowerSeries.C (if Even (i + 1) then -y else -z) * PowerSeries.X ^ (i + 1))) =
          ∏' i : ℕ, gAdd i := by
      refine congrArg tprod (funext fun i ↦ ?_)
      by_cases hev : Even (i + 1)
      · simp only [hev, ↓reduceIte, gAdd]; exact hneg y (i + 1)
      · simp only [hev, ↓reduceIte, gAdd]; exact hneg z (i + 1)
    exact hl.trans ((tprod_even_mul_tprod_odd_eq (-y) (-z)).trans hr)
  have hJ := pairingKernel_mul_qPochhammerInf y z
  have hJneg := pairingKernel_mul_qPochhammerInf (-y) (-z)
  simp_rw [hneg] at hJneg
  rw [htprodSub] at hJ
  rw [htprodAdd] at hJneg
  calc bivariateOverpartitionGF R y z * pairingKernel (-y) (-z)
      = (bivariateOverpartitionGF R y z * (pairingKernel y z * ∏' i : ℕ, gSub i)) *
          pairingKernel (-y) (-z) := by rw [hJ, mul_one]
    _ = ((bivariateOverpartitionGF R y z * ∏' i : ℕ, gSub i) * pairingKernel (-y) (-z)) *
          pairingKernel y z := by ring
    _ = ((∏' i : ℕ, gAdd i) * pairingKernel (-y) (-z)) * pairingKernel y z := by
          rw [hprod_eq]
    _ = (pairingKernel (-y) (-z) * ∏' i : ℕ, gAdd i) * pairingKernel y z := by ring
    _ = pairingKernel y z := by rw [hJneg, one_mul]

/-- **Overpartition quotient theorem** (`Ring.inverse` quotient form): over any commutative ring
`R`, `bivariateOverpartitionGF R y z = pairingKernel y z * Ring.inverse (pairingKernel (-y) (-z))`.
-/
theorem bivariateOverpartitionGF_eq_pairingKernel_mul_ringInverse {R : Type*} [CommRing R]
    (y z : R) :
    bivariateOverpartitionGF R y z =
      pairingKernel y z * Ring.inverse (pairingKernel (-y) (-z)) := by
  have hu : IsUnit (pairingKernel (-y) (-z)) := isUnit_pairingKernel (-y) (-z)
  calc bivariateOverpartitionGF R y z
      = bivariateOverpartitionGF R y z *
          (pairingKernel (-y) (-z) * Ring.inverse (pairingKernel (-y) (-z))) := by
        rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = (bivariateOverpartitionGF R y z * pairingKernel (-y) (-z)) *
          Ring.inverse (pairingKernel (-y) (-z)) := (mul_assoc _ _ _).symm
    _ = pairingKernel y z * Ring.inverse (pairingKernel (-y) (-z)) := by
        rw [bivariateOverpartitionGF_mul_pairingKernel]

/-- **Overpartition quotient theorem** (field inverse form): over any field `K`,
`bivariateOverpartitionGF K y z = pairingKernel y z * (pairingKernel (-y) (-z))⁻¹`. -/
theorem bivariateOverpartitionGF_eq_pairingKernel_mul_inv {K : Type*} [Field K] (y z : K) :
    bivariateOverpartitionGF K y z = pairingKernel y z * (pairingKernel (-y) (-z))⁻¹ := by
  have hc : PowerSeries.constantCoeff (pairingKernel (-y) (-z)) ≠ 0 := by simp
  calc bivariateOverpartitionGF K y z
      = bivariateOverpartitionGF K y z *
          (pairingKernel (-y) (-z) * (pairingKernel (-y) (-z))⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ hc, mul_one]
    _ = (bivariateOverpartitionGF K y z * pairingKernel (-y) (-z)) *
          (pairingKernel (-y) (-z))⁻¹ := (mul_assoc _ _ _).symm
    _ = pairingKernel y z * (pairingKernel (-y) (-z))⁻¹ := by
        rw [bivariateOverpartitionGF_mul_pairingKernel]

/-- Infinite-product factorization (cleared-denominator form) in `PowerSeries.WithPiTopology` over
any Hausdorff commutative topological ring `R`:
`bivariateOverpartitionGF R y z * ((y q^2; q^2)_∞ (z q; q^2)_∞) = (-y q^2; q^2)_∞ (-z q; q^2)_∞`.
-/
theorem bivariateOverpartitionGF_mul_tprod_sub_eq_tprod_add {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (y z : R) :
    bivariateOverpartitionGF R y z *
        ((∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
          (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))) =
      (∏' j : ℕ, (1 + PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 + PowerSeries.C z * PowerSeries.X ^ (2 * j + 1))) := by
  have hneg : ∀ (u : R) (k : ℕ),
      (1 - PowerSeries.C (-u) * PowerSeries.X ^ k : R⟦X⟧) =
        1 + PowerSeries.C u * PowerSeries.X ^ k := by
    intro u k; simp only [map_neg, neg_mul, sub_neg_eq_add]
  have hJ := pairingKernel_mul_qPochhammerInf y z
  have hJneg := pairingKernel_mul_qPochhammerInf (-y) (-z)
  simp_rw [hneg] at hJneg
  set Psub :=
    (∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
      (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))
  set Padd :=
    (∏' j : ℕ, (1 + PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
      (∏' j : ℕ, (1 + PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))
  calc bivariateOverpartitionGF R y z * Psub
      = bivariateOverpartitionGF R y z * (pairingKernel (-y) (-z) * Padd) * Psub := by
        rw [hJneg, mul_one]
    _ = (bivariateOverpartitionGF R y z * pairingKernel (-y) (-z)) * Psub * Padd := by ring
    _ = (pairingKernel y z * Psub) * Padd := by
        rw [bivariateOverpartitionGF_mul_pairingKernel]
    _ = Padd := by rw [hJ, one_mul]

/-- Infinite-product quotient form (`Ring.inverse`) of `bivariateOverpartitionGF R y z` over any
Hausdorff commutative topological ring `R`. -/
theorem bivariateOverpartitionGF_eq_tprod_add_mul_ringInverse_tprod_sub {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (y z : R) :
    bivariateOverpartitionGF R y z =
      ((∏' j : ℕ, (1 + PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
          (∏' j : ℕ, (1 + PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))) *
        Ring.inverse
          ((∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
            (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))) := by
  have hJ := pairingKernel_mul_qPochhammerInf y z
  set Psub :=
    (∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
      (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))
  rw [eq_ringInverse_of_mul_eq_one hJ, ← bivariateOverpartitionGF_mul_tprod_sub_eq_tprod_add]
  calc bivariateOverpartitionGF R y z
      = bivariateOverpartitionGF R y z * (pairingKernel y z * Psub) := by rw [hJ, mul_one]
    _ = bivariateOverpartitionGF R y z * Psub * pairingKernel y z := by ring

/-- Infinite-product quotient form (`⁻¹`) of `bivariateOverpartitionGF K y z` over any
Hausdorff topological field `K`. -/
theorem bivariateOverpartitionGF_eq_tprod_add_mul_inv_tprod_sub {K : Type*} [Field K]
    [TopologicalSpace K] [T2Space K] (y z : K) :
    bivariateOverpartitionGF K y z =
      ((∏' j : ℕ, (1 + PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
          (∏' j : ℕ, (1 + PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))) *
        ((∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
          (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1))))⁻¹ := by
  have hJ := pairingKernel_mul_qPochhammerInf y z
  rw [← pairingKernel_eq_inv_tprod y z, ← bivariateOverpartitionGF_mul_tprod_sub_eq_tprod_add]
  calc bivariateOverpartitionGF K y z
      = bivariateOverpartitionGF K y z *
          (pairingKernel y z *
            ((∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
              (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1))))) := by
        rw [hJ, mul_one]
    _ = bivariateOverpartitionGF K y z *
          ((∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
            (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))) *
          pairingKernel y z := by ring

/-! ### Specialization at `y = z = 1` (`cor:overpartition-pairing-quotient`) -/

/-- At `y = z = 1`, `pairingKernel (1 : R) 1` equals `Nat.Partition.partitionSeries R`. -/
@[simp]
theorem pairingKernel_one_one (R : Type*) [CommRing R] :
    pairingKernel (1 : R) 1 = Nat.Partition.partitionSeries R := by
  rw [pairingKernel_self_eq_lengthGenFun, Nat.Partition.partitionSeries_eq_genFun]
  simp

/-- Over any commutative ring `R`, `signedSelfConjugateSeries R` equals
`pairingKernel (-1 : R) (-1)`. -/
theorem signedSelfConjugateSeries_eq_pairingKernel (R : Type*) [CommRing R] :
    signedSelfConjugateSeries R = pairingKernel (-1 : R) (-1) := by
  rw [← rankParityDiffSeries_eq_pairingKernel, ← signedSelfConjugateSeries_eq_rankParityDiffSeries,
    signedSelfConjugateSeries_def]

/-- `signedSelfConjugateSeries R` is a unit in `R⟦X⟧` over any commutative ring `R`. -/
theorem isUnit_signedSelfConjugateSeries (R : Type*) [CommRing R] :
    IsUnit (signedSelfConjugateSeries R) := by
  rw [signedSelfConjugateSeries_eq_pairingKernel]
  exact isUnit_pairingKernel (-1) (-1)

/-- **Univariate overpartition pairing-quotient identity** (cleared-denominator form): over any
commutative ring `R`,
`Nat.Partition.overpartitionSeries R * signedSelfConjugateSeries R =
  Nat.Partition.partitionSeries R`. -/
theorem overpartitionSeries_mul_signedSelfConjugateSeries (R : Type*) [CommRing R] :
    Nat.Partition.overpartitionSeries R * signedSelfConjugateSeries R =
      Nat.Partition.partitionSeries R := by
  have h := bivariateOverpartitionGF_mul_pairingKernel (1 : R) 1
  rwa [bivariateOverpartitionGF_one_one, pairingKernel_one_one,
    ← signedSelfConjugateSeries_eq_pairingKernel] at h

/-- **Univariate overpartition pairing-quotient identity** (pairing-kernel `Ring.inverse` form):
`Nat.Partition.overpartitionSeries R = pairingKernel 1 1 * Ring.inverse (pairingKernel (-1) (-1))`.
-/
theorem overpartitionSeries_eq_pairingKernel_mul_ringInverse (R : Type*) [CommRing R] :
    Nat.Partition.overpartitionSeries R =
      pairingKernel (1 : R) 1 * Ring.inverse (pairingKernel (-1 : R) (-1)) := by
  have h := bivariateOverpartitionGF_eq_pairingKernel_mul_ringInverse (1 : R) 1
  rwa [bivariateOverpartitionGF_one_one] at h

/-- **Univariate overpartition pairing-quotient identity** (`Ring.inverse` form):
`Nat.Partition.overpartitionSeries R =
  Nat.Partition.partitionSeries R * Ring.inverse (signedSelfConjugateSeries R)`. -/
theorem overpartitionSeries_eq_partitionSeries_mul_ringInverse (R : Type*) [CommRing R] :
    Nat.Partition.overpartitionSeries R =
      Nat.Partition.partitionSeries R * Ring.inverse (signedSelfConjugateSeries R) := by
  rw [overpartitionSeries_eq_pairingKernel_mul_ringInverse, pairingKernel_one_one,
    ← signedSelfConjugateSeries_eq_pairingKernel]

/-- **Univariate overpartition pairing-quotient identity** (field inverse form): over any field
`K`, `Nat.Partition.overpartitionSeries K = pairingKernel 1 1 * (pairingKernel (-1) (-1))⁻¹`. -/
theorem overpartitionSeries_eq_pairingKernel_mul_inv (K : Type*) [Field K] :
    Nat.Partition.overpartitionSeries K =
      pairingKernel (1 : K) 1 * (pairingKernel (-1 : K) (-1))⁻¹ := by
  have h := bivariateOverpartitionGF_eq_pairingKernel_mul_inv (1 : K) 1
  rwa [bivariateOverpartitionGF_one_one] at h

/-- Field inverse identity
`overpartitionSeries K = partitionSeries K * (signedSelfConjugateSeries K)⁻¹`. -/
theorem overpartitionSeries_eq_partitionSeries_mul_inv (K : Type*) [Field K] :
    Nat.Partition.overpartitionSeries K =
      Nat.Partition.partitionSeries K * (signedSelfConjugateSeries K)⁻¹ := by
  rw [overpartitionSeries_eq_pairingKernel_mul_inv, pairingKernel_one_one,
    ← signedSelfConjugateSeries_eq_pairingKernel]

/-! ### Consistency Checks and Small-Degree Witnesses -/

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

/-- Exact low-degree check verifying `bivariateOverpartitionGF` at `m = 1` and `m = 2`, together
with the univariate overpartition convolution relation at `n = 3`. -/
theorem overpartitionQuotient_small_witnesses :
    (bivariateOverpartitionGF (Polynomial (Polynomial ℤ))
      (Polynomial.C Polynomial.X) Polynomial.X).coeff 1 = 2 * Polynomial.X ∧
    (∀ y z : ℤ, (bivariateOverpartitionGF ℤ y z).coeff 2 = 2 * y + 2 * z ^ 2) ∧
    ((Nat.Partition.overpartitionSeries ℤ * signedSelfConjugateSeries ℤ).coeff 3 =
      (Fintype.card (Nat.Partition 3) : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_bivariateOverpartitionGF_eq_sum_two_pow, Fintype.sum_unique]
    have hp1 : (default : Nat.Partition 1).parts = {1} :=
      Subsingleton.elim (default : Nat.Partition 1) (Nat.Partition.indiscrete 1) ▸
        Nat.Partition.indiscrete_parts one_ne_zero
    have hev : evenPartCount (default : Nat.Partition 1) = 0 := by
      rw [evenPartCount_def, hp1]; decide
    have hodd : oddPartCount (default : Nat.Partition 1) = 1 := by
      rw [oddPartCount_def, hp1]; decide
    have hfin : (default : Nat.Partition 1).parts.toFinset.card = 1 := by
      rw [hp1]; decide
    rw [hev, hodd, hfin]
    norm_num
  · intro y z
    rw [coeff_bivariateOverpartitionGF_eq_sum_two_pow]
    let p2 : Nat.Partition 2 := Nat.Partition.indiscrete 2
    let p11 : Nat.Partition 2 := ⟨{1, 1}, by simp, by simp⟩
    have hp2_ne : p2 ≠ p11 := fun h ↦ by
      have hc := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) h
      have h1 : p2.parts = {2} := Nat.Partition.indiscrete_parts (by decide)
      have h2 : p11.parts = {1, 1} := rfl
      rw [h1, h2] at hc; norm_num at hc
    have huniv : (Finset.univ : Finset (Nat.Partition 2)) = {p2, p11} := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hsort := Multiset.pairwise_sort p.parts (· ≥ ·)
      have hpos : ∀ a ∈ p.parts.sort (· ≥ ·), 0 < a := fun a ha ↦ p.parts_pos (by simpa using ha)
      have hsum : (p.parts.sort (· ≥ ·)).sum = 2 := by
        rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
      have hinj := @Nat.Partition.sort_parts_injective 2
      have hlist : p.parts.sort (· ≥ ·) = [2] ∨ p.parts.sort (· ≥ ·) = [1, 1] := by
        generalize p.parts.sort (· ≥ ·) = l at hsort hpos hsum
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
      rcases hlist with h2 | h11
      · left
        apply hinj
        have hp2 : p2.parts.sort (· ≥ ·) = [2] := by
          rw [Nat.Partition.indiscrete_parts (by decide)]
          exact sort_coe_of_pairwise (by decide)
        exact h2.trans hp2.symm
      · right
        apply hinj
        have hp11 : p11.parts.sort (· ≥ ·) = [1, 1] := by
          change (({1, 1} : Multiset ℕ)).sort (· ≥ ·) = [1, 1]
          rw [show ({1, 1} : Multiset ℕ) = ([1, 1] : List ℕ) by decide]
          exact sort_coe_of_pairwise (by decide)
        exact h11.trans hp11.symm
    rw [huniv, Finset.sum_pair hp2_ne]
    have hp2_parts : p2.parts = {2} := Nat.Partition.indiscrete_parts (by decide)
    have hp11_parts : p11.parts = {1, 1} := rfl
    have he2 : evenPartCount p2 = 1 := by rw [evenPartCount_def, hp2_parts]; decide
    have ho2 : oddPartCount p2 = 0 := by rw [oddPartCount_def, hp2_parts]; decide
    have hf2 : p2.parts.toFinset.card = 1 := by rw [hp2_parts]; decide
    have he11 : evenPartCount p11 = 0 := by rw [evenPartCount_def, hp11_parts]; decide
    have ho11 : oddPartCount p11 = 2 := by rw [oddPartCount_def, hp11_parts]; decide
    have hf11 : p11.parts.toFinset.card = 1 := by rw [hp11_parts]; decide
    rw [he2, ho2, hf2, he11, ho11, hf11]
    ring
  · rw [overpartitionSeries_mul_signedSelfConjugateSeries, Nat.Partition.coeff_partitionSeries]

end Papers.arxiv_2608_22291
