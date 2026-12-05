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

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Topology.Connected.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Core definitions for twisted ideal divisor functions

This module defines the twisted ideal divisor function `\sigma_{r,K,\chi}` on nonzero integral
ideals of a number field `K`, the connected-component count `C_{r,K,\chi}` of the closure of its
range in `ℂ` (valued in `ℕ∞`), real-valued Dirichlet characters, rational prime counting helpers,
basic multiplicativity/rational-bridge lemmas, and general topological lemmas for counting connected
components of closures, finite unions of closed bounded intervals, and disjoint finite partitions.

## Main declarations

* `Papers.arxiv_2605_26482.divisorIdeals`: the finite set of nonzero integral divisors of `I`.
* `Papers.arxiv_2605_26482.idealDivisorSum`: the twisted ideal divisor function
  `\sigma_{r,K,\chi}(I) = \sum_{J \mid I} N(J)^{-r} \chi(N(J))`.
* `Papers.arxiv_2605_26482.connectedComponentCount`: the cardinality `C_{r,K,\chi} : ℕ∞` of
  connected components of the closure of the range of `\sigma_{r,K,\chi}`.
* `Papers.arxiv_2605_26482.IsRealCharacter`: predicate that a Dirichlet character takes values
  in `{-1, 0, 1}`.
* `Papers.arxiv_2605_26482.idealDivisorSumReal`: real-valued specialization for real `r` and
  real `χ`.
* `Papers.arxiv_2605_26482.natDivisorSum`: rational specialization
  `\sum_{d \mid n} d^{-r} \chi(d)`.
* `Papers.arxiv_2605_26482.primeCounting` and `Papers.arxiv_2605_26482.primeCountingCoprime`:
  `\pi(x)` and `\pi_m(x)`.
* `Papers.arxiv_2605_26482.enatCard_connectedComponents_ge_of_finite_partition`: lower bound on
  connected components from a finite partition whose parts have nonempty pairwise disjoint closures.
* `Papers.arxiv_2605_26482.enatCard_connectedComponents_ge_of_separating_points`: lower bound
  `M + 1` on connected components from `M` separated gaps in a real set.
* `Papers.arxiv_2605_26482.enatCard_connectedComponents_eq_of_separated_intervals`: exact
  component count for finitely many pairwise separated closed bounded real intervals.
* `Papers.arxiv_2605_26482.enatCard_connectedComponents_biUnion_Icc_lt_top`: finiteness of
  connected components for any finite union of closed bounded real intervals.

## Source correspondence

* Section 1 (`arXiv:2605.26482`, Definition 1.1 and notation): `idealDivisorSum`,
  `connectedComponentCount`, `IsRealCharacter`, `primeCounting`, `primeCountingCoprime`.
-/

@[expose] public section

open Filter Topology
open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2605_26482

/-! ### Core definitions -/

/-- The finite set of nonzero integral ideals `J` of `𝓞 K` dividing a nonzero integral ideal `I`. -/
noncomputable def divisorIdeals (K : Type*) [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) : Finset ((Ideal (𝓞 K))⁰) := by
  classical
  exact (TauCeti.idealsLE K (Ideal.absNorm (I : Ideal (𝓞 K)))).filter
    fun J ↦ (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K))

@[simp]
theorem mem_divisorIdeals {K : Type*} [Field K] [NumberField K]
    {I J : (Ideal (𝓞 K))⁰} :
    J ∈ divisorIdeals K I ↔ (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) := by
  classical
  simp only [divisorIdeals, Finset.mem_filter, TauCeti.mem_normLE, and_iff_right_iff_imp]
  intro hdvd
  have hdvdN : Ideal.absNorm (J : Ideal (𝓞 K)) ∣ Ideal.absNorm (I : Ideal (𝓞 K)) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
  have hle : Ideal.absNorm (J : Ideal (𝓞 K)) ≤ Ideal.absNorm (I : Ideal (𝓞 K)) :=
    Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) hdvdN
  exact_mod_cast hle

@[simp]
theorem divisorIdeals_one (K : Type*) [Field K] [NumberField K] :
    divisorIdeals K 1 = {1} := by
  ext J
  rw [mem_divisorIdeals]
  simp only [Submonoid.coe_one, Ideal.one_eq_top, Ideal.dvd_iff_le, top_le_iff, Subtype.ext_iff,
    Finset.mem_singleton]

/-- The twisted ideal divisor function `\sigma_{r, K, \chi}` on nonzero integral ideals `I` of
`𝓞 K`, defined by `\sigma_{r, K, \chi}(I) = \sum_{J \mid I} N(J)^{-r} \chi(N(J))`. -/
noncomputable def idealDivisorSum (r : ℂ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (I : (Ideal (𝓞 K))⁰) : ℂ :=
  ∑ J ∈ divisorIdeals K I,
    ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-r) * χ (Ideal.absNorm (J : Ideal (𝓞 K)))

theorem idealDivisorSum_def (r : ℂ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (I : (Ideal (𝓞 K))⁰) :
    idealDivisorSum r K χ I = ∑ J ∈ divisorIdeals K I,
      ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-r) * χ (Ideal.absNorm (J : Ideal (𝓞 K))) :=
  rfl

@[simp]
theorem idealDivisorSum_one (r : ℂ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) :
    idealDivisorSum r K χ 1 = 1 := by
  simp [idealDivisorSum_def]

/-- The number of connected components `C_{r, K, \chi}` (in `ℕ∞`) of the closure in `ℂ` of the
range of `\sigma_{r, K, \chi}` over all nonzero integral ideals of `𝓞 K`. -/
noncomputable def connectedComponentCount (r : ℂ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) : ℕ∞ :=
  ENat.card (ConnectedComponents (closure (Set.range (idealDivisorSum r K χ))))

theorem connectedComponentCount_def (r : ℂ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) :
    connectedComponentCount r K χ =
      ENat.card (ConnectedComponents (closure (Set.range (idealDivisorSum r K χ)))) :=
  rfl

/-- A Dirichlet character `\chi` is real if it takes values exclusively in `{-1, 0, 1}`. -/
def IsRealCharacter {m : ℕ} (χ : DirichletCharacter ℂ m) : Prop :=
  ∀ n : ZMod m, χ n = -1 ∨ χ n = 0 ∨ χ n = 1

theorem isRealCharacter_iff {m : ℕ} (χ : DirichletCharacter ℂ m) :
    IsRealCharacter χ ↔ ∀ n : ZMod m, χ n = -1 ∨ χ n = 0 ∨ χ n = 1 :=
  Iff.rfl

@[simp]
theorem isRealCharacter_one {m : ℕ} : IsRealCharacter (1 : DirichletCharacter ℂ m) := by
  intro n
  by_cases hn : IsUnit n
  · right; right; exact MulChar.one_apply hn
  · right; left; exact MulChar.map_nonunit _ hn

theorem IsRealCharacter.im_eq_zero {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) (n : ZMod m) : (χ n).im = 0 := by
  rcases hχ n with h | h | h <;> simp [h]

theorem IsRealCharacter.re_mem {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hχ : IsRealCharacter χ) (n : ZMod m) :
    (χ n).re = -1 ∨ (χ n).re = 0 ∨ (χ n).re = 1 := by
  rcases hχ n with h | h | h <;> simp [h]

theorem idealDivisorSum_im_eq_zero {r : ℝ} {K : Type*} [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ) (I : (Ideal (𝓞 K))⁰) :
    (idealDivisorSum (r : ℂ) K χ I).im = 0 := by
  rw [idealDivisorSum_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  have hcast : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-(r : ℂ)) =
      (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    hχ.im_eq_zero, mul_zero]

/-- Real-valued expression for `\sigma_{r, K, \chi}` when `r : ℝ` and `χ` is a real character. -/
noncomputable def idealDivisorSumReal (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (I : (Ideal (𝓞 K))⁰) : ℝ :=
  ∑ J ∈ divisorIdeals K I,
    (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-r) * (χ (Ideal.absNorm (J : Ideal (𝓞 K)))).re

theorem idealDivisorSumReal_def (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (I : (Ideal (𝓞 K))⁰) :
    idealDivisorSumReal r K χ I = ∑ J ∈ divisorIdeals K I,
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-r) * (χ (Ideal.absNorm (J : Ideal (𝓞 K)))).re :=
  rfl

@[simp]
theorem idealDivisorSumReal_one (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) :
    idealDivisorSumReal r K χ 1 = 1 := by
  simp [idealDivisorSumReal_def]

theorem ofReal_idealDivisorSumReal {r : ℝ} {K : Type*} [Field K] [NumberField K]
    {m : ℕ} {χ : DirichletCharacter ℂ m} (hχ : IsRealCharacter χ) (I : (Ideal (𝓞 K))⁰) :
    (idealDivisorSumReal r K χ I : ℂ) = idealDivisorSum (r : ℂ) K χ I := by
  apply Complex.ext
  · rw [Complex.ofReal_re, idealDivisorSumReal_def, idealDivisorSum_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hcast : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-(r : ℂ)) =
        (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-r) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · rw [Complex.ofReal_im, idealDivisorSum_im_eq_zero hχ I]

/-- The classical twisted divisor function on positive integers `n : ℕ+`,
`\sigma_{r, \Q, \chi}(n) = \sum_{d \mid n} d^{-r} \chi(d)`. -/
noncomputable def natDivisorSum (r : ℂ) {m : ℕ} (χ : DirichletCharacter ℂ m) (n : ℕ+) : ℂ :=
  ∑ d ∈ (n : ℕ).divisors, ((d : ℝ) : ℂ) ^ (-r) * χ d

theorem natDivisorSum_def (r : ℂ) {m : ℕ} (χ : DirichletCharacter ℂ m) (n : ℕ+) :
    natDivisorSum r χ n = ∑ d ∈ (n : ℕ).divisors, ((d : ℝ) : ℂ) ^ (-r) * χ d :=
  rfl

/-- Number of rational primes `p ≤ x`. -/
noncomputable def primeCounting (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card

/-- Number of rational primes `p ≤ x` not dividing `m`. -/
noncomputable def primeCountingCoprime (m : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ Nat.Prime p ∧ ¬ p ∣ m)).card

theorem primeCounting_def (x : ℝ) :
    primeCounting x = ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card :=
  rfl

theorem primeCountingCoprime_def (m : ℕ) (x : ℝ) :
    primeCountingCoprime m x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ Nat.Prime p ∧ ¬ p ∣ m)).card :=
  rfl

theorem primeCountingCoprime_eq_card (m : ℕ) (x : ℝ) :
    primeCountingCoprime m x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ Nat.Prime p ∧ p.Coprime m)).card := by
  rw [primeCountingCoprime_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact and_congr_right fun _ ↦ and_congr_right fun hp ↦ hp.coprime_iff_not_dvd.symm

/-! ### Multiplicativity and rational bridge -/

/-- Canonical multiplicative equivalence between nonzero integral ideals of `𝓞 ℚ` and `ℕ+`. -/
noncomputable def ratIdealsEquivPNat : (Ideal (𝓞 ℚ))⁰ ≃* ℕ+ where
  toFun I := ⟨Ideal.absNorm (I : Ideal (𝓞 ℚ)), Ideal.absNorm_pos_of_nonZeroDivisors I⟩
  invFun n := ⟨Ideal.span {(n : 𝓞 ℚ)}, by
    rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr n.ne_zero⟩
  left_inv I := by
    apply Subtype.ext
    exact Rat.RingOfIntegers.ideal_span_absNorm_eq_self (I : Ideal (𝓞 ℚ))
  right_inv n := by
    apply PNat.coe_injective
    simp [Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank]
  map_mul' I J := by
    apply PNat.coe_injective
    change Ideal.absNorm ((I * J : (Ideal (𝓞 ℚ))⁰) : Ideal (𝓞 ℚ)) =
      Ideal.absNorm (I : Ideal (𝓞 ℚ)) * Ideal.absNorm (J : Ideal (𝓞 ℚ))
    rw [Submonoid.coe_mul, map_mul]

@[simp]
theorem ratIdealsEquivPNat_apply (I : (Ideal (𝓞 ℚ))⁰) :
    (ratIdealsEquivPNat I : ℕ) = Ideal.absNorm (I : Ideal (𝓞 ℚ)) :=
  rfl

@[simp]
theorem ratIdealsEquivPNat_symm_coe (n : ℕ+) :
    ((ratIdealsEquivPNat.symm n : (Ideal (𝓞 ℚ))⁰) : Ideal (𝓞 ℚ)) = Ideal.span {(n : 𝓞 ℚ)} :=
  rfl

theorem dvd_iff_absNorm_dvd_rat {I J : (Ideal (𝓞 ℚ))⁰} :
    (J : Ideal (𝓞 ℚ)) ∣ (I : Ideal (𝓞 ℚ)) ↔
      Ideal.absNorm (J : Ideal (𝓞 ℚ)) ∣ Ideal.absNorm (I : Ideal (𝓞 ℚ)) := by
  refine ⟨fun h ↦ Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h), fun h ↦ ?_⟩
  rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (J : Ideal (𝓞 ℚ)),
    ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (I : Ideal (𝓞 ℚ)),
    Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  exact Nat.cast_dvd_cast h

theorem idealDivisorSum_rat_eq (r : ℂ) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (I : (Ideal (𝓞 ℚ))⁰) :
    idealDivisorSum r ℚ χ I = natDivisorSum r χ (ratIdealsEquivPNat I) := by
  rw [idealDivisorSum_def, natDivisorSum_def]
  refine Finset.sum_bij (fun J _ ↦ Ideal.absNorm (J : Ideal (𝓞 ℚ))) ?_ ?_ ?_ ?_
  · intro J hJ
    rw [mem_divisorIdeals] at hJ
    exact Nat.mem_divisors.mpr ⟨dvd_iff_absNorm_dvd_rat.mp hJ, (ratIdealsEquivPNat I).ne_zero⟩
  · intro J₁ _ J₂ _ h
    exact ratIdealsEquivPNat.injective (PNat.coe_injective h)
  · intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (ratIdealsEquivPNat I).pos
    let dn : ℕ+ := ⟨d, hd0⟩
    refine ⟨ratIdealsEquivPNat.symm dn, ?_, ?_⟩
    · rw [mem_divisorIdeals, dvd_iff_absNorm_dvd_rat]
      have hsymm : Ideal.absNorm ((ratIdealsEquivPNat.symm dn : (Ideal (𝓞 ℚ))⁰) :
          Ideal (𝓞 ℚ)) = d := by
        rw [← ratIdealsEquivPNat_apply, MulEquiv.apply_symm_apply]
        rfl
      rw [hsymm]
      exact hdvd
    · rw [← ratIdealsEquivPNat_apply, MulEquiv.apply_symm_apply]
      rfl
  · intro J _
    rfl

theorem range_idealDivisorSum_rat (r : ℂ) {m : ℕ} (χ : DirichletCharacter ℂ m) :
    Set.range (idealDivisorSum r ℚ χ) = Set.range (natDivisorSum r χ) := by
  ext z
  simp only [Set.mem_range]
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨ratIdealsEquivPNat I, (idealDivisorSum_rat_eq r χ I).symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨ratIdealsEquivPNat.symm n, ?_⟩
    rw [idealDivisorSum_rat_eq, MulEquiv.apply_symm_apply]

theorem connectedComponentCount_rat (r : ℂ) {m : ℕ} (χ : DirichletCharacter ℂ m) :
    connectedComponentCount r ℚ χ =
      ENat.card (ConnectedComponents (closure (Set.range (natDivisorSum r χ)))) := by
  rw [connectedComponentCount_def, range_idealDivisorSum_rat]

/-- Splitting of divisor ideals for coprime nonzero integral ideals `A` and `B`. -/
theorem divisorIdeals_mul_of_isCoprime {K : Type*} [Field K] [NumberField K]
    {A B : (Ideal (𝓞 K))⁰} (hAB : IsCoprime (A : Ideal (𝓞 K)) (B : Ideal (𝓞 K))) :
    ∀ J ∈ divisorIdeals K (A * B),
      ∃! p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰,
        p.1 ∈ divisorIdeals K A ∧ p.2 ∈ divisorIdeals K B ∧ p.1 * p.2 = J := by
  classical
  intro J hJ
  rw [mem_divisorIdeals, Submonoid.coe_mul] at hJ
  have hJA_le : (A : Ideal (𝓞 K)) ≤ (J : Ideal (𝓞 K)) ⊔ (A : Ideal (𝓞 K)) := le_sup_right
  have hJB_le : (B : Ideal (𝓞 K)) ≤ (J : Ideal (𝓞 K)) ⊔ (B : Ideal (𝓞 K)) := le_sup_right
  have hJA_ne : (J : Ideal (𝓞 K)) ⊔ (A : Ideal (𝓞 K)) ≠ ⊥ := fun h ↦
    mem_nonZeroDivisors_iff_ne_zero.mp A.2 (le_bot_iff.mp (h ▸ hJA_le))
  have hJB_ne : (J : Ideal (𝓞 K)) ⊔ (B : Ideal (𝓞 K)) ≠ ⊥ := fun h ↦
    mem_nonZeroDivisors_iff_ne_zero.mp B.2 (le_bot_iff.mp (h ▸ hJB_le))
  let J₁ : (Ideal (𝓞 K))⁰ := ⟨(J : Ideal (𝓞 K)) ⊔ (A : Ideal (𝓞 K)),
    mem_nonZeroDivisors_of_ne_zero hJA_ne⟩
  let J₂ : (Ideal (𝓞 K))⁰ := ⟨(J : Ideal (𝓞 K)) ⊔ (B : Ideal (𝓞 K)),
    mem_nonZeroDivisors_of_ne_zero hJB_ne⟩
  have hAB_top : (A : Ideal (𝓞 K)) ⊔ (B : Ideal (𝓞 K)) = ⊤ := hAB.sup_eq
  have hmul_eq : (J₁ : Ideal (𝓞 K)) * (J₂ : Ideal (𝓞 K)) = (J : Ideal (𝓞 K)) := by
    have hmul_sup : ((J : Ideal (𝓞 K)) ⊔ (A : Ideal (𝓞 K))) *
        ((J : Ideal (𝓞 K)) ⊔ (B : Ideal (𝓞 K))) =
        (J : Ideal (𝓞 K)) * ((J : Ideal (𝓞 K)) ⊔ (A : Ideal (𝓞 K)) ⊔ (B : Ideal (𝓞 K))) ⊔
        (A : Ideal (𝓞 K)) * (B : Ideal (𝓞 K)) := by
      simp only [Ideal.sup_mul, Ideal.mul_sup]
      rw [mul_comm (A : Ideal (𝓞 K)) (J : Ideal (𝓞 K)), ← sup_assoc]
    have htop1 : (J : Ideal (𝓞 K)) ⊔ (A : Ideal (𝓞 K)) ⊔ (B : Ideal (𝓞 K)) = ⊤ := by
      rw [sup_assoc, hAB_top, sup_top_eq]
    have hAB_le_J : (A : Ideal (𝓞 K)) * (B : Ideal (𝓞 K)) ≤ (J : Ideal (𝓞 K)) :=
      Ideal.dvd_iff_le.mp hJ
    calc ((J₁ : Ideal (𝓞 K)) * (J₂ : Ideal (𝓞 K)))
        = (J : Ideal (𝓞 K)) * ⊤ ⊔ (A : Ideal (𝓞 K)) * (B : Ideal (𝓞 K)) := by
          rw [show (J₁ : Ideal (𝓞 K)) = (J : Ideal (𝓞 K)) ⊔ (A : Ideal (𝓞 K)) from rfl,
            show (J₂ : Ideal (𝓞 K)) = (J : Ideal (𝓞 K)) ⊔ (B : Ideal (𝓞 K)) from rfl,
            hmul_sup, htop1]
      _ = (J : Ideal (𝓞 K)) ⊔ (A : Ideal (𝓞 K)) * (B : Ideal (𝓞 K)) := by rw [Ideal.mul_top]
      _ = (J : Ideal (𝓞 K)) := sup_eq_left.mpr hAB_le_J
  refine ⟨⟨J₁, J₂⟩, ⟨mem_divisorIdeals.mpr (Ideal.dvd_iff_le.mpr hJA_le),
    mem_divisorIdeals.mpr (Ideal.dvd_iff_le.mpr hJB_le), Subtype.ext hmul_eq⟩, ?_⟩
  rintro ⟨K₁, K₂⟩ ⟨hK₁, hK₂, rfl⟩
  rw [mem_divisorIdeals] at hK₁ hK₂
  have hK₁_ge : (A : Ideal (𝓞 K)) ≤ (K₁ : Ideal (𝓞 K)) := Ideal.dvd_iff_le.mp hK₁
  have hK₂_ge : (B : Ideal (𝓞 K)) ≤ (K₂ : Ideal (𝓞 K)) := Ideal.dvd_iff_le.mp hK₂
  have hK₂A_top : (K₂ : Ideal (𝓞 K)) ⊔ (A : Ideal (𝓞 K)) = ⊤ :=
    eq_top_iff.mpr (hAB_top ▸ sup_le le_sup_right (hK₂_ge.trans le_sup_left))
  have hK₁B_top : (K₁ : Ideal (𝓞 K)) ⊔ (B : Ideal (𝓞 K)) = ⊤ :=
    eq_top_iff.mpr (hAB_top ▸ sup_le (hK₁_ge.trans le_sup_left) le_sup_right)
  have h1 : (J₁ : Ideal (𝓞 K)) = (K₁ : Ideal (𝓞 K)) := by
    change (K₁ * K₂ : (Ideal (𝓞 K))⁰).1 ⊔ (A : Ideal (𝓞 K)) = (K₁ : Ideal (𝓞 K))
    rw [Submonoid.coe_mul, Ideal.mul_sup_eq_of_coprime_right hK₂A_top]
    exact sup_eq_left.mpr hK₁_ge
  have h2 : (J₂ : Ideal (𝓞 K)) = (K₂ : Ideal (𝓞 K)) := by
    change (K₁ * K₂ : (Ideal (𝓞 K))⁰).1 ⊔ (B : Ideal (𝓞 K)) = (K₂ : Ideal (𝓞 K))
    rw [Submonoid.coe_mul, mul_comm (K₁ : Ideal (𝓞 K)) (K₂ : Ideal (𝓞 K)),
      Ideal.mul_sup_eq_of_coprime_right hK₁B_top]
    exact sup_eq_left.mpr hK₂_ge
  exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)

theorem idealDivisorSum_mul_of_isCoprime (r : ℂ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) {A B : (Ideal (𝓞 K))⁰}
    (hAB : IsCoprime (A : Ideal (𝓞 K)) (B : Ideal (𝓞 K))) :
    idealDivisorSum r K χ (A * B) = idealDivisorSum r K χ A * idealDivisorSum r K χ B := by
  classical
  have hf_mul : ∀ J₁ J₂ : (Ideal (𝓞 K))⁰,
      ((Ideal.absNorm ((J₁ * J₂ : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-r) *
          χ (Ideal.absNorm ((J₁ * J₂ : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) =
        (((Ideal.absNorm (J₁ : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-r) *
            χ (Ideal.absNorm (J₁ : Ideal (𝓞 K)))) *
          (((Ideal.absNorm (J₂ : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-r) *
            χ (Ideal.absNorm (J₂ : Ideal (𝓞 K)))) := by
    intro J₁ J₂
    rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, Nat.cast_mul,
      Complex.ofReal_mul, map_mul,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  rw [idealDivisorSum_def, idealDivisorSum_def, idealDivisorSum_def, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰) _ ↦ p.1 * p.2)
    ?_ ?_ ?_ ?_).symm
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [mem_divisorIdeals] at hp1 hp2 ⊢
    rw [Submonoid.coe_mul]
    exact mul_dvd_mul hp1 hp2
  · intro p hp q hq hpq
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    have huniq := divisorIdeals_mul_of_isCoprime hAB (p.1 * p.2) (by
      rw [mem_divisorIdeals, Submonoid.coe_mul]
      exact mul_dvd_mul (mem_divisorIdeals.mp hp1) (mem_divisorIdeals.mp hp2))
    exact huniq.unique ⟨hp1, hp2, rfl⟩ ⟨hq1, hq2, hpq.symm⟩
  · intro J hJ
    obtain ⟨p, ⟨hp1, hp2, hpJ⟩, _⟩ := divisorIdeals_mul_of_isCoprime hAB J hJ
    exact ⟨p, Finset.mem_product.mpr ⟨hp1, hp2⟩, hpJ⟩
  · intro p _
    exact (hf_mul p.1 p.2).symm

theorem idealDivisorSumReal_mul_of_isCoprime (r : ℝ) (K : Type*) [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (hχ : IsRealCharacter χ) {A B : (Ideal (𝓞 K))⁰}
    (hAB : IsCoprime (A : Ideal (𝓞 K)) (B : Ideal (𝓞 K))) :
    idealDivisorSumReal r K χ (A * B) =
      idealDivisorSumReal r K χ A * idealDivisorSumReal r K χ B := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_idealDivisorSumReal hχ, ofReal_idealDivisorSumReal hχ,
    ofReal_idealDivisorSumReal hχ, idealDivisorSum_mul_of_isCoprime _ K χ hAB]

/-! ### Connected components and interval topology -/

private noncomputable def equivConnectedComponentsOfHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y :=
  (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y ↦ by
    obtain ⟨x, rfl⟩ := e.surjective y
    have hpre : (e ⁻¹' {e x}) = {x} := by
      ext z
      simp
    rw [hpre]
    exact isConnected_singleton).toEquiv

/-- Embedding `ℝ` into `ℂ` preserves the connected component count of subsets. -/
theorem enatCard_connectedComponents_ofReal_image (S : Set ℝ) :
    ENat.card (ConnectedComponents (((↑) : ℝ → ℂ) '' S)) =
      ENat.card (ConnectedComponents S) := by
  have he : Homeomorph S (((↑) : ℝ → ℂ) '' S) :=
    Complex.isometry_ofReal.isEmbedding.homeomorphImage S
  exact ENat.card_congr (equivConnectedComponentsOfHomeomorph he.symm)

private theorem isClosed_ofReal_image_closure (S : Set ℝ) :
    closure (((↑) : ℝ → ℂ) '' S) = ((↑) : ℝ → ℂ) '' closure S := by
  have hcl : IsClosed (((↑) : ℝ → ℂ) '' closure S) := by
    have he := Complex.ofRealLI.isometry.isClosedEmbedding
    exact he.isClosed_iff_image_isClosed.mp isClosed_closure
  refine subset_antisymm ?_ ?_
  · exact closure_minimal (Set.image_mono subset_closure) hcl
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_closure_image Complex.continuous_ofReal.continuousAt hx

theorem connectedComponentCount_eq_real {r : ℝ} {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (χ : DirichletCharacter ℂ m) (hχ : IsRealCharacter χ) :
    connectedComponentCount (r : ℂ) K χ =
      ENat.card (ConnectedComponents (closure (Set.range (idealDivisorSumReal r K χ)))) := by
  rw [connectedComponentCount_def]
  have hrange : Set.range (idealDivisorSum (r : ℂ) K χ) =
      ((↑) : ℝ → ℂ) '' Set.range (idealDivisorSumReal r K χ) := by
    ext z
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨I, rfl⟩
      exact ⟨idealDivisorSumReal r K χ I, ⟨I, rfl⟩, ofReal_idealDivisorSumReal hχ I⟩
    · rintro ⟨x, ⟨I, rfl⟩, rfl⟩
      exact ⟨I, (ofReal_idealDivisorSumReal hχ I).symm⟩
  rw [hrange, isClosed_ofReal_image_closure]
  exact enatCard_connectedComponents_ofReal_image _

/-- Lower bound on connected components from a finite partition into nonempty subsets with
pairwise disjoint closures in the full ambient space. -/
theorem enatCard_connectedComponents_ge_of_finite_partition {X : Type*} [TopologicalSpace X]
    {S : Set X} {ι : Type*} [Finite ι] (U : ι → Set X) (hcov : S = ⋃ i, U i)
    (hne : ∀ i, (U i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (closure (U i)) (closure (U j))) :
    (Nat.card ι : ℕ∞) ≤ ENat.card (ConnectedComponents (closure S)) := by
  classical
  have hcl : closure S = ⋃ i, closure (U i) := by
    rw [hcov, closure_iUnion_of_finite]
  have hopen : ∀ i, IsOpen {x : closure S | (x : X) ∈ closure (U i)} := by
    intro i
    rw [← isClosed_compl_iff]
    have hcomp : {x : closure S | (x : X) ∈ closure (U i)}ᶜ =
        ((↑) : closure S → X) ⁻¹' (⋃ j ≠ i, closure (U j)) := by
      ext ⟨x, hx⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, ne_eq]
      constructor
      · intro hnot
        rw [hcl, Set.mem_iUnion] at hx
        obtain ⟨j, hj⟩ := hx
        exact ⟨j, fun hji ↦ hnot (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hxi
        exact Set.disjoint_left.mp (hdisj (Ne.symm hji)) hxi hj
    rw [hcomp]
    refine IsClosed.preimage continuous_subtype_val ?_
    exact isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  let V : ι → Set (closure S) := fun i ↦ ((↑) : closure S → X) ⁻¹' closure (U i)
  have hV_clopen : ∀ i, IsClopen (V i) := fun i ↦
    ⟨isClosed_closure.preimage continuous_subtype_val, hopen i⟩
  have hV_disj : Pairwise (Function.onFun Disjoint V) :=
    fun i j hij ↦ (hdisj hij).preimage _
  have hV_union : ⋃ i, V i = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, V, Set.mem_preimage, Set.mem_univ, iff_true]
    rwa [hcl, Set.mem_iUnion] at hx
  have hV_ne : ∀ i, (V i).Nonempty := by
    intro i
    obtain ⟨x, hx⟩ := hne i
    have hxS : x ∈ closure S := subset_closure (hcov ▸ Set.mem_iUnion_of_mem i hx)
    exact ⟨⟨x, hxS⟩, subset_closure hx⟩
  have heq : ENat.card (ConnectedComponents (closure S)) =
      ENat.card (Σ i, ConnectedComponents (V i)) :=
    ENat.card_congr (ConnectedComponents.equivOfIsClopen hV_clopen hV_disj hV_union)
  have hinj : Function.Injective (fun i : ι ↦
      (⟨i, ConnectedComponents.mk ⟨(hV_ne i).some, (hV_ne i).some_mem⟩⟩ :
        Σ j, ConnectedComponents (V j))) := by
    intro i j hij
    exact (Sigma.ext_iff.mp hij).1
  have hle : ENat.card ι ≤ ENat.card (Σ i, ConnectedComponents (V i)) :=
    ENat.card_le_card_of_injective hinj
  rw [← heq] at hle
  simpa only [ENat.card_eq_coe_natCard] using hle

/-- A nonempty subset of `ℝ` admitting `M` strictly increasing points `g 0 < ... < g (M - 1)`
outside `S` together with witness points `x 0 < g 0 < x 1 < ... < g (M - 1) < x M` in `S` has at
least `M + 1` connected components. -/
theorem enatCard_connectedComponents_ge_of_separating_points {S : Set ℝ} {M : ℕ}
    (g : Fin M → ℝ) (hg_mono : StrictMono g) (hg_nmem : ∀ i, g i ∉ S)
    (w : Fin (M + 1) → ℝ) (hw_mem : ∀ k, w k ∈ S)
    (hw_lt : ∀ i : Fin M, w i.castSucc < g i)
    (hw_gt : ∀ i : Fin M, g i < w i.succ) :
    ((M + 1 : ℕ) : ℕ∞) ≤ ENat.card (ConnectedComponents S) := by
  classical
  cases M with
  | zero =>
      have : Nonempty S := ⟨⟨w 0, hw_mem 0⟩⟩
      simpa using
        (ENat.one_le_card_iff_nonempty (ConnectedComponents S)).mpr
          (inferInstance : Nonempty (ConnectedComponents S))
  | succ m =>
      let U : Fin (m + 2) → Set S := fun k ↦
        if hk0 : k.val = 0 then {x : S | (x : ℝ) < g ⟨0, Nat.zero_lt_succ m⟩}
        else if hk1 : k.val = m + 1 then {x : S | g ⟨m, Nat.lt_succ_self m⟩ < (x : ℝ)}
        else {x : S | g ⟨k.val - 1, by omega⟩ < (x : ℝ) ∧ (x : ℝ) < g ⟨k.val, by omega⟩}
      have hU_open : ∀ k, IsOpen (U k) := by
        intro k
        dsimp only [U]
        split_ifs
        · exact isOpen_Iio.preimage continuous_subtype_val
        · exact isOpen_Ioi.preimage continuous_subtype_val
        · exact (isOpen_Ioi.inter isOpen_Iio).preimage continuous_subtype_val
      have hU_disj : Pairwise (Function.onFun Disjoint U) := by
        intro a b hab
        rw [Function.onFun, Set.disjoint_left]
        intro ⟨x, hx⟩ hxa hxb
        wlog hlt : a.val < b.val generalizing a b
        · exact this hab.symm hxb hxa (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (Fin.val_ne_iff.mpr hab).symm)
        dsimp only [U] at hxa hxb
        split_ifs at hxa with ha0 ha1 <;> split_ifs at hxb with hb0 hb1
        · omega
        · have := hg_mono.monotone (show (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≤
              ⟨m, Nat.lt_succ_self m⟩ by simp)
          linarith [Set.mem_ofPred_eq.mp hxa, Set.mem_ofPred_eq.mp hxb]
        · have := hg_mono.monotone (show (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≤
              ⟨b.val - 1, by omega⟩ by simp)
          linarith [Set.mem_ofPred_eq.mp hxa, (Set.mem_ofPred_eq.mp hxb).1]
        · omega
        · omega
        · omega
        · omega
        · have := hg_mono.monotone (show (⟨a.val, by omega⟩ : Fin (m + 1)) ≤
              ⟨m, Nat.lt_succ_self m⟩ by simp [Fin.le_def]; omega)
          linarith [(Set.mem_ofPred_eq.mp hxa).2, Set.mem_ofPred_eq.mp hxb]
        · have := hg_mono.monotone (show (⟨a.val, by omega⟩ : Fin (m + 1)) ≤
              ⟨b.val - 1, by omega⟩ by simp [Fin.le_def]; omega)
          linarith [(Set.mem_ofPred_eq.mp hxa).2, (Set.mem_ofPred_eq.mp hxb).1]
      have hU_union : ⋃ k, U k = Set.univ := by
        ext ⟨x, hx⟩
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases h0 : x < g ⟨0, Nat.zero_lt_succ m⟩
        · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
          dsimp only [U]
          rw [dite_eq_left (rfl : (0 : ℕ) = 0)]
          exact h0
        · by_cases hm : g ⟨m, Nat.lt_succ_self m⟩ < x
          · refine ⟨⟨m + 1, Nat.lt_succ_self _⟩, ?_⟩
            dsimp only [U]
            rw [dite_eq_right (by omega : (m + 1 : ℕ) ≠ 0),
              dite_eq_left (rfl : m + 1 = m + 1)]
            exact hm
          · have hex : ∃ n, ∃ (hn : n < m + 1), x < g ⟨n, hn⟩ := by
              refine ⟨m, Nat.lt_succ_self m, lt_of_le_of_ne (le_of_not_gt hm) ?_⟩
              intro heq
              exact hg_nmem ⟨m, Nat.lt_succ_self m⟩ (heq ▸ hx)
            let j₀ := Nat.find hex
            have hj₀_spec := Nat.find_spec hex
            obtain ⟨hj₀_lt, hj₀_val⟩ := hj₀_spec
            have hj₀_pos : 0 < j₀ := by
              by_contra hzero
              have hz : j₀ = 0 := by omega
              have hfin : (⟨j₀, hj₀_lt⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ :=
                Fin.ext hz
              exact h0 (hfin ▸ hj₀_val)
            have hprev_nlt : ¬ x < g ⟨j₀ - 1, by omega⟩ := by
              intro hcontr
              have hle_find := Nat.find_min' hex ⟨by omega, hcontr⟩
              omega
            have hprev_lt : g ⟨j₀ - 1, by omega⟩ < x := by
              refine lt_of_le_of_ne (le_of_not_gt hprev_nlt) ?_
              intro heq
              exact hg_nmem ⟨j₀ - 1, by omega⟩ (heq ▸ hx)
            refine ⟨⟨j₀, by omega⟩, ?_⟩
            dsimp only [U]
            rw [dite_eq_right (by omega : j₀ ≠ 0), dite_eq_right (by omega : j₀ ≠ m + 1)]
            exact ⟨hprev_lt, hj₀_val⟩
      have hU_clopen : ∀ k, IsClopen (U k) := by
        intro k
        refine ⟨?_, hU_open k⟩
        rw [← isOpen_compl_iff]
        have hcomp : (U k)ᶜ = ⋃ j ≠ k, U j := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_iUnion, ne_eq]
          constructor
          · intro hx
            have hx' : x ∈ ⋃ j, U j := hU_union ▸ Set.mem_univ x
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
            exact ⟨j, fun hjk ↦ hx (hjk ▸ hj), hj⟩
          · rintro ⟨j, hjk, hj⟩ hxk
            exact Set.disjoint_left.mp (hU_disj hjk) hj hxk
        rw [hcomp]
        exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hU_open j
      have hU_ne : ∀ k, (U k).Nonempty := by
        intro k
        refine ⟨⟨w k, hw_mem k⟩, ?_⟩
        dsimp only [U]
        split_ifs with hk0 hk1
        · have hk_eq : k = (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc := Fin.ext hk0
          simpa [hk_eq] using hw_lt ⟨0, Nat.zero_lt_succ m⟩
        · have hk_eq : k = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ := Fin.ext hk1
          simpa [hk_eq] using hw_gt ⟨m, Nat.lt_succ_self m⟩
        · have hk_succ : k = (⟨k.val - 1, by omega⟩ : Fin (m + 1)).succ :=
            Fin.ext (by simp; omega)
          exact ⟨hk_succ ▸ hw_gt ⟨k.val - 1, by omega⟩, hw_lt ⟨k.val, by omega⟩⟩
      have heq := ENat.card_congr (ConnectedComponents.equivOfIsClopen hU_clopen hU_disj hU_union)
      have hinj : Function.Injective (fun k : Fin (m + 2) ↦
          (⟨k, ConnectedComponents.mk ⟨(hU_ne k).some, (hU_ne k).some_mem⟩⟩ :
            Σ j, ConnectedComponents (U j))) := by
        intro k₁ k₂ hk
        exact (Sigma.ext_iff.mp hk).1
      have hle : ENat.card (Fin (m + 2)) ≤ ENat.card (Σ j, ConnectedComponents (U j)) :=
        ENat.card_le_card_of_injective hinj
      rw [← heq, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hle

/-- Exact connected-component count `M` for a union of `M` nonempty pairwise separated closed
bounded intervals `Icc (a i) (b i)` in `ℝ` (ordered so `b i < a j` for `i < j`). -/
theorem enatCard_connectedComponents_eq_of_separated_intervals {M : ℕ} (a b : Fin M → ℝ)
    (hab : ∀ i, a i ≤ b i) (hsep : ∀ i j : Fin M, i < j → b i < a j) :
    ENat.card (ConnectedComponents (⋃ i, Set.Icc (a i) (b i))) = M := by
  classical
  let S : Set ℝ := ⋃ i, Set.Icc (a i) (b i)
  let U : Fin M → Set S := fun i ↦ ((↑) : S → ℝ) ⁻¹' Set.Icc (a i) (b i)
  have hU_closed : ∀ i, IsClosed (U i) := fun i ↦
    isClosed_Icc.preimage continuous_subtype_val
  have hU_disj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ⟨x, _⟩ hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [(Set.mem_Icc.mp hxi).2, (Set.mem_Icc.mp hxj).1, hsep i j hlt]
    · linarith [(Set.mem_Icc.mp hxj).2, (Set.mem_Icc.mp hxi).1, hsep j i hgt]
  have hU_union : ⋃ i, U i = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, U, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp hx
  have hU_open : ∀ i, IsOpen (U i) := by
    intro i
    rw [← isClosed_compl_iff]
    have hcomp : (U i)ᶜ = ⋃ j ≠ i, U j := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, ne_eq]
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU_union ▸ Set.mem_univ x)
        exact ⟨j, fun hji ↦ hx (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hxi
        exact Set.disjoint_left.mp (hU_disj hji) hj hxi
    rw [hcomp]
    exact isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ hU_closed j
  have hU_clopen : ∀ i, IsClopen (U i) := fun i ↦ ⟨hU_closed i, hU_open i⟩
  have hU_conn : ∀ i, IsConnected (U i) := by
    intro i
    have himg : ((↑) : S → ℝ) '' U i = Set.Icc (a i) (b i) := by
      ext x
      simp only [Set.mem_image, U, Set.mem_preimage, Subtype.exists]
      exact ⟨fun ⟨y, _, hy, heq⟩ ↦ heq ▸ hy,
        fun hx ↦ ⟨x, Set.mem_iUnion_of_mem i hx, hx, rfl⟩⟩
    have heq : IsPreconnected (((↑) : S → ℝ) '' U i) :=
      (himg ▸ isConnected_Icc (hab i)).isPreconnected
    have hpre : IsPreconnected (U i) := IsInducing.subtypeVal.isPreconnected_image.mp heq
    have hne : (U i).Nonempty :=
      ⟨⟨a i, Set.mem_iUnion_of_mem i (Set.left_mem_Icc.mpr (hab i))⟩, Set.left_mem_Icc.mpr (hab i)⟩
    exact ⟨hne, hpre⟩
  have he := ConnectedComponents.equivOfIsClopenOfIsConnected hU_clopen hU_disj hU_union hU_conn
  rw [ENat.card_congr he, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- Insert one closed bounded interval `(x, y)` into an already sorted strictly separated list of
nonempty closed bounded intervals, merging overlaps while preserving union equality. -/
private noncomputable def insertInterval : ℝ × ℝ → List (ℝ × ℝ) → List (ℝ × ℝ)
  | p, [] => [p]
  | p, q :: L =>
      if p.2 < q.1 then p :: q :: L
      else if q.2 < p.1 then q :: insertInterval p L
      else insertInterval (min p.1 q.1, max p.2 q.2) L

private def IsSeparatedList : List (ℝ × ℝ) → Prop
  | [] => True
  | p :: L => p.1 ≤ p.2 ∧ (∀ q ∈ L, p.2 < q.1) ∧ IsSeparatedList L

private theorem mem_insertInterval_le (p : ℝ × ℝ) (hp : p.1 ≤ p.2) :
    ∀ L, IsSeparatedList L → IsSeparatedList (insertInterval p L) := by
  intro L hL
  induction L generalizing p with
  | nil =>
      exact ⟨hp, fun _ h ↦ by simp at h, trivial⟩
  | cons q L ih =>
      rcases hL with ⟨hq, hq_sep, hL_sep⟩
      dsimp [insertInterval]
      split_ifs with h1 h2
      · exact ⟨hp, fun r hr ↦ by
          rcases List.mem_cons.mp hr with rfl | hrL
          · exact h1
          · exact lt_trans (lt_of_lt_of_le h1 hq) (hq_sep r hrL), hq, hq_sep, hL_sep⟩
      · refine ⟨hq, ?_, ih p hp hL_sep⟩
        intro r hr
        have hin : ∀ p' L', (∀ t ∈ L', q.2 < t.1) → q.2 < p'.1 →
            ∀ r ∈ insertInterval p' L', q.2 < r.1 := by
          intro p' L'
          induction L' generalizing p' with
          | nil =>
              intro _ hp' r hr'
              simp only [insertInterval, List.mem_singleton] at hr'
              exact hr' ▸ hp'
          | cons t' L' ih' =>
              intro hL' hp' r hr'
              dsimp [insertInterval] at hr'
              split_ifs at hr'
              · rcases List.mem_cons.mp hr' with rfl | hr''
                · exact hp'
                · exact hL' r hr''
              · rcases List.mem_cons.mp hr' with hr_eq | hr''
                · exact hr_eq ▸ hL' t' List.mem_cons_self
                · exact ih' p' (fun u hu ↦ hL' u (List.mem_cons_of_mem _ hu)) hp' r hr''
              · exact ih' (min p'.1 t'.1, max p'.2 t'.2)
                  (fun u hu ↦ hL' u (List.mem_cons_of_mem _ hu))
                  (lt_min hp' (hL' t' List.mem_cons_self)) r hr'
        exact hin p L hq_sep h2 r hr
      · have hmin : min p.1 q.1 ≤ max p.2 q.2 :=
          le_trans (min_le_left _ _) (hp.trans (le_max_left _ _))
        exact ih (min p.1 q.1, max p.2 q.2) hmin hL_sep

private theorem biUnion_list_cons (q : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    (⋃ r ∈ (q :: L), Set.Icc r.1 r.2) = Set.Icc q.1 q.2 ∪ ⋃ r ∈ L, Set.Icc r.1 r.2 := by
  ext x
  simp

private theorem biUnion_insertInterval (p : ℝ × ℝ) (hp : p.1 ≤ p.2) :
    ∀ L, IsSeparatedList L →
      (⋃ q ∈ insertInterval p L, Set.Icc q.1 q.2) =
        Set.Icc p.1 p.2 ∪ (⋃ q ∈ L, Set.Icc q.1 q.2) := by
  intro L hL
  induction L generalizing p with
  | nil => simp [insertInterval]
  | cons q L ih =>
      rcases hL with ⟨hq, _, hL_sep⟩
      dsimp [insertInterval]
      split_ifs with h1 h2
      · rw [biUnion_list_cons, biUnion_list_cons]
      · rw [biUnion_list_cons, biUnion_list_cons, ih p hp hL_sep, Set.union_left_comm]
      · have hmin : min p.1 q.1 ≤ max p.2 q.2 :=
          le_trans (min_le_left _ _) (hp.trans (le_max_left _ _))
        rw [ih _ hmin hL_sep, biUnion_list_cons]
        have hIcc_eq : Set.Icc (min p.1 q.1) (max p.2 q.2) =
            Set.Icc p.1 p.2 ∪ Set.Icc q.1 q.2 := by
          have hpq : p.1 ≤ q.2 ∧ q.1 ≤ p.2 := ⟨not_lt.mp h2, not_lt.mp h1⟩
          ext x
          simp only [Set.mem_Icc, Set.mem_union, min_le_iff, le_max_iff]
          constructor
          · rintro ⟨hx1, hx2⟩
            rcases hx1 with hxp | hxq <;> rcases hx2 with hxp' | hxq'
            · exact Or.inl ⟨hxp, hxp'⟩
            · by_cases hxp2 : x ≤ p.2
              · exact Or.inl ⟨hxp, hxp2⟩
              · exact Or.inr ⟨hpq.2.trans (le_of_not_ge hxp2), hxq'⟩
            · by_cases hxq2 : x ≤ q.2
              · exact Or.inr ⟨hxq, hxq2⟩
              · exact Or.inl ⟨hpq.1.trans (le_of_not_ge hxq2), hxp'⟩
            · exact Or.inr ⟨hxq, hxq'⟩
          · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
            · exact ⟨Or.inl h1', Or.inl h2'⟩
            · exact ⟨Or.inr h1', Or.inr h2'⟩
        rw [hIcc_eq, Set.union_assoc]

/-- Any finite union of nonempty closed bounded intervals in `ℝ` decomposes as a finite union of
nonempty pairwise separated closed bounded intervals. -/
private theorem exists_separated_intervals_of_list :
    ∀ L : List (ℝ × ℝ), (∀ p ∈ L, p.1 ≤ p.2) →
      ∃ n : ℕ, ∃ (a b : Fin n → ℝ), (∀ i, a i ≤ b i) ∧ (∀ i j : Fin n, i < j → b i < a j) ∧
        (⋃ p ∈ L, Set.Icc p.1 p.2) = ⋃ i : Fin n, Set.Icc (a i) (b i) := by
  have hmerge : ∀ L : List (ℝ × ℝ), (∀ p ∈ L, p.1 ≤ p.2) →
      ∃ L' : List (ℝ × ℝ), IsSeparatedList L' ∧
        (⋃ p ∈ L, Set.Icc p.1 p.2) = ⋃ q ∈ L', Set.Icc q.1 q.2 := by
    intro L hpL
    induction L with
    | nil => exact ⟨[], trivial, rfl⟩
    | cons p L ih =>
        obtain ⟨L', hL'_sep, hL'_eq⟩ := ih (fun q hq ↦ hpL q (List.mem_cons_of_mem _ hq))
        have hp : p.1 ≤ p.2 := hpL p List.mem_cons_self
        refine ⟨insertInterval p L', mem_insertInterval_le p hp L' hL'_sep, ?_⟩
        rw [biUnion_list_cons, hL'_eq, biUnion_insertInterval p hp L' hL'_sep]
  intro L hpL
  obtain ⟨L', hL'_sep, hL'_eq⟩ := hmerge L hpL
  have hvec : ∀ K : List (ℝ × ℝ), IsSeparatedList K →
      ∃ (a b : Fin K.length → ℝ), (∀ i, a i ≤ b i) ∧ (∀ i j : Fin K.length, i < j → b i < a j) ∧
        (⋃ q ∈ K, Set.Icc q.1 q.2) = ⋃ i : Fin K.length, Set.Icc (a i) (b i) := by
    intro K hK
    refine ⟨fun i ↦ (K.get i).1, fun i ↦ (K.get i).2, ?_, ?_, ?_⟩
    · intro i
      have hi : ∀ M : List (ℝ × ℝ), IsSeparatedList M →
          ∀ j : Fin M.length, (M.get j).1 ≤ (M.get j).2 := by
        intro M hM
        induction M with
        | nil => intro j; exact Fin.elim0 j
        | cons r M ihM =>
            intro j
            refine Fin.cases hM.1 (fun j' ↦ ihM hM.2.2 j') j
      exact hi K hK i
    · intro i j hij
      have hsep : ∀ M : List (ℝ × ℝ), IsSeparatedList M →
          ∀ u v : Fin M.length, u < v → (M.get u).2 < (M.get v).1 := by
        intro M hM
        induction M with
        | nil => intro u; exact Fin.elim0 u
        | cons r M ihM =>
            intro u v huv
            rcases u with ⟨u, hu⟩
            rcases v with ⟨v, hv⟩
            cases u with
            | zero =>
                cases v with
                | zero => exact absurd huv (lt_irrefl _)
                | succ v' => exact hM.2.1 _ (List.get_mem M ⟨v', Nat.lt_of_succ_lt_succ hv⟩)
            | succ u' =>
                cases v with
                | zero => exact absurd huv (Nat.not_lt_zero _)
                | succ v' =>
                    exact ihM hM.2.2 ⟨u', Nat.lt_of_succ_lt_succ hu⟩ ⟨v', Nat.lt_of_succ_lt_succ hv⟩
                      (Nat.lt_of_succ_lt_succ huv)
      exact hsep K hK i j hij
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨q, hqK, hxq⟩
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hqK
        exact ⟨i, hi ▸ hxq⟩
      · rintro ⟨i, hxi⟩
        exact ⟨K.get i, List.get_mem K i, hxi⟩
  obtain ⟨a, b, hab, hsep, heq⟩ := hvec L' hL'_sep
  exact ⟨L'.length, a, b, hab, hsep, hL'_eq.trans heq⟩

/-- Any finite union of closed bounded intervals in `ℝ` has finitely many connected components,
and is a finite union of pairwise separated closed bounded intervals. -/
theorem enatCard_connectedComponents_biUnion_Icc_lt_top {ι : Type*} [Finite ι]
    (a b : ι → ℝ) :
    ENat.card (ConnectedComponents (⋃ i, Set.Icc (a i) (b i))) < ⊤ := by
  classical
  have := Fintype.ofFinite ι
  let L : List (ℝ × ℝ) := ((Finset.univ : Finset ι).filter fun i ↦ a i ≤ b i).toList.map
    fun i ↦ (a i, b i)
  have hpL : ∀ p ∈ L, p.1 ≤ p.2 := by
    intro p hp
    simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact hi
  have hU : (⋃ i, Set.Icc (a i) (b i)) = ⋃ p ∈ L, Set.Icc p.1 p.2 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, L, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi1, hi2⟩
      exact ⟨(a i, b i), ⟨i, hi1.trans hi2, rfl⟩, hi1, hi2⟩
    · rintro ⟨p, ⟨i, _, rfl⟩, hx⟩
      exact ⟨i, hx⟩
  obtain ⟨n, a', b', hab', hsep', heq⟩ := exists_separated_intervals_of_list L hpL
  rw [hU, heq, enatCard_connectedComponents_eq_of_separated_intervals a' b' hab' hsep']
  exact ENat.natCast_lt_top n

/-- Every finite union of closed bounded real intervals is closed in `ℝ`. -/
theorem isClosed_iUnion_Icc {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    IsClosed (⋃ i, Set.Icc (a i) (b i)) :=
  isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc

/-- Every finite union of closed bounded real intervals is bounded in `ℝ`. -/
theorem isBounded_iUnion_Icc {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    Bornology.IsBounded (⋃ i, Set.Icc (a i) (b i)) := by
  classical
  exact Bornology.isBounded_iUnion.mpr fun _ ↦ Metric.isBounded_Icc _ _

end Papers.arxiv_2605_26482
