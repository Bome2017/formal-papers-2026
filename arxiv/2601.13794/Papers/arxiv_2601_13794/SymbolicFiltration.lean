module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehrdad Nasernejad, Jonathan Toledo,
   "Asymptotic Properties of Filtrations of Ideals", arXiv:2601.13794,
   https://arxiv.org/abs/2601.13794. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Filtration.IntegralClosure
public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import PaperLib.RingTheory.Ideal.SymbolicPower
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

import PaperLib.RingTheory.Filtration.NormalTangentCone

/-!
# Filtrations of Ideals, Prime Avoidance, and Symbolic Filtrations

This module formalizes the foundational theory of multiplicative filtrations of ideals, symbolic
powers over minimal primes, non-unital prime avoidance with at most two non-prime ideals, and the
symbolic filtration $\mathcal{F}_{\mathrm{sym}}$ associated with an arbitrary filtration
$\mathcal{F}$ under standard Lean axioms.

Given a multiplicative filtration $F : \mathbb{N} \to \mathrm{Ideal}\,R$
(`Ideal.IsMulFiltration F`), all positive levels $F(i)$ ($i \ge 1$) share the same radical and the
same set of minimal prime ideals $\mathrm{Min}(F(1))$. For any ideal $I$, the $n$-th minimal-prime
symbolic power
`symbolicPower I n` ($I^{(n)} = \bigcap_{\mathfrak{p} \in \mathrm{Min}(I)} (I^n R_{\mathfrak{p}}
\cap R)$) and the first symbolic power `firstSymbolicPower I` ($I^{(1)}$) are constructed via
scalar saturation outside minimal primes and shown to agree both with localization contraction at
minimal primes and with the intersection of the isolated primary components in any minimal primary
decomposition of $I$. Associating $I_{(0)} = R$ and $I_{(i)} = F(i)^{(1)}$ ($i \ge 1$) to any
filtration $F$ yields the symbolic filtration `symbolicFiltration F`, which is again a
multiplicative filtration of $R$, idempotent as an operator on filtrations, and recovers
`symbolicPower I` on the $I$-adic filtration $i \mapsto I^i$.

## Main declarations

* `Papers.arxiv_2601_13794.isMulFiltration_iff_paper`,
  `Papers.arxiv_2601_13794.isMulFiltration_pow`,
  `Papers.arxiv_2601_13794.isMulFiltration_integralClosure_pow`: stepwise characterization of
  `Ideal.IsMulFiltration` and filtration instances for ordinary powers and integral closures of
  powers.
* `Papers.arxiv_2601_13794.symbolicPower`,
  `Papers.arxiv_2601_13794.symbolicPower_eq_iInf_comap_localization`,
  `Papers.arxiv_2601_13794.instIsMulFiltrationSymbolicPower`,
  `Papers.arxiv_2601_13794.isMulFiltration_symbolicPower`: minimal-prime symbolic powers
  $I^{(n)}$, localization contraction characterization, and multiplicative filtration structure.
* `Papers.arxiv_2601_13794.gradedTailFiltration`,
  `Papers.arxiv_2601_13794.gradedTailFiltration_eq_span`,
  `Papers.arxiv_2601_13794.gradedTailFiltration_toAddSubgroup_eq_iSup`,
  `Papers.arxiv_2601_13794.instIsMulFiltrationGradedTail`,
  `Papers.arxiv_2601_13794.isMulFiltration_gradedTailFiltration`: degree-tail ideals
  $\bigoplus_{i \ge n} R_i$ of an $\mathbb{N}$-graded commutative ring and their filtration
  structure.
* `Papers.arxiv_2601_13794.radical_eq_one_of_pos`,
  `Papers.arxiv_2601_13794.minimalPrimes_eq_one`: invariance of $\sqrt{F(i)}$ and
  $\mathrm{Min}(F(i))$ across all positive degrees $i \ge 1$ of a filtration.
* `Papers.arxiv_2601_13794.firstSymbolicPower`,
  `Papers.arxiv_2601_13794.firstSymbolicPower_eq_iInf_comap_localization`,
  `Papers.arxiv_2601_13794.firstSymbolicPower_eq_iInf_minimalPrimaryDecomposition`: the first
  symbolic power $I^{(1)}$ and its localization and minimal primary decomposition formulas.
* `Papers.arxiv_2601_13794.nonUnitalSubring_subset_union_prime`,
  `Papers.arxiv_2601_13794.ideal_subset_union_prime`,
  `Papers.arxiv_2601_13794.subring_subset_union_prime`: prime avoidance for non-unital subrings,
  ideals, and subrings covered by $n > 2$ ideals of which at most two are not prime.
* `Papers.arxiv_2601_13794.symbolicFiltration`,
  `Papers.arxiv_2601_13794.symbolicFiltration_eq_iInf_minimalPrimes_one`,
  `Papers.arxiv_2601_13794.instIsMulFiltrationSymbolicFiltration`,
  `Papers.arxiv_2601_13794.isMulFiltration_symbolicFiltration`,
  `Papers.arxiv_2601_13794.symbolicFiltration_pow`,
  `Papers.arxiv_2601_13794.symbolicFiltration_idem`,
  `Papers.arxiv_2601_13794.symbolicFiltration_symbolicPower`: the symbolic filtration
  $\mathcal{F}_{\mathrm{sym}}$, its $\mathrm{Min}(F(1))$-saturation characterization,
  multiplicative filtration structure, $I$-adic specialization, and idempotence.
* `Papers.arxiv_2601_13794.filtration_sub_le_colon`: colon containment
  $F(i - j) \subseteq (F(i) : F(j))$ for $j < i$.
* `Papers.arxiv_2601_13794.firstSymbolicPower_embIdeal_eq_compIso`,
  `Papers.arxiv_2601_13794.embIdeal_lt_firstSymbolicPower_lt_top`,
  `Papers.arxiv_2601_13794.firstSymbolicPower_span_four_int`,
  `Papers.arxiv_2601_13794.quadConePrime_sq_lt_symbolicFiltration_two`,
  `Papers.arxiv_2601_13794.exists_nonUnitalSubring_subset_union_two_nonPrime_int`: concrete
  non-vacuity and strict-separation witnesses on $\mathbb{Q}[X, Y]$, $\mathbb{Z}$, and the
  quadratic cone $\mathbb{Z}[X_0, X_1, X_2]/(X_0 X_1 - X_2^2)$.

## Source correspondence

Cites `ManuscriptNasernejadToledo.tex`, Section 2 ("Filtrations of
ideals", lines 175–380):

* Definition 2.1 (lines 191–198): `Ideal.IsMulFiltration`, `isMulFiltration_iff_paper`.
* Example 2.2 (a)–(d) (lines 203–213): `isMulFiltration_pow`,
  `isMulFiltration_integralClosure_pow`, `symbolicPower`,
  `symbolicPower_eq_iInf_comap_localization`, `instIsMulFiltrationSymbolicPower`,
  `isMulFiltration_symbolicPower`, `gradedTailFiltration`, `gradedTailFiltration_eq_span`,
  `gradedTailFiltration_toAddSubgroup_eq_iSup`, `instIsMulFiltrationGradedTail`,
  `isMulFiltration_gradedTailFiltration`.
* Proposition 2.3 (, lines 220–238): `radical_eq_one_of_pos`,
  `minimalPrimes_eq_one`.
* Definition 2.4 & inline localization formula (lines 251–265): `firstSymbolicPower`,
  `firstSymbolicPower_eq_iInf_minimalPrimaryDecomposition`,
  `exists_isMinimalPrimaryDecomposition_firstSymbolicPower_eq`,
  `firstSymbolicPower_eq_iInf_comap_localization`.
* Theorem 2.5 (, lines 269–279, citing Sharp Theorem 3.61):
  `nonUnitalSubring_subset_union_prime`, `ideal_subset_union_prime`,
  `subring_subset_union_prime`.
* Proposition 2.6 (, lines 285–354): `symbolicFiltration`,
  `symbolicFiltration_eq_iInf_minimalPrimes_one`,
  `symbolicFiltration_eq_iInf_comap_localization_one`, `instIsMulFiltrationSymbolicFiltration`,
  `isMulFiltration_symbolicFiltration`, `symbolicFiltration_pow`, `symbolicFiltration_idem`,
  `symbolicFiltration_symbolicPower`.
* Proposition 2.7 (, lines 363–379): `filtration_sub_le_colon`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_13794

/-! ### Multiplicative ideal filtrations and canonical examples -/

section FiltrationsAndExamples

/-- Stepwise characterization of a multiplicative filtration `F : ℕ → Ideal R`: `F` satisfies
`Ideal.IsMulFiltration F` if and only if `F 0 = ⊤`, `F (n + 1) ≤ F n` for every `n : ℕ`, and
`F n * F m ≤ F (n + m)` for all `n m : ℕ`. -/
theorem isMulFiltration_iff_paper {R : Type*} [CommSemiring R] (F : ℕ → Ideal R) :
    Ideal.IsMulFiltration F ↔
      F 0 = ⊤ ∧ (∀ n : ℕ, F (n + 1) ≤ F n) ∧ ∀ n m : ℕ, F n * F m ≤ F (n + m) := by
  rw [Ideal.isMulFiltration_iff]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h n ↦ h (Nat.le_succ n), antitone_nat_of_succ_le⟩

/-- For any ideal `I` of a commutative semiring `R`, the family of ordinary powers `i ↦ I ^ i`
forms a multiplicative filtration of `R`. -/
theorem isMulFiltration_pow {R : Type*} [CommSemiring R] (I : Ideal R) :
    Ideal.IsMulFiltration (fun i : ℕ ↦ I ^ i) :=
  inferInstance

/-- For any ideal `I` of a commutative ring `R`, the family of integral closures
`i ↦ (I ^ i).integralClosureIdeal` forms a multiplicative filtration of `R`. -/
theorem isMulFiltration_integralClosure_pow {R : Type*} [CommRing R] (I : Ideal R) :
    Ideal.IsMulFiltration (fun i : ℕ ↦ (I ^ i).integralClosureIdeal) :=
  I.normalFiltration_def ▸ Ideal.instIsMulFiltrationNormalFiltration I

/-- The `n`-th symbolic power `I^{(n)}` of an ideal `I` over a commutative semiring `R`, defined as
the intersection over all minimal primes `p ∈ I.minimalPrimes` of the scalar saturation
`(I ^ n).saturationBy p.primeCompl`. -/
def symbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) (n : ℕ) : Ideal R :=
  ⨅ p : I.minimalPrimes, (I ^ n).saturationBy p.1.primeCompl

/-- Definitional expansion of `symbolicPower` as the infimum of
`(I ^ n).saturationBy p.1.primeCompl` over `p : I.minimalPrimes`. -/
theorem symbolicPower_def {R : Type*} [CommSemiring R] (I : Ideal R) (n : ℕ) :
    symbolicPower I n = ⨅ p : I.minimalPrimes, (I ^ n).saturationBy p.1.primeCompl :=
  (rfl)

/-- Elementwise membership criterion for `symbolicPower I n`: `x ∈ symbolicPower I n` if and only
if for every minimal prime `p : I.minimalPrimes`, there exists `s ∉ p.1` with `s * x ∈ I ^ n`. -/
@[simp, grind =]
theorem mem_symbolicPower_iff {R : Type*} [CommSemiring R] {I : Ideal R} {n : ℕ} {x : R} :
    x ∈ symbolicPower I n ↔ ∀ p : I.minimalPrimes, ∃ s ∉ p.1, s * x ∈ I ^ n :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ ↦ Submodule.mem_saturationBy_iff)

/-- The `0`-th symbolic power of any ideal `I` is the unit ideal `⊤`. -/
@[simp, grind =]
theorem symbolicPower_zero {R : Type*} [CommSemiring R] (I : Ideal R) :
    symbolicPower I 0 = ⊤ := by
  simp only [symbolicPower_def, pow_zero, Ideal.one_eq_top, Submodule.saturationBy_top, iInf_top]

/-- Every symbolic power of the unit ideal `⊤` equals `⊤`. -/
@[simp, grind =]
theorem symbolicPower_top {R : Type*} [CommSemiring R] (n : ℕ) :
    symbolicPower (⊤ : Ideal R) n = ⊤ := by
  ext r
  simp only [mem_symbolicPower_iff, Submodule.mem_top, iff_true]
  intro p
  exact (Set.notMem_empty p.1 (Ideal.minimalPrimes_top (R := R) ▸ p.2)).elim

/-- When `P` is a prime ideal, `symbolicPower P n` coincides with the prime symbolic power
`P.symbolicPow n`. -/
theorem symbolicPower_of_isPrime {R : Type*} [CommSemiring R] (P : Ideal R) [hP : P.IsPrime]
    (n : ℕ) : symbolicPower P n = P.symbolicPow n := by
  have hmem : P ∈ P.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton_self (I := P)]
    exact Set.mem_singleton P
  refine le_antisymm (iInf_le (fun p : P.minimalPrimes ↦ (P ^ n).saturationBy p.1.primeCompl)
    ⟨P, hmem⟩) ?_
  refine le_iInf fun ⟨q, hq⟩ ↦ ?_
  have hqP : q = P :=
    Set.mem_singleton_iff.mp (Ideal.minimalPrimes_eq_subsingleton_self (I := P) ▸ hq)
  subst hqP
  exact le_rfl

/-- Every ordinary power `I ^ n` is contained in the `n`-th symbolic power `symbolicPower I n`. -/
theorem pow_le_symbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) (n : ℕ) :
    I ^ n ≤ symbolicPower I n :=
  le_iInf fun p ↦ (I ^ n).le_saturationBy p.1.primeCompl

/-- For every nonzero exponent `n ≠ 0`, `symbolicPower I n` is contained in `I.radical`. -/
theorem symbolicPower_le_radical {R : Type*} [CommSemiring R] {I : Ideal R} {n : ℕ} (hn : n ≠ 0) :
    symbolicPower I n ≤ I.radical := by
  rw [symbolicPower_def, ← Ideal.sInf_minimalPrimes, sInf_eq_iInf']
  refine iInf_mono fun p ↦ ?_
  rw [Submodule.saturationBy_le_iff p.2.isPrime.isSaturatedBy_primeCompl]
  exact (Ideal.pow_le_self hn).trans p.2.1.2

/-- For every nonzero exponent `n ≠ 0`, the radical of `symbolicPower I n` equals `I.radical`. -/
theorem radical_symbolicPower {R : Type*} [CommSemiring R] {I : Ideal R} {n : ℕ} (hn : n ≠ 0) :
    (symbolicPower I n).radical = I.radical := by
  refine le_antisymm ((Ideal.radical_mono (symbolicPower_le_radical hn)).trans
    (Ideal.radical_idem I).le) ?_
  rw [← Ideal.radical_pow I hn]
  exact Ideal.radical_mono (pow_le_symbolicPower I n)

/-- Single-step inclusion `symbolicPower I (n + 1) ≤ symbolicPower I n` of minimal-prime symbolic
powers. -/
theorem symbolicPower_succ_le {R : Type*} [CommSemiring R] (I : Ideal R) (n : ℕ) :
    symbolicPower I (n + 1) ≤ symbolicPower I n :=
  iInf_mono fun _ ↦ Submodule.saturationBy_mono (Ideal.pow_le_pow_right (Nat.le_succ n))

/-- The symbolic power sequence `n ↦ symbolicPower I n` is antitone. -/
theorem antitone_symbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) :
    Antitone (symbolicPower I) :=
  antitone_nat_of_succ_le (symbolicPower_succ_le I)

/-- Submultiplicativity `symbolicPower I n * symbolicPower I m ≤ symbolicPower I (n + m)` of
minimal-prime symbolic powers. -/
theorem symbolicPower_mul_le {R : Type*} [CommSemiring R] (I : Ideal R) (n m : ℕ) :
    symbolicPower I n * symbolicPower I m ≤ symbolicPower I (n + m) := by
  refine Submodule.mul_le.mpr fun x hx y hy ↦ mem_symbolicPower_iff.mpr fun p ↦ ?_
  obtain ⟨s, hs, hsx⟩ := mem_symbolicPower_iff.mp hx p
  obtain ⟨t, ht, hty⟩ := mem_symbolicPower_iff.mp hy p
  refine ⟨s * t, p.2.isPrime.mul_notMem hs ht, ?_⟩
  rw [mul_mul_mul_comm, pow_add]
  exact Ideal.mul_mem_mul hsx hty

/-- Localization-contraction formula for `symbolicPower I n`: `symbolicPower I n` equals the
intersection over `p : I.minimalPrimes` of the contraction of `(I ^ n) R_p` along
`algebraMap R (Localization.AtPrime p.1)`. -/
theorem symbolicPower_eq_iInf_comap_localization {R : Type*} [CommSemiring R] (I : Ideal R)
    (n : ℕ) :
    symbolicPower I n =
      ⨅ p : I.minimalPrimes,
        ((I ^ n).map (algebraMap R (Localization.AtPrime p.1))).comap
          (algebraMap R (Localization.AtPrime p.1)) := by
  rw [symbolicPower_def]
  exact iInf_congr fun p ↦
    (Ideal.comap_map_algebraMap_eq_saturationBy p.1.primeCompl
      (Localization.AtPrime p.1) (I ^ n)).symm

/-- For every ideal `I` of a commutative semiring `R`, `symbolicPower I` is a multiplicative
filtration of `R`. -/
instance instIsMulFiltrationSymbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) :
    Ideal.IsMulFiltration (symbolicPower I) where
  zero_eq_top := symbolicPower_zero I
  antitone := antitone_symbolicPower I
  mul_le := symbolicPower_mul_le I

/-- Explicit theorem form of `instIsMulFiltrationSymbolicPower`: the symbolic powers
`symbolicPower I` of any ideal `I` form a multiplicative filtration. -/
theorem isMulFiltration_symbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) :
    Ideal.IsMulFiltration (symbolicPower I) :=
  inferInstance

/-- The degree-`n` tail ideal $\bigoplus_{i \ge n} R_i$ of an `ℕ`-graded commutative ring `R`
graded by additive subgroups `𝒜 : ℕ → AddSubgroup R`, consisting of all `x : R` whose homogeneous
components of degree `< n` vanish. -/
def gradedTailFiltration {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]
    (n : ℕ) : Ideal R where
  carrier := {x : R | ∀ i < n, (DirectSum.decompose 𝒜 x i : R) = 0}
  zero_mem' i _ := by
    rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  add_mem' {x y} hx hy i hi := by
    rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add, hx i hi, hy i hi,
      add_zero]
  smul_mem' r x hx := by
    classical
    rw [smul_eq_mul]
    refine DirectSum.Decomposition.inductionOn 𝒜 (fun i _ ↦ ?_) (fun {j} a i hi ↦ ?_)
      (fun u v hu hv i hi ↦ ?_) r
    · rw [zero_mul, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    · rw [← DirectSum.sum_support_decompose 𝒜 x, Finset.mul_sum, DirectSum.decompose_sum,
        DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkn : k < n
      · rw [hx k hkn, mul_zero, DirectSum.decompose_zero, DirectSum.zero_apply,
          ZeroMemClass.coe_zero]
      · have hprod : (a : R) * (DirectSum.decompose 𝒜 x k : R) ∈ 𝒜 (j + k) :=
          SetLike.GradedMonoid.toGradedMul.mul_mem a.2 (SetLike.coe_mem _)
        exact DirectSum.decompose_of_mem_ne 𝒜 hprod (by omega)
    · rw [add_mul, DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add,
        hu i hi, hv i hi, add_zero]

/-- Membership in `gradedTailFiltration 𝒜 n`: an element `x : R` belongs to the `n`-th tail ideal
if and only if `(DirectSum.decompose 𝒜 x i : R) = 0` for all `i < n`. -/
@[simp, grind =]
theorem mem_gradedTailFiltration_iff {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] {n : ℕ} {x : R} :
    x ∈ gradedTailFiltration 𝒜 n ↔ ∀ i < n, (DirectSum.decompose 𝒜 x i : R) = 0 :=
  Iff.rfl

/-- Every homogeneous element `x ∈ 𝒜 j` of degree `j ≥ n` belongs to `gradedTailFiltration 𝒜 n`. -/
theorem mem_gradedTailFiltration_of_mem {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] {n j : ℕ} (hnj : n ≤ j) {x : R} (hx : x ∈ 𝒜 j) :
    x ∈ gradedTailFiltration 𝒜 n :=
  fun _ hi ↦ DirectSum.decompose_of_mem_ne 𝒜 hx (by omega)

/-- Every tail ideal `gradedTailFiltration 𝒜 n` is a homogeneous ideal of the graded ring `R`. -/
theorem isHomogeneous_gradedTailFiltration {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] (n : ℕ) : (gradedTailFiltration 𝒜 n).IsHomogeneous 𝒜 := by
  intro j x hx i hi
  change (DirectSum.decompose 𝒜 (DirectSum.decompose 𝒜 x j : R) i : R) = 0
  by_cases hji : j = i
  · subst hji
    rw [hx j hi, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  · exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.coe_mem _) hji

/-- As an additive subgroup of `R`, `gradedTailFiltration 𝒜 n` equals the internal direct-sum tail
`⨆ i ≥ n, 𝒜 i` ($\bigoplus_{i \ge n} R_i$). -/
theorem gradedTailFiltration_toAddSubgroup_eq_iSup {R : Type*} [CommRing R]
    (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] (n : ℕ) :
    (gradedTailFiltration 𝒜 n).toAddSubgroup = ⨆ i ≥ n, 𝒜 i := by
  refine le_antisymm (fun x hx ↦ ?_)
    (iSup₂_le fun i hi y hy ↦ mem_gradedTailFiltration_of_mem 𝒜 hi hy)
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine sum_mem fun k _ ↦ ?_
  by_cases hkn : k < n
  · rw [hx k hkn]
    exact zero_mem _
  · exact AddSubgroup.mem_iSup_of_mem k
      (AddSubgroup.mem_iSup_of_mem (Nat.le_of_not_lt hkn) (SetLike.coe_mem _))

/-- Ideal-span characterization of `gradedTailFiltration 𝒜 n` as `Ideal.span (⋃ i ≥ n, 𝒜 i)`. -/
theorem gradedTailFiltration_eq_span {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] (n : ℕ) :
    gradedTailFiltration 𝒜 n = Ideal.span (⋃ i ≥ n, (𝒜 i : Set R)) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (Ideal.span_le.mpr (Set.iUnion₂_subset fun i hi _ hy ↦
      mem_gradedTailFiltration_of_mem 𝒜 hi hy))
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Ideal.sum_mem _ fun k _ ↦ ?_
  by_cases hkn : k < n
  · rw [hx k hkn]
    exact zero_mem _
  · exact Ideal.subset_span (Set.mem_iUnion₂_of_mem (Nat.le_of_not_lt hkn) (SetLike.coe_mem _))

/-- At `n = 1`, `gradedTailFiltration 𝒜 1` coincides with the irrelevant ideal
`(HomogeneousIdeal.irrelevant 𝒜).toIdeal`. -/
theorem gradedTailFiltration_one_eq_irrelevant {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] :
    gradedTailFiltration 𝒜 1 = (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
  ext x
  rw [mem_gradedTailFiltration_iff, HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff,
    GradedRing.proj_apply]
  exact ⟨fun h ↦ h 0 Nat.zero_lt_one, fun h i hi ↦ (Nat.lt_one_iff.mp hi) ▸ h⟩

/-- The `0`-th graded tail ideal `gradedTailFiltration 𝒜 0` is the whole ring `⊤`. -/
@[simp, grind =]
theorem gradedTailFiltration_zero {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] : gradedTailFiltration 𝒜 0 = ⊤ :=
  top_unique fun _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Single-step inclusion `gradedTailFiltration 𝒜 (n + 1) ≤ gradedTailFiltration 𝒜 n`. -/
theorem gradedTailFiltration_succ_le {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] (n : ℕ) :
    gradedTailFiltration 𝒜 (n + 1) ≤ gradedTailFiltration 𝒜 n :=
  fun _ hx i hi ↦ hx i (Nat.lt_succ_of_lt hi)

/-- Antitonicity of `n ↦ gradedTailFiltration 𝒜 n`. -/
theorem antitone_gradedTailFiltration {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] : Antitone (gradedTailFiltration 𝒜) :=
  fun _ _ hmn _ hx i hi ↦ hx i (hi.trans_le hmn)

/-- Submultiplicativity `gradedTailFiltration 𝒜 n * gradedTailFiltration 𝒜 m ≤
gradedTailFiltration 𝒜 (n + m)` of graded tail ideals. -/
theorem gradedTailFiltration_mul_le {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] (n m : ℕ) :
    gradedTailFiltration 𝒜 n * gradedTailFiltration 𝒜 m ≤ gradedTailFiltration 𝒜 (n + m) := by
  rw [gradedTailFiltration_eq_span 𝒜 n, gradedTailFiltration_eq_span 𝒜 m, Ideal.span_mul_span,
    Ideal.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
  exact mem_gradedTailFiltration_of_mem 𝒜 (Nat.add_le_add hi hj)
    (SetLike.GradedMonoid.toGradedMul.mul_mem hxi hyj)

/-- In any `ℕ`-graded commutative ring `R`, the tail ideals `gradedTailFiltration 𝒜` form a
multiplicative filtration of `R`. -/
instance instIsMulFiltrationGradedTail {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] : Ideal.IsMulFiltration (gradedTailFiltration 𝒜) where
  zero_eq_top := gradedTailFiltration_zero 𝒜
  antitone := antitone_gradedTailFiltration 𝒜
  mul_le := gradedTailFiltration_mul_le 𝒜

/-- Explicit theorem form of `instIsMulFiltrationGradedTail`: `gradedTailFiltration 𝒜` is a
multiplicative filtration of `R`. -/
theorem isMulFiltration_gradedTailFiltration {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R)
    [GradedRing 𝒜] : Ideal.IsMulFiltration (gradedTailFiltration 𝒜) :=
  inferInstance

end FiltrationsAndExamples

/-! ### Minimal primes of positive filtration levels and first symbolic powers -/

section MinimalPrimesAndFirstSymbolicPower

/-- In any multiplicative filtration `F : ℕ → Ideal R`, every positive degree `i ≥ 1` has the same
radical as `F 1`. -/
theorem radical_eq_one_of_pos {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [hF : Ideal.IsMulFiltration F] {i : ℕ} (hi : 1 ≤ i) :
    (F i).radical = (F 1).radical := by
  refine le_antisymm (Ideal.radical_mono (hF.antitone hi)) ?_
  rw [← Ideal.radical_pow (F 1) (Nat.one_le_iff_ne_zero.mp hi)]
  exact Ideal.radical_mono (Ideal.IsMulFiltration.pow_le le_rfl i)

/-- In any multiplicative filtration `F : ℕ → Ideal R`, every positive degree `i ≥ 1` has the same
set of minimal prime ideals as `F 1`: `(F i).minimalPrimes = (F 1).minimalPrimes`. -/
theorem minimalPrimes_eq_one {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [Ideal.IsMulFiltration F] {i : ℕ} (hi : 1 ≤ i) :
    (F i).minimalPrimes = (F 1).minimalPrimes := by
  rw [← Ideal.radical_minimalPrimes, ← Ideal.radical_minimalPrimes (I := F 1),
    radical_eq_one_of_pos F hi]

/-- For every nonzero exponent `n ≠ 0`, `(symbolicPower I n).minimalPrimes = I.minimalPrimes`. -/
theorem minimalPrimes_symbolicPower {R : Type*} [CommSemiring R] {I : Ideal R} {n : ℕ}
    (hn : n ≠ 0) : (symbolicPower I n).minimalPrimes = I.minimalPrimes := by
  rw [← Ideal.radical_minimalPrimes, radical_symbolicPower hn, Ideal.radical_minimalPrimes]

/-- The first symbolic power `I^{(1)}` of an ideal `I` over a commutative semiring `R`, defined as
the intersection over `p : I.minimalPrimes` of `I.saturationBy p.1.primeCompl`. -/
def firstSymbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) : Ideal R :=
  ⨅ p : I.minimalPrimes, I.saturationBy p.1.primeCompl

/-- Definitional expansion of `firstSymbolicPower` as the infimum of `I.saturationBy p.1.primeCompl`
over `p : I.minimalPrimes`. -/
theorem firstSymbolicPower_def {R : Type*} [CommSemiring R] (I : Ideal R) :
    firstSymbolicPower I = ⨅ p : I.minimalPrimes, I.saturationBy p.1.primeCompl :=
  (rfl)

/-- Elementwise membership criterion for `firstSymbolicPower I`: `x ∈ firstSymbolicPower I` if and
only if for every minimal prime `p : I.minimalPrimes`, there exists `s ∉ p.1` with `s * x ∈ I`. -/
@[simp, grind =]
theorem mem_firstSymbolicPower_iff {R : Type*} [CommSemiring R] {I : Ideal R} {x : R} :
    x ∈ firstSymbolicPower I ↔ ∀ p : I.minimalPrimes, ∃ s ∉ p.1, s * x ∈ I :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ ↦ Submodule.mem_saturationBy_iff)

/-- `firstSymbolicPower I` agrees with `symbolicPower I 1`. -/
theorem firstSymbolicPower_eq_symbolicPower_one {R : Type*} [CommSemiring R] (I : Ideal R) :
    firstSymbolicPower I = symbolicPower I 1 := by
  rw [firstSymbolicPower_def, symbolicPower_def, pow_one]

/-- The first symbolic power of the unit ideal `⊤` is `⊤`. -/
@[simp, grind =]
theorem firstSymbolicPower_top {R : Type*} [CommSemiring R] :
    firstSymbolicPower (⊤ : Ideal R) = ⊤ := by
  rw [firstSymbolicPower_eq_symbolicPower_one, symbolicPower_top]

/-- Every ideal `I` is contained in its first symbolic power `firstSymbolicPower I`. -/
theorem le_firstSymbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) :
    I ≤ firstSymbolicPower I := by
  simpa only [pow_one, firstSymbolicPower_eq_symbolicPower_one] using pow_le_symbolicPower I 1

/-- For every ideal `I`, `firstSymbolicPower I` is contained in `I.radical`. -/
theorem firstSymbolicPower_le_radical {R : Type*} [CommSemiring R] (I : Ideal R) :
    firstSymbolicPower I ≤ I.radical := by
  rw [firstSymbolicPower_eq_symbolicPower_one]
  exact symbolicPower_le_radical one_ne_zero

/-- The radical of `firstSymbolicPower I` equals `I.radical`. -/
@[simp, grind =]
theorem radical_firstSymbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) :
    (firstSymbolicPower I).radical = I.radical := by
  rw [firstSymbolicPower_eq_symbolicPower_one]
  exact radical_symbolicPower one_ne_zero

/-- `firstSymbolicPower I` has the same minimal prime ideals as `I`. -/
@[simp, grind =]
theorem minimalPrimes_firstSymbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) :
    (firstSymbolicPower I).minimalPrimes = I.minimalPrimes := by
  rw [← Ideal.radical_minimalPrimes, radical_firstSymbolicPower, Ideal.radical_minimalPrimes]

/-- When `Q` is a primary ideal, `firstSymbolicPower Q = Q`. -/
theorem firstSymbolicPower_of_isPrimary {R : Type*} [CommSemiring R] {Q : Ideal R}
    (hQ : Q.IsPrimary) : firstSymbolicPower Q = Q := by
  let P := Q.radical
  have hP : P.IsPrime := Ideal.isPrime_radical hQ
  have hQp : Q.IsPPrimary P := ⟨hQ, rfl⟩
  have hmin : Q.minimalPrimes = {P} := by
    rw [← Ideal.radical_minimalPrimes]
    exact Ideal.minimalPrimes_eq_subsingleton_self (I := P)
  refine le_antisymm ?_ (le_firstSymbolicPower Q)
  have hmem : P ∈ Q.minimalPrimes := hmin ▸ Set.mem_singleton P
  refine (iInf_le (fun p : Q.minimalPrimes ↦ Q.saturationBy p.1.primeCompl) ⟨P, hmem⟩).trans ?_
  exact (Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp hQp.isSaturatedBy_primeCompl).le

/-- When `P` is a prime ideal, `firstSymbolicPower P = P`. -/
@[simp, grind =]
theorem firstSymbolicPower_of_isPrime {R : Type*} [CommSemiring R] (P : Ideal R) [hP : P.IsPrime] :
    firstSymbolicPower P = P :=
  firstSymbolicPower_of_isPrimary hP.isPrimary

/-- Applying `firstSymbolicPower` to any symbolic power `symbolicPower I n` leaves it unchanged. -/
@[simp, grind =]
theorem firstSymbolicPower_symbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) (n : ℕ) :
    firstSymbolicPower (symbolicPower I n) = symbolicPower I n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [symbolicPower_zero, firstSymbolicPower_top]
  · refine le_antisymm ?_ (le_firstSymbolicPower _)
    rw [symbolicPower_def]
    refine le_iInf fun p ↦ ?_
    have hmin : (symbolicPower I n).minimalPrimes = I.minimalPrimes :=
      minimalPrimes_symbolicPower (I := I) hn
    let q : (symbolicPower I n).minimalPrimes := ⟨p.1, hmin.symm ▸ p.2⟩
    calc
      firstSymbolicPower (symbolicPower I n)
        ≤ (symbolicPower I n).saturationBy q.1.primeCompl :=
          iInf_le (fun r : (symbolicPower I n).minimalPrimes ↦
            (symbolicPower I n).saturationBy r.1.primeCompl) q
      _ ≤ ((I ^ n).saturationBy p.1.primeCompl).saturationBy p.1.primeCompl :=
          Submodule.saturationBy_mono (iInf_le (fun r : I.minimalPrimes ↦
            (I ^ n).saturationBy r.1.primeCompl) p)
      _ = (I ^ n).saturationBy p.1.primeCompl :=
          Submodule.saturationBy_saturationBy (I ^ n) p.1.primeCompl

/-- Idempotence of the first symbolic power operator:
`firstSymbolicPower (firstSymbolicPower I) = firstSymbolicPower I`. -/
@[simp, grind =]
theorem firstSymbolicPower_idem {R : Type*} [CommSemiring R] (I : Ideal R) :
    firstSymbolicPower (firstSymbolicPower I) = firstSymbolicPower I := by
  calc
    firstSymbolicPower (firstSymbolicPower I)
      = firstSymbolicPower (symbolicPower I 1) :=
        congrArg firstSymbolicPower (firstSymbolicPower_eq_symbolicPower_one I)
    _ = symbolicPower I 1 := firstSymbolicPower_symbolicPower I 1
    _ = firstSymbolicPower I := (firstSymbolicPower_eq_symbolicPower_one I).symm

/-- Localization-contraction formula for the first symbolic power: `firstSymbolicPower I` equals
the intersection over `p : I.minimalPrimes` of `(I R_p) ∩ R`. -/
theorem firstSymbolicPower_eq_iInf_comap_localization {R : Type*} [CommSemiring R] (I : Ideal R) :
    firstSymbolicPower I =
      ⨅ p : I.minimalPrimes,
        (I.map (algebraMap R (Localization.AtPrime p.1))).comap
          (algebraMap R (Localization.AtPrime p.1)) := by
  rw [firstSymbolicPower_def]
  exact iInf_congr fun p ↦
    (Ideal.comap_map_algebraMap_eq_saturationBy p.1.primeCompl
      (Localization.AtPrime p.1) I).symm

/-- Minimal primary decomposition formula for `firstSymbolicPower I`: given any minimal primary
decomposition `t` of `I`, `firstSymbolicPower I` is the intersection of all primary components
`Q ∈ t` whose radical `Q.radical` belongs to `I.minimalPrimes`. -/
theorem firstSymbolicPower_eq_iInf_minimalPrimaryDecomposition {R : Type*} [CommSemiring R]
    {I : Ideal R} {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) :
    firstSymbolicPower I = ⨅ (Q ∈ t) (_ : Q.radical ∈ I.minimalPrimes), Q := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun Q hQt ↦ le_iInf fun hQmin ↦ ?_
    have hQprime : Q.radical.IsPrime := hQmin.isPrime
    let p : I.minimalPrimes := ⟨Q.radical, hQmin⟩
    have hQeq : Q = I.saturationBy Q.radical.primeCompl :=
      Ideal.eq_saturationBy_primeCompl_of_mem_minimalPrimes ht hQmin hQt rfl
    exact hQeq ▸ iInf_le (fun q : I.minimalPrimes ↦ I.saturationBy q.1.primeCompl) p
  · rw [firstSymbolicPower_def]
    refine le_iInf fun p ↦ ?_
    obtain ⟨Q, ⟨hQt, hQrad⟩, -⟩ := Ideal.existsUnique_mem_of_mem_minimalPrimes ht p.2
    have hQmin : Q.radical ∈ I.minimalPrimes := hQrad.symm ▸ p.2
    have hQeq : Q = I.saturationBy p.1.primeCompl :=
      Ideal.eq_saturationBy_primeCompl_of_mem_minimalPrimes ht p.2 hQt hQrad
    exact hQeq ▸ iInf_le_of_le Q (iInf_le_of_le hQt (iInf_le _ hQmin))

/-- Over any Noetherian commutative ring `R`, every ideal `I` admits a minimal primary
decomposition `t` realizing
`firstSymbolicPower I = ⨅ (Q ∈ t) (_ : Q.radical ∈ I.minimalPrimes), Q`. -/
theorem exists_isMinimalPrimaryDecomposition_firstSymbolicPower_eq {R : Type*} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) :
    ∃ t : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t ∧
      firstSymbolicPower I = ⨅ (Q ∈ t) (_ : Q.radical ∈ I.minimalPrimes), Q := by
  obtain ⟨t, ht⟩ := Ideal.exists_isMinimalPrimaryDecomposition I
  exact ⟨t, ht, firstSymbolicPower_eq_iInf_minimalPrimaryDecomposition ht⟩

end MinimalPrimesAndFirstSymbolicPower

/-! ### Prime avoidance for non-unital subrings with at most two non-prime ideals -/

section PrimeAvoidance

private lemma prod_mem_nonUnitalSubring {R : Type*} [CommRing R] (S : NonUnitalSubring R)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → R} (hf : ∀ i ∈ s, f i ∈ S) :
    (∏ i ∈ s, f i) ∈ S := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t hat ih =>
    rw [Finset.prod_cons]
    by_cases ht : t.Nonempty
    · exact S.mul_mem (hf a (Finset.mem_cons_self a t))
        (ih ht fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.prod_empty, mul_one]
      exact hf a (Finset.mem_cons_self a t)

private lemma isPrime_exists_mem_of_prod_mem {R : Type*} [CommSemiring R] {P : Ideal R}
    (hP : P.IsPrime) {ι : Type*} {s : Finset ι} {f : ι → R} (hprod : (∏ i ∈ s, f i) ∈ P) :
    ∃ i ∈ s, f i ∈ P := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty] at hprod
    exact (hP.ne_top ((Ideal.eq_top_iff_one P).mpr hprod)).elim
  | cons a t hat ih =>
    rw [Finset.prod_cons] at hprod
    rcases hP.mem_or_mem hprod with ha | ht
    · exact ⟨a, Finset.mem_cons_self a t, ha⟩
    · obtain ⟨i, hi, hfi⟩ := ih ht
      exact ⟨i, Finset.mem_cons_of_mem hi, hfi⟩

private lemma nonUnitalSubring_subset_union_two {R : Type*} [CommRing R] (S : NonUnitalSubring R)
    (I₀ I₁ : Ideal R) (hsub : (S : Set R) ⊆ (I₀ : Set R) ∪ (I₁ : Set R)) :
    (S : Set R) ⊆ I₀ ∨ (S : Set R) ⊆ I₁ := by
  by_contra h
  push Not at h
  obtain ⟨x, hxS, hx0⟩ := Set.not_subset.mp h.1
  obtain ⟨y, hyS, hy1⟩ := Set.not_subset.mp h.2
  have hx1 : x ∈ I₁ := (hsub hxS).resolve_left hx0
  have hy0 : y ∈ I₀ := (hsub hyS).resolve_right hy1
  rcases hsub (S.add_mem hxS hyS) with hxy0 | hxy1
  · exact hx0 (add_sub_cancel_right x y ▸ I₀.sub_mem hxy0 hy0)
  · exact hy1 (add_sub_cancel_left x y ▸ I₁.sub_mem hxy1 hx1)

private lemma nonUnitalSubring_subset_union_succ {R : Type*} [CommRing R] (m : ℕ)
    (P : Fin (m + 1) → Ideal R) (hprime : {i : Fin (m + 1) | ¬ (P i).IsPrime}.ncard ≤ 2)
    (S : NonUnitalSubring R) (hsub : (S : Set R) ⊆ ⋃ i : Fin (m + 1), (P i : Set R)) :
    ∃ j : Fin (m + 1), (S : Set R) ⊆ P j := by
  induction m with
  | zero =>
    refine ⟨0, fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hx)
    rwa [Fin.eq_zero i] at hi
  | succ m ih =>
    rcases m with _ | m
    · have h2 : (S : Set R) ⊆ (P 0 : Set R) ∪ (P 1 : Set R) := fun x hx ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hx)
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl hi
        · rw [Fin.eq_zero j] at hi
          exact Or.inr hi
      rcases nonUnitalSubring_subset_union_two S (P 0) (P 1) h2 with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    · by_cases hdrop : ∃ k : Fin (m + 3),
          (S : Set R) ⊆ ⋃ i : Fin (m + 2), (P (k.succAbove i) : Set R)
      · obtain ⟨k, hk⟩ := hdrop
        have hprime' : {i : Fin (m + 2) | ¬ (P (k.succAbove i)).IsPrime}.ncard ≤ 2 := by
          have hinj : Function.Injective k.succAbove := Fin.succAbove_right_injective
          have himg : k.succAbove '' {i : Fin (m + 2) | ¬ (P (k.succAbove i)).IsPrime} ⊆
              {j : Fin (m + 3) | ¬ (P j).IsPrime} := by
            rintro _ ⟨i, hi, rfl⟩
            exact hi
          calc
            {i : Fin (m + 2) | ¬ (P (k.succAbove i)).IsPrime}.ncard
              = (k.succAbove '' {i : Fin (m + 2) | ¬ (P (k.succAbove i)).IsPrime}).ncard :=
                (Set.ncard_image_of_injective _ hinj).symm
            _ ≤ {j : Fin (m + 3) | ¬ (P j).IsPrime}.ncard :=
                Set.ncard_le_ncard himg (Set.toFinite _)
            _ ≤ 2 := hprime
        obtain ⟨i, hi⟩ := ih (fun i ↦ P (k.succAbove i)) hprime' hk
        exact ⟨k.succAbove i, hi⟩
      · push Not at hdrop
        have hex (k : Fin (m + 3)) :
            ∃ s ∈ S, s ∈ P k ∧ ∀ j : Fin (m + 3), j ≠ k → s ∉ P j := by
          obtain ⟨s, hsS, hsnot⟩ := Set.not_subset.mp (hdrop k)
          have hnot : ∀ j : Fin (m + 3), j ≠ k → s ∉ P j := by
            intro j hjk hsj
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
            exact hsnot (Set.mem_iUnion.mpr ⟨i, hsj⟩)
          obtain ⟨j, hsj⟩ := Set.mem_iUnion.mp (hsub hsS)
          have hjk : j = k := by_contra fun hne ↦ hnot j hne hsj
          exact ⟨s, hsS, hjk ▸ hsj, hnot⟩
        choose s hsS hs_in hs_out using hex
        have hex_prime : ∃ r : Fin (m + 3), (P r).IsPrime := by
          by_contra hall
          push Not at hall
          have heq_univ : {i : Fin (m + 3) | ¬ (P i).IsPrime} = Set.univ :=
            Set.eq_univ_of_forall hall
          have hcard : {i : Fin (m + 3) | ¬ (P i).IsPrime}.ncard = m + 3 := by
            rw [heq_univ, Set.ncard_univ, Nat.card_fin]
          have hle := hprime
          rw [hcard] at hle
          omega
        obtain ⟨r, hPr⟩ := hex_prime
        classical
        let t : Finset (Fin (m + 3)) := Finset.univ.erase r
        have ht_ne : t.Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
          omega
        let p : R := ∏ i ∈ t, s i
        have hpS : p ∈ S := prod_mem_nonUnitalSubring S ht_ne fun i _ ↦ hsS i
        let x : R := s r + p
        have hxS : x ∈ S := S.add_mem (hsS r) hpS
        obtain ⟨j, hxPj⟩ := Set.mem_iUnion.mp (hsub hxS)
        by_cases hjr : j = r
        · subst hjr
          have hpPr : p ∈ P j := add_sub_cancel_left (s j) p ▸ (P j).sub_mem hxPj (hs_in j)
          obtain ⟨i, hit, hsi⟩ := isPrime_exists_mem_of_prod_mem hPr hpPr
          exact (hs_out i j (Finset.mem_erase.mp hit).1.symm hsi).elim
        · have hjt : j ∈ t := Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ j⟩
          obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s hjt
          have hpPj : p ∈ P j := by
            change (∏ i ∈ t, s i) ∈ P j
            rw [hc]
            exact (P j).mul_mem_right c (hs_in j)
          have hsrPj : s r ∈ P j := add_sub_cancel_right (s r) p ▸ (P j).sub_mem hxPj hpPj
          exact (hs_out r j hjr hsrPj).elim

/-- **Prime avoidance for non-unital subrings with at most two non-prime ideals.** Let
`P : Fin n → Ideal R` be a family of `n > 2` ideals of a commutative ring `R` such that at most
two of the `P i` are not prime, and let `S : NonUnitalSubring R` be an additive subgroup of `R`
closed under multiplication. If `(S : Set R) ⊆ ⋃ i, P i`, then `(S : Set R) ⊆ P j` for some
`j : Fin n`. -/
theorem nonUnitalSubring_subset_union_prime {R : Type*} [CommRing R] {n : ℕ} (hn : 2 < n)
    (P : Fin n → Ideal R) (hprime : {i : Fin n | ¬ (P i).IsPrime}.ncard ≤ 2)
    (S : NonUnitalSubring R) (hsub : (S : Set R) ⊆ ⋃ i : Fin n, (P i : Set R)) :
    ∃ j : Fin n, (S : Set R) ⊆ P j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  exact nonUnitalSubring_subset_union_succ m P hprime S hsub

/-- Specialization of `nonUnitalSubring_subset_union_prime` to an ideal `I : Ideal R` covered by
`n > 2` ideals of which at most two are not prime. -/
theorem ideal_subset_union_prime {R : Type*} [CommRing R] {n : ℕ} (hn : 2 < n)
    (P : Fin n → Ideal R) (hprime : {i : Fin n | ¬ (P i).IsPrime}.ncard ≤ 2)
    (I : Ideal R) (hsub : (I : Set R) ⊆ ⋃ i : Fin n, (P i : Set R)) :
    ∃ j : Fin n, I ≤ P j :=
  nonUnitalSubring_subset_union_prime hn P hprime (NonUnitalSubring.ofClass I) hsub

/-- Specialization of `nonUnitalSubring_subset_union_prime` to a unital subring `S : Subring R`
covered by `n > 2` ideals of which at most two are not prime. -/
theorem subring_subset_union_prime {R : Type*} [CommRing R] {n : ℕ} (hn : 2 < n)
    (P : Fin n → Ideal R) (hprime : {i : Fin n | ¬ (P i).IsPrime}.ncard ≤ 2)
    (S : Subring R) (hsub : (S : Set R) ⊆ ⋃ i : Fin n, (P i : Set R)) :
    ∃ j : Fin n, (S : Set R) ⊆ P j :=
  nonUnitalSubring_subset_union_prime hn P hprime (NonUnitalSubring.ofClass S) hsub

end PrimeAvoidance

/-! ### Symbolic filtrations and colon-ideal containment -/

section SymbolicFiltrationAndColon

/-- The symbolic filtration $\mathcal{F}_{\mathrm{sym}}$ associated with an `ℕ`-indexed family of
ideals `F : ℕ → Ideal R`, taking `⊤` at `i = 0` and `firstSymbolicPower (F i)` for `i ≥ 1`. -/
def symbolicFiltration {R : Type*} [CommSemiring R] (F : ℕ → Ideal R) : ℕ → Ideal R :=
  fun i ↦ if i = 0 then ⊤ else firstSymbolicPower (F i)

/-- Definitional expansion of `symbolicFiltration`. -/
theorem symbolicFiltration_def {R : Type*} [CommSemiring R] (F : ℕ → Ideal R) :
    symbolicFiltration F = fun i ↦ if i = 0 then ⊤ else firstSymbolicPower (F i) :=
  (rfl)

/-- At degree `0`, `symbolicFiltration F 0 = ⊤`. -/
@[simp, grind =]
theorem symbolicFiltration_zero {R : Type*} [CommSemiring R] (F : ℕ → Ideal R) :
    symbolicFiltration F 0 = ⊤ :=
  (rfl)

/-- At any positive degree `n + 1`,
`symbolicFiltration F (n + 1) = firstSymbolicPower (F (n + 1))`. -/
@[simp, grind =]
theorem symbolicFiltration_succ {R : Type*} [CommSemiring R] (F : ℕ → Ideal R) (n : ℕ) :
    symbolicFiltration F (n + 1) = firstSymbolicPower (F (n + 1)) :=
  (rfl)

/-- For `i ≠ 0`, `symbolicFiltration F i = firstSymbolicPower (F i)`. -/
theorem symbolicFiltration_of_ne_zero {R : Type*} [CommSemiring R] (F : ℕ → Ideal R) {i : ℕ}
    (hi : i ≠ 0) : symbolicFiltration F i = firstSymbolicPower (F i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rfl

/-- When `F` is a multiplicative filtration, `symbolicFiltration F i = firstSymbolicPower (F i)`
holds uniformly for every `i : ℕ` (including `i = 0`, where `F 0 = ⊤`). -/
theorem symbolicFiltration_eq_firstSymbolicPower {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [hF : Ideal.IsMulFiltration F] (i : ℕ) :
    symbolicFiltration F i = firstSymbolicPower (F i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [symbolicFiltration_zero, hF.zero_eq_top, firstSymbolicPower_top]
  · exact symbolicFiltration_of_ne_zero F hi

/-- Every multiplicative filtration `F` is degreewise contained in `symbolicFiltration F`. -/
theorem le_symbolicFiltration {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [Ideal.IsMulFiltration F] (i : ℕ) :
    F i ≤ symbolicFiltration F i := by
  rw [symbolicFiltration_eq_firstSymbolicPower]
  exact le_firstSymbolicPower (F i)

/-- Uniform saturation characterization of `symbolicFiltration F i` via `(F 1).minimalPrimes`: for
every multiplicative filtration `F` and every `i : ℕ`, `symbolicFiltration F i` is the infimum over
`p : (F 1).minimalPrimes` of `(F i).saturationBy p.1.primeCompl`. -/
theorem symbolicFiltration_eq_iInf_minimalPrimes_one {R : Type*} [CommSemiring R]
    (F : ℕ → Ideal R) [hF : Ideal.IsMulFiltration F] (i : ℕ) :
    symbolicFiltration F i = ⨅ p : (F 1).minimalPrimes, (F i).saturationBy p.1.primeCompl := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [symbolicFiltration_zero, hF.zero_eq_top, Submodule.saturationBy_top, iInf_top]
  · rw [symbolicFiltration_of_ne_zero F hi, firstSymbolicPower_def]
    have hmin : (F i).minimalPrimes = (F 1).minimalPrimes :=
      minimalPrimes_eq_one F (Nat.one_le_iff_ne_zero.mpr hi)
    refine le_antisymm ?_ ?_
    · exact le_iInf fun p ↦
        iInf_le (fun q : (F i).minimalPrimes ↦ (F i).saturationBy q.1.primeCompl)
          ⟨p.1, hmin.symm ▸ p.2⟩
    · exact le_iInf fun p ↦
        iInf_le (fun q : (F 1).minimalPrimes ↦ (F i).saturationBy q.1.primeCompl)
          ⟨p.1, hmin ▸ p.2⟩

/-- Uniform localization-contraction formula for `symbolicFiltration F i` across
`(F 1).minimalPrimes`: `symbolicFiltration F i = ⨅ p : (F 1).minimalPrimes, ((F i) R_p) ∩ R`. -/
theorem symbolicFiltration_eq_iInf_comap_localization_one {R : Type*} [CommSemiring R]
    (F : ℕ → Ideal R) [Ideal.IsMulFiltration F] (i : ℕ) :
    symbolicFiltration F i =
      ⨅ p : (F 1).minimalPrimes,
        ((F i).map (algebraMap R (Localization.AtPrime p.1))).comap
          (algebraMap R (Localization.AtPrime p.1)) := by
  rw [symbolicFiltration_eq_iInf_minimalPrimes_one]
  exact iInf_congr fun p ↦
    (Ideal.comap_map_algebraMap_eq_saturationBy p.1.primeCompl
      (Localization.AtPrime p.1) (F i)).symm

/-- Elementwise membership criterion for `symbolicFiltration F i` via `(F 1).minimalPrimes`. -/
theorem mem_symbolicFiltration_iff_minimalPrimes_one {R : Type*} [CommSemiring R]
    (F : ℕ → Ideal R) [Ideal.IsMulFiltration F] (i : ℕ) {x : R} :
    x ∈ symbolicFiltration F i ↔ ∀ p : (F 1).minimalPrimes, ∃ s ∉ p.1, s * x ∈ F i := by
  rw [symbolicFiltration_eq_iInf_minimalPrimes_one]
  exact (Submodule.mem_iInf _).trans (forall_congr' fun _ ↦ Submodule.mem_saturationBy_iff)

/-- Single-step inclusion `symbolicFiltration F (n + 1) ≤ symbolicFiltration F n` for any
multiplicative filtration `F`. -/
theorem symbolicFiltration_succ_le {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [hF : Ideal.IsMulFiltration F] (n : ℕ) :
    symbolicFiltration F (n + 1) ≤ symbolicFiltration F n := by
  rw [symbolicFiltration_eq_iInf_minimalPrimes_one F (n + 1),
    symbolicFiltration_eq_iInf_minimalPrimes_one F n]
  exact iInf_mono fun _ ↦ Submodule.saturationBy_mono (hF.antitone (Nat.le_succ n))

/-- Antitonicity of `symbolicFiltration F` whenever `F` is a multiplicative filtration. -/
theorem antitone_symbolicFiltration {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [Ideal.IsMulFiltration F] : Antitone (symbolicFiltration F) :=
  antitone_nat_of_succ_le (symbolicFiltration_succ_le F)

/-- Submultiplicativity `symbolicFiltration F i * symbolicFiltration F j ≤
symbolicFiltration F (i + j)` for any multiplicative filtration `F`. -/
theorem symbolicFiltration_mul_le {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [hF : Ideal.IsMulFiltration F] (i j : ℕ) :
    symbolicFiltration F i * symbolicFiltration F j ≤ symbolicFiltration F (i + j) := by
  refine Submodule.mul_le.mpr fun x hx y hy ↦
    (mem_symbolicFiltration_iff_minimalPrimes_one F (i + j)).mpr fun p ↦ ?_
  obtain ⟨s, hs, hsx⟩ := (mem_symbolicFiltration_iff_minimalPrimes_one F i).mp hx p
  obtain ⟨t, ht, hty⟩ := (mem_symbolicFiltration_iff_minimalPrimes_one F j).mp hy p
  refine ⟨s * t, p.2.isPrime.mul_notMem hs ht, ?_⟩
  rw [mul_mul_mul_comm]
  exact hF.mul_le i j (Ideal.mul_mem_mul hsx hty)

/-- If `F : ℕ → Ideal R` is a multiplicative filtration of `R`, then its symbolic filtration
`symbolicFiltration F` is also a multiplicative filtration of `R`. -/
instance instIsMulFiltrationSymbolicFiltration {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [Ideal.IsMulFiltration F] : Ideal.IsMulFiltration (symbolicFiltration F) where
  zero_eq_top := symbolicFiltration_zero F
  antitone := antitone_symbolicFiltration F
  mul_le := symbolicFiltration_mul_le F

/-- Explicit theorem form of `instIsMulFiltrationSymbolicFiltration`: the symbolic filtration
`symbolicFiltration F` of any multiplicative filtration `F` is a multiplicative filtration. -/
theorem isMulFiltration_symbolicFiltration {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [Ideal.IsMulFiltration F] : Ideal.IsMulFiltration (symbolicFiltration F) :=
  inferInstance

/-- Degreewise radical invariance `(symbolicFiltration F i).radical = (F i).radical` for any
multiplicative filtration `F`. -/
@[simp, grind =]
theorem radical_symbolicFiltration {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [Ideal.IsMulFiltration F] (i : ℕ) :
    (symbolicFiltration F i).radical = (F i).radical := by
  rw [symbolicFiltration_eq_firstSymbolicPower, radical_firstSymbolicPower]

/-- Degreewise minimal-prime invariance `(symbolicFiltration F i).minimalPrimes =
(F i).minimalPrimes` for any multiplicative filtration `F`. -/
@[simp, grind =]
theorem minimalPrimes_symbolicFiltration {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [Ideal.IsMulFiltration F] (i : ℕ) :
    (symbolicFiltration F i).minimalPrimes = (F i).minimalPrimes := by
  rw [symbolicFiltration_eq_firstSymbolicPower, minimalPrimes_firstSymbolicPower]

/-- On the `I`-adic filtration `i ↦ I ^ i`, `symbolicFiltration` recovers the symbolic power
filtration `symbolicPower I`. -/
theorem symbolicFiltration_pow {R : Type*} [CommSemiring R] (I : Ideal R) :
    symbolicFiltration (fun i : ℕ ↦ I ^ i) = symbolicPower I := by
  ext i x
  rw [mem_symbolicFiltration_iff_minimalPrimes_one (fun k : ℕ ↦ I ^ k) i, mem_symbolicPower_iff]
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · have hp : p.1 ∈ (I ^ 1).minimalPrimes := by
      rw [pow_one]
      exact p.2
    exact h ⟨p.1, hp⟩
  · have hp : p.1 ∈ I.minimalPrimes := by
      simpa only [pow_one] using p.2
    exact h ⟨p.1, hp⟩

/-- Pointwise form of `symbolicFiltration_pow`:
`symbolicFiltration (fun k ↦ I ^ k) n = symbolicPower I n`. -/
theorem symbolicFiltration_pow_apply {R : Type*} [CommSemiring R] (I : Ideal R) (n : ℕ) :
    symbolicFiltration (fun k : ℕ ↦ I ^ k) n = symbolicPower I n :=
  congrFun (symbolicFiltration_pow I) n

/-- The symbolic filtration operator is idempotent on every `ℕ`-indexed family of ideals:
`symbolicFiltration (symbolicFiltration F) = symbolicFiltration F`. -/
@[simp, grind =]
theorem symbolicFiltration_idem {R : Type*} [CommSemiring R] (F : ℕ → Ideal R) :
    symbolicFiltration (symbolicFiltration F) = symbolicFiltration F := by
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · rfl
  · rw [symbolicFiltration_of_ne_zero _ hi, symbolicFiltration_of_ne_zero F hi,
      firstSymbolicPower_idem]

/-- Applying `symbolicFiltration` to `symbolicPower I` leaves `symbolicPower I` unchanged. -/
@[simp, grind =]
theorem symbolicFiltration_symbolicPower {R : Type*} [CommSemiring R] (I : Ideal R) :
    symbolicFiltration (symbolicPower I) = symbolicPower I := by
  rw [← symbolicFiltration_pow, symbolicFiltration_idem]

/-- For any multiplicative filtration `F : ℕ → Ideal R` and indices `j < i`, `F (i - j)` is
contained in the colon ideal `(F i).colon (F j : Set R)`. -/
theorem filtration_sub_le_colon {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [hF : Ideal.IsMulFiltration F] {i j : ℕ} (hij : j < i) :
    F (i - j) ≤ (F i).colon (F j : Set R) := by
  rw [Ideal.le_colon_set_iff]
  exact (hF.mul_le (i - j) j).trans_eq (congrArg F (Nat.sub_add_cancel hij.le))

end SymbolicFiltrationAndColon

/-! ### Non-vacuity and separation witnesses on commutative Noetherian rings -/

section NonVacuityWitnesses

/-- In `ℚ[X, Y]`, the first symbolic power of `Ideal.embIdeal = (X^2, X Y)` equals its unique
isolated primary component `Ideal.compIso = (X)`, strictly enlarging `Ideal.embIdeal` by dropping
the embedded primary component `(X^2, Y)`. -/
theorem firstSymbolicPower_embIdeal_eq_compIso :
    firstSymbolicPower Ideal.embIdeal = Ideal.compIso := by
  rw [firstSymbolicPower_eq_iInf_minimalPrimaryDecomposition
    Ideal.isMinimalPrimaryDecomposition_embIdeal_fst]
  refine le_antisymm ?_ ?_
  · exact iInf_le_of_le Ideal.compIso
      (iInf_le_of_le (Finset.mem_insert_self _ _)
        (iInf_le _ Ideal.isIsolatedComponent_embIdeal_compIso.radical_mem_minimalPrimes))
  · refine le_iInf₂ fun Q hQt ↦ le_iInf fun hQmin ↦ ?_
    rcases Finset.mem_insert.mp hQt with rfl | hQ'
    · exact le_rfl
    · rw [Finset.mem_singleton.mp hQ'] at hQmin
      exact (Ideal.isEmbeddedComponent_embIdeal_compEmb₁.radical_notMem_minimalPrimes hQmin).elim

/-- Strict chain `Ideal.embIdeal < firstSymbolicPower Ideal.embIdeal < ⊤` in the two-dimensional
Noetherian polynomial ring `ℚ[X, Y]`. -/
theorem embIdeal_lt_firstSymbolicPower_lt_top :
    Ideal.embIdeal < firstSymbolicPower Ideal.embIdeal ∧
      firstSymbolicPower Ideal.embIdeal < ⊤ := by
  rw [firstSymbolicPower_embIdeal_eq_compIso]
  refine ⟨lt_of_le_not_ge (Ideal.embIdeal_eq_compIso_inf_compEmb₁.trans_le inf_le_left)
    fun hle ↦ ?_,
    lt_top_iff_ne_top.mpr Ideal.isIsolatedComponent_embIdeal_compIso.isPrimary.ne_top⟩
  have hsub : Ideal.compIso ≤ Ideal.compEmb₁ :=
    (le_inf le_rfl
      (hle.trans (Ideal.embIdeal_eq_compIso_inf_compEmb₁.trans_le inf_le_right))).trans
      inf_le_right
  have hx : MvPolynomial.X (0 : Fin 2) ∈ Ideal.compEmb₁ :=
    hsub (Ideal.compIso_def ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (Ideal.compEmb₁_def ▸ hx)
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (Fin.cons Polynomial.X (fun _ ↦ 0))
  have hφ := congrArg (fun p ↦ (φ p).coeff 1) hab
  simp only [φ, map_add, map_mul, map_pow, MvPolynomial.aeval_X, Fin.cons_zero, Fin.cons_one,
    mul_zero, add_zero, Polynomial.coeff_mul_X_pow', Polynomial.coeff_X_one] at hφ
  norm_num at hφ

/-- In `ℤ`, the primary ideal `(4)` satisfies `firstSymbolicPower (4) = (4) < (2) = √(4)`,
demonstrating that `firstSymbolicPower` preserves isolated primary multiplicity rather than
collapsing to the radical. -/
theorem firstSymbolicPower_span_four_int :
    firstSymbolicPower (Ideal.span {(4 : ℤ)}) = Ideal.span {(4 : ℤ)} ∧
      firstSymbolicPower (Ideal.span {(4 : ℤ)}) < (Ideal.span {(4 : ℤ)}).radical := by
  have hfirst : firstSymbolicPower (Ideal.span {(4 : ℤ)}) = Ideal.span {(4 : ℤ)} :=
    firstSymbolicPower_of_isPrimary Ideal.isPPrimary_span_four_span_two_int.isPrimary
  refine ⟨hfirst, ?_⟩
  rw [hfirst, Ideal.isPPrimary_span_four_span_two_int.radical_eq, lt_iff_le_not_ge,
    Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
  exact ⟨⟨2, by norm_num⟩, by omega⟩

/-- On the quadratic cone coordinate ring `Ideal.QuadCone = ℤ[X₀, X₁, X₂] ⧸ (X₀ X₁ - X₂²)`, the
symbolic filtration of the `quadConePrime`-adic filtration strictly enlarges `quadConePrime ^ 2` at
degree `2`. -/
theorem quadConePrime_sq_lt_symbolicFiltration_two :
    Ideal.quadConePrime ^ 2 < symbolicFiltration (fun i : ℕ ↦ Ideal.quadConePrime ^ i) 2 := by
  let _ := Ideal.instIsPrimeQuadConePrime
  rw [symbolicFiltration_pow_apply, symbolicPower_of_isPrime]
  exact Ideal.quadConePrime_sq_lt_symbolicPow_two

/-- Non-vacuity witness on `ℤ` for `nonUnitalSubring_subset_union_prime`: with two genuinely
non-prime ideals `(4)` and `(6)` and one prime ideal `(2)`, all hypotheses hold simultaneously for
the nontrivial non-unital subring `2ℤ`. -/
theorem exists_nonUnitalSubring_subset_union_two_nonPrime_int :
    ∃ (P : Fin 3 → Ideal ℤ) (S : NonUnitalSubring ℤ),
      (2 : ℤ) ∈ S ∧ (1 : ℤ) ∉ S ∧
      {i : Fin 3 | ¬ (P i).IsPrime}.ncard = 2 ∧
      (S : Set ℤ) ⊆ ⋃ i : Fin 3, (P i : Set ℤ) ∧
      ∃ j : Fin 3, (S : Set ℤ) ⊆ P j := by
  let P : Fin 3 → Ideal ℤ :=
    ![Ideal.span {(4 : ℤ)}, Ideal.span {(6 : ℤ)}, Ideal.span {(2 : ℤ)}]
  let S : NonUnitalSubring ℤ := NonUnitalSubring.ofClass (Ideal.span {(2 : ℤ)})
  have hP0 : ¬ (P 0).IsPrime := fun h ↦ by
    have hmul : (2 : ℤ) * 2 ∈ Ideal.span {(4 : ℤ)} :=
      Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩
    rcases h.mem_or_mem hmul with h2 | h2 <;>
    · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h2; omega
  have hP1 : ¬ (P 1).IsPrime := fun h ↦
    Ideal.not_isPPrimary_span_six_int (Ideal.span {(6 : ℤ)}) h.isPPrimary_self
  have hP2 : (P 2).IsPrime := Ideal.isPPrimary_span_four_span_two_int.isPrime
  have hset : {i : Fin 3 | ¬ (P i).IsPrime} = ({0, 1} : Finset (Fin 3)) := by
    ext i
    fin_cases i
    · simp [hP0]
    · simp [hP1]
    · simp [hP2]
  have hncard : {i : Fin 3 | ¬ (P i).IsPrime}.ncard = 2 := by
    rw [hset, Set.ncard_coe_finset]
    decide
  have hsub : (S : Set ℤ) ⊆ ⋃ i : Fin 3, (P i : Set ℤ) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨2, hx⟩
  refine ⟨P, S, Ideal.mem_span_singleton_self 2, ?_, hncard, hsub,
    nonUnitalSubring_subset_union_prime (by decide) P (hncard.le) S hsub⟩
  intro h1
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
  omega

end NonVacuityWitnesses

end Papers.arxiv_2601_13794

end
