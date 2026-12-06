module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pagdame Tiebekabe, "The Diophantine
   equation $p^{x}+6^{y}=z^{2n}$: a complete solution for half of the primes", arXiv:2609.09214
   (v1), https://arxiv.org/abs/2609.09214. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09214.MainEquation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
public import TauCeti.NumberTheory.Chebotarev.Density.PrimesCongruent
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Density Corollary and the Exceptional Prime $p = 13$ (`arXiv:2609.09214v1`)

This module formalizes Corollary 1.2 (`\label{cor:density}`) and Section 5 (`\label{sec:13}`,
Theorem 1.4 `\label{thm:13}`) of Pagdame Tiebekabe, *The Diophantine equation $p^{x}+6^{y}=z^{2n}$:
a complete solution for half of the primes* (`arXiv:2609.09214v1`):

1. **Corollary 1.2 (`\label{cor:density}`)**:
   - Containment of primes $p \equiv 7, 11, 13, 17 \pmod{24}$ with $p \ne 13$ in the set of primes
     for which $p^x + 6^y = z^2$ (and $p^x + 6^y = z^{2n}$) has no positive integer solution
     (`negLegendreSixPrimesNoThirteen_subset_unsolvablePrimesEqTwo`,
     `negLegendreSixPrimesNoThirteen_subset_unsolvablePrimesAllN`).
   - Exact Dirichlet density $1 / 2$ and natural density $1 / 2$ of the four residue classes
     $7, 11, 13, 17 \pmod{24}$ in $\mathrm{Spec}(\mathcal{O}_{\mathbb{Q}})$ (with or
     without $p = 13$), lower Dirichlet density bound $1 / 2$ for the unsolvable prime set, and the
     prime-counting asymptotic $\pi_S(x) / (x / \log x) \to 1 / 2$ as $x \to \infty$
     (`hasDirichletDensity_negLegendreSixHeightOneSet`,
     `hasDirichletDensity_negLegendreSixHeightOneSet_diff_thirteen`,
     `isLowerDirichletDensityBound_unsolvableHeightOneSet`,
     `hasNaturalDensity_negLegendreSixHeightOneSet`,
     `tendsto_primeCount_negLegendreSixHeightOneSet`).
2. **Section 5 (`\label{sec:13}`, Theorem 1.4 `\label{thm:13}`)**:
   - Complete resolution of $13^x + 6^y = z^2$ (`\label{eq:13}`) in positive integers $x, y, z$,
     proving that $(x, y, z) = (1, 2, 7)$ is the unique solution via the four parity cases
     ($y = 1$ modulo $4$ and modulo $13$; $y = 2m$ even via `even_y_reduction` and
     `ramanujan_nagell_six_exp_eq_one`; $y \ge 3$ odd and $x$ odd modulo $13$; $y \ge 3$ odd and
     $x = 2a$ even via `odd_y_even_x_reduction`, divisibility by $5$, and reduction modulo $3$)
     (`exceptional_prime_thirteen_unique`, `exceptional_prime_thirteen_iff`).

## Main declarations

- `Papers.«arxiv-2609.09214».unsolvablePrimesEqTwo`
- `Papers.«arxiv-2609.09214».unsolvablePrimesAllN`
- `Papers.«arxiv-2609.09214».negLegendreSixPrimesNoThirteen`
- `Papers.«arxiv-2609.09214».negLegendreSixPrimesNoThirteen_subset_unsolvablePrimesEqTwo`
- `Papers.«arxiv-2609.09214».negLegendreSixHeightOneSet`
- `Papers.«arxiv-2609.09214».unsolvableHeightOneSet`
- `Papers.«arxiv-2609.09214».hasDirichletDensity_negLegendreSixHeightOneSet`
- `Papers.«arxiv-2609.09214».hasDirichletDensity_negLegendreSixHeightOneSet_diff_thirteen`
- `Papers.«arxiv-2609.09214».isLowerDirichletDensityBound_unsolvableHeightOneSet`
- `Papers.«arxiv-2609.09214».hasNaturalDensity_negLegendreSixHeightOneSet`
- `Papers.«arxiv-2609.09214».tendsto_primeCount_negLegendreSixHeightOneSet`
- `Papers.«arxiv-2609.09214».exceptional_prime_thirteen_unique`
- `Papers.«arxiv-2609.09214».exceptional_prime_thirteen_iff`

## Source correspondence

- `Tiebekabe-Diophantine-px-6y-z2n.tex`:
  - Corollary 1.2 (`\label{cor:density}`, proof in Section 4):
    `negLegendreSixPrimesNoThirteen_subset_unsolvablePrimesEqTwo`,
    `hasDirichletDensity_negLegendreSixHeightOneSet_diff_thirteen`,
    `isLowerDirichletDensityBound_unsolvableHeightOneSet`,
    `tendsto_primeCount_negLegendreSixHeightOneSet`.
  - Section 5 (`\label{sec:13}`, Equation `\label{eq:13}`, Theorem 1.4 `\label{thm:13}`):
    `exceptional_prime_thirteen_unique`, `exceptional_prime_thirteen_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_09214

open Filter IsDedekindDomain NumberField
open scoped NumberField Topology

/-! ### 1. Corollary 1.2 (`\label{cor:density}`): Containment and Density of Unsolvable Primes -/

/-- The set of primes $p$ for which $p^x + 6^y = z^2$ has no solution in positive integers
$x, y, z \ge 1$. -/
def unsolvablePrimesEqTwo : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z → p ^ x + 6 ^ y ≠ z ^ 2}

/-- The set of primes $p$ for which $p^x + 6^y = z^{2n}$ has no solution in positive integers
$n, x, y, z \ge 1$. -/
def unsolvablePrimesAllN : Set ℕ :=
  {p : ℕ | p.Prime ∧
    ∀ n x y z : ℕ, 1 ≤ n → 1 ≤ x → 1 ≤ y → 1 ≤ z → p ^ x + 6 ^ y ≠ z ^ (2 * n)}

/-- The set of primes $p \equiv 7, 11, 13, 17 \pmod{24}$ with $p \ne 13$. -/
def negLegendreSixPrimesNoThirteen : Set ℕ :=
  {p : ℕ | p.Prime ∧ (p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17) ∧ p ≠ 13}

/-- Every prime $p \equiv 7, 11, 13, 17 \pmod{24}$ with $p \ne 13$ belongs to
`unsolvablePrimesAllN` (Theorem 1.1). -/
theorem negLegendreSixPrimesNoThirteen_subset_unsolvablePrimesAllN :
    negLegendreSixPrimesNoThirteen ⊆ unsolvablePrimesAllN := by
  rintro p ⟨hp, hmod, hp13⟩
  refine ⟨hp, fun n x y z hn hx hy hz heq ↦ ?_⟩
  have hp5 : 5 ≤ p := by
    have : p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 4 :=
      ⟨hp.ne_zero, hp.ne_one, by omega, by omega, by omega⟩
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hleg : legendreSym p 6 = -1 := (legendreSym_six_eq_neg_one_iff hp5).mpr hmod
  exact hp13 (main_theorem hleg hn hx hy hz heq).1

/-- **Corollary 1.2 (`\label{cor:density}`, containment)**: the set of primes $p$ for which
$p^x + 6^y = z^2$ has no positive integer solution contains the residue classes
$7, 11, 13, 17 \pmod{24}$ with the unique exception $p = 13$. -/
theorem negLegendreSixPrimesNoThirteen_subset_unsolvablePrimesEqTwo :
    negLegendreSixPrimesNoThirteen ⊆ unsolvablePrimesEqTwo := by
  intro p hp
  obtain ⟨hprime, hall⟩ := negLegendreSixPrimesNoThirteen_subset_unsolvablePrimesAllN hp
  exact ⟨hprime, fun x y z hx hy hz heq ↦ hall 1 x y z le_rfl hx hy hz (by simpa using heq)⟩

/-- The height-one primes of $\mathcal{O}_{\mathbb{Q}}$ whose absolute norm lies in the residue
classes $7, 11, 13, 17 \pmod{24}$ (equivalently $\left(\frac{6}{p}\right) = -1$). -/
def negLegendreSixHeightOneSet : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 : HeightOneSpectrum (𝓞 ℚ) |
    Ideal.absNorm 𝔭.asIdeal % 24 = 7 ∨
    Ideal.absNorm 𝔭.asIdeal % 24 = 11 ∨
    Ideal.absNorm 𝔭.asIdeal % 24 = 13 ∨
    Ideal.absNorm 𝔭.asIdeal % 24 = 17}

/-- The height-one primes of $\mathcal{O}_{\mathbb{Q}}$ corresponding to rational primes for which
$p^x + 6^y = z^2$ has no positive integer solution. -/
def unsolvableHeightOneSet : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∈ unsolvablePrimesEqTwo}

private def residueClassSet24 (c : ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal % 24 = c % 24}

private def classesMod24 : Finset ℕ := {7, 11, 13, 17}

private theorem negLegendreSixHeightOneSet_eq_biUnion :
    negLegendreSixHeightOneSet = ⋃ c ∈ classesMod24, residueClassSet24 c := by
  ext 𝔭
  simp only [negLegendreSixHeightOneSet, residueClassSet24, classesMod24, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨7, Or.inl rfl, h⟩
    · exact ⟨11, Or.inr (Or.inl rfl), h⟩
    · exact ⟨13, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨17, Or.inr (Or.inr (Or.inr rfl)), h⟩
  · rintro ⟨c, rfl | rfl | rfl | rfl, hc⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))

private theorem classesMod24_pairwiseDisjoint :
    (classesMod24 : Set ℕ).PairwiseDisjoint residueClassSet24 := by
  intro a ha b hb hab
  simp only [Function.onFun, Set.disjoint_left]
  intro 𝔭 hpa hpb
  simp only [classesMod24, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  simp only [residueClassSet24, Set.mem_ofPred_eq] at hpa hpb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega

private theorem isUnit_mod24_of_mem_classesMod24 {c : ℕ} (hc : c ∈ classesMod24) :
    IsUnit (c : ZMod 24) := by
  simp only [classesMod24, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> decide

private theorem finite_heightOne_absNorm_eq_13 :
    ({𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal = 13}).Finite := by
  refine Set.Subsingleton.finite fun v hv w hw ↦ ?_
  simp only [Set.mem_ofPred_eq, Rat.HeightOneSpectrum.absNorm_asIdeal] at hv hw
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (hv.trans hw.symm))

/-- Removal of the single prime $p = 13$ embeds `negLegendreSixHeightOneSet` into
`unsolvableHeightOneSet`. -/
theorem negLegendreSixHeightOneSet_diff_thirteen_subset_unsolvable :
    negLegendreSixHeightOneSet \ {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal = 13} ⊆
      unsolvableHeightOneSet := by
  rintro 𝔭 ⟨hmod, hne13⟩
  apply negLegendreSixPrimesNoThirteen_subset_unsolvablePrimesEqTwo
  refine ⟨?_, hmod, hne13⟩
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭

/-- The union of the four residue classes $7, 11, 13, 17 \pmod{24}$ has exact Dirichlet density
$4 / \varphi(24) = 4 / 8 = 1 / 2$. -/
theorem hasDirichletDensity_negLegendreSixHeightOneSet :
    NumberField.Set.HasDirichletDensity negLegendreSixHeightOneSet (1 / 2) := by
  rw [negLegendreSixHeightOneSet_eq_biUnion]
  have hsum : (∑ _ ∈ classesMod24, (1 / (Nat.totient 24 : ℝ))) = 1 / 2 := by
    simp only [Finset.sum_const, classesMod24]
    norm_num [show Nat.totient 24 = 8 by decide]
  rw [← hsum]
  exact NumberField.Set.hasDirichletDensity_biUnion_finset
    (fun c hc ↦ NumberField.Chebotarev.hasDirichletDensity_primesCongruent 24 c
      (isUnit_mod24_of_mem_classesMod24 hc))
    classesMod24_pairwiseDisjoint

/-- Excluding the single prime $p = 13$ preserves the exact Dirichlet density $1 / 2$. -/
theorem hasDirichletDensity_negLegendreSixHeightOneSet_diff_thirteen :
    NumberField.Set.HasDirichletDensity
      (negLegendreSixHeightOneSet \ {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal = 13})
      (1 / 2) := by
  refine hasDirichletDensity_negLegendreSixHeightOneSet.of_finite_symmDiff ?_
  refine finite_heightOne_absNorm_eq_13.subset fun 𝔭 h𝔭 ↦ ?_
  simp only [symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not] at h𝔭
  tauto

/-- **Corollary 1.2 (`\label{cor:density}`, lower Dirichlet density)**: the set of primes $p$ for
which $p^x + 6^y = z^2$ has no positive integer solution has relative Dirichlet density at least
$1 / 2$. -/
theorem isLowerDirichletDensityBound_unsolvableHeightOneSet :
    NumberField.Set.IsLowerDirichletDensityBound unsolvableHeightOneSet (1 / 2) :=
  hasDirichletDensity_negLegendreSixHeightOneSet_diff_thirteen.isLowerDirichletDensityBound.mono_set
    negLegendreSixHeightOneSet_diff_thirteen_subset_unsolvable

/-- The union of the four residue classes $7, 11, 13, 17 \pmod{24}$ has exact natural density
$1 / 2$. -/
theorem hasNaturalDensity_negLegendreSixHeightOneSet :
    NumberField.Set.HasNaturalDensity negLegendreSixHeightOneSet (1 / 2) := by
  rw [negLegendreSixHeightOneSet_eq_biUnion]
  have hsum : (∑ _ ∈ classesMod24, (1 / (Nat.totient 24 : ℝ))) = 1 / 2 := by
    simp only [Finset.sum_const, classesMod24]
    norm_num [show Nat.totient 24 = 8 by decide]
  rw [← hsum]
  exact NumberField.Set.hasNaturalDensity_biUnion_finset
    (fun c hc ↦ NumberField.Chebotarev.hasNaturalDensity_primesCongruent 24 c
      (isUnit_mod24_of_mem_classesMod24 hc))
    classesMod24_pairwiseDisjoint

/-- Excluding the single prime $p = 13$ preserves the exact natural density $1 / 2$. -/
theorem hasNaturalDensity_negLegendreSixHeightOneSet_diff_thirteen :
    NumberField.Set.HasNaturalDensity
      (negLegendreSixHeightOneSet \ {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal = 13})
      (1 / 2) := by
  refine hasNaturalDensity_negLegendreSixHeightOneSet.of_finite_symmDiff ?_
  refine finite_heightOne_absNorm_eq_13.subset fun 𝔭 h𝔭 ↦ ?_
  simp only [symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not] at h𝔭
  tauto

/-- **Corollary 1.2 (`\label{cor:density}`, prime counting asymptotic)**: the four residue
classes $7, 11, 13, 17 \pmod{24}$ (and hence also after removing $p = 13$) contain
$\sim x / (2 \log x)$ primes up to $x$. -/
theorem tendsto_primeCount_negLegendreSixHeightOneSet :
    Tendsto (fun x : ℝ ↦ TauCeti.primeCount ℚ negLegendreSixHeightOneSet x / (x / Real.log x))
      atTop (nhds (1 / 2)) :=
  (NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log.mp
    hasNaturalDensity_negLegendreSixHeightOneSet)

/-- Prime-counting asymptotic $\sim x / (2 \log x)$ for the four residue classes modulo $24$
excluding $p = 13$. -/
theorem tendsto_primeCount_negLegendreSixHeightOneSet_diff_thirteen :
    Tendsto (fun x : ℝ ↦
      TauCeti.primeCount ℚ
        (negLegendreSixHeightOneSet \
          {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal = 13}) x /
        (x / Real.log x))
      atTop (nhds (1 / 2)) :=
  (NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log.mp
    hasNaturalDensity_negLegendreSixHeightOneSet_diff_thirteen)

/-! ### 2. Section 5 (`\label{sec:13}`, Theorem 1.4 `\label{thm:13}`):
The Exceptional Prime $p = 13$ -/

private theorem legendreSym_thirteen_six :
    @legendreSym 13 ⟨by decide⟩ 6 = -1 :=
  (@legendreSym_six_eq_neg_one_iff 13 ⟨by decide⟩ (by decide)).mpr
    (Or.inr (Or.inr (Or.inl rfl)))

/-- **Theorem 1.4 (`\label{thm:13}`, The exceptional prime)**: the Diophantine equation
$13^x + 6^y = z^2$ (`\label{eq:13}`) has $(x, y, z) = (1, 2, 7)$ as its unique solution in
positive integers $x, y, z \ge 1$. -/
theorem exceptional_prime_thirteen_unique {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (heq : 13 ^ x + 6 ^ y = z ^ 2) :
    x = 1 ∧ y = 2 ∧ z = 7 := by
  have hp13 : Nat.Prime 13 := by decide
  have : Fact (Nat.Prime 13) := ⟨hp13⟩
  have hp5 : 5 ≤ 13 := by decide
  by_cases hy1 : y = 1
  · exfalso
    subst hy1
    rw [pow_one] at heq
    rcases Nat.even_or_odd x with hx_even | hx_odd
    · obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp hx_even
      have h13_mod4 : 13 ^ (2 * a) % 4 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      have hsq4 : (z ^ 2) % 4 = 0 ∨ (z ^ 2) % 4 = 1 := by
        have hmod4 : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
        rcases hmod4 with h | h | h | h <;> rw [sq, Nat.mul_mod, h] <;> decide
      omega
    · have hmod : ((6 : ℤ) : ZMod 13) = ((z : ℕ) : ZMod 13) ^ 2 := by
        have hcast : ((13 ^ x + 6 : ℕ) : ZMod 13) = ((z ^ 2 : ℕ) : ZMod 13) :=
          congrArg (Nat.cast (R := ZMod 13)) heq
        push_cast at hcast
        have hx0 : x ≠ 0 := by omega
        have h13x0 : ((13 : ZMod 13) ^ x) = 0 := by
          rw [show (13 : ZMod 13) = 0 from ZMod.natCast_self 13, zero_pow hx0]
        rw [h13x0, zero_add] at hcast
        push_cast
        exact hcast
      have h6_ne0 : ((6 : ℤ) : ZMod 13) ≠ 0 := by
        intro h0
        have h0' : ((6 : ℕ) : ZMod 13) = 0 := by exact_mod_cast h0
        have hval := congrArg ZMod.val h0'
        rw [ZMod.val_natCast, ZMod.val_zero] at hval
        omega
      have h1 : legendreSym 13 6 = 1 :=
        (legendreSym.eq_one_iff 13 h6_ne0).mpr ⟨(z : ZMod 13), by rw [← sq]; exact hmod⟩
      have hleg := legendreSym_thirteen_six
      omega
  · rcases Nat.even_or_odd y with hy_even | hy_odd
    · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hy_even
      have hm1 : 1 ≤ m := by omega
      have heq2 : 13 ^ x + 6 ^ (2 * m) = z ^ (2 * 1) := by simpa using heq
      obtain ⟨hz_sub, h13x⟩ := even_y_reduction hp13 hp5 heq2
      rw [pow_one] at hz_sub
      have hx1 : x = 1 := ramanujan_nagell_six_exp_eq_one hp5 hx hm1 h13x
      subst hx1
      rw [pow_one] at h13x
      have hm_eq1 : m = 1 := by
        by_contra hm_ne1
        have hm2 : 2 ≤ m := by omega
        have h36 : 6 ^ 2 ≤ 6 ^ m := Nat.pow_le_pow_right (by decide) hm2
        omega
      subst hm_eq1
      norm_num at h13x hz_sub
      exact ⟨rfl, rfl, by omega⟩
    · exfalso
      have hy3 : 3 ≤ y := by
        obtain ⟨k, rfl⟩ := hy_odd
        omega
      rcases Nat.even_or_odd x with hx_even | hx_odd
      · obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp hx_even
        have ha1 : 1 ≤ a := by omega
        have heq2 : 13 ^ (2 * a) + 6 ^ y = z ^ (2 * 1) := by simpa using heq
        rcases odd_y_even_x_reduction hp13 hp5 hy3 heq2 with hcase1 | hcase2
        · have h5_dvd : 5 ∣ 13 ^ a := by
            rw [hcase1]
            exact five_dvd_three_pow_sub_two_pow hy3 hy_odd
          have hp5_13 : 5 = 13 :=
            (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp13).mp
              (Nat.prime_five.dvd_of_dvd_pow h5_dvd)
          omega
        · by_cases hy3_eq : y = 3
          · subst hy3_eq
            norm_num at hcase2
            have ha2 : 2 ≤ a := by
              by_contra hlt2
              interval_cases a; norm_num at hcase2
            have h169 : 13 ^ 2 ≤ 13 ^ a := Nat.pow_le_pow_right (by decide) ha2
            omega
          · have hy5 : 5 ≤ y := by
              obtain ⟨k, rfl⟩ := hy_odd
              omega
            have h3_dvd : 3 ∣ 2 ^ (y - 2) * 3 ^ y := by
              have hy_split : y = (y - 1) + 1 := by omega
              nth_rw 2 [hy_split]
              rw [pow_add]
              exact ⟨2 ^ (y - 2) * 3 ^ (y - 1), by ring⟩
            have h13a_pos : 1 ≤ 13 ^ a := Nat.one_le_pow a 13 (by decide)
            have hmod3 : 13 ^ a % 3 = 2 := by
              obtain ⟨q, hq⟩ := h3_dvd
              omega
            have h13a_mod3 : 13 ^ a % 3 = 1 := by
              rw [Nat.pow_mod]
              norm_num
            omega
      · have hmod : ((6 ^ y : ℤ) : ZMod 13) = ((z : ℕ) : ZMod 13) ^ 2 := by
          have hcast : ((13 ^ x + 6 ^ y : ℕ) : ZMod 13) = ((z ^ 2 : ℕ) : ZMod 13) :=
            congrArg (Nat.cast (R := ZMod 13)) heq
          push_cast at hcast
          have hx0 : x ≠ 0 := by omega
          have h13x0 : ((13 : ZMod 13) ^ x) = 0 := by
            rw [show (13 : ZMod 13) = 0 from ZMod.natCast_self 13, zero_pow hx0]
          rw [h13x0, zero_add] at hcast
          push_cast
          exact hcast
        have h6_ne0 : (6 : ZMod 13) ≠ 0 := by
          intro h0
          have h0' : ((6 : ℕ) : ZMod 13) = 0 := by exact_mod_cast h0
          have hval := congrArg ZMod.val h0'
          rw [ZMod.val_natCast, ZMod.val_zero] at hval
          omega
        have h6y_ne0 : ((6 ^ y : ℤ) : ZMod 13) ≠ 0 := by
          push_cast
          exact pow_ne_zero y h6_ne0
        have hleg_sq : legendreSym 13 (6 ^ y) = 1 :=
          (legendreSym.eq_one_iff 13 h6y_ne0).mpr ⟨(z : ZMod 13), by rw [← sq]; exact hmod⟩
        have hleg_pow : ∀ m : ℕ, legendreSym 13 (6 ^ m) = (legendreSym 13 6) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_succ, legendreSym.mul, ih]
        rw [hleg_pow y, legendreSym_thirteen_six, hy_odd.neg_one_pow] at hleg_sq
        omega

/-- Bidirectional characterization for Theorem 1.4 (`\label{thm:13}`): for positive integers
$x, y, z \ge 1$, $13^x + 6^y = z^2$ if and only if $(x, y, z) = (1, 2, 7)$. -/
theorem exceptional_prime_thirteen_iff {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    13 ^ x + 6 ^ y = z ^ 2 ↔ x = 1 ∧ y = 2 ∧ z = 7 := by
  constructor
  · exact exceptional_prime_thirteen_unique hx hy hz
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end Papers.arxiv_2609_09214

end
