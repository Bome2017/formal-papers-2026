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

public import Papers.arxiv_2601_13794.SymbolicFiltration

import Mathlib.RingTheory.Localization.Submodule

/-!
# Strongly Persistent and Persistent Filtrations of Ideals

This module formalizes the theory of strongly persistent and persistent multiplicative filtrations
of ideals over commutative rings under standard Lean axioms, developing the colon-ideal calculus
of arbitrary filtrations, compatibility with first symbolic powers and symbolic filtrations, and
local criteria for colon stability and associated-prime persistence.

Given an $\mathbb{N}$-indexed family of ideals $F : \mathbb{N} \to \mathrm{Ideal}\,R$, strong
persistence (`IsStronglyPersistent F`) asserts $(F(i + 1) : F(1)) = F(i)$ for all
$i \in \mathbb{N}$, while persistence (`IsPersistent F`) asserts
$\mathrm{Ass}_R(R / F(i)) \subseteq \mathrm{Ass}_R(R / F(i + 1))$ for all $i \in \mathbb{N}$. For
any multiplicative filtration, strong persistence is equivalent to the general difference law
$(F(i) : F(j)) = F(i - j)$ for all $j \le i$ (and for all $1 \le j \le i$), specializing to the
classical strong persistence and symbolic strong persistence properties of ordinary and symbolic
powers of an ideal $I$ (including the unconditional identity
$(I^{(t + 1)} : I^{(1)}) = (I^{(t + 1)} : I)$).

Over a Noetherian commutative ring $R$, whenever three ideals $I, J, L$ share the same set of
minimal prime ideals and satisfy $(I : J) = L$, their first symbolic powers satisfy
$(I^{(1)} : J^{(1)}) = L^{(1)}$; consequently, if a multiplicative filtration $\mathcal{F}$ is
strongly persistent, then its associated symbolic filtration $\mathcal{F}_{\mathrm{sym}}$ is also
strongly persistent. Localizing at prime ideals $\mathfrak{p}$ and analyzing elements of the
socle-like colon quotient $((I_{\mathfrak{p}} : \mathfrak{m}_{\mathfrak{p}}) \setminus
I_{\mathfrak{p}})$ yields an exact local criterion for $(F(k + 1) : F(1)) = F(k)$ across
$\mathfrak{p} \in \mathrm{Ass}_R(R / F(k))$ and establishes that every strongly persistent
multiplicative filtration over a Noetherian ring is persistent.

## Main declarations

* `Papers.arxiv_2601_13794.IsStronglyPersistent`,
  `Papers.arxiv_2601_13794.isStronglyPersistent_iff_forall_pos`,
  `Papers.arxiv_2601_13794.isStronglyPersistent_pow_iff`,
  `Papers.arxiv_2601_13794.symbolicPower_colon_firstSymbolicPower_eq_colon_self`,
  `Papers.arxiv_2601_13794.isStronglyPersistent_symbolicPower_iff`,
  `Papers.arxiv_2601_13794.isStronglyPersistent_symbolicPower_iff_colon_self`: strong persistence
  of filtrations and specializations to ordinary and minimal-prime symbolic powers.
* `Papers.arxiv_2601_13794.IsPersistent`,
  `Papers.arxiv_2601_13794.isPersistent_iff_forall_pos`,
  `Papers.arxiv_2601_13794.isPersistent_pow_iff`,
  `Papers.arxiv_2601_13794.isPersistent_symbolicPower_iff`: persistence of associated primes
  along filtrations and power/symbolic-power specializations.
* `Papers.arxiv_2601_13794.forall_colon_eq_sub_iff_forall_colon_one_eq`,
  `Papers.arxiv_2601_13794.isStronglyPersistent_iff_forall_colon_eq_sub`,
  `Papers.arxiv_2601_13794.IsStronglyPersistent.colon_eq_sub`,
  `Papers.arxiv_2601_13794.colon_pow_eq_sub_of_isStronglyPersistent`,
  `Papers.arxiv_2601_13794.colon_symbolicPower_eq_sub_of_isStronglyPersistent`: equivalence of
  single-step strong persistence with $(F(i) : F(j)) = F(i - j)$ across all $j \le i$.
* `Papers.arxiv_2601_13794.map_localization_eq_of_mem_isMinimalPrimaryDecomposition`,
  `Papers.arxiv_2601_13794.map_atPrime_eq_of_mem_isMinimalPrimaryDecomposition`: agreement of
  $I R_{\mathfrak{p}}$ with $Q R_{\mathfrak{p}}$ at isolated primary components.
* `Papers.arxiv_2601_13794.firstSymbolicPower_colon_eq_of_fg`,
  `Papers.arxiv_2601_13794.firstSymbolicPower_colon_eq`: preservation of colon ideals under first
  symbolic powers when $\mathrm{Min}(I) = \mathrm{Min}(J) = \mathrm{Min}(L)$.
* `Papers.arxiv_2601_13794.IsStronglyPersistent.symbolicFiltration`,
  `Papers.arxiv_2601_13794.IsStronglyPersistent.symbolicPower_of_pow`: passage of strong
  persistence from $\mathcal{F}$ to $\mathcal{F}_{\mathrm{sym}}$ and from ordinary powers to
  symbolic powers.
* `Papers.arxiv_2601_13794.mem_colon_maximalIdeal_sdiff_iff`,
  `Papers.arxiv_2601_13794.mem_colon_maximalIdeal_atPrime_sdiff_iff`,
  `Papers.arxiv_2601_13794.exists_mem_colon_maximalIdeal_atPrime_sdiff_iff_maximalIdeal_mem`,
  `Papers.arxiv_2601_13794.exists_mem_colon_maximalIdeal_atPrime_sdiff_iff_mem_associatedPrimes`:
  local maximal-annihilator characterization of $((I_{\mathfrak{p}} : \mathfrak{m}_{\mathfrak{p}})
  \setminus I_{\mathfrak{p}})$ and associated primes.
* `Papers.arxiv_2601_13794.associatedPrimes_subset_succ_of_exists_mul_notMem`,
  `Papers.arxiv_2601_13794.colon_one_eq_iff_exists_mul_notMem`,
  `Papers.arxiv_2601_13794.IsStronglyPersistent.isPersistent`,
  `Papers.arxiv_2601_13794.IsStronglyPersistent.isPersistent_pow`,
  `Papers.arxiv_2601_13794.IsStronglyPersistent.isPersistent_symbolicPower_of_pow`: local
  non-annihilation criterion for $(F(k + 1) : F(1)) = F(k)$ and implication from strong persistence
  to persistence.
* `Papers.arxiv_2601_13794.isStronglyPersistent_pow_span_two_int`,
  `Papers.arxiv_2601_13794.shiftedTwoFiltrationInt`,
  `Papers.arxiv_2601_13794.isPersistent_not_isStronglyPersistent_shiftedTwoFiltrationInt`,
  `Papers.arxiv_2601_13794.firstSymbolicPower_colon_witness_mvPolynomial`: concrete non-vacuity
  and strict-implication witnesses on $\mathbb{Z}$ and $\mathbb{Q}[X, Y]$.

## Source correspondence

Cites `ManuscriptNasernejadToledo.tex`, Section 1 (lines 115–136)
and Section 3 ("Strongly Persistent filtrations", lines 384–735):

* Definition 3.1 & classical power/symbolic specializations (lines 122–136, 391–398, 411–426):
  `IsStronglyPersistent`, `isStronglyPersistent_def`, `isStronglyPersistent_iff`,
  `isStronglyPersistent_iff_forall_pos`, `isStronglyPersistent_pow_iff`,
  `symbolicPower_colon_firstSymbolicPower_eq_colon_self`, `isStronglyPersistent_symbolicPower_iff`,
  `isStronglyPersistent_symbolicPower_iff_colon_self`.
* Definition 3.2 & classical persistence specialization (lines 116–122, 401–408): `IsPersistent`,
  `isPersistent_def`, `isPersistent_iff`, `isPersistent_iff_forall_pos`, `isPersistent_pow_iff`,
  `isPersistent_symbolicPower_iff`.
* Proposition 3.3 & power/symbolic difference formulas (lines 427–473):
  `forall_colon_eq_sub_iff_forall_colon_one_eq`, `isStronglyPersistent_iff_forall_colon_eq_sub`,
  `IsStronglyPersistent.colon_eq_sub`, `colon_pow_eq_sub_of_isStronglyPersistent`,
  `colon_symbolicPower_eq_sub_of_isStronglyPersistent`.
* Proposition 3.4 (, lines 482–484):
  `map_localization_eq_of_mem_isMinimalPrimaryDecomposition`,
  `map_atPrime_eq_of_mem_isMinimalPrimaryDecomposition`.
* Theorem 3.5 (, lines 486–567): `le_firstSymbolicPower_colon`,
  `firstSymbolicPower_colon_eq_of_fg`, `firstSymbolicPower_colon_eq`.
* Corollary 3.6 (, lines 575–580): `IsStronglyPersistent.symbolicFiltration`,
  `IsStronglyPersistent.symbolicPower_of_pow`.
* Lemma 3.7 (, lines 598–626): `mem_colon_maximalIdeal_sdiff_iff`,
  `mem_colon_maximalIdeal_atPrime_sdiff_iff`, `mem_colon_maximalIdeal_filtration_atPrime_sdiff_iff`.
* Remark 3.8 (lines 630–637):
  `exists_mem_colon_maximalIdeal_sdiff_iff_maximalIdeal_mem_associatedPrimes`,
  `exists_mem_colon_maximalIdeal_atPrime_sdiff_iff_maximalIdeal_mem`,
  `exists_mem_colon_maximalIdeal_atPrime_sdiff_iff_mem_associatedPrimes`.
* Proposition 3.9 (, lines 641–672):
  `associatedPrimes_subset_succ_of_exists_mul_notMem`.
* Theorem 3.10 (, lines 677–718): `colon_one_eq_iff_exists_mul_notMem`.
* Corollary 3.11 (, lines 725–732): `IsStronglyPersistent.isPersistent`,
  `IsStronglyPersistent.isPersistent_pow`, `IsStronglyPersistent.isPersistent_symbolicPower_of_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_13794

/-! ### Strong persistence, persistence, and power/symbolic-power specializations -/

section DefinitionsAndSpecializations

/-- An `ℕ`-indexed family of ideals `F : ℕ → Ideal R` over a commutative semiring `R` is strongly
persistent if `(F (i + 1)).colon (F 1 : Set R) = F i` holds for every `i : ℕ`. -/
def IsStronglyPersistent {R : Type*} [CommSemiring R] (F : ℕ → Ideal R) : Prop :=
  ∀ i : ℕ, (F (i + 1)).colon (F 1 : Set R) = F i

/-- Definitional expansion of `IsStronglyPersistent`. -/
theorem isStronglyPersistent_def {R : Type*} [CommSemiring R] (F : ℕ → Ideal R) :
    IsStronglyPersistent F = ∀ i : ℕ, (F (i + 1)).colon (F 1 : Set R) = F i :=
  (rfl)

/-- Unfolding equivalence for `IsStronglyPersistent`: `F` is strongly persistent if and only if
`(F (i + 1)).colon (F 1 : Set R) = F i` for every `i : ℕ`. -/
@[simp, grind =]
theorem isStronglyPersistent_iff {R : Type*} [CommSemiring R] {F : ℕ → Ideal R} :
    IsStronglyPersistent F ↔ ∀ i : ℕ, (F (i + 1)).colon (F 1 : Set R) = F i :=
  Iff.rfl

/-- Single-step colon equality `(F (i + 1)).colon (F 1 : Set R) = F i` extracted from
`IsStronglyPersistent F`. -/
theorem IsStronglyPersistent.colon_one_eq {R : Type*} [CommSemiring R] {F : ℕ → Ideal R}
    (hF : IsStronglyPersistent F) (i : ℕ) :
    (F (i + 1)).colon (F 1 : Set R) = F i :=
  hF i

/-- For a multiplicative filtration `F : ℕ → Ideal R`, strong persistence is equivalent to
`(F (i + 1)).colon (F 1 : Set R) = F i` for all positive indices `i ≥ 1`, since the `i = 0`
identity `(F 1 : F 1) = ⊤ = F 0` holds unconditionally. -/
theorem isStronglyPersistent_iff_forall_pos {R : Type*} [CommSemiring R] (F : ℕ → Ideal R)
    [hF : Ideal.IsMulFiltration F] :
    IsStronglyPersistent F ↔ ∀ i ≥ 1, (F (i + 1)).colon (F 1 : Set R) = F i := by
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · rw [zero_add, Ideal.colon_set_self, hF.zero_eq_top]
  · exact h i (Nat.one_le_iff_ne_zero.mpr hi)

/-- Specialization of `IsStronglyPersistent` to the ordinary-power filtration `i ↦ I ^ i` of an
ideal `I`: strong persistence holds if and only if `(I ^ (t + 1) : I) = I ^ t` for all `t ≥ 1`. -/
theorem isStronglyPersistent_pow_iff {R : Type*} [CommSemiring R] (I : Ideal R) :
    IsStronglyPersistent (fun i : ℕ ↦ I ^ i) ↔
      ∀ t ≥ 1, (I ^ (t + 1)).colon (I : Set R) = I ^ t := by
  rw [isStronglyPersistent_iff_forall_pos (fun i : ℕ ↦ I ^ i)]
  simp only [pow_one]

/-- For every ideal `I` of a commutative semiring `R` and every exponent `n : ℕ`, dividing the
symbolic power `symbolicPower I n` by `firstSymbolicPower I` gives the exact same colon ideal as
dividing `symbolicPower I n` by `I` itself: `(I^{(n)} : I^{(1)}) = (I^{(n)} : I)`. -/
theorem symbolicPower_colon_firstSymbolicPower_eq_colon_self {R : Type*} [CommSemiring R]
    (I : Ideal R) (n : ℕ) :
    (symbolicPower I n).colon (firstSymbolicPower I : Set R) =
      (symbolicPower I n).colon (I : Set R) := by
  refine le_antisymm (Ideal.colon_set_anti_right _ (le_firstSymbolicPower I)) ?_
  intro x hx
  refine Ideal.mem_colon_set_iff.mpr fun y hy ↦ mem_symbolicPower_iff.mpr fun p ↦ ?_
  obtain ⟨s, hs, hsy⟩ := mem_firstSymbolicPower_iff.mp hy p
  have hx_mem : x * (s * y) ∈ symbolicPower I n := Ideal.mem_colon_set_iff.mp hx (s * y) hsy
  obtain ⟨u, hu, hux⟩ := mem_symbolicPower_iff.mp hx_mem p
  refine ⟨u * s, p.2.isPrime.mul_notMem hu hs, ?_⟩
  have heq : (u * s) * (x * y) = u * (x * (s * y)) := by ring
  exact heq ▸ hux

/-- Specialization of `IsStronglyPersistent` to the minimal-prime symbolic power filtration
`symbolicPower I`: strong persistence holds if and only if
`(symbolicPower I (t + 1)).colon (firstSymbolicPower I : Set R) = symbolicPower I t` for all
`t ≥ 1`. -/
theorem isStronglyPersistent_symbolicPower_iff {R : Type*} [CommSemiring R] (I : Ideal R) :
    IsStronglyPersistent (symbolicPower I) ↔
      ∀ t ≥ 1,
        (symbolicPower I (t + 1)).colon (firstSymbolicPower I : Set R) = symbolicPower I t := by
  rw [isStronglyPersistent_iff_forall_pos (symbolicPower I),
    ← firstSymbolicPower_eq_symbolicPower_one]

/-- Equivalent characterization of symbolic strong persistence with divisor `I` in place of
`firstSymbolicPower I`: `symbolicPower I` is strongly persistent if and only if
`(symbolicPower I (t + 1)).colon (I : Set R) = symbolicPower I t` for all `t ≥ 1`. -/
theorem isStronglyPersistent_symbolicPower_iff_colon_self {R : Type*} [CommSemiring R]
    (I : Ideal R) :
    IsStronglyPersistent (symbolicPower I) ↔
      ∀ t ≥ 1, (symbolicPower I (t + 1)).colon (I : Set R) = symbolicPower I t := by
  rw [isStronglyPersistent_symbolicPower_iff]
  exact forall₂_congr fun t _ ↦ by
    rw [symbolicPower_colon_firstSymbolicPower_eq_colon_self]

/-- An `ℕ`-indexed family of ideals `F : ℕ → Ideal R` over a commutative ring `R` is persistent if
`associatedPrimes R (R ⧸ F i) ⊆ associatedPrimes R (R ⧸ F (i + 1))` holds for every `i : ℕ`. -/
def IsPersistent {R : Type*} [CommRing R] (F : ℕ → Ideal R) : Prop :=
  ∀ i : ℕ, associatedPrimes R (R ⧸ F i) ⊆ associatedPrimes R (R ⧸ F (i + 1))

/-- Definitional expansion of `IsPersistent`. -/
theorem isPersistent_def {R : Type*} [CommRing R] (F : ℕ → Ideal R) :
    IsPersistent F = ∀ i : ℕ, associatedPrimes R (R ⧸ F i) ⊆ associatedPrimes R (R ⧸ F (i + 1)) :=
  (rfl)

/-- Unfolding equivalence for `IsPersistent`: `F` is persistent if and only if
`associatedPrimes R (R ⧸ F i) ⊆ associatedPrimes R (R ⧸ F (i + 1))` for every `i : ℕ`. -/
@[simp, grind =]
theorem isPersistent_iff {R : Type*} [CommRing R] {F : ℕ → Ideal R} :
    IsPersistent F ↔
      ∀ i : ℕ, associatedPrimes R (R ⧸ F i) ⊆ associatedPrimes R (R ⧸ F (i + 1)) :=
  Iff.rfl

/-- Monotonicity of `i ↦ associatedPrimes R (R ⧸ F i)` for a persistent family of ideals `F`. -/
theorem IsPersistent.monotone_associatedPrimes {R : Type*} [CommRing R] {F : ℕ → Ideal R}
    (hF : IsPersistent F) :
    Monotone (fun i : ℕ ↦ associatedPrimes R (R ⧸ F i)) :=
  monotone_nat_of_le_succ hF

/-- For a multiplicative filtration `F : ℕ → Ideal R`, persistence is equivalent to
`associatedPrimes R (R ⧸ F i) ⊆ associatedPrimes R (R ⧸ F (i + 1))` for all positive indices
`i ≥ 1`, since `F 0 = ⊤` makes `R ⧸ F 0` subsingleton with empty associated primes. -/
theorem isPersistent_iff_forall_pos {R : Type*} [CommRing R] (F : ℕ → Ideal R)
    [hF : Ideal.IsMulFiltration F] :
    IsPersistent F ↔
      ∀ i ≥ 1, associatedPrimes R (R ⧸ F i) ⊆ associatedPrimes R (R ⧸ F (i + 1)) := by
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · have hsub : Subsingleton (R ⧸ F 0) := Ideal.Quotient.subsingleton_iff.mpr hF.zero_eq_top
    rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.empty_subset _
  · exact h i (Nat.one_le_iff_ne_zero.mpr hi)

/-- Specialization of `IsPersistent` to the ordinary-power filtration `i ↦ I ^ i` of an ideal `I`:
persistence holds if and only if
`associatedPrimes R (R ⧸ I ^ t) ⊆ associatedPrimes R (R ⧸ I ^ (t + 1))` for all `t ≥ 1`. -/
theorem isPersistent_pow_iff {R : Type*} [CommRing R] (I : Ideal R) :
    IsPersistent (fun i : ℕ ↦ I ^ i) ↔
      ∀ t ≥ 1, associatedPrimes R (R ⧸ I ^ t) ⊆ associatedPrimes R (R ⧸ I ^ (t + 1)) :=
  isPersistent_iff_forall_pos (fun i : ℕ ↦ I ^ i)

/-- Specialization of `IsPersistent` to the symbolic-power filtration `symbolicPower I`:
persistence holds if and only if
`associatedPrimes R (R ⧸ symbolicPower I t) ⊆ associatedPrimes R (R ⧸ symbolicPower I (t + 1))`
for all `t ≥ 1`. -/
theorem isPersistent_symbolicPower_iff {R : Type*} [CommRing R] (I : Ideal R) :
    IsPersistent (symbolicPower I) ↔
      ∀ t ≥ 1,
        associatedPrimes R (R ⧸ symbolicPower I t) ⊆
          associatedPrimes R (R ⧸ symbolicPower I (t + 1)) :=
  isPersistent_iff_forall_pos (symbolicPower I)

end DefinitionsAndSpecializations

/-! ### Iterated colon-difference characterization of strong persistence -/

section ColonDifferenceCharacterization

/-- For any multiplicative filtration `F : ℕ → Ideal R`, the difference identity
`(F i).colon (F j : Set R) = F (i - j)` holds for all `1 ≤ j ≤ i` if and only if the single-step
colon identity `(F (k + 1)).colon (F 1 : Set R) = F k` holds for all `k ≥ 1`. -/
theorem forall_colon_eq_sub_iff_forall_colon_one_eq {R : Type*} [CommSemiring R]
    (F : ℕ → Ideal R) [hF : Ideal.IsMulFiltration F] :
    (∀ ⦃i j : ℕ⦄, 1 ≤ j → j ≤ i → (F i).colon (F j : Set R) = F (i - j)) ↔
      ∀ k ≥ 1, (F (k + 1)).colon (F 1 : Set R) = F k := by
  refine ⟨fun h k _ ↦ ?_, fun h i j hj1 hji ↦ ?_⟩
  · simpa only [Nat.add_sub_cancel] using h le_rfl (Nat.le_add_left 1 k)
  · have hstep : IsStronglyPersistent F := (isStronglyPersistent_iff_forall_pos F).mpr h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj1
    induction m generalizing i with
    | zero =>
      rw [Nat.add_zero] at hji ⊢
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
      rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
      exact hstep k
    | succ m ih =>
      have hi_ge_one : 1 ≤ i := le_trans (by omega) hji
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi_ge_one
      rw [Nat.add_comm 1 k] at hji ⊢
      have hsub_le : F (k + 1 - (1 + (m + 1))) ≤ (F (k + 1)).colon (F (1 + (m + 1)) : Set R) := by
        rw [Ideal.le_colon_set_iff]
        exact (hF.mul_le _ _).trans_eq (congrArg F (Nat.sub_add_cancel hji))
      refine le_antisymm (fun x hx ↦ ?_) hsub_le
      have hmul : F (1 + m) * F 1 ≤ F (1 + (m + 1)) :=
        (hF.mul_le (1 + m) 1).trans_eq (congrArg F (by omega))
      have hx' : x ∈ (F k).colon (F (1 + m) : Set R) := by
        refine Ideal.mem_colon_set_iff.mpr fun a ha ↦ ?_
        have hxa : x * a ∈ (F (k + 1)).colon (F 1 : Set R) := by
          refine Ideal.mem_colon_set_iff.mpr fun b hb ↦ ?_
          have hab : a * b ∈ F (1 + (m + 1)) := hmul (Ideal.mul_mem_mul ha hb)
          rw [mul_assoc]
          exact Ideal.mem_colon_set_iff.mp hx (a * b) hab
        rwa [hstep k] at hxa
      have hk_ge : 1 + m ≤ k := by omega
      rw [ih k (Nat.le_add_right 1 m) hk_ge] at hx'
      exact (congrArg F (by omega : k - (1 + m) = k + 1 - (1 + (m + 1)))) ▸ hx'

/-- Full index characterization of strong persistence for a multiplicative filtration
`F : ℕ → Ideal R`: `IsStronglyPersistent F` holds if and only if
`(F i).colon (F j : Set R) = F (i - j)` for all `j ≤ i` (including `j = 0` and `i = j`). -/
theorem isStronglyPersistent_iff_forall_colon_eq_sub {R : Type*} [CommSemiring R]
    (F : ℕ → Ideal R) [hF : Ideal.IsMulFiltration F] :
    IsStronglyPersistent F ↔
      ∀ ⦃i j : ℕ⦄, j ≤ i → (F i).colon (F j : Set R) = F (i - j) := by
  rw [isStronglyPersistent_iff_forall_pos, ← forall_colon_eq_sub_iff_forall_colon_one_eq]
  refine ⟨fun h i j hji ↦ ?_, fun h i j _ hji ↦ h hji⟩
  rcases eq_or_ne j 0 with rfl | hj
  · rw [Nat.sub_zero, hF.zero_eq_top, Ideal.colon_set_top]
  · exact h (Nat.one_le_iff_ne_zero.mpr hj) hji

/-- If `F` is a strongly persistent multiplicative filtration, then
`(F i).colon (F j : Set R) = F (i - j)` for all `j ≤ i`. -/
theorem IsStronglyPersistent.colon_eq_sub {R : Type*} [CommSemiring R] {F : ℕ → Ideal R}
    [Ideal.IsMulFiltration F] (hF : IsStronglyPersistent F) {i j : ℕ} (hji : j ≤ i) :
    (F i).colon (F j : Set R) = F (i - j) :=
  (isStronglyPersistent_iff_forall_colon_eq_sub F).mp hF hji

/-- If the ordinary-power filtration `i ↦ I ^ i` of an ideal `I` is strongly persistent, then
`(I ^ i).colon ((I ^ j : Ideal R) : Set R) = I ^ (i - j)` for all `j ≤ i`. -/
theorem colon_pow_eq_sub_of_isStronglyPersistent {R : Type*} [CommSemiring R] {I : Ideal R}
    (hI : IsStronglyPersistent (fun i : ℕ ↦ I ^ i)) {i j : ℕ} (hji : j ≤ i) :
    (I ^ i).colon ((I ^ j : Ideal R) : Set R) = I ^ (i - j) :=
  hI.colon_eq_sub hji

/-- If the symbolic-power filtration `symbolicPower I` of an ideal `I` is strongly persistent, then
`(symbolicPower I i).colon (symbolicPower I j : Set R) = symbolicPower I (i - j)` for all
`j ≤ i`. -/
theorem colon_symbolicPower_eq_sub_of_isStronglyPersistent {R : Type*} [CommSemiring R]
    {I : Ideal R} (hI : IsStronglyPersistent (symbolicPower I)) {i j : ℕ} (hji : j ≤ i) :
    (symbolicPower I i).colon (symbolicPower I j : Set R) = symbolicPower I (i - j) :=
  hI.colon_eq_sub hji

end ColonDifferenceCharacterization

/-! ### Localization of minimal primary decompositions and colon of first symbolic powers -/

section FirstSymbolicPowerColon

/-- For any minimal primary decomposition `t` of an ideal `I` over a commutative semiring `R`, any
minimal prime `p ∈ I.minimalPrimes`, any component `Q ∈ t` with `Q.radical = p`, and any
localization `S` of `R` at `p`, extending `I` and `Q` to `S` gives the same localized ideal
`I.map (algebraMap R S) = Q.map (algebraMap R S)`. -/
theorem map_localization_eq_of_mem_isMinimalPrimaryDecomposition {R : Type*} [CommSemiring R]
    (S : Type*) [CommSemiring S] [Algebra R S] {I Q p : Ideal R} [p.IsPrime]
    [IsLocalization.AtPrime S p] {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) (hp : p ∈ I.minimalPrimes) (hQt : Q ∈ t)
    (hQrad : Q.radical = p) :
    I.map (algebraMap R S) = Q.map (algebraMap R S) := by
  have hcomap := Ideal.eq_comap_map_atPrime_of_mem_minimalPrimes S ht hp hQt hQrad
  have hmap := congrArg (Ideal.map (algebraMap R S)) hcomap
  simpa only [IsLocalization.map_under p.primeCompl] using hmap.symm

/-- Specialization of `map_localization_eq_of_mem_isMinimalPrimaryDecomposition` to
`Localization.AtPrime p`: if `Q ∈ t` is the isolated primary component of `I` over
`p ∈ I.minimalPrimes`, then `I R_p = Q R_p`. -/
theorem map_atPrime_eq_of_mem_isMinimalPrimaryDecomposition {R : Type*} [CommSemiring R]
    {I Q p : Ideal R} [p.IsPrime] {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) (hp : p ∈ I.minimalPrimes) (hQt : Q ∈ t)
    (hQrad : Q.radical = p) :
    I.map (algebraMap R (Localization.AtPrime p)) =
      Q.map (algebraMap R (Localization.AtPrime p)) :=
  map_localization_eq_of_mem_isMinimalPrimaryDecomposition (Localization.AtPrime p) ht hp hQt hQrad

/-- Unconditional inclusion `firstSymbolicPower L ≤ (firstSymbolicPower I).colon
(firstSymbolicPower J : Set R)` over any commutative semiring `R` whenever
`I.minimalPrimes = J.minimalPrimes`, `J.minimalPrimes = L.minimalPrimes`, and
`I.colon (J : Set R) = L`. -/
theorem le_firstSymbolicPower_colon {R : Type*} [CommSemiring R] {I J L : Ideal R}
    (hIJ : I.minimalPrimes = J.minimalPrimes) (hJL : J.minimalPrimes = L.minimalPrimes)
    (hcol : I.colon (J : Set R) = L) :
    firstSymbolicPower L ≤ (firstSymbolicPower I).colon (firstSymbolicPower J : Set R) := by
  intro z hz
  refine Ideal.mem_colon_set_iff.mpr fun y hy ↦ mem_firstSymbolicPower_iff.mpr fun p ↦ ?_
  have hpJ : p.1 ∈ J.minimalPrimes := hIJ ▸ p.2
  have hpL : p.1 ∈ L.minimalPrimes := hJL ▸ hpJ
  obtain ⟨s, hs, hsz⟩ := mem_firstSymbolicPower_iff.mp hz ⟨p.1, hpL⟩
  obtain ⟨t, ht, hty⟩ := mem_firstSymbolicPower_iff.mp hy ⟨p.1, hpJ⟩
  have hsz_col : s * z ∈ I.colon (J : Set R) := hcol.symm ▸ hsz
  refine ⟨s * t, p.2.isPrime.mul_notMem hs ht, ?_⟩
  rw [mul_mul_mul_comm]
  exact Ideal.mem_colon_set_iff.mp hsz_col (t * y) hty

/-- Over any commutative semiring `R`, if `J` is finitely generated, `I, J, L` share the same set
of minimal prime ideals, and `I.colon (J : Set R) = L`, then
`(firstSymbolicPower I).colon (firstSymbolicPower J : Set R) = firstSymbolicPower L`. -/
theorem firstSymbolicPower_colon_eq_of_fg {R : Type*} [CommSemiring R] {I J L : Ideal R}
    (hJ : J.FG) (hIJ : I.minimalPrimes = J.minimalPrimes)
    (hJL : J.minimalPrimes = L.minimalPrimes) (hcol : I.colon (J : Set R) = L) :
    (firstSymbolicPower I).colon (firstSymbolicPower J : Set R) = firstSymbolicPower L := by
  refine le_antisymm (fun x hx ↦ mem_firstSymbolicPower_iff.mpr fun p ↦ ?_)
    (le_firstSymbolicPower_colon hIJ hJL hcol)
  classical
  obtain ⟨G, hG⟩ := hJ
  have hpI : p.1 ∈ I.minimalPrimes := hIJ.symm ▸ hJL.symm ▸ p.2
  have hgen (g : G) : ∃ s ∉ p.1, s * (x * g.1) ∈ I := by
    have hgJ : g.1 ∈ firstSymbolicPower J :=
      le_firstSymbolicPower J (hG ▸ Ideal.subset_span g.2)
    exact mem_firstSymbolicPower_iff.mp (Ideal.mem_colon_set_iff.mp hx g.1 hgJ) ⟨p.1, hpI⟩
  choose s hsP hsg using hgen
  let u : R := ∏ g ∈ G.attach, s g
  have : p.1.IsPrime := p.2.isPrime
  have huP : u ∉ p.1 := p.1.primeCompl.prod_mem fun g _ ↦ hsP g
  refine ⟨u, huP, ?_⟩
  rw [← hcol, ← hG, Ideal.colon_span, Submodule.mem_colon]
  intro b hb
  let g : G := ⟨b, hb⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s (Finset.mem_attach G g)
  have heq : (u * x) • b = c * (s g * (x * g.1)) := by
    change ((∏ i ∈ G.attach, s i) * x) * g.1 = c * (s g * (x * g.1))
    rw [hc]
    ring
  rw [heq]
  exact I.mul_mem_left c (hsg g)

/-- Over a Noetherian commutative ring `R`, if ideals `I, J, L` have the same minimal primes
(`I.minimalPrimes = J.minimalPrimes` and `J.minimalPrimes = L.minimalPrimes`) and satisfy
`I.colon (J : Set R) = L`, then their first symbolic powers satisfy
`(firstSymbolicPower I).colon (firstSymbolicPower J : Set R) = firstSymbolicPower L`. -/
theorem firstSymbolicPower_colon_eq {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I J L : Ideal R} (hIJ : I.minimalPrimes = J.minimalPrimes)
    (hJL : J.minimalPrimes = L.minimalPrimes) (hcol : I.colon (J : Set R) = L) :
    (firstSymbolicPower I).colon (firstSymbolicPower J : Set R) = firstSymbolicPower L :=
  firstSymbolicPower_colon_eq_of_fg (IsNoetherian.noetherian J) hIJ hJL hcol

/-- If a multiplicative filtration `F : ℕ → Ideal R` over a Noetherian commutative ring `R` is
strongly persistent, then its associated symbolic filtration `symbolicFiltration F` is also
strongly persistent. -/
theorem IsStronglyPersistent.symbolicFiltration {R : Type*} [CommRing R] [IsNoetherianRing R]
    {F : ℕ → Ideal R} [Ideal.IsMulFiltration F] (hF : IsStronglyPersistent F) :
    IsStronglyPersistent (Papers.arxiv_2601_13794.symbolicFiltration F) := by
  refine (isStronglyPersistent_iff_forall_pos _).mpr fun i hi ↦ ?_
  rw [symbolicFiltration_eq_firstSymbolicPower F (i + 1),
    symbolicFiltration_eq_firstSymbolicPower F 1, symbolicFiltration_eq_firstSymbolicPower F i]
  exact firstSymbolicPower_colon_eq (minimalPrimes_eq_one F (by omega))
    (minimalPrimes_eq_one F hi).symm (hF i)

/-- If the ordinary-power filtration `i ↦ I ^ i` of an ideal `I` in a Noetherian commutative ring
`R` is strongly persistent, then the minimal-prime symbolic power filtration `symbolicPower I` is
strongly persistent. -/
theorem IsStronglyPersistent.symbolicPower_of_pow {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : IsStronglyPersistent (fun i : ℕ ↦ I ^ i)) :
    IsStronglyPersistent (symbolicPower I) :=
  symbolicFiltration_pow I ▸ hI.symbolicFiltration

end FirstSymbolicPowerColon

/-! ### Local maximal-ideal colon criterion and associated-prime persistence -/

section LocalCriterionAndPersistence

/-- In any commutative local ring `(S, m)`, an element `f : S` belongs to the set difference
`(J.colon (maximalIdeal S : Set S)) \ J` if and only if its principal colon ideal `J.colon {f}`
equals `maximalIdeal S`. -/
theorem mem_colon_maximalIdeal_sdiff_iff {S : Type*} [CommRing S] [IsLocalRing S] (J : Ideal S)
    (f : S) :
    f ∈ (J.colon (IsLocalRing.maximalIdeal S : Set S) : Set S) \ (J : Set S) ↔
      J.colon {f} = IsLocalRing.maximalIdeal S := by
  refine ⟨fun ⟨hfcol, hfJ⟩ ↦ le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_),
    fun h ↦ ⟨?_, fun hfJ ↦ ?_⟩⟩
  · by_contra hx_not_max
    have hunit : IsUnit x := IsLocalRing.notMem_maximalIdeal.mp hx_not_max
    obtain ⟨u, rfl⟩ := hunit
    have hxf : (u : S) * f ∈ J := by
      simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using hx
    have hf_mem : f ∈ J := by
      simpa only [Units.inv_mul_cancel_left] using J.mul_mem_left (↑u⁻¹ : S) hxf
    exact hfJ hf_mem
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact Ideal.mem_colon_set_iff.mp hfcol x hx
  · refine Ideal.mem_colon_set_iff.mpr fun x hx ↦ ?_
    have hx' : x ∈ J.colon {f} := h.symm ▸ hx
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx'
    rwa [mul_comm]
  · have htop : J.colon {f} = ⊤ := by
      rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
      exact hfJ
    exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top (h.symm.trans htop)

/-- Localization-at-prime specialization of `mem_colon_maximalIdeal_sdiff_iff`: for any ideal `I`
and prime ideal `p` of a commutative ring `R` and any `f : Localization.AtPrime p`,
`f ∈ ((I_p : m_p) \ I_p)` if and only if `(I_p : f) = m_p`. -/
theorem mem_colon_maximalIdeal_atPrime_sdiff_iff {R : Type*} [CommRing R] (I p : Ideal R)
    [p.IsPrime] (f : Localization.AtPrime p) :
    f ∈
      (((I.map (algebraMap R (Localization.AtPrime p))).colon
        (IsLocalRing.maximalIdeal (Localization.AtPrime p) :
          Set (Localization.AtPrime p)) : Ideal (Localization.AtPrime p)) :
        Set (Localization.AtPrime p)) \
      (I.map (algebraMap R (Localization.AtPrime p)) : Set (Localization.AtPrime p)) ↔
    (I.map (algebraMap R (Localization.AtPrime p))).colon {f} =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
  mem_colon_maximalIdeal_sdiff_iff (I.map (algebraMap R (Localization.AtPrime p))) f

/-- Filtration-level specialization of `mem_colon_maximalIdeal_atPrime_sdiff_iff` for `F k` at any
prime ideal `p` of `R` and degree `k : ℕ`. -/
theorem mem_colon_maximalIdeal_filtration_atPrime_sdiff_iff {R : Type*} [CommRing R]
    (F : ℕ → Ideal R) (k : ℕ) (p : Ideal R) [p.IsPrime] (f : Localization.AtPrime p) :
    f ∈
      ((((F k).map (algebraMap R (Localization.AtPrime p))).colon
        (IsLocalRing.maximalIdeal (Localization.AtPrime p) :
          Set (Localization.AtPrime p)) : Ideal (Localization.AtPrime p)) :
        Set (Localization.AtPrime p)) \
      ((F k).map (algebraMap R (Localization.AtPrime p)) : Set (Localization.AtPrime p)) ↔
    ((F k).map (algebraMap R (Localization.AtPrime p))).colon {f} =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
  mem_colon_maximalIdeal_atPrime_sdiff_iff (F k) p f

/-- Over a Noetherian local ring `(S, m)`, there exists an element
`f ∈ (J.colon (maximalIdeal S : Set S)) \ J` if and only if `maximalIdeal S` is an associated prime
of `S ⧸ J`. -/
theorem exists_mem_colon_maximalIdeal_sdiff_iff_maximalIdeal_mem_associatedPrimes
    {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (J : Ideal S) :
    (∃ f : S,
      f ∈ (J.colon (IsLocalRing.maximalIdeal S : Set S) : Set S) \ (J : Set S)) ↔
      IsLocalRing.maximalIdeal S ∈ associatedPrimes S (S ⧸ J) := by
  simp_rw [mem_colon_maximalIdeal_sdiff_iff, ← Ideal.ideal_associatedPrimes_eq_quotient]
  change (∃ f : S, J.colon {f} = IsLocalRing.maximalIdeal S) ↔
    J.IsAssociatedPrime (IsLocalRing.maximalIdeal S)
  rw [Submodule.isAssociatedPrime_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨(IsLocalRing.maximalIdeal.isMaximal S).isPrime, f, hf.symm⟩,
    fun ⟨_, f, hf⟩ ↦ ⟨f, hf.symm⟩⟩

/-- Over a Noetherian commutative ring `R`, for any ideal `I` and prime ideal `p`, there exists
`f ∈ ((I_p : m_p) \ I_p)` if and only if `m_p ∈ associatedPrimes R_p (R_p ⧸ I_p)`. -/
theorem exists_mem_colon_maximalIdeal_atPrime_sdiff_iff_maximalIdeal_mem {R : Type*} [CommRing R]
    [IsNoetherianRing R] (I p : Ideal R) [p.IsPrime] :
    (∃ f : Localization.AtPrime p,
      f ∈
        (((I.map (algebraMap R (Localization.AtPrime p))).colon
          (IsLocalRing.maximalIdeal (Localization.AtPrime p) :
            Set (Localization.AtPrime p)) : Ideal (Localization.AtPrime p)) :
          Set (Localization.AtPrime p)) \
        (I.map (algebraMap R (Localization.AtPrime p)) : Set (Localization.AtPrime p))) ↔
      IsLocalRing.maximalIdeal (Localization.AtPrime p) ∈
        associatedPrimes (Localization.AtPrime p)
          (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p))) :=
  exists_mem_colon_maximalIdeal_sdiff_iff_maximalIdeal_mem_associatedPrimes
    (I.map (algebraMap R (Localization.AtPrime p)))

/-- Over a Noetherian commutative ring `R`, for any ideal `I` and prime ideal `p`, there exists
`f : Localization.AtPrime p` in `((I_p : m_p) \ I_p)` if and only if
`p ∈ associatedPrimes R (R ⧸ I)`. -/
theorem exists_mem_colon_maximalIdeal_atPrime_sdiff_iff_mem_associatedPrimes {R : Type*}
    [CommRing R] [IsNoetherianRing R] (I p : Ideal R) [p.IsPrime] :
    (∃ f : Localization.AtPrime p,
      f ∈
        (((I.map (algebraMap R (Localization.AtPrime p))).colon
          (IsLocalRing.maximalIdeal (Localization.AtPrime p) :
            Set (Localization.AtPrime p)) : Ideal (Localization.AtPrime p)) :
          Set (Localization.AtPrime p)) \
        (I.map (algebraMap R (Localization.AtPrime p)) : Set (Localization.AtPrime p))) ↔
      p ∈ associatedPrimes R (R ⧸ I) := by
  simp_rw [mem_colon_maximalIdeal_atPrime_sdiff_iff, ← Ideal.ideal_associatedPrimes_eq_quotient]
  change (∃ f : Localization.AtPrime p,
      (I.map (algebraMap R (Localization.AtPrime p))).colon {f} =
        IsLocalRing.maximalIdeal (Localization.AtPrime p)) ↔
    I.IsAssociatedPrime p
  rw [Submodule.isAssociatedPrime_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨‹p.IsPrime›, ?_⟩, fun ⟨_, x, hx⟩ ↦ ?_⟩
  · classical
    obtain ⟨y, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl f
    have hcol_y :
        (I.map (algebraMap R (Localization.AtPrime p))).colon
          {algebraMap R (Localization.AtPrime p) y} =
          IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      rw [← hf]
      ext z
      rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, smul_eq_mul, smul_eq_mul]
      have hu : IsUnit (IsLocalization.mk' (Localization.AtPrime p) (1 : R) s) :=
        (IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime p) p 1 s).mpr
          p.primeCompl.one_mem
      have hmk : IsLocalization.mk' (Localization.AtPrime p) y s =
          IsLocalization.mk' (Localization.AtPrime p) (1 : R) s *
            algebraMap R (Localization.AtPrime p) y := by
        rw [mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one]
      have hcomm :
          z * IsLocalization.mk' (Localization.AtPrime p) y s =
            IsLocalization.mk' (Localization.AtPrime p) (1 : R) s *
              (z * algebraMap R (Localization.AtPrime p) y) := by
        rw [hmk]
        ring
      rw [hcomm]
      exact (Ideal.unit_mul_mem_iff_mem _ hu).symm
    obtain ⟨G, hG⟩ := IsNoetherian.noetherian p
    have hgen (g : G) : ∃ u : p.primeCompl, u.1 * (g.1 * y) ∈ I := by
      have hg_max : algebraMap R (Localization.AtPrime p) g.1 ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p g.1).mpr
          (hG ▸ Ideal.subset_span g.2)
      have hmem : algebraMap R (Localization.AtPrime p) (g.1 * y) ∈
          I.map (algebraMap R (Localization.AtPrime p)) := by
        rw [map_mul]
        exact Submodule.mem_colon_singleton.mp (hcol_y.symm ▸ hg_max)
      obtain ⟨u, huM, huI⟩ :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl
          (Localization.AtPrime p) I (g.1 * y)).mp hmem
      exact ⟨⟨u, huM⟩, huI⟩
    choose u huI using hgen
    let v : R := ∏ g ∈ G.attach, (u g).1
    have hv : v ∉ p := p.primeCompl.prod_mem fun g _ ↦ (u g).2
    refine ⟨v * y, le_antisymm ?_ ?_⟩
    · refine hG.symm.le.trans (Ideal.span_le.mpr fun b hb ↦ ?_)
      let g : G := ⟨b, hb⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i ↦ (u i).1) (Finset.mem_attach G g)
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
      have heq : b * (v * y) = c * ((u g).1 * (g.1 * y)) := by
        change g.1 * ((∏ i ∈ G.attach, (u i).1) * y) = c * ((u g).1 * (g.1 * y))
        rw [hc]
        ring
      rw [heq]
      exact I.mul_mem_left c (huI g)
    · intro r hr
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr
      have hmem_map : algebraMap R (Localization.AtPrime p) (r * v) *
          algebraMap R (Localization.AtPrime p) y ∈
          I.map (algebraMap R (Localization.AtPrime p)) := by
        rw [← map_mul, mul_assoc]
        exact Ideal.mem_map_of_mem _ hr
      have hmem_max : algebraMap R (Localization.AtPrime p) (r * v) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
        hcol_y ▸ Submodule.mem_colon_singleton.mpr hmem_map
      have hrv : r * v ∈ p :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p _).mp hmem_max
      exact (‹p.IsPrime›.mem_or_mem hrv).resolve_right hv
  · refine ⟨algebraMap R (Localization.AtPrime p) x, ?_⟩
    have hmap : p.map (algebraMap R (Localization.AtPrime p)) =
        (I.map (algebraMap R (Localization.AtPrime p))).colon
          {algebraMap R (Localization.AtPrime p) x} := by
      calc
        p.map (algebraMap R (Localization.AtPrime p))
          = (I.colon {x}).map (algebraMap R (Localization.AtPrime p)) :=
              congrArg (Ideal.map (algebraMap R (Localization.AtPrime p))) hx
        _ = (I.colon (Ideal.span {x})).map (algebraMap R (Localization.AtPrime p)) := by
              rw [Ideal.colon_span]
        _ = (I.map (algebraMap R (Localization.AtPrime p))).colon
              ((Ideal.span {x}).map (algebraMap R (Localization.AtPrime p)) :
                Set (Localization.AtPrime p)) :=
              (Ideal.map_algebraMap_colon_of_fg p.primeCompl (Localization.AtPrime p)
                (Submodule.fg_span_singleton x)).symm
        _ = (I.map (algebraMap R (Localization.AtPrime p))).colon
              {algebraMap R (Localization.AtPrime p) x} := by
              rw [Ideal.map_span, Set.image_singleton, Ideal.colon_span]
    exact hmap.symm.trans Localization.AtPrime.map_eq_maximalIdeal

/-- For a multiplicative filtration `F : ℕ → Ideal R` over a Noetherian commutative ring `R` and
any degree `k : ℕ`, if for every associated prime `p ∈ associatedPrimes R (R ⧸ F k)` and every
`f ∈ (((F k)_p : m_p) \ (F k)_p)` there exists `g ∈ (F 1)_p` such that `f * g ∉ (F (k + 1))_p`,
then `associatedPrimes R (R ⧸ F k) ⊆ associatedPrimes R (R ⧸ F (k + 1))`. -/
theorem associatedPrimes_subset_succ_of_exists_mul_notMem {R : Type*} [CommRing R]
    [IsNoetherianRing R] (F : ℕ → Ideal R) [hF : Ideal.IsMulFiltration F] (k : ℕ)
    (h : ∀ (p : Ideal R) [p.IsPrime], p ∈ associatedPrimes R (R ⧸ F k) →
      ∀ f : Localization.AtPrime p,
        f ∈
          ((((F k).map (algebraMap R (Localization.AtPrime p))).colon
            (IsLocalRing.maximalIdeal (Localization.AtPrime p) :
              Set (Localization.AtPrime p)) : Ideal (Localization.AtPrime p)) :
            Set (Localization.AtPrime p)) \
          ((F k).map (algebraMap R (Localization.AtPrime p)) : Set (Localization.AtPrime p)) →
        ∃ g ∈ (F 1).map (algebraMap R (Localization.AtPrime p)),
          f * g ∉ (F (k + 1)).map (algebraMap R (Localization.AtPrime p))) :
    associatedPrimes R (R ⧸ F k) ⊆ associatedPrimes R (R ⧸ F (k + 1)) := by
  intro p hp
  have hp_prime : p.IsPrime := hp.isPrime
  obtain ⟨f, hf⟩ :=
    (exists_mem_colon_maximalIdeal_atPrime_sdiff_iff_mem_associatedPrimes (F k) p).mpr hp
  obtain ⟨g, hg, hfg_not⟩ := h p hp f hf
  refine (exists_mem_colon_maximalIdeal_atPrime_sdiff_iff_mem_associatedPrimes
    (F (k + 1)) p).mp ⟨f * g, ?_, hfg_not⟩
  refine Ideal.mem_colon_set_iff.mpr fun x hx ↦ ?_
  have hxf : x * f ∈ (F k).map (algebraMap R (Localization.AtPrime p)) := by
    rw [mul_comm]
    exact Ideal.mem_colon_set_iff.mp hf.1 x hx
  have hmul_le :
      (F k).map (algebraMap R (Localization.AtPrime p)) *
        (F 1).map (algebraMap R (Localization.AtPrime p)) ≤
        (F (k + 1)).map (algebraMap R (Localization.AtPrime p)) := by
    rw [← Ideal.map_mul]
    exact Ideal.map_mono (hF.mul_le k 1)
  have heq : f * g * x = (x * f) * g := by ring
  rw [heq]
  exact hmul_le (Ideal.mul_mem_mul hxf hg)

private lemma radical_map_atPrime_eq_maximalIdeal_of_mem_minimalPrimes {R : Type*} [CommRing R]
    {A p : Ideal R} [p.IsPrime] (hp : p ∈ A.minimalPrimes) :
    (A.map (algebraMap R (Localization.AtPrime p))).radical =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  have hmap_ne_top : A.map (algebraMap R (Localization.AtPrime p)) ≠ ⊤ := by
    refine fun htop ↦ (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime p)).ne_top ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact top_unique (htop ▸ Ideal.map_mono hp.le)
  have hrad_ne_top : (A.map (algebraMap R (Localization.AtPrime p))).radical ≠ ⊤ :=
    fun htop ↦ hmap_ne_top (Ideal.radical_eq_top.mp htop)
  refine le_antisymm (IsLocalRing.le_maximalIdeal hrad_ne_top) ?_
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun q ⟨hAq, hq_prime⟩ ↦ ?_
  have hdisj : Disjoint (p.primeCompl : Set R) (q.under R) :=
    ((IsLocalization.isPrime_iff_isPrime_disjoint p.primeCompl
      (Localization.AtPrime p) q).mp hq_prime).2
  have hqunder_prime : (q.under R).IsPrime := hq_prime.comap (algebraMap R (Localization.AtPrime p))
  have hqunder_le_p : q.under R ≤ p := fun r hr ↦ by
    by_contra hrp
    exact Set.disjoint_left.mp hdisj hrp hr
  have hAqunder : A ≤ q.under R := Ideal.map_le_iff_le_comap.mp hAq
  have hqunder_eq : q.under R = p :=
    le_antisymm hqunder_le_p (hp.2 ⟨hqunder_prime, hAqunder⟩ hqunder_le_p)
  exact (Localization.AtPrime.eq_maximalIdeal_iff_under_eq.mp hqunder_eq).ge

/-- **Local non-annihilation criterion for single-step colon equality.** Over a Noetherian
commutative ring `R`, for any multiplicative filtration `F : ℕ → Ideal R` and any degree `k : ℕ`,
`(F (k + 1)).colon (F 1 : Set R) = F k` holds if and only if for every associated prime
`p ∈ associatedPrimes R (R ⧸ F k)` and every `f ∈ (((F k)_p : m_p) \ (F k)_p)`, there exists
`g ∈ (F 1)_p` such that `f * g ∉ (F (k + 1))_p`. -/
theorem colon_one_eq_iff_exists_mul_notMem {R : Type*} [CommRing R] [IsNoetherianRing R]
    (F : ℕ → Ideal R) [hF : Ideal.IsMulFiltration F] (k : ℕ) :
    (F (k + 1)).colon (F 1 : Set R) = F k ↔
      ∀ (p : Ideal R) [p.IsPrime], p ∈ associatedPrimes R (R ⧸ F k) →
        ∀ f : Localization.AtPrime p,
          f ∈
            ((((F k).map (algebraMap R (Localization.AtPrime p))).colon
              (IsLocalRing.maximalIdeal (Localization.AtPrime p) :
                Set (Localization.AtPrime p)) : Ideal (Localization.AtPrime p)) :
              Set (Localization.AtPrime p)) \
            ((F k).map (algebraMap R (Localization.AtPrime p)) : Set (Localization.AtPrime p)) →
          ∃ g ∈ (F 1).map (algebraMap R (Localization.AtPrime p)),
            f * g ∉ (F (k + 1)).map (algebraMap R (Localization.AtPrime p)) := by
  refine ⟨fun hcol p _ _ f hf ↦ ?_, fun hloc ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hf_mem : f ∈
        ((F (k + 1)).map (algebraMap R (Localization.AtPrime p))).colon
          ((F 1).map (algebraMap R (Localization.AtPrime p)) : Set (Localization.AtPrime p)) :=
      Ideal.mem_colon_set_iff.mpr hno
    rw [Ideal.map_algebraMap_colon_of_fg p.primeCompl (Localization.AtPrime p)
      (IsNoetherian.noetherian (F 1)), hcol] at hf_mem
    exact hf.2 hf_mem
  · have hle : F k ≤ (F (k + 1)).colon (F 1 : Set R) :=
      Ideal.le_colon_set_iff.mpr (hF.mul_le k 1)
    refine le_antisymm ?_ hle
    by_contra hnotle
    let J : Ideal R := (F (k + 1)).colon (F 1 : Set R)
    let A : Ideal R := (F k).colon (J : Set R)
    have hA_ne_top : A ≠ ⊤ := mt Submodule.colon_eq_top_iff_le.mp hnotle
    obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes hA_ne_top
    have hp_prime : p.IsPrime := hp.isPrime
    let Rₚ := Localization.AtPrime p
    let mₚ : Ideal Rₚ := IsLocalRing.maximalIdeal Rₚ
    have hrad : (A.map (algebraMap R Rₚ)).radical = mₚ :=
      radical_map_atPrime_eq_maximalIdeal_of_mem_minimalPrimes hp
    have hfg_rad : (A.map (algebraMap R Rₚ)).radical.FG :=
      hrad ▸ IsNoetherian.noetherian mₚ
    have hex_pow : ∃ n : ℕ, mₚ ^ n ≤ A.map (algebraMap R Rₚ) := by
      obtain ⟨n, hn⟩ := (A.map (algebraMap R Rₚ)).exists_radical_pow_le_of_fg hfg_rad
      exact ⟨n, hrad ▸ hn⟩
    classical
    have hn_spec : mₚ ^ Nat.find hex_pow ≤ A.map (algebraMap R Rₚ) := Nat.find_spec hex_pow
    have hn_ne_zero : Nat.find hex_pow ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Ideal.one_eq_top] at hn_spec
      have hAmap_top : A.map (algebraMap R Rₚ) = ⊤ := top_unique hn_spec
      have hm_top : mₚ = ⊤ := by
        rw [← hrad, hAmap_top, Ideal.radical_top]
      exact (IsLocalRing.maximalIdeal.isMaximal Rₚ).ne_top hm_top
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne_zero
    have hm_lt : m < Nat.find hex_pow := by omega
    have hm_not : ¬ mₚ ^ m ≤ A.map (algebraMap R Rₚ) := Nat.find_min hex_pow hm_lt
    obtain ⟨h, h_pow, h_notA⟩ := Set.not_subset.mp hm_not
    have hA_map : A.map (algebraMap R Rₚ) =
        ((F k).map (algebraMap R Rₚ)).colon (J.map (algebraMap R Rₚ) : Set Rₚ) :=
      (Ideal.map_algebraMap_colon_of_fg p.primeCompl Rₚ (IsNoetherian.noetherian J)).symm
    have h_not_col :
        h ∉ ((F k).map (algebraMap R Rₚ)).colon (J.map (algebraMap R Rₚ) : Set Rₚ) :=
      hA_map ▸ h_notA
    rw [Ideal.mem_colon_set_iff] at h_not_col
    push Not at h_not_col
    obtain ⟨z, hzJ, hzf_not⟩ := h_not_col
    let f : Rₚ := h * z
    have hf_J : f ∈ J.map (algebraMap R Rₚ) := (J.map (algebraMap R Rₚ)).mul_mem_left h hzJ
    have hf_sdiff :
        f ∈
          ((((F k).map (algebraMap R Rₚ)).colon (mₚ : Set Rₚ) : Ideal Rₚ) : Set Rₚ) \
            ((F k).map (algebraMap R Rₚ) : Set Rₚ) := by
      refine ⟨Ideal.mem_colon_set_iff.mpr fun x hx ↦ ?_, hzf_not⟩
      have hxh : x * h ∈ mₚ ^ Nat.find hex_pow := by
        rw [hm_eq, pow_succ']
        exact Ideal.mul_mem_mul hx h_pow
      have hxh_A : x * h ∈ A.map (algebraMap R Rₚ) := hn_spec hxh
      rw [hA_map] at hxh_A
      have heq : f * x = (x * h) * z := by
        change (h * z) * x = (x * h) * z
        ring
      rw [heq]
      exact Ideal.mem_colon_set_iff.mp hxh_A z hzJ
    have hp_ass : p ∈ associatedPrimes R (R ⧸ F k) :=
      (exists_mem_colon_maximalIdeal_atPrime_sdiff_iff_mem_associatedPrimes (F k) p).mp
        ⟨f, hf_sdiff⟩
    obtain ⟨g, hg, hfg_not⟩ := hloc p hp_ass f hf_sdiff
    have hJ_map : J.map (algebraMap R Rₚ) =
        ((F (k + 1)).map (algebraMap R Rₚ)).colon ((F 1).map (algebraMap R Rₚ) : Set Rₚ) :=
      (Ideal.map_algebraMap_colon_of_fg p.primeCompl Rₚ (IsNoetherian.noetherian (F 1))).symm
    rw [hJ_map] at hf_J
    exact hfg_not (Ideal.mem_colon_set_iff.mp hf_J g hg)

/-- Over a Noetherian commutative ring `R`, every strongly persistent multiplicative filtration
`F : ℕ → Ideal R` is persistent. -/
theorem IsStronglyPersistent.isPersistent {R : Type*} [CommRing R] [IsNoetherianRing R]
    {F : ℕ → Ideal R} [Ideal.IsMulFiltration F] (hF : IsStronglyPersistent F) :
    IsPersistent F :=
  fun k ↦ associatedPrimes_subset_succ_of_exists_mul_notMem F k
    ((colon_one_eq_iff_exists_mul_notMem F k).mp (hF k))

/-- Classical ordinary-power persistence corollary: over a Noetherian commutative ring `R`, if the
ordinary-power filtration `i ↦ I ^ i` of an ideal `I` is strongly persistent, then `i ↦ I ^ i` is
persistent. -/
theorem IsStronglyPersistent.isPersistent_pow {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : IsStronglyPersistent (fun i : ℕ ↦ I ^ i)) :
    IsPersistent (fun i : ℕ ↦ I ^ i) :=
  hI.isPersistent

/-- Symbolic-power persistence corollary: over a Noetherian commutative ring `R`, if the
ordinary-power filtration `i ↦ I ^ i` of an ideal `I` is strongly persistent, then the symbolic
power filtration `symbolicPower I` is persistent. -/
theorem IsStronglyPersistent.isPersistent_symbolicPower_of_pow {R : Type*} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} (hI : IsStronglyPersistent (fun i : ℕ ↦ I ^ i)) :
    IsPersistent (symbolicPower I) :=
  hI.symbolicPower_of_pow.isPersistent

end LocalCriterionAndPersistence

/-! ### Non-vacuity and strict-separation witnesses on `ℤ` and `ℚ[X, Y]` -/

section NonVacuityWitnesses

private lemma isMaximal_span_two_int : (Ideal.span {(2 : ℤ)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J x hle hx hJx ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
    omega
  · have hx_odd : ¬ (2 : ℤ) ∣ x := mt Ideal.mem_span_singleton.mpr hx
    have hcop : IsCoprime (2 : ℤ) x := ⟨-(x / 2), 1, by omega⟩
    obtain ⟨a, b, hab⟩ := hcop
    have ha2 : a * 2 ∈ J :=
      Ideal.mul_mem_left J a ((Ideal.span_singleton_le_iff_mem J).mp hle)
    have hbx : b * x ∈ J := Ideal.mul_mem_left J b hJx
    have h1 : a * 2 + b * x ∈ J := J.add_mem ha2 hbx
    rwa [hab] at h1

/-- Shifted `(2)`-adic filtration on `ℤ` (`F 0 = ⊤` and `F n = (2) ^ (n + 1)` for `n ≥ 1`), used
to witness that `IsPersistent` does not imply `IsStronglyPersistent`. -/
def shiftedTwoFiltrationInt : ℕ → Ideal ℤ :=
  fun n ↦ if n = 0 then ⊤ else (Ideal.span {(2 : ℤ)}) ^ (n + 1)

/-- Definitional expansion of `shiftedTwoFiltrationInt`. -/
theorem shiftedTwoFiltrationInt_def :
    shiftedTwoFiltrationInt = fun n ↦ if n = 0 then ⊤ else (Ideal.span {(2 : ℤ)}) ^ (n + 1) :=
  (rfl)

/-- At degree `0`, `shiftedTwoFiltrationInt 0 = ⊤`. -/
@[simp, grind =]
theorem shiftedTwoFiltrationInt_zero : shiftedTwoFiltrationInt 0 = ⊤ :=
  (rfl)

/-- At any positive degree `n + 1`, `shiftedTwoFiltrationInt (n + 1) = (2) ^ (n + 2)`. -/
@[simp, grind =]
theorem shiftedTwoFiltrationInt_succ (n : ℕ) :
    shiftedTwoFiltrationInt (n + 1) = (Ideal.span {(2 : ℤ)}) ^ (n + 2) :=
  (rfl)

/-- `shiftedTwoFiltrationInt` is a multiplicative filtration of ideals on `ℤ`. -/
instance instIsMulFiltrationShiftedTwoFiltrationInt :
    Ideal.IsMulFiltration shiftedTwoFiltrationInt :=
  Ideal.isMulFiltration_of_succ_le (rfl)
    (fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · exact le_top
      · simp only [shiftedTwoFiltrationInt, hn, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte]
        exact Ideal.pow_le_pow_right (by omega))
    (fun n m ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [shiftedTwoFiltrationInt]
      · rcases eq_or_ne m 0 with rfl | hm
        · simp [shiftedTwoFiltrationInt]
        · have hnm : n + m ≠ 0 := by omega
          simp only [shiftedTwoFiltrationInt, hn, hm, hnm, ↓reduceIte, ← pow_add]
          exact Ideal.pow_le_pow_right (by omega))

/-- Non-vacuity witness on `ℤ`: the `(2)`-adic filtration `i ↦ (2) ^ i` is both strongly persistent
and persistent, with nontrivial associated primes `{(2)}` at every positive degree `i ≥ 1`. -/
theorem isStronglyPersistent_pow_span_two_int :
    IsStronglyPersistent (fun i : ℕ ↦ (Ideal.span {(2 : ℤ)}) ^ i) ∧
      IsPersistent (fun i : ℕ ↦ (Ideal.span {(2 : ℤ)}) ^ i) ∧
      ∀ i ≥ 1,
        associatedPrimes ℤ (ℤ ⧸ (Ideal.span {(2 : ℤ)}) ^ i) = {Ideal.span {(2 : ℤ)}} := by
  have hsp : IsStronglyPersistent (fun i : ℕ ↦ (Ideal.span {(2 : ℤ)}) ^ i) := by
    refine (isStronglyPersistent_pow_iff (Ideal.span {(2 : ℤ)})).mpr fun t _ ↦ ?_
    refine le_antisymm (fun x hx ↦ ?_)
      (Ideal.le_colon_set_iff.mpr (pow_succ (Ideal.span {(2 : ℤ)}) t).symm.le)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hx2 : x * 2 ∈ (Ideal.span {(2 : ℤ)}) ^ (t + 1) :=
      Ideal.mem_colon_set_iff.mp hx 2 (Ideal.mem_span_singleton_self 2)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx2
    obtain ⟨c, hc⟩ := hx2
    refine ⟨c, ?_⟩
    have hpow : (2 : ℤ) ^ (t + 1) * c = (2 : ℤ) ^ t * c * 2 := by
      rw [pow_succ]
      ring
    exact mul_right_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (hc.trans hpow)
  refine ⟨hsp, hsp.isPersistent, fun i hi ↦ ?_⟩
  have hprim : ((Ideal.span {(2 : ℤ)}) ^ i).IsPPrimary (Ideal.span {(2 : ℤ)}) :=
    Ideal.isPPrimary_pow_of_isMaximal isMaximal_span_two_int (Nat.one_le_iff_ne_zero.mp hi)
  rw [associatedPrimes.eq_singleton_of_isPrimary hprim.isPrimary, hprim.radical_eq]

/-- Strictness of `IsStronglyPersistent.isPersistent` on `ℤ`: `shiftedTwoFiltrationInt` (`F 0 = ⊤`,
`F n = (2) ^ (n + 1)` for `n ≥ 1`) is persistent with `associatedPrimes ℤ (ℤ ⧸ F n) = {(2)}` for
all `n ≥ 1`, yet is **not** strongly persistent (`(F 2 : F 1) = (2) ≠ (4) = F 1`). -/
theorem isPersistent_not_isStronglyPersistent_shiftedTwoFiltrationInt :
    IsPersistent shiftedTwoFiltrationInt ∧
      ¬ IsStronglyPersistent shiftedTwoFiltrationInt := by
  have hass (n : ℕ) (hn : 1 ≤ n) :
      associatedPrimes ℤ (ℤ ⧸ shiftedTwoFiltrationInt n) = {Ideal.span {(2 : ℤ)}} := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    have hprim : ((Ideal.span {(2 : ℤ)}) ^ (m + 2)).IsPPrimary (Ideal.span {(2 : ℤ)}) :=
      Ideal.isPPrimary_pow_of_isMaximal isMaximal_span_two_int (by omega)
    rw [shiftedTwoFiltrationInt_succ, associatedPrimes.eq_singleton_of_isPrimary hprim.isPrimary,
      hprim.radical_eq]
  refine ⟨(isPersistent_iff_forall_pos shiftedTwoFiltrationInt).mpr fun n hn ↦ ?_, fun hsp ↦ ?_⟩
  · rw [hass n hn, hass (n + 1) (by omega)]
  · have h1 := hsp 1
    have hF1 : shiftedTwoFiltrationInt 1 = Ideal.span {(4 : ℤ)} := by
      change (Ideal.span {(2 : ℤ)}) ^ 2 = Ideal.span {(4 : ℤ)}
      rw [Ideal.span_singleton_pow]
      norm_num
    have hF2 : shiftedTwoFiltrationInt 2 = Ideal.span {(8 : ℤ)} := by
      change (Ideal.span {(2 : ℤ)}) ^ 3 = Ideal.span {(8 : ℤ)}
      rw [Ideal.span_singleton_pow]
      norm_num
    rw [hF2, hF1] at h1
    have h2_col : (2 : ℤ) ∈ (Ideal.span {(8 : ℤ)}).colon (Ideal.span {(4 : ℤ)} : Set ℤ) := by
      rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
      exact ⟨1, by norm_num⟩
    rw [h1, Ideal.mem_span_singleton] at h2_col
    obtain ⟨k, hk⟩ := h2_col
    omega

/-- Non-vacuity witness in `ℚ[X, Y]` for `firstSymbolicPower_colon_eq` where an embedded primary
component is genuinely present (`Ideal.embIdeal < firstSymbolicPower Ideal.embIdeal`): taking
`I = (X^2, X Y) * (X)` (`(X^3, X^2 Y)`), `J = (X)`, and `L = (X^2, X Y)` (`Ideal.embIdeal`),
`I, J, L` all share the unique minimal prime `(X)`, `(I : J) = L` with `L < L^{(1)} = (X)`, and
`(I^{(1)} : J^{(1)}) = L^{(1)} = (X)`. -/
theorem firstSymbolicPower_colon_witness_mvPolynomial :
    ∃ I J L : Ideal (MvPolynomial (Fin 2) ℚ),
      I.minimalPrimes = J.minimalPrimes ∧
      J.minimalPrimes = L.minimalPrimes ∧
      I.colon (J : Set (MvPolynomial (Fin 2) ℚ)) = L ∧
      L < firstSymbolicPower L ∧
      (firstSymbolicPower I).colon (firstSymbolicPower J : Set (MvPolynomial (Fin 2) ℚ)) =
        firstSymbolicPower L := by
  have hcol :
      (Ideal.embIdeal * Ideal.compIso).colon (Ideal.compIso : Set (MvPolynomial (Fin 2) ℚ)) =
        Ideal.embIdeal := by
    refine le_antisymm (fun f hf ↦ ?_) (Ideal.le_mul_colon_set Ideal.embIdeal Ideal.compIso)
    have hfx : f * MvPolynomial.X 0 ∈ Ideal.embIdeal * Ideal.compIso :=
      Ideal.mem_colon_set_iff.mp hf (MvPolynomial.X 0)
        (Ideal.compIso_def ▸ Ideal.mem_span_singleton_self _)
    have hLJ : Ideal.embIdeal * Ideal.compIso = Ideal.span
        {MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 0,
         MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 0} := by
      rw [Ideal.embIdeal_def, Ideal.compIso_def, Ideal.span_mul_span]
      congr 1
      ext p
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl | rfl, b, rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨_, Or.inl rfl, _, rfl, rfl⟩
        · exact ⟨_, Or.inr rfl, _, rfl, rfl⟩
    rw [hLJ, Ideal.mem_span_pair] at hfx
    obtain ⟨a, b, hab⟩ := hfx
    have hcancel : f = a * MvPolynomial.X 0 ^ 2 + b * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
      refine mul_right_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2)) ?_
      calc
        f * MvPolynomial.X 0
          = a * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 0) +
              b * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 0) := hab.symm
        _ = (a * MvPolynomial.X 0 ^ 2 + b * (MvPolynomial.X 0 * MvPolynomial.X 1)) *
              MvPolynomial.X 0 := by ring
    rw [hcancel]
    exact Ideal.embIdeal_def ▸ Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩
  have hJL_rad : Ideal.compIso.radical = Ideal.embIdeal.radical := by
    rw [← firstSymbolicPower_embIdeal_eq_compIso, radical_firstSymbolicPower]
  have hIJ_rad : (Ideal.embIdeal * Ideal.compIso).radical = Ideal.compIso.radical := by
    rw [Ideal.radical_mul, ← hJL_rad, inf_idem]
  have hIJ : (Ideal.embIdeal * Ideal.compIso).minimalPrimes = Ideal.compIso.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, ← Ideal.radical_minimalPrimes (I := Ideal.compIso), hIJ_rad]
  have hJL : Ideal.compIso.minimalPrimes = Ideal.embIdeal.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, ← Ideal.radical_minimalPrimes (I := Ideal.embIdeal), hJL_rad]
  exact ⟨Ideal.embIdeal * Ideal.compIso, Ideal.compIso, Ideal.embIdeal, hIJ, hJL, hcol,
    embIdeal_lt_firstSymbolicPower_lt_top.1, firstSymbolicPower_colon_eq hIJ hJL hcol⟩

end NonVacuityWitnesses

end Papers.arxiv_2601_13794

end
