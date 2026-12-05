module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Mallick, Mohit Pal, "A proof of a
   conjecture on permutation pentanomials", arXiv:2608.09754v1, https://arxiv.org/abs/2608.09754.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.NumberTheory.Multiplicity

import PaperLib.Data.Nat.PowGcd
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Preliminaries for Cubic-Extension Characteristic-2 Permutation Pentanomials

This module develops the arithmetic and finite-field preliminaries for permutation pentanomials
over $\mathbb{F}_{q^3}$ with $q = 2^m$:

1. **Coulter's exponential GCD lemma and 2-adic valuation corollaries**: expresses
   `Nat.gcd (2 ^ α + 1) (2 ^ β - 1)` in terms of `multiplicity 2 α` and `multiplicity 2 β`,
   together with its coprimality characterization, shift invariance `k ↦ k + c * m` for
   `v₂(m) ≤ v₂(k)`, and the factor-2 reduction `Nat.gcd (2 * k) (3 * m) = Nat.gcd k (3 * m)`.
2. **Relative trace and coset partition of cubic extensions $\mathbb{F}_{q^3} / \mathbb{F}_q$**:
   evaluates `Algebra.trace K L x = x + x ^ q + x ^ (q ^ 2)`, studies the 2-dimensional kernel
   `Papers.arxiv_2608_09754.traceKernel K L` and its affine cosets
   `Papers.arxiv_2608_09754.traceCoset K L u` of cardinality `q ^ 2`, proves pairwise disjointness
   and full union coverage, and extracts the canonical subfield
   `IntermediateField.frobeniusPow (ZMod 2) F m` of any field `F` of cardinality `(2 ^ m) ^ 3`.

## Main declarations

* `Papers.arxiv_2608_09754.gcd_two_pow_add_one_two_pow_sub_one`,
  `Papers.arxiv_2608_09754.coprime_two_pow_add_one_two_pow_sub_one_iff`:
  Coulter's GCD identity for `2 ^ α + 1` and `2 ^ β - 1` and its coprimality criterion.
* `Papers.arxiv_2608_09754.multiplicity_two_mul_three`,
  `Papers.arxiv_2608_09754.multiplicity_two_le_add_mul`,
  `Papers.arxiv_2608_09754.coprime_two_pow_add_mul_sub_one_of_coprime`,
  `Papers.arxiv_2608_09754.gcd_two_mul_three_mul_eq`: 2-adic valuation invariance helpers for
  `3 * m`, shifted exponents `k + c * m`, and `2 * k`.
* `Papers.arxiv_2608_09754.charP_two_of_natCard_eq_two_pow`,
  `Papers.arxiv_2608_09754.algebraMap_cubicTrace_eq`:
  characteristic-2 identification and explicit cubic relative trace expansion.
* `Papers.arxiv_2608_09754.traceKernel`, `Papers.arxiv_2608_09754.traceKernel_def`,
  `Papers.arxiv_2608_09754.mem_traceKernel`, `Papers.arxiv_2608_09754.finrank_traceKernel`,
  `Papers.arxiv_2608_09754.natCard_traceKernel`, `Papers.arxiv_2608_09754.pow_sq_mem_traceKernel`,
  `Papers.arxiv_2608_09754.eq_zero_of_mem_traceKernel_range`:
  relative trace kernel and its dimension, cardinality, quadratic Frobenius relation, and trivial
  intersection with the base field.
* `Papers.arxiv_2608_09754.traceCoset`, `Papers.arxiv_2608_09754.traceCoset_def`,
  `Papers.arxiv_2608_09754.traceCoset_zero`, `Papers.arxiv_2608_09754.mem_traceCoset_iff`,
  `Papers.arxiv_2608_09754.trace_algebraMap_cubic_charTwo`,
  `Papers.arxiv_2608_09754.trace_eq_of_mem_traceCoset`,
  `Papers.arxiv_2608_09754.mem_traceCoset_iff_trace_eq`,
  `Papers.arxiv_2608_09754.existsUnique_mem_traceKernel_of_mem_traceCoset`,
  `Papers.arxiv_2608_09754.natCard_traceCoset`, `Papers.arxiv_2608_09754.disjoint_traceCoset`,
  `Papers.arxiv_2608_09754.iUnion_traceCoset`: trace cosets, unique coset representations,
  uniform cardinality `q ^ 2`, disjointness, and partition of the cubic extension.
* `Papers.arxiv_2608_09754.finrank_zmod_two_of_natCard_eq_two_pow_cube`,
  `Papers.arxiv_2608_09754.natCard_frobeniusPow_two`,
  `Papers.arxiv_2608_09754.finrank_frobeniusPow_two`: extraction of the degree-`m` base subfield
  inside any field of size `(2 ^ m) ^ 3`.

## Source correspondence

* `PPent.tex` (Section 2):
  * Lemma 2.1 — `Papers.arxiv_2608_09754.gcd_two_pow_add_one_two_pow_sub_one`,
    `Papers.arxiv_2608_09754.coprime_two_pow_add_one_two_pow_sub_one_iff`,
    `Papers.arxiv_2608_09754.gcd_two_pow_two_sub_one_witness`,
    `Papers.arxiv_2608_09754.gcd_two_pow_four_sub_one_witness`
  * Section 2 — `Papers.arxiv_2608_09754.algebraMap_cubicTrace_eq`,
    `Papers.arxiv_2608_09754.traceKernel`, `Papers.arxiv_2608_09754.finrank_traceKernel`,
    `Papers.arxiv_2608_09754.natCard_traceKernel`, `Papers.arxiv_2608_09754.traceCoset`,
    `Papers.arxiv_2608_09754.trace_eq_of_mem_traceCoset`,
    `Papers.arxiv_2608_09754.natCard_traceCoset`, `Papers.arxiv_2608_09754.disjoint_traceCoset`,
    `Papers.arxiv_2608_09754.iUnion_traceCoset`
-/

@[expose] public section

namespace Papers.arxiv_2608_09754

section CoulterGcd

private lemma finiteMultiplicity_two {n : ℕ} (hn : 0 < n) : FiniteMultiplicity 2 n :=
  Nat.finiteMultiplicity_iff.mpr ⟨by decide, hn⟩

private lemma not_two_pow_succ_multiplicity_dvd {n : ℕ} (hn : 0 < n) :
    ¬ 2 ^ (multiplicity 2 n + 1) ∣ n :=
  (finiteMultiplicity_two hn).not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)

private lemma le_multiplicity_two_of_pow_dvd {n k : ℕ} (hn : 0 < n) (hdvd : 2 ^ k ∣ n) :
    k ≤ multiplicity 2 n :=
  (finiteMultiplicity_two hn).le_multiplicity_of_pow_dvd hdvd

private lemma multiplicity_two_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    multiplicity 2 (a * b) = multiplicity 2 a + multiplicity 2 b :=
  _root_.multiplicity_mul Nat.prime_two.prime (finiteMultiplicity_two (Nat.mul_pos ha hb))

private lemma multiplicity_two_eq_zero_of_odd {n : ℕ} (ho : Odd n) : multiplicity 2 n = 0 :=
  multiplicity_eq_zero_of_not_dvd ho.not_two_dvd_nat

private lemma one_le_multiplicity_two_of_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    1 ≤ multiplicity 2 n :=
  le_multiplicity_two_of_pow_dvd hn (by simpa [pow_one] using even_iff_two_dvd.mp he)

private lemma odd_of_coprime_of_even_two {a b : ℕ} (hcop : Nat.Coprime a b) (hb : Even b) :
    Odd a := by
  refine Nat.not_even_iff_odd.mp fun ha ↦ ?_
  have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)
  rw [hcop.gcd_eq_one] at h2
  omega

private lemma even_div_gcd_iff_multiplicity_lt {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    Even (β / Nat.gcd α β) ↔ multiplicity 2 α < multiplicity 2 β := by
  set g := Nat.gcd α β
  have hg : 0 < g := Nat.gcd_pos_of_pos_left β hα
  have hα_eq : α = g * (α / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left α β)).symm
  have hβ_eq : β = g * (β / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right α β)).symm
  have hα' : 0 < α / g := Nat.div_pos (Nat.le_of_dvd hα (Nat.gcd_dvd_left α β)) hg
  have hβ' : 0 < β / g := Nat.div_pos (Nat.le_of_dvd hβ (Nat.gcd_dvd_right α β)) hg
  have hcop : Nat.Coprime (α / g) (β / g) := Nat.coprime_div_gcd_div_gcd hg
  have hmα : multiplicity 2 α = multiplicity 2 g + multiplicity 2 (α / g) := by
    conv_lhs => rw [hα_eq]
    exact multiplicity_two_mul hg hα'
  have hmβ : multiplicity 2 β = multiplicity 2 g + multiplicity 2 (β / g) := by
    conv_lhs => rw [hβ_eq]
    exact multiplicity_two_mul hg hβ'
  rw [hmα, hmβ, Nat.add_lt_add_iff_left]
  by_cases hbe : Even (β / g)
  · have hao : Odd (α / g) := odd_of_coprime_of_even_two hcop hbe
    have h0 : multiplicity 2 (α / g) = 0 := multiplicity_two_eq_zero_of_odd hao
    have h1 : 1 ≤ multiplicity 2 (β / g) := one_le_multiplicity_two_of_even hβ' hbe
    simp only [hbe, true_iff, h0]
    omega
  · have hbo : Odd (β / g) := Nat.not_even_iff_odd.mp hbe
    have h0 : multiplicity 2 (β / g) = 0 := multiplicity_two_eq_zero_of_odd hbo
    simp only [hbe, false_iff, h0]
    omega

/-- **Coulter's GCD lemma**: for positive integers `α` and `β`, `gcd (2 ^ α + 1) (2 ^ β - 1)`
equals `1` when `multiplicity 2 β ≤ multiplicity 2 α` and equals `2 ^ gcd α β + 1` otherwise. -/
theorem gcd_two_pow_add_one_two_pow_sub_one {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    Nat.gcd (2 ^ α + 1) (2 ^ β - 1) =
      if multiplicity 2 β ≤ multiplicity 2 α then 1 else 2 ^ Nat.gcd α β + 1 := by
  rw [Nat.gcd_comm, Nat.gcd_pow_sub_one_pow_add_one (by decide : 0 < 2) β α, Nat.gcd_comm β α]
  by_cases hbe : Even (β / Nat.gcd α β)
  · have hlt : multiplicity 2 α < multiplicity 2 β :=
      (even_div_gcd_iff_multiplicity_lt hα hβ).mp hbe
    have hnot : ¬ multiplicity 2 β ≤ multiplicity 2 α := by omega
    simp [hbe, hnot]
  · have hle : multiplicity 2 β ≤ multiplicity 2 α :=
      Nat.not_lt.mp ((even_div_gcd_iff_multiplicity_lt hα hβ).not.mp hbe)
    simp [hbe, hle]

/-- For positive integers `α` and `β`, `2 ^ α + 1` and `2 ^ β - 1` are coprime if and only if
`multiplicity 2 β ≤ multiplicity 2 α`. -/
theorem coprime_two_pow_add_one_two_pow_sub_one_iff {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    Nat.Coprime (2 ^ α + 1) (2 ^ β - 1) ↔ multiplicity 2 β ≤ multiplicity 2 α := by
  rw [Nat.Coprime, gcd_two_pow_add_one_two_pow_sub_one hα hβ]
  by_cases hle : multiplicity 2 β ≤ multiplicity 2 α
  · simp [hle]
  · have hp : 1 ≤ 2 ^ Nat.gcd α β := Nat.one_le_pow _ _ (by decide)
    simp only [hle, ↓reduceIte, iff_false]
    omega

/-- The 2-adic multiplicity of `3 * m` equals that of `m`. -/
@[simp]
theorem multiplicity_two_mul_three (m : ℕ) : multiplicity 2 (3 * m) = multiplicity 2 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [multiplicity_two_mul (by decide) hm, multiplicity_two_eq_zero_of_odd (by decide : Odd 3),
      zero_add]

/-- If `multiplicity 2 m ≤ multiplicity 2 k` with `0 < k`, then adding any multiple `c * m`
preserves `multiplicity 2 m ≤ multiplicity 2 (k + c * m)`. -/
theorem multiplicity_two_le_add_mul {m k : ℕ} (hk : 0 < k) (c : ℕ)
    (h : multiplicity 2 m ≤ multiplicity 2 k) :
    multiplicity 2 m ≤ multiplicity 2 (k + c * m) := by
  have hdvd_m : 2 ^ multiplicity 2 m ∣ m := pow_multiplicity_dvd 2 m
  have hdvd_k : 2 ^ multiplicity 2 m ∣ k :=
    (Nat.pow_dvd_pow 2 h).trans (pow_multiplicity_dvd 2 k)
  exact le_multiplicity_two_of_pow_dvd (by omega)
    (Nat.dvd_add hdvd_k (dvd_mul_of_dvd_right hdvd_m c))

/-- If `0 < m`, `0 < k`, and `Nat.Coprime (2 ^ k + 1) (2 ^ m - 1)`, then
`Nat.Coprime (2 ^ (k + c * m) + 1) (2 ^ (3 * m) - 1)` for every `c : ℕ`. -/
theorem coprime_two_pow_add_mul_sub_one_of_coprime {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (c : ℕ)
    (h : Nat.Coprime (2 ^ k + 1) (2 ^ m - 1)) :
    Nat.Coprime (2 ^ (k + c * m) + 1) (2 ^ (3 * m) - 1) := by
  have hv : multiplicity 2 m ≤ multiplicity 2 k :=
    (coprime_two_pow_add_one_two_pow_sub_one_iff hk hm).mp h
  rw [coprime_two_pow_add_one_two_pow_sub_one_iff (by omega) (by omega),
    multiplicity_two_mul_three]
  exact multiplicity_two_le_add_mul hk c hv

/-- If `0 < m`, `0 < k`, and `multiplicity 2 (3 * m) ≤ multiplicity 2 k`, then
`Nat.gcd (2 * k) (3 * m) = Nat.gcd k (3 * m)`. -/
theorem gcd_two_mul_three_mul_eq {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h : multiplicity 2 (3 * m) ≤ multiplicity 2 k) :
    Nat.gcd (2 * k) (3 * m) = Nat.gcd k (3 * m) := by
  rw [multiplicity_two_mul_three] at h
  set g := Nat.gcd k (3 * m)
  set h2 := Nat.gcd (2 * k) (3 * m)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (3 * m) hk
  have hg_dvd : g ∣ h2 := Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2)
    (Nat.gcd_dvd_right _ _)
  have hh2_dvd : h2 ∣ 2 * g := by
    have hmul : 2 * g = Nat.gcd (2 * k) (2 * (3 * m)) := (Nat.gcd_mul_left 2 k (3 * m)).symm
    rw [hmul]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2)
  obtain ⟨d, hd⟩ := hg_dvd
  have hd_dvd : d ∣ 2 := by
    rw [hd, mul_comm 2 g] at hh2_dvd
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hh2_dvd
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) hd_dvd
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · have h2pos : 0 < h2 := Nat.gcd_pos_of_pos_right (2 * k) (by omega)
      omega
    · exact hpos
  by_cases hd1 : d = 1
  · simp [hd, hd1]
  · have hd2 : d = 2 := by omega
    have h2g_dvd : 2 * g ∣ 3 * m := by
      have hh2_eq : h2 = 2 * g := by rw [hd, hd2, mul_comm]
      exact hh2_eq ▸ Nat.gcd_dvd_right (2 * k) (3 * m)
    have hp_k : 2 ^ multiplicity 2 m ∣ k :=
      (Nat.pow_dvd_pow 2 h).trans (pow_multiplicity_dvd 2 k)
    have hp_m : 2 ^ multiplicity 2 m ∣ 3 * m :=
      dvd_mul_of_dvd_right (pow_multiplicity_dvd 2 m) 3
    have hp_g : 2 ^ multiplicity 2 m ∣ g := Nat.dvd_gcd hp_k hp_m
    have hp_succ : 2 ^ (multiplicity 2 m + 1) ∣ 3 * m := by
      rw [pow_succ']
      exact (Nat.mul_dvd_mul_left 2 hp_g).trans h2g_dvd
    have hcop3 : Nat.Coprime (2 ^ (multiplicity 2 m + 1)) 3 :=
      Nat.Coprime.pow_left _ (by decide)
    exact absurd (hcop3.dvd_of_dvd_mul_left hp_succ) (not_two_pow_succ_multiplicity_dvd hm)

/-- Concrete witness for `gcd_two_pow_add_one_two_pow_sub_one` in the coprime case:
`gcd (2 ^ 2 + 1) (2 ^ 2 - 1) = 1`. -/
theorem gcd_two_pow_two_sub_one_witness : Nat.gcd (2 ^ 2 + 1) (2 ^ 2 - 1) = 1 := by
  decide

/-- Concrete witness for `gcd_two_pow_add_one_two_pow_sub_one` in the non-coprime case:
`gcd (2 ^ 2 + 1) (2 ^ 4 - 1) = 2 ^ gcd 2 4 + 1`. -/
theorem gcd_two_pow_four_sub_one_witness :
    Nat.gcd (2 ^ 2 + 1) (2 ^ 4 - 1) = 2 ^ Nat.gcd 2 4 + 1 := by
  decide

end CoulterGcd

section CubicExtension

open FiniteField

/-- A finite field whose cardinality is a power of `2` has characteristic `2`. -/
theorem charP_two_of_natCard_eq_two_pow {K : Type*} [Field K] [Finite K] {m : ℕ}
    (hK : Nat.card K = 2 ^ m) : CharP K 2 := by
  have _ := Fintype.ofFinite K
  have hcard1 : 1 < Nat.card K := Finite.one_lt_card
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hK
    rw [hK] at hcard1
    omega
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  rw [← Nat.card_eq_fintype_card, hK] at hn
  have h2dvd_pow : 2 ∣ ringChar K ^ (n : ℕ) := by
    rw [← hn]
    exact dvd_pow_self 2 hm0
  have h2dvd : 2 ∣ ringChar K := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd_pow
  have hchar : ringChar K = 2 := ((Nat.dvd_prime hp).mp h2dvd).resolve_left (by decide) |>.symm
  exact ringChar.of_eq hchar

/-- In a cubic extension `L / K` of finite fields, `algebraMap K L (Algebra.trace K L x)` equals
`x + x ^ Nat.card K + x ^ (Nat.card K ^ 2)`. -/
theorem algebraMap_cubicTrace_eq {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (hKL : Module.finrank K L = 3) (x : L) :
    algebraMap K L (Algebra.trace K L x) = x + x ^ Nat.card K + x ^ (Nat.card K ^ 2) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hKL]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]

/-- The kernel `C₀ = {X ∈ L | Tr_{L/K}(X) = 0}` of the relative trace map `Algebra.trace K L`. -/
noncomputable def traceKernel (K L : Type*) [Field K] [Field L] [Algebra K L] : Submodule K L :=
  LinearMap.ker (Algebra.trace K L)

/-- Definitional unfolding of `Papers.arxiv_2608_09754.traceKernel`. -/
theorem traceKernel_def (K L : Type*) [Field K] [Field L] [Algebra K L] :
    traceKernel K L = LinearMap.ker (Algebra.trace K L) :=
  rfl

/-- Membership in `Papers.arxiv_2608_09754.traceKernel K L` holds iff `Algebra.trace K L x = 0`.
-/
@[simp, grind =]
theorem mem_traceKernel {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L} :
    x ∈ traceKernel K L ↔ Algebra.trace K L x = 0 :=
  Iff.rfl

/-- In a cubic extension `L / K` of finite fields, the trace kernel has `K`-dimension `2`. -/
theorem finrank_traceKernel {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (hKL : Module.finrank K L = 3) :
    Module.finrank K (traceKernel K L) = 2 := by
  rw [traceKernel_def, FiniteField.finrank_ker_trace, hKL]

/-- In a cubic extension `L / K` of finite fields, the trace kernel has cardinality
`Nat.card K ^ 2`. -/
theorem natCard_traceKernel {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (hKL : Module.finrank K L = 3) :
    Nat.card (traceKernel K L) = Nat.card K ^ 2 := by
  rw [traceKernel_def, FiniteField.natCard_ker_trace, hKL]

/-- In characteristic `2` and degree `3`, every element
`x ∈ Papers.arxiv_2608_09754.traceKernel K L` satisfies
`x ^ (Nat.card K ^ 2) = x + x ^ Nat.card K`. -/
theorem pow_sq_mem_traceKernel {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    [CharP L 2] (hKL : Module.finrank K L = 3) {x : L} (hx : x ∈ traceKernel K L) :
    x ^ (Nat.card K ^ 2) = x + x ^ Nat.card K := by
  have htr : x + x ^ Nat.card K + x ^ (Nat.card K ^ 2) = 0 := by
    rw [← algebraMap_cubicTrace_eq hKL x, (mem_traceKernel.mp hx), map_zero]
  rw [CharTwo.add_eq_zero] at htr
  exact htr.symm

/-- In characteristic `2` and degree `3`, the trace kernel intersects `algebraMap K L '' Set.univ`
only at `0`. -/
theorem eq_zero_of_mem_traceKernel_range {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K 2] (hKL : Module.finrank K L = 3) {c : K}
    (hc : algebraMap K L c ∈ traceKernel K L) : c = 0 := by
  rw [mem_traceKernel, Algebra.trace_algebraMap, hKL] at hc
  simpa [show (3 : ℕ) • c = c by
    calc (3 : ℕ) • c = (2 + 1) • c := rfl
      _ = 2 • c + c := succ_nsmul c 2
      _ = c := by rw [CharTwo.two_nsmul, zero_add]] using hc

/-- The trace coset `C_u = u + C₀ = {algebraMap K L u + x | x ∈ C₀}` associated to `u : K`. -/
noncomputable def traceCoset (K L : Type*) [Field K] [Field L] [Algebra K L] (u : K) : Set L :=
  (fun x : L ↦ algebraMap K L u + x) '' (traceKernel K L : Set L)

/-- Definitional unfolding of `Papers.arxiv_2608_09754.traceCoset`. -/
theorem traceCoset_def (K L : Type*) [Field K] [Field L] [Algebra K L] (u : K) :
    traceCoset K L u = (fun x : L ↦ algebraMap K L u + x) '' (traceKernel K L : Set L) :=
  rfl

/-- At `u = 0`, `Papers.arxiv_2608_09754.traceCoset K L 0` coincides with
`Papers.arxiv_2608_09754.traceKernel K L`. -/
@[simp]
theorem traceCoset_zero {K L : Type*} [Field K] [Field L] [Algebra K L] :
    traceCoset K L 0 = (traceKernel K L : Set L) := by
  ext y
  simp [traceCoset_def]

/-- Membership characterization for `Papers.arxiv_2608_09754.traceCoset`. -/
theorem mem_traceCoset_iff {K L : Type*} [Field K] [Field L] [Algebra K L] {u : K} {y : L} :
    y ∈ traceCoset K L u ↔ ∃ x ∈ traceKernel K L, y = algebraMap K L u + x := by
  simp only [traceCoset_def, Set.mem_image, SetLike.mem_coe, eq_comm (a := y)]

/-- In a cubic extension of characteristic `2`, `Algebra.trace K L (algebraMap K L u) = u`. -/
theorem trace_algebraMap_cubic_charTwo {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K 2] (hKL : Module.finrank K L = 3) (u : K) :
    Algebra.trace K L (algebraMap K L u) = u := by
  rw [Algebra.trace_algebraMap, hKL]
  calc (3 : ℕ) • u = 2 • u + u := succ_nsmul u 2
    _ = u := by rw [CharTwo.two_nsmul, zero_add]

/-- Every element of `traceCoset K L u` has relative trace `u`. -/
theorem trace_eq_of_mem_traceCoset {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K 2] (hKL : Module.finrank K L = 3) {u : K} {y : L} (hy : y ∈ traceCoset K L u) :
    Algebra.trace K L y = u := by
  obtain ⟨x, hx, rfl⟩ := mem_traceCoset_iff.mp hy
  rw [map_add, trace_algebraMap_cubic_charTwo hKL, mem_traceKernel.mp hx, add_zero]

/-- In a cubic extension of characteristic `2`, `y ∈ traceCoset K L u` if and only if
`Algebra.trace K L y = u`. -/
theorem mem_traceCoset_iff_trace_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharP K 2] (hKL : Module.finrank K L = 3) {u : K} {y : L} :
    y ∈ traceCoset K L u ↔ Algebra.trace K L y = u := by
  refine ⟨trace_eq_of_mem_traceCoset hKL, fun htr ↦ ?_⟩
  refine mem_traceCoset_iff.mpr ⟨y - algebraMap K L u, ?_, (add_sub_cancel _ y).symm⟩
  rw [mem_traceKernel, map_sub, htr, trace_algebraMap_cubic_charTwo hKL, sub_self]

/-- Every `y ∈ traceCoset K L u` has a unique decomposition `y = algebraMap K L u + x` with
`x ∈ traceKernel K L`. -/
theorem existsUnique_mem_traceKernel_of_mem_traceCoset {K L : Type*} [Field K] [Field L]
    [Algebra K L] {u : K} {y : L} (hy : y ∈ traceCoset K L u) :
    ∃! x : L, x ∈ traceKernel K L ∧ y = algebraMap K L u + x := by
  obtain ⟨x, hx, rfl⟩ := mem_traceCoset_iff.mp hy
  refine ⟨x, ⟨hx, rfl⟩, fun x' ⟨_, hx'⟩ ↦ ?_⟩
  exact (add_left_cancel hx').symm

/-- Every trace coset `traceCoset K L u` has cardinality `Nat.card K ^ 2`. -/
theorem natCard_traceCoset {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    [CharP K 2] (hKL : Module.finrank K L = 3) (u : K) :
    Nat.card (traceCoset K L u) = Nat.card K ^ 2 := by
  have heq : traceCoset K L u ≃ {y : L // Algebra.trace K L y = u} :=
    Equiv.subtypeEquivRight fun y ↦ mem_traceCoset_iff_trace_eq hKL
  rw [Nat.card_congr heq, FiniteField.natCard_trace_fiber, hKL]

/-- Distinct cosets `traceCoset K L u` and `traceCoset K L v` (`u ≠ v`) are disjoint. -/
theorem disjoint_traceCoset {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP K 2]
    (hKL : Module.finrank K L = 3) {u v : K} (huv : u ≠ v) :
    Disjoint (traceCoset K L u) (traceCoset K L v) := by
  rw [Set.disjoint_left]
  intro y hyu hyv
  exact huv ((trace_eq_of_mem_traceCoset hKL hyu).symm.trans (trace_eq_of_mem_traceCoset hKL hyv))

/-- The trace cosets `{traceCoset K L u | u : K}` partition `L`. -/
theorem iUnion_traceCoset {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP K 2]
    (hKL : Module.finrank K L = 3) :
    (⋃ u : K, traceCoset K L u) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨Algebra.trace K L y, (mem_traceCoset_iff_trace_eq hKL).mpr rfl⟩

/-- A finite field of cardinality `(2 ^ m) ^ 3` has `ZMod 2`-dimension `3 * m`. -/
theorem finrank_zmod_two_of_natCard_eq_two_pow_cube {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {m : ℕ} (hF : Nat.card F = (2 ^ m) ^ 3) :
    Module.finrank (ZMod 2) F = 3 * m := by
  have hpow : 2 ^ Module.finrank (ZMod 2) F = 2 ^ (3 * m) := by
    rw [pow_finrank_eq_natCard 2, hF, ← pow_mul, mul_comm m 3]
  exact Nat.pow_right_injective (by decide) hpow

/-- Inside a finite field `F` of cardinality `(2 ^ m) ^ 3` over `ZMod 2`, the `m`-th Frobenius
subfield `IntermediateField.frobeniusPow (ZMod 2) F m` has cardinality `2 ^ m`. -/
theorem natCard_frobeniusPow_two {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] {m : ℕ}
    (hF : Nat.card F = (2 ^ m) ^ 3) :
    Nat.card (IntermediateField.frobeniusPow (ZMod 2) F m) = 2 ^ m := by
  have hdeg : Module.finrank (ZMod 2) F = 3 * m := finrank_zmod_two_of_natCard_eq_two_pow_cube hF
  have hdvd : m ∣ Module.finrank (ZMod 2) F := ⟨3, by rw [hdeg, mul_comm]⟩
  have hfin : Nat.card (IntermediateField.frobeniusPow (ZMod 2) F m) =
      Nat.card (ZMod 2) ^ m := IntermediateField.natCard_frobeniusPow_of_dvd hdvd
  rw [hfin, Nat.card_zmod]

/-- Inside a finite field `F` of cardinality `(2 ^ m) ^ 3` over `ZMod 2`, `F` has degree `3` over
`IntermediateField.frobeniusPow (ZMod 2) F m`. -/
theorem finrank_frobeniusPow_two {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] {m : ℕ}
    (hF : Nat.card F = (2 ^ m) ^ 3) :
    Module.finrank (IntermediateField.frobeniusPow (ZMod 2) F m) F = 3 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hcard : 1 < Nat.card F := Finite.one_lt_card
    simp only [pow_zero, one_pow] at hF
    rw [hF] at hcard
    omega
  have hdeg : Module.finrank (ZMod 2) F = 3 * m := finrank_zmod_two_of_natCard_eq_two_pow_cube hF
  have hdvd : m ∣ Module.finrank (ZMod 2) F := ⟨3, by rw [hdeg, mul_comm]⟩
  have hK : Module.finrank (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) F m) = m :=
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd
  have hmul : Module.finrank (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) F m) *
      Module.finrank (IntermediateField.frobeniusPow (ZMod 2) F m) F =
      Module.finrank (ZMod 2) F := Module.finrank_mul_finrank _ _ _
  rw [hK, hdeg] at hmul
  exact mul_left_cancel₀ hm0 (hmul.trans (mul_comm 3 m))

end CubicExtension

end Papers.arxiv_2608_09754
