module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Chetan Patil, Vinayak Joshi,
   "On $S$-prime and $S$-primary elements in multiplicative lattices", arXiv:2606.11932,
   https://arxiv.org/abs/2606.11932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Chetan Patil, and Vinayak Joshi,
"On S-prime and S-primary elements in multiplicative lattices", arXiv:2606.11932 (v1),
https://arxiv.org/abs/2606.11932. Original paper copyright (c) 2026 Sachin Sarode, Chetan Patil,
and Vinayak Joshi, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_11932/README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_11932.Defs
public import Papers.arxiv_2606_11932.MulClosed

import Mathlib.Order.Zorn
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Weakly $S$-Prime Elements: Core Theory, Ring-Ideal Bridge, and Cohen-Type Theorem

This module formalizes the core results of Section 4 (*Weakly $S$-prime elements*) of
`arXiv:2606.11932v1` (*On $S$-prime and $S$-primary elements in multiplicative lattices* by Sachin
Sarode, Chetan Patil, and Vinayak Joshi) in `namespace Papers.arxiv_2606_11932` under standard
Lean axioms:

1. **Hierarchy and `ZMod` ideal benchmarks**: transfer from weakly prime to weakly $S$-prime
   elements and separating examples in `Ideal (ZMod 24)`, `Ideal (ZMod 10)`, and `Ideal (ZMod 12)`.
2. **Ring-ideal bridge (`RingIdeal`)**: the Almahdi--Bouba--Tamekkante ideal-product
   characterization, equivalence with `RingIdeal.principalSet S` in `Ideal R`, and the
   $S$-finiteness / $S$-Noetherian bridge.
3. **Square-zero dichotomy, nilradical absorption, and residual/colon criteria**: upgrade when
   `p ^ 2 ≠ ⊥`, radical identity `radical p = radical ⊥`, reduced dichotomy, absorption
   `s' * p * radical ⊥ = ⊥`, residual characterizations, `Set.Iic` and `compactIic` downset
   criteria, and weak primeness of residuals `residual p s`.
4. **Cohen-type theorem for $S$-Noetherian $r$-lattices**: equivalence of `IsSNoetherian S` with
   $S$-compactness of all weakly $S$-prime elements and of all $S$-prime elements.

## Main declarations

- `IsWeaklyPrime.isWeaklySPrime`, `isMulClosed_example4_4_zmod24`,
  `isWeaklySPrime_span_six_zmod24`, `not_isWeaklyPrime_span_six_zmod24`,
  `not_isPrime_span_six_zmod24`, `isWeaklySPrime_bot_zmod10`, `not_isSPrime_bot_zmod10`,
  `isMulClosed_example4_4_zmod12_one_three`, `isWeaklyPrime_span_three_zmod12`,
  `not_isWeaklySPrime_span_three_zmod12`.
- `RingIdeal.isWeaklySPrime_iff_forall_ideal_mul`, `RingIdeal.isWeaklySPrime_iff_principalSet`,
  `RingIdeal.isSFinite_iff_isSCompact_principalSet`,
  `RingIdeal.isSNoetherian_iff_isSNoetherian_principalSet`.
- `IsWeaklySPrime.isSPrime_of_sq_ne_bot`, `IsWeaklySPrime.sq_eq_bot_of_not_isSPrime`,
  `IsWeaklySPrime.radical_eq_radical_bot_of_not_isSPrime`,
  `IsWeaklySPrime.eq_bot_or_isSPrime_of_isReduced`,
  `IsWeaklySPrime.eq_bot_of_mul_eq_right_of_not_isSPrime`.
- `isWeaklySPrime_iff_residual_eq_or_le`,
  `IsWeaklySPrime.exists_mul_mul_radical_bot_eq_bot_of_not_isSPrime`,
  `isWeaklySPrime_iff_Iic_residual_eq_union`, `isWeaklySPrime_iff_Iic_residual_eq_or`,
  `isWeaklySPrime_tfae_Iic_residual`, `isWeaklySPrime_iff_compactIic_residual_eq_union`,
  `isWeaklySPrime_iff_compactIic_residual_eq_or`, `isWeaklySPrime_tfae_compactIic_residual`,
  `isWeaklySPrime_of_isWeaklyPrime_residual`, `IsWeaklySPrime.exists_isWeaklyPrime_residual`,
  `isWeaklySPrime_iff_exists_isWeaklyPrime_residual`.
- `isSNoetherian_iff_forall_isSPrime`, `isSNoetherian_iff_forall_isWeaklySPrime`,
  `isSNoetherian_tfae`.

## Source correspondence

Corresponds to `On_S-prime_and_S-primary_elements_10June_2026.tex` (`arXiv:2606.11932v1`),
Section 4 (lines 399–600): Observation 4.3(1) (line 414), Example 4.4(1)–(3) (lines 425–434),
Theorems (lines 438–463) & Definitions (lines 569–578) (`RingIdeal`), `\label{L4.8}` (lines
471–485) & Corollary (lines 489–494), `\label{T4.10}` (lines 496–507), Lemma (lines 511–518),
Theorem (lines 522–539), Lemma (lines 542–553), and Cohen-type Theorem (lines 580–599).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_11932

open MultiplicativeLattice
open scoped MultiplicativeLattice

/-! ### Elementary Hierarchy and Concrete `ZMod` Ideal Benchmarks -/

/-- Every weakly prime element `p` satisfying `∀ t ∈ S, ¬ t ≤ p` (with `1 ∈ S`) is weakly
`S`-prime. -/
theorem IsWeaklyPrime.isWeaklySPrime {L : Type*} [CommMonoid L] [CompleteLattice L] {S : Set L}
    (h1 : (1 : L) ∈ S) {p : L} (hp : IsWeaklyPrime p) (hdisj : ∀ t ∈ S, ¬ t ≤ p) :
    IsWeaklySPrime S p := by
  rw [isWeaklyPrime_iff] at hp; rw [isWeaklySPrime_iff]
  exact ⟨hp.1, hdisj, 1, h1, by simpa using hp.2⟩

section ZModBenchmarks

private lemma four_mul_eq_zero_of_mem_span_six_zmod24 {x : ZMod 24}
    (hx : x ∈ Ideal.span {(6 : ZMod 24)}) : (4 : ZMod 24) * x = 0 := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have h24 : (24 : ZMod 24) = 0 := by decide
  calc (4 : ZMod 24) * (6 * k) = 24 * k := by ring
    _ = 0 := by rw [h24, zero_mul]

private lemma two_mul_mem_span_six_or_not_dvd_zmod24 {a b : ZMod 24}
    (hab : (4 : ZMod 24) * (a * b) = 0) :
    (2 : ZMod 24) * a ∈ Ideal.span {(6 : ZMod 24)} ∨
      (2 : ZMod 24) * b ∈ Ideal.span {(6 : ZMod 24)} := by
  have hsq : ∀ x : ZMod 24, (8 : ZMod 24) * x = 0 ∨ (8 : ZMod 24) * (x * x) = 8 := by decide
  have hdiv : ∀ x : ZMod 24, (8 : ZMod 24) * x = 0 →
      (2 : ZMod 24) * x = 6 * ((x.val / 3 : ℕ) : ZMod 24) := by decide
  have h8 : (8 : ZMod 24) * a = 0 ∨ (8 : ZMod 24) * b = 0 := by
    rcases hsq a with ha | ha
    · exact Or.inl ha
    · rcases hsq b with hb | hb
      · exact Or.inr hb
      · have h8ab : (8 : ZMod 24) * (a * b) = 0 := by
          calc (8 : ZMod 24) * (a * b) = 2 * ((4 : ZMod 24) * (a * b)) := by ring
            _ = 0 := by rw [hab, mul_zero]
        have h8_0 : (8 : ZMod 24) = 0 := by
          calc (8 : ZMod 24) = (8 : ZMod 24) * (b * b) := hb.symm
            _ = ((8 : ZMod 24) * (a * a)) * (b * b) := by rw [ha]
            _ = ((8 : ZMod 24) * (a * b)) * (a * b) := by ring
            _ = 0 := by rw [h8ab, zero_mul]
        exact absurd h8_0 (by decide)
  have hmem : ∀ x : ZMod 24, (8 : ZMod 24) * x = 0 →
      (2 : ZMod 24) * x ∈ Ideal.span {(6 : ZMod 24)} := fun x hx ↦
    Ideal.mem_span_singleton.mpr ⟨((x.val / 3 : ℕ) : ZMod 24), hdiv x hx⟩
  exact h8.imp (hmem a) (hmem b)

private lemma span_mem_example4_4_of_eq {x : ZMod 24}
    (hx : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 16) :
    Ideal.span {x} ∈ ({Ideal.span {(1 : ZMod 24)}, Ideal.span {2}, Ideal.span {4},
      Ideal.span {8}} : Set (Ideal (ZMod 24))) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · refine Or.inr (Or.inr (Or.inr (le_antisymm ?_ ?_))) <;>
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨2, by decide⟩)

/-- In `Ideal (ZMod 24)`, the set `{(1), (2), (4), (8)}` of principal ideals is multiplicatively
closed. -/
theorem isMulClosed_example4_4_zmod24 :
    IsMulClosed ({Ideal.span {(1 : ZMod 24)}, Ideal.span {2}, Ideal.span {4}, Ideal.span {8}} :
      Set (Ideal (ZMod 24))) := by
  rw [isMulClosed_iff]
  refine ⟨?_, Or.inl (by simp), ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl | rfl) <;>
      exact (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton _)
  · rintro (h | h | h | h) <;> exact absurd (Ideal.span_singleton_eq_bot.mp h.symm) (by decide)
  · rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      rw [Ideal.span_singleton_mul_span_singleton] <;> apply span_mem_example4_4_of_eq <;> decide

/-- In `Ideal (ZMod 24)`, the principal ideal `(6)` is weakly `S`-prime for
`S = {(1), (2), (4), (8)}`. -/
theorem isWeaklySPrime_span_six_zmod24 :
    IsWeaklySPrime ({Ideal.span {(1 : ZMod 24)}, Ideal.span {2}, Ideal.span {4}, Ideal.span {8}} :
      Set (Ideal (ZMod 24))) (Ideal.span {(6 : ZMod 24)}) := by
  have hdisj : ∀ t ∈ ({Ideal.span {(1 : ZMod 24)}, Ideal.span {2}, Ideal.span {4}, Ideal.span {8}} :
      Set (Ideal (ZMod 24))), ¬ t ≤ Ideal.span {(6 : ZMod 24)} := by
    rintro _ (rfl | rfl | rfl | rfl) hle <;>
      exact absurd (four_mul_eq_zero_of_mem_span_six_zmod24
        ((Ideal.span_singleton_le_iff_mem _).mp hle)) (by decide)
  rw [isWeaklySPrime_iff]
  refine ⟨isMulClosed_example4_4_zmod24.isProper_of_forall_not_le hdisj, hdisj,
    Ideal.span {(2 : ZMod 24)}, Or.inr (Or.inl rfl), fun I J _ hIJ ↦ ?_⟩
  by_contra hnot
  rw [not_or, Ideal.span_singleton_mul_le_iff, Ideal.span_singleton_mul_le_iff] at hnot
  obtain ⟨hnotI, hnotJ⟩ := hnot; push Not at hnotI hnotJ
  obtain ⟨a, haI, ha6⟩ := hnotI; obtain ⟨b, hbJ, hb6⟩ := hnotJ
  exact (two_mul_mem_span_six_or_not_dvd_zmod24
    (four_mul_eq_zero_of_mem_span_six_zmod24 (hIJ (Ideal.mul_mem_mul haI hbJ)))).elim ha6 hb6

/-- In `Ideal (ZMod 24)`, the principal ideal `(6)` is not weakly prime since `(2) * (3) = (6)`.
-/
theorem not_isWeaklyPrime_span_six_zmod24 : ¬ IsWeaklyPrime (Ideal.span {(6 : ZMod 24)}) := by
  rw [isWeaklyPrime_iff]; rintro ⟨_, hmul⟩
  have hne : Ideal.span {(2 : ZMod 24)} * Ideal.span {(3 : ZMod 24)} ≠ ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton]
    exact fun hbot ↦ absurd (Ideal.span_singleton_eq_bot.mp hbot) (by decide)
  have hle : Ideal.span {(2 : ZMod 24)} * Ideal.span {(3 : ZMod 24)} ≤
      Ideal.span {(6 : ZMod 24)} := by
    rw [Ideal.span_singleton_mul_span_singleton]; exact le_of_eq (by norm_num)
  rcases hmul _ _ hne hle with h2 | h3 <;>
    exact absurd (four_mul_eq_zero_of_mem_span_six_zmod24
      ((Ideal.span_singleton_le_iff_mem _).mp ‹_›)) (by decide)

/-- In `Ideal (ZMod 24)`, the principal ideal `(6)` is not prime. -/
theorem not_isPrime_span_six_zmod24 : ¬ IsPrime (Ideal.span {(6 : ZMod 24)}) :=
  fun hp ↦ not_isWeaklyPrime_span_six_zmod24 hp.isWeaklyPrime

/-- In `Ideal (ZMod 10)`, `⊥` is weakly `{(1)}`-prime. -/
theorem isWeaklySPrime_bot_zmod10 :
    IsWeaklySPrime ({(1 : Ideal (ZMod 10))} : Set (Ideal (ZMod 10))) ⊥ := by
  have : Nontrivial (Ideal (ZMod 10)) := ⟨⟨⊥, ⊤, fun h ↦ absurd
    ((Submodule.mem_bot (ZMod 10)).mp (h.symm ▸ Submodule.mem_top : (1 : ZMod 10) ∈ ⊥))
    (by decide)⟩⟩
  exact isWeaklySPrime_bot isMulClosed_singleton_one'

/-- In `Ideal (ZMod 10)`, `⊥` is not `{(1)}`-prime, showing that a weakly `S`-prime element need
not be `S`-prime. -/
theorem not_isSPrime_bot_zmod10 :
    ¬ IsSPrime ({(1 : Ideal (ZMod 10))} : Set (Ideal (ZMod 10))) ⊥ := by
  rw [isSPrime_singleton_one_iff, isPrime_iff]; rintro ⟨_, hmul⟩
  have hle : Ideal.span {(2 : ZMod 10)} * Ideal.span {(5 : ZMod 10)} ≤ ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, show (2 : ZMod 10) * 5 = 0 by decide]; simp
  rcases hmul _ _ hle with h2 | h5 <;>
    exact absurd (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp ‹_›)) (by decide)

/-- In `Ideal (ZMod 12)`, the set `{(1), (3)}` is multiplicatively closed. -/
theorem isMulClosed_example4_4_zmod12_one_three :
    IsMulClosed ({(1 : Ideal (ZMod 12)), Ideal.span {(3 : ZMod 12)}} : Set (Ideal (ZMod 12))) := by
  rw [isMulClosed_iff]
  refine ⟨?_, Or.inl rfl, ?_, ?_⟩
  · rintro _ (rfl | rfl)
    · rw [Ideal.one_eq_top]; exact Ideal.isCompactElement_top
    · exact (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton _)
  · rintro (h | h)
    · exact absurd ((Submodule.mem_bot (ZMod 12)).mp
        ((h.trans Ideal.one_eq_top).symm ▸ Submodule.mem_top : (1 : ZMod 12) ∈ ⊥)) (by decide)
    · exact absurd (Ideal.span_singleton_eq_bot.mp h.symm) (by decide)
  · rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · rw [Ideal.span_singleton_mul_span_singleton, show (3 : ZMod 12) * 3 = 9 by decide]
      exact Or.inr (le_antisymm
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨3, by decide⟩))
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨3, by decide⟩)))

private lemma mem_span_three_zmod12_iff {x : ZMod 12} :
    x ∈ Ideal.span {(3 : ZMod 12)} ↔ (4 : ZMod 12) * x = 0 := by
  have hdiv : ∀ y : ZMod 12, (4 : ZMod 12) * y = 0 →
      y = 3 * ((y.val / 3 : ℕ) : ZMod 12) := by decide
  refine ⟨fun hx ↦ ?_, fun hx ↦ Ideal.mem_span_singleton.mpr ⟨_, hdiv x hx⟩⟩
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
  calc (4 : ZMod 12) * (3 * k) = 12 * k := by ring
    _ = 0 := by rw [show (12 : ZMod 12) = 0 by decide, zero_mul]

/-- In `Ideal (ZMod 12)`, the principal ideal `(3)` is weakly prime. -/
theorem isWeaklyPrime_span_three_zmod12 : IsWeaklyPrime (Ideal.span {(3 : ZMod 12)}) := by
  refine IsPrime.isWeaklyPrime (isPrime_ideal_iff.mpr (Ideal.isPrime_iff.mpr ⟨fun htop ↦ ?_, ?_⟩))
  · exact absurd (mem_span_three_zmod12_iff.mp (htop ▸ Submodule.mem_top : (1 : ZMod 12) ∈ _))
      (by decide)
  · intro x y hxy
    have hmul : ∀ a b : ZMod 12, (4 : ZMod 12) * (a * b) = 0 →
        (4 : ZMod 12) * a = 0 ∨ (4 : ZMod 12) * b = 0 := by decide
    rw [mem_span_three_zmod12_iff, mem_span_three_zmod12_iff]
    exact hmul x y (mem_span_three_zmod12_iff.mp hxy)

/-- In `Ideal (ZMod 12)`, `(3)` is not weakly `S`-prime for `S = {(1), (3)}` since `(3) ∈ S` lies
below `(3)`. -/
theorem not_isWeaklySPrime_span_three_zmod12 :
    ¬ IsWeaklySPrime ({(1 : Ideal (ZMod 12)), Ideal.span {(3 : ZMod 12)}} : Set (Ideal (ZMod 12)))
      (Ideal.span {(3 : ZMod 12)}) :=
  fun hp ↦ hp.not_le (Or.inr rfl) le_rfl

end ZModBenchmarks

/-! ### Ring-Ideal Characterization and Multiplicative-Lattice Bridge -/

namespace RingIdeal

/-- **Almahdi--Bouba--Tamekkante theorem.** For an ideal `P` of a commutative ring `R` disjoint
from `S ⊆ R`, `P` is a weakly `S`-prime ideal if and only if there exists `s ∈ S` such that
`I * J ≠ ⊥` and `I * J ≤ P` imply `Ideal.span {s} * I ≤ P` or `Ideal.span {s} * J ≤ P` for all
ideals `I, J` of `R`. -/
theorem isWeaklySPrime_iff_forall_ideal_mul {R : Type*} [CommRing R] {S : Set R}
    {P : Ideal R} (hdisj : Disjoint (P : Set R) S) :
    IsWeaklySPrime S P ↔
      ∃ s ∈ S, ∀ I J : Ideal R, I * J ≠ ⊥ → I * J ≤ P →
        Ideal.span {s} * I ≤ P ∨ Ideal.span {s} * J ≤ P := by
  rw [isWeaklySPrime_iff]
  constructor
  · rintro ⟨_, s, hs, hmul⟩
    refine ⟨s, hs, fun I J hIJ_ne hIJ_le ↦ ?_⟩
    by_contra hnot
    rw [not_or, Ideal.span_singleton_mul_le_iff, Ideal.span_singleton_mul_le_iff] at hnot
    obtain ⟨hnotI, hnotJ⟩ := hnot; push Not at hnotI hnotJ
    obtain ⟨a₀, ha₀I, ha₀P⟩ := hnotI; obtain ⟨b₀, hb₀J, hb₀P⟩ := hnotJ
    have hzero : ∀ a ∈ I, s * a ∉ P → ∀ y ∈ J, a * y = 0 := by
      intro a haI haP y hyJ
      have hab₀ : a * b₀ = 0 := by
        by_contra hne
        exact (hmul a b₀ hne (hIJ_le (Ideal.mul_mem_mul haI hb₀J))).elim haP hb₀P
      by_contra hay
      have hsyP : s * y ∈ P :=
        (hmul a y hay (hIJ_le (Ideal.mul_mem_mul haI hyJ))).resolve_left haP
      have hs_add : s * (y + b₀) ∉ P := fun hmem ↦
        hb₀P ((P.add_mem_iff_right hsyP).mp (mul_add s y b₀ ▸ hmem))
      have ha_add : a * (y + b₀) = 0 := by
        by_contra hne
        exact (hmul a (y + b₀) hne
          (hIJ_le (Ideal.mul_mem_mul haI (J.add_mem hyJ hb₀J)))).elim haP hs_add
      rw [mul_add, hab₀, add_zero] at ha_add; exact hay ha_add
    refine hIJ_ne (le_bot_iff.mp (Ideal.mul_le.mpr fun x hxI y hyJ ↦ (Submodule.mem_bot R).mpr ?_))
    by_cases hsx : s * x ∈ P
    · have hs_add : s * (x + a₀) ∉ P := fun hmem ↦
        ha₀P ((P.add_mem_iff_right hsx).mp (mul_add s x a₀ ▸ hmem))
      have h1 : (x + a₀) * y = 0 := hzero (x + a₀) (I.add_mem hxI ha₀I) hs_add y hyJ
      rw [add_mul, hzero a₀ ha₀I ha₀P y hyJ, add_zero] at h1; exact h1
    · exact hzero x hxI hsx y hyJ
  · rintro ⟨s, hs, hIJ⟩
    refine ⟨hdisj, s, hs, fun a b hab0 habP ↦ ?_⟩
    have hne : Ideal.span {a} * Ideal.span {b} ≠ ⊥ := by
      rw [Ideal.span_singleton_mul_span_singleton]
      exact fun hbot ↦ hab0 (Ideal.span_singleton_eq_bot.mp hbot)
    have hle : Ideal.span {a} * Ideal.span {b} ≤ P := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]; exact habP
    exact (hIJ (Ideal.span {a}) (Ideal.span {b}) hne hle).imp
      (by simp [Ideal.span_singleton_mul_span_singleton])
      (by simp [Ideal.span_singleton_mul_span_singleton])

/-- An ideal `P` of a commutative ring `R` is weakly `S`-prime (for a submonoid `S` of `R`) if and
only if `P` is a weakly `RingIdeal.principalSet S`-prime element of the ideal lattice `Ideal R`. -/
theorem isWeaklySPrime_iff_principalSet {R : Type*} [CommRing R]
    (S : Submonoid R) (P : Ideal R) :
    IsWeaklySPrime (S : Set R) P ↔
      Papers.arxiv_2606_11932.IsWeaklySPrime (principalSet (S : Set R)) P := by
  constructor
  · intro hP
    have hdisj : Disjoint (P : Set R) (S : Set R) := (isWeaklySPrime_iff.mp hP).1
    obtain ⟨s, hs, hIJ⟩ := (isWeaklySPrime_iff_forall_ideal_mul hdisj).mp hP
    have hprop : IsProper P := isProper_ideal_iff.mpr fun htop ↦
      Set.disjoint_left.mp hdisj (htop ▸ Submodule.mem_top) S.one_mem
    rw [Papers.arxiv_2606_11932.isWeaklySPrime_iff, ← isProper_iff]
    exact ⟨hprop, forall_not_le_principalSet_iff.mpr hdisj,
      Ideal.span {s}, span_singleton_mem_principalSet hs, hIJ⟩
  · intro hP
    rw [Papers.arxiv_2606_11932.isWeaklySPrime_iff] at hP
    obtain ⟨_, hnotle, _, ht, hIJ⟩ := hP
    obtain ⟨s, hs, rfl⟩ := mem_principalSet_iff.mp ht
    exact (isWeaklySPrime_iff_forall_ideal_mul
      (forall_not_le_principalSet_iff.mp hnotle)).mpr ⟨s, hs, hIJ⟩

/-- An ideal `I` of a commutative ring `R` is `S`-finite if and only if `I` is
`RingIdeal.principalSet S`-compact in `Ideal R`. -/
theorem isSFinite_iff_isSCompact_principalSet {R : Type*} [CommRing R] (S : Set R) (I : Ideal R) :
    IsSFinite S I ↔ IsSCompact (principalSet S) I := by
  rw [isSFinite_iff, isSCompact_iff]
  refine exists_congr fun J ↦ and_congr (Submodule.fg_iff_compact J) ?_
  exact ⟨fun ⟨s, hs, hsI, hJI⟩ ↦ ⟨Ideal.span {s}, span_singleton_mem_principalSet hs, hsI, hJI⟩,
    fun ⟨_, ht, htI, hJI⟩ ↦ let ⟨s, hs, hst⟩ := mem_principalSet_iff.mp ht
      ⟨s, hs, hst ▸ htI, hJI⟩⟩

/-- A commutative ring `R` is `S`-Noetherian if and only if its ideal lattice `Ideal R` is
`RingIdeal.principalSet S`-Noetherian. -/
theorem isSNoetherian_iff_isSNoetherian_principalSet {R : Type*} [CommRing R] (S : Set R) :
    IsSNoetherian S ↔ Papers.arxiv_2606_11932.IsSNoetherian (principalSet S) := by
  rw [isSNoetherian_iff, Papers.arxiv_2606_11932.isSNoetherian_iff]
  exact forall_congr' fun I ↦ isSFinite_iff_isSCompact_principalSet S I

end RingIdeal

/-! ### Square-Zero Dichotomy, Nilradical Absorption, and Residual Characterizations -/

section QuantaleWeaklySPrime

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- If `p` is a weakly `S`-prime element of a multiplicative lattice and `p ^ 2 ≠ ⊥`, then `p` is
`S`-prime. -/
theorem IsWeaklySPrime.isSPrime_of_sq_ne_bot {S : Set L} {p : L} (hp : IsWeaklySPrime S p)
    (hp2 : p ^ 2 ≠ ⊥) : IsSPrime S p := by
  rw [isWeaklySPrime_iff] at hp; obtain ⟨hp_prop, hdisj, s, hs, hmul⟩ := hp
  rw [isSPrime_iff]; refine ⟨hp_prop, hdisj, s, hs, fun a b hab ↦ ?_⟩
  by_cases hab0 : a * b ≠ ⊥
  · exact hmul a b hab0 hab
  push Not at hab0
  by_cases hap0 : a * p ≠ ⊥
  · have hprod : a * (p ⊔ b) = a * p := by rw [Quantale.mul_sup_distrib, hab0, sup_bot_eq]
    exact (hmul a (p ⊔ b) (hprod ▸ hap0) (hprod ▸ mul_le_right a p)).imp id
      fun hsb ↦ (mul_le_mul_left' le_sup_right s).trans hsb
  push Not at hap0
  by_cases hbp0 : b * p ≠ ⊥
  · have hprod : (p ⊔ a) * b = b * p := by
      rw [Quantale.sup_mul_distrib, mul_comm p b, hab0, sup_bot_eq]
    exact (hmul (p ⊔ a) b (hprod ▸ hbp0) (hprod ▸ mul_le_right b p)).imp
      (fun hsa ↦ (mul_le_mul_left' le_sup_right s).trans hsa) id
  push Not at hbp0
  have hprod : (p ⊔ a) * (p ⊔ b) = p ^ 2 := by
    rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib,
      mul_comm p b, hbp0, hap0, hab0, ← sq, sup_bot_eq, bot_sup_eq, sup_bot_eq]
  exact (hmul (p ⊔ a) (p ⊔ b) (hprod ▸ hp2) (hprod ▸ pow_le_self p (by decide))).imp
    (fun hsa ↦ (mul_le_mul_left' le_sup_right s).trans hsa)
    (fun hsb ↦ (mul_le_mul_left' le_sup_right s).trans hsb)

/-- Any weakly `S`-prime element `p` that is not `S`-prime satisfies `p ^ 2 = ⊥`. -/
theorem IsWeaklySPrime.sq_eq_bot_of_not_isSPrime {S : Set L} {p : L} (hp : IsWeaklySPrime S p)
    (hnot : ¬ IsSPrime S p) : p ^ 2 = ⊥ := by
  by_contra hp2; exact hnot (hp.isSPrime_of_sq_ne_bot hp2)

/-- If `p` is a weakly `S`-prime element that is not `S`-prime, then `radical p = radical ⊥`. -/
theorem IsWeaklySPrime.radical_eq_radical_bot_of_not_isSPrime {S : Set L} {p : L}
    (hp : IsWeaklySPrime S p) (hnot : ¬ IsSPrime S p) : radical p = radical ⊥ := by
  have hp2 : p ^ 2 = ⊥ := hp.sq_eq_bot_of_not_isSPrime hnot
  refine le_antisymm ?_ (radical_mono bot_le)
  rw [radical_def, radical_def]
  refine sSup_le fun y ⟨hy, n, hn, hyn⟩ ↦ le_sSup ⟨hy, 2 * n, Nat.mul_pos (by decide) hn, ?_⟩
  exact pow_mul' y 2 n ▸ (pow_mono hyn 2).trans hp2.le

/-- In a reduced multiplicative lattice, every weakly `S`-prime element is either `⊥` or `S`-prime.
-/
theorem IsWeaklySPrime.eq_bot_or_isSPrime_of_isReduced [IsReduced L] {S : Set L} {p : L}
    (hp : IsWeaklySPrime S p) : p = ⊥ ∨ IsSPrime S p := by
  by_cases hp0 : p = ⊥
  · exact Or.inl hp0
  · exact Or.inr (hp.isSPrime_of_sq_ne_bot
      fun hp2 ↦ hp0 (IsReduced.eq_bot_of_pow_eq_bot (by decide) hp2))

/-- If `p` is weakly `S`-prime and not `S`-prime, then `p * q = q` implies `q = ⊥`. -/
theorem IsWeaklySPrime.eq_bot_of_mul_eq_right_of_not_isSPrime {S : Set L} {p q : L}
    (hp : IsWeaklySPrime S p) (hnot : ¬ IsSPrime S p) (hpq : p * q = q) : q = ⊥ := by
  have hp2 : p ^ 2 = ⊥ := hp.sq_eq_bot_of_not_isSPrime hnot
  calc q = p * q := hpq.symm
    _ = p * (p * q) := congrArg (p * ·) hpq.symm
    _ = p ^ 2 * q := by rw [← mul_assoc, sq]
    _ = ⊥ := by rw [hp2, Quantale.bot_mul]

end QuantaleWeaklySPrime

section QuantaleResidualCharacterization

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- Residual characterization of weakly `S`-prime elements: `IsWeaklySPrime S p` iff some `s ∈ S`
satisfies `residual p a = residual ⊥ a ∨ residual p a ≤ residual p s` for every
`¬ a ≤ residual p s`. -/
theorem isWeaklySPrime_iff_residual_eq_or_le {S : Set L} (hS : IsMulClosed S) {p : L}
    (hdisj : ∀ t ∈ S, ¬ t ≤ p) :
    IsWeaklySPrime S p ↔
      ∃ s ∈ S, ∀ a : L, ¬ a ≤ residual p s →
        residual p a = residual ⊥ a ∨ residual p a ≤ residual p s := by
  constructor
  · intro hp
    rw [isWeaklySPrime_iff] at hp; obtain ⟨_, _, s, hs, hmul⟩ := hp
    refine ⟨s, hs, fun a ha ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_⟩
    have hsa : ¬ s * a ≤ p := fun h ↦ ha (le_residual_iff.mpr (mul_comm a s ▸ h))
    have hab_ne : a * residual p a ≠ ⊥ := fun heq ↦ hne (le_antisymm
      (le_residual_iff.mpr (mul_comm (residual p a) a ▸ heq.le)) (residual_mono_anti bot_le le_rfl))
    have hs_res := (hmul a (residual p a) hab_ne (mul_residual_le p a)).resolve_left hsa
    exact le_residual_iff.mpr (mul_comm (residual p a) s ▸ hs_res)
  · rintro ⟨s, hs, hres⟩
    rw [isWeaklySPrime_iff, ← isProper_iff]
    refine ⟨hS.isProper_of_forall_not_le hdisj, hdisj, s, hs, fun c d hcd_ne hcd_le ↦ ?_⟩
    refine or_iff_not_imp_left.mpr fun hsc ↦ ?_
    have hc : ¬ c ≤ residual p s := fun h ↦ hsc (mul_comm s c ▸ le_residual_iff.mp h)
    have hd_le : d ≤ residual p c := le_residual_iff.mpr (mul_comm d c ▸ hcd_le)
    have hne : residual p c ≠ residual ⊥ c := fun heq ↦
      hcd_ne (le_bot_iff.mp (mul_comm c d ▸ le_residual_iff.mp (heq ▸ hd_le)))
    exact mul_comm s d ▸ le_residual_iff.mp (hd_le.trans ((hres c hc).resolve_left hne))

private lemma residual_bot_le_residual_mul (p s x : L) :
    residual ⊥ x ≤ residual p (s * x) :=
  le_residual_iff.mpr <| (mul_left_comm (residual ⊥ x) s x ▸
    ((mul_le_mul_left' (residual_mul_le ⊥ x) s).trans_eq Quantale.mul_bot)).trans bot_le

end QuantaleResidualCharacterization

section QuantaleNilradicalAndColon

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- If `p` is weakly `S`-prime and not `S`-prime (for a multiplicatively closed subset `S`), then
`s' * p * radical ⊥ = ⊥` for some `s' ∈ S`. -/
theorem IsWeaklySPrime.exists_mul_mul_radical_bot_eq_bot_of_not_isSPrime {S : Set L}
    (hS : IsMulClosed S) {p : L} (hp : IsWeaklySPrime S p) (hnot : ¬ IsSPrime S p) :
    ∃ s' ∈ S, s' * p * radical ⊥ = ⊥ := by
  have hp2 : p ^ 2 = ⊥ := hp.sq_eq_bot_of_not_isSPrime hnot
  rw [isWeaklySPrime_iff] at hp; obtain ⟨_, _, s, hs, hmul⟩ := hp
  refine ⟨s ^ 2, hS.pow_mem hs 2, le_bot_iff.mp ?_⟩
  rw [radical_def, IsQuantale.mul_sSup_distrib]
  refine iSup₂_le fun x ⟨_, N, hN, hxN⟩ ↦ le_bot_iff.mpr ?_
  by_contra hne
  have hspx : s * p * x ≠ ⊥ := fun h0 ↦ hne <| by
    rw [sq, mul_assoc s s p, mul_assoc s (s * p) x, h0, Quantale.mul_bot]
  have hsx : ¬ s * x ≤ p := fun hle ↦ hspx <| le_bot_iff.mp <| by
    rw [mul_comm s p, mul_assoc]; exact (mul_le_mul_left' hle p).trans (by rw [← sq, hp2])
  have hs2x : ¬ s ^ 2 * x ≤ p := fun hle ↦ hne <| le_bot_iff.mp <| by
    rw [mul_comm (s ^ 2) p, mul_assoc]; exact (mul_le_mul_left' hle p).trans (by rw [← sq, hp2])
  have hind : ∀ m : ℕ, m < N → s * x ^ (N - m) ≤ p := by
    intro m; induction m with
    | zero =>
      intro _; rw [Nat.sub_zero]
      exact (mul_le_mul_left' hxN s).trans (by rw [Quantale.mul_bot]; exact bot_le)
    | succ m ih =>
      intro hm1
      have hprev : s * x ^ (N - (m + 1) + 1) ≤ p :=
        (show N - (m + 1) + 1 = N - m by omega) ▸ ih (Nat.lt_of_succ_lt hm1)
      let k := N - (m + 1)
      have hprod : (s * x) * (p ⊔ x ^ k) = s * p * x ⊔ s * x ^ (k + 1) := by
        rw [Quantale.mul_sup_distrib, mul_right_comm s x p, mul_assoc s x (x ^ k), ← pow_succ']
      have hab_ne : (s * x) * (p ⊔ x ^ k) ≠ ⊥ := fun h0 ↦
        hspx (le_bot_iff.mp (le_sup_left.trans_eq (hprod.symm.trans h0)))
      have hab_le : (s * x) * (p ⊔ x ^ k) ≤ p :=
        hprod.le.trans (sup_le ((mul_right_comm s p x).le.trans (mul_le_right (s * x) p)) hprev)
      rcases hmul (s * x) (p ⊔ x ^ k) hab_ne hab_le with hleft | hright
      · rw [← mul_assoc, ← sq] at hleft; exact absurd hleft hs2x
      · exact (mul_le_mul_left' le_sup_right s).trans hright
  have h1 := hind (N - 1) (by omega)
  rw [show N - (N - 1) = 1 by omega, pow_one] at h1; exact hsx h1

private lemma iic_eq_union_iff_or {α : Type*} [SemilatticeSup α] {a b c : α}
    (hb : b ≤ a) (hc : c ≤ a) :
    Set.Iic a = Set.Iic b ∪ Set.Iic c ↔ Set.Iic a = Set.Iic b ∨ Set.Iic a = Set.Iic c := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · rcases (heq ▸ sup_le hb hc : b ⊔ c ∈ Set.Iic b ∪ Set.Iic c) with hbc | hbc
    · exact Or.inl (heq.trans (Set.union_eq_left.mpr
        (Set.Iic_subset_Iic.mpr (le_sup_right.trans hbc))))
    · exact Or.inr (heq.trans (Set.union_eq_right.mpr
        (Set.Iic_subset_Iic.mpr (le_sup_left.trans hbc))))
  · rcases h with h | h <;> rw [h]
    · exact (Set.union_eq_left.mpr (h ▸ Set.Iic_subset_Iic.mpr hc)).symm
    · exact (Set.union_eq_right.mpr (h ▸ Set.Iic_subset_Iic.mpr hb)).symm

private lemma residual_le_residual_mul_left (p s x : L) :
    residual p s ≤ residual p (s * x) :=
  residual_mono_anti le_rfl (mul_le_left s x)

/-- Principal lower-set union criterion for weakly `S`-prime elements when `S` contains no zero
divisors. -/
theorem isWeaklySPrime_iff_Iic_residual_eq_union {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {p : L} (hdisj : ∀ t ∈ S, ¬ t ≤ p) :
    IsWeaklySPrime S p ↔
      ∃ s ∈ S, ∀ x : L, ¬ x ≤ residual p s →
        Set.Iic (residual p (s * x)) = Set.Iic (residual p s) ∪ Set.Iic (residual ⊥ x) := by
  constructor
  · intro hp; rw [isWeaklySPrime_iff] at hp; obtain ⟨_, _, s, hs, hmul⟩ := hp
    refine ⟨s, hs, fun x hx ↦ Set.Subset.antisymm (fun y hy ↦ ?_) (Set.union_subset
      (Set.Iic_subset_Iic.mpr (residual_le_residual_mul_left p s x))
      (Set.Iic_subset_Iic.mpr (residual_bot_le_residual_mul p s x)))⟩
    simp only [Set.mem_Iic, le_residual_iff] at hy
    by_cases hxy0 : x * y = ⊥
    · exact Or.inr (le_residual_iff.mpr (mul_comm y x ▸ hxy0.le))
    · have hsxy_ne : (s * x) * y ≠ ⊥ := by
        rw [mul_assoc]
        exact fun h0 ↦ Set.disjoint_left.mp hZ hs (isZeroDivisor_iff.mpr ⟨_, hxy0, h0⟩)
      rcases hmul (s * x) y hsxy_ne (mul_comm y (s * x) ▸ hy) with hs2x | hsy
      · rw [← mul_assoc, ← sq] at hs2x
        have hs2x_ne : s ^ 2 * x ≠ ⊥ := fun h0 ↦ Set.disjoint_left.mp hZ (hS.pow_mem hs 2)
          (isZeroDivisor_iff.mpr ⟨x, fun h ↦ hx (h ▸ bot_le), h0⟩)
        rcases hmul (s ^ 2) x hs2x_ne hs2x with hs3 | hsx
        · rw [← pow_succ'] at hs3; exact absurd hs3 (hdisj (s ^ 3) (hS.pow_mem hs 3))
        · exact absurd (le_residual_iff.mpr (mul_comm x s ▸ hsx)) hx
      · exact Or.inl (le_residual_iff.mpr (mul_comm y s ▸ hsy))
  · rintro ⟨s, hs, hIic⟩
    rw [isWeaklySPrime_iff, ← isProper_iff]
    refine ⟨hS.isProper_of_forall_not_le hdisj, hdisj, s, hs, fun a b hab0 hab ↦
      or_iff_not_imp_left.mpr fun hsa ↦ ?_⟩
    have ha : ¬ a ≤ residual p s := fun h ↦ hsa (mul_comm s a ▸ le_residual_iff.mp h)
    have hb_mem : b ∈ Set.Iic (residual p (s * a)) := le_residual_iff.mpr <|
      (mul_comm b (s * a) ▸ mul_assoc s a b).le.trans
        ((mul_le_mul_left' hab s).trans (mul_le_right s p))
    rw [hIic a ha] at hb_mem
    exact hb_mem.elim (fun hbs ↦ mul_comm s b ▸ le_residual_iff.mp hbs)
      (fun hba ↦ absurd (le_bot_iff.mp (mul_comm a b ▸ le_residual_iff.mp hba)) hab0)

/-- Principal lower-set disjunction criterion for weakly `S`-prime elements when `S` contains no
zero divisors. -/
theorem isWeaklySPrime_iff_Iic_residual_eq_or {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {p : L} (hdisj : ∀ t ∈ S, ¬ t ≤ p) :
    IsWeaklySPrime S p ↔
      ∃ s ∈ S, ∀ x : L, ¬ x ≤ residual p s →
        Set.Iic (residual p (s * x)) = Set.Iic (residual p s) ∨
          Set.Iic (residual p (s * x)) = Set.Iic (residual ⊥ x) := by
  rw [isWeaklySPrime_iff_Iic_residual_eq_union hS hZ hdisj]
  exact exists_congr fun s ↦ and_congr_right' (forall_congr' fun x ↦ imp_congr_right fun _ ↦
    iic_eq_union_iff_or (residual_le_residual_mul_left p s x) (residual_bot_le_residual_mul p s x))

/-- Three-way equivalence (`List.TFAE`) characterizing weakly `S`-prime elements via principal
lower sets `Set.Iic` of residuals when `S` contains no zero divisors. -/
theorem isWeaklySPrime_tfae_Iic_residual {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {p : L} (hdisj : ∀ t ∈ S, ¬ t ≤ p) :
    List.TFAE
      [IsWeaklySPrime S p,
       ∃ s ∈ S, ∀ x : L, ¬ x ≤ residual p s →
         Set.Iic (residual p (s * x)) = Set.Iic (residual p s) ∪ Set.Iic (residual ⊥ x),
       ∃ s ∈ S, ∀ x : L, ¬ x ≤ residual p s →
         Set.Iic (residual p (s * x)) = Set.Iic (residual p s) ∨
           Set.Iic (residual p (s * x)) = Set.Iic (residual ⊥ x)] := by
  tfae_have 1 ↔ 2 := isWeaklySPrime_iff_Iic_residual_eq_union hS hZ hdisj
  tfae_have 1 ↔ 3 := isWeaklySPrime_iff_Iic_residual_eq_or hS hZ hdisj
  tfae_finish

/-- Compact downset union criterion (`compactIic`) for weakly `S`-prime elements in a compactly
generated multiplicative lattice when `S` contains no zero divisors. -/
theorem isWeaklySPrime_iff_compactIic_residual_eq_union [IsCompactlyGenerated L] {S : Set L}
    (hS : IsMulClosed S) (hZ : Disjoint S {z : L | IsZeroDivisor z}) {p : L}
    (hdisj : ∀ t ∈ S, ¬ t ≤ p) :
    IsWeaklySPrime S p ↔
      ∃ s ∈ S, ∀ x : L, ¬ x ≤ residual p s →
        compactIic (residual p (s * x)) =
          compactIic (residual p s) ∪ compactIic (residual ⊥ x) := by
  rw [isWeaklySPrime_iff_Iic_residual_eq_union hS hZ hdisj]
  exact exists_congr fun s ↦ and_congr_right' (forall_congr' fun x ↦ imp_congr_right fun _ ↦
    (compactIic_eq_union_iff_iic (residual_le_residual_mul_left p s x)
      (residual_bot_le_residual_mul p s x)).symm)

/-- Compact downset disjunction criterion (`compactIic`) for weakly `S`-prime elements in a
compactly generated multiplicative lattice when `S` contains no zero divisors. -/
theorem isWeaklySPrime_iff_compactIic_residual_eq_or [IsCompactlyGenerated L] {S : Set L}
    (hS : IsMulClosed S) (hZ : Disjoint S {z : L | IsZeroDivisor z}) {p : L}
    (hdisj : ∀ t ∈ S, ¬ t ≤ p) :
    IsWeaklySPrime S p ↔
      ∃ s ∈ S, ∀ x : L, ¬ x ≤ residual p s →
        compactIic (residual p (s * x)) = compactIic (residual p s) ∨
          compactIic (residual p (s * x)) = compactIic (residual ⊥ x) := by
  rw [isWeaklySPrime_iff_compactIic_residual_eq_union hS hZ hdisj]
  exact exists_congr fun s ↦ and_congr_right' (forall_congr' fun x ↦ imp_congr_right fun _ ↦
    compactIic_eq_union_iff_or (residual_le_residual_mul_left p s x)
      (residual_bot_le_residual_mul p s x))

/-- Three-way equivalence (`List.TFAE`) characterizing weakly `S`-prime elements via compact
downsets `compactIic` of residuals when `S` contains no zero divisors. -/
theorem isWeaklySPrime_tfae_compactIic_residual [IsCompactlyGenerated L] {S : Set L}
    (hS : IsMulClosed S) (hZ : Disjoint S {z : L | IsZeroDivisor z}) {p : L}
    (hdisj : ∀ t ∈ S, ¬ t ≤ p) :
    List.TFAE
      [IsWeaklySPrime S p,
       ∃ s ∈ S, ∀ x : L, ¬ x ≤ residual p s →
         compactIic (residual p (s * x)) =
           compactIic (residual p s) ∪ compactIic (residual ⊥ x),
       ∃ s ∈ S, ∀ x : L, ¬ x ≤ residual p s →
         compactIic (residual p (s * x)) = compactIic (residual p s) ∨
           compactIic (residual p (s * x)) = compactIic (residual ⊥ x)] := by
  tfae_have 1 ↔ 2 := isWeaklySPrime_iff_compactIic_residual_eq_union hS hZ hdisj
  tfae_have 1 ↔ 3 := isWeaklySPrime_iff_compactIic_residual_eq_or hS hZ hdisj
  tfae_finish

/-- If `∀ t ∈ S, ¬ t ≤ p` and `residual p s` is weakly prime for some `s ∈ S`, then `p` is weakly
`S`-prime. -/
theorem isWeaklySPrime_of_isWeaklyPrime_residual {S : Set L} {p : L} (hdisj : ∀ t ∈ S, ¬ t ≤ p)
    {s : L} (hs : s ∈ S) (hres : IsWeaklyPrime (residual p s)) : IsWeaklySPrime S p := by
  rw [isWeaklyPrime_iff] at hres
  have hp_le : p ≤ residual p s := le_residual_iff.mpr (mul_le_left p s)
  rw [isWeaklySPrime_iff]
  exact ⟨hp_le.trans_lt hres.1, hdisj, s, hs, fun a b hab0 hab ↦
    (hres.2 a b hab0 (hab.trans hp_le)).imp (fun ha ↦ mul_comm s a ▸ le_residual_iff.mp ha)
      (fun hb ↦ mul_comm s b ▸ le_residual_iff.mp hb)⟩

/-- If `S` is multiplicatively closed and disjoint from zero divisors, then every weakly `S`-prime
element `p` admits `s ∈ S` such that `residual p s` is weakly prime. -/
theorem IsWeaklySPrime.exists_isWeaklyPrime_residual {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {p : L} (hp : IsWeaklySPrime S p) :
    ∃ s ∈ S, IsWeaklyPrime (residual p s) := by
  rw [isWeaklySPrime_iff] at hp; obtain ⟨_, hdisj, s, hs, hmul⟩ := hp
  refine ⟨s, hs, isWeaklyPrime_iff.mpr ⟨lt_top_iff_ne_top.mpr fun htop ↦
    hdisj s hs ((top_mul s).symm.le.trans (le_residual_iff.mp htop.symm.le)),
    fun c d hcd0 hcd ↦ ?_⟩⟩
  have hcds_le : (s * c) * d ≤ p :=
    (mul_assoc s c d).symm ▸ mul_comm s (c * d) ▸ le_residual_iff.mp hcd
  have hcds_ne : (s * c) * d ≠ ⊥ := by
    rw [mul_assoc]; exact fun h0 ↦ Set.disjoint_left.mp hZ hs (isZeroDivisor_iff.mpr ⟨_, hcd0, h0⟩)
  rcases hmul (s * c) d hcds_ne hcds_le with hs2c | hsd
  · rw [← mul_assoc, ← sq] at hs2c
    have hs2c_ne : s ^ 2 * c ≠ ⊥ := fun h0 ↦ Set.disjoint_left.mp hZ (hS.pow_mem hs 2)
      (isZeroDivisor_iff.mpr ⟨c, fun h ↦ hcd0 (by rw [h, Quantale.bot_mul]), h0⟩)
    rcases hmul (s ^ 2) c hs2c_ne hs2c with hs3 | hsc
    · rw [← pow_succ'] at hs3; exact absurd hs3 (hdisj (s ^ 3) (hS.pow_mem hs 3))
    · exact Or.inl (le_residual_iff.mpr (mul_comm c s ▸ hsc))
  · exact Or.inr (le_residual_iff.mpr (mul_comm d s ▸ hsd))

/-- When `S` is multiplicatively closed and disjoint from zero divisors, and `∀ t ∈ S, ¬ t ≤ p`,
`p` is weakly `S`-prime if and only if `residual p s` is weakly prime for some `s ∈ S`. -/
theorem isWeaklySPrime_iff_exists_isWeaklyPrime_residual {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {p : L} (hdisj : ∀ t ∈ S, ¬ t ≤ p) :
    IsWeaklySPrime S p ↔ ∃ s ∈ S, IsWeaklyPrime (residual p s) :=
  ⟨fun hp ↦ hp.exists_isWeaklyPrime_residual hS hZ,
    fun ⟨_, hs, hres⟩ ↦ isWeaklySPrime_of_isWeaklyPrime_residual hdisj hs hres⟩

end QuantaleNilradicalAndColon

/-! ### Cohen-Type Theorem for `S`-Noetherian `r`-Lattices -/

section SNoetherian

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
  [IsRLattice L]

private lemma exists_isSPrime_not_isSCompact {S : Set L} (hS : IsMulClosed S) {a₀ : L}
    (ha₀ : ¬ IsSCompact S a₀) : ∃ p : L, IsSPrime S p ∧ ¬ IsSCompact S p := by
  let F : Set L := {x : L | ¬ IsSCompact S x}
  have hF_disj : ∀ x ∈ F, ∀ t ∈ S, ¬ t ≤ x := fun x hx t ht htx ↦
    hx (isSCompact_iff.mpr ⟨t, hS.isCompactElement ht, t, ht, mul_le_left t x, htx⟩)
  have hchain : ∀ C ⊆ F, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ F, ∀ z ∈ C, z ≤ ub := by
    intro C hCF hC y hy; refine ⟨sSup C, fun hcomp ↦ ?_, fun z hz ↦ le_sSup hz⟩
    rw [isSCompact_iff] at hcomp; obtain ⟨b, hb_comp, s, hs, hs_le, hb_le⟩ := hcomp
    obtain ⟨c, hcC, hbc⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le b).mp hb_comp C ⟨y, hy⟩ hC.directedOn hb_le
    exact hCF hcC (isSCompact_iff.mpr
      ⟨b, hb_comp, s, hs, (mul_le_mul_left' (le_sSup hcC) s).trans hs_le, hbc⟩)
  obtain ⟨p, _, hpmax⟩ := zorn_le_nonempty₀ F hchain a₀ ha₀
  have hpF : p ∈ F := hpmax.prop
  have hp_disj : ∀ t ∈ S, ¬ t ≤ p := hF_disj p hpF
  have hp_prime : IsPrime p := by
    rw [isPrime_iff, ← isProper_iff]
    refine ⟨hS.isProper_of_forall_not_le hp_disj, fun x y hxy ↦ ?_⟩
    by_contra hnot; rw [not_or] at hnot; obtain ⟨hx, hy⟩ := hnot
    have hm_ex : ∃ m : L, IsPrincipalElem m ∧ m ≤ x ∧ ¬ m ≤ p := by
      by_contra hall; push Not at hall
      exact hx (IsPrincipalElemGenerated.eq_sSup_isPrincipalElem x ▸
        sSup_le fun m ⟨hm, hmx⟩ ↦ hall m hm hmx)
    obtain ⟨m, hm, hmx, hmp⟩ := hm_ex
    have hpm_comp : IsSCompact S (p ⊔ m) := by
      by_contra hpmF; exact hmp (le_sup_right.trans_eq (hpmax.eq_of_le hpmF le_sup_left).symm)
    have hres_comp : IsSCompact S (residual p m) := by
      by_contra hresF
      have heq := hpmax.eq_of_le hresF (le_residual_iff.mpr (mul_le_left p m))
      exact hy ((le_residual_iff.mpr (mul_comm y m ▸
        (mul_le_mul_right' hmx y).trans hxy)).trans_eq heq.symm)
    rw [isSCompact_iff] at hpm_comp hres_comp
    obtain ⟨c₁, hc₁_comp, s₁, hs₁, hs₁_le, hc₁_le⟩ := hpm_comp
    obtain ⟨c₂, hc₂_comp, s₂, hs₂, hs₂_le, hc₂_le⟩ := hres_comp
    let D' : Set L := (fun d ↦ d ⊔ m) '' {d : L | IsCompactElement d ∧ d ≤ p}
    have hD'_ne : D'.Nonempty := ⟨⊥ ⊔ m, ⊥, ⟨IsCompactElement.bot, bot_le⟩, rfl⟩
    have hD'_dir : DirectedOn (· ≤ ·) D' := by
      rintro _ ⟨d₁, ⟨hd₁c, hd₁p⟩, rfl⟩ _ ⟨d₂, ⟨hd₂c, hd₂p⟩, rfl⟩
      exact ⟨(d₁ ⊔ d₂) ⊔ m, ⟨d₁ ⊔ d₂, ⟨hd₁c.sup hd₂c, sup_le hd₁p hd₂p⟩, rfl⟩,
        sup_le_sup_right le_sup_left m, sup_le_sup_right le_sup_right m⟩
    have hc₁_D' : c₁ ≤ sSup D' := hc₁_le.trans (sup_le
      ((sSup_compact_le_eq p).symm.le.trans (sSup_le fun d hd ↦
        le_sup_left.trans (le_sSup ⟨d, hd, rfl⟩)))
      (le_sup_right.trans (le_sSup ⟨⊥, ⟨IsCompactElement.bot, bot_le⟩, rfl⟩)))
    obtain ⟨_, ⟨d, ⟨hd_comp, hdp⟩, rfl⟩, hc₁_dm⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le c₁).mp hc₁_comp D' hD'_ne hD'_dir hc₁_D'
    have hs₁p : s₁ * p ≤ d ⊔ m * residual p m := by
      have hinf : s₁ * p ≤ (d ⊔ m) ⊓ p :=
        le_inf (((mul_le_mul_left' le_sup_left s₁).trans hs₁_le).trans hc₁_dm) (mul_le_right s₁ p)
      rwa [sup_inf_assoc_of_le m hdp, inf_comm m p,
        (isPrincipalElem_iff.mp hm).1.inf_eq_mul_residual p] at hinf
    have hs₂s₁p : (s₂ * s₁) * p ≤ d ⊔ m * c₂ :=
      ((mul_assoc s₂ s₁ p).le.trans (mul_le_mul_left' hs₁p s₂)).trans <| by
        rw [Quantale.mul_sup_distrib, mul_left_comm s₂ m (residual p m)]
        exact sup_le_sup (mul_le_right s₂ d) (mul_le_mul_left' hs₂_le m)
    exact hpF (isSCompact_iff.mpr ⟨d ⊔ m * c₂,
      hd_comp.sup (IsCompactlyGeneratedMul.isCompactElement_mul
        (hm.isCompactElement IsRLattice.isCompactElement_top) hc₂_comp),
      s₂ * s₁, hS.mul_mem hs₂ hs₁, hs₂s₁p,
      sup_le hdp ((mul_le_mul_left' hc₂_le m).trans (mul_residual_le p m))⟩)
  exact ⟨p, isSPrime_of_isPrime hS.one_mem hp_prime hp_disj, hpF⟩

/-- An `r`-lattice `L` is `S`-Noetherian (for a multiplicatively closed subset `S`) if and only if
every `S`-prime element of `L` is `S`-compact. -/
theorem isSNoetherian_iff_forall_isSPrime {S : Set L} (hS : IsMulClosed S) :
    IsSNoetherian S ↔ ∀ p : L, IsSPrime S p → IsSCompact S p := by
  rw [isSNoetherian_iff]
  refine ⟨fun h p _ ↦ h p, fun h a ↦ ?_⟩
  by_contra ha; obtain ⟨p, hp, hp_not⟩ := exists_isSPrime_not_isSCompact hS ha
  exact hp_not (h p hp)

/-- An `r`-lattice `L` is `S`-Noetherian (for a multiplicatively closed subset `S`) if and only if
every weakly `S`-prime element of `L` is `S`-compact. -/
theorem isSNoetherian_iff_forall_isWeaklySPrime {S : Set L} (hS : IsMulClosed S) :
    IsSNoetherian S ↔ ∀ p : L, IsWeaklySPrime S p → IsSCompact S p :=
  ⟨fun h p _ ↦ isSNoetherian_iff.mp h p,
    fun h ↦ (isSNoetherian_iff_forall_isSPrime hS).mpr fun p hp ↦ h p hp.isWeaklySPrime⟩

/-- **Cohen-type theorem for `S`-Noetherian `r`-lattices.** For a multiplicatively closed subset `S`
of an `r`-lattice `L`, `IsSNoetherian S`, `S`-compactness of all weakly `S`-prime elements, and
`S`-compactness of all `S`-prime elements are equivalent (`List.TFAE`). -/
theorem isSNoetherian_tfae {S : Set L} (hS : IsMulClosed S) :
    List.TFAE
      [IsSNoetherian S,
       ∀ p : L, IsWeaklySPrime S p → IsSCompact S p,
       ∀ p : L, IsSPrime S p → IsSCompact S p] := by
  tfae_have 1 ↔ 2 := isSNoetherian_iff_forall_isWeaklySPrime hS
  tfae_have 1 ↔ 3 := isSNoetherian_iff_forall_isSPrime hS
  tfae_finish

end SNoetherian

end Papers.arxiv_2606_11932
