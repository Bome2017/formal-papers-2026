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

/-!
# Weakly $S$-Primary Elements in Multiplicative Lattices: Core Theory

This module formalizes the first half of Section 5 (*Weakly $S$-primary elements*) of
`arXiv:2606.11932v1` (*On $S$-prime and $S$-primary elements in multiplicative lattices* by Sachin
Sarode, Chetan Patil, and Vinayak Joshi), together with the ring-ideal correspondence announced in
the Abstract and Introduction, inside `namespace Papers.arxiv_2606_11932`:

1. **Hierarchy and `ZMod` ideal benchmarks**: transfer from weakly primary to weakly $S$-primary
   elements (`IsWeaklyPrimary.isWeaklySPrimary`) and separating examples in `Ideal (ZMod 24)`,
   `Ideal (ZMod 10)`, and `Ideal (ZMod 12)`.
2. **Ring-ideal bridge (`RingIdeal`)**: the Celikel--Khashan ideal-product characterization
   (`RingIdeal.isWeaklySPrimary_iff_forall_ideal_mul`) and the principal-ideal dictionary
   (`RingIdeal.isWeaklySPrimary_iff_principalSet`,
   `RingIdeal.isWeaklySPrimary_principalSet_of_isWeaklySPrimary`).
3. **Square-zero dichotomy and nilpotency**: upgrade to $S$-primariness when `q ^ 2 ≠ ⊥`, radical
   collapse `radical q = radical ⊥`, the reduced-lattice dichotomy, and `q * p = p → p = ⊥`.
4. **Residual and colon criteria**: characterization via `residual q a = residual ⊥ a ∨
   residual q a ≤ residual q s`, `Set.Iic` and `compactIic` downset union/disjunction equivalences
   (`List.TFAE`), and residual transfer between `IsWeaklySPrimary S q` and
   `IsWeaklyPrimary (residual q s)`.

## Main declarations

- Hierarchy and `ZMod` benchmarks: `IsWeaklyPrimary.isWeaklySPrimary`,
  `isMulClosed_example5_4_zmod24`, `isWeaklySPrimary_span_six_zmod24`,
  `not_isWeaklyPrimary_span_six_zmod24`, `isWeaklySPrimary_bot_zmod10`,
  `not_isSPrimary_bot_zmod10`, `isMulClosed_example5_4_zmod12_one_three`,
  `isWeaklySPrimary_span_four_zmod12`, `not_isWeaklySPrime_span_four_zmod12`.
- Ring-ideal bridge (`RingIdeal`): `RingIdeal.isWeaklySPrimary_iff_forall_ideal_mul`,
  `RingIdeal.isWeaklySPrimary_iff_principalSet`,
  `RingIdeal.isWeaklySPrimary_principalSet_of_isWeaklySPrimary`.
- Nilpotency and reduced dichotomy: `IsWeaklySPrimary.isSPrimary_of_sq_ne_bot`,
  `IsWeaklySPrimary.sq_eq_bot_of_not_isSPrimary`,
  `IsWeaklySPrimary.radical_eq_radical_bot_of_not_isSPrimary`,
  `IsWeaklySPrimary.eq_bot_or_isSPrimary_of_isReduced`,
  `IsWeaklySPrimary.eq_bot_of_mul_eq_right_of_not_isSPrimary`.
- Residual and downset criteria: `isWeaklySPrimary_iff_residual_eq_or_le`,
  `isWeaklySPrimary_iff_Iic_residual_eq_union`, `isWeaklySPrimary_iff_Iic_residual_eq_or`,
  `isWeaklySPrimary_tfae_Iic_residual`, `isWeaklySPrimary_iff_compactIic_residual_eq_union`,
  `isWeaklySPrimary_iff_compactIic_residual_eq_or`, `isWeaklySPrimary_tfae_compactIic_residual`,
  `isWeaklySPrimary_of_isWeaklyPrimary_residual`,
  `IsWeaklySPrimary.exists_isWeaklyPrimary_residual`,
  `isWeaklySPrimary_iff_exists_isWeaklyPrimary_residual`.

## Source correspondence

Corresponds to `On_S-prime_and_S-primary_elements_10June_2026.tex` (`arXiv:2606.11932v1`),
Abstract (line 93), Introduction (line 114), and Section 5 (lines 731--867):
- Observation 5.3(1) (line 746): `IsWeaklyPrimary.isWeaklySPrimary`.
- Example 5.4(1)--(3) (lines 757--765): `ZMod 24`, `ZMod 10`, and `ZMod 12` benchmarks.
- Theorems `\label{T5.5}` (lines 771--779) and (lines 783--788): `RingIdeal` characterizations.
- Proposition `\label{P5.7}` (`\label{P5.7.1}`--`\label{P5.7.3}`, lines 791--806) and Corollary
  (lines 809--814): `IsWeaklySPrimary` square-zero, radical, reduced, and absorption results.
- Theorems (lines 816--848): `isWeaklySPrimary_iff_residual_eq_or_le` and `Set.Iic`/`compactIic`
  residual `TFAE` characterizations.
- Proposition (lines 851--866): `isWeaklySPrimary_of_isWeaklyPrimary_residual`,
  `IsWeaklySPrimary.exists_isWeaklyPrimary_residual`,
  `isWeaklySPrimary_iff_exists_isWeaklyPrimary_residual`.

## Formalization Notes

Minor typographical slips and redundant hypotheses in Section 5 (lines 731--867):
- Line 784 writes "$S$ be a multiplicatively closed subset of $R$ disjoint from $S$" for
  disjointness from $Q$ ($Q \cap S = \emptyset$, already built into `RingIdeal.IsWeaklySPrimary`,
  which automatically gives $(0 : R) \notin S$).
- Lines 837, 839 repeat "for some $s \in S$", and line 847 concludes "weakly primary" for
  "weakly $S$-primary".
- Line 855 assumes $q \neq 0$, whereas the proof holds for all $q$ including $q = \bot$;
  `IsWeaklySPrimary.exists_isWeaklyPrimary_residual` omits `q ≠ ⊥`.
-/

public section

namespace Papers.arxiv_2606_11932

open MultiplicativeLattice
open scoped MultiplicativeLattice

/-! ### Hierarchy and Concrete `ZMod` Ideal Benchmarks -/

/-- Every weakly primary element `q` satisfying `∀ t ∈ S, ¬ t ≤ q` is weakly `S`-primary whenever
`(1 : L) ∈ S`. -/
theorem IsWeaklyPrimary.isWeaklySPrimary {L : Type*} [CommMonoid L] [CompleteLattice L]
    {S : Set L} (h1 : (1 : L) ∈ S) {q : L} (hq : IsWeaklyPrimary q)
    (hdisj : ∀ t ∈ S, ¬ t ≤ q) : IsWeaklySPrimary S q := by
  rw [isWeaklyPrimary_iff] at hq; rw [isWeaklySPrimary_iff]
  exact ⟨hq.1, hdisj, 1, h1, by simpa using hq.2⟩

section ZModBenchmarks

private lemma span_sixteen_eq_span_eight_zmod24 :
    Ideal.span {(16 : ZMod 24)} = Ideal.span {(8 : ZMod 24)} :=
  le_antisymm
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨2, by decide⟩))
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨2, by decide⟩))

private lemma span_mem_example5_4_of_eq {x : ZMod 24}
    (hx : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 16) :
    Ideal.span {x} ∈ ({Ideal.span {(1 : ZMod 24)}, Ideal.span {2}, Ideal.span {4},
      Ideal.span {8}} : Set (Ideal (ZMod 24))) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
      exact Or.inr (Or.inr (Or.inr rfl)) |
      exact Or.inr (Or.inr (Or.inr span_sixteen_eq_span_eight_zmod24))

/-- In `Ideal (ZMod 24)`, the set `{(1), (2), (4), (8)}` of principal ideals is multiplicatively
closed. -/
theorem isMulClosed_example5_4_zmod24 :
    IsMulClosed ({Ideal.span {(1 : ZMod 24)}, Ideal.span {2}, Ideal.span {4}, Ideal.span {8}} :
      Set (Ideal (ZMod 24))) := by
  rw [isMulClosed_iff]
  refine ⟨?_, Or.inl (by simp), ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl | rfl) <;>
      exact (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton _)
  · rintro (h | h | h | h) <;>
      exact absurd (Ideal.span_singleton_eq_bot.mp h.symm) (by decide)
  · rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      rw [Ideal.span_singleton_mul_span_singleton] <;>
      apply span_mem_example5_4_of_eq <;> decide

private lemma zmod3_noZeroDiv : ∀ u v : ZMod 3, u * v = 0 → u ≠ 0 → v = 0 := by decide

private lemma four_mul_eq_zero_of_mem_span_six_zmod24 {x : ZMod 24}
    (hx : x ∈ Ideal.span {(6 : ZMod 24)}) : (4 : ZMod 24) * x = 0 := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have h24 : (24 : ZMod 24) = 0 := by decide
  calc (4 : ZMod 24) * (6 * k) = (24 : ZMod 24) * k := by ring
    _ = 0 := by rw [h24, zero_mul]

private lemma cast_zmod3_eq_zero_of_mem_span_six_zmod24 {x : ZMod 24}
    (hx : x ∈ Ideal.span {(6 : ZMod 24)}) :
    ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3) x = 0 := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have h6 : ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3) 6 = 0 := by decide
  rw [map_mul, h6, zero_mul]

private lemma eight_mul_eq_zero_of_cast_zmod3_eq_zero :
    ∀ x : ZMod 24, ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3) x = 0 → (8 : ZMod 24) * x = 0 := by
  decide

/-- In `Ideal (ZMod 24)` with `S = {(1), (2), (4), (8)}`, the principal ideal `(6)` is weakly
`S`-primary. -/
theorem isWeaklySPrimary_span_six_zmod24 :
    IsWeaklySPrimary
      ({Ideal.span {(1 : ZMod 24)}, Ideal.span {2}, Ideal.span {4}, Ideal.span {8}} :
        Set (Ideal (ZMod 24)))
      (Ideal.span {(6 : ZMod 24)}) := by
  let q : Ideal (ZMod 24) := Ideal.span {(6 : ZMod 24)}
  have hdisj : ∀ t ∈ ({Ideal.span {(1 : ZMod 24)}, Ideal.span {2}, Ideal.span {4},
      Ideal.span {8}} : Set (Ideal (ZMod 24))), ¬ t ≤ q := by
    rintro _ (rfl | rfl | rfl | rfl) hle <;>
      exact absurd (four_mul_eq_zero_of_mem_span_six_zmod24
        ((Ideal.span_singleton_le_iff_mem q).mp hle)) (by decide)
  rw [isWeaklySPrimary_iff, ← isProper_iff]
  refine ⟨isMulClosed_example5_4_zmod24.isProper_of_forall_not_le hdisj, hdisj,
    Ideal.span {(8 : ZMod 24)}, Or.inr (Or.inr (Or.inr (Set.mem_singleton _))), fun I J _ hIJ ↦ ?_⟩
  let f : ZMod 24 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3)
  by_cases hI : ∀ a ∈ I, f a = 0
  · refine Or.inl (le_trans (Ideal.span_singleton_mul_le_iff.mpr fun a ha ↦ ?_) bot_le)
    rw [Submodule.mem_bot]; exact eight_mul_eq_zero_of_cast_zmod3_eq_zero a (hI a ha)
  · push Not at hI; obtain ⟨a, haI, hfa⟩ := hI
    refine Or.inr (le_trans (Ideal.span_singleton_mul_le_iff.mpr fun b hbJ ↦ ?_) bot_le)
    rw [Submodule.mem_bot]
    have hab : f a * f b = 0 := (map_mul f a b).symm.trans
      (cast_zmod3_eq_zero_of_mem_span_six_zmod24 (hIJ (Ideal.mul_mem_mul haI hbJ)))
    exact eight_mul_eq_zero_of_cast_zmod3_eq_zero b (zmod3_noZeroDiv (f a) (f b) hab hfa)

/-- In `Ideal (ZMod 24)`, `(6)` is not weakly primary (`(2) * (3) = (6) ≠ ⊥` while `(2) ≰ (6)` and
`(3) ≰ √(6)`). -/
theorem not_isWeaklyPrimary_span_six_zmod24 : ¬ IsWeaklyPrimary (Ideal.span {(6 : ZMod 24)}) := by
  rw [isWeaklyPrimary_iff]; rintro ⟨_, hmul⟩
  let q : Ideal (ZMod 24) := Ideal.span {(6 : ZMod 24)}
  have hprod : Ideal.span {(2 : ZMod 24)} * Ideal.span {(3 : ZMod 24)} = q := by
    rw [Ideal.span_singleton_mul_span_singleton]; rfl
  have hne : Ideal.span {(2 : ZMod 24)} * Ideal.span {(3 : ZMod 24)} ≠ ⊥ :=
    hprod.symm ▸ fun hbot ↦ absurd (Ideal.span_singleton_eq_bot.mp hbot) (by decide)
  rcases hmul _ _ hne hprod.le with h2 | h3
  · exact absurd (four_mul_eq_zero_of_mem_span_six_zmod24
      ((Ideal.span_singleton_le_iff_mem q).mp h2)) (by decide)
  · rw [radical_ideal_eq, Ideal.span_singleton_le_iff_mem] at h3
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h3
    have h4 := four_mul_eq_zero_of_mem_span_six_zmod24 hn
    have hpow : ∀ m : ℕ, (4 : ZMod 24) * (3 : ZMod 24) ^ (m + 1) = 12 := fun m ↦ by
      induction m with | zero => decide | succ k ih => rw [pow_succ, ← mul_assoc, ih]; decide
    rcases n with _ | m <;>
      [exact absurd h4 (by decide); exact absurd (hpow m ▸ h4) (by decide)]

/-- In `Ideal (ZMod 10)` with `S = {(1)}`, the zero ideal `⊥` is weakly `S`-primary. -/
theorem isWeaklySPrimary_bot_zmod10 :
    IsWeaklySPrimary ({(1 : Ideal (ZMod 10))} : Set (Ideal (ZMod 10))) (⊥ : Ideal (ZMod 10)) := by
  have : Nontrivial (Ideal (ZMod 10)) := ⟨⟨⊥, ⊤, fun h ↦ absurd ((Submodule.mem_bot (ZMod 10)).mp
    (by rw [h]; exact Submodule.mem_top : (1 : ZMod 10) ∈ ⊥)) (by decide)⟩⟩
  exact isWeaklySPrimary_singleton_one_iff.mpr isWeaklyPrimary_bot

/-- In `Ideal (ZMod 10)` with `S = {(1)}`, the zero ideal `⊥` is not `S`-primary (`2 * 5 = 0` while
`2 ≠ 0` and `5 ^ n ≠ 0` for all `n : ℕ`). -/
theorem not_isSPrimary_bot_zmod10 :
    ¬ IsSPrimary ({(1 : Ideal (ZMod 10))} : Set (Ideal (ZMod 10))) (⊥ : Ideal (ZMod 10)) := by
  rw [isSPrimary_singleton_one_iff, isPrimary_ideal_iff, Ideal.isPrimary_iff]; rintro ⟨_, hprim⟩
  have hmul : (2 : ZMod 10) * 5 ∈ (⊥ : Ideal (ZMod 10)) := by rw [Submodule.mem_bot]; decide
  rcases hprim hmul with h2 | h5
  · rw [Submodule.mem_bot] at h2; exact absurd h2 (by decide)
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h5; rw [Submodule.mem_bot] at hn
    have hpow : ∀ m : ℕ, (5 : ZMod 10) ^ (m + 1) = 5 := fun m ↦ by
      induction m with | zero => decide | succ k ih => rw [pow_succ, ih]; decide
    rcases n with _ | m <;>
      [exact absurd hn (by decide); exact absurd (hpow m ▸ hn) (by decide)]

/-- In `Ideal (ZMod 12)`, the set `{(1), (3)}` is multiplicatively closed. -/
theorem isMulClosed_example5_4_zmod12_one_three :
    IsMulClosed ({(1 : Ideal (ZMod 12)), Ideal.span {(3 : ZMod 12)}} : Set (Ideal (ZMod 12))) := by
  rw [isMulClosed_iff]
  refine ⟨?_, Or.inl rfl, ?_, ?_⟩
  · rintro _ (rfl | rfl)
    · rw [Ideal.one_eq_top]; exact Ideal.isCompactElement_top
    · exact (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton _)
  · rintro (h | h)
    · rw [Ideal.one_eq_top, ← Ideal.span_singleton_one] at h
      exact absurd (Ideal.span_singleton_eq_bot.mp h.symm) (by decide)
    · exact absurd (Ideal.span_singleton_eq_bot.mp h.symm) (by decide)
  · rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · rw [Ideal.span_singleton_mul_span_singleton]
      refine Or.inr (le_antisymm ?_ ?_) <;>
        exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨3, by decide⟩)

private lemma three_mul_eq_zero_of_mem_span_four_zmod12 {x : ZMod 12}
    (hx : x ∈ Ideal.span {(4 : ZMod 12)}) : (3 : ZMod 12) * x = 0 := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
  have h12 : (12 : ZMod 12) = 0 := by decide
  calc (3 : ZMod 12) * (4 * k) = (12 : ZMod 12) * k := by ring
    _ = 0 := by rw [h12, zero_mul]

private lemma sq_eq_four_mul_of_three_mul_mul_eq_zero_zmod12 :
    ∀ a b : ZMod 12, (3 : ZMod 12) * (a * b) = 0 → (3 : ZMod 12) * a ≠ 0 →
      ∃ k : ZMod 12, b ^ 2 = 4 * k := by decide

/-- In `Ideal (ZMod 12)` with `S = {(1), (3)}`, the principal ideal `(4)` is weakly `S`-primary. -/
theorem isWeaklySPrimary_span_four_zmod12 :
    IsWeaklySPrimary ({(1 : Ideal (ZMod 12)), Ideal.span {(3 : ZMod 12)}} : Set (Ideal (ZMod 12)))
      (Ideal.span {(4 : ZMod 12)}) := by
  let q : Ideal (ZMod 12) := Ideal.span {(4 : ZMod 12)}
  have hprim : IsPrimary q := isPrimary_ideal_iff.mpr <| Ideal.isPrimary_iff.mpr
    ⟨fun htop ↦ absurd (three_mul_eq_zero_of_mem_span_four_zmod12
        (by rw [htop]; exact Submodule.mem_top : (1 : ZMod 12) ∈ q)) (by decide),
     fun {a b} hab ↦ by
      by_cases ha : a ∈ q
      · exact Or.inl ha
      · have ha3 : (3 : ZMod 12) * a ≠ 0 := fun h0 ↦ ha (Ideal.mem_span_singleton.mpr
          ((show ∀ x : ZMod 12, (3 : ZMod 12) * x = 0 → ∃ k, x = 4 * k by decide) a h0))
        obtain ⟨k, hk⟩ := sq_eq_four_mul_of_three_mul_mul_eq_zero_zmod12 a b
          (three_mul_eq_zero_of_mem_span_four_zmod12 hab) ha3
        exact Or.inr (Ideal.mem_radical_iff.mpr ⟨2, Ideal.mem_span_singleton.mpr ⟨k, hk⟩⟩)⟩
  have hdisj : ∀ t ∈ ({(1 : Ideal (ZMod 12)), Ideal.span {(3 : ZMod 12)}} :
      Set (Ideal (ZMod 12))), ¬ t ≤ q := by
    rintro _ (rfl | rfl) hle
    · rw [Ideal.one_eq_top] at hle
      exact absurd (three_mul_eq_zero_of_mem_span_four_zmod12
        (hle (Submodule.mem_top : (1 : ZMod 12) ∈ ⊤))) (by decide)
    · exact absurd (three_mul_eq_zero_of_mem_span_four_zmod12
        ((Ideal.span_singleton_le_iff_mem q).mp hle)) (by decide)
  exact IsWeaklyPrimary.isWeaklySPrimary (Or.inl rfl) hprim.isWeaklyPrimary hdisj

/-- In `Ideal (ZMod 12)` with `S = {(1), (3)}`, `(4)` is not weakly `S`-prime, witnessing that a
weakly `S`-primary element need not be weakly `S`-prime. -/
theorem not_isWeaklySPrime_span_four_zmod12 :
    ¬ IsWeaklySPrime
        ({(1 : Ideal (ZMod 12)), Ideal.span {(3 : ZMod 12)}} : Set (Ideal (ZMod 12)))
        (Ideal.span {(4 : ZMod 12)}) := by
  rw [isWeaklySPrime_iff]; rintro ⟨_, _, s, hs, hmul⟩
  let q : Ideal (ZMod 12) := Ideal.span {(4 : ZMod 12)}
  have hprod : Ideal.span {(2 : ZMod 12)} * Ideal.span {(2 : ZMod 12)} = q := by
    rw [Ideal.span_singleton_mul_span_singleton]; rfl
  have hne : Ideal.span {(2 : ZMod 12)} * Ideal.span {(2 : ZMod 12)} ≠ ⊥ :=
    hprod.symm ▸ fun hbot ↦ absurd (Ideal.span_singleton_eq_bot.mp hbot) (by decide)
  have hle : s * Ideal.span {(2 : ZMod 12)} ≤ q := (hmul _ _ hne hprod.le).elim id id
  have h2q : Ideal.span {(2 : ZMod 12)} ≤ q ∨ Ideal.span {(6 : ZMod 12)} ≤ q := by
    rcases hs with rfl | rfl
    · exact Or.inl (by simpa using hle)
    · exact Or.inr (by rw [Ideal.span_singleton_mul_span_singleton] at hle; exact hle)
  rcases h2q with h | h <;>
    exact absurd (three_mul_eq_zero_of_mem_span_four_zmod12
      ((Ideal.span_singleton_le_iff_mem q).mp h)) (by decide)

end ZModBenchmarks

/-! ### Ring-Ideal Correspondence (`RingIdeal`) -/

namespace RingIdeal

variable {R : Type*} [CommRing R]

/-- **Celikel--Khashan ideal-product characterization of weakly `S`-primary ideals.** An ideal `I`
of a commutative ring `R` disjoint from `S` is weakly `S`-primary if and only if there exists
`s ∈ S` such that whenever `J * K ≠ ⊥` and `J * K ≤ I` for ideals `J, K` of `R`, either
`Ideal.span {s} * J ≤ I.radical` or `Ideal.span {s} * K ≤ I`. -/
theorem isWeaklySPrimary_iff_forall_ideal_mul {S : Set R} {I : _root_.Ideal R}
    (hdisj : Disjoint (I : Set R) S) :
    RingIdeal.IsWeaklySPrimary S I ↔
      ∃ s ∈ S, ∀ J K : _root_.Ideal R, J * K ≠ ⊥ → J * K ≤ I →
        _root_.Ideal.span {s} * J ≤ I.radical ∨ _root_.Ideal.span {s} * K ≤ I := by
  rw [RingIdeal.isWeaklySPrimary_iff_symm]
  refine ⟨fun ⟨_, s, hs, hmul⟩ ↦ ⟨s, hs, fun J K hJK_ne hJK_le ↦ ?_⟩,
    fun ⟨s, hs, hmul⟩ ↦ ⟨hdisj, s, hs, fun a b hne hab ↦ ?_⟩⟩
  · by_contra hnot; push Not at hnot
    rw [_root_.Ideal.span_singleton_mul_le_iff, _root_.Ideal.span_singleton_mul_le_iff] at hnot
    push Not at hnot
    obtain ⟨⟨a₀, ha₀J, ha₀⟩, ⟨b₀, hb₀K, hb₀⟩⟩ := hnot
    have stepA : ∀ a ∈ J, s * a ∉ I.radical → ∀ y ∈ K, a * y = 0 := fun a haJ ha y hyK ↦ by
      have hab₀ : a * b₀ = 0 := by
        by_contra hne0
        exact (hmul a b₀ hne0 (hJK_le (_root_.Ideal.mul_mem_mul haJ hb₀K))).elim ha hb₀
      by_contra hay
      have hsy : s * y ∈ I :=
        (hmul a y hay (hJK_le (_root_.Ideal.mul_mem_mul haJ hyK))).resolve_left ha
      have hsyb₀ : s * (y + b₀) ∉ I := fun hmem ↦ by
        rw [mul_add] at hmem
        exact hb₀ (add_sub_cancel_left (s * y) (s * b₀) ▸ I.sub_mem hmem hsy)
      have hayb₀ : a * (y + b₀) = 0 := by
        by_contra hne1
        exact (hmul a (y + b₀) hne1
          (hJK_le (_root_.Ideal.mul_mem_mul haJ (K.add_mem hyK hb₀K)))).elim ha hsyb₀
      rw [mul_add, hab₀, add_zero] at hayb₀; exact hay hayb₀
    refine hJK_ne (le_bot_iff.mp (_root_.Ideal.mul_le.mpr fun x hxJ y hyK ↦ ?_))
    rw [Submodule.mem_bot]
    by_cases hsx : s * x ∈ I.radical
    · have hsxa₀ : s * (x + a₀) ∉ I.radical := fun hmem ↦ by
        rw [mul_add] at hmem
        exact ha₀ (add_sub_cancel_left (s * x) (s * a₀) ▸ I.radical.sub_mem hmem hsx)
      have hsum : (x + a₀) * y = 0 := stepA (x + a₀) (J.add_mem hxJ ha₀J) hsxa₀ y hyK
      rw [add_mul, stepA a₀ ha₀J ha₀ y hyK, add_zero] at hsum; exact hsum
    · exact stepA x hxJ hsx y hyK
  · have hJK_ne : _root_.Ideal.span {a} * _root_.Ideal.span {b} ≠ ⊥ := by
      rw [_root_.Ideal.span_singleton_mul_span_singleton]
      exact fun hbot ↦ hne (_root_.Ideal.span_singleton_eq_bot.mp hbot)
    have hJK_le : _root_.Ideal.span {a} * _root_.Ideal.span {b} ≤ I := by
      rw [_root_.Ideal.span_singleton_mul_span_singleton, _root_.Ideal.span_singleton_le_iff_mem]
      exact hab
    exact (hmul (_root_.Ideal.span {a}) (_root_.Ideal.span {b}) hJK_ne hJK_le).imp
      (by rw [_root_.Ideal.span_singleton_mul_span_singleton,
            _root_.Ideal.span_singleton_le_iff_mem]; exact id)
      (by rw [_root_.Ideal.span_singleton_mul_span_singleton,
            _root_.Ideal.span_singleton_le_iff_mem]; exact id)

/-- Over any commutative ring `R` and submonoid `S` of `R`, an ideal `Q` is weakly `S`-primary if
and only if `Q` is a weakly `(principalSet S)`-primary element of `Ideal R`. -/
theorem isWeaklySPrimary_iff_principalSet (S : Submonoid R) (Q : _root_.Ideal R) :
    RingIdeal.IsWeaklySPrimary (S : Set R) Q ↔
      Papers.arxiv_2606_11932.IsWeaklySPrimary (principalSet (S : Set R)) Q := by
  constructor
  · intro hQ
    have hdisj : Disjoint (Q : Set R) (S : Set R) := (RingIdeal.isWeaklySPrimary_iff.mp hQ).1
    have hproper : IsProper Q := isProper_ideal_iff.mpr fun htop ↦
      Set.disjoint_left.mp hdisj (by rw [htop]; exact Submodule.mem_top) S.one_mem
    obtain ⟨s, hs, hmul⟩ := (isWeaklySPrimary_iff_forall_ideal_mul hdisj).mp hQ
    refine Papers.arxiv_2606_11932.isWeaklySPrimary_iff_symm.mpr
      ⟨hproper, forall_not_le_principalSet_iff.mpr hdisj, _root_.Ideal.span {s},
        span_singleton_mem_principalSet hs, fun J K hne hle ↦ ?_⟩
    rw [radical_ideal_eq]; exact hmul J K hne hle
  · intro hQ
    obtain ⟨_, hnot_le, _, hw, hmul⟩ :=
      Papers.arxiv_2606_11932.isWeaklySPrimary_iff_symm.mp hQ
    obtain ⟨s, hs, rfl⟩ := mem_principalSet_iff.mp hw
    refine (isWeaklySPrimary_iff_forall_ideal_mul
      (forall_not_le_principalSet_iff.mp hnot_le)).mpr ⟨s, hs, fun J K hne hle ↦ ?_⟩
    simpa [radical_ideal_eq] using hmul J K hne hle

/-- Every weakly `S`-primary ideal `Q` of a commutative ring `R` for a submonoid `S` (so `Q` is
disjoint from `S`, correcting the source phrase "$S$ ... disjoint from $S$") is a weakly
`(principalSet S)`-primary element of `Ideal R` (where `principalSet (S : Set R)` is
multiplicatively closed by `isMulClosed_principalSet` since `(0 : R) ∉ (S : Set R)`). -/
theorem isWeaklySPrimary_principalSet_of_isWeaklySPrimary (S : Submonoid R) {Q : _root_.Ideal R}
    (hQ : RingIdeal.IsWeaklySPrimary (S : Set R) Q) :
    Papers.arxiv_2606_11932.IsWeaklySPrimary (principalSet (S : Set R)) Q :=
  (isWeaklySPrimary_iff_principalSet S Q).mp hQ

end RingIdeal

/-! ### Square-Zero Dichotomy and Nilpotency -/

section NilpotencyAndReduced

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Every weakly `S`-primary element `q` with `q ^ 2 ≠ ⊥` is `S`-primary. -/
theorem IsWeaklySPrimary.isSPrimary_of_sq_ne_bot {S : Set L} {q : L}
    (hq : IsWeaklySPrimary S q) (hq2 : q ^ 2 ≠ ⊥) : IsSPrimary S q := by
  rw [isWeaklySPrimary_iff] at hq; rw [isSPrimary_iff]
  obtain ⟨hq_prop, hdisj, s, hs, hmul⟩ := hq
  refine ⟨hq_prop, hdisj, s, hs, fun c d hcd ↦ ?_⟩
  by_cases hne : c * d = ⊥
  · by_cases hcq : c * q = ⊥
    · by_cases hqd : q * d = ⊥
      · have hsup : (c ⊔ q) * (d ⊔ q) = q ^ 2 := by
          rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib,
            hne, hcq, hqd, sq, bot_sup_eq, bot_sup_eq, bot_sup_eq]
        have hle : (c ⊔ q) * (d ⊔ q) ≤ q := hsup.le.trans (pow_le_self q (by decide : 0 < 2))
        exact (hmul (c ⊔ q) (d ⊔ q) (hsup.symm ▸ hq2) hle).imp
          ((mul_le_mul_left' le_sup_left s).trans) ((mul_le_mul_left' le_sup_left s).trans)
      · have hsup : (c ⊔ q) * d = q * d := by rw [Quantale.sup_mul_distrib, hne, bot_sup_eq]
        exact (hmul (c ⊔ q) d (hsup.symm ▸ hqd) (hsup.le.trans (mul_le_left q d))).imp
          ((mul_le_mul_left' le_sup_left s).trans) id
    · have hsup : c * (d ⊔ q) = c * q := by rw [Quantale.mul_sup_distrib, hne, bot_sup_eq]
      exact (hmul c (d ⊔ q) (hsup.symm ▸ hcq) (hsup.le.trans (mul_le_right c q))).imp
        id ((mul_le_mul_left' le_sup_left s).trans)
  · exact hmul c d hne hcd

/-- If `q` is weakly `S`-primary and not `S`-primary, then `q ^ 2 = ⊥`. -/
theorem IsWeaklySPrimary.sq_eq_bot_of_not_isSPrimary {S : Set L} {q : L}
    (hq : IsWeaklySPrimary S q) (hnot : ¬ IsSPrimary S q) : q ^ 2 = ⊥ := by
  by_contra hne; exact hnot (hq.isSPrimary_of_sq_ne_bot hne)

/-- If `q` is weakly `S`-primary and not `S`-primary, then `radical q = radical ⊥`. -/
theorem IsWeaklySPrimary.radical_eq_radical_bot_of_not_isSPrimary {S : Set L} {q : L}
    (hq : IsWeaklySPrimary S q) (hnot : ¬ IsSPrimary S q) : radical q = radical ⊥ := by
  have hq2 : q ^ 2 = ⊥ := hq.sq_eq_bot_of_not_isSPrimary hnot
  refine le_antisymm ?_ (radical_mono bot_le); rw [radical_def, radical_def]
  refine sSup_le fun y ⟨hy, n, hn, hyn⟩ ↦ le_sSup ⟨hy, n * 2, by omega, ?_⟩
  rw [pow_mul]; exact (pow_mono hyn 2).trans hq2.le

/-- In a reduced multiplicative lattice, every weakly `S`-primary element `q` satisfies either
`q = ⊥` or `IsSPrimary S q`. -/
theorem IsWeaklySPrimary.eq_bot_or_isSPrimary_of_isReduced [IsReduced L] {S : Set L} {q : L}
    (hq : IsWeaklySPrimary S q) : q = ⊥ ∨ IsSPrimary S q :=
  (eq_or_ne (q ^ 2) ⊥).imp (IsReduced.eq_bot_of_pow_eq_bot (by decide : 0 < 2))
    hq.isSPrimary_of_sq_ne_bot

/-- If `q` is weakly `S`-primary and not `S`-primary, then `q * p = p` implies `p = ⊥`. -/
theorem IsWeaklySPrimary.eq_bot_of_mul_eq_right_of_not_isSPrimary {S : Set L} {q p : L}
    (hq : IsWeaklySPrimary S q) (hnot : ¬ IsSPrimary S q) (hqp : q * p = p) : p = ⊥ := by
  have hq2 : q ^ 2 = ⊥ := hq.sq_eq_bot_of_not_isSPrimary hnot
  calc p = q * p := hqp.symm
    _ = q * (q * p) := congrArg (q * ·) hqp.symm
    _ = q ^ 2 * p := by rw [← mul_assoc, ← sq]
    _ = ⊥ := by rw [hq2, Quantale.bot_mul]

end NilpotencyAndReduced

/-! ### Residual, Principal-Downset, and Residual-Transfer Characterizations -/

/-- Residual characterization of weakly `S`-primary elements: for a multiplicatively closed subset
`S` and `q` with `∀ t ∈ S, ¬ t ≤ q`, `q` is weakly `S`-primary if and only if there exists `s ∈ S`
such that for all `a` with `¬ a ≤ residual (radical q) s`, either `residual q a = residual ⊥ a` or
`residual q a ≤ residual q s`. -/
theorem isWeaklySPrimary_iff_residual_eq_or_le {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsQuantale L] {S : Set L} (hS : IsMulClosed S) {q : L} (hdisj : ∀ t ∈ S, ¬ t ≤ q) :
    IsWeaklySPrimary S q ↔
      ∃ s ∈ S, ∀ a : L, ¬ a ≤ residual (radical q) s →
        residual q a = residual ⊥ a ∨ residual q a ≤ residual q s := by
  rw [isWeaklySPrimary_iff_symm]
  refine ⟨fun ⟨_, _, s, hs, hmul⟩ ↦ ⟨s, hs, fun a ha ↦ ?_⟩,
    fun ⟨s, hs, hres⟩ ↦ ⟨hS.isProper_of_forall_not_le hdisj, hdisj, s, hs, fun c d hne hcd ↦ ?_⟩⟩
  · rw [or_iff_not_imp_left]; intro hne_res
    have hsa : ¬ s * a ≤ radical q := fun hle ↦ ha (le_residual_iff.mpr (mul_comm a s ▸ hle))
    have hab_le : a * residual q a ≤ q := mul_comm a (residual q a) ▸ residual_mul_le q a
    have hab_ne : a * residual q a ≠ ⊥ := fun hbot ↦ hne_res <|
      le_antisymm (le_residual_iff.mpr (mul_comm (residual q a) a ▸ hbot.le))
        (residual_mono_anti bot_le le_rfl)
    exact le_residual_iff.mpr
      (mul_comm (residual q a) s ▸ (hmul a (residual q a) hab_ne hab_le).resolve_left hsa)
  · rw [or_iff_not_imp_left]; intro hsc
    have hc : ¬ c ≤ residual (radical q) s := fun hle ↦ hsc (mul_comm c s ▸ le_residual_iff.mp hle)
    have hd_q : d ≤ residual q c := le_residual_iff.mpr (mul_comm d c ▸ hcd)
    have hres_ne : residual q c ≠ residual ⊥ c := fun heq ↦
      hne (le_bot_iff.mp (mul_comm d c ▸ le_residual_iff.mp (heq ▸ hd_q)))
    exact mul_comm d s ▸ le_residual_iff.mp (hd_q.trans ((hres c hc).resolve_left hres_ne))

private lemma mul_ne_bot_of_mem_of_disjoint_zeroDivisor {L : Type*} [CommMonoid L]
    [CompleteLattice L] {S : Set L} (hZ : Disjoint S {z : L | IsZeroDivisor z})
    {s x : L} (hs : s ∈ S) (hx : x ≠ ⊥) : s * x ≠ ⊥ :=
  fun hmul ↦ Set.disjoint_left.mp hZ hs (isZeroDivisor_iff.mpr ⟨x, hx, hmul⟩)

private lemma iic_eq_union_iff_or {α : Type*} [SemilatticeSup α] {a b c : α}
    (hb : b ≤ a) (hc : c ≤ a) :
    Set.Iic a = Set.Iic b ∪ Set.Iic c ↔ Set.Iic a = Set.Iic b ∨ Set.Iic a = Set.Iic c := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hsup : b ⊔ c ∈ Set.Iic b ∪ Set.Iic c := heq ▸ sup_le hb hc
    rcases hsup with hbc | hbc
    · exact Or.inl (heq.trans (Set.union_eq_left.mpr (Set.Iic_subset_Iic.mpr
        (le_sup_right.trans hbc))))
    · exact Or.inr (heq.trans (Set.union_eq_right.mpr (Set.Iic_subset_Iic.mpr
        (le_sup_left.trans hbc))))
  · rintro (h | h) <;> rw [h]
    · exact (Set.union_eq_left.mpr (h ▸ Set.Iic_subset_Iic.mpr hc)).symm
    · exact (Set.union_eq_right.mpr (h ▸ Set.Iic_subset_Iic.mpr hb)).symm

section CompactlyGeneratedMul

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
  [IsCompactlyGeneratedMul L]

/-- When `S` is multiplicatively closed and disjoint from zero divisors and `∀ t ∈ S, ¬ t ≤ q`,
`q` is weakly `S`-primary if and only if there exists `s ∈ S` such that for every `x` with
`¬ x ≤ radical (residual q s)`,
`Set.Iic (residual q (s * x)) = Set.Iic (residual q s) ∪ Set.Iic (residual ⊥ x)`. -/
theorem isWeaklySPrimary_iff_Iic_residual_eq_union {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {q : L} (hdisj : ∀ t ∈ S, ¬ t ≤ q) :
    IsWeaklySPrimary S q ↔
      ∃ s ∈ S, ∀ x : L, ¬ x ≤ radical (residual q s) →
        Set.Iic (residual q (s * x)) = Set.Iic (residual q s) ∪ Set.Iic (residual ⊥ x) := by
  rw [isWeaklySPrimary_iff_symm]
  refine ⟨fun ⟨_, _, s, hs, hmul⟩ ↦ ⟨s, hs, fun x hx ↦ ?_⟩,
    fun ⟨s, hs, hIic⟩ ↦ ⟨hS.isProper_of_forall_not_le hdisj, hdisj, s, hs, fun a b hne hab ↦ ?_⟩⟩
  · have hs2x : ¬ s ^ 2 * x ≤ radical q := by
      intro hle; rw [le_iff_forall_isCompactElement] at hx; push Not at hx
      obtain ⟨z, hz, hzx, hz_not⟩ := hx
      have hs2z : IsCompactElement (s ^ 2 * z) := IsCompactlyGeneratedMul.isCompactElement_mul
        (isCompactElement_pow (hS.isCompactElement hs) 2) hz
      obtain ⟨n, hn, hpow⟩ :=
        (compact_le_radical_iff hs2z).mp ((mul_le_mul_left' hzx (s ^ 2)).trans hle)
      rw [mul_pow, ← pow_mul] at hpow
      have hzn_ne : z ^ n ≠ ⊥ := fun hbot ↦
        hz_not ((compact_le_radical_iff hz).mpr ⟨n, hn, hbot.symm ▸ bot_le⟩)
      rcases hmul (s ^ (2 * n)) (z ^ n)
        (mul_ne_bot_of_mem_of_disjoint_zeroDivisor hZ (hS.pow_mem hs (2 * n)) hzn_ne) hpow
        with hs_rad | hz_q
      · rw [← pow_succ'] at hs_rad
        exact hS.not_le_radical_of_forall_not_le hdisj (hS.pow_mem hs (2 * n + 1)) hs_rad
      · exact hz_not ((compact_le_radical_iff hz).mpr
          ⟨n, hn, le_residual_iff.mpr (mul_comm (z ^ n) s ▸ hz_q)⟩)
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.union_subset
      (Set.Iic_subset_Iic.mpr (residual_mono_anti le_rfl (mul_le_left s x)))
      (Set.Iic_subset_Iic.mpr (residual_mono_anti bot_le (mul_le_right s x))))
    by_cases hxy : x * y = ⊥
    · exact Or.inr (Set.mem_Iic.mpr (le_residual_iff.mpr (mul_comm y x ▸ hxy.le)))
    · have hsxy_le : (s * x) * y ≤ q := mul_comm y (s * x) ▸ le_residual_iff.mp hy
      have hsxy_ne : (s * x) * y ≠ ⊥ :=
        (mul_assoc s x y).symm ▸ mul_ne_bot_of_mem_of_disjoint_zeroDivisor hZ hs hxy
      have hsy : s * y ≤ q :=
        (hmul (s * x) y hsxy_ne hsxy_le).resolve_left (by rwa [← mul_assoc, ← sq])
      exact Or.inl (Set.mem_Iic.mpr (le_residual_iff.mpr (mul_comm y s ▸ hsy)))
  · rw [or_iff_not_imp_left]; intro hsa
    have ha : ¬ a ≤ radical (residual q s) := fun hle ↦ hsa
      ((mul_le_mul_left' hle s).trans
        ((mul_radical_le_radical_mul s (residual q s)).trans (radical_mono (mul_residual_le q s))))
    have hb_mem : b ∈ Set.Iic (residual q (s * a)) := Set.mem_Iic.mpr (le_residual_iff.mpr <| by
      calc b * (s * a) = s * (a * b) := by rw [mul_comm b, mul_assoc]
        _ ≤ q := (mul_le_mul_left' hab s).trans (mul_le_right s q))
    rw [hIic a ha] at hb_mem
    rcases hb_mem with hbs | hba
    · exact mul_comm b s ▸ le_residual_iff.mp hbs
    · exact absurd (le_bot_iff.mp (mul_comm b a ▸ le_residual_iff.mp hba)) hne

/-- Equivalent principal-downset disjunction characterization of weakly `S`-primary elements when
`S` is disjoint from zero divisors. -/
theorem isWeaklySPrimary_iff_Iic_residual_eq_or {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {q : L} (hdisj : ∀ t ∈ S, ¬ t ≤ q) :
    IsWeaklySPrimary S q ↔
      ∃ s ∈ S, ∀ x : L, ¬ x ≤ radical (residual q s) →
        Set.Iic (residual q (s * x)) = Set.Iic (residual q s) ∨
          Set.Iic (residual q (s * x)) = Set.Iic (residual ⊥ x) := by
  rw [isWeaklySPrimary_iff_Iic_residual_eq_union hS hZ hdisj]
  exact exists_congr fun s ↦ and_congr_right' (forall_congr' fun x ↦ imp_congr_right fun _ ↦
    iic_eq_union_iff_or (residual_mono_anti le_rfl (mul_le_left s x))
      (residual_mono_anti bot_le (mul_le_right s x)))

/-- Three-way `List.TFAE` equivalence between `IsWeaklySPrimary S q`, union decomposition of
`Set.Iic (residual q (s * x))`, and dichotomous equality of `Set.Iic (residual q (s * x))` when `S`
is disjoint from zero divisors. -/
theorem isWeaklySPrimary_tfae_Iic_residual {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {q : L} (hdisj : ∀ t ∈ S, ¬ t ≤ q) :
    List.TFAE
      [IsWeaklySPrimary S q,
       ∃ s ∈ S, ∀ x : L, ¬ x ≤ radical (residual q s) →
         Set.Iic (residual q (s * x)) = Set.Iic (residual q s) ∪ Set.Iic (residual ⊥ x),
       ∃ s ∈ S, ∀ x : L, ¬ x ≤ radical (residual q s) →
         Set.Iic (residual q (s * x)) = Set.Iic (residual q s) ∨
           Set.Iic (residual q (s * x)) = Set.Iic (residual ⊥ x)] := by
  tfae_have 1 ↔ 2 := isWeaklySPrimary_iff_Iic_residual_eq_union hS hZ hdisj
  tfae_have 1 ↔ 3 := isWeaklySPrimary_iff_Iic_residual_eq_or hS hZ hdisj
  tfae_finish

/-- Characterization of weakly `S`-primary elements via compact downsets `compactIic` (modeling
`((a)]`) of residuals `(q : s * x)` as `compactIic (residual q s) ∪ compactIic (residual ⊥ x)`
when `S` is disjoint from zero divisors. -/
theorem isWeaklySPrimary_iff_compactIic_residual_eq_union {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {q : L} (hdisj : ∀ t ∈ S, ¬ t ≤ q) :
    IsWeaklySPrimary S q ↔
      ∃ s ∈ S, ∀ x : L, ¬ x ≤ radical (residual q s) →
        compactIic (residual q (s * x)) =
          compactIic (residual q s) ∪ compactIic (residual ⊥ x) := by
  rw [isWeaklySPrimary_iff_Iic_residual_eq_union hS hZ hdisj]
  exact exists_congr fun s ↦ and_congr_right' (forall_congr' fun x ↦ imp_congr_right fun _ ↦
    (compactIic_eq_union_iff_iic (residual_mono_anti le_rfl (mul_le_left s x))
      (residual_mono_anti bot_le (mul_le_right s x))).symm)

/-- Equivalent compact-downset disjunction characterization of weakly `S`-primary elements when
`S` is disjoint from zero divisors. -/
theorem isWeaklySPrimary_iff_compactIic_residual_eq_or {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {q : L} (hdisj : ∀ t ∈ S, ¬ t ≤ q) :
    IsWeaklySPrimary S q ↔
      ∃ s ∈ S, ∀ x : L, ¬ x ≤ radical (residual q s) →
        compactIic (residual q (s * x)) = compactIic (residual q s) ∨
          compactIic (residual q (s * x)) = compactIic (residual ⊥ x) := by
  rw [isWeaklySPrimary_iff_compactIic_residual_eq_union hS hZ hdisj]
  exact exists_congr fun s ↦ and_congr_right' (forall_congr' fun x ↦ imp_congr_right fun _ ↦
    compactIic_eq_union_iff_or (residual_mono_anti le_rfl (mul_le_left s x))
      (residual_mono_anti bot_le (mul_le_right s x)))

/-- Three-way `List.TFAE` equivalence between `IsWeaklySPrimary S q` and compact-downset
(`compactIic`) union/disjunction decompositions of `residual q (s * x)` when `S` is disjoint from
zero divisors. -/
theorem isWeaklySPrimary_tfae_compactIic_residual {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {q : L} (hdisj : ∀ t ∈ S, ¬ t ≤ q) :
    List.TFAE
      [IsWeaklySPrimary S q,
       ∃ s ∈ S, ∀ x : L, ¬ x ≤ radical (residual q s) →
         compactIic (residual q (s * x)) =
           compactIic (residual q s) ∪ compactIic (residual ⊥ x),
       ∃ s ∈ S, ∀ x : L, ¬ x ≤ radical (residual q s) →
         compactIic (residual q (s * x)) = compactIic (residual q s) ∨
           compactIic (residual q (s * x)) = compactIic (residual ⊥ x)] := by
  tfae_have 1 ↔ 2 := isWeaklySPrimary_iff_compactIic_residual_eq_union hS hZ hdisj
  tfae_have 1 ↔ 3 := isWeaklySPrimary_iff_compactIic_residual_eq_or hS hZ hdisj
  tfae_finish

/-- If `residual q s` is weakly primary for some `s ∈ S` and `∀ t ∈ S, ¬ t ≤ q`, then `q` is weakly
`S`-primary. -/
theorem isWeaklySPrimary_of_isWeaklyPrimary_residual {S : Set L} {q : L}
    (hdisj : ∀ t ∈ S, ¬ t ≤ q) {s : L} (hs : s ∈ S) (hres : IsWeaklyPrimary (residual q s)) :
    IsWeaklySPrimary S q := by
  rw [isWeaklyPrimary_iff] at hres; rw [isWeaklySPrimary_iff]
  have hq_le : q ≤ residual q s := le_residual_iff.mpr (mul_le_left q s)
  refine ⟨hq_le.trans_lt hres.1, hdisj, s, hs, fun a b hne hab ↦ ?_⟩
  exact (hres.2 a b hne (hab.trans hq_le)).imp (fun ha ↦ mul_comm a s ▸ le_residual_iff.mp ha)
    fun hb ↦ (mul_le_mul_left' hb s).trans
      ((mul_radical_le_radical_mul s (residual q s)).trans (radical_mono (mul_residual_le q s)))

/-- If `S` is multiplicatively closed and disjoint from zero divisors and `q` is weakly `S`-primary,
then `residual q s` is weakly primary for some `s ∈ S`. -/
theorem IsWeaklySPrimary.exists_isWeaklyPrimary_residual {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {q : L} (hq : IsWeaklySPrimary S q) :
    ∃ s ∈ S, IsWeaklyPrimary (residual q s) := by
  rw [isWeaklySPrimary_iff] at hq; obtain ⟨_, hdisj, s, hs, hmul⟩ := hq
  refine ⟨s, hs, isWeaklyPrimary_iff.mpr ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_,
    fun c d hcd_ne hcd_le ↦ ?_⟩⟩
  · have htop_le : (⊤ : L) * s ≤ q := le_residual_iff.mp htop.symm.le
    rw [top_mul] at htop_le; exact hdisj s hs htop_le
  · have hscd_le : (s * c) * d ≤ q :=
      (mul_assoc s c d).symm ▸ mul_comm s (c * d) ▸ le_residual_iff.mp hcd_le
    have hscd_ne : (s * c) * d ≠ ⊥ :=
      (mul_assoc s c d).symm ▸ mul_ne_bot_of_mem_of_disjoint_zeroDivisor hZ hs hcd_ne
    rcases hmul (s * c) d hscd_ne hscd_le with hs2c | hsd
    · rw [← mul_assoc, ← sq] at hs2c
      have hc_ne : c ≠ ⊥ := fun hc0 ↦ hcd_ne (by rw [hc0, Quantale.bot_mul])
      have hcs2_ne : c * s ^ 2 ≠ ⊥ :=
        mul_comm (s ^ 2) c ▸ mul_ne_bot_of_mem_of_disjoint_zeroDivisor hZ (hS.pow_mem hs 2) hc_ne
      rcases hmul c (s ^ 2) hcs2_ne (mul_comm c (s ^ 2) ▸ hs2c) with hsc | hs3
      · exact Or.inl (le_residual_iff.mpr (mul_comm c s ▸ hsc))
      · rw [← pow_succ'] at hs3
        exact absurd hs3 (hS.not_le_radical_of_forall_not_le hdisj (hS.pow_mem hs 3))
    · refine Or.inr (le_iff_forall_isCompactElement.mpr fun z hz hzd ↦ ?_)
      have hsz : IsCompactElement (s * z) :=
        IsCompactlyGeneratedMul.isCompactElement_mul (hS.isCompactElement hs) hz
      obtain ⟨n, hn, hpow⟩ :=
        (compact_le_radical_iff hsz).mp ((mul_le_mul_left' hzd s).trans hsd)
      rw [mul_pow, mul_comm (s ^ n) (z ^ n)] at hpow
      by_cases hzn : z ^ n = ⊥
      · exact (compact_le_radical_iff hz).mpr ⟨n, hn, hzn.symm ▸ bot_le⟩
      · have hprod_ne : z ^ n * s ^ n ≠ ⊥ := mul_comm (s ^ n) (z ^ n) ▸
          mul_ne_bot_of_mem_of_disjoint_zeroDivisor hZ (hS.pow_mem hs n) hzn
        rcases hmul (z ^ n) (s ^ n) hprod_ne hpow with hsz_q | hsn1
        · exact (compact_le_radical_iff hz).mpr
            ⟨n, hn, le_residual_iff.mpr (mul_comm (z ^ n) s ▸ hsz_q)⟩
        · rw [← pow_succ'] at hsn1
          exact absurd hsn1 (hS.not_le_radical_of_forall_not_le hdisj (hS.pow_mem hs (n + 1)))

/-- When `S` is multiplicatively closed and disjoint from zero divisors and `∀ t ∈ S, ¬ t ≤ q`,
`q` is weakly `S`-primary if and only if `residual q s` is weakly primary for some `s ∈ S`. -/
theorem isWeaklySPrimary_iff_exists_isWeaklyPrimary_residual {S : Set L} (hS : IsMulClosed S)
    (hZ : Disjoint S {z : L | IsZeroDivisor z}) {q : L} (hdisj : ∀ t ∈ S, ¬ t ≤ q) :
    IsWeaklySPrimary S q ↔ ∃ s ∈ S, IsWeaklyPrimary (residual q s) :=
  ⟨fun hq ↦ hq.exists_isWeaklyPrimary_residual hS hZ,
    fun ⟨_, hs, hres⟩ ↦ isWeaklySPrimary_of_isWeaklyPrimary_residual hdisj hs hres⟩

end CompactlyGeneratedMul

end Papers.arxiv_2606_11932
