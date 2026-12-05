module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kai Liang, "Infinite Subtraction Games with Periodic Outcomes and Aperiodic SG Values",
arXiv:2608.17654 (revised August 2026 preprint), https://arxiv.org/abs/2608.17654.
Original paper copyright (c) 2026 Kai Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SubtractionGame.Basic

/-!
# Definitions, Set Notation, and Target Level Sets for Infinite Subtraction Games

This module formalizes the set-theoretic notation, successor-set identity, Sprague–Grundy level
sets, and special subtraction-set family from Kai Liang, *Infinite Subtraction Games with Periodic
Outcomes and Aperiodic SG Values* (`arXiv:2608.17654`, revised August 2026 preprint), built over
`PaperLib.Combinatorics.SubtractionGame.Basic`.

1. **Integer and natural-number set notation**:
   upper-tail filters `intSetGt` ($N^{>m}$), `intSetGe` ($N^{\ge m}$), additive translates
   `intSetAdd` ($N + m$) and `intSetSub` ($N - m$), and scalar multiples `intSetScale` ($mN$) on
   `Set ℤ`, together with natural-number counterparts `natSetGt`, `natSetGe`, `natSetAdd`, and
   `natSetScale` on `Set ℕ`, `Nat.cast` image bridges, and the integer successor identity
   `intSetGe_sub_eq_image_subtractionNext` ($\mathrm{next}(u) = (u - S)^{\ge 0}$).
2. **Sprague–Grundy level sets and the special family $S = \{1, 4, 5, 10\} \cup S^{>10}$**:
   level sets `sgLevelSet S g` ($\mathcal{H}_g$), the admissible residue-tail ambient set
   `modOneGtTen` ($(3\mathbb{N} + 1)^{>10}$) with its `ℤ`-notation bridge
   `natCast_image_modOneGtTen`, the subtraction set `specialSubSet Sgt`
   ($\{1, 4, 5, 10\} \cup S^{>10}$), positivity, nonemptiness, infinitude equivalence, upper-tail
   recovery (`natSetGt_specialSubSet_ten`, `natSetGe_specialSubSet_ten`), and modulo-`3` dichotomy
   (`specialSubSet_mod_three`, `specialSubSet_mod_three_ne_zero`).
3. **Candidate level-set partition and base Sprague–Grundy evaluations ($u \le 10$)**:
   explicit candidate sets `targetLevelSetGtTen Sgt g` ($\mathcal{H}_g^{>10}$) and
   `targetLevelSet Sgt g` ($\mathcal{H}_g$), pairwise disjointness and exhaustion of `ℕ`
   (`targetLevelSet_pairwiseDisjoint`, `iUnion_targetLevelSet_eq_univ`), prefix invariance
   `subtractionSG_specialSubSet_le_ten`, concrete evaluations on $\{1, 4, 5, 10\}$ for
   $0 \le u \le 10$, and the base-range characterization
   `subtractionSG_specialSubSet_eq_iff_of_le_ten`.

## Main declarations

- `Papers.arxiv_2608_17654.intSetGt`, `Papers.arxiv_2608_17654.intSetGe`,
  `Papers.arxiv_2608_17654.intSetAdd`, `Papers.arxiv_2608_17654.intSetSub`,
  `Papers.arxiv_2608_17654.intSetScale`
- `Papers.arxiv_2608_17654.natSetGt`, `Papers.arxiv_2608_17654.natSetGe`,
  `Papers.arxiv_2608_17654.natSetAdd`, `Papers.arxiv_2608_17654.natSetScale`,
  `Papers.arxiv_2608_17654.natCast_image_natSetGt`,
  `Papers.arxiv_2608_17654.natCast_image_natSetGe`,
  `Papers.arxiv_2608_17654.natCast_image_natSetAdd`,
  `Papers.arxiv_2608_17654.natCast_image_natSetScale`,
  `Papers.arxiv_2608_17654.intSetGe_sub_eq_image_subtractionNext`
- `Papers.arxiv_2608_17654.sgLevelSet`, `Papers.arxiv_2608_17654.modOneGtTen`,
  `Papers.arxiv_2608_17654.natCast_image_modOneGtTen`,
  `Papers.arxiv_2608_17654.specialSubSet`,
  `Papers.arxiv_2608_17654.specialSubSet_pos`,
  `Papers.arxiv_2608_17654.specialSubSet_nonempty`,
  `Papers.arxiv_2608_17654.specialSubSet_infinite_iff`,
  `Papers.arxiv_2608_17654.natSetGt_specialSubSet_ten`,
  `Papers.arxiv_2608_17654.natSetGe_specialSubSet_ten`,
  `Papers.arxiv_2608_17654.specialSubSet_mod_three`
- `Papers.arxiv_2608_17654.targetLevelSetGtTen`,
  `Papers.arxiv_2608_17654.targetLevelSet`,
  `Papers.arxiv_2608_17654.natSetGt_targetLevelSet_ten`,
  `Papers.arxiv_2608_17654.targetLevelSet_pairwiseDisjoint`,
  `Papers.arxiv_2608_17654.iUnion_targetLevelSet_eq_univ`
- `Papers.arxiv_2608_17654.subtractionSG_specialSubSet_le_ten`,
  `Papers.arxiv_2608_17654.subtractionSG_specialSubSet_eq_iff_of_le_ten`

## Source correspondence

- Section 1 (`Definitions and Notation`, `main_preprint.tex` lines 94–106):
  `intSetGt`, `intSetGe`, `intSetAdd`, `intSetSub`, `intSetScale`, `natSetGt`, `natSetGe`,
  `natSetAdd`, `natSetScale`, `intSetGe_sub_eq_image_subtractionNext`.
- Section 3–4 (`sgLevelSet` and Proposition `\label{main_prop}` setup, `main_preprint.tex`
  lines 206, 220–253, 273–281):
  `sgLevelSet`, `modOneGtTen`, `natCast_image_modOneGtTen`, `specialSubSet`,
  `natSetGt_specialSubSet_ten`, `natSetGe_specialSubSet_ten`, `specialSubSet_mod_three`,
  `targetLevelSetGtTen`, `targetLevelSet`, `subtractionSG_specialSubSet_le_ten`,
  `subtractionSG_specialSubSet_eq_iff_of_le_ten`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17654

open Combinatorics

/-! ### 1. Integer and natural-number set notation -/

section SetNotation

/-- Strict upper-tail subset $N^{>m} = \{n \in N \mid m < n\}$ of an integer set `N : Set ℤ`. -/
def intSetGt (N : Set ℤ) (m : ℤ) : Set ℤ :=
  {n ∈ N | m < n}

/-- Definitional unfolding of `intSetGt`. -/
theorem intSetGt_def (N : Set ℤ) (m : ℤ) : intSetGt N m = {n ∈ N | m < n} := rfl

@[simp, grind =]
theorem mem_intSetGt_iff {N : Set ℤ} {m n : ℤ} :
    n ∈ intSetGt N m ↔ n ∈ N ∧ m < n := Iff.rfl

/-- Weak upper-tail subset $N^{\ge m} = \{n \in N \mid m \le n\}$ of an integer set `N : Set ℤ`. -/
def intSetGe (N : Set ℤ) (m : ℤ) : Set ℤ :=
  {n ∈ N | m ≤ n}

/-- Definitional unfolding of `intSetGe`. -/
theorem intSetGe_def (N : Set ℤ) (m : ℤ) : intSetGe N m = {n ∈ N | m ≤ n} := rfl

@[simp, grind =]
theorem mem_intSetGe_iff {N : Set ℤ} {m n : ℤ} :
    n ∈ intSetGe N m ↔ n ∈ N ∧ m ≤ n := Iff.rfl

/-- Additive right-translate $N + m = \{x + m \mid x \in N\}$ of an integer set `N : Set ℤ`. -/
def intSetAdd (N : Set ℤ) (m : ℤ) : Set ℤ :=
  (· + m) '' N

/-- Definitional unfolding of `intSetAdd`. -/
theorem intSetAdd_def (N : Set ℤ) (m : ℤ) : intSetAdd N m = (· + m) '' N := rfl

@[simp, grind =]
theorem mem_intSetAdd_iff {N : Set ℤ} {m n : ℤ} :
    n ∈ intSetAdd N m ↔ ∃ x ∈ N, x + m = n := Iff.rfl

/-- Subtractive right-translate $N - m = \{x - m \mid x \in N\}$ of an integer set `N : Set ℤ`. -/
def intSetSub (N : Set ℤ) (m : ℤ) : Set ℤ :=
  (· - m) '' N

/-- Definitional unfolding of `intSetSub`. -/
theorem intSetSub_def (N : Set ℤ) (m : ℤ) : intSetSub N m = (· - m) '' N := rfl

@[simp, grind =]
theorem mem_intSetSub_iff {N : Set ℤ} {m n : ℤ} :
    n ∈ intSetSub N m ↔ ∃ x ∈ N, x - m = n := Iff.rfl

/-- Scalar multiple $mN = \{m x \mid x \in N\}$ of an integer set `N : Set ℤ` by `m : ℤ`. -/
def intSetScale (m : ℤ) (N : Set ℤ) : Set ℤ :=
  (m * ·) '' N

/-- Definitional unfolding of `intSetScale`. -/
theorem intSetScale_def (m : ℤ) (N : Set ℤ) : intSetScale m N = (m * ·) '' N := rfl

@[simp, grind =]
theorem mem_intSetScale_iff {m : ℤ} {N : Set ℤ} {n : ℤ} :
    n ∈ intSetScale m N ↔ ∃ x ∈ N, m * x = n := Iff.rfl

/-- Strict upper-tail subset $N^{>m} = \{n \in N \mid m < n\}$ of a natural-number set
`N : Set ℕ`. -/
def natSetGt (N : Set ℕ) (m : ℕ) : Set ℕ :=
  {n ∈ N | m < n}

/-- Definitional unfolding of `natSetGt`. -/
theorem natSetGt_def (N : Set ℕ) (m : ℕ) : natSetGt N m = {n ∈ N | m < n} := rfl

@[simp, grind =]
theorem mem_natSetGt_iff {N : Set ℕ} {m n : ℕ} :
    n ∈ natSetGt N m ↔ n ∈ N ∧ m < n := Iff.rfl

/-- Weak upper-tail subset $N^{\ge m} = \{n \in N \mid m \le n\}$ of a natural-number set
`N : Set ℕ`. -/
def natSetGe (N : Set ℕ) (m : ℕ) : Set ℕ :=
  {n ∈ N | m ≤ n}

/-- Definitional unfolding of `natSetGe`. -/
theorem natSetGe_def (N : Set ℕ) (m : ℕ) : natSetGe N m = {n ∈ N | m ≤ n} := rfl

@[simp, grind =]
theorem mem_natSetGe_iff {N : Set ℕ} {m n : ℕ} :
    n ∈ natSetGe N m ↔ n ∈ N ∧ m ≤ n := Iff.rfl

/-- Additive right-translate $N + m = \{x + m \mid x \in N\}$ of a natural-number set
`N : Set ℕ`. -/
def natSetAdd (N : Set ℕ) (m : ℕ) : Set ℕ :=
  (· + m) '' N

/-- Definitional unfolding of `natSetAdd`. -/
theorem natSetAdd_def (N : Set ℕ) (m : ℕ) : natSetAdd N m = (· + m) '' N := rfl

@[simp, grind =]
theorem mem_natSetAdd_iff {N : Set ℕ} {m n : ℕ} :
    n ∈ natSetAdd N m ↔ ∃ x ∈ N, x + m = n := Iff.rfl

/-- Scalar multiple $mN = \{m x \mid x \in N\}$ of a natural-number set `N : Set ℕ` by `m : ℕ`. -/
def natSetScale (m : ℕ) (N : Set ℕ) : Set ℕ :=
  (m * ·) '' N

/-- Definitional unfolding of `natSetScale`. -/
theorem natSetScale_def (m : ℕ) (N : Set ℕ) : natSetScale m N = (m * ·) '' N := rfl

@[simp, grind =]
theorem mem_natSetScale_iff {m : ℕ} {N : Set ℕ} {n : ℕ} :
    n ∈ natSetScale m N ↔ ∃ x ∈ N, m * x = n := Iff.rfl

/-- Casting `natSetGt N m` to `Set ℤ` agrees with `intSetGt` on the cast image of `N`. -/
theorem natCast_image_natSetGt (N : Set ℕ) (m : ℕ) :
    (Nat.cast : ℕ → ℤ) '' natSetGt N m = intSetGt ((Nat.cast : ℕ → ℤ) '' N) (m : ℤ) := by
  ext z
  simp only [Set.mem_image, mem_natSetGt_iff, mem_intSetGt_iff]
  constructor
  · rintro ⟨n, ⟨hn, hlt⟩, rfl⟩
    exact ⟨⟨n, hn, rfl⟩, Int.ofNat_lt.mpr hlt⟩
  · rintro ⟨⟨n, hn, rfl⟩, hlt⟩
    exact ⟨n, ⟨hn, Int.ofNat_lt.mp hlt⟩, rfl⟩

/-- Casting `natSetGe N m` to `Set ℤ` agrees with `intSetGe` on the cast image of `N`. -/
theorem natCast_image_natSetGe (N : Set ℕ) (m : ℕ) :
    (Nat.cast : ℕ → ℤ) '' natSetGe N m = intSetGe ((Nat.cast : ℕ → ℤ) '' N) (m : ℤ) := by
  ext z
  simp only [Set.mem_image, mem_natSetGe_iff, mem_intSetGe_iff]
  constructor
  · rintro ⟨n, ⟨hn, hle⟩, rfl⟩
    exact ⟨⟨n, hn, rfl⟩, Int.ofNat_le.mpr hle⟩
  · rintro ⟨⟨n, hn, rfl⟩, hle⟩
    exact ⟨n, ⟨hn, Int.ofNat_le.mp hle⟩, rfl⟩

/-- Casting `natSetAdd N m` to `Set ℤ` agrees with `intSetAdd` on the cast image of `N`. -/
theorem natCast_image_natSetAdd (N : Set ℕ) (m : ℕ) :
    (Nat.cast : ℕ → ℤ) '' natSetAdd N m = intSetAdd ((Nat.cast : ℕ → ℤ) '' N) (m : ℤ) := by
  ext z
  simp only [Set.mem_image, mem_natSetAdd_iff, mem_intSetAdd_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(x : ℤ), ⟨x, hx, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x + m, ⟨x, hx, rfl⟩, by push_cast; rfl⟩

/-- Casting `natSetScale m N` to `Set ℤ` agrees with `intSetScale` on the cast image of `N`. -/
theorem natCast_image_natSetScale (m : ℕ) (N : Set ℕ) :
    (Nat.cast : ℕ → ℤ) '' natSetScale m N = intSetScale (m : ℤ) ((Nat.cast : ℕ → ℤ) '' N) := by
  ext z
  simp only [Set.mem_image, mem_natSetScale_iff, mem_intSetScale_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(x : ℤ), ⟨x, hx, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨m * x, ⟨x, hx, rfl⟩, by push_cast; rfl⟩

/-- Integer successor-set formula $\mathrm{next}(u) = (u - S)^{\ge 0}$: when every element of `S`
is positive, the nonnegative part `intSetGe ((fun s ↦ (u : ℤ) - (s : ℤ)) '' S) 0` equals the
integer cast image of `subtractionNext S u`. -/
theorem intSetGe_sub_eq_image_subtractionNext {S : Set ℕ} (hS : ∀ s ∈ S, 0 < s) (u : ℕ) :
    intSetGe ((fun s : ℕ ↦ (u : ℤ) - (s : ℤ)) '' S) 0 =
      (Nat.cast : ℕ → ℤ) '' subtractionNext S u := by
  ext w
  simp only [mem_intSetGe_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hw⟩
    refine ⟨u - s, ?_, ?_⟩
    · rw [mem_subtractionNext_iff_sub hS]
      exact ⟨s, hs, by omega, rfl⟩
    · omega
  · rintro ⟨v, hv, rfl⟩
    rw [mem_subtractionNext_iff_sub hS] at hv
    rcases hv with ⟨s, hs, hsu, rfl⟩
    exact ⟨⟨s, hs, by omega⟩, Int.natCast_nonneg _⟩

end SetNotation

/-! ### 2. Sprague–Grundy level sets and the special subtraction family -/

section SpecialSubSet

/-- Level set $\mathcal{H}_g = \{u \in \mathbb{N} \mid \mathcal{G}(u) = g\}$ of positions in the
subtraction game with subtraction set `S` having Sprague–Grundy value `g`. -/
def sgLevelSet (S : Set ℕ) (g : ℕ) : Set ℕ :=
  {u : ℕ | subtractionSG S u = g}

/-- Definitional unfolding of `sgLevelSet`. -/
theorem sgLevelSet_def (S : Set ℕ) (g : ℕ) :
    sgLevelSet S g = {u : ℕ | subtractionSG S u = g} := rfl

@[simp, grind =]
theorem mem_sgLevelSet_iff {S : Set ℕ} {g u : ℕ} :
    u ∈ sgLevelSet S g ↔ subtractionSG S u = g := Iff.rfl

/-- Ambient set $(3\mathbb{N} + 1)^{>10} = \{n \in \mathbb{N} \mid 10 < n \wedge n \bmod 3 = 1\}$
of natural numbers strictly greater than `10` that are congruent to `1` modulo `3`. -/
def modOneGtTen : Set ℕ :=
  {n : ℕ | 10 < n ∧ n % 3 = 1}

/-- Definitional unfolding of `modOneGtTen`. -/
theorem modOneGtTen_def : modOneGtTen = {n : ℕ | 10 < n ∧ n % 3 = 1} := rfl

@[simp, grind =]
theorem mem_modOneGtTen_iff {n : ℕ} :
    n ∈ modOneGtTen ↔ 10 < n ∧ n % 3 = 1 := Iff.rfl

/-- Bridge expressing the integer cast image of `modOneGtTen` in terms of `intSetGt`, `intSetAdd`,
and `intSetScale` as $(3\mathbb{N} + 1)^{>10}$. -/
theorem natCast_image_modOneGtTen :
    (Nat.cast : ℕ → ℤ) '' modOneGtTen =
      intSetGt (intSetAdd (intSetScale 3 (Set.range (Nat.cast : ℕ → ℤ))) 1) 10 := by
  ext z
  simp only [Set.mem_image, mem_modOneGtTen_iff, mem_intSetGt_iff, mem_intSetAdd_iff,
    mem_intSetScale_iff, Set.mem_range]
  constructor
  · rintro ⟨n, ⟨h10, hmod⟩, rfl⟩
    refine ⟨⟨3 * ((n / 3 : ℕ) : ℤ), ⟨((n / 3 : ℕ) : ℤ), ⟨n / 3, rfl⟩, rfl⟩, ?_⟩, ?_⟩ <;> omega
  · rintro ⟨⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩, h10⟩
    refine ⟨3 * k + 1, ⟨by omega, by omega⟩, by push_cast; rfl⟩

/-- Special subtraction set $S = \{1, 4, 5, 10\} \cup S^{>10}$ parameterized by an upper-tail set
`Sgt : Set ℕ`. -/
def specialSubSet (Sgt : Set ℕ) : Set ℕ :=
  {1, 4, 5, 10} ∪ Sgt

/-- Definitional unfolding of `specialSubSet`. -/
theorem specialSubSet_def (Sgt : Set ℕ) :
    specialSubSet Sgt = {1, 4, 5, 10} ∪ Sgt := rfl

@[simp, grind =]
theorem mem_specialSubSet_iff {Sgt : Set ℕ} {s : ℕ} :
    s ∈ specialSubSet Sgt ↔ s = 1 ∨ s = 4 ∨ s = 5 ∨ s = 10 ∨ s ∈ Sgt := by
  simp only [specialSubSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Every element of `specialSubSet Sgt` is strictly positive when `Sgt ⊆ modOneGtTen`. -/
theorem specialSubSet_pos {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) :
    ∀ s ∈ specialSubSet Sgt, 0 < s := by
  intro s hs
  rw [mem_specialSubSet_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | hs
  · decide
  · decide
  · decide
  · decide
  · have hmem := mem_modOneGtTen_iff.mp (hSgt hs)
    omega

/-- The subtraction set `specialSubSet Sgt` is always nonempty. -/
@[simp]
theorem specialSubSet_nonempty (Sgt : Set ℕ) : (specialSubSet Sgt).Nonempty :=
  ⟨1, by simp⟩

/-- The subtraction set `specialSubSet Sgt` is infinite if and only if `Sgt` is infinite. -/
@[simp]
theorem specialSubSet_infinite_iff {Sgt : Set ℕ} :
    (specialSubSet Sgt).Infinite ↔ Sgt.Infinite := by
  rw [specialSubSet_def, Set.infinite_union]
  have hfin : ¬ ({1, 4, 5, 10} : Set ℕ).Infinite := by
    simp
  exact or_iff_right hfin

/-- When `Sgt ⊆ modOneGtTen`, the strict upper tail `(specialSubSet Sgt)^{>10}` recovers `Sgt`. -/
theorem natSetGt_specialSubSet_ten {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) :
    natSetGt (specialSubSet Sgt) 10 = Sgt := by
  ext s
  simp only [mem_natSetGt_iff, mem_specialSubSet_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | hs, h10⟩
    · omega
    · omega
    · omega
    · omega
    · exact hs
  · intro hs
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hs))), (mem_modOneGtTen_iff.mp (hSgt hs)).1⟩

/-- When `Sgt ⊆ modOneGtTen`, the weak upper tail `(specialSubSet Sgt)^{\ge 10}` equals
`insert 10 Sgt`. -/
theorem natSetGe_specialSubSet_ten {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) :
    natSetGe (specialSubSet Sgt) 10 = insert 10 Sgt := by
  ext s
  simp only [mem_natSetGe_iff, mem_specialSubSet_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | hs, h10⟩
    · omega
    · omega
    · omega
    · exact Or.inl rfl
    · exact Or.inr hs
  · rintro (rfl | hs)
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), le_refl 10⟩
    · have hlt := (mem_modOneGtTen_iff.mp (hSgt hs)).1
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hs))), hlt.le⟩

/-- Modulo-`3` dichotomy for elements of `specialSubSet Sgt` when `Sgt ⊆ modOneGtTen`: either
`s = 5` (with residue `2` modulo `3`) or `s ≠ 5` and `s % 3 = 1`. -/
theorem specialSubSet_mod_three {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) {s : ℕ}
    (hs : s ∈ specialSubSet Sgt) :
    (s = 5 ∧ s % 3 = 2) ∨ (s ≠ 5 ∧ s % 3 = 1) := by
  rw [mem_specialSubSet_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | hs
  · exact Or.inr ⟨by decide, by decide⟩
  · exact Or.inr ⟨by decide, by decide⟩
  · exact Or.inl ⟨rfl, by decide⟩
  · exact Or.inr ⟨by decide, by decide⟩
  · have hmem := mem_modOneGtTen_iff.mp (hSgt hs)
    exact Or.inr ⟨by omega, hmem.2⟩

/-- When `Sgt ⊆ modOneGtTen`, no element of `specialSubSet Sgt` is divisible by `3`. -/
theorem specialSubSet_mod_three_ne_zero {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) {s : ℕ}
    (hs : s ∈ specialSubSet Sgt) : s % 3 ≠ 0 := by
  rcases specialSubSet_mod_three hSgt hs with ⟨_, h2⟩ | ⟨_, h1⟩ <;> omega

end SpecialSubSet

/-! ### 3. Candidate level sets and partition of `ℕ` -/

section TargetLevelSet

/-- Candidate upper-tail level sets $\mathcal{H}_g^{>10}$ (`u > 10`) for the subtraction game on
`specialSubSet Sgt`. -/
def targetLevelSetGtTen (Sgt : Set ℕ) : ℕ → Set ℕ
  | 0 => {u : ℕ | 10 < u ∧ u % 3 = 2}
  | 1 => {u : ℕ | 10 < u ∧ u % 3 = 0}
  | 2 => {u : ℕ | 10 < u ∧ u % 3 = 1} \ natSetAdd (natSetGe (specialSubSet Sgt) 10) 6
  | 3 => natSetAdd (natSetGe (specialSubSet Sgt) 10) 6
  | _ => ∅

/-- Definitional unfolding of `targetLevelSetGtTen`. -/
theorem targetLevelSetGtTen_def (Sgt : Set ℕ) (g : ℕ) :
    targetLevelSetGtTen Sgt g =
      match g with
      | 0 => {u : ℕ | 10 < u ∧ u % 3 = 2}
      | 1 => {u : ℕ | 10 < u ∧ u % 3 = 0}
      | 2 => {u : ℕ | 10 < u ∧ u % 3 = 1} \ natSetAdd (natSetGe (specialSubSet Sgt) 10) 6
      | 3 => natSetAdd (natSetGe (specialSubSet Sgt) 10) 6
      | _ => ∅ := rfl

@[simp, grind =]
theorem targetLevelSetGtTen_zero (Sgt : Set ℕ) :
    targetLevelSetGtTen Sgt 0 = {u : ℕ | 10 < u ∧ u % 3 = 2} := rfl

@[simp, grind =]
theorem targetLevelSetGtTen_one (Sgt : Set ℕ) :
    targetLevelSetGtTen Sgt 1 = {u : ℕ | 10 < u ∧ u % 3 = 0} := rfl

@[simp, grind =]
theorem targetLevelSetGtTen_two (Sgt : Set ℕ) :
    targetLevelSetGtTen Sgt 2 =
      {u : ℕ | 10 < u ∧ u % 3 = 1} \ natSetAdd (natSetGe (specialSubSet Sgt) 10) 6 := rfl

@[simp, grind =]
theorem targetLevelSetGtTen_three (Sgt : Set ℕ) :
    targetLevelSetGtTen Sgt 3 = natSetAdd (natSetGe (specialSubSet Sgt) 10) 6 := rfl

/-- For `4 ≤ g`, the upper-tail candidate set `targetLevelSetGtTen Sgt g` is empty. -/
theorem targetLevelSetGtTen_of_four_le {Sgt : Set ℕ} {g : ℕ} (hg : 4 ≤ g) :
    targetLevelSetGtTen Sgt g = ∅ := by
  match g with
  | 0 | 1 | 2 | 3 => omega
  | _ + 4 => rfl

/-- Every element of `targetLevelSetGtTen Sgt g` is strictly greater than `10`. -/
theorem ten_lt_of_mem_targetLevelSetGtTen {Sgt : Set ℕ} {g u : ℕ}
    (hu : u ∈ targetLevelSetGtTen Sgt g) : 10 < u := by
  match g with
  | 0 => exact hu.1
  | 1 => exact hu.1
  | 2 => exact hu.1.1
  | 3 =>
    rcases mem_natSetAdd_iff.mp hu with ⟨s, hs, rfl⟩
    have h10 : 10 ≤ s := (mem_natSetGe_iff.mp hs).2
    omega
  | n + 4 =>
    rw [targetLevelSetGtTen_of_four_le (by omega)] at hu
    exact hu.elim

/-- When `Sgt ⊆ modOneGtTen`, every element of `targetLevelSetGtTen Sgt 3` belongs to
`modOneGtTen`. -/
theorem targetLevelSetGtTen_three_subset_modOneGtTen {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) :
    targetLevelSetGtTen Sgt 3 ⊆ modOneGtTen := by
  intro u hu
  rcases mem_natSetAdd_iff.mp hu with ⟨s, hs, rfl⟩
  rcases mem_natSetGe_iff.mp hs with ⟨hs_mem, hs10⟩
  have hs_mod : s % 3 = 1 := by
    rcases specialSubSet_mod_three hSgt hs_mem with ⟨rfl, -⟩ | ⟨_, h1⟩
    · omega
    · exact h1
  rw [mem_modOneGtTen_iff]
  omega

/-- Candidate full Sprague–Grundy level sets $\mathcal{H}_g$ for the subtraction game on
`specialSubSet Sgt`. -/
def targetLevelSet (Sgt : Set ℕ) : ℕ → Set ℕ
  | 0 => ({0, 2, 8} : Set ℕ) ∪ targetLevelSetGtTen Sgt 0
  | 1 => ({1, 3, 9} : Set ℕ) ∪ targetLevelSetGtTen Sgt 1
  | 2 => ({4, 6} : Set ℕ) ∪ targetLevelSetGtTen Sgt 2
  | 3 => ({5, 7} : Set ℕ) ∪ targetLevelSetGtTen Sgt 3
  | 4 => {10}
  | _ => ∅

/-- Definitional unfolding of `targetLevelSet`. -/
theorem targetLevelSet_def (Sgt : Set ℕ) (g : ℕ) :
    targetLevelSet Sgt g =
      match g with
      | 0 => ({0, 2, 8} : Set ℕ) ∪ targetLevelSetGtTen Sgt 0
      | 1 => ({1, 3, 9} : Set ℕ) ∪ targetLevelSetGtTen Sgt 1
      | 2 => ({4, 6} : Set ℕ) ∪ targetLevelSetGtTen Sgt 2
      | 3 => ({5, 7} : Set ℕ) ∪ targetLevelSetGtTen Sgt 3
      | 4 => {10}
      | _ => ∅ := rfl

@[simp, grind =]
theorem targetLevelSet_zero (Sgt : Set ℕ) :
    targetLevelSet Sgt 0 = ({0, 2, 8} : Set ℕ) ∪ targetLevelSetGtTen Sgt 0 := rfl

@[simp, grind =]
theorem targetLevelSet_one (Sgt : Set ℕ) :
    targetLevelSet Sgt 1 = ({1, 3, 9} : Set ℕ) ∪ targetLevelSetGtTen Sgt 1 := rfl

@[simp, grind =]
theorem targetLevelSet_two (Sgt : Set ℕ) :
    targetLevelSet Sgt 2 = ({4, 6} : Set ℕ) ∪ targetLevelSetGtTen Sgt 2 := rfl

@[simp, grind =]
theorem targetLevelSet_three (Sgt : Set ℕ) :
    targetLevelSet Sgt 3 = ({5, 7} : Set ℕ) ∪ targetLevelSetGtTen Sgt 3 := rfl

@[simp, grind =]
theorem targetLevelSet_four (Sgt : Set ℕ) :
    targetLevelSet Sgt 4 = {10} := rfl

/-- For `5 ≤ g`, the candidate level set `targetLevelSet Sgt g` is empty. -/
theorem targetLevelSet_of_five_le {Sgt : Set ℕ} {g : ℕ} (hg : 5 ≤ g) :
    targetLevelSet Sgt g = ∅ := by
  match g with
  | 0 | 1 | 2 | 3 | 4 => omega
  | _ + 5 => rfl

/-- Above `10`, `u` belongs to `targetLevelSet Sgt g` if and only if `u` belongs to
`targetLevelSetGtTen Sgt g`. -/
theorem mem_targetLevelSet_iff_of_ten_lt {Sgt : Set ℕ} {g u : ℕ} (hu : 10 < u) :
    u ∈ targetLevelSet Sgt g ↔ u ∈ targetLevelSetGtTen Sgt g := by
  match g with
  | 0 =>
    simp only [targetLevelSet_zero, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_iff_right (by omega)
  | 1 =>
    simp only [targetLevelSet_one, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_iff_right (by omega)
  | 2 =>
    simp only [targetLevelSet_two, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_iff_right (by omega)
  | 3 =>
    simp only [targetLevelSet_three, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_iff_right (by omega)
  | 4 =>
    rw [targetLevelSet_four, targetLevelSetGtTen_of_four_le (le_refl 4), Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    omega
  | n + 5 =>
    rw [targetLevelSet_of_five_le (by omega), targetLevelSetGtTen_of_four_le (by omega)]

/-- The strict upper tail `(targetLevelSet Sgt g)^{>10}` equals `targetLevelSetGtTen Sgt g` for
every `g : ℕ`. -/
theorem natSetGt_targetLevelSet_ten (Sgt : Set ℕ) (g : ℕ) :
    natSetGt (targetLevelSet Sgt g) 10 = targetLevelSetGtTen Sgt g := by
  ext u
  rw [mem_natSetGt_iff]
  constructor
  · rintro ⟨hu, h10⟩
    exact (mem_targetLevelSet_iff_of_ten_lt h10).mp hu
  · intro hu
    have h10 := ten_lt_of_mem_targetLevelSetGtTen hu
    exact ⟨(mem_targetLevelSet_iff_of_ten_lt h10).mpr hu, h10⟩

private def baseSGVal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 2
  | 7 => 3
  | 8 => 0
  | 9 => 1
  | _ => 4

private lemma mem_targetLevelSet_iff_baseSGVal_of_le_ten {Sgt : Set ℕ} {g u : ℕ} (hu : u ≤ 10) :
    u ∈ targetLevelSet Sgt g ↔ baseSGVal u = g := by
  have hnotgt : ∀ k : ℕ, u ∉ targetLevelSetGtTen Sgt k := fun k hk ↦
    Nat.not_lt.mpr hu (ten_lt_of_mem_targetLevelSetGtTen hk)
  rcases lt_or_ge g 5 with hg5 | hg5
  · interval_cases g
    · rw [targetLevelSet_zero, Set.mem_union, or_iff_left (hnotgt 0)]
      interval_cases u <;> simp [baseSGVal]
    · rw [targetLevelSet_one, Set.mem_union, or_iff_left (hnotgt 1)]
      interval_cases u <;> simp [baseSGVal]
    · rw [targetLevelSet_two, Set.mem_union, or_iff_left (hnotgt 2)]
      interval_cases u <;> simp [baseSGVal]
    · rw [targetLevelSet_three, Set.mem_union, or_iff_left (hnotgt 3)]
      interval_cases u <;> simp [baseSGVal]
    · interval_cases u <;> simp [baseSGVal]
  · rw [targetLevelSet_of_five_le hg5]
    simp only [Set.mem_empty_iff_false, false_iff]
    interval_cases u <;> simp only [baseSGVal] <;> omega

/-- When `Sgt ⊆ modOneGtTen`, each position `u : ℕ` belongs to at most one candidate level set
`targetLevelSet Sgt g`. -/
theorem eq_of_mem_targetLevelSet {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) {u g₁ g₂ : ℕ}
    (h₁ : u ∈ targetLevelSet Sgt g₁) (h₂ : u ∈ targetLevelSet Sgt g₂) : g₁ = g₂ := by
  rcases le_or_gt u 10 with hu | hu
  · rw [mem_targetLevelSet_iff_baseSGVal_of_le_ten hu] at h₁ h₂
    exact h₁.symm.trans h₂
  · rw [mem_targetLevelSet_iff_of_ten_lt hu] at h₁ h₂
    have hg₁ : g₁ < 4 := by
      by_contra hge
      exact (targetLevelSetGtTen_of_four_le (Nat.not_lt.mp hge) ▸ h₁ : u ∈ (∅ : Set ℕ))
    have hg₂ : g₂ < 4 := by
      by_contra hge
      exact (targetLevelSetGtTen_of_four_le (Nat.not_lt.mp hge) ▸ h₂ : u ∈ (∅ : Set ℕ))
    have h3_mod : u ∈ targetLevelSetGtTen Sgt 3 → u % 3 = 1 := fun h3 ↦
      (mem_modOneGtTen_iff.mp (targetLevelSetGtTen_three_subset_modOneGtTen hSgt h3)).2
    interval_cases g₁ <;> interval_cases g₂
    · rfl
    · simp only [targetLevelSetGtTen_zero, targetLevelSetGtTen_one, Set.mem_ofPred_eq] at h₁ h₂
      omega
    · simp only [targetLevelSetGtTen_zero, targetLevelSetGtTen_two, Set.mem_sdiff,
        Set.mem_ofPred_eq] at h₁ h₂
      omega
    · have hm := h3_mod h₂
      simp only [targetLevelSetGtTen_zero, Set.mem_ofPred_eq] at h₁
      omega
    · simp only [targetLevelSetGtTen_one, targetLevelSetGtTen_zero, Set.mem_ofPred_eq] at h₁ h₂
      omega
    · rfl
    · simp only [targetLevelSetGtTen_one, targetLevelSetGtTen_two, Set.mem_sdiff,
        Set.mem_ofPred_eq] at h₁ h₂
      omega
    · have hm := h3_mod h₂
      simp only [targetLevelSetGtTen_one, Set.mem_ofPred_eq] at h₁
      omega
    · simp only [targetLevelSetGtTen_two, targetLevelSetGtTen_zero, Set.mem_sdiff,
        Set.mem_ofPred_eq] at h₁ h₂
      omega
    · simp only [targetLevelSetGtTen_two, targetLevelSetGtTen_one, Set.mem_sdiff,
        Set.mem_ofPred_eq] at h₁ h₂
      omega
    · rfl
    · exact (h₁.2 h₂).elim
    · have hm := h3_mod h₁
      simp only [targetLevelSetGtTen_zero, Set.mem_ofPred_eq] at h₂
      omega
    · have hm := h3_mod h₁
      simp only [targetLevelSetGtTen_one, Set.mem_ofPred_eq] at h₂
      omega
    · exact (h₂.2 h₁).elim
    · rfl

/-- When `Sgt ⊆ modOneGtTen`, the family `targetLevelSet Sgt` is pairwise disjoint on `ℕ`. -/
theorem targetLevelSet_pairwiseDisjoint {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) :
    (Set.univ : Set ℕ).PairwiseDisjoint (targetLevelSet Sgt) := by
  intro g₁ _ g₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  exact fun _ h₁ h₂ ↦ hne (eq_of_mem_targetLevelSet hSgt h₁ h₂)

/-- Every natural number `u` belongs to `targetLevelSet Sgt g` for some `g : ℕ`. -/
theorem exists_mem_targetLevelSet (Sgt : Set ℕ) (u : ℕ) :
    ∃ g : ℕ, u ∈ targetLevelSet Sgt g := by
  rcases le_or_gt u 10 with hu | hu
  · exact ⟨baseSGVal u, (mem_targetLevelSet_iff_baseSGVal_of_le_ten hu).mpr rfl⟩
  · have hmod : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact ⟨1, Or.inr ⟨hu, h0⟩⟩
    · by_cases hmem : u ∈ natSetAdd (natSetGe (specialSubSet Sgt) 10) 6
      · exact ⟨3, Or.inr hmem⟩
      · exact ⟨2, Or.inr ⟨⟨hu, h1⟩, hmem⟩⟩
    · exact ⟨0, Or.inr ⟨hu, h2⟩⟩

/-- The union of `targetLevelSet Sgt g` over all `g : ℕ` equals `Set.univ`. -/
theorem iUnion_targetLevelSet_eq_univ (Sgt : Set ℕ) :
    (⋃ g : ℕ, targetLevelSet Sgt g) = Set.univ := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact exists_mem_targetLevelSet Sgt u

end TargetLevelSet

/-! ### 4. Base Sprague–Grundy evaluations for $u \le 10$ -/

section BaseEvaluations

private lemma baseSGVal_mex_spec :
    ∀ u < 11,
      (∀ v < u, (u - v = 1 ∨ u - v = 4 ∨ u - v = 5 ∨ u - v = 10) →
        baseSGVal v ≠ baseSGVal u) ∧
      (∀ g' < baseSGVal u, ∃ v < u,
        (u - v = 1 ∨ u - v = 4 ∨ u - v = 5 ∨ u - v = 10) ∧ baseSGVal v = g') := by
  decide

private lemma subtractionSG_base_eq_baseSGVal {u : ℕ} (hu : u ≤ 10) :
    subtractionSG ({1, 4, 5, 10} : Set ℕ) u = baseSGVal u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    have hspec := baseSGVal_mex_spec u (by omega)
    rw [subtractionSG_eq_iff]
    constructor
    · intro v hv
      rw [mem_subtractionNext_iff] at hv
      rcases hv with ⟨hvu, hvmem⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvmem
      rw [ih v hvu (by omega)]
      exact hspec.1 v hvu hvmem
    · intro g' hg'
      obtain ⟨v, hvu, hvmem, hval⟩ := hspec.2 g' hg'
      refine ⟨v, ?_, ?_⟩
      · rw [mem_subtractionNext_iff]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨hvu, hvmem⟩
      · rw [ih v hvu (by omega), hval]

/-- For `Sgt ⊆ modOneGtTen` and `u ≤ 10`, `subtractionSG (specialSubSet Sgt) u` agrees with
`subtractionSG ({1, 4, 5, 10} : Set ℕ) u` since every element of `Sgt` exceeds `10`. -/
theorem subtractionSG_specialSubSet_le_ten {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) {u : ℕ}
    (hu : u ≤ 10) :
    subtractionSG (specialSubSet Sgt) u = subtractionSG ({1, 4, 5, 10} : Set ℕ) u := by
  refine subtractionSG_congr_le fun s hs ↦ ?_
  rw [mem_specialSubSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hnot : s ∉ Sgt := fun hs_mem ↦ by
    have hlt := (mem_modOneGtTen_iff.mp (hSgt hs_mem)).1
    omega
  tauto

/-- Position `0` has Sprague–Grundy value `0` under the base subtraction set `{1, 4, 5, 10}`. -/
theorem subtractionSG_baseFour_zero : subtractionSG ({1, 4, 5, 10} : Set ℕ) 0 = 0 :=
  subtractionSG_base_eq_baseSGVal (by decide)

@[simp]
theorem subtractionSG_baseFour_one : subtractionSG ({1, 4, 5, 10} : Set ℕ) 1 = 1 :=
  subtractionSG_base_eq_baseSGVal (by decide)

@[simp]
theorem subtractionSG_baseFour_two : subtractionSG ({1, 4, 5, 10} : Set ℕ) 2 = 0 :=
  subtractionSG_base_eq_baseSGVal (by decide)

@[simp]
theorem subtractionSG_baseFour_three : subtractionSG ({1, 4, 5, 10} : Set ℕ) 3 = 1 :=
  subtractionSG_base_eq_baseSGVal (by decide)

@[simp]
theorem subtractionSG_baseFour_four : subtractionSG ({1, 4, 5, 10} : Set ℕ) 4 = 2 :=
  subtractionSG_base_eq_baseSGVal (by decide)

@[simp]
theorem subtractionSG_baseFour_five : subtractionSG ({1, 4, 5, 10} : Set ℕ) 5 = 3 :=
  subtractionSG_base_eq_baseSGVal (by decide)

@[simp]
theorem subtractionSG_baseFour_six : subtractionSG ({1, 4, 5, 10} : Set ℕ) 6 = 2 :=
  subtractionSG_base_eq_baseSGVal (by decide)

@[simp]
theorem subtractionSG_baseFour_seven : subtractionSG ({1, 4, 5, 10} : Set ℕ) 7 = 3 :=
  subtractionSG_base_eq_baseSGVal (by decide)

@[simp]
theorem subtractionSG_baseFour_eight : subtractionSG ({1, 4, 5, 10} : Set ℕ) 8 = 0 :=
  subtractionSG_base_eq_baseSGVal (by decide)

@[simp]
theorem subtractionSG_baseFour_nine : subtractionSG ({1, 4, 5, 10} : Set ℕ) 9 = 1 :=
  subtractionSG_base_eq_baseSGVal (by decide)

@[simp]
theorem subtractionSG_baseFour_ten : subtractionSG ({1, 4, 5, 10} : Set ℕ) 10 = 4 :=
  subtractionSG_base_eq_baseSGVal (by decide)

/-- Base-range level-set characterization: when `Sgt ⊆ modOneGtTen` and `u ≤ 10`, position `u` has
Sprague–Grundy value `g` under `specialSubSet Sgt` if and only if `u ∈ targetLevelSet Sgt g`. -/
theorem subtractionSG_specialSubSet_eq_iff_of_le_ten {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen)
    {u g : ℕ} (hu : u ≤ 10) :
    subtractionSG (specialSubSet Sgt) u = g ↔ u ∈ targetLevelSet Sgt g := by
  rw [subtractionSG_specialSubSet_le_ten hSgt hu, subtractionSG_base_eq_baseSGVal hu,
    mem_targetLevelSet_iff_baseSGVal_of_le_ten hu]

end BaseEvaluations

end Papers.arxiv_2608_17654
