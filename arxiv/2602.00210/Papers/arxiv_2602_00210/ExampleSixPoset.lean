module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "A Cayley
   theorem for posets", arXiv:2602.00210 (v1), https://arxiv.org/abs/2602.00210. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00210.CayleyEmbedding

import Mathlib.Tactic.FinCases

/-!
# Example 3: Six-Element Non-Lattice Poset and Its Antichain Poset

This module formalizes Example 3 and Figures 1–3 from Ivan Chajda and Helmut Länger,
"A Cayley theorem for posets" (`arXiv:2602.00210v1`):

- The six-element non-lattice poset $\mathbf P = \{0, a, b, c, d, 1\}$ (`SixPoset`) with
  $0 < a, b < c, d < 1$ and $a \parallel b$, $c \parallel d$ (Figure 1), proven not to admit a
  lattice structure (`not_exists_lattice_sixPoset`).
- Full verification of the $6 \times 6$ table of values $f_z(x) = \Max L(z, x)$
  (`sixPoset_cayleyMap_table`), the order isomorphism `sixPosetRangeIso` onto the image
  subposet $\{f_0, f_a, f_b, f_c, f_d, f_1\}$ (Figure 2), and the complete classification and
  Hasse diagram of the 9 antichains of $\mathbf P$ (`natCard_antichain_sixPoset`,
  `sixPoset_antichain_hasse`, Figure 3).

## Main declarations

- `Papers.arxiv_2602_00210.SixPoset`,
  `Papers.arxiv_2602_00210.not_exists_lattice_sixPoset`,
  `Papers.arxiv_2602_00210.sixPoset_cayleyMap_table`,
  `Papers.arxiv_2602_00210.sixPosetRangeIso`,
  `Papers.arxiv_2602_00210.natCard_antichain_sixPoset`,
  `Papers.arxiv_2602_00210.sixPoset_antichain_hasse`

## Source correspondence

- `Cha_Lae_Cayley.tex` (`arXiv:2602.00210v1`, Example 3,
  lines 124–245):
  - Figure 1 (six-element poset $\mathbf P$): `SixPoset`, `SixPoset.instPartialOrder`,
    `SixPoset.instBoundedOrder`, `not_exists_lattice_sixPoset`
  - Table of $f_z(x)$ (lines 160–169): `sixPoset_cayleyMap_table`
  - Figure 2 (image subposet isomorphic to $\mathbf P$): `sixPosetRangeIso`
  - Figure 3 (poset $(A(\mathbf P), \le)$ of 9 antichains): `acEmpty`, `acZero`, `acA`, `acB`,
    `acAB`, `acC`, `acD`, `acCD`, `acOne`, `sixPoset_antichain_mem_list`,
    `natCard_antichain_sixPoset`, `sixPoset_antichain_hasse`

## Formalization Notes

None.
-/

@[expose] public section

open Order Set

namespace Papers.arxiv_2602_00210

private lemma not_mem_of_mem_of_lt_sixPoset
    {P : Type*} [PartialOrder P] {A : Antichain P} {x y : P}
    (hx : x ∈ A) (hxy : x < y) : y ∉ A :=
  fun hy ↦ hxy.ne (A.eq hx hy hxy.le)

private lemma not_mem_of_mem_of_gt_sixPoset
    {P : Type*} [PartialOrder P] {A : Antichain P} {x y : P}
    (hx : x ∈ A) (hyx : y < x) : y ∉ A :=
  fun hy ↦ hyx.ne (A.eq hy hx hyx.le)

private lemma singleton_lt_of_mem_sixPoset {P : Type*} [PartialOrder P] {A : Antichain P}
    {a b : P} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    Antichain.singleton a < A := by
  refine ⟨fun x hx ↦ ⟨a, ha, (Antichain.mem_singleton_iff.mp hx).le⟩, fun h ↦ ?_⟩
  obtain ⟨y, hy, hby⟩ := h b hb
  rw [Antichain.mem_singleton_iff.mp hy] at hby
  exact hab (A.eq hb ha hby).symm

section ExampleThree

/-- **Figure 1 (`arXiv:2602.00210v1`, Example 3)**: The six-element poset
$\mathbf P = \{0, a, b, c, d, 1\}$ with $0 < a, b < c, d < 1$, $a \parallel b$, $c \parallel d$. -/
inductive SixPoset : Type
  | /-- Least element $0$. -/ zero : SixPoset
  | /-- Lower-level atom $a$. -/ a : SixPoset
  | /-- Lower-level atom $b$. -/ b : SixPoset
  | /-- Upper-level coatom $c$. -/ c : SixPoset
  | /-- Upper-level coatom $d$. -/ d : SixPoset
  | /-- Greatest element $1$. -/ one : SixPoset

namespace SixPoset

/-- Computable decidable equality on `SixPoset`. -/
instance instDecidableEq : DecidableEq SixPoset
  | .zero, .zero | .a, .a | .b, .b | .c, .c | .d, .d | .one, .one => isTrue rfl
  | .zero, .a | .zero, .b | .zero, .c | .zero, .d | .zero, .one
  | .a, .zero | .a, .b | .a, .c | .a, .d | .a, .one
  | .b, .zero | .b, .a | .b, .c | .b, .d | .b, .one
  | .c, .zero | .c, .a | .c, .b | .c, .d | .c, .one
  | .d, .zero | .d, .a | .d, .b | .d, .c | .d, .one
  | .one, .zero | .one, .a | .one, .b | .one, .c | .one, .d => isFalse (fun h ↦ nomatch h)

/-- Explicit six-element `Fintype` instance on `SixPoset`. -/
instance instFintype : Fintype SixPoset where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> simp

/-- Boolean decision procedure for the partial order on `SixPoset` depicted in Figure 1. -/
def leBool : SixPoset → SixPoset → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .a, .c | .a, .d => true
  | .b, .b | .b, .c | .b, .d => true
  | .c, .c | .d, .d => true
  | _, _ => false

/-- Partial order on `SixPoset` matching Figure 1 (`0 < a, b < c, d < 1`). -/
instance instPartialOrder : PartialOrder SixPoset where
  le x y := leBool x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

/-- Computable `DecidableLE` instance on `SixPoset`. -/
instance instDecidableLE : DecidableLE SixPoset :=
  fun x y ↦ decidable_of_iff (leBool x y = true) Iff.rfl

/-- Computable `DecidableLT` instance on `SixPoset`. -/
instance instDecidableLT : DecidableLT SixPoset :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Definitional characterization of `≤` on `SixPoset`. -/
lemma le_def {x y : SixPoset} : x ≤ y ↔ leBool x y = true :=
  Iff.rfl

/-- Bounded order on `SixPoset` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder SixPoset where
  bot := .zero
  bot_le := by decide
  top := .one
  le_top := by decide

end SixPoset

/-- `SixPoset` is not a lattice: `a` and `b` have no least upper bound (since both `c` and `d` are
minimal common upper bounds). -/
theorem not_exists_lattice_sixPoset :
    ¬ ∃ hL : Lattice SixPoset, hL.toPartialOrder = SixPoset.instPartialOrder := by
  rintro ⟨hL, hEq⟩
  have hle : ∀ x y : SixPoset, hL.le x y ↔ x ≤ y := fun x y ↦ by
    rw [hEq]
  let u : SixPoset := hL.sup .a .b
  have hau : SixPoset.a ≤ u := (hle _ _).mp (hL.le_sup_left .a .b)
  have hbu : SixPoset.b ≤ u := (hle _ _).mp (hL.le_sup_right .a .b)
  have huc : u ≤ .c :=
    (hle _ _).mp (hL.sup_le .a .b .c ((hle _ _).mpr rfl) ((hle _ _).mpr rfl))
  have hud : u ≤ .d :=
    (hle _ _).mp (hL.sup_le .a .b .d ((hle _ _).mpr rfl) ((hle _ _).mpr rfl))
  clear_value u
  cases u <;> simp_all [SixPoset.le_def, SixPoset.leBool]

/-- Empty antichain `∅` of `SixPoset` (bottom of Figure 3). -/
def acEmpty : Antichain SixPoset := ⊥

/-- Singleton antichain `{0}` of `SixPoset`. -/
def acZero : Antichain SixPoset := Antichain.singleton .zero

/-- Singleton antichain `{a}` of `SixPoset`. -/
def acA : Antichain SixPoset := Antichain.singleton .a

/-- Singleton antichain `{b}` of `SixPoset`. -/
def acB : Antichain SixPoset := Antichain.singleton .b

/-- Two-element antichain `{a, b}` of `SixPoset`. -/
def acAB : Antichain SixPoset :=
  ⟨{.a, .b}, by
    intro x hx y hy hne hle
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [SixPoset.le_def] <;> cases hle⟩

/-- Singleton antichain `{c}` of `SixPoset`. -/
def acC : Antichain SixPoset := Antichain.singleton .c

/-- Singleton antichain `{d}` of `SixPoset`. -/
def acD : Antichain SixPoset := Antichain.singleton .d

/-- Two-element antichain `{c, d}` of `SixPoset`. -/
def acCD : Antichain SixPoset :=
  ⟨{.c, .d}, by
    intro x hx y hy hne hle
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [SixPoset.le_def] <;> cases hle⟩

/-- Singleton antichain `{1}` of `SixPoset` (top of Figure 3). -/
def acOne : Antichain SixPoset := Antichain.singleton .one

private lemma sixPoset_antichain_ext {A B : Antichain SixPoset}
    (h : ∀ x : SixPoset, x ∈ A ↔ x ∈ B) : A = B := by
  ext x
  exact h x

/-- Complete classification of the 9 antichains of `SixPoset` shown in Figure 3. -/
theorem sixPoset_antichain_mem_list (A : Antichain SixPoset) :
    A ∈ [acEmpty, acZero, acA, acB, acAB, acC, acD, acCD, acOne] := by
  by_cases h0 : SixPoset.zero ∈ A
  · have : A = acZero := sixPoset_antichain_ext fun x ↦ by
      cases x <;> simp [acZero, h0,
        not_mem_of_mem_of_lt_sixPoset h0 (show SixPoset.zero < .a by decide),
        not_mem_of_mem_of_lt_sixPoset h0 (show SixPoset.zero < .b by decide),
        not_mem_of_mem_of_lt_sixPoset h0 (show SixPoset.zero < .c by decide),
        not_mem_of_mem_of_lt_sixPoset h0 (show SixPoset.zero < .d by decide),
        not_mem_of_mem_of_lt_sixPoset h0 (show SixPoset.zero < .one by decide)]
    simp [this]
  by_cases h1 : SixPoset.one ∈ A
  · have : A = acOne := sixPoset_antichain_ext fun x ↦ by
      cases x <;> simp [acOne, h1,
        not_mem_of_mem_of_gt_sixPoset h1 (show SixPoset.zero < .one by decide),
        not_mem_of_mem_of_gt_sixPoset h1 (show SixPoset.a < .one by decide),
        not_mem_of_mem_of_gt_sixPoset h1 (show SixPoset.b < .one by decide),
        not_mem_of_mem_of_gt_sixPoset h1 (show SixPoset.c < .one by decide),
        not_mem_of_mem_of_gt_sixPoset h1 (show SixPoset.d < .one by decide)]
    simp [this]
  by_cases ha : SixPoset.a ∈ A
  · have hc : SixPoset.c ∉ A := not_mem_of_mem_of_lt_sixPoset ha (by decide)
    have hd : SixPoset.d ∉ A := not_mem_of_mem_of_lt_sixPoset ha (by decide)
    by_cases hb : SixPoset.b ∈ A
    · have : A = acAB := sixPoset_antichain_ext fun x ↦ by
        cases x <;> simp [acAB, h0, ha, hb, hc, hd, h1]
      simp [this]
    · have : A = acA := sixPoset_antichain_ext fun x ↦ by
        cases x <;> simp [acA, h0, ha, hb, hc, hd, h1]
      simp [this]
  by_cases hb : SixPoset.b ∈ A
  · have hc : SixPoset.c ∉ A := not_mem_of_mem_of_lt_sixPoset hb (by decide)
    have hd : SixPoset.d ∉ A := not_mem_of_mem_of_lt_sixPoset hb (by decide)
    have : A = acB := sixPoset_antichain_ext fun x ↦ by
      cases x <;> simp [acB, h0, ha, hb, hc, hd, h1]
    simp [this]
  by_cases hc : SixPoset.c ∈ A
  · by_cases hd : SixPoset.d ∈ A
    · have : A = acCD := sixPoset_antichain_ext fun x ↦ by
        cases x <;> simp [acCD, h0, ha, hb, hc, hd, h1]
      simp [this]
    · have : A = acC := sixPoset_antichain_ext fun x ↦ by
        cases x <;> simp [acC, h0, ha, hb, hc, hd, h1]
      simp [this]
  by_cases hd : SixPoset.d ∈ A
  · have : A = acD := sixPoset_antichain_ext fun x ↦ by
      cases x <;> simp [acD, h0, ha, hb, hc, hd, h1]
    simp [this]
  have : A = acEmpty := sixPoset_antichain_ext fun x ↦ by
    cases x <;> simp [acEmpty, h0, ha, hb, hc, hd, h1]
  simp [this]

private def sixPosetAntichainEnum : Fin 9 → Antichain SixPoset
  | 0 => acEmpty
  | 1 => acZero
  | 2 => acA
  | 3 => acB
  | 4 => acAB
  | 5 => acC
  | 6 => acD
  | 7 => acCD
  | 8 => acOne

private noncomputable def sixPosetSig (A : Antichain SixPoset) : List Bool := by
  classical
  exact [decide (.zero ∈ A), decide (.a ∈ A), decide (.b ∈ A),
    decide (.c ∈ A), decide (.d ∈ A), decide (.one ∈ A)]

private def sixPosetSigTable : List (List Bool) :=
  [ [false, false, false, false, false, false],
    [true,  false, false, false, false, false],
    [false, true,  false, false, false, false],
    [false, false, true,  false, false, false],
    [false, true,  true,  false, false, false],
    [false, false, false, true,  false, false],
    [false, false, false, false, true,  false],
    [false, false, false, true,  true,  false],
    [false, false, false, false, false, true] ]

private lemma sixPosetSig_enum (i : Fin 9) :
    sixPosetSig (sixPosetAntichainEnum i) = sixPosetSigTable.getD i [] := by
  fin_cases i <;>
    simp [sixPosetSig, sixPosetSigTable, sixPosetAntichainEnum, acEmpty, acZero, acA, acB, acAB,
      acC, acD, acCD, acOne]

private lemma sixPosetAntichainEnum_injective :
    Function.Injective sixPosetAntichainEnum := by
  intro i j hij
  have h := congrArg sixPosetSig hij
  rw [sixPosetSig_enum i, sixPosetSig_enum j] at h
  clear hij
  revert i j
  decide

private lemma sixPosetAntichainEnum_surjective :
    Function.Surjective sixPosetAntichainEnum := by
  intro A
  have h := sixPoset_antichain_mem_list A
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩

/-- The poset $A(\mathbf P)$ of antichains of `SixPoset` has cardinality `9` (Figure 3). -/
theorem natCard_antichain_sixPoset :
    Nat.card (Antichain SixPoset) = 9 := by
  rw [← Nat.card_fin 9]
  exact (Nat.card_eq_of_bijective sixPosetAntichainEnum
    ⟨sixPosetAntichainEnum_injective, sixPosetAntichainEnum_surjective⟩).symm

/-- **Figure 3 (`arXiv:2602.00210v1`, Example 3)**: Hasse diagram order relations on the 9
antichains of `SixPoset`: $\emptyset < \{0\} < \{a\}, \{b\} < \{a, b\} < \{c\}, \{d\} < \{c, d\}
< \{1\}$, with $\{a\} \parallel \{b\}$ and $\{c\} \parallel \{d\}$. -/
theorem sixPoset_antichain_hasse :
    acEmpty < acZero ∧ acZero < acA ∧ acZero < acB ∧
      acA < acAB ∧ acB < acAB ∧
      acAB < acC ∧ acAB < acD ∧
      acC < acCD ∧ acD < acCD ∧ acCD < acOne ∧
      ¬ (acA ≤ acB) ∧ ¬ (acB ≤ acA) ∧
      ¬ (acC ≤ acD) ∧ ¬ (acD ≤ acC) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x hx ↦ False.elim hx, fun h ↦ ?_⟩
    obtain ⟨y, hy, _⟩ := h .zero rfl
    exact False.elim hy
  · refine ⟨fun x hx ↦ ⟨.a, rfl, by rw [Antichain.mem_singleton_iff.mp hx]; decide⟩, fun h ↦ ?_⟩
    obtain ⟨y, hy, hay⟩ := h .a rfl
    rw [Antichain.mem_singleton_iff.mp hy] at hay
    exact absurd hay (by decide)
  · refine ⟨fun x hx ↦ ⟨.b, rfl, by rw [Antichain.mem_singleton_iff.mp hx]; decide⟩, fun h ↦ ?_⟩
    obtain ⟨y, hy, hby⟩ := h .b rfl
    rw [Antichain.mem_singleton_iff.mp hy] at hby
    exact absurd hby (by decide)
  · exact singleton_lt_of_mem_sixPoset (Or.inl rfl) (Or.inr rfl) (by decide)
  · exact singleton_lt_of_mem_sixPoset (Or.inr rfl) (Or.inl rfl) (by decide)
  · refine ⟨?_, fun h ↦ ?_⟩
    · rintro x (rfl | rfl) <;> exact ⟨.c, rfl, by decide⟩
    · obtain ⟨y, hy, hcy⟩ := h .c rfl
      rcases hy with rfl | rfl <;> exact absurd hcy (by decide)
  · refine ⟨?_, fun h ↦ ?_⟩
    · rintro x (rfl | rfl) <;> exact ⟨.d, rfl, by decide⟩
    · obtain ⟨y, hy, hdy⟩ := h .d rfl
      rcases hy with rfl | rfl <;> exact absurd hdy (by decide)
  · exact singleton_lt_of_mem_sixPoset (Or.inl rfl) (Or.inr rfl) (by decide)
  · exact singleton_lt_of_mem_sixPoset (Or.inr rfl) (Or.inl rfl) (by decide)
  · refine ⟨?_, fun h ↦ ?_⟩
    · rintro x (rfl | rfl) <;> exact ⟨.one, rfl, by decide⟩
    · obtain ⟨y, hy, h1y⟩ := h .one rfl
      rcases hy with rfl | rfl <;> exact absurd h1y (by decide)
  · intro h
    obtain ⟨y, hy, hay⟩ := h .a rfl
    rw [Antichain.mem_singleton_iff.mp hy] at hay
    exact absurd hay (by decide)
  · intro h
    obtain ⟨y, hy, hby⟩ := h .b rfl
    rw [Antichain.mem_singleton_iff.mp hy] at hby
    exact absurd hby (by decide)
  · intro h
    obtain ⟨y, hy, hcy⟩ := h .c rfl
    rw [Antichain.mem_singleton_iff.mp hy] at hcy
    exact absurd hcy (by decide)
  · intro h
    obtain ⟨y, hy, hdy⟩ := h .d rfl
    rw [Antichain.mem_singleton_iff.mp hy] at hdy
    exact absurd hdy (by decide)

private lemma sixPoset_cayleyMap_eq (z x : SixPoset) (A : Antichain SixPoset)
    (h : ∀ y : SixPoset, Maximal (· ∈ lowerCone z x) y ↔ y ∈ A) :
    cayleyMap z x = A := by
  ext y
  exact h y

/-- **Table of $f_z(x)$ (`arXiv:2602.00210v1`, Example 3, lines 160–169)**: Exact evaluation of
`cayleyMap z x` for all 36 pairs $(z, x) \in \mathbf P \times \mathbf P$. -/
theorem sixPoset_cayleyMap_table :
    (∀ x : SixPoset, cayleyMap .zero x = acZero) ∧
    (cayleyMap .a .zero = acZero ∧ cayleyMap .a .a = acA ∧ cayleyMap .a .b = acZero ∧
      cayleyMap .a .c = acA ∧ cayleyMap .a .d = acA ∧ cayleyMap .a .one = acA) ∧
    (cayleyMap .b .zero = acZero ∧ cayleyMap .b .a = acZero ∧ cayleyMap .b .b = acB ∧
      cayleyMap .b .c = acB ∧ cayleyMap .b .d = acB ∧ cayleyMap .b .one = acB) ∧
    (cayleyMap .c .zero = acZero ∧ cayleyMap .c .a = acA ∧ cayleyMap .c .b = acB ∧
      cayleyMap .c .c = acC ∧ cayleyMap .c .d = acAB ∧ cayleyMap .c .one = acC) ∧
    (cayleyMap .d .zero = acZero ∧ cayleyMap .d .a = acA ∧ cayleyMap .d .b = acB ∧
      cayleyMap .d .c = acAB ∧ cayleyMap .d .d = acD ∧ cayleyMap .d .one = acD) ∧
    (cayleyMap .one .zero = acZero ∧ cayleyMap .one .a = acA ∧ cayleyMap .one .b = acB ∧
      cayleyMap .one .c = acC ∧ cayleyMap .one .d = acD ∧ cayleyMap .one .one = acOne) := by
  refine ⟨fun x ↦ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · cases x <;>
      · refine sixPoset_cayleyMap_eq _ _ _ fun y ↦ ?_
        simp only [Maximal, mem_lowerCone_iff, acZero, Antichain.mem_singleton_iff]
        cases y <;> decide
  all_goals
    refine sixPoset_cayleyMap_eq _ _ _ fun y ↦ ?_
    simp only [Maximal, mem_lowerCone_iff, acZero, acA, acB, acAB, acC, acD, acOne,
      Antichain.mem_singleton_iff, Antichain.mem_mk, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases y <;> decide

/-- **Figure 2 (`arXiv:2602.00210v1`, Example 3)**: Order isomorphism between `SixPoset` and
the image subposet $\{f_0, f_a, f_b, f_c, f_d, f_1\} \subseteq (A(\mathbf P))^P$. -/
noncomputable def sixPosetRangeIso :
    SixPoset ≃o Set.range (cayleyMap (P := SixPoset)) :=
  cayleyRangeIso

end ExampleThree

end Papers.arxiv_2602_00210
