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

public import PaperLib.Order.Lattice.ModularHeightTwo
public import Papers.arxiv_2602_00210.CayleyEmbedding

import Mathlib.Tactic.FinCases

/-!
# Example 5: Modular Lattice $\mathbf M_3$ and Failure of Lattice-Homomorphism Preservation

This module formalizes Example 5 and Figures 4–5 from Ivan Chajda and Helmut Länger,
"A Cayley theorem for posets" (`arXiv:2602.00210v1`):

- The five-element modular diamond lattice $\mathbf M_3 = \{0, a, b, c, 1\}$ (`M3Poset`,
  Figure 4), the complete classification and Hasse diagram of its 10 antichains
  (`natCard_antichain_m3`, `m3_antichain_hasse`, Figure 5), verification of the table for
  $f_a, f_b, f_1$, and $f := f_a \vee f_b$ (`m3_cayleyMap_table`), and the proof that
  $x \mapsto f_x$ fails to preserve joins (`cayleyMap_m3A_sup_m3B_ne`,
  `not_exists_latticeHom_cayleyMap_m3`).

## Main declarations

- `Papers.arxiv_2602_00210.M3Poset`,
  `Papers.arxiv_2602_00210.natCard_antichain_m3`,
  `Papers.arxiv_2602_00210.m3_antichain_hasse`,
  `Papers.arxiv_2602_00210.m3_cayleyMap_table`,
  `Papers.arxiv_2602_00210.cayleyMap_m3A_sup_m3B_ne`,
  `Papers.arxiv_2602_00210.not_exists_latticeHom_cayleyMap_m3`

## Source correspondence

- `Cha_Lae_Cayley.tex` (`arXiv:2602.00210v1`, Example 5,
  lines 251–338):
  - Figure 4 (modular lattice $\mathbf M_3$): `M3Poset`, `m3Zero`, `m3A`, `m3B`, `m3C`, `m3One`
  - Figure 5 (poset $(A(\mathbf M_3), \le)$ of 10 antichains): `m3AcEmpty`, `m3AcZero`,
    `m3AcA`, `m3AcB`, `m3AcC`, `m3AcAB`, `m3AcAC`, `m3AcBC`, `m3AcABC`, `m3AcOne`,
    `m3_antichain_mem_list`, `natCard_antichain_m3`, `m3_antichain_hasse`
  - Table of $f_a, f_b, f_1, f = f_a \vee f_b$ and join-preservation failure (lines 327–337):
    `m3_cayleyMap_table`, `cayleyMap_m3A_sup_m3B_ne`, `not_exists_latticeHom_cayleyMap_m3`

## Formalization Notes

None.
-/

@[expose] public section

open Order Set

namespace Papers.arxiv_2602_00210

private lemma not_mem_of_mem_of_lt_m3
    {P : Type*} [PartialOrder P] {A : Antichain P} {x y : P}
    (hx : x ∈ A) (hxy : x < y) : y ∉ A :=
  fun hy ↦ hxy.ne (A.eq hx hy hxy.le)

private lemma not_mem_of_mem_of_gt_m3
    {P : Type*} [PartialOrder P] {A : Antichain P} {x y : P}
    (hx : x ∈ A) (hyx : y < x) : y ∉ A :=
  fun hy ↦ hyx.ne (A.eq hy hx hyx.le)

private lemma singleton_lt_of_mem_m3 {P : Type*} [PartialOrder P] {A : Antichain P} {a b : P}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    Antichain.singleton a < A := by
  refine ⟨fun x hx ↦ ⟨a, ha, (Antichain.mem_singleton_iff.mp hx).le⟩, fun h ↦ ?_⟩
  obtain ⟨y, hy, hby⟩ := h b hb
  rw [Antichain.mem_singleton_iff.mp hy] at hby
  exact hab (A.eq hb ha hby).symm

section ExampleFive

/-- The five-element modular diamond lattice $\mathbf M_3 = \{0, a, b, c, 1\}$
(`ModularM (Fin 3)` from `PaperLib.Order.Lattice.ModularHeightTwo`, Figure 4). -/
abbrev M3Poset : Type := ModularM (Fin 3)

/-- Bottom element $0$ of $\mathbf M_3$. -/
abbrev m3Zero : M3Poset := ModularM.bot

/-- Atom $a$ of $\mathbf M_3$. -/
abbrev m3A : M3Poset := ModularM.atom 0

/-- Atom $b$ of $\mathbf M_3$. -/
abbrev m3B : M3Poset := ModularM.atom 1

/-- Atom $c$ of $\mathbf M_3$. -/
abbrev m3C : M3Poset := ModularM.atom 2

/-- Top element $1$ of $\mathbf M_3$. -/
abbrev m3One : M3Poset := ModularM.top

private lemma m3_cases (x : M3Poset) :
    x = m3Zero ∨ x = m3A ∨ x = m3B ∨ x = m3C ∨ x = m3One := by
  rcases x with _ | i | _
  · exact Or.inl rfl
  · fin_cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Finite enumeration of the five elements of `M3Poset`. -/
theorem m3Poset_mem_list (x : M3Poset) :
    x ∈ ([m3Zero, m3A, m3B, m3C, m3One] : List M3Poset) := by
  rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;> simp

/-- `M3Poset` is finite (cardinality 5), hence satisfies the Ascending Chain Condition. -/
theorem finite_m3Poset : Finite M3Poset := by
  refine Finite.of_surjective
    (fun k : Fin 5 ↦ ([m3Zero, m3A, m3B, m3C, m3One] : List M3Poset)[k]) fun x ↦ ?_
  rcases List.mem_iff_getElem.mp (m3Poset_mem_list x) with ⟨k, hk, hEq⟩
  exact ⟨⟨k, hk⟩, hEq⟩

/-- Empty antichain `∅` of $\mathbf M_3$ (bottom of Figure 5). -/
def m3AcEmpty : Antichain M3Poset := ⊥

/-- Singleton antichain `{0}` of $\mathbf M_3$. -/
def m3AcZero : Antichain M3Poset := Antichain.singleton m3Zero

/-- Singleton antichain `{a}` of $\mathbf M_3$. -/
def m3AcA : Antichain M3Poset := Antichain.singleton m3A

/-- Singleton antichain `{b}` of $\mathbf M_3$. -/
def m3AcB : Antichain M3Poset := Antichain.singleton m3B

/-- Singleton antichain `{c}` of $\mathbf M_3$. -/
def m3AcC : Antichain M3Poset := Antichain.singleton m3C

/-- Two-element antichain `{a, b}` of $\mathbf M_3$. -/
def m3AcAB : Antichain M3Poset :=
  ⟨{m3A, m3B}, by
    intro x hx y hy hne hle
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [ModularM.le_def]⟩

/-- Two-element antichain `{a, c}` of $\mathbf M_3$. -/
def m3AcAC : Antichain M3Poset :=
  ⟨{m3A, m3C}, by
    intro x hx y hy hne hle
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [ModularM.le_def]⟩

/-- Two-element antichain `{b, c}` of $\mathbf M_3$. -/
def m3AcBC : Antichain M3Poset :=
  ⟨{m3B, m3C}, by
    intro x hx y hy hne hle
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp_all [ModularM.le_def]⟩

/-- Three-element antichain `{a, b, c}` of $\mathbf M_3$. -/
def m3AcABC : Antichain M3Poset :=
  ⟨{m3A, m3B, m3C}, by
    intro x hx y hy hne hle
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp_all [ModularM.le_def]⟩

/-- Singleton antichain `{1}` of $\mathbf M_3$ (top of Figure 5). -/
def m3AcOne : Antichain M3Poset := Antichain.singleton m3One

private lemma m3_antichain_ext {A B : Antichain M3Poset}
    (h : ∀ x : M3Poset, x ∈ A ↔ x ∈ B) : A = B := by
  ext x
  exact h x

/-- Complete classification of the 10 antichains of $\mathbf M_3$ depicted in Figure 5. -/
theorem m3_antichain_mem_list (A : Antichain M3Poset) :
    A ∈ [m3AcEmpty, m3AcZero, m3AcA, m3AcB, m3AcC,
      m3AcAB, m3AcAC, m3AcBC, m3AcABC, m3AcOne] := by
  by_cases h0 : m3Zero ∈ A
  · have : A = m3AcZero := m3_antichain_ext fun x ↦ by
      rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [m3AcZero, h0,
          not_mem_of_mem_of_lt_m3 h0
            (show m3Zero < m3A by simp [lt_iff_le_and_ne, ModularM.le_def]),
          not_mem_of_mem_of_lt_m3 h0
            (show m3Zero < m3B by simp [lt_iff_le_and_ne, ModularM.le_def]),
          not_mem_of_mem_of_lt_m3 h0
            (show m3Zero < m3C by simp [lt_iff_le_and_ne, ModularM.le_def]),
          not_mem_of_mem_of_lt_m3 h0
            (show m3Zero < m3One by simp [lt_iff_le_and_ne, ModularM.le_def])]
    simp [this]
  by_cases h1 : m3One ∈ A
  · have : A = m3AcOne := m3_antichain_ext fun x ↦ by
      rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [m3AcOne, h1,
          not_mem_of_mem_of_gt_m3 h1
            (show m3Zero < m3One by simp [lt_iff_le_and_ne, ModularM.le_def]),
          not_mem_of_mem_of_gt_m3 h1
            (show m3A < m3One by simp [lt_iff_le_and_ne, ModularM.le_def]),
          not_mem_of_mem_of_gt_m3 h1
            (show m3B < m3One by simp [lt_iff_le_and_ne, ModularM.le_def]),
          not_mem_of_mem_of_gt_m3 h1
            (show m3C < m3One by simp [lt_iff_le_and_ne, ModularM.le_def])]
    simp [this]
  by_cases ha : m3A ∈ A <;> by_cases hb : m3B ∈ A <;> by_cases hc : m3C ∈ A
  · have : A = m3AcABC := m3_antichain_ext fun x ↦ by
      rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [m3AcABC, h0, ha, hb, hc, h1]
    simp [this]
  · have : A = m3AcAB := m3_antichain_ext fun x ↦ by
      rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [m3AcAB, h0, ha, hb, hc, h1]
    simp [this]
  · have : A = m3AcAC := m3_antichain_ext fun x ↦ by
      rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [m3AcAC, h0, ha, hb, hc, h1]
    simp [this]
  · have : A = m3AcA := m3_antichain_ext fun x ↦ by
      rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [m3AcA, h0, ha, hb, hc, h1]
    simp [this]
  · have : A = m3AcBC := m3_antichain_ext fun x ↦ by
      rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [m3AcBC, h0, ha, hb, hc, h1]
    simp [this]
  · have : A = m3AcB := m3_antichain_ext fun x ↦ by
      rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [m3AcB, h0, ha, hb, hc, h1]
    simp [this]
  · have : A = m3AcC := m3_antichain_ext fun x ↦ by
      rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [m3AcC, h0, ha, hb, hc, h1]
    simp [this]
  · have : A = m3AcEmpty := m3_antichain_ext fun x ↦ by
      rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;>
        simp [m3AcEmpty, h0, ha, hb, hc, h1]
    simp [this]

private def m3AntichainEnum : Fin 10 → Antichain M3Poset
  | 0 => m3AcEmpty
  | 1 => m3AcZero
  | 2 => m3AcA
  | 3 => m3AcB
  | 4 => m3AcC
  | 5 => m3AcAB
  | 6 => m3AcAC
  | 7 => m3AcBC
  | 8 => m3AcABC
  | 9 => m3AcOne

private noncomputable def m3Sig (A : Antichain M3Poset) : List Bool := by
  classical
  exact [decide (m3Zero ∈ A), decide (m3A ∈ A), decide (m3B ∈ A),
    decide (m3C ∈ A), decide (m3One ∈ A)]

private def m3SigTable : List (List Bool) :=
  [ [false, false, false, false, false],
    [true,  false, false, false, false],
    [false, true,  false, false, false],
    [false, false, true,  false, false],
    [false, false, false, true,  false],
    [false, true,  true,  false, false],
    [false, true,  false, true,  false],
    [false, false, true,  true,  false],
    [false, true,  true,  true,  false],
    [false, false, false, false, true] ]

private lemma m3Sig_enum (i : Fin 10) :
    m3Sig (m3AntichainEnum i) = m3SigTable.getD i [] := by
  fin_cases i <;>
    simp [m3Sig, m3SigTable, m3AntichainEnum, m3AcEmpty, m3AcZero, m3AcA, m3AcB, m3AcC,
      m3AcAB, m3AcAC, m3AcBC, m3AcABC, m3AcOne, m3Zero, m3A, m3B, m3C, m3One]

private lemma m3AntichainEnum_injective :
    Function.Injective m3AntichainEnum := by
  intro i j hij
  have h := congrArg m3Sig hij
  rw [m3Sig_enum i, m3Sig_enum j] at h
  clear hij
  revert i j
  decide

private lemma m3AntichainEnum_surjective :
    Function.Surjective m3AntichainEnum := by
  intro A
  have h := m3_antichain_mem_list A
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩

/-- The poset $A(\mathbf M_3)$ of antichains of $\mathbf M_3$ has cardinality `10` (Figure 5). -/
theorem natCard_antichain_m3 :
    Nat.card (Antichain M3Poset) = 10 := by
  rw [← Nat.card_fin 10]
  exact (Nat.card_eq_of_bijective m3AntichainEnum
    ⟨m3AntichainEnum_injective, m3AntichainEnum_surjective⟩).symm

/-- **Figure 5 (`arXiv:2602.00210v1`, Example 5)**: Hasse diagram order relations on the 10
antichains of $\mathbf M_3$: $\emptyset < \{0\} < \{a\}, \{b\}, \{c\}$, $\{a\}, \{b\} < \{a, b\}$,
$\{a\}, \{c\} < \{a, c\}$, $\{b\}, \{c\} < \{b, c\}$, and
$\{a, b\}, \{a, c\}, \{b, c\} < \{a, b, c\} < \{1\}$. -/
theorem m3_antichain_hasse :
    m3AcEmpty < m3AcZero ∧
      m3AcZero < m3AcA ∧ m3AcZero < m3AcB ∧ m3AcZero < m3AcC ∧
      m3AcA < m3AcAB ∧ m3AcB < m3AcAB ∧
      m3AcA < m3AcAC ∧ m3AcC < m3AcAC ∧
      m3AcB < m3AcBC ∧ m3AcC < m3AcBC ∧
      m3AcAB < m3AcABC ∧ m3AcAC < m3AcABC ∧ m3AcBC < m3AcABC ∧
      m3AcABC < m3AcOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x hx ↦ False.elim hx, fun h ↦ ?_⟩
    obtain ⟨y, hy, _⟩ := h m3Zero rfl
    exact False.elim hy
  · refine ⟨fun x hx ↦ ⟨m3A, rfl, (Antichain.mem_singleton_iff.mp hx).symm ▸
        (by simp [ModularM.le_def])⟩, fun h ↦ ?_⟩
    obtain ⟨y, hy, hay⟩ := h m3A rfl
    simp [Antichain.mem_singleton_iff.mp hy, ModularM.le_def] at hay
  · refine ⟨fun x hx ↦ ⟨m3B, rfl, (Antichain.mem_singleton_iff.mp hx).symm ▸
        (by simp [ModularM.le_def])⟩, fun h ↦ ?_⟩
    obtain ⟨y, hy, hby⟩ := h m3B rfl
    simp [Antichain.mem_singleton_iff.mp hy, ModularM.le_def] at hby
  · refine ⟨fun x hx ↦ ⟨m3C, rfl, (Antichain.mem_singleton_iff.mp hx).symm ▸
        (by simp [ModularM.le_def])⟩, fun h ↦ ?_⟩
    obtain ⟨y, hy, hcy⟩ := h m3C rfl
    simp [Antichain.mem_singleton_iff.mp hy, ModularM.le_def] at hcy
  · exact singleton_lt_of_mem_m3 (Or.inl rfl) (Or.inr rfl) (by decide)
  · exact singleton_lt_of_mem_m3 (Or.inr rfl) (Or.inl rfl) (by decide)
  · exact singleton_lt_of_mem_m3 (Or.inl rfl) (Or.inr rfl) (by decide)
  · exact singleton_lt_of_mem_m3 (Or.inr rfl) (Or.inl rfl) (by decide)
  · exact singleton_lt_of_mem_m3 (Or.inl rfl) (Or.inr rfl) (by decide)
  · exact singleton_lt_of_mem_m3 (Or.inr rfl) (Or.inl rfl) (by decide)
  · refine ⟨?_, fun h ↦ ?_⟩
    · rintro x (rfl | rfl)
      · exact ⟨m3A, Or.inl rfl, le_rfl⟩
      · exact ⟨m3B, Or.inr (Or.inl rfl), le_rfl⟩
    · obtain ⟨y, hy, hcy⟩ := h m3C (Or.inr (Or.inr rfl))
      rcases hy with rfl | rfl <;> simp [ModularM.le_def] at hcy
  · refine ⟨?_, fun h ↦ ?_⟩
    · rintro x (rfl | rfl)
      · exact ⟨m3A, Or.inl rfl, le_rfl⟩
      · exact ⟨m3C, Or.inr (Or.inr rfl), le_rfl⟩
    · obtain ⟨y, hy, hby⟩ := h m3B (Or.inr (Or.inl rfl))
      rcases hy with rfl | rfl <;> simp [ModularM.le_def] at hby
  · refine ⟨?_, fun h ↦ ?_⟩
    · rintro x (rfl | rfl)
      · exact ⟨m3B, Or.inr (Or.inl rfl), le_rfl⟩
      · exact ⟨m3C, Or.inr (Or.inr rfl), le_rfl⟩
    · obtain ⟨y, hy, hay⟩ := h m3A (Or.inl rfl)
      rcases hy with rfl | rfl <;> simp [ModularM.le_def] at hay
  · refine ⟨?_, fun h ↦ ?_⟩
    · rintro x (rfl | rfl | rfl) <;> exact ⟨m3One, rfl, by simp [ModularM.le_def]⟩
    · obtain ⟨y, hy, h1y⟩ := h m3One rfl
      rcases hy with rfl | rfl | rfl <;> simp [ModularM.le_def] at h1y

local instance instFiniteM3Poset : Finite M3Poset := finite_m3Poset

/-- Join of `{a}` and `{b}` in `Antichain M3Poset` equals `{a, b}` (`m3AcAB`). -/
theorem m3AcA_sup_m3AcB :
    m3AcA ⊔ m3AcB = m3AcAB := by
  ext x
  simp only [Antichain.mem_sup_iff, Maximal, Set.mem_union, m3AcA, m3AcB, m3AcAB,
    Antichain.coe_singleton, Set.mem_singleton_iff, Antichain.mem_mk, Set.mem_insert_iff]
  rcases m3_cases x with rfl | rfl | rfl | rfl | rfl <;> simp [ModularM.le_def]

/-- **Table of $f_a, f_b, f_1$, and $f := f_a \vee f_b$ (`arXiv:2602.00210v1`, Example 5,
lines 327–335)**: Exact evaluation at all five elements $0, a, b, c, 1 \in \mathbf M_3$. -/
theorem m3_cayleyMap_table :
    (cayleyMap m3A m3Zero = m3AcZero ∧ cayleyMap m3A m3A = m3AcA ∧
      cayleyMap m3A m3B = m3AcZero ∧ cayleyMap m3A m3C = m3AcZero ∧
      cayleyMap m3A m3One = m3AcA) ∧
    (cayleyMap m3B m3Zero = m3AcZero ∧ cayleyMap m3B m3A = m3AcZero ∧
      cayleyMap m3B m3B = m3AcB ∧ cayleyMap m3B m3C = m3AcZero ∧
      cayleyMap m3B m3One = m3AcB) ∧
    (cayleyMap m3One m3Zero = m3AcZero ∧ cayleyMap m3One m3A = m3AcA ∧
      cayleyMap m3One m3B = m3AcB ∧ cayleyMap m3One m3C = m3AcC ∧
      cayleyMap m3One m3One = m3AcOne) ∧
    ((cayleyMap m3A ⊔ cayleyMap m3B) m3Zero = m3AcZero ∧
      (cayleyMap m3A ⊔ cayleyMap m3B) m3A = m3AcA ∧
      (cayleyMap m3A ⊔ cayleyMap m3B) m3B = m3AcB ∧
      (cayleyMap m3A ⊔ cayleyMap m3B) m3C = m3AcZero ∧
      (cayleyMap m3A ⊔ cayleyMap m3B) m3One = m3AcAB) := by
  have hA : cayleyMap m3A m3Zero = m3AcZero ∧ cayleyMap m3A m3A = m3AcA ∧
      cayleyMap m3A m3B = m3AcZero ∧ cayleyMap m3A m3C = m3AcZero ∧
      cayleyMap m3A m3One = m3AcA := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [cayleyMap_eq_singleton_inf]
      simp [m3AcZero, m3AcA, m3Zero, m3A, m3B, m3C, m3One]
  have hB : cayleyMap m3B m3Zero = m3AcZero ∧ cayleyMap m3B m3A = m3AcZero ∧
      cayleyMap m3B m3B = m3AcB ∧ cayleyMap m3B m3C = m3AcZero ∧
      cayleyMap m3B m3One = m3AcB := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [cayleyMap_eq_singleton_inf]
      simp [m3AcZero, m3AcB, m3Zero, m3A, m3B, m3C, m3One]
  have h1 : cayleyMap m3One m3Zero = m3AcZero ∧ cayleyMap m3One m3A = m3AcA ∧
      cayleyMap m3One m3B = m3AcB ∧ cayleyMap m3One m3C = m3AcC ∧
      cayleyMap m3One m3One = m3AcOne := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [cayleyMap_eq_singleton_inf]
      simp [m3AcZero, m3AcA, m3AcB, m3AcC, m3AcOne, m3Zero, m3A, m3B, m3C, m3One]
  refine ⟨hA, hB, h1, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Pi.sup_apply, hA.1, hB.1, sup_idem]
  · rw [Pi.sup_apply, hA.2.1, hB.2.1, sup_eq_left.mpr (le_of_lt m3_antichain_hasse.2.1)]
  · rw [Pi.sup_apply, hA.2.2.1, hB.2.2.1, sup_eq_right.mpr (le_of_lt m3_antichain_hasse.2.2.1)]
  · rw [Pi.sup_apply, hA.2.2.2.1, hB.2.2.2.1, sup_idem]
  · rw [Pi.sup_apply, hA.2.2.2.2, hB.2.2.2.2, m3AcA_sup_m3AcB]

/-- **Failure of join preservation (`arXiv:2602.00210v1`, Example 5, line 337)**:
In $\mathbf M_3$, $f_{a \vee b} = f_1 \ne f_a \vee f_b = f$, since
$f_{a \vee b}(1) = \{1\} \ne \{a, b\} = (f_a \vee f_b)(1)$. -/
theorem cayleyMap_m3A_sup_m3B_ne :
    cayleyMap (m3A ⊔ m3B) ≠ cayleyMap m3A ⊔ cayleyMap m3B := by
  intro heq
  have h1 : cayleyMap (m3A ⊔ m3B) m3One = (cayleyMap m3A ⊔ cayleyMap m3B) m3One :=
    congrFun heq m3One
  have hab : m3A ⊔ m3B = m3One := ModularM.atom_sup_atom_of_ne (by decide)
  rw [hab, m3_cayleyMap_table.2.2.1.2.2.2.2, m3_cayleyMap_table.2.2.2.2.2.2.2] at h1
  have hmem : m3One ∈ m3AcAB := h1 ▸ (Antichain.mem_singleton_iff.mpr rfl : m3One ∈ m3AcOne)
  simp [m3AcAB, m3One, m3A, m3B] at hmem

/-- **Remark 4 & Example 5 (`arXiv:2602.00210v1`)**: Even when $\mathbf P$ is a modular lattice
satisfying the Ascending Chain Condition and both $(A(\mathbf P), \le)$ and
$((A(\mathbf P))^P, \le)$ are lattices, the Cayley embedding $a \mapsto f_a$ need not be a
lattice homomorphism. -/
theorem not_exists_latticeHom_cayleyMap_m3 :
    ¬ ∃ φ : LatticeHom M3Poset (M3Poset → Antichain M3Poset),
      (φ : M3Poset → M3Poset → Antichain M3Poset) = cayleyMap := by
  rintro ⟨φ, hφ⟩
  apply cayleyMap_m3A_sup_m3B_ne
  rw [← hφ, map_sup]

end ExampleFive

end Papers.arxiv_2602_00210
