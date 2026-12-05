module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_39246.Construction

import Mathlib.Basic.Countable.Basic

/-!
# Core Tree Subdcpo `C₀ ⊆ P₁` and Lemma 4.7

This module defines the core tree subdcpo `coreSet k δ r₀` ($C_0 \subseteq P_1$), its local tops
`coreTop k δ r₀ s` ($t_s$), non-principal slices `coreSlice k δ r₀ s` ($P_{r_s}$), and
principal-index chains `coreNatChain k δ r₀ s` ($A_s$), and formalizes Lemma 4.7 of Zhengmao He,
"The product of two Scott sober complete lattices is not always Scott sober" (`arXiv:2609.39246`):

- **Lemma 4.7** (`coreSet_isLUB_eq_coreTop_of_coreSlice_le`): if `E ⊆ C₀` is nonempty and directed
  with `IsLUB E u`, `u ∉ E`, and `x ∈ P_{r_s}` satisfies `x ≤ u`, then `u = t_s`.

## Main declarations

- `Papers.arxiv_2609_39246.TreeWord`: possibly empty finite words `List ℕ`.
- `Papers.arxiv_2609_39246.prependWord`: prepending `r₀` to `s : TreeWord` to form `Word`.
- `Papers.arxiv_2609_39246.coreNode`, `Papers.arxiv_2609_39246.coreTop`,
  `Papers.arxiv_2609_39246.coreSet`, `Papers.arxiv_2609_39246.coreSlice`,
  `Papers.arxiv_2609_39246.coreNatChain`: the core tree subdcpo $C_0 \subseteq P_1$ and its
  slices.
- `Papers.arxiv_2609_39246.directedOn_no_greatest_coreSet`,
  `Papers.arxiv_2609_39246.coreSet_isLUB_iff`: directed-join structure of `coreSet k δ r₀`.
- `Papers.arxiv_2609_39246.coreSet_isLUB_eq_coreTop_of_coreSlice_le` (Lemma 4.7).

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "Main Results", Lemma 4.7 (compiled lines 464–490).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

/-! ### 1. Core Tree Subdcpo `C₀ ⊆ P₁` and Slices `P_{r_s}`, `A_s` -/

/-- Possibly empty finite words over `ℕ`, representing $\mathcal{T}_0 = \{\varepsilon\} \cup
\mathbb{N}^{<\omega}$. -/
abbrev TreeWord : Type := List ℕ

/-- Prepend a fixed root symbol `r₀ : ℕ` to a tree word `s : TreeWord` to form `r₀.s ∈ Word`. -/
@[expose] def prependWord (r₀ : ℕ) (s : TreeWord) : Word := Word.ofCons r₀ s

/-- Unfolding equation for `prependWord`. -/
theorem prependWord_def (r₀ : ℕ) (s : TreeWord) : prependWord r₀ s = Word.ofCons r₀ s := rfl

@[simp] theorem prependWord_inj {r₀ : ℕ} {s₁ s₂ : TreeWord} :
    prependWord r₀ s₁ = prependWord r₀ s₂ ↔ s₁ = s₂ := by
  simp [prependWord]

/-- Element `(f δ (r₀.s), k, z)` in `DcpoP1` indexed by `s : TreeWord` and `z : BaseL`. -/
@[expose] def coreNode (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) (z : BaseL) : DcpoP1 :=
  DcpoP1.base ⟨f δ (prependWord r₀ s), k, z⟩

/-- Unfolding equation for `coreNode`. -/
theorem coreNode_def (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) (z : BaseL) :
    coreNode k δ r₀ s z = DcpoP1.base ⟨f δ (Word.ofCons r₀ s), k, z⟩ := rfl

@[simp] theorem coreNode_inj {k : ℕ} {δ : Delta} {r₀ : ℕ} {s₁ s₂ : TreeWord} {z₁ z₂ : BaseL} :
    coreNode k δ r₀ s₁ z₁ = coreNode k δ r₀ s₂ z₂ ↔ s₁ = s₂ ∧ z₁ = z₂ := by
  simp [coreNode_def]

/-- Local top element $t_s = T_{m_s, k} = (m_s, k, \top)$ at `s : TreeWord`. -/
@[expose] def coreTop (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) : DcpoP1 :=
  coreNode k δ r₀ s .top

/-- Unfolding equation for `coreTop`. -/
theorem coreTop_def (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) :
    coreTop k δ r₀ s = coreNode k δ r₀ s .top := rfl

@[simp] theorem coreTop_inj {k : ℕ} {δ : Delta} {r₀ : ℕ} {s₁ s₂ : TreeWord} :
    coreTop k δ r₀ s₁ = coreTop k δ r₀ s₂ ↔ s₁ = s₂ := by
  simp [coreTop_def]

@[simp] theorem coreNode_eq_coreTop_iff {k : ℕ} {δ : Delta} {r₀ : ℕ} {s₁ s₂ : TreeWord}
    {z : BaseL} :
    coreNode k δ r₀ s₁ z = coreTop k δ r₀ s₂ ↔ s₁ = s₂ ∧ z = .top := by
  simp [coreTop_def]

/-- Core subdcpo $C_0 = \{(m_s, k, z) \mid s \in \mathcal{T}_0,\, z \in L\} \subseteq P_1$. -/
@[expose] def coreSet (k : ℕ) (δ : Delta) (r₀ : ℕ) : Set DcpoP1 :=
  {x | ∃ (s : TreeWord) (z : BaseL), x = coreNode k δ r₀ s z}

/-- Unfolding equation for `coreSet`. -/
theorem coreSet_def (k : ℕ) (δ : Delta) (r₀ : ℕ) :
    coreSet k δ r₀ = {x | ∃ (s : TreeWord) (z : BaseL), x = coreNode k δ r₀ s z} := rfl

@[simp] theorem mem_coreSet_iff {k : ℕ} {δ : Delta} {r₀ : ℕ} {x : DcpoP1} :
    x ∈ coreSet k δ r₀ ↔ ∃ (s : TreeWord) (z : BaseL), x = coreNode k δ r₀ s z := Iff.rfl

theorem coreNode_mem_coreSet (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) (z : BaseL) :
    coreNode k δ r₀ s z ∈ coreSet k δ r₀ := ⟨s, z, rfl⟩

theorem coreTop_mem_coreSet (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) :
    coreTop k δ r₀ s ∈ coreSet k δ r₀ := ⟨s, .top, rfl⟩

/-- Non-principal slice $P_{r_s}$ at `s : TreeWord`. -/
@[expose] def coreSlice (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) : Set DcpoP1 :=
  {x | (∃ (j : ℕ) (γ : Delta), γ ≠ δ ∧ x = coreNode k δ r₀ s (.elem γ (.nat j))) ∨
    (∃ (w : Word) (γ : Delta), x = coreNode k δ r₀ s (.elem γ (.word w)))}

/-- Unfolding equation for `coreSlice`. -/
theorem coreSlice_def (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) :
    coreSlice k δ r₀ s =
      {x | (∃ (j : ℕ) (γ : Delta), γ ≠ δ ∧ x = coreNode k δ r₀ s (.elem γ (.nat j))) ∨
        (∃ (w : Word) (γ : Delta), x = coreNode k δ r₀ s (.elem γ (.word w)))} := rfl

@[simp] theorem mem_coreSlice_iff {k : ℕ} {δ : Delta} {r₀ : ℕ} {s : TreeWord} {x : DcpoP1} :
    x ∈ coreSlice k δ r₀ s ↔
      (∃ (j : ℕ) (γ : Delta), γ ≠ δ ∧ x = coreNode k δ r₀ s (.elem γ (.nat j))) ∨
        (∃ (w : Word) (γ : Delta), x = coreNode k δ r₀ s (.elem γ (.word w))) := Iff.rfl

/-- `coreSlice k δ r₀ s` is contained in `coreSet k δ r₀`. -/
theorem coreSlice_subset_coreSet (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) :
    coreSlice k δ r₀ s ⊆ coreSet k δ r₀ := by
  rintro x (⟨j, γ, _, rfl⟩ | ⟨w, γ, rfl⟩) <;> exact coreNode_mem_coreSet _ _ _ _ _

/-- Principal-index chain $A_s = \{(m_s, k, j_{a,b}) \mid j \in \mathbb{N}\}$ at `s : TreeWord`. -/
@[expose] def coreNatChain (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) : Set DcpoP1 :=
  {x | ∃ j : ℕ, x = coreNode k δ r₀ s (.elem δ (.nat j))}

/-- Unfolding equation for `coreNatChain`. -/
theorem coreNatChain_def (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) :
    coreNatChain k δ r₀ s = {x | ∃ j : ℕ, x = coreNode k δ r₀ s (.elem δ (.nat j))} := rfl

@[simp] theorem mem_coreNatChain_iff {k : ℕ} {δ : Delta} {r₀ : ℕ} {s : TreeWord}
    {x : DcpoP1} :
    x ∈ coreNatChain k δ r₀ s ↔ ∃ j : ℕ, x = coreNode k δ r₀ s (.elem δ (.nat j)) := Iff.rfl

/-- `coreNatChain k δ r₀ s` is contained in `coreSet k δ r₀`. -/
theorem coreNatChain_subset_coreSet (k : ℕ) (δ : Delta) (r₀ : ℕ) (s : TreeWord) :
    coreNatChain k δ r₀ s ⊆ coreSet k δ r₀ := by
  rintro x ⟨j, rfl⟩; exact coreNode_mem_coreSet _ _ _ _ _

/-- Every element of `coreSlice k δ r₀ s` is strictly below `coreTop k δ r₀ s`. -/
theorem coreSlice_lt_coreTop {k : ℕ} {δ : Delta} {r₀ : ℕ} {s : TreeWord} {x : DcpoP1}
    (hx : x ∈ coreSlice k δ r₀ s) : x < coreTop k δ r₀ s := by
  rcases hx with ⟨j, γ, _, rfl⟩ | ⟨w, γ, rfl⟩
  · refine lt_of_le_not_ge (BaseB.le_of_val_le le_top) fun hge ↦ ?_
    have heq := BaseB.topAt_le_iff.mp hge
    simp [BaseB.topAt_def] at heq
  · refine lt_of_le_not_ge (BaseB.le_of_val_le le_top) fun hge ↦ ?_
    have heq := BaseB.topAt_le_iff.mp hge
    simp [BaseB.topAt_def] at heq

/-- Every element of `coreSlice k δ r₀ s` is less than or equal to `coreTop k δ r₀ s`. -/
theorem coreSlice_le_coreTop {k : ℕ} {δ : Delta} {r₀ : ℕ} {s : TreeWord} {x : DcpoP1}
    (hx : x ∈ coreSlice k δ r₀ s) : x ≤ coreTop k δ r₀ s :=
  (coreSlice_lt_coreTop hx).le

/-- Ordering between `(m_s, k, j_{a,b})` and `t_{s ++ [l]}`. -/
@[simp] theorem coreNode_elem_nat_le_coreTop_snoc_iff (k : ℕ) (δ : Delta) (r₀ : ℕ)
    (s : TreeWord) (j l : ℕ) :
    coreNode k δ r₀ s (.elem δ (.nat j)) ≤ coreTop k δ r₀ (s ++ [l]) ↔ j ≤ l := by
  rw [coreNode_def, coreTop_def, coreNode_def, DcpoP1.base_le_base_iff, ← Word.snoc_ofCons]
  exact BaseB.elem_nat_le_topAt_same_iff δ k (Word.ofCons r₀ s) j l

/-- Strict ordering between `(m_s, k, j_{a,b})` and `t_{s ++ [l]}`. -/
@[simp] theorem coreNode_elem_nat_lt_coreTop_snoc_iff (k : ℕ) (δ : Delta) (r₀ : ℕ)
    (s : TreeWord) (j l : ℕ) :
    coreNode k δ r₀ s (.elem δ (.nat j)) < coreTop k δ r₀ (s ++ [l]) ↔ j ≤ l := by
  refine ⟨fun h ↦ (coreNode_elem_nat_le_coreTop_snoc_iff k δ r₀ s j l).mp h.le, fun h ↦ ?_⟩
  refine lt_of_le_of_ne ((coreNode_elem_nat_le_coreTop_snoc_iff k δ r₀ s j l).mpr h) ?_
  simp

/-- An element of `coreSlice k δ r₀ s` lies below `coreTop k δ r₀ s'` if and only if `s = s'`. -/
theorem coreSlice_le_coreTop_iff {k : ℕ} {δ : Delta} {r₀ : ℕ} {s s' : TreeWord} {x : DcpoP1}
    (hx : x ∈ coreSlice k δ r₀ s) : x ≤ coreTop k δ r₀ s' ↔ s = s' := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ coreSlice_le_coreTop hx⟩
  rcases hx with ⟨j, γ, hγδ, rfl⟩ | ⟨w, γ, rfl⟩
  · rw [coreNode_def, coreTop_def, coreNode_def, DcpoP1.base_le_base_iff] at hle
    rcases BaseB.le_topAt_iff.mp hle with ⟨hfst, _⟩ | ⟨_, _, _, _, hu, _, _⟩ |
      ⟨δ', _, _, _, hu, hf, _⟩ | ⟨δ', _, _, _, _, hu, hf, _⟩
    · exact (Word.ofCons_inj.mp (f_eq_f_iff.mp hfst).2).2
    · simp at hu
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at hu
      rcases hu with ⟨_, _, rfl, _⟩
      exact absurd (f_eq_f_iff.mp hf).1.symm hγδ
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at hu
      rcases hu with ⟨_, _, rfl, _⟩
      exact absurd (f_eq_f_iff.mp hf).1.symm hγδ
  · rw [coreNode_def, coreTop_def, coreNode_def, DcpoP1.base_le_base_iff] at hle
    rcases BaseB.le_topAt_iff.mp hle with ⟨hfst, _⟩ | ⟨_, _, _, _, _, _, hsnd⟩ |
      ⟨_, _, _, _, hu, _, _⟩ | ⟨_, _, _, _, _, hu, _, _⟩
    · exact (Word.ofCons_inj.mp (f_eq_f_iff.mp hfst).2).2
    · simp at hsnd
    · simp at hu
    · simp at hu

/-- Any element `y ∈ coreSet k δ r₀` above `x ∈ coreSlice k δ r₀ s` belongs either to
`coreSlice k δ r₀ s` or equals `coreTop k δ r₀ s`. -/
theorem coreSlice_le_coreSet_cases {k : ℕ} {δ : Delta} {r₀ : ℕ} {s : TreeWord} {x y : DcpoP1}
    (hx : x ∈ coreSlice k δ r₀ s) (hy : y ∈ coreSet k δ r₀) (hxy : x ≤ y) :
    y ∈ coreSlice k δ r₀ s ∨ y = coreTop k δ r₀ s := by
  obtain ⟨s', z, rfl⟩ := hy
  cases z with
  | top =>
    right
    have hs : s = s' := (coreSlice_le_coreTop_iff hx).mp hxy
    simp [coreTop_def, hs]
  | elem γ' m' =>
    left
    rcases hx with ⟨j, γ, hγδ, rfl⟩ | ⟨w, γ, rfl⟩
    · rw [coreNode_def, coreNode_def, DcpoP1.base_le_base_iff] at hxy
      obtain ⟨hfst, _, hval⟩ := BaseB.le_of_val_ne_top hxy (by simp)
      have hs : s = s' := (Word.ofCons_inj.mp (f_eq_f_iff.mp hfst).2).2
      subst hs
      obtain ⟨rfl, hm⟩ := (BaseL.elem_le_elem_iff _ _ _ _).mp hval
      obtain ⟨j', _, rfl⟩ := BaseM.nat_le_iff.mp hm
      exact Or.inl ⟨j', γ, hγδ, rfl⟩
    · rw [coreNode_def, coreNode_def, DcpoP1.base_le_base_iff] at hxy
      obtain ⟨hfst, _, hval⟩ := BaseB.le_of_val_ne_top hxy (by simp)
      have hs : s = s' := (Word.ofCons_inj.mp (f_eq_f_iff.mp hfst).2).2
      subst hs
      obtain ⟨rfl, hm⟩ := (BaseL.elem_le_elem_iff _ _ _ _).mp hval
      obtain ⟨w', _, rfl⟩ := BaseM.word_le_iff.mp hm
      exact Or.inr ⟨w', γ, rfl⟩

/-- `coreSlice k δ r₀ s` and `coreNatChain k δ r₀ s'` are disjoint for all `s, s'`. -/
theorem coreSlice_disjoint_coreNatChain (k : ℕ) (δ : Delta) (r₀ : ℕ) (s s' : TreeWord) :
    Disjoint (coreSlice k δ r₀ s) (coreNatChain k δ r₀ s') := by
  rw [disjoint_left]
  rintro x hx ⟨j, rfl⟩
  rcases hx with ⟨j', γ, hγδ, heq⟩ | ⟨w, γ, heq⟩
  · simp only [coreNode_inj, BaseL.elem.injEq, BaseM.nat.injEq] at heq
    exact hγδ heq.2.1.symm
  · simp at heq

/-- `coreTop k δ r₀ s'` does not belong to `coreSlice k δ r₀ s`. -/
theorem coreTop_not_mem_coreSlice (k : ℕ) (δ : Delta) (r₀ : ℕ) (s s' : TreeWord) :
    coreTop k δ r₀ s' ∉ coreSlice k δ r₀ s := by
  rintro (⟨_, _, _, heq⟩ | ⟨_, _, heq⟩) <;> simp [coreTop_def] at heq

/-- Distinct tree words `s₁ ≠ s₂` yield disjoint slices `coreSlice k δ r₀ s₁` and
`coreSlice k δ r₀ s₂`. -/
theorem coreSlice_disjoint_of_ne {k : ℕ} {δ : Delta} {r₀ : ℕ} {s₁ s₂ : TreeWord}
    (hne : s₁ ≠ s₂) : Disjoint (coreSlice k δ r₀ s₁) (coreSlice k δ r₀ s₂) := by
  rw [disjoint_left]
  rintro x hx₁ hx₂
  rcases hx₁ with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases hx₂ with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ <;>
    simp only [coreNode_inj] at heq <;>
    exact hne heq.1

/-- Partition of `coreSet k δ r₀` into slices `coreSlice`, tops `coreTop`, and principal-index
chains `coreNatChain`. -/
theorem coreSet_partition (k : ℕ) (δ : Delta) (r₀ : ℕ) {x : DcpoP1}
    (hx : x ∈ coreSet k δ r₀) :
    (∃ s : TreeWord, x ∈ coreSlice k δ r₀ s) ∨
      (∃ s : TreeWord, x = coreTop k δ r₀ s) ∨
      (∃ (s : TreeWord) (j : ℕ), x = coreNode k δ r₀ s (.elem δ (.nat j))) := by
  obtain ⟨s, z, rfl⟩ := hx
  cases z with
  | top => exact Or.inr (Or.inl ⟨s, rfl⟩)
  | elem γ m =>
    cases m with
    | word w => exact Or.inl ⟨s, Or.inr ⟨w, γ, rfl⟩⟩
    | nat j =>
      by_cases hγ : γ = δ
      · subst hγ; exact Or.inr (Or.inr ⟨s, j, rfl⟩)
      · exact Or.inl ⟨s, Or.inl ⟨j, γ, hγ, rfl⟩⟩

/-- `coreSet k δ r₀` is countable. -/
theorem countable_coreSet (k : ℕ) (δ : Delta) (r₀ : ℕ) :
    Countable (coreSet k δ r₀) := by
  have _ : Countable Word := Function.Injective.countable (f := Word.val) fun _ _ ↦ Word.ext
  have _ : Countable Delta :=
    Function.Injective.countable (f := fun d : Delta ↦ (d.fst, d.snd)) fun _ _ h ↦
      Delta.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have _ : Countable BaseM :=
    Function.Injective.countable
      (f := fun x : BaseM ↦ match x with | .nat n => Sum.inl n | .word w => Sum.inr w)
      fun x y h ↦ by
        cases x <;> cases y <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;>
          subst h <;> rfl
  have _ : Countable BaseL :=
    Function.Injective.countable
      (f := fun z : BaseL ↦ match z with | .top => none | .elem δ x => some (δ, x))
      fun z₁ z₂ h ↦ by
        cases z₁ <;> cases z₂ <;>
          simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
        · rw [h.1, h.2]
        · rfl
  have hsub : coreSet k δ r₀ ⊆ range (fun p : TreeWord × BaseL ↦ coreNode k δ r₀ p.1 p.2) := by
    rintro _ ⟨s, z, rfl⟩
    exact ⟨(s, z), rfl⟩
  exact Set.countable_coe_iff.mpr ((countable_range _).mono hsub)

/-! ### 2. Subdcpo Structure and Lemma 4.7 -/

/-- Every nonempty upward-directed subset `D ⊆ coreSet k δ r₀` without a greatest element has a
unique `s : TreeWord` with `IsLUB D (coreTop k δ r₀ s)`, and lies entirely inside either
`coreSlice k δ r₀ s` or `coreNatChain k δ r₀ s`. -/
theorem directedOn_no_greatest_coreSet {k : ℕ} {δ : Delta} {r₀ : ℕ} {D : Set DcpoP1}
    (hDsub : D ⊆ coreSet k δ r₀) (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    (hDnog : ¬ ∃ g, IsGreatest D g) :
    ∃! s : TreeWord, IsLUB D (coreTop k δ r₀ s) ∧
      (D ⊆ coreSlice k δ r₀ s ∨
        (D ⊆ coreNatChain k δ r₀ s ∧
          {j : ℕ | coreNode k δ r₀ s (.elem δ (.nat j)) ∈ D}.Infinite)) := by
  rcases directedOn_no_greatest_p1 hDne hDdir hDnog with
    ⟨D_B, m, n, hDBne, hDBdir, hDeq, hDB_LUB, hD_LUB⟩ | ⟨h, hchain, _, _, _⟩
  · have hDBnog : ¬ ∃ g, IsGreatest D_B g := by
      rintro ⟨g, hgD, hgmax⟩
      refine hDnog ⟨DcpoP1.base g, hDeq ▸ mem_image_of_mem DcpoP1.base hgD, ?_⟩
      intro _ hx
      rw [hDeq] at hx
      rcases hx with ⟨b, hbD, rfl⟩
      exact hgmax hbD
    obtain ⟨m', n', γ, hcases, hDB_LUB', _⟩ := directedOn_no_greatest_baseB hDBne hDBdir hDBnog
    have htop_eq := hDB_LUB.unique hDB_LUB'
    obtain ⟨rfl, rfl⟩ := (BaseB.topAt_inj.mp htop_eq).symm
    obtain ⟨x₀, hx₀D⟩ := hDne
    obtain ⟨s, z, rfl⟩ := hDsub hx₀D
    have hb₀ : (⟨f δ (Word.ofCons r₀ s), k, z⟩ : BaseB) ∈ D_B := by
      have hx₀' : DcpoP1.base ⟨f δ (Word.ofCons r₀ s), k, z⟩ ∈ DcpoP1.base '' D_B := hDeq ▸ hx₀D
      rcases hx₀' with ⟨b, hbD, hbeq⟩
      exact DcpoP1.base.inj hbeq ▸ hbD
    have hmn : m = f δ (Word.ofCons r₀ s) ∧ n = k := by
      rcases hcases with ⟨hsub, _⟩ | ⟨hsub, _, _⟩
      · obtain ⟨j, hj⟩ := hsub _ hb₀
        simp only [BaseB.mk.injEq] at hj
        exact ⟨hj.1.symm, hj.2.1.symm⟩
      · obtain ⟨w, hw⟩ := hsub _ hb₀
        simp only [BaseB.mk.injEq] at hw
        exact ⟨hw.1.symm, hw.2.1.symm⟩
    rcases hmn with ⟨hm_eq, hn_eq⟩
    subst m n
    have hlub_s : IsLUB D (coreTop k δ r₀ s) := hD_LUB
    refine ⟨s, ⟨hlub_s, ?_⟩, fun s' ⟨hlub_s', _⟩ ↦ coreTop_inj.mp (hlub_s'.unique hlub_s)⟩
    rcases hcases with ⟨hsub, hinf⟩ | ⟨hsub, _, _⟩
    · by_cases hγ : γ = δ
      · subst γ
        right
        refine ⟨?_, ?_⟩
        · intro x hxD
          obtain ⟨b, hbD, rfl⟩ := hDeq ▸ hxD
          obtain ⟨j, rfl⟩ := hsub b hbD
          exact ⟨j, rfl⟩
        · have heq_set : {j : ℕ | coreNode k δ r₀ s (.elem δ (.nat j)) ∈ D} =
              {j : ℕ | (⟨f δ (Word.ofCons r₀ s), k, .elem δ (.nat j)⟩ : BaseB) ∈ D_B} := by
            ext j
            rw [hDeq]
            refine ⟨fun ⟨b, hbD, hbeq⟩ ↦ ?_, fun hj ↦ ⟨_, hj, rfl⟩⟩
            have hb' := DcpoP1.base.inj hbeq
            rw [prependWord_def] at hb'
            simp only [mem_ofPred_eq]
            rw [← hb']
            exact hbD
          rw [heq_set]
          exact hinf
      · left
        intro x hxD
        obtain ⟨b, hbD, rfl⟩ := hDeq ▸ hxD
        obtain ⟨j, rfl⟩ := hsub b hbD
        exact Or.inl ⟨j, γ, hγ, rfl⟩
    · left
      intro x hxD
      obtain ⟨b, hbD, rfl⟩ := hDeq ▸ hxD
      obtain ⟨w, rfl⟩ := hsub b hbD
      exact Or.inr ⟨w, γ, rfl⟩
  · exfalso
    obtain ⟨x₀, hx₀D⟩ := hDne
    obtain ⟨n₀, hx₀eq⟩ := hchain x₀ hx₀D
    obtain ⟨s, z, hx₀core⟩ := hDsub hx₀D
    rw [hx₀eq, coreNode_def] at hx₀core
    cases hx₀core

/-- `coreSet k δ r₀` is a directed-complete subposet of `DcpoP1`. -/
instance instIsDirectedCompleteCoreSet (k : ℕ) (δ : Delta) (r₀ : ℕ) :
    Order.IsDirectedComplete (coreSet k δ r₀) where
  exists_isLUB D hDne hDdir := by
    by_cases hg : ∃ g, IsGreatest D g
    · obtain ⟨g, hgt⟩ := hg
      exact ⟨g, hgt.isLUB⟩
    · let D' : Set DcpoP1 := (Subtype.val : coreSet k δ r₀ → DcpoP1) '' D
      have hD'sub : D' ⊆ coreSet k δ r₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hD'nog : ¬ ∃ g, IsGreatest D' g := by
        rintro ⟨g, ⟨x, hxD, rfl⟩, hgmax⟩
        exact hg ⟨x, hxD, fun y hyD ↦ hgmax ⟨y, hyD, rfl⟩⟩
      obtain ⟨s, ⟨hlub, _⟩, _⟩ :=
        directedOn_no_greatest_coreSet hD'sub (hDne.image _) (directedOn_image.mpr hDdir) hD'nog
      refine ⟨⟨coreTop k δ r₀ s, coreTop_mem_coreSet k δ r₀ s⟩,
        ⟨fun x hxD ↦ hlub.1 ⟨x, hxD, rfl⟩, fun b hb ↦ hlub.2 ?_⟩⟩
      rintro _ ⟨x, hxD, rfl⟩
      exact hb hxD

/-- For a nonempty upward-directed subset `D` of `coreSet k δ r₀`, least upper bounds in
`coreSet k δ r₀` coincide with least upper bounds in `DcpoP1`. -/
theorem coreSet_isLUB_iff {k : ℕ} {δ : Delta} {r₀ : ℕ} {D : Set (coreSet k δ r₀)}
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) {u : coreSet k δ r₀} :
    IsLUB D u ↔ IsLUB ((Subtype.val : coreSet k δ r₀ → DcpoP1) '' D) u.1 := by
  constructor
  · intro hu
    by_cases hg : ∃ g, IsGreatest D g
    · obtain ⟨g, hgt⟩ := hg
      have hug : u = g := hu.unique hgt.isLUB
      subst hug
      exact ⟨by rintro _ ⟨x, hxD, rfl⟩; exact hgt.2 hxD, fun b hb ↦ hb ⟨u, hgt.1, rfl⟩⟩
    · let D' : Set DcpoP1 := (Subtype.val : coreSet k δ r₀ → DcpoP1) '' D
      have hD'sub : D' ⊆ coreSet k δ r₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hD'nog : ¬ ∃ g, IsGreatest D' g := by
        rintro ⟨g, ⟨x, hxD, rfl⟩, hgmax⟩
        exact hg ⟨x, hxD, fun y hyD ↦ hgmax ⟨y, hyD, rfl⟩⟩
      obtain ⟨s, ⟨hlub, _⟩, _⟩ :=
        directedOn_no_greatest_coreSet hD'sub (hDne.image _) (directedOn_image.mpr hDdir) hD'nog
      have htop_lub : IsLUB D ⟨coreTop k δ r₀ s, coreTop_mem_coreSet k δ r₀ s⟩ :=
        ⟨fun x hxD ↦ hlub.1 ⟨x, hxD, rfl⟩,
          fun b hb ↦ hlub.2 (by rintro _ ⟨x, hxD, rfl⟩; exact hb hxD)⟩
      have hueq : u = ⟨coreTop k δ r₀ s, coreTop_mem_coreSet k δ r₀ s⟩ := hu.unique htop_lub
      simpa [hueq] using hlub
  · intro hu'
    refine ⟨fun x hxD ↦ hu'.1 ⟨x, hxD, rfl⟩, fun b hb ↦ hu'.2 ?_⟩
    rintro _ ⟨x, hxD, rfl⟩
    exact hb hxD

/-- **Lemma 4.7** (`arxiv:2609.39246`, line 470): Let `E ⊆ C₀` be nonempty and directed with least
upper bound `u ∉ E`. If `x ∈ P_{r_s}` satisfies `x ≤ u`, then `u = t_s`. -/
theorem coreSet_isLUB_eq_coreTop_of_coreSlice_le {k : ℕ} {δ : Delta} {r₀ : ℕ}
    {E : Set (coreSet k δ r₀)} (hEne : E.Nonempty) (hEdir : DirectedOn (· ≤ ·) E)
    {u : coreSet k δ r₀} (hu : IsLUB E u) (hunotE : u ∉ E)
    {s : TreeWord} {x : DcpoP1} (hx : x ∈ coreSlice k δ r₀ s) (hxle : x ≤ u.1) :
    u.1 = coreTop k δ r₀ s := by
  let E' : Set DcpoP1 := (Subtype.val : coreSet k δ r₀ → DcpoP1) '' E
  have hE'sub : E' ⊆ coreSet k δ r₀ := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hE'nog : ¬ ∃ g, IsGreatest E' g := by
    rintro ⟨g, ⟨y, hyE, rfl⟩, hgmax⟩
    have hyu : y = u :=
      (hu.unique ⟨fun z hzE ↦ hgmax ⟨z, hzE, rfl⟩, fun b hb ↦ hb hyE⟩).symm
    exact hunotE (hyu ▸ hyE)
  obtain ⟨s', ⟨hlub', _⟩, _⟩ :=
    directedOn_no_greatest_coreSet hE'sub (hEne.image _) (directedOn_image.mpr hEdir) hE'nog
  have hueq : u.1 = coreTop k δ r₀ s' := ((coreSet_isLUB_iff hEne hEdir).mp hu).unique hlub'
  have hs_eq : s = s' := (coreSlice_le_coreTop_iff hx).mp (hueq ▸ hxle)
  rw [hueq, hs_eq]

end Papers.arxiv_2609_39246
