module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_39246.ScottSobrietyTransfer
public import Mathlib.Basic.Countable.Basic

import Mathlib.Data.Nat.Pairing
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Topology.Constructions

/-!
# Countable-Ideal Product Criteria and Upper-Topology Sobriety (Lemmas 4.4–4.6)

This module formalizes Lemmas 4.4, 4.5, and 4.6 of Zhengmao He, "The product of two Scott sober
complete lattices is not always Scott sober" (`arXiv:2609.39246`), together with the resulting
sobriety criterion for `Σ Γ P` on countable dcpos with countably many non-principal ideals:

- **Lemma 4.4** (`scott_prod_eq_prod_of_countable_nonPrincipalIdeals`): if posets `P` and `Q` each
  have countably many non-principal ideals, then `Σ (P × Q) = Σ P × Σ Q`.
- **Lemma 4.5** (`scott_gamma_eq_upper_gamma`): if `Σ (∏^n P) = ∏^n Σ P` for all `n : ℕ`, then
  the Scott topology and upper topology on `Γ P` coincide.
- **Lemma 4.6** (`quasiSober_withUpper_iff_forall_isIrreducible_exists_isLUB` and
  `quasiSober_gamma_of_countable_nonPrincipalIdeals`): `(P, υ(P))` is sober iff every
  `υ(P)`-irreducible subset has a join in `P`; consequently, `Σ Γ P` is sober whenever `P` is a
  countable dcpo with countably many non-principal ideals.

## Main declarations

- `Papers.arxiv_2609_39246.NonPrincipalIdeal`: predicate for nonempty directed lower sets without
  a greatest element.
- `Papers.arxiv_2609_39246.IsIdeal`: predicate for order ideals.
- `Papers.arxiv_2609_39246.scott_prod_eq_prod_of_countable_nonPrincipalIdeals` (Lemma 4.4).
- `Papers.arxiv_2609_39246.scott_gamma_eq_upper_gamma` (Lemma 4.5).
- `Papers.arxiv_2609_39246.quasiSober_withUpper_iff_forall_isIrreducible_exists_isLUB` and
  `Papers.arxiv_2609_39246.quasiSober_gamma_of_countable_nonPrincipalIdeals` (Lemma 4.6).

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "Main Results", Lemmas 4.4–4.6 (compiled lines 454–462).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

/-- Predicate stating that `I : Set P` is a non-principal ideal (a nonempty downward-closed
upward-directed subset without a greatest element). -/
def NonPrincipalIdeal {P : Type*} [Preorder P] (I : Set P) : Prop :=
  I.Nonempty ∧ IsLowerSet I ∧ DirectedOn (· ≤ ·) I ∧ ¬ ∃ g, IsGreatest I g

/-- Predicate stating that `I : Set P` is an order ideal (nonempty, downward closed, and
upward directed). -/
def IsIdeal {P : Type*} [Preorder P] (I : Set P) : Prop :=
  I.Nonempty ∧ IsLowerSet I ∧ DirectedOn (· ≤ ·) I

/-- Unfolding characterization of `NonPrincipalIdeal`. -/
theorem nonPrincipalIdeal_iff {P : Type*} [Preorder P] {I : Set P} :
    NonPrincipalIdeal I ↔
      I.Nonempty ∧ IsLowerSet I ∧ DirectedOn (· ≤ ·) I ∧ ¬ ∃ g, IsGreatest I g :=
  Iff.rfl

section Lemma44

private lemma exists_finset_upper_in_directed {P : Type*} [Preorder P] {I : Set P}
    (hIne : I.Nonempty) (hIdir : DirectedOn (· ≤ ·) I) {ι : Type*} (s : Finset ι)
    (g : ι → P) (hg : ∀ i ∈ s, g i ∈ I) :
    ∃ a ∈ I, ∀ i ∈ s, g i ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a₀, ha₀⟩ := hIne
    exact ⟨a₀, ha₀, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨a₁, ha₁I, ha₁⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    obtain ⟨a, haI, hja, ha₁a⟩ := hIdir (g j) (hg j (Finset.mem_insert_self j s)) a₁ ha₁I
    refine ⟨a, haI, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hja
    · exact (ha₁ i hi').trans ha₁a

private lemma exists_upper_pair_left {P Q : Type*} [Preorder P] [Preorder Q]
    {W : Set (P × Q)} (hW : ∀ ⦃D : Set (P × Q)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ W → (D ∩ W).Nonempty)
    {I : Set P} {F₂ : Finset Q}
    (hcond : NonPrincipalIdeal I ∧ ∃ s : P, IsLUB I s ∧ ∀ y ∈ F₂, (s, y) ∈ W) :
    ∃ a ∈ I, ∀ y ∈ F₂, ∃ a' ∈ I, (a', y) ∈ W ∧ a' ≤ a := by
  classical
  let s := hcond.2.choose
  let hs := hcond.2.choose_spec.1
  let hsW := hcond.2.choose_spec.2
  have hex : ∀ y ∈ F₂, ∃ a ∈ I, (a, y) ∈ W := fun y hy ↦ by
    have hdir : DirectedOn (· ≤ ·) (I ×ˢ ({y} : Set Q)) := by
      rintro ⟨a₁, y₁⟩ ⟨ha₁, hy₁⟩ ⟨a₂, y₂⟩ ⟨ha₂, hy₂⟩
      rw [mem_singleton_iff] at hy₁ hy₂
      dsimp only at hy₁ hy₂
      rw [hy₁, hy₂]
      obtain ⟨a, haI, h₁, h₂⟩ := hcond.1.2.2.1 a₁ ha₁ a₂ ha₂
      exact ⟨(a, y), ⟨haI, mem_singleton y⟩, ⟨h₁, le_rfl⟩, ⟨h₂, le_rfl⟩⟩
    have hlub : IsLUB (I ×ˢ ({y} : Set Q)) (s, y) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨a, y'⟩ ⟨haI, hy'⟩
        rw [mem_singleton_iff] at hy'
        dsimp only at hy'
        rw [hy']
        exact ⟨hs.1 haI, le_rfl⟩
      · rintro ⟨b₁, b₂⟩ hb
        refine ⟨hs.2 ?_, ?_⟩
        · intro a haI
          exact (hb (show (a, y) ∈ I ×ˢ ({y} : Set Q) from ⟨haI, mem_singleton y⟩)).1
        · exact (hb (show (hcond.1.1.some, y) ∈ I ×ˢ ({y} : Set Q) from
            ⟨hcond.1.1.some_mem, mem_singleton y⟩)).2
    obtain ⟨⟨a, y'⟩, ⟨haI, hy'⟩, haW⟩ :=
      hW (hcond.1.1.prod (singleton_nonempty y)) hdir hlub (hsW y hy)
    rw [mem_singleton_iff] at hy'
    dsimp only at hy'
    rw [← hy']
    exact ⟨a, haI, haW⟩
  obtain ⟨a, haI, ha⟩ := exists_finset_upper_in_directed hcond.1.1 hcond.1.2.2.1 F₂
    (fun y ↦ if hy : y ∈ F₂ then (hex y hy).choose else hcond.1.1.some)
    (fun y hy ↦ by simp only [hy, ↓reduceDIte]; exact (hex y hy).choose_spec.1)
  refine ⟨a, haI, fun y hy ↦ ?_⟩
  refine ⟨(hex y hy).choose, (hex y hy).choose_spec.1, (hex y hy).choose_spec.2, ?_⟩
  simpa only [hy, ↓reduceDIte] using ha y hy

private noncomputable def stepLeft {P Q : Type*} [Preorder P] [Preorder Q]
    [DecidableEq P]
    (W : Set (P × Q)) (hW : ∀ ⦃D : Set (P × Q)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ W → (D ∩ W).Nonempty)
    (I : Set P) (FG : Finset P × Finset Q) : Finset P × Finset Q := by
  classical
  exact if h : NonPrincipalIdeal I ∧ ∃ s : P, IsLUB I s ∧ ∀ y ∈ FG.2, (s, y) ∈ W then
    (insert (exists_upper_pair_left hW h).choose FG.1, FG.2)
  else FG

private lemma stepLeft_sub {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq P]
    (W : Set (P × Q)) (hW : ∀ ⦃D : Set (P × Q)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ W → (D ∩ W).Nonempty)
    (I : Set P) (FG : Finset P × Finset Q) :
    FG.1 ⊆ (stepLeft W hW I FG).1 ∧ FG.2 ⊆ (stepLeft W hW I FG).2 := by
  classical
  unfold stepLeft
  split_ifs
  · exact ⟨Finset.subset_insert _ _, Subset.rfl⟩
  · exact ⟨Subset.rfl, Subset.rfl⟩

private lemma stepLeft_W {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq P]
    (W : Set (P × Q)) (hWup : IsUpperSet W)
    (hW : ∀ ⦃D : Set (P × Q)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ W → (D ∩ W).Nonempty)
    (I : Set P) (FG : Finset P × Finset Q) (hFG : ∀ x ∈ FG.1, ∀ y ∈ FG.2, (x, y) ∈ W) :
    ∀ x ∈ (stepLeft W hW I FG).1, ∀ y ∈ (stepLeft W hW I FG).2, (x, y) ∈ W := by
  classical
  unfold stepLeft
  split_ifs with h
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · obtain ⟨a', _, ha'W, ha'le⟩ := (exists_upper_pair_left hW h).choose_spec.2 y hy
      exact hWup (show (a', y) ≤ ((exists_upper_pair_left hW h).choose, y) from ⟨ha'le, le_rfl⟩)
        ha'W
    · exact hFG x hx' y hy
  · exact hFG

private lemma stepLeft_spec {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq P]
    (W : Set (P × Q)) (hW : ∀ ⦃D : Set (P × Q)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ W → (D ∩ W).Nonempty)
    (I : Set P) (FG : Finset P × Finset Q)
    (hcond : NonPrincipalIdeal I ∧ ∃ s : P, IsLUB I s ∧ ∀ y ∈ FG.2, (s, y) ∈ W) :
    ∃ a ∈ I, (stepLeft W hW I FG).1 = insert a FG.1 := by
  classical
  unfold stepLeft
  by_cases h : NonPrincipalIdeal I ∧ ∃ s : P, IsLUB I s ∧ ∀ y ∈ FG.2, (s, y) ∈ W
  · rw [dite_eq_left h]
    exact ⟨_, (exists_upper_pair_left hW h).choose_spec.1, rfl⟩
  · exact absurd hcond h

private lemma exists_upper_pair_right {P Q : Type*} [Preorder P] [Preorder Q]
    {W : Set (P × Q)} (hW : ∀ ⦃D : Set (P × Q)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ W → (D ∩ W).Nonempty)
    {J : Set Q} {F₁ : Finset P}
    (hcond : NonPrincipalIdeal J ∧ ∃ t : Q, IsLUB J t ∧ ∀ x ∈ F₁, (x, t) ∈ W) :
    ∃ b ∈ J, ∀ x ∈ F₁, ∃ b' ∈ J, (x, b') ∈ W ∧ b' ≤ b := by
  classical
  let t := hcond.2.choose
  let ht := hcond.2.choose_spec.1
  let htW := hcond.2.choose_spec.2
  have hex : ∀ x ∈ F₁, ∃ b ∈ J, (x, b) ∈ W := fun x hx ↦ by
    have hdir : DirectedOn (· ≤ ·) (({x} : Set P) ×ˢ J) := by
      rintro ⟨x₁, b₁⟩ ⟨hx₁, hb₁⟩ ⟨x₂, b₂⟩ ⟨hx₂, hb₂⟩
      rw [mem_singleton_iff] at hx₁ hx₂
      dsimp only at hx₁ hx₂
      rw [hx₁, hx₂]
      obtain ⟨b, hbJ, h₁, h₂⟩ := hcond.1.2.2.1 b₁ hb₁ b₂ hb₂
      exact ⟨(x, b), ⟨mem_singleton x, hbJ⟩, ⟨le_rfl, h₁⟩, ⟨le_rfl, h₂⟩⟩
    have hlub : IsLUB (({x} : Set P) ×ˢ J) (x, t) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨x', b⟩ ⟨hx', hbJ⟩
        rw [mem_singleton_iff] at hx'
        dsimp only at hx'
        rw [hx']
        exact ⟨le_rfl, ht.1 hbJ⟩
      · rintro ⟨b₁, b₂⟩ hb
        refine ⟨(hb (show (x, hcond.1.1.some) ∈ ({x} : Set P) ×ˢ J from
          ⟨mem_singleton x, hcond.1.1.some_mem⟩)).1, ?_⟩
        exact ht.2 fun b hbJ ↦
          (hb (show (x, b) ∈ ({x} : Set P) ×ˢ J from ⟨mem_singleton x, hbJ⟩)).2
    obtain ⟨⟨x', b⟩, ⟨hx', hbJ⟩, hbW⟩ :=
      hW ((singleton_nonempty x).prod hcond.1.1) hdir hlub (htW x hx)
    rw [mem_singleton_iff] at hx'
    dsimp only at hx'
    rw [← hx']
    exact ⟨b, hbJ, hbW⟩
  obtain ⟨b, hbJ, hb⟩ := exists_finset_upper_in_directed hcond.1.1 hcond.1.2.2.1 F₁
    (fun x ↦ if hx : x ∈ F₁ then (hex x hx).choose else hcond.1.1.some)
    (fun x hx ↦ by simp only [hx, ↓reduceDIte]; exact (hex x hx).choose_spec.1)
  refine ⟨b, hbJ, fun x hx ↦ ?_⟩
  refine ⟨(hex x hx).choose, (hex x hx).choose_spec.1, (hex x hx).choose_spec.2, ?_⟩
  simpa only [hx, ↓reduceDIte] using hb x hx

private noncomputable def stepRight {P Q : Type*} [Preorder P] [Preorder Q]
    [DecidableEq Q]
    (W : Set (P × Q)) (hW : ∀ ⦃D : Set (P × Q)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ W → (D ∩ W).Nonempty)
    (J : Set Q) (FG : Finset P × Finset Q) : Finset P × Finset Q := by
  classical
  exact if h : NonPrincipalIdeal J ∧ ∃ t : Q, IsLUB J t ∧ ∀ x ∈ FG.1, (x, t) ∈ W then
    (FG.1, insert (exists_upper_pair_right hW h).choose FG.2)
  else FG

private lemma stepRight_sub {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq Q]
    (W : Set (P × Q)) (hW : ∀ ⦃D : Set (P × Q)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ W → (D ∩ W).Nonempty)
    (J : Set Q) (FG : Finset P × Finset Q) :
    FG.1 ⊆ (stepRight W hW J FG).1 ∧ FG.2 ⊆ (stepRight W hW J FG).2 := by
  classical
  unfold stepRight
  split_ifs
  · exact ⟨Subset.rfl, Finset.subset_insert _ _⟩
  · exact ⟨Subset.rfl, Subset.rfl⟩

private lemma stepRight_W {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq Q]
    (W : Set (P × Q)) (hWup : IsUpperSet W)
    (hW : ∀ ⦃D : Set (P × Q)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ W → (D ∩ W).Nonempty)
    (J : Set Q) (FG : Finset P × Finset Q) (hFG : ∀ x ∈ FG.1, ∀ y ∈ FG.2, (x, y) ∈ W) :
    ∀ x ∈ (stepRight W hW J FG).1, ∀ y ∈ (stepRight W hW J FG).2, (x, y) ∈ W := by
  classical
  unfold stepRight
  split_ifs with h
  · intro x hx y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · obtain ⟨b', _, hb'W, hb'le⟩ := (exists_upper_pair_right hW h).choose_spec.2 x hx
      exact hWup (show (x, b') ≤ (x, (exists_upper_pair_right hW h).choose) from ⟨le_rfl, hb'le⟩)
        hb'W
    · exact hFG x hx y hy'
  · exact hFG

private lemma stepRight_spec {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq Q]
    (W : Set (P × Q)) (hW : ∀ ⦃D : Set (P × Q)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : P × Q⦄, IsLUB D u → u ∈ W → (D ∩ W).Nonempty)
    (J : Set Q) (FG : Finset P × Finset Q)
    (hcond : NonPrincipalIdeal J ∧ ∃ t : Q, IsLUB J t ∧ ∀ x ∈ FG.1, (x, t) ∈ W) :
    ∃ b ∈ J, (stepRight W hW J FG).2 = insert b FG.2 := by
  classical
  unfold stepRight
  by_cases h : NonPrincipalIdeal J ∧ ∃ t : Q, IsLUB J t ∧ ∀ x ∈ FG.1, (x, t) ∈ W
  · rw [dite_eq_left h]
    exact ⟨_, (exists_upper_pair_right hW h).choose_spec.1, rfl⟩
  · exact absurd hcond h

private lemma nonPrincipalIdeal_lowerClosure_of_not_mem {P : Type*} [PartialOrder P]
    {D : Set P} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    {s : P} (hs : IsLUB D s) (hsnotD : s ∉ D) :
    NonPrincipalIdeal {x : P | ∃ d ∈ D, x ≤ d} ∧ IsLUB {x : P | ∃ d ∈ D, x ≤ d} s := by
  let I : Set P := {x : P | ∃ d ∈ D, x ≤ d}
  have hIne : I.Nonempty := by obtain ⟨d₀, hd₀⟩ := hDne; exact ⟨d₀, d₀, hd₀, le_rfl⟩
  have hIlow : IsLowerSet I := fun x y hyx ⟨d, hdD, hxd⟩ ↦ ⟨d, hdD, hyx.trans hxd⟩
  have hIdir : DirectedOn (· ≤ ·) I := fun x ⟨d₁, hd₁, hxd₁⟩ y ⟨d₂, hd₂, hyd₂⟩ ↦ by
    obtain ⟨d, hdD, h₁, h₂⟩ := hDdir d₁ hd₁ d₂ hd₂
    exact ⟨d, ⟨d, hdD, le_rfl⟩, hxd₁.trans h₁, hyd₂.trans h₂⟩
  have hIlub : IsLUB I s :=
    ⟨fun _ ⟨d, hdD, hxd⟩ ↦ hxd.trans (hs.1 hdD), fun b hb ↦ hs.2 fun d hdD ↦ hb ⟨d, hdD, le_rfl⟩⟩
  have hInog : ¬ ∃ g, IsGreatest I g := by
    rintro ⟨g, ⟨d, hdD, hgd⟩, hgtop⟩
    have hgs : g = s := le_antisymm (hgd.trans (hs.1 hdD)) (hs.2 fun e heD ↦ hgtop ⟨e, heD, le_rfl⟩)
    have hds : d = s := le_antisymm (hs.1 hdD) (hgs ▸ hgd)
    exact hsnotD (hds ▸ hdD)
  exact ⟨⟨hIne, hIlow, hIdir, hInog⟩, hIlub⟩

end Lemma44

/-- **Lemma 4.4** (`arxiv:2609.39246`, line 454): Let `P` and `Q` be two posets. If both `P` and
`Q` contain countably many non-principal ideals, then
$\Sigma(P \times Q) = \Sigma P \times \Sigma Q$. -/
theorem scott_prod_eq_prod_of_countable_nonPrincipalIdeals {P Q : Type*}
    [PartialOrder P] [PartialOrder Q]
    (hP : {I : Set P | NonPrincipalIdeal I}.Countable)
    (hQ : {J : Set Q | NonPrincipalIdeal J}.Countable) :
    scott (P × Q) univ = @instTopologicalSpaceProd P Q (scott P univ) (scott Q univ) := by
  classical
  let τ₁ := scott P univ
  let τ₂ := scott Q univ
  refine le_antisymm ?_ ?_
  · intro W hW
    rw [isOpen_scott_iff]
    let _ : TopologicalSpace P := τ₁
    let _ : TopologicalSpace Q := τ₂
    have hIS₁ : IsScott P univ := ⟨rfl⟩
    have hIS₂ : IsScott Q univ := ⟨rfl⟩
    have hWup : IsUpperSet W := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨h₁, h₂⟩ hxyW
      rw [isOpen_prod_iff] at hW
      obtain ⟨U, V, hUopen, hVopen, hxU, hyV, hUVsub⟩ := hW x₁ y₁ hxyW
      exact hUVsub ⟨IsScott.isUpperSet_of_isOpen (D := univ) hUopen h₁ hxU,
        IsScott.isUpperSet_of_isOpen (D := univ) hVopen h₂ hyV⟩
    refine ⟨hWup, fun D hDne hDdir ⟨x, y⟩ hlub hxyW ↦ ?_⟩
    rw [isOpen_prod_iff] at hW
    obtain ⟨U, V, hUopen, hVopen, hxU, hyV, hUVsub⟩ := hW x y hxyW
    have hDx : IsLUB (Prod.fst '' D) x :=
      ⟨by rintro _ ⟨d, hd, rfl⟩; exact (hlub.1 hd).1, fun b hb ↦ by
        have hle : (x, y) ≤ (b, y) := hlub.2 fun d hd ↦ ⟨hb ⟨d, hd, rfl⟩, (hlub.1 hd).2⟩
        exact hle.1⟩
    have hDy : IsLUB (Prod.snd '' D) y :=
      ⟨by rintro _ ⟨d, hd, rfl⟩; exact (hlub.1 hd).2, fun b hb ↦ by
        have hle : (x, y) ≤ (x, b) := hlub.2 fun d hd ↦ ⟨(hlub.1 hd).1, hb ⟨d, hd, rfl⟩⟩
        exact hle.2⟩
    obtain ⟨_, ⟨d₁, hd₁, rfl⟩, hd₁U⟩ :=
      (isOpen_scott_iff.mp hUopen).2 (hDne.image Prod.fst)
        (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.1)) hDx hxU
    obtain ⟨_, ⟨d₂, hd₂, rfl⟩, hd₂V⟩ :=
      (isOpen_scott_iff.mp hVopen).2 (hDne.image Prod.snd)
        (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.2)) hDy hyV
    obtain ⟨d, hdD, h₁, h₂⟩ := hDdir d₁ hd₁ d₂ hd₂
    exact ⟨d, hdD, hUVsub ⟨IsScott.isUpperSet_of_isOpen (D := univ) hUopen h₁.1 hd₁U,
      IsScott.isUpperSet_of_isOpen (D := univ) hVopen h₂.2 hd₂V⟩⟩
  · intro W hW
    let _ : TopologicalSpace P := τ₁
    let _ : TopologicalSpace Q := τ₂
    rw [isOpen_prod_iff]
    intro x₀ y₀ hxyW
    have hWup : IsUpperSet W := (isOpen_scott_iff.mp hW).1
    have hWinacc := (isOpen_scott_iff.mp hW).2
    have ⟨enumI, henumI⟩ : ∃ enumI : ℕ → Set P,
        ∀ I : Set P, NonPrincipalIdeal I → ∃ k : ℕ, enumI k = I := by
      by_cases hemp : {I : Set P | NonPrincipalIdeal I}.Nonempty
      · obtain ⟨f, hf⟩ := hP.exists_eq_range hemp
        refine ⟨f, fun I hI ↦ ?_⟩
        have hmem : I ∈ range f := hf ▸ hI
        exact hmem
      · rw [not_nonempty_iff_eq_empty] at hemp
        exact ⟨fun _ ↦ ∅, fun I hI ↦
          False.elim (by have : I ∈ (∅ : Set (Set P)) := hemp ▸ hI; exact this)⟩
    have ⟨enumJ, henumJ⟩ : ∃ enumJ : ℕ → Set Q,
        ∀ J : Set Q, NonPrincipalIdeal J → ∃ k : ℕ, enumJ k = J := by
      by_cases hemp : {J : Set Q | NonPrincipalIdeal J}.Nonempty
      · obtain ⟨f, hf⟩ := hQ.exists_eq_range hemp
        refine ⟨f, fun J hJ ↦ ?_⟩
        have hmem : J ∈ range f := hf ▸ hJ
        exact hmem
      · rw [not_nonempty_iff_eq_empty] at hemp
        exact ⟨fun _ ↦ ∅, fun J hJ ↦
          False.elim (by have : J ∈ (∅ : Set (Set Q)) := hemp ▸ hJ; exact this)⟩
    let step : ℕ → Finset P × Finset Q → Finset P × Finset Q := fun n FG ↦
      if n % 2 = 0 then stepLeft W hWinacc (enumI (Nat.unpair (n / 2)).1) FG
      else stepRight W hWinacc (enumJ (Nat.unpair (n / 2)).1) FG
    let seq : ℕ → Finset P × Finset Q := Nat.rec ({x₀}, {y₀}) step
    have hseq_sub : ∀ n : ℕ, (seq n).1 ⊆ (seq (n + 1)).1 ∧ (seq n).2 ⊆ (seq (n + 1)).2 := by
      intro n
      change (seq n).1 ⊆ (step n (seq n)).1 ∧ (seq n).2 ⊆ (step n (seq n)).2
      dsimp only [step]
      split_ifs
      · exact stepLeft_sub W hWinacc _ _
      · exact stepRight_sub W hWinacc _ _
    have hseq_mono : ∀ m n : ℕ, m ≤ n → (seq m).1 ⊆ (seq n).1 ∧ (seq m).2 ⊆ (seq n).2 := by
      intro m n hmn
      induction hmn with
      | refl => exact ⟨Subset.rfl, Subset.rfl⟩
      | @step k _ ih => exact ⟨ih.1.trans (hseq_sub k).1, ih.2.trans (hseq_sub k).2⟩
    have hseq_W : ∀ n : ℕ, ∀ x ∈ (seq n).1, ∀ y ∈ (seq n).2, (x, y) ∈ W := by
      intro n
      induction n with
      | zero =>
        intro x hx y hy
        change x ∈ ({x₀} : Finset P) at hx
        change y ∈ ({y₀} : Finset Q) at hy
        rw [Finset.mem_singleton] at hx hy
        subst hx; subst hy; exact hxyW
      | succ n ih =>
        change ∀ x ∈ (step n (seq n)).1, ∀ y ∈ (step n (seq n)).2, (x, y) ∈ W
        dsimp only [step]
        split_ifs
        · exact stepLeft_W W hWup hWinacc _ (seq n) ih
        · exact stepRight_W W hWup hWinacc _ (seq n) ih
    let U : Set P := ⋃ n : ℕ, ⋃ x ∈ (seq n).1, Ici x
    let V : Set Q := ⋃ n : ℕ, ⋃ y ∈ (seq n).2, Ici y
    have hUopen : IsOpen[τ₁] U := by
      rw [isOpen_scott_iff]
      refine ⟨fun x₁ x₂ h₁₂ hx₁ ↦ ?_, fun D hDne hDdir s hs hsU ↦ ?_⟩
      · obtain ⟨n, hx₁'⟩ := mem_iUnion.mp hx₁
        obtain ⟨x, hxF, hxx₁⟩ := mem_iUnion₂.mp hx₁'
        exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨x, hxF, hxx₁.trans h₁₂⟩⟩
      · by_cases hsD : s ∈ D
        · exact ⟨s, hsD, hsU⟩
        · obtain ⟨hI, hIlub⟩ := nonPrincipalIdeal_lowerClosure_of_not_mem hDne hDdir hs hsD
          let I : Set P := {x : P | ∃ d ∈ D, x ≤ d}
          obtain ⟨k, hk⟩ := henumI I hI
          obtain ⟨n₀, hsU'⟩ := mem_iUnion.mp hsU
          obtain ⟨x, hxF₀, hxs⟩ := mem_iUnion₂.mp hsU'
          let m := Nat.pair k n₀
          have hn₀m : n₀ ≤ 2 * m := (Nat.right_le_pair k n₀).trans (by omega)
          have hxFm : x ∈ (seq (2 * m)).1 := (hseq_mono n₀ (2 * m) hn₀m).1 hxF₀
          have hsW : ∀ y ∈ (seq (2 * m)).2, (s, y) ∈ W := fun y hy ↦
            hWup (show (x, y) ≤ (s, y) from ⟨hxs, le_rfl⟩) (hseq_W (2 * m) x hxFm y hy)
          have hpair : (Nat.unpair ((2 * m) / 2)).1 = k := by
            simp [m, Nat.mul_div_right _ (by decide : 0 < 2)]
          have hcond : NonPrincipalIdeal (enumI (Nat.unpair ((2 * m) / 2)).1) ∧
              ∃ s' : P, IsLUB (enumI (Nat.unpair ((2 * m) / 2)).1) s' ∧
                ∀ y ∈ (seq (2 * m)).2, (s', y) ∈ W := by
            rw [hpair, hk]; exact ⟨hI, s, hIlub, hsW⟩
          obtain ⟨a, haI, hstep_eq⟩ := stepLeft_spec W hWinacc
            (enumI (Nat.unpair ((2 * m) / 2)).1) (seq (2 * m)) hcond
          rw [hpair, hk] at haI
          obtain ⟨d, hdD, had⟩ := haI
          have hseq_eq : seq (2 * m + 1) =
              stepLeft W hWinacc (enumI (Nat.unpair ((2 * m) / 2)).1) (seq (2 * m)) := by
            change step (2 * m) (seq (2 * m)) = _
            simp only [step, Nat.mul_mod_right, ↓reduceIte]
          have haF : a ∈ (seq (2 * m + 1)).1 := by
            rw [hseq_eq, hstep_eq]; exact Finset.mem_insert_self _ _
          exact ⟨d, hdD, mem_iUnion.mpr ⟨2 * m + 1, mem_iUnion₂.mpr ⟨a, haF, had⟩⟩⟩
    have hVopen : IsOpen[τ₂] V := by
      rw [isOpen_scott_iff]
      refine ⟨fun y₁ y₂ h₁₂ hy₁ ↦ ?_, fun D hDne hDdir t ht htV ↦ ?_⟩
      · obtain ⟨n, hy₁'⟩ := mem_iUnion.mp hy₁
        obtain ⟨y, hyG, hyy₁⟩ := mem_iUnion₂.mp hy₁'
        exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨y, hyG, hyy₁.trans h₁₂⟩⟩
      · by_cases htD : t ∈ D
        · exact ⟨t, htD, htV⟩
        · obtain ⟨hJ, hJlub⟩ := nonPrincipalIdeal_lowerClosure_of_not_mem hDne hDdir ht htD
          let J : Set Q := {y : Q | ∃ d ∈ D, y ≤ d}
          obtain ⟨k, hk⟩ := henumJ J hJ
          obtain ⟨n₀, htV'⟩ := mem_iUnion.mp htV
          obtain ⟨y, hyG₀, hyt⟩ := mem_iUnion₂.mp htV'
          let m := Nat.pair k n₀
          have hn₀m : n₀ ≤ 2 * m + 1 := (Nat.right_le_pair k n₀).trans (by omega)
          have hyGm : y ∈ (seq (2 * m + 1)).2 := (hseq_mono n₀ (2 * m + 1) hn₀m).2 hyG₀
          have htW : ∀ x ∈ (seq (2 * m + 1)).1, (x, t) ∈ W := fun x hx ↦
            hWup (show (x, y) ≤ (x, t) from ⟨le_rfl, hyt⟩) (hseq_W (2 * m + 1) x hx y hyGm)
          have hpair : (Nat.unpair ((2 * m + 1) / 2)).1 = k := by
            have hdiv : (2 * m + 1) / 2 = m := by omega
            simp [m, hdiv]
          have hcond : NonPrincipalIdeal (enumJ (Nat.unpair ((2 * m + 1) / 2)).1) ∧
              ∃ t' : Q, IsLUB (enumJ (Nat.unpair ((2 * m + 1) / 2)).1) t' ∧
                ∀ x ∈ (seq (2 * m + 1)).1, (x, t') ∈ W := by
            rw [hpair, hk]; exact ⟨hJ, t, hJlub, htW⟩
          obtain ⟨b, hbJ, hstep_eq⟩ := stepRight_spec W hWinacc
            (enumJ (Nat.unpair ((2 * m + 1) / 2)).1) (seq (2 * m + 1)) hcond
          rw [hpair, hk] at hbJ
          obtain ⟨d, hdD, hbd⟩ := hbJ
          have hmod : ¬ ((2 * m + 1) % 2 = 0) := by omega
          have hseq_eq : seq (2 * m + 2) =
              stepRight W hWinacc (enumJ (Nat.unpair ((2 * m + 1) / 2)).1) (seq (2 * m + 1)) := by
            change step (2 * m + 1) (seq (2 * m + 1)) = _
            simp only [step, hmod, ↓reduceIte]
          have hbG : b ∈ (seq (2 * m + 2)).2 := by
            rw [hseq_eq, hstep_eq]; exact Finset.mem_insert_self _ _
          exact ⟨d, hdD, mem_iUnion.mpr ⟨2 * m + 2, mem_iUnion₂.mpr ⟨b, hbG, hbd⟩⟩⟩
    refine ⟨U, V, hUopen, hVopen,
      mem_iUnion.mpr ⟨0, mem_iUnion₂.mpr ⟨x₀, Finset.mem_singleton_self x₀, le_rfl⟩⟩,
      mem_iUnion.mpr ⟨0, mem_iUnion₂.mpr ⟨y₀, Finset.mem_singleton_self y₀, le_rfl⟩⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨huU, hvV⟩
    obtain ⟨n₁, huU'⟩ := mem_iUnion.mp huU
    obtain ⟨x, hxF, hxu⟩ := mem_iUnion₂.mp huU'
    obtain ⟨n₂, hvV'⟩ := mem_iUnion.mp hvV
    obtain ⟨y, hyG, hyv⟩ := mem_iUnion₂.mp hvV'
    let n := max n₁ n₂
    have hxle : x ≤ u := hxu
    have hyle : y ≤ v := hyv
    exact hWup (Prod.le_def.mpr ⟨hxle, hyle⟩)
      (hseq_W n x ((hseq_mono n₁ n (le_max_left _ _)).1 hxF)
        y ((hseq_mono n₂ n (le_max_right _ _)).2 hyG))

/-! ### 6. Lemma 4.5 (`scott_gamma_eq_upper_gamma`) and Lemma 4.6 -/

section Lemma45_46

private lemma closeds_closure_image_le {P : Type*} [PartialOrder P] [DecidableEq P]
    {ι : Type*} [Fintype ι] (f g : ι → P) (hfg : ∀ i, f i ≤ g i) :
    Closeds.closure (WithScott.toScott '' (Finset.univ.image f : Set P)) ≤
      Closeds.closure (WithScott.toScott '' (Finset.univ.image g : Set P)) := by
  classical
  rw [Closeds.closure_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [Finset.coe_image, Finset.coe_univ, image_univ] at ha
  obtain ⟨i, rfl⟩ := ha
  have hmem : WithScott.toScott (g i) ∈ WithScott.toScott '' (Finset.univ.image g : Set P) := by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    exact ⟨g i, ⟨i, rfl⟩, rfl⟩
  have hlow : IsLowerSet
      ((Closeds.closure (WithScott.toScott '' (Finset.univ.image g : Set P)) :
        Set (WithScott P))) :=
    IsScott.isLowerSet_of_isClosed (Closeds.isClosed _)
  exact hlow (hfg i) (subset_closure hmem)

private lemma exists_subset_of_finite_biUnion_isClosed {X : Type*} [TopologicalSpace X]
    {F : Set X} (hFirr : IsIrreducible F) (Tfin : Finset (Set X))
    (hTne : Tfin.Nonempty) (hTcl : ∀ s ∈ Tfin, IsClosed sᶜ)
    (hFsub : F ⊆ ⋃ s ∈ (Tfin : Set (Set X)), sᶜ) :
    ∃ s ∈ Tfin, F ⊆ sᶜ := by
  classical
  induction Tfin using Finset.induction_on with
  | empty => exact absurd hTne Finset.not_nonempty_empty
  | @insert s T' hs ih =>
    rw [Finset.coe_insert, biUnion_insert] at hFsub
    have hcl1 : IsClosed sᶜ := hTcl s (Finset.mem_insert_self s T')
    have hcl2 : IsClosed (⋃ t ∈ (T' : Set (Set X)), tᶜ) :=
      isClosed_biUnion_finset fun t ht ↦ hTcl t (Finset.mem_insert_of_mem ht)
    by_cases h1 : F ⊆ sᶜ
    · exact ⟨s, Finset.mem_insert_self s T', h1⟩
    · obtain ⟨z₁, hz₁F, hz₁s⟩ := not_subset.mp h1
      have h2 : F ⊆ ⋃ t ∈ (T' : Set (Set X)), tᶜ := by
        intro z₂ hz₂F
        by_contra hz₂T
        have hne1 : (F ∩ (sᶜ)ᶜ).Nonempty := ⟨z₁, hz₁F, hz₁s⟩
        have hne2 : (F ∩ (⋃ t ∈ (T' : Set (Set X)), tᶜ)ᶜ).Nonempty :=
          ⟨z₂, hz₂F, hz₂T⟩
        obtain ⟨w, hwF, hws, hwT⟩ :=
          hFirr.isPreirreducible _ _ hcl1.isOpen_compl hcl2.isOpen_compl hne1 hne2
        rcases hFsub hwF with hw₁ | hw₂
        · exact hws hw₁
        · exact hwT hw₂
      by_cases hT'ne : T'.Nonempty
      · obtain ⟨t, ht, hFt⟩ := ih hT'ne (fun t ht ↦ hTcl t (Finset.mem_insert_of_mem ht)) h2
        exact ⟨t, Finset.mem_insert_of_mem ht, hFt⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hT'ne
        obtain ⟨z₀, hz₀F⟩ := hFirr.nonempty
        have := h2 hz₀F
        simp [hT'ne] at this

end Lemma45_46

/-- **Lemma 4.5** (`arxiv:2609.39246`, line 458): Let `P` be a dcpo. If for each `n : ℕ`,
$\Sigma(\prod^n P) = \prod^n \Sigma P$, then $\sigma(\Gamma P) = \upsilon(\Gamma P)$. -/
theorem scott_gamma_eq_upper_gamma {P : Type*} [PartialOrder P]
    (hprod : ∀ n : ℕ,
      scott (Fin n → P) univ = @Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ)) :
    scott (Gamma P) univ = upper (Gamma P) := by
  classical
  refine le_antisymm ?_ ?_
  · have hle : scott (Gamma P) univ ≤ upper (Gamma P) := by
      refine le_generateFrom ?_
      rintro _ ⟨C, rfl⟩
      let _ : TopologicalSpace (Gamma P) := scott (Gamma P) univ
      have hIS : IsScott (Gamma P) univ := ⟨rfl⟩
      exact isClosed_Iic.isOpen_compl
    exact hle
  · intro 𝒰 h𝒰
    rw [isOpen_scott_iff] at h𝒰
    let _ : TopologicalSpace (Gamma P) := upper (Gamma P)
    rw [isOpen_iff_mem_nhds]
    intro F₀ hF₀𝒰
    let genOf : Finset P → Gamma P := fun E ↦
      Closeds.closure (WithScott.toScott '' (E : Set P))
    have hgenOf_le : ∀ {E : Finset P},
        (E : Set P) ⊆ WithScott.ofScott ⁻¹' (F₀ : Set (WithScott P)) →
        genOf E ≤ F₀ := fun hE ↦ Closeds.closure_le.mpr (image_subset_iff.mpr hE)
    let 𝒟 : Set (Gamma P) :=
      {C | ∃ E : Finset P, (E : Set P) ⊆ WithScott.ofScott ⁻¹' (F₀ : Set (WithScott P)) ∧
        C = genOf E}
    have h𝒟ne : 𝒟.Nonempty := ⟨genOf ∅, ∅, by simp, rfl⟩
    have h𝒟dir : DirectedOn (· ≤ ·) 𝒟 := by
      rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩
      refine ⟨genOf (E₁ ∪ E₂), ⟨E₁ ∪ E₂, ?_, rfl⟩,
        Closeds.closure_le.mpr (subset_closure.trans'
          (image_mono (Finset.coe_subset.mpr Finset.subset_union_left))),
        Closeds.closure_le.mpr (subset_closure.trans'
          (image_mono (Finset.coe_subset.mpr Finset.subset_union_right)))⟩
      intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx₁ | hx₂
      · exact hE₁ hx₁
      · exact hE₂ hx₂
    have h𝒟lub : IsLUB 𝒟 F₀ := by
      refine ⟨by rintro _ ⟨E, hE, rfl⟩; exact hgenOf_le hE, fun B hB ↦ ?_⟩
      intro x hxF₀
      have hle : genOf {WithScott.ofScott x} ≤ B :=
        hB ⟨{WithScott.ofScott x}, by
          intro y hy
          rw [Finset.mem_coe, Finset.mem_singleton] at hy
          rw [hy]
          exact hxF₀, rfl⟩
      exact hle (subset_closure ⟨WithScott.ofScott x, by simp, rfl⟩)
    obtain ⟨_, ⟨E, hEF₀, rfl⟩, hgen𝒰⟩ := h𝒰.2 h𝒟ne h𝒟dir h𝒟lub hF₀𝒰
    by_cases hEempty : E = ∅
    · subst hEempty
      have hev : (genOf ∅ : Gamma P) = ⊥ := by
        ext x
        simp [genOf]
      have hbot : (⊥ : Gamma P) ∈ 𝒰 := hev ▸ hgen𝒰
      refine mem_nhds_iff.mpr ⟨univ, ?_, isOpen_univ, mem_univ _⟩
      intro F _
      exact h𝒰.1 bot_le hbot
    · have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEempty
      let n := Fintype.card E
      have hn_pos : 0 < n := Fintype.card_pos_iff.mpr hEne.coe_sort
      let equivE : Fin n ≃ E := (Fintype.equivFin E).symm
      let x₀ : Fin n → P := fun i ↦ (equivE i).1
      let W : Set (Fin n → P) := {y | genOf (Finset.univ.image y) ∈ 𝒰}
      have hx₀W : x₀ ∈ W := by
        have himg : Finset.univ.image x₀ = E := by
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and, x₀]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (equivE i).2, fun ha ↦ ⟨equivE.symm ⟨a, ha⟩, by simp⟩⟩
        simpa [W, himg] using hgen𝒰
      have hWopen : IsOpen[scott (Fin n → P) univ] W := by
        rw [isOpen_scott_iff]
        refine ⟨fun y₁ y₂ h₁₂ hy₁ ↦ ?_, fun D hDne hDdir s hs hsW ↦ ?_⟩
        · exact h𝒰.1 (closeds_closure_image_le y₁ y₂ h₁₂) hy₁
        · let 𝒟' : Set (Gamma P) := (fun d : Fin n → P ↦ genOf (Finset.univ.image d)) '' D
          have h𝒟'ne : 𝒟'.Nonempty := hDne.image _
          have h𝒟'dir : DirectedOn (· ≤ ·) 𝒟' := by
            rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
            obtain ⟨d, hdD, h₁, h₂⟩ := hDdir d₁ hd₁ d₂ hd₂
            exact ⟨genOf (Finset.univ.image d), ⟨d, hdD, rfl⟩,
              closeds_closure_image_le d₁ d h₁, closeds_closure_image_le d₂ d h₂⟩
          have h𝒟'lub : IsLUB 𝒟' (genOf (Finset.univ.image s)) := by
            refine ⟨?_, fun B hB' ↦ ?_⟩
            · rintro _ ⟨d, hdD, rfl⟩
              exact closeds_closure_image_le d s (hs.1 hdD)
            · rw [Closeds.closure_le]
              rintro _ ⟨a, ha, rfl⟩
              rw [Finset.coe_image, Finset.coe_univ, image_univ] at ha
              obtain ⟨i, rfl⟩ := ha
              have hBdir := (isClosed_withScott_iff.mp B.isClosed).2
              have hs_i : IsLUB ((fun d : Fin n → P ↦ d i) '' D) (s i) :=
                ⟨by rintro _ ⟨d, hdD, rfl⟩; exact hs.1 hdD i,
                 fun b hb ↦ by
                   have hle : s ≤ Function.update s i b := hs.2 fun d hdD j ↦ by
                     by_cases hij : j = i
                     · rw [hij, Function.update_self]; exact hb ⟨d, hdD, rfl⟩
                     · rw [Function.update_of_ne hij]; exact hs.1 hdD j
                   simpa only [Function.update_self] using hle i⟩
              have hsubB : (fun d : Fin n → P ↦ d i) '' D ⊆
                  WithScott.ofScott ⁻¹' (B : Set (WithScott P)) := by
                rintro _ ⟨d, hdD, rfl⟩
                have hle : (genOf (Finset.univ.image d) : Set (WithScott P)) ⊆
                    (B : Set (WithScott P)) :=
                  hB' (mem_image_of_mem (fun d : Fin n → P ↦ genOf (Finset.univ.image d)) hdD)
                have hmem : WithScott.toScott (d i) ∈
                    WithScott.toScott '' (Finset.univ.image d : Set P) :=
                  ⟨d i, Finset.mem_coe.mpr (Finset.mem_image_of_mem d (Finset.mem_univ i)), rfl⟩
                exact hle (subset_closure hmem)
              exact hBdir (hDne.image _) (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h i)) hs_i
                hsubB
          obtain ⟨_, ⟨d, hdD, rfl⟩, hd𝒰⟩ := h𝒰.2 h𝒟'ne h𝒟'dir h𝒟'lub hsW
          exact ⟨d, hdD, hd𝒰⟩
      rw [hprod n] at hWopen
      let _ : TopologicalSpace P := scott P univ
      rw [isOpen_pi_iff] at hWopen
      obtain ⟨I, U, hUopen, hsubW⟩ := hWopen x₀ hx₀W
      by_cases hIne : I.Nonempty
      · let C : I → Gamma P := fun i ↦
          ⟨WithScott.ofScott ⁻¹' (U i)ᶜ,
            @IsOpen.isClosed_compl P (scott P univ) (U i) (hUopen i i.2).1⟩
        have hVopen : IsOpen[upper (Gamma P)] (⋂ i : I, (Iic (C i))ᶜ) :=
          isOpen_iInter_of_finite fun i ↦ GenerateOpen.basic _ ⟨C i, rfl⟩
        refine mem_nhds_iff.mpr ⟨⋂ i : I, (Iic (C i))ᶜ, ?_, hVopen, ?_⟩
        · intro F hF
          simp only [mem_iInter, mem_compl_iff, mem_Iic] at hF
          have hex : ∀ i : I, ∃ y ∈ U i, WithScott.toScott y ∈ (F : Set (WithScott P)) :=
            fun i ↦ by
              by_contra! hall
              refine hF i fun x hxF ↦ ?_
              exact fun hxU ↦ hall (WithScott.ofScott x) hxU hxF
          obtain ⟨i₀, hi₀⟩ := hIne
          let y : Fin n → P := fun i ↦
            if hi : i ∈ I then (hex ⟨i, hi⟩).choose else (hex ⟨i₀, hi₀⟩).choose
          have hyW : y ∈ W := hsubW fun i hi ↦ by
            have hi' : i ∈ I := Finset.mem_coe.mp hi
            have heq : y i = (hex ⟨i, hi'⟩).choose := dite_eq_left hi'
            rw [heq]
            exact (hex ⟨i, hi'⟩).choose_spec.1
          have hgen_le : genOf (Finset.univ.image y) ≤ F := by
            rw [Closeds.closure_le]
            rintro _ ⟨a, ha, rfl⟩
            rw [Finset.coe_image, Finset.coe_univ, image_univ] at ha
            obtain ⟨i, rfl⟩ := ha
            by_cases hi : i ∈ I
            · have heq : y i = (hex ⟨i, hi⟩).choose := dite_eq_left hi
              change WithScott.toScott (y i) ∈ (F : Set (WithScott P))
              rw [heq]
              exact (hex ⟨i, hi⟩).choose_spec.2
            · have heq : y i = (hex ⟨i₀, hi₀⟩).choose := dite_eq_right hi
              change WithScott.toScott (y i) ∈ (F : Set (WithScott P))
              rw [heq]
              exact (hex ⟨i₀, hi₀⟩).choose_spec.2
          exact h𝒰.1 hgen_le hyW
        · simp only [mem_iInter, mem_compl_iff, mem_Iic]
          intro i hle
          have hxi : WithScott.toScott (x₀ i.1) ∈ (F₀ : Set (WithScott P)) := hEF₀ (equivE i.1).2
          exact (hle hxi) (hUopen i.1 i.2).2
      · rw [Finset.not_nonempty_iff_eq_empty] at hIne
        have hWuniv : W = univ := by
          ext y
          simp only [mem_univ, iff_true]
          exact hsubW fun i hi ↦ absurd (hIne ▸ hi) (Finset.notMem_empty i)
        have hne_univ : (Iic (⊥ : Gamma P))ᶜ =
            {F : Gamma P | (F : Set (WithScott P)).Nonempty} := by
          ext F
          simp only [mem_compl_iff, mem_Iic, mem_ofPred_eq, le_bot_iff]
          constructor
          · intro hne
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact hne (SetLike.ext fun x ↦ by
              change x ∈ (F : Set (WithScott P)) ↔ x ∈ ((⊥ : Gamma P) : Set (WithScott P))
              rw [hemp]
              exact Iff.rfl)
          · intro ⟨x, hx⟩ hbot
            have hmem : x ∈ ((⊥ : Gamma P) : Set (WithScott P)) := hbot ▸ hx
            exact hmem
        have hVopen : IsOpen[upper (Gamma P)] (Iic (⊥ : Gamma P))ᶜ :=
          GenerateOpen.basic _ ⟨⊥, rfl⟩
        refine mem_nhds_iff.mpr ⟨(Iic (⊥ : Gamma P))ᶜ, ?_, hVopen, ?_⟩
        · intro F hF
          rw [hne_univ] at hF
          obtain ⟨x, hxF⟩ := hF
          let y : Fin n → P := fun _ ↦ WithScott.ofScott x
          have hyW : y ∈ W := hWuniv ▸ mem_univ y
          have hgen_le : genOf (Finset.univ.image y) ≤ F := by
            rw [Closeds.closure_le]
            rintro _ ⟨a, ha, rfl⟩
            rw [Finset.coe_image, Finset.coe_univ, image_univ] at ha
            obtain ⟨_, rfl⟩ := ha
            exact hxF
          exact h𝒰.1 hgen_le hyW
        · rw [hne_univ]
          obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
          exact ⟨WithScott.toScott (x₀ i₀), hEF₀ (equivE i₀).2⟩

/-- **Lemma 4.6** (`arxiv:2609.39246`, line 461): Let `P` be a dcpo. Then `(P, υ(P))` is sober
if and only if for each irreducible subset `A` in `(P, υ(P))`, $\bigvee_P A$ exists. -/
theorem quasiSober_withUpper_iff_forall_isIrreducible_exists_isLUB {P : Type*} [PartialOrder P] :
    QuasiSober (WithUpper P) ↔
      ∀ A : Set (WithUpper P), IsIrreducible A → ∃ u : P, IsLUB (WithUpper.ofUpper '' A) u := by
  have hIic_closed : ∀ x : P, IsClosed (Iic (WithUpper.toUpper x)) := fun x ↦
    isOpen_compl_iff.mp (GenerateOpen.basic _ ⟨x, rfl⟩)
  have hcl_eq : ∀ x : P, closure ({WithUpper.toUpper x} : Set (WithUpper P)) =
      Iic (WithUpper.toUpper x) := by
    intro x
    refine Subset.antisymm (closure_minimal (singleton_subset_iff.mpr le_rfl) (hIic_closed x)) ?_
    intro y hyx
    rw [mem_closure_iff]
    intro U hU hyU
    by_contra! hdisj
    have hUgen : GenerateOpen {s : Set P | ∃ a, (Iic a)ᶜ = s} (WithUpper.toUpper ⁻¹' U) := hU
    have hxU : WithUpper.toUpper x ∈ U := by
      have : ∀ {S : Set P}, GenerateOpen {s : Set P | ∃ a, (Iic a)ᶜ = s} S →
          WithUpper.ofUpper y ∈ S → x ∈ S := by
        intro S hS
        induction hS with
        | basic s hs =>
          rcases hs with ⟨a, rfl⟩
          exact fun hya hxa ↦ hya (hyx.trans hxa)
        | univ => intro _; trivial
        | inter _ _ _ _ ih₁ ih₂ => intro hy; exact ⟨ih₁ hy.1, ih₂ hy.2⟩
        | sUnion _ _ ih =>
          rintro ⟨T, hTS, hyT⟩
          exact ⟨T, hTS, ih T hTS hyT⟩
      exact this hUgen hyU
    have hmem : WithUpper.toUpper x ∈ U ∩ {WithUpper.toUpper x} := ⟨hxU, rfl⟩
    rw [hdisj] at hmem
    exact hmem
  constructor
  · intro hQS A hAirr
    obtain ⟨u, hugen⟩ :=
      @QuasiSober.sober (WithUpper P) _ hQS (closure A) hAirr.closure isClosed_closure
    have hcl_u : closure ({u} : Set (WithUpper P)) = Iic u := hcl_eq (WithUpper.ofUpper u)
    rw [isGenericPoint_def, hcl_u] at hugen
    refine ⟨WithUpper.ofUpper u, ⟨?_, ?_⟩⟩
    · rintro _ ⟨a, haA, rfl⟩
      have ha : a ∈ Iic u := hugen ▸ subset_closure haA
      exact ha
    · intro b hb
      have hsub : A ⊆ Iic (WithUpper.toUpper b) := fun a haA ↦ hb ⟨a, haA, rfl⟩
      have hcl : closure A ⊆ Iic (WithUpper.toUpper b) := closure_minimal hsub (hIic_closed b)
      have hu : u ∈ Iic (WithUpper.toUpper b) := hcl (hugen ▸ le_rfl)
      exact hu
  · intro H
    refine ⟨fun {F} hFirr hFcl ↦ ?_⟩
    obtain ⟨u, hulub⟩ := H F hFirr
    have hFlow : IsLowerSet F := by
      intro x y hyx hxF
      by_contra hynotF
      have hopen : IsOpen Fᶜ := isOpen_compl_iff.mpr hFcl
      have : ∀ {S : Set P}, GenerateOpen {s : Set P | ∃ a, (Iic a)ᶜ = s} S →
          WithUpper.ofUpper y ∈ S → WithUpper.ofUpper x ∈ S := by
        intro S hS
        induction hS with
        | basic s hs => rcases hs with ⟨a, rfl⟩; exact fun hya hxa ↦ hya (hyx.trans hxa)
        | univ => intro _; trivial
        | inter _ _ _ _ ih₁ ih₂ => intro hy; exact ⟨ih₁ hy.1, ih₂ hy.2⟩
        | sUnion _ _ ih => rintro ⟨T, hTS, hyT⟩; exact ⟨T, hTS, ih T hTS hyT⟩
      exact this hopen hynotF hxF
    have huF : WithUpper.toUpper u ∈ F := by
      by_contra hunotF
      have hopen : IsOpen Fᶜ := isOpen_compl_iff.mpr hFcl
      have hbasis := isTopologicalBasis_of_subbasis (s := {s : Set (WithUpper P) |
        ∃ a : P, (Iic (WithUpper.toUpper a))ᶜ = s}) (rfl)
      obtain ⟨U, ⟨T, hTfin, rfl⟩, huU, hUFc⟩ :=
        hbasis.mem_nhds_iff.mp (hopen.mem_nhds hunotF)
      have hFsub : F ⊆ ⋃ s ∈ T, sᶜ := by
        intro z hzF
        by_contra hnot
        refine hUFc ?_ hzF
        intro s hsT
        by_contra hzs
        exact hnot (mem_biUnion hsT hzs)
      have hTne : T.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        obtain ⟨z₀, hz₀F⟩ := hFirr.nonempty
        have := hFsub hz₀F
        simp [hemp] at this
      have hTcl : ∀ s ∈ T, IsClosed sᶜ := by
        intro s hsT
        obtain ⟨a, rfl⟩ := hTfin.2 hsT
        rw [compl_compl]
        exact hIic_closed a
      obtain ⟨Tfin, rfl⟩ := hTfin.1.exists_finset_coe
      obtain ⟨s, hsT, hFs⟩ :=
        exists_subset_of_finite_biUnion_isClosed hFirr Tfin hTne hTcl hFsub
      obtain ⟨a, rfl⟩ := hTfin.2 hsT
      rw [compl_compl] at hFs
      have hua : u ≤ a := hulub.2 (by rintro _ ⟨z, hzF, rfl⟩; exact hFs hzF)
      exact huU (Iic (WithUpper.toUpper a))ᶜ hsT hua
    refine ⟨WithUpper.toUpper u, ?_⟩
    rw [isGenericPoint_def, hcl_eq]
    exact Subset.antisymm (hFlow.Iic_subset huF) fun z hzF ↦ hulub.1 ⟨z, hzF, rfl⟩

private lemma isIdeal_prod_eq_fst_prod_snd {P Q : Type*} [Preorder P] [Preorder Q]
    {I : Set (P × Q)} (hI : IsIdeal I) :
    I = (Prod.fst '' I) ×ˢ (Prod.snd '' I) ∧ IsIdeal (Prod.fst '' I) ∧ IsIdeal (Prod.snd '' I) := by
  refine ⟨Subset.antisymm (fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩) ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩⟩
    obtain ⟨p, hpI, h₁, h₂⟩ := hI.2.2 p₁ hp₁ p₂ hp₂
    exact hI.2.1 ⟨h₁.1, h₂.2⟩ hpI
  · refine ⟨hI.1.image _, fun x y hyx ⟨p, hpI, hpx⟩ ↦ ?_,
      directedOn_image.mpr (hI.2.2.mono fun _ _ h ↦ h.1)⟩
    have hp : (y, p.2) ≤ p := ⟨hpx ▸ hyx, le_rfl⟩
    exact ⟨(y, p.2), hI.2.1 hp hpI, rfl⟩
  · refine ⟨hI.1.image _, fun x y hyx ⟨p, hpI, hpx⟩ ↦ ?_,
      directedOn_image.mpr (hI.2.2.mono fun _ _ h ↦ h.2)⟩
    have hp : (p.1, y) ≤ p := ⟨le_rfl, hpx ▸ hyx⟩
    exact ⟨(p.1, y), hI.2.1 hp hpI, rfl⟩

private lemma countable_isIdeal_of_countable_nonPrincipalIdeal {P : Type*} [PartialOrder P]
    [Countable P] (hP : {I : Set P | NonPrincipalIdeal I}.Countable) :
    {I : Set P | IsIdeal I}.Countable := by
  have hsub : {I : Set P | IsIdeal I} ⊆
      {I : Set P | NonPrincipalIdeal I} ∪ range (fun x : P ↦ Iic x) := by
    intro I hI
    by_cases hg : ∃ g, IsGreatest I g
    · right
      obtain ⟨g, hgI, hgtop⟩ := hg
      refine ⟨g, Subset.antisymm (hI.2.1.Iic_subset hgI) ?_⟩
      intro x hx
      exact hgtop hx
    · left
      exact ⟨hI.1, hI.2.1, hI.2.2, hg⟩
  exact (hP.union (countable_range _)).mono hsub

private lemma countable_isIdeal_prod {P Q : Type*} [Preorder P] [Preorder Q]
    (hP : {I : Set P | IsIdeal I}.Countable) (hQ : {J : Set Q | IsIdeal J}.Countable) :
    {I : Set (P × Q) | IsIdeal I}.Countable := by
  have hsub : {I : Set (P × Q) | IsIdeal I} ⊆
      (fun p : Set P × Set Q ↦ p.1 ×ˢ p.2) ''
        ({I : Set P | IsIdeal I} ×ˢ {J : Set Q | IsIdeal J}) := by
    intro I hI
    obtain ⟨heq, h₁, h₂⟩ := isIdeal_prod_eq_fst_prod_snd hI
    exact ⟨(Prod.fst '' I, Prod.snd '' I), ⟨h₁, h₂⟩, heq.symm⟩
  exact ((hP.prod hQ).image _).mono hsub

private def finConsOrderIso {P : Type*} [PartialOrder P] (n : ℕ) :
    (P × (Fin n → P)) ≃o (Fin (n + 1) → P) where
  toFun p := Fin.cons (α := fun _ ↦ P) p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv _ := rfl
  right_inv f := Fin.cons_self_tail f
  map_rel_iff' := by
    intro ⟨a₁, f₁⟩ ⟨a₂, f₂⟩
    change (∀ i : Fin (n + 1),
      Fin.cons (α := fun _ ↦ P) a₁ f₁ i ≤ Fin.cons (α := fun _ ↦ P) a₂ f₂ i) ↔
      a₁ ≤ a₂ ∧ ∀ i : Fin n, f₁ i ≤ f₂ i
    constructor
    · intro h; exact ⟨h 0, fun i ↦ h i.succ⟩
    · rintro ⟨ha, hf⟩ i
      induction i using Fin.cases with
      | zero => exact ha
      | succ j => exact hf j

private lemma scott_fin_succ_eq_pi {P : Type*} [PartialOrder P] (n : ℕ)
    (hih : scott (Fin n → P) univ =
      @Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ))
    (hprod2 : scott (P × (Fin n → P)) univ =
      @instTopologicalSpaceProd P (Fin n → P) (scott P univ) (scott (Fin n → P) univ)) :
    scott (Fin (n + 1) → P) univ =
      @Pi.topologicalSpace (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ scott P univ) := by
  let e := finConsOrderIso (P := P) n
  have he_scott : ∀ s : Set (Fin (n + 1) → P),
      IsOpen[scott (Fin (n + 1) → P) univ] s ↔ IsOpen[scott (P × (Fin n → P)) univ] (e ⁻¹' s) := by
    intro s
    rw [isOpen_scott_iff, isOpen_scott_iff]
    constructor
    · rintro ⟨hup, hdir⟩
      refine ⟨fun x y hxy hx ↦ hup (e.monotone hxy) hx, fun D hDne hDdir u hu hu' ↦ ?_⟩
      have himg_lub : IsLUB (e '' D) (e u) :=
        ⟨by rintro _ ⟨d, hd, rfl⟩; exact e.monotone (hu.1 hd),
         fun b hb ↦ e.le_symm_apply.mp (hu.2 fun d hd ↦ e.le_symm_apply.mpr (hb ⟨d, hd, rfl⟩))⟩
      obtain ⟨_, ⟨d, hdD, rfl⟩, hds⟩ :=
        hdir (hDne.image e) (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ e.monotone h))
          himg_lub hu'
      exact ⟨d, hdD, hds⟩
    · rintro ⟨hup, hdir⟩
      refine ⟨fun x y hxy hx ↦ ?_, fun D hDne hDdir u hu hu' ↦ ?_⟩
      · have hle : e.symm x ≤ e.symm y := e.symm.monotone hxy
        have hx' : e.symm x ∈ e ⁻¹' s := by simpa using hx
        simpa using hup hle hx'
      · have himg_lub : IsLUB (e.symm '' D) (e.symm u) :=
          ⟨by rintro _ ⟨d, hd, rfl⟩; exact e.symm.monotone (hu.1 hd),
           fun b hb ↦ e.symm.le_symm_apply.mp
             (hu.2 fun d hd ↦ e.symm.le_symm_apply.mpr (hb ⟨d, hd, rfl⟩))⟩
        have hu'' : e.symm u ∈ e ⁻¹' s := by simpa using hu'
        obtain ⟨_, ⟨d, hdD, rfl⟩, hds⟩ :=
          hdir (hDne.image e.symm) (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ e.symm.monotone h))
            himg_lub hu''
        exact ⟨d, hdD, by simpa using hds⟩
  let _ : TopologicalSpace P := scott P univ
  let _ : TopologicalSpace (Fin n → P) :=
    @Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ)
  let hpi : @Homeomorph (P × (Fin n → P)) (Fin (n + 1) → P)
      (@instTopologicalSpaceProd P (Fin n → P) (scott P univ)
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ)))
      (@Pi.topologicalSpace (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ scott P univ)) :=
    { toEquiv := e.toEquiv
      continuous_toFun := @continuous_pi (P × (Fin n → P)) (Fin (n + 1)) (fun _ ↦ P)
        (@instTopologicalSpaceProd P (Fin n → P) (scott P univ)
          (@Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ)))
        (fun _ ↦ scott P univ) (fun p i ↦ e p i) fun i ↦ by
        have hi_eq : (fun p : P × (Fin n → P) ↦ e p i) =
            Fin.cases (motive := fun _ ↦ (P × (Fin n → P)) → P)
              Prod.fst (fun j p ↦ p.2 j) i := by
          induction i using Fin.cases with
          | zero => ext p; rfl
          | succ j => ext p; rfl
        rw [hi_eq]
        induction i using Fin.cases with
        | zero => exact @continuous_fst P (Fin n → P) (scott P univ) _
        | succ j =>
          exact (@continuous_apply (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ) j).comp
            (@continuous_snd P (Fin n → P) (scott P univ) _)
      continuous_invFun := @Continuous.prodMk P (Fin n → P) (Fin (n + 1) → P)
        (scott P univ)
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ))
        (@Pi.topologicalSpace (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ scott P univ))
        (fun f ↦ f 0) (fun f j ↦ f j.succ)
        (@continuous_apply (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ scott P univ) 0)
        (@continuous_pi (Fin (n + 1) → P) (Fin n) (fun _ ↦ P)
          (@Pi.topologicalSpace (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ scott P univ))
          (fun _ ↦ scott P univ) (fun f j ↦ f j.succ) fun j ↦
          @continuous_apply (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ scott P univ) j.succ) }
  ext s
  have h1 : @instTopologicalSpaceProd P (Fin n → P) (scott P univ) (scott (Fin n → P) univ) =
      @instTopologicalSpaceProd P (Fin n → P) (scott P univ)
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ)) := by
    rw [hih]
  have hpi_open : IsOpen[@Pi.topologicalSpace (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ scott P univ)] s ↔
      IsOpen[@instTopologicalSpaceProd P (Fin n → P) (scott P univ)
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ))] (e ⁻¹' s) := by
    change IsOpen[@Pi.topologicalSpace (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ scott P univ)] s ↔
      IsOpen[@instTopologicalSpaceProd P (Fin n → P) (scott P univ)
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ))] (hpi ⁻¹' s)
    exact (@Homeomorph.isOpen_preimage (P × (Fin n → P)) (Fin (n + 1) → P)
      (@instTopologicalSpaceProd P (Fin n → P) (scott P univ)
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ)))
      (@Pi.topologicalSpace (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ scott P univ)) hpi s).symm
  change IsOpen[scott (Fin (n + 1) → P) univ] s ↔
    IsOpen[@Pi.topologicalSpace (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ scott P univ)] s
  rw [he_scott, hprod2, h1, ← hpi_open]

/-- **Corollary (Countable-Ideal Sobriety Criterion)**: If `P` is a countable poset with countably
many non-principal ideals, then `Σ Γ P` is sober. -/
theorem quasiSober_gamma_of_countable_nonPrincipalIdeals {P : Type*} [PartialOrder P]
    [Countable P] (hP : {I : Set P | NonPrincipalIdeal I}.Countable) :
    QuasiSober (WithScott (Gamma P)) := by
  have hPideal : {I : Set P | IsIdeal I}.Countable :=
    countable_isIdeal_of_countable_nonPrincipalIdeal hP
  have hind : ∀ n : ℕ,
      {I : Set (Fin n → P) | IsIdeal I}.Countable ∧
      scott (Fin n → P) univ =
        @Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ scott P univ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · have hsub : {I : Set (Fin 0 → P) | IsIdeal I} ⊆ {univ} := by
          intro I hI
          simp only [mem_singleton_iff]
          obtain ⟨x₀, hx₀⟩ := hI.1
          exact eq_univ_of_forall fun y ↦ Subsingleton.elim x₀ y ▸ hx₀
        exact (countable_singleton _).mono hsub
      · ext s
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
        · simp
        · have hs : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
          subst hs; simp
    | succ n ih =>
      let e := finConsOrderIso (P := P) n
      have hcntProd : {I : Set (P × (Fin n → P)) | IsIdeal I}.Countable :=
        countable_isIdeal_prod hPideal ih.1
      have hcntSucc : {I : Set (Fin (n + 1) → P) | IsIdeal I}.Countable := by
        have hsub : {I : Set (Fin (n + 1) → P) | IsIdeal I} ⊆
            (fun I : Set (P × (Fin n → P)) ↦ e '' I) '' {I | IsIdeal I} := by
          intro I hI
          refine ⟨e ⁻¹' I, ⟨?_, ?_, ?_⟩, e.toEquiv.image_preimage I⟩
          · obtain ⟨f₀, hf₀⟩ := hI.1; exact ⟨e.symm f₀, by simpa using hf₀⟩
          · intro x y hyx hx; exact hI.2.1 (e.monotone hyx) hx
          · intro x hx y hy
            obtain ⟨z, hzI, h₁, h₂⟩ := hI.2.2 (e x) hx (e y) hy
            exact ⟨e.symm z, by simpa using hzI, e.le_symm_apply.mpr h₁, e.le_symm_apply.mpr h₂⟩
        exact (hcntProd.image _).mono hsub
      have hprod2 : scott (P × (Fin n → P)) univ =
          @instTopologicalSpaceProd P (Fin n → P) (scott P univ) (scott (Fin n → P) univ) :=
        scott_prod_eq_prod_of_countable_nonPrincipalIdeals hP
          (ih.1.mono (show {I : Set (Fin n → P) | NonPrincipalIdeal I} ⊆ {I | IsIdeal I} from
            fun _ hI ↦ ⟨hI.1, hI.2.1, hI.2.2.1⟩))
      exact ⟨hcntSucc, scott_fin_succ_eq_pi n ih.2 hprod2⟩
  have htop : scott (Gamma P) univ = upper (Gamma P) :=
    scott_gamma_eq_upper_gamma fun n ↦ (hind n).2
  have hUpperSober : QuasiSober (WithUpper (Gamma P)) :=
    quasiSober_withUpper_iff_forall_isIrreducible_exists_isLUB.mpr fun A _ ↦
      ⟨sSup (WithUpper.ofUpper '' A), isLUB_sSup _⟩
  let e : WithScott (Gamma P) ≃ₜ WithUpper (Gamma P) :=
    { toEquiv := WithScott.ofScott.trans WithUpper.toUpper
      continuous_toFun := continuous_def.mpr fun U hU ↦ by
        change IsOpen[scott (Gamma P) univ] (WithUpper.toUpper ⁻¹' U)
        rw [htop]; exact hU
      continuous_invFun := continuous_def.mpr fun U hU ↦ by
        change IsOpen[upper (Gamma P)] (WithScott.ofScott ⁻¹' U)
        rw [← htop]; exact hU }
  exact e.isClosedEmbedding.quasiSober

end Papers.arxiv_2609_39246
