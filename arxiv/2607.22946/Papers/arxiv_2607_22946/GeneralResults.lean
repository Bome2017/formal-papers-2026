module

public import Papers.arxiv_2607_22946.OrderTwoActions
public import Papers.arxiv_2607_22946.M1M2Actions
public import Papers.arxiv_2607_22946.M3M4Actions
public import Papers.arxiv_2607_22946.M5M6Actions

/-!
# General Structural Results and Global Classification Summary

Synthesizes the general structural theorems of Section 5 (Lemmas 1, 2, and 3 and the Final Remark)
together with the global classification summary of Sections 3 and 4 of Ramón H. Ruiz-Medina,
*"A note on simple actions of small monoids"* (`arXiv:2607.22946v1`).

## Main declarations

- **Section 5, Lemma 1 (Orbit-cardinality bound)**: `lemma1_natCard_le_of_isSimple`,
  `lemma1_card_le_of_isSimple`.
- **Section 5, Lemma 2 (Totality of subactions)**: `lemma2_subaction_isTotal`,
  `lemma2_no_hom_nonTotal_to_total`.
- **Section 5, Lemma 3 & erratum repair (Simplicity vs. indecomposability)**:
  `lemma3_isSimple_imp_isIndecomposable`, `lemma3_converse_counterexample`,
  `lemma3_repaired_iff_of_compl_invariant`, `lemma3_repaired_iff_of_group`.
- **Global classification & non-simplicity theorems**: `order_two_general_no_simple`,
  `order_three_general_no_simple`, `order_three_global_summary_counts`.

## Source correspondence

- `arXiv:2607.22946v1`, Section 4.7 (lines 930–970): `order_three_global_summary_counts`.
- `arXiv:2607.22946v1`, Section 5, Lemma 1 (lines 976–997): `lemma1_natCard_le_of_isSimple`,
  `lemma1_card_le_of_isSimple`.
- `arXiv:2607.22946v1`, Section 5, Lemma 2 (lines 999–1009) & Final Remark (lines 1033–1036):
  `lemma2_subaction_isTotal`, `lemma2_no_hom_nonTotal_to_total`.
- `arXiv:2607.22946v1`, Section 5, Lemma 3 (lines 1011–1031):
  `lemma3_isSimple_imp_isIndecomposable`, `lemma3_converse_counterexample`,
  `lemma3_repaired_iff_of_compl_invariant`, `lemma3_repaired_iff_of_group`.

## Formalization Notes

- Section 5, Lemma 3 (`arXiv:2607.22946v1`, lines 1011–1031): states unconditionally that a
  non-empty partial $M$-set $\Omega$ is simple if and only if it is indecomposable. The forward
  implication holds (`lemma3_isSimple_imp_isIndecomposable`), whereas the converse fails even for
  total actions (`lemma3_converse_counterexample`, via `orderTwoReset2Action`); the sharp repaired
  equivalence holds whenever complements of invariant subsets are invariant
  (`lemma3_repaired_iff_of_compl_invariant`), including all group actions
  (`lemma3_repaired_iff_of_group`).
-/

@[expose] public section

namespace Papers.arxiv_2607_22946

/-! ### Section 5, Lemma 1: Cardinality Bound for Simple Actions -/

/-- **Section 5, Lemma 1 (`Nat.card` form)**: for any finite monoid $M$ and nonempty simple
partial (or total) action $\alpha$ of $M$ on $X$, `Nat.card X ≤ Nat.card M`. -/
theorem lemma1_natCard_le_of_isSimple {M X : Type*} [Monoid M] [Finite M] [Nonempty X]
    {α : PartialMonoidAction M X} (h : α.IsSimple) : Nat.card X ≤ Nat.card M :=
  α.natCard_le_natCard_of_isSimple h

/-- **Section 5, Lemma 1 (`Fintype.card` form)**: for any finite monoid $M$ and nonempty simple
partial (or total) action $\alpha$ of $M$ on a finite set $X$, `Fintype.card X ≤ Fintype.card M`. -/
theorem lemma1_card_le_of_isSimple {M X : Type*} [Monoid M] [Fintype M] [Fintype X] [Nonempty X]
    {α : PartialMonoidAction M X} (h : α.IsSimple) : Fintype.card X ≤ Fintype.card M :=
  α.card_le_card_of_isSimple h

/-! ### Section 5, Lemma 2: Totality of Subactions -/

/-- **Section 5, Lemma 2**: if $\alpha$ is a total partial monoid action of $M$ on $\Omega$ and
$\Lambda \subseteq \Omega$ is an $\alpha$-invariant subset, then the restricted subaction
`α.restrict hΛ` is total. -/
theorem lemma2_subaction_isTotal {M Ω : Type*} [Monoid M] {α : PartialMonoidAction M Ω}
    (hα : α.IsTotal) {Λ : Set Ω} (hΛ : α.IsInvariant Λ) : (α.restrict hΛ).IsTotal :=
  hα.restrict hΛ

/-- **Section 5, Final Remark**: no genuinely partial (non-total) $M$-set admits a morphism into
a total $M$-set; in particular, it cannot embed as a subaction of a total action. -/
theorem lemma2_no_hom_nonTotal_to_total {M X Ω : Type*} [Monoid M]
    {β : PartialMonoidAction M X} {α : PartialMonoidAction M Ω}
    (hβ : ¬ β.IsTotal) (hα : α.IsTotal) : IsEmpty (PartialMonoidAction.Hom β α) :=
  PartialMonoidAction.isEmpty_hom_of_not_isTotal hβ hα

/-! ### Section 5, Lemma 3: Simplicity vs. Indecomposability -/

/-- **Section 5, Lemma 3 ($(\Rightarrow)$)**: every simple partial $M$-set is indecomposable. -/
theorem lemma3_isSimple_imp_isIndecomposable {M Ω : Type*} [Monoid M]
    {α : PartialMonoidAction M Ω} (h : α.IsSimple) : α.IsIndecomposable :=
  h.isIndecomposable

/-- **Section 5, Lemma 3 counterexample (`arXiv:2607.22946v1`, line 1011)**: the unguarded
converse (`IsIndecomposable → IsSimple`) fails even for a $2$-element total action of
`OrderTwoMonoid`. -/
theorem lemma3_converse_counterexample :
    ∃ α : PartialMonoidAction OrderTwoMonoid (Fin 2), α.IsIndecomposable ∧ ¬ α.IsSimple :=
  ⟨orderTwoReset2Action, isIndecomposable_orderTwoReset2Action, not_isSimple_orderTwoReset2Action⟩

/-- **Repaired Lemma 3 (complement-invariance criterion)**: if the complement of every
$\alpha$-invariant subset is $\alpha$-invariant, then $\alpha$ is simple if and only if
$\alpha$ is indecomposable. -/
theorem lemma3_repaired_iff_of_compl_invariant {M Ω : Type*} [Monoid M]
    {α : PartialMonoidAction M Ω} (hc : ∀ S : Set Ω, α.IsInvariant S → α.IsInvariant Sᶜ) :
    α.IsSimple ↔ α.IsIndecomposable :=
  PartialMonoidAction.isSimple_iff_isIndecomposable_of_compl_invariant hc

/-- **Repaired Lemma 3 (group specialization)**: for any group $G$, a partial monoid action of
$G$ on $\Omega$ is simple if and only if it is indecomposable. -/
theorem lemma3_repaired_iff_of_group {G Ω : Type*} [Group G] (α : PartialMonoidAction G Ω) :
    α.IsSimple ↔ α.IsIndecomposable :=
  PartialMonoidAction.isSimple_iff_isIndecomposable_of_group α

/-! ### Universal Non-Simplicity & Global Summary for Non-Group Monoids of Orders 2 and 3 -/

/-- For every non-group monoid $M$ of order `2` (`Nat.card M = 2`, `∃ m : M, ¬ IsUnit m`) and
every finite set $X$ with `2 ≤ Nat.card X`, no partial or total action of $M$ on $X$ is simple. -/
theorem order_two_general_no_simple {M X : Type*} [Monoid M] [Finite X]
    (hM : Nat.card M = 2) (hng : ∃ m : M, ¬ IsUnit m) (hX : 2 ≤ Nat.card X)
    (α : PartialMonoidAction M X) : ¬ α.IsSimple := by
  obtain ⟨e⟩ := orderTwoMonoid_classification_natCard hM hng
  let φ : OrderTwoMonoid ≃* M := e.symm
  let α' : PartialMonoidAction OrderTwoMonoid X :=
    { act := fun m ↦ α.act (φ m)
      act_one := by rw [map_one, α.act_one]
      act_mul := fun m n ↦ by simp [α.act_mul] }
  have hinv : ∀ S : Set X, α'.IsInvariant S ↔ α.IsInvariant S := fun S ↦
    ⟨fun h m x hx y hy ↦ by
      have hm : φ (e m) = m := e.symm_apply_apply m
      exact h (e m) x hx y (by change y ∈ α.act (φ (e m)) x; rwa [hm]),
     fun h m x hx y hy ↦ h (φ m) x hx y hy⟩
  intro hsimp
  exact orderTwo_no_simple_of_two_le_card hX α' fun S hS ↦
    hsimp S ((hinv S).mp hS)

/-- For every monoid $M$ of order `3` (`Nat.card M = 3`) and every set $X$ with
`4 ≤ Nat.card X`, no partial or total action of $M$ on $X$ is simple. -/
theorem order_three_general_no_simple {M X : Type*} [Monoid M]
    (hM : Nat.card M = 3) (hX : 4 ≤ Nat.card X) (α : PartialMonoidAction M X) :
    ¬ α.IsSimple := by
  intro hsimp
  have : Finite M := Nat.finite_of_card_ne_zero (by omega)
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega)).1
  have hle := α.natCard_le_natCard_of_isSimple hsimp
  omega

/-- **Global Summary Table (Section 4.7)**: exact counts of valid partial/total actions and
isomorphism classes across `MonoidM1` through `MonoidM6` for $|X| = 1, 2, 3$. -/
theorem order_three_global_summary_counts :
    (Nat.card (PartialMonoidAction MonoidM1 (Fin 1)) = 2 ∧
      Nat.card (Quotient (isoSetoid MonoidM1 (Fin 1))) = 2 ∧
      Nat.card (PartialMonoidAction MonoidM1 (Fin 2)) = 7 ∧
      Nat.card (Quotient (isoSetoid MonoidM1 (Fin 2))) = 5 ∧
      Nat.card (PartialMonoidAction MonoidM1 (Fin 3)) = 32 ∧
      Nat.card (Quotient (isoSetoid MonoidM1 (Fin 3))) = 10) ∧
    (Nat.card (PartialMonoidAction MonoidM2 (Fin 1)) = 3 ∧
      Nat.card (Quotient (isoSetoid MonoidM2 (Fin 1))) = 3 ∧
      Nat.card (PartialMonoidAction MonoidM2 (Fin 2)) = 15 ∧
      Nat.card (Quotient (isoSetoid MonoidM2 (Fin 2))) = 9 ∧
      Nat.card (PartialMonoidAction MonoidM2 (Fin 3)) = 102 ∧
      Nat.card (Quotient (isoSetoid MonoidM2 (Fin 3))) = 24) ∧
    (Nat.card (PartialMonoidAction MonoidM3 (Fin 1)) = 2 ∧
      Nat.card (Quotient (isoSetoid MonoidM3 (Fin 1))) = 2 ∧
      Nat.card (PartialMonoidAction MonoidM3 (Fin 2)) = 8 ∧
      Nat.card (Quotient (isoSetoid MonoidM3 (Fin 2))) = 5 ∧
      Nat.card (PartialMonoidAction MonoidM3 (Fin 3)) = 41 ∧
      Nat.card (Quotient (isoSetoid MonoidM3 (Fin 3))) = 10) ∧
    (Nat.card (PartialMonoidAction MonoidM4 (Fin 1)) = 2 ∧
      Nat.card (Quotient (isoSetoid MonoidM4 (Fin 1))) = 2 ∧
      Nat.card (PartialMonoidAction MonoidM4 (Fin 2)) = 10 ∧
      Nat.card (Quotient (isoSetoid MonoidM4 (Fin 2))) = 6 ∧
      Nat.card (PartialMonoidAction MonoidM4 (Fin 3)) = 77 ∧
      Nat.card (Quotient (isoSetoid MonoidM4 (Fin 3))) = 17) ∧
    (Nat.card (PartialMonoidAction MonoidM5 (Fin 1)) = 2 ∧
      Nat.card (Quotient (isoSetoid MonoidM5 (Fin 1))) = 2 ∧
      Nat.card (PartialMonoidAction MonoidM5 (Fin 2)) = 8 ∧
      Nat.card (Quotient (isoSetoid MonoidM5 (Fin 2))) = 5 ∧
      Nat.card (PartialMonoidAction MonoidM5 (Fin 3)) = 44 ∧
      Nat.card (Quotient (isoSetoid MonoidM5 (Fin 3))) = 11) ∧
    (Nat.card (PartialMonoidAction MonoidM6 (Fin 1)) = 2 ∧
      Nat.card (Quotient (isoSetoid MonoidM6 (Fin 1))) = 2 ∧
      Nat.card (PartialMonoidAction MonoidM6 (Fin 2)) = 7 ∧
      Nat.card (Quotient (isoSetoid MonoidM6 (Fin 2))) = 5 ∧
      Nat.card (PartialMonoidAction MonoidM6 (Fin 3)) = 35 ∧
      Nat.card (Quotient (isoSetoid MonoidM6 (Fin 3))) = 10) :=
  ⟨⟨m1_fin1_card, m1_fin1_classes_card, m1_fin2_card, m1_fin2_classes_card,
      m1_fin3_card, m1_fin3_classes_card⟩,
   ⟨m2_fin1_card, m2_fin1_classes_card, m2_fin2_card, m2_fin2_classes_card,
      m2_fin3_card, m2_fin3_classes_card⟩,
   ⟨m3_fin1_card, m3_fin1_classes_card, m3_fin2_card, m3_fin2_classes_card,
      m3_fin3_card, m3_fin3_classes_card⟩,
   ⟨m4_fin1_card, m4_fin1_classes_card, m4_fin2_card, m4_fin2_classes_card,
      m4_fin3_card, m4_fin3_classes_card⟩,
   ⟨m5_fin1_card, m5_fin1_classes_card, m5_fin2_card, m5_fin2_classes_card,
      m5_fin3_card, m5_fin3_classes_card⟩,
   ⟨m6_fin1_card, m6_fin1_classes_card, m6_fin2_card, m6_fin2_classes_card,
      m6_fin3_card, m6_fin3_classes_card⟩⟩

end Papers.arxiv_2607_22946
