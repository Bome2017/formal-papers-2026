module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.HypergraphRegularity.PartiteRemoval
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removal Lemma for `C_7^-`-Conspiracies (`arXiv:2608.24740v1`, Section 5)

Formalization of `(t, ℓ)`-quintuple systems, `C_7^-`-conspiracies, the general partite removal
lemma (including degenerate `r = 0` and edgeless cases), the `5`-uniform conspiracy pattern `F` on
`14` vertices, and the `C_7^-`-conspiracy removal lemma from Basu, Reiher, Rödl, and Schacht
(`arXiv:2608.24740v1`, Section 2 and Section 5), proved under standard Lean axioms via
`TauCeti.UniformHypergraph.partite_removal_of_disjoint_parts`.

## Main declarations

* `Papers.arxiv_2608_24740.Quintuple`: type `Fin t × Fin t × Fin t × Fin ℓ × Fin ℓ` of triad
  quintuples `(i, j, k, α, β)`.
* `Papers.arxiv_2608_24740.IsQuintupleSystem`: predicate asserting pairwise distinctness of the
  three vertex-class coordinates `i, j, k` in every quintuple of `Q`.
* `Papers.arxiv_2608_24740.Conspiracy`: type `(ZMod 7 → Fin t) × (ZMod 7 → Fin ℓ)` of
  `14`-tuples `(i_0, …, i_6, j_{01}, …, j_{60})`.
* `Papers.arxiv_2608_24740.IsConspiracy`: predicate characterizing `C_7^-`-conspiracies in a
  quintuple set `Q`.
* `Papers.arxiv_2608_24740.conspiracies`: finset of all `C_7^-`-conspiracies in `Q`.
* `Papers.arxiv_2608_24740.partite_removal_lemma`: partite `r`-uniform hypergraph removal lemma
  for arbitrary `r, s : ℕ` and pairwise disjoint vertex classes `V : Fin s → Finset W`.
* `Papers.arxiv_2608_24740.conspiracyVertexEquiv`: equivalence `ZMod 7 ⊕ ZMod 7 ≃ Fin 14`
  identifying the `14` pattern vertices with `Fin 14`.
* `Papers.arxiv_2608_24740.conspiracyEdge`: the `5`-vertex pattern hyperedge associated with
  `k : ZMod 7`.
* `Papers.arxiv_2608_24740.conspiracyPattern`: the `5`-uniform hypergraph `F` on `Fin 14` with
  `6` hyperedges corresponding to `k ∈ (ZMod 7) \ {0}`.
* `Papers.arxiv_2608_24740.card_conspiracyPattern_edges`,
  `Papers.arxiv_2608_24740.conspiracyPattern_edges_nonempty`: edge count `6` and nonemptiness
  of `conspiracyPattern.edges`.
* `Papers.arxiv_2608_24740.c7Minus_conspiracy_removal`: the `C_7^-`-conspiracy removal lemma.

## Source correspondence

* `sparse-removal.tex` (`arXiv:2608.24740v1`):
  * Section 2 (lines 569–571, `\label{def:conspiracy}` lines 623–631,
    `\label{prop:reducedremoval}` lines 662–672): `Quintuple`, `IsQuintupleSystem`, `Conspiracy`,
    `IsConspiracy`, `conspiracies`, `c7Minus_conspiracy_removal`.
  * Section 5 (`\label{sec:reduced-removal}`, `\label{thm:partite}` lines 1523–1534, and
    lines 1544–1601): `partite_removal_lemma`, `conspiracyPattern`,
    `card_conspiracyPattern_edges`, `conspiracyPattern_edges_nonempty`, and the proof of
    `c7Minus_conspiracy_removal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Quintuple systems and `C_7^-`-conspiracies -/

section Conspiracies

/-- A **quintuple** `(i, j, k, α, β) ∈ Fin t × Fin t × Fin t × Fin ℓ × Fin ℓ` indexing a triad
in a `(t, ℓ)`-partition. -/
abbrev Quintuple (t ℓ : ℕ) := Fin t × Fin t × Fin t × Fin ℓ × Fin ℓ

/-- A finite set `Q` of quintuples is a **`(t, ℓ)`-quintuple system** when the first three
vertex-class coordinates `q.1`, `q.2.1`, and `q.2.2.1` of every `q ∈ Q` are pairwise distinct. -/
def IsQuintupleSystem {t ℓ : ℕ} (Q : Finset (Quintuple t ℓ)) : Prop :=
  ∀ q ∈ Q, q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1

/-- Logical characterization of `IsQuintupleSystem`. -/
theorem isQuintupleSystem_iff {t ℓ : ℕ} {Q : Finset (Quintuple t ℓ)} :
    IsQuintupleSystem Q ↔ ∀ q ∈ Q, q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 :=
  Iff.rfl

/-- Decidability of `IsQuintupleSystem`. -/
instance instDecidablePredIsQuintupleSystem {t ℓ : ℕ} :
    DecidablePred (IsQuintupleSystem (t := t) (ℓ := ℓ)) :=
  fun _ ↦ decidable_of_iff' _ isQuintupleSystem_iff

/-- Every subset of a `(t, ℓ)`-quintuple system is a `(t, ℓ)`-quintuple system. -/
theorem IsQuintupleSystem.mono {t ℓ : ℕ} {Q Q' : Finset (Quintuple t ℓ)}
    (hQ : IsQuintupleSystem Q) (hsub : Q' ⊆ Q) : IsQuintupleSystem Q' :=
  isQuintupleSystem_iff.mpr fun q hq ↦ isQuintupleSystem_iff.mp hQ q (hsub hq)

/-- Removing quintuples from a `(t, ℓ)`-quintuple system preserves `IsQuintupleSystem`. -/
theorem IsQuintupleSystem.sdiff {t ℓ : ℕ} {Q Q' : Finset (Quintuple t ℓ)}
    (hQ : IsQuintupleSystem Q) : IsQuintupleSystem (Q \ Q') :=
  hQ.mono Finset.sdiff_subset

/-- A **`C_7^-`-conspiracy** candidate `(i, j)` consisting of vertex-class indices
`i : ZMod 7 → Fin t` and pair-class indices `j : ZMod 7 → Fin ℓ`, where `j k` corresponds to the
pair `(k, k + 1)`. -/
abbrev Conspiracy (t ℓ : ℕ) := (ZMod 7 → Fin t) × (ZMod 7 → Fin ℓ)

/-- A `14`-tuple `c : Conspiracy t ℓ` is a **`C_7^-`-conspiracy in `Q`** when for every nonzero
`k : ZMod 7`, the quintuple `(c.1 (k - 1), c.1 k, c.1 (k + 1), c.2 (k - 1), c.2 k)` lies in `Q`.
-/
def IsConspiracy {t ℓ : ℕ} (Q : Finset (Quintuple t ℓ)) (c : Conspiracy t ℓ) : Prop :=
  ∀ k : ZMod 7, k ≠ 0 → (c.1 (k - 1), c.1 k, c.1 (k + 1), c.2 (k - 1), c.2 k) ∈ Q

/-- Logical characterization of `IsConspiracy`. -/
@[simp]
theorem isConspiracy_iff {t ℓ : ℕ} {Q : Finset (Quintuple t ℓ)} {c : Conspiracy t ℓ} :
    IsConspiracy Q c ↔
      ∀ k : ZMod 7, k ≠ 0 → (c.1 (k - 1), c.1 k, c.1 (k + 1), c.2 (k - 1), c.2 k) ∈ Q :=
  Iff.rfl

/-- Decidability of `IsConspiracy`. -/
instance instDecidablePredIsConspiracy {t ℓ : ℕ} (Q : Finset (Quintuple t ℓ)) :
    DecidablePred (IsConspiracy Q) :=
  fun _ ↦ decidable_of_iff' _ isConspiracy_iff

/-- A `C_7^-`-conspiracy in `Q₁` remains a `C_7^-`-conspiracy in any superset `Q₂`. -/
theorem IsConspiracy.mono {t ℓ : ℕ} {Q₁ Q₂ : Finset (Quintuple t ℓ)} {c : Conspiracy t ℓ}
    (hc : IsConspiracy Q₁ c) (hsub : Q₁ ⊆ Q₂) : IsConspiracy Q₂ c :=
  isConspiracy_iff.mpr fun k hk ↦ hsub (isConspiracy_iff.mp hc k hk)

/-- The quintuple of a `C_7^-`-conspiracy at a nonzero index `k : ZMod 7` lies in `Q`. -/
theorem IsConspiracy.mem_of_ne_zero {t ℓ : ℕ} {Q : Finset (Quintuple t ℓ)} {c : Conspiracy t ℓ}
    (hc : IsConspiracy Q c) {k : ZMod 7} (hk : k ≠ 0) :
    (c.1 (k - 1), c.1 k, c.1 (k + 1), c.2 (k - 1), c.2 k) ∈ Q :=
  isConspiracy_iff.mp hc k hk

/-- The finite set of all `C_7^-`-conspiracies in `Q`. -/
def conspiracies {t ℓ : ℕ} (Q : Finset (Quintuple t ℓ)) : Finset (Conspiracy t ℓ) :=
  Finset.univ.filter (IsConspiracy Q)

/-- Definitional formula for `conspiracies`. -/
theorem conspiracies_def {t ℓ : ℕ} (Q : Finset (Quintuple t ℓ)) :
    conspiracies Q = Finset.univ.filter (IsConspiracy Q) := by
  rfl

/-- Membership characterization for `conspiracies`. -/
@[simp]
theorem mem_conspiracies_iff {t ℓ : ℕ} {Q : Finset (Quintuple t ℓ)} {c : Conspiracy t ℓ} :
    c ∈ conspiracies Q ↔ IsConspiracy Q c := by
  simp [conspiracies_def]

/-- Inclusion of quintuple sets induces inclusion of their conspiracy sets. -/
theorem conspiracies_mono {t ℓ : ℕ} {Q₁ Q₂ : Finset (Quintuple t ℓ)} (hsub : Q₁ ⊆ Q₂) :
    conspiracies Q₁ ⊆ conspiracies Q₂ := fun _ hc ↦
  mem_conspiracies_iff.mpr ((mem_conspiracies_iff.mp hc).mono hsub)

/-- `conspiracies Q` is empty iff `Q` contains no `C_7^-`-conspiracies. -/
theorem conspiracies_eq_empty_iff {t ℓ : ℕ} {Q : Finset (Quintuple t ℓ)} :
    conspiracies Q = ∅ ↔ ∀ c : Conspiracy t ℓ, ¬ IsConspiracy Q c := by
  simp [Finset.eq_empty_iff_forall_notMem]

end Conspiracies

/-! ### `ZMod 7` arithmetic helpers and the `5`-uniform conspiracy pattern -/

section Pattern

private lemma zmod7_one_ne_zero : (1 : ZMod 7) ≠ 0 := by decide

private lemma zmod7_two_ne_zero : (2 : ZMod 7) ≠ 0 := by decide

private lemma zmod7_sub_one_ne_self (k : ZMod 7) : k - 1 ≠ k :=
  fun h ↦ zmod7_one_ne_zero (sub_eq_self.mp h)

private lemma zmod7_self_ne_add_one (k : ZMod 7) : k ≠ k + 1 :=
  fun h ↦ zmod7_one_ne_zero (left_eq_add.mp h)

private lemma zmod7_sub_one_ne_add_one (k : ZMod 7) : k - 1 ≠ k + 1 := fun h ↦
  zmod7_two_ne_zero (by calc (2 : ZMod 7) = (k + 1) - (k - 1) := by ring
    _ = 0 := sub_eq_zero.mpr h.symm)

private lemma zmod7_pair_eq_of_mem {k₁ k₂ : ZMod 7}
    (h₁ : k₁ - 1 = k₂ - 1 ∨ k₁ - 1 = k₂) (h₂ : k₁ = k₂ - 1 ∨ k₁ = k₂) : k₁ = k₂ := by
  rcases h₂ with h2 | h2
  · rw [h2] at h₁
    rcases h₁ with h1 | h1
    · exact absurd (sub_eq_self.mp h1) zmod7_one_ne_zero
    · exact absurd (by calc (2 : ZMod 7) = k₂ - (k₂ - 1 - 1) := by ring
        _ = 0 := sub_eq_zero.mpr h1.symm) zmod7_two_ne_zero
  · exact h2

private lemma card_zmod7_ne_zero :
    #((Finset.univ : Finset (ZMod 7)).filter (· ≠ 0)) = 6 := by
  have hfilt : (Finset.univ : Finset (ZMod 7)).filter (· ≠ 0) = Finset.univ.erase 0 := by
    ext k; simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

private lemma card_and_prod_five_of_zmod7 {α M : Type*} [DecidableEq α] [CommMonoid M]
    (π : α → ZMod 7 ⊕ ZMod 7) (k : ZMod 7) {a b c d e : α}
    (ha : π a = Sum.inl (k - 1)) (hb : π b = Sum.inl k) (hc : π c = Sum.inl (k + 1))
    (hd : π d = Sum.inr (k - 1)) (he : π e = Sum.inr k) (f : α → M) :
    #({a, b, c, d, e} : Finset α) = 5 ∧
      ∏ x ∈ ({a, b, c, d, e} : Finset α), f x = f a * (f b * (f c * (f d * f e))) := by
  have hab : a ≠ b := fun h ↦ zmod7_sub_one_ne_self k (Sum.inl.inj (ha.symm.trans (h ▸ hb)))
  have hac : a ≠ c := fun h ↦ zmod7_sub_one_ne_add_one k (Sum.inl.inj (ha.symm.trans (h ▸ hc)))
  have had : a ≠ d := fun h ↦ by cases ha.symm.trans (h ▸ hd)
  have hae : a ≠ e := fun h ↦ by cases ha.symm.trans (h ▸ he)
  have hbc : b ≠ c := fun h ↦ zmod7_self_ne_add_one k (Sum.inl.inj (hb.symm.trans (h ▸ hc)))
  have hbd : b ≠ d := fun h ↦ by cases hb.symm.trans (h ▸ hd)
  have hbe : b ≠ e := fun h ↦ by cases hb.symm.trans (h ▸ he)
  have hcd : c ≠ d := fun h ↦ by cases hc.symm.trans (h ▸ hd)
  have hce : c ≠ e := fun h ↦ by cases hc.symm.trans (h ▸ he)
  have hde : d ≠ e := fun h ↦ zmod7_sub_one_ne_self k (Sum.inr.inj (hd.symm.trans (h ▸ he)))
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
  · rw [Finset.prod_insert (by simp [hab, hac, had, hae]),
      Finset.prod_insert (by simp [hbc, hbd, hbe]),
      Finset.prod_insert (by simp [hcd, hce]),
      Finset.prod_insert (by simp [hde]), Finset.prod_singleton]

/-- Equivalence between `ZMod 7 ⊕ ZMod 7` (left vertices `k ∈ ZMod 7`, right pairs
`(k, k + 1)`) and `Fin 14`. -/
def conspiracyVertexEquiv : ZMod 7 ⊕ ZMod 7 ≃ Fin 14 :=
  (Equiv.sumCongr (ZMod.finEquiv 7).symm.toEquiv (ZMod.finEquiv 7).symm.toEquiv).trans
    finSumFinEquiv

/-- The `5`-vertex hyperedge `{k - 1, k, k + 1, (k - 1, k), (k, k + 1)}` in `Fin 14`
corresponding to `k : ZMod 7`. -/
def conspiracyEdge (k : ZMod 7) : Finset (Fin 14) :=
  {conspiracyVertexEquiv (Sum.inl (k - 1)), conspiracyVertexEquiv (Sum.inl k),
    conspiracyVertexEquiv (Sum.inl (k + 1)), conspiracyVertexEquiv (Sum.inr (k - 1)),
    conspiracyVertexEquiv (Sum.inr k)}

/-- Definitional formula for `conspiracyEdge`. -/
theorem conspiracyEdge_def (k : ZMod 7) :
    conspiracyEdge k =
      {conspiracyVertexEquiv (Sum.inl (k - 1)), conspiracyVertexEquiv (Sum.inl k),
        conspiracyVertexEquiv (Sum.inl (k + 1)), conspiracyVertexEquiv (Sum.inr (k - 1)),
        conspiracyVertexEquiv (Sum.inr k)} := by
  rfl

private lemma conspiracyEdge_card_and_prod {M : Type*} [CommMonoid M]
    (k : ZMod 7) (f : Fin 14 → M) :
    #(conspiracyEdge k) = 5 ∧
      ∏ i ∈ conspiracyEdge k, f i =
        f (conspiracyVertexEquiv (Sum.inl (k - 1))) *
          (f (conspiracyVertexEquiv (Sum.inl k)) *
            (f (conspiracyVertexEquiv (Sum.inl (k + 1))) *
              (f (conspiracyVertexEquiv (Sum.inr (k - 1))) *
                f (conspiracyVertexEquiv (Sum.inr k))))) := by
  rw [conspiracyEdge_def]
  exact card_and_prod_five_of_zmod7 conspiracyVertexEquiv.symm k
    (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
    (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
    (Equiv.symm_apply_apply _ _) f

private lemma conspiracyEdge_injective : Function.Injective conspiracyEdge := by
  intro k₁ k₂ heq
  have hmem₁ : conspiracyVertexEquiv (Sum.inr (k₁ - 1)) ∈ conspiracyEdge k₂ := by
    rw [← heq, conspiracyEdge_def]; simp
  have hmem₂ : conspiracyVertexEquiv (Sum.inr k₁) ∈ conspiracyEdge k₂ := by
    rw [← heq, conspiracyEdge_def]; simp
  rw [conspiracyEdge_def] at hmem₁ hmem₂
  simp only [Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq,
    Sum.inr.injEq, reduceCtorEq, false_or] at hmem₁ hmem₂
  exact zmod7_pair_eq_of_mem hmem₁ hmem₂

/-- The `5`-uniform hypergraph pattern on `Fin 14` encoding a `C_7^-`-conspiracy, with vertex set
identifying `ZMod 7 ⊕ ZMod 7` and `6` hyperedges `conspiracyEdge k` for nonzero `k : ZMod 7`. -/
def conspiracyPattern : UniformHypergraph 5 (Fin 14) where
  edges := ((Finset.univ : Finset (ZMod 7)).filter (· ≠ 0)).image conspiracyEdge
  edge_card := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact (conspiracyEdge_card_and_prod (M := ℕ) k (fun _ ↦ 1)).1

/-- Membership characterization for `conspiracyPattern.edges`. -/
theorem mem_conspiracyPattern_edges_iff {e : Finset (Fin 14)} :
    e ∈ conspiracyPattern.edges ↔ ∃ k : ZMod 7, k ≠ 0 ∧ conspiracyEdge k = e := by
  simp [conspiracyPattern]

/-- `conspiracyPattern` has exactly `6` hyperedges. -/
theorem card_conspiracyPattern_edges : #conspiracyPattern.edges = 6 := by
  have heq : conspiracyPattern.edges =
      ((Finset.univ : Finset (ZMod 7)).filter (· ≠ 0)).image conspiracyEdge := by
    ext e; simp [mem_conspiracyPattern_edges_iff]
  rw [heq, Finset.card_image_of_injective _ conspiracyEdge_injective, card_zmod7_ne_zero]

/-- `conspiracyPattern` has at least one hyperedge. -/
theorem conspiracyPattern_edges_nonempty : conspiracyPattern.edges.Nonempty :=
  Finset.card_pos.mp (by rw [card_conspiracyPattern_edges]; omega)

end Pattern

/-! ### Partite removal lemma for arbitrary uniformity and pattern -/

section PartiteRemoval

private lemma empty_deletion_of_count_zero.{u} {r s : ℕ} (F : UniformHypergraph r (Fin s))
    {ε : ℝ} (hε : 0 < ε) {W : Type u} [Fintype W] [DecidableEq W]
    (V : Fin s → Finset W) (H : UniformHypergraph r W)
    (hzero : transversalCopyCount F H V = 0) :
    ∃ E' : Finset (Finset W),
      E' ⊆ H.edges ∧
      (∀ ψ : Fin s → W,
        ¬ IsTransversalCopy F
          ⟨H.edges \ E', fun e he ↦ H.edge_card e (Finset.sdiff_subset he)⟩ V ψ) ∧
      ∀ e ∈ F.edges,
        (#(E'.filter fun f ↦ f ⊆ e.biUnion V) : ℝ) ≤ ε * ∏ i ∈ e, (#(V i) : ℝ) := by
  refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
  · intro ψ htc
    exact transversalCopyCount_eq_zero_iff.mp hzero ψ (htc.mono_right Finset.sdiff_subset)
  · intro e _
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hε.le (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

private lemma count_zero_of_all_isHom.{u} {r s : ℕ} {F : UniformHypergraph r (Fin s)}
    {W : Type u} [Fintype W] [DecidableEq W]
    {V : Fin s → Finset W} {H : UniformHypergraph r W}
    (hall : ∀ ψ : Fin s → W, (∀ i, ψ i ∈ V i) → F.IsHom H ψ)
    (hcount : (transversalCopyCount F H V : ℝ) ≤ (1 / 2) * ∏ i : Fin s, (#(V i) : ℝ)) :
    transversalCopyCount F H V = 0 := by
  have heq : Finset.univ.filter (IsTransversalCopy F H V) = Fintype.piFinset V := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTransversalCopy_iff,
      Fintype.mem_piFinset]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall ψ h⟩⟩
  have hcard : transversalCopyCount F H V = ∏ i : Fin s, #(V i) := by
    rw [transversalCopyCount_def, heq, Fintype.card_piFinset]
  have hcard_real : (transversalCopyCount F H V : ℝ) = ∏ i : Fin s, (#(V i) : ℝ) := by
    rw [hcard, Nat.cast_prod]
  have hnonneg : (0 : ℝ) ≤ (transversalCopyCount F H V : ℝ) := Nat.cast_nonneg _
  have hzero_real : (transversalCopyCount F H V : ℝ) = 0 := by linarith
  exact Nat.cast_eq_zero.mp hzero_real

/-- **Partite removal lemma**: for every `r`-uniform hypergraph `F` on `Fin s` and every `ε > 0`,
there exists `δ > 0` such that for any finite vertex type `W`, any pairwise disjoint vertex
classes `V : Fin s → Finset W`, and any `r`-uniform hypergraph `H` on `W` containing at most
`δ * ∏ i, #(V i)` transversal copies of `F`, there exists a set of hyperedges `E' ⊆ H.edges` such
that removing `E'` destroys all transversal copies of `F` while every `e ∈ F.edges` satisfies
`#(E'.filter fun f ↦ f ⊆ e.biUnion V) ≤ ε * ∏ i ∈ e, #(V i)`. -/
theorem partite_removal_lemma.{u} {r s : ℕ} (F : UniformHypergraph r (Fin s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (V : Fin s → Finset W),
        (Pairwise fun i j ↦ Disjoint (V i) (V j)) →
        ∀ (H : UniformHypergraph r W),
          (transversalCopyCount F H V : ℝ) ≤ δ * ∏ i : Fin s, (#(V i) : ℝ) →
          ∃ E' : Finset (Finset W),
            E' ⊆ H.edges ∧
            (∀ ψ : Fin s → W,
              ¬ IsTransversalCopy F
                ⟨H.edges \ E', fun e he ↦ H.edge_card e (Finset.sdiff_subset he)⟩ V ψ) ∧
            ∀ e ∈ F.edges,
              (#(E'.filter fun f ↦ f ⊆ e.biUnion V) : ℝ) ≤
                ε * ∏ i ∈ e, (#(V i) : ℝ) := by
  by_cases hF : F.edges.Nonempty
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨1 / 2, by norm_num, fun W _ _ V _ H hcount ↦ ?_⟩
      by_cases hempty : (∅ : Finset W) ∈ H.edges
      · refine empty_deletion_of_count_zero F hε V H (count_zero_of_all_isHom ?_ hcount)
        intro ψ _
        rw [isHom_iff]
        intro e he
        have he0 : e = ∅ := Finset.card_eq_zero.mp (F.edge_card e he)
        simpa [he0] using hempty
      · refine empty_deletion_of_count_zero F hε V H ?_
        rw [transversalCopyCount_eq_zero_iff]
        intro ψ htc
        rcases hF with ⟨e₀, he₀⟩
        have he₀_eq : e₀ = ∅ := Finset.card_eq_zero.mp (F.edge_card e₀ he₀)
        have hmem := (isTransversalCopy_iff.mp htc).2.image_mem he₀
        rw [he₀_eq, Finset.image_empty] at hmem
        exact hempty hmem
    · exact partite_removal_of_disjoint_parts.{u} hr F hF hε
  · have hFeq : F.edges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    refine ⟨1 / 2, by norm_num, fun W _ _ V _ H hcount ↦ ?_⟩
    refine empty_deletion_of_count_zero F hε V H (count_zero_of_all_isHom ?_ hcount)
    intro ψ _
    rw [isHom_iff]
    intro e he
    simp [hFeq] at he

end PartiteRemoval

/-! ### Partite hypergraph construction and `C_7^-`-conspiracy removal lemma -/

section Removal

private abbrev AuxVertex (t ℓ : ℕ) := (Fin t × ZMod 7) ⊕ (Fin ℓ × ZMod 7)

private def vertexClass {t ℓ : ℕ} : AuxVertex t ℓ → Fin 14 :=
  Sum.elim (fun p ↦ conspiracyVertexEquiv (Sum.inl p.2))
    (fun p ↦ conspiracyVertexEquiv (Sum.inr p.2))

private def auxPart (t ℓ : ℕ) (i : Fin 14) : Finset (AuxVertex t ℓ) :=
  Finset.univ.filter fun w ↦ vertexClass w = i

private lemma mem_auxPart_inl {t ℓ : ℕ} (k : ZMod 7) {w : AuxVertex t ℓ} :
    w ∈ auxPart t ℓ (conspiracyVertexEquiv (Sum.inl k)) ↔ ∃ u : Fin t, w = Sum.inl (u, k) := by
  dsimp [auxPart]
  rw [Finset.mem_filter]
  rcases w with ⟨u, j⟩ | ⟨α, j⟩
  · simp only [Finset.mem_univ, true_and, vertexClass, Sum.elim_inl,
      EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨u, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  · simp [vertexClass]

private lemma mem_auxPart_inr {t ℓ : ℕ} (k : ZMod 7) {w : AuxVertex t ℓ} :
    w ∈ auxPart t ℓ (conspiracyVertexEquiv (Sum.inr k)) ↔ ∃ α : Fin ℓ, w = Sum.inr (α, k) := by
  dsimp [auxPart]
  rw [Finset.mem_filter]
  rcases w with ⟨u, j⟩ | ⟨α, j⟩
  · simp [vertexClass]
  · simp only [Finset.mem_univ, true_and, vertexClass, Sum.elim_inr,
      EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨α, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

private lemma auxPart_pairwise_disjoint (t ℓ : ℕ) :
    Pairwise fun i j : Fin 14 ↦ Disjoint (auxPart t ℓ i) (auxPart t ℓ j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro w hwi hwj
  exact hij (((Finset.mem_filter.mp hwi).2).symm.trans (Finset.mem_filter.mp hwj).2)

private lemma card_auxPart_inl (t ℓ : ℕ) (k : ZMod 7) :
    #(auxPart t ℓ (conspiracyVertexEquiv (Sum.inl k))) = t := by
  have heq : auxPart t ℓ (conspiracyVertexEquiv (Sum.inl k)) =
      (Finset.univ : Finset (Fin t)).image (fun u ↦ Sum.inl (u, k)) := by
    ext w
    rw [mem_auxPart_inl, Finset.mem_image]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_univ _, hu.symm⟩, fun ⟨u, _, hu⟩ ↦ ⟨u, hu.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).1)]
  simp

private lemma card_auxPart_inr (t ℓ : ℕ) (k : ZMod 7) :
    #(auxPart t ℓ (conspiracyVertexEquiv (Sum.inr k))) = ℓ := by
  have heq : auxPart t ℓ (conspiracyVertexEquiv (Sum.inr k)) =
      (Finset.univ : Finset (Fin ℓ)).image (fun α ↦ Sum.inr (α, k)) := by
    ext w
    rw [mem_auxPart_inr, Finset.mem_image]
    exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, Finset.mem_univ _, hα.symm⟩, fun ⟨α, _, hα⟩ ↦ ⟨α, hα.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).1)]
  simp

private lemma prod_auxPart_all (t ℓ : ℕ) :
    (∏ i : Fin 14, (#(auxPart t ℓ i) : ℝ)) = (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 := by
  rw [← Fintype.prod_equiv conspiracyVertexEquiv
    (fun x ↦ (#(auxPart t ℓ (conspiracyVertexEquiv x)) : ℝ)) _ (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  simp [card_auxPart_inl, card_auxPart_inr, mul_comm]

private lemma prod_auxPart_conspiracyEdge (t ℓ : ℕ) (k : ZMod 7) :
    (∏ i ∈ conspiracyEdge k, (#(auxPart t ℓ i) : ℝ)) = (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 := by
  rw [(conspiracyEdge_card_and_prod k (fun i ↦ (#(auxPart t ℓ i) : ℝ))).2,
    card_auxPart_inl, card_auxPart_inl, card_auxPart_inl, card_auxPart_inr, card_auxPart_inr]
  ring

private def quintupleEdge {t ℓ : ℕ} (k : ZMod 7) (q : Quintuple t ℓ) : Finset (AuxVertex t ℓ) :=
  {Sum.inl (q.1, k - 1), Sum.inl (q.2.1, k), Sum.inl (q.2.2.1, k + 1),
    Sum.inr (q.2.2.2.1, k - 1), Sum.inr (q.2.2.2.2, k)}

private lemma card_quintupleEdge {t ℓ : ℕ} (k : ZMod 7) (q : Quintuple t ℓ) :
    #(quintupleEdge k q) = 5 :=
  (card_and_prod_five_of_zmod7 (M := ℕ)
    (Sum.elim (fun p : Fin t × ZMod 7 ↦ Sum.inl p.2) (fun p : Fin ℓ × ZMod 7 ↦ Sum.inr p.2))
    k rfl rfl rfl rfl rfl (fun _ ↦ 1)).1

private lemma quintupleEdge_inj {t ℓ : ℕ} {k₁ k₂ : ZMod 7} {q₁ q₂ : Quintuple t ℓ}
    (heq : quintupleEdge k₁ q₁ = quintupleEdge k₂ q₂) : k₁ = k₂ ∧ q₁ = q₂ := by
  have hmem_r1 : (Sum.inr (q₁.2.2.2.1, k₁ - 1) : AuxVertex t ℓ) ∈ quintupleEdge k₂ q₂ := by
    rw [← heq]; simp [quintupleEdge]
  have hmem_r2 : (Sum.inr (q₁.2.2.2.2, k₁) : AuxVertex t ℓ) ∈ quintupleEdge k₂ q₂ := by
    rw [← heq]; simp [quintupleEdge]
  simp only [quintupleEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
    Prod.ext_iff, reduceCtorEq, false_or] at hmem_r1 hmem_r2
  have hk : k₁ = k₂ :=
    zmod7_pair_eq_of_mem (hmem_r1.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2))
      (hmem_r2.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2))
  subst hk
  have hmem : ∀ w ∈ quintupleEdge k₁ q₁, w ∈ quintupleEdge k₁ q₂ := fun w hw ↦ heq ▸ hw
  have h1 := hmem (Sum.inl (q₁.1, k₁ - 1)) (by simp [quintupleEdge])
  have h2 := hmem (Sum.inl (q₁.2.1, k₁)) (by simp [quintupleEdge])
  have h3 := hmem (Sum.inl (q₁.2.2.1, k₁ + 1)) (by simp [quintupleEdge])
  have h4 := hmem (Sum.inr (q₁.2.2.2.1, k₁ - 1)) (by simp [quintupleEdge])
  have h5 := hmem (Sum.inr (q₁.2.2.2.2, k₁)) (by simp [quintupleEdge])
  simp only [quintupleEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    Sum.inr.injEq, Prod.ext_iff, reduceCtorEq, or_false, false_or,
    zmod7_sub_one_ne_self k₁, (zmod7_sub_one_ne_self k₁).symm,
    zmod7_self_ne_add_one k₁, (zmod7_self_ne_add_one k₁).symm,
    zmod7_sub_one_ne_add_one k₁, (zmod7_sub_one_ne_add_one k₁).symm,
    and_true, and_false] at h1 h2 h3 h4 h5
  exact ⟨rfl, Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))⟩

private lemma quintupleEdge_subset_biUnion {t ℓ : ℕ} (k : ZMod 7) (q : Quintuple t ℓ) :
    quintupleEdge k q ⊆ (conspiracyEdge k).biUnion (auxPart t ℓ) := by
  intro w hw
  simp only [quintupleEdge, Finset.mem_insert, Finset.mem_singleton] at hw
  simp only [Finset.mem_biUnion, conspiracyEdge_def, Finset.mem_insert, Finset.mem_singleton]
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Or.inl rfl, (mem_auxPart_inl (k - 1)).mpr ⟨q.1, rfl⟩⟩
  · exact ⟨_, Or.inr (Or.inl rfl), (mem_auxPart_inl k).mpr ⟨q.2.1, rfl⟩⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), (mem_auxPart_inl (k + 1)).mpr ⟨q.2.2.1, rfl⟩⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
      (mem_auxPart_inr (k - 1)).mpr ⟨q.2.2.2.1, rfl⟩⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))),
      (mem_auxPart_inr k).mpr ⟨q.2.2.2.2, rfl⟩⟩

private def auxHypergraph {t ℓ : ℕ} (Q : Finset (Quintuple t ℓ)) :
    UniformHypergraph 5 (AuxVertex t ℓ) where
  edges := (((Finset.univ : Finset (ZMod 7)).filter (· ≠ 0)) ×ˢ Q).image
    fun p ↦ quintupleEdge p.1 p.2
  edge_card := fun _ he ↦ by
    rcases Finset.mem_image.mp he with ⟨⟨k, q⟩, _, rfl⟩
    exact card_quintupleEdge k q

private lemma mem_auxHypergraph_edges_iff {t ℓ : ℕ} {Q : Finset (Quintuple t ℓ)}
    {e : Finset (AuxVertex t ℓ)} :
    e ∈ (auxHypergraph Q).edges ↔
      ∃ k : ZMod 7, k ≠ 0 ∧ ∃ q ∈ Q, quintupleEdge k q = e := by
  simp only [auxHypergraph, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨k, q⟩, ⟨hk, hq⟩, he⟩ ↦ ⟨k, hk, q, hq, he⟩,
    fun ⟨k, hk, q, hq, he⟩ ↦ ⟨⟨k, q⟩, ⟨hk, hq⟩, he⟩⟩

private def conspiracyToMap {t ℓ : ℕ} (c : Conspiracy t ℓ) : Fin 14 → AuxVertex t ℓ :=
  fun i ↦ match conspiracyVertexEquiv.symm i with
    | Sum.inl k => Sum.inl (c.1 k, k)
    | Sum.inr k => Sum.inr (c.2 k, k)

private lemma conspiracyToMap_mem_auxPart {t ℓ : ℕ} (c : Conspiracy t ℓ) (i : Fin 14) :
    conspiracyToMap c i ∈ auxPart t ℓ i := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  dsimp [conspiracyToMap]
  rcases hx : conspiracyVertexEquiv.symm i with k | k <;>
    simp [vertexClass, ← hx, Equiv.apply_symm_apply]

private lemma image_conspiracyEdge_conspiracyToMap {t ℓ : ℕ} (c : Conspiracy t ℓ) (k : ZMod 7) :
    (conspiracyEdge k).image (conspiracyToMap c) =
      quintupleEdge k (c.1 (k - 1), c.1 k, c.1 (k + 1), c.2 (k - 1), c.2 k) := by
  rw [conspiracyEdge_def, Finset.image_insert, Finset.image_insert, Finset.image_insert,
    Finset.image_insert, Finset.image_singleton]
  simp [conspiracyToMap, quintupleEdge]

private lemma conspiracyToMap_injective {t ℓ : ℕ} :
    Function.Injective (conspiracyToMap (t := t) (ℓ := ℓ)) := by
  intro c₁ c₂ heq
  apply Prod.ext <;> funext k
  · have h := congrFun heq (conspiracyVertexEquiv (Sum.inl k))
    simp only [conspiracyToMap, Equiv.symm_apply_apply, Sum.inl.injEq, Prod.ext_iff] at h
    exact h.1
  · have h := congrFun heq (conspiracyVertexEquiv (Sum.inr k))
    simp only [conspiracyToMap, Equiv.symm_apply_apply, Sum.inr.injEq, Prod.ext_iff] at h
    exact h.1

private lemma card_conspiracies_eq_transversalCopyCount {t ℓ : ℕ}
    (Q : Finset (Quintuple t ℓ)) :
    #(conspiracies Q) =
      transversalCopyCount conspiracyPattern (auxHypergraph Q) (auxPart t ℓ) := by
  rw [conspiracies_def, transversalCopyCount_def]
  refine Finset.card_bij (fun c _ ↦ conspiracyToMap c) ?_ (fun _ _ _ _ h ↦
    conspiracyToMap_injective h) ?_
  · intro c hc
    have hc' : IsConspiracy Q c := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [isTransversalCopy_iff, isHom_iff]
    refine ⟨conspiracyToMap_mem_auxPart c, fun e he ↦ ?_⟩
    rcases mem_conspiracyPattern_edges_iff.mp he with ⟨k, hk, rfl⟩
    rw [image_conspiracyEdge_conspiracyToMap]
    exact mem_auxHypergraph_edges_iff.mpr ⟨k, hk, _, hc'.mem_of_ne_zero hk, rfl⟩
  · intro ψ hψ
    rcases isTransversalCopy_iff.mp (Finset.mem_filter.mp hψ).2 with ⟨hmemV, hhom⟩
    have hv : ∀ k : ZMod 7, ∃ u : Fin t,
        ψ (conspiracyVertexEquiv (Sum.inl k)) = Sum.inl (u, k) := fun k ↦
      (mem_auxPart_inl k).mp (hmemV (conspiracyVertexEquiv (Sum.inl k)))
    have hp : ∀ k : ZMod 7, ∃ α : Fin ℓ,
        ψ (conspiracyVertexEquiv (Sum.inr k)) = Sum.inr (α, k) := fun k ↦
      (mem_auxPart_inr k).mp (hmemV (conspiracyVertexEquiv (Sum.inr k)))
    classical
    choose f₁ hf₁ using hv
    choose f₂ hf₂ using hp
    let c : Conspiracy t ℓ := (f₁, f₂)
    have hψ_eq : conspiracyToMap c = ψ := by
      funext i
      rcases hx : conspiracyVertexEquiv.symm i with k | k
      · have hi : i = conspiracyVertexEquiv (Sum.inl k) := by rw [← hx, Equiv.apply_symm_apply]
        rw [hi]; simp [conspiracyToMap, c, hf₁ k]
      · have hi : i = conspiracyVertexEquiv (Sum.inr k) := by rw [← hx, Equiv.apply_symm_apply]
        rw [hi]; simp [conspiracyToMap, c, hf₂ k]
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hψ_eq⟩
    rw [isConspiracy_iff]
    intro k hk
    have himg : (conspiracyEdge k).image (conspiracyToMap c) ∈ (auxHypergraph Q).edges := by
      rw [hψ_eq]
      exact hhom.image_mem (mem_conspiracyPattern_edges_iff.mpr ⟨k, hk, rfl⟩)
    rw [image_conspiracyEdge_conspiracyToMap] at himg
    rcases mem_auxHypergraph_edges_iff.mp himg with ⟨k', _, q, hq, heq⟩
    rwa [← (quintupleEdge_inj heq).2]

/-- **Conspiracy removal lemma (`C_7^-`-conspiracy removal)**: for every `ρ > 0` there exists
`cDR > 0` such that for all `t, ℓ : ℕ`, every `(t, ℓ)`-quintuple system `Q` with at most
`cDR * ℓ ^ 7 * t ^ 7` `C_7^-`-conspiracies admits a subset `Q' ⊆ Q` of size at most
`ρ * ℓ ^ 2 * t ^ 3` such that `Q \ Q'` contains no `C_7^-`-conspiracies. -/
theorem c7Minus_conspiracy_removal {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ cDR : ℝ, 0 < cDR ∧
      ∀ (t ℓ : ℕ) (Q : Finset (Quintuple t ℓ)),
        IsQuintupleSystem Q →
        (#(conspiracies Q) : ℝ) ≤ cDR * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 →
        ∃ Q' : Finset (Quintuple t ℓ),
          Q' ⊆ Q ∧
          (#Q' : ℝ) ≤ ρ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 ∧
          conspiracies (Q \ Q') = ∅ := by
  have hε : 0 < ρ / 6 := by positivity
  obtain ⟨δ, hδ, hrem⟩ := partite_removal_lemma conspiracyPattern hε
  refine ⟨δ, hδ, fun t ℓ Q _hQ hcount ↦ ?_⟩
  have hcount_tc : (transversalCopyCount conspiracyPattern (auxHypergraph Q) (auxPart t ℓ) : ℝ) ≤
      δ * ∏ i : Fin 14, (#(auxPart t ℓ i) : ℝ) := by
    rw [← card_conspiracies_eq_transversalCopyCount, prod_auxPart_all]
    linarith [show δ * ((ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7) = δ * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 by ring]
  obtain ⟨E', _hE'_sub, hE'_free, hE'_card⟩ :=
    hrem (AuxVertex t ℓ) (auxPart t ℓ) (auxPart_pairwise_disjoint t ℓ) (auxHypergraph Q) hcount_tc
  let nz : Finset (ZMod 7) := (Finset.univ : Finset (ZMod 7)).filter (· ≠ 0)
  let Qk : ZMod 7 → Finset (Quintuple t ℓ) := fun k ↦ Q.filter fun q ↦ quintupleEdge k q ∈ E'
  let Q' : Finset (Quintuple t ℓ) := nz.biUnion Qk
  refine ⟨Q', Finset.biUnion_subset.mpr fun k _ ↦ Finset.filter_subset _ _, ?_, ?_⟩
  · have hQk_card : ∀ k ∈ nz, (#(Qk k) : ℝ) ≤ (ρ / 6) * ((ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3) := by
      intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
      have hcard_le : #(Qk k) ≤ #(E'.filter fun f ↦ f ⊆ (conspiracyEdge k).biUnion (auxPart t ℓ)) :=
        Finset.card_le_card_of_injOn (quintupleEdge k)
          (fun q hq ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hq).2, quintupleEdge_subset_biUnion k q⟩)
          (fun q₁ _ q₂ _ heq ↦ (quintupleEdge_inj heq).2)
      have hle := hE'_card (conspiracyEdge k) (mem_conspiracyPattern_edges_iff.mpr ⟨k, hk0, rfl⟩)
      rw [prod_auxPart_conspiracyEdge] at hle
      exact (Nat.cast_le.mpr hcard_le :
        (#(Qk k) : ℝ) ≤
          (#(E'.filter fun f ↦ f ⊆ (conspiracyEdge k).biUnion (auxPart t ℓ)) : ℝ)).trans hle
    have hQ'_nat : #Q' ≤ ∑ k ∈ nz, #(Qk k) := Finset.card_biUnion_le
    calc (#Q' : ℝ)
        ≤ ((∑ k ∈ nz, #(Qk k) : ℕ) : ℝ) := Nat.cast_le.mpr hQ'_nat
      _ = ∑ k ∈ nz, (#(Qk k) : ℝ) := Nat.cast_sum nz _
      _ ≤ ∑ _k ∈ nz, ((ρ / 6) * ((ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3)) := Finset.sum_le_sum hQk_card
      _ = (#nz : ℝ) * ((ρ / 6) * ((ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 6 * ((ρ / 6) * ((ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3)) := by
          have hnz : (#nz : ℝ) = 6 := by exact_mod_cast card_zmod7_ne_zero
          rw [hnz]
      _ = ρ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 := by ring
  · rw [conspiracies_eq_empty_iff]
    intro c hc
    apply hE'_free (conspiracyToMap c)
    rw [isTransversalCopy_iff, isHom_iff]
    refine ⟨conspiracyToMap_mem_auxPart c, fun e he ↦ ?_⟩
    rcases mem_conspiracyPattern_edges_iff.mp he with ⟨k, hk, rfl⟩
    let q : Quintuple t ℓ := (c.1 (k - 1), c.1 k, c.1 (k + 1), c.2 (k - 1), c.2 k)
    have hq_sdiff : q ∈ Q \ Q' := hc.mem_of_ne_zero hk
    have hq_mem : q ∈ Q := (Finset.mem_sdiff.mp hq_sdiff).1
    have hq_not : q ∉ Q' := (Finset.mem_sdiff.mp hq_sdiff).2
    rw [image_conspiracyEdge_conspiracyToMap]
    refine Finset.mem_sdiff.mpr ⟨mem_auxHypergraph_edges_iff.mpr ⟨k, hk, q, hq_mem, rfl⟩, ?_⟩
    intro hmemE'
    apply hq_not
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hq_mem, hmemE'⟩

end Removal

end Papers.arxiv_2608_24740
