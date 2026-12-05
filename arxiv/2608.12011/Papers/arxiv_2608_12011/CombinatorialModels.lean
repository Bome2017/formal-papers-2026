module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vencislav Popov, "$m$-Bell and $m$-Stirling
   numbers: Iterated binomial transforms, hyper-Bessel functions, and moments of the
   Conway--Maxwell--Poisson distribution", arXiv:2608.12011, https://arxiv.org/abs/2608.12011.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2608_12011.MBell
public import Papers.arxiv_2608_12011.MStirling

/-!
# Combinatorial Models for $m$-Stirling and $m$-Bell Numbers

This module formalizes the urn, constrained-partition, and generating-tree combinatorial models for
$m$-Stirling numbers of the second kind and $m$-Bell numbers from Vencislav Popov's preprint
(`arXiv:2608.12011v1`), under standard Lean axioms.

## Main definitions

* `ValidUrnPlacement m n k`, `UrnPlacementEquiv m n k`, and `UrnArrangement m n k`: labeled
  sequential placements of `n` marbles into `k` non-empty compartments distributed across
  $m$-compartment urns modulo urn and within-urn compartment permutations.
* `IsConstrainedFinpartition m n k` and `ConstrainedFinpartition m n k`: canonical first-use
  constrained finite partitions of `Finset.univ : Finset (Fin n)` into `k` blocks.
* `GenTree m k n`, `GenTree.leaves`, and `canonicalGenTree`: the succession-rule generating tree
  at depth `n` from root label `k`.

## Main results

* `urnArrangementEquivConstrainedFinpartition`: explicit equivalence between urn arrangements and
  canonical constrained partitions for `1 ≤ m`.
* `card_constrainedFinpartition_eq_mStirlingSecond` and `card_urnArrangement_eq_mStirlingSecond`:
  enumeration of constrained partitions and urn arrangements by `mStirlingSecond m n k`, with
  row-sum and residue-class corollaries for `mBell m n` and `mBellPrim m r n`.
* `urnArrangement_two_table_le_five`: concrete enumeration checks for two-compartment urn
  arrangements with `n ≤ 5`.
* `card_leaves_genTree_eq_mStirlingSecond_count` and `card_leaves_genTree_eq_mBell`: generating
  tree enumeration for general `m`, plus concrete verification of levels `0..5` for `m = 2`.

## Source correspondence

* Section 5 (`thm-urn-model`, `tab-bs-enumeration`, `fig:generating-tree`): the two-compartment
  urn model, constrained-partition enumeration table (`n ≤ 5`), and generating tree.
* Section 7.4 (`thm-general-urn`, `def-succession-general`) and Appendix C: general-$m$ urn model
  and succession-rule specialization at `m = 2`.
-/

public section

namespace Papers.arxiv_2608_12011

open Finset Nat

/-! ### Section 1: The $m$-compartment urn model and canonical partitions -/

/-- A raw labeled sequential placement of `n` marbles (`0, ..., n - 1`) into `k` non-empty
compartments across `n` urns with `m` compartments each, obeying the sequential urn-filling and
compartment-reuse rules. -/
@[ext]
structure ValidUrnPlacement (m n k : ℕ) where
  /-- Assignment of each marble `i : Fin n` to an urn-compartment pair `(u, c)`. -/
  place : Fin n → Fin n × Fin m
  /-- A marble may enter an already-used compartment only if all `m` compartments of that urn are
  already non-empty. -/
  comp_rule : ∀ i : Fin n, (∃ j < i, place j = place i) →
    ∀ c' : Fin m, ∃ j < i, place j = ((place i).1, c')
  /-- A new urn may be opened only when every previously used urn already has all `m` compartments
  non-empty. -/
  urn_rule : ∀ i : Fin n, (∀ j < i, (place j).1 ≠ (place i).1) →
    ∀ u' : Fin n, (∃ j < i, (place j).1 = u') →
      ∀ c' : Fin m, ∃ j < i, place j = (u', c')
  /-- Exactly `k` compartments contain at least one marble. -/
  card_comp : (Finset.univ.image place).card = k

instance instDecidableEqValidUrnPlacement (m n k : ℕ) :
    DecidableEq (ValidUrnPlacement m n k) :=
  fun a b ↦ decidable_of_iff (a.place = b.place)
    ⟨fun h ↦ ValidUrnPlacement.ext h, congrArg ValidUrnPlacement.place⟩

instance instFintypeValidUrnPlacement (m n k : ℕ) :
    Fintype (ValidUrnPlacement m n k) :=
  Fintype.ofEquiv
    { p : Fin n → Fin n × Fin m //
      (∀ i : Fin n, (∃ j < i, p j = p i) →
        ∀ c' : Fin m, ∃ j < i, p j = ((p i).1, c')) ∧
      (∀ i : Fin n, (∀ j < i, (p j).1 ≠ (p i).1) →
        ∀ u' : Fin n, (∃ j < i, (p j).1 = u') →
          ∀ c' : Fin m, ∃ j < i, p j = (u', c')) ∧
      (Finset.univ.image p).card = k }
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun p ↦ ⟨p.place, p.comp_rule, p.urn_rule, p.card_comp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Equivalence of raw labeled urn placements under permuting urns and permuting compartments
within each urn. -/
@[expose] def UrnPlacementEquiv (m n k : ℕ) (p₁ p₂ : ValidUrnPlacement m n k) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin m)),
    ∀ i : Fin n, p₂.place i = (σ (p₁.place i).1, τ (p₁.place i).1 (p₁.place i).2)

/-- Unfolding lemma for `UrnPlacementEquiv`. -/
theorem urnPlacementEquiv_def (m n k : ℕ) (p₁ p₂ : ValidUrnPlacement m n k) :
    UrnPlacementEquiv m n k p₁ p₂ ↔
      ∃ (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin m)),
        ∀ i : Fin n, p₂.place i = (σ (p₁.place i).1, τ (p₁.place i).1 (p₁.place i).2) :=
  Iff.rfl

/-- Setoid on `ValidUrnPlacement m n k` induced by urn and within-urn compartment symmetries. -/
@[expose] def urnPlacementSetoid (m n k : ℕ) : Setoid (ValidUrnPlacement m n k) where
  r := UrnPlacementEquiv m n k
  iseqv :=
    ⟨fun _ ↦ ⟨1, fun _ ↦ 1, fun _ ↦ rfl⟩,
     by
       rintro p₁ p₂ ⟨σ, τ, hσ⟩; refine ⟨σ⁻¹, fun u ↦ (τ (σ⁻¹ u))⁻¹, fun i ↦ ?_⟩
       rw [hσ i]; ext <;> simp,
     by
       rintro p₁ p₂ p₃ ⟨σ₁, τ₁, h₁⟩ ⟨σ₂, τ₂, h₂⟩
       refine ⟨σ₂ * σ₁, fun u ↦ τ₂ (σ₁ u) * τ₁ u, fun i ↦ ?_⟩
       rw [h₂ i, h₁ i]; rfl⟩

/-- Unfolding lemma for `urnPlacementSetoid`. -/
theorem urnPlacementSetoid_def (m n k : ℕ) (p₁ p₂ : ValidUrnPlacement m n k) :
    (urnPlacementSetoid m n k).r p₁ p₂ ↔ UrnPlacementEquiv m n k p₁ p₂ :=
  Iff.rfl

/-- Equivalence classes of valid $m$-compartment urn placements modulo urn and within-urn
compartment permutations. -/
@[expose] def UrnArrangement (m n k : ℕ) : Type :=
  Quotient (urnPlacementSetoid m n k)

/-- Unfolding lemma for `UrnArrangement`. -/
theorem urnArrangement_def (m n k : ℕ) :
    UrnArrangement m n k = Quotient (urnPlacementSetoid m n k) :=
  rfl

noncomputable instance instFintypeUrnArrangement (m n k : ℕ) :
    Fintype (UrnArrangement m n k) :=
  let _ : Finite (UrnArrangement m n k) :=
    Finite.of_surjective (Quotient.mk (urnPlacementSetoid m n k)) Quotient.mk_surjective
  Fintype.ofFinite _

/-- The 0-based index of a block `B` among the parts of `P` ordered by minimal element. -/
@[expose] def blockIndex {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (B : Finset (Fin n)) : ℕ :=
  (P.parts.filter fun C ↦ C.min < B.min).card

/-- Unfolding lemma for `blockIndex`. -/
theorem blockIndex_def {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (B : Finset (Fin n)) :
    blockIndex P B = (P.parts.filter fun C ↦ C.min < B.min).card :=
  rfl

/-- Canonical first-use constraint on a finite partition `P` of `Finset.univ : Finset (Fin n)`
with `k` parts: every non-minimal element `i` of a block `B` lies in a block whose sorted index is
strictly below `m * (#{C ∈ P.parts | C.min < i} / m)`. -/
@[expose] def IsConstrainedFinpartition (m n k : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  P.parts.card = k ∧
    ∀ i : Fin n, (P.part i).min < (i : WithTop (Fin n)) →
      blockIndex P (P.part i) <
        m * ((P.parts.filter fun C ↦ C.min < (i : WithTop (Fin n))).card / m)

/-- Unfolding lemma for `IsConstrainedFinpartition`. -/
theorem isConstrainedFinpartition_def (m n k : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsConstrainedFinpartition m n k P ↔
      P.parts.card = k ∧
        ∀ i : Fin n, (P.part i).min < (i : WithTop (Fin n)) →
          blockIndex P (P.part i) <
            m * ((P.parts.filter fun C ↦ C.min < (i : WithTop (Fin n))).card / m) :=
  Iff.rfl

/-- Subtype of `Finpartition (Finset.univ : Finset (Fin n))` satisfying `IsConstrainedFinpartition`.
-/
@[expose] def ConstrainedFinpartition (m n k : ℕ) : Type :=
  { P : Finpartition (Finset.univ : Finset (Fin n)) // IsConstrainedFinpartition m n k P }

/-- Unfolding lemma for `ConstrainedFinpartition`. -/
theorem constrainedFinpartition_def (m n k : ℕ) :
    ConstrainedFinpartition m n k =
      { P : Finpartition (Finset.univ : Finset (Fin n)) // IsConstrainedFinpartition m n k P } :=
  rfl

instance instDecidableEqConstrainedFinpartition (m n k : ℕ) :
    DecidableEq (ConstrainedFinpartition m n k) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩

noncomputable instance instFintypeConstrainedFinpartition (m n k : ℕ) :
    Fintype (ConstrainedFinpartition m n k) := by
  classical
  have hfin : Finite (ConstrainedFinpartition m n k) := by
    rw [constrainedFinpartition_def]; exact inferInstance
  exact Fintype.ofFinite _

private lemma part_mem_univ {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)

private lemma mem_part_univ {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : i ∈ P.part i := P.mem_part (Finset.mem_univ i)

private lemma min_part_le {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin n) : (P.part i).min ≤ (i : WithTop (Fin n)) :=
  Finset.min_le (mem_part_univ P i)

private lemma min_injOn_parts {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Set.InjOn Finset.min (P.parts : Set (Finset (Fin n))) := by
  intro B₁ hB₁ B₂ hB₂ hmin
  obtain ⟨x₁, hx₁⟩ := Finset.min_of_nonempty (P.nonempty_of_mem_parts hB₁)
  exact P.eq_of_mem_parts hB₁ hB₂ (Finset.mem_of_min hx₁) (Finset.mem_of_min (hmin.symm.trans hx₁))

private lemma min_lt_coe_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {C : Finset (Fin n)} (hC : C ∈ P.parts) (i : Fin n) :
    C.min < (i : WithTop (Fin n)) ↔ ∃ j < i, j ∈ C := by
  obtain ⟨x, hx⟩ := Finset.min_of_nonempty (P.nonempty_of_mem_parts hC)
  rw [hx, WithTop.coe_lt_coe]
  exact ⟨fun hxi ↦ ⟨x, hxi, Finset.mem_of_min hx⟩, fun ⟨j, hji, hjC⟩ ↦
    lt_of_le_of_lt (WithTop.coe_le_coe.mp (hx ▸ Finset.min_le hjC)) hji⟩

private lemma min_eq_coe_min' {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {C : Finset (Fin n)} (hC : C ∈ P.parts) :
    C.min = ↑(C.min' (P.nonempty_of_mem_parts hC)) :=
  (Finset.coe_min' (P.nonempty_of_mem_parts hC)).symm

private lemma finpartition_ext_part {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} (hpart : ∀ i, P.part i = Q.part i) :
    P = Q := by
  ext B; constructor <;> intro hB
  · obtain ⟨i, -, rfl⟩ := P.part_surjOn hB; rw [hpart i]; exact part_mem_univ Q i
  · obtain ⟨i, -, rfl⟩ := Q.part_surjOn hB; rw [← hpart i]; exact part_mem_univ P i

private lemma filter_strictMono_card_injOn {α β : Type*} [LinearOrder β]
    {S : Finset α} {f : α → β} (hf_tot : ∀ a ∈ S, ∀ b ∈ S, f a ≤ f b ∨ f b ≤ f a)
    (hf_inj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) :
    Set.InjOn (fun a ↦ (S.filter fun x ↦ f x < f a).card) (S : Set α) := by
  have hlt_absurd : ∀ {u v}, u ∈ S → f u < f v →
      (S.filter fun x ↦ f x < f u).card = (S.filter fun x ↦ f x < f v).card → False :=
    fun {u _} hu hlt heq ↦ absurd heq (Nat.ne_of_lt (Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun x hx ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hlt⟩).mpr
      ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩, fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩)))
  intro a ha b hb heq
  rcases hf_tot a ha b hb with hab | hba
  · rcases eq_or_lt_of_le hab with h | h
    · exact hf_inj a ha b hb h
    · exact False.elim (hlt_absurd (Finset.mem_coe.mp ha) h heq)
  · rcases eq_or_lt_of_le hba with h | h
    · exact (hf_inj b hb a ha h).symm
    · exact False.elim (hlt_absurd (Finset.mem_coe.mp hb) h heq.symm)

private lemma blockIndex_lt_card {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {B : Finset (Fin n)} (hB : B ∈ P.parts) : blockIndex P B < P.parts.card := by
  rw [blockIndex_def]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
    fun heq ↦ lt_irrefl B.min (Finset.mem_filter.mp (heq.symm ▸ hB :
      B ∈ P.parts.filter fun C ↦ C.min < B.min)).2⟩)

private lemma blockIndex_injOn {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Set.InjOn (blockIndex P) (P.parts : Set (Finset (Fin n))) :=
  filter_strictMono_card_injOn (fun _ _ _ _ ↦ le_total _ _) (min_injOn_parts P)

private lemma exists_part_of_blockIndex {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {b : ℕ} (hb : b < P.parts.card) : ∃ B ∈ P.parts, blockIndex P B = b := by
  have himg : P.parts.image (blockIndex P) = Finset.range P.parts.card :=
    Finset.eq_of_subset_of_card_le (fun _ hx ↦ by
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (blockIndex_lt_card P hB))
      (by rw [Finset.card_range, Finset.card_image_of_injOn (blockIndex_injOn P)])
  exact Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr hb)

private lemma blockIndex_lt_iff_min_lt {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {B₁ B₂ : Finset (Fin n)} (hB₁ : B₁ ∈ P.parts) (hB₂ : B₂ ∈ P.parts) :
    blockIndex P B₁ < blockIndex P B₂ ↔ B₁.min < B₂.min := by
  have hmono : ∀ {A C}, A ∈ P.parts → C ∈ P.parts → A.min < C.min →
      blockIndex P A < blockIndex P C := fun {A C} hA hC hlt ↦
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun D hD ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hD).1,
        lt_trans (Finset.mem_filter.mp hD).2 hlt⟩).mpr
      ⟨A, Finset.mem_filter.mpr ⟨hA, hlt⟩, fun h ↦ lt_irrefl A.min (Finset.mem_filter.mp h).2⟩)
  refine ⟨fun hb ↦ ?_, hmono hB₁ hB₂⟩
  rcases lt_trichotomy B₁.min B₂.min with h | heq | h
  · exact h
  · rw [min_injOn_parts P hB₁ hB₂ heq] at hb; exact absurd hb (lt_irrefl _)
  · exact absurd (lt_trans hb (hmono hB₂ hB₁ h)) (lt_irrefl _)

/-- Given any ordering `L` of `P.parts` strictly increasing in minimal element,
`IsConstrainedFinpartition` holds if and only if every non-minimal element `i` in block `L[b]`
satisfies `b < m * (#{C ∈ P.parts | C.min' < i} / m)`. -/
theorem isConstrainedFinpartition_iff_sorted (m n k : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    {L : List (Finset (Fin n))} (hL_mem : ∀ B, B ∈ L ↔ B ∈ P.parts)
    (hL_sorted : L.Pairwise (fun B₁ B₂ ↦ B₁.min < B₂.min)) :
    IsConstrainedFinpartition m n k P ↔
      P.parts.card = k ∧
        ∀ (b : Fin L.length) (i : Fin n), i ∈ L[b] →
          ∀ hL : L[b].Nonempty, L[b].min' hL < i →
            b.1 < m * ((P.parts.filter fun C ↦ ∃ hC : C.Nonempty, C.min' hC < i).card / m) := by
  classical
  have hL_lt : ∀ {a b : Fin L.length}, a < b → L[a].min < L[b].min := fun {a b} hab ↦
    List.pairwise_iff_getElem.mp hL_sorted a b a.2 b.2 hab
  have hL_inj : ∀ {a b : Fin L.length}, L[a] = L[b] → a = b := fun {a b} heq ↦ by
    rcases lt_trichotomy a b with h | h | h
    · exact absurd (congrArg Finset.min heq) (hL_lt h).ne
    · exact h
    · exact absurd (congrArg Finset.min heq).symm (hL_lt h).ne
  have hL_idx : ∀ (b : Fin L.length), blockIndex P L[b] = b.1 := fun b ↦ by
    have hsub : P.parts.filter (fun C ↦ C.min < L[b].min) =
        (Finset.univ.filter (fun a : Fin L.length ↦ a < b)).image (fun a ↦ L[a]) := by
      ext C; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hC, hlt⟩ ↦ ?_, fun ⟨a, hab, heq⟩ ↦
        ⟨(hL_mem _).mp (heq ▸ List.getElem_mem a.2), heq ▸ hL_lt hab⟩⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem C).mpr hC)
      refine ⟨⟨a, ha⟩, ?_, rfl⟩
      by_contra hge; rcases eq_or_lt_of_le (Fin.not_lt.mp hge) with rfl | hlt'
      · exact lt_irrefl _ hlt
      · exact lt_irrefl _ (lt_trans (hL_lt hlt') hlt)
    rw [blockIndex_def, hsub, Finset.card_image_of_injective _ (fun _ _ h ↦ hL_inj h)]
    exact (Finset.card_bij (fun a _ ↦ a.1)
      (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ⟨⟨x, lt_trans (Finset.mem_range.mp hx) b.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)).trans
      (Finset.card_range b.1)
  have hfilter_eq : ∀ i : Fin n,
      P.parts.filter (fun C ↦ C.min < (i : WithTop (Fin n))) =
        P.parts.filter (fun C ↦ ∃ hC : C.Nonempty, C.min' hC < i) := fun i ↦ by
    ext C; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hC, hlt⟩ ↦ ⟨hC, P.nonempty_of_mem_parts hC,
        by rwa [min_eq_coe_min' P hC, WithTop.coe_lt_coe] at hlt⟩,
      fun ⟨hC, _, hlt⟩ ↦ ⟨hC, by rwa [min_eq_coe_min' P hC, WithTop.coe_lt_coe]⟩⟩
  rw [isConstrainedFinpartition_def]
  refine and_congr_right' ⟨fun h b i hi _ hmin ↦ ?_, fun h i hi ↦ ?_⟩
  · have hLb : L[b] ∈ P.parts := (hL_mem _).mp (List.getElem_mem b.2)
    have hpart : P.part i = L[b] := P.part_eq_of_mem hLb hi
    have hi' := h i (by rw [hpart, min_eq_coe_min' P hLb, WithTop.coe_lt_coe]; exact hmin)
    change blockIndex P (P.part i) < _ at hi'
    rw [hpart, hL_idx b, hfilter_eq i] at hi'; exact hi'
  · obtain ⟨b, hb, hbeq⟩ := List.mem_iff_getElem.mp ((hL_mem _).mpr (part_mem_univ P i))
    let b' : Fin L.length := ⟨b, hb⟩
    have hi' : i ∈ L[b'] := hbeq.symm ▸ mem_part_univ P i
    have hne : L[b'].Nonempty := ⟨i, hi'⟩
    have hmin : L[b'].min' hne < i := by
      rw [← WithTop.coe_lt_coe, Finset.coe_min' hne]
      change L[b'].min < ↑i; rw [show L[b'] = P.part i from hbeq]; exact hi
    have hres := h b' i hi' hne hmin
    have hLb' : L[b'] = P.part i := hbeq
    rw [← hL_idx b', hLb', ← hfilter_eq i] at hres; exact hres

private lemma extendInjOn_perm {α : Type*} [Finite α] (S : Finset α) (g : α → α)
    (hg : Set.InjOn g S) : ∃ σ : Equiv.Perm α, ∀ x ∈ S, σ x = g x := by
  classical
  have := Fintype.ofFinite α
  have hcard : Fintype.card { x : α // x ∈ Sᶜ } = Fintype.card { y : α // y ∈ (S.image g)ᶜ } := by
    simp only [Fintype.card_coe, Finset.card_compl, Finset.card_image_of_injOn hg]
  let e := Fintype.equivOfCardEq hcard
  let f : α → α := fun x ↦ if hx : x ∈ S then g x else (e ⟨x, Finset.mem_compl.mpr hx⟩).1
  have hinj : Function.Injective f := fun x₁ x₂ h ↦ by
    by_cases hx₁ : x₁ ∈ S <;> by_cases hx₂ : x₂ ∈ S
    · simp only [f, dite_eq_left hx₁, dite_eq_left hx₂] at h; exact hg hx₁ hx₂ h
    · exfalso; simp only [f, dite_eq_left hx₁, dite_eq_right hx₂] at h
      exact Finset.mem_compl.mp (e ⟨x₂, Finset.mem_compl.mpr hx₂⟩).2
        (h ▸ Finset.mem_image_of_mem g hx₁)
    · exfalso; simp only [f, dite_eq_right hx₁, dite_eq_left hx₂] at h
      exact Finset.mem_compl.mp (e ⟨x₁, Finset.mem_compl.mpr hx₁⟩).2
        (h.symm ▸ Finset.mem_image_of_mem g hx₂)
    · simp only [f, dite_eq_right hx₁, dite_eq_right hx₂] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩),
    fun x hx ↦ by simp [f, hx]⟩

/-! ### Shared kernel-partition API and equivalence with urn arrangements -/

private noncomputable def kerPartition {n : ℕ} {β : Type*} (f : Fin n → β) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical exact Finpartition.ofSetoid (Setoid.ker f)

private lemma mem_part_kerPartition {n : ℕ} {β : Type*} (f : Fin n → β) (i j : Fin n) :
    j ∈ (kerPartition f).part i ↔ f i = f j := by
  classical
  dsimp only [kerPartition]
  simpa [Setoid.ker] using Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)

private lemma part_kerPartition_eq {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β)
    (i : Fin n) :
    (kerPartition f).part i = Finset.univ.filter (fun j : Fin n ↦ f j = f i) := by
  ext j; simp [mem_part_kerPartition, eq_comm]

private lemma kerPartition_parts_card {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) :
    (kerPartition f).parts.card = (Finset.univ.image f).card := by
  let P := kerPartition f
  have hparts : P.parts = (Finset.univ.image f).image
      (fun b ↦ Finset.univ.filter fun j : Fin n ↦ f j = b) := by
    ext B; constructor
    · intro hB; obtain ⟨a, -, rfl⟩ := P.part_surjOn hB
      exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem _ (Finset.mem_univ a),
        (part_kerPartition_eq f a).symm⟩
    · intro hB; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
      rw [← part_kerPartition_eq f a]; exact part_mem_univ P a
  rw [hparts, Finset.card_image_of_injOn]
  intro x₁ hx₁ _ _ heq
  obtain ⟨i₁, -, hi₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₁); subst hi₁
  have hmem : i₁ ∈ Finset.univ.filter (fun j : Fin n ↦ f j = f i₁) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  dsimp only at heq; rw [heq] at hmem; exact (Finset.mem_filter.mp hmem).2

private noncomputable def urnTime {m n k : ℕ} (p : ValidUrnPlacement m n k) (u : Fin n) :
    WithTop (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ (p.place j).1 = u).min

private noncomputable def compTime {m n k : ℕ} (p : ValidUrnPlacement m n k) (loc : Fin n × Fin m) :
    WithTop (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ p.place j = loc).min

private lemma compTime_lt_coe_iff {m n k : ℕ} (p : ValidUrnPlacement m n k)
    (loc : Fin n × Fin m) (t : Fin n) :
    compTime p loc < ↑t ↔ ∃ j < t, p.place j = loc := by
  classical
  let F := Finset.univ.filter fun j : Fin n ↦ p.place j = loc
  constructor
  · intro hlt
    have hne : F.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have ht : compTime p loc = ⊤ := by simp [compTime, F, h]
      rw [ht] at hlt; exact not_top_lt hlt
    have hlt' : F.min < ↑t := hlt
    rw [← Finset.coe_min' hne, WithTop.coe_lt_coe] at hlt'
    exact ⟨F.min' hne, hlt', (Finset.mem_filter.mp (Finset.min'_mem F hne)).2⟩
  · rintro ⟨j, hjt, hpj⟩
    exact lt_of_le_of_lt (Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩))
      (WithTop.coe_lt_coe.mpr hjt)

private lemma compTime_lt_top_iff {m n k : ℕ} (p : ValidUrnPlacement m n k)
    (loc : Fin n × Fin m) :
    compTime p loc < ⊤ ↔ ∃ j : Fin n, p.place j = loc := by
  classical
  let F := Finset.univ.filter fun j : Fin n ↦ p.place j = loc
  constructor
  · intro hlt
    have hne : F.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have ht : compTime p loc = ⊤ := by simp [compTime, F, h]
      rw [ht] at hlt; exact lt_irrefl _ hlt
    exact ⟨F.min' hne, (Finset.mem_filter.mp (Finset.min'_mem F hne)).2⟩
  · rintro ⟨j, hpj⟩
    exact lt_of_le_of_lt (Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩))
      (WithTop.coe_lt_top j)

private lemma compTime_part_eq {m n k : ℕ} (p : ValidUrnPlacement m n k) (i : Fin n) :
    ((kerPartition p.place).part i).min = compTime p (p.place i) := by
  rw [part_kerPartition_eq]; rfl

private lemma urnTime_lt_implies_all_comps {m n k : ℕ} (p : ValidUrnPlacement m n k)
    {u₁ u₂ : Fin n} (h₁₂ : urnTime p u₁ < urnTime p u₂) (hu₂ : ∃ j, (p.place j).1 = u₂) :
    ∀ c' : Fin m, compTime p (u₁, c') < urnTime p u₂ := by
  classical
  let S₂ := Finset.univ.filter fun j : Fin n ↦ (p.place j).1 = u₂
  obtain ⟨j₂, hj₂⟩ := hu₂
  have hne₂ : S₂.Nonempty := ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂⟩⟩
  let x₂ := S₂.min' hne₂
  have hx₂_min : urnTime p u₂ = ↑x₂ := (Finset.coe_min' hne₂).symm
  have hx₂_u : (p.place x₂).1 = u₂ := (Finset.mem_filter.mp (Finset.min'_mem _ hne₂)).2
  have hx₂_first : ∀ j < x₂, (p.place j).1 ≠ (p.place x₂).1 := fun j hjj heq ↦
    absurd (Finset.min'_le S₂ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hx₂_u⟩))
      (not_le_of_gt hjj)
  rw [hx₂_min] at h₁₂ ⊢
  obtain ⟨x₁, hx₁_lt, hx₁_u⟩ : ∃ x₁ < x₂, (p.place x₁).1 = u₁ := by
    by_contra hnone; push Not at hnone
    have hle : (x₂ : WithTop (Fin n)) ≤ urnTime p u₁ := Finset.le_min fun j hj ↦
      WithTop.coe_le_coe.mpr
        (by by_contra hlt; exact hnone j (not_le.mp hlt) (Finset.mem_filter.mp hj).2)
    exact lt_irrefl _ (lt_of_le_of_lt hle h₁₂)
  intro c'
  obtain ⟨j, hjlt, hpj⟩ := p.urn_rule x₂ hx₂_first u₁ ⟨x₁, hx₁_lt, hx₁_u⟩ c'
  exact (compTime_lt_coe_iff p (u₁, c') x₂).mpr ⟨j, hjlt, hpj⟩

private lemma urnTime_le_compTime {m n k : ℕ} (p : ValidUrnPlacement m n k) (loc : Fin n × Fin m) :
    urnTime p loc.1 ≤ compTime p loc := by
  classical
  exact Finset.le_min fun j hj ↦ Finset.min_le
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst (Finset.mem_filter.mp hj).2⟩)

private lemma compTime_lt_iff {m n k : ℕ} (p : ValidUrnPlacement m n k)
    {loc₁ loc₂ : Fin n × Fin m} (h₂ : loc₂ ∈ Finset.univ.image p.place) :
    compTime p loc₁ < compTime p loc₂ ↔
      urnTime p loc₁.1 < urnTime p loc₂.1 ∨
        (loc₁.1 = loc₂.1 ∧ compTime p loc₁ < compTime p loc₂) := by
  classical
  obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp h₂
  constructor
  · intro hlt
    by_cases hu : loc₁.1 = (p.place i₂).1
    · exact Or.inr ⟨hu, hlt⟩
    · refine Or.inl ?_; by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
      · let U₂ := Finset.univ.filter fun j : Fin n ↦ (p.place j).1 = (p.place i₂).1
        obtain ⟨x₂, hx₂⟩ := Finset.min_of_nonempty
          (⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ : U₂.Nonempty)
        have hx₂' : urnTime p (p.place i₂).1 = ↑x₂ := hx₂
        have h1 : (p.place x₂).1 = loc₁.1 :=
          (Finset.mem_filter.mp (Finset.mem_of_min (heq.symm.trans hx₂'))).2
        have h2 : (p.place x₂).1 = (p.place i₂).1 :=
          (Finset.mem_filter.mp (Finset.mem_of_min hx₂)).2
        exact hu (h1.symm.trans h2)
      · obtain ⟨j₁, hj₁⟩ := (compTime_lt_top_iff p loc₁).mp
          (lt_trans hlt ((compTime_lt_top_iff p (p.place i₂)).mpr ⟨i₂, rfl⟩))
        have h1 := urnTime_lt_implies_all_comps p hgt ⟨j₁, congrArg Prod.fst hj₁⟩ (p.place i₂).2
        have h1' : compTime p (p.place i₂) < urnTime p loc₁.1 := by simpa using h1
        exact lt_irrefl _ (lt_trans (lt_of_lt_of_le h1' (urnTime_le_compTime p loc₁)) hlt)
  · rintro (hlt | ⟨_, hlt⟩)
    · exact lt_of_lt_of_le (urnTime_lt_implies_all_comps p hlt ⟨i₂, rfl⟩ loc₁.2)
        (urnTime_le_compTime p (p.place i₂))
    · exact hlt

private lemma card_usedBefore_eq {m n k : ℕ} (p : ValidUrnPlacement m n k) (t : Fin n) :
    ((Finset.univ.filter (· < t)).image p.place).card =
      ((kerPartition p.place).parts.filter fun C ↦ C.min < (t : WithTop (Fin n))).card := by
  classical
  let P := kerPartition p.place
  let used := (Finset.univ.filter (· < t)).image p.place
  have hparts_eq : P.parts.filter (fun C ↦ C.min < (t : WithTop (Fin n))) =
      used.image (fun loc ↦ Finset.univ.filter fun j : Fin n ↦ p.place j = loc) := by
    ext C; simp only [Finset.mem_filter, Finset.mem_image, used, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hC, hlt⟩ ↦ ?_, fun ⟨loc, ⟨j, hjt, hpj⟩, hC⟩ ↦ ?_⟩
    · obtain ⟨j, hjt, hjC⟩ := (min_lt_coe_iff P hC t).mp hlt
      exact ⟨p.place j, ⟨j, hjt, rfl⟩,
        by rw [← P.part_eq_of_mem hC hjC, part_kerPartition_eq]⟩
    · rw [← hpj, ← part_kerPartition_eq p.place j] at hC; rw [← hC]
      exact ⟨part_mem_univ P j, (min_lt_coe_iff P (part_mem_univ P j) t).mpr
        ⟨j, hjt, mem_part_univ P j⟩⟩
  rw [hparts_eq]
  refine (Finset.card_image_of_injOn fun x₁ hx₁ _ _ heq ↦ ?_).symm
  obtain ⟨j₁, -, hj₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₁); subst hj₁
  have hm : j₁ ∈ Finset.univ.filter (fun j ↦ p.place j = p.place j₁) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [heq] at hm; exact (Finset.mem_filter.mp hm).2

private lemma placementToFinpartition_isConstrained {m n k : ℕ} (hm : 1 ≤ m)
    (p : ValidUrnPlacement m n k) :
    IsConstrainedFinpartition m n k (kerPartition p.place) := by
  classical
  refine ⟨(kerPartition_parts_card p.place).trans p.card_comp, fun i hi ↦ ?_⟩
  let P := kerPartition p.place; let B := P.part i
  have hB : B ∈ P.parts := part_mem_univ P i
  let x := B.min' (P.nonempty_of_mem_parts hB)
  have hminB : B.min = ↑x := min_eq_coe_min' P hB
  have hxi : x < i := by rwa [hminB, WithTop.coe_lt_coe] at hi
  have hpxi : p.place x = p.place i :=
    ((mem_part_kerPartition p.place i x).mp (Finset.min'_mem B _)).symm
  let usedBefore : Fin n → Finset (Fin n × Fin m) := fun t ↦
    (Finset.univ.filter (· < t)).image p.place
  let S_u : Finset (Fin n) := (Finset.univ.filter (· ≤ x)).image (fun j ↦ (p.place j).1)
  have hSu_full : S_u ×ˢ (Finset.univ : Finset (Fin m)) ⊆ usedBefore i := by
    rintro ⟨u', c'⟩ hmem
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hmem).1
    have hj₀le : j₀ ≤ x := (Finset.mem_filter.mp hj₀).2
    rcases eq_or_ne (p.place j₀).1 (p.place x).1 with hequ | hneu
    · obtain ⟨j, hj, hpj⟩ := p.comp_rule i ⟨x, hxi, hpxi⟩ c'
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
        by rw [hpj, ← congrArg Prod.fst hpxi, hequ]⟩
    · have hu_lt : urnTime p (p.place j₀).1 < urnTime p (p.place x).1 := by
        have hcomp : compTime p (p.place j₀) < compTime p (p.place x) := by
          refine lt_of_le_of_lt (Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)) ?_
          rw [← compTime_part_eq, P.part_eq_of_mem hB (Finset.min'_mem B _), hminB,
            WithTop.coe_lt_coe]
          exact lt_of_le_of_ne hj₀le fun h ↦ hneu (congrArg (fun z ↦ (p.place z).1) h)
        exact ((compTime_lt_iff p (Finset.mem_image_of_mem _ (Finset.mem_univ x))).mp
          hcomp).resolve_right (fun h ↦ hneu h.1)
      have hx_urn : urnTime p (p.place x).1 ≤ ↑x :=
        Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      obtain ⟨j, hjx, hpj⟩ := (compTime_lt_coe_iff p ((p.place j₀).1, c') x).mp
        (lt_of_lt_of_le (urnTime_lt_implies_all_comps p hu_lt ⟨x, rfl⟩ c') hx_urn)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hjx hxi⟩,
        hpj⟩
  have hSu_le : m * S_u.card ≤ (usedBefore i).card := by
    have := Finset.card_le_card hSu_full
    rwa [Finset.card_product, Finset.card_fin, mul_comm] at this
  have hmul_le : m * S_u.card ≤ m * ((usedBefore i).card / m) :=
    Nat.mul_le_mul_left m ((Nat.le_div_iff_mul_le hm).mpr (mul_comm m S_u.card ▸ hSu_le))
  have hBx_sub : insert (p.place x) (usedBefore x) ⊆ S_u ×ˢ (Finset.univ : Finset (Fin m)) := by
    intro loc hloc; rcases Finset.mem_insert.mp hloc with rfl | hloc'
    · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩, Finset.mem_univ _⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hloc'
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.le⟩, rfl⟩,
        Finset.mem_univ _⟩
  have hnot : p.place x ∉ usedBefore x := fun hmem ↦ by
    obtain ⟨j, hj, hpj⟩ := Finset.mem_image.mp hmem
    exact absurd (Finset.min'_le B j ((mem_part_kerPartition p.place i j).mpr
      (hpxi.symm.trans hpj.symm))) (not_le_of_gt (Finset.mem_filter.mp hj).2)
  have hcard_lt : (usedBefore x).card < m * S_u.card := by
    have h1 := Finset.card_le_card hBx_sub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_product, Finset.card_fin, mul_comm] at h1
    omega
  rw [blockIndex_def, show B.min = ↑x from hminB, ← card_usedBefore_eq p x,
    ← card_usedBefore_eq p i]
  exact lt_of_lt_of_le hcard_lt hmul_le

private lemma placementToFinpartition_equiv {m n k : ℕ} {p₁ p₂ : ValidUrnPlacement m n k}
    (h : UrnPlacementEquiv m n k p₁ p₂) :
    kerPartition p₁.place = kerPartition p₂.place := by
  obtain ⟨σ, τ, hσ⟩ := h
  refine finpartition_ext_part fun i ↦ ?_
  ext j; rw [mem_part_kerPartition, mem_part_kerPartition, hσ i, hσ j]
  refine ⟨fun hij ↦ by rw [hij], fun hij ↦ ?_⟩
  have h1 : (p₁.place i).1 = (p₁.place j).1 := σ.injective (Prod.ext_iff.mp hij).1
  have h2 : (p₁.place i).2 = (p₁.place j).2 := by
    have h' := (Prod.ext_iff.mp hij).2; rw [h1] at h'; exact (τ _).injective h'
  exact Prod.ext h1 h2

private lemma blockIndex_placementToFinpartition {m n k : ℕ}
    (p : ValidUrnPlacement m n k) (i : Fin n) :
    blockIndex (kerPartition p.place) ((kerPartition p.place).part i) =
      m * ((Finset.univ.image fun j : Fin n ↦ (p.place j).1).filter
        fun u' ↦ urnTime p u' < urnTime p (p.place i).1).card +
        (Finset.univ.filter fun c' : Fin m ↦
          compTime p ((p.place i).1, c') < compTime p (p.place i)).card ∧
      (Finset.univ.filter fun c' : Fin m ↦
        compTime p ((p.place i).1, c') < compTime p (p.place i)).card < m := by
  classical
  let P := kerPartition p.place
  let usedLocs := Finset.univ.image p.place
  let usedUrns := Finset.univ.image fun j : Fin n ↦ (p.place j).1
  let u := (p.place i).1
  have hbij : blockIndex P (P.part i) =
      (usedLocs.filter fun loc ↦ compTime p loc < compTime p (p.place i)).card := by
    rw [blockIndex_def]
    refine (Finset.card_bij (fun loc _ ↦ Finset.univ.filter fun j : Fin n ↦ p.place j = loc)
      (fun loc hloc ↦ ?_) (fun l₁ h₁ _ _ heq ↦ ?_) (fun C hC ↦ ?_)).symm
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hloc).1
      rw [← part_kerPartition_eq p.place j]
      refine Finset.mem_filter.mpr ⟨part_mem_univ P j, ?_⟩
      rw [compTime_part_eq, compTime_part_eq]; exact (Finset.mem_filter.mp hloc).2
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1; subst hj
      have hm' : j ∈ Finset.univ.filter (fun y : Fin n ↦ p.place y = p.place j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [heq] at hm'; exact (Finset.mem_filter.mp hm').2
    · obtain ⟨hC, hClt⟩ := Finset.mem_filter.mp hC
      obtain ⟨j, hjC⟩ := P.nonempty_of_mem_parts hC
      have hCj : C = P.part j := (P.part_eq_of_mem hC hjC).symm
      exact ⟨p.place j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
        by rwa [← compTime_part_eq, ← hCj, ← compTime_part_eq]⟩,
        by rw [hCj, part_kerPartition_eq]⟩
  have hsplit : (usedLocs.filter fun loc ↦ compTime p loc < compTime p (p.place i)).card =
      (usedLocs.filter fun loc ↦ loc.1 ≠ u ∧ urnTime p loc.1 < urnTime p u).card +
        (usedLocs.filter fun loc ↦ loc.1 = u ∧ compTime p loc < compTime p (p.place i)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := usedLocs.filter
      fun loc ↦ compTime p loc < compTime p (p.place i)) (p := fun loc ↦ loc.1 ≠ u)]
    congr 1 <;> congr 1 <;> ext loc <;> simp only [Finset.mem_filter, not_not]
    · exact ⟨fun ⟨⟨hm', hlt⟩, hne⟩ ↦ ⟨hm', hne, ((compTime_lt_iff p
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))).mp hlt).resolve_right (fun h ↦ hne h.1)⟩,
        fun ⟨hm', hne, hlt⟩ ↦ ⟨⟨hm', (compTime_lt_iff p
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))).mpr (Or.inl hlt)⟩, hne⟩⟩
    · exact ⟨fun ⟨⟨hm', hlt⟩, heq⟩ ↦ ⟨hm', heq, hlt⟩, fun ⟨hm', heq, hlt⟩ ↦ ⟨⟨hm', hlt⟩, heq⟩⟩
  have hpart1 : (usedLocs.filter fun loc ↦ loc.1 ≠ u ∧ urnTime p loc.1 < urnTime p u).card =
      m * (usedUrns.filter fun u' ↦ urnTime p u' < urnTime p u).card := by
    have heq : usedLocs.filter (fun loc ↦ loc.1 ≠ u ∧ urnTime p loc.1 < urnTime p u) =
        (usedUrns.filter fun u' ↦ urnTime p u' < urnTime p u) ×ˢ
          (Finset.univ : Finset (Fin m)) := by
      ext ⟨u', c'⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        usedLocs, usedUrns, Finset.mem_image, true_and]
      refine ⟨fun ⟨⟨j, hpj⟩, _, hlt⟩ ↦ ⟨⟨j, by rw [hpj]⟩, hlt⟩, fun ⟨_, hlt⟩ ↦ ?_⟩
      obtain ⟨y, hy⟩ := (compTime_lt_top_iff p (u', c')).mp (lt_of_lt_of_le (lt_of_lt_of_le
        (urnTime_lt_implies_all_comps p hlt ⟨i, rfl⟩ c')
        (Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))) le_top)
      exact ⟨⟨y, hy⟩, fun heq ↦ lt_irrefl _ (heq ▸ hlt), hlt⟩
    rw [heq, Finset.card_product, Finset.card_fin, mul_comm]
  have hpart2 : (usedLocs.filter fun loc ↦
      loc.1 = u ∧ compTime p loc < compTime p (p.place i)).card =
      (Finset.univ.filter fun c' : Fin m ↦ compTime p (u, c') < compTime p (p.place i)).card := by
    refine Finset.card_bij (fun loc _ ↦ loc.2)
      (fun loc hloc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [← (Finset.mem_filter.mp hloc).2.1]; exact (Finset.mem_filter.mp hloc).2.2⟩)
      (fun l₁ h₁ l₂ h₂ heq ↦ Prod.ext
        ((Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm) heq)
      (fun c' hc' ↦ ?_)
    have hlt := (Finset.mem_filter.mp hc').2
    obtain ⟨y, hy⟩ := (compTime_lt_top_iff p (u, c')).mp
      (lt_trans hlt ((compTime_lt_top_iff p (p.place i)).mpr ⟨i, rfl⟩))
    exact ⟨(u, c'), Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩, rfl, hlt⟩, rfl⟩
  have hr_lt : (Finset.univ.filter fun c' : Fin m ↦
      compTime p (u, c') < compTime p (p.place i)).card < m :=
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦
      lt_irrefl _ (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_univ (p.place i).2 :
        (p.place i).2 ∈ Finset.univ.filter fun c' : Fin m ↦
          compTime p (u, c') < compTime p (p.place i))).2⟩)).trans_eq (Finset.card_fin m)
  exact ⟨by rw [hbij, hsplit, hpart1, hpart2], hr_lt⟩

private noncomputable def finpartitionToPlacement {m n k : ℕ} (hm : 1 ≤ m)
    (P : ConstrainedFinpartition m n k) : ValidUrnPlacement m n k := by
  classical
  let idx : Fin n → ℕ := fun i ↦ blockIndex P.1 (P.1.part i)
  have hidx_lt : ∀ i : Fin n, idx i < n := fun i ↦
    lt_of_lt_of_le (blockIndex_lt_card P.1 (part_mem_univ P.1 i))
      (P.1.card_parts_le_card.trans_eq (Finset.card_fin n))
  let canon : Fin n → Fin n × Fin m := fun i ↦
    (⟨idx i / m, lt_of_le_of_lt (Nat.div_le_self _ _) (hidx_lt i)⟩, ⟨idx i % m, Nat.mod_lt _ hm⟩)
  have hcanon_eq : ∀ i j : Fin n, canon i = canon j ↔ P.1.part i = P.1.part j := fun i j ↦ by
    refine ⟨fun h ↦ blockIndex_injOn P.1 (part_mem_univ P.1 i) (part_mem_univ P.1 j) ?_,
      fun h ↦ by ext <;> simp [canon, idx, h]⟩
    have hdiv : idx i / m = idx j / m := congrArg (Fin.val ∘ Prod.fst) h
    have hmod : idx i % m = idx j % m := congrArg (Fin.val ∘ Prod.snd) h
    change idx i = idx j; rw [← Nat.div_add_mod (idx i) m, ← Nat.div_add_mod (idx j) m, hdiv, hmod]
  have hwit : ∀ (i : Fin n) (u' : Fin n) (c' : Fin m),
      m * u'.1 + c'.1 < (P.1.parts.filter fun C ↦ C.min < (i : WithTop (Fin n))).card →
      ∃ j' < i, canon j' = (u', c') := by
    intro i u' c' hlt
    obtain ⟨C', hC', hC'_idx⟩ := exists_part_of_blockIndex P.1
      (lt_of_lt_of_le hlt (Finset.card_filter_le _ _))
    have hC'_min : C'.min < (i : WithTop (Fin n)) := by
      by_contra hge
      have hsub : P.1.parts.filter (fun D ↦ D.min < (i : WithTop (Fin n))) ⊆
          P.1.parts.filter (fun D ↦ D.min < C'.min) := fun D hD ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hD).1,
          lt_of_lt_of_le (Finset.mem_filter.mp hD).2 (not_lt.mp hge)⟩
      have := Finset.card_le_card hsub; rw [← blockIndex_def, hC'_idx] at this; omega
    obtain ⟨j', hj'i, hj'C'⟩ := (min_lt_coe_iff P.1 hC' i).mp hC'_min
    have hj'_idx : idx j' = m * u'.1 + c'.1 := by
      change blockIndex P.1 (P.1.part j') = _; rw [P.1.part_eq_of_mem hC' hj'C', hC'_idx]
    exact ⟨j', hj'i, by ext <;> simp [canon, hj'_idx, Nat.mul_add_div hm, Nat.div_eq_of_lt c'.2,
      Nat.mod_eq_of_lt c'.2]⟩
  refine ⟨canon, ?_, ?_, ?_⟩
  · intro i ⟨j, hji, hj⟩ c'
    have hmin_lt : (P.1.part i).min < (i : WithTop (Fin n)) := by
      rw [← (hcanon_eq j i).mp hj]
      exact lt_of_le_of_lt (min_part_le P.1 j) (WithTop.coe_lt_coe.mpr hji)
    have hlt_q : idx i / m < (P.1.parts.filter fun C ↦ C.min < (i : WithTop (Fin n))).card / m :=
      (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using P.2.2 i hmin_lt)
    have hb'_lt : m * (canon i).1.1 + c'.1 <
        (P.1.parts.filter fun C ↦ C.min < (i : WithTop (Fin n))).card :=
      lt_of_lt_of_le (by have := c'.2; change m * (idx i / m) + c'.1 < _; nlinarith)
        (le_trans (Nat.mul_le_mul_left m hlt_q) (Nat.mul_div_le _ _))
    simpa [canon] using hwit i (canon i).1 c' hb'_lt
  · intro i hfirst u' ⟨j₀, hj₀i, hj₀u⟩ c'
    have hi_min : (P.1.part i).min = (i : WithTop (Fin n)) := by
      refine le_antisymm (min_part_le P.1 i) (by_contra fun hlt ↦ ?_)
      obtain ⟨j, hji, hj⟩ := (min_lt_coe_iff P.1 (part_mem_univ P.1 i) i).mp (not_le.mp hlt)
      exact hfirst j hji (congrArg Prod.fst ((hcanon_eq j i).mpr
        (P.1.part_eq_of_mem (part_mem_univ P.1 i) hj)))
    have hj₀_lt : idx j₀ < idx i := by
      change blockIndex P.1 (P.1.part j₀) < blockIndex P.1 (P.1.part i)
      rw [blockIndex_lt_iff_min_lt P.1 (part_mem_univ P.1 j₀) (part_mem_univ P.1 i), hi_min]
      exact lt_of_le_of_lt (min_part_le P.1 j₀) (WithTop.coe_lt_coe.mpr hj₀i)
    have hu'_lt : u'.1 < idx i / m := by
      have hu'_eq : u'.1 = idx j₀ / m := by simpa [canon] using congrArg Fin.val hj₀u.symm
      rw [hu'_eq]; exact lt_of_le_of_ne (Nat.div_le_div_right hj₀_lt.le) fun heq ↦
        hfirst j₀ hj₀i (Fin.ext (by simpa [canon, ← hu'_eq] using heq))
    have hb'_lt : m * u'.1 + c'.1 <
        (P.1.parts.filter fun C ↦ C.min < (i : WithTop (Fin n))).card := by
      have hlt_idx : m * u'.1 + c'.1 < idx i := lt_of_lt_of_le (by have := c'.2; nlinarith)
        (le_trans (Nat.mul_le_mul_left m hu'_lt) (Nat.mul_div_le _ _))
      change _ < blockIndex P.1 (P.1.part i) at hlt_idx; rwa [blockIndex_def, hi_min] at hlt_idx
    exact hwit i u' c' hb'_lt
  · have heq : (Finset.univ.image canon).card = P.1.parts.card := by
      refine Finset.card_bij (fun loc hloc ↦ P.1.part (Finset.mem_image.mp hloc).choose)
        (fun loc _ ↦ part_mem_univ P.1 _) (fun _ h₁ _ h₂ heq ↦ ?_) (fun B hB ↦ ?_)
      · rw [← (Finset.mem_image.mp h₁).choose_spec.2, ← (Finset.mem_image.mp h₂).choose_spec.2,
          hcanon_eq]; exact heq
      · obtain ⟨i, -, rfl⟩ := P.1.part_surjOn hB
        refine ⟨canon i, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        exact ((hcanon_eq _ i).mp (Finset.mem_image.mp
          (Finset.mem_image_of_mem canon (Finset.mem_univ i))).choose_spec.2)
    rw [heq, P.2.1]

private lemma placement_equiv_canon {m n k : ℕ} (hm : 1 ≤ m) (p : ValidUrnPlacement m n k) :
    UrnPlacementEquiv m n k
      (finpartitionToPlacement hm ⟨kerPartition p.place,
        placementToFinpartition_isConstrained hm p⟩) p := by
  classical
  let P := kerPartition p.place
  let p₀ := finpartitionToPlacement hm ⟨P, placementToFinpartition_isConstrained hm p⟩
  let usedUrns := Finset.univ.image fun j : Fin n ↦ (p.place j).1
  let qOf : Fin n → ℕ := fun u ↦ (usedUrns.filter fun u' ↦ urnTime p u' < urnTime p u).card
  have hurn_inj : ∀ u₁ ∈ usedUrns, ∀ u₂ ∈ usedUrns, urnTime p u₁ = urnTime p u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ _ ht
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hu₁
    let U₁ := Finset.univ.filter fun j : Fin n ↦ (p.place j).1 = (p.place j₁).1
    obtain ⟨x₁, hx₁⟩ := Finset.min_of_nonempty
      (⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ : U₁.Nonempty)
    exact ((Finset.mem_filter.mp (Finset.mem_of_min hx₁)).2).symm.trans
      (Finset.mem_filter.mp (Finset.mem_of_min (ht.symm.trans hx₁))).2
  have hq_inj : Set.InjOn qOf (usedUrns : Set (Fin n)) :=
    filter_strictMono_card_injOn (fun _ _ _ _ ↦ le_total _ _) hurn_inj
  let U₀ : Finset (Fin n) := Finset.univ.image fun i : Fin n ↦ (p₀.place i).1
  have hp₀_q : ∀ i : Fin n, (p₀.place i).1.1 = qOf (p.place i).1 := fun i ↦ by
    obtain ⟨hbi, hr⟩ := blockIndex_placementToFinpartition p i
    change blockIndex P (P.part i) / m = qOf (p.place i).1
    rw [hbi, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
  have hp₀_r : ∀ i : Fin n, (p₀.place i).2.1 =
      (Finset.univ.filter fun c' : Fin m ↦
        compTime p ((p.place i).1, c') < compTime p (p.place i)).card := fun i ↦ by
    obtain ⟨hbi, hr⟩ := blockIndex_placementToFinpartition p i
    change blockIndex P (P.part i) % m = _; rw [hbi, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  let g_u : Fin n → Fin n := fun v ↦
    if hv : ∃ i : Fin n, (p₀.place i).1 = v then (p.place hv.choose).1 else v
  have hgu_inj : Set.InjOn g_u (U₀ : Set (Fin n)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨i₁, -, hi₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv₁)
    obtain ⟨i₂, -, hi₂⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv₂)
    have hv₁' : ∃ i, (p₀.place i).1 = v₁ := ⟨i₁, hi₁⟩
    have hv₂' : ∃ i, (p₀.place i).1 = v₂ := ⟨i₂, hi₂⟩
    simp only [g_u, dite_eq_left hv₁', dite_eq_left hv₂'] at heq
    have hq_eq : qOf (p.place hv₁'.choose).1 = qOf (p.place hv₂'.choose).1 := by rw [heq]
    rw [← hp₀_q, ← hp₀_q, hv₁'.choose_spec, hv₂'.choose_spec] at hq_eq; exact Fin.ext hq_eq
  obtain ⟨σ, hσ⟩ := extendInjOn_perm U₀ g_u hgu_inj
  have hσ_apply : ∀ i : Fin n, σ (p₀.place i).1 = (p.place i).1 := fun i ↦ by
    rw [hσ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    have hex : ∃ j, (p₀.place j).1 = (p₀.place i).1 := ⟨i, rfl⟩
    simp only [g_u, dite_eq_left hex]
    refine hq_inj (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_
    rw [← hp₀_q, ← hp₀_q, hex.choose_spec]
  have hτ_for : ∀ v : Fin n, ∃ τv : Equiv.Perm (Fin m),
      ∀ i : Fin n, (p₀.place i).1 = v → τv (p₀.place i).2 = (p.place i).2 := fun v ↦ by
    let Cv := (Finset.univ.filter fun i : Fin n ↦ (p₀.place i).1 = v).image (fun i ↦ (p₀.place i).2)
    let g_c : Fin m → Fin m := fun c ↦
      if hc : ∃ i : Fin n, (p₀.place i).1 = v ∧ (p₀.place i).2 = c then (p.place hc.choose).2 else c
    have hgc_inj : Set.InjOn g_c (Cv : Set (Fin m)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc₁)
      obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc₂)
      have hv₁ : ∃ i, (p₀.place i).1 = v ∧ (p₀.place i).2 = (p₀.place i₁).2 :=
        ⟨i₁, (Finset.mem_filter.mp hi₁).2, rfl⟩
      have hv₂ : ∃ i, (p₀.place i).1 = v ∧ (p₀.place i).2 = (p₀.place i₂).2 :=
        ⟨i₂, (Finset.mem_filter.mp hi₂).2, rfl⟩
      simp only [g_c, dite_eq_left hv₁, dite_eq_left hv₂] at heq
      have hu_same : (p.place hv₁.choose).1 = (p.place hv₂.choose).1 := by
        rw [← hσ_apply, ← hσ_apply, hv₁.choose_spec.1, hv₂.choose_spec.1]
      have hpeq : p.place hv₁.choose = p.place hv₂.choose := Prod.ext hu_same heq
      rw [← hv₁.choose_spec.2, ← hv₂.choose_spec.2]
      exact Fin.ext (by rw [hp₀_r, hp₀_r, hu_same, hpeq])
    obtain ⟨τv, hτv⟩ := extendInjOn_perm Cv g_c hgc_inj
    refine ⟨τv, fun i hiv ↦ ?_⟩
    rw [hτv _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv⟩, rfl⟩)]
    have hex : ∃ j, (p₀.place j).1 = v ∧ (p₀.place j).2 = (p₀.place i).2 := ⟨i, hiv, rfl⟩
    simp only [g_c, dite_eq_left hex]
    have hu_same : (p.place hex.choose).1 = (p.place i).1 := by
      rw [← hσ_apply, ← hσ_apply, hex.choose_spec.1, hiv]
    have h1 : (Finset.univ.filter fun c' : Fin m ↦
        compTime p ((p.place i).1, c') < compTime p ((p.place i).1, (p.place hex.choose).2)).card =
        (p₀.place hex.choose).2.1 := by
      rw [show ((p.place i).1, (p.place hex.choose).2) = p.place hex.choose from
        Prod.ext hu_same.symm rfl, hp₀_r]; congr 1; ext c'; simp [hu_same]
    have h2 : (Finset.univ.filter fun c' : Fin m ↦
        compTime p ((p.place i).1, c') < compTime p ((p.place i).1, (p.place i).2)).card =
        (p₀.place i).2.1 := by rw [show ((p.place i).1, (p.place i).2) = p.place i from rfl, hp₀_r]
    have hr_eq := h1.trans ((congrArg Fin.val hex.choose_spec.2).trans h2.symm)
    let Comps := Finset.univ.filter fun c' : Fin m ↦ ∃ j : Fin n, p.place j = ((p.place i).1, c')
    have hC₁ : (p.place hex.choose).2 ∈ Comps :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose, Prod.ext hu_same rfl⟩
    have hC₂ : (p.place i).2 ∈ Comps := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩
    have hC_inj : ∀ c₁ ∈ Comps, ∀ c₂ ∈ Comps,
        compTime p ((p.place i).1, c₁) = compTime p ((p.place i).1, c₂) → c₁ = c₂ := by
      intro c₁ hc₁ _ _ hct; obtain ⟨j₁, hj₁⟩ := (Finset.mem_filter.mp hc₁).2
      let F₁ := Finset.univ.filter fun j : Fin n ↦ p.place j = ((p.place i).1, c₁)
      obtain ⟨x₁, hx₁⟩ := Finset.min_of_nonempty
        (⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩ : F₁.Nonempty)
      have h1' := (Finset.mem_filter.mp (Finset.mem_of_min hx₁)).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_of_min (hct.symm.trans hx₁))).2
      exact (Prod.ext_iff.mp (h1'.symm.trans h2')).2
    have hC_filt : ∀ c₀ ∈ Comps,
        (Comps.filter fun c' ↦ compTime p ((p.place i).1, c') < compTime p ((p.place i).1, c₀)) =
        (Finset.univ.filter fun c' ↦
          compTime p ((p.place i).1, c') < compTime p ((p.place i).1, c₀)) := by
      intro c₀ hc₀; ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Comps]
      refine ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨?_, hlt⟩⟩
      obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hc₀).2
      exact (compTime_lt_top_iff p _).mp (lt_of_lt_of_le (lt_of_lt_of_le hlt
        (Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩))) le_top)
    refine filter_strictMono_card_injOn (S := Comps)
      (f := fun c' ↦ compTime p ((p.place i).1, c')) (fun _ _ _ _ ↦ le_total _ _) hC_inj hC₁ hC₂ ?_
    dsimp only; rw [hC_filt _ hC₁, hC_filt _ hC₂, hr_eq]
  choose τ hτ using hτ_for
  exact ⟨σ, τ, fun i ↦ Prod.ext (hσ_apply i).symm (hτ _ _ rfl).symm⟩

/-- Explicit equivalence between $m$-compartment urn arrangements and canonical constrained
partitions of `Finset.univ : Finset (Fin n)` into `k` blocks (for `1 ≤ m`). -/
noncomputable def urnArrangementEquivConstrainedFinpartition {m : ℕ} (hm : 1 ≤ m) (n k : ℕ) :
    UrnArrangement m n k ≃ ConstrainedFinpartition m n k where
  toFun := Quotient.lift
    (fun p ↦ ⟨kerPartition p.place, placementToFinpartition_isConstrained hm p⟩)
    (fun _ _ h ↦ Subtype.ext (placementToFinpartition_equiv h))
  invFun P := Quotient.mk (urnPlacementSetoid m n k) (finpartitionToPlacement hm P)
  left_inv q := by
    induction q using Quotient.ind with | _ p => exact Quotient.sound (placement_equiv_canon hm p)
  right_inv P := by
    apply Subtype.ext; refine finpartition_ext_part fun i ↦ ?_
    change (kerPartition (finpartitionToPlacement hm P).place).part i = P.1.part i
    ext j; rw [mem_part_kerPartition]; refine ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
    · have hdiv := congrArg (Fin.val ∘ Prod.fst) h; have hmod := congrArg (Fin.val ∘ Prod.snd) h
      change blockIndex P.1 (P.1.part i) / m = blockIndex P.1 (P.1.part j) / m at hdiv
      change blockIndex P.1 (P.1.part i) % m = blockIndex P.1 (P.1.part j) % m at hmod
      have hidx : blockIndex P.1 (P.1.part i) = blockIndex P.1 (P.1.part j) := by
        rw [← Nat.div_add_mod (blockIndex P.1 (P.1.part i)) m,
          ← Nat.div_add_mod (blockIndex P.1 (P.1.part j)) m, hdiv, hmod]
      have heq := blockIndex_injOn P.1 (part_mem_univ P.1 i) (part_mem_univ P.1 j) hidx
      change j ∈ P.1.part i; rw [heq]; exact mem_part_univ P.1 j
    · have heq : P.1.part i = P.1.part j := (P.1.part_eq_of_mem (part_mem_univ P.1 i) hj).symm
      ext <;> simp [finpartitionToPlacement, heq]

/-! ### Recurrence and enumeration of `ConstrainedFinpartition` and `UrnArrangement` -/

private def RGFAt (m n : ℕ) (f : Fin n → ℕ) (i : Fin n) : Prop :=
  ((∀ j < i, f j ≠ f i) ∧ f i = ((Finset.univ.filter (· < i)).image f).card) ∨
  ((∃ j < i, f j = f i) ∧ f i < m * (((Finset.univ.filter (· < i)).image f).card / m))

private def ConstrainedRGF (m n k : ℕ) : Type :=
  { f : Fin n → ℕ // (Finset.univ.image f).card = k ∧ ∀ i : Fin n, RGFAt m n f i }

private noncomputable instance instFintypeConstrainedRGF (m n k : ℕ) :
    Fintype (ConstrainedRGF m n k) := by
  classical
  let T := { f : Fin n → ℕ // (∀ i : Fin n, f i < n) ∧ (Finset.univ.image f).card = k ∧
    ∀ i : Fin n, RGFAt m n f i }
  have hfinT : Finite T := Finite.of_injective
    (fun (x : T) (i : Fin n) ↦ (⟨x.1 i, x.2.1 i⟩ : Fin n))
    (fun a b h ↦ Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i)))
  have hfin : Finite (ConstrainedRGF m n k) := Finite.of_injective
    (fun (x : ConstrainedRGF m n k) ↦ (⟨x.1, fun i ↦ by
      have hflt : (Finset.univ.filter (· < i)).card < n :=
        lt_of_lt_of_eq (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun h ↦ lt_irrefl i (Finset.mem_filter.mp
            (h.symm ▸ Finset.mem_univ i : i ∈ Finset.univ.filter (· < i))).2⟩))
          (Finset.card_fin n)
      rcases x.2.2 i with ⟨_, heq⟩ | ⟨_, hlt⟩
      · rw [heq]; exact lt_of_le_of_lt Finset.card_image_le hflt
      · exact lt_of_lt_of_le hlt (le_trans (Nat.mul_div_le _ _) (le_trans Finset.card_image_le
          hflt.le)), x.2⟩ : T))
    (fun a b h ↦ Subtype.ext (congrArg (fun (y : T) ↦ y.1) h))
  exact Fintype.ofFinite _

private lemma rgf_filter_image_eq_range {m n k : ℕ} (f : ConstrainedRGF m n k) :
    ∀ t ≤ n,
      (Finset.univ.filter fun j : Fin n ↦ j.1 < t).image f.1 =
        Finset.range ((Finset.univ.filter fun j : Fin n ↦ j.1 < t).image f.1).card
  | 0, _ => by simp
  | t + 1, ht => by
    let i : Fin n := ⟨t, ht⟩
    have hsplit : Finset.univ.filter (fun j : Fin n ↦ j.1 < t + 1) =
        insert i (Finset.univ.filter fun j : Fin n ↦ j.1 < t) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
        Fin.ext_iff, i]; omega
    have hlt_eq : (Finset.univ.filter fun j : Fin n ↦ j.1 < t) =
        Finset.univ.filter fun j : Fin n ↦ j < i := by
      ext j; simp only [Finset.mem_filter, Fin.lt_def, i]
    have ih := rgf_filter_image_eq_range f t (Nat.le_of_succ_le ht)
    rcases f.2.2 i with ⟨hnew, heq⟩ | ⟨⟨j, hji, hj⟩, _⟩
    · have hnot : f.1 i ∉ (Finset.univ.filter fun j : Fin n ↦ j.1 < t).image f.1 := by
        intro hm; obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp hm
        exact hnew j (by simpa [Fin.lt_def, i] using (Finset.mem_filter.mp hj).2) hfj
      have heq' : f.1 i = ((Finset.univ.filter fun j : Fin n ↦ j.1 < t).image f.1).card := by
        rw [hlt_eq]; exact heq
      have hcard : ((Finset.univ.filter fun j : Fin n ↦ j.1 < t + 1).image f.1).card =
          ((Finset.univ.filter fun j : Fin n ↦ j.1 < t).image f.1).card + 1 := by
        rw [hsplit, Finset.image_insert, Finset.card_insert_of_notMem hnot]
      rw [hcard, hsplit, Finset.image_insert, ih, heq', ← Finset.range_add_one, Finset.card_range]
    · have hin : f.1 i ∈ (Finset.univ.filter fun j : Fin n ↦ j.1 < t).image f.1 :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hj⟩
      rw [hsplit, Finset.image_insert, Finset.insert_eq_of_mem hin]; exact ih

private lemma rgf_image_eq_range {m n k : ℕ} (f : ConstrainedRGF m n k) :
    Finset.univ.image f.1 = Finset.range k := by
  have huniv : Finset.univ.filter (fun j : Fin n ↦ j.1 < n) = Finset.univ := by ext j; simp
  have h := rgf_filter_image_eq_range f n le_rfl; rwa [huniv, f.2.1] at h

private lemma rgfToFinpartition_blockIndex {m n k : ℕ} (f : ConstrainedRGF m n k) :
    ∀ i : Fin n, blockIndex (kerPartition f.1) ((kerPartition f.1).part i) = f.1 i := by
  classical
  let g := f.1; let P := kerPartition g
  have hmin_lt : ∀ {i j : Fin n}, (P.part j).min < (P.part i).min → g j < g i := by
    intro i j hlt
    let xᵢ := (P.part i).min' (P.nonempty_of_mem_parts (part_mem_univ P i))
    let xⱼ := (P.part j).min' (P.nonempty_of_mem_parts (part_mem_univ P j))
    have hxᵢ_eq : g xᵢ = g i := ((mem_part_kerPartition g i xᵢ).mp (Finset.min'_mem _ _)).symm
    have hxⱼ_eq : g xⱼ = g j := ((mem_part_kerPartition g j xⱼ).mp (Finset.min'_mem _ _)).symm
    have hx_lt : xⱼ < xᵢ := by
      rwa [min_eq_coe_min' P (part_mem_univ P j), min_eq_coe_min' P (part_mem_univ P i),
        WithTop.coe_lt_coe] at hlt
    have hxᵢ_new : ∀ y < xᵢ, g y ≠ g xᵢ := fun y hy heq ↦ absurd (Finset.min'_le _ y
      ((mem_part_kerPartition g i y).mpr (hxᵢ_eq ▸ heq.symm))) (not_le_of_gt hy)
    rcases f.2.2 xᵢ with ⟨_, hfxᵢ⟩ | ⟨⟨y, hy, hfy⟩, _⟩
    · have himg := rgf_filter_image_eq_range f xᵢ.1 xᵢ.2.le
      have hlt_eq : Finset.univ.filter (fun z : Fin n ↦ z.1 < xᵢ.1) =
          Finset.univ.filter (· < xᵢ) := rfl
      rw [hlt_eq] at himg
      have hmem_f : g xⱼ ∈ Finset.range (g xᵢ) := by
        change g xⱼ ∈ Finset.range (f.1 xᵢ); rw [hfxᵢ, ← himg]
        exact Finset.mem_image.mpr ⟨xⱼ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩, rfl⟩
      rw [← hxⱼ_eq, ← hxᵢ_eq]; exact Finset.mem_range.mp hmem_f
    · exact absurd hfy (hxᵢ_new y hy)
  intro i; rw [blockIndex_def]
  refine (Finset.card_bij (fun b _ ↦ Finset.univ.filter fun j : Fin n ↦ g j = b)
    (fun b hb ↦ ?_) (fun b₁ hb₁ _ _ heq ↦ ?_) (fun C hC ↦ ?_)).symm.trans (Finset.card_range (g i))
  · have hbr : b < k := lt_trans (Finset.mem_range.mp hb)
      (Finset.mem_range.mp (rgf_image_eq_range f ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    obtain ⟨j, -, hfj⟩ := Finset.mem_image.mp (rgf_image_eq_range f ▸ Finset.mem_range.mpr hbr)
    change g j = b at hfj; rw [← hfj, ← part_kerPartition_eq g j]
    refine Finset.mem_filter.mpr ⟨part_mem_univ P j, ?_⟩
    rcases lt_trichotomy (P.part j).min (P.part i).min with h | h | h
    · exact h
    · have hp := min_injOn_parts P (part_mem_univ P j) (part_mem_univ P i) h
      have hij : g j = g i := (mem_part_kerPartition g j i).mp (hp ▸ mem_part_univ P i)
      exact absurd (hfj.symm.trans hij) (Finset.mem_range.mp hb).ne
    · exact absurd (lt_trans (hmin_lt h) (hfj ▸ Finset.mem_range.mp hb)) (lt_irrefl _)
  · have hbr : b₁ < k := lt_trans (Finset.mem_range.mp hb₁)
      (Finset.mem_range.mp (rgf_image_eq_range f ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    obtain ⟨j₁, -, hj₁⟩ := Finset.mem_image.mp (rgf_image_eq_range f ▸ Finset.mem_range.mpr hbr)
    have hmem : j₁ ∈ Finset.univ.filter fun j : Fin n ↦ g j = b₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩
    rw [heq] at hmem; exact hj₁.symm.trans (Finset.mem_filter.mp hmem).2
  · obtain ⟨hCmem, hClt⟩ := Finset.mem_filter.mp hC
    obtain ⟨j, hjC⟩ := P.nonempty_of_mem_parts hCmem
    have hCj : C = P.part j := (P.part_eq_of_mem hCmem hjC).symm
    exact ⟨g j, Finset.mem_range.mpr (hmin_lt (hCj ▸ hClt)), by rw [hCj, part_kerPartition_eq]⟩

private lemma rgfToFinpartition_isConstrained {m n k : ℕ} (f : ConstrainedRGF m n k) :
    IsConstrainedFinpartition m n k (kerPartition f.1) := by
  classical
  let P := kerPartition f.1
  have hfilt : ∀ i : Fin n, (P.parts.filter fun C ↦ C.min < (i : WithTop (Fin n))).card =
      ((Finset.univ.filter (· < i)).image f.1).card := fun i ↦ by
    refine (Finset.card_bij (fun b _ ↦ Finset.univ.filter fun j : Fin n ↦ f.1 j = b)
      (fun b hb ↦ ?_) (fun b₁ hb₁ _ _ heq ↦ ?_) (fun C hC ↦ ?_)).symm
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb; rw [← part_kerPartition_eq f.1 j]
      exact Finset.mem_filter.mpr ⟨part_mem_univ P j, lt_of_le_of_lt (min_part_le P j)
        (WithTop.coe_lt_coe.mpr (Finset.mem_filter.mp hj).2)⟩
    · obtain ⟨j₁, -, hj₁⟩ := Finset.mem_image.mp hb₁; subst hj₁
      have hm : j₁ ∈ Finset.univ.filter fun j : Fin n ↦ f.1 j = f.1 j₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [heq] at hm; exact (Finset.mem_filter.mp hm).2
    · obtain ⟨hCmem, hClt⟩ := Finset.mem_filter.mp hC
      obtain ⟨j, hji, hjC⟩ := (min_lt_coe_iff P hCmem i).mp hClt
      exact ⟨f.1 j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩,
        by rw [← P.part_eq_of_mem hCmem hjC, part_kerPartition_eq]⟩
  refine ⟨(kerPartition_parts_card f.1).trans f.2.1, fun i hi ↦ ?_⟩
  obtain ⟨j, hji, hj⟩ := (min_lt_coe_iff P (part_mem_univ P i) i).mp hi
  have hj_eq : f.1 j = f.1 i := ((mem_part_kerPartition f.1 i j).mp hj).symm
  rcases f.2.2 i with ⟨hnew, _⟩ | ⟨_, hlt⟩
  · exact absurd hj_eq (hnew j hji)
  · rw [rgfToFinpartition_blockIndex f i, hfilt i]; exact hlt

private noncomputable def finpartitionToRGF {m n k : ℕ}
    (P : ConstrainedFinpartition m n k) : ConstrainedRGF m n k := by
  classical
  let f : Fin n → ℕ := fun i ↦ blockIndex P.1 (P.1.part i)
  have himg_lt : ∀ i : Fin n, (Finset.univ.filter (· < i)).image f =
      (P.1.parts.filter fun C ↦ C.min < (i : WithTop (Fin n))).image (blockIndex P.1) := by
    intro i; ext b; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hji, hfj⟩ ↦ ⟨P.1.part j, ⟨part_mem_univ P.1 j,
      lt_of_le_of_lt (min_part_le P.1 j) (WithTop.coe_lt_coe.mpr hji)⟩, hfj⟩,
      fun ⟨C, ⟨hC, hlt⟩, hCb⟩ ↦ ?_⟩
    obtain ⟨j, hji, hjC⟩ := (min_lt_coe_iff P.1 hC i).mp hlt
    exact ⟨j, hji, by dsimp [f]; rw [P.1.part_eq_of_mem hC hjC, hCb]⟩
  have hcard_lt : ∀ i : Fin n, ((Finset.univ.filter (· < i)).image f).card =
      (P.1.parts.filter fun C ↦ C.min < (i : WithTop (Fin n))).card := fun i ↦ by
    rw [himg_lt i, Finset.card_image_of_injOn
      ((blockIndex_injOn P.1).mono (Finset.filter_subset _ _))]
  refine ⟨f, ?_, fun i ↦ ?_⟩
  · have himg : Finset.univ.image f = P.1.parts.image (blockIndex P.1) := by
      ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨P.1.part i, part_mem_univ P.1 i, hi⟩, fun ⟨B, hB, hb⟩ ↦ by
        obtain ⟨i, -, rfl⟩ := P.1.part_surjOn hB; exact ⟨i, hb⟩⟩
    rw [himg, Finset.card_image_of_injOn (blockIndex_injOn P.1), P.2.1]
  · rcases eq_or_lt_of_le (min_part_le P.1 i) with hmin | hmin
    · refine Or.inl ⟨fun j hji heq ↦ ?_, ?_⟩
      · have hjpart : P.1.part j = P.1.part i :=
          blockIndex_injOn P.1 (part_mem_univ P.1 j) (part_mem_univ P.1 i) heq
        exact not_le_of_gt hji (WithTop.coe_le_coe.mp (hmin ▸ hjpart ▸ min_part_le P.1 j))
      · rw [hcard_lt i]; change blockIndex P.1 (P.1.part i) = _; rw [blockIndex_def, hmin]
    · obtain ⟨j, hji, hj⟩ := (min_lt_coe_iff P.1 (part_mem_univ P.1 i) i).mp hmin
      refine Or.inr ⟨⟨j, hji, ?_⟩, ?_⟩
      · dsimp [f]; rw [P.1.part_eq_of_mem (part_mem_univ P.1 i) hj]
      · rw [hcard_lt i]; exact P.2.2 i hmin

private noncomputable def constrainedFinpartitionEquivRGF (m n k : ℕ) :
    ConstrainedFinpartition m n k ≃ ConstrainedRGF m n k where
  toFun := finpartitionToRGF
  invFun f := ⟨kerPartition f.1, rgfToFinpartition_isConstrained f⟩
  left_inv P := by
    apply Subtype.ext; refine finpartition_ext_part fun i ↦ ?_
    ext j; rw [mem_part_kerPartition]; refine ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
    · change blockIndex P.1 (P.1.part i) = blockIndex P.1 (P.1.part j) at h
      have heq := blockIndex_injOn P.1 (part_mem_univ P.1 i) (part_mem_univ P.1 j) h
      change j ∈ P.1.part i; rw [heq]; exact mem_part_univ P.1 j
    · change blockIndex P.1 (P.1.part i) = blockIndex P.1 (P.1.part j)
      rw [P.1.part_eq_of_mem (part_mem_univ P.1 i) hj]
  right_inv f := Subtype.ext (funext (rgfToFinpartition_blockIndex f))

private def snocNat {n : ℕ} (f' : Fin n → ℕ) (v : ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc (α := fun _ ↦ ℕ) f' v

@[simp] private lemma snocNat_castSucc {n : ℕ} (f' : Fin n → ℕ) (v : ℕ) (j : Fin n) :
    snocNat f' v j.castSucc = f' j :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ) v f' j

@[simp] private lemma snocNat_last {n : ℕ} (f' : Fin n → ℕ) (v : ℕ) :
    snocNat f' v (Fin.last n) = v :=
  Fin.snoc_last (α := fun _ ↦ ℕ) v f'

private noncomputable def constrainedRGFSuccSuccEquiv (m n k : ℕ) :
    ConstrainedRGF m (n + 1) (k + 1) ≃
      (ConstrainedRGF m n (k + 1) × Fin (m * ((k + 1) / m))) ⊕ ConstrainedRGF m n k := by
  classical
  have hpre : ∀ (f : Fin (n + 1) → ℕ) (j : Fin n),
      (Finset.univ.filter (· < j)).image (f ∘ Fin.castSucc) =
        (Finset.univ.filter (· < j.castSucc)).image f := fun f j ↦ by
    ext b; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨a.castSucc, Fin.castSucc_lt_castSucc_iff.mpr ha, h⟩,
      fun ⟨a, ha, h⟩ ↦ ?_⟩
    obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans ha (Fin.castSucc_lt_last j)))
    exact ⟨a', Fin.castSucc_lt_castSucc_iff.mp ha, h⟩
  have hlast_img : ∀ f : Fin (n + 1) → ℕ,
      (Finset.univ.filter (· < Fin.last n)).image f = Finset.univ.image (f ∘ Fin.castSucc) := by
    intro f; ext b; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun ⟨a, h⟩ ↦ ⟨a.castSucc, Fin.castSucc_lt_last a, h⟩⟩
    obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt ha); exact ⟨a', h⟩
  have himg_univ : ∀ f : Fin (n + 1) → ℕ,
      Finset.univ.image f = insert (f (Fin.last n)) (Finset.univ.image (f ∘ Fin.castSucc)) := by
    intro f; rw [← hlast_img f, ← Finset.image_insert]; congr 1; ext i
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    exact eq_or_lt_of_le (Fin.le_last i)
  have hsnoc_comp : ∀ (f' : Fin n → ℕ) (v : ℕ), snocNat f' v ∘ Fin.castSucc = f' :=
    fun f' v ↦ funext (snocNat_castSucc f' v)
  have hsnoc_img : ∀ (f' : Fin n → ℕ) (v : ℕ),
      Finset.univ.image (snocNat f' v) = insert v (Finset.univ.image f') := fun f' v ↦ by
    rw [himg_univ, hsnoc_comp, snocNat_last]
  have hsnoc_step : ∀ (f' : Fin n → ℕ) (v : ℕ) (j : Fin n),
      RGFAt m n f' j → RGFAt m (n + 1) (snocNat f' v) j.castSucc := by
    intro f' v j h; dsimp only [RGFAt]; rw [← hpre, hsnoc_comp, snocNat_castSucc]
    rcases h with ⟨hnew, heq⟩ | ⟨⟨i₀, hi₀, heq⟩, hlt⟩
    · exact Or.inl ⟨fun i hi ↦ by
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
          (ne_of_lt (lt_trans hi (Fin.castSucc_lt_last j)))
        rw [snocNat_castSucc]; exact hnew i' (Fin.castSucc_lt_castSucc_iff.mp hi), heq⟩
    · exact Or.inr ⟨⟨i₀.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hi₀,
        by rw [snocNat_castSucc]; exact heq⟩, hlt⟩
  refine
    { toFun := fun f ↦
        let f' : Fin n → ℕ := f.1 ∘ Fin.castSucc
        have hstep : ∀ j : Fin n, RGFAt m n f' j := fun j ↦ by
          dsimp only [RGFAt]; rw [hpre f.1 j]
          rcases f.2.2 j.castSucc with ⟨hnew, heq⟩ | ⟨⟨i, hij, hi⟩, hlt⟩
          · exact Or.inl ⟨fun i hi ↦ hnew i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hi), heq⟩
          · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
              (ne_of_lt (lt_trans hij (Fin.castSucc_lt_last j)))
            exact Or.inr ⟨⟨i', Fin.castSucc_lt_castSucc_iff.mp hij, hi⟩, hlt⟩
        if hnew : ∀ j : Fin n, f' j ≠ f.1 (Fin.last n) then
          have hnot : f.1 (Fin.last n) ∉ Finset.univ.image f' := fun hm ↦ by
            obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm; exact hnew j hj
          have hcard : (Finset.univ.image f').card = k := by
            have := f.2.1; rw [himg_univ f.1, Finset.card_insert_of_notMem hnot] at this; omega
          Sum.inr ⟨f', hcard, hstep⟩
        else
          have hex : ∃ j : Fin n, f' j = f.1 (Fin.last n) := by push Not at hnew; exact hnew
          have hin : f.1 (Fin.last n) ∈ Finset.univ.image f' :=
            Finset.mem_image.mpr ⟨hex.choose, Finset.mem_univ _, hex.choose_spec⟩
          have hcard : (Finset.univ.image f').card = k + 1 := by
            have := f.2.1; rwa [himg_univ f.1, Finset.insert_eq_of_mem hin] at this
          have hlt : f.1 (Fin.last n) < m * ((k + 1) / m) := by
            rcases f.2.2 (Fin.last n) with ⟨hno, _⟩ | ⟨_, hlt⟩
            · exact absurd hex.choose_spec (hno hex.choose.castSucc (Fin.castSucc_lt_last _))
            · rwa [hlast_img, hcard] at hlt
          Sum.inl (⟨f', hcard, hstep⟩, ⟨f.1 (Fin.last n), hlt⟩)
      invFun := fun s ↦ match s with
        | Sum.inr f' =>
          ⟨snocNat f'.1 k, by rw [hsnoc_img, rgf_image_eq_range f', Finset.card_insert_of_notMem
              (Finset.notMem_range_self), Finset.card_range], fun i ↦ by
            by_cases hl : i = Fin.last n
            · subst hl; refine Or.inl ⟨fun j hj ↦ ?_, ?_⟩
              · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj)
                rw [snocNat_castSucc, snocNat_last]
                exact (Finset.mem_range.mp (rgf_image_eq_range f' ▸
                  Finset.mem_image_of_mem _ (Finset.mem_univ _))).ne
              · rw [snocNat_last, hlast_img, hsnoc_comp, f'.2.1]
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hl
              exact hsnoc_step f'.1 k j (f'.2.2 j)⟩
        | Sum.inl (f', b) =>
          have hmem : b.1 ∈ Finset.univ.image f'.1 := by
            rw [rgf_image_eq_range f', Finset.mem_range]
            exact lt_of_lt_of_le b.2 (Nat.mul_div_le _ _)
          ⟨snocNat f'.1 b.1, by rw [hsnoc_img, Finset.insert_eq_of_mem hmem, f'.2.1], fun i ↦ by
            by_cases hl : i = Fin.last n
            · subst hl; obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp hmem
              refine Or.inr ⟨⟨j₀.castSucc, Fin.castSucc_lt_last j₀, ?_⟩, ?_⟩
              · rw [snocNat_castSucc, snocNat_last, hj₀]
              · rw [snocNat_last, hlast_img, hsnoc_comp, f'.2.1]; exact b.2
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hl
              exact hsnoc_step f'.1 b.1 j (f'.2.2 j)⟩
      left_inv := fun f ↦ by
        dsimp only; split_ifs with hnew <;> dsimp only
        · apply Subtype.ext; funext i; by_cases hl : i = Fin.last n
          · subst hl
            change snocNat (f.1 ∘ Fin.castSucc) k (Fin.last n) = f.1 (Fin.last n)
            rw [snocNat_last]
            rcases f.2.2 (Fin.last n) with ⟨_, heq⟩ | ⟨⟨j, hj, hfeq⟩, _⟩
            · rw [heq, hlast_img]
              have hnot : f.1 (Fin.last n) ∉ Finset.univ.image (f.1 ∘ Fin.castSucc) := fun hm ↦ by
                obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm; exact hnew a ha
              have hcard := f.2.1
              rw [himg_univ f.1, Finset.card_insert_of_notMem hnot] at hcard; omega
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj)
              exact absurd hfeq (hnew j')
          · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hl; exact snocNat_castSucc _ _ _
        · apply Subtype.ext; funext i; by_cases hl : i = Fin.last n
          · subst hl; exact snocNat_last _ _
          · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hl; exact snocNat_castSucc _ _ _
      right_inv := by
        rintro (⟨f', b⟩ | f') <;> dsimp only <;> split_ifs with hcond
        · exfalso
          have hmem : b.1 ∈ Finset.univ.image f'.1 := by
            rw [rgf_image_eq_range f', Finset.mem_range]
            exact lt_of_lt_of_le b.2 (Nat.mul_div_le _ _)
          obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp hmem; exact absurd (by simp [hj₀]) (hcond j₀)
        · apply congrArg Sum.inl; apply Prod.ext
          · exact Subtype.ext (funext fun j ↦ snocNat_castSucc f'.1 b.1 j)
          · exact Fin.ext (snocNat_last f'.1 b.1)
        · apply congrArg Sum.inr
          exact Subtype.ext (funext fun j ↦ snocNat_castSucc f'.1 k j)
        · exfalso; apply hcond; intro j; simp only [Function.comp_apply, snocNat_castSucc,
            snocNat_last]
          exact (Finset.mem_range.mp (rgf_image_eq_range f' ▸
            Finset.mem_image_of_mem _ (Finset.mem_univ _))).ne }

/-- Enumeration of canonical constrained partitions `ConstrainedFinpartition m n k` by
`mStirlingSecond m n k` for all `m n k : ℕ`. -/
theorem card_constrainedFinpartition_eq_mStirlingSecond (m n k : ℕ) :
    Fintype.card (ConstrainedFinpartition m n k) = mStirlingSecond m n k := by
  rw [Fintype.card_congr (constrainedFinpartitionEquivRGF m n k)]
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [mStirlingSecond_zero_left, ite_eq_left rfl]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, by simp, fun i ↦ Fin.elim0 i⟩,
        fun f ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    | succ k =>
      rw [mStirlingSecond_zero_left, ite_eq_right (Nat.succ_ne_zero k)]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun f ↦ by
        have h0 : Finset.univ.image f.1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hm ↦ by
          obtain ⟨i, -, -⟩ := Finset.mem_image.mp hm; exact Fin.elim0 i
        have h := f.2.1; rw [h0, Finset.card_empty] at h; omega⟩
  | succ n ih =>
    cases k with
    | zero =>
      rw [mStirlingSecond_succ_zero]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun f ↦ by
        have hne : (Finset.univ.image f.1).Nonempty :=
          ⟨f.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        exact (Finset.card_eq_zero.not.mpr hne.ne_empty) f.2.1⟩
    | succ k =>
      rw [mStirlingSecond_succ_succ, Fintype.card_congr (constrainedRGFSuccSuccEquiv m n k),
        Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ih (k + 1), ih k, mul_comm]

/-- Enumeration of $m$-compartment urn arrangements `UrnArrangement m n k` by
`mStirlingSecond m n k` for `1 ≤ m`. -/
theorem card_urnArrangement_eq_mStirlingSecond {m : ℕ} (hm : 1 ≤ m) (n k : ℕ) :
    Fintype.card (UrnArrangement m n k) = mStirlingSecond m n k := by
  rw [Fintype.card_congr (urnArrangementEquivConstrainedFinpartition hm n k),
    card_constrainedFinpartition_eq_mStirlingSecond]

/-- The total number of valid $m$-compartment urn arrangements of `n` labeled marbles across all
`k ≤ n` equals the composite $m$-Bell number `mBell m n` (for `1 ≤ m`). -/
theorem sum_card_urnArrangement_eq_mBell {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Fintype.card (UrnArrangement m n k) = mBell m n := by
  simp_rw [card_urnArrangement_eq_mStirlingSecond hm]; exact sum_mStirlingSecond_eq_mBell hm n

/-- The number of valid $m$-compartment urn arrangements of `n` labeled marbles whose number of
non-empty compartments satisfies `k % m = r` equals the primitive $m$-Bell number `mBellPrim m r n`
(for `1 ≤ m` and `r < m`). -/
theorem sum_filter_card_urnArrangement_eq_mBellPrim {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) (n : ℕ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (· % m = r), Fintype.card (UrnArrangement m n k) =
      mBellPrim m r n := by
  simp_rw [card_urnArrangement_eq_mStirlingSecond hm]
  exact sum_filter_mod_mStirlingSecond_eq_mBellPrim hm hr n

/-- Concrete enumeration counts for two-compartment urn arrangements with `n ≤ 5` marbles,
matching the table of Bessel--Stirling constrained partitions. -/
theorem urnArrangement_two_table_le_five :
    (Fintype.card (UrnArrangement 2 1 1) = 1) ∧
      (Fintype.card (UrnArrangement 2 2 2) = 1) ∧
      (Fintype.card (UrnArrangement 2 3 2) = 2 ∧ Fintype.card (UrnArrangement 2 3 3) = 1) ∧
      (Fintype.card (UrnArrangement 2 4 2) = 4 ∧ Fintype.card (UrnArrangement 2 4 3) = 4 ∧
        Fintype.card (UrnArrangement 2 4 4) = 1) ∧
      (Fintype.card (UrnArrangement 2 5 2) = 8 ∧ Fintype.card (UrnArrangement 2 5 3) = 12 ∧
        Fintype.card (UrnArrangement 2 5 4) = 8 ∧ Fintype.card (UrnArrangement 2 5 5) = 1) := by
  simp_rw [card_urnArrangement_eq_mStirlingSecond (m := 2) (by omega)]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals decide

/-! ### Section 2: Succession rules and the generating tree -/

/-- Generating tree of depth `n` rooted at label `k` under the succession rule `Ω_m`: a node
labeled `k` branches into `m * (k / m)` children labeled `k` and one child labeled `k + 1`. -/
inductive GenTree (m : ℕ) : ℕ → ℕ → Type
  | leaf (k : ℕ) : GenTree m k 0
  | node {k n : ℕ} (sameChildren : Fin (m * (k / m)) → GenTree m k n)
      (succChild : GenTree m (k + 1) n) : GenTree m k (n + 1)

/-- The canonical generating tree of modulus `m`, root label `k`, and depth `n`. -/
@[expose] def canonicalGenTree (m k : ℕ) : (n : ℕ) → GenTree m k n
  | 0 => .leaf k
  | n + 1 => .node (fun _ ↦ canonicalGenTree m k n) (canonicalGenTree m (k + 1) n)

/-- Unfolding lemma for `canonicalGenTree`. -/
theorem canonicalGenTree_def (m k n : ℕ) :
    canonicalGenTree m k n =
      match n with
      | 0 => .leaf k
      | n + 1 => .node (fun _ ↦ canonicalGenTree m k n) (canonicalGenTree m (k + 1) n) := by
  cases n <;> rfl

instance instUniqueGenTree (m k n : ℕ) : Unique (GenTree m k n) where
  default := canonicalGenTree m k n
  uniq t := by
    induction n generalizing k with
    | zero => cases t; rfl
    | succ n ih =>
      cases t with | node f s =>
        rw [canonicalGenTree_def]
        exact congrArg₂ GenTree.node (funext fun i ↦ ih k (f i)) (ih (k + 1) s)

/-- The multiset of leaf labels at depth `n` of a `GenTree m k n`. -/
@[expose] def GenTree.leaves {m : ℕ} : ∀ {k n : ℕ}, GenTree m k n → Multiset ℕ
  | k, 0, .leaf _ => {k}
  | _, _ + 1, .node sameChildren succChild =>
    (∑ i : Fin (m * (_ / m)), (sameChildren i).leaves) + succChild.leaves

/-- Unfolding lemma for `GenTree.leaves`. -/
theorem GenTree.leaves_def {m k n : ℕ} (t : GenTree m k n) :
    t.leaves = match n, t with
      | 0, .leaf k => {k}
      | _ + 1, .node sameChildren succChild =>
        (∑ i : Fin (m * (_ / m)), (sameChildren i).leaves) + succChild.leaves := by
  cases t <;> rfl

@[simp] private lemma leaves_node {m k n : ℕ}
    (f : Fin (m * (k / m)) → GenTree m k n) (s : GenTree m (k + 1) n) :
    (GenTree.node f s).leaves = (∑ i, (f i).leaves) + s.leaves := rfl

/-- Number of leaves labeled `target` at depth `depth` in the generating tree rooted at `root`. -/
@[expose] def genTreeLabelCount (m root target depth : ℕ) : ℕ :=
  (canonicalGenTree m root depth).leaves.count target

/-- Unfolding lemma for `genTreeLabelCount`. -/
theorem genTreeLabelCount_def (m root target depth : ℕ) :
    genTreeLabelCount m root target depth = (canonicalGenTree m root depth).leaves.count target :=
  rfl

private def genTreeStep (m : ℕ) (S : Multiset ℕ) : Multiset ℕ :=
  S.bind (fun k ↦ Multiset.replicate (m * (k / m)) k + {k + 1})

private lemma genTreeStep_add (m : ℕ) (S T : Multiset ℕ) :
    genTreeStep m (S + T) = genTreeStep m S + genTreeStep m T := by
  simp only [genTreeStep, Multiset.add_bind, Multiset.bind_add]; ac_rfl

private lemma genTreeStep_nsmul (m c : ℕ) (S : Multiset ℕ) :
    genTreeStep m (c • S) = c • genTreeStep m S := by
  induction c with | zero => simp [genTreeStep] | succ c ih =>
    rw [succ_nsmul, genTreeStep_add, ih, ← succ_nsmul]

private lemma canonicalGenTree_leaves_succ (m k n : ℕ) :
    (canonicalGenTree m k (n + 1)).leaves = genTreeStep m (canonicalGenTree m k n).leaves := by
  induction n generalizing k with
  | zero => simp [canonicalGenTree_def, GenTree.leaves_def, genTreeStep, Finset.sum_const,
      Multiset.nsmul_singleton]
  | succ n ih =>
    have hstep : ∀ k', (canonicalGenTree m k' (n + 1)).leaves =
        (m * (k' / m)) • (canonicalGenTree m k' n).leaves +
          (canonicalGenTree m (k' + 1) n).leaves := fun k' ↦ by
      rw [canonicalGenTree_def, leaves_node, Finset.sum_const, Finset.card_fin]
    have h2 : (canonicalGenTree m k (n + 2)).leaves =
        (m * (k / m)) • (canonicalGenTree m k (n + 1)).leaves +
          (canonicalGenTree m (k + 1) (n + 1)).leaves := by
      rw [canonicalGenTree_def, leaves_node, Finset.sum_const, Finset.card_fin]
    rw [h2, ih k, ih (k + 1), ← genTreeStep_nsmul, ← genTreeStep_add]; congr 1
    exact (hstep k).symm.trans (ih k)

private lemma count_genTreeStep_zero (m : ℕ) (S : Multiset ℕ) :
    (genTreeStep m S).count 0 = 0 := by
  induction S using Multiset.induction_on with | empty => simp [genTreeStep] | cons a S ih =>
    rw [← Multiset.singleton_add, genTreeStep_add, Multiset.count_add, ih, add_zero]
    simp only [genTreeStep, Multiset.singleton_bind, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_singleton]
    split_ifs with ha <;> simp_all

private lemma count_genTreeStep_succ (m : ℕ) (S : Multiset ℕ) (k : ℕ) :
    (genTreeStep m S).count (k + 1) = m * ((k + 1) / m) * S.count (k + 1) + S.count k := by
  induction S using Multiset.induction_on with | empty => simp [genTreeStep] | cons a S ih =>
    rw [← Multiset.singleton_add, genTreeStep_add, Multiset.count_add, ih, Multiset.count_add,
      Multiset.count_add, Multiset.count_singleton, Multiset.count_singleton]
    simp only [genTreeStep, Multiset.singleton_bind, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_singleton]
    by_cases h1 : a = k + 1
    · subst h1; split_ifs <;> first | omega | ring
    · by_cases h2 : a = k
      · subst h2; split_ifs <;> first | omega | ring
      · split_ifs <;> first | omega | ring

/-- At depth `n`, the number of leaves with label `k` in `canonicalGenTree m 0 n` equals
`mStirlingSecond m n k` for all `m n k : ℕ`. -/
theorem genTreeLabelCount_zero_eq_mStirlingSecond (m n k : ℕ) :
    genTreeLabelCount m 0 k n = mStirlingSecond m n k := by
  rw [genTreeLabelCount_def]
  induction n generalizing k with
  | zero => simp [canonicalGenTree_def, GenTree.leaves_def, Multiset.count_singleton,
      mStirlingSecond_zero_left, eq_comm (a := k)]
  | succ n ih =>
    rw [canonicalGenTree_leaves_succ]; cases k with
    | zero => rw [count_genTreeStep_zero, mStirlingSecond_succ_zero]
    | succ k => rw [count_genTreeStep_succ, mStirlingSecond_succ_succ, ih (k + 1), ih k]

/-- For every generating tree `t : GenTree m 0 n`, the multiplicity of label `k` in `t.leaves`
equals `mStirlingSecond m n k`. -/
theorem card_leaves_genTree_eq_mStirlingSecond_count (m n k : ℕ) (t : GenTree m 0 n) :
    t.leaves.count k = mStirlingSecond m n k := by
  rw [Subsingleton.elim t (canonicalGenTree m 0 n)]
  exact genTreeLabelCount_zero_eq_mStirlingSecond m n k

private lemma mem_leaves_le {m k n x : ℕ} (t : GenTree m k n) (hx : x ∈ t.leaves) : x ≤ k + n := by
  induction n generalizing k with
  | zero => cases t with | leaf _ => rw [GenTree.leaves_def, Multiset.mem_singleton] at hx; omega
  | succ n ih => cases t with | node sameChildren succChild =>
    rw [leaves_node, Multiset.mem_add] at hx; rcases hx with hx1 | hx2
    · rw [Multiset.mem_sum] at hx1; obtain ⟨i, -, hxi⟩ := hx1
      exact le_trans (ih (sameChildren i) hxi) (by omega)
    · exact le_trans (ih succChild hx2) (by omega)

/-- For `1 ≤ m`, the total number of leaves at depth `n` of any `GenTree m 0 n` equals `mBell m n`.
-/
theorem card_leaves_genTree_eq_mBell {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (t : GenTree m 0 n) :
    t.leaves.card = mBell m n := by
  have hsub : t.leaves.toFinset ⊆ Finset.range (n + 1) := fun x hx ↦
    Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using mem_leaves_le t (Multiset.mem_toFinset.mp hx)))
  have hcard : t.leaves.card = ∑ k ∈ Finset.range (n + 1), t.leaves.count k := by
    conv_lhs => rw [← Multiset.toFinset_sum_count_eq t.leaves]
    refine Finset.sum_subset hsub fun x _ hnx ↦
      Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnx)
  rw [hcard]; simp_rw [card_leaves_genTree_eq_mStirlingSecond_count m n]
  exact sum_mStirlingSecond_eq_mBell hm n

/-- Concrete verification of levels `0..5` of the `m = 2` generating tree. -/
theorem genTree_two_levels_le_five :
    ((canonicalGenTree 2 0 0).leaves = {0}) ∧
      ((canonicalGenTree 2 0 1).leaves = {1}) ∧
      ((canonicalGenTree 2 0 2).leaves = {2}) ∧
      ((canonicalGenTree 2 0 3).leaves = Multiset.replicate 2 2 + {3}) ∧
      ((canonicalGenTree 2 0 4).leaves =
        Multiset.replicate 4 2 + Multiset.replicate 4 3 + {4}) ∧
      ((canonicalGenTree 2 0 5).leaves =
        Multiset.replicate 8 2 + Multiset.replicate 12 3 + Multiset.replicate 8 4 + {5}) := by
  have h0 : (canonicalGenTree 2 0 0).leaves = {0} := rfl
  have h1 : (canonicalGenTree 2 0 1).leaves = {1} := by
    rw [canonicalGenTree_leaves_succ, h0]; decide
  have h2 : (canonicalGenTree 2 0 2).leaves = {2} := by
    rw [canonicalGenTree_leaves_succ, h1]; decide
  have h3 : (canonicalGenTree 2 0 3).leaves = Multiset.replicate 2 2 + {3} := by
    rw [canonicalGenTree_leaves_succ, h2]; decide
  have h4 : (canonicalGenTree 2 0 4).leaves =
      Multiset.replicate 4 2 + Multiset.replicate 4 3 + {4} := by
    rw [canonicalGenTree_leaves_succ, h3]; decide
  have h5 : (canonicalGenTree 2 0 5).leaves =
      Multiset.replicate 8 2 + Multiset.replicate 12 3 + Multiset.replicate 8 4 + {5} := by
    rw [canonicalGenTree_leaves_succ, h4]; decide
  exact ⟨h0, h1, h2, h3, h4, h5⟩

end Papers.arxiv_2608_12011
