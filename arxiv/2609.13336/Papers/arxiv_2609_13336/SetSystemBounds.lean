module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth, "NOC NOC,
   who's there? Clustering systems of tree-child and normal networks", arXiv:2609.13336,
   https://arxiv.org/abs/2609.13336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth,
"NOC NOC, who's there? Clustering systems of tree-child and normal networks",
arXiv:2609.13336 (v1), https://arxiv.org/abs/2609.13336.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.13336/README.md.
-/

public import Papers.arxiv_2609_13336.SetSystemDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Extremal Bounds, Structural Properties, and Minimum Set Cover for NOC Systems (`arXiv:2609.13336`)

This module formalizes the sharp quadratic cardinality bound on NOC set systems, its extremal
realization, hereditary closure, laminar and hierarchy subclasses, order-theoretic poset
visibility, and the tractability of Minimum Set Cover on NOC set systems from Section 3 and
Section 5 of Anna Lindeberg and Marc Hellmuth, *"NOC NOC, who's there? Clustering systems of
tree-child and normal networks"* (`arXiv:2609.13336v1`).

## Main declarations

* `Papers.«arxiv-2609.13336».card_filter_card_eq_le_of_hasNOCProperty`,
  `Papers.«arxiv-2609.13336».card_le_of_hasNOCProperty`,
  `Papers.«arxiv-2609.13336».extremalNOCMember`,
  `Papers.«arxiv-2609.13336».extremalNOCSystem`,
  `Papers.«arxiv-2609.13336».hasNOCProperty_extremalNOCSystem`,
  `Papers.«arxiv-2609.13336».card_extremalNOCSystem`,
  `Papers.«arxiv-2609.13336».isClusteringSystem_extremalNOCSystem`,
  `Papers.«arxiv-2609.13336».exists_isSetSystem_hasNOCProperty_card_eq`,
  `Papers.«arxiv-2609.13336».exists_isClusteringSystem_hasNOCProperty_card_eq`:
  the sharp `n * (n + 1) / 2` bound on NOC set systems and its extremal realization.
* `Papers.«arxiv-2609.13336».HasNOCProperty.mono`,
  `Papers.«arxiv-2609.13336».IsLaminar.hasNOCProperty`,
  `Papers.«arxiv-2609.13336».IsHierarchy.hasNOCProperty`,
  `Papers.«arxiv-2609.13336».not_isLaminar_extremalNOCSystem_three`:
  hereditary closure and strict generalization of laminar families and hierarchies.
* `Papers.«arxiv-2609.13336».isPosetVisible_subtype_iff_isInclusionVisible`:
  equivalence of order-theoretic poset visibility and inclusion-visibility on clustering systems.
* `Papers.«arxiv-2609.13336».IsInclusionMinimalSetCover.hasNOCProperty`,
  `Papers.«arxiv-2609.13336».IsMinimumSetCover.isInclusionMinimalSetCover`,
  `Papers.«arxiv-2609.13336».IsMinimumSetCover.hasNOCProperty`,
  `Papers.«arxiv-2609.13336».isSetCover_maximalMembers`,
  `Papers.«arxiv-2609.13336».isMinimumSetCover_maximalMembers_of_hasNOCProperty`,
  `Papers.«arxiv-2609.13336».isMinimumSetCover_of_eq_maximalMembers_of_hasNOCProperty`:
  Minimum Set Cover characterization on NOC set systems.

## Source correspondence

`main.tex` (`arXiv:2609.13336v1`):

* Section 3 (Lemma 3, lines 321–349):
  `card_filter_card_eq_le_of_hasNOCProperty`, `card_le_of_hasNOCProperty`,
  `extremalNOCMember`, `extremalNOCSystem`, `card_extremalNOCMember`,
  `isInclusionVisibleWitness_extremalNOCMember`, `hasNOCProperty_extremalNOCSystem`,
  `card_extremalNOCSystem`, `isClusteringSystem_extremalNOCSystem`,
  `exists_hasNOCProperty_card_eq`, `exists_isSetSystem_hasNOCProperty_card_eq`,
  `exists_isClusteringSystem_hasNOCProperty_card_eq`.
* Section 5 (lines 588–658, Proposition 10):
  `HasNOCProperty.mono`, `IsLaminar.hasNOCProperty`, `IsHierarchy.hasNOCProperty`,
  `not_isLaminar_extremalNOCSystem_three`, `isPosetVisible_subtype_iff_isInclusionVisible`,
  `isSetCover_maximalMembers`, `IsInclusionMinimalSetCover.hasNOCProperty`,
  `IsMinimumSetCover.isInclusionMinimalSetCover`, `IsMinimumSetCover.hasNOCProperty`,
  `isMinimumSetCover_maximalMembers_of_hasNOCProperty`,
  `isMinimumSetCover_of_eq_maximalMembers_of_hasNOCProperty`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13336

open Finset Function

/-! ### 1. Sharp quadratic size bound and extremal NOC family -/

section ExtremalBound

private lemma sum_succ_div_two (n : ℕ) :
    n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 1 + 1) / 2 := by
  have hdiv1 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have hdiv2 : 2 ∣ (n + 1) * (n + 1 + 1) := (Nat.even_mul_succ_self (n + 1)).two_dvd
  apply Nat.eq_of_mul_eq_mul_left Nat.two_pos
  rw [Nat.mul_add, Nat.mul_div_cancel' hdiv1, Nat.mul_div_cancel' hdiv2, Nat.mul_comm 2 (n + 1),
    Nat.mul_comm n (n + 1), ← Nat.mul_add]

private lemma sum_Icc_one_sub (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (n + 1 - k) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) =
        insert 1 ((Finset.Icc 1 n).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
    rw [hIcc, Finset.sum_insert, Finset.sum_map]
    · simp only [Function.Embedding.coeFn_mk]
      have hterm : ∀ k ∈ Finset.Icc 1 n, (n + 1 + 1 - (k + 1)) = n + 1 - k := by
        intro k _
        omega
      rw [Finset.sum_congr rfl hterm, ih, Nat.add_comm]
      simpa using sum_succ_div_two n
    · simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro k _
      omega

variable {X : Type*}

/-- Layer cardinality bound: in a NOC set system on a finite ground type `X`, the number of
members of cardinality `k ≥ 1` is at most `Fintype.card X + 1 - k`. -/
theorem card_filter_card_eq_le_of_hasNOCProperty [Fintype X] {ℭ : Finset (Finset X)}
    (h : HasNOCProperty ℭ) {k : ℕ} (hk : 1 ≤ k) :
    (ℭ.filter (fun S ↦ S.card = k)).card ≤ Fintype.card X + 1 - k := by
  classical
  set L : Finset (Finset X) := ℭ.filter (fun S ↦ S.card = k)
  by_cases hL : L.Nonempty
  · obtain ⟨S₁, hS₁L⟩ := hL
    have hex : ∀ S : {S // S ∈ L}, ∃ x : X, IsNOCWitness ℭ S.1 x := by
      rintro ⟨S, hSL⟩
      exact isNOCIn_iff_exists_isNOCWitness.mp (h S (Finset.mem_filter.mp hSL).1)
    choose w hw using hex
    let W : Finset X := L.attach.image w
    have hw_inj : ∀ S T : {S // S ∈ L}, w S = w T → S = T := by
      intro S T hEq
      by_contra hne
      have hST_ne : S.1 ≠ T.1 := fun hval ↦ hne (Subtype.ext hval)
      have hS_mem := Finset.mem_filter.mp S.2
      have hT_mem := Finset.mem_filter.mp T.2
      have hOv : Overlaps T.1 S.1 :=
        overlaps_of_mem_of_card_eq_of_ne
          (hEq ▸ (hw T).1) (hw S).1 (hT_mem.2.trans hS_mem.2.symm) hST_ne.symm
      exact (isNOCWitness_iff.mp (hw S)).2 T.1 hT_mem.1 hOv (hEq ▸ (hw T).1)
    have hW_card : W.card = L.card := by
      rw [Finset.card_image_of_injective L.attach hw_inj, Finset.card_attach]
    let S₁' : {S // S ∈ L} := ⟨S₁, hS₁L⟩
    let R : Finset X := S₁.erase (w S₁')
    have hR_card : R.card = k - 1 := by
      rw [Finset.card_erase_of_mem (hw S₁').1, (Finset.mem_filter.mp hS₁L).2]
    have hdisj : Disjoint W R := by
      rw [Finset.disjoint_left]
      intro y hyW hyR
      obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hyW
      obtain ⟨hy_ne, hyS₁⟩ := Finset.mem_erase.mp hyR
      have hST_ne : S.1 ≠ S₁ := by
        intro hval
        apply hy_ne
        exact congrArg w (Subtype.ext hval)
      have hS_mem := Finset.mem_filter.mp S.2
      have hS₁_mem := Finset.mem_filter.mp hS₁L
      have hOv : Overlaps S₁ S.1 :=
        overlaps_of_mem_of_card_eq_of_ne
          hyS₁ (hw S).1 (hS₁_mem.2.trans hS_mem.2.symm) hST_ne.symm
      exact (isNOCWitness_iff.mp (hw S)).2 S₁ hS₁_mem.1 hOv hyS₁
    have hcard_union : L.card + (k - 1) ≤ Fintype.card X := by
      calc
        L.card + (k - 1) = W.card + R.card := by rw [hW_card, hR_card]
        _ = (W ∪ R).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ Fintype.card X := Finset.card_le_univ (W ∪ R)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hL, Finset.card_empty]
    exact Nat.zero_le _

/-- Every set system with the NOC property on an `n`-element ground type has at most
`n * (n + 1) / 2` members. -/
theorem card_le_of_hasNOCProperty [Fintype X] {ℭ : Finset (Finset X)} (h : HasNOCProperty ℭ) :
    ℭ.card ≤ Fintype.card X * (Fintype.card X + 1) / 2 := by
  classical
  have hmaps : ∀ S ∈ ℭ, S.card ∈ Finset.Icc 1 (Fintype.card X) := by
    intro S hS
    rw [Finset.mem_Icc]
    exact ⟨(h.nonempty_of_mem hS).card_pos, Finset.card_le_univ S⟩
  calc
    ℭ.card = ∑ k ∈ Finset.Icc 1 (Fintype.card X), (ℭ.filter (fun S ↦ S.card = k)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card X), (Fintype.card X + 1 - k) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact card_filter_card_eq_le_of_hasNOCProperty h (Finset.mem_Icc.mp hk).1
    _ = Fintype.card X * (Fintype.card X + 1) / 2 := sum_Icc_one_sub (Fintype.card X)

/-- Member `{0, ..., k - 1} ∪ {j}` of the extremal NOC family on `Fin n`. -/
def extremalNOCMember (n : ℕ) (k j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i < k) ∪ {j}

/-- Definitional unfolding of `extremalNOCMember`. -/
lemma extremalNOCMember_def (n : ℕ) (k j : Fin n) :
    extremalNOCMember n k j = Finset.univ.filter (fun i : Fin n ↦ i < k) ∪ {j} := rfl

/-- Membership characterization for `extremalNOCMember`. -/
@[simp, grind =]
theorem mem_extremalNOCMember {n : ℕ} {k j i : Fin n} :
    i ∈ extremalNOCMember n k j ↔ i < k ∨ i = j := by
  simp [extremalNOCMember, or_comm]

/-- The extremal NOC set system on `Fin n`, consisting of `{0, ..., k - 1} ∪ {j}` for
`k ≤ j`. -/
def extremalNOCSystem (n : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2)).image
    (fun p ↦ extremalNOCMember n p.1 p.2)

/-- Definitional unfolding of `extremalNOCSystem`. -/
lemma extremalNOCSystem_def (n : ℕ) :
    extremalNOCSystem n =
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2)).image
        (fun p ↦ extremalNOCMember n p.1 p.2) := rfl

/-- Membership characterization for `extremalNOCSystem`. -/
@[simp, grind =]
theorem mem_extremalNOCSystem {n : ℕ} {C : Finset (Fin n)} :
    C ∈ extremalNOCSystem n ↔ ∃ k j : Fin n, k ≤ j ∧ extremalNOCMember n k j = C := by
  simp [extremalNOCSystem]

private lemma card_filter_lt_fin (n : ℕ) (k : Fin n) :
    (Finset.univ.filter (fun i : Fin n ↦ i < k)).card = k.val := by
  have himg : (Finset.univ.filter (fun i : Fin n ↦ i < k)).image Fin.val =
      Finset.range k.val := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.lt_def]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro ha
      refine ⟨⟨a, ha.trans k.isLt⟩, ha, rfl⟩
  rw [← Finset.card_range k.val, ← himg, Finset.card_image_of_injective _ Fin.val_injective]

private lemma card_filter_le_fin (n : ℕ) (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n ↦ i ≤ j)).card = j.val + 1 := by
  have himg : (Finset.univ.filter (fun i : Fin n ↦ i ≤ j)).image Fin.val =
      Finset.range (j.val + 1) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.le_def]
    constructor
    · rintro ⟨b, hb, rfl⟩
      omega
    · intro ha
      refine ⟨⟨a, by omega⟩, ?_, rfl⟩
      have hval : (⟨a, by omega⟩ : Fin n).val = a := rfl
      rw [hval]
      omega
  rw [← Finset.card_range (j.val + 1), ← himg, Finset.card_image_of_injective _ Fin.val_injective]

/-- Cardinality of `extremalNOCMember n k j` when `k ≤ j`. -/
theorem card_extremalNOCMember {n : ℕ} {k j : Fin n} (hkj : k ≤ j) :
    (extremalNOCMember n k j).card = k.val + 1 := by
  rw [extremalNOCMember_def, Finset.union_comm, Finset.singleton_union,
    Finset.card_insert_of_notMem, card_filter_lt_fin]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  exact hkj

/-- For `k ≤ j`, `j` is an inclusion-visible witness for `extremalNOCMember n k j` in
`extremalNOCSystem n`. -/
theorem isInclusionVisibleWitness_extremalNOCMember {n : ℕ} {k j : Fin n} (hkj : k ≤ j) :
    IsInclusionVisibleWitness (extremalNOCSystem n) (extremalNOCMember n k j) j := by
  refine ⟨by simp, fun D hD hjD ↦ ?_⟩
  obtain ⟨k', j', hk'j', rfl⟩ := mem_extremalNOCSystem.mp hD
  by_cases hj : j = j'
  · subst hj
    rcases le_total k' k with hkk | hkk
    · left
      intro x hx
      rcases mem_extremalNOCMember.mp hx with hxk' | rfl
      · exact mem_extremalNOCMember.mpr (Or.inl (hxk'.trans_le hkk))
      · exact mem_extremalNOCMember.mpr (Or.inr rfl)
    · right
      intro x hx
      rcases mem_extremalNOCMember.mp hx with hxk | rfl
      · exact mem_extremalNOCMember.mpr (Or.inl (hxk.trans_le hkk))
      · exact mem_extremalNOCMember.mpr (Or.inr rfl)
  · have hjk' : j < k' := by
      rcases mem_extremalNOCMember.mp hjD with hlt | heq
      · exact hlt
      · exact False.elim (hj heq)
    have hkk' : k < k' := hkj.trans_lt hjk'
    right
    intro x hx
    rcases mem_extremalNOCMember.mp hx with hxk | rfl
    · exact mem_extremalNOCMember.mpr (Or.inl (hxk.trans hkk'))
    · exact mem_extremalNOCMember.mpr (Or.inl hjk')

/-- The extremal family `extremalNOCSystem n` satisfies the NOC property. -/
theorem hasNOCProperty_extremalNOCSystem (n : ℕ) : HasNOCProperty (extremalNOCSystem n) := by
  rw [← forall_isInclusionVisible_iff_hasNOCProperty]
  intro C hC
  obtain ⟨k, j, hkj, rfl⟩ := mem_extremalNOCSystem.mp hC
  exact ⟨j, isInclusionVisibleWitness_extremalNOCMember hkj⟩

/-- The extremal family `extremalNOCSystem n` has cardinality `n * (n + 1) / 2`. -/
theorem card_extremalNOCSystem (n : ℕ) : (extremalNOCSystem n).card = n * (n + 1) / 2 := by
  let S : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2)
  have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ extremalNOCMember n p.1 p.2) S := by
    rintro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ hEq
    have h1 : k₁ ≤ j₁ := (Finset.mem_filter.mp hp₁).2
    have h2 : k₂ ≤ j₂ := (Finset.mem_filter.mp hp₂).2
    have hk_eq : k₁ = k₂ := by
      have hc := congrArg Finset.card hEq
      rw [card_extremalNOCMember h1, card_extremalNOCMember h2] at hc
      exact Fin.ext (Nat.succ.inj hc)
    subst hk_eq
    have hj_mem : j₁ ∈ extremalNOCMember n k₁ j₂ := by
      dsimp only at hEq
      rw [← hEq]
      simp
    rcases mem_extremalNOCMember.mp hj_mem with hlt | rfl
    · exact False.elim ((not_lt_of_ge h1) hlt)
    · rfl
  have hS_card : S.card = n * (n + 1) / 2 := by
    let fib (j : Fin n) : Finset (Fin n × Fin n) :=
      (Finset.univ.filter (fun k : Fin n ↦ k ≤ j)).map
        ⟨fun k ↦ (k, j), fun a b hab ↦ (Prod.ext_iff.mp hab).1⟩
    have hpart : S = (Finset.univ : Finset (Fin n)).biUnion fib := by
      ext ⟨k, j⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fib,
        Finset.mem_map]
      constructor
      · intro hkj
        exact ⟨j, k, hkj, rfl⟩
      · rintro ⟨j', k', hkj', heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        exact hkj'
    have hdisj : ∀ j₁ ∈ (Finset.univ : Finset (Fin n)), ∀ j₂ ∈ (Finset.univ : Finset (Fin n)),
        j₁ ≠ j₂ → Disjoint (fib j₁) (fib j₂) := by
      intro j₁ _ j₂ _ hne
      rw [Finset.disjoint_left]
      rintro ⟨k, j⟩ h₁ h₂
      simp only [fib, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      obtain ⟨k₁, -, hkj₁⟩ := h₁
      obtain ⟨k₂, -, hkj₂⟩ := h₂
      exact hne ((Prod.ext_iff.mp hkj₁).2.trans (Prod.ext_iff.mp hkj₂).2.symm)
    rw [hpart, Finset.card_biUnion hdisj]
    have hfib_card : ∀ j : Fin n, (fib j).card = j.val + 1 := by
      intro j
      simp [fib, card_filter_le_fin]
    simp_rw [hfib_card]
    clear hpart hdisj hfib_card S hinj fib
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      exact sum_succ_div_two n
  rw [extremalNOCSystem_def, Finset.card_image_of_injOn hinj, hS_card]

/-- For `n ≠ 0`, `extremalNOCSystem n` is a clustering system on `Fin n`. -/
theorem isClusteringSystem_extremalNOCSystem {n : ℕ} [NeZero n] :
    IsClusteringSystem (extremalNOCSystem n) := by
  refine ⟨?_, (hasNOCProperty_extremalNOCSystem n).empty_notMem, fun x ↦ ?_⟩
  · have hpos : 0 < n := NeZero.pos n
    let m : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
    refine mem_extremalNOCSystem.mpr ⟨m, m, le_rfl, ?_⟩
    ext i
    simp only [mem_extremalNOCMember, Finset.mem_univ, iff_true, Fin.lt_def, Fin.ext_iff]
    have hm : m.val = n - 1 := rfl
    have hi : i.val < n := i.isLt
    omega
  · let z : Fin n := ⟨0, NeZero.pos n⟩
    refine mem_extremalNOCSystem.mpr ⟨z, x, ?_, ?_⟩
    · simp [z]
    · ext i
      simp only [mem_extremalNOCMember, Fin.lt_def, Finset.mem_singleton, z]
      exact ⟨fun h ↦ h.resolve_left (Nat.not_lt_zero _), fun h ↦ Or.inr h⟩

private lemma overlaps_map_equiv {α β : Type*} (e : α ≃ β) (A B : Finset α) :
    Overlaps (Equiv.finsetCongr e A) (Equiv.finsetCongr e B) ↔ Overlaps A B := by
  simp only [overlaps_iff, Equiv.finsetCongr_apply, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨y, ⟨x, hxA, rfl⟩, ⟨x', hxB, hEq⟩⟩, hAB, hBA⟩
    have hx' : x' = x := e.injective hEq
    refine ⟨⟨x, hxA, hx' ▸ hxB⟩, ?_, ?_⟩
    · intro hsub
      apply hAB
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_map.mpr ⟨a, hsub ha, rfl⟩
    · intro hsub
      apply hBA
      intro z hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_map.mpr ⟨b, hsub hb, rfl⟩
  · rintro ⟨⟨x, hxA, hxB⟩, hAB, hBA⟩
    refine ⟨⟨e x, ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩, ?_, ?_⟩
    · intro hsub
      apply hAB
      intro a ha
      obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp (hsub (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
      exact (e.injective hEq) ▸ hb
    · intro hsub
      apply hBA
      intro b hb
      obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp (hsub (Finset.mem_map.mpr ⟨b, hb, rfl⟩))
      exact (e.injective hEq) ▸ ha

private lemma hasNOCProperty_map_equiv {α β : Type*} (e : α ≃ β) (ℭ : Finset (Finset α))
    (h : HasNOCProperty ℭ) :
    HasNOCProperty (ℭ.map (Equiv.finsetCongr e).toEmbedding) := by
  intro C hC
  rw [Finset.mem_map] at hC
  obtain ⟨A, hA, rfl⟩ := hC
  rw [isNOCIn_iff_exists_isNOCWitness]
  obtain ⟨x, hxA, hx⟩ := isNOCIn_iff_exists_isNOCWitness.mp (h A hA)
  refine ⟨e x, ?_⟩
  rw [isNOCWitness_iff]
  refine ⟨?_, ?_⟩
  · simp [Equiv.finsetCongr_apply, hxA]
  · intro D hD hOv hxD
    rw [Finset.mem_map] at hD
    obtain ⟨B, hB, rfl⟩ := hD
    have hOvAB : Overlaps B A := (overlaps_map_equiv e B A).mp hOv
    have hxB : x ∈ B := by
      simpa [Equiv.finsetCongr_apply] using hxD
    exact (isNOCWitness_iff.mp ⟨hxA, by simpa using hx⟩).2 B hB hOvAB hxB

/-- Sharpness of the quadratic bound: every finite type `X` admits a NOC family of cardinality
`Fintype.card X * (Fintype.card X + 1) / 2`. -/
theorem exists_hasNOCProperty_card_eq [Fintype X] :
    ∃ ℭ : Finset (Finset X),
      HasNOCProperty ℭ ∧ ℭ.card = Fintype.card X * (Fintype.card X + 1) / 2 := by
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  refine ⟨(extremalNOCSystem (Fintype.card X)).map (Equiv.finsetCongr e).toEmbedding, ?_, ?_⟩
  · exact hasNOCProperty_map_equiv e _ (hasNOCProperty_extremalNOCSystem (Fintype.card X))
  · rw [Finset.card_map, card_extremalNOCSystem]

/-- Sharpness for clustering systems: every nonempty finite type `X` admits a clustering system
with the NOC property of cardinality `Fintype.card X * (Fintype.card X + 1) / 2`. -/
theorem exists_isClusteringSystem_hasNOCProperty_card_eq [Fintype X] [Nonempty X] :
    ∃ ℭ : Finset (Finset X),
      IsClusteringSystem ℭ ∧ HasNOCProperty ℭ ∧
        ℭ.card = Fintype.card X * (Fintype.card X + 1) / 2 := by
  have : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let ℭ : Finset (Finset X) :=
    (extremalNOCSystem (Fintype.card X)).map (Equiv.finsetCongr e).toEmbedding
  have hclust := isClusteringSystem_extremalNOCSystem (n := Fintype.card X)
  refine ⟨ℭ, ?_, hasNOCProperty_map_equiv e _ (hasNOCProperty_extremalNOCSystem _), ?_⟩
  · refine ⟨?_, ?_, fun x ↦ ?_⟩
    · refine Finset.mem_map.mpr ⟨Finset.univ, hclust.univ_mem, ?_⟩
      ext y
      simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, Finset.mem_map, Finset.mem_univ,
        true_and]
      exact iff_true_intro ⟨e.symm y, e.apply_symm_apply y⟩
    · intro h0
      rw [Finset.mem_map] at h0
      obtain ⟨A, hA, hA0⟩ := h0
      have hAe : A = ∅ := (Equiv.finsetCongr e).injective (by simpa using hA0)
      exact hclust.empty_notMem (hAe ▸ hA)
    · refine Finset.mem_map.mpr ⟨{e.symm x}, hclust.singleton_mem (e.symm x), ?_⟩
      ext y
      simp [Equiv.finsetCongr_apply]
  · rw [Finset.card_map, card_extremalNOCSystem]

/-- Sharpness for nonempty set systems: every nonempty finite type `X` admits a nonempty set system
with the NOC property of cardinality `Fintype.card X * (Fintype.card X + 1) / 2`. -/
theorem exists_isSetSystem_hasNOCProperty_card_eq [Fintype X] [Nonempty X] :
    ∃ ℭ : Finset (Finset X),
      IsSetSystem ℭ ∧ HasNOCProperty ℭ ∧
        ℭ.card = Fintype.card X * (Fintype.card X + 1) / 2 :=
  let ⟨ℭ, hℭ, hnoc, hcard⟩ := exists_isClusteringSystem_hasNOCProperty_card_eq (X := X)
  ⟨ℭ, hℭ.isSetSystem, hnoc, hcard⟩

end ExtremalBound

/-! ### 2. Hereditary closure, laminar systems, poset visibility, and Minimum Set Cover -/

section SectionFive

section HereditaryAndLaminar

variable {X : Type*}

/-- The NOC property is hereditary: every subfamily of a NOC set system also has the NOC
property. -/
theorem HasNOCProperty.mono {ℭ ℭ' : Finset (Finset X)} (hsub : ℭ' ⊆ ℭ)
    (h : HasNOCProperty ℭ) : HasNOCProperty ℭ' := by
  intro C hC' hcov
  exact h C (hsub hC') (hcov.trans (overlapUnion_mono hsub C))

/-- Every laminar set system not containing `∅` has the NOC property. -/
theorem IsLaminar.hasNOCProperty {ℭ : Finset (Finset X)} (hlam : IsLaminar ℭ) (hne : ∅ ∉ ℭ) :
    HasNOCProperty ℭ := by
  intro C hC
  have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hne (h0 ▸ hC)
  obtain ⟨x, hxC⟩ := hCne
  rw [isNOCIn_iff_exists_isNOCWitness]
  refine ⟨x, ?_⟩
  rw [isNOCWitness_iff]
  exact ⟨hxC, fun D hD hOv _ ↦ hlam D hD C hC hOv⟩

/-- Every hierarchy has the NOC property. -/
theorem IsHierarchy.hasNOCProperty [Fintype X] {ℭ : Finset (Finset X)} (h : IsHierarchy ℭ) :
    HasNOCProperty ℭ :=
  h.isLaminar.hasNOCProperty h.isClusteringSystem.empty_notMem

/-- The extremal NOC clustering system on `Fin 3` is not laminar, showing that the NOC property
strictly generalizes laminar set systems and hierarchies. -/
theorem not_isLaminar_extremalNOCSystem_three : ¬ IsLaminar (extremalNOCSystem 3) := by
  intro hlam
  let A := extremalNOCMember 3 1 1
  let B := extremalNOCMember 3 1 2
  have hA : A ∈ extremalNOCSystem 3 := mem_extremalNOCSystem.mpr ⟨1, 1, le_rfl, rfl⟩
  have hB : B ∈ extremalNOCSystem 3 := mem_extremalNOCSystem.mpr ⟨1, 2, by decide, rfl⟩
  have hOv : Overlaps A B := by
    refine ⟨⟨0, by simp [A], by simp [B]⟩, ?_, ?_⟩
    · intro hAB
      have h1 : (1 : Fin 3) ∈ B := hAB (by simp [A])
      simp [B] at h1
    · intro hBA
      have h2 : (2 : Fin 3) ∈ A := hBA (by simp [B])
      simp [A] at h2
  exact hlam A hA B hB hOv

end HereditaryAndLaminar

section PosetVisibility

/-- For a clustering system `ℭ`, poset visibility of a cluster `C` in the inclusion poset
`{S : Finset X // S ∈ ℭ}` coincides with inclusion-visibility of `C.1` in `ℭ`. -/
theorem isPosetVisible_subtype_iff_isInclusionVisible {X : Type*} [Fintype X]
    {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) (C : {S : Finset X // S ∈ ℭ}) :
    IsPosetVisible C ↔ IsInclusionVisible ℭ C.1 := by
  constructor
  · rintro ⟨A, hAC, hAmin, hcomp⟩
    obtain ⟨x, hxA⟩ := hℭ.nonempty_of_mem A.2
    have hAx : A.1 = {x} := by
      let Sx : {S : Finset X // S ∈ ℭ} := ⟨{x}, hℭ.singleton_mem x⟩
      have hSx_le : Sx ≤ A := Finset.singleton_subset_iff.mpr hxA
      have hA_le : A ≤ Sx := hAmin.le_of_le trivial hSx_le
      exact Finset.Subset.antisymm hA_le hSx_le
    refine ⟨x, ?_, fun D hD hxD ↦ ?_⟩
    · exact hAC (hAx ▸ Finset.mem_singleton_self x)
    · have hAxD : A ≤ ⟨D, hD⟩ := by
        change A.1 ⊆ D
        rw [hAx, Finset.singleton_subset_iff]
        exact hxD
      exact hcomp ⟨D, hD⟩ hAxD
  · rintro ⟨x, hxC, hx⟩
    let Sx : {S : Finset X // S ∈ ℭ} := ⟨{x}, hℭ.singleton_mem x⟩
    refine ⟨Sx, Finset.singleton_subset_iff.mpr hxC, ⟨trivial, ?_⟩, fun z hz ↦ ?_⟩
    · rintro Y - hYSx
      obtain ⟨y, hyY⟩ := hℭ.nonempty_of_mem Y.2
      have hy_eq : y = x := Finset.mem_singleton.mp (hYSx hyY)
      exact Finset.singleton_subset_iff.mpr (hy_eq ▸ hyY)
    · exact hx z.1 z.2 (Finset.singleton_subset_iff.mp hz)

end PosetVisibility

section SetCover

variable {X : Type*}

/-- Every inclusion-minimal set cover has the NOC property. -/
theorem IsInclusionMinimalSetCover.hasNOCProperty {ℭ 𝔗 : Finset (Finset X)}
    (h : IsInclusionMinimalSetCover ℭ 𝔗) : HasNOCProperty 𝔗 := by
  classical
  intro T hT
  have hnot_cov : ¬ IsSetCover ℭ (𝔗.erase T) := by
    intro hcov
    have her : 𝔗.erase T = 𝔗 := h.2 (𝔗.erase T) (Finset.erase_subset T 𝔗) hcov
    rw [← her] at hT
    exact Finset.notMem_erase T 𝔗 hT
  have hsub : 𝔗.erase T ⊆ ℭ := (Finset.erase_subset T 𝔗).trans h.1.1
  have hex : ∃ x : X, ∀ S ∈ 𝔗.erase T, x ∉ S := by
    by_contra hforall
    push Not at hforall
    exact hnot_cov ⟨hsub, hforall⟩
  obtain ⟨x, hx⟩ := hex
  obtain ⟨S₀, hS₀, hxS₀⟩ := h.1.2 x
  have hS₀_eq : S₀ = T := by
    by_contra hne
    exact hx S₀ (Finset.mem_erase.mpr ⟨hne, hS₀⟩) hxS₀
  rw [isNOCIn_iff_exists_isNOCWitness]
  refine ⟨x, ?_⟩
  rw [isNOCWitness_iff]
  refine ⟨hS₀_eq ▸ hxS₀, fun D hD hOv ↦ ?_⟩
  have hDT_ne : D ≠ T := fun hEq ↦ not_overlaps_self T (hEq ▸ hOv)
  exact hx D (Finset.mem_erase.mpr ⟨hDT_ne, hD⟩)

/-- Every minimum set cover is an inclusion-minimal set cover. -/
theorem IsMinimumSetCover.isInclusionMinimalSetCover {ℭ 𝔗 : Finset (Finset X)}
    (h : IsMinimumSetCover ℭ 𝔗) : IsInclusionMinimalSetCover ℭ 𝔗 :=
  ⟨h.1, fun 𝔗' hsub hcov' ↦ Finset.eq_of_subset_of_card_le hsub (h.2 𝔗' hcov')⟩

/-- Every minimum set cover has the NOC property. -/
theorem IsMinimumSetCover.hasNOCProperty {ℭ 𝔗 : Finset (Finset X)}
    (h : IsMinimumSetCover ℭ 𝔗) : HasNOCProperty 𝔗 :=
  h.isInclusionMinimalSetCover.hasNOCProperty

/-- If `ℭ` covers `X`, then the inclusion-maximal members of `ℭ` form a set cover of `X`. -/
theorem isSetCover_maximalMembers {ℭ : Finset (Finset X)} (hcov : IsSetCover ℭ ℭ) :
    IsSetCover ℭ (maximalMembers ℭ) := by
  classical
  refine ⟨fun T hT ↦ (mem_maximalMembers.mp hT).1, fun x ↦ ?_⟩
  obtain ⟨S, hS, hxS⟩ := hcov.2 x
  let upS : Finset (Finset X) := ℭ.filter (fun T ↦ S ⊆ T)
  have hupS : upS.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hS, Subset.rfl⟩⟩
  obtain ⟨T, hTup, hTmax⟩ := Finset.exists_max_image upS Finset.card hupS
  obtain ⟨hTℭ, hST⟩ := Finset.mem_filter.mp hTup
  refine ⟨T, mem_maximalMembers.mpr ⟨hTℭ, fun U hU hTU ↦ ?_⟩, hST hxS⟩
  have hUup : U ∈ upS := Finset.mem_filter.mpr ⟨hU, hST.trans hTU⟩
  exact (Finset.eq_of_subset_of_card_le hTU (hTmax U hUup)).symm

/-- If `ℭ` covers `X` and has the NOC property, then `maximalMembers ℭ` is a minimum set cover
of `X` in `ℭ`. -/
theorem isMinimumSetCover_maximalMembers_of_hasNOCProperty {ℭ : Finset (Finset X)}
    (hcov : IsSetCover ℭ ℭ) (hnoc : HasNOCProperty ℭ) :
    IsMinimumSetCover ℭ (maximalMembers ℭ) := by
  have hmax_cov : IsSetCover ℭ (maximalMembers ℭ) := isSetCover_maximalMembers hcov
  refine ⟨hmax_cov, fun 𝔗' hcov' ↦ ?_⟩
  have hwit : ∀ T : {T // T ∈ maximalMembers ℭ}, ∃ x : X, IsNOCWitness ℭ T.1 x := by
    rintro ⟨T, hT⟩
    exact isNOCIn_iff_exists_isNOCWitness.mp (hnoc T (mem_maximalMembers.mp hT).1)
  choose xw hxw using hwit
  have hpick : ∀ T : {T // T ∈ maximalMembers ℭ}, ∃ T' ∈ 𝔗', xw T ∈ T' :=
    fun T ↦ hcov'.2 (xw T)
  choose φ hφ_mem hφ_in using hpick
  have hinj : Function.Injective φ := by
    intro T₁ T₂ hEq
    have hT₁_max := mem_maximalMembers.mp T₁.2
    have hT₂_max := mem_maximalMembers.mp T₂.2
    have hT'₂_sub : φ T₂ ⊆ T₂.1 := by
      have hnot_ov : ¬ Overlaps (φ T₂) T₂.1 :=
        fun hOv ↦ (isNOCWitness_iff.mp (hxw T₂)).2 (φ T₂) (hcov'.1 (hφ_mem T₂)) hOv (hφ_in T₂)
      rcases (not_overlaps_iff_of_mem (hφ_in T₂) (hxw T₂).1).mp hnot_ov with hsub | hsup
      · exact hsub
      · exact (hT₂_max.2 (φ T₂) (hcov'.1 (hφ_mem T₂)) hsup).subset
    have hx₁_in_T₂ : xw T₁ ∈ T₂.1 := hT'₂_sub (hEq ▸ hφ_in T₁)
    have hnot_ov₁₂ : ¬ Overlaps T₂.1 T₁.1 :=
      fun hOv ↦ (isNOCWitness_iff.mp (hxw T₁)).2 T₂.1 hT₂_max.1 hOv hx₁_in_T₂
    rcases (not_overlaps_iff_of_mem hx₁_in_T₂ (hxw T₁).1).mp hnot_ov₁₂ with hsub | hsup
    · exact Subtype.ext (hT₂_max.2 T₁.1 hT₁_max.1 hsub)
    · exact Subtype.ext (hT₁_max.2 T₂.1 hT₂_max.1 hsup).symm
  calc
    (maximalMembers ℭ).card = (maximalMembers ℭ).attach.card := Finset.card_attach.symm
    _ ≤ 𝔗'.card := Finset.card_le_card_of_injOn (fun T ↦ φ T)
      (fun T _ ↦ hφ_mem T) (fun T₁ _ T₂ _ hEq ↦ hinj hEq)

/-- Any family equal to `maximalMembers ℭ` of a covering NOC set system `ℭ` is a minimum set
cover of `X` in `ℭ`. -/
theorem isMinimumSetCover_of_eq_maximalMembers_of_hasNOCProperty
    {ℭ 𝔗 : Finset (Finset X)} (hcov : IsSetCover ℭ ℭ) (h𝔗 : 𝔗 = maximalMembers ℭ)
    (hnoc : HasNOCProperty ℭ) : IsMinimumSetCover ℭ 𝔗 :=
  h𝔗 ▸ isMinimumSetCover_maximalMembers_of_hasNOCProperty hcov hnoc

/-- Concrete non-vacuous benchmark for Minimum Set Cover on an overlapping NOC set system on
`Fin 4`: `{{0, 1, 2}, {2, 3}, {0, 1}, {2}}` is a non-laminar covering NOC set system whose
inclusion-maximal members `{{0, 1, 2}, {2, 3}}` form a minimum set cover of size `2`. -/
theorem minimumSetCover_overlapping_fin_four_benchmark :
    let ℭ : Finset (Finset (Fin 4)) := {{0, 1, 2}, {2, 3}, {0, 1}, {2}}
    IsSetCover ℭ ℭ ∧ HasNOCProperty ℭ ∧ ¬ IsLaminar ℭ ∧
      maximalMembers ℭ = {{0, 1, 2}, {2, 3}} ∧
      IsMinimumSetCover ℭ {{0, 1, 2}, {2, 3}} := by
  let ℭ : Finset (Finset (Fin 4)) := {{0, 1, 2}, {2, 3}, {0, 1}, {2}}
  have hcov : IsSetCover ℭ ℭ := by
    refine ⟨Subset.rfl, fun x ↦ ?_⟩
    match x with
    | 0 => exact ⟨{0, 1, 2}, by simp [ℭ], by decide⟩
    | 1 => exact ⟨{0, 1, 2}, by simp [ℭ], by decide⟩
    | 2 => exact ⟨{0, 1, 2}, by simp [ℭ], by decide⟩
    | 3 => exact ⟨{2, 3}, by simp [ℭ], by decide⟩
  have hnoc : HasNOCProperty ℭ := by
    rw [← forall_isInclusionVisible_iff_hasNOCProperty]
    intro C hC
    simp only [ℭ, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · refine ⟨(0 : Fin 4), by decide, fun D hD h0 ↦ ?_⟩
      simp only [ℭ, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> first | exact absurd h0 (by decide) | decide
    · refine ⟨(3 : Fin 4), by decide, fun D hD h3 ↦ ?_⟩
      simp only [ℭ, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> first | exact absurd h3 (by decide) | decide
    · refine ⟨(0 : Fin 4), by decide, fun D hD h0 ↦ ?_⟩
      simp only [ℭ, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> first | exact absurd h0 (by decide) | decide
    · refine ⟨(2 : Fin 4), by decide, fun D hD h2 ↦ ?_⟩
      simp only [ℭ, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> first | exact absurd h2 (by decide) | decide
  have hnot_lam : ¬ IsLaminar ℭ := by
    intro hlam
    exact hlam {0, 1, 2} (by simp [ℭ]) {2, 3} (by simp [ℭ])
      ⟨⟨2, by decide, by decide⟩, by decide, by decide⟩
  have hmax : maximalMembers ℭ = {{0, 1, 2}, {2, 3}} := by
    ext T
    rw [mem_maximalMembers]
    constructor
    · rintro ⟨hT, hTmax⟩
      simp only [ℭ, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · simp
      · simp
      · have heq := hTmax {0, 1, 2} (by simp [ℭ]) (by decide)
        exact absurd heq (by decide)
      · have heq := hTmax {0, 1, 2} (by simp [ℭ]) (by decide)
        exact absurd heq (by decide)
    · intro hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl
      · refine ⟨by simp [ℭ], fun S hS hsub ↦ ?_⟩
        simp only [ℭ, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hsub (by decide)
      · refine ⟨by simp [ℭ], fun S hS hsub ↦ ?_⟩
        simp only [ℭ, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hsub (by decide)
  exact ⟨hcov, hnoc, hnot_lam, hmax,
    isMinimumSetCover_of_eq_maximalMembers_of_hasNOCProperty hcov hmax.symm hnoc⟩

end SetCover

end SectionFive

end Papers.arxiv_2609_13336
