module

/- Source paper attribution (adapted work):
   Adapted from: Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade Roberto,
   "Marshall Quotients of the Rings $\mathbb Z/n\mathbb Z$", arXiv:2608.22435 (2026-08-23),
   https://arxiv.org/abs/2608.22435.
   Copyright (c) 2026 Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade
   Roberto, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2608_22435.Basic

/-!
# Basic Hyperstructure Examples and Finite Calculations for `M(9)` and `M(21)`

This module formalizes the foundational multiring and hyperfield examples together with the
explicit finite structure calculations for the Marshall quotients `M(9)` and `M(21)`:

1. **Basic multirings and hyperfields**: discrete multiring embeddings `DiscreteHyper R` of
   ordinary commutative rings `R`, Krasner's two-element hyperfield `KrasnerTwo`, and the
   three-element sign hyperfield `SignHyperfield`.
2. **Explicit calculation of `M(9)`**: unit squares `S₉ = {1, 4, 7}`, the five distinct classes
   `{[0], [1], [2], [3], [6]}` with `Nat.card (MarshallQuotient 9) = 5`, exact preimage fibers
   in `ZMod 9`, the unit classes `M(9)ˣ = {[1], [2]}`, the invertible-plus-zero subset
   `U(9) = {[0], [1], [2]}`, and failure of submultiring closure via `[3] ∈ [1] + [2]` with
   `[3] ∉ U(9)`.
3. **Explicit calculation of `M(21)`**: unit squares `S₂₁ = {1, 4, 16}`, the nine distinct classes
   `{[0], [1], [2], [3], [5], [7], [9], [10], [14]}` with `Nat.card (MarshallQuotient 21) = 9`,
   exact preimage fibers in `ZMod 21`, the unit classes `M(21)ˣ = {[1], [2], [5], [10]}`, the
   subset `U(21) = {[0], [1], [2], [5], [10]}`, and failure of submultiring closure via
   `[3] ∈ [1] + [2]` with `[3] ∉ U(21)`.

## Main declarations

- `Papers.arxiv_2608_22435.MarshallQuotient.basicExamples_discrete_multiring`,
  `Papers.arxiv_2608_22435.MarshallQuotient.basicExamples_krasnerTwo`,
  `Papers.arxiv_2608_22435.MarshallQuotient.basicExamples_signHyperfield`: canonical multiring
  and hyperfield examples.
- `Papers.arxiv_2608_22435.MarshallQuotient.sqUnits_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.univ_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mk_nine_pairwise_ne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.card_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_zero_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_one_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_two_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_three_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_six_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.units_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.unitPart_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mk_three_mem_hadd_one_two_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mk_three_not_mem_unitPart_nine`,
  `Papers.arxiv_2608_22435.MarshallQuotient.not_isSubmultiring_unitPart_nine`: complete
  calculation of `M(9)`.
- `Papers.arxiv_2608_22435.MarshallQuotient.sqUnits_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.univ_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mk_twentyOne_pairwise_ne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.card_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_zero_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_one_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_two_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_three_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_five_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_seven_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_nine_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_ten_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_fourteen_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.units_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.unitPart_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mk_three_mem_hadd_one_two_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.mk_three_not_mem_unitPart_twentyOne`,
  `Papers.arxiv_2608_22435.MarshallQuotient.not_isSubmultiring_unitPart_twentyOne`: complete
  calculation of `M(21)`.

## Source correspondence

- Source paper: `new-version.tex` (`arXiv:2608.22435`):
  - `\label{ex:basic-examples}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.basicExamples_discrete_multiring`,
    `Papers.arxiv_2608_22435.MarshallQuotient.basicExamples_krasnerTwo`,
    `Papers.arxiv_2608_22435.MarshallQuotient.basicExamples_signHyperfield`.
  - `\label{ex:M9}`: `Papers.arxiv_2608_22435.MarshallQuotient.sqUnits_nine`,
    `Papers.arxiv_2608_22435.MarshallQuotient.univ_nine`,
    `Papers.arxiv_2608_22435.MarshallQuotient.mk_nine_pairwise_ne`,
    `Papers.arxiv_2608_22435.MarshallQuotient.card_nine`,
    `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_zero_nine` through
    `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_six_nine`,
    `Papers.arxiv_2608_22435.MarshallQuotient.units_nine`,
    `Papers.arxiv_2608_22435.MarshallQuotient.unitPart_nine`,
    `Papers.arxiv_2608_22435.MarshallQuotient.mk_three_mem_hadd_one_two_nine`,
    `Papers.arxiv_2608_22435.MarshallQuotient.mk_three_not_mem_unitPart_nine`,
    `Papers.arxiv_2608_22435.MarshallQuotient.not_isSubmultiring_unitPart_nine`.
  - `\label{ex:M21}`: `Papers.arxiv_2608_22435.MarshallQuotient.sqUnits_twentyOne`,
    `Papers.arxiv_2608_22435.MarshallQuotient.univ_twentyOne`,
    `Papers.arxiv_2608_22435.MarshallQuotient.mk_twentyOne_pairwise_ne`,
    `Papers.arxiv_2608_22435.MarshallQuotient.card_twentyOne`,
    `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_zero_twentyOne` through
    `Papers.arxiv_2608_22435.MarshallQuotient.preimage_mk_fourteen_twentyOne`,
    `Papers.arxiv_2608_22435.MarshallQuotient.units_twentyOne`,
    `Papers.arxiv_2608_22435.MarshallQuotient.unitPart_twentyOne`,
    `Papers.arxiv_2608_22435.MarshallQuotient.mk_three_mem_hadd_one_two_twentyOne`,
    `Papers.arxiv_2608_22435.MarshallQuotient.mk_three_not_mem_unitPart_twentyOne`,
    `Papers.arxiv_2608_22435.MarshallQuotient.not_isSubmultiring_unitPart_twentyOne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22435.MarshallQuotient

/-! ### Section 1: Basic Multiring and Hyperfield Examples -/

/-- Every commutative ring `R` carries a canonical `Multiring` structure on `DiscreteHyper R`
with singleton hyperaddition `⟨a⟩ + ⟨b⟩ = {⟨a + b⟩}` and ordinary ring multiplication. -/
theorem basicExamples_discrete_multiring (R : Type*) [CommRing R] :
    Nonempty (Multiring (DiscreteHyper R)) ∧
      (∀ a b : R, HyperAdd.hadd (⟨a⟩ : DiscreteHyper R) ⟨b⟩ = {⟨a + b⟩}) ∧
      (∀ a b : R, (⟨a⟩ : DiscreteHyper R) * ⟨b⟩ = ⟨a * b⟩) :=
  ⟨⟨inferInstance⟩, fun a b ↦ DiscreteHyper.hadd_mk a b, fun _ _ ↦ rfl⟩

/-- Krasner's two-element hyperfield `KrasnerTwo = {0, 1}` is a `KrasnerHyperfield` with two
distinct elements, scalar zero identities `x + 0 = 0 + x = {x}`, and `1 + 1 = {0, 1}`. -/
theorem basicExamples_krasnerTwo :
    Nonempty (KrasnerHyperfield KrasnerTwo) ∧
      (Set.univ : Set KrasnerTwo) = {0, 1} ∧ (0 : KrasnerTwo) ≠ 1 ∧
      (∀ x : KrasnerTwo, HyperAdd.hadd x 0 = {x} ∧ HyperAdd.hadd 0 x = {x}) ∧
      HyperAdd.hadd (1 : KrasnerTwo) 1 = {0, 1} := by
  refine ⟨⟨inferInstance⟩, ?_, zero_ne_one,
    fun x ↦ ⟨Polygroup.hadd_zero x, Polygroup.zero_hadd x⟩, KrasnerTwo.hadd_one_one⟩
  ext x
  cases x
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ trivial⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ trivial⟩

/-- The three-element sign hyperfield `SignHyperfield = {-1, 0, 1}` is a `KrasnerHyperfield`
with three distinct elements, `(-1) * (-1) = 1`, scalar zero identities `0 + x = x + 0 = {x}`,
`1 + 1 = {1}`, `(-1) + (-1) = {-1}`, and `1 + (-1) = (-1) + 1 = {-1, 0, 1}`. -/
theorem basicExamples_signHyperfield :
    Nonempty (KrasnerHyperfield SignHyperfield) ∧
      (Set.univ : Set SignHyperfield) = {-1, 0, 1} ∧
      (-1 : SignHyperfield) ≠ 0 ∧ (-1 : SignHyperfield) ≠ 1 ∧ (0 : SignHyperfield) ≠ 1 ∧
      (-1 : SignHyperfield) * (-1) = 1 ∧
      (∀ x : SignHyperfield, HyperAdd.hadd 0 x = {x} ∧ HyperAdd.hadd x 0 = {x}) ∧
      HyperAdd.hadd (1 : SignHyperfield) 1 = {1} ∧
      HyperAdd.hadd (-1 : SignHyperfield) (-1) = {-1} ∧
      HyperAdd.hadd (1 : SignHyperfield) (-1) = {-1, 0, 1} ∧
      HyperAdd.hadd (-1 : SignHyperfield) 1 = {-1, 0, 1} := by
  refine ⟨⟨inferInstance⟩, ?_, by decide, by decide, by decide, rfl,
    fun x ↦ ⟨Polygroup.zero_hadd x, Polygroup.hadd_zero x⟩,
    SignHyperfield.hadd_one_one, SignHyperfield.hadd_negOne_negOne,
    SignHyperfield.hadd_one_negOne, SignHyperfield.hadd_negOne_one⟩
  ext x
  cases x
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ trivial⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ trivial⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ trivial⟩

/-! ### Finite Computation Helpers for `M(n)` -/

private lemma isUnit_zmod_iff_coprime {n : ℕ} [NeZero n] (a : ZMod n) :
    IsUnit a ↔ Nat.Coprime a.val n := by
  simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime a.val n

private lemma mem_sqUnits_iff_exists_coprime {n : ℕ} [NeZero n] {u : ZMod n} :
    u ∈ {x : ZMod n | ∃ v : (ZMod n)ˣ, (v : ZMod n) ^ 2 = x} ↔
      ∃ v : ZMod n, Nat.Coprime v.val n ∧ v ^ 2 = u := by
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, ZMod.val_coe_unit_coprime v, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨((isUnit_zmod_iff_coprime v).mpr hv).unit, ?_⟩
    rw [((isUnit_zmod_iff_coprime v).mpr hv).unit_spec]

private lemma sqUnits_eq_of_list {n : ℕ} [NeZero n] {S : List (ZMod n)} {T : Set (ZMod n)}
    (hS : ∀ u : ZMod n, (∃ v : ZMod n, Nat.Coprime v.val n ∧ v ^ 2 = u) ↔ u ∈ S)
    (hT : ∀ u : ZMod n, u ∈ S ↔ u ∈ T) :
    {u : ZMod n | ∃ v : (ZMod n)ˣ, (v : ZMod n) ^ 2 = u} = T := by
  ext u
  rw [mem_sqUnits_iff_exists_coprime, hS u, hT u]

private lemma mk_eq_mk_iff_mem_list {n : ℕ} {S : List (ZMod n)} {T : Set (ZMod n)}
    (hT : {u : ZMod n | ∃ v : (ZMod n)ˣ, (v : ZMod n) ^ 2 = u} = T)
    (hST : ∀ u : ZMod n, u ∈ S ↔ u ∈ T) {a b : ZMod n} :
    mk n a = mk n b ↔ ∃ s ∈ S, a = b * s := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨v, rfl⟩
    have hv : (v : ZMod n) ^ 2 ∈ T := by rw [← hT]; exact ⟨v, rfl⟩
    exact ⟨(v : ZMod n) ^ 2, (hST _).mpr hv, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have hs' : s ∈ T := (hST s).mp hs
    rw [← hT] at hs'
    obtain ⟨v, rfl⟩ := hs'
    exact ⟨v, rfl⟩

private lemma univ_eq_set_of_list {n : ℕ} {S C : List (ZMod n)} {T : Set (ZMod n)}
    (hS : {u : ZMod n | ∃ v : (ZMod n)ˣ, (v : ZMod n) ^ 2 = u} = T)
    (hST : ∀ u : ZMod n, u ∈ S ↔ u ∈ T)
    (hC : ∀ a : ZMod n, ∃ c ∈ C, ∃ s ∈ S, a = c * s) :
    ∀ q : MarshallQuotient n, q ∈ C.map (mk n) := by
  intro q
  refine MarshallQuotient.ind (fun a ↦ ?_) q
  rw [List.mem_map]
  obtain ⟨c, hc, hs⟩ := hC a
  exact ⟨c, hc, ((mk_eq_mk_iff_mem_list hS hST).mpr hs).symm⟩

private lemma pairwise_ne_mk_of_list {n : ℕ} {S C : List (ZMod n)} {T : Set (ZMod n)}
    (hS : {u : ZMod n | ∃ v : (ZMod n)ˣ, (v : ZMod n) ^ 2 = u} = T)
    (hST : ∀ u : ZMod n, u ∈ S ↔ u ∈ T)
    (hC : C.Pairwise fun a b ↦ ¬ ∃ s ∈ S, a = b * s) :
    (C.map (mk n)).Pairwise (· ≠ ·) := by
  rw [List.pairwise_map]
  exact hC.imp fun hab heq ↦ hab ((mk_eq_mk_iff_mem_list hS hST).mp heq)

private lemma card_eq_length_of_pairwise_ne_univ {α : Type*} (l : List α)
    (hn : l.Pairwise (· ≠ ·)) (hu : ∀ x : α, x ∈ l) : Nat.card α = l.length := by
  have hinj : Function.Injective (fun i : Fin l.length ↦ l[i]) :=
    List.nodup_iff_injective_getElem.mp hn
  have hsurj : Function.Surjective (fun i : Fin l.length ↦ l[i]) := fun x ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hu x)
    exact ⟨⟨i, hi⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), Nat.card_fin]

private lemma preimage_mk_eq {n : ℕ} {S : List (ZMod n)} {T : Set (ZMod n)}
    (hS : {u : ZMod n | ∃ v : (ZMod n)ˣ, (v : ZMod n) ^ 2 = u} = T)
    (hST : ∀ u : ZMod n, u ∈ S ↔ u ∈ T)
    {c : ZMod n} {R : List (ZMod n)} {U : Set (ZMod n)}
    (hR : ∀ a : ZMod n, (∃ s ∈ S, a = c * s) ↔ a ∈ R)
    (hU : ∀ a : ZMod n, a ∈ R ↔ a ∈ U) :
    {a : ZMod n | mk n a = mk n c} = U := by
  ext a
  rw [Set.mem_ofPred_eq, mk_eq_mk_iff_mem_list hS hST]
  exact (hR a).trans (hU a)

private lemma units_eq_of_list {n : ℕ} [NeZero n] {S U : List (ZMod n)} {T : Set (ZMod n)}
    (hS : {u : ZMod n | ∃ v : (ZMod n)ˣ, (v : ZMod n) ^ 2 = u} = T)
    (hST : ∀ u : ZMod n, u ∈ S ↔ u ∈ T)
    (hU : ∀ a : ZMod n, Nat.Coprime a.val n ↔ ∃ u ∈ U, ∃ s ∈ S, a = u * s)
    {V : Set (MarshallQuotient n)}
    (hV : ∀ q : MarshallQuotient n, (∃ u ∈ U, q = mk n u) ↔ q ∈ V) :
    {q : MarshallQuotient n | IsUnit q} = V := by
  ext q
  refine MarshallQuotient.ind (fun a ↦ ?_) q
  rw [Set.mem_ofPred_eq, isUnit_mk_iff, isUnit_zmod_iff_coprime, hU a, ← hV (mk n a)]
  constructor
  · rintro ⟨u, hu, hs⟩
    exact ⟨u, hu, (mk_eq_mk_iff_mem_list hS hST).mpr hs⟩
  · rintro ⟨u, hu, heq⟩
    exact ⟨u, hu, (mk_eq_mk_iff_mem_list hS hST).mp heq⟩

private lemma unitPart_eq_insert_zero {n : ℕ} {V : Set (MarshallQuotient n)}
    (hunits : {q : MarshallQuotient n | IsUnit q} = V) :
    unitPart n = insert (mk n 0) V := by
  ext q
  rw [mem_unitPart_iff, or_comm, mk_zero]
  have hq : IsUnit q ↔ q ∈ V := by rw [← hunits, Set.mem_ofPred_eq]
  rw [hq, Set.mem_insert_iff]

private lemma not_mem_unitPart_mk_of {n : ℕ} [NeZero n] {a : ZMod n}
    (h : ¬ Nat.Coprime a.val n ∧ a ≠ 0) : mk n a ∉ unitPart n := by
  rw [mem_unitPart_mk_iff, isUnit_zmod_iff_coprime]
  rintro (hc | ha)
  · exact h.1 hc
  · exact h.2 ha

private lemma not_isSubmultiring_unitPart_of_mem_hadd {n : ℕ} [NeZero n] {a b c : ZMod n}
    (ha : Nat.Coprime a.val n) (hb : Nat.Coprime b.val n)
    (hmem : mk n c ∈ HyperAdd.hadd (mk n a) (mk n b)) (hnot : mk n c ∉ unitPart n) :
    ¬ Multiring.IsSubmultiring (unitPart n) := fun hsub ↦
  hnot ((Multiring.isSubmultiring_iff.mp hsub).2.2.2.2
    (mem_unitPart_mk_iff.mpr (.inl ((isUnit_zmod_iff_coprime a).mpr ha)))
    (mem_unitPart_mk_iff.mpr (.inl ((isUnit_zmod_iff_coprime b).mpr hb))) hmem)

/-! ### Section 2: Explicit Structure of `M(9)` -/

/-- The unit squares modulo `9` are `{1, 4, 7}`. -/
theorem sqUnits_nine :
    {u : ZMod 9 | ∃ v : (ZMod 9)ˣ, (v : ZMod 9) ^ 2 = u} = {1, 4, 7} :=
  sqUnits_eq_of_list (S := [1, 4, 7]) (by decide) (fun _ ↦ by simp)

/-- The Marshall quotient `M(9)` consists of the five classes `[0], [1], [2], [3], [6]`. -/
theorem univ_nine :
    (Set.univ : Set (MarshallQuotient 9)) =
      {mk 9 0, mk 9 1, mk 9 2, mk 9 3, mk 9 6} := by
  have hu := univ_eq_set_of_list (S := [1, 4, 7]) (C := [0, 1, 2, 3, 6])
    sqUnits_nine (fun _ ↦ by simp) (by decide)
  ext q
  simpa using hu q

/-- The five classes `mk 9 0`, `mk 9 1`, `mk 9 2`, `mk 9 3`, and `mk 9 6` in `M(9)` are
pairwise distinct. -/
theorem mk_nine_pairwise_ne :
    List.Pairwise (· ≠ ·) [mk 9 0, mk 9 1, mk 9 2, mk 9 3, mk 9 6] :=
  pairwise_ne_mk_of_list (S := [1, 4, 7]) (C := [0, 1, 2, 3, 6])
    sqUnits_nine (fun _ ↦ by simp) (by decide)

/-- The cardinality of `M(9)` is `5`. -/
theorem card_nine : Nat.card (MarshallQuotient 9) = 5 :=
  card_eq_length_of_pairwise_ne_univ _ mk_nine_pairwise_ne (fun q ↦ by
    have hq : q ∈ ({mk 9 0, mk 9 1, mk 9 2, mk 9 3, mk 9 6} : Set (MarshallQuotient 9)) := by
      rw [← univ_nine]; exact Set.mem_univ q
    simpa using hq)

/-- The preimage fiber of `mk 9 0` in `ZMod 9` is `{0}`. -/
theorem preimage_mk_zero_nine : {a : ZMod 9 | mk 9 a = mk 9 0} = {0} :=
  preimage_mk_eq (S := [1, 4, 7]) sqUnits_nine (fun _ ↦ by simp)
    (R := [0]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 9 1` in `ZMod 9` is `{1, 4, 7}`. -/
theorem preimage_mk_one_nine : {a : ZMod 9 | mk 9 a = mk 9 1} = {1, 4, 7} :=
  preimage_mk_eq (S := [1, 4, 7]) sqUnits_nine (fun _ ↦ by simp)
    (R := [1, 4, 7]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 9 2` in `ZMod 9` is `{2, 5, 8}`. -/
theorem preimage_mk_two_nine : {a : ZMod 9 | mk 9 a = mk 9 2} = {2, 5, 8} :=
  preimage_mk_eq (S := [1, 4, 7]) sqUnits_nine (fun _ ↦ by simp)
    (R := [2, 5, 8]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 9 3` in `ZMod 9` is `{3}`. -/
theorem preimage_mk_three_nine : {a : ZMod 9 | mk 9 a = mk 9 3} = {3} :=
  preimage_mk_eq (S := [1, 4, 7]) sqUnits_nine (fun _ ↦ by simp)
    (R := [3]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 9 6` in `ZMod 9` is `{6}`. -/
theorem preimage_mk_six_nine : {a : ZMod 9 | mk 9 a = mk 9 6} = {6} :=
  preimage_mk_eq (S := [1, 4, 7]) sqUnits_nine (fun _ ↦ by simp)
    (R := [6]) (by decide) (fun _ ↦ by simp)

/-- The invertible classes of `M(9)` are `{mk 9 1, mk 9 2}`. -/
theorem units_nine : {q : MarshallQuotient 9 | IsUnit q} = {mk 9 1, mk 9 2} :=
  units_eq_of_list (S := [1, 4, 7]) (U := [1, 2]) sqUnits_nine (fun _ ↦ by simp)
    (by decide) (fun _ ↦ by simp)

/-- The invertible-plus-zero subset `U(9)` of `M(9)` is `{mk 9 0, mk 9 1, mk 9 2}`. -/
theorem unitPart_nine : unitPart 9 = {mk 9 0, mk 9 1, mk 9 2} :=
  unitPart_eq_insert_zero units_nine

/-- In `M(9)`, the non-unit class `mk 9 3` belongs to the hypersum `mk 9 1 + mk 9 2`. -/
theorem mk_three_mem_hadd_one_two_nine :
    mk 9 3 ∈ HyperAdd.hadd (mk 9 1) (mk 9 2) := by
  rw [show (3 : ZMod 9) = 1 + 2 by decide]
  exact mk_add_mem_hadd 9 1 2

/-- The class `mk 9 3` does not belong to `U(9)`. -/
theorem mk_three_not_mem_unitPart_nine : mk 9 3 ∉ unitPart 9 :=
  not_mem_unitPart_mk_of (by decide)

/-- The subset `U(9)` is not a submultiring of `M(9)`. -/
theorem not_isSubmultiring_unitPart_nine : ¬ Multiring.IsSubmultiring (unitPart 9) :=
  not_isSubmultiring_unitPart_of_mem_hadd (by decide) (by decide)
    mk_three_mem_hadd_one_two_nine mk_three_not_mem_unitPart_nine

/-! ### Section 3: Explicit Structure of `M(21)` -/

/-- The unit squares modulo `21` are `{1, 4, 16}`. -/
theorem sqUnits_twentyOne :
    {u : ZMod 21 | ∃ v : (ZMod 21)ˣ, (v : ZMod 21) ^ 2 = u} = {1, 4, 16} :=
  sqUnits_eq_of_list (S := [1, 4, 16]) (by decide) (fun _ ↦ by simp)

/-- The Marshall quotient `M(21)` consists of the nine classes
`[0], [1], [2], [3], [5], [7], [9], [10], [14]`. -/
theorem univ_twentyOne :
    (Set.univ : Set (MarshallQuotient 21)) =
      {mk 21 0, mk 21 1, mk 21 2, mk 21 3, mk 21 5, mk 21 7, mk 21 9, mk 21 10, mk 21 14} := by
  have hu := univ_eq_set_of_list (S := [1, 4, 16]) (C := [0, 1, 2, 3, 5, 7, 9, 10, 14])
    sqUnits_twentyOne (fun _ ↦ by simp) (by decide)
  ext q
  simpa using hu q

/-- The nine classes `[0], [1], [2], [3], [5], [7], [9], [10], [14]` in `M(21)` are pairwise
distinct. -/
theorem mk_twentyOne_pairwise_ne :
    List.Pairwise (· ≠ ·)
      [mk 21 0, mk 21 1, mk 21 2, mk 21 3, mk 21 5, mk 21 7, mk 21 9, mk 21 10, mk 21 14] :=
  pairwise_ne_mk_of_list (S := [1, 4, 16]) (C := [0, 1, 2, 3, 5, 7, 9, 10, 14])
    sqUnits_twentyOne (fun _ ↦ by simp) (by decide)

/-- The cardinality of `M(21)` is `9`. -/
theorem card_twentyOne : Nat.card (MarshallQuotient 21) = 9 :=
  card_eq_length_of_pairwise_ne_univ _ mk_twentyOne_pairwise_ne (fun q ↦ by
    have hq : q ∈ ({mk 21 0, mk 21 1, mk 21 2, mk 21 3, mk 21 5, mk 21 7,
        mk 21 9, mk 21 10, mk 21 14} : Set (MarshallQuotient 21)) := by
      rw [← univ_twentyOne]; exact Set.mem_univ q
    simpa using hq)

/-- The preimage fiber of `mk 21 0` in `ZMod 21` is `{0}`. -/
theorem preimage_mk_zero_twentyOne : {a : ZMod 21 | mk 21 a = mk 21 0} = {0} :=
  preimage_mk_eq (S := [1, 4, 16]) sqUnits_twentyOne (fun _ ↦ by simp)
    (R := [0]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 21 1` in `ZMod 21` is `{1, 4, 16}`. -/
theorem preimage_mk_one_twentyOne : {a : ZMod 21 | mk 21 a = mk 21 1} = {1, 4, 16} :=
  preimage_mk_eq (S := [1, 4, 16]) sqUnits_twentyOne (fun _ ↦ by simp)
    (R := [1, 4, 16]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 21 2` in `ZMod 21` is `{2, 8, 11}`. -/
theorem preimage_mk_two_twentyOne : {a : ZMod 21 | mk 21 a = mk 21 2} = {2, 8, 11} :=
  preimage_mk_eq (S := [1, 4, 16]) sqUnits_twentyOne (fun _ ↦ by simp)
    (R := [2, 8, 11]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 21 3` in `ZMod 21` is `{3, 6, 12}`. -/
theorem preimage_mk_three_twentyOne : {a : ZMod 21 | mk 21 a = mk 21 3} = {3, 6, 12} :=
  preimage_mk_eq (S := [1, 4, 16]) sqUnits_twentyOne (fun _ ↦ by simp)
    (R := [3, 6, 12]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 21 5` in `ZMod 21` is `{5, 17, 20}`. -/
theorem preimage_mk_five_twentyOne : {a : ZMod 21 | mk 21 a = mk 21 5} = {5, 17, 20} :=
  preimage_mk_eq (S := [1, 4, 16]) sqUnits_twentyOne (fun _ ↦ by simp)
    (R := [5, 17, 20]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 21 7` in `ZMod 21` is `{7}`. -/
theorem preimage_mk_seven_twentyOne : {a : ZMod 21 | mk 21 a = mk 21 7} = {7} :=
  preimage_mk_eq (S := [1, 4, 16]) sqUnits_twentyOne (fun _ ↦ by simp)
    (R := [7]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 21 9` in `ZMod 21` is `{9, 15, 18}`. -/
theorem preimage_mk_nine_twentyOne : {a : ZMod 21 | mk 21 a = mk 21 9} = {9, 15, 18} :=
  preimage_mk_eq (S := [1, 4, 16]) sqUnits_twentyOne (fun _ ↦ by simp)
    (R := [9, 15, 18]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 21 10` in `ZMod 21` is `{10, 13, 19}`. -/
theorem preimage_mk_ten_twentyOne : {a : ZMod 21 | mk 21 a = mk 21 10} = {10, 13, 19} :=
  preimage_mk_eq (S := [1, 4, 16]) sqUnits_twentyOne (fun _ ↦ by simp)
    (R := [10, 13, 19]) (by decide) (fun _ ↦ by simp)

/-- The preimage fiber of `mk 21 14` in `ZMod 21` is `{14}`. -/
theorem preimage_mk_fourteen_twentyOne : {a : ZMod 21 | mk 21 a = mk 21 14} = {14} :=
  preimage_mk_eq (S := [1, 4, 16]) sqUnits_twentyOne (fun _ ↦ by simp)
    (R := [14]) (by decide) (fun _ ↦ by simp)

/-- The invertible classes of `M(21)` are `{mk 21 1, mk 21 2, mk 21 5, mk 21 10}`. -/
theorem units_twentyOne :
    {q : MarshallQuotient 21 | IsUnit q} = {mk 21 1, mk 21 2, mk 21 5, mk 21 10} :=
  units_eq_of_list (S := [1, 4, 16]) (U := [1, 2, 5, 10]) sqUnits_twentyOne (fun _ ↦ by simp)
    (by decide) (fun _ ↦ by simp)

/-- The invertible-plus-zero subset `U(21)` of `M(21)` is
`{mk 21 0, mk 21 1, mk 21 2, mk 21 5, mk 21 10}`. -/
theorem unitPart_twentyOne :
    unitPart 21 = {mk 21 0, mk 21 1, mk 21 2, mk 21 5, mk 21 10} :=
  unitPart_eq_insert_zero units_twentyOne

/-- In `M(21)`, the non-unit class `mk 21 3` belongs to the hypersum `mk 21 1 + mk 21 2`. -/
theorem mk_three_mem_hadd_one_two_twentyOne :
    mk 21 3 ∈ HyperAdd.hadd (mk 21 1) (mk 21 2) := by
  rw [show (3 : ZMod 21) = 1 + 2 by decide]
  exact mk_add_mem_hadd 21 1 2

/-- The class `mk 21 3` does not belong to `U(21)`. -/
theorem mk_three_not_mem_unitPart_twentyOne : mk 21 3 ∉ unitPart 21 :=
  not_mem_unitPart_mk_of (by decide)

/-- The subset `U(21)` is not a submultiring of `M(21)`. -/
theorem not_isSubmultiring_unitPart_twentyOne : ¬ Multiring.IsSubmultiring (unitPart 21) :=
  not_isSubmultiring_unitPart_of_mem_hadd (by decide) (by decide)
    mk_three_mem_hadd_one_two_twentyOne mk_three_not_mem_unitPart_twentyOne

end Papers.arxiv_2608_22435.MarshallQuotient

end
