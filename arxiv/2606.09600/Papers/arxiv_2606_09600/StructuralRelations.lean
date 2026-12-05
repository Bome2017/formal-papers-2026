module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "Formal Foundations and
   Proof-Carrying Certificates for q-ary Covering Codes in Lean 4", arXiv:2606.09600 (v1),
   https://arxiv.org/abs/2606.09600v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09600.Concatenation

/-!
# Structural Explicit-Code Transformations for Covering Codes

Formalizes Section 7.2 and Table 2 rows 9--11 of Andreas Florath, *Formal Foundations and
Proof-Carrying
Certificates for q-ary Covering Codes in Lean 4* (`arXiv:2606.09600v1`), and re-exports row 8
indexed concatenation from `Papers.arxiv_2606_09600.Concatenation`, proved under standard Lean
axioms.

## Main declarations
* Row 9 (structural shortening):
  `Papers.arxiv_2606_09600.restrictOff`, `Papers.arxiv_2606_09600.restrictOffCode`,
  `Papers.arxiv_2606_09600.coversFinset_restrictOffCode_of_pattern`,
  `Papers.arxiv_2606_09600.qaryShorten_pattern_upper`,
  `Papers.arxiv_2606_09600.deleteCoord`, `Papers.arxiv_2606_09600.deleteCoordCode`,
  `Papers.arxiv_2606_09600.coversFinset_deleteCoordCode_of_missing`,
  `Papers.arxiv_2606_09600.coversFinset_deleteCoordCode_of_fixed`,
  `Papers.arxiv_2606_09600.deleteCoordQary`,
  `Papers.arxiv_2606_09600.deleteCoordQaryCode`,
  `Papers.arxiv_2606_09600.qaryShorten_missingSymbol_upper`,
  `Papers.arxiv_2606_09600.qaryShorten_fixedCoord_upper`.
* Row 10 (hole filling):
  `Papers.arxiv_2606_09600.uncoveredWords`,
  `Papers.arxiv_2606_09600.holeFill_covers`, `Papers.arxiv_2606_09600.holeFill_upper`,
  `Papers.arxiv_2606_09600.qaryHoleFill_upper`.
* Row 11 (colored product):
  `Papers.arxiv_2606_09600.coloredProductCode`,
  `Papers.arxiv_2606_09600.coloredProductCode_covers`,
  `Papers.arxiv_2606_09600.qaryColoredProductCode`,
  `Papers.arxiv_2606_09600.qaryColoredProductCode_covers`,
  `Papers.arxiv_2606_09600.qaryColoredProduct_upper`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 7,
  Table 2 rows 8--11,
  Section 7.1,
  Section 7.2.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

universe u u' v w

section StructuralShortening

section PatternAvoidance

section PatternBasic

variable {ι : Type u} {β : ι → Type v}

/-- Restrict a word `x : Word ι β` to the complement of `S : Finset ι`. -/
def restrictOff (S : Finset ι) (x : Word ι β) : Word {i : ι // i ∉ S} (fun i ↦ β i.1) :=
  fun i ↦ x i.1

/-- Definitional expansion of `restrictOff`. -/
theorem restrictOff_def (S : Finset ι) (x : Word ι β) :
    restrictOff S x = fun i : {i : ι // i ∉ S} ↦ x i.1 := by
  rfl

/-- Coordinate evaluation of `restrictOff`. -/
@[simp, grind =]
theorem restrictOff_apply (S : Finset ι) (x : Word ι β) (i : {i : ι // i ∉ S}) :
    restrictOff S x i = x i.1 := by
  rfl

end PatternBasic

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {β : ι → Type v} [∀ i, DecidableEq (β i)]

/-- Project a finite code onto coordinates outside `S : Finset ι`. -/
def restrictOffCode (S : Finset ι) (C : Finset (Word ι β)) :
    Finset (Word {i : ι // i ∉ S} (fun i ↦ β i.1)) :=
  C.image (restrictOff S)

/-- Definitional expansion of `restrictOffCode`. -/
theorem restrictOffCode_def (S : Finset ι) (C : Finset (Word ι β)) :
    restrictOffCode S C = C.image (restrictOff S) := by
  rfl

/-- Membership characterization for `restrictOffCode`. -/
@[simp, grind =]
theorem mem_restrictOffCode_iff (S : Finset ι) {C : Finset (Word ι β)}
    {x' : Word {i : ι // i ∉ S} (fun i ↦ β i.1)} :
    x' ∈ restrictOffCode S C ↔ ∃ c ∈ C, restrictOff S c = x' := by
  rw [restrictOffCode_def]; simp

/-- Cardinality upper bound for `restrictOffCode`. -/
theorem card_restrictOffCode_le (S : Finset ι) (C : Finset (Word ι β)) :
    (restrictOffCode S C).card ≤ C.card :=
  Finset.card_image_le

private def extendWithPattern (S : Finset ι) (p : (j : S) → β j)
    (x' : Word {i : ι // i ∉ S} (fun i ↦ β i.1)) : Word ι β :=
  fun i ↦ if h : i ∈ S then p ⟨i, h⟩ else x' ⟨i, h⟩

private lemma dist_extendWithPattern (S : Finset ι) (p : (j : S) → β j)
    (x' : Word {i : ι // i ∉ S} (fun i ↦ β i.1)) (c : Word ι β) :
    dist (extendWithPattern S p x') c =
      (S.attach.filter fun j ↦ c j.1 ≠ p j).card + dist x' (restrictOff S c) := by
  rw [dist_eq_card_filter, dist_eq_card_filter]
  let D : Finset ι := Finset.univ.filter fun i ↦ extendWithPattern S p x' i ≠ c i
  have hpart := Finset.card_filter_add_card_filter_not (fun i ↦ i ∈ S) (s := D)
  have hleft :
      (D.filter fun i ↦ i ∈ S).card = (S.attach.filter fun j ↦ c j.1 ≠ p j).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    · intro i hi
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_attach S _, ?_⟩
      simpa [extendWithPattern, hi.2, ne_comm] using hi.1
    · rintro ⟨i, hiS⟩ hj
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hj
      refine ⟨i, Finset.mem_filter.mpr ⟨?_, hiS⟩, rfl⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [extendWithPattern, dite_eq_left hiS, ne_comm]
      exact hj
  have hright : (D.filter fun i ↦ ¬ i ∈ S).card =
      (Finset.univ.filter fun k : {i : ι // i ∉ S} ↦ x' k ≠ restrictOff S c k).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    · intro i hi
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [extendWithPattern, hi.2] using hi.1⟩
    · rintro ⟨i, hiS⟩ hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictOff_apply] at hk
      refine ⟨i, Finset.mem_filter.mpr ⟨?_, hiS⟩, rfl⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [extendWithPattern, dite_eq_right hiS]
      exact hk
  rw [← hpart, hleft, hright]

/-- Pattern-avoidance shortening (Table 2 row 9): if every codeword in `C` differs from `p` on
`S` in at least `δ` coordinates, projecting `C` off `S` reduces radius `r` to `r - δ`. -/
theorem coversFinset_restrictOffCode_of_pattern (S : Finset ι) (p : (j : S) → β j)
    {C : Finset (Word ι β)} {r δ : ℕ}
    (hpat : ∀ c ∈ C, δ ≤ (S.attach.filter fun j ↦ c j.1 ≠ p j).card)
    (hC : CoversFinset C r) : CoversFinset (restrictOffCode S C) (r - δ) := by
  rw [coversFinset_def] at hC ⊢
  intro x'
  obtain ⟨c, hc, hdist⟩ := hC (extendWithPattern S p x')
  refine ⟨restrictOff S c, (mem_restrictOffCode_iff S).mpr ⟨c, hc, rfl⟩, ?_⟩
  have hsplit := dist_extendWithPattern S p x' c
  have hδ := hpat c hc
  omega

/-- Additive-radius form of pattern-avoidance shortening (`r + δ → r`). -/
theorem coversFinset_restrictOffCode_of_pattern_add (S : Finset ι) (p : (j : S) → β j)
    {C : Finset (Word ι β)} {r δ : ℕ}
    (hpat : ∀ c ∈ C, δ ≤ (S.attach.filter fun j ↦ c j.1 ≠ p j).card)
    (hC : CoversFinset C (r + δ)) : CoversFinset (restrictOffCode S C) r := by
  simpa [Nat.add_sub_cancel] using coversFinset_restrictOffCode_of_pattern S p hpat hC

/-- Upper-bound certificate rule for pattern-avoidance shortening (`r → r - δ`). -/
theorem kUpper_restrictOff_of_pattern (S : Finset ι) (p : (j : S) → β j)
    {C : Finset (Word ι β)} {r δ : ℕ}
    (hpat : ∀ c ∈ C, δ ≤ (S.attach.filter fun j ↦ c j.1 ≠ p j).card)
    (hC : CoversFinset C r) :
    KUpper (ι := {i : ι // i ∉ S}) (β := fun i ↦ β i.1) (r - δ) C.card :=
  (kUpper_def _ _).mpr ⟨restrictOffCode S C, card_restrictOffCode_le S C,
    coversFinset_restrictOffCode_of_pattern S p hpat hC⟩

/-- `q`-ary specialization of pattern-avoidance shortening onto length `n - S.card`. -/
theorem qaryShorten_pattern_upper {q n r δ : ℕ} (S : Finset (Fin n)) (p : (j : S) → Fin q)
    {C : Finset (QaryWord q n)}
    (hpat : ∀ c ∈ C, δ ≤ (S.attach.filter fun j ↦ c j.1 ≠ p j).card)
    (hC : CoversFinset C r) : QaryKUpper q (n - S.card) (r - δ) C.card := by
  have hcard : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  rw [qaryKUpper_def]
  exact (kUpper_def _ _).mp
    (kUpper_reindex (Fintype.equivFinOfCardEq hcard)
      (kUpper_restrictOff_of_pattern S p hpat hC))

end PatternAvoidance

section SingleCoordinateShortening

section SingleBasic

variable {ι : Type u} {β : ι → Type v}

/-- Delete a single coordinate `j : ι` from a dependent word `x : Word ι β`. -/
def deleteCoord (j : ι) (x : Word ι β) : Word {i : ι // i ≠ j} (fun i ↦ β i.1) :=
  fun i ↦ x i.1

/-- Definitional expansion of `deleteCoord`. -/
theorem deleteCoord_def (j : ι) (x : Word ι β) :
    deleteCoord j x = fun i : {i : ι // i ≠ j} ↦ x i.1 := by
  rfl

/-- Coordinate evaluation of `deleteCoord`. -/
@[simp, grind =]
theorem deleteCoord_apply (j : ι) (x : Word ι β) (i : {i : ι // i ≠ j}) :
    deleteCoord j x i = x i.1 := by
  rfl

end SingleBasic

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {β : ι → Type v} [∀ i, DecidableEq (β i)]

/-- Project a finite code onto `{i : ι // i ≠ j}` by deleting coordinate `j`. -/
def deleteCoordCode (j : ι) (C : Finset (Word ι β)) :
    Finset (Word {i : ι // i ≠ j} (fun i ↦ β i.1)) :=
  C.image (deleteCoord j)

/-- Definitional expansion of `deleteCoordCode`. -/
theorem deleteCoordCode_def (j : ι) (C : Finset (Word ι β)) :
    deleteCoordCode j C = C.image (deleteCoord j) := by
  rfl

/-- Membership characterization for `deleteCoordCode`. -/
@[simp, grind =]
theorem mem_deleteCoordCode_iff (j : ι) {C : Finset (Word ι β)}
    {x' : Word {i : ι // i ≠ j} (fun i ↦ β i.1)} :
    x' ∈ deleteCoordCode j C ↔ ∃ c ∈ C, deleteCoord j c = x' := by
  rw [deleteCoordCode_def]; simp

/-- Cardinality upper bound for `deleteCoordCode`. -/
theorem card_deleteCoordCode_le (j : ι) (C : Finset (Word ι β)) :
    (deleteCoordCode j C).card ≤ C.card :=
  Finset.card_image_le

/-- Missing-symbol shortening: if no codeword in `C` takes symbol `a : β j` at coordinate `j`,
deleting coordinate `j` reduces the covering radius from `r` to `r - 1`. -/
theorem coversFinset_deleteCoordCode_of_missing (j : ι) (a : β j) {C : Finset (Word ι β)} {r : ℕ}
    (hmiss : ∀ c ∈ C, c j ≠ a) (hC : CoversFinset C r) :
    CoversFinset (deleteCoordCode j C) (r - 1) := by
  let S : Finset ι := {j}
  let p : (k : S) → β k := fun k ↦ (Finset.mem_singleton.mp k.2) ▸ a
  have hpat : ∀ c ∈ C, 1 ≤ (S.attach.filter fun k ↦ c k.1 ≠ p k).card := fun c hc ↦
    Finset.card_pos.mpr ⟨⟨j, Finset.mem_singleton_self j⟩,
      by simp only [Finset.mem_filter, Finset.mem_attach, true_and]; exact hmiss c hc⟩
  have hcov := coversFinset_restrictOffCode_of_pattern S p hpat hC
  let e : {i : ι // i ≠ j} ≃ {i : ι // i ∉ S} :=
    Equiv.subtypeEquivRight fun i ↦ Finset.notMem_singleton.symm
  rw [coversFinset_def] at hcov ⊢
  intro x'
  let x'' : Word {i : ι // i ∉ S} (fun i ↦ β i.1) := fun k ↦ x' (e.symm k)
  obtain ⟨c', hc', hdist⟩ := hcov x''
  obtain ⟨c, hc, rfl⟩ := (mem_restrictOffCode_iff S).mp hc'
  refine ⟨deleteCoord j c, (mem_deleteCoordCode_iff j).mpr ⟨c, hc, rfl⟩, ?_⟩
  have hdeq : dist x' (deleteCoord j c) = dist x'' (restrictOff S c) := by
    rw [dist_eq_card_filter, Finset.card_filter, dist_eq_card_filter, Finset.card_filter]
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    simp only [x'', deleteCoord_apply, restrictOff_apply]; rfl
  rwa [hdeq]

/-- Upper-bound certificate rule for missing-symbol shortening (`r → r - 1`). -/
theorem kUpper_deleteCoord_of_missing (j : ι) (a : β j) {C : Finset (Word ι β)} {r : ℕ}
    (hmiss : ∀ c ∈ C, c j ≠ a) (hC : CoversFinset C r) :
    KUpper (ι := {i : ι // i ≠ j}) (β := fun i ↦ β i.1) (r - 1) C.card :=
  (kUpper_def _ _).mpr ⟨deleteCoordCode j C, card_deleteCoordCode_le j C,
    coversFinset_deleteCoordCode_of_missing j a hmiss hC⟩

/-- Fixed-coordinate shortening: if every codeword equals `a₀` at `j` and `∃ b : β j, b ≠ a₀`,
deleting coordinate `j` reduces the covering radius from `r` to `r - 1`. -/
theorem coversFinset_deleteCoordCode_of_fixed (j : ι) (a₀ : β j) {C : Finset (Word ι β)} {r : ℕ}
    (hfix : ∀ c ∈ C, c j = a₀) (hb : ∃ b : β j, b ≠ a₀) (hC : CoversFinset C r) :
    CoversFinset (deleteCoordCode j C) (r - 1) :=
  let ⟨b, hbne⟩ := hb
  coversFinset_deleteCoordCode_of_missing j b (fun c hc ↦ (hfix c hc).symm ▸ hbne.symm) hC

/-- Upper-bound certificate rule for fixed-coordinate shortening (`r → r - 1`). -/
theorem kUpper_deleteCoord_of_fixed (j : ι) (a₀ : β j) {C : Finset (Word ι β)} {r : ℕ}
    (hfix : ∀ c ∈ C, c j = a₀) (hb : ∃ b : β j, b ≠ a₀) (hC : CoversFinset C r) :
    KUpper (ι := {i : ι // i ≠ j}) (β := fun i ↦ β i.1) (r - 1) C.card :=
  (kUpper_def _ _).mpr ⟨deleteCoordCode j C, card_deleteCoordCode_le j C,
    coversFinset_deleteCoordCode_of_fixed j a₀ hfix hb hC⟩

end SingleCoordinateShortening

section QarySingleCoordinateShortening

/-- Delete coordinate `j : Fin (n + 1)` from a `q`-ary word of length `n + 1`. -/
def deleteCoordQary {q n : ℕ} (j : Fin (n + 1)) (x : QaryWord q (n + 1)) : QaryWord q n :=
  fun i ↦ x (j.succAbove i)

/-- Definitional expansion of `deleteCoordQary`. -/
theorem deleteCoordQary_def {q n : ℕ} (j : Fin (n + 1)) (x : QaryWord q (n + 1)) :
    deleteCoordQary j x = fun i ↦ x (j.succAbove i) := by
  rfl

/-- Coordinate evaluation of `deleteCoordQary`. -/
@[simp, grind =]
theorem deleteCoordQary_apply {q n : ℕ} (j : Fin (n + 1)) (x : QaryWord q (n + 1)) (i : Fin n) :
    deleteCoordQary j x i = x (j.succAbove i) := by
  rfl

/-- Project a finite `q`-ary code of length `n + 1` onto length `n` by deleting coordinate `j`. -/
def deleteCoordQaryCode {q n : ℕ} (j : Fin (n + 1)) (C : Finset (QaryWord q (n + 1))) :
    Finset (QaryWord q n) :=
  C.image (deleteCoordQary j)

/-- Definitional expansion of `deleteCoordQaryCode`. -/
theorem deleteCoordQaryCode_def {q n : ℕ} (j : Fin (n + 1)) (C : Finset (QaryWord q (n + 1))) :
    deleteCoordQaryCode j C = C.image (deleteCoordQary j) := by
  rfl

/-- Membership characterization for `deleteCoordQaryCode`. -/
@[simp, grind =]
theorem mem_deleteCoordQaryCode_iff {q n : ℕ} (j : Fin (n + 1))
    {C : Finset (QaryWord q (n + 1))} {x' : QaryWord q n} :
    x' ∈ deleteCoordQaryCode j C ↔ ∃ c ∈ C, deleteCoordQary j c = x' := by
  rw [deleteCoordQaryCode_def]; simp

/-- Cardinality upper bound for `deleteCoordQaryCode`. -/
theorem card_deleteCoordQaryCode_le {q n : ℕ} (j : Fin (n + 1))
    (C : Finset (QaryWord q (n + 1))) : (deleteCoordQaryCode j C).card ≤ C.card :=
  Finset.card_image_le

private lemma dist_insertNth {q n : ℕ} (j : Fin (n + 1)) (a : Fin q) (x' : QaryWord q n)
    (c : QaryWord q (n + 1)) :
    dist (j.insertNth (α := fun _ ↦ Fin q) a x') c =
      (if a ≠ c j then 1 else 0) + dist x' (deleteCoordQary j c) := by
  rw [dist_eq_card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ j,
    Fin.insertNth_apply_same, dist_eq_card_filter, Finset.card_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.insertNth_apply_succAbove, deleteCoordQary_apply]

/-- `q`-ary missing-symbol shortening (`r → r - 1`). -/
theorem coversFinset_deleteCoordQaryCode_of_missing {q n r : ℕ} (j : Fin (n + 1)) (a : Fin q)
    {C : Finset (QaryWord q (n + 1))} (hmiss : ∀ c ∈ C, c j ≠ a) (hC : CoversFinset C r) :
    CoversFinset (deleteCoordQaryCode j C) (r - 1) := by
  rw [coversFinset_def] at hC ⊢
  intro x'
  obtain ⟨c, hc, hdist⟩ := hC (j.insertNth (α := fun _ ↦ Fin q) a x')
  refine ⟨deleteCoordQary j c, (mem_deleteCoordQaryCode_iff j).mpr ⟨c, hc, rfl⟩, ?_⟩
  have hsplit := dist_insertNth j a x' c
  have hne : a ≠ c j := (hmiss c hc).symm
  simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hsplit; omega

/-- `q`-ary missing-symbol shortening (`r + 1 → r`). -/
theorem coversFinset_deleteCoordQaryCode_of_missing_succ {q n r : ℕ} (j : Fin (n + 1)) (a : Fin q)
    {C : Finset (QaryWord q (n + 1))} (hmiss : ∀ c ∈ C, c j ≠ a)
    (hC : CoversFinset C (r + 1)) : CoversFinset (deleteCoordQaryCode j C) r := by
  simpa [Nat.add_sub_cancel] using coversFinset_deleteCoordQaryCode_of_missing j a hmiss hC

/-- `q`-ary missing-symbol shortening upper bound (`r + 1 → r`). -/
theorem qaryShorten_missingSymbol_upper {q n r : ℕ} (j : Fin (n + 1)) (a : Fin q)
    {C : Finset (QaryWord q (n + 1))} (hmiss : ∀ c ∈ C, c j ≠ a)
    (hC : CoversFinset C (r + 1)) : QaryKUpper q n r C.card :=
  (qaryKUpper_def _ _ _ _).mpr ⟨deleteCoordQaryCode j C, card_deleteCoordQaryCode_le j C,
    coversFinset_deleteCoordQaryCode_of_missing_succ j a hmiss hC⟩

/-- `q`-ary missing-symbol shortening upper bound (`r → r - 1`). -/
theorem qaryShorten_missingSymbol_upper_pred {q n r : ℕ} (j : Fin (n + 1)) (a : Fin q)
    {C : Finset (QaryWord q (n + 1))} (hmiss : ∀ c ∈ C, c j ≠ a) (hC : CoversFinset C r) :
    QaryKUpper q n (r - 1) C.card :=
  (qaryKUpper_def _ _ _ _).mpr ⟨deleteCoordQaryCode j C, card_deleteCoordQaryCode_le j C,
    coversFinset_deleteCoordQaryCode_of_missing j a hmiss hC⟩

/-- `q`-ary fixed-coordinate shortening (`r → r - 1`), derived from missing-symbol shortening. -/
theorem coversFinset_deleteCoordQaryCode_of_fixed {q n r : ℕ} (j : Fin (n + 1)) (a₀ : Fin q)
    {C : Finset (QaryWord q (n + 1))} (hfix : ∀ c ∈ C, c j = a₀) (hb : ∃ b : Fin q, b ≠ a₀)
    (hC : CoversFinset C r) : CoversFinset (deleteCoordQaryCode j C) (r - 1) :=
  let ⟨b, hbne⟩ := hb
  coversFinset_deleteCoordQaryCode_of_missing j b (fun c hc ↦ (hfix c hc).symm ▸ hbne.symm) hC

/-- `q`-ary fixed-coordinate shortening upper bound (`r + 1 → r`). -/
theorem qaryShorten_fixedCoord_upper {q n r : ℕ} (j : Fin (n + 1)) (a₀ : Fin q)
    {C : Finset (QaryWord q (n + 1))} (hfix : ∀ c ∈ C, c j = a₀) (hb : ∃ b : Fin q, b ≠ a₀)
    (hC : CoversFinset C (r + 1)) : QaryKUpper q n r C.card :=
  let ⟨b, hbne⟩ := hb
  qaryShorten_missingSymbol_upper j b (fun c hc ↦ (hfix c hc).symm ▸ hbne.symm) hC

/-- `q`-ary fixed-coordinate shortening upper bound whenever `2 ≤ q`. -/
theorem qaryShorten_fixedCoord_upper_of_two_le {q n r : ℕ} (hq : 2 ≤ q) (j : Fin (n + 1))
    (a₀ : Fin q) {C : Finset (QaryWord q (n + 1))} (hfix : ∀ c ∈ C, c j = a₀)
    (hC : CoversFinset C (r + 1)) : QaryKUpper q n r C.card := by
  have hb : ∃ b : Fin q, b ≠ a₀ := by
    by_cases ha : a₀.1 = 0
    · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by simp; omega)⟩
    · exact ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (by simp; omega)⟩
  exact qaryShorten_fixedCoord_upper j a₀ hfix hb hC

end QarySingleCoordinateShortening

end StructuralShortening

section HoleFilling

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {β : ι → Type v} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- The finite set of words not covered at radius `r` by `C` (the deep holes at radius `r`). -/
def uncoveredWords (C : Finset (Word ι β)) (r : ℕ) : Finset (Word ι β) :=
  Finset.univ.filter fun x ↦ ¬ ∃ c ∈ C, dist x c ≤ r

/-- Definitional expansion of `uncoveredWords`. -/
theorem uncoveredWords_def (C : Finset (Word ι β)) (r : ℕ) :
    uncoveredWords C r = Finset.univ.filter fun x ↦ ¬ ∃ c ∈ C, dist x c ≤ r := by
  rfl

/-- Membership characterization for `uncoveredWords`. -/
@[simp, grind =]
theorem mem_uncoveredWords_iff {C : Finset (Word ι β)} {r : ℕ} {x : Word ι β} :
    x ∈ uncoveredWords C r ↔ ∀ c ∈ C, r < dist x c := by
  rw [uncoveredWords_def]; simp

/-- A code covers at radius `r` iff its set of uncovered words at radius `r` is empty. -/
theorem coversFinset_iff_uncoveredWords_eq_empty (C : Finset (Word ι β)) (r : ℕ) :
    CoversFinset C r ↔ uncoveredWords C r = ∅ := by
  rw [coversFinset_def, Finset.eq_empty_iff_forall_notMem]; simp

/-- Enlarging the radius shrinks the set of uncovered words. -/
theorem uncoveredWords_anti_radius (C : Finset (Word ι β)) {r s : ℕ} (hrs : r ≤ s) :
    uncoveredWords C s ⊆ uncoveredWords C r := by
  intro x hx; rw [mem_uncoveredWords_iff] at hx ⊢
  exact fun c hc ↦ lt_of_le_of_lt hrs (hx c hc)

/-- Enlarging the code shrinks the set of uncovered words. -/
theorem uncoveredWords_anti_code {C D : Finset (Word ι β)} (hCD : C ⊆ D) (r : ℕ) :
    uncoveredWords D r ⊆ uncoveredWords C r := by
  intro x hx; rw [mem_uncoveredWords_iff] at hx ⊢
  exact fun c hc ↦ hx c (hCD hc)

/-- Every word uncovered at radius `r - 1` by a radius-`r` cover `C` is at distance `r` from `C`.
-/
theorem mem_uncoveredWords_pred_dist_eq {C : Finset (Word ι β)} {r : ℕ}
    (hC : CoversFinset C r) {x : Word ι β} (hx : x ∈ uncoveredWords C (r - 1)) :
    ∃ c ∈ C, dist x c = r := by
  rw [coversFinset_def] at hC; rw [mem_uncoveredWords_iff] at hx
  obtain ⟨c, hc, hle⟩ := hC x
  have hgt := hx c hc
  exact ⟨c, hc, by omega⟩

/-- Hole-filling covering theorem (Table 2 row 10): if `D` covers `uncoveredWords C r` at
radius `r`, then `C ∪ D` covers the entire space at radius `r`. -/
theorem holeFill_covers {C D : Finset (Word ι β)} {r : ℕ}
    (hD : ∀ x ∈ uncoveredWords C r, ∃ d ∈ D, dist x d ≤ r) : CoversFinset (C ∪ D) r := by
  rw [coversFinset_def]
  intro x
  by_cases hx : ∃ c ∈ C, dist x c ≤ r
  · obtain ⟨c, hc, hdist⟩ := hx; exact ⟨c, Finset.mem_union_left D hc, hdist⟩
  · have hmem : x ∈ uncoveredWords C r := by rw [mem_uncoveredWords_iff]; simpa using hx
    obtain ⟨d, hd, hdist⟩ := hD x hmem
    exact ⟨d, Finset.mem_union_right C hd, hdist⟩

/-- Abstract hole-filling upper-bound rule: `KUpper r (C.card + D.card)`. -/
theorem holeFill_upper {C D : Finset (Word ι β)} {r : ℕ}
    (hD : ∀ x ∈ uncoveredWords C r, ∃ d ∈ D, dist x d ≤ r) :
    KUpper (ι := ι) (β := β) r (C.card + D.card) :=
  (kUpper_def _ _).mpr ⟨C ∪ D, Finset.card_union_le C D, holeFill_covers hD⟩

/-- `q`-ary hole-filling upper-bound rule (Table 2 row 10): `QaryKUpper q n r (C.card + D.card)`.
-/
theorem qaryHoleFill_upper {q n r : ℕ} {C D : Finset (QaryWord q n)}
    (hD : ∀ x ∈ uncoveredWords C r, ∃ d ∈ D, dist x d ≤ r) :
    QaryKUpper q n r (C.card + D.card) :=
  (qaryKUpper_def _ _ _ _).mpr ((kUpper_def _ _).mp (holeFill_upper hD))

/-- `q`-ary hole-filling upper-bound rule with explicit bound `C.card + D.card ≤ U`. -/
theorem qaryHoleFill_upper_le {q n r U : ℕ} {C D : Finset (QaryWord q n)}
    (hcard : C.card + D.card ≤ U) (hD : ∀ x ∈ uncoveredWords C r, ∃ d ∈ D, dist x d ≤ r) :
    QaryKUpper q n r U :=
  (qaryHoleFill_upper hD).mono_card hcard

end HoleFilling

section ColoredProduct

section AbstractColoredProduct

variable {ι : Type u} [Fintype ι] {κ : Type u'} [Fintype κ]
variable {β₁ : ι → Type v} {β₂ : κ → Type v}
variable [∀ i, DecidableEq (β₁ i)] [∀ j, DecidableEq (β₂ j)]

/-- Colored product code over `ι ⊕ κ`: union over `g ∈ colors` of `productCode (C₁ g) (C₂ g)`. -/
def coloredProductCode {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (Word ι β₁)) (C₂ : γ → Finset (Word κ β₂)) :
    Finset (Word (ι ⊕ κ) (Sum.elim β₁ β₂)) :=
  colors.biUnion fun g ↦ productCode (C₁ g) (C₂ g)

/-- Definitional expansion of `coloredProductCode`. -/
theorem coloredProductCode_def {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (Word ι β₁)) (C₂ : γ → Finset (Word κ β₂)) :
    coloredProductCode colors C₁ C₂ = colors.biUnion fun g ↦ productCode (C₁ g) (C₂ g) := by
  rfl

/-- Membership characterization for `coloredProductCode`. -/
@[simp, grind =]
theorem mem_coloredProductCode_iff {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (Word ι β₁)) (C₂ : γ → Finset (Word κ β₂))
    {w : Word (ι ⊕ κ) (Sum.elim β₁ β₂)} :
    w ∈ coloredProductCode colors C₁ C₂ ↔
      ∃ g ∈ colors, ∃ c₁ ∈ C₁ g, ∃ c₂ ∈ C₂ g, sumWord c₁ c₂ = w := by
  rw [coloredProductCode_def]; simp only [Finset.mem_biUnion, mem_productCode_iff]

/-- Cardinality upper bound for `coloredProductCode`. -/
theorem card_coloredProductCode_le {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (Word ι β₁)) (C₂ : γ → Finset (Word κ β₂)) :
    (coloredProductCode colors C₁ C₂).card ≤ ∑ g ∈ colors, (C₁ g).card * (C₂ g).card := by
  rw [coloredProductCode_def]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ ↦ (card_productCode _ _).le)

/-- Colored product covering theorem (Table 2 row 11): if every `(x₁, x₂)` has a shared color
`g ∈ colors` covering `x₁` within `r₁` and `x₂` within `r₂`, the colored product covers at
radius `r₁ + r₂`. -/
theorem coloredProductCode_covers {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (Word ι β₁)) (C₂ : γ → Finset (Word κ β₂)) {r₁ r₂ : ℕ}
    (hcov : ∀ x₁ : Word ι β₁, ∀ x₂ : Word κ β₂,
      ∃ g ∈ colors, (∃ c₁ ∈ C₁ g, dist x₁ c₁ ≤ r₁) ∧ (∃ c₂ ∈ C₂ g, dist x₂ c₂ ≤ r₂)) :
    CoversFinset (coloredProductCode colors C₁ C₂) (r₁ + r₂) := by
  rw [coversFinset_def]
  intro x
  let x₁ : Word ι β₁ := fun i ↦ x (.inl i)
  let x₂ : Word κ β₂ := fun j ↦ x (.inr j)
  obtain ⟨g, hg, ⟨c₁, hc₁, hd₁⟩, ⟨c₂, hc₂, hd₂⟩⟩ := hcov x₁ x₂
  refine ⟨sumWord c₁ c₂,
    (mem_coloredProductCode_iff colors C₁ C₂).mpr ⟨g, hg, c₁, hc₁, c₂, hc₂, rfl⟩, ?_⟩
  have hx : x = sumWord x₁ x₂ := (sumWord_left_right x).symm
  rw [hx, dist_sumWord]; exact Nat.add_le_add hd₁ hd₂

/-- Abstract colored-product upper-bound rule. -/
theorem kUpper_coloredProduct {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (Word ι β₁)) (C₂ : γ → Finset (Word κ β₂)) {r₁ r₂ : ℕ}
    (hcov : ∀ x₁ : Word ι β₁, ∀ x₂ : Word κ β₂,
      ∃ g ∈ colors, (∃ c₁ ∈ C₁ g, dist x₁ c₁ ≤ r₁) ∧ (∃ c₂ ∈ C₂ g, dist x₂ c₂ ≤ r₂)) :
    KUpper (ι := ι ⊕ κ) (β := Sum.elim β₁ β₂) (r₁ + r₂)
      (∑ g ∈ colors, (C₁ g).card * (C₂ g).card) :=
  (kUpper_def _ _).mpr ⟨coloredProductCode colors C₁ C₂,
    card_coloredProductCode_le colors C₁ C₂, coloredProductCode_covers colors C₁ C₂ hcov⟩

end AbstractColoredProduct

section QaryColoredProduct

/-- `q`-ary colored product code in `QaryWord q (n₁ + n₂)`. -/
def qaryColoredProductCode {q n₁ n₂ : ℕ} {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (QaryWord q n₁)) (C₂ : γ → Finset (QaryWord q n₂)) :
    Finset (QaryWord q (n₁ + n₂)) :=
  colors.biUnion fun g ↦ qaryProductCode (C₁ g) (C₂ g)

/-- Definitional expansion of `qaryColoredProductCode`. -/
theorem qaryColoredProductCode_def {q n₁ n₂ : ℕ} {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (QaryWord q n₁)) (C₂ : γ → Finset (QaryWord q n₂)) :
    qaryColoredProductCode colors C₁ C₂ =
      colors.biUnion fun g ↦ qaryProductCode (C₁ g) (C₂ g) := by
  rfl

/-- Membership characterization for `qaryColoredProductCode`. -/
@[simp, grind =]
theorem mem_qaryColoredProductCode_iff {q n₁ n₂ : ℕ} {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (QaryWord q n₁)) (C₂ : γ → Finset (QaryWord q n₂))
    {w : QaryWord q (n₁ + n₂)} :
    w ∈ qaryColoredProductCode colors C₁ C₂ ↔
      ∃ g ∈ colors, ∃ c₁ ∈ C₁ g, ∃ c₂ ∈ C₂ g, qaryAppend c₁ c₂ = w := by
  rw [qaryColoredProductCode_def]; simp only [Finset.mem_biUnion, mem_qaryProductCode_iff]

/-- Cardinality upper bound for `qaryColoredProductCode`. -/
theorem card_qaryColoredProductCode_le {q n₁ n₂ : ℕ} {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (QaryWord q n₁)) (C₂ : γ → Finset (QaryWord q n₂)) :
    (qaryColoredProductCode colors C₁ C₂).card ≤ ∑ g ∈ colors, (C₁ g).card * (C₂ g).card := by
  rw [qaryColoredProductCode_def]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ ↦ card_qaryProductCode_le _ _)

/-- `q`-ary colored product covering theorem (Table 2 row 11). -/
theorem qaryColoredProductCode_covers {q n₁ n₂ r₁ r₂ : ℕ} {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (QaryWord q n₁)) (C₂ : γ → Finset (QaryWord q n₂))
    (hcov : ∀ x₁ : QaryWord q n₁, ∀ x₂ : QaryWord q n₂,
      ∃ g ∈ colors, (∃ c₁ ∈ C₁ g, dist x₁ c₁ ≤ r₁) ∧ (∃ c₂ ∈ C₂ g, dist x₂ c₂ ≤ r₂)) :
    CoversFinset (qaryColoredProductCode colors C₁ C₂) (r₁ + r₂) := by
  rw [coversFinset_def]
  intro x
  let x₁ : QaryWord q n₁ := fun i ↦ x (Fin.castAdd n₂ i)
  let x₂ : QaryWord q n₂ := fun j ↦ x (Fin.natAdd n₁ j)
  obtain ⟨g, hg, ⟨c₁, hc₁, hd₁⟩, ⟨c₂, hc₂, hd₂⟩⟩ := hcov x₁ x₂
  refine ⟨qaryAppend c₁ c₂,
    (mem_qaryColoredProductCode_iff colors C₁ C₂).mpr ⟨g, hg, c₁, hc₁, c₂, hc₂, rfl⟩, ?_⟩
  have hx : x = qaryAppend x₁ x₂ := (qaryAppend_left_right x).symm
  rw [hx, dist_qaryAppend]; exact Nat.add_le_add hd₁ hd₂

/-- `q`-ary colored product upper-bound certificate (Table 2 row 11). -/
theorem qaryColoredProduct_upper {q n₁ n₂ r₁ r₂ : ℕ} {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (QaryWord q n₁)) (C₂ : γ → Finset (QaryWord q n₂))
    (hcov : ∀ x₁ : QaryWord q n₁, ∀ x₂ : QaryWord q n₂,
      ∃ g ∈ colors, (∃ c₁ ∈ C₁ g, dist x₁ c₁ ≤ r₁) ∧ (∃ c₂ ∈ C₂ g, dist x₂ c₂ ≤ r₂)) :
    QaryKUpper q (n₁ + n₂) (r₁ + r₂) (∑ g ∈ colors, (C₁ g).card * (C₂ g).card) :=
  (qaryKUpper_def _ _ _ _).mpr ⟨qaryColoredProductCode colors C₁ C₂,
    card_qaryColoredProductCode_le colors C₁ C₂, qaryColoredProductCode_covers colors C₁ C₂ hcov⟩

/-- `q`-ary colored product upper-bound certificate with explicit bound `≤ U`. -/
theorem qaryColoredProduct_upper_le {q n₁ n₂ r₁ r₂ U : ℕ} {γ : Type w} (colors : Finset γ)
    (C₁ : γ → Finset (QaryWord q n₁)) (C₂ : γ → Finset (QaryWord q n₂))
    (hcard : ∑ g ∈ colors, (C₁ g).card * (C₂ g).card ≤ U)
    (hcov : ∀ x₁ : QaryWord q n₁, ∀ x₂ : QaryWord q n₂,
      ∃ g ∈ colors, (∃ c₁ ∈ C₁ g, dist x₁ c₁ ≤ r₁) ∧ (∃ c₂ ∈ C₂ g, dist x₂ c₂ ≤ r₂)) :
    QaryKUpper q (n₁ + n₂) (r₁ + r₂) U :=
  (qaryColoredProduct_upper colors C₁ C₂ hcov).mono_card hcard

end QaryColoredProduct

end ColoredProduct

section CanonicalBridges

/-- Canonical `TauCeti.minCoveringCard` bound for missing-symbol shortening (`1 ≤ q`). -/
theorem minCoveringCard_shorten_missing_le {q n r : ℕ} (hq : 1 ≤ q) (j : Fin (n + 1))
    (a : Fin q) {C : Finset (QaryWord q (n + 1))} (hmiss : ∀ c ∈ C, c j ≠ a)
    (hC : CoversFinset C (r + 1)) : TauCeti.minCoveringCard q n r ≤ C.card :=
  (qaryKUpper_iff_minCoveringCard_le hq n r C.card).mp
    (qaryShorten_missingSymbol_upper j a hmiss hC)

/-- Canonical `TauCeti.minCoveringCard` bound for hole filling (`1 ≤ q`). -/
theorem minCoveringCard_holeFill_le {q n r : ℕ} (hq : 1 ≤ q) {C D : Finset (QaryWord q n)}
    (hD : ∀ x ∈ uncoveredWords C r, ∃ d ∈ D, dist x d ≤ r) :
    TauCeti.minCoveringCard q n r ≤ C.card + D.card :=
  (qaryKUpper_iff_minCoveringCard_le hq n r (C.card + D.card)).mp (qaryHoleFill_upper hD)

/-- Canonical `TauCeti.minCoveringCard` bound for colored products (`1 ≤ q`). -/
theorem minCoveringCard_coloredProduct_le {q n₁ n₂ r₁ r₂ : ℕ} (hq : 1 ≤ q) {γ : Type w}
    (colors : Finset γ) (C₁ : γ → Finset (QaryWord q n₁)) (C₂ : γ → Finset (QaryWord q n₂))
    (hcov : ∀ x₁ : QaryWord q n₁, ∀ x₂ : QaryWord q n₂,
      ∃ g ∈ colors, (∃ c₁ ∈ C₁ g, dist x₁ c₁ ≤ r₁) ∧ (∃ c₂ ∈ C₂ g, dist x₂ c₂ ≤ r₂)) :
    TauCeti.minCoveringCard q (n₁ + n₂) (r₁ + r₂) ≤
      ∑ g ∈ colors, (C₁ g).card * (C₂ g).card :=
  (qaryKUpper_iff_minCoveringCard_le hq (n₁ + n₂) (r₁ + r₂) _).mp
    (qaryColoredProduct_upper colors C₁ C₂ hcov)

end CanonicalBridges

end Papers.arxiv_2606_09600
