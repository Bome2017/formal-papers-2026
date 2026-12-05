module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Wang, Qingrui Yin, Aifa Wang, "The
   strong nonfinite basis property of $S_7$", arXiv:2610.13980,
   https://arxiv.org/abs/2610.13980. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13980.S7

/-!
# Private Points, Exact Transversals, and Family Polynomial Rigidity in `S7`

Formalization of the first half of Section 3 and Lemma 3.1 of Lili Wang, Qingrui Yin, and Aifa Wang,
*The strong nonfinite basis property of $S_7$* (`arXiv:2610.13980`), covering private points,
exact transversals, context-avoiding transversal extension, commutative monomial and squarefree
family polynomial evaluation in `S7`, and the private-points rigidity lemma.

## Main declarations

- `privatePoints`, `privatePoints_def`, `mem_privatePoints_iff`, `privatePoints_subset`,
  `disjoint_privatePoints_of_ne`: private points of a set in a finite family.
- `IsExactTransversal`, `isExactTransversal_def`, `isExactTransversal_iff`,
  `isExactTransversal_image_of_mem_privatePoints`, `exists_isExactTransversal_mem_disjoint`,
  `exists_isExactTransversal_mem`: exact transversals and context-avoiding exact-transversal
  extension.
- `S7.evalMonomial`, `S7.evalMonomial_def`, `S7.evalMonomial_zero`, `S7.evalMonomial_add`,
  `S7.evalMonomial_coe_finset`, `S7.evalMonomial_ofList`, `S7.evalFamilyPoly`,
  `S7.evalFamilyPoly_def`, `S7.natLE_evalFamilyPoly_of_mem`,
  `S7.evalFamilyPoly_ite_eq_a_of_isExactTransversal`: commutative monomial and squarefree family
  polynomial evaluation in `S7`.
- `S7.natLE_evalFamilyPoly_iff`, `S7.natLE_evalFamilyPoly_iff_of_ne_zero`,
  `S7.lift_natLE_evalFamilyPoly_iff`: private-points rigidity lemma.

## Source correspondence

- Specification file: `S7-strong-nonfinite-basis.tex`
- `\label{sec:private}` (lines 233–250): `privatePoints`, `IsExactTransversal`,
  `S7.evalMonomial`, `S7.evalFamilyPoly`.
- `\label{lem:private}`, `\label{eq:rigidity}` (lines 252–298):
  `exists_isExactTransversal_mem_disjoint`, `exists_isExactTransversal_mem`,
  `S7.natLE_evalFamilyPoly_iff`, `S7.natLE_evalFamilyPoly_iff_of_ne_zero`,
  `S7.lift_natLE_evalFamilyPoly_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13980

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### Private Points and Exact Transversals -/

section PrivatePoints

/-- The private points of `E` in a finite family `ℰ`: elements of `E` belonging to no other member
of `ℰ`. -/
def privatePoints {α : Type*} [DecidableEq α] (ℰ : Finset (Finset α)) (E : Finset α) :
    Finset α := E \ (ℰ.erase E).biUnion id

/-- Definitional unfolding of `privatePoints`. -/
theorem privatePoints_def {α : Type*} [DecidableEq α] (ℰ : Finset (Finset α)) (E : Finset α) :
    privatePoints ℰ E = E \ (ℰ.erase E).biUnion id := rfl

@[simp, grind =] theorem mem_privatePoints_iff {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} {E : Finset α} {x : α} :
    x ∈ privatePoints ℰ E ↔ x ∈ E ∧ ∀ F ∈ ℰ, F ≠ E → x ∉ F := by
  simp only [privatePoints_def, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, id_eq,
    not_exists, not_and]
  exact ⟨fun ⟨hxE, h⟩ ↦ ⟨hxE, fun F hF hFE hxF ↦ h F ⟨hFE, hF⟩ hxF⟩,
    fun ⟨hxE, h⟩ ↦ ⟨hxE, fun F ⟨hFE, hF⟩ hxF ↦ h F hF hFE hxF⟩⟩

/-- Every private point of `E` in `ℰ` belongs to `E`. -/
theorem privatePoints_subset {α : Type*} [DecidableEq α] (ℰ : Finset (Finset α)) (E : Finset α) :
    privatePoints ℰ E ⊆ E := fun _ hx ↦ (mem_privatePoints_iff.mp hx).1

/-- Private points of `E` in `ℰ` are disjoint from every other member `F ∈ ℰ` (`E ≠ F`). -/
theorem disjoint_privatePoints_of_ne {α : Type*} [DecidableEq α] {ℰ : Finset (Finset α)}
    {E F : Finset α} (hF : F ∈ ℰ) (hne : E ≠ F) : Disjoint (privatePoints ℰ E) F :=
  Finset.disjoint_left.mpr fun _ hx hxF ↦ (mem_privatePoints_iff.mp hx).2 F hF hne.symm hxF

/-- A subset `Z ⊆ ⋃ ℰ` is an *exact transversal* of `ℰ` if `|E ∩ Z| = 1` for every `E ∈ ℰ`. -/
def IsExactTransversal {α : Type*} [DecidableEq α] (ℰ : Finset (Finset α)) (Z : Finset α) :
    Prop := Z ⊆ ℰ.biUnion id ∧ ∀ E ∈ ℰ, (E ∩ Z).card = 1

/-- Definitional unfolding of `IsExactTransversal`. -/
theorem isExactTransversal_def {α : Type*} [DecidableEq α] (ℰ : Finset (Finset α))
    (Z : Finset α) :
    IsExactTransversal ℰ Z = (Z ⊆ ℰ.biUnion id ∧ ∀ E ∈ ℰ, (E ∩ Z).card = 1) := rfl

@[simp, grind =] theorem isExactTransversal_iff {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} {Z : Finset α} :
    IsExactTransversal ℰ Z ↔ Z ⊆ ℰ.biUnion id ∧ ∀ E ∈ ℰ, (E ∩ Z).card = 1 := Iff.rfl

private lemma private_choice_inj {α : Type*} [DecidableEq α] {ℰ : Finset (Finset α)}
    (f : ∀ E ∈ ℰ, α) (hf : ∀ E (hE : E ∈ ℰ), f E hE ∈ privatePoints ℰ E) :
    Function.Injective (fun p : {E // E ∈ ℰ} ↦ f p.1 p.2) := by
  intro p q hpq
  apply Subtype.ext
  by_contra hne
  have hpq' : f p.1 p.2 = f q.1 q.2 := hpq
  exact (Finset.disjoint_left.mp (disjoint_privatePoints_of_ne q.2 hne) (hf p.1 p.2))
    (hpq' ▸ privatePoints_subset ℰ q.1 (hf q.1 q.2))

/-- Choosing one private point from each `E ∈ ℰ` produces an exact transversal of `ℰ`. -/
theorem isExactTransversal_image_of_mem_privatePoints {α : Type*} [DecidableEq α]
    (ℰ : Finset (Finset α)) (f : ∀ E ∈ ℰ, α)
    (hf : ∀ E (hE : E ∈ ℰ), f E hE ∈ privatePoints ℰ E) :
    IsExactTransversal ℰ (ℰ.attach.image fun p ↦ f p.1 p.2) := by
  refine ⟨fun z hz ↦ ?_, fun E hE ↦ ?_⟩
  · rcases Finset.mem_image.mp hz with ⟨⟨F, hF⟩, _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨F, hF, privatePoints_subset ℰ F (hf F hF)⟩
  · have hinter : E ∩ (ℰ.attach.image fun p ↦ f p.1 p.2) = {f E hE} := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_singleton]
      constructor
      · rintro ⟨hyE, ⟨F, hF, rfl⟩⟩
        by_cases hFE : F = E
        · subst hFE; rfl
        · exfalso
          exact (Finset.disjoint_left.mp (disjoint_privatePoints_of_ne hE hFE) (hf F hF)) hyE
      · rintro rfl
        exact ⟨privatePoints_subset ℰ E (hf E hE), ⟨E, hE, rfl⟩⟩
    rw [hinter, Finset.card_singleton]

private def transversalWith {α : Type*} [DecidableEq α] (ℰ : Finset (Finset α))
    (f : ∀ E ∈ ℰ, α) (x : α) : Finset α :=
  insert x ((ℰ.filter (fun E ↦ x ∉ E)).attach.image fun p ↦ f p.1 (Finset.mem_filter.mp p.2).1)

private lemma isExactTransversal_transversalWith {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} (f : ∀ E ∈ ℰ, α)
    (hf : ∀ E (hE : E ∈ ℰ), f E hE ∈ privatePoints ℰ E)
    {x : α} (hx : x ∈ ℰ.biUnion id) :
    IsExactTransversal ℰ (transversalWith ℰ f x) := by
  refine ⟨fun z hz ↦ ?_, fun E hE ↦ ?_⟩
  · rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · rcases Finset.mem_image.mp hz' with ⟨⟨F, hF⟩, _, rfl⟩
      have hFE : F ∈ ℰ := (Finset.mem_filter.mp hF).1
      exact Finset.mem_biUnion.mpr ⟨F, hFE, privatePoints_subset ℰ F (hf F hFE)⟩
  · by_cases hxE : x ∈ E
    · have hinter : E ∩ transversalWith ℰ f x = {x} := by
        ext y
        simp only [Finset.mem_inter, transversalWith, Finset.mem_insert, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hyE, rfl | ⟨F, ⟨hF, hxF⟩, rfl⟩⟩
          · rfl
          · exfalso
            have hFE : F ≠ E := fun h ↦ hxF (h ▸ hxE)
            exact (Finset.disjoint_left.mp (disjoint_privatePoints_of_ne hE hFE) (hf F hF)) hyE
        · rintro rfl
          exact ⟨hxE, Or.inl rfl⟩
      rw [hinter, Finset.card_singleton]
    · have hinter : E ∩ transversalWith ℰ f x = {f E hE} := by
        ext y
        simp only [Finset.mem_inter, transversalWith, Finset.mem_insert, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hyE, rfl | ⟨F, ⟨hF, _⟩, rfl⟩⟩
          · exact (hxE hyE).elim
          · by_cases hFE : F = E
            · subst hFE; rfl
            · exfalso
              exact (Finset.disjoint_left.mp (disjoint_privatePoints_of_ne hE hFE) (hf F hF)) hyE
        · rintro rfl
          exact ⟨privatePoints_subset ℰ E (hf E hE), Or.inr ⟨E, ⟨hE, hxE⟩, rfl⟩⟩
      rw [hinter, Finset.card_singleton]

/-- Context-avoiding exact-transversal extension: if every member of `ℰ` has a private point,
`E₀ ∈ ℰ`, `x ∈ E₀`, `x ∉ C`, and `C ⊆ E₀`, then there is an exact transversal `Z` of `ℰ`
containing `x` and disjoint from `C`. -/
theorem exists_isExactTransversal_mem_disjoint {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} (hpriv : ∀ E ∈ ℰ, (privatePoints ℰ E).Nonempty)
    {E₀ C : Finset α} (hE₀ : E₀ ∈ ℰ) {x : α} (hx : x ∈ E₀) (hxC : x ∉ C) (hCE₀ : C ⊆ E₀) :
    ∃ Z : Finset α, IsExactTransversal ℰ Z ∧ x ∈ Z ∧ Disjoint Z C := by
  choose f hf using hpriv
  refine ⟨transversalWith ℰ f x,
    isExactTransversal_transversalWith f hf (Finset.mem_biUnion.mpr ⟨E₀, hE₀, hx⟩),
    Finset.mem_insert_self _ _, Finset.disjoint_left.mpr fun z hz hzC ↦ ?_⟩
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact hxC hzC
  · rcases Finset.mem_image.mp hz' with ⟨⟨F, hF⟩, _, rfl⟩
    have hFmem := Finset.mem_filter.mp hF
    have hFE₀ : F ≠ E₀ := fun h ↦ hFmem.2 (h ▸ hx)
    exact (Finset.disjoint_left.mp (disjoint_privatePoints_of_ne hE₀ hFE₀) (hf F hFmem.1))
      (hCE₀ hzC)

/-- If every member of `ℰ` has a private point, then every element of `⋃ ℰ` belongs to an exact
transversal of `ℰ`. -/
theorem exists_isExactTransversal_mem {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} (hpriv : ∀ E ∈ ℰ, (privatePoints ℰ E).Nonempty)
    {x : α} (hx : x ∈ ℰ.biUnion id) :
    ∃ Z : Finset α, IsExactTransversal ℰ Z ∧ x ∈ Z := by
  rcases Finset.mem_biUnion.mp hx with ⟨E₀, hE₀, hxE₀⟩
  obtain ⟨Z, hZ, hxZ, _⟩ :=
    exists_isExactTransversal_mem_disjoint hpriv hE₀ hxE₀ (Finset.notMem_empty x)
      (Finset.empty_subset E₀)
  exact ⟨Z, hZ, hxZ⟩

end PrivatePoints

/-! ### Commutative Monomials, Family Polynomials, and the Rigidity Lemma -/

namespace S7

/-- Evaluate a commutative monomial `m : Multiset α` in `S7` under variable assignment `v`. -/
def evalMonomial {α : Type*} (m : Multiset α) (v : α → S7) : S7 := (m.map v).prod

/-- Definitional unfolding of `S7.evalMonomial`. -/
theorem evalMonomial_def {α : Type*} (m : Multiset α) (v : α → S7) :
    evalMonomial m v = (m.map v).prod := rfl

@[simp, grind =] theorem evalMonomial_zero {α : Type*} (v : α → S7) :
    evalMonomial (0 : Multiset α) v = S7.one := rfl

@[simp, grind =] theorem evalMonomial_add {α : Type*} (m₁ m₂ : Multiset α) (v : α → S7) :
    evalMonomial (m₁ + m₂) v = evalMonomial m₁ v * evalMonomial m₂ v := by simp [evalMonomial_def]

@[simp, grind =] theorem evalMonomial_coe_finset {α : Type*} (E : Finset α) (v : α → S7) :
    evalMonomial E.val v = ∏ x ∈ E, v x := rfl

@[simp, grind =] theorem evalMonomial_ofList {α : Type*} (w : FreeSemigroup α) (v : α → S7) :
    evalMonomial (Multiset.ofList w.toList) v = FreeSemigroup.lift v w := by
  rw [evalMonomial_def, lift_eq_multiset_prod, Multiset.map_coe]

/-- Evaluate the squarefree polynomial `p_ℰ = ∑_{E ∈ ℰ} ∏_{x ∈ E} x` in `S7` under `v`. -/
def evalFamilyPoly {α : Type*} (ℰ : Finset (Finset α)) (hℰ : ℰ.Nonempty) (v : α → S7) : S7 :=
  finsetSum ℰ hℰ (fun E ↦ ∏ x ∈ E, v x)

/-- Definitional unfolding of `S7.evalFamilyPoly`. -/
theorem evalFamilyPoly_def {α : Type*} (ℰ : Finset (Finset α)) (hℰ : ℰ.Nonempty) (v : α → S7) :
    evalFamilyPoly ℰ hℰ v = finsetSum ℰ hℰ (fun E ↦ ∏ x ∈ E, v x) := rfl

/-- Each squarefree monomial `∏_{x ∈ E} v x` (`E ∈ ℰ`) lies below `evalFamilyPoly ℰ hℰ v` in the
natural order of `S7`. -/
theorem natLE_evalFamilyPoly_of_mem {α : Type*} {ℰ : Finset (Finset α)} (hℰ : ℰ.Nonempty)
    {E : Finset α} (hE : E ∈ ℰ) (v : α → S7) :
    natLE (∏ x ∈ E, v x) (evalFamilyPoly ℰ hℰ v) :=
  natLE_finsetSum hℰ (fun E ↦ ∏ x ∈ E, v x) hE

private lemma finsetSum_const_self {ι R : Type*} [AddIdempSemiring R] {s : Finset ι}
    (hs : s.Nonempty) (c : R) : finsetSum s hs (fun _ ↦ c) = c :=
  natLE_antisymm ((finsetSum_natLE_iff hs (fun _ ↦ c)).mpr fun _ _ ↦ natLE_refl c)
    (natLE_finsetSum hs (fun _ ↦ c) hs.choose_spec)

/-- Evaluating `evalFamilyPoly ℰ` on the `{1, a}`-indicator of an exact transversal yields
`S7.a`. -/
theorem evalFamilyPoly_ite_eq_a_of_isExactTransversal {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} (hℰ : ℰ.Nonempty) {Z : Finset α} (hZ : IsExactTransversal ℰ Z) :
    evalFamilyPoly ℰ hℰ (fun x ↦ if x ∈ Z then S7.a else S7.one) = S7.a := by
  rw [evalFamilyPoly_def,
    finsetSum_congr hℰ hℰ rfl (fun E hE ↦ (prod_ite_mem_eq_a_iff E Z).mpr (hZ.2 E hE)),
    finsetSum_const_self]

private lemma sum_count_eq_countP {α : Type*} [DecidableEq α] (m : Multiset α) (Z : Finset α) :
    ∑ z ∈ Z, m.count z = m.countP (fun x ↦ x ∈ Z) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Finset.sum_add_distrib, ih, Multiset.countP_cons]
    congr 1
    by_cases ha : a ∈ Z <;> simp [ha, eq_comm]

private lemma evalMonomial_ite_mem_eq_a_iff {α : Type*} [DecidableEq α]
    (m : Multiset α) (Z : Finset α) :
    evalMonomial m (fun x ↦ if x ∈ Z then S7.a else S7.one) = S7.a ↔
      ∑ z ∈ Z, m.count z = 1 := by
  rw [evalMonomial_def, multiset_map_prod_eq_a_iff (fun x _ ↦ by split_ifs <;> simp),
    count_map_a, sum_count_eq_countP]
  have hcongr : m.countP (fun x ↦ (if x ∈ Z then S7.a else S7.one) = S7.a) =
      m.countP (fun x ↦ x ∈ Z) := by
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
    exact congrArg Multiset.card
      (Multiset.filter_congr fun x _ ↦ by split_ifs with hx <;> simp [hx])
  rw [hcongr]

private lemma sum_nat_eq_one_iff {ι : Type*} {s : Finset ι} {g : ι → ℕ}
    (hsum : ∑ i ∈ s, g i = 1) :
    ∃ i₀ ∈ s, g i₀ = 1 ∧ ∀ i ∈ s, i ≠ i₀ → g i = 0 := by
  classical
  have hne : ∃ i₀ ∈ s, g i₀ ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hsum
    exact Nat.zero_ne_one hsum
  rcases hne with ⟨i₀, hi₀, hg₀⟩
  have hsplit := Finset.add_sum_erase s g hi₀
  rw [hsum] at hsplit
  have hg_one : g i₀ = 1 := by omega
  have hrest : ∑ i ∈ s.erase i₀, g i = 0 := by omega
  refine ⟨i₀, hi₀, hg_one, fun i hi hne' ↦ ?_⟩
  exact Finset.sum_eq_zero_iff.mp hrest i (Finset.mem_erase.mpr ⟨hne', hi⟩)

private lemma sum_count_attach_eq_one {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} (hℰ : ℰ.Nonempty) {m : Multiset α}
    (hle : ∀ v : α → S7, natLE (evalMonomial m v) (evalFamilyPoly ℰ hℰ v))
    (f : ∀ E ∈ ℰ, α) (hf : ∀ E (hE : E ∈ ℰ), f E hE ∈ privatePoints ℰ E) :
    ∑ p ∈ ℰ.attach, m.count (f p.1 p.2) = 1 := by
  let Z : Finset α := ℰ.attach.image fun p ↦ f p.1 p.2
  have hZ := isExactTransversal_image_of_mem_privatePoints ℰ f hf
  let v : α → S7 := fun x ↦ if x ∈ Z then S7.a else S7.one
  have hv_fam : evalFamilyPoly ℰ hℰ v = S7.a := evalFamilyPoly_ite_eq_a_of_isExactTransversal hℰ hZ
  have hm_a : evalMonomial m v = S7.a := natLE_a_iff.mp (hv_fam ▸ hle v)
  have hsumZ : ∑ z ∈ Z, m.count z = 1 := (evalMonomial_ite_mem_eq_a_iff m Z).mp hm_a
  rwa [Finset.sum_image (fun p _ q _ hpq ↦ private_choice_inj f hf hpq)] at hsumZ

/-- **Private-points rigidity lemma**: if every member of the nonempty finite family `ℰ` has a
private point, then a commutative monomial `m` lies below `p_ℰ` in `S7` iff `m` equals
`∏_{x ∈ E} x` (`E.val`) for some `E ∈ ℰ`. -/
theorem natLE_evalFamilyPoly_iff {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} (hℰ : ℰ.Nonempty)
    (hpriv : ∀ E ∈ ℰ, (privatePoints ℰ E).Nonempty) (m : Multiset α) :
    (∀ v : α → S7, natLE (evalMonomial m v) (evalFamilyPoly ℰ hℰ v)) ↔
      ∃ E ∈ ℰ, m = E.val := by
  refine ⟨fun hle ↦ ?_, fun ⟨E, hE, hm⟩ v ↦ ?_⟩
  · have hsupp : ∀ x ∈ m, x ∈ ℰ.biUnion id := by
      intro x hx
      by_contra hnx
      let v : α → S7 := fun y ↦ if y = x then S7.infty else S7.one
      have hmv : evalMonomial m v = S7.infty := by
        rw [evalMonomial_def, multiset_prod_eq_infty_of_mem]
        exact Multiset.mem_map.mpr ⟨x, hx, by simp [v]⟩
      have hfv : evalFamilyPoly ℰ hℰ v = S7.one := by
        rw [evalFamilyPoly_def]
        have hcon : ∀ E ∈ ℰ, (∏ y ∈ E, v y) = S7.one := fun E hE ↦
          prod_eq_one_iff.mpr fun y hy ↦ by
            have hyx : y ≠ x := fun h ↦ hnx (Finset.mem_biUnion.mpr ⟨E, hE, h ▸ hy⟩)
            simp [v, hyx]
        rw [finsetSum_congr hℰ hℰ rfl hcon, finsetSum_const_self]
      have hbad := hle v
      rw [hmv, hfv] at hbad
      exact S7.noConfusion (infty_natLE_iff.mp hbad)
    choose f₀ hf₀ using hpriv
    have hsum₀ := sum_count_attach_eq_one hℰ hle f₀ hf₀
    obtain ⟨⟨E_star, hE_star⟩, _, hcnt_one, hcnt_zero⟩ := sum_nat_eq_one_iff hsum₀
    refine ⟨E_star, hE_star, Multiset.ext.mpr fun x ↦ ?_⟩
    by_cases hxU : x ∈ ℰ.biUnion id
    · let Zx : Finset α := transversalWith ℰ f₀ x
      have hZx := isExactTransversal_transversalWith f₀ hf₀ hxU
      let vx : α → S7 := fun z ↦ if z ∈ Zx then S7.a else S7.one
      have hvx_fam : evalFamilyPoly ℰ hℰ vx = S7.a :=
        evalFamilyPoly_ite_eq_a_of_isExactTransversal hℰ hZx
      have hmx : evalMonomial m vx = S7.a := natLE_a_iff.mp (hvx_fam ▸ hle vx)
      have hsumZx : ∑ z ∈ Zx, m.count z = 1 := (evalMonomial_ite_mem_eq_a_iff m Zx).mp hmx
      let ℰx : Finset (Finset α) := ℰ.filter (fun E ↦ x ∉ E)
      let Ix : Finset α := ℰx.attach.image fun p ↦ f₀ p.1 (Finset.mem_filter.mp p.2).1
      have hx_not_Ix : x ∉ Ix := by
        intro hxI
        rcases Finset.mem_image.mp hxI with ⟨⟨F, hF⟩, _, hfx⟩
        have hFm := Finset.mem_filter.mp hF
        exact hFm.2 (hfx ▸ privatePoints_subset ℰ F (hf₀ F hFm.1))
      have hZx_eq : Zx = insert x Ix := rfl
      rw [hZx_eq, Finset.sum_insert hx_not_Ix] at hsumZx
      have hIx_sum : ∑ z ∈ Ix, m.count z =
          ∑ p ∈ ℰx.attach, m.count (f₀ p.1 (Finset.mem_filter.mp p.2).1) := by
        refine Finset.sum_image fun p _ q _ hpq ↦ ?_
        have hp' : p.1 ∈ ℰ := (Finset.mem_filter.mp p.2).1
        have hq' : q.1 ∈ ℰ := (Finset.mem_filter.mp q.2).1
        have heq_sub : (⟨p.1, hp'⟩ : {E // E ∈ ℰ}) = ⟨q.1, hq'⟩ :=
          private_choice_inj f₀ hf₀ hpq
        exact Subtype.ext (Subtype.mk.inj heq_sub)
      rw [hIx_sum] at hsumZx
      by_cases hxE : x ∈ E_star
      · have hzero : ∑ p ∈ ℰx.attach, m.count (f₀ p.1 (Finset.mem_filter.mp p.2).1) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hpm := Finset.mem_filter.mp p.2
          have hne : (⟨p.1, hpm.1⟩ : {E // E ∈ ℰ}) ≠ ⟨E_star, hE_star⟩ := fun h ↦
            hpm.2 (congrArg Subtype.val h ▸ hxE)
          exact hcnt_zero ⟨p.1, hpm.1⟩ (Finset.mem_attach ℰ _) hne
        rw [hzero, add_zero] at hsumZx
        have hxE_val : x ∈ E_star.val := Finset.mem_val.mpr hxE
        rw [hsumZx, Multiset.count_eq_one_of_mem E_star.nodup hxE_val]
      · have hE_in : E_star ∈ ℰx := Finset.mem_filter.mpr ⟨hE_star, hxE⟩
        have hsplit := Finset.add_sum_erase ℰx.attach
          (fun p ↦ m.count (f₀ p.1 (Finset.mem_filter.mp p.2).1))
          (Finset.mem_attach ℰx ⟨E_star, hE_in⟩)
        have hrest : ∑ p ∈ ℰx.attach.erase ⟨E_star, hE_in⟩,
            m.count (f₀ p.1 (Finset.mem_filter.mp p.2).1) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpm := Finset.mem_filter.mp p.2
          have hne : (⟨p.1, hpm.1⟩ : {E // E ∈ ℰ}) ≠ ⟨E_star, hE_star⟩ := fun h ↦ by
            have hval : p.1 = E_star := congrArg Subtype.val h
            exact (Finset.mem_erase.mp hp).1 (Subtype.ext hval)
          exact hcnt_zero ⟨p.1, hpm.1⟩ (Finset.mem_attach ℰ _) hne
        rw [hrest, add_zero] at hsplit
        have hone : m.count (f₀ E_star hE_star) = 1 := hcnt_one
        rw [← hsplit, hone] at hsumZx
        have hm0 : m.count x = 0 := by omega
        have hxE_val : x ∉ E_star.val := fun h ↦ hxE (Finset.mem_val.mp h)
        rw [hm0, Multiset.count_eq_zero.mpr hxE_val]
    · have hxm : x ∉ m := fun hx' ↦ hxU (hsupp x hx')
      have hxE_val : x ∉ E_star.val := fun hx' ↦
        hxU (Finset.mem_biUnion.mpr ⟨E_star, hE_star, Finset.mem_val.mp hx'⟩)
      rw [Multiset.count_eq_zero.mpr hxm, Multiset.count_eq_zero.mpr hxE_val]
  · rw [hm, evalMonomial_coe_finset]
    exact natLE_evalFamilyPoly_of_mem hℰ hE v

/-- Nonempty-monomial specialization of `natLE_evalFamilyPoly_iff`:
for every nonempty commutative monomial `m`, `S7` satisfies `m ⪯ p_ℰ` iff `m = m_E` for some
`E ∈ ℰ`. -/
theorem natLE_evalFamilyPoly_iff_of_ne_zero {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} (hℰ : ℰ.Nonempty)
    (hpriv : ∀ E ∈ ℰ, (privatePoints ℰ E).Nonempty) {m : Multiset α} (hm : m ≠ 0) :
    (∀ v : α → S7, natLE (evalMonomial m v) (evalFamilyPoly ℰ hℰ v)) ↔
      ∃ E ∈ ℰ, m = E.val := by
  rcases Multiset.exists_mem_of_ne_zero hm with ⟨_, _⟩
  exact natLE_evalFamilyPoly_iff hℰ hpriv m

/-- Word specialization of `natLE_evalFamilyPoly_iff`: a nonempty word `w` lies below `p_ℰ` in
`S7` iff `w` is linear (`Nodup`) and its variable set belongs to `ℰ`. -/
theorem lift_natLE_evalFamilyPoly_iff {α : Type*} [DecidableEq α]
    {ℰ : Finset (Finset α)} (hℰ : ℰ.Nonempty)
    (hpriv : ∀ E ∈ ℰ, (privatePoints ℰ E).Nonempty) (w : FreeSemigroup α) :
    (∀ v : α → S7, natLE (FreeSemigroup.lift v w) (evalFamilyPoly ℰ hℰ v)) ↔
      w.toList.Nodup ∧ w.vars ∈ ℰ := by
  have hrew : (∀ v : α → S7, natLE (FreeSemigroup.lift v w) (evalFamilyPoly ℰ hℰ v)) ↔
      ∀ v : α → S7, natLE (evalMonomial (Multiset.ofList w.toList) v) (evalFamilyPoly ℰ hℰ v) :=
    forall_congr' fun v ↦ by rw [evalMonomial_ofList]
  rw [hrew, natLE_evalFamilyPoly_iff hℰ hpriv]
  constructor
  · rintro ⟨E, hE, hEq⟩
    have hnodup_m : (Multiset.ofList w.toList).Nodup := hEq ▸ E.nodup
    have hnodup : w.toList.Nodup := Multiset.coe_nodup.mp hnodup_m
    have hvars_eq : w.vars = E := by
      apply Finset.val_injective
      rw [FreeSemigroup.vars_def, List.toFinset_val, hnodup.dedup]
      exact hEq
    exact ⟨hnodup, hvars_eq ▸ hE⟩
  · rintro ⟨hnodup, hvars⟩
    refine ⟨w.vars, hvars, ?_⟩
    rw [FreeSemigroup.vars_def, List.toFinset_val, hnodup.dedup]

end S7

end Papers.arxiv_2610_13980
