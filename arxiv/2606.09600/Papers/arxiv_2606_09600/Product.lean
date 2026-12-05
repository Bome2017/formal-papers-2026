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

public import Papers.arxiv_2606_09600.CoveringNumber

/-!
# Product Construction and Coordinate Transport for Covering Codes

Formalizes Section 6 (`sec:constructions`, `subsec:sum-words`, `subsec:dist-additivity`,
`subsec:product-code`, `subsec:product-covering`) of Andreas Florath, *Formal Foundations and
Proof-Carrying Certificates for q-ary Covering Codes in Lean 4* (`arXiv:2606.09600v1`),
together with coordinate-equivalence reindexing and `q`-ary block concatenation transport, proved
under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2606_09600.sumWord`, `Papers.arxiv_2606_09600.sumWord_inl`,
  `Papers.arxiv_2606_09600.sumWord_inr`, `Papers.arxiv_2606_09600.sumWord_left_right`,
  `Papers.arxiv_2606_09600.sumWord_injective`.
* `Papers.arxiv_2606_09600.dist_sumWord`, `Papers.arxiv_2606_09600.hammingDist_sumWord`.
* `Papers.arxiv_2606_09600.productCode`, `Papers.arxiv_2606_09600.mem_productCode_iff`,
  `Papers.arxiv_2606_09600.card_productCode`,
  `Papers.arxiv_2606_09600.productCode_covers`, `Papers.arxiv_2606_09600.kUpper_product`.
* `Papers.arxiv_2606_09600.reindexWord`, `Papers.arxiv_2606_09600.dist_reindexWord`,
  `Papers.arxiv_2606_09600.coversFinset_reindexWord`,
  `Papers.arxiv_2606_09600.qaryAppend`, `Papers.arxiv_2606_09600.dist_qaryAppend`,
  `Papers.arxiv_2606_09600.qaryProductCode`,
  `Papers.arxiv_2606_09600.card_qaryProductCode_le`,
  `Papers.arxiv_2606_09600.qaryProductCode_covers`,
  `Papers.arxiv_2606_09600.qaryProduct_upper`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 6.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

universe u u' v

section SumWords

variable {ι : Type u} {κ : Type u'} {β₁ : ι → Type v} {β₂ : κ → Type v}

/-- Concatenation of two dependent words `x₁ : Word ι β₁` and `x₂ : Word κ β₂` into a word
over the disjoint sum `ι ⊕ κ` with coordinate alphabets `Sum.elim β₁ β₂`. -/
def sumWord (x₁ : Word ι β₁) (x₂ : Word κ β₂) : Word (ι ⊕ κ) (Sum.elim β₁ β₂)
  | .inl i => x₁ i
  | .inr j => x₂ j

/-- Definitional expansion of `sumWord`. -/
theorem sumWord_def (x₁ : Word ι β₁) (x₂ : Word κ β₂) :
    sumWord x₁ x₂ = fun s ↦ match s with | .inl i => x₁ i | .inr j => x₂ j := by
  rfl

/-- Left coordinate evaluation of `sumWord`. -/
@[simp, grind =]
theorem sumWord_inl (x₁ : Word ι β₁) (x₂ : Word κ β₂) (i : ι) :
    sumWord x₁ x₂ (.inl i) = x₁ i := by
  rfl

/-- Right coordinate evaluation of `sumWord`. -/
@[simp, grind =]
theorem sumWord_inr (x₁ : Word ι β₁) (x₂ : Word κ β₂) (j : κ) :
    sumWord x₁ x₂ (.inr j) = x₂ j := by
  rfl

/-- Reassembly identity: every word over `ι ⊕ κ` is the `sumWord` of its restrictions. -/
theorem sumWord_left_right (x : Word (ι ⊕ κ) (Sum.elim β₁ β₂)) :
    sumWord (fun i ↦ x (.inl i)) (fun j ↦ x (.inr j)) = x := by
  funext s
  cases s with
  | inl i => rfl
  | inr j => rfl

/-- Equality of `sumWord`s is equivalent to componentwise equality. -/
@[simp]
theorem sumWord_inj (x₁ y₁ : Word ι β₁) (x₂ y₂ : Word κ β₂) :
    sumWord x₁ x₂ = sumWord y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ := by
  constructor
  · intro h
    constructor
    · funext i
      simpa using congrFun h (.inl i)
    · funext j
      simpa using congrFun h (.inr j)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Concatenating pairs of words into `Word (ι ⊕ κ) (Sum.elim β₁ β₂)` is injective. -/
theorem sumWord_injective :
    Function.Injective (fun p : Word ι β₁ × Word κ β₂ ↦ sumWord p.1 p.2) := by
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
  obtain ⟨rfl, rfl⟩ := (sumWord_inj x₁ y₁ x₂ y₂).mp h
  rfl

end SumWords

section DistanceAdditivity

/-- Pointwise decidable equality on `Sum.elim β₁ β₂` induced by decidable equality on `β₁`
and `β₂`. -/
scoped instance instDecidableEqSumElim
    {ι : Type u} {κ : Type u'} {β₁ : ι → Type v} {β₂ : κ → Type v}
    [inst₁ : ∀ i, DecidableEq (β₁ i)] [inst₂ : ∀ j, DecidableEq (β₂ j)] :
    ∀ s : ι ⊕ κ, DecidableEq (Sum.elim β₁ β₂ s) :=
  Sum.rec inst₁ inst₂

variable {ι : Type u} [Fintype ι] {κ : Type u'} [Fintype κ]
variable {β₁ : ι → Type v} {β₂ : κ → Type v}
variable [∀ i, DecidableEq (β₁ i)] [∀ j, DecidableEq (β₂ j)]

/-- Additivity of `dist` on sum-type words over disjoint coordinate blocks `ι ⊕ κ`. -/
theorem dist_sumWord (x₁ y₁ : Word ι β₁) (x₂ y₂ : Word κ β₂) :
    dist (sumWord x₁ x₂) (sumWord y₁ y₂) = dist x₁ y₁ + dist x₂ y₂ := by
  rw [dist_eq_card_filter, dist_eq_card_filter, dist_eq_card_filter]
  classical
  have hfilter :
      (Finset.univ.filter fun s : ι ⊕ κ ↦ sumWord x₁ x₂ s ≠ sumWord y₁ y₂ s) =
        (Finset.univ.filter fun i : ι ↦ x₁ i ≠ y₁ i).image Sum.inl ∪
        (Finset.univ.filter fun j : κ ↦ x₂ j ≠ y₂ j).image Sum.inr := by
    ext s
    cases s <;> simp
  have hdisj :
      Disjoint
        ((Finset.univ.filter fun i : ι ↦ x₁ i ≠ y₁ i).image Sum.inl)
        ((Finset.univ.filter fun j : κ ↦ x₂ j ≠ y₂ j).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_image] at hs₁ hs₂
    obtain ⟨i, _, hi⟩ := hs₁
    obtain ⟨j, _, hj⟩ := hs₂
    exact Sum.inl_ne_inr (hi.trans hj.symm)
  rw [hfilter, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- Additivity of Mathlib's `hammingDist` on sum-type words over `ι ⊕ κ`. -/
theorem hammingDist_sumWord (x₁ y₁ : Word ι β₁) (x₂ y₂ : Word κ β₂) :
    hammingDist (sumWord x₁ x₂) (sumWord y₁ y₂) = hammingDist x₁ y₁ + hammingDist x₂ y₂ := by
  simpa [dist_def] using dist_sumWord x₁ y₁ x₂ y₂

end DistanceAdditivity

section ProductCode

variable {ι : Type u} [Fintype ι] {κ : Type u'} [Fintype κ]
variable {β₁ : ι → Type v} {β₂ : κ → Type v}
variable [∀ i, DecidableEq (β₁ i)] [∀ j, DecidableEq (β₂ j)]

/-- Product code of finite codes `C₁` and `C₂`, consisting of all `sumWord c₁ c₂` with
`c₁ ∈ C₁` and `c₂ ∈ C₂`. -/
def productCode (C₁ : Finset (Word ι β₁)) (C₂ : Finset (Word κ β₂)) :
    Finset (Word (ι ⊕ κ) (Sum.elim β₁ β₂)) :=
  (C₁ ×ˢ C₂).image fun p ↦ sumWord p.1 p.2

/-- Definitional expansion of `productCode`. -/
theorem productCode_def (C₁ : Finset (Word ι β₁)) (C₂ : Finset (Word κ β₂)) :
    productCode C₁ C₂ = (C₁ ×ˢ C₂).image fun p ↦ sumWord p.1 p.2 := by
  rfl

/-- Membership characterization for `productCode`. -/
@[simp, grind =]
theorem mem_productCode_iff {C₁ : Finset (Word ι β₁)} {C₂ : Finset (Word κ β₂)}
    {w : Word (ι ⊕ κ) (Sum.elim β₁ β₂)} :
    w ∈ productCode C₁ C₂ ↔ ∃ c₁ ∈ C₁, ∃ c₂ ∈ C₂, sumWord c₁ c₂ = w := by
  rw [productCode_def]
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨c₁, c₂, ⟨hc₁, hc₂⟩, hw⟩
    exact ⟨c₁, hc₁, c₂, hc₂, hw⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hw⟩
    exact ⟨c₁, c₂, ⟨hc₁, hc₂⟩, hw⟩

/-- Cardinality of the product code equals the product of the component cardinalities. -/
@[simp]
theorem card_productCode (C₁ : Finset (Word ι β₁)) (C₂ : Finset (Word κ β₂)) :
    (productCode C₁ C₂).card = C₁.card * C₂.card := by
  rw [productCode_def, Finset.card_image_of_injective _ sumWord_injective, Finset.card_product]

/-- Product covering theorem: if `C₁` covers at radius `r₁` and `C₂` covers at radius `r₂`,
then `productCode C₁ C₂` covers at radius `r₁ + r₂`. -/
theorem productCode_covers (C₁ : Finset (Word ι β₁)) (C₂ : Finset (Word κ β₂))
    (r₁ r₂ : ℕ) (h₁ : CoversFinset C₁ r₁) (h₂ : CoversFinset C₂ r₂) :
    CoversFinset (productCode C₁ C₂) (r₁ + r₂) := by
  rw [coversFinset_def] at h₁ h₂ ⊢
  intro x
  let x₁ : Word ι β₁ := fun i ↦ x (.inl i)
  let x₂ : Word κ β₂ := fun j ↦ x (.inr j)
  obtain ⟨c₁, hc₁, hd₁⟩ := h₁ x₁
  obtain ⟨c₂, hc₂, hd₂⟩ := h₂ x₂
  refine ⟨sumWord c₁ c₂, mem_productCode_iff.mpr ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_⟩
  have hx : x = sumWord x₁ x₂ := (sumWord_left_right x).symm
  rw [hx, dist_sumWord]
  exact Nat.add_le_add hd₁ hd₂

/-- Upper-bound certificate rule for product covering codes over arbitrary coordinate blocks. -/
theorem kUpper_product {r₁ r₂ k₁ k₂ : ℕ}
    (h₁ : KUpper (ι := ι) (β := β₁) r₁ k₁)
    (h₂ : KUpper (ι := κ) (β := β₂) r₂ k₂) :
    KUpper (ι := ι ⊕ κ) (β := Sum.elim β₁ β₂) (r₁ + r₂) (k₁ * k₂) := by
  rw [kUpper_def] at h₁ h₂ ⊢
  obtain ⟨C₁, hle₁, hcov₁⟩ := h₁
  obtain ⟨C₂, hle₂, hcov₂⟩ := h₂
  refine ⟨productCode C₁ C₂, ?_, productCode_covers C₁ C₂ r₁ r₂ hcov₁ hcov₂⟩
  calc
    (productCode C₁ C₂).card = C₁.card * C₂.card := card_productCode C₁ C₂
    _ ≤ k₁ * k₂ := Nat.mul_le_mul hle₁ hle₂

end ProductCode

section ReindexAndQary

section ReindexBasic

/-- Transport a uniform-alphabet word along a coordinate equivalence `e : ι ≃ κ`. -/
def reindexWord {ι : Type u} {κ : Type u'} {α : Type v} (e : ι ≃ κ) (x : ι → α) : κ → α :=
  fun k ↦ x (e.symm k)

/-- Definitional expansion of `reindexWord`. -/
theorem reindexWord_def {ι : Type u} {κ : Type u'} {α : Type v}
    (e : ι ≃ κ) (x : ι → α) :
    reindexWord e x = fun k ↦ x (e.symm k) := by
  rfl

/-- Pointwise evaluation of `reindexWord`. -/
@[simp, grind =]
theorem reindexWord_apply {ι : Type u} {κ : Type u'} {α : Type v}
    (e : ι ≃ κ) (x : ι → α) (k : κ) :
    reindexWord e x k = x (e.symm k) := by
  rfl

/-- Reindexing by `e` and then `e.symm` recovers the original word. -/
@[simp]
theorem reindexWord_symm_reindexWord {ι : Type u} {κ : Type u'} {α : Type v}
    (e : ι ≃ κ) (x : ι → α) :
    reindexWord e.symm (reindexWord e x) = x := by
  ext i
  simp

/-- Reindexing by `e.symm` and then `e` recovers the original word. -/
@[simp]
theorem reindexWord_reindexWord_symm {ι : Type u} {κ : Type u'} {α : Type v}
    (e : ι ≃ κ) (y : κ → α) :
    reindexWord e (reindexWord e.symm y) = y := by
  ext k
  simp

/-- Reindexing by the identity equivalence is the identity on words. -/
@[simp]
theorem reindexWord_refl {ι : Type u} {α : Type v} (x : ι → α) :
    reindexWord (Equiv.refl ι) x = x := by
  ext i
  simp

/-- Reindexing respects equivalence composition. -/
theorem reindexWord_trans {ι : Type u} {κ : Type u'} {μ : Type*} {α : Type v}
    (e₁ : ι ≃ κ) (e₂ : κ ≃ μ) (x : ι → α) :
    reindexWord (e₁.trans e₂) x = reindexWord e₂ (reindexWord e₁ x) := by
  ext m
  simp

/-- Reindexing along an equivalence `e : ι ≃ κ` is injective. -/
theorem reindexWord_injective {ι : Type u} {κ : Type u'} {α : Type v} (e : ι ≃ κ) :
    Function.Injective (reindexWord (α := α) e) := by
  intro x y h
  have h' := congrArg (reindexWord e.symm) h
  simpa using h'

end ReindexBasic

section ReindexCovering

variable {ι : Type u} [Fintype ι] {κ : Type u'} [Fintype κ] {α : Type v} [DecidableEq α]

/-- Reindexing along a coordinate equivalence preserves Hamming distance. -/
theorem dist_reindexWord (e : ι ≃ κ) (x y : ι → α) :
    dist (reindexWord e x) (reindexWord e y) = dist x y := by
  rw [dist_eq_card_filter, dist_eq_card_filter]
  refine Finset.card_bij (fun k _ ↦ e.symm k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa using hk
  · intro k₁ _ k₂ _ h
    exact e.symm.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨e i, by simpa using hi, e.symm_apply_apply i⟩

/-- Reindexing along a coordinate equivalence preserves Mathlib's `hammingDist`. -/
theorem hammingDist_reindexWord (e : ι ≃ κ) (x y : ι → α) :
    hammingDist (reindexWord e x) (reindexWord e y) = hammingDist x y := by
  simpa [dist_def] using dist_reindexWord e x y

omit [Fintype ι] in
/-- Transporting a finite code along a coordinate equivalence preserves its cardinality. -/
@[simp]
theorem card_image_reindexWord (e : ι ≃ κ) (C : Finset (ι → α)) :
    (C.image (reindexWord e)).card = C.card :=
  Finset.card_image_of_injective C (reindexWord_injective e)

/-- Transporting a finite covering code along `e : ι ≃ κ` preserves covering at radius `r`. -/
theorem coversFinset_reindexWord (e : ι ≃ κ) {C : Finset (ι → α)} {r : ℕ}
    (hC : CoversFinset C r) :
    CoversFinset (C.image (reindexWord e)) r := by
  rw [coversFinset_def] at hC ⊢
  intro y
  obtain ⟨c, hc, hdist⟩ := hC (reindexWord e.symm y)
  refine ⟨reindexWord e c, Finset.mem_image_of_mem _ hc, ?_⟩
  have h : dist y (reindexWord e c) = dist (reindexWord e.symm y) c := by
    simpa [reindexWord_symm_reindexWord] using (dist_reindexWord e.symm y (reindexWord e c)).symm
  simpa [h] using hdist

/-- Equivalence of `CoversFinset` under reindexing by `e : ι ≃ κ`. -/
theorem coversFinset_reindexWord_iff (e : ι ≃ κ) (C : Finset (ι → α)) (r : ℕ) :
    CoversFinset (C.image (reindexWord e)) r ↔ CoversFinset C r := by
  constructor
  · intro hC
    have hback := coversFinset_reindexWord e.symm hC
    have himg : (C.image (reindexWord e)).image (reindexWord e.symm) = C := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        simpa using hc
      · intro hx
        exact ⟨reindexWord e x, ⟨x, hx, rfl⟩, reindexWord_symm_reindexWord e x⟩
    rwa [himg] at hback
  · exact coversFinset_reindexWord e

/-- Transport of upper-bound covering certificates along a coordinate equivalence. -/
theorem kUpper_reindex (e : ι ≃ κ) {r k : ℕ}
    (h : KUpper (ι := ι) (β := fun _ ↦ α) r k) :
    KUpper (ι := κ) (β := fun _ ↦ α) r k := by
  rw [kUpper_def] at h ⊢
  obtain ⟨C, hle, hcov⟩ := h
  refine ⟨C.image (reindexWord e), ?_, coversFinset_reindexWord e hcov⟩
  simpa using hle

/-- Transport of lower-bound covering certificates along a coordinate equivalence. -/
theorem kLower_reindex (e : ι ≃ κ) {r k : ℕ}
    (h : KLower (ι := ι) (β := fun _ ↦ α) r k) :
    KLower (ι := κ) (β := fun _ ↦ α) r k := by
  rw [kLower_def] at h ⊢
  intro D hD
  have hcov := coversFinset_reindexWord e.symm hD
  have hle := h (D.image (reindexWord e.symm)) hcov
  simpa using hle

/-- Transport of exact covering-number certificates along a coordinate equivalence. -/
theorem kSpec_reindex (e : ι ≃ κ) {r k : ℕ}
    (h : KSpec (ι := ι) (β := fun _ ↦ α) r k) :
    KSpec (ι := κ) (β := fun _ ↦ α) r k :=
  KSpec.ofUpperLower (kUpper_reindex e h.toUpper) (kLower_reindex e h.toLower)

end ReindexCovering

section QaryProduct

/-- Concatenation of two `q`-ary words of lengths `n₁` and `n₂` into `QaryWord q (n₁ + n₂)`,
via `finSumFinEquiv`. -/
def qaryAppend {q n₁ n₂ : ℕ} (x₁ : QaryWord q n₁) (x₂ : QaryWord q n₂) :
    QaryWord q (n₁ + n₂) :=
  reindexWord finSumFinEquiv (Sum.elim x₁ x₂)

/-- Definitional expansion of `qaryAppend`. -/
theorem qaryAppend_def {q n₁ n₂ : ℕ} (x₁ : QaryWord q n₁) (x₂ : QaryWord q n₂) :
    qaryAppend x₁ x₂ = reindexWord finSumFinEquiv (Sum.elim x₁ x₂) := by
  rfl

/-- Evaluation of `qaryAppend` on the left `Fin.castAdd` coordinates. -/
@[simp, grind =]
theorem qaryAppend_castAdd {q n₁ n₂ : ℕ}
    (x₁ : QaryWord q n₁) (x₂ : QaryWord q n₂) (i : Fin n₁) :
    qaryAppend x₁ x₂ (Fin.castAdd n₂ i) = x₁ i := by
  simp [qaryAppend_def]

/-- Evaluation of `qaryAppend` on the right `Fin.natAdd` coordinates. -/
@[simp, grind =]
theorem qaryAppend_natAdd {q n₁ n₂ : ℕ}
    (x₁ : QaryWord q n₁) (x₂ : QaryWord q n₂) (j : Fin n₂) :
    qaryAppend x₁ x₂ (Fin.natAdd n₁ j) = x₂ j := by
  simp [qaryAppend_def]

/-- Evaluation of `qaryAppend` on `finSumFinEquiv s`. -/
@[simp]
theorem qaryAppend_apply_finSumFinEquiv {q n₁ n₂ : ℕ}
    (x₁ : QaryWord q n₁) (x₂ : QaryWord q n₂) (s : Fin n₁ ⊕ Fin n₂) :
    qaryAppend x₁ x₂ (finSumFinEquiv s) = Sum.elim x₁ x₂ s := by
  simp [qaryAppend_def]

/-- Reassembly identity for `QaryWord q (n₁ + n₂)` from its `Fin.castAdd` and `Fin.natAdd`
restrictions. -/
theorem qaryAppend_left_right {q n₁ n₂ : ℕ} (x : QaryWord q (n₁ + n₂)) :
    qaryAppend (fun i ↦ x (Fin.castAdd n₂ i)) (fun j ↦ x (Fin.natAdd n₁ j)) = x := by
  ext k
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  cases s with
  | inl i => simp
  | inr j => simp

/-- Concatenation of pairs `(x₁, x₂) : QaryWord q n₁ × QaryWord q n₂` is injective. -/
theorem qaryAppend_injective {q n₁ n₂ : ℕ} :
    Function.Injective (fun p : QaryWord q n₁ × QaryWord q n₂ ↦ qaryAppend p.1 p.2) := by
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
  ext1
  · funext i
    simpa using congrFun h (Fin.castAdd n₂ i)
  · funext i
    simpa using congrFun h (Fin.natAdd n₁ i)

private lemma dist_sumElim {ι : Type u} [Fintype ι] {κ : Type u'} [Fintype κ]
    {α : Type v} [DecidableEq α] (x₁ y₁ : ι → α) (x₂ y₂ : κ → α) :
    dist (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) = dist x₁ y₁ + dist x₂ y₂ := by
  have hsum :
      dist (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) =
        dist (sumWord (β₁ := fun _ ↦ α) x₁ x₂) (sumWord (β₂ := fun _ ↦ α) y₁ y₂) := by
    rw [dist_eq_card_filter, dist_eq_card_filter]
    congr 1
    refine Finset.filter_congr ?_
    intro s _
    cases s <;> rfl
  rw [hsum, dist_sumWord]

/-- Additivity of Hamming distance under `qaryAppend`. -/
theorem dist_qaryAppend {q n₁ n₂ : ℕ}
    (x₁ y₁ : QaryWord q n₁) (x₂ y₂ : QaryWord q n₂) :
    dist (qaryAppend x₁ x₂) (qaryAppend y₁ y₂) = dist x₁ y₁ + dist x₂ y₂ := by
  rw [qaryAppend_def, qaryAppend_def, dist_reindexWord, dist_sumElim]

/-- Direct-product code in `QaryWord q (n₁ + n₂)` obtained by concatenating codewords of `C₁`
and `C₂`. -/
def qaryProductCode {q n₁ n₂ : ℕ}
    (C₁ : Finset (QaryWord q n₁)) (C₂ : Finset (QaryWord q n₂)) :
    Finset (QaryWord q (n₁ + n₂)) :=
  (C₁ ×ˢ C₂).image fun p ↦ qaryAppend p.1 p.2

/-- Definitional expansion of `qaryProductCode`. -/
theorem qaryProductCode_def {q n₁ n₂ : ℕ}
    (C₁ : Finset (QaryWord q n₁)) (C₂ : Finset (QaryWord q n₂)) :
    qaryProductCode C₁ C₂ = (C₁ ×ˢ C₂).image fun p ↦ qaryAppend p.1 p.2 := by
  rfl

/-- Membership characterization for `qaryProductCode`. -/
@[simp, grind =]
theorem mem_qaryProductCode_iff {q n₁ n₂ : ℕ}
    {C₁ : Finset (QaryWord q n₁)} {C₂ : Finset (QaryWord q n₂)}
    {w : QaryWord q (n₁ + n₂)} :
    w ∈ qaryProductCode C₁ C₂ ↔ ∃ c₁ ∈ C₁, ∃ c₂ ∈ C₂, qaryAppend c₁ c₂ = w := by
  rw [qaryProductCode_def]
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨c₁, c₂, ⟨hc₁, hc₂⟩, hw⟩
    exact ⟨c₁, hc₁, c₂, hc₂, hw⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hw⟩
    exact ⟨c₁, c₂, ⟨hc₁, hc₂⟩, hw⟩

/-- Exact cardinality of `qaryProductCode`. -/
@[simp]
theorem card_qaryProductCode {q n₁ n₂ : ℕ}
    (C₁ : Finset (QaryWord q n₁)) (C₂ : Finset (QaryWord q n₂)) :
    (qaryProductCode C₁ C₂).card = C₁.card * C₂.card := by
  rw [qaryProductCode_def, Finset.card_image_of_injective _ qaryAppend_injective,
    Finset.card_product]

/-- Cardinality upper bound for `qaryProductCode`. -/
theorem card_qaryProductCode_le {q n₁ n₂ : ℕ}
    (C₁ : Finset (QaryWord q n₁)) (C₂ : Finset (QaryWord q n₂)) :
    (qaryProductCode C₁ C₂).card ≤ C₁.card * C₂.card :=
  (card_qaryProductCode C₁ C₂).le

/-- Covering preservation for `qaryProductCode`: radii add under concatenation. -/
theorem qaryProductCode_covers {q n₁ n₂ r₁ r₂ : ℕ}
    (C₁ : Finset (QaryWord q n₁)) (C₂ : Finset (QaryWord q n₂))
    (h₁ : CoversFinset C₁ r₁) (h₂ : CoversFinset C₂ r₂) :
    CoversFinset (qaryProductCode C₁ C₂) (r₁ + r₂) := by
  rw [coversFinset_def] at h₁ h₂ ⊢
  intro x
  let x₁ : QaryWord q n₁ := fun i ↦ x (Fin.castAdd n₂ i)
  let x₂ : QaryWord q n₂ := fun j ↦ x (Fin.natAdd n₁ j)
  obtain ⟨c₁, hc₁, hd₁⟩ := h₁ x₁
  obtain ⟨c₂, hc₂, hd₂⟩ := h₂ x₂
  refine ⟨qaryAppend c₁ c₂, mem_qaryProductCode_iff.mpr ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_⟩
  have hx : x = qaryAppend x₁ x₂ := (qaryAppend_left_right x).symm
  rw [hx, dist_qaryAppend]
  exact Nat.add_le_add hd₁ hd₂

/-- Direct-product upper-bound certificate rule for `q`-ary covering codes:
`K_q(n₁, r₁) ≤ U₁` and `K_q(n₂, r₂) ≤ U₂` imply `K_q(n₁ + n₂, r₁ + r₂) ≤ U₁ * U₂`. -/
theorem qaryProduct_upper {q n₁ n₂ r₁ r₂ U₁ U₂ : ℕ}
    (h₁ : QaryKUpper q n₁ r₁ U₁) (h₂ : QaryKUpper q n₂ r₂ U₂) :
    QaryKUpper q (n₁ + n₂) (r₁ + r₂) (U₁ * U₂) := by
  rw [qaryKUpper_def] at h₁ h₂ ⊢
  obtain ⟨C₁, hle₁, hcov₁⟩ := h₁
  obtain ⟨C₂, hle₂, hcov₂⟩ := h₂
  refine ⟨qaryProductCode C₁ C₂, ?_, qaryProductCode_covers C₁ C₂ hcov₁ hcov₂⟩
  exact (card_qaryProductCode_le C₁ C₂).trans (Nat.mul_le_mul hle₁ hle₂)

end QaryProduct

end ReindexAndQary

end Papers.arxiv_2606_09600
