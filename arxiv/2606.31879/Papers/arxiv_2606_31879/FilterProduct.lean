module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, João Marcos, Rodrigo
   Stefanes, "Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic
   First-Order Logic", arXiv:2606.31879 (arXiv:2606.31879v1),
   https://arxiv.org/abs/2606.31879v1, DOI: https://doi.org/10.4204/EPTCS.447.26. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Papers.arxiv_2606_31879.Defs

import Mathlib.Order.Filter.Finite

/-!
# Filter Products, Łoś's Theorem, Ultrapowers, and Compactness for `IL`-Structures

This module formalizes Section 5 (`\label{sec:products}`, `AiML.tex:743-993`) and Appendix A
(`\label{app:filter-product}`, `AiML.tex:1392-1819`) of Jim de Groot, João Marcos, and Rodrigo
Stefanes, *"Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic First-Order
Logic"* (`arXiv:2606.31879v1`, EPTCS 447, 2026, pp. 464–483), under standard Lean axioms:

- Reduced products modulo a filter using Mathlib's `Filter.Product` (`F.Product X`) and the
  induced partial order on reduced products of posets (`filterLe_congr`,
  `instPartialOrderFilterProduct`).
- Filter-product domains (`filterDom_congr`, `filterDom_mono`, `exists_mem_filterDom`),
  predicate interpretations (`filterRel_subset_dom`, `filterRel_congr`,
  `filterRel_mono`), and `IL`-structure filter products (`filterProduct`).
- Ultraproducts (`ultraproduct`), ultrapowers (`ultrapower`), product assignments
  (`prodAssign`), and Łoś's theorem (`ultraproduct_forces_iff`,
  generalizing `\label{thm:Los}` by dropping the redundant domain assumption on free variables).
- Elementary embeddings (`ElementaryEmbedding`) and the natural ultrapower embedding
  (`ultrapowerElementaryEmbedding`, `mem_ultrapower_dom_iff`).
- Ultraproduct separation (`ultraproduct_compactness`) and compactness for
  global and world-local one-variable consequence (`entails_compactness`,
  `locEntails1_compactness`).

## Main declarations

- `Papers.arxiv_2606_31879.FilterProd.mk`,
  `Papers.arxiv_2606_31879.FilterProd.rep`,
  `Papers.arxiv_2606_31879.instPartialOrderFilterProduct`
- `Papers.arxiv_2606_31879.filterLe_congr`, `Papers.arxiv_2606_31879.filterDom_congr`,
  `Papers.arxiv_2606_31879.filterDom_mono`, `Papers.arxiv_2606_31879.exists_mem_filterDom`,
  `Papers.arxiv_2606_31879.filterRel_subset_dom`, `Papers.arxiv_2606_31879.filterRel_congr`,
  `Papers.arxiv_2606_31879.filterRel_mono`, `Papers.arxiv_2606_31879.filterProduct`
- `Papers.arxiv_2606_31879.ultraproduct`, `Papers.arxiv_2606_31879.ultrapower`,
  `Papers.arxiv_2606_31879.prodAssign`, `Papers.arxiv_2606_31879.ultraproduct_forces_iff`
- `Papers.arxiv_2606_31879.ElementaryEmbedding`,
  `Papers.arxiv_2606_31879.ultrapowerElementaryEmbedding`,
  `Papers.arxiv_2606_31879.mem_ultrapower_dom_iff`
- `Papers.arxiv_2606_31879.FiniteSubconsecution`,
  `Papers.arxiv_2606_31879.ultraproduct_compactness`,
  `Papers.arxiv_2606_31879.entails_compactness`,
  `Papers.arxiv_2606_31879.locEntails1_compactness`

## Source correspondence

- `AiML.tex` (`arXiv:2606.31879v1`):
  - `\label{lem:B1}` (`AiML.tex:763-774, 1407-1461`): `Filter.Product`, `filterLe_congr`,
    `instPartialOrderFilterProduct`.
  - `\label{lem:D}`, `\label{prop:filter-product}` (`AiML.tex:758-801,
    1464-1591`): `filterDom_congr`, `filterDom_mono`, `exists_mem_filterDom`,
    `filterRel_subset_dom`, `filterRel_congr`, `filterRel_mono`, `filterProduct`.
  - `\label{def:prod-assignment}`, `\label{thm:Los}` (`AiML.tex:803-839, 1594-1819`):
    `ultraproduct`, `ultrapower`, `prodAssign`, `ultraproduct_forces_iff` (strictly generalizing
    `\label{thm:Los}` by dropping the redundant free-variable domain side condition).
  - `\label{prop:ultra-embedding}` (`AiML.tex:845-904`): `ElementaryEmbedding`,
    `ultrapowerWorldMap`, `ultrapowerDomMap`, `mem_ultrapower_dom_iff`,
    `ultrapowerElementaryEmbedding`.
  - `\label{compactness}`, `\label{cor.compactness}` (`AiML.tex:919-992`):
    `FiniteSubconsecution`, `ultraproduct_compactness` (using the directed tail filter of finite
    subconsecutions so empty `Γ` or `Δ` require no case split), `entails_compactness`,
    `locEntails1_compactness`.

## Formalization Notes

None in Section 5 or Appendix A; world-local one-variable compactness (`locEntails1_compactness`)
accompanies `entails_compactness` for Section 7 (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2606_31879

open FirstOrder FirstOrder.Language

universe u v z ι x y w d w' d' p

/-! ### Reduced Products Modulo a Filter and Induced Partial Order -/

namespace FilterProd

section Basic

variable {I : Type ι} {F : Filter I} {X : I → Type x} {Y : I → Type y}

/-- Equivalence class $f_F \in \prod_{i \in I}^F X_i$ in `Filter.Product F X` of `f : ∀ i, X i`. -/
def mk (F : Filter I) {X : I → Type x} (f : ∀ i, X i) : Filter.Product F X :=
  Quotient.mk (F.productSetoid X) f

@[simp, grind =]
theorem mk_eq_mk_iff {f g : ∀ i, X i} : mk F f = mk F g ↔ {i : I | f i = g i} ∈ F := by
  exact Quotient.eq

/-- Quotient induction principle for `Filter.Product`. -/
theorem inductionOn {motive : Filter.Product F X → Prop}
    (q : Filter.Product F X) (h : ∀ f : ∀ i, X i, motive (mk F f)) : motive q :=
  Quotient.inductionOn q h

/-- Binary quotient induction principle for `Filter.Product`. -/
theorem inductionOn₂ {motive : Filter.Product F X → Filter.Product F Y → Prop}
    (q₁ : Filter.Product F X) (q₂ : Filter.Product F Y)
    (h : ∀ (f : ∀ i, X i) (g : ∀ i, Y i), motive (mk F f) (mk F g)) : motive q₁ q₂ :=
  Quotient.inductionOn₂ q₁ q₂ h

/-- Lift a representative-independent binary function to `Filter.Product`. -/
def lift₂ {Z : Sort*} (f : (∀ i, X i) → (∀ i, Y i) → Z)
    (hf : ∀ a₁ b₁ a₂ b₂,
      {i : I | a₁ i = a₂ i} ∈ F → {i : I | b₁ i = b₂ i} ∈ F → f a₁ b₁ = f a₂ b₂) :
    Filter.Product F X → Filter.Product F Y → Z :=
  Quotient.lift₂ f hf

@[simp, grind =]
theorem lift₂_mk {Z : Sort*} (f : (∀ i, X i) → (∀ i, Y i) → Z)
    (hf : ∀ a₁ b₁ a₂ b₂,
      {i : I | a₁ i = a₂ i} ∈ F → {i : I | b₁ i = b₂ i} ∈ F → f a₁ b₁ = f a₂ b₂)
    (a : ∀ i, X i) (b : ∀ i, Y i) : lift₂ f hf (mk F a) (mk F b) = f a b := by rfl

/-- Chosen representative function in `∀ i, X i` for `q : Filter.Product F X`. -/
noncomputable def rep (q : Filter.Product F X) : ∀ i, X i := Quotient.out q

@[simp, grind =]
theorem mk_rep (q : Filter.Product F X) : mk F (rep q) = q := by exact Quotient.out_eq q

theorem surjective_mk (F : Filter I) (X : I → Type x) :
    Function.Surjective (mk F (X := X)) := fun q ↦ ⟨rep q, mk_rep q⟩

theorem rep_mk_mem (f : ∀ i, X i) : {i : I | rep (mk F f) i = f i} ∈ F :=
  mk_eq_mk_iff.mp (mk_rep (mk F f))

theorem eq_iff_rep {q₁ q₂ : Filter.Product F X} :
    q₁ = q₂ ↔ {i : I | rep q₁ i = rep q₂ i} ∈ F := by
  conv_lhs => rw [← mk_rep q₁, ← mk_rep q₂]
  exact mk_eq_mk_iff

end Basic

end FilterProd

/-- Representative independence of `{i | α i ≤ β i} ∈ F`. -/
theorem filterLe_congr {I : Type ι} {F : Filter I} {W : I → Type w} [∀ i, LE (W i)]
    {α α' β β' : ∀ i, W i} (hα : {i : I | α i = α' i} ∈ F) (hβ : {i : I | β i = β' i} ∈ F) :
    {i : I | α i ≤ β i} ∈ F ↔ {i : I | α' i ≤ β' i} ∈ F := by
  refine ⟨fun h ↦ Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hα hβ) h) ?_,
    fun h ↦ Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hα hβ) h) ?_⟩
  · rintro i ⟨⟨h₁, h₂⟩, hle⟩; dsimp at h₁ h₂ hle ⊢; rwa [← h₁, ← h₂]
  · rintro i ⟨⟨h₁, h₂⟩, hle⟩; dsimp at h₁ h₂ hle ⊢; rwa [h₁, h₂]

/-- Scoped partial order on $\prod_{i \in I}^F W_i$ (`Filter.Product F W`) given by
$\alpha_F \le \beta_F \iff \{i \in I \mid \alpha(i) \le_i \beta(i)\} \in F$. -/
scoped instance instPartialOrderFilterProduct {I : Type ι} {F : Filter I}
    {W : I → Type w} [∀ i, PartialOrder (W i)] : PartialOrder (Filter.Product F W) where
  le := FilterProd.lift₂ (fun α β ↦ {i : I | α i ≤ β i} ∈ F)
    (fun _ _ _ _ hα hβ ↦ propext (filterLe_congr hα hβ))
  le_refl q := by
    obtain ⟨α, rfl⟩ := FilterProd.surjective_mk F W q
    exact (FilterProd.lift₂_mk _ _ α α).symm ▸
      Filter.Eventually.of_forall fun i ↦ le_refl (α i)
  le_trans a b c := by
    obtain ⟨α, rfl⟩ := FilterProd.surjective_mk F W a
    obtain ⟨β, rfl⟩ := FilterProd.surjective_mk F W b
    obtain ⟨γ, rfl⟩ := FilterProd.surjective_mk F W c
    exact fun hαβ hβγ ↦ Filter.mem_of_superset (Filter.inter_mem hαβ hβγ)
      fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂
  le_antisymm a b := by
    obtain ⟨α, rfl⟩ := FilterProd.surjective_mk F W a
    obtain ⟨β, rfl⟩ := FilterProd.surjective_mk F W b
    exact fun hαβ hβα ↦ FilterProd.mk_eq_mk_iff.mpr <|
      Filter.mem_of_superset (Filter.inter_mem hαβ hβα) fun _ ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂

namespace FilterProd

@[simp, grind =]
theorem mk_le_mk_iff {I : Type ι} {F : Filter I} {W : I → Type w} [∀ i, PartialOrder (W i)]
    {α β : ∀ i, W i} : mk F α ≤ mk F β ↔ {i : I | α i ≤ β i} ∈ F := by
  exact Iff.of_eq (lift₂_mk _ _ α β)

theorem le_iff_rep {I : Type ι} {F : Filter I} {W : I → Type w} [∀ i, PartialOrder (W i)]
    {q₁ q₂ : Filter.Product F W} :
    q₁ ≤ q₂ ↔ {i : I | rep q₁ i ≤ rep q₂ i} ∈ F := by
  conv_lhs => rw [← mk_rep q₁, ← mk_rep q₂]
  exact mk_le_mk_iff

end FilterProd

/-! ### Filter Products of Intuitionistic First-Order Kripke Structures -/

section FilterProduct

variable {L : Language.{u, v}} {I : Type ι} {F : Filter I}
  {W : I → Type w} [∀ i, PartialOrder (W i)] {D : I → Type d}

/-- Representative independence of `{i | ξ i ∈ (M i).dom (α i)} ∈ F`. -/
theorem filterDom_congr (M : ∀ i, ILStructure L (W i) (D i)) {α α' : ∀ i, W i} {ξ ξ' : ∀ i, D i}
    (hα : {i : I | α i = α' i} ∈ F) (hξ : {i : I | ξ i = ξ' i} ∈ F) :
    {i : I | ξ i ∈ (M i).dom (α i)} ∈ F ↔ {i : I | ξ' i ∈ (M i).dom (α' i)} ∈ F := by
  refine ⟨fun h ↦ Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hα h) hξ) ?_,
    fun h ↦ Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hα h) hξ) ?_⟩
  · rintro i ⟨⟨h₁, hmem⟩, h₂⟩; dsimp at h₁ hmem h₂ ⊢; rwa [← h₁, ← h₂]
  · rintro i ⟨⟨h₁, hmem⟩, h₂⟩; dsimp at h₁ hmem h₂ ⊢; rwa [h₁, h₂]

/-- Local world domain $D_{\alpha_F} \subseteq \prod_{i \in I}^F D_i$ in the filter product. -/
def filterDom (F : Filter I) (M : ∀ i, ILStructure L (W i) (D i))
    (w : Filter.Product F W) : Set (Filter.Product F D) :=
  {d | FilterProd.lift₂ (fun α ξ ↦ {i : I | ξ i ∈ (M i).dom (α i)} ∈ F)
    (fun _ _ _ _ hα hξ ↦ propext (filterDom_congr M hα hξ)) w d}

@[simp, grind =]
theorem mem_filterDom_iff (M : ∀ i, ILStructure L (W i) (D i)) {α : ∀ i, W i} {ξ : ∀ i, D i} :
    FilterProd.mk F ξ ∈ filterDom F M (FilterProd.mk F α) ↔
      {i : I | ξ i ∈ (M i).dom (α i)} ∈ F := by
  rw [filterDom, Set.mem_ofPred_eq, FilterProd.lift₂_mk]

theorem mem_filterDom_rep_iff (M : ∀ i, ILStructure L (W i) (D i))
    {w : Filter.Product F W} {d : Filter.Product F D} :
    d ∈ filterDom F M w ↔ {i : I | FilterProd.rep d i ∈ (M i).dom (FilterProd.rep w i)} ∈ F := by
  conv_lhs => rw [← FilterProd.mk_rep w, ← FilterProd.mk_rep d]
  exact mem_filterDom_iff M

theorem filterDom_nonempty (M : ∀ i, ILStructure L (W i) (D i))
    (w : Filter.Product F W) : (filterDom F M w).Nonempty := by
  obtain ⟨α, rfl⟩ := FilterProd.surjective_mk F W w
  refine ⟨FilterProd.mk F (fun i ↦ ((M i).dom_nonempty (α i)).some), ?_⟩
  rw [mem_filterDom_iff]
  exact Filter.Eventually.of_forall fun i ↦ ((M i).dom_nonempty (α i)).some_mem

/-- Monotonicity of filter-product domains: `u ≤ v → filterDom F M u ⊆ filterDom F M v`. -/
theorem filterDom_mono (M : ∀ i, ILStructure L (W i) (D i))
    ⦃u v : Filter.Product F W⦄ (huv : u ≤ v) : filterDom F M u ⊆ filterDom F M v := by
  obtain ⟨α, rfl⟩ := FilterProd.surjective_mk F W u
  obtain ⟨β, rfl⟩ := FilterProd.surjective_mk F W v
  intro d hd
  obtain ⟨ξ, rfl⟩ := FilterProd.surjective_mk F D d
  rw [FilterProd.mk_le_mk_iff] at huv
  rw [mem_filterDom_iff] at hd ⊢
  exact Filter.mem_of_superset (Filter.inter_mem huv hd) fun i ⟨h₁, h₂⟩ ↦ (M i).dom_mono h₁ h₂

/-- Union coverage of filter-product domains: every element belongs to some `filterDom F M w`. -/
theorem exists_mem_filterDom (M : ∀ i, ILStructure L (W i) (D i))
    (d : Filter.Product F D) : ∃ w : Filter.Product F W, d ∈ filterDom F M w := by
  obtain ⟨ξ, rfl⟩ := FilterProd.surjective_mk F D d
  refine ⟨FilterProd.mk F (fun i ↦ ((M i).exists_mem_dom (ξ i)).choose), ?_⟩
  rw [mem_filterDom_iff]
  exact Filter.Eventually.of_forall fun i ↦ ((M i).exists_mem_dom (ξ i)).choose_spec

/-- Representative independence of `{i | (fun j ↦ xs j i) ∈ (M i).relMap (α i) P} ∈ F`. -/
theorem filterRel_congr (M : ∀ i, ILStructure L (W i) (D i))
    {n : ℕ} (P : L.Relations n) {α β : ∀ i, W i} {xs ys : Fin n → ∀ i, D i}
    (hα : {i : I | α i = β i} ∈ F) (hxs : ∀ j : Fin n, {i : I | xs j i = ys j i} ∈ F) :
    {i : I | (fun j ↦ xs j i) ∈ (M i).relMap (α i) P} ∈ F ↔
      {i : I | (fun j ↦ ys j i) ∈ (M i).relMap (β i) P} ∈ F := by
  have hall : (⋂ j : Fin n, {i : I | xs j i = ys j i}) ∈ F := Filter.iInter_mem.mpr hxs
  refine ⟨fun h ↦ Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem h hα) hall) ?_,
    fun h ↦ Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem h hα) hall) ?_⟩
  · rintro i ⟨⟨hmem, hαi⟩, hxsi⟩
    have hfun : (fun j ↦ xs j i) = (fun j ↦ ys j i) := funext fun j ↦ Set.mem_iInter.mp hxsi j
    dsimp at hmem hαi ⊢; rwa [← hαi, ← hfun]
  · rintro i ⟨⟨hmem, hαi⟩, hxsi⟩
    have hfun : (fun j ↦ xs j i) = (fun j ↦ ys j i) := funext fun j ↦ Set.mem_iInter.mp hxsi j
    dsimp at hmem hαi ⊢; rwa [hαi, hfun]

/-- Predicate interpretation $\mathscr{I}_{\alpha_F}(P)$ in the filter product of `M`. -/
noncomputable def filterRel (F : Filter I) (M : ∀ i, ILStructure L (W i) (D i))
    (w : Filter.Product F W) {n : ℕ} (P : L.Relations n) :
    Set (Fin n → Filter.Product F D) :=
  {ys | {i : I | (fun j ↦ FilterProd.rep (ys j) i) ∈ (M i).relMap (FilterProd.rep w i) P} ∈ F}

@[simp]
theorem mem_filterRel_iff (M : ∀ i, ILStructure L (W i) (D i))
    (α : ∀ i, W i) {n : ℕ} (P : L.Relations n) (xs : Fin n → ∀ i, D i) :
    (fun j ↦ FilterProd.mk F (xs j)) ∈ filterRel F M (FilterProd.mk F α) P ↔
      {i : I | (fun j ↦ xs j i) ∈ (M i).relMap (α i) P} ∈ F :=
  filterRel_congr M P (FilterProd.rep_mk_mem α) fun j ↦ FilterProd.rep_mk_mem (xs j)

/-- Every tuple in `filterRel F M w P` has all coordinates inside `filterDom F M w`. -/
theorem filterRel_subset_dom (M : ∀ i, ILStructure L (W i) (D i))
    (w : Filter.Product F W) {n : ℕ} (P : L.Relations n)
    ⦃ys : Fin n → Filter.Product F D⦄ (hys : ys ∈ filterRel F M w P) (j : Fin n) :
    ys j ∈ filterDom F M w := by
  rw [mem_filterDom_rep_iff]
  exact Filter.mem_of_superset hys fun i hi ↦ (M i).relMap_subset_dom (FilterProd.rep w i) P hi j

/-- Monotonicity of filter-product predicate interpretations along `u ≤ v`. -/
theorem filterRel_mono (M : ∀ i, ILStructure L (W i) (D i))
    ⦃u v : Filter.Product F W⦄ (huv : u ≤ v) {n : ℕ} (P : L.Relations n) :
    filterRel F M u P ⊆ filterRel F M v P := by
  intro ys hys
  rw [FilterProd.le_iff_rep] at huv
  exact Filter.mem_of_superset (Filter.inter_mem huv hys) fun i ⟨hle, hmem⟩ ↦
    (M i).relMap_mono hle P hmem

/-- The *filter product* $\prod_{i \in I}^F \mathfrak{M}_i$ of an indexed family `M` of
intuitionistic first-order Kripke structures over an arbitrary filter `F : Filter I`. -/
noncomputable def filterProduct (F : Filter I) (M : ∀ i, ILStructure L (W i) (D i)) :
    ILStructure L (Filter.Product F W) (Filter.Product F D) where
  nonempty_worlds := ⟨FilterProd.mk F fun i ↦ Classical.choice (M i).nonempty_worlds⟩
  dom := filterDom F M
  dom_nonempty := filterDom_nonempty M
  dom_mono := filterDom_mono M
  exists_mem_dom := exists_mem_filterDom M
  constMap c := FilterProd.mk F (fun i ↦ (M i).constMap c)
  relMap := filterRel F M
  relMap_subset_dom := filterRel_subset_dom M
  relMap_mono := filterRel_mono M

@[simp, grind =]
theorem mem_filterProduct_dom_iff (M : ∀ i, ILStructure L (W i) (D i))
    {α : ∀ i, W i} {ξ : ∀ i, D i} :
    FilterProd.mk F ξ ∈ (filterProduct F M).dom (FilterProd.mk F α) ↔
      {i : I | ξ i ∈ (M i).dom (α i)} ∈ F := by
  change FilterProd.mk F ξ ∈ filterDom F M (FilterProd.mk F α) ↔ _
  exact mem_filterDom_iff M

theorem mem_filterProduct_dom_rep_iff (M : ∀ i, ILStructure L (W i) (D i))
    {w : Filter.Product F W} {d : Filter.Product F D} :
    d ∈ (filterProduct F M).dom w ↔
      {i : I | FilterProd.rep d i ∈ (M i).dom (FilterProd.rep w i)} ∈ F :=
  mem_filterDom_rep_iff M

@[simp, grind =]
theorem filterProduct_constMap (M : ∀ i, ILStructure L (W i) (D i)) (c : L.Constants) :
    (filterProduct F M).constMap c = FilterProd.mk F (fun i ↦ (M i).constMap c) := by
  rfl

@[grind =]
theorem mem_filterProduct_definedConsts_iff (M : ∀ i, ILStructure L (W i) (D i))
    {α : ∀ i, W i} {c : L.Constants} :
    c ∈ (filterProduct F M).definedConsts (FilterProd.mk F α) ↔
      {i : I | c ∈ (M i).definedConsts (α i)} ∈ F := by
  simp only [ILStructure.mem_definedConsts_iff, filterProduct_constMap, mem_filterProduct_dom_iff]

@[simp]
theorem mem_filterProduct_relMap_iff (M : ∀ i, ILStructure L (W i) (D i))
    (α : ∀ i, W i) {n : ℕ} (P : L.Relations n) (xs : Fin n → ∀ i, D i) :
    (fun j ↦ FilterProd.mk F (xs j)) ∈ (filterProduct F M).relMap (FilterProd.mk F α) P ↔
      {i : I | (fun j ↦ xs j i) ∈ (M i).relMap (α i) P} ∈ F :=
  mem_filterRel_iff M α P xs

theorem mem_filterProduct_relMap_rep_iff (M : ∀ i, ILStructure L (W i) (D i))
    {w : Filter.Product F W} {n : ℕ} (P : L.Relations n)
    {ys : Fin n → Filter.Product F D} :
    ys ∈ (filterProduct F M).relMap w P ↔
      {i : I | (fun j ↦ FilterProd.rep (ys j) i) ∈ (M i).relMap (FilterProd.rep w i) P} ∈ F := by
  rfl

/-- Commutation of `filterProduct` with parameter constant expansions `ILStructure.withParams`. -/
theorem filterProduct_withParams {P : Type p} (M : ∀ i, ILStructure L (W i) (D i))
    (param : P → ∀ i, D i) :
    (filterProduct F M).withParams (fun a ↦ FilterProd.mk F (param a)) =
      filterProduct F (fun i ↦ (M i).withParams (fun a ↦ param a i)) := by
  refine ILStructure.ext (funext fun w ↦ Set.ext fun d ↦ ?_) (funext fun c ↦ ?_)
    (funext fun w ↦ funext fun {n} ↦ funext fun R ↦ Set.ext fun ys ↦ ?_)
  · obtain ⟨α, rfl⟩ := FilterProd.surjective_mk F W w
    obtain ⟨ξ, rfl⟩ := FilterProd.surjective_mk F D d
    simp
  · cases c with
    | inl c₀ =>
      change ((filterProduct F M).withParams _).constMap ((L.lhomWithConstants P).onFunction c₀) =
        (filterProduct F _).constMap ((L.lhomWithConstants P).onFunction c₀)
      rw [ILStructure.withParams_constMap_inl, filterProduct_constMap, filterProduct_constMap]
      congr 1; funext i
      exact (ILStructure.withParams_constMap_inl (M i) _ c₀).symm
    | inr a =>
      let a' : P := a
      change ((filterProduct F M).withParams _).constMap (L.con a') =
        (filterProduct F _).constMap (L.con a')
      simp
  · cases R with
    | inl R₀ =>
      change ys ∈ ((filterProduct F M).withParams _).relMap w
          ((L.lhomWithConstants P).onRelation R₀) ↔
        ys ∈ (filterProduct F _).relMap w ((L.lhomWithConstants P).onRelation R₀)
      rw [ILStructure.withParams_relMap_inl, mem_filterProduct_relMap_rep_iff,
        mem_filterProduct_relMap_rep_iff]
      simp only [ILStructure.withParams_relMap_inl]
    | inr e => exact Empty.elim e

end FilterProduct

/-! ### Ultraproducts, Product Assignments, and Łoś's Theorem -/

section Ultraproduct

variable {L : Language.{u, v}} {Var : Type z} {I : Type ι}
  {W : I → Type w} [∀ i, PartialOrder (W i)] {D : I → Type d}

/-- The *ultraproduct* $\prod_{i \in I}^F \mathfrak{M}_i$ modulo an ultrafilter `F`. -/
noncomputable def ultraproduct (F : Ultrafilter I) (M : ∀ i, ILStructure L (W i) (D i)) :
    ILStructure L (Filter.Product (F : Filter I) W)
      (Filter.Product (F : Filter I) D) :=
  filterProduct (F : Filter I) M

lemma ultraproduct_def (F : Ultrafilter I) (M : ∀ i, ILStructure L (W i) (D i)) :
    ultraproduct F M = filterProduct (F : Filter I) M := by rfl

@[simp, grind =]
theorem ultraproduct_dom (F : Ultrafilter I) (M : ∀ i, ILStructure L (W i) (D i)) :
    (ultraproduct F M).dom = (filterProduct (F : Filter I) M).dom := by rfl

@[simp, grind =]
theorem ultraproduct_constMap (F : Ultrafilter I) (M : ∀ i, ILStructure L (W i) (D i)) :
    (ultraproduct F M).constMap = (filterProduct (F : Filter I) M).constMap := by rfl

@[simp, grind =]
theorem ultraproduct_relMap (F : Ultrafilter I) (M : ∀ i, ILStructure L (W i) (D i))
    (w : Filter.Product (F : Filter I) W) {n : ℕ} (P : L.Relations n) :
    (ultraproduct F M).relMap w P = (filterProduct (F : Filter I) M).relMap w P := by rfl

/-- Commutation of `ultraproduct` with parameter constant expansions `ILStructure.withParams`. -/
theorem ultraproduct_withParams {P : Type p} (F : Ultrafilter I)
    (M : ∀ i, ILStructure L (W i) (D i)) (param : P → ∀ i, D i) :
    (ultraproduct F M).withParams (fun a ↦ FilterProd.mk (F : Filter I) (param a)) =
      ultraproduct F (fun i ↦ (M i).withParams (fun a ↦ param a i)) :=
  filterProduct_withParams (F := (F : Filter I)) M param

/-- The *product assignment* $\rho_F : \mathrm{Var} \to \prod_{i \in I}^F D_i$ induced by
`ρ : ∀ i, Var → D i`. -/
def prodAssign (F : Filter I) (ρ : ∀ i, Var → D i) (x : Var) : Filter.Product F D :=
  FilterProd.mk F (fun i ↦ ρ i x)

lemma prodAssign_def (F : Filter I) (ρ : ∀ i, Var → D i) :
    prodAssign F ρ = fun x ↦ FilterProd.mk F (fun i ↦ ρ i x) := by rfl

@[simp, grind =]
theorem prodAssign_apply (F : Filter I) (ρ : ∀ i, Var → D i) (x : Var) :
    prodAssign F ρ x = FilterProd.mk F (fun i ↦ ρ i x) := by rfl

@[simp, grind =]
theorem evalTerm_filterProduct_prodAssign (F : Filter I)
    (M : ∀ i, ILStructure L (W i) (D i)) (ρ : ∀ i, Var → D i) (t : IFOLTerm L Var) :
    (filterProduct F M).evalTerm (prodAssign F ρ) t =
      FilterProd.mk F (fun i ↦ (M i).evalTerm (ρ i) t) := by
  cases t <;> simp

@[simp, grind =]
theorem evalTerm_ultraproduct_prodAssign (F : Ultrafilter I)
    (M : ∀ i, ILStructure L (W i) (D i)) (ρ : ∀ i, Var → D i) (t : IFOLTerm L Var) :
    (ultraproduct F M).evalTerm (prodAssign (F : Filter I) ρ) t =
      FilterProd.mk (F : Filter I) (fun i ↦ (M i).evalTerm (ρ i) t) := by
  cases t <;> simp

@[simp, grind =]
theorem updateAssign_prodAssign (F : Filter I)
    (ρ : ∀ i, Var → D i) (x : Var) (ξ : ∀ i, D i) :
    ILStructure.updateAssign (prodAssign F ρ) x (FilterProd.mk F ξ) =
      prodAssign F (fun i ↦ ILStructure.updateAssign (ρ i) x (ξ i)) := by
  classical
  ext y; by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

@[simp]
theorem prodAssign_rep (F : Filter I) (σ : Var → Filter.Product F D) :
    prodAssign F (fun i x ↦ FilterProd.rep (σ x) i) = σ := by ext x; simp

/-- Every assignment into `Filter.Product F D` arises as `prodAssign F ρ`. -/
theorem surjective_prodAssign (F : Filter I) :
    Function.Surjective (prodAssign F (Var := Var) (D := D)) :=
  fun σ ↦ ⟨fun i x ↦ FilterProd.rep (σ x) i, prodAssign_rep F σ⟩

/-- Intuitionistic Łoś's theorem: `(ultraproduct F M)` forces `φ` at `FilterProd.mk F α` under
`prodAssign F ρ` if and only if `{i | (M i).Forces (α i) (ρ i) φ} ∈ F`. This strictly
generalizes the source statement by dropping the redundant free-variable domain assumption. -/
theorem ultraproduct_forces_iff (F : Ultrafilter I)
    (M : ∀ i, ILStructure L (W i) (D i)) (α : ∀ i, W i) (ρ : ∀ i, Var → D i)
    (φ : IFOLFormula L Var) :
    (ultraproduct F M).Forces (FilterProd.mk (F : Filter I) α)
        (prodAssign (F : Filter I) ρ) φ ↔
      {i : I | (M i).Forces (α i) (ρ i) φ} ∈ F := by
  classical
  induction φ generalizing α ρ with
  | atom P ts =>
    simp only [ILStructure.forces_atom, evalTerm_ultraproduct_prodAssign, ultraproduct_relMap,
      mem_filterProduct_relMap_iff, Ultrafilter.mem_coe]
  | bot => simp
  | and ψ χ ih₁ ih₂ =>
    have hset : {i : I | (M i).Forces (α i) (ρ i) (.and ψ χ)} =
        {i : I | (M i).Forces (α i) (ρ i) ψ} ∩ {i : I | (M i).Forces (α i) (ρ i) χ} := by
      ext i; simp
    rw [ILStructure.forces_and, ih₁ α ρ, ih₂ α ρ, hset, ← Ultrafilter.mem_coe,
      ← Ultrafilter.mem_coe, ← Ultrafilter.mem_coe, Filter.inter_mem_iff]
  | or ψ χ ih₁ ih₂ =>
    have hset : {i : I | (M i).Forces (α i) (ρ i) (.or ψ χ)} =
        {i : I | (M i).Forces (α i) (ρ i) ψ} ∪ {i : I | (M i).Forces (α i) (ρ i) χ} := by
      ext i; simp
    rw [ILStructure.forces_or, ih₁ α ρ, ih₂ α ρ, hset, Ultrafilter.union_mem_iff]
  | imp ψ χ ih₁ ih₂ =>
    rw [ILStructure.forces_imp]
    constructor
    · intro himp
      by_contra hnot
      let S : Set I := {i : I | ¬ (M i).Forces (α i) (ρ i) (.imp ψ χ)}
      have hS : S ∈ (F : Filter I) :=
        Ultrafilter.mem_coe.mpr (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
      have hex : ∀ i ∈ S,
          ∃ b : W i, α i ≤ b ∧ (M i).Forces b (ρ i) ψ ∧ ¬ (M i).Forces b (ρ i) χ := by
        intro i hi
        change ¬ (M i).Forces (α i) (ρ i) (.imp ψ χ) at hi
        rw [ILStructure.forces_imp] at hi; push Not at hi; exact hi
      let β : ∀ i, W i := fun i ↦ if hi : i ∈ S then (hex i hi).choose else α i
      have hle : FilterProd.mk (F : Filter I) α ≤ FilterProd.mk (F : Filter I) β := by
        rw [FilterProd.mk_le_mk_iff]
        refine Filter.Eventually.of_forall fun i ↦ ?_
        dsimp only [β]; split_ifs with hi
        · exact (hex i hi).choose_spec.1
        · exact le_refl _
      have hψF : {i : I | (M i).Forces (β i) (ρ i) ψ} ∈ F := by
        rw [← Ultrafilter.mem_coe]
        refine Filter.mem_of_superset hS fun i hi ↦ ?_
        change (M i).Forces (β i) (ρ i) ψ
        dsimp only [β]; split_ifs
        exact (hex i hi).choose_spec.2.1
      have hχnotF : {i : I | (M i).Forces (β i) (ρ i) χ} ∉ F := by
        rw [← Ultrafilter.compl_mem_iff_notMem, ← Ultrafilter.mem_coe]
        refine Filter.mem_of_superset hS fun i hi ↦ ?_
        change ¬ (M i).Forces (β i) (ρ i) χ
        dsimp only [β]; split_ifs
        exact (hex i hi).choose_spec.2.2
      exact hχnotF ((ih₂ β ρ).mp (himp hle ((ih₁ β ρ).mpr hψF)))
    · intro himpF w' hle hψ
      obtain ⟨β, rfl⟩ := FilterProd.surjective_mk (F : Filter I) W w'
      rw [FilterProd.mk_le_mk_iff] at hle
      have hψF := Ultrafilter.mem_coe.mpr ((ih₁ β ρ).mp hψ)
      have himpF' := Ultrafilter.mem_coe.mpr himpF
      refine (ih₂ β ρ).mpr (Ultrafilter.mem_coe.mp ?_)
      refine Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem himpF' hle) hψF) ?_
      rintro i ⟨⟨h₁, h₂⟩, h₃⟩
      exact (ILStructure.forces_imp (M i) (α i) (ρ i) ψ χ).mp h₁ h₂ h₃
  | all x ψ ih =>
    rw [ILStructure.forces_all]
    constructor
    · intro hall
      by_contra hnot
      let S : Set I := {i : I | ¬ (M i).Forces (α i) (ρ i) (.all x ψ)}
      have hS : S ∈ (F : Filter I) :=
        Ultrafilter.mem_coe.mpr (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
      have hex : ∀ i ∈ S, ∃ b : W i, α i ≤ b ∧
          ∃ d ∈ (M i).dom b, ¬ (M i).Forces b (ILStructure.updateAssign (ρ i) x d) ψ := by
        intro i hi
        change ¬ (M i).Forces (α i) (ρ i) (.all x ψ) at hi
        rw [ILStructure.forces_all] at hi; push Not at hi; exact hi
      let β : ∀ i, W i := fun i ↦ if hi : i ∈ S then (hex i hi).choose else α i
      let ξ : ∀ i, D i := fun i ↦
        if hi : i ∈ S then (hex i hi).choose_spec.2.choose else ((M i).dom_nonempty (β i)).some
      have hle : FilterProd.mk (F : Filter I) α ≤ FilterProd.mk (F : Filter I) β := by
        rw [FilterProd.mk_le_mk_iff]
        refine Filter.Eventually.of_forall fun i ↦ ?_
        dsimp only [β]; split_ifs with hi
        · exact (hex i hi).choose_spec.1
        · exact le_refl _
      have hdom : FilterProd.mk (F : Filter I) ξ ∈
          (ultraproduct F M).dom (FilterProd.mk (F : Filter I) β) := by
        rw [ultraproduct_dom, mem_filterProduct_dom_iff]
        refine Filter.Eventually.of_forall fun i ↦ ?_
        by_cases hi : i ∈ S
        · dsimp only [ξ, β]; split_ifs
          exact (hex i hi).choose_spec.2.choose_spec.1
        · dsimp only [ξ]; split_ifs
          exact ((M i).dom_nonempty (β i)).some_mem
      have hψ := hall hle (FilterProd.mk (F : Filter I) ξ) hdom
      rw [updateAssign_prodAssign, ih] at hψ
      have hψnot : {i : I | (M i).Forces (β i) (ILStructure.updateAssign (ρ i) x (ξ i)) ψ} ∉ F := by
        rw [← Ultrafilter.compl_mem_iff_notMem, ← Ultrafilter.mem_coe]
        refine Filter.mem_of_superset hS fun i hi ↦ ?_
        change ¬ (M i).Forces (β i) (ILStructure.updateAssign (ρ i) x (ξ i)) ψ
        dsimp only [β, ξ]; split_ifs
        exact (hex i hi).choose_spec.2.choose_spec.2
      exact hψnot hψ
    · intro hallF w' hle d hd
      obtain ⟨β, rfl⟩ := FilterProd.surjective_mk (F : Filter I) W w'
      obtain ⟨ξ, rfl⟩ := FilterProd.surjective_mk (F : Filter I) D d
      rw [FilterProd.mk_le_mk_iff] at hle
      rw [ultraproduct_dom, mem_filterProduct_dom_iff] at hd
      have hallF' := Ultrafilter.mem_coe.mpr hallF
      rw [updateAssign_prodAssign, ih, ← Ultrafilter.mem_coe]
      refine Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hallF' hle) hd) ?_
      rintro i ⟨⟨h₁, h₂⟩, h₃⟩
      exact (ILStructure.forces_all (M i) (α i) (ρ i) x ψ).mp h₁ h₂ (ξ i) h₃
  | ex x ψ ih =>
    rw [ILStructure.forces_ex]
    constructor
    · rintro ⟨d, hd, hψ⟩
      obtain ⟨ξ, rfl⟩ := FilterProd.surjective_mk (F : Filter I) D d
      rw [ultraproduct_dom, mem_filterProduct_dom_iff] at hd
      rw [updateAssign_prodAssign, ih] at hψ
      have hψ' := Ultrafilter.mem_coe.mpr hψ
      rw [← Ultrafilter.mem_coe]
      refine Filter.mem_of_superset (Filter.inter_mem hd hψ') fun i ⟨h₁, h₂⟩ ↦ ?_
      exact (ILStructure.forces_ex (M i) (α i) (ρ i) x ψ).mpr ⟨ξ i, h₁, h₂⟩
    · intro hexF
      let S : Set I := {i : I | (M i).Forces (α i) (ρ i) (.ex x ψ)}
      have hS : S ∈ (F : Filter I) := Ultrafilter.mem_coe.mpr hexF
      have hex : ∀ i ∈ S,
          ∃ d ∈ (M i).dom (α i), (M i).Forces (α i) (ILStructure.updateAssign (ρ i) x d) ψ :=
        fun i hi ↦ (ILStructure.forces_ex (M i) (α i) (ρ i) x ψ).mp hi
      let ξ : ∀ i, D i := fun i ↦
        if hi : i ∈ S then (hex i hi).choose else ((M i).dom_nonempty (α i)).some
      have hdom : FilterProd.mk (F : Filter I) ξ ∈
          (ultraproduct F M).dom (FilterProd.mk (F : Filter I) α) := by
        rw [ultraproduct_dom, mem_filterProduct_dom_iff]
        refine Filter.Eventually.of_forall fun i ↦ ?_
        dsimp only [ξ]; split_ifs with hi
        · exact (hex i hi).choose_spec.1
        · exact ((M i).dom_nonempty (α i)).some_mem
      refine ⟨FilterProd.mk (F : Filter I) ξ, hdom, ?_⟩
      rw [updateAssign_prodAssign, ih, ← Ultrafilter.mem_coe]
      refine Filter.mem_of_superset hS fun i hi ↦ ?_
      change (M i).Forces (α i) (ILStructure.updateAssign (ρ i) x (ξ i)) ψ
      dsimp only [ξ]; split_ifs
      exact (hex i hi).choose_spec.2

end Ultraproduct

/-! ### Ultrapowers, Elementary Embeddings, and Natural Ultrapower Embedding -/

/-- The *ultrapower* $\mathfrak{M}^* = \prod_{i \in I}^F \mathfrak{M}$ of `M` modulo `F`. -/
noncomputable def ultrapower {L : Language.{u, v}} {I : Type ι} (F : Ultrafilter I)
    {W : Type w} [PartialOrder W] {D : Type d} (M : ILStructure L W D) :
    ILStructure L (Filter.Product (F : Filter I) (fun _ : I ↦ W))
      (Filter.Product (F : Filter I) (fun _ : I ↦ D)) :=
  ultraproduct F (fun _ : I ↦ M)

lemma ultrapower_def {L : Language.{u, v}} {I : Type ι} (F : Ultrafilter I)
    {W : Type w} [PartialOrder W] {D : Type d} (M : ILStructure L W D) :
    ultrapower F M = ultraproduct F (fun _ : I ↦ M) := by rfl

theorem ultrapower_eq_filterProduct {L : Language.{u, v}} {I : Type ι} (F : Ultrafilter I)
    {W : Type w} [PartialOrder W] {D : Type d} (M : ILStructure L W D) :
    ultrapower F M = filterProduct (F : Filter I) (fun _ : I ↦ M) := by rfl

/-- An *elementary embedding* $(\epsilon, \eta)$ between `ILStructure`s `M` and `M'`. -/
structure ElementaryEmbedding (Var : Type z) {L : Language.{u, v}}
    {W : Type w} [PartialOrder W] {D : Type d} {W' : Type w'} [PartialOrder W'] {D' : Type d'}
    (M : ILStructure L W D) (M' : ILStructure L W' D') : Type (max u v z w d w' d') where
  /-- Injective map $\epsilon : W \to W'$ on worlds. -/
  worldMap : W → W'
  /-- Injective map $\eta : D_{\mathfrak{M}} \to D_{\mathfrak{M}'}$ on individuals. -/
  domMap : D → D'
  /-- Injectivity of `worldMap`. -/
  worldMap_injective : Function.Injective worldMap
  /-- Injectivity of `domMap`. -/
  domMap_injective : Function.Injective domMap
  /-- Preservation and reflection of forcing under `worldMap` and `domMap ∘ ρ`. -/
  forces_iff : ∀ (w : W) (ρ : Var → D) (φ : IFOLFormula L Var),
    M.Forces w ρ φ ↔ M'.Forces (worldMap w) (domMap ∘ ρ) φ

namespace ElementaryEmbedding

variable {Var : Type z} {L : Language.{u, v}} {W : Type w} [PartialOrder W] {D : Type d}
  {W' : Type w'} [PartialOrder W'] {D' : Type d'}
  {M : ILStructure L W D} {M' : ILStructure L W' D'}

/-- An elementary embedding preserves and reflects single-variable forcing `ForcesAt1`. -/
theorem forcesAt1_iff (e : ElementaryEmbedding Var M M') (w : W) (x : Var) (d : D)
    (φ : IFOLFormula L Var) :
    M.ForcesAt1 w x d φ ↔ M'.ForcesAt1 (e.worldMap w) x (e.domMap d) φ := by
  rw [ILStructure.forcesAt1_eq_forces_const, ILStructure.forcesAt1_eq_forces_const,
    e.forces_iff w (fun _ ↦ d) φ]
  rfl

/-- An elementary embedding preserves and reflects consecution separation. -/
theorem separates_iff (e : ElementaryEmbedding Var M M') (w : W) (ρ : Var → D)
    (Γ Δ : Set (IFOLFormula L Var)) :
    M.Separates w ρ Γ Δ ↔ M'.Separates (e.worldMap w) (e.domMap ∘ ρ) Γ Δ := by
  simp only [ILStructure.separates_iff, e.forces_iff]

end ElementaryEmbedding

section UltrapowerEmbedding

variable {L : Language.{u, v}} {I : Type ι} {W : Type w} [PartialOrder W] {D : Type d}

private theorem const_setOf_mem_ultrafilter_iff (F : Ultrafilter I) (P : Prop) :
    {_i : I | P} ∈ (F : Filter I) ↔ P := by
  refine ⟨fun h ↦ ?_, fun h ↦ Filter.Eventually.of_forall fun _ ↦ h⟩
  obtain ⟨_, hi⟩ := F.nonempty_of_mem (Ultrafilter.mem_coe.mp h)
  exact hi

/-- Constant-class world map $\epsilon : W \to \prod_{i \in I}^F W$, $w \mapsto w^*$. -/
def ultrapowerWorldMap (F : Ultrafilter I) {W : Type w} (w : W) :
    Filter.Product (F : Filter I) (fun _ : I ↦ W) :=
  FilterProd.mk (F : Filter I) (fun _ ↦ w)

lemma ultrapowerWorldMap_def (F : Ultrafilter I) {W : Type w} (w : W) :
    ultrapowerWorldMap F w = FilterProd.mk (F : Filter I) (fun _ ↦ w) := by rfl

/-- Constant-class individual map $\eta : D \to \prod_{i \in I}^F D$, $d \mapsto d^*$. -/
def ultrapowerDomMap (F : Ultrafilter I) {D : Type d} (d : D) :
    Filter.Product (F : Filter I) (fun _ : I ↦ D) :=
  FilterProd.mk (F : Filter I) (fun _ ↦ d)

lemma ultrapowerDomMap_def (F : Ultrafilter I) {D : Type d} (d : D) :
    ultrapowerDomMap F d = FilterProd.mk (F : Filter I) (fun _ ↦ d) := by rfl

theorem ultrapowerWorldMap_injective (F : Ultrafilter I) {W : Type w} :
    Function.Injective (ultrapowerWorldMap F (W := W)) := by
  intro w₁ w₂ h
  rwa [ultrapowerWorldMap_def, ultrapowerWorldMap_def, FilterProd.mk_eq_mk_iff,
    const_setOf_mem_ultrafilter_iff] at h

theorem ultrapowerDomMap_injective (F : Ultrafilter I) {D : Type d} :
    Function.Injective (ultrapowerDomMap F (D := D)) := by
  intro d₁ d₂ h
  rwa [ultrapowerDomMap_def, ultrapowerDomMap_def, FilterProd.mk_eq_mk_iff,
    const_setOf_mem_ultrafilter_iff] at h

@[simp, grind =]
theorem ultrapowerWorldMap_le_iff (F : Ultrafilter I) {w₁ w₂ : W} :
    ultrapowerWorldMap F w₁ ≤ ultrapowerWorldMap F w₂ ↔ w₁ ≤ w₂ := by
  rw [ultrapowerWorldMap_def, ultrapowerWorldMap_def, FilterProd.mk_le_mk_iff,
    const_setOf_mem_ultrafilter_iff]

/-- Domain preservation and reflection along the natural ultrapower embedding. -/
@[simp, grind =]
theorem mem_ultrapower_dom_iff (F : Ultrafilter I) (M : ILStructure L W D) (w : W) (d : D) :
    ultrapowerDomMap F d ∈ (ultrapower F M).dom (ultrapowerWorldMap F w) ↔ d ∈ M.dom w := by
  rw [ultrapower_eq_filterProduct, ultrapowerDomMap_def, ultrapowerWorldMap_def,
    mem_filterProduct_dom_iff, const_setOf_mem_ultrafilter_iff]

@[simp, grind =]
theorem ultrapower_constMap (F : Ultrafilter I) (M : ILStructure L W D) (c : L.Constants) :
    (ultrapower F M).constMap c = ultrapowerDomMap F (M.constMap c) := by rfl

/-- Natural elementary embedding of `M` into its ultrapower `ultrapower F M`. -/
def ultrapowerElementaryEmbedding (Var : Type z) (F : Ultrafilter I) (M : ILStructure L W D) :
    ElementaryEmbedding Var M (ultrapower F M) where
  worldMap := ultrapowerWorldMap F
  domMap := ultrapowerDomMap F
  worldMap_injective := ultrapowerWorldMap_injective F
  domMap_injective := ultrapowerDomMap_injective F
  forces_iff w ρ φ := by
    have hρ : ultrapowerDomMap F ∘ ρ = prodAssign (F : Filter I) (fun _ : I ↦ ρ) := rfl
    rw [hρ, ultrapower_def, ultrapowerWorldMap_def, ultraproduct_forces_iff,
      ← Ultrafilter.mem_coe, const_setOf_mem_ultrafilter_iff]

@[simp, grind =]
theorem ultrapowerElementaryEmbedding_worldMap (Var : Type z) (F : Ultrafilter I)
    (M : ILStructure L W D) :
    (ultrapowerElementaryEmbedding Var F M).worldMap = ultrapowerWorldMap F := by rfl

@[simp, grind =]
theorem ultrapowerElementaryEmbedding_domMap (Var : Type z) (F : Ultrafilter I)
    (M : ILStructure L W D) :
    (ultrapowerElementaryEmbedding Var F M).domMap = ultrapowerDomMap F := by rfl

end UltrapowerEmbedding

/-! ### Ultraproduct Separation and Compactness of Semantic Consequence -/

/-- Type of all finite subconsecutions of $\langle \Gamma : \Delta \rangle$. -/
abbrev FiniteSubconsecution {L : Language.{u, v}} {Var : Type z}
    (Γ Δ : Set (IFOLFormula L Var)) : Type (max u v z) :=
  {C' : Consecution L Var // C'.IsFiniteSubconsecution ⟨Γ, Δ⟩}

/-- Ultraproduct compactness for consecutions: if every `i : FiniteSubconsecution Γ Δ` is
separated by `(M i, w i, ρ i)`, then some ultraproduct over `FiniteSubconsecution Γ Δ` separates
`Γ` and `Δ`. -/
theorem ultraproduct_compactness {L : Language.{u, v}} {Var : Type z}
    (Γ Δ : Set (IFOLFormula L Var))
    {W : FiniteSubconsecution Γ Δ → Type w} [∀ i, PartialOrder (W i)]
    {D : FiniteSubconsecution Γ Δ → Type d}
    (M : ∀ i : FiniteSubconsecution Γ Δ, ILStructure L (W i) (D i))
    (w : ∀ i : FiniteSubconsecution Γ Δ, W i)
    (ρ : ∀ i : FiniteSubconsecution Γ Δ, Var → D i)
    (hsep : ∀ i : FiniteSubconsecution Γ Δ, (M i).Separates (w i) (ρ i) i.1.ant i.1.succ) :
    ∃ F : Ultrafilter (FiniteSubconsecution Γ Δ),
      (ultraproduct F M).Separates
        (FilterProd.mk (F : Filter (FiniteSubconsecution Γ Δ)) w)
        (prodAssign (F : Filter (FiniteSubconsecution Γ Δ)) ρ) Γ Δ := by
  classical
  let tail : FiniteSubconsecution Γ Δ → Set (FiniteSubconsecution Γ Δ) :=
    fun i₀ ↦ {i | i₀.1.ant ⊆ i.1.ant ∧ i₀.1.succ ⊆ i.1.succ}
  let G : Filter (FiniteSubconsecution Γ Δ) := ⨅ i₀, Filter.principal (tail i₀)
  have hG : G.NeBot := by
    rw [Filter.neBot_iff]; intro hbot
    have hempty : (∅ : Set (FiniteSubconsecution Γ Δ)) ∈ G := by simp [hbot]
    rw [Filter.mem_iInf_finite] at hempty
    rcases hempty with ⟨t, ht⟩
    rw [Filter.iInf_principal_finset, Filter.mem_principal] at ht
    have hu_fin : Consecution.IsFiniteSubconsecution
        ⟨⋃ i₀ ∈ t, i₀.1.ant, ⋃ i₀ ∈ t, i₀.1.succ⟩ ⟨Γ, Δ⟩ :=
      Consecution.isFiniteSubconsecution_iff.mpr
        ⟨⟨Set.iUnion₂_subset fun i₀ _ ↦ (Consecution.isFiniteSubconsecution_iff.mp i₀.2).1.1,
          Set.iUnion₂_subset fun i₀ _ ↦ (Consecution.isFiniteSubconsecution_iff.mp i₀.2).1.2⟩,
          t.finite_toSet.biUnion fun i₀ _ ↦ (Consecution.isFiniteSubconsecution_iff.mp i₀.2).2.1,
          t.finite_toSet.biUnion fun i₀ _ ↦ (Consecution.isFiniteSubconsecution_iff.mp i₀.2).2.2⟩
    let u : FiniteSubconsecution Γ Δ := ⟨⟨⋃ i₀ ∈ t, i₀.1.ant, ⋃ i₀ ∈ t, i₀.1.succ⟩, hu_fin⟩
    have hu : u ∈ ⋂ i₀ ∈ t, tail i₀ := Set.mem_iInter₂.mpr fun i₀ hi₀ ↦
      ⟨Set.subset_biUnion_of_mem (u := fun j : FiniteSubconsecution Γ Δ ↦ j.1.ant) hi₀,
        Set.subset_biUnion_of_mem (u := fun j : FiniteSubconsecution Γ Δ ↦ j.1.succ) hi₀⟩
    exact Set.notMem_empty u (ht hu)
  let F : Ultrafilter (FiniteSubconsecution Γ Δ) := Ultrafilter.of G
  have hF_tail : ∀ i₀ : FiniteSubconsecution Γ Δ, tail i₀ ∈ F := fun i₀ ↦ by
    rw [← Ultrafilter.mem_coe, ← Filter.le_principal_iff]
    exact (Ultrafilter.of_le G).trans (iInf_le _ i₀)
  refine ⟨F, ILStructure.separates_iff.mpr ⟨fun γ hγ ↦ ?_, fun δ hδ ↦ ?_⟩⟩
  · rw [ultraproduct_forces_iff, ← Ultrafilter.mem_coe]
    let i₀ : FiniteSubconsecution Γ Δ := ⟨⟨{γ}, ∅⟩, Consecution.isFiniteSubconsecution_iff.mpr
      ⟨⟨Set.singleton_subset_iff.mpr hγ, Set.empty_subset _⟩,
        Set.finite_singleton γ, Set.finite_empty⟩⟩
    refine Filter.mem_of_superset (Ultrafilter.mem_coe.mpr (hF_tail i₀)) fun i hi ↦ ?_
    exact (ILStructure.separates_iff.mp (hsep i)).1 γ (hi.1 (Set.mem_singleton γ))
  · rw [ultraproduct_forces_iff, ← Ultrafilter.compl_mem_iff_notMem, ← Ultrafilter.mem_coe]
    let i₀ : FiniteSubconsecution Γ Δ := ⟨⟨∅, {δ}⟩, Consecution.isFiniteSubconsecution_iff.mpr
      ⟨⟨Set.empty_subset _, Set.singleton_subset_iff.mpr hδ⟩,
        Set.finite_empty, Set.finite_singleton δ⟩⟩
    refine Filter.mem_of_superset (Ultrafilter.mem_coe.mpr (hF_tail i₀)) fun i hi ↦ ?_
    exact (ILStructure.separates_iff.mp (hsep i)).2 δ (hi.2 (Set.mem_singleton δ))

/-- Compactness of global semantic consequence: if `Γ ⊨ Δ`, then there exist finite subsets
`Γ₀ ⊆ Γ` and `Δ₀ ⊆ Δ` such that `Γ₀ ⊨ Δ₀`. -/
theorem entails_compactness {L : Language.{u, v}} {Var : Type z}
    {Γ Δ : Set (IFOLFormula L Var)} (h : Entails.{u, v, z, w} Γ Δ) :
    ∃ Γ₀ Δ₀ : Set (IFOLFormula L Var),
      Γ₀ ⊆ Γ ∧ Δ₀ ⊆ Δ ∧ Γ₀.Finite ∧ Δ₀.Finite ∧ Entails.{u, v, z, w} Γ₀ Δ₀ := by
  classical
  by_contra hnot; push Not at hnot
  have hex : ∀ i : FiniteSubconsecution Γ Δ,
      ∃ (W : Type (max u v z w)) (D : Type (max u v z w)) (_ : PartialOrder W)
        (M : ILStructure L W D) (u : W) (ρ : Var → D), M.Separates u ρ i.1.ant i.1.succ := by
    intro i
    obtain ⟨⟨hΓ, hΔ⟩, hΓfin, hΔfin⟩ := Consecution.isFiniteSubconsecution_iff.mp i.2
    have hi := hnot i.1.ant i.1.succ hΓ hΔ hΓfin hΔfin
    rw [entails_def] at hi; push Not at hi
    rcases hi with ⟨W, D, inst, M, u, ρ, hsep⟩; exact ⟨W, D, inst, M, u, ρ, hsep⟩
  choose W D inst M u ρ hsep using hex
  obtain ⟨F, hFsep⟩ := ultraproduct_compactness Γ Δ M u ρ hsep
  rw [entails_def] at h
  exact h (ultraproduct F M)
    (FilterProd.mk (F : Filter (FiniteSubconsecution Γ Δ)) u)
    (prodAssign (F : Filter (FiniteSubconsecution Γ Δ)) ρ) hFsep

/-- Compactness of world-local one-variable consequence: if `LocEntails1 x Γ Δ`, then there exist
finite subsets `Γ₀ ⊆ Γ` and `Δ₀ ⊆ Δ` such that `LocEntails1 x Γ₀ Δ₀`. -/
theorem locEntails1_compactness {L : Language.{u, v}} {Var : Type z} {x : Var}
    {Γ Δ : Set (IFOLFormula L Var)} (h : LocEntails1.{u, v, z, w} x Γ Δ) :
    ∃ Γ₀ Δ₀ : Set (IFOLFormula L Var),
      Γ₀ ⊆ Γ ∧ Δ₀ ⊆ Δ ∧ Γ₀.Finite ∧ Δ₀.Finite ∧ LocEntails1.{u, v, z, w} x Γ₀ Δ₀ := by
  classical
  by_contra hnot; push Not at hnot
  have hex : ∀ i : FiniteSubconsecution Γ Δ,
      ∃ (W : Type (max u v z w)) (D : Type (max u v z w)) (_ : PartialOrder W)
        (M : ILStructure L W D) (u : W) (d : D), M.SeparatesAt1 u x d i.1.ant i.1.succ := by
    intro i
    obtain ⟨⟨hΓ, hΔ⟩, hΓfin, hΔfin⟩ := Consecution.isFiniteSubconsecution_iff.mp i.2
    have hi := hnot i.1.ant i.1.succ hΓ hΔ hΓfin hΔfin
    rw [locEntails1_def] at hi; push Not at hi
    rcases hi with ⟨W, D, inst, M, u, d, hsep⟩; exact ⟨W, D, inst, M, u, d, hsep⟩
  choose W D inst M u d hd_spec using hex
  let ρ : ∀ i, Var → D i := fun i _ ↦ d i
  have hsep : ∀ i, (M i).Separates (u i) (ρ i) i.1.ant i.1.succ := fun i ↦ by
    obtain ⟨_, hant, hsucc⟩ := ILStructure.separatesAt1_iff.mp (hd_spec i)
    exact ILStructure.separates_iff.mpr
      ⟨fun φ hφ ↦ (ILStructure.forcesAt1_eq_forces_const (M i) (u i) x (d i) φ).mp (hant φ hφ),
        fun ψ hψ hψ' ↦
          hsucc ψ hψ ((ILStructure.forcesAt1_eq_forces_const (M i) (u i) x (d i) ψ).mpr hψ')⟩
  obtain ⟨F, hFsep⟩ := ultraproduct_compactness Γ Δ M u ρ hsep
  let uF := FilterProd.mk (F : Filter (FiniteSubconsecution Γ Δ)) u
  let dF := FilterProd.mk (F : Filter (FiniteSubconsecution Γ Δ)) d
  have hdF_dom : dF ∈ (ultraproduct F M).dom uF := by
    rw [ultraproduct_dom, mem_filterProduct_dom_iff]
    exact Filter.Eventually.of_forall fun i ↦ (ILStructure.separatesAt1_iff.mp (hd_spec i)).1
  have hρF : prodAssign (F : Filter (FiniteSubconsecution Γ Δ)) ρ = fun _ ↦ dF := rfl
  rw [hρF, ILStructure.separates_iff] at hFsep
  have hsepAt1 : (ultraproduct F M).SeparatesAt1 uF x dF Γ Δ :=
    ILStructure.separatesAt1_iff.mpr
      ⟨hdF_dom,
        fun φ hφ ↦ (ILStructure.forcesAt1_eq_forces_const (ultraproduct F M) uF x dF φ).mpr
          (hFsep.1 φ hφ),
        fun ψ hψ hψ' ↦ hFsep.2 ψ hψ
          ((ILStructure.forcesAt1_eq_forces_const (ultraproduct F M) uF x dF ψ).mp hψ')⟩
  rw [locEntails1_def] at h
  exact h (ultraproduct F M) uF dF hsepAt1

end Papers.arxiv_2606_31879
