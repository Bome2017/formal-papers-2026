module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghilain Bergeron, Vincent Trélat, "BARReL:
   a modern backend for Atelier B in Lean", arXiv:2606.20121, https://arxiv.org/abs/2606.20121.
   Original paper copyright (c) 2026 Ghilain Bergeron and Vincent Trélat, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2606_20121.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith

/-!
# BARReL Builtins Library, Atelier B WD Equivalence, and `DerivFalse`

This module formalizes the B builtins theorems, well-definedness (WD) characterizations, examples,
and soundness counterexamples from Sections 3 and 5 of Bergeron and Trélat, *"BARReL: a modern
backend for Atelier B in Lean"* (`arXiv:2606.20121`).

## Main results

- Relational and functional-relation laws (`main.tex:636-686`, Table 2): `dom_eq_of_mem_tfun`,
  `mem_bij_iff_injTFun_cod`, `dom_domRestr`, `dom_domSubtr`, `cod_ranRestr`, `cod_ranSubtr`,
  `dom_override`, `idRel_mem_bij`, `lambdaRel_mem_tfun`, and `bApp` / `bCard` / `bSize` APIs.
- Extrema WD and computational lemmas (Listings 3–4, `main.tex:825-848`): `minWD_singleton`,
  `minWD_of_finite`, `minWD_interval`, `interval_mem_fin1`, `bMin_singleton`, `bMin_interval`,
  plus `bMin_union`, `bMin_union_singleton`, and dual `bMax` results.
- Atelier B WD equivalence on `ℤ` (Remark, `main.tex:704-714`): `minWD_iff_atelierB_WD` and
  `maxWD_iff_atelierB_WD`, together with prose-clarification counterexamples
  `not_minWD_iff_inter_natural_nonempty`, `not_maxWD_iff_inter_nonpos_nonempty`, and
  `not_minWD_Ioi_zero_real` (`main.tex:706`).
- Running WD extraction example (`main.tex:759-788`): `example_min_nonpos`.
- Soundness / `DerivFalse` example (Section 5, `main.tex:1084-1100`): `derivFalse_unprovable`
  and `not_minWD_empty`.
-/

public section

namespace Papers.arxiv_2606_20121

universe u v

/-! ### Relational and functional-relation laws (Section 3.1 & Table 2) -/

/-- For any total function `f ∈ A ⟶ B`, its domain `f.dom` equals `A` (`main.tex:685`). -/
theorem dom_eq_of_mem_tfun {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ⟶ B) : f.dom = A :=
  (mem_tfun.mp hf).2

/-- The domain of a relation `R ∈ A ⟷ B` is a subset of `A`. -/
theorem dom_subset_of_mem_rels {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {R : SetRel α β} (hR : R ∈ A ⟷ B) : R.dom ⊆ A := by
  intro x hx
  rcases SetRel.mem_dom.mp hx with ⟨y, hxy⟩
  exact (mem_rels.mp hR hxy).1

/-- The range of a relation `R ∈ A ⟷ B` is a subset of `B`. -/
theorem cod_subset_of_mem_rels {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {R : SetRel α β} (hR : R ∈ A ⟷ B) : R.cod ⊆ B := by
  intro y hy
  rcases SetRel.mem_cod.mp hy with ⟨x, hxy⟩
  exact (mem_rels.mp hR hxy).2

/-- Every total function `f ∈ A ⟶ B` is a partial function `f ∈ A ⇸ B`. -/
theorem mem_pfun_of_mem_tfun {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ⟶ B) : f ∈ A ⇸ B :=
  (mem_tfun.mp hf).1

/-- Every total injection `f ∈ A ↣ B` is a total function `f ∈ A ⟶ B`. -/
theorem mem_tfun_of_mem_injTFun {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ↣ B) : f ∈ A ⟶ B :=
  (mem_injTFun.mp hf).2

/-- Every total injection `f ∈ A ↣ B` is a partial injection `f ∈ A ⤔ B`. -/
theorem mem_pinj_of_mem_injTFun {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ↣ B) : f ∈ A ⤔ B :=
  (mem_injTFun.mp hf).1

/-- Every partial injection `f ∈ A ⤔ B` is a partial function `f ∈ A ⇸ B`. -/
theorem mem_pfun_of_mem_pinj {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ⤔ B) : f ∈ A ⇸ B :=
  (mem_pinj.mp hf).1

/-- A total injection `f ∈ A ↣ B` with `f.cod = B` is a bijection `f ∈ A ⤖ B`. -/
theorem mem_bij_iff_injTFun_cod {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} : f ∈ A ⤖ B ↔ f ∈ A ↣ B ∧ f.cod = B := by
  constructor
  · intro hf
    rcases mem_bij.mp hf with ⟨hinj, htsurj⟩
    exact ⟨hinj, (mem_psurj.mp (mem_tsurj.mp htsurj).1).2⟩
  · rintro ⟨hinj, hcod⟩
    have htf : f ∈ A ⟶ B := mem_tfun_of_mem_injTFun hinj
    have hpf : f ∈ A ⇸ B := mem_pfun_of_mem_tfun htf
    exact mem_bij.mpr ⟨hinj, mem_tsurj.mpr ⟨mem_psurj.mpr ⟨hpf, hcod⟩, htf⟩⟩

/-- Every partial function `f ∈ A ⇸ B` is a total function from its domain to its range. -/
theorem mem_tfun_self_dom_cod {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ⇸ B) : f ∈ f.dom ⟶ f.cod := by
  refine mem_tfun.mpr ⟨mem_pfun.mpr ⟨?_, (mem_pfun.mp hf).2⟩, rfl⟩
  intro p hp
  exact ⟨SetRel.mem_dom.mpr ⟨p.2, hp⟩, SetRel.mem_cod.mpr ⟨p.1, hp⟩⟩

/-- Domain of domain restriction: `(E ◁ R).dom = E ∩ R.dom`. -/
theorem dom_domRestr {α : Type u} {β : Type v} (E : Set α) (R : SetRel α β) :
    (E ◁ R).dom = E ∩ R.dom := by
  ext x
  simp only [SetRel.mem_dom, mem_domRestr, Set.mem_inter_iff]
  constructor
  · rintro ⟨y, hxy, hxE⟩
    exact ⟨hxE, y, hxy⟩
  · rintro ⟨hxE, y, hxy⟩
    exact ⟨y, hxy, hxE⟩

/-- Domain of domain subtraction: `(E ⩤ R).dom = R.dom \ E`. -/
theorem dom_domSubtr {α : Type u} {β : Type v} (E : Set α) (R : SetRel α β) :
    (E ⩤ R).dom = R.dom \ E := by
  ext x
  simp only [SetRel.mem_dom, mem_domSubtr, Set.mem_sdiff]
  constructor
  · rintro ⟨y, hxy, hxE⟩
    exact ⟨⟨y, hxy⟩, hxE⟩
  · rintro ⟨⟨y, hxy⟩, hxE⟩
    exact ⟨y, hxy, hxE⟩

/-- Range of range restriction: `(R ▷ F).cod = R.cod ∩ F`. -/
theorem cod_ranRestr {α : Type u} {β : Type v} (R : SetRel α β) (F : Set β) :
    (R ▷ F).cod = R.cod ∩ F := by
  ext y
  simp only [SetRel.mem_cod, mem_ranRestr, Set.mem_inter_iff]
  constructor
  · rintro ⟨x, hxy, hyF⟩
    exact ⟨⟨x, hxy⟩, hyF⟩
  · rintro ⟨⟨x, hxy⟩, hyF⟩
    exact ⟨x, hxy, hyF⟩

/-- Range of range subtraction: `(R ⩥ F).cod = R.cod \ F`. -/
theorem cod_ranSubtr {α : Type u} {β : Type v} (R : SetRel α β) (F : Set β) :
    (R ⩥ F).cod = R.cod \ F := by
  ext y
  simp only [SetRel.mem_cod, mem_ranSubtr, Set.mem_sdiff]
  constructor
  · rintro ⟨x, hxy, hyF⟩
    exact ⟨⟨x, hxy⟩, hyF⟩
  · rintro ⟨⟨x, hxy⟩, hyF⟩
    exact ⟨x, hxy, hyF⟩

/-- Domain of relational overriding: `(override R₁ R₂).dom = R₁.dom ∪ R₂.dom`. -/
theorem dom_override {α : Type u} {β : Type v} (R₁ R₂ : SetRel α β) :
    (override R₁ R₂).dom = R₁.dom ∪ R₂.dom := by
  ext x
  simp only [SetRel.mem_dom, mem_override, Set.mem_union]
  constructor
  · rintro ⟨y, ⟨hxy, _⟩ | hxy⟩
    · exact Or.inl ⟨y, hxy⟩
    · exact Or.inr ⟨y, hxy⟩
  · rintro (⟨y, hxy⟩ | ⟨y, hxy⟩)
    · by_cases hx : x ∈ R₂.dom
      · rcases SetRel.mem_dom.mp hx with ⟨z, hxz⟩
        exact ⟨z, Or.inr hxz⟩
      · exact ⟨y, Or.inl ⟨hxy, hx⟩⟩
    · exact ⟨y, Or.inr hxy⟩

/-- The identity relation `idRel A` is a bijection on `A`. -/
theorem idRel_mem_bij {α : Type u} (A : Set α) : idRel A ∈ A ⤖ A := by
  have hpf : idRel A ∈ A ⇸ A := by
    refine mem_pfun.mpr ⟨?_, ?_⟩
    · intro p hp
      rcases mem_idRel.mp hp with ⟨heq, hmem⟩
      exact ⟨hmem, heq ▸ hmem⟩
    · intro x y z hxy hxz
      exact (mem_idRel.mp hxy).1.symm.trans (mem_idRel.mp hxz).1
  have hdom : (idRel A).dom = A := by
    ext x
    simp only [SetRel.mem_dom, mem_idRel]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨x, rfl, hx⟩⟩
  have hcod : (idRel A).cod = A := by
    ext y
    simp only [SetRel.mem_cod, mem_idRel]
    exact ⟨fun ⟨_, heq, hx⟩ ↦ heq ▸ hx, fun hy ↦ ⟨y, rfl, hy⟩⟩
  have hpinj : idRel A ∈ A ⤔ A := by
    refine mem_pinj.mpr ⟨hpf, ?_⟩
    intro x y z hxz hyz
    exact (mem_idRel.mp hxz).1.trans (mem_idRel.mp hyz).1.symm
  exact mem_bij_iff_injTFun_cod.mpr ⟨mem_injTFun.mpr ⟨hpinj, mem_tfun.mpr ⟨hpf, hdom⟩⟩, hcod⟩

/-- Lambda abstraction produces a total function when `f` maps `A` into `B`. -/
theorem lambdaRel_mem_tfun {α : Type u} {β : Type v} {A : Set α} {B : Set β} {f : α → β}
    (hf : ∀ a ∈ A, f a ∈ B) : lambdaRel A f ∈ A ⟶ B := by
  refine mem_tfun.mpr ⟨mem_pfun.mpr ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases mem_lambdaRel.mp hp with ⟨hp1, hp2⟩
    exact ⟨hp1, hp2.symm ▸ hf p.1 hp1⟩
  · intro x y z hxy hxz
    exact (mem_lambdaRel.mp hxy).2.trans (mem_lambdaRel.mp hxz).2.symm
  · ext x
    simp only [SetRel.mem_dom, mem_lambdaRel]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨f x, hx, rfl⟩⟩

/-- The image of a relation's domain equals its range. -/
theorem image_dom_eq_cod {α : Type u} {β : Type v} (R : SetRel α β) :
    R.image R.dom = R.cod := by
  ext y
  simp only [SetRel.mem_image, SetRel.mem_dom, SetRel.mem_cod]
  exact ⟨fun ⟨x, _, hxy⟩ ↦ ⟨x, hxy⟩, fun ⟨x, hxy⟩ ↦ ⟨x, ⟨y, hxy⟩, hxy⟩⟩

/-- Relational image distributes over set union. -/
theorem image_union {α : Type u} {β : Type v} (R : SetRel α β) (E₁ E₂ : Set α) :
    R.image (E₁ ∪ E₂) = R.image E₁ ∪ R.image E₂ := by
  ext y
  simp only [SetRel.mem_image, Set.mem_union]
  constructor
  · rintro ⟨x, hx₁ | hx₂, hxy⟩
    · exact Or.inl ⟨x, hx₁, hxy⟩
    · exact Or.inr ⟨x, hx₂, hxy⟩
  · rintro (⟨x, hx₁, hxy⟩ | ⟨x, hx₂, hxy⟩)
    · exact ⟨x, Or.inl hx₁, hxy⟩
    · exact ⟨x, Or.inr hx₂, hxy⟩

/-! ### Function application `AppWD` and `bApp` (Listing 2, `main.tex:733-740`) -/

/-- A partial function `f ∈ A ⇸ B` is well-defined at every `x ∈ f.dom`. -/
theorem appWD_of_mem_pfun {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ⇸ B) {x : α} (hx : x ∈ f.dom) : AppWD f x :=
  ⟨mem_tfun_self_dom_cod hf, hx⟩

/-- A total function `f ∈ A ⟶ B` is well-defined at every `x ∈ A`. -/
theorem appWD_of_mem_tfun {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ⟶ B) {x : α} (hx : x ∈ A) : AppWD f x :=
  appWD_of_mem_pfun (mem_pfun_of_mem_tfun hf) ((dom_eq_of_mem_tfun hf).symm ▸ hx)

/-- A total injection `f ∈ A ↣ B` is well-defined at every `x ∈ A`. -/
theorem appWD_of_mem_injTFun {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ↣ B) {x : α} (hx : x ∈ A) : AppWD f x :=
  appWD_of_mem_tfun (mem_tfun_of_mem_injTFun hf) hx

/-- Application equality `bApp f x wd = y` is equivalent to pair membership `(x, y) ∈ f`. -/
theorem bApp_eq_iff {α : Type u} {β : Type v} {f : SetRel α β} {x : α} (wd : AppWD f x)
    {y : β} : bApp f x wd = y ↔ (x, y) ∈ f :=
  ⟨fun h ↦ h ▸ pair_bApp_mem wd, bApp_eq_of_mem wd⟩

/-- The value `bApp f x wd` belongs to `f.cod`. -/
theorem bApp_mem_cod {α : Type u} {β : Type v} {f : SetRel α β} {x : α} (wd : AppWD f x) :
    bApp f x wd ∈ f.cod :=
  SetRel.mem_cod.mpr ⟨x, pair_bApp_mem wd⟩

/-- For `f ∈ A ⇸ B`, `bApp f x wd` belongs to `B`. -/
theorem bApp_mem_of_mem_pfun {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ⇸ B) {x : α} (wd : AppWD f x) : bApp f x wd ∈ B :=
  ((mem_pfun.mp hf).1 (pair_bApp_mem wd)).2

/-- For `x ∈ E`, `bApp f x wd` belongs to the relational image `f.image E`. -/
theorem bApp_mem_image {α : Type u} {β : Type v} {f : SetRel α β} {E : Set α} {x : α}
    (hx : x ∈ E) (wd : AppWD f x) : bApp f x wd ∈ f.image E :=
  SetRel.mem_image.mpr ⟨x, hx, pair_bApp_mem wd⟩

/-- The relational image of a singleton `{x}` under a well-defined functional relation is
`{bApp f x wd}`. -/
theorem image_singleton_eq_bApp {α : Type u} {β : Type v} {f : SetRel α β} {x : α}
    (wd : AppWD f x) : f.image {x} = {bApp f x wd} := by
  ext y
  simp only [SetRel.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl, hxy⟩
    exact (bApp_eq_of_mem wd hxy).symm
  · rintro rfl
    exact ⟨x, rfl, pair_bApp_mem wd⟩

/-- Image membership under a partial function in terms of `bApp`. -/
theorem mem_image_iff_of_pfun {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ⇸ B) {E : Set α} {y : β} :
    y ∈ f.image E ↔ ∃ x ∈ E, ∃ wd : AppWD f x, bApp f x wd = y := by
  constructor
  · intro hy
    rcases SetRel.mem_image.mp hy with ⟨x, hxE, hxy⟩
    have wd : AppWD f x := appWD_of_mem_pfun hf (SetRel.mem_dom.mpr ⟨y, hxy⟩)
    exact ⟨x, hxE, wd, bApp_eq_of_mem wd hxy⟩
  · rintro ⟨x, hxE, wd, rfl⟩
    exact bApp_mem_image hxE wd

/-- Injectivity of `bApp` for a partial injection `f ∈ A ⤔ B`. -/
theorem bApp_injective_of_mem_pinj {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ⤔ B) {x₁ x₂ : α} (wd₁ : AppWD f x₁) (wd₂ : AppWD f x₂)
    (heq : bApp f x₁ wd₁ = bApp f x₂ wd₂) : x₁ = x₂ := by
  have h₁ : (x₁, bApp f x₂ wd₂) ∈ f := heq ▸ pair_bApp_mem wd₁
  exact (mem_pinj.mp hf).2 h₁ (pair_bApp_mem wd₂)

/-- Beta-reduction for `bApp` applied to `lambdaRel A f`. -/
theorem bApp_lambdaRel {α : Type u} {β : Type v} {A : Set α} {f : α → β} {x : α}
    (hx : x ∈ A) (wd : AppWD (lambdaRel A f) x) : bApp (lambdaRel A f) x wd = f x :=
  bApp_eq_of_mem wd (mem_lambdaRel.mpr ⟨hx, rfl⟩)

/-- If `x ∉ f.dom`, then `AppWD f x` is false. -/
theorem not_appWD_of_notMem_dom {α : Type u} {β : Type v} {f : SetRel α β} {x : α}
    (hx : x ∉ f.dom) : ¬ AppWD f x :=
  fun wd ↦ hx wd.isInDomain

/-! ### Cardinality `CardWD` / `bCard` and Sequence `SizeWD` / `bSize` -/

/-- Every set in `bFin A` satisfies `CardWD`. -/
theorem cardWD_of_mem_bFin {α : Type u} {A S : Set α} (h : S ∈ bFin A) : CardWD S :=
  ⟨finite_of_mem_bFin h⟩

/-- Every set in `bFin1 A` satisfies `CardWD`. -/
theorem cardWD_of_mem_bFin1 {α : Type u} {A S : Set α} (h : S ∈ bFin1 A) : CardWD S :=
  ⟨finite_of_mem_bFin1 h⟩

/-- `bCard S wd` is always non-negative. -/
theorem bCard_nonneg {α : Type u} {S : Set α} (wd : CardWD S) : 0 ≤ bCard S wd := by
  rw [bCard_eq_ncard]
  exact Int.natCast_nonneg _

/-- Every non-empty finite set `S ∈ bFin1 A` has cardinality at least `1`. -/
theorem one_le_bCard_of_mem_bFin1 {α : Type u} {A S : Set α} (h : S ∈ bFin1 A) :
    1 ≤ bCard S (cardWD_of_mem_bFin1 h) := by
  rw [bCard_eq_ncard]
  have hpos : 0 < S.ncard := (Set.ncard_pos (finite_of_mem_bFin1 h)).mpr (nonempty_of_mem_bFin1 h)
  exact_mod_cast hpos

/-- Every integer interval `bInterval lo hi` is finite. -/
theorem bInterval_finite (lo hi : ℤ) : (bInterval lo hi).Finite := by
  rw [bInterval_eq_Icc]
  exact Set.finite_Icc lo hi

/-- Every integer interval `bInterval lo hi` satisfies `CardWD`. -/
theorem cardWD_interval (lo hi : ℤ) : CardWD (bInterval lo hi) :=
  ⟨bInterval_finite lo hi⟩

/-- Cardinality of a non-empty integer interval `lo .. hi`: `hi - lo + 1`. -/
theorem bCard_interval {lo hi : ℤ} (h : lo ≤ hi) :
    bCard (bInterval lo hi) (cardWD_interval lo hi) = hi - lo + 1 := by
  rw [bCard_eq_ncard, bInterval_eq_Icc]
  have hset : (Set.Icc lo hi : Set ℤ) = ↑(Finset.Icc lo hi) := by
    ext z
    simp only [Set.mem_Icc, Finset.mem_coe, Finset.mem_Icc]
  rw [hset, Set.ncard_coe_finset, Int.card_Icc]
  omega

/-- Cardinality of `1 .. n` for `0 ≤ n` equals `n`. -/
theorem bCard_interval_one {n : ℤ} (hn : 0 ≤ n) :
    bCard (bInterval 1 n) (cardWD_interval 1 n) = n := by
  rcases hn.eq_or_lt with rfl | hpos
  · rw [bCard_eq_ncard, bInterval_eq_Icc]
    have hempty : Set.Icc (1 : ℤ) 0 = ∅ := Set.Icc_eq_empty (by omega)
    rw [hempty, Set.ncard_empty]
    rfl
  · have h1 : (1 : ℤ) ≤ n := by omega
    rw [bCard_interval h1]
    omega

/-- Bijective finite sets have equal `bCard`. -/
theorem bCard_eq_of_mem_bij {α : Type u} {β : Type v} {A : Set α} {B : Set β}
    {f : SetRel α β} (hf : f ∈ A ⤖ B) (wdA : CardWD A) (wdB : CardWD B) :
    bCard A wdA = bCard B wdB := by
  rcases mem_bij_iff_injTFun_cod.mp hf with ⟨hinj, hcod⟩
  have htf : f ∈ A ⟶ B := mem_tfun_of_mem_injTFun hinj
  have hpinj : f ∈ A ⤔ B := mem_pinj_of_mem_injTFun hinj
  have hcard : wdA.isFinite.toFinset.card = wdB.isFinite.toFinset.card := by
    refine Finset.card_bij
      (fun a ha ↦ bApp f a (appWD_of_mem_tfun htf (wdA.isFinite.mem_toFinset.mp ha)))
      (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun b hb ↦ ?_)
    · exact wdB.isFinite.mem_toFinset.mpr
        (bApp_mem_of_mem_pfun (mem_pfun_of_mem_tfun htf) _)
    · exact bApp_injective_of_mem_pinj hpinj _ _ heq
    · have hb' : b ∈ f.cod := hcod.symm ▸ wdB.isFinite.mem_toFinset.mp hb
      rcases SetRel.mem_cod.mp hb' with ⟨a, hab⟩
      have ha : a ∈ A := (dom_eq_of_mem_tfun htf) ▸ SetRel.mem_dom.mpr ⟨b, hab⟩
      exact ⟨a, wdA.isFinite.mem_toFinset.mpr ha, bApp_eq_of_mem _ hab⟩
  rw [bCard_eq_ncard, bCard_eq_ncard, Set.ncard_eq_toFinset_card A wdA.isFinite,
    Set.ncard_eq_toFinset_card B wdB.isFinite, hcard]

/-- An infinite set cannot satisfy `CardWD`. -/
theorem not_cardWD_infinite {α : Type u} {S : Set α} (h : S.Infinite) : ¬ CardWD S :=
  fun wd ↦ h wd.isFinite

/-- Every sequence `s ∈ bSeq A` satisfies `SizeWD`. -/
theorem sizeWD_of_mem_bSeq {α : Type u} {A : Set α} {s : SetRel ℤ α} (hs : s ∈ bSeq A) :
    SizeWD s := by
  rcases mem_bSeq.mp hs with ⟨n, hn, htf⟩
  refine ⟨mem_bSeq.mpr ⟨n, hn, mem_tfun.mpr ⟨mem_pfun.mpr ⟨?_, (mem_pfun.mp (mem_tfun.mp htf).1).2⟩,
    (mem_tfun.mp htf).2⟩⟩⟩
  intro p hp
  exact ⟨((mem_pfun.mp (mem_tfun.mp htf).1).1 hp).1, trivial⟩

/-- `bSize s wd` is always non-negative. -/
theorem bSize_nonneg {α : Type u} {s : SetRel ℤ α} (wd : SizeWD s) : 0 ≤ bSize s wd :=
  (bSize_spec wd).1

/-- Two integer intervals `1 .. m` and `1 .. n` with `0 ≤ m` and `0 ≤ n` are equal iff `m = n`. -/
theorem bInterval_one_eq_iff {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    bInterval 1 m = bInterval 1 n ↔ m = n := by
  constructor
  · intro heq
    have hc : bCard (bInterval 1 m) (cardWD_interval 1 m) =
        bCard (bInterval 1 n) (cardWD_interval 1 n) := by
      simp only [bCard_eq_ncard, heq]
    rwa [bCard_interval_one hm, bCard_interval_one hn] at hc
  · rintro rfl
    rfl

/-- If `s ∈ (1 .. n) ⟶ A` with `0 ≤ n`, then `bSize s wd = n`. -/
theorem bSize_eq_of_mem_tfun {α : Type u} {A : Set α} {s : SetRel ℤ α} {n : ℤ}
    (hn : 0 ≤ n) (hs : s ∈ bInterval 1 n ⟶ A) (wd : SizeWD s) : bSize s wd = n := by
  have hspec := bSize_spec wd
  have hdom : bInterval 1 (bSize s wd) = bInterval 1 n :=
    (dom_eq_of_mem_tfun hspec.2).symm.trans (dom_eq_of_mem_tfun hs)
  exact (bInterval_one_eq_iff hspec.1 hn).mp hdom

/-- For any well-defined sequence `s`, `bSize s wd` equals the cardinality of its domain. -/
theorem bSize_eq_bCard_dom {α : Type u} {s : SetRel ℤ α} (wd : SizeWD s) :
    ∃ wdDom : CardWD s.dom, bSize s wd = bCard s.dom wdDom := by
  have hspec := bSize_spec wd
  have hdom : s.dom = bInterval 1 (bSize s wd) := dom_eq_of_mem_tfun hspec.2
  have wdDom : CardWD s.dom := ⟨hdom ▸ bInterval_finite 1 (bSize s wd)⟩
  refine ⟨wdDom, ?_⟩
  rw [bCard_eq_ncard, hdom, ← bCard_eq_ncard (cardWD_interval 1 (bSize s wd)),
    bCard_interval_one hspec.1]

/-! ### Extrema WD and computational lemmas (Listings 3–4, `main.tex:825-848`) -/

/-- `MinWD S` is equivalent to the existence of a least element `IsLeast S x`. -/
theorem minWD_iff_exists_isLeast {α : Type u} [PartialOrder α] {S : Set α} :
    MinWD S ↔ ∃ x, IsLeast S x :=
  ⟨fun wd ↦ wd.isBoundedBelow, fun h ↦ ⟨h⟩⟩

/-- `MaxWD S` is equivalent to the existence of a greatest element `IsGreatest S x`. -/
theorem maxWD_iff_exists_isGreatest {α : Type u} [PartialOrder α] {S : Set α} :
    MaxWD S ↔ ∃ x, IsGreatest S x :=
  ⟨fun wd ↦ wd.isBoundedAbove, fun h ↦ ⟨h⟩⟩

/-- Every singleton `{a}` in a partial order has a well-defined minimum
(`min.WD_singleton`, Listing 3, `main.tex:827-828`). -/
theorem minWD_singleton {α : Type u} [PartialOrder α] {a : α} : MinWD ({a} : Set α) :=
  ⟨⟨a, Set.mem_singleton a, fun _ hy ↦ le_of_eq (Set.mem_singleton_iff.mp hy).symm⟩⟩

/-- Every singleton `{a}` in a partial order has a well-defined maximum. -/
theorem maxWD_singleton {α : Type u} [PartialOrder α] {a : α} : MaxWD ({a} : Set α) :=
  ⟨⟨a, Set.mem_singleton a, fun _ hy ↦ le_of_eq (Set.mem_singleton_iff.mp hy)⟩⟩

/-- Every non-empty finite subset `S ∈ FIN₁(A)` of a linear order has a well-defined minimum
(`min.WD_of_finite`, Listing 3, `main.tex:830-831`). -/
theorem minWD_of_finite {α : Type u} [LinearOrder α] {S A : Set α} (h : S ∈ bFin1 A) :
    MinWD S := by
  have hfin : S.Finite := finite_of_mem_bFin1 h
  have hne : hfin.toFinset.Nonempty := by
    rcases nonempty_of_mem_bFin1 h with ⟨x, hx⟩
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  refine ⟨⟨hfin.toFinset.min' hne, hfin.mem_toFinset.mp (Finset.min'_mem _ hne), fun y hy ↦ ?_⟩⟩
  exact Finset.min'_le _ _ (hfin.mem_toFinset.mpr hy)

/-- Every non-empty finite subset `S ∈ FIN₁(A)` of a linear order has a well-defined maximum. -/
theorem maxWD_of_finite {α : Type u} [LinearOrder α] {S A : Set α} (h : S ∈ bFin1 A) :
    MaxWD S := by
  have hfin : S.Finite := finite_of_mem_bFin1 h
  have hne : hfin.toFinset.Nonempty := by
    rcases nonempty_of_mem_bFin1 h with ⟨x, hx⟩
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  refine ⟨⟨hfin.toFinset.max' hne, hfin.mem_toFinset.mp (Finset.max'_mem _ hne), fun y hy ↦ ?_⟩⟩
  exact Finset.le_max' _ _ (hfin.mem_toFinset.mpr hy)

/-- Every non-empty integer interval `lo .. hi` (`lo ≤ hi`) has a well-defined minimum
(`min.WD_interval`, Listing 3, `main.tex:833-834`). -/
theorem minWD_interval {lo hi : ℤ} (h : lo ≤ hi) : MinWD (bInterval lo hi) :=
  ⟨⟨lo, mem_bInterval.mpr ⟨le_rfl, h⟩, fun _ hy ↦ (mem_bInterval.mp hy).1⟩⟩

/-- Every non-empty integer interval `lo .. hi` (`lo ≤ hi`) has a well-defined maximum. -/
theorem maxWD_interval {lo hi : ℤ} (h : lo ≤ hi) : MaxWD (bInterval lo hi) :=
  ⟨⟨hi, mem_bInterval.mpr ⟨h, le_rfl⟩, fun _ hy ↦ (mem_bInterval.mp hy).2⟩⟩

/-- Every non-empty integer interval `lo .. hi` (`lo ≤ hi`) belongs to `FIN₁(INTEGER)`
(`interval.FIN₁_mem`, Listing 4, `main.tex:840-841`). -/
theorem interval_mem_fin1 {lo hi : ℤ} (h : lo ≤ hi) :
    bInterval lo hi ∈ bFin1 bInteger :=
  mem_bFin1.mpr ⟨fun z _ ↦ mem_bInteger z, bInterval_finite lo hi,
    ⟨lo, mem_bInterval.mpr ⟨le_rfl, h⟩⟩⟩

/-- The minimum of a singleton `{a}` is `a`
(`min.of_singleton`, Listing 4, `main.tex:843-844`). -/
@[simp]
theorem bMin_singleton {α : Type u} [PartialOrder α] {a : α} :
    bMin ({a} : Set α) minWD_singleton = a :=
  bMin_eq_of_isLeast minWD_singleton (Set.mem_singleton a)
    (fun _ hy ↦ le_of_eq (Set.mem_singleton_iff.mp hy).symm)

/-- The maximum of a singleton `{a}` is `a`. -/
@[simp]
theorem bMax_singleton {α : Type u} [PartialOrder α] {a : α} :
    bMax ({a} : Set α) maxWD_singleton = a :=
  bMax_eq_of_isGreatest maxWD_singleton (Set.mem_singleton a)
    (fun _ hy ↦ le_of_eq (Set.mem_singleton_iff.mp hy))

/-- The minimum of a non-empty integer interval `lo .. hi` is `lo`
(`interval.min_eq`, Listing 4, `main.tex:846-847`, and prose `main.tex:685`). -/
@[simp]
theorem bMin_interval {lo hi : ℤ} (h : lo ≤ hi) :
    bMin (bInterval lo hi) (minWD_interval h) = lo :=
  bMin_eq_of_isLeast (minWD_interval h) (mem_bInterval.mpr ⟨le_rfl, h⟩)
    (fun _ hy ↦ (mem_bInterval.mp hy).1)

/-- The maximum of a non-empty integer interval `lo .. hi` is `hi`. -/
@[simp]
theorem bMax_interval {lo hi : ℤ} (h : lo ≤ hi) :
    bMax (bInterval lo hi) (maxWD_interval h) = hi :=
  bMax_eq_of_isGreatest (maxWD_interval h) (mem_bInterval.mpr ⟨h, le_rfl⟩)
    (fun _ hy ↦ (mem_bInterval.mp hy).2)

/-- Characterization of `bMin S wd = x` as `x` being the least element of `S`. -/
theorem bMin_eq_iff {α : Type u} [PartialOrder α] {S : Set α} (wd : MinWD S) {x : α} :
    bMin S wd = x ↔ x ∈ S ∧ ∀ y ∈ S, x ≤ y :=
  ⟨fun h ↦ h ▸ ⟨bMin_mem wd, fun _ hy ↦ bMin_le wd hy⟩,
   fun ⟨hx, hle⟩ ↦ bMin_eq_of_isLeast wd hx hle⟩

/-- Characterization of `bMax S wd = x` as `x` being the greatest element of `S`. -/
theorem bMax_eq_iff {α : Type u} [PartialOrder α] {S : Set α} (wd : MaxWD S) {x : α} :
    bMax S wd = x ↔ x ∈ S ∧ ∀ y ∈ S, y ≤ x :=
  ⟨fun h ↦ h ▸ ⟨bMax_mem wd, fun _ hy ↦ le_bMax wd hy⟩,
   fun ⟨hx, hge⟩ ↦ bMax_eq_of_isGreatest wd hx hge⟩

/-- The union of two sets admitting minima in a linear order admits a minimum. -/
theorem minWD_union {α : Type u} [LinearOrder α] {S T : Set α}
    (wdS : MinWD S) (wdT : MinWD T) : MinWD (S ∪ T) := by
  by_cases h : bMin S wdS ≤ bMin T wdT
  · refine ⟨⟨bMin S wdS, Or.inl (bMin_mem wdS), ?_⟩⟩
    rintro y (hyS | hyT)
    · exact bMin_le wdS hyS
    · exact h.trans (bMin_le wdT hyT)
  · refine ⟨⟨bMin T wdT, Or.inr (bMin_mem wdT), ?_⟩⟩
    rintro y (hyS | hyT)
    · exact (le_of_not_ge h).trans (bMin_le wdS hyS)
    · exact bMin_le wdT hyT

/-- Minimum of a binary union in a linear order. -/
theorem bMin_union {α : Type u} [LinearOrder α] {S T : Set α}
    (wdS : MinWD S) (wdT : MinWD T) (wdST : MinWD (S ∪ T)) :
    bMin (S ∪ T) wdST = min (bMin S wdS) (bMin T wdT) := by
  by_cases h : bMin S wdS ≤ bMin T wdT
  · rw [min_eq_left h]
    refine bMin_eq_of_isLeast wdST (Or.inl (bMin_mem wdS)) ?_
    rintro y (hyS | hyT)
    · exact bMin_le wdS hyS
    · exact h.trans (bMin_le wdT hyT)
  · rw [min_eq_right (le_of_not_ge h)]
    refine bMin_eq_of_isLeast wdST (Or.inr (bMin_mem wdT)) ?_
    rintro y (hyS | hyT)
    · exact (le_of_not_ge h).trans (bMin_le wdS hyS)
    · exact bMin_le wdT hyT

/-- Minimum after adjoining a single element `x`: `if x < min(S) then x else min(S)`. -/
theorem bMin_union_singleton {α : Type u} [LinearOrder α] {S : Set α} {x : α}
    (wdS : MinWD S) (wdSx : MinWD (S ∪ {x})) :
    bMin (S ∪ {x}) wdSx = if x < bMin S wdS then x else bMin S wdS := by
  rw [bMin_union wdS minWD_singleton wdSx, bMin_singleton]
  split_ifs with hlt
  · exact min_eq_right hlt.le
  · exact min_eq_left (le_of_not_gt hlt)

/-! ### Atelier B WD equivalence on `ℤ` (Remark, `main.tex:704-714`) -/

/-- On `ℤ`, `MinWD S` is equivalent to `S` being non-empty and bounded below. -/
theorem minWD_iff_nonempty_bddBelow_int {S : Set ℤ} :
    MinWD S ↔ S.Nonempty ∧ BddBelow S := by
  constructor
  · intro wd
    exact ⟨⟨bMin S wd, bMin_mem wd⟩, ⟨bMin S wd, fun _ hy ↦ bMin_le wd hy⟩⟩
  · rintro ⟨hne, b, hb⟩
    rcases Int.exists_least_of_bdd ⟨b, fun y hy ↦ hb hy⟩ hne with ⟨m, hmS, hmle⟩
    exact ⟨⟨m, hmS, hmle⟩⟩

/-- On `ℤ`, `MaxWD S` is equivalent to `S` being non-empty and bounded above. -/
theorem maxWD_iff_nonempty_bddAbove_int {S : Set ℤ} :
    MaxWD S ↔ S.Nonempty ∧ BddAbove S := by
  constructor
  · intro wd
    exact ⟨⟨bMax S wd, bMax_mem wd⟩, ⟨bMax S wd, fun _ hy ↦ le_bMax wd hy⟩⟩
  · rintro ⟨hne, b, hb⟩
    rcases Int.exists_greatest_of_bdd ⟨b, fun y hy ↦ hb hy⟩ hne with ⟨M, hMS, hMge⟩
    exact ⟨⟨M, hMS, hMge⟩⟩

/-- Equivalence between BARReL's `min.WD` and Atelier B's WD condition for integer minimum
(`min.WD_iff_AtelierB_WD`, Remark, `main.tex:709-710`):
`MinWD S ↔ S ≠ ∅ ∧ S ∩ (INTEGER \ NATURAL) ∈ FIN INTEGER`. -/
theorem minWD_iff_atelierB_WD {S : Set ℤ} :
    MinWD S ↔ S ≠ ∅ ∧ S ∩ (bInteger \ bNatural) ∈ bFin bInteger := by
  rw [minWD_iff_nonempty_bddBelow_int, Set.nonempty_iff_ne_empty, mem_bFin]
  constructor
  · rintro ⟨hne, b, hb⟩
    refine ⟨hne, fun z _ ↦ mem_bInteger z, ?_⟩
    refine (Set.finite_Icc b 0).subset ?_
    intro z hz
    have hzb : b ≤ z := hb hz.1
    have hz0 : z < 0 := lt_of_not_ge (mem_bNatural.not.mp hz.2.2)
    exact ⟨hzb, hz0.le⟩
  · rintro ⟨hne, _, hfin⟩
    refine ⟨hne, ?_⟩
    by_cases hneg : (S ∩ (bInteger \ bNatural)).Nonempty
    · have hfin1 : S ∩ (bInteger \ bNatural) ∈ bFin1 bInteger :=
        mem_bFin1.mpr ⟨fun z _ ↦ mem_bInteger z, hfin, hneg⟩
      rcases (minWD_of_finite hfin1).isBoundedBelow with ⟨m, hm, hmle⟩
      refine ⟨m, fun y hy ↦ ?_⟩
      by_cases hy0 : 0 ≤ y
      · have hm0 : m < 0 := lt_of_not_ge (mem_bNatural.not.mp hm.2.2)
        exact hm0.le.trans hy0
      · exact hmle y ⟨hy, mem_bInteger y, mem_bNatural.not.mpr hy0⟩
    · refine ⟨0, fun y hy ↦ ?_⟩
      by_contra hlt
      exact hneg ⟨y, hy, mem_bInteger y, mem_bNatural.not.mpr hlt⟩

/-- Equivalence between BARReL's `max.WD` and Atelier B's WD condition for integer maximum
(`max.WD_iff_AtelierB_WD`, Remark, `main.tex:711-712`):
`MaxWD S ↔ S ≠ ∅ ∧ S ∩ NATURAL ∈ FIN INTEGER`. -/
theorem maxWD_iff_atelierB_WD {S : Set ℤ} :
    MaxWD S ↔ S ≠ ∅ ∧ S ∩ bNatural ∈ bFin bInteger := by
  rw [maxWD_iff_nonempty_bddAbove_int, Set.nonempty_iff_ne_empty, mem_bFin]
  constructor
  · rintro ⟨hne, b, hb⟩
    refine ⟨hne, fun z _ ↦ mem_bInteger z, ?_⟩
    refine (Set.finite_Icc 0 b).subset ?_
    intro z hz
    exact ⟨mem_bNatural.mp hz.2, hb hz.1⟩
  · rintro ⟨hne, _, hfin⟩
    refine ⟨hne, ?_⟩
    by_cases hpos : (S ∩ bNatural).Nonempty
    · have hfin1 : S ∩ bNatural ∈ bFin1 bInteger :=
        mem_bFin1.mpr ⟨fun z _ ↦ mem_bInteger z, hfin, hpos⟩
      rcases (maxWD_of_finite hfin1).isBoundedAbove with ⟨M, hM, hMge⟩
      refine ⟨M, fun y hy ↦ ?_⟩
      by_cases hy0 : 0 ≤ y
      · exact hMge y ⟨hy, mem_bNatural.mpr hy0⟩
      · exact (le_of_not_ge hy0).trans (mem_bNatural.mp hM.2)
    · refine ⟨0, fun y hy ↦ ?_⟩
      by_contra hgt
      exact hpos ⟨y, hy, mem_bNatural.mpr (le_of_not_ge hgt)⟩

/-! ### Prose clarification counterexamples for Remark (`main.tex:706`) -/

/-- Counterexample showing that the informal prose paraphrase in Remark (`main.tex:706`,
"non-empty when intersected with `ℕ`") is not equivalent to `MinWD` on `ℤ`: `S = {-1}` admits a
minimum while `S ∩ NATURAL = ∅`. -/
theorem not_minWD_iff_inter_natural_nonempty :
    ¬ ∀ S : Set ℤ, MinWD S ↔ (S ∩ bNatural).Nonempty := by
  intro h
  have hwd : MinWD ({(-1 : ℤ)} : Set ℤ) := minWD_singleton
  rcases (h {(-1 : ℤ)}).mp hwd with ⟨z, hz1, hz2⟩
  have hz : z = -1 := Set.mem_singleton_iff.mp hz1
  have hge : 0 ≤ z := mem_bNatural.mp hz2
  omega

/-- Counterexample showing that the informal prose paraphrase in Remark (`main.tex:706`,
"non-empty when intersected with `-ℕ`") is not equivalent to `MaxWD` on `ℤ`: `S = {1}` admits a
maximum while `S ∩ {z | z ≤ 0} = ∅`. -/
theorem not_maxWD_iff_inter_nonpos_nonempty :
    ¬ ∀ S : Set ℤ, MaxWD S ↔ (S ∩ { z : ℤ | z ≤ 0 }).Nonempty := by
  intro h
  have hwd : MaxWD ({(1 : ℤ)} : Set ℤ) := maxWD_singleton
  rcases (h {(1 : ℤ)}).mp hwd with ⟨z, hz1, hz2⟩
  have hz : z = 1 := Set.mem_singleton_iff.mp hz1
  have hle : z ≤ 0 := hz2
  omega

/-- Counterexample on `ℝ` clarifying Remark (`main.tex:706-707`): `Set.Ioi (0 : ℝ)` is non-empty
and bounded below, yet admits no least element (`¬ MinWD (Set.Ioi (0 : ℝ))`). Listing 2's formal
definition `MinWD` (`∃ x ∈ S, ∀ y ∈ S, x ≤ y`) accurately captures existence of a minimum. -/
theorem not_minWD_Ioi_zero_real :
    (Set.Ioi (0 : ℝ)).Nonempty ∧ BddBelow (Set.Ioi (0 : ℝ)) ∧ ¬ MinWD (Set.Ioi (0 : ℝ)) := by
  refine ⟨⟨1, by norm_num⟩, ⟨0, fun _ hx ↦ le_of_lt hx⟩, ?_⟩
  intro wd
  rcases wd.isBoundedBelow with ⟨x, hxpos, hxle⟩
  have hx : 0 < x := hxpos
  have hhalf : x / 2 ∈ Set.Ioi (0 : ℝ) := half_pos hx
  have hle : x ≤ x / 2 := hxle (x / 2) hhalf
  linarith

/-! ### Running WD extraction example (`main.tex:759-788`) -/

/-- Formalization of the running WD-extraction example (`main.tex:759-788`): every non-empty
finite set `S ∈ FIN₁(INTEGER)` whose elements are non-positive has `min(S) ≤ 0`. -/
theorem example_min_nonpos (S : Set ℤ) (h₁ : S ∈ bFin1 bInteger)
    (h₂ : ∀ x ∈ S, x ≤ 0) : bMin S (minWD_of_finite h₁) ≤ 0 :=
  h₂ (bMin S (minWD_of_finite h₁)) (bMin_mem (minWD_of_finite h₁))

/-! ### Section 5 `DerivFalse` and empty-set WD unprovability (`main.tex:1084-1100`) -/

/-- The contradictory assertion of machine `DerivFalse` (Section 5, `main.tex:1084-1100`),
`∃ x, x ∈ INTEGER ∧ x ∉ INTEGER`, is refutable in Lean. -/
theorem derivFalse_unprovable : ¬ ∃ x : ℤ, x ∈ bInteger ∧ x ∉ bInteger := by
  rintro ⟨x, _, hnot⟩
  exact hnot (mem_bInteger x)

/-- The empty set never satisfies `MinWD`, so `min(∅)` cannot be formed in BARReL's dependent-type
encoding (Section 5, `main.tex:1094, 1107`). -/
theorem not_minWD_empty {α : Type u} [PartialOrder α] : ¬ MinWD (∅ : Set α) := by
  rintro ⟨⟨x, hx, _⟩⟩
  exact hx

/-- The empty set never satisfies `MaxWD`. -/
theorem not_maxWD_empty {α : Type u} [PartialOrder α] : ¬ MaxWD (∅ : Set α) := by
  rintro ⟨⟨x, hx, _⟩⟩
  exact hx

end Papers.arxiv_2606_20121
