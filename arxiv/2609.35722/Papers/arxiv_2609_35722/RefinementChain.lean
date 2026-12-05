module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankur Singha, Jacob Finkenrath, Karl
   Jansen, Vipul Arora, Shinichi Nakajima, "Multilevel Plaquette-Space Sampling for Lattice
   Gauge Theories with Local Constraint Solves", arXiv:2609.35722 (v1),
   https://arxiv.org/abs/2609.35722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2609_35722.Bianchi
public import Papers.arxiv_2609_35722.Refinement
public import Papers.arxiv_2609_35722.TreeReconstruction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Topology.Instances.Matrix

/-!
# Multilevel Non-Tree Link Chain and Two-Dimensional Comb-Gauge Block Closure

This module formalizes the $n$-step multilevel non-tree link bijection from the $1^d$ unit torus
with unit Haar Jacobian and cumulative tree-gauge parameter counts, together with the genuine
two-dimensional comb-gauge $2 \times 2$ block closure and lower-left parallel-transporter
triangularity from `arXiv:2609.35722v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35722.extendFromNonTree`, `Papers.arxiv_2609_35722.fixedLinksEquivNonTree`,
  `Papers.arxiv_2609_35722.refineNonTreeEquiv`,
  `Papers.arxiv_2609_35722.measurePreserving_refineNonTreeEquiv`: single-step non-tree link
  bijection and unit Haar Jacobian preservation.
- `Papers.arxiv_2609_35722.unitChainExtent`, `Papers.arxiv_2609_35722.unitChainTree`,
  `Papers.arxiv_2609_35722.unitChainNonTreeEquiv`,
  `Papers.arxiv_2609_35722.card_unitChainFreeCoords_sum`,
  `Papers.arxiv_2609_35722.measurePreserving_unitChainNonTreeEquiv`,
  `Papers.arxiv_2609_35722.unitChain_tree_holonomy_bianchi`: $n$-step multilevel non-tree link
  bijection from the $1^d$ unit torus, cumulative parameter count, unit Haar Jacobian, and exact
  holonomy / Bianchi / surface-closure properties.
- `Papers.arxiv_2609_35722.combGauge_block2d_vertical_links_eq_one`,
  `Papers.arxiv_2609_35722.combGauge_block2d_transported_plaquette`,
  `Papers.arxiv_2609_35722.combGauge_block2d_corner_link_eq`,
  `Papers.arxiv_2609_35722.combGauge_block2d_corner_link_congr`,
  `Papers.arxiv_2609_35722.exists_su2_combGauge_block2d_nontrivial_transporter`: genuine 2D
  comb-gauge $2 \times 2$ block closure, lower-left corner link dependence on generated left-column
  plaquettes, and non-Abelian `TauCeti.SU2` nontrivial transporter witness.

## Source correspondence

- `appendix/04_refinement.tex` (`app:refine.chain`, `eq:tree_count`, `app:block2d`, `eq:block2d`,
  `eq:refine2d`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35722

open MeasureTheory BigOperators Complex

/-! ### Single-Step Non-Tree Link Bijection and Unit Haar Jacobian -/

/-- Extend a tuple on links outside `T` to a `LinkField d L G` by setting links in `T` to `1`. -/
def extendFromNonTree {d : ℕ} {L : Fin d → ℕ} (T : Finset (TorusSite d L × Fin d))
    {G : Type*} [One G] (u : { e : TorusSite d L × Fin d // e ∉ T } → G) : LinkField d L G :=
  fun x α ↦ if h : (x, α) ∈ T then 1 else u ⟨(x, α), h⟩

/-- Definitional unfolding of `extendFromNonTree`. -/
theorem extendFromNonTree_def {d : ℕ} {L : Fin d → ℕ} (T : Finset (TorusSite d L × Fin d))
    {G : Type*} [One G] (u : { e : TorusSite d L × Fin d // e ∉ T } → G) :
    extendFromNonTree T u = fun x α ↦ if h : (x, α) ∈ T then 1 else u ⟨(x, α), h⟩ := by rfl

@[simp, grind =] theorem extendFromNonTree_of_mem {d : ℕ} {L : Fin d → ℕ}
    (T : Finset (TorusSite d L × Fin d)) {G : Type*} [One G]
    (u : { e : TorusSite d L × Fin d // e ∉ T } → G) {x : TorusSite d L} {α : Fin d}
    (h : (x, α) ∈ T) : extendFromNonTree T u x α = 1 := by simp [extendFromNonTree, h]

@[simp, grind =] theorem extendFromNonTree_of_notMem {d : ℕ} {L : Fin d → ℕ}
    (T : Finset (TorusSite d L × Fin d)) {G : Type*} [One G]
    (u : { e : TorusSite d L × Fin d // e ∉ T } → G) {x : TorusSite d L} {α : Fin d}
    (h : (x, α) ∉ T) : extendFromNonTree T u x α = u ⟨(x, α), h⟩ := by simp [extendFromNonTree, h]

/-- Canonical bijection between link fields fixed to `1` on `T` and tuples on `{ e // e ∉ T }`. -/
def fixedLinksEquivNonTree {d : ℕ} {L : Fin d → ℕ}
    (T : Finset (TorusSite d L × Fin d)) (G : Type*) [One G] :
    { U : LinkField d L G // ∀ e ∈ T, U e.1 e.2 = 1 } ≃
      ({ e : TorusSite d L × Fin d // e ∉ T } → G) where
  toFun U e := U.1 e.1.1 e.1.2
  invFun u := ⟨extendFromNonTree T u, fun ⟨_, _⟩ he ↦ extendFromNonTree_of_mem T u he⟩
  left_inv U := by
    ext x α; dsimp only; by_cases h : (x, α) ∈ T
    · rw [extendFromNonTree_of_mem T _ h]; exact (U.2 (x, α) h).symm
    · rw [extendFromNonTree_of_notMem T _ h]
  right_inv u := by ext ⟨⟨x, α⟩, h⟩; exact extendFromNonTree_of_notMem T u h

@[simp, grind =] theorem fixedLinksEquivNonTree_apply {d : ℕ} {L : Fin d → ℕ}
    (T : Finset (TorusSite d L × Fin d)) (G : Type*) [One G]
    (U : { U : LinkField d L G // ∀ e ∈ T, U e.1 e.2 = 1 })
    (e : { e : TorusSite d L × Fin d // e ∉ T }) :
    fixedLinksEquivNonTree T G U e = U.1 e.1.1 e.1.2 := by rfl

@[simp, grind =] theorem fixedLinksEquivNonTree_symm_coe {d : ℕ} {L : Fin d → ℕ}
    (T : Finset (TorusSite d L × Fin d)) (G : Type*) [One G]
    (u : { e : TorusSite d L × Fin d // e ∉ T } → G) :
    ((fixedLinksEquivNonTree T G).symm u).1 = extendFromNonTree T u := by rfl

private def embedCoarseLinkExplicit {d : ℕ} (L : Fin d → ℕ) (μ : Fin d)
    (e : TorusSite d L × Fin d) : TorusSite d (doubleExtent L μ) × Fin d :=
  if e.2 = μ then (embedOdd L μ e.1, μ) else (embedEven L μ e.1, e.2)

private lemma embedCoarseLinkExplicit_injective {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) : Function.Injective (embedCoarseLinkExplicit L μ) := by
  rintro ⟨X, α⟩ ⟨Y, β⟩ h; by_cases hα : α = μ <;> by_cases hβ : β = μ
  · have h1 : embedOdd L μ X = embedOdd L μ Y := by
      simpa [embedCoarseLinkExplicit, hα, hβ] using congrArg Prod.fst h
    exact Prod.ext (embedOdd_injective L μ h1) (hα.trans hβ.symm)
  · have h2 : μ = β := by simpa [embedCoarseLinkExplicit, hα, hβ] using congrArg Prod.snd h
    exact absurd h2.symm hβ
  · have h2 : α = μ := by simpa [embedCoarseLinkExplicit, hα, hβ] using congrArg Prod.snd h
    exact absurd h2 hα
  · have h1 : embedEven L μ X = embedEven L μ Y := by
      simpa [embedCoarseLinkExplicit, hα, hβ] using congrArg Prod.fst h
    have h2 : α = β := by simpa [embedCoarseLinkExplicit, hα, hβ] using congrArg Prod.snd h
    exact Prod.ext (embedEven_injective L μ h1) h2

private def expectedRefineFixedLinks {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (T_c : Finset (TorusSite d L × Fin d)) : Finset (TorusSite d (doubleExtent L μ) × Fin d) :=
  (Finset.univ.image fun X : TorusSite d L ↦ (embedEven L μ X, μ)) ∪
    T_c.image (embedCoarseLinkExplicit L μ)

private lemma refineFixedLinks_eq_expected {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (T_c : Finset (TorusSite d L × Fin d)) :
    refineFixedLinks L μ T_c = expectedRefineFixedLinks L μ T_c := by
  have hcard_exp : (expectedRefineFixedLinks L μ T_c).card = latticeVolume d L + T_c.card := by
    rw [expectedRefineFixedLinks, Finset.card_union_of_disjoint]
    · have hinj1 : Function.Injective (fun X : TorusSite d L ↦ (embedEven L μ X, μ)) :=
        fun X Y h ↦ embedEven_injective L μ (Prod.mk.inj h).1
      rw [Finset.card_image_of_injective _ hinj1, Finset.card_univ, card_torusSite,
        Finset.card_image_of_injective _ (embedCoarseLinkExplicit_injective L μ)]
    · rw [Finset.disjoint_left]; rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨X, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨Y, α⟩, _, hY⟩; by_cases hα : α = μ
      · subst hα; have h1' : embedOdd L α Y = embedEven L α X := by
          simpa [embedCoarseLinkExplicit] using congrArg Prod.fst hY
        exact embedEven_ne_embedOdd L α X Y h1'.symm
      · have h2' : α = μ := by simpa [embedCoarseLinkExplicit, hα] using congrArg Prod.snd hY
        exact hα h2'
  have hsub : refineFixedLinks L μ T_c ⊆ expectedRefineFixedLinks L μ T_c := by
    rintro ⟨x, α⟩ he
    let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hs : s ≠ 1 := fun h1 ↦ by have h0 := Equiv.Perm.ext_iff.mp h1 0; simp [s] at h0
    let U_c : LinkField d L (Equiv.Perm (Fin 2)) := fun X β ↦ if (X, β) ∈ T_c then 1 else s
    let F : RefinementFreeVars d L μ (Equiv.Perm (Fin 2)) :=
      fun X ν ↦ if (X, ν.1) ∈ T_c then s else 1
    have hUc : ∀ e' ∈ T_c, U_c e'.1 e'.2 = 1 := fun ⟨X, β⟩ hmem ↦ by simp [U_c, hmem]
    have hone := refineLinks_eq_one_of_mem_refineFixedLinks μ F hUc (x, α) he
    rcases (siteParityEquiv L μ).surjective x with ⟨X | X, rfl⟩
    · rw [siteParityEquiv_inl] at hone ⊢; by_cases hα : α = μ
      · subst hα; exact Finset.mem_union_left _ (Finset.mem_image_of_mem
          (fun Y : TorusSite d L ↦ (embedEven L α Y, α)) (Finset.mem_univ X))
      · simp only [refineLinks_embedEven_of_ne hα, U_c] at hone
        have hmem : (X, α) ∈ T_c := by
          by_contra hn; simp only [hn, ↓reduceIte] at hone; exact hs hone
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(X, α), hmem, by simp [embedCoarseLinkExplicit, hα]⟩)
    · rw [siteParityEquiv_inr] at hone ⊢; by_cases hα : α = μ
      · subst hα; simp only [refineLinks_embedOdd_self, U_c] at hone
        have hmem : (X, α) ∈ T_c := by
          by_contra hn; simp only [hn, ↓reduceIte] at hone; exact hs hone
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(X, α), hmem, by simp [embedCoarseLinkExplicit]⟩)
      · simp only [refineLinks_embedOdd_of_ne hα, F, U_c] at hone; exfalso
        by_cases hmem : (X, α) ∈ T_c
        · simp only [hmem, ↓reduceIte, mul_one] at hone; exact hs hone
        · simp only [hmem, ↓reduceIte, one_mul] at hone; exact hs hone
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_exp, card_refineFixedLinks])

/-- Every $\mu$-even link `(embedEven L μ X, μ)` belongs to `refineFixedLinks L μ T_c`. -/
@[simp] theorem mem_refineFixedLinks_embedEven_self {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (T_c : Finset (TorusSite d L × Fin d)) (X : TorusSite d L) :
    (embedEven L μ X, μ) ∈ refineFixedLinks L μ T_c := by
  rw [refineFixedLinks_eq_expected, expectedRefineFixedLinks]
  exact Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun Y : TorusSite d L ↦ (embedEven L μ Y, μ)) (Finset.mem_univ X))

/-- `(embedOdd L μ X, μ) ∈ refineFixedLinks L μ T_c` if and only if `(X, μ) ∈ T_c`. -/
@[simp, grind =] theorem mem_refineFixedLinks_embedOdd_self {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) (T_c : Finset (TorusSite d L × Fin d)) (X : TorusSite d L) :
    (embedOdd L μ X, μ) ∈ refineFixedLinks L μ T_c ↔ (X, μ) ∈ T_c := by
  rw [refineFixedLinks_eq_expected, expectedRefineFixedLinks, Finset.mem_union]
  refine ⟨?_, fun hmem ↦ Or.inr
    (Finset.mem_image.mpr ⟨(X, μ), hmem, by simp [embedCoarseLinkExplicit]⟩)⟩
  rintro (h1 | h2)
  · rcases Finset.mem_image.mp h1 with ⟨Y, _, hY⟩
    exact absurd (Prod.mk.inj hY).1 (embedEven_ne_embedOdd L μ Y X)
  · rcases Finset.mem_image.mp h2 with ⟨⟨Y, α⟩, hmem, hY⟩; by_cases hα : α = μ
    · subst hα; have h1' : embedOdd L α Y = embedOdd L α X := by
        simpa [embedCoarseLinkExplicit] using congrArg Prod.fst hY
      rwa [← embedOdd_injective L α h1']
    · have h2' : α = μ := by simpa [embedCoarseLinkExplicit, hα] using congrArg Prod.snd hY
      exact absurd h2' hα

/-- For $\nu \neq \mu$, `(embedEven L μ X, ν) ∈ refineFixedLinks L μ T_c ↔ (X, ν) ∈ T_c`. -/
theorem mem_refineFixedLinks_embedEven_of_ne {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    {μ ν : Fin d} (hν : ν ≠ μ) (T_c : Finset (TorusSite d L × Fin d)) (X : TorusSite d L) :
    (embedEven L μ X, ν) ∈ refineFixedLinks L μ T_c ↔ (X, ν) ∈ T_c := by
  rw [refineFixedLinks_eq_expected, expectedRefineFixedLinks, Finset.mem_union]
  refine ⟨?_, fun hmem ↦ Or.inr
    (Finset.mem_image.mpr ⟨(X, ν), hmem, by simp [embedCoarseLinkExplicit, hν]⟩)⟩
  rintro (h1 | h2)
  · rcases Finset.mem_image.mp h1 with ⟨_, _, hY⟩; exact absurd (Prod.mk.inj hY).2.symm hν
  · rcases Finset.mem_image.mp h2 with ⟨⟨Y, α⟩, hmem, hY⟩; by_cases hα : α = μ
    · subst hα; have h2' : α = ν := by simpa [embedCoarseLinkExplicit] using congrArg Prod.snd hY
      exact absurd h2'.symm hν
    · have h1' : embedEven L μ Y = embedEven L μ X := by
        simpa [embedCoarseLinkExplicit, hα] using congrArg Prod.fst hY
      have h2' : α = ν := by simpa [embedCoarseLinkExplicit, hα] using congrArg Prod.snd hY
      rwa [← embedEven_injective L μ h1', ← h2']

/-- For $\nu \neq \mu$, `(embedOdd L μ X, ν)` never belongs to `refineFixedLinks L μ T_c`. -/
theorem notMem_refineFixedLinks_embedOdd_of_ne {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    {μ ν : Fin d} (hν : ν ≠ μ) (T_c : Finset (TorusSite d L × Fin d)) (X : TorusSite d L) :
    (embedOdd L μ X, ν) ∉ refineFixedLinks L μ T_c := by
  rw [refineFixedLinks_eq_expected, expectedRefineFixedLinks, Finset.mem_union]; rintro (h1 | h2)
  · rcases Finset.mem_image.mp h1 with ⟨Y, _, hY⟩
    exact embedEven_ne_embedOdd L μ Y X (Prod.mk.inj hY).1
  · rcases Finset.mem_image.mp h2 with ⟨⟨Y, α⟩, _, hY⟩; by_cases hα : α = μ
    · subst hα; have h2' : α = ν := by simpa [embedCoarseLinkExplicit] using congrArg Prod.snd hY
      exact hν h2'.symm
    · have h1' : embedEven L μ Y = embedOdd L μ X := by
        simpa [embedCoarseLinkExplicit, hα] using congrArg Prod.fst hY
      exact embedEven_ne_embedOdd L μ Y X h1'

private lemma eq_embedEven_coarseSite {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] {μ : Fin d}
    {x : TorusSite d (doubleExtent L μ)} (h : (x μ).val % 2 = 0) :
    x = embedEven L μ (coarseSite L μ x) := by
  rcases (siteParityEquiv L μ).surjective x with ⟨Y | Y, rfl⟩
  · simp [siteParityEquiv_inl]
  · rw [siteParityEquiv_inr, val_embedOdd_self] at h; omega

private lemma eq_embedOdd_coarseSite {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] {μ : Fin d}
    {x : TorusSite d (doubleExtent L μ)} (h : ¬ (x μ).val % 2 = 0) :
    x = embedOdd L μ (coarseSite L μ x) := by
  rcases (siteParityEquiv L μ).surjective x with ⟨Y | Y, rfl⟩
  · rw [siteParityEquiv_inl, val_embedEven_self] at h; omega
  · simp [siteParityEquiv_inr]

private def nonTreeFineLinkIndexEquiv {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (T_c : Finset (TorusSite d L × Fin d)) :
    { e : TorusSite d L × Fin d // e ∉ T_c } ⊕ (TorusSite d L × { ν : Fin d // ν ≠ μ }) ≃
      { e : TorusSite d (doubleExtent L μ) × Fin d // e ∉ refineFixedLinks L μ T_c } where
  toFun
    | Sum.inl ⟨(X, α), hnc⟩ =>
      if h : α = μ then ⟨(embedOdd L μ X, μ),
        fun hm ↦ hnc (h ▸ (mem_refineFixedLinks_embedOdd_self L μ T_c X).mp hm)⟩
      else ⟨(embedEven L μ X, α),
        fun hm ↦ hnc ((mem_refineFixedLinks_embedEven_of_ne L h T_c X).mp hm)⟩
    | Sum.inr (X, ν) =>
      ⟨(embedOdd L μ X, ν.1), notMem_refineFixedLinks_embedOdd_of_ne L ν.2 T_c X⟩
  invFun q :=
    let X := coarseSite L μ q.1.1
    if hpar : (q.1.1 μ).val % 2 = 0 then
      have hx := eq_embedEven_coarseSite L hpar
      have hα : q.1.2 ≠ μ := fun hμ ↦ q.2 (by
        rw [show q.1 = (embedEven L μ X, μ) from Prod.ext hx hμ]
        exact mem_refineFixedLinks_embedEven_self L μ T_c X)
      Sum.inl ⟨(X, q.1.2), fun hc ↦ q.2 (by
        rw [show q.1 = (embedEven L μ X, q.1.2) from Prod.ext hx rfl]
        exact (mem_refineFixedLinks_embedEven_of_ne L hα T_c X).mpr hc)⟩
    else if hα : q.1.2 = μ then
      have hx := eq_embedOdd_coarseSite L hpar
      Sum.inl ⟨(X, μ), fun hc ↦ q.2 (by
        rw [show q.1 = (embedOdd L μ X, μ) from Prod.ext hx hα]
        exact (mem_refineFixedLinks_embedOdd_self L μ T_c X).mpr hc)⟩
    else Sum.inr (X, ⟨q.1.2, hα⟩)
  left_inv s := by
    rcases s with ⟨⟨X, α⟩, hnc⟩ | ⟨X, ν⟩
    · by_cases h : α = μ
      · subst h; have hmod : ¬ (embedOdd L α X α).val % 2 = 0 := by rw [val_embedOdd_self]; omega
        dsimp only; simp only [↓reduceDIte, hmod, coarseSite_embedOdd]
      · have hmod : (embedEven L μ X μ).val % 2 = 0 := by rw [val_embedEven_self]; omega
        dsimp only; simp only [h, ↓reduceDIte, hmod, coarseSite_embedEven]
    · have hmod : ¬ (embedOdd L μ X μ).val % 2 = 0 := by rw [val_embedOdd_self]; omega
      dsimp only; simp only [hmod, ν.2, ↓reduceDIte, coarseSite_embedOdd]
  right_inv q := by
    ext1; by_cases hpar : (q.1.1 μ).val % 2 = 0
    · have hx := eq_embedEven_coarseSite L hpar
      have hα : q.1.2 ≠ μ := fun hμ ↦ q.2 (by
        rw [show q.1 = (embedEven L μ (coarseSite L μ q.1.1), μ) from Prod.ext hx hμ]
        exact mem_refineFixedLinks_embedEven_self L μ T_c _)
      dsimp only; simp only [hpar, hα, ↓reduceDIte]; exact Prod.ext hx.symm rfl
    · have hx := eq_embedOdd_coarseSite L hpar
      by_cases hα : q.1.2 = μ <;> dsimp only <;> simp only [hpar, hα, ↓reduceDIte]
      · exact Prod.ext hx.symm hα.symm
      · exact Prod.ext hx.symm rfl

private def skewNonTreeEquiv {d : ℕ} (L : Fin d → ℕ) (μ : Fin d)
    (T_c : Finset (TorusSite d L × Fin d)) (G : Type*) [Group G] :
    (({ e : TorusSite d L × Fin d // e ∉ T_c } → G) × RefinementFreeVars d L μ G) ≃
      (({ e : TorusSite d L × Fin d // e ∉ T_c } → G) × RefinementFreeVars d L μ G) where
  toFun p := (p.1, fun X ν ↦ p.2 X ν * extendFromNonTree T_c p.1 X ν.1)
  invFun q := (q.1, fun X ν ↦ q.2 X ν * (extendFromNonTree T_c q.1 X ν.1)⁻¹)
  left_inv := fun ⟨_, _⟩ ↦ by ext X ν <;> simp
  right_inv := fun ⟨_, _⟩ ↦ by ext X ν <;> simp

/-- Explicit single-step bijection from coarse non-tree links and free refinement variables
`(u_c, F)` onto the fine non-tree links outside `refineFixedLinks L μ T_c`. -/
def refineNonTreeEquiv {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)] (μ : Fin d)
    (T_c : Finset (TorusSite d L × Fin d)) (G : Type*) [Group G] :
    (({ e : TorusSite d L × Fin d // e ∉ T_c } → G) × RefinementFreeVars d L μ G) ≃
      ({ e : TorusSite d (doubleExtent L μ) × Fin d // e ∉ refineFixedLinks L μ T_c } → G) :=
  (skewNonTreeEquiv L μ T_c G).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _).symm).trans
      ((Equiv.sumPiEquivProdPi (fun _ ↦ G)).symm.trans
        (Equiv.piCongrLeft (fun _ ↦ G) (nonTreeFineLinkIndexEquiv L μ T_c).symm).symm))

/-- Extending `refineNonTreeEquiv L μ T_c G (u_c, F)` by `1` on `refineFixedLinks L μ T_c`
reproduces `refineLinks μ (extendFromNonTree T_c u_c) F` on all fine links. -/
theorem extendFromNonTree_refineNonTreeEquiv {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (T_c : Finset (TorusSite d L × Fin d)) (G : Type*) [Group G]
    (u_c : { e : TorusSite d L × Fin d // e ∉ T_c } → G) (F : RefinementFreeVars d L μ G) :
    extendFromNonTree (refineFixedLinks L μ T_c) (refineNonTreeEquiv L μ T_c G (u_c, F)) =
      refineLinks μ (extendFromNonTree T_c u_c) F := by
  have hpi : ∀ (g : { e : TorusSite d L × Fin d // e ∉ T_c } ⊕
        (TorusSite d L × { ν : Fin d // ν ≠ μ }) → G)
      (q : { e : TorusSite d (doubleExtent L μ) × Fin d // e ∉ refineFixedLinks L μ T_c }),
      (Equiv.piCongrLeft (fun _ ↦ G) (nonTreeFineLinkIndexEquiv L μ T_c).symm).symm g q =
        g ((nonTreeFineLinkIndexEquiv L μ T_c).symm q) := fun _ _ ↦ rfl
  ext x α; rcases (siteParityEquiv L μ).surjective x with ⟨X | X, rfl⟩
  · rw [siteParityEquiv_inl]; by_cases hα : α = μ
    · subst hα; simp
    · by_cases hmem : (X, α) ∈ T_c
      · simp [hα, hmem, (mem_refineFixedLinks_embedEven_of_ne L hα T_c X).mpr hmem]
      · have hnmemf : (embedEven L μ X, α) ∉ refineFixedLinks L μ T_c :=
          fun hf ↦ hmem ((mem_refineFixedLinks_embedEven_of_ne L hα T_c X).mp hf)
        have hsymm : (nonTreeFineLinkIndexEquiv L μ T_c).symm ⟨(embedEven L μ X, α), hnmemf⟩ =
            Sum.inl ⟨(X, α), hmem⟩ := by simp [nonTreeFineLinkIndexEquiv]
        rw [extendFromNonTree_of_notMem _ _ hnmemf, refineLinks_embedEven_of_ne hα,
          extendFromNonTree_of_notMem _ _ hmem]
        simp [refineNonTreeEquiv, skewNonTreeEquiv, hpi, hsymm]
  · rw [siteParityEquiv_inr]; by_cases hα : α = μ
    · subst hα; by_cases hmem : (X, α) ∈ T_c
      · simp [hmem, (mem_refineFixedLinks_embedOdd_self L α T_c X).mpr hmem]
      · have hnmemf : (embedOdd L α X, α) ∉ refineFixedLinks L α T_c :=
          fun hf ↦ hmem ((mem_refineFixedLinks_embedOdd_self L α T_c X).mp hf)
        have hsymm : (nonTreeFineLinkIndexEquiv L α T_c).symm ⟨(embedOdd L α X, α), hnmemf⟩ =
            Sum.inl ⟨(X, α), hmem⟩ := by simp [nonTreeFineLinkIndexEquiv]
        rw [extendFromNonTree_of_notMem _ _ hnmemf, refineLinks_embedOdd_self,
          extendFromNonTree_of_notMem _ _ hmem]
        simp [refineNonTreeEquiv, skewNonTreeEquiv, hpi, hsymm]
    · have hnmemf := notMem_refineFixedLinks_embedOdd_of_ne L hα T_c X
      have hsymm : (nonTreeFineLinkIndexEquiv L μ T_c).symm ⟨(embedOdd L μ X, α), hnmemf⟩ =
          Sum.inr (X, ⟨α, hα⟩) :=
        (nonTreeFineLinkIndexEquiv L μ T_c).symm_apply_apply (Sum.inr (X, ⟨α, hα⟩))
      rw [extendFromNonTree_of_notMem _ _ hnmemf, refineLinks_embedOdd_of_ne hα]
      simp [refineNonTreeEquiv, skewNonTreeEquiv, hpi, hsymm]

private lemma measurePreserving_uncurryProdChain {α β γ : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace γ] (μ₀ : Measure γ) [SigmaFinite μ₀] :
    MeasurePreserving (Equiv.curry α β γ).symm
      (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ μ₀) (Measure.pi fun _ : α × β ↦ μ₀) := by
  have hcurry := (TauCeti.measurePreserving_piCurry (fun (_ : α) (_ : β) ↦ μ₀)).symm
    (MeasurableEquiv.piCurry fun (_ : α) (_ : β) ↦ γ)
  convert (measurePreserving_piCongrLeft (fun _ : α × β ↦ μ₀)
    (Equiv.sigmaEquivProd α β)).comp hcurry using 1; rfl

/-- Unit Haar Jacobian for a single non-tree refinement step onto fine links outside
`refineFixedLinks L μ T_c`. -/
theorem measurePreserving_refineNonTreeEquiv {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) (T_c : Finset (TorusSite d L × Fin d)) (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    MeasurePreserving (refineNonTreeEquiv L μ T_c G)
      ((Measure.pi fun _ : { e : TorusSite d L × Fin d // e ∉ T_c } ↦ TauCeti.haarProb G).prod
        (freeHaarProb d L μ G))
      (Measure.pi fun _ : { e : TorusSite d (doubleExtent L μ) × Fin d //
        e ∉ refineFixedLinks L μ T_c } ↦ TauCeti.haarProb G) := by
  let μCoarse := Measure.pi fun _ : { e : TorusSite d L × Fin d // e ∉ T_c } ↦ TauCeti.haarProb G
  let gSkew : ({ e : TorusSite d L × Fin d // e ∉ T_c } → G) →
      RefinementFreeVars d L μ G → RefinementFreeVars d L μ G :=
    fun u_c F X ν ↦ F X ν * extendFromNonTree T_c u_c X ν.1
  have hgMeas : Measurable (Function.uncurry gSkew) := by
    refine measurable_pi_iff.mpr fun X ↦ measurable_pi_iff.mpr fun ν ↦ ?_
    have h1 : Measurable fun p : ({ e : TorusSite d L × Fin d // e ∉ T_c } → G) ×
        RefinementFreeVars d L μ G ↦ p.2 X ν :=
      (measurable_pi_apply ν).comp ((measurable_pi_apply X).comp measurable_snd)
    have h2 : Measurable fun p : ({ e : TorusSite d L × Fin d // e ∉ T_c } → G) ×
        RefinementFreeVars d L μ G ↦ extendFromNonTree T_c p.1 X ν.1 := by
      by_cases hmem : (X, ν.1) ∈ T_c
      · simp [hmem, measurable_const]
      · have hproj : Measurable fun p : ({ e : TorusSite d L × Fin d // e ∉ T_c } → G) ×
            RefinementFreeVars d L μ G ↦ p.1 ⟨(X, ν.1), hmem⟩ :=
          (measurable_pi_apply (⟨(X, ν.1), hmem⟩ : { e // e ∉ T_c })).comp measurable_fst
        simpa [hmem] using hproj
    exact h1.mul h2
  have hskew : MeasurePreserving (skewNonTreeEquiv L μ T_c G)
      (μCoarse.prod (freeHaarProb d L μ G)) (μCoarse.prod (freeHaarProb d L μ G)) :=
    (MeasurePreserving.id μCoarse).skew_product hgMeas
      (Filter.Eventually.of_forall fun u_c ↦ by
        have hfun : gSkew u_c = fun F X ν ↦
            refineLinks μ (extendFromNonTree T_c u_c) F (embedOdd L μ X) ν.1 := by
          ext F X ν; exact (refineLinks_embedOdd_of_ne ν.2 _ F X).symm
        rw [hfun]
        exact (measurePreserving_refineLinks_oddFiber μ (extendFromNonTree T_c u_c)).map_eq)
  have hprod : MeasurePreserving (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _).symm)
      (μCoarse.prod (freeHaarProb d L μ G))
      (μCoarse.prod (Measure.pi fun _ : TorusSite d L × { ν : Fin d // ν ≠ μ } ↦
        TauCeti.haarProb G)) := by
    rw [freeHaarProb_def]
    exact (MeasurePreserving.id μCoarse).prod (measurePreserving_uncurryProdChain _)
  have hsum := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : { e : TorusSite d L × Fin d // e ∉ T_c } ⊕
      (TorusSite d L × { ν : Fin d // ν ≠ μ }) ↦ TauCeti.haarProb G)
  let eIdx := (nonTreeFineLinkIndexEquiv L μ T_c).symm
  have hidx := (measurePreserving_piCongrLeft
    (fun _ : { e : TorusSite d L × Fin d // e ∉ T_c } ⊕
      (TorusSite d L × { ν : Fin d // ν ≠ μ }) ↦ TauCeti.haarProb G) eIdx).symm
    (MeasurableEquiv.piCongrLeft
      (fun _ : { e : TorusSite d L × Fin d // e ∉ T_c } ⊕
        (TorusSite d L × { ν : Fin d // ν ≠ μ }) ↦ G) eIdx)
  exact ((hidx.comp hsum).comp hprod).comp hskew

/-! ### Full $n$-Step Refinement Chain from the $1^d$ Unit Torus -/

/-- Extent function `fun _ ↦ 1` of the $1^d$ one-site periodic torus. -/
@[expose] def unitExtent (d : ℕ) : Fin d → ℕ := fun _ ↦ 1

/-- Definitional unfolding of `unitExtent`. -/
theorem unitExtent_def (d : ℕ) : unitExtent d = fun _ ↦ 1 := by rfl

@[simp, grind =] theorem unitExtent_apply (d : ℕ) (α : Fin d) : unitExtent d α = 1 := by rfl

/-- Positivity (`NeZero`) of every coordinate extent on the $1^d$ unit torus. -/
instance instNeZeroUnitExtent (d : ℕ) (α : Fin d) : NeZero (unitExtent d α) := ⟨one_ne_zero⟩

/-- Lattice extent after `n` doublings from `unitExtent d` along schedule `μ : Fin n → Fin d`. -/
@[expose] def unitChainExtent (d : ℕ) : ∀ {n : ℕ}, (Fin n → Fin d) → (Fin d → ℕ)
  | 0, _ => unitExtent d
  | n + 1, μ => doubleExtent (unitChainExtent d (Fin.init μ)) (μ (Fin.last n))

@[simp, grind =] theorem unitChainExtent_zero (d : ℕ) (μ : Fin 0 → Fin d) :
    unitChainExtent d μ = unitExtent d := by rfl

@[simp, grind =] theorem unitChainExtent_succ (d : ℕ) {n : ℕ} (μ : Fin (n + 1) → Fin d) :
    unitChainExtent d μ = doubleExtent (unitChainExtent d (Fin.init μ)) (μ (Fin.last n)) := by rfl

/-- Positivity (`NeZero`) of every coordinate extent at any level of `unitChainExtent`. -/
instance instNeZeroUnitChainExtent (d : ℕ) {n : ℕ} (μ : Fin n → Fin d) (α : Fin d) :
    NeZero (unitChainExtent d μ α) := by
  induction n generalizing α with
  | zero => exact instNeZeroUnitExtent d α
  | succ n ih =>
    have : ∀ β : Fin d, NeZero (unitChainExtent d (Fin.init μ) β) := ih (Fin.init μ)
    exact instNeZeroDoubleExtent (unitChainExtent d (Fin.init μ)) (μ (Fin.last n)) α

/-- After `n` doublings from the $1^d$ torus, the lattice volume equals $2^n$. -/
theorem latticeVolume_unitChainExtent (d : ℕ) {n : ℕ} (μ : Fin n → Fin d) :
    latticeVolume d (unitChainExtent d μ) = 2 ^ n := by
  induction n with
  | zero => simp [latticeVolume_def]
  | succ n ih => rw [unitChainExtent_succ, latticeVolume_doubleExtent, ih (Fin.init μ), pow_succ']

/-- Maximal spanning tree of gauge-fixed links after `n` refinements along `μ : Fin n → Fin d`. -/
def unitChainTree (d : ℕ) :
    ∀ {n : ℕ} (μ : Fin n → Fin d), Finset (TorusSite d (unitChainExtent d μ) × Fin d)
  | 0, _ => ∅
  | n + 1, μ => refineFixedLinks (unitChainExtent d (Fin.init μ)) (μ (Fin.last n))
      (unitChainTree d (Fin.init μ))

@[simp, grind =] theorem unitChainTree_zero (d : ℕ) (μ : Fin 0 → Fin d) :
    unitChainTree d μ = ∅ := by rfl

@[simp, grind =] theorem unitChainTree_succ (d : ℕ) {n : ℕ} (μ : Fin (n + 1) → Fin d) :
    unitChainTree d μ = refineFixedLinks (unitChainExtent d (Fin.init μ)) (μ (Fin.last n))
      (unitChainTree d (Fin.init μ)) := by rfl

/-- Coarse lattice extent immediately before step `i : Fin n` of the refinement schedule `μ`. -/
@[expose] def unitChainStepExtent (d : ℕ) {n : ℕ} (μ : Fin n → Fin d) (i : Fin n) : Fin d → ℕ :=
  unitChainExtent d (fun k : Fin i.val ↦ μ ⟨k.val, lt_trans k.isLt i.isLt⟩)

/-- Definitional unfolding of `unitChainStepExtent`. -/
theorem unitChainStepExtent_def (d : ℕ) {n : ℕ} (μ : Fin n → Fin d) (i : Fin n) :
    unitChainStepExtent d μ i =
      unitChainExtent d (fun k : Fin i.val ↦ μ ⟨k.val, lt_trans k.isLt i.isLt⟩) := by rfl

/-- Positivity (`NeZero`) of every coordinate extent of `unitChainStepExtent d μ i`. -/
instance instNeZeroUnitChainStepExtent (d : ℕ) {n : ℕ} (μ : Fin n → Fin d) (i : Fin n)
    (α : Fin d) : NeZero (unitChainStepExtent d μ i α) := instNeZeroUnitChainExtent d _ α

/-- Spanning-tree cardinality: `unitChainTree d μ` contains exactly $V_n - 1$ links. -/
theorem card_unitChainTree (d : ℕ) {n : ℕ} (μ : Fin n → Fin d) :
    (unitChainTree d μ).card = latticeVolume d (unitChainExtent d μ) - 1 := by
  induction n with
  | zero => exact card_empty_unitTorus d
  | succ n ih => exact card_refineFixedLinks_of_spanning _ (μ (Fin.last n)) (ih (Fin.init μ))

/-- At every level `n`, `unitChainTree d μ` is uniquely rooted-tree gauge fixable. -/
theorem isTreeGaugeFixable_unitChainTree (d : ℕ) {n : ℕ} (μ : Fin n → Fin d)
    (G : Type*) [Group G] : IsTreeGaugeFixable (unitChainExtent d μ) G (unitChainTree d μ) := by
  induction n with
  | zero => exact isTreeGaugeFixable_unitTorus d G
  | succ n ih =>
    exact (isTreeGaugeFixable_refineFixedLinks _ (μ (Fin.last n)) G _).mp (ih (Fin.init μ))

/-- Exact non-tree fine-link count $d V_n - (V_n - 1)$ at level `n` of the refinement chain. -/
theorem card_unitChainNonTreeLinks (d : ℕ) {n : ℕ} (μ : Fin n → Fin d) :
    Fintype.card { e : TorusSite d (unitChainExtent d μ) × Fin d // e ∉ unitChainTree d μ } =
      d * latticeVolume d (unitChainExtent d μ) - (latticeVolume d (unitChainExtent d μ) - 1) := by
  rw [Fintype.card_subtype_compl, Fintype.card_prod, card_torusSite, Fintype.card_fin,
    Fintype.card_coe, card_unitChainTree, mul_comm]

private def unitTorusLinkIndexEquiv (d : ℕ) :
    Fin d ≃ { e : TorusSite d (unitExtent d) × Fin d // e ∉ (∅ : Finset _) } where
  toFun α := ⟨(0, α), Finset.notMem_empty _⟩
  invFun e := e.1.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by
    ext1; refine Prod.ext (funext fun β ↦ ?_) rfl
    have : Subsingleton (ZMod (unitExtent d β)) := by rw [unitExtent_apply]; infer_instance
    exact Subsingleton.elim _ _

private def finZeroPiDropEquiv (α : Type*) (β : Fin 0 → Type*) : (α × ((i : Fin 0) → β i)) ≃ α :=
  ⟨Prod.fst, fun a ↦ (a, fun i ↦ Fin.elim0 i),
    fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i), fun _ ↦ rfl⟩

private def piFinLastSplitEquiv {n : ℕ} (β : Fin (n + 1) → Type*) :
    ((i : Fin (n + 1)) → β i) ≃ β (Fin.last n) × ((j : Fin n) → β j.castSucc) where
  toFun f := (f (Fin.last n), fun j ↦ f j.castSucc)
  invFun p i :=
    if h : i.val < n then (Fin.ext rfl : (⟨i.val, h⟩ : Fin n).castSucc = i) ▸ p.2 ⟨i.val, h⟩
    else (Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega) : Fin.last n = i) ▸ p.1
  left_inv f := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · have hn : ¬ (Fin.last n).val < n := by rw [Fin.val_last]; exact lt_irrefl n
      dsimp only; simp only [hn, ↓reduceDIte]
    · intro j; have hj : j.castSucc.val < n := j.isLt; dsimp only; simp only [hj, ↓reduceDIte]; rfl
  right_inv := fun ⟨b, g⟩ ↦ by
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · have hn : ¬ (Fin.last n).val < n := by rw [Fin.val_last]; exact lt_irrefl n
      dsimp only; simp only [hn, ↓reduceDIte]
    · have hj : j.castSucc.val < n := j.isLt; dsimp only; simp only [hj, ↓reduceDIte]; rfl

private def unitChainStepVarsEquiv (d : ℕ) {n : ℕ} (μ : Fin (n + 1) → Fin d) (G : Type*) :
    ((i : Fin (n + 1)) → RefinementFreeVars d (unitChainStepExtent d μ i) (μ i) G) ≃
      RefinementFreeVars d (unitChainExtent d (Fin.init μ)) (μ (Fin.last n)) G ×
        ((j : Fin n) → RefinementFreeVars d (unitChainStepExtent d (Fin.init μ) j)
          (Fin.init μ j) G) :=
  piFinLastSplitEquiv
    (fun i : Fin (n + 1) ↦ RefinementFreeVars d (unitChainStepExtent d μ i) (μ i) G)

private def chainStepRearrangeEquiv (A B C : Type*) : A × (B × C) ≃ (A × C) × B :=
  (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C)).trans (Equiv.prodAssoc A C B).symm

/-- Explicit $n$-step bijection mapping the $d$ root Polyakov holonomies `Ω` and all per-level free
refinement variables onto the $d V_n - (V_n - 1)$ non-tree fine links outside
`unitChainTree d μ`. -/
def unitChainNonTreeEquiv (d : ℕ) :
    ∀ {n : ℕ} (μ : Fin n → Fin d) (G : Type*) [Group G],
      ((Fin d → G) × ((i : Fin n) → RefinementFreeVars d (unitChainStepExtent d μ i) (μ i) G)) ≃
        ({ e : TorusSite d (unitChainExtent d μ) × Fin d // e ∉ unitChainTree d μ } → G)
  | 0, μ, G, _ =>
    (finZeroPiDropEquiv (Fin d → G)
      (fun i ↦ RefinementFreeVars d (unitChainStepExtent d μ i) (μ i) G)).trans
      (Equiv.piCongrLeft (fun _ ↦ G) (unitTorusLinkIndexEquiv d).symm).symm
  | n + 1, μ, G, _ =>
    (Equiv.prodCongr (Equiv.refl (Fin d → G)) (unitChainStepVarsEquiv d μ G)).trans
      ((chainStepRearrangeEquiv _ _ _).trans
        ((Equiv.prodCongr (unitChainNonTreeEquiv d (Fin.init μ) G) (Equiv.refl _)).trans
          (refineNonTreeEquiv (unitChainExtent d (Fin.init μ)) (μ (Fin.last n))
            (unitChainTree d (Fin.init μ)) G)))

/-- Cumulative parameter count $d + \sum_{i=0}^{n-1} |F^{(i)}| = d + (d - 1)(V_n - 1)$
(`eq:tree_count` in `appendix/04_refinement.tex`). -/
theorem card_unitChainFreeCoords_sum (d : ℕ) {n : ℕ} (μ : Fin n → Fin d) :
    d + ∑ i : Fin n, Fintype.card (TorusSite d (unitChainStepExtent d μ i) ×
        { ν : Fin d // ν ≠ μ i }) =
      d + (d - 1) * (latticeVolume d (unitChainExtent d μ) - 1) := by
  induction n with
  | zero => rw [latticeVolume_unitChainExtent]; simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    change (d + ∑ i : Fin n, Fintype.card (TorusSite d (unitChainStepExtent d (Fin.init μ) i) ×
        { ν : Fin d // ν ≠ Fin.init μ i })) +
      Fintype.card (TorusSite d (unitChainExtent d (Fin.init μ)) ×
        { ν : Fin d // ν ≠ μ (Fin.last n) }) = _
    rw [ih (Fin.init μ), card_refinementFreeCoords, unitChainExtent_succ,
      latticeVolume_doubleExtent]
    have hpos : 1 ≤ latticeVolume d (unitChainExtent d (Fin.init μ)) :=
      latticeVolume_pos d (unitChainExtent d (Fin.init μ))
    rw [add_assoc, ← mul_add, show latticeVolume d (unitChainExtent d (Fin.init μ)) - 1 +
      latticeVolume d (unitChainExtent d (Fin.init μ)) =
        2 * latticeVolume d (unitChainExtent d (Fin.init μ)) - 1 by omega]

/-- Recursive stepping identity for the full link field produced by `unitChainNonTreeEquiv`. -/
theorem extendFromNonTree_unitChainNonTreeEquiv_succ (d : ℕ) {n : ℕ}
    (μ : Fin (n + 1) → Fin d) (G : Type*) [Group G] (Ω : Fin d → G)
    (F : (i : Fin (n + 1)) → RefinementFreeVars d (unitChainStepExtent d μ i) (μ i) G) :
    extendFromNonTree (unitChainTree d μ) (unitChainNonTreeEquiv d μ G (Ω, F)) =
      refineLinks (μ (Fin.last n))
        (extendFromNonTree (unitChainTree d (Fin.init μ))
          (unitChainNonTreeEquiv d (Fin.init μ) G (Ω, fun j ↦ F j.castSucc)))
        (F (Fin.last n)) :=
  extendFromNonTree_refineNonTreeEquiv (unitChainExtent d (Fin.init μ)) (μ (Fin.last n))
    (unitChainTree d (Fin.init μ)) G
    (unitChainNonTreeEquiv d (Fin.init μ) G (Ω, fun j ↦ F j.castSucc)) (F (Fin.last n))

private lemma measurePreserving_eqRec {γ : Type*} {β : γ → Type*} [∀ c, MeasurableSpace (β c)]
    (ν : ∀ c, Measure (β c)) {c₁ c₂ : γ} (h : c₁ = c₂) :
    MeasurePreserving (fun x : β c₁ ↦ h ▸ x) (ν c₁) (ν c₂) := by
  subst h; exact MeasurePreserving.id _

private lemma eqRec_apply_pi {γ : Type*} {β : γ → Type*} (f : ∀ c, β c) {c₁ c₂ : γ}
    (h : c₁ = c₂) : (h ▸ f c₁) = f c₂ := by subst h; rfl

private lemma measurePreserving_piFinLastSplitEquiv {n : ℕ} (β : Fin (n + 1) → Type*)
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i : Fin (n + 1), Measure (β i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (piFinLastSplitEquiv β)
      (Measure.pi μ) ((μ (Fin.last n)).prod (Measure.pi fun j : Fin n ↦ μ j.castSucc)) := by
  have h1 := measurePreserving_piFinSuccAbove μ (Fin.last n)
  have h2 : MeasurePreserving
      (fun (g : ∀ j : Fin n, β ((Fin.last n).succAbove j)) (j : Fin n) ↦
        congrFun Fin.succAbove_last j ▸ g j)
      (Measure.pi fun j : Fin n ↦ μ ((Fin.last n).succAbove j))
      (Measure.pi fun j : Fin n ↦ μ j.castSucc) :=
    measurePreserving_pi _ _ fun j ↦ measurePreserving_eqRec μ (congrFun Fin.succAbove_last j)
  convert ((MeasurePreserving.id (μ (Fin.last n))).prod h2).comp h1 using 1
  ext f
  · rfl
  · rename_i j; exact (eqRec_apply_pi f (congrFun Fin.succAbove_last j)).symm

/-- Exact $n$-step unit Haar Jacobian: for every second-countable compact Borel group `G`,
`unitChainNonTreeEquiv d μ G` preserves product normalized Haar measure. -/
theorem measurePreserving_unitChainNonTreeEquiv (d : ℕ) {n : ℕ} (μ : Fin n → Fin d)
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
    MeasurePreserving (unitChainNonTreeEquiv d μ G)
      ((Measure.pi fun _ : Fin d ↦ TauCeti.haarProb G).prod
        (Measure.pi fun i : Fin n ↦ freeHaarProb d (unitChainStepExtent d μ i) (μ i) G))
      (Measure.pi fun _ : { e : TorusSite d (unitChainExtent d μ) × Fin d //
        e ∉ unitChainTree d μ } ↦ TauCeti.haarProb G) := by
  induction n with
  | zero =>
    have hdrop : MeasurePreserving
        (finZeroPiDropEquiv (Fin d → G)
          (fun i ↦ RefinementFreeVars d (unitChainStepExtent d μ i) (μ i) G))
        ((Measure.pi fun _ : Fin d ↦ TauCeti.haarProb G).prod
          (Measure.pi fun i : Fin 0 ↦ freeHaarProb d (unitChainStepExtent d μ i) (μ i) G))
        (Measure.pi fun _ : Fin d ↦ TauCeti.haarProb G) := measurePreserving_fst
    let e0 := (unitTorusLinkIndexEquiv d).symm
    exact ((measurePreserving_piCongrLeft (fun _ : Fin d ↦ TauCeti.haarProb G) e0).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ G) e0)).comp hdrop
  | succ n ih =>
    let μΩ := Measure.pi fun _ : Fin d ↦ TauCeti.haarProb G
    let μStep : ∀ i : Fin (n + 1),
        Measure (RefinementFreeVars d (unitChainStepExtent d μ i) (μ i) G) :=
      fun i ↦ freeHaarProb d (unitChainStepExtent d μ i) (μ i) G
    let μLast := freeHaarProb d (unitChainExtent d (Fin.init μ)) (μ (Fin.last n)) G
    let μInit := Measure.pi fun j : Fin n ↦
      freeHaarProb d (unitChainStepExtent d (Fin.init μ) j) (Fin.init μ j) G
    have hsplit : MeasurePreserving
        (Equiv.prodCongr (Equiv.refl (Fin d → G)) (unitChainStepVarsEquiv d μ G))
        (μΩ.prod (Measure.pi μStep)) (μΩ.prod (μLast.prod μInit)) :=
      (MeasurePreserving.id μΩ).prod (measurePreserving_piFinLastSplitEquiv _ μStep)
    have hrearr : MeasurePreserving (chainStepRearrangeEquiv _ _ _)
        (μΩ.prod (μLast.prod μInit)) ((μΩ.prod μInit).prod μLast) :=
      ((MeasureTheory.measurePreserving_prodAssoc μΩ μInit μLast).symm
        MeasurableEquiv.prodAssoc).comp
        ((MeasurePreserving.id μΩ).prod Measure.measurePreserving_swap)
    have hprev : MeasurePreserving
        (Equiv.prodCongr (unitChainNonTreeEquiv d (Fin.init μ) G) (Equiv.refl _))
        ((μΩ.prod μInit).prod μLast)
        ((Measure.pi fun _ : { e : TorusSite d (unitChainExtent d (Fin.init μ)) × Fin d //
          e ∉ unitChainTree d (Fin.init μ) } ↦ TauCeti.haarProb G).prod μLast) :=
      (ih (Fin.init μ)).prod (MeasurePreserving.id μLast)
    exact ((measurePreserving_refineNonTreeEquiv (unitChainExtent d (Fin.init μ)) (μ (Fin.last n))
      (unitChainTree d (Fin.init μ)) G |>.comp hprev).comp hrearr).comp hsplit

/-- Specialization of `measurePreserving_unitChainNonTreeEquiv` to compact $U(1)$ (`Circle`). -/
theorem measurePreserving_unitChainNonTreeEquiv_circle (d : ℕ) {n : ℕ} (μ : Fin n → Fin d) :
    MeasurePreserving (unitChainNonTreeEquiv d μ Circle)
      ((Measure.pi fun _ : Fin d ↦ TauCeti.haarProb Circle).prod
        (Measure.pi fun i : Fin n ↦ freeHaarProb d (unitChainStepExtent d μ i) (μ i) Circle))
      (Measure.pi fun _ : { e : TorusSite d (unitChainExtent d μ) × Fin d //
        e ∉ unitChainTree d μ } ↦ TauCeti.haarProb Circle) :=
  measurePreserving_unitChainNonTreeEquiv d μ Circle

/-- Specialization of `measurePreserving_unitChainNonTreeEquiv` to `TauCeti.SU2`. -/
theorem measurePreserving_unitChainNonTreeEquiv_su2 (d : ℕ) {n : ℕ} (μ : Fin n → Fin d) :
    MeasurePreserving (unitChainNonTreeEquiv d μ TauCeti.SU2)
      ((Measure.pi fun _ : Fin d ↦ TauCeti.haarProb TauCeti.SU2).prod
        (Measure.pi fun i : Fin n ↦ freeHaarProb d (unitChainStepExtent d μ i) (μ i) TauCeti.SU2))
      (Measure.pi fun _ : { e : TorusSite d (unitChainExtent d μ) × Fin d //
        e ∉ unitChainTree d μ } ↦ TauCeti.haarProb TauCeti.SU2) := by
  have : SecondCountableTopology TauCeti.SU2 :=
    TopologicalSpace.secondCountableTopology_induced
      TauCeti.SU2 (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  exact measurePreserving_unitChainNonTreeEquiv d μ TauCeti.SU2

/-- Root Polyakov holonomies of the $n$-step refined link field equal `Ω` at every level. -/
@[simp, grind =]
theorem holonomy_extendFromNonTree_unitChainNonTreeEquiv (d : ℕ) {n : ℕ} (μ : Fin n → Fin d)
    (G : Type*) [Group G] (Ω : Fin d → G)
    (F : (i : Fin n) → RefinementFreeVars d (unitChainStepExtent d μ i) (μ i) G) (α : Fin d) :
    holonomy (extendFromNonTree (unitChainTree d μ) (unitChainNonTreeEquiv d μ G (Ω, F))) 0 α =
      Ω α := by
  induction n with
  | zero =>
    have hnot : ((0 : TorusSite d (unitChainExtent d μ)), α) ∉ unitChainTree d μ := by
      rw [unitChainTree_zero]; exact Finset.notMem_empty _
    rw [holonomy_def, show unitChainExtent d μ α = 1 from rfl,
      lineProduct_succ, lineProduct_zero, one_mul, shiftNat_zero,
      extendFromNonTree_of_notMem _ _ hnot]; rfl
  | succ n ih =>
    let U₀ := extendFromNonTree (unitChainTree d (Fin.init μ))
      (unitChainNonTreeEquiv d (Fin.init μ) G (Ω, fun j ↦ F j.castSucc))
    have h1 := holonomy_refineLinks_embedEven (μ (Fin.last n)) U₀ (F (Fin.last n)) 0 α
    rw [embedEven_zero] at h1; rw [extendFromNonTree_unitChainNonTreeEquiv_succ]
    exact h1.trans (ih (Fin.init μ) _)

/-- Complete tree-gauge, Polyakov-holonomy, 3-cube Bianchi, and 2-torus surface-closure properties
of the $n$-step link and plaquette fields produced from `(Ω, F_steps)`. -/
theorem unitChain_tree_holonomy_bianchi (d : ℕ) {n : ℕ} (μ : Fin n → Fin d)
    (G : Type*) [Group G] (Ω : Fin d → G)
    (F_steps : (i : Fin n) → RefinementFreeVars d (unitChainStepExtent d μ i) (μ i) G) :
    let U := extendFromNonTree (unitChainTree d μ) (unitChainNonTreeEquiv d μ G (Ω, F_steps))
    let P := plaquetteFieldOfLinks U
    (∀ e ∈ unitChainTree d μ, U e.1 e.2 = 1) ∧ (∀ α : Fin d, holonomy U 0 α = Ω α) ∧
      (∀ (x : TorusSite d (unitChainExtent d μ)) (f : FaceIdx d),
        P x f = plaquette U x f.1.1 f.1.2) ∧
      (∀ (x : TorusSite d (unitChainExtent d μ)) (c : CubeIdx d),
        bianchiCubeProduct U x c.1.1 c.1.2.1 c.1.2.2 = 1) ∧
      (∀ α β : Fin d, planeSurfaceProduct U 0 α β = Ω α * Ω β * (Ω α)⁻¹ * (Ω β)⁻¹) := by
  dsimp only; refine ⟨fun ⟨_, _⟩ he ↦ extendFromNonTree_of_mem _ _ he,
    holonomy_extendFromNonTree_unitChainNonTreeEquiv d μ G Ω F_steps,
    fun x f ↦ plaquetteFieldOfLinks_apply _ x f,
    fun x c ↦ bianchiCubeProduct_cubeIdx_eq_one _ x c, fun α β ↦ ?_⟩
  rw [planeSurfaceProduct_eq_holonomy_commutator,
    holonomy_extendFromNonTree_unitChainNonTreeEquiv,
    holonomy_extendFromNonTree_unitChainNonTreeEquiv]

/-! ### Genuine Two-Dimensional Comb-Gauge $2 \times 2$ Block Closure and Transporter Structure -/

private lemma doubleExtent2D_zero (L : Fin 2 → ℕ) :
    doubleExtent (doubleExtent L 0) 1 0 = 2 * L 0 := by
  rw [doubleExtent_of_ne (doubleExtent L 0) (by decide : (0 : Fin 2) ≠ 1), doubleExtent_self]

private lemma doubleExtent2D_one (L : Fin 2 → ℕ) :
    doubleExtent (doubleExtent L 0) 1 1 = 2 * L 1 := by
  rw [doubleExtent_self, doubleExtent_of_ne L (by decide : (1 : Fin 2) ≠ 0)]

private lemma val_cast_zmod_eq {m n : ℕ} (h : m = n) (z : ZMod m) :
    (cast (congrArg ZMod h) z).val = z.val := by subst h; rfl

private lemma val_planeSite2D {L : Fin 2 → ℕ} {i j : ℕ}
    (hi : i < 2 * L 0) (hj : j < 2 * L 1) :
    ((planeSite (0 : TorusSite 2 (doubleExtent (doubleExtent L 0) 1)) 0 1 i j) 0).val = i ∧
      ((planeSite (0 : TorusSite 2 (doubleExtent (doubleExtent L 0) 1)) 0 1 i j) 1).val = j := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_⟩
  · rw [planeSite_def, shiftNat_def, Function.update_of_ne h01, shiftNat_def, Function.update_self,
      Pi.zero_apply, zero_add, ZMod.val_natCast_of_lt (by rw [doubleExtent2D_zero]; exact hi)]
  · rw [planeSite_def, shiftNat_def, Function.update_self, shiftNat_def, Function.update_of_ne h10,
      Pi.zero_apply, zero_add, ZMod.val_natCast_of_lt (by rw [doubleExtent2D_one]; exact hj)]

private lemma isCombTreeLink_planeSite_zero {L : Fin 2 → ℕ} [∀ α, NeZero (L α)] {m : ℕ}
    (hm : m + 1 < 2 * L 0) :
    isCombTreeLink (planeSite (0 : TorusSite 2 (doubleExtent (doubleExtent L 0) 1)) 0 1 m 0) 0 := by
  refine isCombTreeLink_iff.mpr ⟨?_, fun ν hν ↦ ?_⟩
  · rw [(val_planeSite2D (by omega) (by have := NeZero.ne (L 1); omega)).1, doubleExtent2D_zero]
    exact hm
  · fin_cases ν
    · exact absurd hν (lt_irrefl 0)
    · simp [planeSite_zero_right, shiftNat_def, show (1 : Fin 2) ≠ 0 by decide]

private lemma isCombTreeLink_planeSite_one {L : Fin 2 → ℕ} (m : ℕ) {s : ℕ}
    (hs : s + 1 < 2 * L 1) :
    isCombTreeLink (planeSite (0 : TorusSite 2 (doubleExtent (doubleExtent L 0) 1)) 0 1 m s) 1 := by
  refine isCombTreeLink_iff.mpr ⟨?_, fun ν hν ↦ by fin_cases ν <;> simp at hν⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [planeSite_def, shiftNat_def, Function.update_self, shiftNat_def, Function.update_of_ne h10,
    Pi.zero_apply, zero_add, ZMod.val_natCast_of_lt (by rw [doubleExtent2D_one]; omega),
    doubleExtent2D_one]
  exact hs

private lemma isCombTreeLink_embedEven_dir_one {L : Fin 2 → ℕ} [∀ α, NeZero (L α)]
    (W : TorusSite 2 (doubleExtent L 0)) :
    isCombTreeLink (embedEven (doubleExtent L 0) 1 W) 1 := by
  rw [isCombTreeLink_iff]; refine ⟨?_, fun ν hν ↦ by fin_cases ν <;> simp at hν⟩
  rw [val_embedEven_self, doubleExtent_self]; have := ZMod.val_lt (W 1); omega

/-- On a $2 L_0 \times 2 L_1$ lattice in comb gauge, all three even-row vertical links
$U_1(2X)$, $U_1(2X + \hat 0)$, and $U_1(2X + 2\hat 0)$ belong to the comb tree and equal `1`. -/
theorem combGauge_block2d_vertical_links_eq_one {L : Fin 2 → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G]
    (U : CombGaugeLinkField2D (doubleExtent (doubleExtent L 0) 1) G) (X : TorusSite 2 L) :
    let x₀₀ := embedEven (doubleExtent L 0) 1 (embedEven L 0 X)
    (isCombTreeLink x₀₀ 1 ∧ isCombTreeLink (shift x₀₀ 0) 1 ∧
      isCombTreeLink (shift (shift x₀₀ 0) 0) 1) ∧
      U.1 x₀₀ 1 = 1 ∧ U.1 (shift x₀₀ 0) 1 = 1 ∧ U.1 (shift (shift x₀₀ 0) 0) 1 = 1 := by
  dsimp only
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have ht1 := isCombTreeLink_embedEven_dir_one (embedEven L 0 X)
  have ht2 : isCombTreeLink (shift (embedEven (doubleExtent L 0) 1 (embedEven L 0 X)) 0) 1 := by
    rw [shift_embedEven_of_ne (doubleExtent L 0) h01, shift_embedEven_self]
    exact isCombTreeLink_embedEven_dir_one (embedOdd L 0 X)
  have ht3 : isCombTreeLink
      (shift (shift (embedEven (doubleExtent L 0) 1 (embedEven L 0 X)) 0) 0) 1 := by
    rw [shift_embedEven_of_ne (doubleExtent L 0) h01, shift_embedEven_self,
      shift_embedEven_of_ne (doubleExtent L 0) h01, shift_embedOdd_self]
    exact isCombTreeLink_embedEven_dir_one (embedEven L 0 (shift X 0))
  exact ⟨⟨ht1, ht2, ht3⟩, U.2 _ 1 ht1, U.2 _ 1 ht2, U.2 _ 1 ht3⟩

/-- Genuine comb-gauge $2 \times 2$ block closure on $T^2$: transporting $P_4, P_3$ by
$a = U_0(2X)$ as $Q_4 = a P_4 a^{-1}$ and $Q_3 = a P_3 a^{-1}$ gives $P_{\mathrm{c}} = Q_4 Q_3 P_2
P_1$ and $Q_3 = Q_4^{-1} P_{\mathrm{c}} (P_2 P_1)^{-1}$ with unconjugated $P_{\mathrm{c}}$ and
$P_2 P_1$. -/
theorem combGauge_block2d_transported_plaquette {L : Fin 2 → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G]
    (U : CombGaugeLinkField2D (doubleExtent (doubleExtent L 0) 1) G) (X : TorusSite 2 L) :
    let x₀₀ := embedEven (doubleExtent L 0) 1 (embedEven L 0 X)
    let U_c := decimateLinks 0 (decimateLinks 1 U.1); let a := U.1 x₀₀ 0
    let P_c := plaquette U_c X 0 1
    let P₂ := plaquette U.1 x₀₀ 0 1; let P₁ := plaquette U.1 (shift x₀₀ 1) 0 1
    let P₄ := plaquette U.1 (shift x₀₀ 0) 0 1; let P₃ := plaquette U.1 (shift (shift x₀₀ 0) 1) 0 1
    let Q₄ := a * P₄ * a⁻¹; let Q₃ := a * P₃ * a⁻¹
    P_c = Q₄ * Q₃ * P₂ * P₁ ∧ Q₃ = Q₄⁻¹ * P_c * (P₂ * P₁)⁻¹ := by
  dsimp only
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let x₀₀ := embedEven (doubleExtent L 0) 1 (embedEven L 0 X)
  obtain ⟨_, hv0, hv1, hv2⟩ := combGauge_block2d_vertical_links_eq_one U X
  change U.1 x₀₀ 1 = 1 at hv0; change U.1 (shift x₀₀ 0) 1 = 1 at hv1
  change U.1 (shift (shift x₀₀ 0) 0) 1 = 1 at hv2
  have hUc_X0 : decimateLinks 0 (decimateLinks 1 U.1) X 0 = U.1 x₀₀ 0 * U.1 (shift x₀₀ 0) 0 := by
    simp [x₀₀, h01, shift_embedEven_of_ne (doubleExtent L 0) h01]
  have hUc_X1 : decimateLinks 0 (decimateLinks 1 U.1) X 1 = U.1 (shift x₀₀ 1) 1 := by
    simp [x₀₀, h10, hv0]
  have hUc_sX0_1 : decimateLinks 0 (decimateLinks 1 U.1) (shift X 0) 1 =
      U.1 (shift (shift (shift x₀₀ 0) 0) 1) 1 := by
    have hsh : embedEven (doubleExtent L 0) 1 (embedEven L 0 (shift X 0)) =
        shift (shift x₀₀ 0) 0 := by
      rw [← shift_embedOdd_self L 0 X,
        ← shift_embedEven_of_ne (doubleExtent L 0) h01 (embedOdd L 0 X),
        ← shift_embedEven_self L 0 X,
        ← shift_embedEven_of_ne (doubleExtent L 0) h01 (embedEven L 0 X)]
    simp [h10, embedOdd_def, hsh, hv2]
  have hUc_sX1_0 : decimateLinks 0 (decimateLinks 1 U.1) (shift X 1) 0 =
      U.1 (shift (shift x₀₀ 1) 1) 0 * U.1 (shift (shift (shift x₀₀ 0) 1) 1) 0 := by
    have hsh_even : embedEven (doubleExtent L 0) 1 (embedEven L 0 (shift X 1)) =
        shift (shift x₀₀ 1) 1 := by
      rw [← shift_embedEven_of_ne L h10 X, ← shift_embedOdd_self (doubleExtent L 0) 1 _,
        ← shift_embedEven_self (doubleExtent L 0) 1 _]
    have hsh_odd : embedEven (doubleExtent L 0) 1 (embedOdd L 0 (shift X 1)) =
        shift (shift (shift x₀₀ 0) 1) 1 := by
      rw [embedOdd_def, ← shift_embedEven_of_ne (doubleExtent L 0) h01, hsh_even,
        shift_comm (shift x₀₀ 1) 1 0, shift_comm x₀₀ 1 0]
    simp [h01, hsh_even, hsh_odd]
  have hPc : plaquette (decimateLinks 0 (decimateLinks 1 U.1)) X 0 1 =
      (U.1 x₀₀ 0 * plaquette U.1 (shift x₀₀ 0) 0 1 * (U.1 x₀₀ 0)⁻¹) *
        (U.1 x₀₀ 0 * plaquette U.1 (shift (shift x₀₀ 0) 1) 0 1 * (U.1 x₀₀ 0)⁻¹) *
        plaquette U.1 x₀₀ 0 1 * plaquette U.1 (shift x₀₀ 1) 0 1 := by
    rw [plaquette_def, hUc_X0, hUc_X1, hUc_sX0_1, hUc_sX1_0]
    simp only [plaquette_def, hv0, hv1, hv2, shift_comm (shift x₀₀ 0) 0 1, shift_comm x₀₀ 1 0]
    group
  exact ⟨hPc, (block2d_plaquette_iff _ _ _ _ _).mp hPc⟩

/-- Ordered product over coarse rows `0 ≤ r < k` in coarse column `i` of the generated left-column
fine plaquette pairs $P_2(i, r)\, P_1(i, r)$. -/
@[expose] def leftColBlockPlaqProd2D {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (U : LinkField 2 (doubleExtent (doubleExtent L 0) 1) G) (i : ℕ) : ℕ → G
  | 0 => 1
  | r + 1 => leftColBlockPlaqProd2D U i r *
      (plaquette U (planeSite 0 0 1 (2 * i) (2 * r)) 0 1 *
        plaquette U (planeSite 0 0 1 (2 * i) (2 * r + 1)) 0 1)

@[simp, grind =] theorem leftColBlockPlaqProd2D_zero {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (U : LinkField 2 (doubleExtent (doubleExtent L 0) 1) G) (i : ℕ) :
    leftColBlockPlaqProd2D U i 0 = 1 := by rfl

@[simp, grind =] theorem leftColBlockPlaqProd2D_succ {L : Fin 2 → ℕ} {G : Type*} [Group G]
    (U : LinkField 2 (doubleExtent (doubleExtent L 0) 1) G) (i r : ℕ) :
    leftColBlockPlaqProd2D U i (r + 1) = leftColBlockPlaqProd2D U i r *
      (plaquette U (planeSite 0 0 1 (2 * i) (2 * r)) 0 1 *
        plaquette U (planeSite 0 0 1 (2 * i) (2 * r + 1)) 0 1) := by rfl

private lemma planeSite_even_eq_embedEven2D {L : Fin 2 → ℕ} [∀ α, NeZero (L α)]
    (X : TorusSite 2 L) :
    planeSite (0 : TorusSite 2 (doubleExtent (doubleExtent L 0) 1)) 0 1
      (2 * ZMod.val (X 0)) (2 * ZMod.val (X 1)) =
      embedEven (doubleExtent L 0) 1 (embedEven L 0 X) := by
  have hv := val_planeSite2D (L := L) (i := 2 * ZMod.val (X 0)) (j := 2 * ZMod.val (X 1))
    (by have := ZMod.val_lt (X 0); omega) (by have := ZMod.val_lt (X 1); omega)
  ext α; apply ZMod.val_injective; fin_cases α
  · exact hv.1.trans (by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      change 2 * ZMod.val (X 0) = (embedEven (doubleExtent L 0) 1 (embedEven L 0 X) 0).val
      rw [embedEven_apply_of_ne (doubleExtent L 0) h01,
        val_cast_zmod_eq (doubleExtent_of_ne (doubleExtent L 0) h01).symm, val_embedEven_self])
  · exact hv.2.trans (by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      change 2 * ZMod.val (X 1) = (embedEven (doubleExtent L 0) 1 (embedEven L 0 X) 1).val
      rw [val_embedEven_self, embedEven_apply_of_ne L h10,
        val_cast_zmod_eq (doubleExtent_of_ne L h10).symm])

private lemma combGauge_plaquette_planeSite_eq_horiz_ratio {L : Fin 2 → ℕ}
    {G : Type*} [Group G]
    (U : CombGaugeLinkField2D (doubleExtent (doubleExtent L 0) 1) G) (m s : ℕ)
    (hs : s + 1 < 2 * L 1) :
    plaquette U.1 (planeSite (0 : TorusSite 2 (doubleExtent (doubleExtent L 0) 1)) 0 1 m s) 0 1 =
      U.1 (planeSite 0 0 1 m s) 0 * (U.1 (planeSite 0 0 1 m (s + 1)) 0)⁻¹ := by
  rw [plaquette_def, U.2 _ 1 (isCombTreeLink_planeSite_one m hs), ← planeSite_succ_left,
    U.2 _ 1 (isCombTreeLink_planeSite_one (m + 1) hs), ← planeSite_succ_right]; group

/-- In 2D comb gauge, `columnStripProduct U.1 0 0 1 (2 * i) (2 * k)` coincides with
`leftColBlockPlaqProd2D U.1 i k` for `i < L 0` and `k < L 1`. -/
theorem combGauge_columnStripProduct_eq_leftColBlockPlaqProd2D {L : Fin 2 → ℕ}
    [∀ α, NeZero (L α)] {G : Type*} [Group G]
    (U : CombGaugeLinkField2D (doubleExtent (doubleExtent L 0) 1) G) {i k : ℕ}
    (hi : i < L 0) (hk : k < L 1) :
    columnStripProduct U.1 0 0 1 (2 * i) (2 * k) = leftColBlockPlaqProd2D U.1 i k := by
  have hline0 : ∀ s : ℕ, s ≤ 2 * i → lineProduct U.1 0 0 s = 1 := fun s hs ↦ by
    induction s with
    | zero => simp
    | succ s ihs =>
      rw [lineProduct_succ, ihs (by omega), ← planeSite_zero_right 0 0 1 s,
        U.2 _ 0 (isCombTreeLink_planeSite_zero (by omega)), one_mul]
  have hline1 : ∀ s : ℕ, s < 2 * L 1 →
      lineProduct U.1 (shiftNat 0 0 (2 * i)) 1 s = 1 := fun s hs ↦ by
    induction s with
    | zero => simp
    | succ s ihs =>
      rw [lineProduct_succ, ihs (by omega), ← planeSite_def 0 0 1 (2 * i) s,
        U.2 _ 1 (isCombTreeLink_planeSite_one (2 * i) (by omega)), one_mul]
  have htrans : ∀ s : ℕ, s < 2 * L 1 → combTransportedPlaquette U.1 0 0 1 (2 * i) s =
      plaquette U.1 (planeSite 0 0 1 (2 * i) s) 0 1 := fun s hs ↦ by
    rw [combTransportedPlaquette_def, combPathProduct_def, hline0 (2 * i) le_rfl, hline1 s hs]; simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, columnStripProduct_succ,
      columnStripProduct_succ, ih (by omega), htrans (2 * k) (by omega),
      htrans (2 * k + 1) (by omega), leftColBlockPlaqProd2D_succ, mul_assoc]

/-- In 2D comb gauge, $a = U_0(2X)$ equals the inverse of `leftColBlockPlaqProd2D` over coarse rows
$r < \mathrm{val}(X_1)$, depending only on generated left-column plaquettes $P_1, P_2$. -/
theorem combGauge_block2d_corner_link_eq {L : Fin 2 → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G]
    (U : CombGaugeLinkField2D (doubleExtent (doubleExtent L 0) 1) G) (X : TorusSite 2 L) :
    let x₀₀ := embedEven (doubleExtent L 0) 1 (embedEven L 0 X)
    U.1 x₀₀ 0 = (leftColBlockPlaqProd2D U.1 (ZMod.val (X 0)) (ZMod.val (X 1)))⁻¹ ∧
      U.1 x₀₀ 0 =
        (columnStripProduct U.1 0 0 1 (2 * ZMod.val (X 0)) (2 * ZMod.val (X 1)))⁻¹ := by
  dsimp only
  have hbase := U.2 _ 0
    (isCombTreeLink_planeSite_zero (L := L) (m := 2 * ZMod.val (X 0))
      (by have := ZMod.val_lt (X 0); omega))
  have hprod : ∀ k : ℕ, k < L 1 → leftColBlockPlaqProd2D U.1 (ZMod.val (X 0)) k =
      (U.1 (planeSite 0 0 1 (2 * ZMod.val (X 0)) (2 * k)) 0)⁻¹ := fun k hk ↦ by
    induction k with
    | zero => rw [leftColBlockPlaqProd2D_zero, mul_zero, hbase, inv_one]
    | succ k ih =>
      rw [leftColBlockPlaqProd2D_succ, ih (by omega),
        combGauge_plaquette_planeSite_eq_horiz_ratio U (2 * ZMod.val (X 0)) (2 * k) (by omega),
        combGauge_plaquette_planeSite_eq_horiz_ratio U (2 * ZMod.val (X 0)) (2 * k + 1) (by omega)]
      group
  have hklt := ZMod.val_lt (X 1); have hmain := hprod (ZMod.val (X 1)) hklt
  rw [planeSite_even_eq_embedEven2D X] at hmain
  have hlink : U.1 (embedEven (doubleExtent L 0) 1 (embedEven L 0 X)) 0 =
      (leftColBlockPlaqProd2D U.1 (ZMod.val (X 0)) (ZMod.val (X 1)))⁻¹ := by rw [hmain, inv_inv]
  refine ⟨hlink, ?_⟩
  rw [combGauge_columnStripProduct_eq_leftColBlockPlaqProd2D U (ZMod.val_lt (X 0)) hklt, hlink]

/-- Two comb-gauge link fields agreeing on the generated left-column plaquettes $P_2, P_1$ for
coarse rows `r < ZMod.val (X 1)` have identical lower-left corner link $a = U_0(2X)$. -/
theorem combGauge_block2d_corner_link_congr {L : Fin 2 → ℕ} [∀ α, NeZero (L α)]
    {G : Type*} [Group G]
    (U V : CombGaugeLinkField2D (doubleExtent (doubleExtent L 0) 1) G) (X : TorusSite 2 L)
    (hgen : ∀ r : ℕ, r < ZMod.val (X 1) →
      let y := embedEven (doubleExtent L 0) 1
        (embedEven L 0 (Function.update X 1 (r : ZMod (L 1))))
      plaquette U.1 y 0 1 = plaquette V.1 y 0 1 ∧
        plaquette U.1 (shift y 1) 0 1 = plaquette V.1 (shift y 1) 0 1) :
    U.1 (embedEven (doubleExtent L 0) 1 (embedEven L 0 X)) 0 =
      V.1 (embedEven (doubleExtent L 0) 1 (embedEven L 0 X)) 0 := by
  rw [(combGauge_block2d_corner_link_eq U X).1, (combGauge_block2d_corner_link_eq V X).1]; congr 1
  suffices h : ∀ k : ℕ, k ≤ ZMod.val (X 1) → leftColBlockPlaqProd2D U.1 (ZMod.val (X 0)) k =
      leftColBlockPlaqProd2D V.1 (ZMod.val (X 0)) k from h _ le_rfl
  intro k hk; induction k with
  | zero => simp
  | succ r ih =>
    have hr_lt : r < L 1 := lt_of_lt_of_le (Nat.lt_succ_self r)
      (le_trans hk (le_of_lt (ZMod.val_lt (X 1))))
    let X_r : TorusSite 2 L := Function.update X 1 (r : ZMod (L 1))
    have hXr0 : ZMod.val (X_r 0) = ZMod.val (X 0) := by simp [X_r, show (0 : Fin 2) ≠ 1 by decide]
    have hXr1 : ZMod.val (X_r 1) = r := by simp [X_r, ZMod.val_natCast_of_lt hr_lt]
    have hy0 : planeSite (0 : TorusSite 2 (doubleExtent (doubleExtent L 0) 1)) 0 1
        (2 * ZMod.val (X 0)) (2 * r) = embedEven (doubleExtent L 0) 1 (embedEven L 0 X_r) := by
      rw [← hXr0, ← hXr1]; exact planeSite_even_eq_embedEven2D X_r
    have hy1 : planeSite (0 : TorusSite 2 (doubleExtent (doubleExtent L 0) 1)) 0 1
        (2 * ZMod.val (X 0)) (2 * r + 1) =
        shift (embedEven (doubleExtent L 0) 1 (embedEven L 0 X_r)) 1 := by
      rw [planeSite_succ_right, hy0]
    obtain ⟨hP2, hP1⟩ := hgen r (Nat.lt_of_succ_le hk)
    rw [leftColBlockPlaqProd2D_succ, leftColBlockPlaqProd2D_succ, ih (Nat.le_of_succ_le hk),
      hy0, hy1, hP2, hP1]

private lemma planeSite2D_ne {L : Fin 2 → ℕ} {i j i' j' : ℕ}
    (hi : i < 2 * L 0) (hj : j < 2 * L 1) (hi' : i' < 2 * L 0) (hj' : j' < 2 * L 1)
    (hne : i ≠ i' ∨ j ≠ j') :
    planeSite (0 : TorusSite 2 (doubleExtent (doubleExtent L 0) 1)) 0 1 i j ≠
      planeSite 0 0 1 i' j' := fun h ↦ by
  have h0 := (val_planeSite2D hi hj).1.symm.trans
    ((congrArg (fun z ↦ (z 0).val) h).trans (val_planeSite2D hi' hj').1)
  have h1 := (val_planeSite2D hi hj).2.symm.trans
    ((congrArg (fun z ↦ (z 1).val) h).trans (val_planeSite2D hi' hj').2)
  omega

/-- Non-Abelian $SU(2)$ witness on $4 \times 4$ (`L = fun _ ↦ 2`): explicit comb-gauge
`TauCeti.SU2` link field with $a = U_0(2X) \neq 1$, $Q_4 = a P_4 a^{-1} \neq P_4$,
$Q_3 = Q_4^{-1} P_{\mathrm{c}} (P_2 P_1)^{-1}$, and
$P_3 \neq P_4^{-1} P_{\mathrm{c}} (P_2 P_1)^{-1}$. -/
theorem exists_su2_combGauge_block2d_nontrivial_transporter :
    let L : Fin 2 → ℕ := fun _ ↦ 2
    let L_fine := doubleExtent (doubleExtent L 0) 1
    ∃ (U : CombGaugeLinkField2D L_fine TauCeti.SU2) (X : TorusSite 2 L),
      let x₀₀ := embedEven (doubleExtent L 0) 1 (embedEven L 0 X)
      let U_c := decimateLinks 0 (decimateLinks 1 U.1); let a := U.1 x₀₀ 0
      let P_c := plaquette U_c X 0 1
      let P₂ := plaquette U.1 x₀₀ 0 1; let P₁ := plaquette U.1 (shift x₀₀ 1) 0 1
      let P₄ := plaquette U.1 (shift x₀₀ 0) 0 1; let P₃ := plaquette U.1 (shift (shift x₀₀ 0) 1) 0 1
      let Q₄ := a * P₄ * a⁻¹; let Q₃ := a * P₃ * a⁻¹
      a ≠ 1 ∧ Q₄ ≠ P₄ ∧ Q₃ = Q₄⁻¹ * P_c * (P₂ * P₁)⁻¹ ∧ P₃ ≠ P₄⁻¹ * P_c * (P₂ * P₁)⁻¹ := by
  dsimp only
  let L : Fin 2 → ℕ := fun _ ↦ 2
  let L_fine := doubleExtent (doubleExtent L 0) 1
  let σ1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else I
  let σ3 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then I else -I) else 0
  have hσ1 : σ1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by simp [σ1, Matrix.det_fin_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ1, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ3 : σ3 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by simp [σ3, Matrix.det_fin_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ3, Matrix.mul_apply]
  let g₁ : TauCeti.SU2 := ⟨σ1, hσ1⟩
  let g₃ : TauCeti.SU2 := ⟨σ3, hσ3⟩
  let X : TorusSite 2 L := Function.update 0 1 1
  let x₀₀ : TorusSite 2 L_fine := embedEven (doubleExtent L 0) 1 (embedEven L 0 X)
  have hx₀₀ : x₀₀ = planeSite 0 0 1 0 2 := (planeSite_even_eq_embedEven2D X).symm
  have hsx₀ : shift x₀₀ 0 = planeSite 0 0 1 1 2 := by rw [hx₀₀, ← planeSite_succ_left]
  have hsx₁ : shift x₀₀ 1 = planeSite 0 0 1 0 3 := by rw [hx₀₀, ← planeSite_succ_right]
  have hsx₀₁ : shift (shift x₀₀ 0) 1 = planeSite 0 0 1 1 3 := by rw [hsx₀, ← planeSite_succ_right]
  have hwrap : ∀ m : ℕ, shift (planeSite (0 : TorusSite 2 L_fine) 0 1 m 3) 1 =
      planeSite 0 0 1 m 0 := fun m ↦ by
    rw [← planeSite_succ_right, show (3 + 1 : ℕ) = L_fine 1 from (doubleExtent2D_one L).symm,
      planeSite_period_right, ← planeSite_zero_right]
  let Uraw : LinkField 2 L_fine TauCeti.SU2 := fun z μ ↦
    if μ = 0 then
      if z = planeSite 0 0 1 0 2 then g₁ else if z = planeSite 0 0 1 1 2 then g₃ else 1
    else 1
  have hcomb : ∀ z μ, isCombTreeLink z μ → Uraw z μ = 1 := fun z μ htree ↦ by
    by_cases hμ : μ = 0
    · subst hμ
      have hz1 : (z 1).val = 0 := by
        rw [(isCombTreeLink_iff.mp htree).2 1 (by decide), ZMod.val_zero]
      have hn0 : z ≠ planeSite 0 0 1 0 2 := fun h ↦ by
        rw [h, (val_planeSite2D (L := L) (i := 0) (j := 2) (by decide) (by decide)).2] at hz1
        omega
      have hn1 : z ≠ planeSite 0 0 1 1 2 := fun h ↦ by
        rw [h, (val_planeSite2D (L := L) (i := 1) (j := 2) (by decide) (by decide)).2] at hz1
        omega
      dsimp only [Uraw]; simp only [↓reduceIte, hn0, hn1]
    · dsimp only [Uraw]; simp only [hμ, ↓reduceIte]
  let U : CombGaugeLinkField2D L_fine TauCeti.SU2 := ⟨Uraw, hcomb⟩
  have hU0 : ∀ i j : ℕ, i < 4 → j < 4 →
      U.1 (planeSite 0 0 1 i j) 0 =
        if i = 0 ∧ j = 2 then g₁ else if i = 1 ∧ j = 2 then g₃ else 1 := by
    intro i j hi hj
    dsimp only [U, Uraw]
    simp only [↓reduceIte]
    by_cases h02 : i = 0 ∧ j = 2
    · rcases h02 with ⟨rfl, rfl⟩; simp
    · have hne0 : planeSite (0 : TorusSite 2 L_fine) 0 1 i j ≠ planeSite 0 0 1 0 2 :=
        planeSite2D_ne (L := L) hi hj (by decide) (by decide) (by omega)
      by_cases h12 : i = 1 ∧ j = 2
      · rcases h12 with ⟨rfl, rfl⟩
        rw [ite_eq_right hne0, ite_eq_left rfl, ite_eq_right h02, ite_eq_left ⟨rfl, rfl⟩]
      · have hne1 : planeSite (0 : TorusSite 2 L_fine) 0 1 i j ≠ planeSite 0 0 1 1 2 :=
          planeSite2D_ne (L := L) hi hj (by decide) (by decide) (by omega)
        simp only [h02, h12, hne0, hne1, ↓reduceIte]
  have hU1 : ∀ z, U.1 z 1 = 1 := fun z ↦ by
    dsimp only [U, Uraw]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  have ha : U.1 x₀₀ 0 = g₁ := by rw [hx₀₀, hU0 0 2 (by decide) (by decide)]; simp
  have hP4 : plaquette U.1 (shift x₀₀ 0) 0 1 = g₃ := by
    rw [hsx₀, plaquette_def, ← planeSite_succ_right, hU0 1 2 (by decide) (by decide),
      hU0 1 3 (by decide) (by decide), hU1, hU1]
    simp
  have hP2 : plaquette U.1 x₀₀ 0 1 = g₁ := by
    rw [hx₀₀, plaquette_def, ← planeSite_succ_right, hU0 0 2 (by decide) (by decide),
      hU0 0 3 (by decide) (by decide), hU1, hU1]
    simp
  have hP1 : plaquette U.1 (shift x₀₀ 1) 0 1 = 1 := by
    rw [hsx₁, plaquette_def, hwrap 0, hU0 0 3 (by decide) (by decide),
      hU0 0 0 (by decide) (by decide), hU1, hU1]
    simp
  have hP3 : plaquette U.1 (shift (shift x₀₀ 0) 1) 0 1 = 1 := by
    rw [hsx₀₁, plaquette_def, hwrap 1, hU0 1 3 (by decide) (by decide),
      hU0 1 0 (by decide) (by decide), hU1, hU1]
    simp
  obtain ⟨hPc_eq, hQ3_eq⟩ := combGauge_block2d_transported_plaquette U X
  refine ⟨U, X, ?_, ?_, hQ3_eq, ?_⟩
  · intro ha1; rw [ha] at ha1
    have hm := congrArg (fun M : TauCeti.SU2 ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ha1
    simp [g₁, σ1] at hm
  · intro hQ4; rw [ha, hP4] at hQ4
    have hm := congrArg (fun M : TauCeti.SU2 ↦ ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im) hQ4
    have hinv1 : (g₁⁻¹ : TauCeti.SU2).1 = star σ1 := rfl
    simp [g₁, g₃, σ1, σ3, hinv1, Matrix.mul_apply, Fin.sum_univ_two] at hm; norm_num at hm
  · intro hbad
    have hPc_val : plaquette (decimateLinks 0 (decimateLinks 1 U.1)) X 0 1 = g₁ * g₃ := by
      have h := hPc_eq
      change plaquette (decimateLinks 0 (decimateLinks 1 U.1)) X 0 1 =
        (U.1 x₀₀ 0 * plaquette U.1 (shift x₀₀ 0) 0 1 * (U.1 x₀₀ 0)⁻¹) *
          (U.1 x₀₀ 0 * plaquette U.1 (shift (shift x₀₀ 0) 1) 0 1 * (U.1 x₀₀ 0)⁻¹) *
          plaquette U.1 x₀₀ 0 1 * plaquette U.1 (shift x₀₀ 1) 0 1 at h
      rw [ha, hP4, hP3, hP2, hP1] at h; simpa [mul_assoc] using h
    change plaquette U.1 (shift (shift x₀₀ 0) 1) 0 1 =
      (plaquette U.1 (shift x₀₀ 0) 0 1)⁻¹ *
        plaquette (decimateLinks 0 (decimateLinks 1 U.1)) X 0 1 *
        (plaquette U.1 x₀₀ 0 1 * plaquette U.1 (shift x₀₀ 1) 0 1)⁻¹ at hbad
    rw [hP3, hP4, hPc_val, hP2, hP1, mul_one] at hbad
    have hm := congrArg (fun M : TauCeti.SU2 ↦ ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) hbad
    have hinv1 : (g₁⁻¹ : TauCeti.SU2).1 = star σ1 := rfl
    have hinv3 : (g₃⁻¹ : TauCeti.SU2).1 = star σ3 := rfl
    simp [g₁, g₃, σ1, σ3, hinv1, hinv3, Matrix.mul_apply, Fin.sum_univ_two] at hm; norm_num at hm

end Papers.arxiv_2609_35722
