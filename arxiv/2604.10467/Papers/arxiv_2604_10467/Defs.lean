module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, "An Upper Bound on the Linear
   Turán Number of $k$-Crowns", arXiv:2604.10467, https://arxiv.org/abs/2604.10467. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.LinearTuran
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Ring

/-!
# Definitions and Structural Equivalences for $k$-Crowns (`arXiv:2604.10467`)

This module defines the $k$-crown `r`-uniform hypergraph `crownHypergraph r k hr hk` ($C_{1,k}^r$),
base-preserving crown embeddings (`IsCrownWithBase`), the edgewise maximum crown parameter
`crownBaseOrder` ($k(e)$), the auxiliary forbidden configuration `auxStarCrownHypergraph`
($C_{1,r}^*$) of Zhang–Broersma–Wang, and the high-degree vertex count `highDegCount`, together with
structural API and canonical hypergraph isomorphisms ($C_{1,3}^* \cong C_{1,3}^3$,
$C_{1,1}^r \cong P_2^r$, and $C_{1,2}^r \cong P_3^r$).

## Main declarations

- `Papers.arxiv_2604_10467.CrownVertex`, `crownBaseEdge`, `crownLeafEdge`, `crownHypergraph`:
  canonical `r`-uniform `k`-crown hypergraph $C_{1,k}^r$ for `2 ≤ r` and `k ≤ r`.
- `Papers.arxiv_2604_10467.IsCrownWithBase`, `crownBaseOrder`: base-specific crown containment
  and the maximum `t` such that `e` is the base edge of a copy of $C_{1,t}^r$ in `H`.
- `Papers.arxiv_2604_10467.AuxStarCrownVertex`, `auxStarCrownHypergraph`,
  `isIso_auxStarCrown_three`: Zhang–Broersma–Wang configuration $C_{1,r}^*$ and its isomorphism with
  $C_{1,3}^3$ at `r = 3`.
- `Papers.arxiv_2604_10467.crownHypergraph_one_iso_loosePath_two`,
  `Papers.arxiv_2604_10467.crownHypergraph_two_iso_loosePath_three`: isomorphisms
  $C_{1,1}^r \cong P_2^r$ and $C_{1,2}^r \cong P_3^r$.
- `Papers.arxiv_2604_10467.highDegCount`, `lowDegIndicator`: vertex count above a degree
  threshold and its complementary indicator.

## Source correspondence

- `main.tex`:
  - Section 1 (`main.tex:32`, Figure 1 `main.tex:34-61`): `CrownVertex`, `crownBaseEdge`,
    `crownLeafEdge`, `crownHypergraph`.
  - Section 1 (`main.tex:76,83`): `AuxStarCrownVertex`, `auxStarCrownHypergraph`,
    `isIso_auxStarCrown_three`.
  - Section 3 (`main.tex:167-175`): `highDegCount`, `lowDegIndicator`.
  - Section 3 Definition (`main.tex:215-217`): `IsCrownWithBase`, `crownBaseOrder`.
  - Section 4 (`main.tex:266`): `crownHypergraph_one_iso_loosePath_two`,
    `crownHypergraph_two_iso_loosePath_three`.

## Formalization Notes

None in this module (the remark threshold discrepancy at `main.tex:130` is recorded and
counterexample-verified in `SmallKAndRemarks`).
-/

public section

open Finset TauCeti UniformHypergraph

namespace Papers.arxiv_2604_10467

/-! ### 1. The `k`-Crown `r`-Uniform Hypergraph `C_{1,k}^r` -/

section CrownDef

/-- Canonical vertex type `Fin r ⊕ Fin k × Fin (r - 1)` of the `r`-uniform `k`-crown `C_{1,k}^r`:
`Fin r` indexes the base hyperedge and `Fin k × Fin (r - 1)` indexes the private vertices of the
`k` disjoint leaf hyperedges. -/
abbrev CrownVertex (r k : ℕ) : Type :=
  Fin r ⊕ Fin k × Fin (r - 1)

private def crownLeafInj (r k : ℕ) (i : Fin k) : Fin (r - 1) ↪ CrownVertex r k :=
  ⟨fun j ↦ Sum.inr (i, j), fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩

@[simp]
private lemma crownLeafInj_apply (r k : ℕ) (i : Fin k) (j : Fin (r - 1)) :
    crownLeafInj r k i j = Sum.inr (i, j) := rfl

/-- The base hyperedge of `C_{1,k}^r`, consisting of the `r` vertices `Sum.inl m`. -/
def crownBaseEdge (r k : ℕ) : Finset (CrownVertex r k) :=
  univ.map Function.Embedding.inl

lemma crownBaseEdge_def (r k : ℕ) :
    crownBaseEdge r k = univ.map Function.Embedding.inl := by rfl

@[simp, grind =]
lemma mem_crownBaseEdge_iff {r k : ℕ} {x : CrownVertex r k} :
    x ∈ crownBaseEdge r k ↔ ∃ m : Fin r, Sum.inl m = x := by
  simp [crownBaseEdge_def]

/-- Cardinality of the crown base edge `crownBaseEdge r k` is `r`. -/
@[simp]
theorem card_crownBaseEdge (r k : ℕ) : #(crownBaseEdge r k) = r := by
  simp [crownBaseEdge_def]

/-- The `i`-th leaf hyperedge of `C_{1,k}^r` (`k ≤ r`) has cardinality `r`. -/
def crownLeafEdge (r k : ℕ) (hk : k ≤ r) (i : Fin k) : Finset (CrownVertex r k) :=
  insert (Sum.inl (Fin.castLE hk i)) (univ.map (crownLeafInj r k i))

lemma crownLeafEdge_def (r k : ℕ) (hk : k ≤ r) (i : Fin k) :
    crownLeafEdge r k hk i =
      insert (Sum.inl (Fin.castLE hk i))
        (univ.image fun j : Fin (r - 1) ↦ (Sum.inr (i, j) : CrownVertex r k)) := by
  ext x
  simp [crownLeafEdge]

@[simp, grind =]
lemma mem_crownLeafEdge_iff {r k : ℕ} {hk : k ≤ r} {i : Fin k} {x : CrownVertex r k} :
    x ∈ crownLeafEdge r k hk i ↔
      x = Sum.inl (Fin.castLE hk i) ∨ ∃ j : Fin (r - 1), Sum.inr (i, j) = x := by
  simp [crownLeafEdge_def]

/-- Each leaf hyperedge `crownLeafEdge r k hk i` has cardinality `r` when `1 ≤ r`. -/
@[simp]
theorem card_crownLeafEdge {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (hk : k ≤ r) (i : Fin k) :
    #(crownLeafEdge r k hk i) = r := by
  have hnot : (Sum.inl (Fin.castLE hk i) : CrownVertex r k) ∉
      univ.image fun j : Fin (r - 1) ↦ (Sum.inr (i, j) : CrownVertex r k) := by
    simp
  rw [crownLeafEdge_def, card_insert_of_notMem hnot, card_image_of_injective _ (fun _ _ h ↦
    (Prod.ext_iff.mp (Sum.inr.inj h)).2), card_univ, Fintype.card_fin]
  omega

/-- Every leaf edge `crownLeafEdge r k hk i` is distinct from `crownBaseEdge r k` (`2 ≤ r`). -/
theorem crownLeafEdge_ne_crownBaseEdge {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (hk : k ≤ r) (i : Fin k) :
    crownLeafEdge r k hk i ≠ crownBaseEdge r k := by
  intro hEq
  let j₀ : Fin (r - 1) := ⟨0, by omega⟩
  have hmem : Sum.inr (i, j₀) ∈ crownBaseEdge r k := by
    rw [← hEq, mem_crownLeafEdge_iff]
    exact Or.inr ⟨j₀, rfl⟩
  rcases mem_crownBaseEdge_iff.mp hmem with ⟨m, hm⟩
  exact absurd hm Sum.inl_ne_inr

/-- Distinct leaf hyperedges of `C_{1,k}^r` are pairwise disjoint. -/
theorem disjoint_crownLeafEdge {r k : ℕ} (hk : k ≤ r) {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    Disjoint (crownLeafEdge r k hk i₁) (crownLeafEdge r k hk i₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_crownLeafEdge_iff.mp hx₁ with rfl | ⟨j₁, rfl⟩ <;>
    rcases mem_crownLeafEdge_iff.mp hx₂ with h₂ | ⟨j₂, h₂⟩
  · exact hne (Fin.castLE_injective hk (Sum.inl.inj h₂))
  · exact absurd h₂ Sum.inr_ne_inl
  · exact absurd h₂ Sum.inr_ne_inl
  · exact hne (Prod.ext_iff.mp (Sum.inr.inj h₂)).1.symm

/-- The leaf-edge map `i ↦ crownLeafEdge r k hk i` is injective. -/
theorem crownLeafEdge_injective {r k : ℕ} (hk : k ≤ r) :
    Function.Injective (crownLeafEdge r k hk) := by
  intro i₁ i₂ hEq
  by_contra hne
  have hmem : Sum.inl (Fin.castLE hk i₁) ∈ crownLeafEdge r k hk i₂ := by
    rw [← hEq]
    exact mem_crownLeafEdge_iff.mpr (Or.inl rfl)
  exact Finset.disjoint_left.mp (disjoint_crownLeafEdge hk hne)
    (mem_crownLeafEdge_iff.mpr (Or.inl rfl)) hmem

/-- Each leaf hyperedge `crownLeafEdge r k hk i` meets `crownBaseEdge r k` solely at
`Sum.inl (Fin.castLE hk i)`. -/
theorem crownLeafEdge_inter_crownBaseEdge {r : ℕ} {k : ℕ} (hk : k ≤ r) (i : Fin k) :
    crownLeafEdge r k hk i ∩ crownBaseEdge r k = {Sum.inl (Fin.castLE hk i)} := by
  ext x
  simp only [mem_inter, mem_crownLeafEdge_iff, mem_crownBaseEdge_iff, mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨j, rfl⟩, m, hm⟩
    · rfl
    · exact absurd hm Sum.inl_ne_inr
  · rintro rfl
    exact ⟨Or.inl rfl, Fin.castLE hk i, rfl⟩

/-- The **`k`-crown** `C_{1,k}^r` (`2 ≤ r`, `k ≤ r`): the `r`-uniform hypergraph on
`CrownVertex r k` consisting of the base edge `crownBaseEdge r k` together with `k` pairwise
disjoint leaf edges `crownLeafEdge r k hk i` intersecting the base in distinct vertices. -/
def crownHypergraph (r k : ℕ) (hr : 2 ≤ r) (hk : k ≤ r) :
    UniformHypergraph r (CrownVertex r k) where
  edges := insert (crownBaseEdge r k) (univ.image (crownLeafEdge r k hk))
  edge_card e he := by
    rcases mem_insert.mp he with rfl | himg
    · exact card_crownBaseEdge r k
    · rcases mem_image.mp himg with ⟨i, _, rfl⟩
      exact card_crownLeafEdge (by omega) k hk i

lemma crownHypergraph_def (r k : ℕ) (hr : 2 ≤ r) (hk : k ≤ r) :
    (crownHypergraph r k hr hk).edges =
      insert (crownBaseEdge r k) (univ.image (crownLeafEdge r k hk)) := by rfl

@[simp, grind =]
theorem mem_edges_crownHypergraph_iff {r k : ℕ} (hr : 2 ≤ r) (hk : k ≤ r)
    {e : Finset (CrownVertex r k)} :
    e ∈ (crownHypergraph r k hr hk).edges ↔
      e = crownBaseEdge r k ∨ ∃ i : Fin k, crownLeafEdge r k hk i = e := by
  simp [crownHypergraph_def]

/-- The `k`-crown `C_{1,k}^r` (`2 ≤ r`, `k ≤ r`) has `k + 1` hyperedges. -/
@[simp]
theorem card_edges_crownHypergraph (r k : ℕ) (hr : 2 ≤ r) (hk : k ≤ r) :
    #(crownHypergraph r k hr hk).edges = k + 1 := by
  have hnot : crownBaseEdge r k ∉ univ.image (crownLeafEdge r k hk) := by
    simp only [mem_image, mem_univ, true_and]
    rintro ⟨i, hi⟩
    exact crownLeafEdge_ne_crownBaseEdge hr hk i hi
  rw [crownHypergraph_def, card_insert_of_notMem hnot,
    card_image_of_injective _ (crownLeafEdge_injective hk), card_univ, Fintype.card_fin]

/-- The vertex type `CrownVertex r k` has cardinality `r + k * (r - 1)`. -/
theorem card_crownVertex (r k : ℕ) : Fintype.card (CrownVertex r k) = r + k * (r - 1) := by
  simp [CrownVertex]

/-- Every `k`-crown `C_{1,k}^r` (`2 ≤ r`, `k ≤ r`) is a linear `r`-uniform hypergraph. -/
theorem isLinear_crownHypergraph (r k : ℕ) (hr : 2 ≤ r) (hk : k ≤ r) :
    (crownHypergraph r k hr hk).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rcases (mem_edges_crownHypergraph_iff hr hk).mp he₁ with rfl | ⟨i₁, rfl⟩ <;>
    rcases (mem_edges_crownHypergraph_iff hr hk).mp he₂ with rfl | ⟨i₂, rfl⟩
  · exact absurd rfl hne
  · rw [inter_comm, crownLeafEdge_inter_crownBaseEdge]; simp
  · rw [crownLeafEdge_inter_crownBaseEdge]; simp
  · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h)
    rw [Finset.disjoint_iff_inter_eq_empty.mp (disjoint_crownLeafEdge hk hi)]; simp

end CrownDef

/-! ### 2. Base-Preserving Crown Embeddings and `crownBaseOrder` (`k(e)`) -/

section CrownBase

/-- `H` contains a copy of `C_{1,t}^r` with `e` as its base edge (`2 ≤ r`, `t ≤ r`). -/
def IsCrownWithBase {V : Type*} [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (e : Finset V) (t : ℕ) : Prop :=
  ∃ (hr : 2 ≤ r) (ht : t ≤ r) (f : CrownVertex r t → V),
    (crownHypergraph r t hr ht).IsEmbed H f ∧ (crownBaseEdge r t).image f = e

lemma isCrownWithBase_def {V : Type*} [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (e : Finset V) (t : ℕ) :
    IsCrownWithBase H e t =
      ∃ (hr : 2 ≤ r) (ht : t ≤ r) (f : CrownVertex r t → V),
        (crownHypergraph r t hr ht).IsEmbed H f ∧ (crownBaseEdge r t).image f = e := by rfl

/-- Any base-specific copy of `C_{1,t}^r` in `H` yields a hypergraph embedding of `C_{1,t}^r`. -/
theorem IsCrownWithBase.embeds {V : Type*} [DecidableEq V] {r : ℕ}
    {H : UniformHypergraph r V} {e : Finset V} {t : ℕ} (hr : 2 ≤ r) (ht : t ≤ r)
    (h : IsCrownWithBase H e t) : (crownHypergraph r t hr ht).Embeds H := by
  rcases h with ⟨_, _, f, hf, _⟩
  exact embeds_iff.mpr ⟨f, hf⟩

/-- If `IsCrownWithBase H e t`, then `e` is a hyperedge of `H`. -/
theorem IsCrownWithBase.mem_edges {V : Type*} [DecidableEq V] {r : ℕ}
    {H : UniformHypergraph r V} {e : Finset V} {t : ℕ} (h : IsCrownWithBase H e t) :
    e ∈ H.edges := by
  rcases h with ⟨hr, ht, f, hf, hbase⟩
  rw [← hbase]
  exact (isEmbed_iff.mp hf).2.image_mem
    ((mem_edges_crownHypergraph_iff hr ht).mpr (Or.inl rfl))

/-- Every edge `e ∈ H.edges` (`2 ≤ r`) is the base edge of a `0`-crown `C_{1,0}^r`. -/
theorem isCrownWithBase_zero {V : Type*} [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} {e : Finset V} (he : e ∈ H.edges) :
    IsCrownWithBase H e 0 := by
  have heq : Fintype.card (Fin r) = Fintype.card ↥e := by
    rw [Fintype.card_coe, Fintype.card_fin, H.edge_card e he]
  let φ : Fin r ≃ ↥e := Fintype.equivOfCardEq heq
  let f : CrownVertex r 0 → V := Sum.elim (fun m ↦ (φ m).1) (fun p ↦ p.1.elim0)
  have hfinj : Function.Injective f := by
    rintro (m₁ | ⟨i₁, _⟩) (m₂ | ⟨i₂, _⟩) hEq
    · exact congrArg Sum.inl (φ.injective (Subtype.ext hEq))
    · exact i₂.elim0
    · exact i₁.elim0
    · exact i₁.elim0
  have hfimg : (crownBaseEdge r 0).image f = e := by
    ext x
    simp only [mem_image, mem_crownBaseEdge_iff]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact (φ m).2
    · intro hx
      refine ⟨Sum.inl (φ.symm ⟨x, hx⟩), ⟨_, rfl⟩, ?_⟩
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩)
  refine ⟨hr, Nat.zero_le r, f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun g hg ↦ ?_⟩, hfimg⟩
  rcases (mem_edges_crownHypergraph_iff hr (Nat.zero_le r)).mp hg with rfl | ⟨i, _⟩
  · rwa [hfimg]
  · exact i.elim0

/-- Monotonicity of `IsCrownWithBase H e`: a `t₂`-crown on base `e` contains a `t₁`-crown on `e`
for `t₁ ≤ t₂`. -/
theorem IsCrownWithBase.mono_le {V : Type*} [DecidableEq V] {r : ℕ}
    {H : UniformHypergraph r V} {e : Finset V} {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h : IsCrownWithBase H e t₂) : IsCrownWithBase H e t₁ := by
  rcases h with ⟨hr, ht₂, f, hf, hfbase⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let ι : CrownVertex r t₁ ↪ CrownVertex r t₂ :=
    ⟨Sum.map id (fun p ↦ (Fin.castLE h12 p.1, p.2)), by
      rintro (m₁ | ⟨i₁, j₁⟩) (m₂ | ⟨i₂, j₂⟩) hEq
      · exact congrArg Sum.inl (Sum.inl.inj hEq)
      · exact absurd hEq Sum.inl_ne_inr
      · exact absurd hEq Sum.inr_ne_inl
      · obtain ⟨hi, hj⟩ := Prod.ext_iff.mp (Sum.inr.inj hEq)
        exact congrArg Sum.inr (Prod.ext (Fin.castLE_injective h12 hi) hj)⟩
  have hbase_img : (crownBaseEdge r t₁).image (f ∘ ι) = e := by
    rw [← hfbase]
    ext x
    simp only [mem_image, Function.comp_apply, mem_crownBaseEdge_iff]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨Sum.inl m, ⟨m, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨Sum.inl m, ⟨m, rfl⟩, rfl⟩
  refine ⟨hr, h12.trans ht₂, f ∘ ι, isEmbed_iff.mpr ⟨hfinj.comp ι.injective,
    isHom_iff.mpr fun g hg ↦ ?_⟩, hbase_img⟩
  rcases (mem_edges_crownHypergraph_iff hr (h12.trans ht₂)).mp hg with rfl | ⟨i, rfl⟩
  · rw [hbase_img]
    exact hfbase ▸ hfhom.image_mem ((mem_edges_crownHypergraph_iff hr ht₂).mpr (Or.inl rfl))
  · have himg : (crownLeafEdge r t₁ (h12.trans ht₂) i).image ι =
        crownLeafEdge r t₂ ht₂ (Fin.castLE h12 i) := by
      ext y
      simp only [mem_image, mem_crownLeafEdge_iff, ι]
      constructor
      · rintro ⟨x, rfl | ⟨j, rfl⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Sum.inl (Fin.castLE (h12.trans ht₂) i), Or.inl rfl, rfl⟩
        · exact ⟨Sum.inr (i, j), Or.inr ⟨j, rfl⟩, rfl⟩
    rw [← image_image, himg]
    exact hfhom.image_mem
      ((mem_edges_crownHypergraph_iff hr ht₂).mpr (Or.inr ⟨Fin.castLE h12 i, rfl⟩))

/-- Equivalence between `IsCrownWithBase H e t` and the existence of `t` distinct vertices in `e`
together with `t` pairwise disjoint edges `g i ∈ H.edges` meeting `e` solely at `v i`. -/
theorem isCrownWithBase_iff {V : Type*} [DecidableEq V] {r t : ℕ} (hr : 2 ≤ r) (ht : t ≤ r)
    {H : UniformHypergraph r V} {e : Finset V} :
    IsCrownWithBase H e t ↔
      e ∈ H.edges ∧
        ∃ (v : Fin t ↪ V) (g : Fin t → Finset V),
          (∀ i, v i ∈ e) ∧
          (∀ i, g i ∈ H.edges ∧ g i ∩ e = {v i}) ∧
          Pairwise (fun i₁ i₂ ↦ Disjoint (g i₁) (g i₂)) := by
  constructor
  · intro h
    rcases h with ⟨_, _, f, hf, hfbase⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    have heH : e ∈ H.edges := hfbase ▸ hfhom.image_mem
      ((mem_edges_crownHypergraph_iff hr ht).mpr (Or.inl rfl))
    let v : Fin t ↪ V :=
      ⟨fun i ↦ f (Sum.inl (Fin.castLE ht i)),
        fun i₁ i₂ hEq ↦ Fin.castLE_injective ht (Sum.inl.inj (hfinj hEq))⟩
    let g : Fin t → Finset V := fun i ↦ (crownLeafEdge r t ht i).image f
    refine ⟨heH, v, g, fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩, fun i₁ i₂ hne ↦ ?_⟩
    · rw [← hfbase]
      exact mem_image_of_mem f (mem_crownBaseEdge_iff.mpr ⟨Fin.castLE ht i, rfl⟩)
    · exact hfhom.image_mem ((mem_edges_crownHypergraph_iff hr ht).mpr (Or.inr ⟨i, rfl⟩))
    · rw [← hfbase, ← image_inter _ _ hfinj, crownLeafEdge_inter_crownBaseEdge, image_singleton]
      rfl
    · dsimp only
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases mem_image.mp hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases mem_image.mp hx₂ with ⟨y₂, hy₂, hEq⟩
      obtain rfl := hfinj hEq.symm
      exact Finset.disjoint_left.mp (disjoint_crownLeafEdge ht hne) hy₁ hy₂
  · rintro ⟨heH, v, g, hv, hg, hdisj⟩
    let S : Finset V := univ.image v
    have hSe : S ⊆ e := fun x hx ↦ by
      rcases mem_image.mp hx with ⟨i, _, rfl⟩
      exact hv i
    have hScard : #S = t := by
      rw [card_image_of_injective _ v.injective, card_univ, Fintype.card_fin]
    have hremCard : Fintype.card (Fin (r - t)) = Fintype.card ↥(e \ S) := by
      rw [Fintype.card_coe, Fintype.card_fin, card_sdiff_of_subset hSe, H.edge_card e heH, hScard]
    let ψ : Fin (r - t) ≃ ↥(e \ S) := Fintype.equivOfCardEq hremCard
    let fBase : Fin r → V := fun m ↦
      if hm : m.1 < t then v ⟨m.1, hm⟩ else (ψ ⟨m.1 - t, by omega⟩).1
    have hfBase_mem : ∀ m : Fin r, fBase m ∈ e := fun m ↦ by
      dsimp only [fBase]; split_ifs with hm
      · exact hv ⟨m.1, hm⟩
      · exact (mem_sdiff.mp (ψ _).2).1
    have hfBase_inj : Function.Injective fBase := fun m₁ m₂ hEq ↦ by
      dsimp only [fBase] at hEq
      by_cases h₁ : m₁.1 < t <;> by_cases h₂ : m₂.1 < t <;>
        simp only [h₁, h₂, ↓reduceDIte] at hEq
      · have hval : (⟨m₁.1, h₁⟩ : Fin t).1 = (⟨m₂.1, h₂⟩ : Fin t).1 :=
          congrArg Fin.val (v.injective hEq)
        exact Fin.ext hval
      · have hmem : v (⟨m₁.1, h₁⟩ : Fin t) ∈ S := mem_image_of_mem v (mem_univ _)
        rw [hEq] at hmem
        exact absurd hmem (mem_sdiff.mp (ψ ⟨m₂.1 - t, by omega⟩).2).2
      · have hmem : v (⟨m₂.1, h₂⟩ : Fin t) ∈ S := mem_image_of_mem v (mem_univ _)
        rw [← hEq] at hmem
        exact absurd hmem (mem_sdiff.mp (ψ ⟨m₁.1 - t, by omega⟩).2).2
      · have hm := congrArg Fin.val (ψ.injective (Subtype.ext hEq))
        dsimp at hm; exact Fin.ext (by omega)
    have hleafCard : ∀ i : Fin t, Fintype.card (Fin (r - 1)) = Fintype.card ↥((g i).erase (v i)) :=
      fun i ↦ by
        have hvi : v i ∈ g i := (mem_inter.mp ((hg i).2 ▸ mem_singleton_self (v i))).1
        rw [Fintype.card_coe, Fintype.card_fin, card_erase_of_mem hvi, H.edge_card _ (hg i).1]
    let φ : ∀ i : Fin t, Fin (r - 1) ≃ ↥((g i).erase (v i)) :=
      fun i ↦ Fintype.equivOfCardEq (hleafCard i)
    let f : CrownVertex r t → V := Sum.elim fBase (fun p ↦ (φ p.1 p.2).1)
    have hfinj : Function.Injective f := by
      rintro (m₁ | ⟨i₁, j₁⟩) (m₂ | ⟨i₂, j₂⟩) hEq
      · exact congrArg Sum.inl (hfBase_inj hEq)
      · exfalso
        change fBase m₁ = (φ i₂ j₂).1 at hEq
        have hin_e : (φ i₂ j₂).1 ∈ e := hEq ▸ hfBase_mem m₁
        have hin_g : (φ i₂ j₂).1 ∈ g i₂ := mem_of_mem_erase (φ i₂ j₂).2
        have hne_v : (φ i₂ j₂).1 ≠ v i₂ := (mem_erase.mp (φ i₂ j₂).2).1
        have hmem_inter : (φ i₂ j₂).1 ∈ g i₂ ∩ e := mem_inter.mpr ⟨hin_g, hin_e⟩
        rw [(hg i₂).2, mem_singleton] at hmem_inter
        exact hne_v hmem_inter
      · exfalso
        change (φ i₁ j₁).1 = fBase m₂ at hEq
        have hin_e : (φ i₁ j₁).1 ∈ e := hEq.symm ▸ hfBase_mem m₂
        have hin_g : (φ i₁ j₁).1 ∈ g i₁ := mem_of_mem_erase (φ i₁ j₁).2
        have hne_v : (φ i₁ j₁).1 ≠ v i₁ := (mem_erase.mp (φ i₁ j₁).2).1
        have hmem_inter : (φ i₁ j₁).1 ∈ g i₁ ∩ e := mem_inter.mpr ⟨hin_g, hin_e⟩
        rw [(hg i₁).2, mem_singleton] at hmem_inter
        exact hne_v hmem_inter
      · by_cases hi : i₁ = i₂
        · subst hi
          exact congrArg Sum.inr (Prod.ext rfl ((φ i₁).injective (Subtype.ext hEq)))
        · exfalso
          change (φ i₁ j₁).1 = (φ i₂ j₂).1 at hEq
          exact Finset.disjoint_left.mp (hdisj hi)
            (mem_of_mem_erase (φ i₁ j₁).2) (hEq ▸ mem_of_mem_erase (φ i₂ j₂).2)
    have hfBase_img : (crownBaseEdge r t).image f = e := by
      refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · rcases mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases mem_crownBaseEdge_iff.mp hy with ⟨m, rfl⟩
        exact hfBase_mem m
      · rw [card_image_of_injective _ hfinj, card_crownBaseEdge, H.edge_card e heH]
    refine ⟨hr, ht, f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun c hc ↦ ?_⟩, hfBase_img⟩
    rcases (mem_edges_crownHypergraph_iff hr ht).mp hc with rfl | ⟨i, rfl⟩
    · rwa [hfBase_img]
    · have himg : (crownLeafEdge r t ht i).image f = g i := by
        refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
        · rcases mem_image.mp hx with ⟨y, hy, rfl⟩
          rcases mem_crownLeafEdge_iff.mp hy with rfl | ⟨j, rfl⟩
          · have : f (Sum.inl (Fin.castLE ht i)) = v i := by
              change fBase (Fin.castLE ht i) = v i
              simp [fBase, i.isLt]
            rw [this]
            exact (mem_inter.mp ((hg i).2 ▸ mem_singleton_self (v i))).1
          · exact mem_of_mem_erase (φ i j).2
        · rw [card_image_of_injective _ hfinj, card_crownLeafEdge (by omega),
            H.edge_card _ (hg i).1]
      rw [himg]; exact (hg i).1

/-- Linear-hypergraph specialization of `isCrownWithBase_iff`: `g i ∩ e = {v i}` reduces to
`g i ≠ e ∧ v i ∈ g i`. -/
theorem isCrownWithBase_iff_of_isLinear {V : Type*} [DecidableEq V] {r t : ℕ}
    (hr : 2 ≤ r) (ht : t ≤ r) {H : UniformHypergraph r V} (hH : H.IsLinear) {e : Finset V} :
    IsCrownWithBase H e t ↔
      e ∈ H.edges ∧
        ∃ (v : Fin t ↪ V) (g : Fin t → Finset V),
          (∀ i, v i ∈ e) ∧
          (∀ i, g i ∈ H.edges ∧ g i ≠ e ∧ v i ∈ g i) ∧
          Pairwise (fun i₁ i₂ ↦ Disjoint (g i₁) (g i₂)) := by
  rw [isCrownWithBase_iff hr ht]
  constructor
  · rintro ⟨heH, v, g, hv, hg, hdisj⟩
    refine ⟨heH, v, g, hv, fun i ↦ ⟨(hg i).1, fun hEq ↦ ?_, ?_⟩, hdisj⟩
    · have h1 : #(g i ∩ e) = 1 := by rw [(hg i).2, card_singleton]
      rw [hEq, inter_self, H.edge_card e heH] at h1; omega
    · exact (mem_inter.mp ((hg i).2 ▸ mem_singleton_self (v i))).1
  · rintro ⟨heH, v, g, hv, hg, hdisj⟩
    refine ⟨heH, v, g, hv, fun i ↦ ⟨(hg i).1, ?_⟩, hdisj⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨(hg i).2.2, hv i⟩, fun x hx ↦ ?_⟩
    exact card_le_one.mp (hH.card_inter_le_one (hg i).1 heH (hg i).2.1)
      x hx (v i) (mem_inter.mpr ⟨(hg i).2.2, hv i⟩)

/-- The edgewise maximum `t ≤ r` such that `e` is the base edge of a copy of `C_{1,t}^r` in `H`
(totalized to `0` when `e ∉ H.edges`). -/
noncomputable def crownBaseOrder {V : Type*} [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (e : Finset V) : ℕ := by
  classical exact ((Finset.range (r + 1)).filter (IsCrownWithBase H e)).sup id

/-- For any edge `e`, `crownBaseOrder H e ≤ r`. -/
theorem crownBaseOrder_le {V : Type*} [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (e : Finset V) : crownBaseOrder H e ≤ r := by
  classical
  unfold crownBaseOrder
  refine Finset.sup_le fun t ht ↦ ?_
  have := (mem_filter.mp ht).1
  rw [mem_range] at this
  dsimp only [id]
  omega

/-- Lower bound on `crownBaseOrder H e`: `IsCrownWithBase H e t` (`t ≤ r`) implies
`t ≤ crownBaseOrder H e`. -/
theorem le_crownBaseOrder {V : Type*} [DecidableEq V] {r t : ℕ}
    {H : UniformHypergraph r V} {e : Finset V} (ht : t ≤ r) (h : IsCrownWithBase H e t) :
    t ≤ crownBaseOrder H e := by
  classical
  unfold crownBaseOrder
  exact Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)

/-- If `crownBaseOrder H e < t` (`t ≤ r`), then `e` is not the base of any copy of `C_{1,t}^r`. -/
theorem not_isCrownWithBase_of_crownBaseOrder_lt {V : Type*} [DecidableEq V] {r t : ℕ}
    {H : UniformHypergraph r V} {e : Finset V} (hlt : crownBaseOrder H e < t)
    (ht : t ≤ r) : ¬ IsCrownWithBase H e t :=
  fun h ↦ absurd (le_crownBaseOrder ht h) (not_le.mpr hlt)

/-- Every edge `e ∈ H.edges` (`2 ≤ r`) is the base of a copy of `C_{1,crownBaseOrder H e}^r`. -/
theorem isCrownWithBase_crownBaseOrder {V : Type*} [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} {e : Finset V} (he : e ∈ H.edges) :
    IsCrownWithBase H e (crownBaseOrder H e) := by
  classical
  unfold crownBaseOrder
  have hne : ((Finset.range (r + 1)).filter (IsCrownWithBase H e)).Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), isCrownWithBase_zero hr he⟩⟩
  obtain ⟨t, ht, hEq⟩ := Finset.exists_mem_eq_sup _ hne id
  dsimp only [id] at hEq
  rw [hEq]
  exact (mem_filter.mp ht).2

/-- In a `C_{1,k}^r`-free hypergraph (`2 ≤ r`, `k ≤ r`), every edge `e ∈ H.edges` satisfies
`crownBaseOrder H e < k`. -/
theorem crownBaseOrder_lt_of_not_embeds {V : Type*} [DecidableEq V] {r k : ℕ} (hr : 2 ≤ r)
    (hk : k ≤ r) {H : UniformHypergraph r V}
    (hfree : ¬ (crownHypergraph r k hr hk).Embeds H) {e : Finset V} (he : e ∈ H.edges) :
    crownBaseOrder H e < k := by
  by_contra hge
  have hk_le : k ≤ crownBaseOrder H e := by omega
  have hbase : IsCrownWithBase H e k :=
    (isCrownWithBase_crownBaseOrder hr he).mono_le hk_le
  exact hfree (hbase.embeds hr hk)

end CrownBase

/-! ### 3. High-Degree Vertex Count and Indicator -/

section HighDeg

/-- Number of vertices in `H` having degree at least `d`. -/
def highDegCount {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (d : ℕ) : ℕ :=
  #(Finset.univ.filter (fun v : V ↦ d ≤ H.degree v))

lemma highDegCount_def {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (d : ℕ) :
    highDegCount H d = #(Finset.univ.filter (fun v : V ↦ d ≤ H.degree v)) := by rfl

/-- The number of high-degree vertices never exceeds `Fintype.card V`. -/
theorem highDegCount_le_card {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (d : ℕ) : highDegCount H d ≤ Fintype.card V :=
  (card_filter_le _ _).trans_eq (card_univ)

/-- Indicator `I(v)` equal to `1` if `H.degree v < d` and `0` otherwise (`d ≤ H.degree v`). -/
def lowDegIndicator {V : Type*} [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (d : ℕ) (v : V) : ℝ :=
  if H.degree v < d then 1 else 0

lemma lowDegIndicator_def {V : Type*} [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (d : ℕ) (v : V) :
    lowDegIndicator H d v = if H.degree v < d then 1 else 0 := by rfl

@[simp]
theorem lowDegIndicator_of_lt {V : Type*} [DecidableEq V] {r : ℕ}
    {H : UniformHypergraph r V} {d : ℕ} {v : V} (hv : H.degree v < d) :
    lowDegIndicator H d v = 1 := by
  rw [lowDegIndicator_def, ite_eq_left_iff]
  intro h
  exact absurd hv h

@[simp]
theorem lowDegIndicator_of_le {V : Type*} [DecidableEq V] {r : ℕ}
    {H : UniformHypergraph r V} {d : ℕ} {v : V} (hv : d ≤ H.degree v) :
    lowDegIndicator H d v = 0 := by
  rw [lowDegIndicator_def, ite_eq_right_iff]
  intro h
  exact absurd hv (not_le.mpr h)

/-- Nonnegativity of `lowDegIndicator H d v`. -/
theorem lowDegIndicator_nonneg {V : Type*} [DecidableEq V] {r : ℕ}
    (H : UniformHypergraph r V) (d : ℕ) (v : V) :
    0 ≤ lowDegIndicator H d v := by
  rw [lowDegIndicator_def]
  split_ifs <;> norm_num

/-- The sum of `lowDegIndicator H d v` over all `v : V` equals
`Fintype.card V - highDegCount H d`. -/
theorem sum_lowDegIndicator_eq_card_sub_highDegCount {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (H : UniformHypergraph r V) (d : ℕ) :
    ∑ v : V, lowDegIndicator H d v = ((Fintype.card V - highDegCount H d : ℕ) : ℝ) := by
  have hpart : #(Finset.univ.filter (fun v : V ↦ H.degree v < d)) + highDegCount H d =
      Fintype.card V := by
    rw [highDegCount_def]
    simpa [not_lt] using card_filter_add_card_filter_not (s := (univ : Finset V))
      (p := fun v : V ↦ H.degree v < d)
  have hcard : #(Finset.univ.filter (fun v : V ↦ H.degree v < d)) =
      Fintype.card V - highDegCount H d := by omega
  calc ∑ v : V, lowDegIndicator H d v
      = ∑ v : V, if H.degree v < d then (1 : ℝ) else 0 := by
          simp only [lowDegIndicator_def]
    _ = (#(Finset.univ.filter (fun v : V ↦ H.degree v < d)) : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ((Fintype.card V - highDegCount H d : ℕ) : ℝ) := by rw [hcard]

end HighDeg

/-! ### 4. Auxiliary Star-Crown `C_{1,r}^*` and Small-`k` Isomorphisms -/

section AuxStarCrownAndSmallK

/-- Canonical vertex type of the Zhang–Broersma–Wang auxiliary configuration `C_{1,r}^*` (`r ≥ 3`):
center `()`, `r - 2` star leaves of `r - 1` vertices, and `2` disjoint edges of `r` vertices. -/
abbrev AuxStarCrownVertex (r : ℕ) : Type :=
  Unit ⊕ (Fin (r - 2) × Fin (r - 1)) ⊕ (Fin 2 × Fin r)

/-- For `3 ≤ r`, `AuxStarCrownVertex r` has cardinality `r ^ 2 - r + 3`. -/
theorem card_auxStarCrownVertex {r : ℕ} (hr : 3 ≤ r) :
    Fintype.card (AuxStarCrownVertex r) = r ^ 2 - r + 3 := by
  simp only [AuxStarCrownVertex, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  zify [show 1 ≤ m + 3 by omega, show 2 ≤ m + 3 by omega, show m + 3 ≤ (m + 3) ^ 2 by nlinarith]
  ring

private def auxStarInj (r : ℕ) (i : Fin (r - 2)) : Fin (r - 1) ↪ AuxStarCrownVertex r :=
  ⟨fun j ↦ Sum.inr (Sum.inl (i, j)),
    fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h))).2⟩

@[simp]
private lemma auxStarInj_apply (r : ℕ) (i : Fin (r - 2)) (j : Fin (r - 1)) :
    auxStarInj r i j = Sum.inr (Sum.inl (i, j)) := rfl

private def auxDisjInj (r : ℕ) (b : Fin 2) : Fin r ↪ AuxStarCrownVertex r :=
  ⟨fun j ↦ Sum.inr (Sum.inr (b, j)),
    fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h))).2⟩

@[simp]
private lemma auxDisjInj_apply (r : ℕ) (b : Fin 2) (j : Fin r) :
    auxDisjInj r b j = Sum.inr (Sum.inr (b, j)) := rfl

private def auxTransStarInj (r : ℕ) (hr : 3 ≤ r) : Fin (r - 2) ↪ AuxStarCrownVertex r :=
  ⟨fun i ↦ Sum.inr (Sum.inl (i, ⟨0, by omega⟩)),
    fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h))).1⟩

@[simp]
private lemma auxTransStarInj_apply (r : ℕ) (hr : 3 ≤ r) (i : Fin (r - 2)) :
    auxTransStarInj r hr i = Sum.inr (Sum.inl (i, ⟨0, by omega⟩)) := rfl

private def auxTransDisjInj (r : ℕ) (hr : 3 ≤ r) : Fin 2 ↪ AuxStarCrownVertex r :=
  ⟨fun b ↦ Sum.inr (Sum.inr (b, ⟨0, by omega⟩)),
    fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1⟩

@[simp]
private lemma auxTransDisjInj_apply (r : ℕ) (hr : 3 ≤ r) (b : Fin 2) :
    auxTransDisjInj r hr b = Sum.inr (Sum.inr (b, ⟨0, by omega⟩)) := rfl

private def auxStarEdge (r : ℕ) (i : Fin (r - 2)) : Finset (AuxStarCrownVertex r) :=
  insert (Sum.inl ()) (univ.map (auxStarInj r i))

@[simp]
private lemma mem_auxStarEdge_iff {r : ℕ} {i : Fin (r - 2)} {x : AuxStarCrownVertex r} :
    x ∈ auxStarEdge r i ↔ x = Sum.inl () ∨ ∃ j : Fin (r - 1), Sum.inr (Sum.inl (i, j)) = x := by
  simp [auxStarEdge]

private def auxDisjEdge (r : ℕ) (b : Fin 2) : Finset (AuxStarCrownVertex r) :=
  univ.map (auxDisjInj r b)

@[simp]
private lemma mem_auxDisjEdge_iff {r : ℕ} {b : Fin 2} {x : AuxStarCrownVertex r} :
    x ∈ auxDisjEdge r b ↔ ∃ j : Fin r, Sum.inr (Sum.inr (b, j)) = x := by
  simp [auxDisjEdge]

private def auxTransEdge (r : ℕ) (hr : 3 ≤ r) : Finset (AuxStarCrownVertex r) :=
  univ.map (auxTransStarInj r hr) ∪ univ.map (auxTransDisjInj r hr)

@[simp]
private lemma mem_auxTransEdge_iff {r : ℕ} (hr : 3 ≤ r) {x : AuxStarCrownVertex r} :
    x ∈ auxTransEdge r hr ↔
      (∃ i : Fin (r - 2), Sum.inr (Sum.inl (i, ⟨0, by omega⟩)) = x) ∨
      (∃ b : Fin 2, Sum.inr (Sum.inr (b, ⟨0, by omega⟩)) = x) := by
  simp only [auxTransEdge, mem_union, mem_map, mem_univ, true_and, auxTransStarInj_apply,
    auxTransDisjInj_apply]

private lemma card_auxStarEdge {r : ℕ} (hr : 3 ≤ r) (i : Fin (r - 2)) :
    #(auxStarEdge r i) = r := by
  have hnot : (Sum.inl () : AuxStarCrownVertex r) ∉ univ.map (auxStarInj r i) := by
    simp
  rw [auxStarEdge, card_insert_of_notMem hnot, card_map, card_univ, Fintype.card_fin]
  omega

private lemma card_auxDisjEdge (r : ℕ) (b : Fin 2) : #(auxDisjEdge r b) = r := by
  rw [auxDisjEdge, card_map, card_univ, Fintype.card_fin]

private lemma card_auxTransEdge {r : ℕ} (hr : 3 ≤ r) : #(auxTransEdge r hr) = r := by
  have hdisj : Disjoint (univ.map (auxTransStarInj r hr)) (univ.map (auxTransDisjInj r hr)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_map.mp hx₁ with ⟨i, _, rfl⟩
    rcases mem_map.mp hx₂ with ⟨b, _, hEq⟩
    simp at hEq
  rw [auxTransEdge, card_union_of_disjoint hdisj, card_map, card_map, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- The Zhang–Broersma–Wang auxiliary forbidden hypergraph `C_{1,r}^*` (`3 ≤ r`) on `r^2 - r + 3`
vertices with `r + 1` edges. -/
def auxStarCrownHypergraph (r : ℕ) (hr : 3 ≤ r) : UniformHypergraph r (AuxStarCrownVertex r) where
  edges := insert (auxTransEdge r hr) (univ.image (auxStarEdge r) ∪ univ.image (auxDisjEdge r))
  edge_card e he := by
    rcases mem_insert.mp he with rfl | hu
    · exact card_auxTransEdge hr
    · rcases mem_union.mp hu with hs | hd
      · rcases mem_image.mp hs with ⟨i, _, rfl⟩; exact card_auxStarEdge hr i
      · rcases mem_image.mp hd with ⟨b, _, rfl⟩; exact card_auxDisjEdge r b

private lemma auxStar_inter_auxTrans_le {r : ℕ} (hr : 3 ≤ r) (i : Fin (r - 2)) :
    #(auxStarEdge r i ∩ auxTransEdge r hr) ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  rcases mem_inter.mp hx with ⟨hxS, hxT⟩
  rcases mem_inter.mp hy with ⟨hyS, hyT⟩
  rcases mem_auxStarEdge_iff.mp hxS with rfl | ⟨j₁, rfl⟩
  · simp at hxT
  · rcases mem_auxStarEdge_iff.mp hyS with h | ⟨j₂, rfl⟩
    · simp [h] at hyT
    · rcases mem_auxTransEdge_iff hr |>.mp hxT with ⟨i₁, h₁⟩ | ⟨b₁, h₁⟩ <;>
        rcases mem_auxTransEdge_iff hr |>.mp hyT with ⟨i₂, h₂⟩ | ⟨b₂, h₂⟩
      · obtain ⟨_, hj₁⟩ := Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h₁))
        obtain ⟨_, hj₂⟩ := Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h₂))
        dsimp only at hj₁ hj₂
        rw [← hj₁, ← hj₂]
      · simp at h₂
      · simp at h₁
      · simp at h₁

private lemma auxDisj_inter_auxTrans_le {r : ℕ} (hr : 3 ≤ r) (b : Fin 2) :
    #(auxDisjEdge r b ∩ auxTransEdge r hr) ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  rcases mem_inter.mp hx with ⟨hxD, hxT⟩
  rcases mem_inter.mp hy with ⟨hyD, hyT⟩
  rcases mem_auxDisjEdge_iff.mp hxD with ⟨j₁, rfl⟩
  rcases mem_auxDisjEdge_iff.mp hyD with ⟨j₂, rfl⟩
  rcases mem_auxTransEdge_iff hr |>.mp hxT with ⟨i₁, h₁⟩ | ⟨b₁, h₁⟩ <;>
    rcases mem_auxTransEdge_iff hr |>.mp hyT with ⟨i₂, h₂⟩ | ⟨b₂, h₂⟩
  · simp at h₁
  · simp at h₁
  · simp at h₂
  · obtain ⟨_, hj₁⟩ := Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h₁))
    obtain ⟨_, hj₂⟩ := Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h₂))
    dsimp only at hj₁ hj₂
    rw [← hj₁, ← hj₂]

/-- For `3 ≤ r`, the auxiliary configuration `auxStarCrownHypergraph r hr` (`C_{1,r}^*`) is
linear. -/
theorem isLinear_auxStarCrownHypergraph (r : ℕ) (hr : 3 ≤ r) :
    (auxStarCrownHypergraph r hr).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  have classify : ∀ e ∈ (auxStarCrownHypergraph r hr).edges,
      e = auxTransEdge r hr ∨ (∃ i, e = auxStarEdge r i) ∨ (∃ b, e = auxDisjEdge r b) := by
    intro e he
    rcases mem_insert.mp he with rfl | hu
    · exact Or.inl rfl
    · rcases mem_union.mp hu with hs | hd
      · rcases mem_image.mp hs with ⟨i, _, rfl⟩; exact Or.inr (Or.inl ⟨i, rfl⟩)
      · rcases mem_image.mp hd with ⟨b, _, rfl⟩; exact Or.inr (Or.inr ⟨b, rfl⟩)
  rcases classify e₁ he₁ with rfl | ⟨i₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
    rcases classify e₂ he₂ with rfl | ⟨i₂, rfl⟩ | ⟨b₂, rfl⟩
  · exact absurd rfl hne
  · rw [inter_comm]; exact auxStar_inter_auxTrans_le hr i₂
  · rw [inter_comm]; exact auxDisj_inter_auxTrans_le hr b₂
  · exact auxStar_inter_auxTrans_le hr i₁
  · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h)
    refine card_le_one.mpr fun x hx y hy ↦ ?_
    rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rcases mem_inter.mp hy with ⟨hy₁, hy₂⟩
    rcases mem_auxStarEdge_iff.mp hx₁ with rfl | ⟨j₁, rfl⟩
    · rcases mem_auxStarEdge_iff.mp hy₁ with h | ⟨j₂, rfl⟩
      · exact h.symm
      · exfalso
        rcases mem_auxStarEdge_iff.mp hy₂ with h' | ⟨j₂', h'⟩
        · exact Sum.inl_ne_inr h'.symm
        · exact hi (Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h'))).1.symm
    · exfalso
      rcases mem_auxStarEdge_iff.mp hx₂ with h' | ⟨j₁', h'⟩
      · exact Sum.inr_ne_inl h'
      · exact hi (Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h'))).1.symm
  · have hdisj : Disjoint (auxStarEdge r i₁) (auxDisjEdge r b₂) := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rcases mem_auxDisjEdge_iff.mp hx₂ with ⟨j, rfl⟩
      rcases mem_auxStarEdge_iff.mp hx₁ with h | ⟨j', h⟩ <;> simp at h
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp
  · exact auxDisj_inter_auxTrans_le hr b₁
  · have hdisj : Disjoint (auxDisjEdge r b₁) (auxStarEdge r i₂) := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rcases mem_auxDisjEdge_iff.mp hx₁ with ⟨j, rfl⟩
      rcases mem_auxStarEdge_iff.mp hx₂ with h | ⟨j', h⟩ <;> simp at h
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp
  · have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg _ h)
    have hdisj : Disjoint (auxDisjEdge r b₁) (auxDisjEdge r b₂) := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rcases mem_auxDisjEdge_iff.mp hx₁ with ⟨j₁, rfl⟩
      rcases mem_auxDisjEdge_iff.mp hx₂ with ⟨j₂, h⟩
      exact hb (Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1.symm
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp

/-- For `3 ≤ r`, `auxStarCrownHypergraph r hr` (`C_{1,r}^*`) has `r + 1` hyperedges. -/
theorem card_edges_auxStarCrownHypergraph (r : ℕ) (hr : 3 ≤ r) :
    #(auxStarCrownHypergraph r hr).edges = r + 1 := by
  have hnotT : auxTransEdge r hr ∉ univ.image (auxStarEdge r) ∪ univ.image (auxDisjEdge r) := by
    simp only [mem_union, mem_image, mem_univ, true_and, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hEq⟩
      have hm : (Sum.inl () : AuxStarCrownVertex r) ∈ auxTransEdge r hr := by
        rw [← hEq]; exact mem_auxStarEdge_iff.mpr (Or.inl rfl)
      simp [mem_auxTransEdge_iff hr] at hm
    · rintro ⟨b, hEq⟩
      let i₀ : Fin (r - 2) := ⟨0, by omega⟩
      have hm : (Sum.inr (Sum.inl (i₀, ⟨0, by omega⟩)) : AuxStarCrownVertex r) ∈
          auxDisjEdge r b := by
        rw [hEq]; exact (mem_auxTransEdge_iff hr).mpr (Or.inl ⟨i₀, rfl⟩)
      simp at hm
  have hdisj_im : Disjoint (univ.image (auxStarEdge r)) (univ.image (auxDisjEdge r)) := by
    rw [Finset.disjoint_left]; rintro e he₁ he₂
    rcases mem_image.mp he₁ with ⟨i, _, rfl⟩; rcases mem_image.mp he₂ with ⟨b, _, hEq⟩
    have hm : (Sum.inl () : AuxStarCrownVertex r) ∈ auxDisjEdge r b := by
      rw [hEq]; exact mem_auxStarEdge_iff.mpr (Or.inl rfl)
    simp at hm
  have hinjS : Function.Injective (auxStarEdge r) := by
    intro i₁ i₂ hEq
    let j₀ : Fin (r - 1) := ⟨0, by omega⟩
    have hm : (Sum.inr (Sum.inl (i₁, j₀)) : AuxStarCrownVertex r) ∈ auxStarEdge r i₂ := by
      rw [← hEq]; exact mem_auxStarEdge_iff.mpr (Or.inr ⟨j₀, rfl⟩)
    rcases mem_auxStarEdge_iff.mp hm with h | ⟨_, h⟩
    · exact absurd h Sum.inr_ne_inl
    · exact (Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h))).1.symm
  have hinjD : Function.Injective (auxDisjEdge r) := by
    intro b₁ b₂ hEq
    let j₀ : Fin r := ⟨0, by omega⟩
    have hm : (Sum.inr (Sum.inr (b₁, j₀)) : AuxStarCrownVertex r) ∈ auxDisjEdge r b₂ := by
      rw [← hEq]; exact mem_auxDisjEdge_iff.mpr ⟨j₀, rfl⟩
    rcases mem_auxDisjEdge_iff.mp hm with ⟨_, h⟩
    exact (Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1.symm
  have hedge_def : (auxStarCrownHypergraph r hr).edges =
      insert (auxTransEdge r hr) (univ.image (auxStarEdge r) ∪ univ.image (auxDisjEdge r)) := by
    rfl
  rw [hedge_def, card_insert_of_notMem hnotT, card_union_of_disjoint hdisj_im,
    card_image_of_injective _ hinjS, card_image_of_injective _ hinjD, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- At `r = 3`, `C_{1,3}^*` is isomorphic to `C_{1,3}^3`. -/
theorem isIso_auxStarCrown_three :
    (auxStarCrownHypergraph 3 (by omega)).IsIso (crownHypergraph 3 3 (by omega) (by omega)) := by
  let f : AuxStarCrownVertex 3 → CrownVertex 3 3 := fun x ↦ match x with
    | Sum.inl () => Sum.inr (0, 0)
    | Sum.inr (Sum.inl (0, 0)) => Sum.inl 0
    | Sum.inr (Sum.inl (0, 1)) => Sum.inr (0, 1)
    | Sum.inr (Sum.inr (0, 0)) => Sum.inl 1
    | Sum.inr (Sum.inr (0, 1)) => Sum.inr (1, 0)
    | Sum.inr (Sum.inr (0, 2)) => Sum.inr (1, 1)
    | Sum.inr (Sum.inr (1, 0)) => Sum.inl 2
    | Sum.inr (Sum.inr (1, 1)) => Sum.inr (2, 0)
    | Sum.inr (Sum.inr (1, 2)) => Sum.inr (2, 1)
  let g : CrownVertex 3 3 → AuxStarCrownVertex 3 := fun y ↦ match y with
    | Sum.inl 0 => Sum.inr (Sum.inl (0, 0))
    | Sum.inl 1 => Sum.inr (Sum.inr (0, 0))
    | Sum.inl 2 => Sum.inr (Sum.inr (1, 0))
    | Sum.inr (0, 0) => Sum.inl ()
    | Sum.inr (0, 1) => Sum.inr (Sum.inl (0, 1))
    | Sum.inr (1, 0) => Sum.inr (Sum.inr (0, 1))
    | Sum.inr (1, 1) => Sum.inr (Sum.inr (0, 2))
    | Sum.inr (2, 0) => Sum.inr (Sum.inr (1, 1))
    | Sum.inr (2, 1) => Sum.inr (Sum.inr (1, 2))
  let φ : AuxStarCrownVertex 3 ≃ CrownVertex 3 3 :=
    { toFun := f, invFun := g
      left_inv := fun x ↦ by
        rcases x with ⟨⟩ | (⟨i, j⟩ | ⟨b, k⟩)
        · rfl
        · fin_cases i; fin_cases j <;> rfl
        · fin_cases b <;> fin_cases k <;> rfl
      right_inv := fun y ↦ by
        rcases y with m | ⟨i, j⟩
        · fin_cases m <;> rfl
        · fin_cases i <;> fin_cases j <;> rfl }
  refine isIso_iff.mpr ⟨⟨φ, fun e he ↦ ?_⟩⟩
  clear he
  constructor
  · intro heA
    change e ∈ insert (auxTransEdge 3 (by omega))
      (univ.image (auxStarEdge 3) ∪ univ.image (auxDisjEdge 3)) at heA
    rcases mem_insert.mp heA with rfl | hu
    · have himg : (auxTransEdge 3 (by omega)).map φ.toEmbedding = crownBaseEdge 3 3 := by
        ext y; simp only [mem_map, mem_crownBaseEdge_iff, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases (mem_auxTransEdge_iff (by omega)).mp hx with ⟨i, rfl⟩ | ⟨b, rfl⟩
          · fin_cases i; exact ⟨0, rfl⟩
          · fin_cases b
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        · rintro ⟨m, rfl⟩
          fin_cases m
          · exact ⟨Sum.inr (Sum.inl (0, 0)), by simp [mem_auxTransEdge_iff], rfl⟩
          · exact ⟨Sum.inr (Sum.inr (0, 0)), by simp [mem_auxTransEdge_iff], rfl⟩
          · exact ⟨Sum.inr (Sum.inr (1, 0)), by simp [mem_auxTransEdge_iff], rfl⟩
      rw [himg]; exact (mem_edges_crownHypergraph_iff (by omega) (by omega)).mpr (Or.inl rfl)
    · rcases mem_union.mp hu with hs | hd
      · rcases mem_image.mp hs with ⟨i, _, rfl⟩
        obtain rfl : i = 0 := Fin.ext (by omega)
        have himg : (auxStarEdge 3 0).map φ.toEmbedding = crownLeafEdge 3 3 (by omega) 0 := by
          ext y; simp only [mem_map, mem_crownLeafEdge_iff, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rcases mem_auxStarEdge_iff.mp hx with rfl | ⟨j, rfl⟩
            · exact Or.inr ⟨0, rfl⟩
            · fin_cases j
              · exact Or.inl rfl
              · exact Or.inr ⟨1, rfl⟩
          · rintro (rfl | ⟨j, rfl⟩)
            · exact ⟨Sum.inr (Sum.inl (0, 0)), by simp [mem_auxStarEdge_iff], rfl⟩
            · fin_cases j
              · exact ⟨Sum.inl (), by simp [mem_auxStarEdge_iff], rfl⟩
              · exact ⟨Sum.inr (Sum.inl (0, 1)), by simp [mem_auxStarEdge_iff], rfl⟩
        rw [himg]; exact (mem_edges_crownHypergraph_iff (by omega) (by omega)).mpr (Or.inr ⟨0, rfl⟩)
      · rcases mem_image.mp hd with ⟨b, _, rfl⟩
        by_cases hb : b = 0
        · subst hb
          have himg : (auxDisjEdge 3 0).map φ.toEmbedding = crownLeafEdge 3 3 (by omega) 1 := by
            ext y; simp only [mem_map, mem_crownLeafEdge_iff, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨x, hx, rfl⟩
              rcases mem_auxDisjEdge_iff.mp hx with ⟨j, rfl⟩
              fin_cases j
              · exact Or.inl rfl
              · exact Or.inr ⟨0, rfl⟩
              · exact Or.inr ⟨1, rfl⟩
            · rintro (rfl | ⟨j, rfl⟩)
              · exact ⟨Sum.inr (Sum.inr (0, 0)), by simp [mem_auxDisjEdge_iff], rfl⟩
              · fin_cases j
                · exact ⟨Sum.inr (Sum.inr (0, 1)), by simp [mem_auxDisjEdge_iff], rfl⟩
                · exact ⟨Sum.inr (Sum.inr (0, 2)), by simp [mem_auxDisjEdge_iff], rfl⟩
          rw [himg]
          exact (mem_edges_crownHypergraph_iff (by omega) (by omega)).mpr (Or.inr ⟨1, rfl⟩)
        · obtain rfl : b = 1 := Fin.ext (by omega)
          have himg : (auxDisjEdge 3 1).map φ.toEmbedding = crownLeafEdge 3 3 (by omega) 2 := by
            ext y; simp only [mem_map, mem_crownLeafEdge_iff, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨x, hx, rfl⟩
              rcases mem_auxDisjEdge_iff.mp hx with ⟨j, rfl⟩
              fin_cases j
              · exact Or.inl rfl
              · exact Or.inr ⟨0, rfl⟩
              · exact Or.inr ⟨1, rfl⟩
            · rintro (rfl | ⟨j, rfl⟩)
              · exact ⟨Sum.inr (Sum.inr (1, 0)), by simp [mem_auxDisjEdge_iff], rfl⟩
              · fin_cases j
                · exact ⟨Sum.inr (Sum.inr (1, 1)), by simp [mem_auxDisjEdge_iff], rfl⟩
                · exact ⟨Sum.inr (Sum.inr (1, 2)), by simp [mem_auxDisjEdge_iff], rfl⟩
          rw [himg]
          exact (mem_edges_crownHypergraph_iff (by omega) (by omega)).mpr (Or.inr ⟨2, rfl⟩)
  · intro heC
    have hmap : ∀ c ∈ (crownHypergraph 3 3 (by omega) (by omega)).edges,
        c.map φ.symm.toEmbedding ∈ (auxStarCrownHypergraph 3 (by omega)).edges := by
      intro c hc
      rcases (mem_edges_crownHypergraph_iff (by omega) (by omega)).mp hc with rfl | ⟨i, rfl⟩
      · have himg : (crownBaseEdge 3 3).map φ.symm.toEmbedding = auxTransEdge 3 (by omega) := by
          ext x; simp only [mem_map, mem_crownBaseEdge_iff, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
            fin_cases m <;> simp [mem_auxTransEdge_iff, φ, g]
          · intro hx
            rcases (mem_auxTransEdge_iff (by omega)).mp hx with ⟨i, rfl⟩ | ⟨b, rfl⟩
            · fin_cases i; exact ⟨Sum.inl 0, ⟨0, rfl⟩, rfl⟩
            · fin_cases b
              · exact ⟨Sum.inl 1, ⟨1, rfl⟩, rfl⟩
              · exact ⟨Sum.inl 2, ⟨2, rfl⟩, rfl⟩
        rw [himg]
        change auxTransEdge 3 (by omega) ∈ insert (auxTransEdge 3 (by omega)) _
        exact mem_insert_self _ _
      · by_cases hi0 : i = 0
        · subst hi0
          have himg : (crownLeafEdge 3 3 (by omega) 0).map φ.symm.toEmbedding =
              auxStarEdge 3 0 := by
            ext x; simp only [mem_map, mem_crownLeafEdge_iff, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
              · simp [φ, g]
              · fin_cases j <;> simp [φ, g]
            · intro hx
              rcases mem_auxStarEdge_iff.mp hx with rfl | ⟨j, rfl⟩
              · exact ⟨Sum.inr (0, 0), Or.inr ⟨0, rfl⟩, rfl⟩
              · fin_cases j
                · exact ⟨Sum.inl 0, Or.inl rfl, rfl⟩
                · exact ⟨Sum.inr (0, 1), Or.inr ⟨1, rfl⟩, rfl⟩
          rw [himg]
          change auxStarEdge 3 0 ∈ insert (auxTransEdge 3 (by omega)) _
          exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ 0)))
        · by_cases hi1 : i = 1
          · subst hi1
            have himg : (crownLeafEdge 3 3 (by omega) 1).map φ.symm.toEmbedding =
                auxDisjEdge 3 0 := by
              ext x; simp only [mem_map, mem_crownLeafEdge_iff, Equiv.coe_toEmbedding]
              constructor
              · rintro ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
                · simp [φ, g]
                · fin_cases j <;> simp [φ, g]
              · intro hx
                rcases mem_auxDisjEdge_iff.mp hx with ⟨j, rfl⟩
                fin_cases j
                · exact ⟨Sum.inl 1, Or.inl rfl, rfl⟩
                · exact ⟨Sum.inr (1, 0), Or.inr ⟨0, rfl⟩, rfl⟩
                · exact ⟨Sum.inr (1, 1), Or.inr ⟨1, rfl⟩, rfl⟩
            rw [himg]
            change auxDisjEdge 3 0 ∈ insert (auxTransEdge 3 (by omega)) _
            exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ 0)))
          · obtain rfl : i = 2 := Fin.ext (by omega)
            have himg : (crownLeafEdge 3 3 (by omega) 2).map φ.symm.toEmbedding =
                auxDisjEdge 3 1 := by
              ext x; simp only [mem_map, mem_crownLeafEdge_iff, Equiv.coe_toEmbedding]
              constructor
              · rintro ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
                · simp [φ, g]
                · fin_cases j <;> simp [φ, g]
              · intro hx
                rcases mem_auxDisjEdge_iff.mp hx with ⟨j, rfl⟩
                fin_cases j
                · exact ⟨Sum.inl 2, Or.inl rfl, rfl⟩
                · exact ⟨Sum.inr (2, 0), Or.inr ⟨0, rfl⟩, rfl⟩
                · exact ⟨Sum.inr (2, 1), Or.inr ⟨1, rfl⟩, rfl⟩
            rw [himg]
            change auxDisjEdge 3 1 ∈ insert (auxTransEdge 3 (by omega)) _
            exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ 1)))
    have hback := hmap _ heC
    rwa [Finset.map_map,
      show φ.toEmbedding.trans φ.symm.toEmbedding = Function.Embedding.refl _ from
        Function.Embedding.ext fun x ↦ φ.symm_apply_apply x, Finset.map_refl] at hback

/-- For `2 ≤ r`, the `1`-crown `C_{1,1}^r` is isomorphic to the `2`-edge loose path `P_2^r`
(`loosePath r 2`). -/
theorem crownHypergraph_one_iso_loosePath_two {r : ℕ} (hr : 2 ≤ r) :
    (crownHypergraph r 1 hr (by omega)).IsIso (loosePath r 2) := by
  let f : CrownVertex r 1 → Fin (1 + (r - 1) * 2) := fun x ↦ match x with
    | Sum.inl m => if m.1 = 0 then ⟨r - 1, by omega⟩ else ⟨m.1 - 1, by omega⟩
    | Sum.inr (_, j) => ⟨r + j.1, by omega⟩
  let g : Fin (1 + (r - 1) * 2) → CrownVertex r 1 := fun y ↦
    if hy0 : y.1 = r - 1 then Sum.inl ⟨0, by omega⟩
    else if hy : y.1 < r - 1 then Sum.inl ⟨y.1 + 1, by omega⟩
    else Sum.inr (0, ⟨y.1 - r, by omega⟩)
  have hf_inl0 : ∀ {m : Fin r}, m.1 = 0 → (f (Sum.inl m)).1 = r - 1 := fun hm ↦ by
    simp [f, hm]
  have hf_inl_ne : ∀ {m : Fin r}, m.1 ≠ 0 → (f (Sum.inl m)).1 = m.1 - 1 := fun hm ↦ by
    simp [f, hm]
  have hf_inr (j : Fin (r - 1)) : (f (Sum.inr (0, j))).1 = r + j.1 := rfl
  have hg_eq (y : Fin (1 + (r - 1) * 2)) (hy : y.1 = r - 1) :
      g y = Sum.inl ⟨0, by omega⟩ := by
    dsimp only [g]; simp only [hy, ↓reduceDIte]
  have hg_lt (y : Fin (1 + (r - 1) * 2)) (hy : y.1 < r - 1) :
      g y = Sum.inl ⟨y.1 + 1, by omega⟩ := by
    have h0 : y.1 ≠ r - 1 := by omega
    dsimp only [g]; simp only [h0, hy, ↓reduceDIte]
  have hg_ge (y : Fin (1 + (r - 1) * 2)) (hy : r ≤ y.1) :
      g y = Sum.inr (0, ⟨y.1 - r, by omega⟩) := by
    have h0 : y.1 ≠ r - 1 := by omega
    have h1 : ¬ y.1 < r - 1 := by omega
    dsimp only [g]; simp only [h0, h1, ↓reduceDIte]
  let φ : CrownVertex r 1 ≃ Fin (1 + (r - 1) * 2) :=
    { toFun := f, invFun := g
      left_inv := fun x ↦ by
        rcases x with m | ⟨i, j⟩
        · by_cases hm0 : m.1 = 0
          · rw [hg_eq _ (hf_inl0 hm0)]
            exact congrArg Sum.inl (Fin.ext (by simp [hm0]))
          · have hlt : (f (Sum.inl m)).1 < r - 1 := by rw [hf_inl_ne hm0]; omega
            rw [hg_lt _ hlt]
            exact congrArg Sum.inl (Fin.ext (by dsimp only; rw [hf_inl_ne hm0]; omega))
        · obtain rfl : i = 0 := Fin.ext (by omega)
          have hge : r ≤ (f (Sum.inr (0, j))).1 := by rw [hf_inr]; omega
          rw [hg_ge _ hge]
          refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
          dsimp only; rw [hf_inr]; omega
      right_inv := fun y ↦ by
        by_cases hy0 : y.1 = r - 1
        · rw [hg_eq y hy0]; apply Fin.ext; rw [hf_inl0 (by simp), hy0]
        · by_cases hy : y.1 < r - 1
          · rw [hg_lt y hy]; apply Fin.ext; rw [hf_inl_ne (by simp)]; dsimp only; omega
          · have hge : r ≤ y.1 := by omega
            rw [hg_ge y hge]; apply Fin.ext; rw [hf_inr]; dsimp only; omega }
  have hφ : ∀ x, φ x = f x := fun _ ↦ rfl
  refine isIso_iff.mpr ⟨⟨φ, fun e he ↦ ?_⟩⟩
  clear he
  have hbase : (crownBaseEdge r 1).map φ.toEmbedding = loosePathEdge r 2 0 := by
    ext y
    simp only [mem_map, mem_crownBaseEdge_iff, mem_loosePathEdge_iff, Equiv.coe_toEmbedding, hφ]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      by_cases hm0 : m.1 = 0
      · rw [hf_inl0 hm0]; exact ⟨by simp, by omega⟩
      · rw [hf_inl_ne hm0]; exact ⟨by simp, by omega⟩
    · rintro ⟨_, hy⟩
      dsimp at hy
      by_cases hy0 : y.1 = r - 1
      · refine ⟨Sum.inl ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, Fin.ext ?_⟩
        rw [hf_inl0 (by simp), hy0]
      · refine ⟨Sum.inl ⟨y.1 + 1, by omega⟩, ⟨⟨y.1 + 1, by omega⟩, rfl⟩, Fin.ext ?_⟩
        rw [hf_inl_ne (by simp)]; dsimp only; omega
  have hleaf : (crownLeafEdge r 1 (by omega) 0).map φ.toEmbedding = loosePathEdge r 2 1 := by
    ext y
    simp only [mem_map, mem_crownLeafEdge_iff, mem_loosePathEdge_iff, Equiv.coe_toEmbedding, hφ]
    constructor
    · rintro ⟨x, rfl | ⟨j, rfl⟩, rfl⟩
      · rw [hf_inl0 (by simp)]; exact ⟨by omega, by omega⟩
      · rw [hf_inr]; exact ⟨by omega, by omega⟩
    · rintro ⟨hy1, hy2⟩
      dsimp at hy1 hy2
      by_cases hy0 : y.1 = r - 1
      · refine ⟨Sum.inl ⟨0, by omega⟩, Or.inl rfl, Fin.ext ?_⟩
        rw [hf_inl0 (by simp), hy0]
      · refine ⟨Sum.inr (0, ⟨y.1 - r, by omega⟩), Or.inr ⟨_, rfl⟩, Fin.ext ?_⟩
        rw [hf_inr]; dsimp only; omega
  constructor
  · intro heC
    rcases (mem_edges_crownHypergraph_iff hr (by omega)).mp heC with rfl | ⟨i, rfl⟩
    · rw [hbase]; exact mem_edges_loosePath_iff.mpr ⟨0, rfl⟩
    · obtain rfl : i = 0 := Fin.ext (by omega)
      rw [hleaf]; exact mem_edges_loosePath_iff.mpr ⟨1, rfl⟩
  · intro heL
    rcases mem_edges_loosePath_iff.mp heL with ⟨j, hj⟩
    by_cases hj0 : j = 0
    · subst hj0
      have : e = crownBaseEdge r 1 := by
        apply Finset.map_injective φ.toEmbedding; rw [hbase, hj]
      rw [this]; exact (mem_edges_crownHypergraph_iff hr (by omega)).mpr (Or.inl rfl)
    · obtain rfl : j = 1 := Fin.ext (by omega)
      have : e = crownLeafEdge r 1 (by omega) 0 := by
        apply Finset.map_injective φ.toEmbedding; rw [hleaf, hj]
      rw [this]; exact (mem_edges_crownHypergraph_iff hr (by omega)).mpr (Or.inr ⟨0, rfl⟩)

/-- For `2 ≤ r`, the `2`-crown `C_{1,2}^r` is isomorphic to the `3`-edge loose path `P_3^r`
(`loosePath r 3`). -/
theorem crownHypergraph_two_iso_loosePath_three {r : ℕ} (hr : 2 ≤ r) :
    (crownHypergraph r 2 hr (by omega)).IsIso (loosePath r 3) := by
  let f : CrownVertex r 2 → Fin (1 + (r - 1) * 3) := fun x ↦ match x with
    | Sum.inl m =>
        if m.1 = 0 then ⟨r - 1, by omega⟩
        else if m.1 = 1 then ⟨2 * (r - 1), by omega⟩
        else ⟨r - 2 + m.1, by omega⟩
    | Sum.inr (i, j) =>
        if i.1 = 0 then ⟨j.1, by omega⟩
        else ⟨2 * (r - 1) + 1 + j.1, by omega⟩
  let g : Fin (1 + (r - 1) * 3) → CrownVertex r 2 := fun y ↦
    if hy0 : y.1 < r - 1 then Sum.inr (0, ⟨y.1, hy0⟩)
    else if hy1 : y.1 = r - 1 then Sum.inl ⟨0, by omega⟩
    else if hy2 : y.1 < 2 * (r - 1) then Sum.inl ⟨y.1 - (r - 2), by omega⟩
    else if hy3 : y.1 = 2 * (r - 1) then Sum.inl ⟨1, by omega⟩
    else Sum.inr (1, ⟨y.1 - (2 * (r - 1) + 1), by omega⟩)
  have hf_inl0 : ∀ {m : Fin r}, m.1 = 0 → (f (Sum.inl m)).1 = r - 1 := fun hm ↦ by
    simp [f, hm]
  have hf_inl1 : ∀ {m : Fin r}, m.1 = 1 → (f (Sum.inl m)).1 = 2 * (r - 1) := fun hm ↦ by
    simp [f, hm]
  have hf_inl_ge : ∀ {m : Fin r}, m.1 ≠ 0 → m.1 ≠ 1 → (f (Sum.inl m)).1 = r - 2 + m.1 :=
    fun h0 h1 ↦ by simp [f, h0, h1]
  have hf_inr0 : ∀ {i : Fin 2} {j : Fin (r - 1)},
      i.1 = 0 → (f (Sum.inr (i, j))).1 = j.1 := by
    intro i j hi; dsimp only [f]; split_ifs; rfl
  have hf_inr1 : ∀ {i : Fin 2} {j : Fin (r - 1)},
      i.1 ≠ 0 → (f (Sum.inr (i, j))).1 = 2 * (r - 1) + 1 + j.1 := by
    intro i j hi; dsimp only [f]; split_ifs with h
    · exact absurd h hi
    · rfl
  have hg_lo (y : Fin (1 + (r - 1) * 3)) (hy : y.1 < r - 1) :
      g y = Sum.inr (0, ⟨y.1, hy⟩) := by
    dsimp only [g]; simp only [hy, ↓reduceDIte]
  have hg_eq1 (y : Fin (1 + (r - 1) * 3)) (hy : y.1 = r - 1) :
      g y = Sum.inl ⟨0, by omega⟩ := by
    dsimp only [g]; rw [dite_eq_right (by omega), dite_eq_left hy]
  have hg_mid (y : Fin (1 + (r - 1) * 3)) (h1 : r - 1 < y.1) (h2 : y.1 < 2 * (r - 1)) :
      g y = Sum.inl ⟨y.1 - (r - 2), by omega⟩ := by
    have h0 : ¬ y.1 < r - 1 := by omega
    have h1' : y.1 ≠ r - 1 := by omega
    dsimp only [g]; simp only [h0, h1', h2, ↓reduceDIte]
  have hg_eq2 (y : Fin (1 + (r - 1) * 3)) (hy : y.1 = 2 * (r - 1)) :
      g y = Sum.inl ⟨1, by omega⟩ := by
    dsimp only [g]
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left hy]
  have hg_hi (y : Fin (1 + (r - 1) * 3)) (hy : 2 * (r - 1) < y.1) :
      g y = Sum.inr (1, ⟨y.1 - (2 * (r - 1) + 1), by omega⟩) := by
    have h0 : ¬ y.1 < r - 1 := by omega
    have h1 : y.1 ≠ r - 1 := by omega
    have h2 : ¬ y.1 < 2 * (r - 1) := by omega
    have h3 : y.1 ≠ 2 * (r - 1) := by omega
    dsimp only [g]; simp only [h0, h1, h2, h3, ↓reduceDIte]
  let φ : CrownVertex r 2 ≃ Fin (1 + (r - 1) * 3) :=
    { toFun := f, invFun := g
      left_inv := fun x ↦ by
        rcases x with m | ⟨i, j⟩
        · by_cases hm0 : m.1 = 0
          · rw [hg_eq1 _ (hf_inl0 hm0)]; exact congrArg Sum.inl (Fin.ext (by simp [hm0]))
          · by_cases hm1 : m.1 = 1
            · rw [hg_eq2 _ (hf_inl1 hm1)]; exact congrArg Sum.inl (Fin.ext (by simp [hm1]))
            · have h1 : r - 1 < (f (Sum.inl m)).1 := by rw [hf_inl_ge hm0 hm1]; omega
              have h2 : (f (Sum.inl m)).1 < 2 * (r - 1) := by rw [hf_inl_ge hm0 hm1]; omega
              rw [hg_mid _ h1 h2]
              exact congrArg Sum.inl (Fin.ext (by dsimp only; rw [hf_inl_ge hm0 hm1]; omega))
        · by_cases hi0 : i.1 = 0
          · have hlt : (f (Sum.inr (i, j))).1 < r - 1 := by rw [hf_inr0 hi0]; exact j.2
            rw [hg_lo _ hlt]
            refine congrArg Sum.inr (Prod.ext (Fin.ext (by simp [hi0])) (Fin.ext ?_))
            dsimp only; rw [hf_inr0 hi0]
          · have hgt : 2 * (r - 1) < (f (Sum.inr (i, j))).1 := by rw [hf_inr1 hi0]; omega
            rw [hg_hi _ hgt]
            refine congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext ?_))
            dsimp only; rw [hf_inr1 hi0]; omega
      right_inv := fun y ↦ by
        by_cases hy0 : y.1 < r - 1
        · rw [hg_lo y hy0]; apply Fin.ext; rw [hf_inr0 (by simp)]
        · by_cases hy1 : y.1 = r - 1
          · rw [hg_eq1 y hy1]; apply Fin.ext; rw [hf_inl0 (by simp), hy1]
          · by_cases hy2 : y.1 < 2 * (r - 1)
            · have h1 : r - 1 < y.1 := by omega
              rw [hg_mid y h1 hy2]; apply Fin.ext
              rw [hf_inl_ge (by dsimp only; omega) (by dsimp only; omega)]
              dsimp only; omega
            · by_cases hy3 : y.1 = 2 * (r - 1)
              · rw [hg_eq2 y hy3]; apply Fin.ext; rw [hf_inl1 (by simp), hy3]
              · have hgt : 2 * (r - 1) < y.1 := by omega
                rw [hg_hi y hgt]; apply Fin.ext; rw [hf_inr1 (by simp)]; dsimp only; omega }
  have hφ : ∀ x, φ x = f x := fun _ ↦ rfl
  refine isIso_iff.mpr ⟨⟨φ, fun e he ↦ ?_⟩⟩
  clear he
  have hbase : (crownBaseEdge r 2).map φ.toEmbedding = loosePathEdge r 3 1 := by
    ext y
    simp only [mem_map, mem_crownBaseEdge_iff, mem_loosePathEdge_iff, Equiv.coe_toEmbedding, hφ]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      by_cases hm0 : m.1 = 0
      · rw [hf_inl0 hm0]; exact ⟨by omega, by omega⟩
      · by_cases hm1 : m.1 = 1
        · rw [hf_inl1 hm1]; exact ⟨by omega, by omega⟩
        · rw [hf_inl_ge hm0 hm1]; exact ⟨by omega, by omega⟩
    · rintro ⟨hy1, hy2⟩
      dsimp at hy1 hy2
      by_cases hy_lo : y.1 = r - 1
      · refine ⟨Sum.inl ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, Fin.ext ?_⟩
        rw [hf_inl0 (by simp), hy_lo]
      · by_cases hy_hi : y.1 = 2 * (r - 1)
        · refine ⟨Sum.inl ⟨1, by omega⟩, ⟨⟨1, by omega⟩, rfl⟩, Fin.ext ?_⟩
          rw [hf_inl1 (by simp), hy_hi]
        · refine ⟨Sum.inl ⟨y.1 - (r - 2), by omega⟩, ⟨⟨y.1 - (r - 2), by omega⟩, rfl⟩,
            Fin.ext ?_⟩
          rw [hf_inl_ge (by dsimp only; omega) (by dsimp only; omega)]; dsimp only; omega
  have hleaf0 : (crownLeafEdge r 2 (by omega) 0).map φ.toEmbedding = loosePathEdge r 3 0 := by
    ext y
    simp only [mem_map, mem_crownLeafEdge_iff, mem_loosePathEdge_iff, Equiv.coe_toEmbedding, hφ]
    constructor
    · rintro ⟨x, rfl | ⟨j, rfl⟩, rfl⟩
      · rw [hf_inl0 (by simp)]; exact ⟨by omega, by omega⟩
      · rw [hf_inr0 (by simp)]; exact ⟨by omega, by omega⟩
    · rintro ⟨hy1, hy2⟩
      dsimp at hy1 hy2
      by_cases hy_eq : y.1 = r - 1
      · refine ⟨Sum.inl ⟨0, by omega⟩, Or.inl rfl, Fin.ext ?_⟩
        rw [hf_inl0 (by simp), hy_eq]
      · refine ⟨Sum.inr (0, ⟨y.1, by omega⟩), Or.inr ⟨_, rfl⟩, Fin.ext ?_⟩
        rw [hf_inr0 (by simp)]
  have hleaf1 : (crownLeafEdge r 2 (by omega) 1).map φ.toEmbedding = loosePathEdge r 3 2 := by
    ext y
    simp only [mem_map, mem_crownLeafEdge_iff, mem_loosePathEdge_iff, Equiv.coe_toEmbedding, hφ]
    constructor
    · rintro ⟨x, rfl | ⟨j, rfl⟩, rfl⟩
      · rw [hf_inl1 (by simp)]; exact ⟨by omega, by omega⟩
      · rw [hf_inr1 (by simp)]; exact ⟨by omega, by omega⟩
    · rintro ⟨hy1, hy2⟩
      dsimp at hy1 hy2
      by_cases hy_eq : y.1 = 2 * (r - 1)
      · refine ⟨Sum.inl ⟨1, by omega⟩, Or.inl rfl, Fin.ext ?_⟩
        rw [hf_inl1 (by simp), hy_eq]
      · refine ⟨Sum.inr (1, ⟨y.1 - (2 * (r - 1) + 1), by omega⟩), Or.inr ⟨_, rfl⟩, Fin.ext ?_⟩
        rw [hf_inr1 (by simp)]; dsimp only; omega
  constructor
  · intro heC
    rcases (mem_edges_crownHypergraph_iff hr (by omega)).mp heC with rfl | ⟨i, rfl⟩
    · rw [hbase]; exact mem_edges_loosePath_iff.mpr ⟨1, rfl⟩
    · by_cases hi0 : i = 0
      · subst hi0; rw [hleaf0]; exact mem_edges_loosePath_iff.mpr ⟨0, rfl⟩
      · obtain rfl : i = 1 := Fin.ext (by omega)
        rw [hleaf1]; exact mem_edges_loosePath_iff.mpr ⟨2, rfl⟩
  · intro heL
    rcases mem_edges_loosePath_iff.mp heL with ⟨j, hj⟩
    by_cases hj0 : j = 0
    · subst hj0
      have : e = crownLeafEdge r 2 (by omega) 0 := by
        apply Finset.map_injective φ.toEmbedding; rw [hleaf0, hj]
      rw [this]; exact (mem_edges_crownHypergraph_iff hr (by omega)).mpr (Or.inr ⟨0, rfl⟩)
    · by_cases hj1 : j = 1
      · subst hj1
        have : e = crownBaseEdge r 2 := by
          apply Finset.map_injective φ.toEmbedding; rw [hbase, hj]
        rw [this]; exact (mem_edges_crownHypergraph_iff hr (by omega)).mpr (Or.inl rfl)
      · obtain rfl : j = 2 := Fin.ext (by omega)
        have : e = crownLeafEdge r 2 (by omega) 1 := by
          apply Finset.map_injective φ.toEmbedding; rw [hleaf1, hj]
        rw [this]; exact (mem_edges_crownHypergraph_iff hr (by omega)).mpr (Or.inr ⟨1, rfl⟩)

end AuxStarCrownAndSmallK

end Papers.arxiv_2604_10467
