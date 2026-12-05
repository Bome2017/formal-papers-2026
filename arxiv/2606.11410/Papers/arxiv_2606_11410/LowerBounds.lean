module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Bruce Reed, Jozef Skokan, "On
   Balance, To What Degree is Burr's Conjecture True?", arXiv:2606.11410,
   https://arxiv.org/abs/2606.11410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_11410.Colourings
public import Papers.arxiv_2606_11410.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ramsey Lower Bounds for Unbalanced Trees

This module proves that the `(a, b; δ, Δ, γ)`-colourings constructed in
`Papers.arxiv-2606.11410.Colourings` avoid monochromatic copies of unbalanced leaf-attached stars,
deranged stars, and double-star-path trees under suitable degree and common-neighbour conditions,
and deduces both main Ramsey lower bounds of Shagnik Das, Bruce Reed, and Jozef Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- **Containment helper**: `derangedStar_isContained_doubleStarPathTree`.
- **Red-copy avoidance**:
  `no_red_leafAttachedStar`, `no_red_derangedStar`, `no_red_doubleStarPathTree`.
- **Blue-copy avoidance**:
  `no_blue_leafAttachedStar`, `no_blue_derangedStar`.
- **Main lower bounds**:
  `prop_main_lower_bound`,
  `prop_bounded_degree_lower_bound`.

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Lemma `\label{lem:no-red-copy}` (lines 185–193): `no_red_leafAttachedStar`,
    `no_red_derangedStar`, `no_red_doubleStarPathTree` (stated without
    requiring `0 ≤ δ` or `0 ≤ γ`, as those nonnegativity assumptions are unused in the proof).
  - Lemma `\label{lem:no-blue-copy}` (lines 197–207): `no_blue_leafAttachedStar`,
    `no_blue_derangedStar`.
  - Proposition `\label{prop:main-lower-bound}` (lines 110–113, 213–217):
    `prop_main_lower_bound` (with explicit threshold `2000 ≤ t₁`).
  - Proposition `\label{prop:bounded-degree-lower-bound}` (lines 117–119, 221–231):
    `prop_bounded_degree_lower_bound` (with explicit threshold `10 ^ 6 ≤ t₂`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 1. Containment and Ramsey Lower-Bound Helpers -/

section Helpers

/-- Every deranged star `derangedStar ℓ m k` embeds as a copy in `doubleStarPathTree ℓ m k s`. -/
theorem derangedStar_isContained_doubleStarPathTree (ℓ m k s : ℕ) :
    derangedStar ℓ m k ⊑ doubleStarPathTree ℓ m k s :=
  ⟨⟨⟨fun x ↦ some (.inl x), fun hxy ↦ (doubleStarPathTree_adj_inl_inl _ _).mpr hxy⟩,
    fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)⟩⟩

private lemma lt_edgeRamseyNumber₂_of_exists_graph {W : Type*} [Finite W]
    {T : SimpleGraph W} {N : ℕ}
    (hG : ∃ G : SimpleGraph (Fin N), ¬ (T ⊑ G) ∧ ¬ (T ⊑ Gᶜ)) :
    N + 1 ≤ edgeRamseyNumber₂ T T := by
  classical
  obtain ⟨G, hG0, hG1⟩ := hG
  by_contra! hlt
  have hle : edgeRamseyNumber₂ T T ≤ N := by omega
  have hR := (edgeRamseyNumber₂_le_iff (H₀ := T) (H₁ := T) (N := N)).mp hle
  let C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if G.Adj u v then 0 else 1) fun u v _ ↦ by rw [G.adj_comm]
  have hC0 : C.labelGraph 0 = G := by
    ext u v
    rw [TopEdgeLabeling.labelGraph_adj]
    change (∃ _ : u ≠ v, (if G.Adj u v then (0 : Fin 2) else 1) = 0) ↔ G.Adj u v
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨G.ne_of_adj h, ite_eq_left_iff.mpr fun hn ↦ absurd h hn⟩⟩
    by_contra hn
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hn] at h
    exact one_ne_zero h
  have hC1 : C.labelGraph 1 = Gᶜ := by
    rw [TopEdgeLabeling.labelGraph_one_eq_compl, hC0]
  rcases isEdgeRamsey₂_iff.mp hR C with h0 | h1
  · exact hG0 (hC0 ▸ h0)
  · exact hG1 (hC1 ▸ h1)

private lemma transfer_unbalancedTree_witness {W : Type*} [Fintype W] {T : SimpleGraph W}
    {t₁ t₂ N : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (hG : ∃ G : SimpleGraph (Fin N), ¬ (T ⊑ G) ∧ ¬ (T ⊑ Gᶜ)) :
    ∃ T' : SimpleGraph (Fin (t₁ + t₂)), IsUnbalancedTree T' t₁ t₂ ∧
      (∀ [DecidableRel T.Adj] [DecidableRel T'.Adj], T'.maxDegree ≤ T.maxDegree) ∧
      N + 1 ≤ edgeRamseyNumber₂ T' T' := by
  let e : W ≃ Fin (t₁ + t₂) := Fintype.equivFinOfCardEq hT.fintypeCard_eq
  let T' : SimpleGraph (Fin (t₁ + t₂)) := T.comap e.symm
  let iso : T ≃g T' := { toEquiv := e, map_rel_iff' := fun {x y} ↦ by simp [T'] }
  refine ⟨T', (iso_isUnbalancedTree_iff iso).mp hT,
    fun {hDec} {hDec'} ↦ iso.isContained'.maxDegree_mono, ?_⟩
  rw [← iso_edgeRamseyNumber₂_eq iso iso]
  exact lt_edgeRamseyNumber₂_of_exists_graph hG

end Helpers

/-! ### 2. Avoiding Monochromatic Copies in `(a, b; δ, Δ, γ)`-Colourings -/

section NoMonochromaticCopies

private lemma compl_adj_mem_other_of_isClique {V : Type*} {G : SimpleGraph V} {C₁ C₂ : Set V}
    (hcov : C₁ ∪ C₂ = Set.univ) (hc₁ : G.IsClique C₁) {u v : V}
    (huv : Gᶜ.Adj u v) (hu : u ∈ C₁) : v ∈ C₂ ∧ ¬ G.Adj u v := by
  have hn : ¬ G.Adj u v := ((G.compl_adj u v).mp huv).2
  refine ⟨(Set.eq_univ_iff_forall.mp hcov v).resolve_left fun hv₁ ↦
    hn (hc₁ hu hv₁ huv.ne), hn⟩

private lemma card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < m).card = m := by
  have heq : Finset.univ.filter (fun i : Fin n ↦ i.1 < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma compl_neighborSet_ncard_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {C₁ C₂ : Set V} {n : ℕ} {δ : ℝ} {v : V} (hcov : C₁ ∪ C₂ = Set.univ)
    (hc₁ : G.IsClique C₁) (hC₂ : C₂.ncard = n) (hv : v ∈ C₁)
    (hδ : δ ≤ ((G.neighborSet v ∩ C₂).ncard : ℝ)) :
    ((Gᶜ.neighborSet v).ncard : ℝ) ≤ (n : ℝ) - δ := by
  have hsub : Gᶜ.neighborSet v ⊆ C₂ \ (G.neighborSet v ∩ C₂) := by
    intro w hw
    obtain ⟨hwC₂, hnw⟩ :=
      compl_adj_mem_other_of_isClique hcov hc₁ ((mem_neighborSet _ _ _).mp hw) hv
    exact ⟨hwC₂, fun hmem ↦ hnw ((mem_neighborSet _ _ _).mp hmem.1)⟩
  have hcard : (Gᶜ.neighborSet v).ncard ≤ n - (G.neighborSet v ∩ C₂).ncard := by
    calc (Gᶜ.neighborSet v).ncard
        ≤ (C₂ \ (G.neighborSet v ∩ C₂)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = n - (G.neighborSet v ∩ C₂).ncard := by
          rw [Set.ncard_sdiff Set.inter_subset_right (Set.toFinite _), hC₂]
  have hle : (G.neighborSet v ∩ C₂).ncard ≤ n :=
    hC₂ ▸ Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
  have hreal : ((Gᶜ.neighborSet v).ncard : ℝ) ≤
      (n : ℝ) - ((G.neighborSet v ∩ C₂).ncard : ℝ) := by exact_mod_cast hcard
  linarith

private lemma union_compl_neighborSet_ncard_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {C₁ C₂ : Set V} {n : ℕ} {γ : ℝ} {u v : V} (hcov : C₁ ∪ C₂ = Set.univ)
    (hc₁ : G.IsClique C₁) (hC₂ : C₂.ncard = n) (hu : u ∈ C₁) (hv : v ∈ C₁)
    (hγ : γ ≤ ((G.neighborSet u ∩ G.neighborSet v ∩ C₂).ncard : ℝ)) :
    ((Gᶜ.neighborSet u ∪ Gᶜ.neighborSet v).ncard : ℝ) ≤ (n : ℝ) - γ := by
  have hsub : Gᶜ.neighborSet u ∪ Gᶜ.neighborSet v ⊆
      C₂ \ (G.neighborSet u ∩ G.neighborSet v ∩ C₂) := by
    intro w hw
    rcases hw with hwu | hwv
    · obtain ⟨hwC₂, hnw⟩ :=
        compl_adj_mem_other_of_isClique hcov hc₁ ((mem_neighborSet _ _ _).mp hwu) hu
      exact ⟨hwC₂, fun hmem ↦ hnw ((mem_neighborSet _ _ _).mp hmem.1.1)⟩
    · obtain ⟨hwC₂, hnw⟩ :=
        compl_adj_mem_other_of_isClique hcov hc₁ ((mem_neighborSet _ _ _).mp hwv) hv
      exact ⟨hwC₂, fun hmem ↦ hnw ((mem_neighborSet _ _ _).mp hmem.1.2)⟩
  have hcard : (Gᶜ.neighborSet u ∪ Gᶜ.neighborSet v).ncard ≤
      n - (G.neighborSet u ∩ G.neighborSet v ∩ C₂).ncard := by
    calc (Gᶜ.neighborSet u ∪ Gᶜ.neighborSet v).ncard
        ≤ (C₂ \ (G.neighborSet u ∩ G.neighborSet v ∩ C₂)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = n - (G.neighborSet u ∩ G.neighborSet v ∩ C₂).ncard := by
          rw [Set.ncard_sdiff Set.inter_subset_right (Set.toFinite _), hC₂]
  have hle : (G.neighborSet u ∩ G.neighborSet v ∩ C₂).ncard ≤ n :=
    hC₂ ▸ Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
  have hreal : ((Gᶜ.neighborSet u ∪ Gᶜ.neighborSet v).ncard : ℝ) ≤
      (n : ℝ) - ((G.neighborSet u ∩ G.neighborSet v ∩ C₂).ncard : ℝ) := by exact_mod_cast hcard
  linarith

/-- If `G` is an `(a, b; δ, Δ, γ)`-colouring on a finite vertex type and `a + b - δ < ℓ`, then
`Gᶜ` contains no copy of `leafAttachedStar ℓ c`. -/
theorem no_red_leafAttachedStar {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b ℓ : ℕ} {δ Δ γ : ℝ} {c : Fin ℓ → ℕ}
    (hG : IsAbcColouring G a b δ Δ γ) (hℓ : ((a + b : ℕ) : ℝ) - δ < (ℓ : ℝ)) :
    ¬ (leafAttachedStar ℓ c ⊑ Gᶜ) := by
  rintro ⟨f⟩
  rcases isAbcColouring_iff.mp hG with
    ⟨A₁, B₁, A₂, B₂, hAB₁, _, _, _, _, hAB₂, huniv, ha₁, ha₂, hb₁, hb₂,
      hc₁, hc₂, _, hdeg₁, hdeg₂, _, _⟩
  let C₁ : Set V := A₁ ∪ B₁
  let C₂ : Set V := A₂ ∪ B₂
  have hcov : C₁ ∪ C₂ = Set.univ := by simpa [C₁, C₂, Set.union_assoc] using huniv
  have hC₁ : C₁.ncard = a + b := by
    rw [Set.ncard_union_eq hAB₁ (Set.toFinite _) (Set.toFinite _), ha₁, hb₁]
  have hC₂ : C₂.ncard = a + b := by
    rw [Set.ncard_union_eq hAB₂ (Set.toFinite _) (Set.toFinite _), ha₂, hb₂]
  let g : Fin ℓ → V := fun i ↦ f (.inr (.inl i))
  have hginj : Function.Injective g := fun i j hij ↦
    Sum.inl.inj (Sum.inr.inj (f.injective hij))
  have hgsub : Set.range g ⊆ Gᶜ.neighborSet (f (.inl ())) := by
    rintro _ ⟨i, rfl⟩
    exact (mem_neighborSet _ _ _).mpr (f.toHom.map_adj (by simp))
  have hℓ_le : ℓ ≤ (Gᶜ.neighborSet (f (.inl ()))).ncard := by
    calc ℓ = Fintype.card (Fin ℓ) := (Fintype.card_fin ℓ).symm
      _ = (Set.range g).ncard := by
          rw [Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card]
      _ ≤ (Gᶜ.neighborSet (f (.inl ()))).ncard := Set.ncard_le_ncard hgsub (Set.toFinite _)
  have hbound : ((Gᶜ.neighborSet (f (.inl ()))).ncard : ℝ) ≤ ((a + b : ℕ) : ℝ) - δ := by
    rcases Set.eq_univ_iff_forall.mp hcov (f (.inl ())) with hv₁ | hv₂
    · exact compl_neighborSet_ncard_le hcov hc₁ hC₂ hv₁ (hdeg₁ _ hv₁).1
    · exact compl_neighborSet_ncard_le (Set.union_comm C₁ C₂ ▸ hcov) hc₂ hC₁ hv₂ (hdeg₂ _ hv₂).1
  have hℓ_real : (ℓ : ℝ) ≤ ((Gᶜ.neighborSet (f (.inl ()))).ncard : ℝ) := Nat.cast_le.mpr hℓ_le
  linarith

/-- If `G` is an `(a, b; δ, Δ, γ)`-colouring on a finite vertex type and `a + b - δ < ℓ`, then
`Gᶜ` contains no copy of `derangedStar ℓ m k`. -/
theorem no_red_derangedStar {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b ℓ m k : ℕ} {δ Δ γ : ℝ}
    (hG : IsAbcColouring G a b δ Δ γ) (hℓ : ((a + b : ℕ) : ℝ) - δ < (ℓ : ℝ)) :
    ¬ (derangedStar ℓ m k ⊑ Gᶜ) := by
  rw [derangedStar_def]
  exact no_red_leafAttachedStar hG hℓ

/-- If `G` is an `(a, b; δ, Δ, γ)`-colouring on a finite vertex type and `a + b - γ ≤ ℓ + s`,
then `Gᶜ` contains no copy of `doubleStarPathTree ℓ m k s`. -/
theorem no_red_doubleStarPathTree {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b ℓ m k s : ℕ} {δ Δ γ : ℝ}
    (hG : IsAbcColouring G a b δ Δ γ) (hℓs : ((a + b : ℕ) : ℝ) - γ ≤ (ℓ + s : ℝ)) :
    ¬ (doubleStarPathTree ℓ m k s ⊑ Gᶜ) := by
  classical
  have := Fintype.ofFinite V
  rintro ⟨f⟩
  rcases isAbcColouring_iff.mp hG with
    ⟨A₁, B₁, A₂, B₂, hAB₁, _, _, _, _, hAB₂, huniv, ha₁, ha₂, hb₁, hb₂,
      hc₁, hc₂, _, _, _, hcomm₁, hcomm₂⟩
  let C₁ : Set V := A₁ ∪ B₁
  let C₂ : Set V := A₂ ∪ B₂
  have hcov : C₁ ∪ C₂ = Set.univ := by simpa [C₁, C₂, Set.union_assoc] using huniv
  have hC₁ : C₁.ncard = a + b := by
    rw [Set.ncard_union_eq hAB₁ (Set.toFinite _) (Set.toFinite _), ha₁, hb₁]
  have hC₂ : C₂.ncard = a + b := by
    rw [Set.ncard_union_eq hAB₂ (Set.toFinite _) (Set.toFinite _), ha₂, hb₂]
  let r₁ := some (.inl (.inl ()) :
    (Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕ (Unit ⊕ Fin s))
  let r₂ := some (.inr (.inl ()) :
    (Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕ (Unit ⊕ Fin s))
  let z : Option
    ((Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (if i.1 < m then k else 0))) ⊕ (Unit ⊕ Fin s)) := none
  have hadj₁ : Gᶜ.Adj (f z) (f r₁) := f.toHom.map_adj (by simp [z, r₁])
  have hadj₂ : Gᶜ.Adj (f z) (f r₂) := f.toHom.map_adj (by simp [z, r₂])
  have hbound : ((Gᶜ.neighborSet (f r₁) ∪ Gᶜ.neighborSet (f r₂)).ncard : ℝ) ≤
      ((a + b : ℕ) : ℝ) - γ := by
    rcases Set.eq_univ_iff_forall.mp hcov (f z) with hz₁ | hz₂
    · have hr₁ := (compl_adj_mem_other_of_isClique hcov hc₁ hadj₁ hz₁).1
      have hr₂ := (compl_adj_mem_other_of_isClique hcov hc₁ hadj₂ hz₁).1
      exact union_compl_neighborSet_ncard_le (Set.union_comm C₁ C₂ ▸ hcov) hc₂ hC₁ hr₁ hr₂
        (hcomm₂ _ hr₁ _ hr₂)
    · have hr₁ := (compl_adj_mem_other_of_isClique (Set.union_comm C₁ C₂ ▸ hcov) hc₂ hadj₁ hz₂).1
      have hr₂ := (compl_adj_mem_other_of_isClique (Set.union_comm C₁ C₂ ▸ hcov) hc₂ hadj₂ hz₂).1
      exact union_compl_neighborSet_ncard_le hcov hc₁ hC₂ hr₁ hr₂ (hcomm₁ _ hr₁ _ hr₂)
  let N_roots := (doubleStarPathTree ℓ m k s).neighborFinset r₁ ∪
    (doubleStarPathTree ℓ m k s).neighborFinset r₂
  have hsub : N_roots.image f ⊆
      (Gᶜ.neighborSet (f r₁) ∪ Gᶜ.neighborSet (f r₂)).toFinset := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    rw [Set.mem_toFinset]
    rcases Finset.mem_union.mp hw with hw₁ | hw₂
    · exact Or.inl ((mem_neighborSet _ _ _).mpr (f.toHom.map_adj
        ((mem_neighborFinset _ _ _).mp hw₁)))
    · exact Or.inr ((mem_neighborSet _ _ _).mpr (f.toHom.map_adj
        ((mem_neighborFinset _ _ _).mp hw₂)))
  have hcard_le : N_roots.card ≤ (Gᶜ.neighborSet (f r₁) ∪ Gᶜ.neighborSet (f r₂)).ncard := by
    calc N_roots.card
        = (N_roots.image f).card := (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ (Gᶜ.neighborSet (f r₁) ∪ Gᶜ.neighborSet (f r₂)).toFinset.card :=
          Finset.card_le_card hsub
      _ = (Gᶜ.neighborSet (f r₁) ∪ Gᶜ.neighborSet (f r₂)).ncard :=
          (Set.ncard_eq_toFinset_card' _).symm
  have hN_card : N_roots.card = ℓ + s + 1 :=
    card_union_neighborFinset_doubleStarPathTree_roots ℓ m k s
  have hN_real : (ℓ + s + 1 : ℝ) ≤
      ((Gᶜ.neighborSet (f r₁) ∪ Gᶜ.neighborSet (f r₂)).ncard : ℝ) := by
    exact_mod_cast hN_card ▸ hcard_le
  linarith

private lemma no_blue_leaf_branch1 {V : Type*} [Finite V] {G : SimpleGraph V}
    {C₁ C₂ : Set V} {ℓ : ℕ} {Δ : ℝ} {c : Fin ℓ → ℕ}
    (hcov : C₁ ∪ C₂ = Set.univ)
    (hdeg : ∀ u ∈ C₁, ((G.neighborSet u ∩ C₂).ncard : ℝ) ≤ Δ)
    (hΔ : 0 ≤ Δ) (f : (leafAttachedStar ℓ c).Copy G)
    {S_mid : Finset (Fin ℓ)} (hS_mid : ∀ i, i ∈ S_mid ↔ f (.inr (.inl i)) ∈ C₂)
    {S_leaf₂ : Finset (Σ i : Fin ℓ, Fin (c i))}
    (hS_leaf₂ : ∀ p, p ∈ S_leaf₂ ↔ p.1 ∉ S_mid ∧ f (.inr (.inr p)) ∈ C₂) :
    (S_leaf₂.card : ℝ) ≤
      ((Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card : ℝ) * Δ := by
  classical
  have := Fintype.ofFinite V
  let N₀ : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ 0 < c i
  have hsub : S_leaf₂ ⊆
      (N₀ \ S_mid).sigma (fun i ↦ Finset.univ.filter fun j : Fin (c i) ↦
        f (.inr (.inr ⟨i, j⟩)) ∈ C₂) := by
    intro ⟨i, j⟩ hp
    obtain ⟨hi_nmid, hpC₂⟩ := (hS_leaf₂ ⟨i, j⟩).mp hp
    refine Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.pos j⟩, hi_nmid⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpC₂⟩⟩
  have hcard_le : S_leaf₂.card ≤ ∑ i ∈ N₀ \ S_mid,
      (Finset.univ.filter fun j : Fin (c i) ↦ f (.inr (.inr ⟨i, j⟩)) ∈ C₂).card := by
    simpa [Finset.card_sigma] using Finset.card_le_card hsub
  have hsum_le : (S_leaf₂.card : ℝ) ≤ ∑ _i ∈ N₀ \ S_mid, Δ := by
    refine (Nat.cast_le.mpr hcard_le).trans ?_
    push_cast
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_nmid : i ∉ S_mid := (Finset.mem_sdiff.mp hi).2
    have hfiC₁ : f (.inr (.inl i)) ∈ C₁ :=
      (Set.eq_univ_iff_forall.mp hcov _).resolve_right fun hC₂' ↦
        hi_nmid ((hS_mid i).mpr hC₂')
    let g : Fin (c i) → V := fun j ↦ f (.inr (.inr ⟨i, j⟩))
    have hginj : Function.Injective g := fun j₁ j₂ hj ↦
      eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj (Sum.inr.inj (f.injective hj)))).2
    let F := Finset.univ.filter fun j : Fin (c i) ↦ f (.inr (.inr ⟨i, j⟩)) ∈ C₂
    have hsubF : F.image g ⊆ (G.neighborSet (f (.inr (.inl i))) ∩ C₂).toFinset := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rw [Set.mem_toFinset]
      exact ⟨(mem_neighborSet _ _ _).mpr (f.toHom.map_adj (by simp)), (Finset.mem_filter.mp hj).2⟩
    have hF_le : F.card ≤ (G.neighborSet (f (.inr (.inl i))) ∩ C₂).ncard := by
      calc F.card = (F.image g).card := (Finset.card_image_of_injective _ hginj).symm
        _ ≤ (G.neighborSet (f (.inr (.inl i))) ∩ C₂).toFinset.card := Finset.card_le_card hsubF
        _ = (G.neighborSet (f (.inr (.inl i))) ∩ C₂).ncard := (Set.ncard_eq_toFinset_card' _).symm
    exact (Nat.cast_le.mpr hF_le).trans (hdeg _ hfiC₁)
  refine hsum_le.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) hΔ

private lemma no_blue_leaf_branch2 {V : Type*} [Finite V] {G : SimpleGraph V}
    {A₁ B₁ A₂ B₂ : Set V} {a ℓ k : ℕ} {c : Fin ℓ → ℕ}
    (hdisj_AB : Disjoint A₁ B₁) (hcov : (A₁ ∪ B₁) ∪ (A₂ ∪ B₂) = Set.univ)
    (hA₁ : A₁.ncard = a) (hA₂ : A₂.ncard = a)
    (hcross : ∀ u ∈ A₁ ∪ B₁, ∀ w ∈ A₂ ∪ B₂, G.Adj u w → u ∈ A₁ ∨ w ∈ A₂)
    (hc : ∀ i, c i ≤ k) (f : (leafAttachedStar ℓ c).Copy G)
    {S_mid : Finset (Fin ℓ)} (hS_mid : ∀ i, i ∈ S_mid ↔ f (.inr (.inl i)) ∈ A₂ ∪ B₂)
    {S_leaf₂ : Finset (Σ i : Fin ℓ, Fin (c i))}
    (hS_leaf₂ : ∀ p, p ∈ S_leaf₂ ↔ p.1 ∉ S_mid ∧ f (.inr (.inr p)) ∈ A₂ ∪ B₂) :
    (S_leaf₂.card : ℝ) ≤ (a : ℝ) * (k : ℝ) + (a : ℝ) := by
  classical
  have := Fintype.ofFinite V
  let M_A : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ f (.inr (.inl i)) ∈ A₁
  let S_leaf₂A := S_leaf₂.filter fun p ↦ f (.inr (.inl p.1)) ∈ A₁
  let S_leaf₂B := S_leaf₂.filter fun p ↦ f (.inr (.inl p.1)) ∈ B₁
  have hS₂_sub : S_leaf₂ ⊆ S_leaf₂A ∪ S_leaf₂B := by
    intro p hp
    have hp_nmid : p.1 ∉ S_mid := ((hS_leaf₂ p).mp hp).1
    have hC₁p : f (.inr (.inl p.1)) ∈ A₁ ∪ B₁ :=
      (Set.eq_univ_iff_forall.mp hcov _).resolve_right fun hC₂' ↦
        hp_nmid ((hS_mid p.1).mpr hC₂')
    rcases hC₁p with hA | hB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hB⟩)
  have hM_A_le : M_A.card ≤ a := by
    let g : Fin ℓ → V := fun i ↦ f (.inr (.inl i))
    have hginj : Function.Injective g := fun i j hij ↦
      Sum.inl.inj (Sum.inr.inj (f.injective hij))
    have hsub : M_A.image g ⊆ A₁.toFinset := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Set.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
    calc M_A.card = (M_A.image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ A₁.toFinset.card := Finset.card_le_card hsub
      _ = A₁.ncard := (Set.ncard_eq_toFinset_card' A₁).symm
      _ = a := hA₁
  have hA_card : S_leaf₂A.card ≤ a * k := by
    have hsub : S_leaf₂A ⊆ M_A.sigma (fun i ↦ (Finset.univ : Finset (Fin (c i)))) := by
      intro p hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _⟩
    calc S_leaf₂A.card ≤ (M_A.sigma (fun i ↦ (Finset.univ : Finset (Fin (c i))))).card :=
          Finset.card_le_card hsub
      _ = ∑ i ∈ M_A, c i := by simp
      _ ≤ ∑ _i ∈ M_A, k := Finset.sum_le_sum fun i _ ↦ hc i
      _ = M_A.card * k := by simp
      _ ≤ a * k := Nat.mul_le_mul_right k hM_A_le
  have hB_card : S_leaf₂B.card ≤ a := by
    let g : (Σ i : Fin ℓ, Fin (c i)) → V := fun p ↦ f (.inr (.inr p))
    have hginj : Function.Injective g := fun p q hpq ↦
      Sum.inr.inj (Sum.inr.inj (f.injective hpq))
    have hsub : S_leaf₂B.image g ⊆ A₂.toFinset := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hp₂, hB₁⟩ := Finset.mem_filter.mp hp
      have hC₂p : f (.inr (.inr p)) ∈ A₂ ∪ B₂ := ((hS_leaf₂ p).mp hp₂).2
      have hadj : G.Adj (f (.inr (.inl p.1))) (f (.inr (.inr p))) := f.toHom.map_adj (by simp)
      rw [Set.mem_toFinset]
      rcases hcross _ (Or.inr hB₁) _ hC₂p hadj with hA₁' | hA₂'
      · exact False.elim (Set.disjoint_left.mp hdisj_AB hA₁' hB₁)
      · exact hA₂'
    calc S_leaf₂B.card = (S_leaf₂B.image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ A₂.toFinset.card := Finset.card_le_card hsub
      _ = A₂.ncard := (Set.ncard_eq_toFinset_card' A₂).symm
      _ = a := hA₂
  have hcard : S_leaf₂.card ≤ a * k + a :=
    (Finset.card_le_card hS₂_sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hA_card hB_card))
  exact_mod_cast hcard

private lemma no_blue_leafAttachedStar_aux {V : Type*} [Finite V] {G : SimpleGraph V}
    {A₁ B₁ A₂ B₂ : Set V} {a b ℓ k : ℕ} {Δ : ℝ} {c : Fin ℓ → ℕ}
    (hdisj_AB : Disjoint A₁ B₁) (hdisj_C : Disjoint (A₁ ∪ B₁) (A₂ ∪ B₂))
    (hcov : (A₁ ∪ B₁) ∪ (A₂ ∪ B₂) = Set.univ)
    (hC₁ : (A₁ ∪ B₁).ncard = a + b) (hA₁ : A₁.ncard = a) (hA₂ : A₂.ncard = a)
    (hcross : ∀ u ∈ A₁ ∪ B₁, ∀ w ∈ A₂ ∪ B₂, G.Adj u w → u ∈ A₁ ∨ w ∈ A₂)
    (hdeg : ∀ u ∈ A₁ ∪ B₁, ((G.neighborSet u ∩ (A₂ ∪ B₂)).ncard : ℝ) ≤ Δ)
    (hΔ : 0 ≤ Δ) (hc : ∀ i, c i ≤ k)
    (f : (leafAttachedStar ℓ c).Copy G) (hf_root : f (.inl ()) ∈ A₁ ∪ B₁)
    (hineq : (a + b : ℝ) +
        (((Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card + k + 1 : ℕ) : ℝ) * Δ ≤
        (ℓ + ∑ i, c i : ℝ) ∨
      (a + b : ℝ) + ((k + 1 : ℕ) : ℝ) * ((a : ℝ) + Δ) ≤ (ℓ + ∑ i, c i : ℝ)) :
    False := by
  classical
  have := Fintype.ofFinite V
  let C₁ := A₁ ∪ B₁
  let C₂ := A₂ ∪ B₂
  let W := Unit ⊕ Fin ℓ ⊕ (Σ i : Fin ℓ, Fin (c i))
  let W₁ : Finset W := Finset.univ.filter fun w ↦ f w ∈ C₁
  let W₂ : Finset W := Finset.univ.filter fun w ↦ f w ∈ C₂
  have hpart : W₁.card + W₂.card = 1 + ℓ + ∑ i : Fin ℓ, c i := by
    have hdisjW : Disjoint W₁ W₂ := Finset.disjoint_filter.mpr fun w _ h1 h2 ↦
      Set.disjoint_left.mp hdisj_C h1 h2
    have hunionW : W₁ ∪ W₂ = Finset.univ := by
      ext w; simp only [W₁, W₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Set.eq_univ_iff_forall.mp hcov (f w)
    rw [← Finset.card_union_of_disjoint hdisjW, hunionW, Finset.card_univ, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]; omega
  have hW₁_le : W₁.card ≤ a + b := by
    have hsub : W₁.image f ⊆ C₁.toFinset := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact Set.mem_toFinset.mpr (Finset.mem_filter.mp hw).2
    calc W₁.card = (W₁.image f).card := (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ C₁.toFinset.card := Finset.card_le_card hsub
      _ = C₁.ncard := (Set.ncard_eq_toFinset_card' C₁).symm
      _ = a + b := hC₁
  let S_mid : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ f (.inr (.inl i)) ∈ C₂
  let S_leaf₁ : Finset (Σ i : Fin ℓ, Fin (c i)) :=
    Finset.univ.filter fun p ↦ p.1 ∈ S_mid ∧ f (.inr (.inr p)) ∈ C₂
  let S_leaf₂ : Finset (Σ i : Fin ℓ, Fin (c i)) :=
    Finset.univ.filter fun p ↦ p.1 ∉ S_mid ∧ f (.inr (.inr p)) ∈ C₂
  have hW₂_le : W₂.card ≤ S_mid.card + S_leaf₁.card + S_leaf₂.card := by
    let g_mid : Fin ℓ → W := fun i ↦ .inr (.inl i)
    let g_leaf : (Σ i : Fin ℓ, Fin (c i)) → W := fun p ↦ .inr (.inr p)
    have hsub : W₂ ⊆ S_mid.image g_mid ∪ (S_leaf₁.image g_leaf ∪ S_leaf₂.image g_leaf) := by
      intro w hw
      have hwC₂ : f w ∈ C₂ := (Finset.mem_filter.mp hw).2
      rcases w with ⟨⟩ | (i | p)
      · exact False.elim (Set.disjoint_left.mp hdisj_C hf_root hwC₂)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC₂⟩, rfl⟩)
      · by_cases hi : p.1 ∈ S_mid
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hwC₂⟩, rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hwC₂⟩, rfl⟩))
    calc W₂.card ≤ (S_mid.image g_mid ∪ (S_leaf₁.image g_leaf ∪ S_leaf₂.image g_leaf)).card :=
          Finset.card_le_card hsub
      _ ≤ (S_mid.image g_mid).card + (S_leaf₁.image g_leaf ∪ S_leaf₂.image g_leaf).card :=
          Finset.card_union_le _ _
      _ ≤ (S_mid.image g_mid).card + ((S_leaf₁.image g_leaf).card + (S_leaf₂.image g_leaf).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ S_mid.card + (S_leaf₁.card + S_leaf₂.card) :=
          Nat.add_le_add Finset.card_image_le
            (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      _ = S_mid.card + S_leaf₁.card + S_leaf₂.card := by omega
  have hS_mid_le : (S_mid.card : ℝ) ≤ Δ := by
    let g : Fin ℓ → V := fun i ↦ f (.inr (.inl i))
    have hginj : Function.Injective g := fun i j hij ↦
      Sum.inl.inj (Sum.inr.inj (f.injective hij))
    have hsub : S_mid.image g ⊆ (G.neighborSet (f (.inl ())) ∩ C₂).toFinset := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      rw [Set.mem_toFinset]
      exact ⟨(mem_neighborSet _ _ _).mpr (f.toHom.map_adj (by simp)), (Finset.mem_filter.mp hi).2⟩
    have hcard : S_mid.card ≤ (G.neighborSet (f (.inl ())) ∩ C₂).ncard := by
      calc S_mid.card = (S_mid.image g).card := (Finset.card_image_of_injective _ hginj).symm
        _ ≤ (G.neighborSet (f (.inl ())) ∩ C₂).toFinset.card := Finset.card_le_card hsub
        _ = (G.neighborSet (f (.inl ())) ∩ C₂).ncard := (Set.ncard_eq_toFinset_card' _).symm
    exact (Nat.cast_le.mpr hcard).trans (hdeg _ hf_root)
  have hS_leaf₁_le : S_leaf₁.card ≤ S_mid.card * k := by
    have hsub : S_leaf₁ ⊆ S_mid.sigma (fun i ↦ (Finset.univ : Finset (Fin (c i)))) := fun p hp ↦
      Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp hp).2.1, Finset.mem_univ _⟩
    calc S_leaf₁.card ≤ (S_mid.sigma (fun i ↦ (Finset.univ : Finset (Fin (c i))))).card :=
          Finset.card_le_card hsub
      _ = ∑ i ∈ S_mid, c i := by simp
      _ ≤ ∑ _i ∈ S_mid, k := Finset.sum_le_sum fun i _ ↦ hc i
      _ = S_mid.card * k := by simp
  have hW₂_real : (W₂.card : ℝ) ≤
      (S_mid.card : ℝ) + (S_mid.card : ℝ) * (k : ℝ) + (S_leaf₂.card : ℝ) := by
    have h1 : (W₂.card : ℝ) ≤ (S_mid.card : ℝ) + (S_leaf₁.card : ℝ) + (S_leaf₂.card : ℝ) := by
      exact_mod_cast hW₂_le
    have h2 : (S_leaf₁.card : ℝ) ≤ (S_mid.card : ℝ) * (k : ℝ) := by exact_mod_cast hS_leaf₁_le
    linarith
  have hW₁_real : (W₁.card : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hW₁_le
  have htot : (1 : ℝ) + (ℓ : ℝ) + ((∑ i : Fin ℓ, c i : ℕ) : ℝ) = (W₁.card : ℝ) + (W₂.card : ℝ) := by
    exact_mod_cast hpart.symm
  have hS_mid_iff : ∀ i, i ∈ S_mid ↔ f (.inr (.inl i)) ∈ C₂ := fun i ↦ by simp [S_mid]
  have hS_leaf₂_iff : ∀ p, p ∈ S_leaf₂ ↔ p.1 ∉ S_mid ∧ f (.inr (.inr p)) ∈ C₂ := fun p ↦ by
    simp [S_leaf₂]
  have hmul_k : (S_mid.card : ℝ) * (k : ℝ) ≤ Δ * (k : ℝ) :=
    mul_le_mul_of_nonneg_right hS_mid_le (Nat.cast_nonneg k)
  rcases hineq with h_first | h_second
  · have hS_leaf₂_real :=
      no_blue_leaf_branch1 hcov hdeg hΔ f hS_mid_iff hS_leaf₂_iff
    have hcast : (((Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card + k + 1 : ℕ) : ℝ) * Δ =
        Δ + Δ * (k : ℝ) + ((Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card : ℝ) * Δ := by
      push_cast; ring
    have hsum_cast : (ℓ + ∑ i, c i : ℝ) = (ℓ : ℝ) + ((∑ i : Fin ℓ, c i : ℕ) : ℝ) := by
      push_cast; rfl
    linarith
  · have hS_leaf₂_real :=
      no_blue_leaf_branch2 hdisj_AB hcov hA₁ hA₂ hcross hc f hS_mid_iff hS_leaf₂_iff
    have hcast : ((k + 1 : ℕ) : ℝ) * ((a : ℝ) + Δ) =
        Δ + Δ * (k : ℝ) + ((a : ℝ) * (k : ℝ) + (a : ℝ)) := by push_cast; ring
    have hsum_cast : (ℓ + ∑ i, c i : ℝ) = (ℓ : ℝ) + ((∑ i : Fin ℓ, c i : ℕ) : ℝ) := by
      push_cast; rfl
    linarith

/-- If `G` is an `(a, b; δ, Δ, γ)`-colouring on a finite vertex type with `0 ≤ Δ`, and
`c i ≤ k` for all `i`, then either `(a + b) + (nonleafCount + k + 1) * Δ ≤ ℓ + ∑ i, c i` or
`(a + b) + (k + 1) * (a + Δ) ≤ ℓ + ∑ i, c i` forbids a copy of `leafAttachedStar ℓ c` in `G`. -/
theorem no_blue_leafAttachedStar {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b ℓ k : ℕ} {δ Δ γ : ℝ} {c : Fin ℓ → ℕ}
    (hG : IsAbcColouring G a b δ Δ γ) (hΔ : 0 ≤ Δ) (hc : ∀ i, c i ≤ k)
    (hineq : (a + b : ℝ) +
        (((Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card + k + 1 : ℕ) : ℝ) * Δ ≤
        (ℓ + ∑ i, c i : ℝ) ∨
      (a + b : ℝ) + ((k + 1 : ℕ) : ℝ) * ((a : ℝ) + Δ) ≤ (ℓ + ∑ i, c i : ℝ)) :
    ¬ (leafAttachedStar ℓ c ⊑ G) := by
  rintro ⟨f⟩
  rcases isAbcColouring_iff.mp hG with
    ⟨A₁, B₁, A₂, B₂, hAB₁, hAA, hAB₂', hBA, hBB, hAB₂, huniv, ha₁, ha₂, hb₁, hb₂,
      _, _, hcross, hdeg₁, hdeg₂, _, _⟩
  have hdisj_C : Disjoint (A₁ ∪ B₁) (A₂ ∪ B₂) :=
    Disjoint.union_left (Disjoint.union_right hAA hAB₂') (Disjoint.union_right hBA hBB)
  have hcov : (A₁ ∪ B₁) ∪ (A₂ ∪ B₂) = Set.univ := by simpa [Set.union_assoc] using huniv
  have hC₁ : (A₁ ∪ B₁).ncard = a + b := by
    rw [Set.ncard_union_eq hAB₁ (Set.toFinite _) (Set.toFinite _), ha₁, hb₁]
  have hC₂ : (A₂ ∪ B₂).ncard = a + b := by
    rw [Set.ncard_union_eq hAB₂ (Set.toFinite _) (Set.toFinite _), ha₂, hb₂]
  rcases Set.eq_univ_iff_forall.mp hcov (f (.inl ())) with hv₁ | hv₂
  · exact no_blue_leafAttachedStar_aux hAB₁ hdisj_C hcov hC₁ ha₁ ha₂ hcross
      (fun u hu ↦ (hdeg₁ u hu).2) hΔ hc f hv₁ hineq
  · exact no_blue_leafAttachedStar_aux hAB₂ hdisj_C.symm (Set.union_comm _ _ ▸ hcov)
      hC₂ ha₂ ha₁ (fun u hu w hw hadj ↦ (hcross w hw u hu hadj.symm).symm)
      (fun u hu ↦ (hdeg₂ u hu).2) hΔ hc f hv₂ hineq

/-- Specialization of `no_blue_leafAttachedStar` to `derangedStar ℓ m k` when `m ≤ ℓ`. -/
theorem no_blue_derangedStar {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b ℓ m k : ℕ} {δ Δ γ : ℝ}
    (hG : IsAbcColouring G a b δ Δ γ) (hΔ : 0 ≤ Δ) (hmℓ : m ≤ ℓ)
    (hineq : (a + b : ℝ) + ((m + k + 1 : ℕ) : ℝ) * Δ ≤ (ℓ + m * k : ℝ) ∨
      (a + b : ℝ) + ((k + 1 : ℕ) : ℝ) * ((a : ℝ) + Δ) ≤ (ℓ + m * k : ℝ)) :
    ¬ (derangedStar ℓ m k ⊑ G) := by
  rw [derangedStar_def]
  let c : Fin ℓ → ℕ := fun i ↦ if i.1 < m then k else 0
  have hc : ∀ i, c i ≤ k := fun i ↦ by dsimp [c]; split_ifs <;> omega
  have hsum : (∑ i : Fin ℓ, c i) = m * k := by
    dsimp [c]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      card_fin_filter_lt hmℓ]
  have hnl : (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card ≤ m := by
    have hsub : (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i) ⊆
        Finset.univ.filter (fun i : Fin ℓ ↦ i.1 < m) := fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      dsimp [c] at hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by split_ifs at hi' <;> omega⟩
    exact (Finset.card_le_card hsub).trans_eq (card_fin_filter_lt hmℓ)
  refine no_blue_leafAttachedStar hG hΔ hc ?_
  have hsum_cast : (ℓ + ∑ i : Fin ℓ, c i : ℝ) = (ℓ : ℝ) + (m : ℝ) * (k : ℝ) := by
    rw [hsum]; push_cast; rfl
  rw [hsum_cast]
  rcases hineq with h1 | h2
  · refine Or.inl ?_
    have hmul : (((Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card + k + 1 : ℕ) : ℝ) * Δ ≤
        ((m + k + 1 : ℕ) : ℝ) * Δ := by
      refine mul_le_mul_of_nonneg_right ?_ hΔ
      have hnl_real : ((Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card : ℝ) ≤ (m : ℝ) :=
        Nat.cast_le.mpr hnl
      push_cast; linarith
    linarith
  · exact Or.inr h2

end NoMonochromaticCopies

/-! ### 3. Main Ramsey Lower Bounds -/

section LowerBounds

private lemma prop_main_lower_bound_case1 {t₁ t₂ : ℕ} (ht₁ : 2000 ≤ t₁) (ht₂ : 2 * t₁ ≤ t₂)
    (hcase : Real.sqrt (t₁ : ℝ) - 5 ≤ 2 * (t₁ : ℝ) ^ 2 / (25 * (t₂ : ℝ))) :
    ∃ T : SimpleGraph (Fin (t₁ + t₂)), IsUnbalancedTree T t₁ t₂ ∧
      2 * (t₂ : ℝ) + 2 * (t₁ : ℝ) ^ 2 / (25 * (t₂ : ℝ)) ≤ (edgeRamseyNumber₂ T T : ℝ) := by
  let a : ℕ := 23 * t₁ / 100
  let Δ : ℕ := 23 * t₁ / 100
  let r : ℝ := (t₁ : ℝ) ^ 2 / (25 * (t₂ : ℝ))
  let q : ℕ := Nat.ceil r
  let b : ℕ := t₂ - a + q
  have ht₁_real : (2000 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
  have ht₂_real : 2 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by linarith
  have hr_nonneg : 0 ≤ r := by positivity
  have hq_lt : (q : ℝ) < r + 1 := Nat.ceil_lt_add_one hr_nonneg
  have hq_ge : r ≤ (q : ℝ) := Nat.le_ceil r
  have hr_le : r ≤ (t₁ : ℝ) / 50 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hq_nat : q ≤ t₁ / 50 + 1 := by
    have hdiv : (t₁ : ℝ) / 50 < ((t₁ / 50 : ℕ) : ℝ) + 1 := by
      have : (t₁ : ℝ) < ((t₁ / 50 : ℕ) : ℝ) * 50 + 50 := by
        exact_mod_cast Nat.lt_div_mul_add (a := t₁) (b := 50) (by norm_num : 0 < 50)
      linarith
    have h2 : q < t₁ / 50 + 2 := by
      exact_mod_cast (by push_cast; linarith : (q : ℝ) < ((t₁ / 50 + 1 : ℕ) : ℝ) + 1)
    omega
  have ha_ge : 460 ≤ a := by dsimp [a]; omega
  have ha_le : a ≤ t₁ := by dsimp [a]; omega
  have hq_le_a : q ≤ a := by omega
  have hab : a ≤ b := by dsimp [b]; omega
  have hΔb : Δ ≤ b := by dsimp [Δ, b]; omega
  have hab_eq : a + b = t₂ + q := by dsimp [b]; omega
  have hb_le : b ≤ t₂ := by dsimp [b]; omega
  let T₀ := derangedStar t₂ (t₁ - 1) 1
  have hmℓ : t₁ - 1 ≤ t₂ := by omega
  have hT₀_unbal : IsUnbalancedTree T₀ t₁ t₂ := by
    have h := isUnbalancedTree_derangedStar (k := 1) hmℓ (by omega)
    rwa [mul_one, Nat.sub_add_cancel (by omega)] at h
  obtain ⟨G, hG⟩ := exists_abcColouring_b hab hΔb
  have hnoRed : ¬ (T₀ ⊑ Gᶜ) := by
    refine no_red_derangedStar hG ?_
    have hb_pos_nat : 0 < b := by omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos_nat
    have h100a : 23 * (t₁ : ℝ) - 99 ≤ 100 * (a : ℝ) := by
      have : (23 * t₁ : ℝ) ≤ ((100 * a + 99 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [a]; omega : 23 * t₁ ≤ 100 * a + 99)
      push_cast at this; linarith
    have haΔ_ge : 5 / 4 * ((t₁ : ℝ) ^ 2 / 25) ≤ (a : ℝ) * (Δ : ℝ) := by
      have ha_eq : Δ = a := rfl
      rw [ha_eq]
      nlinarith
    have hsqrt_ge : (44 : ℝ) ≤ Real.sqrt (t₁ : ℝ) := by
      rw [← Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 44)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have hr2 : 2 * r = 2 * (t₁ : ℝ) ^ 2 / (25 * (t₂ : ℝ)) := by dsimp [r]; ring
    have hr_ge : (19 : ℝ) ≤ r := by linarith
    have h_ratio : r + 2 ≤ (a : ℝ) * (Δ : ℝ) / (b : ℝ) := by
      have hb_real : (b : ℝ) ≤ (t₂ : ℝ) := Nat.cast_le.mpr hb_le
      have hdiv : (a : ℝ) * (Δ : ℝ) / (t₂ : ℝ) ≤ (a : ℝ) * (Δ : ℝ) / (b : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hb_pos hb_real
      have h54r : 5 / 4 * r ≤ (a : ℝ) * (Δ : ℝ) / (t₂ : ℝ) := by
        rw [show 5 / 4 * r = 5 * (t₁ : ℝ) ^ 2 / (100 * (t₂ : ℝ)) by dsimp [r]; ring]
        rw [div_le_div_iff₀ (by positivity) ht₂_pos]
        nlinarith
      linarith
    have hq_floor : q + 1 ≤ Nat.floor ((a : ℝ) * (Δ : ℝ) / (b : ℝ)) := by
      refine Nat.le_floor ?_
      push_cast; linarith
    have hfloor_real : ((q + 1 : ℕ) : ℝ) ≤ (Nat.floor ((a : ℝ) * (Δ : ℝ) / (b : ℝ)) : ℝ) :=
      Nat.cast_le.mpr hq_floor
    have hab_real : ((a + b : ℕ) : ℝ) = (t₂ : ℝ) + (q : ℝ) := by exact_mod_cast hab_eq
    rw [hab_real]
    push_cast at hfloor_real ⊢
    linarith
  have hnoBlue : ¬ (T₀ ⊑ G) := by
    refine no_blue_derangedStar hG (Nat.cast_nonneg _) hmℓ (Or.inr ?_)
    have hnat : a + b + (1 + 1) * (a + Δ) ≤ t₂ + (t₁ - 1) * 1 := by
      rw [hab_eq]; dsimp [a, Δ]; omega
    exact_mod_cast hnat
  obtain ⟨T, hT, -, hR⟩ := transfer_unbalancedTree_witness hT₀_unbal ⟨G, hnoBlue, hnoRed⟩
  refine ⟨T, hT, ?_⟩
  have hR_real : (2 * (a + b) + 1 : ℝ) ≤ (edgeRamseyNumber₂ T T : ℝ) := by exact_mod_cast hR
  have hab_real : (a : ℝ) + (b : ℝ) = (t₂ : ℝ) + (q : ℝ) := by exact_mod_cast hab_eq
  rw [hab_real] at hR_real
  have hr2 : 2 * r = 2 * (t₁ : ℝ) ^ 2 / (25 * (t₂ : ℝ)) := by dsimp [r]; ring
  linarith

private lemma prop_main_lower_bound_case2 {t₁ t₂ : ℕ} (ht₁ : 2000 ≤ t₁) (ht₂ : 2 * t₁ ≤ t₂) :
    ∃ T : SimpleGraph (Fin (t₁ + t₂)), IsUnbalancedTree T t₁ t₂ ∧
      2 * (t₂ : ℝ) + (Real.sqrt (t₁ : ℝ) - 5) ≤ (edgeRamseyNumber₂ T T : ℝ) := by
  let k_max : ℕ := Nat.sqrt (t₁ - 1) + 1
  let q : ℕ := (t₁ - 1) / k_max
  let rem : ℕ := (t₁ - 1) % k_max
  have hk_pos : 0 < k_max := Nat.succ_pos _
  have hq_lt : q < k_max := by
    rw [Nat.div_lt_iff_lt_mul hk_pos]
    exact Nat.lt_succ_sqrt (t₁ - 1)
  have hk_le_t₁ : k_max ≤ t₁ := by
    have := Nat.sqrt_le_self (t₁ - 1)
    omega
  have hq_lt_t₂ : q < t₂ := by omega
  let c : Fin t₂ → ℕ := fun i ↦ if i.1 < q then k_max else if i.1 = q then rem else 0
  have hsum : (∑ i : Fin t₂, c i) = t₁ - 1 := by
    have hsplit : (∑ i : Fin t₂, c i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin t₂ ↦ i.1 < q), k_max) +
          c ⟨q, hq_lt_t₂⟩ := by
      let S₁ := Finset.univ.filter (fun i : Fin t₂ ↦ i.1 < q)
      have hS₁ : ∀ i ∈ Finset.univ, i ∉ insert ⟨q, hq_lt_t₂⟩ S₁ → c i = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt, S₁] at hi
        dsimp [c]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hi.1 (Fin.ext h)))]
      rw [← Finset.sum_subset (Finset.subset_univ (insert ⟨q, hq_lt_t₂⟩ S₁)) hS₁,
        Finset.sum_insert (fun h ↦ by simp [S₁] at h), add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp [c]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hi).2)
    rw [hsplit, Finset.sum_const, smul_eq_mul, card_fin_filter_lt hq_lt_t₂.le,
      show c ⟨q, hq_lt_t₂⟩ = rem by dsimp [c]; simp, mul_comm q k_max,
      Nat.div_add_mod (t₁ - 1) k_max]
  let T₀ := leafAttachedStar t₂ c
  have hT₀_unbal : IsUnbalancedTree T₀ t₁ t₂ := by
    have h := isUnbalancedTree_leafAttachedStar (c := c) (by omega : 1 + ∑ i : Fin t₂, c i ≤ t₂)
    rwa [hsum, show 1 + (t₁ - 1) = t₁ by omega] at h
  let s : ℕ := Nat.ceil ((Real.sqrt (t₁ : ℝ) - 6) / 2)
  let d : ℕ := s + 1
  let a : ℕ := t₂ + s
  have hd_le_a : d ≤ a := by dsimp [d, a]; omega
  obtain ⟨G, hG⟩ := exists_abcColouring_a hd_le_a
  have hnoRed : ¬ (T₀ ⊑ Gᶜ) := by
    refine no_red_leafAttachedStar hG ?_
    rw [add_zero]
    have : ((t₂ + s : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) < (t₂ : ℝ) := by push_cast; linarith
    exact this
  have hnoBlue : ¬ (T₀ ⊑ G) := by
    have hc_le : ∀ i, c i ≤ k_max := fun i ↦ by
      dsimp [c]; split_ifs; exacts [le_rfl, (Nat.mod_lt _ hk_pos).le, Nat.zero_le _]
    refine no_blue_leafAttachedStar hG (Nat.cast_nonneg _) hc_le (Or.inl ?_)
    have hnl_le : (Finset.univ.filter fun i : Fin t₂ ↦ 0 < c i).card ≤ k_max := by
      have hsub : (Finset.univ.filter fun i : Fin t₂ ↦ 0 < c i) ⊆
          Finset.univ.filter (fun i : Fin t₂ ↦ i.1 < q + 1) := fun i hi ↦ by
        have hi' := (Finset.mem_filter.mp hi).2
        dsimp [c] at hi'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra! hge
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_right_iff.mpr (fun h ↦ by omega)] at hi'
        omega
      exact (Finset.card_le_card hsub).trans
        ((card_fin_filter_lt (by omega : q + 1 ≤ t₂)).trans_le hq_lt)
    have ht₁_real : (2000 : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht₁
    have hsqrt_ge : (44 : ℝ) ≤ Real.sqrt (t₁ : ℝ) := by
      rw [← Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 44)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have hs_lt : (s : ℝ) < Real.sqrt (t₁ : ℝ) / 2 - 2 := by
      have h := Nat.ceil_lt_add_one (a := (Real.sqrt (t₁ : ℝ) - 6) / 2) (by linarith)
      dsimp [s]; linarith
    have hk_real : (k_max : ℝ) ≤ Real.sqrt (t₁ : ℝ) + 1 := by
      have hsq : (Nat.sqrt (t₁ - 1) : ℝ) ≤ Real.sqrt (t₁ : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        apply Real.sqrt_le_sqrt
        rw [sq]
        exact_mod_cast (by have := Nat.sqrt_le (t₁ - 1); omega :
          Nat.sqrt (t₁ - 1) * Nat.sqrt (t₁ - 1) ≤ t₁)
      dsimp [k_max]; push_cast; linarith
    have hnl_real : ((Finset.univ.filter fun i : Fin t₂ ↦ 0 < c i).card : ℝ) ≤
        Real.sqrt (t₁ : ℝ) + 1 := (Nat.cast_le.mpr hnl_le).trans hk_real
    have hprod : ((Finset.univ.filter fun i : Fin t₂ ↦ 0 < c i).card : ℝ) * (d : ℝ) +
        ((k_max : ℝ) + 1) * (d : ℝ) ≤
        (2 * Real.sqrt (t₁ : ℝ) + 3) * (Real.sqrt (t₁ : ℝ) / 2 - 1) := by
      have h1 : ((Finset.univ.filter fun i : Fin t₂ ↦ 0 < c i).card : ℝ) + (k_max : ℝ) + 1 ≤
          2 * Real.sqrt (t₁ : ℝ) + 3 := by linarith
      have h2 : (d : ℝ) ≤ Real.sqrt (t₁ : ℝ) / 2 - 1 := by dsimp [d]; push_cast; linarith
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hsq_t₁ : Real.sqrt (t₁ : ℝ) * Real.sqrt (t₁ : ℝ) = (t₁ : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg t₁)
    have ht₁_sub : ((t₁ - 1 : ℕ) : ℝ) = (t₁ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t₁), Nat.cast_one]
    have hsum_cast : (t₂ + ∑ i : Fin t₂, c i : ℝ) = (t₂ : ℝ) + (t₁ : ℝ) - 1 := by
      rw [hsum, ht₁_sub]; ring
    rw [hsum_cast]
    dsimp [a]
    push_cast
    nlinarith only [hs_lt, hprod, hsq_t₁]
  obtain ⟨T, hT, -, hR⟩ := transfer_unbalancedTree_witness hT₀_unbal ⟨G, hnoBlue, hnoRed⟩
  refine ⟨T, hT, ?_⟩
  have hR_real : (2 * (a + 0) + 1 : ℝ) ≤ (edgeRamseyNumber₂ T T : ℝ) := by exact_mod_cast hR
  have hs_ge : (Real.sqrt (t₁ : ℝ) - 6) / 2 ≤ (s : ℝ) := Nat.le_ceil _
  dsimp [a] at hR_real
  push_cast at hR_real
  linarith

/-- **Main lower bound (`Proposition \ref{prop:main-lower-bound}`)**: for all `t₁ ≥ 2000` and
`t₂ ≥ 2 * t₁`, there exists a `(t₁, t₂)`-tree `T` on `Fin (t₁ + t₂)` whose two-color diagonal
Ramsey number satisfies
`edgeRamseyNumber₂ T T ≥ 2 * t₂ + max (2 * t₁ ^ 2 / (25 * t₂)) (√t₁ - 5)`. -/
theorem prop_main_lower_bound {t₁ t₂ : ℕ} (ht₁ : 2000 ≤ t₁) (ht₂ : 2 * t₁ ≤ t₂) :
    ∃ T : SimpleGraph (Fin (t₁ + t₂)), IsUnbalancedTree T t₁ t₂ ∧
      2 * (t₂ : ℝ) + max (2 * (t₁ : ℝ) ^ 2 / (25 * (t₂ : ℝ))) (Real.sqrt (t₁ : ℝ) - 5) ≤
        (edgeRamseyNumber₂ T T : ℝ) := by
  rcases le_total (Real.sqrt (t₁ : ℝ) - 5) (2 * (t₁ : ℝ) ^ 2 / (25 * (t₂ : ℝ))) with hle | hge
  · obtain ⟨T, hT, hR⟩ := prop_main_lower_bound_case1 ht₁ ht₂ hle
    exact ⟨T, hT, by rwa [max_eq_left hle]⟩
  · obtain ⟨T, hT, hR⟩ := prop_main_lower_bound_case2 ht₁ ht₂
    exact ⟨T, hT, by rwa [max_eq_right hge]⟩

private lemma bounded_degree_x_ge_and_cube {t₂ : ℕ} (ht₂_ge : 10 ^ 6 ≤ t₂) {x : ℝ}
    (hx_lo : 40 * (t₂ : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3) ≤ x) :
    10 < Real.log (t₂ : ℝ) ∧ (800000 : ℝ) ≤ x ∧
      64000 * (t₂ : ℝ) ^ 2 * Real.log (t₂ : ℝ) ≤ x ^ 3 := by
  have ht₂_real : (10 ^ 6 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₂_ge
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by positivity
  have hlog_gt : 10 < Real.log (t₂ : ℝ) := by
    rw [Real.lt_log_iff_exp_lt ht₂_pos]
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp10 : Real.exp 10 = (Real.exp 1) ^ (10 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp 1) ^ (10 : ℕ) < (3 : ℝ) ^ (10 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (3 : ℝ) ^ (10 : ℕ) < (10 ^ 6 : ℝ) by norm_num]
  have hlog_pos : 0 < Real.log (t₂ : ℝ) := by linarith
  have hlog_rpow : 2 < (Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3) := by
    have h8 : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h8]
    exact Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
  have ht₂_rpow : (10000 : ℝ) ≤ (t₂ : ℝ) ^ ((2 : ℝ) / 3) := by
    have h100 : (10000 : ℝ) = (10 ^ 6 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [show (10 ^ 6 : ℝ) = (100 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast (100 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]
      norm_num
    rw [h100]
    exact Real.rpow_le_rpow (by norm_num) ht₂_real (by norm_num)
  have hx_ge : (800000 : ℝ) ≤ x := by nlinarith
  have hx3_ge : 64000 * (t₂ : ℝ) ^ 2 * Real.log (t₂ : ℝ) ≤ x ^ 3 := by
    have hcube := pow_le_pow_left₀ (by positivity) hx_lo 3
    have hrpow_t₂ : ((t₂ : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (t₂ : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ht₂_pos.le]; norm_num
    have hrpow_log : ((Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = Real.log (t₂ : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hlog_pos.le]; norm_num
    have hcalc : (40 * (t₂ : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 =
        64000 * (t₂ : ℝ) ^ 2 * Real.log (t₂ : ℝ) := by
      rw [mul_pow, mul_pow, hrpow_t₂, hrpow_log]; ring
    linarith
  exact ⟨hlog_gt, hx_ge, hx3_ge⟩

private lemma bounded_degree_ab_real {t₂ a b g : ℕ} (hg : 1 ≤ t₂ + g)
    (hab_eq : a + b = t₂ + g - 1) :
    (a : ℝ) + (b : ℝ) = (t₂ : ℝ) + (g : ℝ) - 1 := by
  have hsub : ((t₂ + g - 1 : ℕ) : ℝ) = (t₂ : ℝ) + (g : ℝ) - 1 := by
    rw [Nat.cast_sub hg, Nat.cast_add, Nat.cast_one]
  have hcast : ((a + b : ℕ) : ℝ) = ((t₂ + g - 1 : ℕ) : ℝ) := by exact_mod_cast hab_eq
  push_cast at hcast
  linarith

/-- **Bounded-degree lower bound (`Proposition \ref{prop:bounded-degree-lower-bound}`)**: for
`t₂ ≥ 10 ^ 6`, `t₂ ≥ 2 * t₁`, and `40 * t₂ ^ (2 / 3) * (log t₂) ^ (1 / 3) ≤ x ≤ t₁`, there exists
a `(t₁, t₂)`-tree `T` on `Fin (t₁ + t₂)` with maximum degree at most `t₂ - t₁ + x` and
`edgeRamseyNumber₂ T T ≥ 2 * t₂ + x ^ 3 / (320 * t₂ ^ 2) - 4`. -/
theorem prop_bounded_degree_lower_bound {t₁ t₂ : ℕ} (ht₂_ge : 10 ^ 6 ≤ t₂) (ht₁₂ : 2 * t₁ ≤ t₂)
    {x : ℝ}
    (hx_lo : 40 * (t₂ : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (t₂ : ℝ)) ^ ((1 : ℝ) / 3) ≤ x)
    (hx_hi : x ≤ (t₁ : ℝ)) :
    ∃ T : SimpleGraph (Fin (t₁ + t₂)), IsUnbalancedTree T t₁ t₂ ∧
      (∀ [DecidableRel T.Adj], (T.maxDegree : ℝ) ≤ (t₂ : ℝ) - (t₁ : ℝ) + x) ∧
      2 * (t₂ : ℝ) + x ^ 3 / (320 * (t₂ : ℝ) ^ 2) - 4 ≤ (edgeRamseyNumber₂ T T : ℝ) := by
  obtain ⟨hlog_gt, hx_ge, hx3_ge⟩ := bounded_degree_x_ge_and_cube ht₂_ge hx_lo
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by exact_mod_cast (by omega : 0 < t₂)
  have hx_pos : 0 < x := by linarith
  have hx_le_t₂ : x ≤ (t₂ : ℝ) / 2 := by
    have : 2 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast ht₁₂
    linarith
  have ht₁_ge : 800000 ≤ t₁ := by
    have : (800000 : ℝ) ≤ (t₁ : ℝ) := hx_ge.trans hx_hi
    exact_mod_cast this
  let x₀ : ℕ := Nat.floor x
  have hx₀_ge : 800000 ≤ x₀ := Nat.le_floor hx_ge
  have hx₀_le_x : (x₀ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_x₀ : x < (x₀ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx₀_le_t₁ : x₀ ≤ t₁ := by exact_mod_cast hx₀_le_x.trans hx_hi
  let ℓ : ℕ := t₂ - t₁ + x₀ - 1
  let m : ℕ := t₁ - 2
  let s : ℕ := t₁ - x₀
  have hmℓ : m ≤ ℓ := by dsimp [m, ℓ]; omega
  have hT₀_unbal : IsUnbalancedTree (doubleStarPathTree ℓ m 1 s) t₁ t₂ := by
    have h := isUnbalancedTree_doubleStarPathTree hmℓ (k := 1) (s := s) (by dsimp [m, ℓ, s]; omega)
    rwa [show m * 1 + 2 = t₁ by dsimp [m]; omega,
      show ℓ + s + 1 = t₂ by dsimp [ℓ, s]; omega] at h
  have hT₀_deg : ((doubleStarPathTree ℓ m 1 s).maxDegree : ℝ) ≤ (t₂ : ℝ) - (t₁ : ℝ) + x := by
    have hmax := maxDegree_doubleStarPathTree_le ℓ m 1 s
    have hℓ1 : ℓ + 1 = t₂ - t₁ + x₀ := by dsimp [ℓ]; omega
    have hs1 : s + 1 ≤ t₂ - t₁ + x₀ := by dsimp [s]; omega
    have hle_nat : (doubleStarPathTree ℓ m 1 s).maxDegree ≤ t₂ - t₁ + x₀ := by omega
    have hle_real : ((doubleStarPathTree ℓ m 1 s).maxDegree : ℝ) ≤ ((t₂ - t₁ + x₀ : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle_nat
    have hsub : ((t₂ - t₁ + x₀ : ℕ) : ℝ) = (t₂ : ℝ) - (t₁ : ℝ) + (x₀ : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : t₁ ≤ t₂)]
    linarith
  let p : ℝ := x / (8 * (t₂ : ℝ))
  let a : ℕ := Nat.floor (x / 5)
  let g : ℕ := Nat.floor ((1 / 2 : ℝ) * p ^ 2 * (a : ℝ))
  let b : ℕ := t₂ - a + g - 1
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]; linarith
  have ha_ge : 160000 ≤ a := Nat.le_floor (by linarith)
  have ha_le_x : (a : ℝ) ≤ x / 5 := Nat.floor_le (by positivity)
  have hx_lt_a : x / 5 < (a : ℝ) + 1 := Nat.lt_floor_add_one (x / 5)
  have hap2_ge : 190 * Real.log (t₂ : ℝ) ≤ (a : ℝ) * p ^ 2 := by
    have ha_19 : (19 / 100 : ℝ) * x ≤ (a : ℝ) := by linarith
    have hp_sq : p ^ 2 = x ^ 2 / (64 * (t₂ : ℝ) ^ 2) := by dsimp [p]; ring
    have h1 : (19 / 100 : ℝ) * x * p ^ 2 ≤ (a : ℝ) * p ^ 2 :=
      mul_le_mul_of_nonneg_right ha_19 (sq_nonneg p)
    have h2 : (19 / 6400 : ℝ) * (x ^ 3 / (t₂ : ℝ) ^ 2) = (19 / 100 : ℝ) * x * p ^ 2 := by
      rw [hp_sq]; ring
    have h3 : 190 * Real.log (t₂ : ℝ) ≤ (19 / 6400 : ℝ) * (x ^ 3 / (t₂ : ℝ) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
    linarith
  have hg_ge : 17 ≤ g := Nat.le_floor (by nlinarith)
  have ha_le_t₂ : a ≤ t₂ := by exact_mod_cast (by linarith : (a : ℝ) ≤ (t₂ : ℝ))
  have hab_eq : a + b = t₂ + g - 1 := by dsimp [b]; omega
  have hab_real : (a : ℝ) + (b : ℝ) = (t₂ : ℝ) + (g : ℝ) - 1 :=
    bounded_degree_ab_real (by omega : 1 ≤ t₂ + g) hab_eq
  have hg_le_x : (g : ℝ) ≤ x / 2560 := by
    have hg_le : (g : ℝ) ≤ (1 / 2 : ℝ) * p ^ 2 * (a : ℝ) := Nat.floor_le (by positivity)
    have hp_le_16 : p ≤ 1 / 16 := by dsimp [p]; rw [div_le_iff₀ (by positivity)]; linarith
    have hp2_le : p ^ 2 ≤ 1 / 256 := by nlinarith
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have h1 : (1 / 2 : ℝ) * p ^ 2 * (a : ℝ) ≤ (1 / 2 : ℝ) * (1 / 256) * (a : ℝ) := by nlinarith
    linarith
  have hlog : 17 * Real.log ((a : ℝ) + (b : ℝ)) < (a : ℝ) * p ^ 2 := by
    have hab_pos : 0 < (a : ℝ) + (b : ℝ) := by exact_mod_cast (by omega : 0 < a + b)
    have hlog_mul : Real.log ((a : ℝ) + (b : ℝ)) < Real.log (2 * (t₂ : ℝ)) :=
      Real.log_lt_log hab_pos (by linarith)
    have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    rw [Real.log_mul (by norm_num) ht₂_pos.ne'] at hlog_mul
    linarith
  obtain ⟨G, hG⟩ := exists_abcColouring_c (by omega : 12 ≤ a) hp0 hp1 hlog
  have hnoRed : ¬ (doubleStarPathTree ℓ m 1 s ⊑ Gᶜ) := by
    refine no_red_doubleStarPathTree hG ?_
    have hle : (a + b : ℕ) ≤ ℓ + s + g := by dsimp [ℓ, s]; omega
    have h1 : ((a + b : ℕ) : ℝ) ≤ ((ℓ + s : ℕ) : ℝ) + (g : ℝ) := by exact_mod_cast hle
    push_cast at h1 ⊢; linarith
  have hnoBlue : ¬ (doubleStarPathTree ℓ m 1 s ⊑ G) := by
    intro hT₀G
    refine no_blue_derangedStar hG (by positivity) hmℓ (Or.inr ?_)
      ((derangedStar_isContained_doubleStarPathTree ℓ m 1 s).trans hT₀G)
    have hΔ_le : 2 * ((a : ℝ) + (b : ℝ)) * p ≤ x / 4 + x / 20480 := by
      have h1 : 2 * ((a : ℝ) + (b : ℝ)) * p ≤ 2 * ((t₂ : ℝ) + x / 2560) * p :=
        mul_le_mul_of_nonneg_right (by linarith only [hab_real, hg_le_x]) hp0.le
      have h2 : 2 * ((t₂ : ℝ) + x / 2560) * p = x / 4 + x ^ 2 / (10240 * (t₂ : ℝ)) := by
        dsimp [p]; field_simp; ring
      have h3 : x ^ 2 / (10240 * (t₂ : ℝ)) ≤ x / 20480 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hx_pos, ht₂_pos, hx_le_t₂]
      linarith only [h1, h2, h3]
    have hrhs_gt : (t₂ : ℝ) + x - 4 < (ℓ : ℝ) + (m : ℝ) := by
      have hnat : ℓ + m = t₂ + x₀ - 3 := by dsimp [ℓ, m]; omega
      have h1 : ((ℓ + m : ℕ) : ℝ) = (t₂ : ℝ) + (x₀ : ℝ) - 3 := by
        rw [hnat, Nat.cast_sub (by omega : 3 ≤ t₂ + x₀), Nat.cast_add]; norm_num
      push_cast at h1 ⊢; linarith only [h1, hx_lt_x₀]
    have hleft_le : (a : ℝ) + (b : ℝ) + 2 * ((a : ℝ) + 2 * ((a : ℝ) + (b : ℝ)) * p) ≤
        (t₂ : ℝ) + (9221 / 10240 : ℝ) * x - 1 := by
      linarith only [hab_real, hg_le_x, ha_le_x, hΔ_le]
    push_cast
    linarith only [hleft_le, hrhs_gt, hx_ge]
  obtain ⟨T, hT, hdegT, hR⟩ := transfer_unbalancedTree_witness hT₀_unbal ⟨G, hnoBlue, hnoRed⟩
  refine ⟨T, hT, fun {hDec} ↦ (Nat.cast_le.mpr hdegT).trans hT₀_deg, ?_⟩
  have hR_real : (2 * (a + b) + 1 : ℝ) ≤ (edgeRamseyNumber₂ T T : ℝ) := by exact_mod_cast hR
  have hg_gt : (1 / 2 : ℝ) * p ^ 2 * (a : ℝ) - 1 < (g : ℝ) := by
    have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * p ^ 2 * (a : ℝ)); linarith only [this]
  have hap2_lower : x ^ 3 / (320 * (t₂ : ℝ) ^ 2) - 1 ≤ (a : ℝ) * p ^ 2 := by
    have hp_sq : p ^ 2 = x ^ 2 / (64 * (t₂ : ℝ) ^ 2) := by dsimp [p]; ring
    have h1 : (x / 5 - 1) * p ^ 2 ≤ (a : ℝ) * p ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hx_lt_a]) (sq_nonneg p)
    have h2 : (x / 5 - 1) * p ^ 2 =
        x ^ 3 / (320 * (t₂ : ℝ) ^ 2) - x ^ 2 / (64 * (t₂ : ℝ) ^ 2) := by rw [hp_sq]; ring
    have h3 : x ^ 2 / (64 * (t₂ : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [hx_pos, ht₂_pos, hx_le_t₂]
    linarith only [h1, h2, h3]
  linarith only [hR_real, hab_real, hg_gt, hap2_lower]

end LowerBounds

end Papers.arxiv_2606_11410
