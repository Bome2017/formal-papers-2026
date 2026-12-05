module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.Tiling
public import Papers.arxiv_2607_10062.PlanarSpanner
public import Papers.arxiv_2607_10062.Multichromatic

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bichromatic Steiner `(2 + ε)`-Spanner Construction, Noncontraction, and Stretch

Formalizes the planar bichromatic Steiner `(2 + ε)`-spanner construction, bipartite structure,
noncontraction, `(2 + ε)`-stretch bound, and literal-offset counterexample from "Bichromatic
Geometric Spanners" (`arXiv:2607.10062v2`, Section 4.2 / `ssec:SteinerUB`), using `μ = 14` and
`s ∈ {14, 15}`: `SteinerVertex`, `steinerEmbed`, `steinerPairType1Edges`, `steinerPairType2Edges`,
`steinerPairEdges`, `steinerPairRhat`, `steinerPairBhat`, `steinerRhat`, `steinerBhat`,
`steinerSpanner`, `steinerWeight`, `steinerSpanner_isBipartite`, `steinerSpanner_noncontracting`,
`steinerSpanner_isBipartiteSteinerSpanner`, and `literal_steiner_spanner_counterexample`.
-/

public section

namespace Papers.arxiv_2607_10062

section SteinerVertices

/-- Vertices of the bichromatic Steiner spanner: embedded planar terminals `orig x` and
Steiner vertices `steiner isRed θ shift p i j s` created in Case 1. -/
inductive SteinerVertex where
  | orig (x : EuclideanSpace ℝ (Fin 2))
  | steiner (isRed : Bool) (θ : ℝ) (shift : Bool) (p i j : ℤ) (s : ℕ)

/-- Canonical embedding of planar points as original vertices of `SteinerVertex`. -/
@[expose]
def steinerEmbed : EuclideanSpace ℝ (Fin 2) ↪ SteinerVertex :=
  ⟨SteinerVertex.orig, fun _ _ h ↦ SteinerVertex.orig.inj h⟩

theorem steinerEmbed_apply (x : EuclideanSpace ℝ (Fin 2)) :
    steinerEmbed x = SteinerVertex.orig x := rfl

end SteinerVertices

section SteinerConstruction

private abbrev nbrNE (A : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) (shift : Bool) (θ : ℝ)
    (p k j : ℤ) : Prop :=
  (filterMem A (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) k j)).Nonempty

private abbrev stAct (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Prop :=
  (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 14 p) i j)).Nonempty ∧
    (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty

private abbrev stC1a (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Prop :=
  nbrNE R ε shift θ p i j ∧ ¬ nbrNE B ε shift θ p i j ∧
    ¬ nbrNE R ε shift θ p (i + s) j ∧ nbrNE B ε shift θ p (i + s) j

private abbrev stC1b (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Prop :=
  ¬ nbrNE R ε shift θ p i j ∧ nbrNE B ε shift θ p i j ∧
    nbrNE R ε shift θ p (i + s) j ∧ ¬ nbrNE B ε shift θ p (i + s) j

private abbrev stC2L (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Prop :=
  (nbrNE R ε shift θ p i j ↔ ¬ nbrNE B ε shift θ p i j) ∧
    nbrNE R ε shift θ p (i + s) j ∧ nbrNE B ε shift θ p (i + s) j

private abbrev stC2R (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Prop :=
  nbrNE R ε shift θ p i j ∧ nbrNE B ε shift θ p i j ∧
    (nbrNE R ε shift θ p (i + s) j ↔ ¬ nbrNE B ε shift θ p (i + s) j)

private abbrev stC3 (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Prop :=
  nbrNE R ε shift θ p i j ∧ nbrNE B ε shift θ p i j ∧
    nbrNE R ε shift θ p (i + s) j ∧ nbrNE B ε shift θ p (i + s) j

/-- Type-1 edges (Cases 1 and 2) added for `s`-separated tiles `(i, j)` and `(i + s, j)`. -/
noncomputable def steinerPairType1Edges (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Finset (Sym2 SteinerVertex) := by
  classical
  let lam := scaleFactor 14 p
  let rHat := SteinerVertex.steiner true θ shift p i j s
  let bHat := SteinerVertex.steiner false θ shift p i j s
  exact if stAct R B ε shift θ p i j s then
    if stC1a R B ε shift θ p i j s then
      {s(rHat, bHat)} ∪
        ((filterMem R (· ∈ genTile shift ε θ lam i j)).image fun r ↦ s(.orig r, bHat)) ∪
        ((filterMem B (· ∈ genTile shift ε θ lam (i + s) j)).image fun b ↦ s(.orig b, rHat))
    else if stC1b R B ε shift θ p i j s then
      {s(rHat, bHat)} ∪
        ((filterMem B (· ∈ genTile shift ε θ lam i j)).image fun b ↦ s(.orig b, rHat)) ∪
        ((filterMem R (· ∈ genTile shift ε θ lam (i + s) j)).image fun r ↦ s(.orig r, bHat))
    else if stC2L R B ε shift θ p i j s ∨ stC2R R B ε shift θ p i j s then
      (tilePairEdges 14 R B ε shift θ p i j s).image (Sym2.map SteinerVertex.orig)
    else ∅
  else ∅

/-- Type-2 edges (Case 3) added for `s`-separated tiles `(i, j)` and `(i + s, j)`. -/
noncomputable def steinerPairType2Edges (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Finset (Sym2 SteinerVertex) := by
  classical
  exact if stAct R B ε shift θ p i j s ∧ stC3 R B ε shift θ p i j s then
    (tilePairEdges 14 R B ε shift θ p i j s).image (Sym2.map SteinerVertex.orig) else ∅

/-- Total edges (Cases 0–3) contributed by `s`-separated tiles `(i, j)` and `(i + s, j)`. -/
noncomputable def steinerPairEdges (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Finset (Sym2 SteinerVertex) := by
  classical
  exact steinerPairType1Edges R B ε shift θ p i j s ∪
    steinerPairType2Edges R B ε shift θ p i j s

/-- Red Steiner singleton `{rHat}` emitted when `(i, j)` and `(i + s, j)` are active Case 1. -/
noncomputable def steinerPairRhat (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Finset SteinerVertex := by
  classical
  exact if stAct R B ε shift θ p i j s ∧
      (stC1a R B ε shift θ p i j s ∨ stC1b R B ε shift θ p i j s) then
    {SteinerVertex.steiner true θ shift p i j s} else ∅

/-- Blue Steiner singleton `{bHat}` emitted when `(i, j)` and `(i + s, j)` are active Case 1. -/
noncomputable def steinerPairBhat (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Finset SteinerVertex := by
  classical
  exact if stAct R B ε shift θ p i j s ∧
      (stC1a R B ε shift θ p i j s ∨ stC1b R B ε shift θ p i j s) then
    {SteinerVertex.steiner false θ shift p i j s} else ∅

private noncomputable def steinerBiUnion {α : Type*} (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (f : Bool → ℝ → ℤ → ℤ → ℤ → ℕ → Finset α) : Finset α := by
  classical
  exact if 0 < ε ∧ Disjoint R B then
    (angleSet ε 14).biUnion fun θ ↦ (Finset.univ : Finset Bool).biUnion fun shift ↦
      (multiScaleRange (R ∪ B)).biUnion fun p ↦
        (multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p)).biUnion fun idx ↦
          ({14, 15} : Finset ℕ).biUnion fun s ↦ f shift θ p idx.1 idx.2 s else ∅

/-- Red vertex set `Rhat` of `steinerSpanner R B ε`. -/
noncomputable def steinerRhat (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    Finset SteinerVertex := by
  classical
  exact R.map steinerEmbed ∪ steinerBiUnion R B ε (steinerPairRhat R B ε)

/-- Blue vertex set `Bhat` of `steinerSpanner R B ε`. -/
noncomputable def steinerBhat (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    Finset SteinerVertex := by
  classical
  exact B.map steinerEmbed ∪ steinerBiUnion R B ε (steinerPairBhat R B ε)

/-- Finite edge set of the planar bichromatic Steiner `(2 + ε)`-spanner. -/
noncomputable def steinerSpannerEdgeFinset (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    Finset (Sym2 SteinerVertex) := steinerBiUnion R B ε (steinerPairEdges R B ε)

/-- Planar bichromatic Steiner `(2 + ε)`-spanner graph on `SteinerVertex`. -/
@[expose]
noncomputable def steinerSpanner (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    SimpleGraph SteinerVertex :=
  SimpleGraph.fromEdgeSet (steinerSpannerEdgeFinset R B ε : Set (Sym2 SteinerVertex))

theorem steinerSpanner_def (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    steinerSpanner R B ε =
      SimpleGraph.fromEdgeSet (steinerSpannerEdgeFinset R B ε : Set (Sym2 SteinerVertex)) :=
  rfl

/-- Finiteness instance for `(steinerSpanner R B ε).edgeSet`. -/
noncomputable scoped instance fintypeEdgeSetSteinerSpanner
    (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    Fintype (steinerSpanner R B ε).edgeSet := by
  classical
  refine Fintype.ofFinset
    ((steinerSpannerEdgeFinset R B ε).filter fun e ↦ ¬ e.IsDiag) fun e ↦ ?_
  induction e using Sym2.ind with
  | h u v =>
    rw [Finset.mem_filter, steinerSpanner_def, SimpleGraph.mem_edgeSet,
      SimpleGraph.fromEdgeSet_adj]
    simp [and_comm]

theorem mem_steinerPairEdges {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ} {e : Sym2 SteinerVertex} :
    e ∈ steinerPairEdges R B ε shift θ p i j s ↔
      e ∈ steinerPairType1Edges R B ε shift θ p i j s ∨
        e ∈ steinerPairType2Edges R B ε shift θ p i j s := by
  classical
  dsimp [steinerPairEdges]
  simp [Finset.mem_union]

theorem card_steinerPairEdges_le_add (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    (steinerPairEdges R B ε shift θ p i j s).card ≤
      (steinerPairType1Edges R B ε shift θ p i j s).card +
        (steinerPairType2Edges R B ε shift θ p i j s).card := by
  classical
  exact Finset.card_union_le _ _

private theorem card_bistar_le {α β : Type*} [DecidableEq β]
    (e : β) (s₁ s₂ : Finset α) (f₁ f₂ : α → β) {n₁ n₂ : ℕ}
    (hn₁ : s₁.card ≤ n₁) (hn₂ : s₂.card ≤ n₂) :
    ({e} ∪ s₁.image f₁ ∪ s₂.image f₂).card ≤ n₁ + n₂ + 1 := by
  have h1 := Finset.card_union_le ({e} ∪ s₁.image f₁) (s₂.image f₂)
  have h2 := Finset.card_union_le {e} (s₁.image f₁)
  have h3 : ({e} : Finset β).card ≤ 1 := (Finset.card_singleton e).le
  have hi₁ := Finset.card_image_le (f := f₁) (s := s₁)
  have hi₂ := Finset.card_image_le (f := f₂) (s := s₂)
  omega

theorem steinerPairType1Edges_card_le (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    let lam := scaleFactor 14 p
    let T₁pts := filterMem (R ∪ B) (· ∈ genTile shift ε θ lam i j)
    let T₂pts := filterMem (R ∪ B) (· ∈ genTile shift ε θ lam (i + s) j)
    let N₁R := filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)
    let N₁B := filterMem B (· ∈ genTileNeighborhood shift ε θ lam i j)
    let N₂R := filterMem R (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)
    let N₂B := filterMem B (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)
    (steinerPairType1Edges R B ε shift θ p i j s).card ≤
      if T₁pts.Nonempty ∧ T₂pts.Nonempty then
        if (N₁R.Nonempty ∧ ¬ N₁B.Nonempty ∧ ¬ N₂R.Nonempty ∧ N₂B.Nonempty) ∨
            (¬ N₁R.Nonempty ∧ N₁B.Nonempty ∧ N₂R.Nonempty ∧ ¬ N₂B.Nonempty) then
          T₁pts.card + T₂pts.card + 1
        else if (¬ N₁R.Nonempty ∨ ¬ N₁B.Nonempty) ∧ (N₂R.Nonempty ∧ N₂B.Nonempty) then
          T₁pts.card
        else if (N₁R.Nonempty ∧ N₁B.Nonempty) ∧ (¬ N₂R.Nonempty ∨ ¬ N₂B.Nonempty) then
          T₂pts.card
        else 0
      else 0 := by
  classical
  dsimp only [steinerPairType1Edges]
  set lam := scaleFactor 14 p
  have hsub : ∀ {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : A ⊆ R ∪ B) (k : ℤ),
      (filterMem A (· ∈ genTile shift ε θ lam k j)).card ≤
        (filterMem (R ∪ B) (· ∈ genTile shift ε θ lam k j)).card :=
    fun hA _ ↦ Finset.card_le_card fun _ hz ↦
      let ⟨hzA, hzT⟩ := mem_filterMem.mp hz; mem_filterMem.mpr ⟨hA hzA, hzT⟩
  by_cases hAct : stAct R B ε shift θ p i j s
  · rw [ite_eq_left hAct, ite_eq_left hAct]
    by_cases h1a : stC1a R B ε shift θ p i j s
    · rw [ite_eq_left h1a, ite_eq_left (Or.inl h1a)]
      exact card_bistar_le _ _ _ _ _ (hsub Finset.subset_union_left _)
        (hsub Finset.subset_union_right _)
    · rw [ite_eq_right h1a]
      by_cases h1b : stC1b R B ε shift θ p i j s
      · rw [ite_eq_left h1b, ite_eq_left (Or.inr h1b)]
        exact card_bistar_le _ _ _ _ _ (hsub Finset.subset_union_right _)
          (hsub Finset.subset_union_left _)
      · rw [ite_eq_right h1b, ite_eq_right (not_or.mpr ⟨h1a, h1b⟩)]
        by_cases h2 : stC2L R B ε shift θ p i j s ∨ stC2R R B ε shift θ p i j s
        · rw [ite_eq_left h2]
          rcases h2 with h2L | h2R
          · have hcond : (¬ nbrNE R ε shift θ p i j ∨ ¬ nbrNE B ε shift θ p i j) ∧
                nbrNE R ε shift θ p (i + s) j ∧ nbrNE B ε shift θ p (i + s) j :=
              ⟨by by_cases hr : nbrNE R ε shift θ p i j
                  · exact Or.inr (h2L.1.mp hr)
                  · exact Or.inl hr, h2L.2.1, h2L.2.2⟩
            rw [ite_eq_left hcond]
            rcases hcond.1 with hnR | hnB
            · rw [tilePairEdges_case2_leftB_eq hAct hnR
                (by_contra fun hnB ↦ hnR (h2L.1.mpr hnB)) h2L.2.1 h2L.2.2]
              exact Finset.card_image_le.trans (Finset.card_image_le.trans
                (hsub Finset.subset_union_right _))
            · rw [tilePairEdges_case2_leftR_eq hAct (h2L.1.mpr hnB) hnB h2L.2.1 h2L.2.2]
              exact Finset.card_image_le.trans (Finset.card_image_le.trans
                (hsub Finset.subset_union_left _))
          · have hnotL : ¬ ((¬ nbrNE R ε shift θ p i j ∨ ¬ nbrNE B ε shift θ p i j) ∧
                nbrNE R ε shift θ p (i + s) j ∧ nbrNE B ε shift θ p (i + s) j) := by
              rintro ⟨hn | hn, _, _⟩ <;> [exact hn h2R.1; exact hn h2R.2.1]
            have hcondR : (nbrNE R ε shift θ p i j ∧ nbrNE B ε shift θ p i j) ∧
                (¬ nbrNE R ε shift θ p (i + s) j ∨ ¬ nbrNE B ε shift θ p (i + s) j) :=
              ⟨⟨h2R.1, h2R.2.1⟩, by
                by_cases hr : nbrNE R ε shift θ p (i + s) j
                · exact Or.inr (h2R.2.2.mp hr)
                · exact Or.inl hr⟩
            rw [ite_eq_right hnotL, ite_eq_left hcondR]
            rcases hcondR.2 with hnR | hnB
            · rw [tilePairEdges_case2_rightB_eq hAct h2R.1 h2R.2.1 hnR
                (by_contra fun hnB ↦ hnR (h2R.2.2.mpr hnB))]
              exact Finset.card_image_le.trans (Finset.card_image_le.trans
                (hsub Finset.subset_union_right _))
            · rw [tilePairEdges_case2_rightR_eq hAct h2R.1 h2R.2.1 (h2R.2.2.mpr hnB) hnB]
              exact Finset.card_image_le.trans (Finset.card_image_le.trans
                (hsub Finset.subset_union_left _))
        · rw [ite_eq_right h2, Finset.card_empty]; exact Nat.zero_le _
  · rw [ite_eq_right hAct, ite_eq_right hAct, Finset.card_empty]

private theorem steinerPairType2Edges_eq_image_tilePairEdges [DecidableEq (Sym2 SteinerVertex)]
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hAct : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 14 p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty)
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) i j)).Nonempty)
    (h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) i j)).Nonempty)
    (h2R :
      (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty)
    (h2B :
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty) :
    steinerPairType2Edges R B ε shift θ p i j s =
      (tilePairEdges 14 R B ε shift θ p i j s).image (Sym2.map SteinerVertex.orig) := by
  classical
  dsimp only [steinerPairType2Edges]
  rw [ite_eq_left ⟨hAct, h1R, h1B, h2R, h2B⟩]
  congr 1
  exact Subsingleton.elim _ _

theorem steinerPairType2Edges_eq_empty_of_not_case3
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ}
    (hnot : ¬ (((filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 14 p) i j)).Nonempty ∧
        (filterMem (R ∪ B)
          (· ∈ genTile shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty) ∧
      ((filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) i j)).Nonempty ∧
        (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) i j)).Nonempty ∧
        (filterMem R
          (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty ∧
        (filterMem B
          (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty))) :
    steinerPairType2Edges R B ε shift θ p i j s = ∅ := by
  classical
  exact ite_eq_right hnot

theorem card_steinerPairType2Edges_le (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    (steinerPairType2Edges R B ε shift θ p i j s).card ≤ 2 := by
  classical
  dsimp only [steinerPairType2Edges]; split_ifs with h
  · rw [tilePairEdges_case3_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2]
    exact Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (by simp))
  · simp

private theorem card_case1_pair_le_type1 (isRed : Bool) (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    (if stAct R B ε shift θ p i j s ∧
        (stC1a R B ε shift θ p i j s ∨ stC1b R B ε shift θ p i j s) then
      ({SteinerVertex.steiner isRed θ shift p i j s} : Finset SteinerVertex) else ∅).card ≤
      (steinerPairType1Edges R B ε shift θ p i j s).card := by
  classical
  dsimp only [steinerPairType1Edges]
  have hpos : ∀ {u v : SteinerVertex} {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))}
      {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → Sym2 SteinerVertex},
      1 ≤ ({s(u, v)} ∪ S₁.image f₁ ∪ S₂.image f₂).card := fun {_ _ _ _ _ _} ↦
    Finset.Nonempty.card_pos ⟨_, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_singleton_self _))⟩
  by_cases h : stAct R B ε shift θ p i j s ∧
      (stC1a R B ε shift θ p i j s ∨ stC1b R B ε shift θ p i j s)
  · rw [ite_eq_left h, ite_eq_left h.1]; rcases h.2 with h1a | h1b
    · rw [ite_eq_left h1a]; exact hpos
    · by_cases h1a : stC1a R B ε shift θ p i j s
      · rw [ite_eq_left h1a]; exact hpos
      · rw [ite_eq_right h1a, ite_eq_left h1b]; exact hpos
  · rw [ite_eq_right h, Finset.card_empty]; exact Nat.zero_le _

theorem card_steinerPairRhat_le_type1 (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    (steinerPairRhat R B ε shift θ p i j s).card ≤
      (steinerPairType1Edges R B ε shift θ p i j s).card :=
  card_case1_pair_le_type1 true R B ε shift θ p i j s

theorem card_steinerPairBhat_le_type1 (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    (steinerPairBhat R B ε shift θ p i j s).card ≤
      (steinerPairType1Edges R B ε shift θ p i j s).card :=
  card_case1_pair_le_type1 false R B ε shift θ p i j s

private theorem card_steinerBiUnion_le {α : Type*} (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (f : Bool → ℝ → ℤ → ℤ → ℤ → ℕ → Finset α) :
    (steinerBiUnion R B ε f).card ≤
      ∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
        ∑ p ∈ multiScaleRange (R ∪ B),
          ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ), (f shift θ p idx.1 idx.2 s).card := by
  classical
  dsimp only [steinerBiUnion]; split_ifs
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))))
  · simp

private theorem mem_steinerBiUnion {α : Type*} {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {f : Bool → ℝ → ℤ → ℤ → ℤ → ℕ → Finset α} {x : α} :
    x ∈ steinerBiUnion R B ε f ↔
      0 < ε ∧ Disjoint R B ∧ ∃ θ ∈ angleSet ε 14, ∃ shift : Bool,
        ∃ p ∈ multiScaleRange (R ∪ B),
        ∃ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
        ∃ s ∈ ({14, 15} : Finset ℕ), x ∈ f shift θ p idx.1 idx.2 s := by
  classical
  dsimp only [steinerBiUnion]
  split_ifs with h
  · simp only [h, true_and, Finset.mem_biUnion, Finset.mem_univ]
  · simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun hε hdisj _ ↦ absurd ⟨hε, hdisj⟩ h

theorem card_steinerSpanner_edgeFinset_le_sum
    (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    [Fintype (steinerSpanner R B ε).edgeSet] :
    (steinerSpanner R B ε).edgeFinset.card ≤
      ∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
        ∑ p ∈ multiScaleRange (R ∪ B),
          ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ),
              (steinerPairEdges R B ε shift θ p idx.1 idx.2 s).card := by
  classical
  have h1 : (steinerSpanner R B ε).edgeFinset.card ≤ (steinerSpannerEdgeFinset R B ε).card :=
    Finset.card_le_card fun e he ↦ by
      induction e using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeFinset, steinerSpanner_def, SimpleGraph.mem_edgeSet,
          SimpleGraph.fromEdgeSet_adj] at he
        exact he.1
  exact h1.trans (card_steinerBiUnion_le R B ε (steinerPairEdges R B ε))

theorem card_steinerRhat_le_sum (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    (steinerRhat R B ε).card ≤ R.card +
      ∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
        ∑ p ∈ multiScaleRange (R ∪ B),
          ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ),
              (steinerPairRhat R B ε shift θ p idx.1 idx.2 s).card := by
  classical
  exact (Finset.card_union_le _ _).trans (add_le_add (Finset.card_map _).le
    (card_steinerBiUnion_le R B ε (steinerPairRhat R B ε)))

theorem card_steinerBhat_le_sum (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    (steinerBhat R B ε).card ≤ B.card +
      ∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
        ∑ p ∈ multiScaleRange (R ∪ B),
          ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ),
              (steinerPairBhat R B ε shift θ p idx.1 idx.2 s).card := by
  classical
  exact (Finset.card_union_le _ _).trans (add_le_add (Finset.card_map _).le
    (card_steinerBiUnion_le R B ε (steinerPairBhat R B ε)))

/-- Bipartite verification for `steinerSpanner R B ε`. -/
theorem steinerSpanner_isBipartite {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) (ε : ℝ) :
    Disjoint (steinerRhat R B ε) (steinerBhat R B ε) ∧
      R.map steinerEmbed ⊆ steinerRhat R B ε ∧
      B.map steinerEmbed ⊆ steinerBhat R B ε ∧
      steinerSpanner R B ε ≤ bipartitePointGraph (steinerRhat R B ε) (steinerBhat R B ε) := by
  classical
  have hR_sub : R.map steinerEmbed ⊆ steinerRhat R B ε := Finset.subset_union_left
  have hB_sub : B.map steinerEmbed ⊆ steinerBhat R B ε := Finset.subset_union_left
  have hhat_elim : ∀ {isRed : Bool} {A : Finset (EuclideanSpace ℝ (Fin 2))}
      {f : Bool → ℝ → ℤ → ℤ → ℤ → ℕ → Finset SteinerVertex},
      (∀ v shift θ p i j s, v ∈ f shift θ p i j s →
        v = .steiner isRed θ shift p i j s) →
      ∀ {v : SteinerVertex}, v ∈ A.map steinerEmbed ∪ steinerBiUnion R B ε f →
      (∃ x ∈ A, v = .orig x) ∨ (∃ θ shift p i j s, v = .steiner isRed θ shift p i j s) := by
    intro isRed A f hf v hv
    rcases Finset.mem_union.mp hv with hA | hS
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hA; exact Or.inl ⟨x, hx, rfl⟩
    · obtain ⟨_, _, θ, _, shift, p, _, idx, _, s, _, hp⟩ := mem_steinerBiUnion.mp hS
      exact Or.inr ⟨θ, shift, p, idx.1, idx.2, s, hf _ shift θ p idx.1 idx.2 s hp⟩
  have hR_elim {v : SteinerVertex} (hv : v ∈ steinerRhat R B ε) :=
    hhat_elim (isRed := true) (A := R) (f := steinerPairRhat R B ε)
      (fun _ _ _ _ _ _ _ h ↦ by
        dsimp only [steinerPairRhat] at h
        split_ifs at h
        · exact Finset.mem_singleton.mp h
        · exact absurd h (Finset.notMem_empty _)) hv
  have hB_elim {v : SteinerVertex} (hv : v ∈ steinerBhat R B ε) :=
    hhat_elim (isRed := false) (A := B) (f := steinerPairBhat R B ε)
      (fun _ _ _ _ _ _ _ h ↦ by
        dsimp only [steinerPairBhat] at h
        split_ifs at h
        · exact Finset.mem_singleton.mp h
        · exact absurd h (Finset.notMem_empty _)) hv
  have hdisj_hat : Disjoint (steinerRhat R B ε) (steinerBhat R B ε) := by
    rw [Finset.disjoint_left]
    intro v hvR hvB
    rcases hR_elim hvR with ⟨x, hxR, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
      rcases hB_elim hvB with ⟨y, hyB, hy⟩ | ⟨_, _, _, _, _, _, hy⟩
    · exact Finset.disjoint_left.mp hdisj hxR (SteinerVertex.orig.inj hy ▸ hyB)
    all_goals cases hy
  refine ⟨hdisj_hat, hR_sub, hB_sub, fun u v huv ↦ ?_⟩
  rw [steinerSpanner_def, SimpleGraph.fromEdgeSet_adj] at huv
  obtain ⟨hmem, huv_ne⟩ := huv
  obtain ⟨hε0, _, θ, hθ, shift, p, hp, idx, hidx, s, hs, he⟩ := mem_steinerBiUnion.mp hmem
  have hfrom_tile : ∀ {e0 : Sym2 (EuclideanSpace ℝ (Fin 2))},
      e0 ∈ tilePairEdges 14 R B ε shift θ p idx.1 idx.2 s →
      s(u, v) = Sym2.map SteinerVertex.orig e0 →
      (u ∈ steinerRhat R B ε ∧ v ∈ steinerBhat R B ε) ∨
        (u ∈ steinerBhat R B ε ∧ v ∈ steinerRhat R B ε) := by
    intro e0 he0 hmap
    obtain ⟨x, hxR, y, hyB, rfl⟩ := tilePairEdges_mem_endpoints he0
    simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
    have hx_m : .orig x ∈ steinerRhat R B ε := hR_sub (Finset.mem_map.mpr ⟨x, hxR, rfl⟩)
    have hy_m : .orig y ∈ steinerBhat R B ε := hB_sub (Finset.mem_map.mpr ⟨y, hyB, rfl⟩)
    rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨hx_m, hy_m⟩; exact Or.inr ⟨hy_m,
      hx_m⟩]
  have hcase1_mem : ∀ {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))},
      (∀ x ∈ S₁, x ∈ R) → (∀ y ∈ S₂, y ∈ B) →
      stAct R B ε shift θ p idx.1 idx.2 s ∧
        (stC1a R B ε shift θ p idx.1 idx.2 s ∨ stC1b R B ε shift θ p idx.1 idx.2 s) →
      s(u, v) ∈ ({s(SteinerVertex.steiner true θ shift p idx.1 idx.2 s,
          SteinerVertex.steiner false θ shift p idx.1 idx.2 s)} ∪
        (S₁.image fun r ↦ s(.orig r, SteinerVertex.steiner false θ shift p idx.1 idx.2 s)) ∪
        (S₂.image fun b ↦ s(.orig b, SteinerVertex.steiner true θ shift p idx.1 idx.2 s))) →
      (u ∈ steinerRhat R B ε ∧ v ∈ steinerBhat R B ε) ∨
        (u ∈ steinerBhat R B ε ∧ v ∈ steinerRhat R B ε) := by
    intro S₁ S₂ hS₁ hS₂ hact hsu
    have hrHat : .steiner true θ shift p idx.1 idx.2 s ∈ steinerRhat R B ε :=
      Finset.mem_union_right _ (mem_steinerBiUnion.mpr ⟨hε0, hdisj, θ, hθ, shift, p, hp, idx,
        hidx, s, hs, by dsimp [steinerPairRhat]; rw [ite_eq_left hact]; simp⟩)
    have hbHat : .steiner false θ shift p idx.1 idx.2 s ∈ steinerBhat R B ε :=
      Finset.mem_union_right _ (mem_steinerBiUnion.mpr ⟨hε0, hdisj, θ, hθ, shift, p, hp, idx,
        hidx, s, hs, by dsimp [steinerPairBhat]; rw [ite_eq_left hact]; simp⟩)
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hsu
    rcases hsu with (hsing | ⟨r, hr, hp⟩) | ⟨b, hb, hp⟩ <;> rw [Sym2.eq_iff] at *
    · rcases hsing with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact Or.inl ⟨hrHat, hbHat⟩; exact Or.inr ⟨hbHat, hrHat⟩]
    · have hr_m : .orig r ∈ steinerRhat R B ε := hR_sub (Finset.mem_map.mpr ⟨r, hS₁ r hr, rfl⟩)
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact Or.inl ⟨hr_m, hbHat⟩; exact Or.inr ⟨hbHat, hr_m⟩]
    · have hb_m : .orig b ∈ steinerBhat R B ε := hB_sub (Finset.mem_map.mpr ⟨b, hS₂ b hb, rfl⟩)
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact Or.inr ⟨hb_m, hrHat⟩; exact Or.inl ⟨hrHat, hb_m⟩]
  rw [bipartitePointGraph_adj]; refine ⟨huv_ne, ?_⟩
  rcases mem_steinerPairEdges.mp he with he1 | he2
  · dsimp only [steinerPairType1Edges] at he1; split_ifs at he1 with hAct h1a h1b h2
    · exact hcase1_mem (fun _ h ↦ (mem_filterMem.mp h).1) (fun _ h ↦ (mem_filterMem.mp h).1)
        ⟨hAct, Or.inl h1a⟩ he1
    · rw [Finset.union_right_comm] at he1
      exact hcase1_mem (fun _ h ↦ (mem_filterMem.mp h).1) (fun _ h ↦ (mem_filterMem.mp h).1)
        ⟨hAct, Or.inr h1b⟩ he1
    · obtain ⟨e0, he0, hm⟩ := Finset.mem_image.mp he1; exact hfrom_tile he0 hm.symm
    all_goals exact absurd he1 (Finset.notMem_empty _)
  · dsimp only [steinerPairType2Edges] at he2; split_ifs at he2
    · obtain ⟨e0, he0, hm⟩ := Finset.mem_image.mp he2; exact hfrom_tile he0 hm.symm
    · exact absurd he2 (Finset.notMem_empty _)

private theorem steinerSpanner_adj_of_mem {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hε0 : 0 < ε) (hdisj : Disjoint R B) {shift : Bool} {θ : ℝ} (hθ : θ ∈ angleSet ε 14)
    {p : ℤ} (hp : p ∈ multiScaleRange (R ∪ B)) {i j : ℤ}
    (hidx : (i, j) ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p))
    {s : ℕ} (hs : s ∈ ({14, 15} : Finset ℕ)) {u v : SteinerVertex} (hne : u ≠ v)
    (he : s(u, v) ∈ steinerPairEdges R B ε shift θ p i j s) :
    (steinerSpanner R B ε).Adj u v := by
  rw [steinerSpanner_def, SimpleGraph.fromEdgeSet_adj]
  exact ⟨mem_steinerBiUnion.mpr ⟨hε0, hdisj, θ, hθ, shift, p, hp, (i, j), hidx, s, hs, he⟩, hne⟩

private theorem active_of_mem_genTiles {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ} {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ filterMem R (· ∈ genTile shift ε θ (scaleFactor 14 p) i j))
    (hb : b ∈ filterMem B (· ∈ genTile shift ε θ (scaleFactor 14 p) (i + s) j)) :
    stAct R B ε shift θ p i j s :=
  ⟨⟨r, mem_filterMem.mpr ⟨Finset.mem_union_left B (mem_filterMem.mp hr).1,
    (mem_filterMem.mp hr).2⟩⟩,
   ⟨b, mem_filterMem.mpr ⟨Finset.mem_union_right R (mem_filterMem.mp hb).1,
     (mem_filterMem.mp hb).2⟩⟩⟩

end SteinerConstruction

section SteinerWeights

private noncomputable def steinerRep (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (isRed : Bool) (θ : ℝ) (shift : Bool) (p i j : ℤ) (s : ℕ) :
    EuclideanSpace ℝ (Fin 2) := by
  classical
  let lam := scaleFactor 14 p
  exact if h1a : stC1a R B ε shift θ p i j s then
    if isRed then rightmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)) h1a.1
    else leftmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)) h1a.2.2.2
  else if h1b : stC1b R B ε shift θ p i j s then
    if isRed then
      leftmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)) h1b.2.2.1
    else rightmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam i j)) h1b.2.1
  else 0

private noncomputable def steinerHalfWeight (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (isRed : Bool) (θ : ℝ) (shift : Bool) (p i j : ℤ) (s : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if stC1a R B ε shift θ p i j s ∨ stC1b R B ε shift θ p i j s then
    dist x (steinerRep R B ε isRed θ shift p i j s) else 0

/-- Edge weight function `steinerWeight` on `SteinerVertex`. -/
noncomputable def steinerWeight (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    SteinerVertex → SteinerVertex → ℝ
  | .orig x, .orig y => dist x y
  | .steiner true θ shift p i j s, .steiner false θ' shift' p' i' j' s' =>
      if (θ, shift, p, i, j, s) = (θ', shift', p', i', j', s') then
        max 0 ((3 / 7) * ε * scaleFactor 14 p) else 0
  | .steiner false θ shift p i j s, .steiner true θ' shift' p' i' j' s' =>
      if (θ, shift, p, i, j, s) = (θ', shift', p', i', j', s') then
        max 0 ((3 / 7) * ε * scaleFactor 14 p) else 0
  | .orig x, .steiner isRed θ shift p i j s => steinerHalfWeight R B ε isRed θ shift p i j s x
  | .steiner isRed θ shift p i j s, .orig x => steinerHalfWeight R B ε isRed θ shift p i j s x
  | _, _ => 0

theorem steinerWeight_nonneg (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (u v : SteinerVertex) : 0 ≤ steinerWeight R B ε u v := by
  rcases u with x | ⟨b1, θ1, sh1, p1, i1, j1, s1⟩ <;>
    rcases v with y | ⟨b2, θ2, sh2, p2, i2, j2, s2⟩
  · simp [steinerWeight]
  · simp only [steinerWeight, steinerHalfWeight]; split_ifs <;> positivity
  · simp only [steinerWeight, steinerHalfWeight]; split_ifs <;> positivity
  · cases b1 <;> cases b2 <;> simp only [steinerWeight]
    · exact le_rfl
    · split_ifs; exacts [le_max_left _ _, le_rfl]
    · split_ifs; exacts [le_max_left _ _, le_rfl]
    · exact le_rfl

theorem steinerWeight_symm (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (u v : SteinerVertex) : steinerWeight R B ε u v = steinerWeight R B ε v u := by
  rcases u with x | ⟨b1, θ, shift, p, i, j, s⟩ <;>
    rcases v with y | ⟨b2, θ', shift', p', i', j', s'⟩
  · simp [steinerWeight, dist_comm]
  · simp only [steinerWeight]
  · simp only [steinerWeight]
  · cases b1 <;> cases b2 <;> simp only [steinerWeight]
    · by_cases h : (θ, shift, p, i, j, s) = (θ', shift', p', i', j', s')
      · have hp : p = p' := congrArg (fun t : ℝ × Bool × ℤ × ℤ × ℤ × ℕ ↦ t.2.2.1) h
        rw [ite_eq_left h, ite_eq_left h.symm, hp]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm)]
    · by_cases h : (θ, shift, p, i, j, s) = (θ', shift', p', i', j', s')
      · have hp : p = p' := congrArg (fun t : ℝ × Bool × ℤ × ℤ × ℤ × ℕ ↦ t.2.2.1) h
        rw [ite_eq_left h, ite_eq_left h.symm, hp]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm)]

@[simp]
theorem steinerWeight_orig_orig (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : steinerWeight R B ε (.orig x) (.orig y) = dist x y := by
  simp [steinerWeight]

@[simp]
theorem steinerWeight_steiner_pair (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (θ : ℝ) (shift : Bool) (p i j : ℤ) (s : ℕ) :
    steinerWeight R B ε (.steiner true θ shift p i j s) (.steiner false θ shift p i j s) =
      max 0 ((3 / 7) * ε * scaleFactor 14 p) := by
  simp [steinerWeight]

theorem steinerWeight_orig_bHat_case1a {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    {θ : ℝ} {shift : Bool} {p i j : ℤ} {s : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) i j)).Nonempty)
    (h1B : ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) i j)).Nonempty)
    (h2R :
      ¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty)
    (h2B :
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty) :
    steinerWeight R B ε (.orig x) (.steiner false θ shift p i j s) =
      dist x (leftmostIn θ
        (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)) h2B) := by
  classical
  have h1a : stC1a R B ε shift θ p i j s := ⟨h1R, h1B, h2R, h2B⟩
  simp only [steinerWeight, steinerHalfWeight, steinerRep, ite_eq_left (Or.inl h1a),
    dite_eq_left h1a]; rfl

theorem steinerWeight_orig_rHat_case1a {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    {θ : ℝ} {shift : Bool} {p i j : ℤ} {s : ℕ} {y : EuclideanSpace ℝ (Fin 2)}
    (h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) i j)).Nonempty)
    (h1B : ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) i j)).Nonempty)
    (h2R :
      ¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty)
    (h2B :
      (filterMem B (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j)).Nonempty) :
    steinerWeight R B ε (.orig y) (.steiner true θ shift p i j s) =
      dist y (rightmostIn θ
        (filterMem R (· ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) i j)) h1R) := by
  classical
  have h1a : stC1a R B ε shift θ p i j s := ⟨h1R, h1B, h2R, h2B⟩
  simp only [steinerWeight, steinerHalfWeight, steinerRep, ite_eq_left (Or.inl h1a),
    dite_eq_left h1a]; rfl

end SteinerWeights

section SteinerNoncontraction

private theorem orig_orig_adj_inv {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) {ε : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hadj : (steinerSpanner R B ε).Adj (.orig x) (.orig y)) :
    (bipartitePointGraph R B).Adj x y := by
  classical
  rw [steinerSpanner_def, SimpleGraph.fromEdgeSet_adj] at hadj
  obtain ⟨_, _, θ, _, shift, p, _, idx, _, s, _, he⟩ := mem_steinerBiUnion.mp hadj.1
  have hfrom_tile : ∀ {e0 : Sym2 (EuclideanSpace ℝ (Fin 2))},
      e0 ∈ tilePairEdges 14 R B ε shift θ p idx.1 idx.2 s →
      s(SteinerVertex.orig x, SteinerVertex.orig y) = Sym2.map SteinerVertex.orig e0 →
      (bipartitePointGraph R B).Adj x y := by
    intro e0 he0 hmap; induction e0 using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
      rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · obtain rfl := SteinerVertex.orig.inj h1; obtain rfl := SteinerVertex.orig.inj h2
          first | exact bipartite_of_mem_tilePairEdges hdisj he0
                | exact bipartite_of_mem_tilePairEdges hdisj (Sym2.eq_swap ▸ he0)
  have hnot_bistar : ∀ {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))} {u₁ u₂ v₁ v₂ : SteinerVertex},
      u₁ ≠ .orig x → u₁ ≠ .orig y → u₂ ≠ .orig x → u₂ ≠ .orig y →
      v₁ ≠ .orig x → v₁ ≠ .orig y → v₂ ≠ .orig x → v₂ ≠ .orig y →
      s(.orig x, .orig y) ∈ ({s(u₁, u₂)} ∪ (S₁.image fun r ↦ s(.orig r, v₁)) ∪
        (S₂.image fun b ↦ s(.orig b, v₂))) → False := by
    intro S₁ S₂ u₁ u₂ v₁ v₂ h1x _ h2x _ h3x h3y h4x h4y hmem
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hmem
    rcases hmem with (hs | ⟨_, _, hp⟩) | ⟨_, _, hp⟩ <;> rw [Sym2.eq_iff] at *
    · rcases hs with ⟨ha, _⟩ | ⟨hb, _⟩ <;> [exact h1x ha.symm; exact h2x hb.symm]
    · rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h3y h2; exact h3x h2]
    · rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h4y h2; exact h4x h2]
  rcases mem_steinerPairEdges.mp he with he1 | he2
  · dsimp only [steinerPairType1Edges] at he1; split_ifs at he1
    · exact absurd (hnot_bistar (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) he1) id
    · exact absurd (hnot_bistar (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) he1) id
    · obtain ⟨e0, he0, hm⟩ := Finset.mem_image.mp he1; exact hfrom_tile he0 hm.symm
    all_goals exact absurd he1 (Finset.notMem_empty _)
  · dsimp only [steinerPairType2Edges] at he2; split_ifs at he2
    · obtain ⟨e0, he0, hm⟩ := Finset.mem_image.mp he2; exact hfrom_tile he0 hm.symm
    · exact absurd he2 (Finset.notMem_empty _)

private theorem steiner_adj_inv {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    {isRed : Bool} {θ : ℝ} {shift : Bool} {p i j : ℤ} {s : ℕ} {v : SteinerVertex}
    (hadj : (steinerSpanner R B ε).Adj (.steiner isRed θ shift p i j s) v) :
    s ∈ ({14, 15} : Finset ℕ) ∧ (stC1a R B ε shift θ p i j s ∨ stC1b R B ε shift θ p i j s) ∧
      (v = .steiner (!isRed) θ shift p i j s ∨
        ∃ a : EuclideanSpace ℝ (Fin 2), v = .orig a ∧ (if isRed then a ∈ B else a ∈ R) ∧
          steinerWeight R B ε (.orig a) (.steiner isRed θ shift p i j s) =
            dist a (steinerRep R B ε isRed θ shift p i j s) ∧
          (if isRed then steinerRep R B ε isRed θ shift p i j s ∈ R
            else steinerRep R B ε isRed θ shift p i j s ∈ B) ∧
          ((a ∈ genTile shift ε θ (scaleFactor 14 p) i j ∧
              steinerRep R B ε isRed θ shift p i j s ∈
                genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j) ∨
           (steinerRep R B ε isRed θ shift p i j s ∈
              genTileNeighborhood shift ε θ (scaleFactor 14 p) i j ∧
              a ∈ genTile shift ε θ (scaleFactor 14 p) (i + s) j))) := by
  classical
  rw [steinerSpanner_def, SimpleGraph.fromEdgeSet_adj] at hadj
  obtain ⟨_, _, θ', _, shift', p', _, ⟨i', j'⟩, _, s', hs', he⟩ := mem_steinerBiUnion.mp hadj.1
  have hnot_tile : ∀ {e0 : Sym2 (EuclideanSpace ℝ (Fin 2))},
      s(SteinerVertex.steiner isRed θ shift p i j s, v) ≠ Sym2.map SteinerVertex.orig e0 := by
    intro e0 heq; induction e0 using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp)
  rcases mem_steinerPairEdges.mp he with he1 | he2
  · dsimp only [steinerPairType1Edges] at he1; split_ifs at he1 with hAct h1a h1b h2
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at he1
      rcases he1 with (hsing | ⟨r, hr, hp⟩) | ⟨b, hb, hp⟩ <;> rw [Sym2.eq_iff] at *
      · rcases hsing with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := SteinerVertex.steiner.inj h1 <;>
          exact ⟨hs', Or.inl h1a, Or.inl h2⟩
      · rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩
        · cases h1
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := SteinerVertex.steiner.inj h2.symm
        obtain ⟨hrR, hrT⟩ := mem_filterMem.mp hr
        have hm := mem_filterMem.mp (leftmostIn_mem θ _ h1a.2.2.2)
        refine ⟨hs', Or.inl h1a, Or.inr ⟨r, h1.symm, hrR, ?_, ?_, Or.inl ⟨hrT, ?_⟩⟩⟩
        · simp only [steinerWeight, steinerHalfWeight, ite_eq_left (Or.inl h1a)]
        · simp only [steinerRep, dite_eq_left h1a]; exact hm.1
        · simp only [steinerRep, dite_eq_left h1a]; exact hm.2
      · rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩
        · cases h1
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := SteinerVertex.steiner.inj h2.symm
        obtain ⟨hbB, hbT⟩ := mem_filterMem.mp hb
        have hm := mem_filterMem.mp (rightmostIn_mem θ _ h1a.1)
        refine ⟨hs', Or.inl h1a, Or.inr ⟨b, h1.symm, hbB, ?_, ?_, Or.inr ⟨?_, hbT⟩⟩⟩
        · simp only [steinerWeight, steinerHalfWeight, ite_eq_left (Or.inl h1a)]
        · simp only [steinerRep, dite_eq_left h1a]; exact hm.1
        · simp only [steinerRep, dite_eq_left h1a]; exact hm.2
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at he1
      rcases he1 with (hsing | ⟨b, hb, hp⟩) | ⟨r, hr, hp⟩ <;> rw [Sym2.eq_iff] at *
      · rcases hsing with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := SteinerVertex.steiner.inj h1 <;>
          exact ⟨hs', Or.inr h1b, Or.inl h2⟩
      · rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩
        · cases h1
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := SteinerVertex.steiner.inj h2.symm
        obtain ⟨hbB, hbT⟩ := mem_filterMem.mp hb
        have hm := mem_filterMem.mp (leftmostIn_mem θ _ h1b.2.2.1)
        refine ⟨hs', Or.inr h1b, Or.inr ⟨b, h1.symm, hbB, ?_, ?_, Or.inl ⟨hbT, ?_⟩⟩⟩
        · simp only [steinerWeight, steinerHalfWeight, ite_eq_left (Or.inr h1b)]
        · simp only [steinerRep, dite_eq_right h1a, dite_eq_left h1b]; exact hm.1
        · simp only [steinerRep, dite_eq_right h1a, dite_eq_left h1b]; exact hm.2
      · rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩
        · cases h1
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := SteinerVertex.steiner.inj h2.symm
        obtain ⟨hrR, hrT⟩ := mem_filterMem.mp hr
        have hm := mem_filterMem.mp (rightmostIn_mem θ _ h1b.2.1)
        refine ⟨hs', Or.inr h1b, Or.inr ⟨r, h1.symm, hrR, ?_, ?_, Or.inr ⟨?_, hrT⟩⟩⟩
        · simp only [steinerWeight, steinerHalfWeight, ite_eq_left (Or.inr h1b)]
        · simp only [steinerRep, dite_eq_right h1a, dite_eq_left h1b]; exact hm.1
        · simp only [steinerRep, dite_eq_right h1a, dite_eq_left h1b]; exact hm.2
    · exact absurd (Finset.mem_image.mp he1).choose_spec.2.symm hnot_tile
    all_goals exact absurd he1 (Finset.notMem_empty _)
  · dsimp only [steinerPairType2Edges] at he2; split_ifs at he2
    · exact absurd (Finset.mem_image.mp he2).choose_spec.2.symm hnot_tile
    · exact absurd he2 (Finset.notMem_empty _)

private theorem dist_sq_eq_rotCW_steiner (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = ((rotCW θ u) 0 - (rotCW θ v) 0) ^ 2 +
      ((rotCW θ u) 1 - (rotCW θ v) 1) ^ 2 := by
  rw [← dist_rotCW θ u v, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]; exact Real.sq_sqrt (by positivity)

private theorem dist_sep12_ge {θ lam : ℝ} (hlam : 0 < lam) {u v : EuclideanSpace ℝ (Fin 2)}
    (h12 : 12 * lam ≤ (rotCW θ v) 0 - (rotCW θ u) 0) : 12 * lam ≤ dist u v := by
  have hsq : (12 * lam) ^ 2 ≤ dist u v ^ 2 := by
    rw [dist_sq_eq_rotCW_steiner θ u v]; have := pow_le_pow_left₀ (by positivity) h12 2
    nlinarith [sq_nonneg ((rotCW θ u) 1 - (rotCW θ v) 1)]
  exact le_of_sq_le_sq hsq dist_nonneg

private theorem bridge_noncontracting_bound {ε : ℝ} (hε0 : 0 < ε) {shift : Bool} {θ : ℝ}
    {p i j : ℤ} {s : ℕ} (hs : s ∈ ({14, 15} : Finset ℕ)) {u v p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ genTile shift ε θ (scaleFactor 14 p) i j)
    (hv : v ∈ genTile shift ε θ (scaleFactor 14 p) (i + s) j)
    (hp₁ : p₁ ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) i j)
    (hp₂ : p₂ ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j) :
    dist u v ≤ dist u p₂ + (3 / 7) * ε * scaleFactor 14 p + dist p₁ v := by
  let lam := scaleFactor 14 p; have hlam : 0 < lam := scaleFactor_pos 14 p
  have hs_le : (14 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 15 := by
    rcases (by simpa using hs : s = 14 ∨ s = 15) with rfl | rfl <;> norm_num
  have huc := (mem_genTile_iff hlam).mp hu; have hvc := (mem_genTile_iff hlam).mp hv
  have hp₁c := mem_genTileNeighborhood_coords hlam hp₁
  have hp₂c := mem_genTileNeighborhood_coords hlam hp₂
  have hv_lo : (i + 13 : ℝ) * lam ≤ (rotCW θ v) 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hvc.1
  have hv_hi : (rotCW θ v) 0 ≤ (i + 15 : ℝ) * lam :=
    le_trans hvc.2.1 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le)
  have hp₂_lo : (i + 12 : ℝ) * lam ≤ (rotCW θ p₂) 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hp₂c.1
  have h12a := dist_sep12_ge hlam
    (by linarith [huc.2.1] : 12 * lam ≤ (rotCW θ p₂) 0 - (rotCW θ u) 0)
  have h12b := dist_sep12_ge hlam
    (by linarith [hp₁c.2.1] : 12 * lam ≤ (rotCW θ v) 0 - (rotCW θ p₁) 0)
  have huv_dx : |(rotCW θ u) 0 - (rotCW θ v) 0| ≤ 16 * lam :=
    abs_le.mpr ⟨by linarith [huc.1, hv_hi], by linarith [huc.2.1, hv_lo]⟩
  have huv_dy : |(rotCW θ u) 1 - (rotCW θ v) 1| ≤ delta ε * lam := by
    cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at huc hvc <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have huv_sq : dist u v ^ 2 ≤ ((24 + (3 / 7) * ε) * lam) ^ 2 := by
    rw [dist_sq_eq_rotCW_steiner θ u v]
    have hx2 : ((rotCW θ u) 0 - (rotCW θ v) 0) ^ 2 ≤ (16 * lam) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((rotCW θ u) 0 -
        (rotCW θ v) 0)]) huv_dx
    have hy2 : ((rotCW θ u) 1 - (rotCW θ v) 1) ^ 2 ≤ (delta ε * lam) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((rotCW θ u) 1 -
        (rotCW θ v) 1)]) huv_dy
    have hy2' : (delta ε * lam) ^ 2 = (ε / 7) * lam ^ 2 := by rw [mul_pow, sq_delta hε0.le]
    nlinarith [sq_nonneg ε, sq_nonneg lam]
  linarith [le_of_sq_le_sq huv_sq (by positivity)]

private theorem adj_bipartite_of_RB {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) {a c : EuclideanSpace ℝ (Fin 2)}
    (hac : (a ∈ R ∧ c ∈ B) ∨ (a ∈ B ∧ c ∈ R)) : (bipartitePointGraph R B).Adj a c := by
  rw [bipartitePointGraph_adj]; refine ⟨?_, hac⟩
  rcases hac with ⟨haR, hcB⟩ | ⟨haB, hcR⟩
  · exact fun h ↦ Finset.disjoint_left.mp hdisj haR (h ▸ hcB)
  · exact fun h ↦ Finset.disjoint_left.mp hdisj hcR (h.symm ▸ haB)

private theorem walk_steiner_cons {G : SimpleGraph SteinerVertex}
    {u : SteinerVertex} (hu : ∃ isRed θ shift p i j s, u = .steiner isRed θ shift p i j s)
    {b : EuclideanSpace ℝ (Fin 2)} (p : G.Walk u (.orig b)) :
    ∃ m, ∃ h : G.Adj u m, ∃ q : G.Walk m (.orig b), p = .cons h q := by
  cases p with
  | nil => obtain ⟨_, _, _, _, _, _, _, h⟩ := hu; cases h
  | cons h q => exact ⟨_, h, q, rfl⟩

private theorem noncontracting_path {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (hdisj : Disjoint R B) :
    ∀ n : ℕ, ∀ {a b : EuclideanSpace ℝ (Fin 2)}, a ∈ R ∪ B → b ∈ R ∪ B →
      ∀ p : (steinerSpanner R B ε).Walk (.orig a) (.orig b),
        p.IsPath → p.length ≤ n →
        ∃ q : (bipartitePointGraph R B).Walk a b,
          walkWeight dist q ≤ walkWeight (steinerWeight R B ε) p := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b _ hbU p hp hlen; match p with
    | .nil => exact ⟨.nil, by simp⟩
    | .cons (v := v₁) h₁ p₁ =>
      cases v₁ with
      | orig c =>
        have hadj_ac := orig_orig_adj_inv hdisj h₁
        have hcU : c ∈ R ∪ B := by
          rw [bipartitePointGraph_adj] at hadj_ac
          rcases hadj_ac.2 with ⟨_, hcB⟩ | ⟨_, hcR⟩ <;>
            [exact Finset.mem_union_right R hcB; exact Finset.mem_union_left B hcR]
        have hlt : p₁.length < n := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        obtain ⟨q₁, hq₁⟩ := ih p₁.length hlt hcU hbU p₁ hp.of_cons le_rfl
        refine ⟨.cons hadj_ac q₁, ?_⟩
        rw [walkWeight_cons, walkWeight_cons, steinerWeight_orig_orig]; linarith
      | steiner isRed θ shift p₀ i j s =>
        obtain ⟨v₂, h₂, p₂, rfl⟩ := walk_steiner_cons ⟨isRed, θ, shift, p₀, i, j, s, rfl⟩ p₁
        obtain ⟨hs, hmono, hv₁⟩ := steiner_adj_inv h₁.symm
        rcases hv₁ with hfalse | ⟨a', ha'_eq, ha'_col, hw₁, hrep_col, ha_tile⟩
        · cases hfalse
        obtain rfl := SteinerVertex.orig.inj ha'_eq
        obtain ⟨_, _, hv₂⟩ := steiner_adj_inv h₂
        cases v₂ with
        | orig c =>
          rcases hv₂ with hfalse | ⟨c', hc'_eq, hc'_col, hw₂, _, _⟩
          · cases hfalse
          obtain rfl := SteinerVertex.orig.inj hc'_eq
          have hlt : p₂.length < n := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
          have hcU : c ∈ R ∪ B := by
            cases isRed <;> [exact Finset.mem_union_left B hc'_col;
              exact Finset.mem_union_right R hc'_col]
          obtain ⟨q₂, hq₂⟩ := ih p₂.length hlt hcU hbU p₂ hp.of_cons.of_cons le_rfl
          let rep := steinerRep R B ε isRed θ shift p₀ i j s
          have hadj1 : (bipartitePointGraph R B).Adj a rep := by
            cases isRed <;> [exact adj_bipartite_of_RB hdisj (Or.inl ⟨ha'_col, hrep_col⟩);
              exact adj_bipartite_of_RB hdisj (Or.inr ⟨ha'_col, hrep_col⟩)]
          have hadj2 : (bipartitePointGraph R B).Adj rep c := by
            cases isRed <;> [exact adj_bipartite_of_RB hdisj (Or.inr ⟨hrep_col, hc'_col⟩);
              exact adj_bipartite_of_RB hdisj (Or.inl ⟨hrep_col, hc'_col⟩)]
          refine ⟨.cons hadj1 (.cons hadj2 q₂), ?_⟩
          rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_cons,
            hw₁, steinerWeight_symm, hw₂, dist_comm c rep]; linarith
        | steiner isRed' θ' shift' p₀' i' j' s' =>
          rcases hv₂ with hv₂_eq | ⟨_, hfalse, _⟩
          · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := SteinerVertex.steiner.inj hv₂_eq.symm
            obtain ⟨v₃, h₃, p₃, rfl⟩ :=
              walk_steiner_cons ⟨!isRed, θ, shift, p₀, i, j, s, rfl⟩ p₂
            have hne_v3 : v₃ ≠ .steiner isRed θ shift p₀ i j s := by
              have hnodup := hp.of_cons.support_nodup
              rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at hnodup
              intro h; subst h
              exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem _ p₃.start_mem_support)
            obtain ⟨_, _, hv₃⟩ := steiner_adj_inv h₃
            rcases hv₃ with hv₃_eq | ⟨c, rfl, hc_col, hw₃, _, hc_tile⟩
            · rw [Bool.not_not] at hv₃_eq; exact absurd hv₃_eq hne_v3
            · have hlt : p₃.length < n := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
              have hcU : c ∈ R ∪ B := by
                cases isRed <;> [exact Finset.mem_union_right R hc_col;
                  exact Finset.mem_union_left B hc_col]
              have hac_RB : (a ∈ R ∧ c ∈ B) ∨ (a ∈ B ∧ c ∈ R) := by
                cases isRed <;> [exact Or.inl ⟨ha'_col, hc_col⟩; exact Or.inr ⟨ha'_col, hc_col⟩]
              obtain ⟨q₃, hq₃⟩ := ih p₃.length hlt hcU hbU p₃ hp.of_cons.of_cons.of_cons le_rfl
              have hw_mid : steinerWeight R B ε (.steiner isRed θ shift p₀ i j s)
                  (.steiner (!isRed) θ shift p₀ i j s) = (3 / 7) * ε * scaleFactor 14 p₀ := by
                have hnn : 0 ≤ (3 / 7) * ε * scaleFactor 14 p₀ :=
                  mul_nonneg (mul_nonneg (by norm_num) hε0.le) (scaleFactor_pos 14 p₀).le
                cases isRed <;> simp only [Bool.not_false, Bool.not_true]
                · rw [steinerWeight_symm, steinerWeight_steiner_pair, max_eq_right hnn]
                · rw [steinerWeight_steiner_pair, max_eq_right hnn]
              let rep₁ := steinerRep R B ε isRed θ shift p₀ i j s
              let rep₂ := steinerRep R B ε (!isRed) θ shift p₀ i j s
              have hdist_ac : dist a c ≤ dist a rep₁ + (3 / 7) * ε * scaleFactor 14 p₀ +
                  dist rep₂ c := by
                rcases ha_tile with ⟨ha1, hrep1⟩ | ⟨hrep1, ha2⟩ <;>
                  rcases hc_tile with ⟨hc1, hrep2⟩ | ⟨hrep2, hc2⟩
                · exfalso
                  have haN := subset_genTileNeighborhood shift ε θ (scaleFactor 14 p₀) i j ha1
                  have hcN := subset_genTileNeighborhood shift ε θ (scaleFactor 14 p₀) i j hc1
                  rcases hac_RB with ⟨haR, hcB⟩ | ⟨haB, hcR⟩ <;>
                    rcases hmono with ⟨_, h1B, _, _⟩ | ⟨h1R, _, _, _⟩ <;>
                    [exact h1B ⟨c, mem_filterMem.mpr ⟨hcB, hcN⟩⟩;
                     exact h1R ⟨a, mem_filterMem.mpr ⟨haR, haN⟩⟩;
                     exact h1B ⟨a, mem_filterMem.mpr ⟨haB, haN⟩⟩;
                     exact h1R ⟨c, mem_filterMem.mpr ⟨hcR, hcN⟩⟩]
                · exact bridge_noncontracting_bound hε0 hs ha1 hc2 hrep2 hrep1
                · rw [dist_comm a c, dist_comm a rep₁, dist_comm rep₂ c]
                  linarith [bridge_noncontracting_bound hε0 hs hc1 ha2 hrep1 hrep2]
                · exfalso
                  have haN := subset_genTileNeighborhood shift ε θ (scaleFactor 14 p₀) (i + s) j ha2
                  have hcN := subset_genTileNeighborhood shift ε θ (scaleFactor 14 p₀) (i + s) j hc2
                  rcases hac_RB with ⟨haR, hcB⟩ | ⟨haB, hcR⟩ <;>
                    rcases hmono with ⟨_, _, h2R, _⟩ | ⟨_, _, _, h2B⟩ <;>
                    [exact h2R ⟨a, mem_filterMem.mpr ⟨haR, haN⟩⟩;
                     exact h2B ⟨c, mem_filterMem.mpr ⟨hcB, hcN⟩⟩;
                     exact h2R ⟨c, mem_filterMem.mpr ⟨hcR, hcN⟩⟩;
                     exact h2B ⟨a, mem_filterMem.mpr ⟨haB, haN⟩⟩]
              refine ⟨.cons (adj_bipartite_of_RB hdisj hac_RB) q₃, ?_⟩
              rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_cons,
                hw₁, hw_mid, steinerWeight_symm, hw₃, dist_comm c rep₂]; linarith
          · cases hfalse

/-- Noncontraction theorem for `steinerSpanner R B ε`. -/
theorem steinerSpanner_noncontracting {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (hdisj : Disjoint R B)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ R ∪ B) (hb : b ∈ R ∪ B)
    (p : (steinerSpanner R B ε).Walk (steinerEmbed a) (steinerEmbed b)) :
    ∃ q : (bipartitePointGraph R B).Walk a b,
      walkWeight dist q ≤ walkWeight (steinerWeight R B ε) p := by
  classical
  obtain ⟨q, hq⟩ := noncontracting_path hε0 hdisj p.toPath.val.length ha hb p.toPath.val
    p.toPath.prop le_rfl
  exact ⟨q, hq.trans (walkWeight_toPath_le (steinerWeight R B ε) (steinerWeight_nonneg R B ε) p)⟩

end SteinerNoncontraction

section SteinerStretch

private theorem dist_le_of_rotCW_scaled {ε θ lam B dx_hi : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hx_lo : lam ≤ (rotCW θ p₂) 0 - (rotCW θ p₁) 0)
    (hx_hi : (rotCW θ p₂) 0 - (rotCW θ p₁) 0 ≤ dx_hi)
    (hy : |(rotCW θ p₂) 1 - (rotCW θ p₁) 1| ≤ B * delta ε * lam) :
    dist p₁ p₂ ≤ dx_hi + B ^ 2 * ε / 14 * lam := by
  rw [← dist_rotCW θ p₁ p₂, dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]; rw [← sq_abs ((rotCW θ p₂) 1 - (rotCW θ p₁) 1)]
  have h1 := sqrt_add_sq_le_scaled (x := (rotCW θ p₂) 0 - (rotCW θ p₁) 0)
    (y := |(rotCW θ p₂) 1 - (rotCW θ p₁) 1|) hlam hx_lo (abs_nonneg _)
  have hy2 : |(rotCW θ p₂) 1 - (rotCW θ p₁) 1| ^ 2 ≤ (B * delta ε * lam) ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ((rotCW θ p₂) 1 - (rotCW θ p₁) 1)]) hy
  have hle := div_le_div_of_nonneg_right hy2 (by positivity : (0 : ℝ) ≤ 2 * lam)
  have heq : (B * delta ε * lam) ^ 2 / (2 * lam) = B ^ 2 * ε / 14 * lam := by
    have hne := hlam.ne'; rw [mul_pow, mul_pow, sq_delta hε]; field_simp; ring
  linarith

private theorem rotCW_diff_le_dist (θ : ℝ) (r b : EuclideanSpace ℝ (Fin 2)) :
    (rotCW θ b) 0 - (rotCW θ r) 0 ≤ dist r b := by
  rw [← dist_rotCW θ r b, dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

private theorem rotCW_zero_sep14_nbr_bnd {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam)
    {i j : ℤ} {s : ℕ} (hs : s ∈ ({14, 15} : Finset ℕ)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ genTileNeighborhood shift ε θ lam (i + s) j) :
    (i + 12 : ℝ) * lam ≤ (rotCW θ p) 0 ∧ (rotCW θ p) 0 ≤ (i + 16 : ℝ) * lam := by
  have hpc := mem_genTileNeighborhood_coords hlam hp
  have hs_le : (14 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 15 := by
    rcases (by simpa using hs : s = 14 ∨ s = 15) with rfl | rfl <;> norm_num
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hpc.1,
    le_trans hpc.2.1 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le)⟩

private theorem abs_rotCW_one_diff_tile_nbr {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam)
    {i₁ i₂ j : ℤ} {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ genTile shift ε θ lam i₁ j)
    (hq : q ∈ genTileNeighborhood shift ε θ lam i₂ j) :
    |(rotCW θ p) 1 - (rotCW θ q) 1| ≤ 2 * delta ε * lam := by
  rw [mem_genTile_iff hlam] at hp; have hqc := mem_genTileNeighborhood_coords hlam hq
  cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp hqc <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem steiner_alg_case3 {ε lam : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hlam : 0 ≤ lam) :
    (4 * (2 + ε) * (1 + ε / 14) + (4 + 9 * ε / 14)) * lam ≤ (1 + ε) * (13 * lam) := by
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (by nlinarith : 4 * (2 + ε) * (1 + ε / 14) + (4 + 9 * ε / 14) ≤ (1 + ε) * 13) hlam

private theorem steiner_alg_case2 {ε lam : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hlam : 0 ≤ lam) :
    (5 * (2 + ε) * (1 + ε / 14) + 2 * ε / 7) * lam ≤ (1 + ε) * (13 * lam) := by
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (by nlinarith : 5 * (2 + ε) * (1 + ε / 14) + 2 * ε / 7 ≤ (1 + ε) * 13) hlam

private theorem lt_13_two {ε lam d d' : ℝ} (hε1 : ε < 1) (hlam : 0 < lam)
    (h13 : 13 * lam ≤ d') (hd : d ≤ 2 * lam * (1 + ε / 14)) : d < d' := by
  linarith [(by nlinarith : 2 * lam * (1 + ε / 14) < 13 * lam)]

private theorem lt_13_three {ε lam d d' : ℝ} (hε1 : ε < 1) (hlam : 0 < lam)
    (h13 : 13 * lam ≤ d') (hd : d ≤ 3 * lam * (1 + ε / 14)) : d < d' := by
  linarith [(by nlinarith : 3 * lam * (1 + ε / 14) < 13 * lam)]

private abbrev SteinerIH (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (r b : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, ((x ∈ R ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ R)) → dist x y < dist r b →
    ∃ w : (steinerSpanner R B ε).Walk (.orig x) (.orig y),
      walkWeight (steinerWeight R B ε) w ≤ (2 + ε) * dist x y

private theorem steiner_walk_step_case3 {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hdisj : Disjoint R B) {shift : Bool} {θ : ℝ}
    (hθ : θ ∈ angleSet ε 14) {p i j : ℤ} {s : ℕ} (hp_r : p ∈ multiScaleRange (R ∪ B))
    (hidx : (i, j) ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p))
    (hs : s ∈ ({14, 15} : Finset ℕ)) {r b : EuclideanSpace ℝ (Fin 2)} (hrR : r ∈ R) (hbB : b ∈ B)
    (hrT : r ∈ genTile shift ε θ (scaleFactor 14 p) i j)
    (hbT : b ∈ genTile shift ε θ (scaleFactor 14 p) (i + s) j) (hAct : stAct R B ε shift θ p i j s)
    (h1R : nbrNE R ε shift θ p i j) (h2B : nbrNE B ε shift θ p (i + s) j)
    (h1B : nbrNE B ε shift θ p i j) (h2R : nbrNE R ε shift θ p (i + s) j)
    (hdist_lb : 13 * scaleFactor 14 p ≤ dist r b) (ih : SteinerIH R B ε r b) :
    ∃ w : (steinerSpanner R B ε).Walk (.orig r) (.orig b),
      walkWeight (steinerWeight R B ε) w ≤ (2 + ε) * dist r b := by
  classical
  let lam := scaleFactor 14 p; have hlam : 0 < lam := scaleFactor_pos 14 p
  have hrc := (mem_genTile_iff hlam).mp hrT; have hbc := (mem_genTile_iff hlam).mp hbT
  have hdx_le := rotCW_diff_le_dist θ r b
  let bStar2 := rightmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam i j)) h1B
  let rStar2 := leftmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)) h2R
  have hbStar2_m := mem_filterMem.mp (rightmostIn_mem θ _ h1B)
  have hrStar2_m := mem_filterMem.mp (leftmostIn_mem θ _ h2R)
  have hd1 := dist_genTile_neighborhood_le hε0 hlam hrT hbStar2_m.2
  have hd3 : dist rStar2 b ≤ 2 * lam * (1 + ε / 14) := by
    rw [dist_comm]; exact dist_genTile_neighborhood_le hε0 hlam hbT hrStar2_m.2
  have hbStar2_c := mem_genTileNeighborhood_coords hlam hbStar2_m.2
  have hrStar2_c := mem_genTileNeighborhood_coords hlam hrStar2_m.2
  obtain ⟨hrStar2_x_lo, _⟩ := rotCW_zero_sep14_nbr_bnd hlam hs hrStar2_m.2
  have hdx_hi : (rotCW θ rStar2) 0 - (rotCW θ bStar2) 0 ≤ dist r b + 4 * lam := by
    have h1 : (rotCW θ rStar2) 0 - (rotCW θ b) 0 ≤ 2 * lam := by
      have hs2 : ((i + (s : ℕ) : ℤ) + 1 - ((i + (s : ℕ) : ℤ) - 1) : ℝ) = 2 := by push_cast; ring
      have := mul_le_mul_of_nonneg_right hs2.le hlam.le; linarith [hbc.1, hrStar2_c.2.1]
    have h2 : (rotCW θ r) 0 - (rotCW θ bStar2) 0 ≤ 2 * lam := by linarith [hrc.2.1, hbStar2_c.1]
    linarith
  have hdy3 : |(rotCW θ rStar2) 1 - (rotCW θ bStar2) 1| ≤ 3 * delta ε * lam := by
    have hc1 := hbStar2_c; have hc2 := hrStar2_c
    cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2 <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd2 : dist bStar2 rStar2 ≤ dist r b + (4 + 9 * ε / 14) * lam := by
    linarith [dist_le_of_rotCW_scaled (B := 3) (dx_hi := dist r b + 4 * lam) hε0.le hlam
      (by linarith [hbStar2_c.2.1]) hdx_hi hdy3]
  obtain ⟨P₁, hP₁⟩ := ih (Or.inl ⟨hrR, hbStar2_m.1⟩) (lt_13_two hε1 hlam hdist_lb hd1)
  obtain ⟨P₂, hP₂⟩ := ih (Or.inl ⟨hrStar2_m.1, hbB⟩) (lt_13_two hε1 hlam hdist_lb hd3)
  have hadj : (steinerSpanner R B ε).Adj (.orig bStar2) (.orig rStar2) := by
    refine steinerSpanner_adj_of_mem hε0 hdisj hθ hp_r hidx hs (fun h ↦ Finset.disjoint_left.mp
      hdisj (by dsimp only [bStar2, rStar2] at h; rw [SteinerVertex.orig.inj h]; exact hrStar2_m.1)
      hbStar2_m.1) (mem_steinerPairEdges.mpr (Or.inr ?_))
    rw [steinerPairType2Edges_eq_image_tilePairEdges hAct h1R h1B h2R h2B,
      tilePairEdges_case3_eq hAct h1R h1B h2R h2B]
    exact Finset.mem_image.mpr ⟨s(rStar2, bStar2),
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by simp [Sym2.eq_swap]⟩
  refine ⟨P₁.append (.cons hadj P₂), ?_⟩
  rw [walkWeight_append, walkWeight_cons, steinerWeight_orig_orig]
  have h2pos : 0 ≤ 2 + ε := by linarith
  linarith [mul_le_mul_of_nonneg_left hd1 h2pos, mul_le_mul_of_nonneg_left hd3 h2pos,
    steiner_alg_case3 hε0 hε1 hlam.le, mul_le_mul_of_nonneg_left hdist_lb (by linarith : 0 ≤ 1 + ε)]

private theorem steiner_walk_step_case2R {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hdisj : Disjoint R B) {shift : Bool} {θ : ℝ}
    (hθ : θ ∈ angleSet ε 14) {p i j : ℤ} {s : ℕ} (hp_r : p ∈ multiScaleRange (R ∪ B))
    (hidx : (i, j) ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p))
    (hs : s ∈ ({14, 15} : Finset ℕ)) {r b : EuclideanSpace ℝ (Fin 2)} (hrR : r ∈ R) (hbB : b ∈ B)
    (hrT : r ∈ genTile shift ε θ (scaleFactor 14 p) i j)
    (hbT : b ∈ genTile shift ε θ (scaleFactor 14 p) (i + s) j) (hAct : stAct R B ε shift θ p i j s)
    (h1R : nbrNE R ε shift θ p i j) (h2B : nbrNE B ε shift θ p (i + s) j)
    (h1B : nbrNE B ε shift θ p i j) (h2R : ¬ nbrNE R ε shift θ p (i + s) j)
    (hdist_lb : 13 * scaleFactor 14 p ≤ dist r b) (ih : SteinerIH R B ε r b) :
    ∃ w : (steinerSpanner R B ε).Walk (.orig r) (.orig b),
      walkWeight (steinerWeight R B ε) w ≤ (2 + ε) * dist r b := by
  classical
  let lam := scaleFactor 14 p; have hlam : 0 < lam := scaleFactor_pos 14 p
  have hbc := (mem_genTile_iff hlam).mp hbT
  have hs_le : (14 : ℝ) ≤ (s : ℝ) := by
    rcases (by simpa using hs : s = 14 ∨ s = 15) with rfl | rfl <;> norm_num
  have hbx_lo : (i + 13 : ℝ) * lam ≤ (rotCW θ b) 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le) hbc.1
  have hdx_le := rotCW_diff_le_dist θ r b
  let rStar := rightmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)) h1R
  obtain ⟨bTilde, hbTilde⟩ := h1B; have hbTilde_m := mem_filterMem.mp hbTilde
  have hrStar_m := mem_filterMem.mp (rightmostIn_mem θ _ h1R)
  have hrStar_c := mem_genTileNeighborhood_coords hlam hrStar_m.2
  have hr_rStar : (rotCW θ r) 0 ≤ (rotCW θ rStar) 0 := rightmostIn_spec θ _ h1R
    (mem_filterMem.mpr ⟨hrR, subset_genTileNeighborhood _ _ _ _ _ _ hrT⟩)
  have hd1 := dist_genTile_neighborhood_le hε0 hlam hrT hbTilde_m.2
  have hd2 := dist_genTileNeighborhood_le hε0 hlam hbTilde_m.2 hrStar_m.2
  have hd3 : dist rStar b ≤ dist r b + 2 * ε / 7 * lam := by
    linarith [dist_le_of_rotCW_scaled (B := 2) (dx_hi := dist r b) hε0.le hlam
      (by linarith [hrStar_c.2.1]) (by linarith) (abs_rotCW_one_diff_tile_nbr hlam hbT hrStar_m.2)]
  obtain ⟨P₁, hP₁⟩ := ih (Or.inl ⟨hrR, hbTilde_m.1⟩) (lt_13_two hε1 hlam hdist_lb hd1)
  obtain ⟨P₂, hP₂⟩ := ih (Or.inr ⟨hbTilde_m.1, hrStar_m.1⟩) (lt_13_three hε1 hlam hdist_lb hd2)
  have hadj : (steinerSpanner R B ε).Adj (.orig rStar) (.orig b) := by
    refine steinerSpanner_adj_of_mem hε0 hdisj hθ hp_r hidx hs
      (fun h ↦ Finset.disjoint_left.mp hdisj (SteinerVertex.orig.inj h ▸ hrStar_m.1) hbB)
      (mem_steinerPairEdges.mpr (Or.inl ?_))
    dsimp only [steinerPairType1Edges]
    rw [ite_eq_left hAct, ite_eq_right (fun h ↦ h.2.1 ⟨bTilde, hbTilde⟩),
      ite_eq_right (fun h ↦ h.1 h1R), ite_eq_left
        (Or.inr ⟨h1R, ⟨bTilde, hbTilde⟩, ⟨fun h ↦ absurd h h2R, fun hnB ↦ absurd h2B hnB⟩⟩),
      tilePairEdges_case2_rightB_eq hAct h1R ⟨bTilde, hbTilde⟩ h2R h2B]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (mem_filterMem.mpr ⟨hbB, hbT⟩))
  refine ⟨P₁.append (P₂.append (.cons hadj .nil)), ?_⟩
  rw [walkWeight_append, walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero,
    steinerWeight_orig_orig]
  have h2pos : 0 ≤ 2 + ε := by linarith
  linarith [mul_le_mul_of_nonneg_left hd1 h2pos, mul_le_mul_of_nonneg_left hd2 h2pos,
    steiner_alg_case2 hε0 hε1 hlam.le, mul_le_mul_of_nonneg_left hdist_lb (by linarith : 0 ≤ 1 + ε)]

private theorem steiner_walk_step_case2L {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hdisj : Disjoint R B) {shift : Bool} {θ : ℝ}
    (hθ : θ ∈ angleSet ε 14) {p i j : ℤ} {s : ℕ} (hp_r : p ∈ multiScaleRange (R ∪ B))
    (hidx : (i, j) ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p))
    (hs : s ∈ ({14, 15} : Finset ℕ)) {r b : EuclideanSpace ℝ (Fin 2)} (hrR : r ∈ R) (hbB : b ∈ B)
    (hrT : r ∈ genTile shift ε θ (scaleFactor 14 p) i j)
    (hbT : b ∈ genTile shift ε θ (scaleFactor 14 p) (i + s) j) (hAct : stAct R B ε shift θ p i j s)
    (h1R : nbrNE R ε shift θ p i j) (h2B : nbrNE B ε shift θ p (i + s) j)
    (h1B : ¬ nbrNE B ε shift θ p i j) (h2R : nbrNE R ε shift θ p (i + s) j)
    (hdist_lb : 13 * scaleFactor 14 p ≤ dist r b) (ih : SteinerIH R B ε r b) :
    ∃ w : (steinerSpanner R B ε).Walk (.orig r) (.orig b),
      walkWeight (steinerWeight R B ε) w ≤ (2 + ε) * dist r b := by
  classical
  let lam := scaleFactor 14 p; have hlam : 0 < lam := scaleFactor_pos 14 p
  have hrc := (mem_genTile_iff hlam).mp hrT; have hdx_le := rotCW_diff_le_dist θ r b
  let bStar := leftmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)) h2B
  obtain ⟨rTilde, hrTilde⟩ := h2R; have hrTilde_m := mem_filterMem.mp hrTilde
  have hbStar_m := mem_filterMem.mp (leftmostIn_mem θ _ h2B)
  obtain ⟨hbStar_x_lo, _⟩ := rotCW_zero_sep14_nbr_bnd hlam hs hbStar_m.2
  have hbStar_b : (rotCW θ bStar) 0 ≤ (rotCW θ b) 0 := leftmostIn_spec θ _ h2B
    (mem_filterMem.mpr ⟨hbB, subset_genTileNeighborhood _ _ _ _ _ _ hbT⟩)
  have hd1 : dist r bStar ≤ dist r b + 2 * ε / 7 * lam := by
    linarith [dist_le_of_rotCW_scaled (B := 2) (dx_hi := dist r b) (p₁ := r) (p₂ := bStar)
      hε0.le hlam (by linarith [hrc.2.1, hbStar_x_lo, hlam]) (by linarith)
      (by rw [abs_sub_comm]; exact abs_rotCW_one_diff_tile_nbr hlam hrT hbStar_m.2)]
  have hd2 := dist_genTileNeighborhood_le hε0 hlam hbStar_m.2 hrTilde_m.2
  have hd3 : dist rTilde b ≤ 2 * lam * (1 + ε / 14) := by
    rw [dist_comm]; exact dist_genTile_neighborhood_le hε0 hlam hbT hrTilde_m.2
  obtain ⟨P₁, hP₁⟩ := ih (Or.inr ⟨hbStar_m.1, hrTilde_m.1⟩) (lt_13_three hε1 hlam hdist_lb hd2)
  obtain ⟨P₂, hP₂⟩ := ih (Or.inl ⟨hrTilde_m.1, hbB⟩) (lt_13_two hε1 hlam hdist_lb hd3)
  have hadj : (steinerSpanner R B ε).Adj (.orig r) (.orig bStar) := by
    refine steinerSpanner_adj_of_mem hε0 hdisj hθ hp_r hidx hs
      (fun h ↦ Finset.disjoint_left.mp hdisj hrR (SteinerVertex.orig.inj h ▸ hbStar_m.1))
      (mem_steinerPairEdges.mpr (Or.inl ?_))
    dsimp only [steinerPairType1Edges]
    rw [ite_eq_left hAct, ite_eq_right (fun h ↦ h.2.2.1 ⟨rTilde, hrTilde⟩),
      ite_eq_right (fun h ↦ h.1 h1R), ite_eq_left (Or.inl ⟨⟨fun _ ↦ h1B, fun _ ↦ h1R⟩,
        ⟨rTilde, hrTilde⟩, h2B⟩), tilePairEdges_case2_leftR_eq hAct h1R h1B ⟨rTilde, hrTilde⟩ h2B,
      Sym2.eq_swap]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (mem_filterMem.mpr ⟨hrR, hrT⟩))
  refine ⟨.cons hadj (P₁.append P₂), ?_⟩
  rw [walkWeight_cons, walkWeight_append, steinerWeight_orig_orig]
  have h2pos : 0 ≤ 2 + ε := by linarith
  linarith [mul_le_mul_of_nonneg_left hd2 h2pos, mul_le_mul_of_nonneg_left hd3 h2pos,
    steiner_alg_case2 hε0 hε1 hlam.le, mul_le_mul_of_nonneg_left hdist_lb (by linarith : 0 ≤ 1 + ε)]

private theorem steiner_walk_step {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hdisj : Disjoint R B)
    {r b : EuclideanSpace ℝ (Fin 2)} (hrR : r ∈ R) (hbB : b ∈ B) (ih : SteinerIH R B ε r b) :
    ∃ w : (steinerSpanner R B ε).Walk (.orig r) (.orig b),
      walkWeight (steinerWeight R B ε) w ≤ (2 + ε) * dist r b := by
  classical
  have hrb_ne : r ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hrR (h ▸ hbB)
  obtain ⟨θ, hθ, p, i, j, s, hs_or, htiles⟩ :=
    spacing_lemma hε0 hε1 (by norm_num : 1 ≤ 14) (by norm_num : 14 ≤ 14) hrb_ne
  have hs : s ∈ ({14, 15} : Finset ℕ) := by rcases hs_or with rfl | rfl <;> simp
  have hshift_ex : ∃ shift : Bool, r ∈ genTile shift ε θ (scaleFactor 14 p) i j ∧
      b ∈ genTile shift ε θ (scaleFactor 14 p) (i + s) j := by
    rcases htiles with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨false, h1, h2⟩; exact ⟨true, h1, h2⟩]
  obtain ⟨shift, hrT, hbT⟩ := hshift_ex
  let lam := scaleFactor 14 p; have hlam : 0 < lam := scaleFactor_pos 14 p
  have hrM : r ∈ multiTilePts (R ∪ B) ε shift θ lam i j := mem_multiTilePts_iff.mpr
    ⟨Finset.mem_union_left B hrR, hrT⟩
  have hbM : b ∈ multiTilePts (R ∪ B) ε shift θ lam (i + s) j := mem_multiTilePts_iff.mpr
    ⟨Finset.mem_union_right R hbB, hbT⟩
  have hp_r := mem_multiScaleRange_of_separated hε0 hε1 hs hrM hbM
  have hidx := (mem_multiActiveIdxs_iff hε0 hlam).mpr ⟨r, hrM⟩
  have h1R : nbrNE R ε shift θ p i j :=
    ⟨r, mem_filterMem.mpr ⟨hrR, subset_genTileNeighborhood _ _ _ _ _ _ hrT⟩⟩
  have h2B : nbrNE B ε shift θ p (i + s) j :=
    ⟨b, mem_filterMem.mpr ⟨hbB, subset_genTileNeighborhood _ _ _ _ _ _ hbT⟩⟩
  have hAct := active_of_mem_genTiles (mem_filterMem.mpr ⟨hrR, hrT⟩) (mem_filterMem.mpr ⟨hbB, hbT⟩)
  have hdist_lb : 13 * lam ≤ dist r b := le_dist_multiTile_sep14 hlam hs hrT hbT
  by_cases h1B : nbrNE B ε shift θ p i j <;> by_cases h2R : nbrNE R ε shift θ p (i + s) j
  · exact steiner_walk_step_case3 hε0 hε1 hdisj hθ hp_r hidx hs hrR hbB hrT hbT hAct h1R h2B
      h1B h2R hdist_lb ih
  · exact steiner_walk_step_case2R hε0 hε1 hdisj hθ hp_r hidx hs hrR hbB hrT hbT hAct h1R h2B
      h1B h2R hdist_lb ih
  · exact steiner_walk_step_case2L hε0 hε1 hdisj hθ hp_r hidx hs hrR hbB hrT hbT hAct h1R h2B
      h1B h2R hdist_lb ih
  · have hrc := (mem_genTile_iff hlam).mp hrT; have hdx_le := rotCW_diff_le_dist θ r b
    let rHat : SteinerVertex := .steiner true θ shift p i j s
    let bHat : SteinerVertex := .steiner false θ shift p i j s
    let rStar := rightmostIn θ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)) h1R
    let bStar := leftmostIn θ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)) h2B
    have hrStarN := (mem_filterMem.mp (rightmostIn_mem θ _ h1R)).2
    have hbStarN := (mem_filterMem.mp (leftmostIn_mem θ _ h2B)).2
    have hrStar_c := mem_genTileNeighborhood_coords hlam hrStarN
    obtain ⟨hbStar_x_lo, _⟩ := rotCW_zero_sep14_nbr_bnd hlam hs hbStarN
    have hbStar_b : (rotCW θ bStar) 0 ≤ (rotCW θ b) 0 := leftmostIn_spec θ _ h2B
      (mem_filterMem.mpr ⟨hbB, subset_genTileNeighborhood _ _ _ _ _ _ hbT⟩)
    have hr_rStar : (rotCW θ r) 0 ≤ (rotCW θ rStar) 0 := rightmostIn_spec θ _ h1R
      (mem_filterMem.mpr ⟨hrR, subset_genTileNeighborhood _ _ _ _ _ _ hrT⟩)
    have hd1 : dist r bStar ≤ dist r b + 2 * ε / 7 * lam := by
      linarith [dist_le_of_rotCW_scaled (B := 2) (dx_hi := dist r b) (p₁ := r) (p₂ := bStar)
        hε0.le hlam (by linarith [hrc.2.1, hbStar_x_lo, hlam]) (by linarith)
        (by rw [abs_sub_comm]; exact abs_rotCW_one_diff_tile_nbr hlam hrT hbStarN)]
    have hd2 : dist rStar b ≤ dist r b + 2 * ε / 7 * lam := by
      linarith [dist_le_of_rotCW_scaled (B := 2) (dx_hi := dist r b) (p₁ := rStar) (p₂ := b)
        hε0.le hlam (by linarith [hrStar_c.2.1, hr_rStar, hlam]) (by linarith)
        (abs_rotCW_one_diff_tile_nbr hlam hbT hrStarN)]
    have hmem_t1 : ∀ e, e ∈ ({s(rHat, bHat)} ∪ ((filterMem R (· ∈ genTile shift ε θ lam i j)).image
        fun x ↦ s(.orig x, bHat)) ∪ ((filterMem B (· ∈ genTile shift ε θ lam (i + s) j)).image
        fun y ↦ s(.orig y, rHat))) → e ∈ steinerPairEdges R B ε shift θ p i j s := fun e he ↦ by
      refine mem_steinerPairEdges.mpr (Or.inl ?_); dsimp only [steinerPairType1Edges]
      rwa [ite_eq_left hAct, ite_eq_left ⟨h1R, h1B, h2R, h2B⟩]
    refine ⟨.cons (steinerSpanner_adj_of_mem hε0 hdisj hθ hp_r hidx hs (by simp [bHat])
      (hmem_t1 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (mem_filterMem.mpr ⟨hrR, hrT⟩))))))
      (.cons (steinerSpanner_adj_of_mem hε0 hdisj hθ hp_r hidx hs (by simp [rHat, bHat])
        (hmem_t1 _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_singleton.mpr Sym2.eq_swap)))))
        (.cons (steinerSpanner_adj_of_mem hε0 hdisj hθ hp_r hidx hs (by simp [rHat]) (hmem_t1 _
          (Finset.mem_union_right _ (Sym2.eq_swap ▸ Finset.mem_image_of_mem _ (mem_filterMem.mpr
            ⟨hbB, hbT⟩))))) .nil)), ?_⟩
    rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_nil, add_zero,
      steinerWeight_orig_bHat_case1a h1R h1B h2R h2B, steinerWeight_symm R B ε bHat rHat,
      steinerWeight_steiner_pair, max_eq_right (by positivity), steinerWeight_symm R B ε rHat
      (.orig b), steinerWeight_orig_rHat_case1a h1R h1B h2R h2B, dist_comm b rStar]
    have hε_lam : ε * lam ≤ ε * dist r b := mul_le_mul_of_nonneg_left
      (by linarith [hdist_lb, hlam] : lam ≤ dist r b) hε0.le
    linarith

private theorem card_pairFilter_lt14 {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y r b : EuclideanSpace ℝ (Fin 2)} (hxR : x ∈ R) (hyB : y ∈ B) (hlt : dist x y < dist r b) :
    (filterMem (R ×ˢ B) (fun q ↦ dist q.1 q.2 < dist x y)).card <
      (filterMem (R ×ˢ B) (fun q ↦ dist q.1 q.2 < dist r b)).card :=
  Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun _ hq ↦
    let ⟨hqRB, hqlt⟩ := mem_filterMem.mp hq; mem_filterMem.mpr ⟨hqRB, lt_trans hqlt hlt⟩) |>.mpr
    ⟨(x, y), mem_filterMem.mpr ⟨Finset.mem_product.mpr ⟨hxR, hyB⟩, hlt⟩,
      fun h ↦ lt_irrefl _ (mem_filterMem.mp h).2⟩)

private theorem steiner_walk_exists {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hdisj : Disjoint R B) :
    ∀ m : ℕ, ∀ r ∈ R, ∀ b ∈ B,
      (filterMem (R ×ˢ B) (fun q ↦ dist q.1 q.2 < dist r b)).card ≤ m →
      ∃ w : (steinerSpanner R B ε).Walk (.orig r) (.orig b),
        walkWeight (steinerWeight R B ε) w ≤ (2 + ε) * dist r b := by
  intro m; induction m with
  | zero =>
    intro r hrR b hbB hm; refine steiner_walk_step hε0 hε1 hdisj hrR hbB fun x y hxy hlt ↦ ?_
    exfalso; rcases hxy with ⟨hxR, hyB⟩ | ⟨hxB, hyR⟩
    · have := card_pairFilter_lt14 hxR hyB hlt; omega
    · have := card_pairFilter_lt14 hyR hxB (by simpa [dist_comm] using hlt); omega
  | succ k ih_k =>
    intro r hrR b hbB hm; refine steiner_walk_step hε0 hε1 hdisj hrR hbB fun x y hxy hlt ↦ ?_
    rcases hxy with ⟨hxR, hyB⟩ | ⟨hxB, hyR⟩
    · have := card_pairFilter_lt14 hxR hyB hlt; exact ih_k x hxR y hyB (by omega)
    · have := card_pairFilter_lt14 hyR hxB (by simpa [dist_comm] using hlt)
      obtain ⟨w, hw⟩ := ih_k y hyR x hxB (by omega)
      refine ⟨w.reverse, ?_⟩; rw [walkWeight_reverse _ (steinerWeight_symm R B ε), dist_comm]
      exact hw

/-- Main verification theorem: `(steinerSpanner R B ε, steinerWeight R B ε)` is a bichromatic
Steiner `(2 + ε)`-spanner of `bipartitePointGraph R B` for `0 < ε < 1` and disjoint `R, B`. -/
theorem steinerSpanner_isBipartiteSteinerSpanner
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hdisj : Disjoint R B) :
    IsBipartiteSteinerSpanner R B (steinerSpanner R B ε) (steinerWeight R B ε)
      steinerEmbed (steinerRhat R B ε) (steinerBhat R B ε) (2 + ε) := by
  obtain ⟨hbip1, hbip2, hbip3, hbip4⟩ := steinerSpanner_isBipartite hdisj ε
  refine ⟨hbip1, hbip2, hbip3, hbip4, steinerWeight_nonneg R B ε, steinerWeight_symm R B ε,
    fun a b ha hb p ↦
      steinerSpanner_noncontracting hε0 hdisj (by simpa using ha) (by simpa using hb) p, ?_⟩
  have hadj_bound : ∀ ⦃u v : EuclideanSpace ℝ (Fin 2)⦄, (bipartitePointGraph R B).Adj u v →
      ∃ p : (steinerSpanner R B ε).Walk (steinerEmbed u) (steinerEmbed v),
        walkWeight (steinerWeight R B ε) p ≤ (2 + ε) * dist u v := by
    intro u v huv; rw [bipartitePointGraph_adj] at huv
    rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
    · exact steiner_walk_exists hε0 hε1 hdisj _ u huR v hvB le_rfl
    · obtain ⟨w, hw⟩ := steiner_walk_exists hε0 hε1 hdisj _ v hvR u huB le_rfl
      refine ⟨w.reverse, ?_⟩; simp only [steinerEmbed_apply]
      rw [walkWeight_reverse _ (steinerWeight_symm R B ε), dist_comm]; exact hw
  intro a b ha hb q; induction q with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a m b hadj q' ih =>
    have hm : m ∈ (R : Set (EuclideanSpace ℝ (Fin 2))) ∪ (B : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [bipartitePointGraph_adj] at hadj
      rcases hadj.2 with ⟨_, hmB⟩ | ⟨_, hmR⟩ <;> [exact Or.inr hmB; exact Or.inl hmR]
    obtain ⟨p₁, hp₁⟩ := hadj_bound hadj; obtain ⟨p₂, hp₂⟩ := ih hm hb
    refine ⟨p₁.append p₂, ?_⟩; rw [walkWeight_append, walkWeight_cons]; linarith

end SteinerStretch

section LiteralCounterexample

private theorem int_mem_zero_one_of_abs_lt12 {k : ℤ} {x lam : ℝ} (hlam : 0 < lam)
    (hx0 : (k - 1 : ℝ) * lam ≤ x) (hx1 : x ≤ (k : ℝ) * lam)
    (hlo : -lam < x) (hhi : x < lam) : k = 0 ∨ k = 1 := by
  have hk_le : k - 1 < 1 := Int.cast_lt.mp (by
    push_cast; exact lt_of_mul_lt_mul_right (by linarith) hlam.le : ((k - 1 : ℤ) : ℝ) < (1 : ℤ))
  have hk_ge : -1 < k := Int.cast_lt.mp (by
    push_cast; exact lt_of_mul_lt_mul_right (by linarith) hlam.le : ((-1 : ℤ) : ℝ) < (k : ℝ))
  omega

private theorem abs_rotCW_mkR2_zero_le12 (θ x : ℝ) : |(rotCW θ (mkR2 x 0)) 0| ≤ |x| := by
  have h1 : |(rotCW θ (mkR2 x 0)) 0| ≤ ‖rotCW θ (mkR2 x 0)‖ := abs_le.mpr (abs_le_of_sq_le_sq'
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg ((rotCW θ (mkR2 x 0)) 1)]) (norm_nonneg _))
  rw [norm_rotCW] at h1
  have h2 : ‖mkR2 x 0‖ = |x| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  linarith

private theorem counterexample_pair_absurd12 {θ : ℝ} {p i : ℤ} {u v : EuclideanSpace ℝ (Fin 2)}
    (hu0 : (i - 1 : ℝ) * scaleFactor 12 p ≤ (rotCW θ u) 0)
    (hu1 : (rotCW θ u) 0 ≤ (i : ℝ) * scaleFactor 12 p)
    (hv0 : ((i + (13 : ℕ) : ℤ) - 1 : ℝ) * scaleFactor 12 p ≤ (rotCW θ v) 0)
    (hv1 : (rotCW θ v) 0 ≤ ((i + (13 : ℕ) : ℤ) : ℝ) * scaleFactor 12 p)
    (hdy : |(rotCW θ v) 1 - (rotCW θ u) 1| ≤ delta (7 / 100) * scaleFactor 12 p)
    (huv : (u = mkR2 (1 / 10000) 0 ∧ v = mkR2 (1201 / 100) 0) ∨
      (u = mkR2 (1201 / 100) 0 ∧ v = mkR2 (1 / 10000) 0)) : False := by
  let lam := scaleFactor 12 p; have hlam_pos : 0 < lam := scaleFactor_pos 12 p
  have hdx_lo : 12 * lam ≤ (rotCW θ v) 0 - (rotCW θ u) 0 := by
    rw [show ((i + (13 : ℕ) : ℤ) - 1 : ℝ) = (i : ℝ) + 12 by push_cast; ring] at hv0; linarith
  have hdx_hi : (rotCW θ v) 0 - (rotCW θ u) 0 ≤ 14 * lam := by
    rw [show ((i + (13 : ℕ) : ℤ) : ℝ) = (i - 1 : ℝ) + 14 by push_cast; ring] at hv1; linarith
  have hdist_sq : ((rotCW θ v) 0 - (rotCW θ u) 0) ^ 2 +
      ((rotCW θ v) 1 - (rotCW θ u) 1) ^ 2 = (120099 / 10000 : ℝ) ^ 2 := by
    rw [show ((rotCW θ v) 0 - (rotCW θ u) 0) ^ 2 + ((rotCW θ v) 1 - (rotCW θ u) 1) ^ 2 =
        dist u v ^ 2 by rw [dist_sq_eq_rotCW_steiner θ u v]; ring]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> · rw [dist_sq_eq_rotCW_steiner 0]; norm_num
  have hpow14 := scaleBase_pow_add_two 12; have hbase_pos := scaleBase_pos 12
  rcases le_or_gt 1 p with hp1 | hp0
  · have hlam_ge : scaleBase 12 ≤ lam := by
      have h1 := scaleFactor_mono (μ := 12) hp1; rwa [scaleFactor_zpow, zpow_one] at h1
    have hlt_base : (120099 / 120000 : ℝ) < scaleBase 12 :=
      lt_of_pow_lt_pow_left₀ 14 hbase_pos.le (by rw [hpow14]; norm_num)
    have hdx_abs : (rotCW θ v) 0 - (rotCW θ u) 0 ≤ 120099 / 10000 := (abs_le_of_sq_le_sq'
      (by linarith [sq_nonneg ((rotCW θ v) 1 - (rotCW θ u) 1)]) (by norm_num)).2
    linarith
  · rcases le_or_gt p (-2) with hp_neg2 | hp_gt2
    · have hlam_le := scaleFactor_mono (μ := 12) hp_neg2; rw [scaleFactor_zpow] at hlam_le
      have hlam_sq : lam ^ 2 ≤ (scaleBase 12 ^ 4)⁻¹ := by
        have h1 : lam ^ 2 ≤ (scaleBase 12 ^ (-2 : ℤ)) ^ 2 :=
          sq_le_sq' (by linarith [zpow_pos hbase_pos (-2)]) hlam_le
        rwa [← zpow_natCast (scaleBase 12 ^ (-2 : ℤ)) 2, ← zpow_mul,
          show (-2 : ℤ) * (2 : ℕ) = -(4 : ℕ) by ring, zpow_neg, zpow_natCast] at h1
      have hdy_sq : ((rotCW θ v) 1 - (rotCW θ u) 1) ^ 2 ≤ (1 / 100) * lam ^ 2 := by
        have h1 := sq_le_sq' (abs_le.mp hdy).1 (abs_le.mp hdy).2
        rw [mul_pow, sq_delta (by norm_num)] at h1; norm_num at h1; exact h1
      have hdx_sq : ((rotCW θ v) 0 - (rotCW θ u) 0) ^ 2 ≤ 196 * lam ^ 2 := by
        have h1 := sq_le_sq' (by linarith) hdx_hi; linarith
      have hpow_le := pow_le_pow_left₀ (by positivity)
        (by linarith : (120099 / 10000 : ℝ) ^ 2 ≤ (19601 / 100 : ℝ) * (scaleBase 12 ^ 4)⁻¹) 7
      rw [mul_pow, inv_pow, ← pow_mul (scaleBase 12) 4 7,
        show 4 * 7 = (12 + 2) * 2 by ring, pow_mul (scaleBase 12) (12 + 2) 2, hpow14] at hpow_le
      norm_num at hpow_le
    · have hp_ge : (-1 : ℤ) ≤ p := by omega
      have hlam_ge : (scaleBase 12)⁻¹ ≤ lam := by
        have h1 := scaleFactor_mono (μ := 12) hp_ge; rwa [scaleFactor_zpow, zpow_neg_one] at h1
      have hinv1 : (1 / 10000 : ℝ) < lam := by
        linarith [(inv_lt_inv₀ (by norm_num) hbase_pos).mpr
          (lt_of_pow_lt_pow_left₀ 14 (by norm_num) (by rw [hpow14]; norm_num) :
            scaleBase 12 < 10000)]
      have hinv2 : (1201 / 100 : ℝ) < 13 * lam := by
        have hlt : scaleBase 12 < 1300 / 1201 := lt_of_pow_lt_pow_left₀ 14 (by positivity)
          (by rw [← show (12 + 2 : ℕ) = 14 from rfl, hpow14]; norm_num)
        linarith [(lt_mul_inv_iff₀ hbase_pos).mpr
          (by linarith : (1201 / 100 : ℝ) * scaleBase 12 < 13)]
      have ha_norm : |(rotCW θ (mkR2 (1 / 10000) 0)) 0| ≤ 1 / 10000 := by
        simpa [abs_of_pos] using abs_rotCW_mkR2_zero_le12 θ (1 / 10000)
      have hb_norm : |(rotCW θ (mkR2 (1201 / 100) 0)) 0| ≤ 1201 / 100 := by
        simpa [abs_of_pos] using abs_rotCW_mkR2_zero_le12 θ (1201 / 100)
      have hba_eq : (rotCW θ (mkR2 (1201 / 100) 0)) 0 =
          120100 * (rotCW θ (mkR2 (1 / 10000) 0)) 0 := by
        have hb_smul : mkR2 (1201 / 100) 0 = (120100 : ℝ) • mkR2 (1 / 10000) 0 := by
          apply ext_R2 <;> norm_num
        rw [hb_smul, rotCW_smul, PiLp.smul_apply, smul_eq_mul]
      have ha_lo : -lam < (rotCW θ (mkR2 (1 / 10000) 0)) 0 := by linarith [(abs_le.mp ha_norm).1]
      have ha_hi : (rotCW θ (mkR2 (1 / 10000) 0)) 0 < lam := by linarith [(abs_le.mp ha_norm).2]
      have hb_lo : -(13 * lam) < (rotCW θ (mkR2 (1201 / 100) 0)) 0 := by
        linarith [(abs_le.mp hb_norm).1]
      have hb_hi : (rotCW θ (mkR2 (1201 / 100) 0)) 0 < 13 * lam := by
        linarith [(abs_le.mp hb_norm).2]
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases int_mem_zero_one_of_abs_lt12 hlam_pos hu0 hu1 ha_lo ha_hi with hi0 | hi1
        · rw [hi0] at hu1 hv0; norm_num at hu1 hv0; linarith
        · rw [hi1] at hv0; norm_num at hv0; linarith
      · have hcast1 : ((i + (13 : ℕ) : ℤ) - 1 : ℝ) = ((i + 13 : ℤ) - 1 : ℝ) := by push_cast; ring
        have hcast2 : ((i + (13 : ℕ) : ℤ) : ℝ) = ((i + 13 : ℤ) : ℝ) := by push_cast; ring
        rw [hcast1] at hv0; rw [hcast2] at hv1
        rcases int_mem_zero_one_of_abs_lt12 hlam_pos hv0 hv1 ha_lo ha_hi with hi0 | hi1
        · rw [show i = -13 from by omega] at hu1; norm_num at hu1; linarith
        · rw [show i = -12 from by omega] at hu1 hv0; norm_num at hu1 hv0; linarith

/-- Literal-offset counterexample for `ssec:SteinerUB` at `μ = 12`: no `(shift, θ, p, i, j)`
makes both `genTile shift ε θ (scaleFactor 12 p) i j` and `(i + 13) j` nonempty on
`R = {mkR2 (1/10000) 0}` and `B = {mkR2 (1201/100) 0}`, and `(23 : ℝ) > (2 + 1 / 20) * 11`
explains Case 3 at `s = 12`. -/
theorem literal_steiner_spanner_counterexample :
    let ε : ℝ := 7 / 100
    let a : EuclideanSpace ℝ (Fin 2) := mkR2 (1 / 10000) 0
    let b : EuclideanSpace ℝ (Fin 2) := mkR2 (1201 / 100) 0
    let R : Finset (EuclideanSpace ℝ (Fin 2)) := {a}
    let B : Finset (EuclideanSpace ℝ (Fin 2)) := {b}
    a ≠ b ∧
      (¬ ∃ (shift : Bool) (θ : ℝ) (p i j : ℤ),
        (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 12 p) i j)).Nonempty ∧
        (filterMem (R ∪ B)
          (· ∈ genTile shift ε θ (scaleFactor 12 p) (i + 13) j)).Nonempty) ∧
      (23 : ℝ) > (2 + 1 / 20) * 11 := by
  dsimp only; refine ⟨?_, ?_, by norm_num⟩
  · intro h; have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; norm_num at h0
  · rintro ⟨shift, θ, p, i, j, ⟨x, hx⟩, ⟨y, hy⟩⟩
    rw [mem_filterMem, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hx hy
    have hlam := scaleFactor_pos 12 p
    have hxc := (mem_genTile_iff hlam).mp hx.2; have hyc := (mem_genTile_iff hlam).mp hy.2
    have hxy_ne : x ≠ y := by
      rintro rfl
      have hcast : ((i + 13 : ℤ) - 1 : ℝ) = (i : ℝ) + 12 := by push_cast; ring
      rw [hcast] at hyc; linarith [hxc.2.1, hyc.1]
    have hdy : |(rotCW θ y) 1 - (rotCW θ x) 1| ≤ delta (7 / 100) * scaleFactor 12 p := by
      cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxc hyc <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hxy_pair : (x = mkR2 (1 / 10000) 0 ∧ y = mkR2 (1201 / 100) 0) ∨
        (x = mkR2 (1201 / 100) 0 ∧ y = mkR2 (1 / 10000) 0) := by
      rcases hx.1 with rfl | rfl <;> rcases hy.1 with rfl | rfl <;>
        [exact absurd rfl hxy_ne; exact Or.inl ⟨rfl, rfl⟩;
         exact Or.inr ⟨rfl, rfl⟩; exact absurd rfl hxy_ne]
    exact counterexample_pair_absurd12 hxc.1 hxc.2.1 (by simpa using hyc.1) (by simpa using hyc.2.1)
      hdy hxy_pair

end LiteralCounterexample

end Papers.arxiv_2607_10062

end
