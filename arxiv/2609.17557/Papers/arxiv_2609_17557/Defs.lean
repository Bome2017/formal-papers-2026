module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Lecomte, "An improved lower bound
   for the blowup defective chromatic separation constant", arXiv:2609.17557,
   https://arxiv.org/abs/2609.17557. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
public import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Finset.Sort

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Norin–Steiner Lift, List Colouring Fusion, and Blowup Separation Constants

General definitions and parameter-transfer lemmas for Lecomte's formalization of the blowup
defective-chromatic separation constants (`arXiv:2609.17557`, Sections 1–3), proved under
standard Lean axioms:

- **Color-degree bound**: `HasColorDegreeLe` and its equivalence with bounded maximum degree on
  every monochromatic-list induced subgraph (`hasColorDegreeLe_iff_maxDegree_induce_le`).
- **Norin–Steiner lift graph**: `liftGraph G L` on `V ⊕ C`, its decidable adjacency instance, and
  exact edge count (`liftGraph_card_edgeFinset`).
- **Colour fusion (Remark 1)**: unique colouring pullback (`unique_coloring_pullback_of_fusion`)
  and descent of non-list-colourability (`not_hasListColoring_of_fusion`).
- **Lift chromatic & defective-chromatic bounds**: lower bound from non-list-colourability
  (`liftGraph_chromaticNumber_ge_of_not_hasListColoring`), upper bound from punctured
  list-colourability (`liftGraph_colorable_of_punctured_hasListColoring`), explicit `d`-improper
  colouring of `(liftGraph G L) ⊠ K_{d+1}` (`liftGraph_strongProd_isImproperColoring`), and
  exact value `χᵈ((liftGraph G L) ⊠ K_{d+1}) = |C|`
  (`liftGraph_strongProd_improperChromaticNumber_eq`).
- **Separation constants `C_d` and `C^\star`**: `blowupChromaticRatio`, `blowupSeparationConst`,
  `blowupDefectiveSeparationConst`, finiteness (`blowupSeparationConst_le_add_one`,
  `blowupSeparationConst_ne_top`), and finite-graph witness lower bounds.
-/

public section

namespace Papers.arxiv_2609_17557

open SimpleGraph
open scoped Finset ENNReal

/-! ### 1. Color-Degree Bound -/

section ColorDegree

/-- A list assignment `L : V → Finset C` on `G` has *color-degree at most `d`* if for every
color `c` and vertex `v` with `c ∈ L v`, the set of neighbors `w` of `v` with `c ∈ L w` is
finite of cardinality at most `d`. -/
def HasColorDegreeLe {V C : Type*} (G : SimpleGraph V) (L : V → Finset C) (d : ℕ) : Prop :=
  ∀ c : C, ∀ v : V, c ∈ L v →
    ({w : V | G.Adj v w ∧ c ∈ L w}).Finite ∧ ({w : V | G.Adj v w ∧ c ∈ L w}).ncard ≤ d

/-- Definitional expansion of `HasColorDegreeLe`. -/
lemma hasColorDegreeLe_def {V C : Type*} (G : SimpleGraph V) (L : V → Finset C) (d : ℕ) :
    HasColorDegreeLe G L d = ∀ c : C, ∀ v : V, c ∈ L v →
      ({w : V | G.Adj v w ∧ c ∈ L w}).Finite ∧ ({w : V | G.Adj v w ∧ c ∈ L w}).ncard ≤ d := by
  rfl

/-- Logical characterization of `HasColorDegreeLe`. -/
@[simp, grind =]
theorem hasColorDegreeLe_iff {V C : Type*} {G : SimpleGraph V} {L : V → Finset C} {d : ℕ} :
    HasColorDegreeLe G L d ↔ ∀ c : C, ∀ v : V, c ∈ L v →
      ({w : V | G.Adj v w ∧ c ∈ L w}).Finite ∧ ({w : V | G.Adj v w ∧ c ∈ L w}).ncard ≤ d :=
  Iff.rfl

/-- On finite graphs, `HasColorDegreeLe G L d` reduces to the cardinality bound alone. -/
theorem hasColorDegreeLe_iff_ncard_le {V C : Type*} [Finite V] {G : SimpleGraph V}
    {L : V → Finset C} {d : ℕ} :
    HasColorDegreeLe G L d ↔
      ∀ c : C, ∀ v : V, c ∈ L v → ({w : V | G.Adj v w ∧ c ∈ L w}).ncard ≤ d := by
  rw [hasColorDegreeLe_iff]
  exact forall₃_congr fun _ _ _ ↦ and_iff_right (Set.toFinite _)

private lemma degree_induce_colorMem_eq_ncard {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) {c : C}
    (u : {v : V | c ∈ L v}) :
    (G.induce {v : V | c ∈ L v}).degree u = ({w : V | G.Adj u.1 w ∧ c ∈ L w}).ncard := by
  have himg : Subtype.val '' (G.induce {v : V | c ∈ L v}).neighborSet u =
      {w : V | G.Adj u.1 w ∧ c ∈ L w} := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hw, hadj, rfl⟩ ↦ ⟨hadj, hw⟩, fun ⟨hadj, hw⟩ ↦ ⟨w, hw, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
    ← (G.induce {v : V | c ∈ L v}).card_neighborFinset_eq_degree u, ← Set.ncard_coe_finset,
    coe_neighborFinset]

/-- On finite `V`, `HasColorDegreeLe G L d` holds iff for every color `c`, the subgraph induced
by `{v : V | c ∈ L v}` has maximum degree at most `d`. -/
theorem hasColorDegreeLe_iff_maxDegree_induce_le {V C : Type*} [Fintype V] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C} {d : ℕ} :
    HasColorDegreeLe G L d ↔ ∀ c : C, (G.induce {v : V | c ∈ L v}).maxDegree ≤ d := by
  rw [hasColorDegreeLe_iff_ncard_le]
  refine ⟨fun h c ↦ (G.induce {v : V | c ∈ L v}).maxDegree_le_of_forall_degree_le d fun u ↦ ?_,
    fun h c v hv ↦ ?_⟩
  · rw [degree_induce_colorMem_eq_ncard]
    exact h c u.1 u.2
  · have hvle := ((G.induce {x : V | c ∈ L x}).degree_le_maxDegree ⟨v, hv⟩).trans (h c)
    rwa [degree_induce_colorMem_eq_ncard] at hvle

end ColorDegree

/-! ### 2. Norin–Steiner Lift Graph -/

section LiftGraph

/-- The *Norin–Steiner lift* `liftGraph G L` on `V ⊕ C`: `V` induces `G`, `C` induces a clique
`K_{|C|}`, and `v : V` is adjacent to `c : C` iff `c ∉ L v`. -/
def liftGraph {V C : Type*} (G : SimpleGraph V) (L : V → Finset C) : SimpleGraph (V ⊕ C) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr c, Sum.inr c' => c ≠ c'
    | Sum.inl v, Sum.inr c => c ∉ L v
    | Sum.inr c, Sum.inl v => c ∉ L v
  symm.symm
    | Sum.inl _, Sum.inl _ => G.adj_symm
    | Sum.inr _, Sum.inr _ => Ne.symm
    | Sum.inl _, Sum.inr _ => id
    | Sum.inr _, Sum.inl _ => id
  loopless.irrefl
    | Sum.inl v => G.loopless.irrefl v
    | Sum.inr _ => fun h ↦ h rfl

/-- Definitional expansion of adjacency in `liftGraph`. -/
lemma liftGraph_def {V C : Type*} (G : SimpleGraph V) (L : V → Finset C) (x y : V ⊕ C) :
    (liftGraph G L).Adj x y = match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr c, Sum.inr c' => c ≠ c'
      | Sum.inl v, Sum.inr c => c ∉ L v
      | Sum.inr c, Sum.inl v => c ∉ L v := by
  rfl

/-- Logical characterization of adjacency in `liftGraph`. -/
@[simp, grind =]
theorem liftGraph_adj {V C : Type*} {G : SimpleGraph V} {L : V → Finset C} {x y : V ⊕ C} :
    (liftGraph G L).Adj x y ↔ match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr c, Sum.inr c' => c ≠ c'
      | Sum.inl v, Sum.inr c => c ∉ L v
      | Sum.inr c, Sum.inl v => c ∉ L v :=
  Iff.rfl

/-- Adjacency between base vertices in `liftGraph G L` coincides with adjacency in `G`. -/
theorem liftGraph_inl_inl {V C : Type*} {G : SimpleGraph V} {L : V → Finset C} {u v : V} :
    (liftGraph G L).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v :=
  Iff.rfl

/-- Color vertices in `liftGraph G L` form a clique. -/
theorem liftGraph_inr_inr {V C : Type*} {G : SimpleGraph V} {L : V → Finset C} {c c' : C} :
    (liftGraph G L).Adj (Sum.inr c) (Sum.inr c') ↔ c ≠ c' :=
  Iff.rfl

/-- A base vertex `v` is adjacent to a color vertex `c` iff `c ∉ L v`. -/
theorem liftGraph_inl_inr {V C : Type*} {G : SimpleGraph V} {L : V → Finset C} {v : V} {c : C} :
    (liftGraph G L).Adj (Sum.inl v) (Sum.inr c) ↔ c ∉ L v :=
  Iff.rfl

/-- A color vertex `c` is adjacent to a base vertex `v` iff `c ∉ L v`. -/
theorem liftGraph_inr_inl {V C : Type*} {G : SimpleGraph V} {L : V → Finset C} {c : C} {v : V} :
    (liftGraph G L).Adj (Sum.inr c) (Sum.inl v) ↔ c ∉ L v :=
  Iff.rfl

/-- Decidable adjacency on `liftGraph G L` from `[DecidableEq C]` and `[DecidableRel G.Adj]`. -/
instance instDecidableRelLiftGraphAdj {V C : Type*} (G : SimpleGraph V) (L : V → Finset C)
    [DecidableEq C] [DecidableRel G.Adj] : DecidableRel (liftGraph G L).Adj
  | Sum.inl u, Sum.inl v => decidable_of_iff (G.Adj u v) liftGraph_inl_inl.symm
  | Sum.inr c, Sum.inr c' => decidable_of_iff (c ≠ c') liftGraph_inr_inr.symm
  | Sum.inl v, Sum.inr c => decidable_of_iff (c ∉ L v) liftGraph_inl_inr.symm
  | Sum.inr c, Sum.inl v => decidable_of_iff (c ∉ L v) liftGraph_inr_inl.symm

/-- Exact edge count of `liftGraph G L` when every vertex list has cardinality `k ≤ |C|`. -/
theorem liftGraph_card_edgeFinset {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) {k : ℕ}
    (hcard : ∀ v, (L v).card = k) (hk : k ≤ Fintype.card C) :
    #(liftGraph G L).edgeFinset =
      #G.edgeFinset + (Fintype.card C).choose 2 + Fintype.card V * (Fintype.card C - k) := by
  classical
  have h1 := SimpleGraph.two_mul_card_edgeFinset (G := liftGraph G L)
  have h2 := SimpleGraph.two_mul_card_edgeFinset (G := G)
  have h3 := SimpleGraph.two_mul_card_edgeFinset (G := (⊤ : SimpleGraph C))
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h3
  let E := {p : (V ⊕ C) × (V ⊕ C) // (liftGraph G L).Adj p.1 p.2}
  let P := {p : V × V // G.Adj p.1 p.2} ⊕ {p : C × C // p.1 ≠ p.2} ⊕
    {p : V × C // p.2 ∉ L p.1} ⊕ {p : C × V // p.1 ∉ L p.2}
  let e : E ≃ P :=
    { toFun := fun ⟨p, hp⟩ ↦ match p with
        | (Sum.inl u, Sum.inl v) => Sum.inl ⟨(u, v), liftGraph_inl_inl.mp hp⟩
        | (Sum.inr c, Sum.inr c') => Sum.inr (Sum.inl ⟨(c, c'), liftGraph_inr_inr.mp hp⟩)
        | (Sum.inl v, Sum.inr c) => Sum.inr (Sum.inr (Sum.inl ⟨(v, c), liftGraph_inl_inr.mp hp⟩))
        | (Sum.inr c, Sum.inl v) => Sum.inr (Sum.inr (Sum.inr ⟨(c, v), liftGraph_inr_inl.mp hp⟩))
      invFun := fun
        | Sum.inl ⟨(u, v), h⟩ => ⟨(Sum.inl u, Sum.inl v), liftGraph_inl_inl.mpr h⟩
        | Sum.inr (Sum.inl ⟨(c, c'), h⟩) => ⟨(Sum.inr c, Sum.inr c'), liftGraph_inr_inr.mpr h⟩
        | Sum.inr (Sum.inr (Sum.inl ⟨(v, c), h⟩)) =>
            ⟨(Sum.inl v, Sum.inr c), liftGraph_inl_inr.mpr h⟩
        | Sum.inr (Sum.inr (Sum.inr ⟨(c, v), h⟩)) =>
            ⟨(Sum.inr c, Sum.inl v), liftGraph_inr_inl.mpr h⟩
      left_inv := fun ⟨(x, y), _⟩ ↦ by cases x <;> cases y <;> rfl
      right_inv := by rintro (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) <;> rfl }
  have hE : Fintype.card E = #(Finset.univ.filter fun p : (V ⊕ C) × (V ⊕ C) ↦
      (liftGraph G L).Adj p.1 p.2) := Fintype.card_subtype _
  have hVV : Fintype.card {p : V × V // G.Adj p.1 p.2} = 2 * #G.edgeFinset := by
    rw [Fintype.card_subtype, h2]
  have hCC : Fintype.card {p : C × C // p.1 ≠ p.2} = 2 * (Fintype.card C).choose 2 := by
    rw [Fintype.card_subtype, h3]
    congr 1
  have hVC : Fintype.card {p : V × C // p.2 ∉ L p.1} = Fintype.card V * (Fintype.card C - k) := by
    let s : {p : V × C // p.2 ∉ L p.1} ≃ Σ v : V, {c : C // c ∉ L v} :=
      { toFun := fun ⟨(v, c), h⟩ ↦ ⟨v, ⟨c, h⟩⟩
        invFun := fun ⟨v, ⟨c, h⟩⟩ ↦ ⟨(v, c), h⟩
        left_inv := fun ⟨(_, _), _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hadd : ∀ v : V, Fintype.card {c : C // c ∉ L v} + k = Fintype.card C := fun v ↦ by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard v]
      exact Nat.sub_add_cancel (hcard v ▸ Finset.card_le_univ (L v))
    have hsum : (∑ v : V, Fintype.card {c : C // c ∉ L v}) + Fintype.card V * k =
        Fintype.card V * (Fintype.card C - k) + Fintype.card V * k := by
      calc
        (∑ v : V, Fintype.card {c : C // c ∉ L v}) + Fintype.card V * k
          = ∑ v : V, (Fintype.card {c : C // c ∉ L v} + k) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = ∑ _v : V, Fintype.card C := Finset.sum_congr rfl fun v _ ↦ hadd v
        _ = Fintype.card V * Fintype.card C := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = Fintype.card V * ((Fintype.card C - k) + k) := by rw [Nat.sub_add_cancel hk]
        _ = Fintype.card V * (Fintype.card C - k) + Fintype.card V * k := Nat.mul_add _ _ _
    rw [Fintype.card_congr s, Fintype.card_sigma]
    exact Nat.add_right_cancel hsum
  have hCV : Fintype.card {p : C × V // p.1 ∉ L p.2} = Fintype.card V * (Fintype.card C - k) := by
    let sw : {p : C × V // p.1 ∉ L p.2} ≃ {p : V × C // p.2 ∉ L p.1} :=
      { toFun := fun ⟨(c, v), h⟩ ↦ ⟨(v, c), h⟩
        invFun := fun ⟨(v, c), h⟩ ↦ ⟨(c, v), h⟩
        left_inv := fun ⟨(_, _), _⟩ ↦ rfl
        right_inv := fun ⟨(_, _), _⟩ ↦ rfl }
    rw [Fintype.card_congr sw, hVC]
  have hP := Fintype.card_congr e
  simp only [P, Fintype.card_sum, hE, ← h1, hVV, hCC, hVC, hCV] at hP
  omega

end LiftGraph

/-! ### 3. Colour Fusion (Remark 1) -/

section ColourFusion

/-- If `L v = (L₀ v).image f` and `f` is injective on each `L₀ v`, then every proper `L`-list
coloring `c` pulls back uniquely to an `L₀`-list coloring `c₀` satisfying `f ∘ c₀ = c`. -/
theorem unique_coloring_pullback_of_fusion {V C₀ C : Type*} [DecidableEq C] {G : SimpleGraph V}
    (f : C₀ → C) {L₀ : V → Finset C₀} {L : V → Finset C} (hL : ∀ v, L v = (L₀ v).image f)
    (hinj : ∀ v, (L₀ v : Set C₀).InjOn f) {c : G.Coloring C} (hc : c.RespectsList L) :
    ∃! c₀ : G.Coloring C₀, c₀.RespectsList L₀ ∧ ∀ v, f (c₀ v) = c v := by
  have hex : ∀ v : V, ∃ a ∈ L₀ v, f a = c v := fun v ↦ by
    have hv := hc v
    rw [hL v] at hv
    exact Finset.mem_image.mp hv
  choose g hg hfg using hex
  let c₀ : G.Coloring C₀ := Coloring.mk g fun {u v} huv heq ↦
    c.valid huv ((hfg u).symm.trans ((congrArg f heq).trans (hfg v)))
  refine ⟨c₀, ⟨hg, hfg⟩, fun c₀' ⟨hc₀', hfc₀'⟩ ↦ RelHom.ext fun v ↦ ?_⟩
  exact hinj v (hc₀' v) (hg v) ((hfc₀' v).trans (hfg v).symm)

/-- Non-list-colourability descends under arbitrary colour-fusion maps `L v = (L₀ v).image f`. -/
theorem not_hasListColoring_of_fusion {V C₀ C : Type*} [DecidableEq C] {G : SimpleGraph V}
    (f : C₀ → C) {L₀ : V → Finset C₀} {L : V → Finset C} (hL : ∀ v, L v = (L₀ v).image f)
    (hno : ¬ G.HasListColoring L₀) : ¬ G.HasListColoring L := by
  intro ⟨c, hc⟩
  have hex : ∀ v : V, ∃ a ∈ L₀ v, f a = c v := fun v ↦ by
    have hv := hc v
    rw [hL v] at hv
    exact Finset.mem_image.mp hv
  choose g hg hfg using hex
  exact hno ⟨Coloring.mk g fun {u v} huv heq ↦
    c.valid huv ((hfg u).symm.trans ((congrArg f heq).trans (hfg v))), hg⟩

end ColourFusion

/-! ### 4. Chromatic and Defective-Chromatic Lift Bounds -/

section LiftBounds

/-- If `(G, L)` is not list-colourable, then `(liftGraph G L).chromaticNumber ≥ |C| + 1`. -/
theorem liftGraph_chromaticNumber_ge_of_not_hasListColoring {V C : Type*} [Fintype C]
    {G : SimpleGraph V} {L : V → Finset C} (hno : ¬ G.HasListColoring L) :
    (Fintype.card C + 1 : ℕ∞) ≤ (liftGraph G L).chromaticNumber := by
  norm_cast
  rw [SimpleGraph.le_chromaticNumber_iff_coloring]
  intro m c
  have hinj : Function.Injective (fun j : C ↦ c (Sum.inr j)) := fun j₁ j₂ heq ↦ by
    by_contra hne
    exact c.valid (liftGraph_inr_inr.mpr hne) heq
  have hle : Fintype.card C ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hne : m ≠ Fintype.card C := by
    intro hm
    have hbij : Function.Bijective (fun j : C ↦ c (Sum.inr j)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hm]⟩
    let e : C ≃ Fin m := Equiv.ofBijective _ hbij
    let col : V → C := fun v ↦ e.symm (c (Sum.inl v))
    have hvalid : ∀ {u v : V}, G.Adj u v → col u ≠ col v := fun huv heq ↦
      c.valid (liftGraph_inl_inl.mpr huv) (e.symm.injective heq)
    have hmem : ∀ v : V, col v ∈ L v := fun v ↦ by
      by_contra hnot
      have heq : c (Sum.inl v) = c (Sum.inr (col v)) :=
        (e.apply_symm_apply (c (Sum.inl v))).symm
      exact c.valid (liftGraph_inl_inr.mpr hnot) heq
    exact hno ⟨Coloring.mk col hvalid, hmem⟩
  omega

/-- If deleting `v₀` makes `(G - v₀, L)` list-colourable, then `liftGraph G L` is
`(|C| + 1)`-colourable. -/
theorem liftGraph_colorable_of_punctured_hasListColoring {V C : Type*} [Fintype C]
    {G : SimpleGraph V} {L : V → Finset C} (v₀ : V)
    (hpunc : (G.induce {v : V | v ≠ v₀}).HasListColoring (fun u ↦ L u.1)) :
    (liftGraph G L).Colorable (Fintype.card C + 1) := by
  classical
  obtain ⟨ψ, hψ⟩ := hpunc
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let col : V ⊕ C → Fin (Fintype.card C + 1)
    | Sum.inl v => if hv : v = v₀ then Fin.last (Fintype.card C) else Fin.castSucc (e (ψ ⟨v, hv⟩))
    | Sum.inr c => Fin.castSucc (e c)
  refine ⟨Coloring.mk col ?_⟩
  rintro (u | c) (v | c') hadj
  · have huv : G.Adj u v := liftGraph_inl_inl.mp hadj
    by_cases hu : u = v₀ <;> by_cases hv : v = v₀
    · exact absurd (hu.trans hv.symm) (G.ne_of_adj huv)
    · simp only [col, hu, hv, ↓reduceDIte]
      exact (Fin.castSucc_lt_last _).ne'
    · simp only [col, hu, hv, ↓reduceDIte]
      exact (Fin.castSucc_lt_last _).ne
    · simp only [col, hu, hv, ↓reduceDIte, ne_eq, Fin.castSucc_inj, EmbeddingLike.apply_eq_iff_eq]
      exact ψ.valid huv
  · have hc : c' ∉ L u := liftGraph_inl_inr.mp hadj
    by_cases hu : u = v₀
    · simp only [col, hu, ↓reduceDIte]
      exact (Fin.castSucc_lt_last _).ne'
    · simp only [col, hu, ↓reduceDIte, ne_eq, Fin.castSucc_inj, EmbeddingLike.apply_eq_iff_eq]
      exact fun heq ↦ hc (heq ▸ hψ ⟨u, hu⟩)
  · have hc : c ∉ L v := liftGraph_inr_inl.mp hadj
    by_cases hv : v = v₀
    · simp only [col, hv, ↓reduceDIte]
      exact (Fin.castSucc_lt_last _).ne
    · simp only [col, hv, ↓reduceDIte, ne_eq, Fin.castSucc_inj, EmbeddingLike.apply_eq_iff_eq]
      exact fun heq ↦ hc (heq.symm ▸ hψ ⟨v, hv⟩)
  · have hcc' : c ≠ c' := liftGraph_inr_inr.mp hadj
    simpa [col, Fin.castSucc_inj, e.injective.eq_iff] using hcc'

/-- Adjacency in `G ⊠ ⊤` reduces to same first coordinate with distinct second coordinates, or
adjacent first coordinates. -/
theorem strongProd_top_adj_iff {V W : Type*} {G : SimpleGraph V} {x y : V × W} :
    (G ⊠ (⊤ : SimpleGraph W)).Adj x y ↔ (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ G.Adj x.1 y.1 := by
  rw [strongProd_adj, top_adj]
  constructor
  · rintro ⟨hne, h1 | h1, h2⟩
    · refine Or.inl ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact absurd (Prod.ext h1 h2) hne
      · exact h2
    · exact Or.inr h1
  · rintro (⟨h1, h2⟩ | h1)
    · exact ⟨fun h ↦ h2 (congrArg Prod.snd h), Or.inl h1, Or.inr h2⟩
    · exact ⟨fun h ↦ G.ne_of_adj h1 (congrArg Prod.fst h), Or.inr h1, em _⟩

/-- Graph embeddings do not increase `improperChromaticNumber d`. -/
theorem embedding_improperChromaticNumber_le {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H ↪g G) (d : ℕ) :
    H.improperChromaticNumber d ≤ G.improperChromaticNumber d := by
  rw [improperChromaticNumber_def G d]
  refine le_iInf₂ fun n hn ↦ improperChromaticNumber_le_iff_improperColorable.mpr ?_
  obtain ⟨c, hc⟩ := hn
  refine ⟨c ∘ f, fun w ↦ ?_⟩
  have hsub : f '' H.monoNeighborSet (c ∘ f) w ⊆ G.monoNeighborSet c (f w) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨f.map_adj_iff.mpr hu.1, hu.2⟩
  have hfin : (H.monoNeighborSet (c ∘ f) w).Finite :=
    ((hc (f w)).1.subset hsub).of_finite_image f.injective.injOn
  refine ⟨hfin, ?_⟩
  rw [← Set.ncard_image_of_injective _ f.injective]
  exact (Set.ncard_le_ncard hsub (hc (f w)).1).trans (hc (f w)).2

/-- Any `d`-improper coloring of `K_{|V|} ⊠ K_{d+1}` requires at least `|V|` colors. -/
theorem le_top_strongProd_top_improperChromaticNumber {V : Type*} [Fintype V] (d : ℕ) :
    (Fintype.card V : ℕ∞) ≤
      ((⊤ : SimpleGraph V) ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).improperChromaticNumber d := by
  rw [improperChromaticNumber_def]
  refine le_iInf₂ fun n hn ↦ ?_
  norm_cast
  by_contra! hlt
  obtain ⟨c, hc⟩ := hn
  rw [top_strongProd_top] at hc
  have hcard : n * (d + 1) < Fintype.card (V × Fin (d + 1)) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos d)
  have hzero := SimpleGraph.top_improperChromCount_eq_zero_of_mul_lt_card hcard
  rw [improperChromCount_def] at hzero
  have hpos : 0 < Nat.card {c : V × Fin (d + 1) → Fin n //
      (⊤ : SimpleGraph (V × Fin (d + 1))).IsImproperColoring d c} := @Nat.card_pos _ ⟨⟨c, hc⟩⟩ _
  omega

/-- Explicit `d`-improper coloring `φ : (V ⊕ C) × Fin (d + 1) → C` of
`(liftGraph G L) ⊠ K_{d+1}` when each list has size `d + 1` and `HasColorDegreeLe G L d` holds. -/
theorem liftGraph_strongProd_isImproperColoring {V C : Type*} [LinearOrder C]
    {G : SimpleGraph V} {L : V → Finset C} {d : ℕ}
    (hcard : ∀ v, (L v).card = d + 1) (hdeg : HasColorDegreeLe G L d) :
    ((liftGraph G L) ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).IsImproperColoring d
      (fun p : (V ⊕ C) × Fin (d + 1) ↦ match p.1 with
        | Sum.inl v => (L v).orderEmbOfFin (hcard v) p.2
        | Sum.inr j => j) := by
  classical
  let φ : (V ⊕ C) × Fin (d + 1) → C := fun p ↦ match p.1 with
    | Sum.inl v => (L v).orderEmbOfFin (hcard v) p.2
    | Sum.inr j => j
  rintro ⟨v | j, i⟩
  · let x : C := (L v).orderEmbOfFin (hcard v) i
    have hx : x ∈ L v := Finset.orderEmbOfFin_mem (L v) (hcard v) i
    have hbx := hdeg x v hx
    let S := ((liftGraph G L) ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).monoNeighborSet φ (Sum.inl v, i)
    let g : (V ⊕ C) × Fin (d + 1) → V := fun p ↦ match p.1 with
      | Sum.inl w => w
      | Sum.inr _ => v
    have hsub : g '' S ⊆ {w : V | G.Adj v w ∧ x ∈ L w} := by
      rintro _ ⟨⟨y, i'⟩, hy, rfl⟩
      rcases hy with ⟨hadj, hcol⟩
      rw [strongProd_top_adj_iff] at hadj
      dsimp only at hadj
      rcases hadj with ⟨hyv, hne⟩ | hadj
      · subst hyv
        change (L v).orderEmbOfFin (hcard v) i' = x at hcol
        have hinj : i' = i := ((L v).orderEmbOfFin (hcard v)).injective hcol
        exact absurd hinj.symm hne
      · rcases y with w | j'
        · refine ⟨liftGraph_inl_inl.mp hadj, ?_⟩
          change (L w).orderEmbOfFin (hcard w) i' = x at hcol
          exact hcol ▸ Finset.orderEmbOfFin_mem (L w) (hcard w) i'
        · change j' = x at hcol
          exact absurd (hcol ▸ hx) (liftGraph_inl_inr.mp hadj)
    have hinj : Set.InjOn g S := by
      rintro ⟨y₁, i₁⟩ hy₁ ⟨y₂, i₂⟩ hy₂ hgeq
      rcases hy₁ with ⟨hadj₁, hcol₁⟩
      rcases hy₂ with ⟨hadj₂, hcol₂⟩
      rw [strongProd_top_adj_iff] at hadj₁ hadj₂
      dsimp only at hadj₁ hadj₂
      have hy₁_inl : ∃ w₁, y₁ = Sum.inl w₁ := by
        rcases hadj₁ with ⟨h, _⟩ | h
        · exact ⟨v, h.symm⟩
        · rcases y₁ with w₁ | j₁
          · exact ⟨w₁, rfl⟩
          · change j₁ = x at hcol₁
            exact absurd (hcol₁ ▸ hx) (liftGraph_inl_inr.mp h)
      have hy₂_inl : ∃ w₂, y₂ = Sum.inl w₂ := by
        rcases hadj₂ with ⟨h, _⟩ | h
        · exact ⟨v, h.symm⟩
        · rcases y₂ with w₂ | j₂
          · exact ⟨w₂, rfl⟩
          · change j₂ = x at hcol₂
            exact absurd (hcol₂ ▸ hx) (liftGraph_inl_inr.mp h)
      obtain ⟨w₁, rfl⟩ := hy₁_inl
      obtain ⟨w₂, rfl⟩ := hy₂_inl
      have hw : w₁ = w₂ := hgeq
      subst hw
      change (L w₁).orderEmbOfFin (hcard w₁) i₁ = x at hcol₁
      change (L w₁).orderEmbOfFin (hcard w₁) i₂ = x at hcol₂
      have hi : i₁ = i₂ := ((L w₁).orderEmbOfFin (hcard w₁)).injective (hcol₁.trans hcol₂.symm)
      rw [hi]
    have hfin : S.Finite := (hbx.1.subset hsub).of_finite_image hinj
    refine ⟨hfin, ?_⟩
    rw [← hinj.ncard_image]
    exact (Set.ncard_le_ncard hsub hbx.1).trans hbx.2
  · let S := ((liftGraph G L) ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).monoNeighborSet φ (Sum.inr j, i)
    let T : Finset ((V ⊕ C) × Fin (d + 1)) := (Finset.univ.erase i).image fun i' ↦ (Sum.inr j, i')
    have hsub : S ⊆ (T : Set ((V ⊕ C) × Fin (d + 1))) := by
      rintro ⟨y, i'⟩ ⟨hadj, hcol⟩
      rw [strongProd_top_adj_iff] at hadj
      dsimp only at hadj
      rcases hadj with ⟨hy, hne⟩ | hadj
      · rw [← hy]
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨i', Finset.mem_erase.mpr ⟨hne.symm, by simp⟩, rfl⟩)
      · rcases y with w | j'
        · change (L w).orderEmbOfFin (hcard w) i' = j at hcol
          exact absurd (hcol ▸ Finset.orderEmbOfFin_mem (L w) (hcard w) i')
            (liftGraph_inr_inl.mp hadj)
        · change j' = j at hcol
          exact absurd hcol.symm (liftGraph_inr_inr.mp hadj)
    refine ⟨T.finite_toSet.subset hsub, ?_⟩
    calc
      S.ncard ≤ (T : Set ((V ⊕ C) × Fin (d + 1))).ncard := Set.ncard_le_ncard hsub T.finite_toSet
      _ = #T := Set.ncard_coe_finset T
      _ ≤ #(Finset.univ.erase i) := Finset.card_image_le (s := Finset.univ.erase i)
      _ = d := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel]

/-- `(liftGraph G L) ⊠ K_{d+1}` is `d`-improperly `|C|`-colorable under size-`(d+1)` lists and
color-degree `≤ d`. -/
theorem liftGraph_strongProd_improperColorable {V C : Type*} [Fintype C] [LinearOrder C]
    {G : SimpleGraph V} {L : V → Finset C} {d : ℕ}
    (hcard : ∀ v, (L v).card = d + 1) (hdeg : HasColorDegreeLe G L d) :
    ((liftGraph G L) ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).ImproperColorable d (Fintype.card C) :=
  ⟨_, (liftGraph_strongProd_isImproperColoring hcard hdeg).comp_of_injective
    (Fintype.equivFin C).injective⟩

/-- Under size-`(d+1)` lists and color-degree `≤ d`,
`((liftGraph G L) ⊠ K_{d+1}).improperChromaticNumber d = |C|`. -/
theorem liftGraph_strongProd_improperChromaticNumber_eq {V C : Type*} [Fintype C] [LinearOrder C]
    {G : SimpleGraph V} {L : V → Finset C} {d : ℕ}
    (hcard : ∀ v, (L v).card = d + 1) (hdeg : HasColorDegreeLe G L d) :
    ((liftGraph G L) ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).improperChromaticNumber d =
      Fintype.card C := by
  refine le_antisymm
    (improperChromaticNumber_le_iff_improperColorable.mpr
      (liftGraph_strongProd_improperColorable hcard hdeg)) ?_
  let emb : ((⊤ : SimpleGraph C) ⊠ (⊤ : SimpleGraph (Fin (d + 1)))) ↪g
      ((liftGraph G L) ⊠ (⊤ : SimpleGraph (Fin (d + 1)))) :=
    { toFun := fun p ↦ (Sum.inr p.1, p.2)
      inj' := fun ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq ↦ by
        simp only [Prod.mk.injEq, Sum.inr.injEq] at heq
        exact Prod.ext heq.1 heq.2
      map_rel_iff' := fun {p q} ↦ by
        change ((liftGraph G L) ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).Adj
          (Sum.inr p.1, p.2) (Sum.inr q.1, q.2) ↔
          ((⊤ : SimpleGraph C) ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).Adj p q
        simp only [strongProd_top_adj_iff, Sum.inr.injEq, liftGraph_inr_inr, top_adj] }
  exact (le_top_strongProd_top_improperChromaticNumber (V := C) d).trans
    (embedding_improperChromaticNumber_le emb d)

end LiftBounds

/-! ### 5. Blowup Defective–Chromatic Separation Constants -/

section SeparationConstants

/-- The blowup ratio $\chi(G) / \chi^d(G \boxtimes K_{d+1})$ in `ℝ≥0∞`. -/
noncomputable def blowupChromaticRatio (d : ℕ) {V : Type*} (G : SimpleGraph V) : ℝ≥0∞ :=
  G.chromaticNumber.toENNReal /
    ((G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).improperChromaticNumber d).toENNReal

/-- Definitional expansion of `blowupChromaticRatio`. -/
lemma blowupChromaticRatio_def (d : ℕ) {V : Type*} (G : SimpleGraph V) :
    blowupChromaticRatio d G =
      G.chromaticNumber.toENNReal /
        ((G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).improperChromaticNumber d).toENNReal := by
  rfl

/-- Graph isomorphisms preserve `blowupChromaticRatio`. -/
theorem Iso.blowupChromaticRatio_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (d : ℕ) : blowupChromaticRatio d G = blowupChromaticRatio d H := by
  have hchi : G.chromaticNumber = H.chromaticNumber := by
    rw [chromaticNumber_eq_biInf, chromaticNumber_eq_biInf]
    exact iInf_congr fun n ↦ iInf_congr_Prop
      ⟨fun ⟨c⟩ ↦ ⟨c.comap e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comap e.toHom⟩⟩ fun _ ↦ rfl
  rw [blowupChromaticRatio_def, blowupChromaticRatio_def, hchi,
    (Iso.strongProdCongr e Iso.refl).improperChromaticNumber_eq d]

/-- The `d`-defective blowup separation constant
$C_d = \sup_{n \ge 1} \sup_{G \text{ on } \mathrm{Fin}\, n} \chi(G)/\chi^d(G \boxtimes K_{d+1})$. -/
noncomputable def blowupSeparationConst (d : ℕ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)), blowupChromaticRatio d G

/-- Definitional expansion of `blowupSeparationConst`. -/
lemma blowupSeparationConst_def (d : ℕ) :
    blowupSeparationConst d =
      ⨆ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)), blowupChromaticRatio d G := by
  rfl

/-- The universal blowup defective–chromatic separation constant
$C^\star = \sup_{d \ge 0} C_d$. -/
noncomputable def blowupDefectiveSeparationConst : ℝ≥0∞ :=
  ⨆ d : ℕ, blowupSeparationConst d

/-- Definitional expansion of `blowupDefectiveSeparationConst`. -/
lemma blowupDefectiveSeparationConst_def :
    blowupDefectiveSeparationConst = ⨆ d : ℕ, blowupSeparationConst d := by
  rfl

/-- Any nonempty finite graph provides a lower bound on `blowupSeparationConst d`. -/
theorem blowupChromaticRatio_le_blowupSeparationConst {V : Type*} [Finite V] [Nonempty V]
    (d : ℕ) (G : SimpleGraph V) : blowupChromaticRatio d G ≤ blowupSeparationConst d := by
  cases nonempty_fintype V
  let n : ℕ := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  let equiv : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ G.Adj (equiv.symm i) (equiv.symm j)
      symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
      loopless := ⟨fun i h ↦ G.loopless.irrefl (equiv.symm i) h⟩ }
  let iso : G ≃g G' :=
    { toEquiv := equiv
      map_rel_iff' := fun {u v} ↦ by simp [G'] }
  rw [Iso.blowupChromaticRatio_eq iso d, blowupSeparationConst_def]
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup (fun H : SimpleGraph (Fin n) ↦
    blowupChromaticRatio d H) G'))

/-- For every finite graph `G` and `d : ℕ`,
`G.chromaticNumber ≤ (d + 1) * (G ⊠ K_{d+1}).improperChromaticNumber d`. -/
theorem chromaticNumber_le_mul_improperChromaticNumber_strongProd {V : Type*} [Finite V]
    (G : SimpleGraph V) (d : ℕ) :
    G.chromaticNumber ≤
      (d + 1 : ℕ∞) * (G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).improperChromaticNumber d := by
  classical
  cases nonempty_fintype V
  let m := (G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).improperChromaticNumber d
  have hm_le : m ≤ (Fintype.card (V × Fin (d + 1)) : ℕ∞) := by
    refine improperChromaticNumber_le_iff_improperColorable.mpr ?_
    refine ⟨fun p ↦ Fintype.equivFin (V × Fin (d + 1)) p, fun p ↦ ⟨Set.toFinite _, ?_⟩⟩
    have hemp : (G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).monoNeighborSet
        (fun q ↦ Fintype.equivFin (V × Fin (d + 1)) q) p = ∅ := by
      ext q
      simp only [mem_monoNeighborSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hadj heq
      exact (G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).ne_of_adj hadj
        ((Fintype.equivFin (V × Fin (d + 1))).injective heq).symm
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le d
  have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hm_le
  let k : ℕ := m.toNat
  have hk_eq : (k : ℕ∞) = m := ENat.natCast_toNat hm_ne_top
  have hcol : (G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).ImproperColorable d k :=
    improperChromaticNumber_le_iff_improperColorable.mp hk_eq.ge
  obtain ⟨c, hc⟩ := hcol
  let z0 : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
  let c₀ : V → Fin k := fun v ↦ c (v, z0)
  have hc₀ : G.IsImproperColoring d c₀ := fun v ↦ by
    let S := G.monoNeighborSet c₀ v
    let emb : V → V × Fin (d + 1) := fun w ↦ (w, z0)
    have hsub : emb '' S ⊆ (G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).monoNeighborSet c (v, z0) := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨strongProd_top_adj_iff.mpr (Or.inr hw.1), hw.2⟩
    have hinj : Function.Injective emb := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    refine ⟨((hc (v, z0)).1.subset hsub).of_finite_image hinj.injOn, ?_⟩
    rw [← Set.ncard_image_of_injective S hinj]
    exact ((Set.ncard_le_ncard hsub (hc (v, z0)).1).trans (hc (v, z0)).2)
  have hmax : ∀ a : Fin k, (G.induce {v : V | c₀ v = a}).maxDegree ≤ d :=
    isImproperColoring_iff_forall_maxDegree_induce_le.mp hc₀
  have hsub_col : ∀ a : Fin k, ∃ f : {v : V | c₀ v = a} → Fin (d + 1),
      (G.induce {v : V | c₀ v = a}).IsImproperColoring 0 f := fun a ↦
    exists_isImproperColoring_of_maxDegree_lt (Nat.succ_pos d)
      (by have ha := hmax a; omega)
  choose f hf using hsub_col
  have h_ind : ∀ {a b : Fin k}, a = b →
      ∀ (x : {w : V | c₀ w = a}) (y : {w : V | c₀ w = b}),
        G.Adj x.1 y.1 → f a x = f b y → False := by
    rintro a _ rfl x y hxy heq
    exact isImproperColoring_zero_iff.mp (hf a) hxy heq
  have hGcol : G.Colorable (k * (d + 1)) := by
    refine ⟨Coloring.mk (fun v ↦ finProdFinEquiv (c₀ v, f (c₀ v) ⟨v, rfl⟩)) ?_⟩
    intro u v huv heq
    have hp := finProdFinEquiv.injective heq
    exact h_ind (Prod.ext_iff.mp hp).1 ⟨u, rfl⟩ ⟨v, rfl⟩ huv (Prod.ext_iff.mp hp).2
  have hle := hGcol.chromaticNumber_le
  calc
    G.chromaticNumber ≤ ((k * (d + 1) : ℕ) : ℕ∞) := hle
    _ = (d + 1 : ℕ∞) * m := by rw [← hk_eq]; push_cast; ring

/-- The separation constant `C_d` is bounded above by `d + 1`. -/
theorem blowupSeparationConst_le_add_one (d : ℕ) :
    blowupSeparationConst d ≤ (d + 1 : ℝ≥0∞) := by
  rw [blowupSeparationConst_def]
  refine iSup₂_le fun n hn ↦ iSup_le fun G ↦ ?_
  rw [blowupChromaticRatio_def]
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let y_enat := (G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).improperChromaticNumber d
  have hy0_enat : y_enat ≠ 0 := by
    intro hy0
    have hcol0 : (G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).ImproperColorable d 0 :=
      improperChromaticNumber_le_iff_improperColorable.mp (by simp [y_enat, hy0])
    obtain ⟨c, _⟩ := hcol0
    exact Fin.elim0 (c (Classical.arbitrary (Fin n), ⟨0, Nat.succ_pos d⟩))
  have hy_top_enat : y_enat ≠ ⊤ := by
    have hle : y_enat ≤ (Fintype.card (Fin n × Fin (d + 1)) : ℕ∞) := by
      refine improperChromaticNumber_le_iff_improperColorable.mpr ?_
      refine ⟨fun p ↦ Fintype.equivFin (Fin n × Fin (d + 1)) p, fun p ↦ ⟨Set.toFinite _, ?_⟩⟩
      have hemp : (G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).monoNeighborSet
          (fun q ↦ Fintype.equivFin (Fin n × Fin (d + 1)) q) p = ∅ := by
        ext q
        simp only [mem_monoNeighborSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hadj heq
        exact (G ⊠ (⊤ : SimpleGraph (Fin (d + 1)))).ne_of_adj hadj
          ((Fintype.equivFin (Fin n × Fin (d + 1))).injective heq).symm
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le d
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  have hy0 : y_enat.toENNReal ≠ 0 := mt ENat.toENNReal_eq_zero.mp hy0_enat
  have hytop : y_enat.toENNReal ≠ ⊤ := mt ENat.toENNReal_eq_top.mp hy_top_enat
  rw [ENNReal.div_le_iff hy0 hytop]
  have hbound := ENat.toENNReal_mono (chromaticNumber_le_mul_improperChromaticNumber_strongProd G d)
  simpa [y_enat] using hbound

/-- For every `d : ℕ`, `blowupSeparationConst d` is finite. -/
theorem blowupSeparationConst_ne_top (d : ℕ) : blowupSeparationConst d ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (blowupSeparationConst_le_add_one d)

/-- Each `C_d` bounds `C^\star` from below. -/
theorem blowupSeparationConst_le_defective (d : ℕ) :
    blowupSeparationConst d ≤ blowupDefectiveSeparationConst :=
  le_iSup blowupSeparationConst d

end SeparationConstants

end Papers.arxiv_2609_17557
