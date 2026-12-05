module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Girth
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Data.Finset.Sort

/-!
# Proper `k`-Colorability and Finite Uniform Shift-Chains

This module formalizes proper `k`-colorability `IsColorable` on `Hypergraph V` together with
its partition characterization and isomorphism invariance, and develops the coordinatewise partial
order (`EdgeLe`, `EdgeLt`), shift-chain predicate (`IsShiftChain`), canonical edge linear order,
extremal edges (`minEdge`, `maxEdge`), and order-embedding transport on
`TauCeti.UniformHypergraph r V`.

## Main declarations

- **Proper `k`-colorability (`Hypergraph`)**:
  - `Papers.arxiv_2609_31549.IsColorable`: existence of a proper `Fin k`-coloring.
  - `Papers.arxiv_2609_31549.IsColorable.mono`,
    `Papers.arxiv_2609_31549.IsColorable.of_isSubhypergraph`,
    `Papers.arxiv_2609_31549.isColorable_two_iff_isTwoColorable`,
    `Papers.arxiv_2609_31549.isColorable_iff_of_iso`,
    `Papers.arxiv_2609_31549.isColorable_iff_exists_partition`.
- **Uniform shift-chains (`UniformChain`)**:
  - `Papers.arxiv_2609_31549.UniformChain.EdgeLe`,
    `Papers.arxiv_2609_31549.UniformChain.EdgeLt`,
    `Papers.arxiv_2609_31549.UniformChain.IsShiftChain`: coordinatewise edge order and
    shift-chain comparability on `TauCeti.UniformHypergraph r V`.
  - `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.edgeLinearOrder`,
    `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.minEdge`,
    `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.maxEdge`: canonical total edge order
    and extremal edges of nonempty subsets `S ⊆ H.edges`.
  - `Papers.arxiv_2609_31549.UniformChain.orderEmbOfFin_map_orderEmbedding`,
    `Papers.arxiv_2609_31549.UniformChain.isShiftChain_mapEquiv_orderIso_iff`: order transport
    under monotone embeddings and order isomorphisms.

## Source correspondence

Coverage of `main.tex`:
- Proper `k`-colourability and `k`-part vertex partition characterization:
  `Papers.arxiv_2609_31549.IsColorable`, `Papers.arxiv_2609_31549.IsColorable.mono`,
  `Papers.arxiv_2609_31549.isColorable_two_iff_isTwoColorable`,
  `Papers.arxiv_2609_31549.isColorable_iff_exists_partition`.
- Edge partial orders `≤_E`, `<_E`, shift-chain total order, extremal edges, and order transport:
  `Papers.arxiv_2609_31549.UniformChain.EdgeLe`,
  `Papers.arxiv_2609_31549.UniformChain.EdgeLt`,
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain`,
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.edgeLinearOrder`,
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.minEdge`,
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.maxEdge`,
  `Papers.arxiv_2609_31549.UniformChain.isShiftChain_mapEquiv_orderIso_iff`.

## Formalization Notes

None.
-/

public section

open scoped Finset Function

namespace Papers.arxiv_2609_31549

open Hypergraph
open TauCeti (UniformHypergraph)

/-! ### Proper `k`-colorability on `Hypergraph V` -/

section Colorability

variable {V : Type*}

/-- A hypergraph `H` is *properly `k`-colorable* if it admits a proper `Fin k`-coloring. -/
def IsColorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperColoring c

lemma isColorable_def (H : Hypergraph V) (k : ℕ) :
    IsColorable H k ↔ ∃ c : V → Fin k, H.IsProperColoring c := Iff.rfl

@[grind =]
theorem isColorable_iff {H : Hypergraph V} {k : ℕ} :
    IsColorable H k ↔ ∃ c : V → Fin k, H.IsProperColoring c := Iff.rfl

/-- Palette monotonicity for `IsColorable` across all `k ≤ k'` (including `k = 0`). -/
theorem IsColorable.mono {H : Hypergraph V} {k k' : ℕ} (h : IsColorable H k) (hle : k ≤ k') :
    IsColorable H k' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun v ↦ Fin.castLE hle (c v), isProperColoring_def _ _ |>.mpr fun e he ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def _ _).mp hc e he
  exact ⟨u, hu, v, hv, fun heq ↦ huv (Fin.castLE_injective hle heq)⟩

/-- Any subhypergraph of a properly `k`-colorable hypergraph is properly `k`-colorable. -/
theorem IsColorable.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {k : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (h₂ : IsColorable H₂ k) : IsColorable H₁ k :=
  let ⟨c, hc⟩ := h₂
  ⟨c, isProperColoring_def _ _ |>.mpr fun e he ↦ (isProperColoring_def _ _).mp hc e (hsub.2 he)⟩

/-- `IsColorable H 2` coincides with `Hypergraph.IsTwoColorable H`. -/
@[simp]
theorem isColorable_two_iff_isTwoColorable {H : Hypergraph V} :
    IsColorable H 2 ↔ H.IsTwoColorable := isTwoColorable_iff_fin_two.symm

private lemma isColorable_mp_of_iso {W : Type*} {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (φ : G.Iso H) (hk : 1 ≤ k) (hG : IsColorable G k) : IsColorable H k := by
  classical
  obtain ⟨c, hc⟩ := hG
  rw [isProperColoring_def] at hc
  refine ⟨fun y ↦ if hy : y ∈ V(H) then c (φ.toEquiv.symm ⟨y, hy⟩).1 else ⟨0, hk⟩,
    isProperColoring_def _ _ |>.mpr fun f hf ↦ ?_⟩
  rw [← φ.map_edgeSet] at hf
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨u, hu, v, hv, huv⟩ := hc e he
  let u' := φ.toEquiv ⟨u, G.mem_vertexSet_of_mem_edgeSet he hu⟩
  let v' := φ.toEquiv ⟨v, G.mem_vertexSet_of_mem_edgeSet he hv⟩
  refine ⟨u'.1, (val_mem_mapSet_iff φ.toEquiv _).mpr hu,
    v'.1, (val_mem_mapSet_iff φ.toEquiv _).mpr hv, ?_⟩
  rw [dite_eq_left u'.2, dite_eq_left v'.2]
  simpa [u', v'] using huv

/-- Hypergraph isomorphisms preserve proper `k`-colorability for `1 ≤ k`. -/
theorem isColorable_iff_of_iso {W : Type*} {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (φ : G.Iso H) (hk : 1 ≤ k) : IsColorable G k ↔ IsColorable H k :=
  ⟨isColorable_mp_of_iso φ hk, isColorable_mp_of_iso φ.symm hk⟩

/-- **Vertex-partition characterization of proper `k`-colorability (`1 ≤ k`).** A hypergraph
`H` is properly `k`-colorable iff `V(H)` admits `k` pairwise disjoint parts with union `V(H)`
none of which contains any hyperedge of `H`. -/
theorem isColorable_iff_exists_partition {H : Hypergraph V} {k : ℕ} (hk : 1 ≤ k) :
    IsColorable H k ↔
      ∃ P : Fin k → Set V,
        (⋃ i, P i) = V(H) ∧ Pairwise (Disjoint on P) ∧ ∀ i, ∀ e ∈ E(H), ¬ e ⊆ P i := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    rw [isProperColoring_def] at hc
    refine ⟨fun i ↦ {v ∈ V(H) | c v = i}, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨c v, hv, rfl⟩⟩
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro v ⟨_, hci⟩ ⟨_, hcj⟩
      exact hij (hci.symm.trans hcj)
    · intro i e he hsub
      obtain ⟨u, hu, v, hv, huv⟩ := hc e he
      exact huv ((hsub hu).2.trans (hsub hv).2.symm)
  · rintro ⟨P, hU, hdisj, hno⟩
    let i₀ : Fin k := ⟨0, hk⟩
    have hex : ∀ {v : V}, v ∈ V(H) → ∃ i : Fin k, v ∈ P i := fun hv ↦
      Set.mem_iUnion.mp (hU.symm ▸ hv)
    let c : V → Fin k := fun v ↦ if hv : v ∈ V(H) then (hex hv).choose else i₀
    have hc_eq : ∀ {v : V} {j : Fin k}, v ∈ P j → c v = j := fun {v j} hvj ↦ by
      have hv : v ∈ V(H) := hU ▸ Set.mem_iUnion.mpr ⟨j, hvj⟩
      have hcv : c v = (hex hv).choose := dite_eq_left hv
      have hv_choose : v ∈ P (c v) := by rw [hcv]; exact (hex hv).choose_spec
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hv_choose hvj
    refine ⟨c, isProperColoring_def _ _ |>.mpr fun e he ↦ ?_⟩
    obtain ⟨u, hu⟩ : e.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦
      hno i₀ ∅ (h0 ▸ he) (Set.empty_subset _)
    obtain ⟨i, hui⟩ := hex (H.mem_vertexSet_of_mem_edgeSet he hu)
    obtain ⟨v, hv, hvni⟩ := Set.not_subset.mp (hno i e he)
    obtain ⟨j, hvj⟩ := hex (H.mem_vertexSet_of_mem_edgeSet he hv)
    exact ⟨u, hu, v, hv, by rw [hc_eq hui, hc_eq hvj]; rintro rfl; exact hvni hvj⟩

end Colorability

/-! ### Coordinatewise edge order, shift-chains, and extremal edges -/

namespace UniformChain

section EdgeOrderAndShiftChain

variable {V : Type*} [LinearOrder V] {r : ℕ}

/-- Coordinatewise partial order `e ≤_E f` on `r`-element finsets over a linear order `V`. -/
def EdgeLe (e f : Finset V) (he : #e = r) (hf : #f = r) : Prop :=
  ∀ i : Fin r, e.orderEmbOfFin he i ≤ f.orderEmbOfFin hf i

/-- Strict coordinatewise order `e <_E f` on `r`-element finsets (`EdgeLe` and `e ≠ f`). -/
def EdgeLt (e f : Finset V) (he : #e = r) (hf : #f = r) : Prop := EdgeLe e f he hf ∧ e ≠ f

lemma edgeLe_def (e f : Finset V) (he : #e = r) (hf : #f = r) :
    EdgeLe e f he hf ↔ ∀ i : Fin r, e.orderEmbOfFin he i ≤ f.orderEmbOfFin hf i := Iff.rfl

@[grind =]
theorem edgeLe_iff {e f : Finset V} {he : #e = r} {hf : #f = r} :
    EdgeLe e f he hf ↔ ∀ i : Fin r, e.orderEmbOfFin he i ≤ f.orderEmbOfFin hf i := Iff.rfl

lemma edgeLt_def (e f : Finset V) (he : #e = r) (hf : #f = r) :
    EdgeLt e f he hf ↔ EdgeLe e f he hf ∧ e ≠ f := Iff.rfl

@[grind =]
theorem edgeLt_iff {e f : Finset V} {he : #e = r} {hf : #f = r} :
    EdgeLt e f he hf ↔ EdgeLe e f he hf ∧ e ≠ f := Iff.rfl

/-- Decidability of `EdgeLe`. -/
instance instDecidableEdgeLe (e f : Finset V) (he : #e = r) (hf : #f = r) :
    Decidable (EdgeLe e f he hf) := decidable_of_iff _ (edgeLe_def e f he hf).symm

/-- Decidability of `EdgeLt`. -/
instance instDecidableEdgeLt (e f : Finset V) (he : #e = r) (hf : #f = r) :
    Decidable (EdgeLt e f he hf) := decidable_of_iff _ (edgeLt_def e f he hf).symm

/-- Coordinatewise inequality extracted from `EdgeLe`. -/
theorem EdgeLe.orderEmbOfFin_le {e f : Finset V} {he : #e = r} {hf : #f = r}
    (h : EdgeLe e f he hf) (i : Fin r) : e.orderEmbOfFin he i ≤ f.orderEmbOfFin hf i :=
  edgeLe_iff.mp h i

@[simp]
theorem EdgeLe.refl (e : Finset V) (he : #e = r) : EdgeLe e e he he :=
  edgeLe_iff.mpr fun _ ↦ le_rfl

/-- Equality of edges implies `EdgeLe`. -/
theorem EdgeLe.of_eq {e f : Finset V} {he : #e = r} {hf : #f = r} (h : e = f) :
    EdgeLe e f he hf := by subst h; exact EdgeLe.refl e he

/-- Antisymmetry of `EdgeLe`. -/
theorem EdgeLe.antisymm {e f : Finset V} {he : #e = r} {hf : #f = r}
    (hef : EdgeLe e f he hf) (hfe : EdgeLe f e hf he) : e = f := by
  have hfun : (e.orderEmbOfFin he : Fin r → V) = f.orderEmbOfFin hf :=
    funext fun i ↦ le_antisymm (hef.orderEmbOfFin_le i) (hfe.orderEmbOfFin_le i)
  rw [← Finset.image_orderEmbOfFin_univ e he, ← Finset.image_orderEmbOfFin_univ f hf, hfun]

/-- Transitivity of `EdgeLe`. -/
theorem EdgeLe.trans {e f g : Finset V} {he : #e = r} {hf : #f = r} {hg : #g = r}
    (hef : EdgeLe e f he hf) (hfg : EdgeLe f g hf hg) : EdgeLe e g he hg :=
  edgeLe_iff.mpr fun i ↦ (hef.orderEmbOfFin_le i).trans (hfg.orderEmbOfFin_le i)

/-- Every strict inequality `EdgeLt` implies `EdgeLe`. -/
theorem EdgeLt.edgeLe {e f : Finset V} {he : #e = r} {hf : #f = r} (h : EdgeLt e f he hf) :
    EdgeLe e f he hf := (edgeLt_iff.mp h).1

/-- Every strict inequality `EdgeLt` implies `e ≠ f`. -/
theorem EdgeLt.ne {e f : Finset V} {he : #e = r} {hf : #f = r} (h : EdgeLt e f he hf) :
    e ≠ f := (edgeLt_iff.mp h).2

@[simp]
theorem EdgeLt.irrefl (e : Finset V) (he : #e = r) : ¬ EdgeLt e e he he :=
  fun h ↦ h.ne rfl

/-- Asymmetry of `EdgeLt`. -/
theorem EdgeLt.asymm {e f : Finset V} {he : #e = r} {hf : #f = r} (h : EdgeLt e f he hf) :
    ¬ EdgeLt f e hf he := fun h' ↦ h.ne (h.edgeLe.antisymm h'.edgeLe)

/-- Transitivity of `EdgeLt` with `EdgeLe` on the right. -/
theorem EdgeLt.trans_le {e f g : Finset V} {he : #e = r} {hf : #f = r} {hg : #g = r}
    (hef : EdgeLt e f he hf) (hfg : EdgeLe f g hf hg) : EdgeLt e g he hg :=
  edgeLt_iff.mpr ⟨hef.edgeLe.trans hfg, fun h ↦ by
    subst h; exact hef.ne (hef.edgeLe.antisymm hfg)⟩

/-- Transitivity of `EdgeLe` with `EdgeLt` on the right. -/
theorem EdgeLe.trans_lt {e f g : Finset V} {he : #e = r} {hf : #f = r} {hg : #g = r}
    (hef : EdgeLe e f he hf) (hfg : EdgeLt f g hf hg) : EdgeLt e g he hg :=
  edgeLt_iff.mpr ⟨hef.trans hfg.edgeLe, fun h ↦ by
    subst h; exact hfg.ne (hfg.edgeLe.antisymm hef)⟩

/-- Transitivity of `EdgeLt`. -/
theorem EdgeLt.trans {e f g : Finset V} {he : #e = r} {hf : #f = r} {hg : #g = r}
    (hef : EdgeLt e f he hf) (hfg : EdgeLt f g hf hg) : EdgeLt e g he hg :=
  hef.trans_le hfg.edgeLe

/-- Characterization of `EdgeLe` in terms of `EdgeLt` or equality. -/
theorem edgeLe_iff_edgeLt_or_eq {e f : Finset V} {he : #e = r} {hf : #f = r} :
    EdgeLe e f he hf ↔ EdgeLt e f he hf ∨ e = f :=
  ⟨fun h ↦ if hef : e = f then Or.inr hef else Or.inl (edgeLt_iff.mpr ⟨h, hef⟩),
    fun h ↦ h.elim EdgeLt.edgeLe EdgeLe.of_eq⟩

/-- `EdgeLt e f he hf` holds iff `EdgeLe e f he hf` and `eᵢ < fᵢ` at some coordinate `i`. -/
theorem edgeLt_iff_edgeLe_and_exists_lt {e f : Finset V} {he : #e = r} {hf : #f = r} :
    EdgeLt e f he hf ↔
      EdgeLe e f he hf ∧ ∃ i : Fin r, e.orderEmbOfFin he i < f.orderEmbOfFin hf i := by
  rw [edgeLt_iff]
  refine ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, ?_⟩, fun ⟨hle, i, hlt⟩ ↦ ⟨hle, fun h ↦ ?_⟩⟩
  · by_contra hnot
    push Not at hnot
    exact hne (hle.antisymm (edgeLe_iff.mpr fun i ↦ hnot i))
  · subst h; exact lt_irrefl _ hlt

/-- Strict-inversion obstruction: if `eᵢ < fᵢ` at some coordinate `i`, then `¬ (f ≤_E e)`. -/
theorem not_edgeLe_of_orderEmbOfFin_lt {e f : Finset V} {he : #e = r} {hf : #f = r} {i : Fin r}
    (hlt : e.orderEmbOfFin he i < f.orderEmbOfFin hf i) : ¬ EdgeLe f e hf he :=
  fun hfe ↦ not_le_of_gt hlt (hfe.orderEmbOfFin_le i)

/-- An `r`-uniform hypergraph `H` over a linear order `V` is an *`r`-shift-chain* if every pair of
edges in `H.edges` is comparable under `EdgeLe`. -/
def IsShiftChain (H : UniformHypergraph r V) : Prop :=
  ∀ e (he : e ∈ H.edges) f (hf : f ∈ H.edges),
    EdgeLe e f (H.edge_card e he) (H.edge_card f hf) ∨
      EdgeLe f e (H.edge_card f hf) (H.edge_card e he)

lemma isShiftChain_def (H : UniformHypergraph r V) :
    IsShiftChain H ↔ ∀ e (he : e ∈ H.edges) f (hf : f ∈ H.edges),
      EdgeLe e f (H.edge_card e he) (H.edge_card f hf) ∨
        EdgeLe f e (H.edge_card f hf) (H.edge_card e he) := Iff.rfl

@[grind =]
theorem isShiftChain_iff {H : UniformHypergraph r V} :
    IsShiftChain H ↔ ∀ e (he : e ∈ H.edges) f (hf : f ∈ H.edges),
      EdgeLe e f (H.edge_card e he) (H.edge_card f hf) ∨
        EdgeLe f e (H.edge_card f hf) (H.edge_card e he) := Iff.rfl

@[simp]
theorem isShiftChain_empty : IsShiftChain (UniformHypergraph.empty r V) :=
  fun _ he ↦ by simp at he

/-- Edge-subset closure of `IsShiftChain`. -/
theorem IsShiftChain.of_edges_subset {G H : UniformHypergraph r V} (hsub : G.edges ⊆ H.edges)
    (hH : IsShiftChain H) : IsShiftChain G :=
  fun e he f hf ↦ hH e (hsub he) f (hsub hf)

/-- Totality of `EdgeLe` on the edges of a shift-chain. -/
theorem IsShiftChain.edgeLe_or_edgeLe {H : UniformHypergraph r V} (hH : IsShiftChain H)
    {e : Finset V} (he : e ∈ H.edges) {f : Finset V} (hf : f ∈ H.edges) :
    EdgeLe e f (H.edge_card e he) (H.edge_card f hf) ∨
      EdgeLe f e (H.edge_card f hf) (H.edge_card e he) := hH e he f hf

/-- Characterization of `IsShiftChain` in terms of strict comparability of distinct edges. -/
theorem isShiftChain_iff_edgeLt_or_edgeLt {H : UniformHypergraph r V} :
    IsShiftChain H ↔ ∀ e (he : e ∈ H.edges) f (hf : f ∈ H.edges), e ≠ f →
      EdgeLt e f (H.edge_card e he) (H.edge_card f hf) ∨
        EdgeLt f e (H.edge_card f hf) (H.edge_card e he) :=
  ⟨fun hH e he f hf hne ↦ (hH e he f hf).imp
      (fun hef ↦ edgeLt_iff.mpr ⟨hef, hne⟩) (fun hfe ↦ edgeLt_iff.mpr ⟨hfe, hne.symm⟩),
    fun h e he f hf ↦ if hne : e = f then Or.inl (EdgeLe.of_eq hne)
      else (h e he f hf hne).imp EdgeLt.edgeLe EdgeLt.edgeLe⟩

/-- Trichotomy of `EdgeLt` on the edges of a shift-chain. -/
theorem IsShiftChain.edgeLt_or_eq_or_edgeLt {H : UniformHypergraph r V} (hH : IsShiftChain H)
    {e : Finset V} (he : e ∈ H.edges) {f : Finset V} (hf : f ∈ H.edges) :
    EdgeLt e f (H.edge_card e he) (H.edge_card f hf) ∨ e = f ∨
      EdgeLt f e (H.edge_card f hf) (H.edge_card e he) :=
  if hne : e = f then Or.inr (Or.inl hne)
  else ((isShiftChain_iff_edgeLt_or_edgeLt.mp hH) e he f hf hne).imp id Or.inr

/-- In a shift-chain, a single strict coordinate inequality `eᵢ < fᵢ` forces `e <_E f`. -/
theorem IsShiftChain.edgeLt_of_orderEmbOfFin_lt {H : UniformHypergraph r V} (hH : IsShiftChain H)
    {e : Finset V} (he : e ∈ H.edges) {f : Finset V} (hf : f ∈ H.edges) {i : Fin r}
    (hlt : e.orderEmbOfFin (H.edge_card e he) i < f.orderEmbOfFin (H.edge_card f hf) i) :
    EdgeLt e f (H.edge_card e he) (H.edge_card f hf) :=
  edgeLt_iff.mpr ⟨(hH e he f hf).resolve_right (not_edgeLe_of_orderEmbOfFin_lt hlt),
    fun h ↦ by subst h; exact lt_irrefl _ hlt⟩

/-- Equivalence between `¬ EdgeLe f e` and `EdgeLt e f` on edges of a shift-chain. -/
theorem IsShiftChain.not_edgeLe_iff_edgeLt {H : UniformHypergraph r V} (hH : IsShiftChain H)
    {e : Finset V} (he : e ∈ H.edges) {f : Finset V} (hf : f ∈ H.edges) :
    ¬ EdgeLe f e (H.edge_card f hf) (H.edge_card e he) ↔
      EdgeLt e f (H.edge_card e he) (H.edge_card f hf) :=
  ⟨fun hnot ↦ edgeLt_iff.mpr ⟨(hH e he f hf).resolve_right hnot, fun h ↦
      hnot (EdgeLe.of_eq h.symm)⟩,
    fun hlt hfe ↦ hlt.ne (hlt.edgeLe.antisymm hfe)⟩

/-- Equivalence between `¬ EdgeLt f e` and `EdgeLe e f` on edges of a shift-chain. -/
theorem IsShiftChain.not_edgeLt_iff_edgeLe {H : UniformHypergraph r V} (hH : IsShiftChain H)
    {e : Finset V} (he : e ∈ H.edges) {f : Finset V} (hf : f ∈ H.edges) :
    ¬ EdgeLt f e (H.edge_card f hf) (H.edge_card e he) ↔
      EdgeLe e f (H.edge_card e he) (H.edge_card f hf) := by
  rw [← hH.not_edgeLe_iff_edgeLt hf he, Classical.not_not]

/-- Canonical linear order on `H.edges` of an `r`-shift-chain `H` induced by `EdgeLe`. -/
@[instance_reducible]
noncomputable def IsShiftChain.edgeLinearOrder {H : UniformHypergraph r V}
    (hH : IsShiftChain H) : LinearOrder H.edges where
  le a b := EdgeLe a.1 b.1 (H.edge_card a.1 a.2) (H.edge_card b.1 b.2)
  lt a b := EdgeLe a.1 b.1 (H.edge_card a.1 a.2) (H.edge_card b.1 b.2) ∧
    ¬ EdgeLe b.1 a.1 (H.edge_card b.1 b.2) (H.edge_card a.1 a.2)
  le_refl a := EdgeLe.refl a.1 (H.edge_card a.1 a.2)
  le_trans _ _ _ hab hbc := hab.trans hbc
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hab hba := Subtype.ext (hab.antisymm hba)
  le_total a b := hH a.1 a.2 b.1 b.2
  toDecidableLE := Classical.decRel _

@[simp]
theorem IsShiftChain.edgeLinearOrder_le_iff {H : UniformHypergraph r V}
    (hH : IsShiftChain H) {a b : H.edges} :
    @LE.le H.edges hH.edgeLinearOrder.toLE a b ↔
      EdgeLe a.1 b.1 (H.edge_card a.1 a.2) (H.edge_card b.1 b.2) := Iff.rfl

@[simp]
theorem IsShiftChain.edgeLinearOrder_lt_iff {H : UniformHypergraph r V}
    (hH : IsShiftChain H) {a b : H.edges} :
    @LT.lt H.edges hH.edgeLinearOrder.toLT a b ↔
      EdgeLt a.1 b.1 (H.edge_card a.1 a.2) (H.edge_card b.1 b.2) := by
  change (EdgeLe a.1 b.1 _ _ ∧ ¬ EdgeLe b.1 a.1 _ _) ↔ EdgeLt a.1 b.1 _ _
  rw [hH.not_edgeLe_iff_edgeLt a.2 b.2, and_iff_right_iff_imp]
  exact EdgeLt.edgeLe

end EdgeOrderAndShiftChain

section ExtremalEdges

variable {V : Type*} {r : ℕ}

/-- Canonical subtype inclusion `{x // x ∈ S} ↪ H.edges` for an edge subset `S ⊆ H.edges`. -/
@[expose]
def subsetEdgesEmb {H : UniformHypergraph r V} {S : Finset (Finset V)} (hS : S ⊆ H.edges) :
    {x // x ∈ S} ↪ H.edges := ⟨fun x ↦ ⟨x.1, hS x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

variable [LinearOrder V]

/-- The `<_E`-minimum edge of a nonempty subset `S ⊆ H.edges` in an `r`-shift-chain `H`. -/
noncomputable def IsShiftChain.minEdge {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) : Finset V :=
  (@Finset.min' H.edges hH.edgeLinearOrder (S.attach.map (subsetEdgesEmb hS))
    (hne.attach.map (f := subsetEdgesEmb hS))).1

@[simp]
theorem IsShiftChain.minEdge_mem {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) :
    hH.minEdge S hS hne ∈ S := by
  let _ : LinearOrder H.edges := hH.edgeLinearOrder
  obtain ⟨y, _, hy⟩ := Finset.mem_map.mp
    (Finset.min'_mem (S.attach.map (subsetEdgesEmb hS)) (hne.attach.map (f := subsetEdgesEmb hS)))
  have hval : y.1 = hH.minEdge S hS hne := congrArg Subtype.val hy
  exact hval ▸ y.2

/-- `hH.minEdge S hS hne` belongs to `H.edges`. -/
theorem IsShiftChain.minEdge_mem_edges {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) :
    hH.minEdge S hS hne ∈ H.edges := hS (hH.minEdge_mem S hS hne)

@[simp]
theorem IsShiftChain.card_minEdge {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) :
    #(hH.minEdge S hS hne) = r := H.edge_card _ (hH.minEdge_mem_edges S hS hne)

/-- `hH.minEdge S hS hne` is `≤_E` every edge `f ∈ S`. -/
theorem IsShiftChain.minEdge_le {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) {f : Finset V} (hf : f ∈ S) :
    EdgeLe (hH.minEdge S hS hne) f (hH.card_minEdge S hS hne) (H.edge_card f (hS hf)) := by
  let _ : LinearOrder H.edges := hH.edgeLinearOrder
  exact Finset.min'_le (S.attach.map (subsetEdgesEmb hS)) ⟨f, hS hf⟩
    (Finset.mem_map.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩)

/-- `hH.minEdge S hS hne` is strictly `<_E` every edge `f ∈ S` distinct from it. -/
theorem IsShiftChain.minEdge_lt_of_ne {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) {f : Finset V} (hf : f ∈ S)
    (hne_f : hH.minEdge S hS hne ≠ f) :
    EdgeLt (hH.minEdge S hS hne) f (hH.card_minEdge S hS hne) (H.edge_card f (hS hf)) :=
  edgeLt_iff.mpr ⟨hH.minEdge_le S hS hne hf, hne_f⟩

/-- Characterization of `EdgeLe e (hH.minEdge S hS hne)`. -/
theorem IsShiftChain.le_minEdge_iff {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) {e : Finset V} (he : #e = r) :
    EdgeLe e (hH.minEdge S hS hne) he (hH.card_minEdge S hS hne) ↔
      ∀ f (hf : f ∈ S), EdgeLe e f he (H.edge_card f (hS hf)) :=
  ⟨fun h _ hf ↦ h.trans (hH.minEdge_le S hS hne hf), fun h ↦ h _ (hH.minEdge_mem S hS hne)⟩

/-- Uniqueness of `hH.minEdge`. -/
theorem IsShiftChain.eq_minEdge_of_mem_of_le {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) {e : Finset V} (he : e ∈ S)
    (hle : ∀ f (hf : f ∈ S), EdgeLe e f (H.edge_card e (hS he)) (H.edge_card f (hS hf))) :
    e = hH.minEdge S hS hne :=
  (hle _ (hH.minEdge_mem S hS hne)).antisymm (hH.minEdge_le S hS hne he)

/-- Existence and uniqueness of the `<_E`-minimum edge of a nonempty subset `S ⊆ H.edges`. -/
theorem IsShiftChain.existsUnique_minEdge {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) :
    ∃! e : Finset V, ∃ he : e ∈ S,
      ∀ f (hf : f ∈ S), EdgeLe e f (H.edge_card e (hS he)) (H.edge_card f (hS hf)) :=
  ⟨hH.minEdge S hS hne, ⟨hH.minEdge_mem S hS hne, fun _ hf ↦ hH.minEdge_le S hS hne hf⟩,
    fun _ ⟨he, hle⟩ ↦ hH.eq_minEdge_of_mem_of_le S hS hne he hle⟩

/-- The `<_E`-maximum edge of a nonempty subset `S ⊆ H.edges` in an `r`-shift-chain `H`. -/
noncomputable def IsShiftChain.maxEdge {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) : Finset V :=
  (@Finset.max' H.edges hH.edgeLinearOrder (S.attach.map (subsetEdgesEmb hS))
    (hne.attach.map (f := subsetEdgesEmb hS))).1

@[simp]
theorem IsShiftChain.maxEdge_mem {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) :
    hH.maxEdge S hS hne ∈ S := by
  let _ : LinearOrder H.edges := hH.edgeLinearOrder
  obtain ⟨y, _, hy⟩ := Finset.mem_map.mp
    (Finset.max'_mem (S.attach.map (subsetEdgesEmb hS)) (hne.attach.map (f := subsetEdgesEmb hS)))
  have hval : y.1 = hH.maxEdge S hS hne := congrArg Subtype.val hy
  exact hval ▸ y.2

/-- `hH.maxEdge S hS hne` belongs to `H.edges`. -/
theorem IsShiftChain.maxEdge_mem_edges {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) :
    hH.maxEdge S hS hne ∈ H.edges := hS (hH.maxEdge_mem S hS hne)

@[simp]
theorem IsShiftChain.card_maxEdge {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) :
    #(hH.maxEdge S hS hne) = r := H.edge_card _ (hH.maxEdge_mem_edges S hS hne)

/-- Every edge `f ∈ S` is `≤_E` `hH.maxEdge S hS hne`. -/
theorem IsShiftChain.le_maxEdge {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) {f : Finset V} (hf : f ∈ S) :
    EdgeLe f (hH.maxEdge S hS hne) (H.edge_card f (hS hf)) (hH.card_maxEdge S hS hne) := by
  let _ : LinearOrder H.edges := hH.edgeLinearOrder
  exact Finset.le_max' (S.attach.map (subsetEdgesEmb hS)) ⟨f, hS hf⟩
    (Finset.mem_map.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩)

/-- Every edge `f ∈ S` distinct from `hH.maxEdge S hS hne` is strictly `<_E` it. -/
theorem IsShiftChain.lt_maxEdge_of_ne {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) {f : Finset V} (hf : f ∈ S)
    (hne_f : f ≠ hH.maxEdge S hS hne) :
    EdgeLt f (hH.maxEdge S hS hne) (H.edge_card f (hS hf)) (hH.card_maxEdge S hS hne) :=
  edgeLt_iff.mpr ⟨hH.le_maxEdge S hS hne hf, hne_f⟩

/-- Characterization of `EdgeLe (hH.maxEdge S hS hne) e`. -/
theorem IsShiftChain.maxEdge_le_iff {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) {e : Finset V} (he : #e = r) :
    EdgeLe (hH.maxEdge S hS hne) e (hH.card_maxEdge S hS hne) he ↔
      ∀ f (hf : f ∈ S), EdgeLe f e (H.edge_card f (hS hf)) he :=
  ⟨fun h _ hf ↦ (hH.le_maxEdge S hS hne hf).trans h, fun h ↦ h _ (hH.maxEdge_mem S hS hne)⟩

/-- Uniqueness of `hH.maxEdge`. -/
theorem IsShiftChain.eq_maxEdge_of_mem_of_le {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) {e : Finset V} (he : e ∈ S)
    (hle : ∀ f (hf : f ∈ S), EdgeLe f e (H.edge_card f (hS hf)) (H.edge_card e (hS he))) :
    e = hH.maxEdge S hS hne :=
  (hH.le_maxEdge S hS hne he).antisymm (hle _ (hH.maxEdge_mem S hS hne))

/-- Existence and uniqueness of the `<_E`-maximum edge of a nonempty subset `S ⊆ H.edges`. -/
theorem IsShiftChain.existsUnique_maxEdge {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (S : Finset (Finset V)) (hS : S ⊆ H.edges) (hne : S.Nonempty) :
    ∃! e : Finset V, ∃ he : e ∈ S,
      ∀ f (hf : f ∈ S), EdgeLe f e (H.edge_card f (hS hf)) (H.edge_card e (hS he)) :=
  ⟨hH.maxEdge S hS hne, ⟨hH.maxEdge_mem S hS hne, fun _ hf ↦ hH.le_maxEdge S hS hne hf⟩,
    fun _ ⟨he, hle⟩ ↦ hH.eq_maxEdge_of_mem_of_le S hS hne he hle⟩

end ExtremalEdges

section OrderTransport

variable {V W : Type*} [LinearOrder V] [LinearOrder W] {r : ℕ}

/-- Pushing an `r`-element finset forward along `φ : V ↪o W` commutes with `Finset.orderEmbOfFin`.
-/
theorem orderEmbOfFin_map_orderEmbedding (φ : V ↪o W) {e : Finset V} (he : #e = r)
    (he' : #(e.map φ.toEmbedding) = r) :
    (e.map φ.toEmbedding).orderEmbOfFin he' = (e.orderEmbOfFin he).trans φ :=
  (Finset.orderEmbOfFin_unique' he' fun i ↦
    Finset.mem_map_of_mem φ.toEmbedding (Finset.orderEmbOfFin_mem e he i)).symm

@[simp]
theorem edgeLe_map_orderEmbedding_iff (φ : V ↪o W) {e f : Finset V}
    (he : #e = r) (hf : #f = r) (he' : #(e.map φ.toEmbedding) = r)
    (hf' : #(f.map φ.toEmbedding) = r) :
    EdgeLe (e.map φ.toEmbedding) (f.map φ.toEmbedding) he' hf' ↔ EdgeLe e f he hf := by
  simp only [edgeLe_def, orderEmbOfFin_map_orderEmbedding φ he he',
    orderEmbOfFin_map_orderEmbedding φ hf hf', RelEmbedding.coe_trans, Function.comp_apply,
    φ.le_iff_le]

@[simp]
theorem edgeLt_map_orderEmbedding_iff (φ : V ↪o W) {e f : Finset V}
    (he : #e = r) (hf : #f = r) (he' : #(e.map φ.toEmbedding) = r)
    (hf' : #(f.map φ.toEmbedding) = r) :
    EdgeLt (e.map φ.toEmbedding) (f.map φ.toEmbedding) he' hf' ↔ EdgeLt e f he hf := by
  rw [edgeLt_def, edgeLt_def, edgeLe_map_orderEmbedding_iff φ he hf he' hf', ne_eq, ne_eq,
    Finset.map_inj]

private lemma isShiftChain_of_mapEquiv_orderIso (φ : V ≃o W) {H : UniformHypergraph r V}
    (h : IsShiftChain (H.mapEquiv φ.toEquiv)) : IsShiftChain H := fun e he f hf ↦ by
  let ι : V ↪o W := φ.toOrderEmbedding
  have he' : e.map φ.toEquiv.toEmbedding ∈ (H.mapEquiv φ.toEquiv).edges :=
    H.map_mem_mapEquiv_edges_iff.mpr he
  have hf' : f.map φ.toEquiv.toEmbedding ∈ (H.mapEquiv φ.toEquiv).edges :=
    H.map_mem_mapEquiv_edges_iff.mpr hf
  exact (h _ he' _ hf').imp
    ((edgeLe_map_orderEmbedding_iff ι (H.edge_card e he) (H.edge_card f hf)
      ((H.mapEquiv φ.toEquiv).edge_card _ he') ((H.mapEquiv φ.toEquiv).edge_card _ hf')).mp)
    ((edgeLe_map_orderEmbedding_iff ι (H.edge_card f hf) (H.edge_card e he)
      ((H.mapEquiv φ.toEquiv).edge_card _ hf') ((H.mapEquiv φ.toEquiv).edge_card _ he')).mp)

@[simp]
theorem isShiftChain_mapEquiv_orderIso_iff (φ : V ≃o W) (H : UniformHypergraph r V) :
    IsShiftChain (H.mapEquiv φ.toEquiv) ↔ IsShiftChain H :=
  ⟨isShiftChain_of_mapEquiv_orderIso φ, fun hH ↦
    isShiftChain_of_mapEquiv_orderIso φ.symm (by simpa using hH)⟩

end OrderTransport

end UniformChain

end Papers.arxiv_2609_31549
