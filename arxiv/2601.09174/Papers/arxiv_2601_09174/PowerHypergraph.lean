module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, "Line Multigraphs of
   Hypergraphs" ("Line Multigraphs of General Hypergraphs"), arXiv:2601.09174v2 (2026-07-27),
   https://arxiv.org/abs/2601.09174. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09174.Preliminaries
public import Papers.arxiv_2601_09174.MultigraphAdj
public import Papers.arxiv_2601_09174.IncidenceMatrix
public import Mathlib.Algebra.Polynomial.RingDivision

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# General Power Hypergraphs, Scaled Multigraphs, and Signless Laplacian Spectra

Formalizes Section 5 (`Line_Arxiv.tex`, lines 599–683) of Kauê
Cardoso, "Line Multigraphs of General Hypergraphs" (`arXiv:2601.09174v2`), inside
`namespace Papers.arxiv_2601_09174` under standard Lean axioms:

* **`Definition \ref{def:general_power}` & composition remark (`Line_Arxiv.tex:608`)**:
  `powerEdge`, `powerHypergraph`, `expandedHypergraph`, `paddedHypergraph`,
  `powerHypergraphEdgeEquiv`, `powerHypergraph_order`, `powerHypergraph_size`, `powerEdge_ncard`,
  `powerHypergraph_maxRank`, `powerHypergraph_isUniform`, `powerHypergraph_isSimpleHypergraph`,
  `degree_inr_powerHypergraph_eq_one`, `degree_inl_powerHypergraph`,
  `powerHypergraph_isConnected`, `powerHypergraphIsoPaddedExpanded`,
  `nonempty_powerHypergraph_iso_padded_expanded`.
* **`Corollary \ref{cor:power_inv}`, `Definition \ref{def:scaled_multigraph}`,
  `Lemma \ref{lem:linhk}`, `Remark \ref{rem:scal-matrix}`**: `scaledMultigraph`,
  `lineMultigraphPowerIsoScaled`, `lineMultigraphExpandedIsoScaled`, `lineMultigraphPowerOneIso`,
  `graphAdjMatrix_lineMultigraph_power_reindex`.
* **`Proposition \ref{teo:espec-power-lin}`**: `charpoly_lineMultigraph_power`,
  `eval_charpoly_lineMultigraph_power`, `isRoot_charpoly_lineMultigraph_power_iff`,
  `exists_mulVec_lineMultigraph_power_iff`.
* **`Theorem \ref{teo:power_spectrum}` (explicitly restricted in `v2` to `k > r * t`, i.e.,
  `1 ≤ q`)**: items (i)–(iii) hold verbatim (`charpoly_signlessLaplacian_power_pos`,
  `rootMultiplicity_signlessLaplacian_power_pos`,
  `rootMultiplicity_pad_signlessLaplacian_power_pos`, `charpoly_signlessLaplacian_power_of_lt`),
  with `rank_signlessLaplacian_eq_card_pos_eigs` identifying `(signlessLaplacian H ℝ).rank` with
  `p`, the number of strictly positive eigenvalues of `Q(H)` (and
  `charpoly_signlessLaplacian_power_pos_card_pos_eigs`,
  `rootMultiplicity_pad_signlessLaplacian_power_pos_card_pos_eigs`,
  `charpoly_signlessLaplacian_power_of_lt_card_pos_eigs`).
* **`v2` Remark (`Line_Arxiv.tex`, lines 681–683, `k = r * t`, i.e., `q = 0`)**:
  `charpoly_signlessLaplacian_power_zero`, `rootMultiplicity_signlessLaplacian_power_zero`, and
  `rootMultiplicity_zero_signlessLaplacian_power_zero` (together with
  `charpoly_signlessLaplacian_power_zero_card_pos_eigs` and
  `rootMultiplicity_zero_signlessLaplacian_power_zero_card_pos_eigs`) establish the exact
  multiplicity `t * n - p` at `0` (with `transpose_mul_incidenceMatrix_powerHypergraph_reindex`
  giving `t • (Bᵀ * B)`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2601_09174

open Polynomial Set
open scoped Finset Hypergraph Matrix Polynomial Sym2

/-! ### 1. General Power Hypergraphs -/

section PowerHypergraphDefs
variable {V : Type*}

private lemma ncard_inl_prod_union_inr_prod {α β : Type*} {s : Set α} {u : Set β}
    (hs : s.Finite) (hu : u.Finite) (t q : ℕ) :
    (Sum.inl '' (s ×ˢ (Set.univ : Set (Fin t))) ∪
      Sum.inr '' (u ×ˢ (Set.univ : Set (Fin q))) : Set ((α × Fin t) ⊕ (β × Fin q))).ncard =
      t * s.ncard + q * u.ncard := by
  have hf₁ : (Sum.inl '' (s ×ˢ (Set.univ : Set (Fin t))) :
      Set ((α × Fin t) ⊕ (β × Fin q))).Finite := (hs.prod (Set.toFinite _)).image Sum.inl
  have hf₂ : (Sum.inr '' (u ×ˢ (Set.univ : Set (Fin q))) :
      Set ((α × Fin t) ⊕ (β × Fin q))).Finite := (hu.prod (Set.toFinite _)).image Sum.inr
  have hd : Disjoint
      (Sum.inl '' (s ×ˢ (Set.univ : Set (Fin t))) : Set ((α × Fin t) ⊕ (β × Fin q)))
      (Sum.inr '' (u ×ˢ (Set.univ : Set (Fin q)))) := by
    rw [Set.disjoint_iff]; rintro x ⟨⟨_, _, rfl⟩, ⟨_, _, ⟨⟩⟩⟩
  rw [Set.ncard_union_eq hd hf₁ hf₂, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_prod, Set.ncard_prod,
    Set.ncard_univ, Set.ncard_univ, Nat.card_fin, Nat.card_fin, mul_comm s.ncard t,
    mul_comm u.ncard q]

/-- A hyperedge `e^k_t` in the general power hypergraph on `(V × Fin t) ⊕ (Set V × Fin q)`. -/
def powerEdge (t q : ℕ) (e : Set V) : Set ((V × Fin t) ⊕ (Set V × Fin q)) :=
  Sum.inl '' (e ×ˢ Set.univ) ∪ Sum.inr '' ({e} ×ˢ Set.univ)

/-- Definitional unfolding of `powerEdge`. -/
lemma powerEdge_def (t q : ℕ) (e : Set V) :
    powerEdge t q e = Sum.inl '' (e ×ˢ Set.univ) ∪ Sum.inr '' ({e} ×ˢ Set.univ) := (rfl)

/-- Membership of an expanded vertex `Sum.inl p` in `powerEdge t q e`. -/
@[simp, grind =] theorem inl_mem_powerEdge_iff (t q : ℕ) (e : Set V) (p : V × Fin t) :
    Sum.inl p ∈ powerEdge t q e ↔ p.1 ∈ e := by simp [powerEdge_def]

/-- Membership of a padding vertex `Sum.inr p` in `powerEdge t q e`. -/
@[simp, grind =] theorem inr_mem_powerEdge_iff (t q : ℕ) (e : Set V) (p : Set V × Fin q) :
    Sum.inr p ∈ powerEdge t q e ↔ p.1 = e := by simp [powerEdge_def]

private def unpowerEdge {t : ℕ} (ht : 1 ≤ t) (q : ℕ)
    (f : Set ((V × Fin t) ⊕ (Set V × Fin q))) : Set V := {v : V | Sum.inl (v, ⟨0, ht⟩) ∈ f}
private lemma unpowerEdge_powerEdge {t : ℕ} (ht : 1 ≤ t) (q : ℕ) (e : Set V) :
    unpowerEdge ht q (powerEdge t q e) = e := by ext v; simp [unpowerEdge]

/-- When `1 ≤ t`, `powerEdge t q` is injective on `Set V`. -/
theorem powerEdge_injective {t : ℕ} (ht : 1 ≤ t) (q : ℕ) :
    Function.Injective (powerEdge (V := V) t q) := fun e₁ e₂ h ↦ by
  rw [← unpowerEdge_powerEdge ht q e₁, ← unpowerEdge_powerEdge ht q e₂, h]

/-- For `e₁ ≠ e₂`, `powerEdge t q e₁ ∩ powerEdge t q e₂` equals expanded copies of `e₁ ∩ e₂`. -/
theorem powerEdge_inter_of_ne (t q : ℕ) {e₁ e₂ : Set V} (hne : e₁ ≠ e₂) :
    powerEdge t q e₁ ∩ powerEdge t q e₂ = Sum.inl '' ((e₁ ∩ e₂) ×ˢ Set.univ) := by
  ext x; cases x with
  | inl p => simp [Set.mem_inter_iff]
  | inr p =>
    simp only [Set.mem_inter_iff, inr_mem_powerEdge_iff, Set.mem_image, reduceCtorEq,
      and_false, exists_false, iff_false, not_and]
    rintro rfl rfl; exact hne rfl
private lemma powerEdge_finite (t q : ℕ) {e : Set V} (he : e.Finite) : (powerEdge t q e).Finite :=
  ((he.prod (Set.toFinite _)).image Sum.inl).union
    (((Set.finite_singleton e).prod (Set.toFinite _)).image Sum.inr)

/-- If `e` is finite, `(powerEdge t q e).ncard = t * e.ncard + q`. -/
theorem powerEdge_ncard (t q : ℕ) {e : Set V} (he : e.Finite) :
    (powerEdge t q e).ncard = t * e.ncard + q := by
  rw [powerEdge_def, ncard_inl_prod_union_inr_prod he (Set.finite_singleton e) t q,
    Set.ncard_singleton, mul_one]

/-- General power hypergraph `powerHypergraph H t q` with expansion `t` and padding `q`. -/
def powerHypergraph (H : Hypergraph V) (t q : ℕ) :
    Hypergraph ((V × Fin t) ⊕ (Set V × Fin q)) where
  vertexSet := Sum.inl '' (V(H) ×ˢ Set.univ) ∪ Sum.inr '' (E(H) ×ˢ Set.univ)
  edgeSet := powerEdge t q '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩ x hx; cases x with
    | inl p =>
      exact Or.inl ⟨p, ⟨H.mem_vertexSet_of_mem_edgeSet he ((inl_mem_powerEdge_iff _ _ _ _).mp hx),
        trivial⟩, rfl⟩
    | inr p =>
      exact Or.inr ⟨p, ⟨((inr_mem_powerEdge_iff _ _ _ _).mp hx).symm ▸ he, trivial⟩, rfl⟩

/-- The vertex-expanded hypergraph `powerHypergraph H t 0` with zero padding vertices. -/
def expandedHypergraph (H : Hypergraph V) (t : ℕ) :
    Hypergraph ((V × Fin t) ⊕ (Set V × Fin 0)) := powerHypergraph H t 0

/-- The hyperedge-padded hypergraph `powerHypergraph H 1 q` with unit vertex expansion. -/
def paddedHypergraph (H : Hypergraph V) (q : ℕ) :
    Hypergraph ((V × Fin 1) ⊕ (Set V × Fin q)) := powerHypergraph H 1 q

/-- Definitional unfolding of `expandedHypergraph`. -/
lemma expandedHypergraph_def (H : Hypergraph V) (t : ℕ) :
    expandedHypergraph H t = powerHypergraph H t 0 := (rfl)

/-- Definitional unfolding of `paddedHypergraph`. -/
lemma paddedHypergraph_def (H : Hypergraph V) (q : ℕ) :
    paddedHypergraph H q = powerHypergraph H 1 q := (rfl)

/-- Vertex set of `powerHypergraph H t q`. -/
theorem powerHypergraph_vertexSet (H : Hypergraph V) (t q : ℕ) :
    V(powerHypergraph H t q) =
      Sum.inl '' (V(H) ×ˢ Set.univ) ∪ Sum.inr '' (E(H) ×ˢ Set.univ) := (rfl)

/-- Hyperedge set of `powerHypergraph H t q`. -/
theorem powerHypergraph_edgeSet (H : Hypergraph V) (t q : ℕ) :
    E(powerHypergraph H t q) = powerEdge t q '' E(H) := (rfl)

/-- Membership of `Sum.inl p` in `V(powerHypergraph H t q)`. -/
@[simp, grind =] theorem inl_mem_powerHypergraph_vertexSet_iff (H : Hypergraph V) (t q : ℕ)
    (p : V × Fin t) : Sum.inl p ∈ V(powerHypergraph H t q) ↔ p.1 ∈ V(H) := by
  simp [powerHypergraph_vertexSet]

/-- Membership of `Sum.inr p` in `V(powerHypergraph H t q)`. -/
@[simp, grind =] theorem inr_mem_powerHypergraph_vertexSet_iff (H : Hypergraph V) (t q : ℕ)
    (p : Set V × Fin q) : Sum.inr p ∈ V(powerHypergraph H t q) ↔ p.1 ∈ E(H) := by
  simp [powerHypergraph_vertexSet]

/-- Membership in `E(powerHypergraph H t q)`. -/
@[simp, grind =] theorem mem_powerHypergraph_edgeSet_iff (H : Hypergraph V) (t q : ℕ)
    (f : Set ((V × Fin t) ⊕ (Set V × Fin q))) :
    f ∈ E(powerHypergraph H t q) ↔ ∃ e ∈ E(H), powerEdge t q e = f := Iff.rfl
private def powerHypergraphVertexEquiv (H : Hypergraph V) (t q : ℕ) :
    (V(H) × Fin t) ⊕ (E(H) × Fin q) ≃ V(powerHypergraph H t q) where
  toFun
    | Sum.inl (v, i) =>
      ⟨Sum.inl (v.1, i), (inl_mem_powerHypergraph_vertexSet_iff H t q _).mpr v.2⟩
    | Sum.inr (e, j) =>
      ⟨Sum.inr (e.1, j), (inr_mem_powerHypergraph_vertexSet_iff H t q _).mpr e.2⟩
  invFun x := match hx : x.1 with
    | Sum.inl (v, i) =>
      Sum.inl (⟨v, (inl_mem_powerHypergraph_vertexSet_iff H t q (v, i)).mp (hx ▸ x.2)⟩, i)
    | Sum.inr (e, j) =>
      Sum.inr (⟨e, (inr_mem_powerHypergraph_vertexSet_iff H t q (e, j)).mp (hx ▸ x.2)⟩, j)
  left_inv | Sum.inl (_, _) => rfl | Sum.inr (_, _) => rfl
  right_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl

/-- Canonical bijection between `E(H)` and `E(powerHypergraph H t q)` when `1 ≤ t`. -/
def powerHypergraphEdgeEquiv (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t) (q : ℕ) :
    E(H) ≃ E(powerHypergraph H t q) where
  toFun e := ⟨powerEdge t q e.1, (mem_powerHypergraph_edgeSet_iff H t q _).mpr ⟨e.1, e.2, rfl⟩⟩
  invFun f := ⟨unpowerEdge ht q f.1, by
    obtain ⟨e, he, hef⟩ := (mem_powerHypergraph_edgeSet_iff H t q f.1).mp f.2
    rwa [← hef, unpowerEdge_powerEdge]⟩
  left_inv e := Subtype.ext (unpowerEdge_powerEdge ht q e.1)
  right_inv f := Subtype.ext (by
    obtain ⟨e, _, hef⟩ := (mem_powerHypergraph_edgeSet_iff H t q f.1).mp f.2
    change powerEdge t q (unpowerEdge ht q f.1) = f.1; rw [← hef, unpowerEdge_powerEdge])

/-- Underlying set of `powerHypergraphEdgeEquiv H ht q e`. -/
@[simp] theorem coe_powerHypergraphEdgeEquiv (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t) (q : ℕ)
    (e : E(H)) :
    (powerHypergraphEdgeEquiv H ht q e : Set ((V × Fin t) ⊕ (Set V × Fin q))) =
      powerEdge t q e.1 := (rfl)

/-- If `V(H)` is finite, then `V(powerHypergraph H t q)` is finite. -/
theorem powerHypergraph_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) (t q : ℕ) :
    V(powerHypergraph H t q).Finite := by
  have _ : Finite V(H) := hV; have _ : Finite E(H) := H.finite_edgeSet_of_finite_vertexSet hV
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (powerHypergraphVertexEquiv H t q))

/-- Order formula `(powerHypergraph H t q).order = t * H.order + q * H.size`. -/
theorem powerHypergraph_order {H : Hypergraph V} (hV : V(H).Finite) (t q : ℕ) :
    (powerHypergraph H t q).order = t * H.order + q * H.size := by
  rw [Hypergraph.order_def, powerHypergraph_vertexSet,
    ncard_inl_prod_union_inr_prod hV (H.finite_edgeSet_of_finite_vertexSet hV) t q,
    ← Hypergraph.order_def, ← Hypergraph.size_def]
private lemma card_vertexSet_powerHypergraph (H : Hypergraph V) (t q : ℕ) [Fintype V(H)]
    [Fintype E(H)] [Fintype V(powerHypergraph H t q)] :
    Fintype.card V(powerHypergraph H t q) = t * Fintype.card V(H) + q * Fintype.card E(H) := by
  rw [Fintype.card_congr (powerHypergraphVertexEquiv H t q).symm, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm (Fintype.card V(H)) t, mul_comm (Fintype.card E(H)) q]

/-- When `1 ≤ t`, `(powerHypergraph H t q).size = H.size`. -/
theorem powerHypergraph_size (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t) (q : ℕ) :
    (powerHypergraph H t q).size = H.size := by
  rw [Hypergraph.size_def, powerHypergraph_edgeSet,
    Set.ncard_image_of_injective E(H) (powerEdge_injective ht q), ← Hypergraph.size_def]
private lemma card_edgeSet_powerHypergraph (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t) (q : ℕ)
    [Fintype E(H)] [Fintype E(powerHypergraph H t q)] :
    Fintype.card E(powerHypergraph H t q) = Fintype.card E(H) :=
  Fintype.card_congr (powerHypergraphEdgeEquiv H ht q).symm

/-- For finite-vertex `H` with `E(H).Nonempty`, `(powerHypergraph H t q).maxRank = t * r + q`. -/
theorem powerHypergraph_maxRank {H : Hypergraph V} (hV : V(H).Finite) (hne : E(H).Nonempty)
    (t q : ℕ) : (powerHypergraph H t q).maxRank = t * H.maxRank + q := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  obtain ⟨eₘ, heₘ, hcardₘ⟩ : H.maxRank ∈ Set.ncard '' E(H) :=
    Hypergraph.maxRank_def H ▸ Nat.sSup_mem (hne.image Set.ncard) (hE.image Set.ncard).bddAbove
  refine le_antisymm ?_ ?_
  · rw [Hypergraph.maxRank_def, powerHypergraph_edgeSet]
    refine csSup_le ((hne.image (powerEdge t q)).image Set.ncard) ?_
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩; rw [powerEdge_ncard t q (H.finite_of_mem_edgeSet hV he)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left t (H.le_maxRank_of_mem hE he)) q
  · have hle := (powerHypergraph H t q).le_maxRank_of_mem (hE.image (powerEdge t q))
      ((mem_powerHypergraph_edgeSet_iff H t q _).mpr ⟨eₘ, heₘ, rfl⟩)
    rwa [powerEdge_ncard t q (H.finite_of_mem_edgeSet hV heₘ), hcardₘ] at hle

/-- If `H` is `r`-uniform, then `powerHypergraph H t q` is `(t * r + q)`-uniform. -/
theorem powerHypergraph_isUniform {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) (t q : ℕ) :
    (powerHypergraph H t q).IsUniform (t * r + q) := by
  rw [Hypergraph.isUniform_def]; rintro _ ⟨e, he, rfl⟩
  exact ⟨powerEdge_finite t q (hu.finite_of_mem he),
    by rw [powerEdge_ncard t q (hu.finite_of_mem he), hu.ncard_eq he]⟩

/-- If `1 ≤ t` and `H` is simple, then `powerHypergraph H t q` is a simple hypergraph. -/
theorem powerHypergraph_isSimpleHypergraph {H : Hypergraph V} {t : ℕ} (ht : 1 ≤ t) (q : ℕ)
    (hs : IsSimpleHypergraph H) : IsSimpleHypergraph (powerHypergraph H t q) := by
  rw [isSimpleHypergraph_def]; refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩; obtain ⟨v, hv⟩ := hs.hasNonemptyEdges e he
    exact ⟨Sum.inl (v, ⟨0, ht⟩), (inl_mem_powerEdge_iff t q e _).mpr hv⟩
  · rintro _ ⟨e, he, rfl⟩; have hfin := hs.finite_of_mem_edgeSet he
    refine ⟨powerEdge_finite t q hfin, ?_⟩; rw [powerEdge_ncard t q hfin]
    exact le_trans (by omega : 2 ≤ 1 * 2)
      (Nat.le_add_right_of_le (Nat.mul_le_mul ht (hs.two_le_ncard he)))
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hsub
    exact congrArg (powerEdge t q) (hs.eq_of_subset he₁ he₂ fun v hv ↦
      (inl_mem_powerEdge_iff t q e₂ (v, ⟨0, ht⟩)).mp
        (hsub ((inl_mem_powerEdge_iff t q e₁ (v, ⟨0, ht⟩)).mpr hv)))

/-- Every padding vertex `Sum.inr (e, j)` (`e ∈ E(H)`, `j : Fin q`) has degree `1`. -/
@[simp] theorem degree_inr_powerHypergraph_eq_one (H : Hypergraph V) (t q : ℕ) {e : Set V}
    (he : e ∈ E(H)) (j : Fin q) : (powerHypergraph H t q).degree (Sum.inr (e, j)) = 1 := by
  have hinc : (powerHypergraph H t q).incEdges (Sum.inr (e, j)) = {powerEdge t q e} := by
    ext f; simp only [Hypergraph.mem_incEdges_iff, mem_powerHypergraph_edgeSet_iff,
      Set.mem_singleton_iff]
    exact ⟨by rintro ⟨⟨_, _, rfl⟩, hm⟩; rw [inr_mem_powerEdge_iff] at hm; exact hm ▸ rfl,
      by rintro rfl; exact ⟨⟨e, he, rfl⟩, (inr_mem_powerEdge_iff t q e (e, j)).mpr rfl⟩⟩
  rw [Hypergraph.degree_def, hinc, Set.ncard_singleton]

/-- When `1 ≤ t`, every expanded vertex `Sum.inl (v, i)` inherits the degree `H.degree v`. -/
@[simp] theorem degree_inl_powerHypergraph (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t) (q : ℕ) (v : V)
    (i : Fin t) : (powerHypergraph H t q).degree (Sum.inl (v, i)) = H.degree v := by
  have hinc : (powerHypergraph H t q).incEdges (Sum.inl (v, i)) =
      powerEdge t q '' H.incEdges v := by
    ext f; simp only [Hypergraph.mem_incEdges_iff, mem_powerHypergraph_edgeSet_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hv⟩
      exact ⟨e, Hypergraph.mem_incEdges_iff.mpr ⟨he, (inl_mem_powerEdge_iff _ _ _ _).mp hv⟩, rfl⟩
    · rintro ⟨e, he_inc, rfl⟩
      exact ⟨⟨e, (Hypergraph.mem_incEdges_iff.mp he_inc).1, rfl⟩,
        (inl_mem_powerEdge_iff t q e (v, i)).mpr (Hypergraph.mem_incEdges_iff.mp he_inc).2⟩
  rw [Hypergraph.degree_def, hinc, Set.ncard_image_of_injective _ (powerEdge_injective ht q),
    ← Hypergraph.degree_def]
private lemma vertReachable_inl_of_reflTransGen {H : Hypergraph V} {t : ℕ} (ht : 1 ≤ t) (q : ℕ)
    (hiso : ∀ v ∈ V(H), ¬ H.IsIsolated v) {u v : V} (hu : u ∈ V(H))
    (hr : Relation.ReflTransGen H.Adj u v) (i₁ i₂ : Fin t) :
    (powerHypergraph H t q).VertReachable (Sum.inl (u, i₁)) (Sum.inl (v, i₂)) := by
  induction hr generalizing i₂ with
  | refl =>
    have hex : ∃ e ∈ E(H), u ∈ e := by by_contra hnot; push Not at hnot; exact hiso u hu hnot
    obtain ⟨e, he, hue⟩ := hex
    exact Hypergraph.VertReachable.of_mem_edgeSet
      ((mem_powerHypergraph_edgeSet_iff H t q _).mpr ⟨e, he, rfl⟩)
      ((inl_mem_powerEdge_iff t q e _).mpr hue) ((inl_mem_powerEdge_iff t q e _).mpr hue)
  | @tail w z _ hwz ih =>
    obtain ⟨e, he, hw, hz⟩ := hwz
    exact (ih ⟨0, ht⟩).trans (Hypergraph.VertReachable.of_mem_edgeSet
      ((mem_powerHypergraph_edgeSet_iff H t q _).mpr ⟨e, he, rfl⟩)
      ((inl_mem_powerEdge_iff t q e _).mpr hw) ((inl_mem_powerEdge_iff t q e _).mpr hz))

/-- Connectedness of `powerHypergraph H t q` for `1 ≤ t` and connected nonempty `H`. -/
theorem powerHypergraph_isConnected {H : Hypergraph V} {t : ℕ} (ht : 1 ≤ t) (q : ℕ)
    (hconn : H.IsConnected) (heE : E(H).Nonempty) (hne : H.HasNonemptyEdges) :
    (powerHypergraph H t q).IsConnected := by
  have hiso := not_isIsolated_of_isConnected_nonempty hconn heE hne
  obtain ⟨⟨v₀, hv₀⟩, hreach⟩ := (Hypergraph.isConnected_def H).mp hconn
  rw [Hypergraph.isConnected_def]
  have hfrom₀ : ∀ x ∈ V(powerHypergraph H t q),
      (powerHypergraph H t q).VertReachable (Sum.inl (v₀, ⟨0, ht⟩)) x := fun x hx ↦ by
    cases x with
    | inl p =>
      exact vertReachable_inl_of_reflTransGen ht q hiso hv₀
        (hreach hv₀ ((inl_mem_powerHypergraph_vertexSet_iff H t q p).mp hx)).2.2 ⟨0, ht⟩ p.2
    | inr p =>
      have hp := (inr_mem_powerHypergraph_vertexSet_iff H t q p).mp hx
      obtain ⟨u, hu⟩ := hne p.1 hp
      exact (vertReachable_inl_of_reflTransGen ht q hiso hv₀
        (hreach hv₀ (H.mem_vertexSet_of_mem_edgeSet hp hu)).2.2 ⟨0, ht⟩ ⟨0, ht⟩).trans
        (Hypergraph.VertReachable.of_mem_edgeSet
          ((mem_powerHypergraph_edgeSet_iff H t q _).mpr ⟨p.1, hp, rfl⟩)
          ((inl_mem_powerEdge_iff t q p.1 (u, ⟨0, ht⟩)).mpr hu)
          ((inr_mem_powerEdge_iff t q p.1 p).mpr rfl))
  exact ⟨⟨Sum.inl (v₀, ⟨0, ht⟩), (inl_mem_powerHypergraph_vertexSet_iff H t q _).mpr hv₀⟩,
    fun x hx y hy ↦ (hfrom₀ x hx).symm.trans (hfrom₀ y hy)⟩

private def powerHypergraphPaddedExpandedVertexEquiv (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t)
    (q : ℕ) : V(powerHypergraph H t q) ≃ V(paddedHypergraph (expandedHypergraph H t) q) where
  toFun
    | ⟨Sum.inl (v, i), hx⟩ =>
      ⟨Sum.inl (Sum.inl (v, i), 0), by
        rw [paddedHypergraph_def, inl_mem_powerHypergraph_vertexSet_iff, expandedHypergraph_def,
          inl_mem_powerHypergraph_vertexSet_iff]
        exact (inl_mem_powerHypergraph_vertexSet_iff H t q (v, i)).mp hx⟩
    | ⟨Sum.inr (e, j), hx⟩ =>
      ⟨Sum.inr (powerEdge t 0 e, j), by
        rw [paddedHypergraph_def, inr_mem_powerHypergraph_vertexSet_iff, expandedHypergraph_def,
          mem_powerHypergraph_edgeSet_iff]
        exact ⟨e, (inr_mem_powerHypergraph_vertexSet_iff H t q (e, j)).mp hx, rfl⟩⟩
  invFun
    | ⟨Sum.inl (Sum.inl (v, i), _), hy⟩ =>
      ⟨Sum.inl (v, i), by
        rw [inl_mem_powerHypergraph_vertexSet_iff]
        rw [paddedHypergraph_def, inl_mem_powerHypergraph_vertexSet_iff, expandedHypergraph_def,
          inl_mem_powerHypergraph_vertexSet_iff] at hy
        exact hy⟩
    | ⟨Sum.inl (Sum.inr (_, k), _), _⟩ => Fin.elim0 k
    | ⟨Sum.inr (f, j), hy⟩ =>
      ⟨Sum.inr (unpowerEdge ht 0 f, j), by
        rw [paddedHypergraph_def, inr_mem_powerHypergraph_vertexSet_iff, expandedHypergraph_def,
          mem_powerHypergraph_edgeSet_iff] at hy
        obtain ⟨e, he, rfl⟩ := hy
        rw [inr_mem_powerHypergraph_vertexSet_iff, unpowerEdge_powerEdge]
        exact he⟩
  left_inv x := by
    rcases x with ⟨(⟨v, i⟩ | ⟨e, j⟩), hx⟩
    · rfl
    · exact Subtype.ext (congrArg Sum.inr (Prod.ext (unpowerEdge_powerEdge ht 0 e) rfl))
  right_inv y := by
    rcases y with ⟨(⟨⟨v, i⟩ | ⟨_, k⟩, b⟩ | ⟨f, j⟩), hy⟩
    · obtain rfl : b = 0 := Subsingleton.elim b 0
      rfl
    · exact Fin.elim0 k
    · rw [paddedHypergraph_def, inr_mem_powerHypergraph_vertexSet_iff, expandedHypergraph_def,
        mem_powerHypergraph_edgeSet_iff] at hy
      obtain ⟨e, _, rfl⟩ := hy
      exact Subtype.ext (congrArg Sum.inr (Prod.ext
        (congrArg (powerEdge t 0) (unpowerEdge_powerEdge ht 0 e)) rfl))

private lemma mapSet_powerHypergraphPaddedExpandedVertexEquiv_powerEdge (H : Hypergraph V)
    {t : ℕ} (ht : 1 ≤ t) (q : ℕ) {e : Set V} (he : e ∈ E(H)) :
    Hypergraph.mapSet (powerHypergraphPaddedExpandedVertexEquiv H ht q) (powerEdge t q e) =
      powerEdge 1 q (powerEdge t 0 e) := by
  ext z
  rw [Hypergraph.mem_mapSet_iff]
  rcases z with ⟨⟨v, i⟩ | ⟨_, k⟩, b⟩ | ⟨f, j⟩
  · constructor
    · rintro ⟨⟨⟨v', i'⟩ | ⟨e', j'⟩, hx⟩, hmem, hval⟩
      · simp only [powerHypergraphPaddedExpandedVertexEquiv, Equiv.coe_fn_mk, Sum.inl.injEq,
          Prod.mk.injEq] at hval
        rcases hval with ⟨⟨rfl, -⟩, -⟩
        rw [inl_mem_powerEdge_iff] at hmem
        rw [inl_mem_powerEdge_iff, inl_mem_powerEdge_iff]
        exact hmem
      · simp only [powerHypergraphPaddedExpandedVertexEquiv, Equiv.coe_fn_mk,
          reduceCtorEq] at hval
    · intro hmem
      rw [inl_mem_powerEdge_iff, inl_mem_powerEdge_iff] at hmem
      have hv : Sum.inl (v, i) ∈ V(powerHypergraph H t q) :=
        (inl_mem_powerHypergraph_vertexSet_iff H t q (v, i)).mpr
          (H.mem_vertexSet_of_mem_edgeSet he hmem)
      refine ⟨⟨Sum.inl (v, i), hv⟩, (inl_mem_powerEdge_iff t q e (v, i)).mpr hmem, ?_⟩
      obtain rfl : b = 0 := Subsingleton.elim b 0
      rfl
  · exact Fin.elim0 k
  · constructor
    · rintro ⟨⟨⟨v', i'⟩ | ⟨e', j'⟩, hx⟩, hmem, hval⟩
      · simp only [powerHypergraphPaddedExpandedVertexEquiv, Equiv.coe_fn_mk,
          reduceCtorEq] at hval
      · simp only [powerHypergraphPaddedExpandedVertexEquiv, Equiv.coe_fn_mk, Sum.inr.injEq,
          Prod.mk.injEq] at hval
        rw [inr_mem_powerEdge_iff] at hmem ⊢
        change e' = e at hmem
        subst hmem
        exact hval.1.symm
    · intro hmem
      rw [inr_mem_powerEdge_iff] at hmem
      change f = powerEdge t 0 e at hmem
      have heV : Sum.inr (e, j) ∈ V(powerHypergraph H t q) :=
        (inr_mem_powerHypergraph_vertexSet_iff H t q (e, j)).mpr he
      refine ⟨⟨Sum.inr (e, j), heV⟩, (inr_mem_powerEdge_iff t q e (e, j)).mpr rfl, ?_⟩
      subst hmem
      rfl

/-- Composition isomorphism `H^k_t ≃ (H_t)^k` for `1 ≤ t`. -/
noncomputable def powerHypergraphIsoPaddedExpanded (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t)
    (q : ℕ) : (powerHypergraph H t q).Iso (paddedHypergraph (expandedHypergraph H t) q) where
  toEquiv := powerHypergraphPaddedExpandedVertexEquiv H ht q
  map_edgeSet' := by
    ext g
    simp only [Set.mem_image, powerHypergraph_edgeSet, paddedHypergraph_def, expandedHypergraph_def]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨powerEdge t 0 e, ⟨e, he, rfl⟩,
        (mapSet_powerHypergraphPaddedExpandedVertexEquiv_powerEdge H ht q he).symm⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨powerEdge t q e, ⟨e, he, rfl⟩,
        mapSet_powerHypergraphPaddedExpandedVertexEquiv_powerEdge H ht q he⟩

/-- Existence of the composition isomorphism `H^k_t ≃ (H_t)^k` for `1 ≤ t`. -/
theorem nonempty_powerHypergraph_iso_padded_expanded (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t)
    (q : ℕ) :
    Nonempty ((powerHypergraph H t q).Iso (paddedHypergraph (expandedHypergraph H t) q)) :=
  ⟨powerHypergraphIsoPaddedExpanded H ht q⟩
end PowerHypergraphDefs

/-! ### 2. Scaled Multigraphs and Line Multigraph Isomorphisms -/

section ScaledMultigraphAndLineIso
variable {V α β : Type*}

/-- The `t`-scaled multigraph `scaledMultigraph t G` replicating each edge of `G` over `Fin t`. -/
def scaledMultigraph (t : ℕ) (G : Graph α β) : Graph α (β × Fin t) where
  vertexSet := Graph.vertexSet G
  edgeSet := Graph.edgeSet G ×ˢ Set.univ
  IsLink p u v := G.IsLink p.1 u v
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := G.eq_or_eq_of_isLink_of_isLink h₁ h₂
  edge_mem_iff_exists_isLink p := by simp [G.edge_mem_iff_exists_isLink]
  left_mem_of_isLink _ _ _ h := h.left_mem

/-- The vertex set of `scaledMultigraph t G` equals `Graph.vertexSet G`. -/
@[simp] theorem scaledMultigraph_vertexSet (t : ℕ) (G : Graph α β) :
    Graph.vertexSet (scaledMultigraph t G) = Graph.vertexSet G := (rfl)

/-- Canonical vertex-subtype equivalence between `scaledMultigraph t G` and `G`. -/
def scaledMultigraphVertexEquiv (t : ℕ) (G : Graph α β) :
    Graph.vertexSet (scaledMultigraph t G) ≃ Graph.vertexSet G :=
  ⟨fun u ↦ ⟨u.1, u.2⟩, fun u ↦ ⟨u.1, u.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] private lemma coe_scaledMultigraphVertexEquiv_symm (t : ℕ) (G : Graph α β)
    (u : Graph.vertexSet G) : ((scaledMultigraphVertexEquiv t G).symm u : α) = u.1 := (rfl)

/-- The edge set of `scaledMultigraph t G` is `Graph.edgeSet G ×ˢ Set.univ`. -/
theorem scaledMultigraph_edgeSet (t : ℕ) (G : Graph α β) :
    Graph.edgeSet (scaledMultigraph t G) = Graph.edgeSet G ×ˢ Set.univ := (rfl)

/-- Edge-set membership in `scaledMultigraph t G`. -/
@[simp, grind =] theorem mem_scaledMultigraph_edgeSet_iff (t : ℕ) (G : Graph α β)
    (p : β × Fin t) : p ∈ Graph.edgeSet (scaledMultigraph t G) ↔ p.1 ∈ Graph.edgeSet G := by
  simp [scaledMultigraph_edgeSet]

/-- Link characterization in `scaledMultigraph t G`. -/
@[simp, grind =] theorem scaledMultigraph_isLink_iff (t : ℕ) (G : Graph α β) (p : β × Fin t)
    (u v : α) : (scaledMultigraph t G).IsLink p u v ↔ G.IsLink p.1 u v := Iff.rfl

/-- Scaling preserves looplessness. -/
instance instLooplessScaledMultigraph (t : ℕ) (G : Graph α β) [G.Loopless] :
    (scaledMultigraph t G).Loopless where
  not_isLoopAt p u h := by
    rw [← Graph.isLink_self_iff, scaledMultigraph_isLink_iff, Graph.isLink_self_iff] at h
    exact G.not_isLoopAt p.1 u h

/-- Edge multiplicities in `scaledMultigraph t G` are scaled by `t`. -/
@[simp] theorem scaledMultigraph_edgeMultiplicity (t : ℕ) (G : Graph α β) (u v : α) :
    graphEdgeMultiplicity (scaledMultigraph t G) u v = t * graphEdgeMultiplicity G u v := by
  have hlink :
      graphLinkEdgeSet (scaledMultigraph t G) u v = graphLinkEdgeSet G u v ×ˢ Set.univ := by
    ext ⟨_, _⟩; simp [mem_graphLinkEdgeSet_iff]
  rw [graphEdgeMultiplicity_def, hlink, Set.ncard_prod, Set.ncard_univ, Nat.card_fin, mul_comm,
    ← graphEdgeMultiplicity_def]

/-- Reindexing `graphAdjMatrix (scaledMultigraph t G) R` yields `t • graphAdjMatrix G R`. -/
theorem graphAdjMatrix_scaledMultigraph (t : ℕ) (G : Graph α β) (R : Type*) [Semiring R] :
    (graphAdjMatrix (scaledMultigraph t G) R).reindex
        (scaledMultigraphVertexEquiv t G) (scaledMultigraphVertexEquiv t G) =
      (t : R) • graphAdjMatrix G R := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : (scaledMultigraphVertexEquiv t G).symm u ≠
        (scaledMultigraphVertexEquiv t G).symm v :=
      fun h ↦ huv ((scaledMultigraphVertexEquiv t G).symm.injective h)
    rw [graphAdjMatrix_apply_of_ne _ R hne, graphAdjMatrix_apply_of_ne G R huv,
      coe_scaledMultigraphVertexEquiv_symm, coe_scaledMultigraphVertexEquiv_symm,
      scaledMultigraph_edgeMultiplicity, Nat.cast_mul]
private def scaledMultigraphOneIso (G : Graph α β) : (scaledMultigraph 1 G).Iso G :=
  ⟨scaledMultigraphVertexEquiv 1 G,
    ⟨fun p ↦ ⟨p.1.1, (mem_scaledMultigraph_edgeSet_iff 1 G p.1).mp p.2⟩,
      fun e ↦ ⟨(e.1, 0), (mem_scaledMultigraph_edgeSet_iff 1 G _).mpr e.2⟩,
      fun p ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim 0 p.1.2)), fun _ ↦ rfl⟩,
    fun _ _ _ ↦ Iff.rfl⟩
private lemma mem_power_lineMultigraph_dest {H : Hypergraph V} {t q : ℕ}
    {p : Sym2 (Set ((V × Fin t) ⊕ (Set V × Fin q))) × ((V × Fin t) ⊕ (Set V × Fin q))}
    (hp : p ∈ Graph.edgeSet (lineMultigraph (powerHypergraph H t q))) :
    ∃ e₁ ∈ E(H), ∃ e₂ ∈ E(H), e₁ ≠ e₂ ∧
      (∃ v ∈ e₁ ∩ e₂, ∃ i : Fin t, p.2 = Sum.inl (v, i)) ∧
      p.1 = s(powerEdge t q e₁, powerEdge t q e₂) := by
  obtain ⟨f₁, ⟨e₁, he₁, rfl⟩, f₂, ⟨e₂, he₂, rfl⟩, hne, hx, hp1⟩ :=
    (mem_lineMultigraph_edgeSet_iff (powerHypergraph H t q) p).mp hp
  have he_ne : e₁ ≠ e₂ := fun h ↦ hne (h ▸ rfl)
  rw [powerEdge_inter_of_ne t q he_ne] at hx; obtain ⟨⟨v, i⟩, ⟨hv, _⟩, hx_eq⟩ := hx
  exact ⟨e₁, he₁, e₂, he₂, he_ne, ⟨v, hv, i, hx_eq.symm⟩, hp1⟩
private lemma powerLineEdge_snd_isLeft {H : Hypergraph V} {t q : ℕ}
    (p : Graph.edgeSet (lineMultigraph (powerHypergraph H t q))) : p.1.2.isLeft = true := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, hwj⟩, _⟩ := mem_power_lineMultigraph_dest p.2; rw [hwj]; rfl
private lemma powerLineEdge_toFun_mem {H : Hypergraph V} {t : ℕ} (ht : 1 ≤ t) {q : ℕ}
    (p : Graph.edgeSet (lineMultigraph (powerHypergraph H t q))) :
    let vi := p.1.2.getLeft (powerLineEdge_snd_isLeft p)
    ((p.1.1.map (unpowerEdge ht q), vi.1), vi.2) ∈
      Graph.edgeSet (scaledMultigraph t (lineMultigraph H)) := by
  obtain ⟨e₁, he₁, e₂, he₂, he_ne, ⟨v, hv, i, hwj⟩, hp1⟩ := mem_power_lineMultigraph_dest p.2
  rcases p with ⟨⟨s, z⟩, hp⟩; dsimp only at hwj hp1 ⊢; subst hwj
  rw [mem_scaledMultigraph_edgeSet_iff, mem_lineMultigraph_edgeSet_iff]; dsimp only
  refine ⟨e₁, he₁, e₂, he₂, he_ne, hv, ?_⟩
  rw [hp1, Sym2.map_mk, unpowerEdge_powerEdge, unpowerEdge_powerEdge]
private lemma powerLineEdge_invFun_mem {H : Hypergraph V} {t : ℕ} (ht : 1 ≤ t) {q : ℕ}
    (r : Graph.edgeSet (scaledMultigraph t (lineMultigraph H))) :
    (r.1.1.1.map (powerEdge t q), Sum.inl (r.1.1.2, r.1.2)) ∈
      Graph.edgeSet (lineMultigraph (powerHypergraph H t q)) := by
  have hr := (mem_scaledMultigraph_edgeSet_iff t (lineMultigraph H) r.1).mp r.2
  obtain ⟨e₁, he₁, e₂, he₂, he_ne, hv, hr1⟩ := (mem_lineMultigraph_edgeSet_iff H r.1.1).mp hr
  rw [mem_lineMultigraph_edgeSet_iff]
  refine ⟨powerEdge t q e₁, ⟨e₁, he₁, rfl⟩, powerEdge t q e₂, ⟨e₂, he₂, rfl⟩,
    (powerEdge_injective ht q).ne he_ne,
    ⟨(inl_mem_powerEdge_iff t q e₁ _).mpr hv.1, (inl_mem_powerEdge_iff t q e₂ _).mpr hv.2⟩, ?_⟩
  rw [hr1, Sym2.map_mk]

/-- Canonical vertex bijection between `L(powerHypergraph H t q)` and `L(H)` when `1 ≤ t`. -/
def lineMultigraphPowerVertexEquiv (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t) (q : ℕ) :
    Graph.vertexSet (lineMultigraph (powerHypergraph H t q)) ≃
      Graph.vertexSet (lineMultigraph H) :=
  (lineMultigraphVertexEquiv (powerHypergraph H t q)).trans
    ((powerHypergraphEdgeEquiv H ht q).symm.trans (lineMultigraphVertexEquiv H).symm)

/-- Multigraph isomorphism between `L(powerHypergraph H t q)` and `scaledMultigraph t (L(H))`. -/
def lineMultigraphPowerIsoScaled (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t) (q : ℕ) :
    (lineMultigraph (powerHypergraph H t q)).Iso (scaledMultigraph t (lineMultigraph H)) where
  vertexEquiv := (lineMultigraphPowerVertexEquiv H ht q).trans
    (scaledMultigraphVertexEquiv t (lineMultigraph H)).symm
  edgeEquiv :=
    ⟨fun p ↦ let vi := p.1.2.getLeft (powerLineEdge_snd_isLeft p)
        ⟨((p.1.1.map (unpowerEdge ht q), vi.1), vi.2), powerLineEdge_toFun_mem ht p⟩,
      fun r ↦ ⟨(r.1.1.1.map (powerEdge t q), Sum.inl (r.1.1.2, r.1.2)),
        powerLineEdge_invFun_mem ht r⟩,
      fun p ↦ by
        obtain ⟨_, _, _, _, _, ⟨v, _, i, hwj⟩, hp1⟩ := mem_power_lineMultigraph_dest p.2
        rcases p with ⟨⟨s, z⟩, hp⟩; dsimp only at hwj hp1 ⊢; subst hwj
        refine Subtype.ext (Prod.ext ?_ rfl); change (s.map (unpowerEdge ht q)).map _ = s
        rw [hp1, Sym2.map_mk, Sym2.map_mk, unpowerEdge_powerEdge, unpowerEdge_powerEdge],
      fun r ↦ by
        have hr := (mem_scaledMultigraph_edgeSet_iff t (lineMultigraph H) r.1).mp r.2
        obtain ⟨_, _, _, _, _, _, hr1⟩ := (mem_lineMultigraph_edgeSet_iff H r.1.1).mp hr
        refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl)
        change (r.1.1.1.map (powerEdge t q)).map (unpowerEdge ht q) = r.1.1.1
        rw [hr1, Sym2.map_mk, Sym2.map_mk, unpowerEdge_powerEdge, unpowerEdge_powerEdge]⟩
  map_isLink_iff p f₁ f₂ := by
    obtain ⟨_, _, _, _, _, ⟨v, _, i, hwj⟩, hp1⟩ := mem_power_lineMultigraph_dest p.2
    rcases f₁ with ⟨_, ⟨g₁, hg₁, rfl⟩⟩; rcases f₂ with ⟨_, ⟨g₂, hg₂, rfl⟩⟩
    rcases p with ⟨⟨s, z⟩, hp⟩; dsimp only at hwj hp1 ⊢; subst hwj
    simp only [lineMultigraphPowerVertexEquiv, powerHypergraphEdgeEquiv, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, Equiv.trans_apply, scaledMultigraph_isLink_iff,
      coe_scaledMultigraphVertexEquiv_symm, lineMultigraph_isLink_iff,
      coe_lineMultigraphVertexEquiv_symm, coe_lineMultigraphVertexEquiv, unpowerEdge_powerEdge]
    constructor
    · rintro ⟨_, _, hne_g, hv_g, hs_eq⟩
      refine ⟨⟨g₁, hg₁, rfl⟩, ⟨g₂, hg₂, rfl⟩, (powerEdge_injective ht q).ne hne_g,
        ⟨(inl_mem_powerEdge_iff t q g₁ _).mpr hv_g.1,
          (inl_mem_powerEdge_iff t q g₂ _).mpr hv_g.2⟩, ?_⟩
      have hmap := congrArg (Sym2.map (powerEdge t q)) hs_eq
      rw [hp1, Sym2.map_mk, Sym2.map_mk, Sym2.map_mk, unpowerEdge_powerEdge,
        unpowerEdge_powerEdge] at hmap; exact hp1.trans hmap
    · rintro ⟨_, _, hne_f, hv_f, rfl⟩
      exact ⟨hg₁, hg₂, fun hgeq ↦ hne_f (hgeq ▸ rfl),
        ⟨(inl_mem_powerEdge_iff t q g₁ _).mp hv_f.1,
          (inl_mem_powerEdge_iff t q g₂ _).mp hv_f.2⟩,
        by rw [Sym2.map_mk, unpowerEdge_powerEdge, unpowerEdge_powerEdge]⟩

/-- For `1 ≤ t`, `lineMultigraph (expandedHypergraph H t)` is isomorphic to `t • L(H)`. -/
def lineMultigraphExpandedIsoScaled (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t) :
    (lineMultigraph (expandedHypergraph H t)).Iso (scaledMultigraph t (lineMultigraph H)) := by
  rw [expandedHypergraph_def]; exact lineMultigraphPowerIsoScaled H ht 0

/-- Invariance of the line multigraph under hyperedge padding to target rank `k`. -/
noncomputable def lineMultigraphPowerOneIso (H : Hypergraph V) (k : ℕ) :
    (lineMultigraph (powerHypergraph H 1 (k - H.maxRank))).Iso (lineMultigraph H) :=
  (lineMultigraphPowerIsoScaled H (le_refl 1) (k - H.maxRank)).trans (scaledMultigraphOneIso _)

/-- Padding a finite-vertex nonempty hypergraph `H` to `k ≥ H.maxRank` preserves `L(H)`. -/
theorem paddedHypergraph_maxRank_and_lineMultigraph_iso {H : Hypergraph V} (hV : V(H).Finite)
    (hne : E(H).Nonempty) {k : ℕ} (hk : H.maxRank ≤ k) :
    (powerHypergraph H 1 (k - H.maxRank)).maxRank = k ∧
      Nonempty ((lineMultigraph (powerHypergraph H 1 (k - H.maxRank))).Iso (lineMultigraph H)) :=
  ⟨by rw [powerHypergraph_maxRank hV hne 1 (k - H.maxRank)]; omega,
    ⟨lineMultigraphPowerOneIso H k⟩⟩

/-- Reindexing `A(L(H^k_t))` along `lineMultigraphPowerVertexEquiv` yields `t • A(L(H))`. -/
theorem graphAdjMatrix_lineMultigraph_power_reindex (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t)
    (q : ℕ) (R : Type*) [Semiring R] :
    (graphAdjMatrix (lineMultigraph (powerHypergraph H t q)) R).reindex
        (lineMultigraphPowerVertexEquiv H ht q) (lineMultigraphPowerVertexEquiv H ht q) =
      (t : R) • graphAdjMatrix (lineMultigraph H) R := by
  have hiso := isoGraph_adjMatrix_reindex (lineMultigraphPowerIsoScaled H ht q) R
  ext u v
  have h1 := congrFun (congrFun hiso.symm ((lineMultigraphPowerVertexEquiv H ht q).symm u))
    ((lineMultigraphPowerVertexEquiv H ht q).symm v)
  have h2 := congrFun (congrFun (graphAdjMatrix_scaledMultigraph t (lineMultigraph H) R) u) v
  simp only [lineMultigraphPowerIsoScaled, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.trans_apply, Equiv.apply_symm_apply] at h1 h2 ⊢
  exact h1.trans h2
end ScaledMultigraphAndLineIso

/-! ### 3. Characteristic Polynomial and Eigenvalues of `L(H^k_t)` -/

section LineMultigraphPowerSpectrum
variable {V : Type*} (H : Hypergraph V) {t : ℕ} [Fintype (Graph.vertexSet (lineMultigraph H))]

/-- Adjacency characteristic polynomial of `L(H^k_t)` via `Polynomial.scaleRoots`. -/
theorem charpoly_lineMultigraph_power (ht : 1 ≤ t) (q : ℕ)
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    [Fintype (Graph.vertexSet (lineMultigraph (powerHypergraph H t q)))]
    [DecidableEq (Graph.vertexSet (lineMultigraph (powerHypergraph H t q)))]
    (R : Type*) [CommRing R] :
    (graphAdjMatrix (lineMultigraph (powerHypergraph H t q)) R).charpoly =
      (graphAdjMatrix (lineMultigraph H) R).charpoly.scaleRoots (t : R) := by
  rw [← Matrix.charpoly_reindex (lineMultigraphPowerVertexEquiv H ht q),
    graphAdjMatrix_lineMultigraph_power_reindex, matrix_charpoly_smul]

/-- Pointwise evaluation identity `P_{L(H^k_t)}(μ) = t ^ |E(H)| * P_{L(H)}(μ / t)` for `1 ≤ t`. -/
theorem eval_charpoly_lineMultigraph_power (ht : 1 ≤ t) (q : ℕ) [Fintype E(H)]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    [Fintype (Graph.vertexSet (lineMultigraph (powerHypergraph H t q)))]
    [DecidableEq (Graph.vertexSet (lineMultigraph (powerHypergraph H t q)))] (μ : ℝ) :
    (graphAdjMatrix (lineMultigraph (powerHypergraph H t q)) ℝ).charpoly.eval μ =
      (t : ℝ) ^ Fintype.card E(H) *
        (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.eval (μ / (t : ℝ)) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg : (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.natDegree = Fintype.card E(H) := by
    rw [Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_congr (lineMultigraphVertexEquiv H)
  conv_lhs => rw [charpoly_lineMultigraph_power H ht q ℝ, ← mul_div_cancel₀ μ ht0]
  rw [Polynomial.scaleRoots_eval_mul, hdeg]

/-- Root scaling: `ν` is a root of `A(L(H)).charpoly` iff `t * ν` is a root of `A(L(H^k_t))`. -/
theorem isRoot_charpoly_lineMultigraph_power_iff (ht : 1 ≤ t) (q : ℕ)
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    [Fintype (Graph.vertexSet (lineMultigraph (powerHypergraph H t q)))]
    [DecidableEq (Graph.vertexSet (lineMultigraph (powerHypergraph H t q)))] (ν : ℝ) :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot ν ↔
      (graphAdjMatrix (lineMultigraph (powerHypergraph H t q)) ℝ).charpoly.IsRoot
        ((t : ℝ) * ν) := by
  let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Polynomial.IsRoot, Polynomial.IsRoot, eval_charpoly_lineMultigraph_power H ht q,
    mul_div_cancel_left₀ ν ht0, mul_eq_zero, or_iff_right (pow_ne_zero _ ht0)]
private lemma reindex_mulVec_comp_symm_aux {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m m ℝ) (ev : m ≃ n) (y : m → ℝ) :
    M.reindex ev ev *ᵥ (y ∘ ev.symm) = (M *ᵥ y) ∘ ev.symm := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]; exact Fintype.sum_equiv ev.symm _ _ fun _ ↦ rfl

/-- Eigenvector scaling: `ν` is an eigenvalue of `A(L(H))` iff `t * ν` is one of `A(L(H^k_t))`. -/
theorem exists_mulVec_lineMultigraph_power_iff (ht : 1 ≤ t) (q : ℕ)
    [Fintype (Graph.vertexSet (lineMultigraph (powerHypergraph H t q)))] (ν : ℝ) :
    (∃ x : Graph.vertexSet (lineMultigraph H) → ℝ,
        x ≠ 0 ∧ graphAdjMatrix (lineMultigraph H) ℝ *ᵥ x = ν • x) ↔
      ∃ y : Graph.vertexSet (lineMultigraph (powerHypergraph H t q)) → ℝ,
        y ≠ 0 ∧ graphAdjMatrix (lineMultigraph (powerHypergraph H t q)) ℝ *ᵥ y =
          ((t : ℝ) * ν) • y := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ev := lineMultigraphPowerVertexEquiv H ht q
  have hreind := graphAdjMatrix_lineMultigraph_power_reindex H ht q ℝ; constructor
  · rintro ⟨x, hx, hAx⟩; let y := x ∘ ev
    have hyx : y ∘ ev.symm = x := funext fun u ↦ by simp [y]
    refine ⟨y, fun h0 ↦ hx (by rw [← hyx, h0]; rfl), funext fun w ↦ ?_⟩
    have hw := congrFun (reindex_mulVec_comp_symm_aux
      (graphAdjMatrix (lineMultigraph (powerHypergraph H t q)) ℝ) ev y) (ev w)
    rw [hyx, hreind, Matrix.smul_mulVec, hAx] at hw; simpa [y, mul_assoc] using hw.symm
  · rintro ⟨y, hy, hAy⟩
    refine ⟨y ∘ ev.symm, fun h0 ↦ hy (funext fun w ↦ by simpa using congrFun h0 (ev w)), ?_⟩
    have hmul := reindex_mulVec_comp_symm_aux
      (graphAdjMatrix (lineMultigraph (powerHypergraph H t q)) ℝ) ev y
    rw [hreind, Matrix.smul_mulVec, hAy] at hmul; refine funext fun u ↦ mul_left_cancel₀ ht0 ?_
    simpa only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, mul_assoc] using congrFun hmul u
end LineMultigraphPowerSpectrum

/-! ### 4. Signless Laplacian Spectrum of Power Hypergraphs -/

section PowerSignlessLaplacianSpectrum
variable {V : Type*}

private lemma charpoly_smul_one_add {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (c : R) (M : Matrix m m R) :
    ((c • (1 : Matrix m m R)) + M).charpoly = M.charpoly.comp (X - C c) := by
  let φ : R[X] →+* R[X] := Polynomial.compRingHom (X - C c)
  have hdet : φ M.charpoly = (φ.mapMatrix M.charmatrix).det := by rw [Matrix.charpoly, φ.map_det]
  change ((c • (1 : Matrix m m R)) + M).charmatrix.det = φ M.charpoly
  rw [hdet]; congr 1; refine Matrix.ext fun i j ↦ ?_
  change ((c • (1 : Matrix m m R)) + M).charmatrix i j = (M.charmatrix i j).comp (X - C c)
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq, sub_sub]
  · simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.one_apply_ne hij]
private lemma prod_X_sub_C_scaleRoots {ι R : Type*} [CommRing R] [NoZeroDivisors R]
    (s : Finset ι) (f : ι → R) (c : R) :
    (∏ i ∈ s, (X - C (f i))).scaleRoots c = ∏ i ∈ s, (X - C (c * f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_scaleRoots_of_noZeroDivisors,
      Polynomial.X_sub_C_scaleRoots, mul_comm (f a) c, ih]
private lemma rootMultiplicity_X_sub_C_pow_ite {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] (a : R) (k : ℕ) (μ : R) :
    ((X - C a) ^ k).rootMultiplicity μ = if μ = a then k else 0 := by
  split_ifs with hμ
  · rw [hμ, Polynomial.rootMultiplicity_X_sub_C_pow]
  · exact Polynomial.rootMultiplicity_eq_zero fun hr ↦
      pow_ne_zero k (sub_ne_zero.mpr hμ) (by simpa [Polynomial.IsRoot] using hr)
private lemma rootMultiplicity_X_pow {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (k : ℕ) (μ : R) : ((X : R[X]) ^ k).rootMultiplicity μ = if μ = 0 then k else 0 := by
  simpa using rootMultiplicity_X_sub_C_pow_ite (0 : R) k μ
private lemma prod_X_sub_C_ne_zero {ι R : Type*} [CommRing R] [IsDomain R] (s : Finset ι)
    (f : ι → R) : (∏ i ∈ s, (X - C (f i))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f i)
private lemma rootMultiplicity_prod_X_sub_C {ι R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] (s : Finset ι) (f : ι → R) (μ : R) :
    (∏ i ∈ s, (X - C (f i))).rootMultiplicity μ = #{i ∈ s | f i = μ} := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hne := mul_ne_zero (Polynomial.X_sub_C_ne_zero (f a)) (prod_X_sub_C_ne_zero s f)
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul hne,
      Polynomial.rootMultiplicity_X_sub_C, ih, Finset.filter_insert]; split_ifs with h₁ h₂ h₂
    · rw [Finset.card_insert_of_notMem (by simp [ha]), add_comm]
    · exact absurd h₁.symm h₂
    · exact absurd h₂.symm h₁
    · rw [zero_add]
private def subtypeAndEquiv {α : Type*} (P Q : α → Prop) :
    {x : {a : α // P a} // Q x.1} ≃ {a : α // P a ∧ Q a} :=
  ⟨fun ⟨⟨v, hv⟩, hq⟩ ↦ ⟨v, hv, hq⟩, fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, hv⟩, hq⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

section BaseSpectrum
variable (H : Hypergraph V) [Fintype V(H)] [Fintype E(H)]

/-- The rank of `signlessLaplacian H ℝ` is at most `Fintype.card V(H)`. -/
theorem rank_signlessLaplacian_le_card_vertexSet :
    (signlessLaplacian H ℝ).rank ≤ Fintype.card V(H) :=
  Matrix.rank_le_card_height (signlessLaplacian H ℝ)

/-- The rank of `signlessLaplacian H ℝ` is at most `Fintype.card E(H)`. -/
theorem rank_signlessLaplacian_le_card_edgeSet :
    (signlessLaplacian H ℝ).rank ≤ Fintype.card E(H) := by
  have hrank : (signlessLaplacian H ℝ).rank = ((hypergraphIncidenceMatrix H ℝ)ᵀ).rank := by
    simpa only [signlessLaplacian_def, Matrix.transpose_transpose] using
      Matrix.rank_transpose_mul_self (hypergraphIncidenceMatrix H ℝ)ᵀ
  rw [hrank]; exact Matrix.rank_le_card_height (hypergraphIncidenceMatrix H ℝ)ᵀ

/-- Every nonzero eigenvalue of `signlessLaplacian H ℝ` is strictly positive. -/
theorem signlessLaplacian_eigenvalues_pos_of_ne_zero [DecidableEq V(H)] {i : V(H)}
    (hi : (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0) :
    0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i :=
  lt_of_le_of_ne ((posSemidef_signlessLaplacian H).eigenvalues_nonneg i) hi.symm

private def nonzeroEigEquivPosEig [DecidableEq V(H)] :
    {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0} ≃
      {i : V(H) // 0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i} where
  toFun i := ⟨i.1, signlessLaplacian_eigenvalues_pos_of_ne_zero H i.2⟩
  invFun i := ⟨i.1, i.2.ne'⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rank of `signlessLaplacian H ℝ` equals the number `p` of strictly positive eigenvalues of
`signlessLaplacian H ℝ`. -/
theorem rank_signlessLaplacian_eq_card_pos_eigs [DecidableEq V(H)] :
    (signlessLaplacian H ℝ).rank =
      Fintype.card {i : V(H) // 0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i} := by
  rw [(isHermitian_signlessLaplacian H ℝ).rank_eq_card_non_zero_eigs]
  exact Fintype.card_congr (nonzeroEigEquivPosEig H)

/-- Factorization of `(signlessLaplacian H ℝ).charpoly` into zero and nonzero factors. -/
theorem charpoly_signlessLaplacian_factor [DecidableEq V(H)] :
    (signlessLaplacian H ℝ).charpoly =
      X ^ (Fintype.card V(H) - (signlessLaplacian H ℝ).rank) *
        ∏ i : {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0},
          (X - C ((isHermitian_signlessLaplacian H ℝ).eigenvalues i.1)) := by
  classical
  let hQ := isHermitian_signlessLaplacian H ℝ
  rw [hQ.charpoly_eq]; simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : V(H) ↦ hQ.eigenvalues i = 0)]
  congr 1
  · have hzero : ∏ i ∈ Finset.univ.filter (fun i : V(H) ↦ hQ.eigenvalues i = 0),
        (X - C (hQ.eigenvalues i)) =
        ∏ _i ∈ Finset.univ.filter (fun i : V(H) ↦ hQ.eigenvalues i = 0), (X : ℝ[X]) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, map_zero, sub_zero]
    rw [hzero, Finset.prod_const]; congr 1
    rw [← Fintype.card_subtype, hQ.rank_eq_card_non_zero_eigs]
    simpa only [not_ne_iff] using Fintype.card_subtype_compl (fun i : V(H) ↦ hQ.eigenvalues i ≠ 0)
  · rw [Finset.filter_congr (q := fun i : V(H) ↦ hQ.eigenvalues i ≠ 0) (fun _ _ ↦ Iff.rfl)]
    convert Finset.prod_subtype (Finset.univ.filter fun i : V(H) ↦ hQ.eigenvalues i ≠ 0)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      fun i ↦ X - C (hQ.eigenvalues i)

/-- Root multiplicity of `μ` in `(signlessLaplacian H ℝ).charpoly`. -/
theorem rootMultiplicity_charpoly_signlessLaplacian [DecidableEq V(H)] (μ : ℝ) :
    (signlessLaplacian H ℝ).charpoly.rootMultiplicity μ =
      Fintype.card {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i = μ} := by
  classical
  rw [(isHermitian_signlessLaplacian H ℝ).charpoly_eq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [rootMultiplicity_prod_X_sub_C, Fintype.card_subtype]

/-- Characteristic polynomial of `B(H)ᵀ * B(H)` via nonzero eigenvalues and rank of `Q(H)`. -/
theorem charpoly_transpose_mul_incidenceMatrix [DecidableEq V(H)] [DecidableEq E(H)] :
    ((hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ).charpoly =
      X ^ (Fintype.card E(H) - (signlessLaplacian H ℝ).rank) *
        ∏ i : {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0},
          (X - C ((isHermitian_signlessLaplacian H ℝ).eigenvalues i.1)) := by
  have hcomm := Matrix.charpoly_mul_comm'
    (hypergraphIncidenceMatrix H ℝ) (hypergraphIncidenceMatrix H ℝ)ᵀ
  rw [← signlessLaplacian_def, charpoly_signlessLaplacian_factor H, ← mul_assoc, ← pow_add]
    at hcomm
  have hpV := rank_signlessLaplacian_le_card_vertexSet H
  have hpE := rank_signlessLaplacian_le_card_edgeSet H
  have hexp : Fintype.card E(H) + (Fintype.card V(H) - (signlessLaplacian H ℝ).rank) =
      Fintype.card V(H) + (Fintype.card E(H) - (signlessLaplacian H ℝ).rank) := by omega
  rw [hexp, pow_add, mul_assoc] at hcomm
  exact (mul_left_cancel₀ (pow_ne_zero (Fintype.card V(H)) Polynomial.X_ne_zero) hcomm).symm
end BaseSpectrum
private theorem hypergraphCardMatrix_powerHypergraph_reindex {H : Hypergraph V} (hV : V(H).Finite)
    {t : ℕ} (ht : 1 ≤ t) (q : ℕ) (R : Type*) [Semiring R] :
    (hypergraphCardMatrix (powerHypergraph H t q) R).reindex
        (powerHypergraphEdgeEquiv H ht q).symm (powerHypergraphEdgeEquiv H ht q).symm =
      (q : R) • (1 : Matrix E(H) E(H) R) + (t : R) • hypergraphCardMatrix H R := by
  ext e₁ e₂; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases he : e₁ = e₂
  · subst he; rw [hypergraphCardMatrix_apply_self, hypergraphCardMatrix_apply_self,
      Matrix.one_apply_eq, mul_one, coe_powerHypergraphEdgeEquiv,
      powerEdge_ncard t q (H.finite_of_mem_edgeSet hV e₁.2), Nat.cast_add, Nat.cast_mul, add_comm]
  · have hne' : powerHypergraphEdgeEquiv H ht q e₁ ≠ powerHypergraphEdgeEquiv H ht q e₂ :=
      fun h ↦ he ((powerHypergraphEdgeEquiv H ht q).injective h)
    rw [hypergraphCardMatrix_apply_of_ne _ R hne', hypergraphCardMatrix_apply_of_ne H R he,
      Matrix.one_apply_ne he, mul_zero, mul_zero, add_zero]

/-- Reindexing `B(H^k_t)ᵀ * B(H^k_t)` to `E(H)` yields `q • 1 + t • (B(H)ᵀ * B(H))`. -/
theorem transpose_mul_incidenceMatrix_powerHypergraph_reindex (H : Hypergraph V) {t : ℕ}
    (ht : 1 ≤ t) (q : ℕ) [Fintype V(H)] [Fintype V(powerHypergraph H t q)]
    (R : Type*) [Semiring R] :
    ((hypergraphIncidenceMatrix (powerHypergraph H t q) R)ᵀ *
        hypergraphIncidenceMatrix (powerHypergraph H t q) R).reindex
        (powerHypergraphEdgeEquiv H ht q).symm (powerHypergraphEdgeEquiv H ht q).symm =
      (q : R) • (1 : Matrix E(H) E(H) R) +
        (t : R) • ((hypergraphIncidenceMatrix H R)ᵀ * hypergraphIncidenceMatrix H R) := by
  let ev := (powerHypergraphEdgeEquiv H ht q).symm
  have hadd : ∀ A B : Matrix E(powerHypergraph H t q) E(powerHypergraph H t q) R,
      (A + B).reindex ev ev = A.reindex ev ev + B.reindex ev ev := fun _ _ ↦ by ext; rfl
  rw [transpose_mul_incidenceMatrix_eq (powerHypergraph H t q) R, hadd,
    hypergraphCardMatrix_powerHypergraph_reindex (Set.toFinite V(H)) ht q R]
  have hal : (((graphAdjMatrix (lineMultigraph (powerHypergraph H t q)) R).reindex
        (lineMultigraphVertexEquiv (powerHypergraph H t q))
        (lineMultigraphVertexEquiv (powerHypergraph H t q))).reindex ev ev) =
      (t : R) • (graphAdjMatrix (lineMultigraph H) R).reindex
        (lineMultigraphVertexEquiv H) (lineMultigraphVertexEquiv H) := by
    ext e₁ e₂; have h := congrFun (congrFun (graphAdjMatrix_lineMultigraph_power_reindex H ht q R)
      ((lineMultigraphVertexEquiv H).symm e₁)) ((lineMultigraphVertexEquiv H).symm e₂)
    simpa only [ev, lineMultigraphPowerVertexEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using h
  rw [hal, transpose_mul_incidenceMatrix_eq H R, smul_add, add_assoc]

/-- Characteristic polynomial of `B(H^k_t)ᵀ * B(H^k_t)` for any `1 ≤ t` and `q : ℕ`. -/
theorem charpoly_transpose_mul_incidenceMatrix_power (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t)
    (q : ℕ) [Fintype V(H)] [DecidableEq V(H)] [Fintype E(H)] [Fintype V(powerHypergraph H t q)]
    [Fintype E(powerHypergraph H t q)] [DecidableEq E(powerHypergraph H t q)] :
    ((hypergraphIncidenceMatrix (powerHypergraph H t q) ℝ)ᵀ *
        hypergraphIncidenceMatrix (powerHypergraph H t q) ℝ).charpoly =
      (X - C (q : ℝ)) ^ (Fintype.card E(H) - (signlessLaplacian H ℝ).rank) *
        ∏ i : {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0},
          (X - C ((t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i.1 + (q : ℝ))) := by
  classical
  have hreind := (Matrix.charpoly_reindex (powerHypergraphEdgeEquiv H ht q).symm
    ((hypergraphIncidenceMatrix (powerHypergraph H t q) ℝ)ᵀ *
      hypergraphIncidenceMatrix (powerHypergraph H t q) ℝ)).symm
  have hX : (X : ℝ[X]).scaleRoots (t : ℝ) = X := by
    simpa using Polynomial.X_sub_C_scaleRoots (0 : ℝ) (t : ℝ)
  rw [hreind, transpose_mul_incidenceMatrix_powerHypergraph_reindex H ht q ℝ,
    charpoly_smul_one_add, matrix_charpoly_smul, charpoly_transpose_mul_incidenceMatrix H,
    Polynomial.mul_scaleRoots_of_noZeroDivisors, Polynomial.pow_scaleRoots_of_isReduced,
    hX, prod_X_sub_C_scaleRoots]
  let φ : ℝ[X] →+* ℝ[X] := Polynomial.compRingHom (X - C (q : ℝ))
  change φ (X ^ (Fintype.card E(H) - (signlessLaplacian H ℝ).rank) *
      ∏ i : {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0},
        (X - C ((t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i.1))) = _
  rw [map_mul, map_pow, map_prod]; congr 1
  · simp [φ, Polynomial.compRingHom]
  · exact Finset.prod_congr rfl fun _ _ ↦ by simp [φ, Polynomial.compRingHom, sub_sub, add_comm]
private lemma mul_charpoly_signlessLaplacian_power (H : Hypergraph V) {t : ℕ} (ht : 1 ≤ t) (q : ℕ)
    [Fintype V(H)] [DecidableEq V(H)] [Fintype E(H)] [Fintype V(powerHypergraph H t q)]
    [DecidableEq V(powerHypergraph H t q)] [Fintype E(powerHypergraph H t q)] :
    X ^ Fintype.card E(H) * (signlessLaplacian (powerHypergraph H t q) ℝ).charpoly =
      X ^ (t * Fintype.card V(H) + q * Fintype.card E(H)) *
        ((X - C (q : ℝ)) ^ (Fintype.card E(H) - (signlessLaplacian H ℝ).rank) *
          ∏ i : {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0},
            (X - C
              ((t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i.1 + (q : ℝ)))) := by
  classical
  have hcomm := Matrix.charpoly_mul_comm' (hypergraphIncidenceMatrix (powerHypergraph H t q) ℝ)
    (hypergraphIncidenceMatrix (powerHypergraph H t q) ℝ)ᵀ
  rwa [← signlessLaplacian_def, card_edgeSet_powerHypergraph H ht q,
    card_vertexSet_powerHypergraph H t q, charpoly_transpose_mul_incidenceMatrix_power H ht q]
    at hcomm
private lemma card_nonzero_eig_shift_eq_zero (H : Hypergraph V) {t q : ℕ} (ht : 1 ≤ t)
    [Fintype V(H)] [DecidableEq V(H)] [Fintype E(H)] {μ : ℝ} (hμ : μ ≤ (q : ℝ))
    [Fintype {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0 ∧
      (t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i + (q : ℝ) = μ}] :
    Fintype.card {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0 ∧
      (t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i + (q : ℝ) = μ} = 0 := by
  have hemp : IsEmpty {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0 ∧
      (t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i + (q : ℝ) = μ} :=
    ⟨fun ⟨i, hi_ne, _⟩ ↦ by
      linarith [mul_pos (Nat.cast_pos.mpr (by omega : 0 < t) : (0 : ℝ) < t)
        (signlessLaplacian_eigenvalues_pos_of_ne_zero H hi_ne)]⟩
  exact @Fintype.card_eq_zero _ _ hemp

section PosPadding
variable (H : Hypergraph V) {t q : ℕ} [Fintype V(H)] [Fintype E(H)]
  [Fintype V(powerHypergraph H t q)] [DecidableEq V(powerHypergraph H t q)]
  [Fintype E(powerHypergraph H t q)]

/-- Exact factorization of `Q(powerHypergraph H t q).charpoly` when `1 ≤ t` and `1 ≤ q`. By
`rank_signlessLaplacian_eq_card_pos_eigs` and `signlessLaplacian_eigenvalues_pos_of_ne_zero`,
`(signlessLaplacian H ℝ).rank` equals the number `p` of strictly positive eigenvalues of `Q(H)`. -/
theorem charpoly_signlessLaplacian_power_pos (ht : 1 ≤ t) (hq : 1 ≤ q) [DecidableEq V(H)] :
    (signlessLaplacian (powerHypergraph H t q) ℝ).charpoly =
      X ^ (t * Fintype.card V(H) + (q - 1) * Fintype.card E(H)) *
        (X - C (q : ℝ)) ^ (Fintype.card E(H) - (signlessLaplacian H ℝ).rank) *
        ∏ i : {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0},
          (X - C ((t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i.1 + (q : ℝ))) := by
  have hmaster := mul_charpoly_signlessLaplacian_power H ht q
  have hexp : t * Fintype.card V(H) + q * Fintype.card E(H) =
      Fintype.card E(H) + (t * Fintype.card V(H) + (q - 1) * Fintype.card E(H)) := by
    have hqm : q * Fintype.card E(H) = (q - 1 + 1) * Fintype.card E(H) := by
      rw [Nat.sub_add_cancel hq]
    rw [hqm, add_mul, one_mul]; omega
  rw [hexp, pow_add, mul_assoc] at hmaster
  have hcancel := mul_left_cancel₀ (pow_ne_zero (Fintype.card E(H)) Polynomial.X_ne_zero) hmaster
  rwa [← mul_assoc] at hcancel

/-- Strictly-positive-eigenvalue form of `charpoly_signlessLaplacian_power_pos`, expressing the
exponent `m - p` directly in terms of `p = Fintype.card {i : V(H) // 0 < eigenvalues i}` via
`rank_signlessLaplacian_eq_card_pos_eigs`. -/
theorem charpoly_signlessLaplacian_power_pos_card_pos_eigs (ht : 1 ≤ t) (hq : 1 ≤ q)
    [DecidableEq V(H)] :
    (signlessLaplacian (powerHypergraph H t q) ℝ).charpoly =
      X ^ (t * Fintype.card V(H) + (q - 1) * Fintype.card E(H)) *
        (X - C (q : ℝ)) ^
          (Fintype.card E(H) -
            Fintype.card {i : V(H) // 0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i}) *
        ∏ i : {i : V(H) // 0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i},
          (X - C ((t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i.1 + (q : ℝ))) := by
  rw [charpoly_signlessLaplacian_power_pos H ht hq, rank_signlessLaplacian_eq_card_pos_eigs H]
  congr 1
  exact Fintype.prod_equiv (nonzeroEigEquivPosEig H) _ _ fun _ ↦ rfl

/-- Complete root-multiplicity formula for `Q(powerHypergraph H t q)` when `1 ≤ t` and `1 ≤ q`. -/
theorem rootMultiplicity_signlessLaplacian_power_pos (ht : 1 ≤ t) (hq : 1 ≤ q) [DecidableEq V(H)]
    (μ : ℝ) [Decidable (μ = 0)] [Decidable (μ = (q : ℝ))] :
    (signlessLaplacian (powerHypergraph H t q) ℝ).charpoly.rootMultiplicity μ =
      (if μ = 0 then t * Fintype.card V(H) + (q - 1) * Fintype.card E(H) else 0) +
        (if μ = (q : ℝ) then Fintype.card E(H) - (signlessLaplacian H ℝ).rank else 0) +
        Fintype.card {i : V(H) //
          (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0 ∧
            (t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i + (q : ℝ) = μ} := by
  classical
  let hQ := isHermitian_signlessLaplacian H ℝ
  have hP₁ : (X : ℝ[X]) ^ (t * Fintype.card V(H) + (q - 1) * Fintype.card E(H)) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hP₂ : (X - C (q : ℝ)) ^ (Fintype.card E(H) - (signlessLaplacian H ℝ).rank) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hP₃ : (∏ i : {i : V(H) // hQ.eigenvalues i ≠ 0},
      (X - C ((t : ℝ) * hQ.eigenvalues i.1 + (q : ℝ)))) ≠ 0 := prod_X_sub_C_ne_zero _ _
  rw [charpoly_signlessLaplacian_power_pos H ht hq,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hP₁ hP₂) hP₃),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hP₁ hP₂), rootMultiplicity_X_pow,
    rootMultiplicity_X_sub_C_pow_ite, rootMultiplicity_prod_X_sub_C]; congr 1
  · congr 1 <;> split_ifs <;> rfl
  · rw [← Fintype.card_subtype]
    exact Fintype.card_congr (subtypeAndEquiv (fun i : V(H) ↦ hQ.eigenvalues i ≠ 0)
      (fun i : V(H) ↦ (t : ℝ) * hQ.eigenvalues i + (q : ℝ) = μ))

/-- Multiplicity of `0` in `Q(powerHypergraph H t q)` when `1 ≤ t` and `1 ≤ q`. -/
theorem rootMultiplicity_zero_signlessLaplacian_power_pos (ht : 1 ≤ t) (hq : 1 ≤ q) :
    (signlessLaplacian (powerHypergraph H t q) ℝ).charpoly.rootMultiplicity 0 =
      t * Fintype.card V(H) + (q - 1) * Fintype.card E(H) := by
  classical
  have hq0 : (0 : ℝ) ≠ (q : ℝ) := (Nat.cast_pos.mpr (by omega : 0 < q)).ne
  rw [rootMultiplicity_signlessLaplacian_power_pos H ht hq 0,
    card_nonzero_eig_shift_eq_zero H ht (Nat.cast_nonneg q), add_zero]; simp [hq0]

/-- Multiplicity of `(q : ℝ)` in `Q(powerHypergraph H t q)` when `1 ≤ t` and `1 ≤ q`, equal to
`m - p` where `p = (signlessLaplacian H ℝ).rank` is the count of strictly positive eigenvalues of
`Q(H)` via `rank_signlessLaplacian_eq_card_pos_eigs`. -/
theorem rootMultiplicity_pad_signlessLaplacian_power_pos (ht : 1 ≤ t) (hq : 1 ≤ q) :
    (signlessLaplacian (powerHypergraph H t q) ℝ).charpoly.rootMultiplicity (q : ℝ) =
      Fintype.card E(H) - (signlessLaplacian H ℝ).rank := by
  classical
  have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < q)).ne'
  rw [rootMultiplicity_signlessLaplacian_power_pos H ht hq (q : ℝ),
    card_nonzero_eig_shift_eq_zero H ht (le_refl _), add_zero]; simp [hq0]

/-- Strictly-positive-eigenvalue form of `rootMultiplicity_pad_signlessLaplacian_power_pos`,
expressing the multiplicity of `(q : ℝ)` as `m - p` via
`rank_signlessLaplacian_eq_card_pos_eigs`. -/
theorem rootMultiplicity_pad_signlessLaplacian_power_pos_card_pos_eigs (ht : 1 ≤ t) (hq : 1 ≤ q)
    [DecidableEq V(H)] :
    (signlessLaplacian (powerHypergraph H t q) ℝ).charpoly.rootMultiplicity (q : ℝ) =
      Fintype.card E(H) -
        Fintype.card {i : V(H) // 0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i} := by
  rw [rootMultiplicity_pad_signlessLaplacian_power_pos H ht hq,
    rank_signlessLaplacian_eq_card_pos_eigs H]

/-- Multiplicity of `μ ∉ {0, q}` in `Q(powerHypergraph H t q)` when `1 ≤ t` and `1 ≤ q`. -/
theorem rootMultiplicity_ne_signlessLaplacian_power_pos (ht : 1 ≤ t) (hq : 1 ≤ q)
    [DecidableEq V(H)] {μ : ℝ} (hμ0 : μ ≠ 0) (hμq : μ ≠ (q : ℝ)) :
    (signlessLaplacian (powerHypergraph H t q) ℝ).charpoly.rootMultiplicity μ =
      (signlessLaplacian H ℝ).charpoly.rootMultiplicity ((μ - (q : ℝ)) / (t : ℝ)) := by
  classical
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_ne : (μ - (q : ℝ)) / (t : ℝ) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hμq) ht0
  rw [rootMultiplicity_signlessLaplacian_power_pos H ht hq μ,
    rootMultiplicity_charpoly_signlessLaplacian H]; simp only [hμ0, hμq, ↓reduceIte, zero_add]
  exact Fintype.card_congr ⟨fun ⟨i, _, hi_eq⟩ ↦ ⟨i, by
      rw [← hi_eq, add_sub_cancel_right, mul_div_cancel_left₀ _ ht0]⟩,
    fun ⟨i, hi_eq⟩ ↦ ⟨i, hi_eq ▸ hdiv_ne, by rw [hi_eq, mul_div_cancel₀ _ ht0, sub_add_cancel]⟩,
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
end PosPadding

/-- Characteristic polynomial of `Q(powerHypergraph H t (k - H.maxRank * t))` for `r * t < k`. By
`rank_signlessLaplacian_eq_card_pos_eigs`, `(signlessLaplacian H ℝ).rank` equals the number `p` of
strictly positive eigenvalues of `Q(H)`. -/
theorem charpoly_signlessLaplacian_power_of_lt (H : Hypergraph V) {t k : ℕ} (ht : 1 ≤ t)
    (hgt : H.maxRank * t < k) [Fintype V(H)] [DecidableEq V(H)] [Fintype E(H)]
    [Fintype V(powerHypergraph H t (k - H.maxRank * t))]
    [DecidableEq V(powerHypergraph H t (k - H.maxRank * t))]
    [Fintype E(powerHypergraph H t (k - H.maxRank * t))] :
    (signlessLaplacian (powerHypergraph H t (k - H.maxRank * t)) ℝ).charpoly =
      X ^ (t * Fintype.card V(H) + (k - H.maxRank * t - 1) * Fintype.card E(H)) *
        (X - C ((k : ℝ) - (H.maxRank : ℝ) * (t : ℝ))) ^
          (Fintype.card E(H) - (signlessLaplacian H ℝ).rank) *
        ∏ i : {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0},
          (X - C ((t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i.1 +
            ((k : ℝ) - (H.maxRank : ℝ) * (t : ℝ)))) := by
  have hcast : ((k - H.maxRank * t : ℕ) : ℝ) = (k : ℝ) - (H.maxRank : ℝ) * (t : ℝ) := by
    rw [Nat.cast_sub hgt.le, Nat.cast_mul]
  simpa only [hcast] using
    charpoly_signlessLaplacian_power_pos H ht (by omega : 1 ≤ k - H.maxRank * t)

/-- Strictly-positive-eigenvalue form of `charpoly_signlessLaplacian_power_of_lt` for `r * t < k`,
expressing `p` directly as `Fintype.card {i : V(H) // 0 < eigenvalues i}` via
`rank_signlessLaplacian_eq_card_pos_eigs`. -/
theorem charpoly_signlessLaplacian_power_of_lt_card_pos_eigs (H : Hypergraph V) {t k : ℕ}
    (ht : 1 ≤ t) (hgt : H.maxRank * t < k) [Fintype V(H)] [DecidableEq V(H)] [Fintype E(H)]
    [Fintype V(powerHypergraph H t (k - H.maxRank * t))]
    [DecidableEq V(powerHypergraph H t (k - H.maxRank * t))]
    [Fintype E(powerHypergraph H t (k - H.maxRank * t))] :
    (signlessLaplacian (powerHypergraph H t (k - H.maxRank * t)) ℝ).charpoly =
      X ^ (t * Fintype.card V(H) + (k - H.maxRank * t - 1) * Fintype.card E(H)) *
        (X - C ((k : ℝ) - (H.maxRank : ℝ) * (t : ℝ))) ^
          (Fintype.card E(H) -
            Fintype.card {i : V(H) // 0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i}) *
        ∏ i : {i : V(H) // 0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i},
          (X - C ((t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i.1 +
            ((k : ℝ) - (H.maxRank : ℝ) * (t : ℝ)))) := by
  rw [charpoly_signlessLaplacian_power_of_lt H ht hgt, rank_signlessLaplacian_eq_card_pos_eigs H]
  congr 1
  exact Fintype.prod_equiv (nonzeroEigEquivPosEig H) _ _ fun _ ↦ rfl

section ZeroPadding
variable (H : Hypergraph V) {t : ℕ} [Fintype V(H)] [Fintype E(H)]
  [Fintype V(powerHypergraph H t 0)] [DecidableEq V(powerHypergraph H t 0)]
  [Fintype E(powerHypergraph H t 0)]

/-- Exact factorization of `Q(powerHypergraph H t 0).charpoly` when `q = 0` and `1 ≤ t`. By
`rank_signlessLaplacian_eq_card_pos_eigs` and `signlessLaplacian_eigenvalues_pos_of_ne_zero`,
`(signlessLaplacian H ℝ).rank` equals the number `p` of strictly positive eigenvalues of `Q(H)`. -/
theorem charpoly_signlessLaplacian_power_zero (ht : 1 ≤ t) [DecidableEq V(H)] :
    (signlessLaplacian (powerHypergraph H t 0) ℝ).charpoly =
      X ^ (t * Fintype.card V(H) - (signlessLaplacian H ℝ).rank) *
        ∏ i : {i : V(H) // (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0},
          (X - C ((t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i.1)) := by
  have hmaster := mul_charpoly_signlessLaplacian_power H ht 0
  simp only [Nat.cast_zero, map_zero, sub_zero, add_zero, zero_mul] at hmaster
  rw [← mul_assoc, ← pow_add] at hmaster
  have hpV := rank_signlessLaplacian_le_card_vertexSet H
  have hpE := rank_signlessLaplacian_le_card_edgeSet H
  have hptV : (signlessLaplacian H ℝ).rank ≤ t * Fintype.card V(H) :=
    hpV.trans (le_trans (by simp : Fintype.card V(H) ≤ 1 * Fintype.card V(H))
      (Nat.mul_le_mul_right _ ht))
  have hexp : t * Fintype.card V(H) + (Fintype.card E(H) - (signlessLaplacian H ℝ).rank) =
      Fintype.card E(H) + (t * Fintype.card V(H) - (signlessLaplacian H ℝ).rank) := by omega
  rw [hexp, pow_add, mul_assoc] at hmaster
  exact mul_left_cancel₀ (pow_ne_zero (Fintype.card E(H)) Polynomial.X_ne_zero) hmaster

/-- Strictly-positive-eigenvalue form of `charpoly_signlessLaplacian_power_zero` for `q = 0`,
expressing `t * n - p` directly in terms of `p = Fintype.card {i : V(H) // 0 < eigenvalues i}` via
`rank_signlessLaplacian_eq_card_pos_eigs`. -/
theorem charpoly_signlessLaplacian_power_zero_card_pos_eigs (ht : 1 ≤ t) [DecidableEq V(H)] :
    (signlessLaplacian (powerHypergraph H t 0) ℝ).charpoly =
      X ^ (t * Fintype.card V(H) -
        Fintype.card {i : V(H) // 0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i}) *
        ∏ i : {i : V(H) // 0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i},
          (X - C ((t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i.1)) := by
  rw [charpoly_signlessLaplacian_power_zero H ht, rank_signlessLaplacian_eq_card_pos_eigs H]
  congr 1
  exact Fintype.prod_equiv (nonzeroEigEquivPosEig H) _ _ fun _ ↦ rfl

/-- Complete root-multiplicity formula for `Q(powerHypergraph H t 0)` when `1 ≤ t`. -/
theorem rootMultiplicity_signlessLaplacian_power_zero (ht : 1 ≤ t) [DecidableEq V(H)] (μ : ℝ)
    [Decidable (μ = 0)] :
    (signlessLaplacian (powerHypergraph H t 0) ℝ).charpoly.rootMultiplicity μ =
      (if μ = 0 then t * Fintype.card V(H) - (signlessLaplacian H ℝ).rank else 0) +
        Fintype.card {i : V(H) //
          (isHermitian_signlessLaplacian H ℝ).eigenvalues i ≠ 0 ∧
            (t : ℝ) * (isHermitian_signlessLaplacian H ℝ).eigenvalues i = μ} := by
  classical
  let hQ := isHermitian_signlessLaplacian H ℝ
  have hP₁ : (X : ℝ[X]) ^ (t * Fintype.card V(H) - (signlessLaplacian H ℝ).rank) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hP₂ : (∏ i : {i : V(H) // hQ.eigenvalues i ≠ 0},
      (X - C ((t : ℝ) * hQ.eigenvalues i.1))) ≠ 0 := prod_X_sub_C_ne_zero _ _
  rw [charpoly_signlessLaplacian_power_zero H ht,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hP₁ hP₂), rootMultiplicity_X_pow,
    rootMultiplicity_prod_X_sub_C]; congr 1
  · split_ifs <;> rfl
  · rw [← Fintype.card_subtype]
    exact Fintype.card_congr (subtypeAndEquiv (fun i : V(H) ↦ hQ.eigenvalues i ≠ 0)
      (fun i : V(H) ↦ (t : ℝ) * hQ.eigenvalues i = μ))

/-- Multiplicity of `0` in `Q(powerHypergraph H t 0)` when `q = 0` and `1 ≤ t`, equal to `t * n - p`
where `p = (signlessLaplacian H ℝ).rank` is the count of strictly positive eigenvalues of `Q(H)` via
`rank_signlessLaplacian_eq_card_pos_eigs`. -/
theorem rootMultiplicity_zero_signlessLaplacian_power_zero (ht : 1 ≤ t) :
    (signlessLaplacian (powerHypergraph H t 0) ℝ).charpoly.rootMultiplicity 0 =
      t * Fintype.card V(H) - (signlessLaplacian H ℝ).rank := by
  classical
  have h0 := card_nonzero_eig_shift_eq_zero H (q := 0) ht (by simp : (0 : ℝ) ≤ (0 : ℕ))
  simp only [Nat.cast_zero, add_zero] at h0
  rw [rootMultiplicity_signlessLaplacian_power_zero H ht 0, h0, add_zero]; simp

/-- Strictly-positive-eigenvalue form of `rootMultiplicity_zero_signlessLaplacian_power_zero`,
expressing the zero-eigenvalue multiplicity as `t * n - p` via
`rank_signlessLaplacian_eq_card_pos_eigs`. -/
theorem rootMultiplicity_zero_signlessLaplacian_power_zero_card_pos_eigs (ht : 1 ≤ t)
    [DecidableEq V(H)] :
    (signlessLaplacian (powerHypergraph H t 0) ℝ).charpoly.rootMultiplicity 0 =
      t * Fintype.card V(H) -
        Fintype.card {i : V(H) // 0 < (isHermitian_signlessLaplacian H ℝ).eigenvalues i} := by
  rw [rootMultiplicity_zero_signlessLaplacian_power_zero H ht,
    rank_signlessLaplacian_eq_card_pos_eigs H]

/-- Multiplicity of `μ ≠ 0` in `Q(powerHypergraph H t 0)` when `q = 0` and `1 ≤ t`. -/
theorem rootMultiplicity_ne_zero_signlessLaplacian_power_zero (ht : 1 ≤ t) [DecidableEq V(H)]
    {μ : ℝ} (hμ0 : μ ≠ 0) :
    (signlessLaplacian (powerHypergraph H t 0) ℝ).charpoly.rootMultiplicity μ =
      (signlessLaplacian H ℝ).charpoly.rootMultiplicity (μ / (t : ℝ)) := by
  classical
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_ne : μ / (t : ℝ) ≠ 0 := div_ne_zero hμ0 ht0
  rw [rootMultiplicity_signlessLaplacian_power_zero H ht μ,
    rootMultiplicity_charpoly_signlessLaplacian H]; simp only [hμ0, ↓reduceIte, zero_add]
  exact Fintype.card_congr ⟨fun ⟨i, _, hi_eq⟩ ↦ ⟨i, by rw [← hi_eq, mul_div_cancel_left₀ _ ht0]⟩,
    fun ⟨i, hi_eq⟩ ↦ ⟨i, hi_eq ▸ hdiv_ne, by rw [hi_eq, mul_div_cancel₀ _ ht0]⟩,
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
end ZeroPadding
end PowerSignlessLaplacianSpectrum

end Papers.arxiv_2601_09174
