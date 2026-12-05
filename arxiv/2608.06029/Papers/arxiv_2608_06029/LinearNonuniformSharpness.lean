module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06029.EdgeCuts
public import Papers.arxiv_2608_06029.HypergraphIdleness

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Linear Nonuniform Sharpness Family

Constructs the family `\mathcal{L}_t` (`t ≥ 1`) of finite connected Sperner linear nonuniform
hypergraphs with hyperedges of cardinalities `2` and `3`, positive Lin--Lu--Yau curvature, minimum
incidence degree `2 * t + 1`, and edge-connectivity `t + 1 = \delta(\mathcal{L}_t) - t`,
establishing that uniformity cannot be omitted from the edge-connectivity rigidity theorem for
positively curved linear hypergraphs.

## Main declarations

- `Papers.arxiv_2608_06029.LinearNonuniformVert`,
  `Papers.arxiv_2608_06029.linearNonuniformA`, `Papers.arxiv_2608_06029.linearNonuniformC`,
  `Papers.arxiv_2608_06029.linearNonuniformB`, `Papers.arxiv_2608_06029.linearNonuniformEA`,
  `Papers.arxiv_2608_06029.linearNonuniformEC`, `Papers.arxiv_2608_06029.linearNonuniformFA`,
  `Papers.arxiv_2608_06029.linearNonuniformFC`,
  `Papers.arxiv_2608_06029.linearNonuniformHypergraph`: the vertex set `V_t = A ⊔ C ⊔ {b}` and
  hypergraph `\mathcal{L}_t` with rank-`2` cross-part edges `E_A, E_C` and rank-`3` bridge
  hyperedges `F_A, F_C`.
- `Papers.arxiv_2608_06029.linearNonuniformHypergraph_isLinear`,
  `Papers.arxiv_2608_06029.linearNonuniformHypergraph_isSperner`,
  `Papers.arxiv_2608_06029.linearNonuniformHypergraph_isConnected`,
  `Papers.arxiv_2608_06029.linearNonuniformHypergraph_ncard_edge`,
  `Papers.arxiv_2608_06029.linearNonuniformHypergraph_not_isUniform`,
  `Papers.arxiv_2608_06029.linearNonuniformHypergraph_degree_b`,
  `Papers.arxiv_2608_06029.linearNonuniformHypergraph_degree_of_mem_A_union_C`,
  `Papers.arxiv_2608_06029.linearNonuniformHypergraph_minDegree`: structural, rank, and degree
  properties of `\mathcal{L}_t`.
- `Papers.arxiv_2608_06029.edgeBoundary_linearNonuniformA`,
  `Papers.arxiv_2608_06029.edgeConnectivity_linearNonuniformHypergraph`,
  `Papers.arxiv_2608_06029.edgeConnectivity_linearNonuniformHypergraph_eq_minDegree_sub`:
  exact edge-connectivity `\lambda(\mathcal{L}_t) = t + 1 = \delta(\mathcal{L}_t) - t`.
- `Papers.arxiv_2608_06029.wassersteinDist1_lazyEEMeasure_b_inl`,
  `Papers.arxiv_2608_06029.hasPosLLYCurvature_linearNonuniformHypergraph`,
  `Papers.arxiv_2608_06029.exists_linear_nonuniform_sharpness`: exact bridge Wasserstein cost,
  strictly positive Lin--Lu--Yau curvature, and the main linear nonuniform sharpness existence
  theorem.

## Source correspondence

- `\label{ex:6.2}` (`arXiv:2608.06029`): `LinearNonuniformVert`,
  `linearNonuniformA`, `linearNonuniformC`, `linearNonuniformB`, `linearNonuniformEA`,
  `linearNonuniformEC`, `linearNonuniformFA`, `linearNonuniformFC`, `linearNonuniformHypergraph`.
- `\label{eq:linear-lambda-upper}`, `\label{eq:linear-gap}`:
  `edgeBoundary_linearNonuniformA`, `edgeConnectivity_linearNonuniformHypergraph_le`,
  `le_edgeConnectivity_linearNonuniformHypergraph`,
  `edgeConnectivity_linearNonuniformHypergraph`,
  `edgeConnectivity_linearNonuniformHypergraph_eq_minDegree_sub`.
- `\label{eq:linear-mass-comparison}`,
  `\label{eq:linear-cost-C}`: `wassersteinDist1_lazyEEMeasure_b_inl`,
  `hasPosLLYCurvature_linearNonuniformHypergraph`.
- `\label{thm:linear-nonuniform}`: `exists_linear_nonuniform_sharpness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Hypergraph ENNReal NNReal BigOperators

namespace Papers.arxiv_2608_06029

section Construction

/-- Canonical vertex type `V_t = A ⊔ C ⊔ {b}` of the linear nonuniform sharpness hypergraph
`\mathcal{L}_t`, where `s = t + 1`, `A = Fin (t + 1) × Fin 2`, `C = Fin (t + 1) × Fin 2`, and `b`
is the unique element of `Unit`. -/
abbrev LinearNonuniformVert (t : ℕ) : Type :=
  (Fin (t + 1) × Fin 2) ⊕ (Fin (t + 1) × Fin 2) ⊕ Unit

/-- Left vertex block `A = A_1 ⊔ ⋯ ⊔ A_{t + 1}` inside `LinearNonuniformVert t`. -/
def linearNonuniformA (t : ℕ) : Set (LinearNonuniformVert t) :=
  Set.range Sum.inl

/-- Definitional unfolding of `linearNonuniformA`. -/
lemma linearNonuniformA_def (t : ℕ) :
    linearNonuniformA t = Set.range Sum.inl := rfl

/-- Right vertex block `C = C_1 ⊔ ⋯ ⊔ C_{t + 1}` inside `LinearNonuniformVert t`. -/
def linearNonuniformC (t : ℕ) : Set (LinearNonuniformVert t) :=
  Set.range fun p : Fin (t + 1) × Fin 2 ↦ Sum.inr (Sum.inl p)

/-- Definitional unfolding of `linearNonuniformC`. -/
lemma linearNonuniformC_def (t : ℕ) :
    linearNonuniformC t = Set.range fun p : Fin (t + 1) × Fin 2 ↦ Sum.inr (Sum.inl p) := rfl

/-- The central bridge vertex `b` inside `LinearNonuniformVert t`. -/
def linearNonuniformB (t : ℕ) : LinearNonuniformVert t :=
  Sum.inr (Sum.inr ())

/-- Definitional unfolding of `linearNonuniformB`. -/
lemma linearNonuniformB_def (t : ℕ) :
    linearNonuniformB t = Sum.inr (Sum.inr ()) := rfl

/-- The `2`-element cross-part hyperedges `E_A = {{x, y} | x ∈ A_i, y ∈ A_j, i ≠ j}` on `A`. -/
def linearNonuniformEA (t : ℕ) : Set (Set (LinearNonuniformVert t)) :=
  {e | ∃ p q : Fin (t + 1) × Fin 2, p.1 ≠ q.1 ∧ e = {Sum.inl p, Sum.inl q}}

/-- Definitional unfolding of `linearNonuniformEA`. -/
lemma linearNonuniformEA_def (t : ℕ) :
    linearNonuniformEA t =
      {e | ∃ p q : Fin (t + 1) × Fin 2, p.1 ≠ q.1 ∧ e = {Sum.inl p, Sum.inl q}} := rfl

/-- The `2`-element cross-part hyperedges `E_C = {{x, y} | x ∈ C_i, y ∈ C_j, i ≠ j}` on `C`. -/
def linearNonuniformEC (t : ℕ) : Set (Set (LinearNonuniformVert t)) :=
  {e | ∃ p q : Fin (t + 1) × Fin 2,
    p.1 ≠ q.1 ∧ e = {Sum.inr (Sum.inl p), Sum.inr (Sum.inl q)}}

/-- Definitional unfolding of `linearNonuniformEC`. -/
lemma linearNonuniformEC_def (t : ℕ) :
    linearNonuniformEC t =
      {e | ∃ p q : Fin (t + 1) × Fin 2,
        p.1 ≠ q.1 ∧ e = {Sum.inr (Sum.inl p), Sum.inr (Sum.inl q)}} := rfl

/-- The `3`-element bridge hyperedges `F_A = {{b} ∪ A_i | i : Fin (t + 1)}` joining `b` to `A`. -/
def linearNonuniformFA (t : ℕ) : Set (Set (LinearNonuniformVert t)) :=
  {e | ∃ i : Fin (t + 1), e = {linearNonuniformB t, Sum.inl (i, 0), Sum.inl (i, 1)}}

/-- Definitional unfolding of `linearNonuniformFA`. -/
lemma linearNonuniformFA_def (t : ℕ) :
    linearNonuniformFA t =
      {e | ∃ i : Fin (t + 1), e = {linearNonuniformB t, Sum.inl (i, 0), Sum.inl (i, 1)}} := rfl

/-- The `3`-element bridge hyperedges `F_C = {{b} ∪ C_i | i : Fin (t + 1)}` joining `b` to `C`. -/
def linearNonuniformFC (t : ℕ) : Set (Set (LinearNonuniformVert t)) :=
  {e | ∃ i : Fin (t + 1),
    e = {linearNonuniformB t, Sum.inr (Sum.inl (i, 0)), Sum.inr (Sum.inl (i, 1))}}

/-- Definitional unfolding of `linearNonuniformFC`. -/
lemma linearNonuniformFC_def (t : ℕ) :
    linearNonuniformFC t =
      {e | ∃ i : Fin (t + 1),
        e = {linearNonuniformB t, Sum.inr (Sum.inl (i, 0)), Sum.inr (Sum.inl (i, 1))}} := rfl

/-- The linear nonuniform hypergraph `\mathcal{L}_t = (V_t, E_A ∪ E_C ∪ F_A ∪ F_C)`. -/
def linearNonuniformHypergraph (t : ℕ) : Hypergraph (LinearNonuniformVert t) where
  vertexSet := Set.univ
  edgeSet :=
    linearNonuniformEA t ∪ linearNonuniformEC t ∪ linearNonuniformFA t ∪ linearNonuniformFC t
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `linearNonuniformHypergraph t` is `Set.univ`. -/
@[simp, grind =]
theorem linearNonuniformHypergraph_vertexSet (t : ℕ) :
    V(linearNonuniformHypergraph t) = Set.univ := rfl

/-- The hyperedge set of `linearNonuniformHypergraph t` is `E_A ∪ E_C ∪ F_A ∪ F_C`. -/
@[simp, grind =]
theorem linearNonuniformHypergraph_edgeSet (t : ℕ) :
    E(linearNonuniformHypergraph t) =
      linearNonuniformEA t ∪ linearNonuniformEC t ∪ linearNonuniformFA t ∪
        linearNonuniformFC t := rfl

private lemma mem_linearNonuniformHypergraph_edgeSet_iff {t : ℕ}
    {e : Set (LinearNonuniformVert t)} :
    e ∈ E(linearNonuniformHypergraph t) ↔
      e ∈ linearNonuniformEA t ∨ e ∈ linearNonuniformEC t ∨
        e ∈ linearNonuniformFA t ∨ e ∈ linearNonuniformFC t := by
  rw [linearNonuniformHypergraph_edgeSet]
  simp only [Set.mem_union]
  tauto

/-- Involutive automorphism of `LinearNonuniformVert t` swapping `A` and `C` while fixing `b`. -/
private def swapAC (t : ℕ) : LinearNonuniformVert t ≃ LinearNonuniformVert t where
  toFun
    | Sum.inl p => Sum.inr (Sum.inl p)
    | Sum.inr (Sum.inl p) => Sum.inl p
    | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl p => Sum.inr (Sum.inl p)
    | Sum.inr (Sum.inl p) => Sum.inl p
    | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
  left_inv v := by rcases v with p | p | u <;> rfl
  right_inv v := by rcases v with p | p | u <;> rfl

@[simp]
private lemma swapAC_inl (t : ℕ) (p : Fin (t + 1) × Fin 2) :
    swapAC t (Sum.inl p) = Sum.inr (Sum.inl p) := rfl

@[simp]
private lemma swapAC_inr_inl (t : ℕ) (p : Fin (t + 1) × Fin 2) :
    swapAC t (Sum.inr (Sum.inl p)) = Sum.inl p := rfl

@[simp]
private lemma swapAC_b (t : ℕ) :
    swapAC t (linearNonuniformB t) = linearNonuniformB t := rfl

@[simp]
private lemma swapAC_swapAC (t : ℕ) (v : LinearNonuniformVert t) :
    swapAC t (swapAC t v) = v :=
  (swapAC t).left_inv v

private lemma image_swapAC_image_swapAC (t : ℕ) (e : Set (LinearNonuniformVert t)) :
    (swapAC t) '' ((swapAC t) '' e) = e := by
  rw [Set.image_image]; simp

private lemma image_swapAC_mem_edgeSet {t : ℕ} {e : Set (LinearNonuniformVert t)}
    (he : e ∈ E(linearNonuniformHypergraph t)) :
    (swapAC t) '' e ∈ E(linearNonuniformHypergraph t) := by
  rw [mem_linearNonuniformHypergraph_edgeSet_iff] at he ⊢
  rcases he with ⟨p, q, hpq, rfl⟩ | ⟨p, q, hpq, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨p, q, hpq, by simp [Set.image_insert_eq]⟩)
  · exact Or.inl ⟨p, q, hpq, by simp [Set.image_insert_eq]⟩
  · exact Or.inr (Or.inr (Or.inr ⟨i, by simp [Set.image_insert_eq]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨i, by simp [Set.image_insert_eq]⟩))

end Construction

section StructuralAndDegrees

/-- The vertex set of `linearNonuniformHypergraph t` is finite. -/
theorem linearNonuniformHypergraph_finite_vertexSet (t : ℕ) :
    V(linearNonuniformHypergraph t).Finite :=
  Set.finite_univ

/-- `linearNonuniformHypergraph t` is locally finite. -/
theorem linearNonuniformHypergraph_isLocallyFinite (t : ℕ) :
    IsLocallyFinite (linearNonuniformHypergraph t) :=
  isLocallyFinite_of_finite_vertexSet (linearNonuniformHypergraph_finite_vertexSet t)

private lemma ncard_mem_EA {t : ℕ} {e : Set (LinearNonuniformVert t)}
    (he : e ∈ linearNonuniformEA t) : e.ncard = 2 := by
  obtain ⟨p, q, hpq, rfl⟩ := he
  exact Set.ncard_pair fun h ↦ hpq (congrArg Prod.fst (Sum.inl.inj h))

private lemma ncard_mem_EC {t : ℕ} {e : Set (LinearNonuniformVert t)}
    (he : e ∈ linearNonuniformEC t) : e.ncard = 2 := by
  obtain ⟨p, q, hpq, rfl⟩ := he
  exact Set.ncard_pair fun h ↦ hpq (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h)))

private lemma ncard_mem_FA {t : ℕ} {e : Set (LinearNonuniformVert t)}
    (he : e ∈ linearNonuniformFA t) : e.ncard = 3 := by
  obtain ⟨i, rfl⟩ := he
  have h1 : linearNonuniformB t ∉ ({Sum.inl (i, 0), Sum.inl (i, 1)} : Set _) := by
    simp [linearNonuniformB]
  have h2 : (Sum.inl (i, 0) : LinearNonuniformVert t) ≠ Sum.inl (i, 1) := by simp
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_pair h2]

private lemma ncard_mem_FC {t : ℕ} {e : Set (LinearNonuniformVert t)}
    (he : e ∈ linearNonuniformFC t) : e.ncard = 3 := by
  obtain ⟨i, rfl⟩ := he
  have h1 : linearNonuniformB t ∉
      ({Sum.inr (Sum.inl (i, 0)), Sum.inr (Sum.inl (i, 1))} : Set _) := by
    simp [linearNonuniformB]
  have h2 : (Sum.inr (Sum.inl (i, 0)) : LinearNonuniformVert t) ≠ Sum.inr (Sum.inl (i, 1)) := by
    simp
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_pair h2]

/-- Every hyperedge of `linearNonuniformHypergraph t` has cardinality `2` or `3`. -/
theorem linearNonuniformHypergraph_ncard_edge (t : ℕ) {e : Set (LinearNonuniformVert t)}
    (he : e ∈ E(linearNonuniformHypergraph t)) : e.ncard = 2 ∨ e.ncard = 3 := by
  rcases mem_linearNonuniformHypergraph_edgeSet_iff.mp he with h | h | h | h
  · exact Or.inl (ncard_mem_EA h)
  · exact Or.inl (ncard_mem_EC h)
  · exact Or.inr (ncard_mem_FA h)
  · exact Or.inr (ncard_mem_FC h)

/-- `linearNonuniformHypergraph t` has finite loopless hyperedges (`2 ≤ e.ncard`). -/
theorem linearNonuniformHypergraph_isFiniteLoopless (t : ℕ) :
    IsFiniteLoopless (linearNonuniformHypergraph t) := by
  intro e he
  refine ⟨Set.toFinite e, ?_⟩
  rcases linearNonuniformHypergraph_ncard_edge t he with h | h <;> omega

/-- Candidate unique hyperedge containing a pair of distinct vertices `(u, v)` in `\mathcal{L}_t`
(`none` when `u` and `v` lie on opposite blocks `A` and `C` or coincide at `b`). -/
private def uniqueEdge (t : ℕ) :
    LinearNonuniformVert t → LinearNonuniformVert t → Option (Set (LinearNonuniformVert t))
  | Sum.inl p, Sum.inl q =>
      if p.1 = q.1 then some {linearNonuniformB t, Sum.inl (p.1, 0), Sum.inl (p.1, 1)}
      else some {Sum.inl p, Sum.inl q}
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) =>
      if p.1 = q.1 then
        some {linearNonuniformB t, Sum.inr (Sum.inl (p.1, 0)), Sum.inr (Sum.inl (p.1, 1))}
      else some {Sum.inr (Sum.inl p), Sum.inr (Sum.inl q)}
  | Sum.inl p, Sum.inr (Sum.inr ()) =>
      some {linearNonuniformB t, Sum.inl (p.1, 0), Sum.inl (p.1, 1)}
  | Sum.inr (Sum.inr ()), Sum.inl p =>
      some {linearNonuniformB t, Sum.inl (p.1, 0), Sum.inl (p.1, 1)}
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inr ()) =>
      some {linearNonuniformB t, Sum.inr (Sum.inl (p.1, 0)), Sum.inr (Sum.inl (p.1, 1))}
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl p) =>
      some {linearNonuniformB t, Sum.inr (Sum.inl (p.1, 0)), Sum.inr (Sum.inl (p.1, 1))}
  | _, _ => none

private lemma uniqueEdge_eq_some_of_mem {t : ℕ} {e : Set (LinearNonuniformVert t)}
    (he : e ∈ E(linearNonuniformHypergraph t)) {u v : LinearNonuniformVert t}
    (huv : u ≠ v) (hu : u ∈ e) (hv : v ∈ e) :
    uniqueEdge t u v = some e := by
  rcases mem_linearNonuniformHypergraph_edgeSet_iff.mp he with
    ⟨p, q, hpq, rfl⟩ | ⟨p, q, hpq, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases hu with rfl | hup <;> rcases hv with rfl | hvq
    · exact absurd rfl huv
    · rw [Set.mem_singleton_iff] at hvq; subst hvq; simp [uniqueEdge, hpq]
    · rw [Set.mem_singleton_iff] at hup; subst hup
      simp [uniqueEdge, Ne.symm hpq, Set.pair_comm]
    · rw [Set.mem_singleton_iff] at hup hvq; exact absurd (hup.trans hvq.symm) huv
  · rcases hu with rfl | hup <;> rcases hv with rfl | hvq
    · exact absurd rfl huv
    · rw [Set.mem_singleton_iff] at hvq; subst hvq; simp [uniqueEdge, hpq]
    · rw [Set.mem_singleton_iff] at hup; subst hup
      simp [uniqueEdge, Ne.symm hpq, Set.pair_comm]
    · rw [Set.mem_singleton_iff] at hup hvq; exact absurd (hup.trans hvq.symm) huv
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all [uniqueEdge, linearNonuniformB]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all [uniqueEdge, linearNonuniformB]

/-- `linearNonuniformHypergraph t` is a linear hypergraph (`|e ∩ f| ≤ 1` for distinct `e, f`). -/
theorem linearNonuniformHypergraph_isLinear (t : ℕ) :
    (linearNonuniformHypergraph t).IsLinear := by
  rw [Hypergraph.isLinear_def]
  intro e₁ he₁ e₂ he₂ hne u ⟨hu₁, hu₂⟩ v ⟨hv₁, hv₂⟩
  by_contra huv
  have h1 := uniqueEdge_eq_some_of_mem he₁ huv hu₁ hv₁
  have h2 := uniqueEdge_eq_some_of_mem he₂ huv hu₂ hv₂
  exact hne (Option.some.inj (h1.symm.trans h2))

/-- `linearNonuniformHypergraph t` is Sperner (simple: no hyperedge contains another). -/
theorem linearNonuniformHypergraph_isSperner (t : ℕ) :
    (linearNonuniformHypergraph t).IsSperner := by
  rw [Hypergraph.isSperner_iff]
  intro e₁ he₁ e₂ he₂ hne hsub
  have h2 : 2 ≤ e₁.ncard := (linearNonuniformHypergraph_isFiniteLoopless t).two_le_ncard he₁
  have hsub_inter : (e₁ ∩ e₂).Subsingleton :=
    (linearNonuniformHypergraph_isLinear t).inter_subsingleton he₁ he₂ hne
  rw [Set.inter_eq_self_of_subset_left hsub] at hsub_inter
  rcases hsub_inter.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp at h2

private lemma hAdj_b_inl (t : ℕ) (p : Fin (t + 1) × Fin 2) :
    HAdj (linearNonuniformHypergraph t) (linearNonuniformB t) (Sum.inl p) := by
  refine ⟨by simp [linearNonuniformB],
    {linearNonuniformB t, Sum.inl (p.1, 0), Sum.inl (p.1, 1)},
    mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨p.1, rfl⟩))),
    by simp, ?_⟩
  rcases p with ⟨i, a⟩; fin_cases a <;> simp

private lemma hAdj_b_inr_inl (t : ℕ) (p : Fin (t + 1) × Fin 2) :
    HAdj (linearNonuniformHypergraph t) (linearNonuniformB t) (Sum.inr (Sum.inl p)) := by
  refine ⟨by simp [linearNonuniformB],
    {linearNonuniformB t, Sum.inr (Sum.inl (p.1, 0)), Sum.inr (Sum.inl (p.1, 1))},
    mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr (Or.inr ⟨p.1, rfl⟩))),
    by simp, ?_⟩
  rcases p with ⟨i, a⟩; fin_cases a <;> simp

private lemma hAdj_inl_inl {t : ℕ} {p q : Fin (t + 1) × Fin 2} (hpq : p ≠ q) :
    HAdj (linearNonuniformHypergraph t) (Sum.inl p) (Sum.inl q) := by
  refine ⟨fun h ↦ hpq (Sum.inl.inj h), ?_⟩
  by_cases h1 : p.1 = q.1
  · refine ⟨{linearNonuniformB t, Sum.inl (p.1, 0), Sum.inl (p.1, 1)},
      mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨p.1, rfl⟩))),
      ?_, ?_⟩
    · rcases p with ⟨i, a⟩; fin_cases a <;> simp
    · rcases q with ⟨j, c⟩; dsimp only at h1; subst h1; fin_cases c <;> simp
  · exact ⟨{Sum.inl p, Sum.inl q},
      mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inl ⟨p, q, h1, rfl⟩),
      by simp, by simp⟩

private lemma not_hAdj_inl_inr_inl (t : ℕ) (p q : Fin (t + 1) × Fin 2) :
    ¬ HAdj (linearNonuniformHypergraph t) (Sum.inl p) (Sum.inr (Sum.inl q)) := by
  rintro ⟨hne, e, he, hp, hq⟩
  have h := uniqueEdge_eq_some_of_mem he hne hp hq
  simp [uniqueEdge] at h

/-- `linearNonuniformHypergraph t` is connected. -/
theorem linearNonuniformHypergraph_isConnected (t : ℕ) :
    (linearNonuniformHypergraph t).IsConnected := by
  refine ⟨⟨linearNonuniformB t, trivial⟩, fun u _ v _ ↦ ?_⟩
  have hreach_b : ∀ w : LinearNonuniformVert t,
      (linearNonuniformHypergraph t).VertReachable (linearNonuniformB t) w := fun w ↦ by
    rcases w with p | p | ⟨⟩
    · exact (hAdj_b_inl t p).vertReachable
    · exact (hAdj_b_inr_inl t p).vertReachable
    · exact Hypergraph.VertReachable.refl trivial
  exact (hreach_b u).symm.trans (hreach_b v)

/-- For `1 ≤ t`, `linearNonuniformHypergraph t` is not `r`-uniform for any `r : ℕ`. -/
theorem linearNonuniformHypergraph_not_isUniform {t : ℕ} (ht : 1 ≤ t) (r : ℕ) :
    ¬ (linearNonuniformHypergraph t).IsUniform r := by
  intro hu
  let j : Fin (t + 1) := ⟨1, by omega⟩
  have hj : (0 : Fin (t + 1)) ≠ j := by simp [j, Fin.ext_iff]
  have he₂ : ({Sum.inl (0, 0), Sum.inl (j, 0)} : Set (LinearNonuniformVert t)) ∈
      E(linearNonuniformHypergraph t) :=
    mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inl ⟨(0, 0), (j, 0), hj, rfl⟩)
  have he₃ : ({linearNonuniformB t, Sum.inl (0, 0), Sum.inl (0, 1)} :
      Set (LinearNonuniformVert t)) ∈ E(linearNonuniformHypergraph t) :=
    mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))
  have hr₂ : r = 2 := (hu.ncard_eq he₂).symm.trans (ncard_mem_EA ⟨(0, 0), (j, 0), hj, rfl⟩)
  have hr₃ : r = 3 := (hu.ncard_eq he₃).symm.trans (ncard_mem_FA ⟨0, rfl⟩)
  omega

private lemma faEdge_inj {t : ℕ} {i j : Fin (t + 1)}
    (hij : ({linearNonuniformB t, Sum.inl (i, 0), Sum.inl (i, 1)} :
      Set (LinearNonuniformVert t)) =
      {linearNonuniformB t, Sum.inl (j, 0), Sum.inl (j, 1)}) : i = j := by
  have hmem : (Sum.inl (i, 0) : LinearNonuniformVert t) ∈
      ({linearNonuniformB t, Sum.inl (j, 0), Sum.inl (j, 1)} : Set _) := by
    rw [← hij]; simp
  simp only [linearNonuniformB, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
    Sum.inl.injEq, Prod.mk.injEq, zero_ne_one, and_false, or_false, false_or] at hmem
  exact hmem.1

private lemma fcEdge_inj {t : ℕ} {i j : Fin (t + 1)}
    (hij : ({linearNonuniformB t, Sum.inr (Sum.inl (i, 0)), Sum.inr (Sum.inl (i, 1))} :
      Set (LinearNonuniformVert t)) =
      {linearNonuniformB t, Sum.inr (Sum.inl (j, 0)), Sum.inr (Sum.inl (j, 1))}) : i = j := by
  have hmem : (Sum.inr (Sum.inl (i, 0)) : LinearNonuniformVert t) ∈
      ({linearNonuniformB t, Sum.inr (Sum.inl (j, 0)), Sum.inr (Sum.inl (j, 1))} : Set _) := by
    rw [← hij]; simp
  simp only [linearNonuniformB, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq,
    reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq, zero_ne_one, and_false, or_false,
    false_or] at hmem
  exact hmem.1

/-- The family `F_A` of bridge hyperedges on `A` has cardinality `t + 1`. -/
theorem ncard_linearNonuniformFA (t : ℕ) : (linearNonuniformFA t).ncard = t + 1 := by
  have hrange : Set.range (fun i : Fin (t + 1) ↦
      ({linearNonuniformB t, Sum.inl (i, 0), Sum.inl (i, 1)} : Set _)) = linearNonuniformFA t := by
    ext e; simp [linearNonuniformFA_def, eq_comm]
  rw [← hrange, Set.ncard_range_of_injective (fun _ _ h ↦ faEdge_inj h), Nat.card_fin]

private lemma ncard_linearNonuniformFC (t : ℕ) : (linearNonuniformFC t).ncard = t + 1 := by
  have hrange : Set.range (fun i : Fin (t + 1) ↦
      ({linearNonuniformB t, Sum.inr (Sum.inl (i, 0)), Sum.inr (Sum.inl (i, 1))} : Set _)) =
      linearNonuniformFC t := by
    ext e; simp [linearNonuniformFC_def, eq_comm]
  rw [← hrange, Set.ncard_range_of_injective (fun _ _ h ↦ fcEdge_inj h), Nat.card_fin]

/-- The central bridge vertex `b` has incidence degree `2 * (t + 1)` in `\mathcal{L}_t`. -/
theorem linearNonuniformHypergraph_degree_b (t : ℕ) :
    (linearNonuniformHypergraph t).degree (linearNonuniformB t) = 2 * (t + 1) := by
  have hinc : (linearNonuniformHypergraph t).incEdges (linearNonuniformB t) =
      linearNonuniformFA t ∪ linearNonuniformFC t := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, mem_linearNonuniformHypergraph_edgeSet_iff,
      Set.mem_union]
    refine ⟨?_, fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ hi ▸ ⟨Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)), by simp⟩)
      (fun ⟨i, hi⟩ ↦ hi ▸ ⟨Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)), by simp⟩)⟩
    rintro ⟨⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | hFA | hFC, hb⟩
    · simp [linearNonuniformB] at hb
    · simp [linearNonuniformB] at hb
    · exact Or.inl hFA
    · exact Or.inr hFC
  have hdisj : Disjoint (linearNonuniformFA t) (linearNonuniformFC t) :=
    Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
      have hmem : (Sum.inl (i, 0) : LinearNonuniformVert t) ∈
          ({linearNonuniformB t, Sum.inr (Sum.inl (j, 0)), Sum.inr (Sum.inl (j, 1))} : Set _) := by
        rw [← hj, hi]; simp
      simp [linearNonuniformB] at hmem
  rw [Hypergraph.degree_def, hinc, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ncard_linearNonuniformFA, ncard_linearNonuniformFC]
  omega

private lemma degree_swapAC (t : ℕ) (v : LinearNonuniformVert t) :
    (linearNonuniformHypergraph t).degree (swapAC t v) =
      (linearNonuniformHypergraph t).degree v := by
  have himg : (linearNonuniformHypergraph t).incEdges (swapAC t v) =
      (Set.image (swapAC t)) '' (linearNonuniformHypergraph t).incEdges v := by
    ext e; simp only [Hypergraph.mem_incEdges_iff, Set.mem_image]
    exact ⟨fun ⟨he, hv⟩ ↦ ⟨(swapAC t) '' e,
        ⟨image_swapAC_mem_edgeSet he, ⟨swapAC t v, hv, swapAC_swapAC t v⟩⟩,
        image_swapAC_image_swapAC t e⟩,
      fun ⟨f, ⟨hf, hvf⟩, heq⟩ ↦ heq ▸ ⟨image_swapAC_mem_edgeSet hf, ⟨v, hvf, rfl⟩⟩⟩
  rw [Hypergraph.degree_def, Hypergraph.degree_def, himg,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr (swapAC t).injective)]

private lemma card_subtype_fst_ne (t : ℕ) (i : Fin (t + 1)) :
    Fintype.card {q : Fin (t + 1) × Fin 2 // q.1 ≠ i} = 2 * t := by
  classical
  have hcard := Fintype.card_subtype_compl (fun q : Fin (t + 1) × Fin 2 ↦ q.1 = i)
  have heq : Fintype.card {q : Fin (t + 1) × Fin 2 // q.1 = i} = 2 := by
    let e : Fin 2 ≃ {q : Fin (t + 1) × Fin 2 // q.1 = i} :=
      ⟨fun a ↦ ⟨(i, a), rfl⟩, fun q ↦ q.1.2, fun _ ↦ rfl,
        fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl)⟩
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin 2)
  have hall : Fintype.card (Fin (t + 1) × Fin 2) = 2 * (t + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  change Fintype.card {x : Fin (t + 1) × Fin 2 // ¬ x.1 = i} = 2 * t
  rw [hcard, heq, hall]; omega

private lemma degree_inl (t : ℕ) (p : Fin (t + 1) × Fin 2) :
    (linearNonuniformHypergraph t).degree (Sum.inl p) = 2 * t + 1 := by
  let S_EA : Set (Set (LinearNonuniformVert t)) :=
    Set.range fun q : {q : Fin (t + 1) × Fin 2 // q.1 ≠ p.1} ↦
      ({Sum.inl p, Sum.inl q.1} : Set (LinearNonuniformVert t))
  let e_FA : Set (LinearNonuniformVert t) :=
    {linearNonuniformB t, Sum.inl (p.1, 0), Sum.inl (p.1, 1)}
  have hinc : (linearNonuniformHypergraph t).incEdges (Sum.inl p) = insert e_FA S_EA := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, mem_linearNonuniformHypergraph_edgeSet_iff,
      Set.mem_insert_iff, S_EA, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨⟨p', q', hpq', rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨i, rfl⟩ | ⟨_, rfl⟩, hp⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq] at hp
        rcases hp with rfl | rfl
        · exact Or.inr ⟨q', Ne.symm hpq', rfl⟩
        · exact Or.inr ⟨p', hpq', Set.pair_comm _ _⟩
      · simp at hp
      · simp only [linearNonuniformB, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
          Sum.inl.injEq, false_or] at hp
        have hi : i = p.1 := by rcases hp with rfl | rfl <;> rfl
        subst hi; exact Or.inl rfl
      · simp [linearNonuniformB] at hp
    · rintro (rfl | ⟨q, hqp, rfl⟩)
      · refine ⟨Or.inr (Or.inr (Or.inl ⟨p.1, rfl⟩)), ?_⟩
        rcases p with ⟨i, a⟩; fin_cases a <;> simp [e_FA]
      · exact ⟨Or.inl ⟨p, q, Ne.symm hqp, rfl⟩, by simp⟩
  have hnotMem : e_FA ∉ S_EA := by
    rintro ⟨q, hq⟩
    dsimp only at hq
    have hb : linearNonuniformB t ∈ ({Sum.inl p, Sum.inl q.1} : Set _) := by
      rw [hq]; simp [e_FA]
    simp [linearNonuniformB] at hb
  have hinj : Function.Injective (fun q : {q : Fin (t + 1) × Fin 2 // q.1 ≠ p.1} ↦
      ({Sum.inl p, Sum.inl q.1} : Set (LinearNonuniformVert t))) := by
    intro q₁ q₂ heq
    dsimp only at heq
    have hmem : (Sum.inl q₁.1 : LinearNonuniformVert t) ∈
        ({Sum.inl p, Sum.inl q₂.1} : Set _) := by rw [← heq]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq] at hmem
    exact hmem.elim (fun hqp ↦ absurd (congrArg Prod.fst hqp) q₁.2) Subtype.ext
  rw [Hypergraph.degree_def, hinc, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _),
    Set.ncard_range_of_injective hinj, ← Fintype.card_eq_nat_card, card_subtype_fst_ne]

/-- Every vertex in `A ∪ C` has incidence degree `2 * t + 1` in `\mathcal{L}_t`. -/
theorem linearNonuniformHypergraph_degree_of_mem_A_union_C (t : ℕ)
    {x : LinearNonuniformVert t} (hx : x ∈ linearNonuniformA t ∪ linearNonuniformC t) :
    (linearNonuniformHypergraph t).degree x = 2 * t + 1 := by
  rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact degree_inl t p
  · dsimp only
    rw [← swapAC_inl t p, degree_swapAC, degree_inl]

/-- The minimum incidence degree of `linearNonuniformHypergraph t` equals `2 * t + 1`. -/
theorem linearNonuniformHypergraph_minDegree (t : ℕ) :
    (linearNonuniformHypergraph t).minDegree = 2 * t + 1 := by
  apply le_antisymm
  · exact ((linearNonuniformHypergraph t).minDegree_le_degree trivial).trans_eq
      (degree_inl t (0, 0))
  · rw [Hypergraph.minDegree_def]
    refine le_csInf ⟨_, Sum.inl (0, 0), trivial, rfl⟩ ?_
    rintro _ ⟨v, -, rfl⟩
    rcases v with p | p | ⟨⟩
    · exact (degree_inl t p).ge
    · rw [← swapAC_inl t p, degree_swapAC, degree_inl]
    · change 2 * t + 1 ≤ (linearNonuniformHypergraph t).degree (linearNonuniformB t)
      rw [linearNonuniformHypergraph_degree_b]; omega

end StructuralAndDegrees

section EdgeConnectivity

/-- The edge boundary of `A` in `linearNonuniformHypergraph t` is `F_A`. -/
theorem edgeBoundary_linearNonuniformA (t : ℕ) :
    edgeBoundary (linearNonuniformHypergraph t) (linearNonuniformA t) =
      linearNonuniformFA t := by
  ext e
  simp only [mem_edgeBoundary_iff, linearNonuniformHypergraph_vertexSet]
  constructor
  · rintro ⟨he, ⟨u, hue, huA⟩, ⟨v, hve, -, hvnotA⟩⟩
    rcases mem_linearNonuniformHypergraph_edgeSet_iff.mp he with
      ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | hFA | ⟨_, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hve
      rcases hve with rfl | rfl <;> exact absurd ⟨_, rfl⟩ hvnotA
    · obtain ⟨w, rfl⟩ := huA; simp at hue
    · exact hFA
    · obtain ⟨w, rfl⟩ := huA; simp [linearNonuniformB] at hue
  · rintro ⟨i, rfl⟩
    refine ⟨mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))),
      ⟨Sum.inl (i, 0), by simp, ⟨(i, 0), rfl⟩⟩,
      ⟨linearNonuniformB t, by simp, trivial, fun ⟨p, hp⟩ ↦ by simp [linearNonuniformB] at hp⟩⟩

/-- Upper bound `\lambda(\mathcal{L}_t) ≤ t + 1` witnessed by the vertex cut `A`. -/
theorem edgeConnectivity_linearNonuniformHypergraph_le (t : ℕ) :
    edgeConnectivity (linearNonuniformHypergraph t) ≤ t + 1 := by
  have hA : (linearNonuniformA t).Nonempty := ⟨Sum.inl (0, 0), ⟨(0, 0), rfl⟩⟩
  have hAc : (V(linearNonuniformHypergraph t) \ linearNonuniformA t).Nonempty :=
    ⟨linearNonuniformB t, trivial, fun ⟨p, hp⟩ ↦ by simp [linearNonuniformB] at hp⟩
  calc edgeConnectivity (linearNonuniformHypergraph t)
      ≤ (edgeBoundary (linearNonuniformHypergraph t) (linearNonuniformA t)).ncard :=
        edgeConnectivity_le_ncard_edgeBoundary (Set.subset_univ _) hA hAc (Set.toFinite _)
    _ = (linearNonuniformFA t).ncard := by rw [edgeBoundary_linearNonuniformA]
    _ = t + 1 := ncard_linearNonuniformFA t

private lemma exists_disjoint_of_pairwiseDisjoint {α ι : Type*} [Fintype ι]
    {P : ι → Set α} (hdisj : (Set.univ : Set ι).PairwiseDisjoint P)
    {F : Set α} (hFfin : F.Finite) (hFcard : F.ncard < Fintype.card ι) :
    ∃ i : ι, Disjoint (P i) F := by
  by_contra hnone
  push Not at hnone
  choose f hf using fun i ↦ Set.not_disjoint_iff.mp (hnone i)
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj trivial trivial hne) (hf i).1 (hij ▸ (hf j).1)
  have hsub : Set.range f ⊆ F := by rintro _ ⟨i, rfl⟩; exact (hf i).2
  have hle : Fintype.card ι ≤ F.ncard := by
    rw [Fintype.card_eq_nat_card, ← Set.ncard_range_of_injective hinj]
    exact Set.ncard_le_ncard hsub hFfin
  omega

private def flipFin2 (a : Fin 2) : Fin 2 :=
  if a = 0 then 1 else 0

private lemma flipFin2_ne_self (a : Fin 2) : flipFin2 a ≠ a := by
  fin_cases a <;> decide

private lemma card_subtype_fst_ne_two {t : ℕ} {i j : Fin (t + 1)} (hij : i ≠ j) :
    Fintype.card (Bool ⊕ {w : Fin (t + 1) × Fin 2 // w.1 ≠ i ∧ w.1 ≠ j}) = 2 * t := by
  classical
  have hcard := Fintype.card_subtype_compl (fun w : Fin (t + 1) × Fin 2 ↦ w.1 = i ∨ w.1 = j)
  have heq : Fintype.card {w : Fin (t + 1) × Fin 2 // w.1 = i ∨ w.1 = j} = 4 := by
    let e : Bool × Fin 2 ≃ {w : Fin (t + 1) × Fin 2 // w.1 = i ∨ w.1 = j} :=
      { toFun := fun ⟨b, a⟩ ↦ if b then ⟨(i, a), Or.inl rfl⟩ else ⟨(j, a), Or.inr rfl⟩
        invFun := fun w ↦ (decide (w.1.1 = i), w.1.2)
        left_inv := fun ⟨b, a⟩ ↦ by cases b <;> simp [hij.symm]
        right_inv := fun ⟨⟨k, a⟩, hk⟩ ↦ by rcases hk with rfl | rfl <;> simp [hij.symm] }
    exact (Fintype.card_congr e).symm.trans (by decide)
  have hall : Fintype.card (Fin (t + 1) × Fin 2) = 2 * (t + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have hsub : Fintype.card {w : Fin (t + 1) × Fin 2 // w.1 ≠ i ∧ w.1 ≠ j} =
      Fintype.card {w : Fin (t + 1) × Fin 2 // ¬ (w.1 = i ∨ w.1 = j)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_or.symm)
  rw [Fintype.card_sum, Fintype.card_bool, hsub, hcard, heq, hall]; omega

/-- Edge-connectivity of `K_{2,...,2}` (`s = t + 1 ≥ 2`): deleting fewer than `t + 1` hyperedges
leaves all vertices of an injective cross-part copy mutually reachable. -/
private lemma vertReachable_part_deleteEdges {V : Type*} {H : Hypergraph V} {t : ℕ} (ht : 1 ≤ t)
    {emb : Fin (t + 1) × Fin 2 → V} (hemb : Function.Injective emb)
    (hV : ∀ p, emb p ∈ V(H))
    (hE : ∀ p q : Fin (t + 1) × Fin 2, p.1 ≠ q.1 → {emb p, emb q} ∈ E(H))
    {F : Set (Set V)} (hFfin : F.Finite) (hFcard : F.ncard < t + 1)
    (p q : Fin (t + 1) × Fin 2) :
    (H.deleteEdges F).VertReachable (emb p) (emb q) := by
  have hstep : ∀ u v : Fin (t + 1) × Fin 2, u.1 ≠ v.1 → {emb u, emb v} ∉ F →
      (H.deleteEdges F).VertReachable (emb u) (emb v) := fun u v huv hnotF ↦
    Hypergraph.VertReachable.of_mem_edgeSet (H := H.deleteEdges F)
      (Hypergraph.mem_deleteEdges_edgeSet_iff.mpr ⟨hE u v huv, hnotF⟩) (by simp) (by simp)
  have hpair_eq : ∀ u₁ v₁ u₂ v₂ : Fin (t + 1) × Fin 2,
      ({emb u₁, emb v₁} : Set V) = {emb u₂, emb v₂} ↔
        (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := fun _ _ _ _ ↦ by
    rw [Set.pair_eq_pair_iff]; simp only [hemb.eq_iff]
  by_cases hpq : p = q
  · subst hpq; exact Hypergraph.VertReachable.refl (by simpa using hV p)
  · rcases p with ⟨i, a⟩
    rcases q with ⟨j, c⟩
    by_cases hij : i = j
    · subst hij
      let ι := {w : Fin (t + 1) × Fin 2 // w.1 ≠ i}
      let P : ι → Set (Set V) := fun w ↦ {{emb (i, a), emb w.1}, {emb w.1, emb (i, c)}}
      have hdisj : (Set.univ : Set ι).PairwiseDisjoint P := by
        intro w₁ _ w₂ _ hne
        refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ hne (Subtype.ext ?_)
        have hmem : ∀ w : ι, e ∈ P w → ∃ d : Fin 2, e = {emb (i, d), emb w.1} := fun w hw ↦
          hw.elim (fun h ↦ ⟨a, h⟩) fun h ↦
            ⟨c, (Set.mem_singleton_iff.mp h).trans (Set.pair_comm _ _)⟩
        obtain ⟨d₁, hd₁⟩ := hmem w₁ he₁
        obtain ⟨d₂, hd₂⟩ := hmem w₂ he₂
        rcases (hpair_eq (i, d₁) w₁.1 (i, d₂) w₂.1).mp (hd₁.symm.trans hd₂) with
          ⟨_, hw⟩ | ⟨hiw, _⟩
        · exact hw
        · exact absurd (congrArg Prod.fst hiw).symm w₂.2
      obtain ⟨w, hw⟩ := exists_disjoint_of_pairwiseDisjoint hdisj hFfin
        (by dsimp only [ι]; rw [card_subtype_fst_ne]; omega)
      exact (hstep (i, a) w.1 w.2.symm fun h ↦ Set.disjoint_left.mp hw (by simp [P]) h).trans
        (hstep w.1 (i, c) w.2 fun h ↦ Set.disjoint_left.mp hw (by simp [P]) h)
    · let ι := Bool ⊕ {w : Fin (t + 1) × Fin 2 // w.1 ≠ i ∧ w.1 ≠ j}
      let P : ι → Set (Set V) := fun
        | Sum.inl false => {{emb (i, a), emb (j, c)}}
        | Sum.inl true =>
            {{emb (i, a), emb (j, flipFin2 c)},
             {emb (j, flipFin2 c), emb (i, flipFin2 a)},
             {emb (i, flipFin2 a), emb (j, c)}}
        | Sum.inr w => {{emb (i, a), emb w.1}, {emb w.1, emb (j, c)}}
      have hlocal : ∀ b : Bool, ∀ e ∈ P (Sum.inl b),
          ∃ u v : Fin (t + 1) × Fin 2, (u.1 = i ∨ u.1 = j) ∧ (v.1 = i ∨ v.1 = j) ∧
            e = {emb u, emb v} := by
        rintro (_ | _) e he
        · exact ⟨(i, a), (j, c), Or.inl rfl, Or.inr rfl, Set.mem_singleton_iff.mp he⟩
        · simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨(i, a), (j, flipFin2 c), Or.inl rfl, Or.inr rfl, rfl⟩
          · exact ⟨(j, flipFin2 c), (i, flipFin2 a), Or.inr rfl, Or.inl rfl, rfl⟩
          · exact ⟨(i, flipFin2 a), (j, c), Or.inl rfl, Or.inr rfl, rfl⟩
      have hremote : ∀ (w : {w : Fin (t + 1) × Fin 2 // w.1 ≠ i ∧ w.1 ≠ j}),
          ∀ e ∈ P (Sum.inr w), ∃ u : Fin (t + 1) × Fin 2, (u.1 = i ∨ u.1 = j) ∧
            e = {emb u, emb w.1} := fun w e he ↦
        he.elim (fun h ↦ ⟨(i, a), Or.inl rfl, h⟩) fun h ↦
          ⟨(j, c), Or.inr rfl, (Set.mem_singleton_iff.mp h).trans (Set.pair_comm _ _)⟩
      have hdisj_ft : Disjoint (P (Sum.inl false)) (P (Sum.inl true)) := by
        refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
        rw [Set.mem_singleton_iff] at he₁; subst he₁
        simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff] at he₂
        rcases he₂ with h1 | h2 | h3
        · rcases (hpair_eq (i, a) (j, c) (i, a) (j, flipFin2 c)).mp h1 with ⟨_, hc⟩ | ⟨h', _⟩
          · exact flipFin2_ne_self c (Prod.mk.inj hc).2.symm
          · exact hij (Prod.mk.inj h').1
        · rcases (hpair_eq (i, a) (j, c) (j, flipFin2 c) (i, flipFin2 a)).mp h2 with
            ⟨h', _⟩ | ⟨ha, _⟩
          · exact hij (Prod.mk.inj h').1
          · exact flipFin2_ne_self a (Prod.mk.inj ha).2.symm
        · rcases (hpair_eq (i, a) (j, c) (i, flipFin2 a) (j, c)).mp h3 with ⟨ha, _⟩ | ⟨h', _⟩
          · exact flipFin2_ne_self a (Prod.mk.inj ha).2.symm
          · exact hij (Prod.mk.inj h').1
      have hdisj_lr : ∀ (b : Bool) (w : {w : Fin (t + 1) × Fin 2 // w.1 ≠ i ∧ w.1 ≠ j}),
          Disjoint (P (Sum.inl b)) (P (Sum.inr w)) := fun b w ↦
        Set.disjoint_left.mpr fun e hb hw ↦ by
          obtain ⟨u₁, v₁, hu₁, hv₁, he₁⟩ := hlocal b e hb
          obtain ⟨u₂, _, he₂⟩ := hremote w e hw
          rcases (hpair_eq u₁ v₁ u₂ w.1).mp (he₁.symm.trans he₂) with ⟨_, hvw⟩ | ⟨huw, _⟩
          · rw [hvw] at hv₁; exact hv₁.elim w.2.1 w.2.2
          · rw [huw] at hu₁; exact hu₁.elim w.2.1 w.2.2
      have hdisj : (Set.univ : Set ι).PairwiseDisjoint P := by
        intro k₁ _ k₂ _ hne
        rcases k₁ with (_ | _) | w₁ <;> rcases k₂ with (_ | _) | w₂
        · exact absurd rfl hne
        · exact hdisj_ft
        · exact hdisj_lr false w₂
        · exact hdisj_ft.symm
        · exact absurd rfl hne
        · exact hdisj_lr true w₂
        · exact (hdisj_lr false w₁).symm
        · exact (hdisj_lr true w₁).symm
        · refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
          obtain ⟨u₁, _, hd₁⟩ := hremote w₁ e he₁
          obtain ⟨u₂, hu₂, hd₂⟩ := hremote w₂ e he₂
          rcases (hpair_eq u₁ w₁.1 u₂ w₂.1).mp (hd₁.symm.trans hd₂) with ⟨_, hw⟩ | ⟨_, hw⟩
          · exact hne (congrArg Sum.inr (Subtype.ext hw))
          · rw [← hw] at hu₂; exact hu₂.elim w₁.2.1 w₁.2.2
      obtain ⟨k, hk⟩ := exists_disjoint_of_pairwiseDisjoint hdisj hFfin
        (by dsimp only [ι]; rw [card_subtype_fst_ne_two hij]; omega)
      rcases k with (_ | _) | w
      · exact hstep (i, a) (j, c) hij fun h ↦ Set.disjoint_left.mp hk (by simp [P]) h
      · exact ((hstep (i, a) (j, flipFin2 c) hij
            fun h ↦ Set.disjoint_left.mp hk (by simp [P]) h).trans
          (hstep (j, flipFin2 c) (i, flipFin2 a) (Ne.symm hij)
            fun h ↦ Set.disjoint_left.mp hk (by simp [P]) h)).trans
          (hstep (i, flipFin2 a) (j, c) hij
            fun h ↦ Set.disjoint_left.mp hk (by simp [P]) h)
      · exact (hstep (i, a) w.1 w.2.1.symm fun h ↦ Set.disjoint_left.mp hk (by simp [P]) h).trans
          (hstep w.1 (j, c) w.2.2 fun h ↦ Set.disjoint_left.mp hk (by simp [P]) h)

/-- Lower bound `t + 1 ≤ \lambda(\mathcal{L}_t)` for `1 ≤ t`. -/
theorem le_edgeConnectivity_linearNonuniformHypergraph {t : ℕ} (ht : 1 ≤ t) :
    t + 1 ≤ edgeConnectivity (linearNonuniformHypergraph t) := by
  have h2 : 2 ≤ V(linearNonuniformHypergraph t).encard := by
    have hne : (Sum.inl (0, 0) : LinearNonuniformVert t) ≠ linearNonuniformB t := by
      simp [linearNonuniformB]
    rw [← Set.encard_pair hne]; exact Set.encard_le_encard (Set.subset_univ _)
  rw [le_edgeConnectivity_iff_deleteEdges_isConnected
    (linearNonuniformHypergraph_isLocallyFinite t)
    (linearNonuniformHypergraph_isConnected t) h2]
  intro F _ hFfin hFcard
  let L' := (linearNonuniformHypergraph t).deleteEdges F
  have hreachA : ∀ p q : Fin (t + 1) × Fin 2, L'.VertReachable (Sum.inl p) (Sum.inl q) :=
    vertReachable_part_deleteEdges ht Sum.inl_injective (fun _ ↦ trivial)
      (fun p q hpq ↦ mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inl ⟨p, q, hpq, rfl⟩))
      hFfin hFcard
  have hreachC : ∀ p q : Fin (t + 1) × Fin 2,
      L'.VertReachable (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl q)) :=
    vertReachable_part_deleteEdges ht (Sum.inr_injective.comp Sum.inl_injective) (fun _ ↦ trivial)
      (fun p q hpq ↦ mem_linearNonuniformHypergraph_edgeSet_iff.mpr
        (Or.inr (Or.inl ⟨p, q, hpq, rfl⟩)))
      hFfin hFcard
  have hdisjFA : (Set.univ : Set (Fin (t + 1))).PairwiseDisjoint
      (fun i : Fin (t + 1) ↦
        ({{linearNonuniformB t, Sum.inl (i, (0 : Fin 2)), Sum.inl (i, (1 : Fin 2))}} :
          Set (Set (LinearNonuniformVert t)))) :=
    fun i _ j _ hij ↦ Set.disjoint_singleton.mpr fun heq ↦ hij (faEdge_inj heq)
  obtain ⟨i₀, hi₀⟩ := exists_disjoint_of_pairwiseDisjoint hdisjFA hFfin (by simpa using hFcard)
  have hbA : L'.VertReachable (linearNonuniformB t) (Sum.inl (i₀, 0)) :=
    Hypergraph.VertReachable.of_mem_edgeSet (H := L')
      (Hypergraph.mem_deleteEdges_edgeSet_iff.mpr
        ⟨mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i₀, rfl⟩))),
          Set.disjoint_singleton_left.mp hi₀⟩) (by simp) (by simp)
  have hdisjFC : (Set.univ : Set (Fin (t + 1))).PairwiseDisjoint
      (fun i : Fin (t + 1) ↦
        ({{linearNonuniformB t, Sum.inr (Sum.inl (i, (0 : Fin 2))),
            Sum.inr (Sum.inl (i, (1 : Fin 2)))}} :
          Set (Set (LinearNonuniformVert t)))) :=
    fun i _ j _ hij ↦ Set.disjoint_singleton.mpr fun heq ↦ hij (fcEdge_inj heq)
  obtain ⟨j₀, hj₀⟩ := exists_disjoint_of_pairwiseDisjoint hdisjFC hFfin (by simpa using hFcard)
  have hbC : L'.VertReachable (linearNonuniformB t) (Sum.inr (Sum.inl (j₀, 0))) :=
    Hypergraph.VertReachable.of_mem_edgeSet (H := L')
      (Hypergraph.mem_deleteEdges_edgeSet_iff.mpr
        ⟨mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr (Or.inr ⟨j₀, rfl⟩))),
          Set.disjoint_singleton_left.mp hj₀⟩) (by simp) (by simp)
  have hreach_b : ∀ w : LinearNonuniformVert t, L'.VertReachable (linearNonuniformB t) w :=
    fun w ↦ by
      rcases w with p | p | ⟨⟩
      · exact hbA.trans (hreachA (i₀, 0) p)
      · exact hbC.trans (hreachC (j₀, 0) p)
      · exact Hypergraph.VertReachable.refl trivial
  exact ⟨⟨linearNonuniformB t, trivial⟩, fun u _ v _ ↦ (hreach_b u).symm.trans (hreach_b v)⟩

/-- For `1 ≤ t`, the edge-connectivity of `linearNonuniformHypergraph t` equals `t + 1`. -/
theorem edgeConnectivity_linearNonuniformHypergraph {t : ℕ} (ht : 1 ≤ t) :
    edgeConnectivity (linearNonuniformHypergraph t) = t + 1 :=
  le_antisymm (edgeConnectivity_linearNonuniformHypergraph_le t)
    (le_edgeConnectivity_linearNonuniformHypergraph ht)

/-- For `1 ≤ t`, `\lambda(\mathcal{L}_t) = \delta(\mathcal{L}_t) - t`. -/
theorem edgeConnectivity_linearNonuniformHypergraph_eq_minDegree_sub {t : ℕ} (ht : 1 ≤ t) :
    edgeConnectivity (linearNonuniformHypergraph t) =
      (linearNonuniformHypergraph t).minDegree - t := by
  rw [edgeConnectivity_linearNonuniformHypergraph ht, linearNonuniformHypergraph_minDegree]
  omega

end EdgeConnectivity

section PositiveCurvature

private lemma vertMem (t : ℕ) (u : LinearNonuniformVert t) :
    u ∈ V(linearNonuniformHypergraph t) := by simp

private def metricEmb (t : ℕ) (u : LinearNonuniformVert t) :
    HypergraphMetric (linearNonuniformHypergraph t) :=
  toHypergraphMetric (linearNonuniformHypergraph t) ⟨u, vertMem t u⟩

private lemma metricEmb_injective (t : ℕ) : Function.Injective (metricEmb t) :=
  (toHypergraphMetric (linearNonuniformHypergraph t)).injective.comp
    (fun _ _ h ↦ Subtype.mk.inj h)

private lemma sum_linearNonuniformVert {t : ℕ} (f : LinearNonuniformVert t → ℝ) :
    (∑ v : LinearNonuniformVert t, f v) =
      (∑ q : Fin (t + 1) × Fin 2, f (Sum.inl q)) +
      (∑ r : Fin (t + 1) × Fin 2, f (Sum.inr (Sum.inl r))) +
      f (linearNonuniformB t) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hu : (∑ u : Unit, f (Sum.inr (Sum.inr u))) = f (linearNonuniformB t) :=
    Fintype.sum_unique _
  rw [hu, ← add_assoc]

private lemma hAdj_swapAC_iff (t : ℕ) (x z : LinearNonuniformVert t) :
    HAdj (linearNonuniformHypergraph t) (swapAC t x) (swapAC t z) ↔
      HAdj (linearNonuniformHypergraph t) x z := by
  have hdir : ∀ a b : LinearNonuniformVert t, HAdj (linearNonuniformHypergraph t) a b →
      HAdj (linearNonuniformHypergraph t) (swapAC t a) (swapAC t b) := by
    rintro a b ⟨hne, e, he, ha, hb⟩
    exact ⟨(swapAC t).injective.ne hne, (swapAC t) '' e, image_swapAC_mem_edgeSet he,
      ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  exact ⟨fun h ↦ by simpa using hdir _ _ h, hdir x z⟩

private lemma eeStepProb_swapAC (t : ℕ) (x z : LinearNonuniformVert t) :
    eeStepProb (linearNonuniformHypergraph t) (swapAC t x) (swapAC t z) =
      eeStepProb (linearNonuniformHypergraph t) x z := by
  classical
  rw [eeStepProb_def, eeStepProb_def]; dsimp only
  by_cases hadj : HAdj (linearNonuniformHypergraph t) x z
  · have hadj' : HAdj (linearNonuniformHypergraph t) (swapAC t x) (swapAC t z) :=
      (hAdj_swapAC_iff t x z).mpr hadj
    rw [ite_eq_left hadj', ite_eq_left hadj, degree_swapAC]
    congr 1
    obtain ⟨e, ⟨heE, hxe, hze⟩, huniq⟩ :=
      hadj.existsUnique_edge_of_isLinear (linearNonuniformHypergraph_isLinear t)
    obtain ⟨e', ⟨he'E, hx'e', hz'e'⟩, huniq'⟩ :=
      hadj'.existsUnique_edge_of_isLinear (linearNonuniformHypergraph_isLinear t)
    have he'_eq : e' = (swapAC t) '' e :=
      (huniq' ((swapAC t) '' e) ⟨image_swapAC_mem_edgeSet heE, ⟨x, hxe, rfl⟩, ⟨z, hze, rfl⟩⟩).symm
    have hset1 : {f ∈ E(linearNonuniformHypergraph t) | swapAC t x ∈ f ∧ swapAC t z ∈ f} =
        {e'} := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hf ↦ huniq' f hf, fun hf ↦ hf ▸ ⟨he'E, hx'e', hz'e'⟩⟩
    have hset2 : {f ∈ E(linearNonuniformHypergraph t) | x ∈ f ∧ z ∈ f} = {e} := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hf ↦ huniq f hf, fun hf ↦ hf ▸ ⟨heE, hxe, hze⟩⟩
    rw [hset1, hset2, finsum_mem_singleton, finsum_mem_singleton, he'_eq,
      Set.ncard_image_of_injective _ (swapAC t).injective]
  · have hadj' : ¬ HAdj (linearNonuniformHypergraph t) (swapAC t x) (swapAC t z) := by
      rwa [hAdj_swapAC_iff]
    rw [ite_eq_right hadj', ite_eq_right hadj]

private lemma lazyStepWeight_ee_swapAC (t : ℕ) (α : ℝ) (x z : LinearNonuniformVert t) :
    lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) α (swapAC t x) (swapAC t z) =
      lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) α x z := by
  classical
  rw [lazyStepWeight_def, lazyStepWeight_def]; dsimp only
  by_cases hzx : z = x
  · subst hzx; simp
  · rw [ite_eq_right ((swapAC t).injective.ne hzx), ite_eq_right hzx, eeStepProb_swapAC]

private lemma lazyEEMeasure_eq_finiteProbMeasure (t : ℕ) (α : ℝ) (x : LinearNonuniformVert t) :
    lazyEEMeasure (linearNonuniformHypergraph t) α x =
      MeasureTheory.finiteProbMeasure (metricEmb t)
        (fun z ↦ lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) α x z) := by
  rw [lazyEEMeasure_def, lazyWalkMeasure_def, MeasureTheory.finiteProbMeasure_def]
  let e : LinearNonuniformVert t ≃ V(linearNonuniformHypergraph t) :=
    ⟨fun z ↦ ⟨z, vertMem t z⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let _ : Fintype V(linearNonuniformHypergraph t) := Fintype.ofEquiv _ e
  rw [Measure.sum_fintype, ← Equiv.sum_comp e]; rfl

private lemma isWeightVec_lazyStepWeight_ee (t : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (x : LinearNonuniformVert t) :
    MeasureTheory.IsWeightVec
      (fun z ↦ lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) α x z) := by
  have hLF := linearNonuniformHypergraph_isLocallyFinite t
  have hFL := linearNonuniformHypergraph_isFiniteLoopless t
  have hP := isNeighborStepKernel_eeStepProb hLF hFL
  have hniso : ¬ (linearNonuniformHypergraph t).IsIsolated x := by
    rcases x with p | p | ⟨⟩
    · exact (hAdj_b_inl t p).symm.not_isIsolated_left
    · exact (hAdj_b_inr_inl t p).symm.not_isIsolated_left
    · exact (hAdj_b_inl t (0, 0)).not_isIsolated_left
  obtain ⟨hnn, _, _⟩ := hP x (vertMem t x) hniso
  have hnnW : ∀ z, 0 ≤ lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) α x z :=
    fun z ↦ by
      rw [lazyStepWeight_def]; dsimp only; split_ifs
      · exact hα.1
      · exact mul_nonneg (sub_nonneg.mpr hα.2) (hnn z)
  refine ⟨hnnW, ?_⟩
  have hprob := isProbabilityMeasure_lazyWalkMeasure hLF hFL hP hα (vertMem t x) hniso
  have huniv : lazyEEMeasure (linearNonuniformHypergraph t) α x Set.univ = 1 :=
    @measure_univ _ _ _ hprob
  rw [lazyEEMeasure_eq_finiteProbMeasure,
    MeasureTheory.finiteProbMeasure_apply _ _ MeasurableSet.univ] at huniv
  simp only [Set.indicator_univ, Pi.one_apply, mul_one] at huniv
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnnW z)] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

private lemma edist_swapAC (t : ℕ) (u v : LinearNonuniformVert t) :
    (linearNonuniformHypergraph t).edist (swapAC t u) (swapAC t v) =
      (linearNonuniformHypergraph t).edist u v := by
  let L := linearNonuniformHypergraph t
  let iso : twoSection L ≃g twoSection L :=
    { toEquiv := ⟨fun z ↦ ⟨swapAC t z.1, vertMem t _⟩, fun z ↦ ⟨swapAC t z.1, vertMem t _⟩,
        fun ⟨z, _⟩ ↦ Subtype.ext (swapAC_swapAC t z),
        fun ⟨z, _⟩ ↦ Subtype.ext (swapAC_swapAC t z)⟩
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, twoSection_adj]; exact hAdj_swapAC_iff t a.1 b.1 }
  simpa [twoSection_edist, iso] using iso.edist_eq ⟨u, vertMem t u⟩ ⟨v, vertMem t v⟩

private lemma wassersteinDist1_lazyEEMeasure_swapAC (t : ℕ) (α : ℝ)
    (x y : LinearNonuniformVert t) :
    wassersteinDist1 (linearNonuniformHypergraph t)
        (lazyEEMeasure (linearNonuniformHypergraph t) α (swapAC t x))
        (lazyEEMeasure (linearNonuniformHypergraph t) α (swapAC t y)) =
      wassersteinDist1 (linearNonuniformHypergraph t)
        (lazyEEMeasure (linearNonuniformHypergraph t) α x)
        (lazyEEMeasure (linearNonuniformHypergraph t) α y) := by
  let L := linearNonuniformHypergraph t
  let φ : HypergraphMetric L → HypergraphMetric L :=
    fun z ↦ metricEmb t (swapAC t (ofHypergraphMetric L z).1)
  have hm : MeasurableEmbedding φ :=
    { injective := fun a b hab ↦
        (ofHypergraphMetric L).injective
          (Subtype.ext ((swapAC t).injective (metricEmb_injective t hab)))
      measurable := Measurable.of_discrete
      measurableSet_image' := fun _ _ ↦ MeasurableSet.of_discrete }
  have hiso : Isometry φ := fun a b ↦ by
    dsimp only [φ, metricEmb]
    rw [edist_toHypergraphMetric, edist_swapAC,
      ← toHypergraphMetric_ofHypergraphMetric L a,
      ← toHypergraphMetric_ofHypergraphMetric L b,
      ofHypergraphMetric_toHypergraphMetric, ofHypergraphMetric_toHypergraphMetric,
      edist_toHypergraphMetric]
  have hmap : ∀ u : LinearNonuniformVert t,
      (lazyEEMeasure L α u).map φ = lazyEEMeasure L α (swapAC t u) := fun u ↦ by
    rw [lazyEEMeasure_eq_finiteProbMeasure, lazyEEMeasure_eq_finiteProbMeasure,
      MeasureTheory.map_finiteProbMeasure _ _ Measurable.of_discrete,
      MeasureTheory.finiteProbMeasure_def, MeasureTheory.finiteProbMeasure_def]
    have hcomp : ∀ z : LinearNonuniformVert t, φ (metricEmb t z) = metricEmb t (swapAC t z) :=
      fun _ ↦ rfl
    simp_rw [Function.comp_apply, hcomp]
    rw [← Equiv.sum_comp (swapAC t)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hw := lazyStepWeight_ee_swapAC t α (swapAC t u) z
    rw [swapAC_swapAC] at hw
    rw [hw, swapAC_swapAC]
  rw [wassersteinDist1_def, wassersteinDist1_def, wassersteinEDist1_def, wassersteinEDist1_def,
    ← hmap x, ← hmap y, TauCeti.wassersteinEDist_map_eq hm hiso]

private lemma wassersteinDist1_comm (t : ℕ)
    (μ ν : Measure (HypergraphMetric (linearNonuniformHypergraph t))) :
    wassersteinDist1 (linearNonuniformHypergraph t) μ ν =
      wassersteinDist1 (linearNonuniformHypergraph t) ν μ := by
  let L := linearNonuniformHypergraph t
  have _ : Countable (HypergraphMetric L) :=
    Function.Surjective.countable (toHypergraphMetric L).surjective
  rw [wassersteinDist1_def, wassersteinDist1_def, wassersteinEDist1_def, wassersteinEDist1_def,
    TauCeti.wassersteinEDist_comm Measurable.of_discrete]

/-- Discrete coupling representation of a diagonal-saturated optimal coupling on `\mathcal{L}_t`
at idleness `1 / 2`. -/
private lemma exists_optimal_discreteCoupling_half (t : ℕ) {x y : LinearNonuniformVert t}
    (hxy : HAdj (linearNonuniformHypergraph t) x y) :
    ∃ W : LinearNonuniformVert t → LinearNonuniformVert t → ℝ,
      MeasureTheory.IsDiscreteCoupling
        (fun z ↦ lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) (1 / 2) x z)
        (fun z ↦ lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) (1 / 2) y z) W ∧
      (∀ z : LinearNonuniformVert t,
        W z z = min
          (lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) (1 / 2) x z)
          (lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) (1 / 2) y z)) ∧
      wassersteinDist1 (linearNonuniformHypergraph t)
          (lazyEEMeasure (linearNonuniformHypergraph t) (1 / 2) x)
          (lazyEEMeasure (linearNonuniformHypergraph t) (1 / 2) y) =
        ∑ u : LinearNonuniformVert t, ∑ v : LinearNonuniformVert t,
          W u v * ((linearNonuniformHypergraph t).dist u v : ℝ) := by
  let L := linearNonuniformHypergraph t
  have hLF := linearNonuniformHypergraph_isLocallyFinite t
  have hFL := linearNonuniformHypergraph_isFiniteLoopless t
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hwx := isWeightVec_lazyStepWeight_ee t hhalf x
  have hwy := isWeightVec_lazyStepWeight_ee t hhalf y
  obtain ⟨π, hπ_opt, hπ_diag⟩ :=
    exists_optimalCoupling_diag_eq_min_lazyEEMeasure hLF hFL hxy hhalf
  rw [isOptimalCoupling_def] at hπ_opt
  have hπ_coup : TauCeti.IsCoupling π
      (MeasureTheory.finiteProbMeasure (metricEmb t)
        (fun z ↦ lazyStepWeight (eeStepProb L) (1 / 2) x z))
      (MeasureTheory.finiteProbMeasure (metricEmb t)
        (fun z ↦ lazyStepWeight (eeStepProb L) (1 / 2) y z)) := by
    rw [← lazyEEMeasure_eq_finiteProbMeasure, ← lazyEEMeasure_eq_finiteProbMeasure]
    exact hπ_opt.1
  obtain ⟨W, hW, hπ_eq⟩ := MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq
    (metricEmb t) (metricEmb t) hwx hwy hπ_coup
  refine ⟨W, hW, fun z ↦ ?_, ?_⟩
  · have hsing := hπ_diag ⟨z, vertMem t z⟩
    rw [← hπ_eq, MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
      lazyEEMeasure_def, lazyEEMeasure_def, lazyWalkMeasure_singleton,
      lazyWalkMeasure_singleton] at hsing
    rw [Finset.sum_eq_single (z, z)] at hsing
    · change ENNReal.ofReal (W z z) *
          Set.indicator {(metricEmb t z, metricEmb t z)} 1 (metricEmb t z, metricEmb t z) = _
        at hsing
      rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one] at hsing
      have hmin : min (ENNReal.ofReal (lazyStepWeight (eeStepProb L) (1 / 2) x z))
          (ENNReal.ofReal (lazyStepWeight (eeStepProb L) (1 / 2) y z)) =
          ENNReal.ofReal (min (lazyStepWeight (eeStepProb L) (1 / 2) x z)
            (lazyStepWeight (eeStepProb L) (1 / 2) y z)) :=
        (Monotone.map_min fun _ _ h ↦ ENNReal.ofReal_le_ofReal h).symm
      rw [hmin] at hsing
      exact (ENNReal.ofReal_eq_ofReal_iff (hW.nonneg z z)
        (le_min (hwx.nonneg z) (hwy.nonneg z))).mp hsing
    · rintro ⟨a, b⟩ _ hab
      have hne : (metricEmb t a, metricEmb t b) ≠ (metricEmb t z, metricEmb t z) := fun heq ↦
        hab (Prod.ext (metricEmb_injective t (Prod.mk.inj heq).1)
          (metricEmb_injective t (Prod.mk.inj heq).2))
      change ENNReal.ofReal (W a b) *
          Set.indicator {(metricEmb t z, metricEmb t z)} 1 (metricEmb t a, metricEmb t b) = 0
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have hcost := hπ_opt.2.symm
    rw [← hπ_eq, MeasureTheory.lintegral_discreteCouplingMeasure] at hcost
    have hed : ∀ u v : LinearNonuniformVert t,
        edist (metricEmb t u) (metricEmb t v) = ENNReal.ofReal (L.dist u v : ℝ) := fun u v ↦ by
      have hr : L.VertReachable u v :=
        (linearNonuniformHypergraph_isConnected t).2 (vertMem t u) (vertMem t v)
      simp only [metricEmb]
      rw [edist_toHypergraphMetric, L.edist_eq_coe_dist hr, ENat.toENNReal_coe,
        ENNReal.ofReal_natCast]
    have hsum_eq : (∑ u : LinearNonuniformVert t, ∑ v : LinearNonuniformVert t,
        ENNReal.ofReal (W u v) * edist (metricEmb t u) (metricEmb t v)) =
        ENNReal.ofReal (∑ u : LinearNonuniformVert t, ∑ v : LinearNonuniformVert t,
          W u v * (L.dist u v : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (hW.nonneg u v) (Nat.cast_nonneg _))]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun v _ ↦
        mul_nonneg (hW.nonneg u v) (Nat.cast_nonneg _))]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [hed u v, ← ENNReal.ofReal_mul (hW.nonneg u v)]
    rw [hsum_eq] at hcost
    have hnn : 0 ≤ ∑ u : LinearNonuniformVert t, ∑ v : LinearNonuniformVert t,
        W u v * (L.dist u v : ℝ) :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (hW.nonneg u v) (Nat.cast_nonneg _)
    rw [wassersteinDist1_def, hcost, ENNReal.toReal_ofReal hnn]

private lemma lazyStepWeight_half_of_mem_edge {t : ℕ} {x z : LinearNonuniformVert t}
    (hxz : x ≠ z) {e : Set (LinearNonuniformVert t)}
    (he : e ∈ E(linearNonuniformHypergraph t)) (hx : x ∈ e) (hz : z ∈ e) :
    lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) (1 / 2) x z =
      1 / (2 * ((linearNonuniformHypergraph t).degree x : ℝ) * ((e.ncard - 1 : ℕ) : ℝ)) := by
  classical
  let L := linearNonuniformHypergraph t
  have hadj : HAdj L x z := ⟨hxz, e, he, hx, hz⟩
  have hset : {f ∈ E(L) | x ∈ f ∧ z ∈ f} = {e} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hf, hxf, hzf⟩ ↦ Option.some.inj ?_, fun h ↦ h ▸ ⟨he, hx, hz⟩⟩
    exact (uniqueEdge_eq_some_of_mem hf hxz hxf hzf).symm.trans
      (uniqueEdge_eq_some_of_mem he hxz hx hz)
  have hdeg_pos : 0 < L.degree x :=
    hadj.degree_pos_left (linearNonuniformHypergraph_isLocallyFinite t)
  have hcard2 : 2 ≤ e.ncard := (linearNonuniformHypergraph_isFiniteLoopless t).two_le_ncard he
  have hd_ne : (L.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
  have hc_ne : ((e.ncard - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [lazyStepWeight_def, eeStepProb_def]; dsimp only
  rw [ite_eq_right hxz.symm, ite_eq_left hadj, hset, finsum_mem_singleton]
  field_simp [hd_ne, hc_ne]; ring

private lemma eeStepProb_pos_of_hAdj {t : ℕ} {x z : LinearNonuniformVert t}
    (hxz : HAdj (linearNonuniformHypergraph t) x z) :
    0 < lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) (1 / 2) x z := by
  have hdeg : 0 < (linearNonuniformHypergraph t).degree x :=
    hxz.degree_pos_left (linearNonuniformHypergraph_isLocallyFinite t)
  obtain ⟨hne, e, he, hx, hz⟩ := hxz
  rw [lazyStepWeight_half_of_mem_edge hne he hx hz]
  have hcard : 2 ≤ e.ncard := (linearNonuniformHypergraph_isFiniteLoopless t).two_le_ncard he
  have he1 : 0 < e.ncard - 1 := by omega
  positivity

/-- Case 1 of the curvature analysis: for distinct `x, y ∈ A`, `W₁(\mu_x, \mu_y) < 1`. -/
private lemma wassersteinDist1_lazyEEMeasure_inl_inl_lt_one (t : ℕ)
    {p q : Fin (t + 1) × Fin 2} (hpq : p ≠ q) :
    wassersteinDist1 (linearNonuniformHypergraph t)
      (lazyEEMeasure (linearNonuniformHypergraph t) (1 / 2) (Sum.inl p))
      (lazyEEMeasure (linearNonuniformHypergraph t) (1 / 2) (Sum.inl q)) < 1 := by
  classical
  let L := linearNonuniformHypergraph t
  let x : LinearNonuniformVert t := Sum.inl p
  let y : LinearNonuniformVert t := Sum.inl q
  have hxy : HAdj L x y := hAdj_inl_inl hpq
  have hwx := isWeightVec_lazyStepWeight_ee t (α := 1 / 2) ⟨by norm_num, by norm_num⟩ x
  obtain ⟨W, hW, hW_diag, hW_cost⟩ := exists_optimal_discreteCoupling_half t hxy
  have hpC : ∀ u r : Fin (t + 1) × Fin 2,
      lazyStepWeight (eeStepProb L) (1 / 2) (Sum.inl u) (Sum.inr (Sum.inl r)) = 0 := fun u r ↦ by
    rw [lazyStepWeight_def, eeStepProb_def]; dsimp only
    have hne : (Sum.inr (Sum.inl r) : LinearNonuniformVert t) ≠ Sum.inl u := by simp
    rw [ite_eq_right hne, ite_eq_right (not_hAdj_inl_inr_inl t u r), mul_zero]
  have hW_row_C : ∀ (r : Fin (t + 1) × Fin 2) (v : LinearNonuniformVert t),
      W (Sum.inr (Sum.inl r)) v = 0 := fun r v ↦
    le_antisymm ((hW.le_left _ v).trans_eq (hpC p r)) (hW.nonneg _ _)
  have hW_col_C : ∀ (u : LinearNonuniformVert t) (r : Fin (t + 1) × Fin 2),
      W u (Sum.inr (Sum.inl r)) = 0 := fun u r ↦
    le_antisymm ((hW.le_right u _).trans_eq (hpC q r)) (hW.nonneg _ _)
  have hdist_Ab : ∀ u v : LinearNonuniformVert t,
      (∀ r, u ≠ Sum.inr (Sum.inl r)) → (∀ r, v ≠ Sum.inr (Sum.inl r)) →
      (L.dist u v : ℝ) ≤ 1 := fun u v hu hv ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · have hadj : HAdj L u v := by
        rcases u with p₁ | r | ⟨⟩ <;> rcases v with p₂ | s | ⟨⟩
        · exact hAdj_inl_inl fun h ↦ huv (congrArg Sum.inl h)
        · exact absurd rfl (hv s)
        · exact (hAdj_b_inl t p₁).symm
        · exact absurd rfl (hu r)
        · exact absurd rfl (hu r)
        · exact absurd rfl (hu r)
        · exact hAdj_b_inl t p₂
        · exact absurd rfl (hv s)
        · exact absurd rfl huv
      rw [hadj.dist_eq_one]; norm_num
  have hterm_le : ∀ u v : LinearNonuniformVert t,
      W u v * (L.dist u v : ℝ) ≤ if u = x ∧ v = x then 0 else W u v := fun u v ↦ by
    by_cases hxx : u = x ∧ v = x
    · rcases hxx with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right hxx]
      rcases u with p₁ | r | ⟨⟩
      · rcases v with p₂ | s | ⟨⟩
        · exact mul_le_of_le_one_right (hW.nonneg _ _) (hdist_Ab _ _ (by simp) (by simp))
        · rw [hW_col_C _ s, zero_mul]
        · exact mul_le_of_le_one_right (hW.nonneg _ _) (hdist_Ab _ _ (by simp) (by simp))
      · rw [hW_row_C r v, zero_mul]
      · rcases v with p₂ | s | ⟨⟩
        · exact mul_le_of_le_one_right (hW.nonneg _ _) (hdist_Ab _ _ (by simp) (by simp))
        · rw [hW_col_C _ s, zero_mul]
        · simp [hW.nonneg]
  have hsum_if : (∑ u : LinearNonuniformVert t, ∑ v : LinearNonuniformVert t,
      if u = x ∧ v = x then (0 : ℝ) else W u v) + W x x = 1 := by
    have h1 : ∀ u : LinearNonuniformVert t,
        (∑ v : LinearNonuniformVert t, if u = x ∧ v = x then (0 : ℝ) else W u v) +
          (if u = x then W x x else 0) = ∑ v : LinearNonuniformVert t, W u v := fun u ↦ by
      by_cases hux : u = x
      · subst hux
        rw [ite_eq_left rfl, ← Finset.add_sum_erase Finset.univ (fun v ↦ W x v)
          (Finset.mem_univ x), ← Finset.add_sum_erase Finset.univ
          (fun v ↦ if x = x ∧ v = x then (0 : ℝ) else W x v) (Finset.mem_univ x)]
        simp only [and_self, ↓reduceIte, zero_add]
        have hcongr : ∀ v ∈ Finset.univ.erase x,
            (if True ∧ v = x then (0 : ℝ) else W x v) = W x v := fun v hv ↦ by
          simp [Finset.ne_of_mem_erase hv]
        rw [Finset.sum_congr rfl hcongr, add_comm]
      · simp [hux]
    have h2 : (∑ u : LinearNonuniformVert t, if u = x then W x x else 0) = W x x := by simp
    calc (∑ u, ∑ v, if u = x ∧ v = x then (0 : ℝ) else W u v) + W x x
        = (∑ u, ∑ v, if u = x ∧ v = x then (0 : ℝ) else W u v) +
            ∑ u, if u = x then W x x else 0 := by rw [h2]
      _ = ∑ u, ((∑ v, if u = x ∧ v = x then (0 : ℝ) else W u v) +
            if u = x then W x x else 0) := Finset.sum_add_distrib.symm
      _ = ∑ u, ∑ v, W u v := Finset.sum_congr rfl fun u _ ↦ h1 u
      _ = 1 := hW.sum_sum_eq_one hwx
  have hpx_pos : 0 < lazyStepWeight (eeStepProb L) (1 / 2) x x := by
    simp [lazyStepWeight_def]
  have hWxx_pos : 0 < W x x := by
    rw [hW_diag x]; exact lt_min hpx_pos (eeStepProb_pos_of_hAdj hxy.symm)
  have hle_sum : (∑ u, ∑ v, W u v * (L.dist u v : ℝ)) ≤
      ∑ u, ∑ v, if u = x ∧ v = x then (0 : ℝ) else W u v :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm_le u v
  rw [hW_cost]; linarith

private lemma lazyStepWeight_b_eval (t : ℕ) (z : LinearNonuniformVert t) :
    lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) (1 / 2)
      (linearNonuniformB t) z =
      match z with
      | Sum.inl _ => 1 / (8 * (t + 1 : ℝ))
      | Sum.inr (Sum.inl _) => 1 / (8 * (t + 1 : ℝ))
      | Sum.inr (Sum.inr ()) => 1 / 2 := by
  let L := linearNonuniformHypergraph t
  have hA : ∀ q : Fin (t + 1) × Fin 2,
      lazyStepWeight (eeStepProb L) (1 / 2) (linearNonuniformB t) (Sum.inl q) =
        1 / (8 * (t + 1 : ℝ)) := fun q ↦ by
    let e₀ : Set (LinearNonuniformVert t) :=
      {linearNonuniformB t, Sum.inl (q.1, 0), Sum.inl (q.1, 1)}
    have he₀ : e₀ ∈ E(L) :=
      mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨q.1, rfl⟩)))
    have hq_mem : Sum.inl q ∈ e₀ := by rcases q with ⟨i, a⟩; fin_cases a <;> simp [e₀]
    rw [lazyStepWeight_half_of_mem_edge (hAdj_b_inl t q).ne he₀ (by simp [e₀]) hq_mem,
      ncard_mem_FA ⟨q.1, rfl⟩, linearNonuniformHypergraph_degree_b]
    congr 1; push_cast; ring
  rcases z with q | q | ⟨⟩
  · exact hA q
  · simpa using (lazyStepWeight_ee_swapAC t (1 / 2) (linearNonuniformB t) (Sum.inl q)).trans (hA q)
  · change lazyStepWeight (eeStepProb L) (1 / 2) (linearNonuniformB t) (linearNonuniformB t) = _
    rw [lazyStepWeight_def]; simp

private lemma lazyStepWeight_inl_eval (t : ℕ) (p : Fin (t + 1) × Fin 2) :
    (lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) (1 / 2)
        (Sum.inl p) (linearNonuniformB t) = 1 / (4 * (2 * (t : ℝ) + 1))) ∧
    (∀ r : Fin (t + 1) × Fin 2,
      lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) (1 / 2)
        (Sum.inl p) (Sum.inr (Sum.inl r)) = 0) ∧
    (∀ q : Fin (t + 1) × Fin 2,
      1 / (8 * (t + 1 : ℝ)) ≤
        lazyStepWeight (eeStepProb (linearNonuniformHypergraph t)) (1 / 2)
          (Sum.inl p) (Sum.inl q)) := by
  classical
  let L := linearNonuniformHypergraph t
  let e_FA : Set (LinearNonuniformVert t) :=
    {linearNonuniformB t, Sum.inl (p.1, 0), Sum.inl (p.1, 1)}
  have he_FA : e_FA ∈ E(L) :=
    mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨p.1, rfl⟩)))
  have hp_mem : Sum.inl p ∈ e_FA := by rcases p with ⟨i, a⟩; fin_cases a <;> simp [e_FA]
  have hb_eval : lazyStepWeight (eeStepProb L) (1 / 2) (Sum.inl p) (linearNonuniformB t) =
      1 / (4 * (2 * (t : ℝ) + 1)) := by
    rw [lazyStepWeight_half_of_mem_edge (hAdj_b_inl t p).symm.ne he_FA hp_mem (by simp [e_FA]),
      ncard_mem_FA ⟨p.1, rfl⟩, degree_inl]
    congr 1; push_cast; ring
  have hC_eval : ∀ r : Fin (t + 1) × Fin 2,
      lazyStepWeight (eeStepProb L) (1 / 2) (Sum.inl p) (Sum.inr (Sum.inl r)) = 0 := fun r ↦ by
    rw [lazyStepWeight_def, eeStepProb_def]; dsimp only
    have hne : (Sum.inr (Sum.inl r) : LinearNonuniformVert t) ≠ Sum.inl p := by simp
    rw [ite_eq_right hne, ite_eq_right (not_hAdj_inl_inr_inl t p r), mul_zero]
  have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  refine ⟨hb_eval, hC_eval, fun q ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp
    have hx : lazyStepWeight (eeStepProb L) (1 / 2) (Sum.inl q) (Sum.inl q) = 1 / 2 := by
      rw [lazyStepWeight_def]; simp
    rw [hx]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · have hne : (Sum.inl p : LinearNonuniformVert t) ≠ Sum.inl q := fun h ↦ hqp (Sum.inl.inj h).symm
    by_cases h1 : p.1 = q.1
    · have hq_mem : Sum.inl q ∈ e_FA := by
        rcases q with ⟨j, c⟩; dsimp only at h1; subst h1; fin_cases c <;> simp [e_FA]
      have hval : lazyStepWeight (eeStepProb L) (1 / 2) (Sum.inl p) (Sum.inl q) =
          1 / (4 * (2 * (t : ℝ) + 1)) := by
        rw [lazyStepWeight_half_of_mem_edge hne he_FA hp_mem hq_mem,
          ncard_mem_FA ⟨p.1, rfl⟩, degree_inl]
        congr 1; push_cast; ring
      rw [hval]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · let e_EA : Set (LinearNonuniformVert t) := {Sum.inl p, Sum.inl q}
      have he_EA : e_EA ∈ E(L) :=
        mem_linearNonuniformHypergraph_edgeSet_iff.mpr (Or.inl ⟨p, q, h1, rfl⟩)
      have hval : lazyStepWeight (eeStepProb L) (1 / 2) (Sum.inl p) (Sum.inl q) =
          1 / (2 * (2 * (t : ℝ) + 1)) := by
        rw [lazyStepWeight_half_of_mem_edge hne he_EA (by simp [e_EA]) (by simp [e_EA]),
          ncard_mem_EA ⟨p, q, h1, rfl⟩, degree_inl]
        congr 1; push_cast; ring
      rw [hval]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma dist_inr_inl_inl (t : ℕ) (r q : Fin (t + 1) × Fin 2) :
    (linearNonuniformHypergraph t).dist (Sum.inr (Sum.inl r)) (Sum.inl q) = 2 := by
  let L := linearNonuniformHypergraph t
  have hc := linearNonuniformHypergraph_isConnected t
  have hle : L.dist (Sum.inr (Sum.inl r)) (Sum.inl q) ≤ 2 := by
    have htri := hc.dist_triangle (vertMem t (Sum.inr (Sum.inl r)))
      (vertMem t (linearNonuniformB t)) (vertMem t (Sum.inl q))
    rw [(hAdj_b_inr_inl t r).symm.dist_eq_one, (hAdj_b_inl t q).dist_eq_one] at htri
    exact htri
  have hne0 : L.dist (Sum.inr (Sum.inl r)) (Sum.inl q) ≠ 0 := by
    rw [ne_eq, hc.dist_eq_zero_iff (vertMem t _) (vertMem t _)]
    simp
  have hne1 : L.dist (Sum.inr (Sum.inl r)) (Sum.inl q) ≠ 1 := by
    rw [ne_eq, Hypergraph.dist_eq_one_iff]
    exact fun h ↦ not_hAdj_inl_inr_inl t q r (HAdj.symm h)
  change L.dist (Sum.inr (Sum.inl r)) (Sum.inl q) = 2
  omega

/-- Exact `1`-Wasserstein cost at idleness `1 / 2` between the bridge vertex `b` and any vertex
`Sum.inl p ∈ A` in `linearNonuniformHypergraph t`:
`W₁(\mu_b, \mu_x) = 1 - 1 / (4 * (2 * (t + 1) - 1))`. -/
theorem wassersteinDist1_lazyEEMeasure_b_inl (t : ℕ) (p : Fin (t + 1) × Fin 2) :
    wassersteinDist1 (linearNonuniformHypergraph t)
      (lazyEEMeasure (linearNonuniformHypergraph t) (1 / 2) (linearNonuniformB t))
      (lazyEEMeasure (linearNonuniformHypergraph t) (1 / 2) (Sum.inl p)) =
        1 - 1 / (4 * (2 * (t + 1 : ℝ) - 1)) := by
  classical
  let L := linearNonuniformHypergraph t
  let b := linearNonuniformB t
  let x : LinearNonuniformVert t := Sum.inl p
  obtain ⟨W, hW, hW_diag, hW_cost⟩ := exists_optimal_discreteCoupling_half t (hAdj_b_inl t p)
  obtain ⟨hpx_b, hpx_C, hpx_A⟩ := lazyStepWeight_inl_eval t p
  have hpb_b : lazyStepWeight (eeStepProb L) (1 / 2) b b = 1 / 2 := lazyStepWeight_b_eval t b
  have hpb_A : ∀ q : Fin (t + 1) × Fin 2,
      lazyStepWeight (eeStepProb L) (1 / 2) b (Sum.inl q) = 1 / (8 * (t + 1 : ℝ)) :=
    fun q ↦ lazyStepWeight_b_eval t (Sum.inl q)
  have hpb_C : ∀ r : Fin (t + 1) × Fin 2,
      lazyStepWeight (eeStepProb L) (1 / 2) b (Sum.inr (Sum.inl r)) = 1 / (8 * (t + 1 : ℝ)) :=
    fun r ↦ lazyStepWeight_b_eval t (Sum.inr (Sum.inl r))
  have hW_A_off : ∀ (q : Fin (t + 1) × Fin 2) (v : LinearNonuniformVert t),
      v ≠ Sum.inl q → W (Sum.inl q) v = 0 := fun q v hv ↦ by
    have hdiag_q : W (Sum.inl q) (Sum.inl q) =
        lazyStepWeight (eeStepProb L) (1 / 2) b (Sum.inl q) := by
      rw [hW_diag (Sum.inl q), min_eq_left ((hpb_A q).trans_le (hpx_A q))]
    have hrow := hW.sum_snd (Sum.inl q)
    rw [← Finset.add_sum_erase Finset.univ (fun w ↦ W (Sum.inl q) w)
      (Finset.mem_univ (Sum.inl q)), hdiag_q] at hrow
    have herase0 : ∑ w ∈ Finset.univ.erase (Sum.inl q), W (Sum.inl q) w = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ hW.nonneg _ w)).mp herase0 v
      (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  have hcost_A : ∀ q : Fin (t + 1) × Fin 2,
      (∑ v : LinearNonuniformVert t, W (Sum.inl q) v * (L.dist (Sum.inl q) v : ℝ)) = 0 :=
    fun q ↦ Finset.sum_eq_zero fun v _ ↦ by
      by_cases hv : v = Sum.inl q
      · subst hv; simp
      · rw [hW_A_off q v hv, zero_mul]
  have hW_col_C : ∀ (u : LinearNonuniformVert t) (r : Fin (t + 1) × Fin 2),
      W u (Sum.inr (Sum.inl r)) = 0 := fun u r ↦
    le_antisymm ((hW.le_right u _).trans_eq (hpx_C r)) (hW.nonneg _ _)
  have hW_bb : W b b = lazyStepWeight (eeStepProb L) (1 / 2) x b := by
    rw [hW_diag b, min_eq_right]
    rw [hpx_b, hpb_b]
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hW_col_b_off : ∀ u : LinearNonuniformVert t, u ≠ b → W u b = 0 := fun u hu ↦ by
    have hcol := hW.sum_fst b
    rw [← Finset.add_sum_erase Finset.univ (fun w ↦ W w b) (Finset.mem_univ b), hW_bb] at hcol
    have herase0 : ∑ w ∈ Finset.univ.erase b, W w b = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ hW.nonneg w _)).mp herase0 u
      (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
  have hcost_b : (∑ v : LinearNonuniformVert t, W b v * (L.dist b v : ℝ)) =
      lazyStepWeight (eeStepProb L) (1 / 2) b b -
        lazyStepWeight (eeStepProb L) (1 / 2) x b := by
    have hrow := hW.sum_snd b
    rw [sum_linearNonuniformVert] at hrow ⊢
    have hC0 : (∑ r : Fin (t + 1) × Fin 2, W b (Sum.inr (Sum.inl r))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hW_col_C b r
    have hC0' : (∑ r : Fin (t + 1) × Fin 2,
        W b (Sum.inr (Sum.inl r)) * (L.dist b (Sum.inr (Sum.inl r)) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hW_col_C b r, zero_mul]
    have hA1 : (∑ q : Fin (t + 1) × Fin 2, W b (Sum.inl q) * (L.dist b (Sum.inl q) : ℝ)) =
        ∑ q : Fin (t + 1) × Fin 2, W b (Sum.inl q) :=
      Finset.sum_congr rfl fun q _ ↦ by rw [(hAdj_b_inl t q).dist_eq_one, Nat.cast_one, mul_one]
    rw [hA1, hC0', Hypergraph.dist_self, Nat.cast_zero, mul_zero, add_zero, add_zero]
    rw [hC0, add_zero, hW_bb] at hrow
    linarith
  have hcost_C : ∀ r : Fin (t + 1) × Fin 2,
      (∑ v : LinearNonuniformVert t,
        W (Sum.inr (Sum.inl r)) v * (L.dist (Sum.inr (Sum.inl r)) v : ℝ)) =
        2 * lazyStepWeight (eeStepProb L) (1 / 2) b (Sum.inr (Sum.inl r)) := fun r ↦ by
    let u : LinearNonuniformVert t := Sum.inr (Sum.inl r)
    have hub : u ≠ b := by simp [u, b, linearNonuniformB]
    have hrow := hW.sum_snd u
    rw [sum_linearNonuniformVert] at hrow ⊢
    have hC0 : (∑ s : Fin (t + 1) × Fin 2, W u (Sum.inr (Sum.inl s))) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ hW_col_C u s
    have hC0' : (∑ s : Fin (t + 1) × Fin 2,
        W u (Sum.inr (Sum.inl s)) * (L.dist u (Sum.inr (Sum.inl s)) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hW_col_C u s, zero_mul]
    have hA2 : (∑ q : Fin (t + 1) × Fin 2, W u (Sum.inl q) * (L.dist u (Sum.inl q) : ℝ)) =
        2 * ∑ q : Fin (t + 1) × Fin 2, W u (Sum.inl q) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [dist_inr_inl_inl t r q]; push_cast; ring
    rw [hA2, hC0', hW_col_b_off u hub, zero_mul, add_zero, add_zero]
    rw [hC0, hW_col_b_off u hub, add_zero, add_zero] at hrow
    rw [hrow]
  rw [hW_cost, sum_linearNonuniformVert]
  have hsumA : (∑ q : Fin (t + 1) × Fin 2,
      ∑ v : LinearNonuniformVert t, W (Sum.inl q) v * (L.dist (Sum.inl q) v : ℝ)) = 0 :=
    Finset.sum_eq_zero fun q _ ↦ hcost_A q
  have hsumC : (∑ r : Fin (t + 1) × Fin 2,
      ∑ v : LinearNonuniformVert t,
        W (Sum.inr (Sum.inl r)) v * (L.dist (Sum.inr (Sum.inl r)) v : ℝ)) = 1 / 2 := by
    rw [Finset.sum_congr rfl (fun r _ ↦ by rw [hcost_C r, hpb_C r]), Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [show (t : ℝ) + 1 ≠ 0 by positivity]; ring
  rw [hsumA, zero_add, hsumC, hcost_b, hpb_b, hpx_b,
    show (2 * (t + 1 : ℝ) - 1) = 2 * (t : ℝ) + 1 by ring]; ring

/-- `linearNonuniformHypergraph t` has strictly positive Lin--Lu--Yau curvature across every
strictly adjacent vertex pair. -/
theorem hasPosLLYCurvature_linearNonuniformHypergraph (t : ℕ) :
    HasPosLLYCurvature (linearNonuniformHypergraph t) := by
  let L := linearNonuniformHypergraph t
  have hLF := linearNonuniformHypergraph_isLocallyFinite t
  have hFL := linearNonuniformHypergraph_isFiniteLoopless t
  intro x y hxy
  rw [linLuYauCurvature_eq_two_mul_half hLF hFL hxy, ollivierRicci_of_hAdj (1 / 2) hxy]
  suffices hlt : wassersteinDist1 L (lazyEEMeasure L (1 / 2) x) (lazyEEMeasure L (1 / 2) y) < 1 by
    linarith
  have h_b_inl : ∀ p : Fin (t + 1) × Fin 2,
      wassersteinDist1 L (lazyEEMeasure L (1 / 2) (linearNonuniformB t))
        (lazyEEMeasure L (1 / 2) (Sum.inl p)) < 1 := fun p ↦ by
    rw [wassersteinDist1_lazyEEMeasure_b_inl t p]
    have hpos : 0 < 1 / (4 * (2 * (t + 1 : ℝ) - 1)) :=
      div_pos one_pos (by linarith [Nat.cast_nonneg (α := ℝ) t])
    linarith
  rcases x with p | p | ⟨⟩ <;> rcases y with q | q | ⟨⟩
  · exact wassersteinDist1_lazyEEMeasure_inl_inl_lt_one t fun h ↦ hxy.ne (congrArg Sum.inl h)
  · exact absurd hxy (not_hAdj_inl_inr_inl t p q)
  · rw [wassersteinDist1_comm]; exact h_b_inl p
  · exact absurd hxy.symm (not_hAdj_inl_inr_inl t q p)
  · rw [← swapAC_inl t p, ← swapAC_inl t q, wassersteinDist1_lazyEEMeasure_swapAC]
    exact wassersteinDist1_lazyEEMeasure_inl_inl_lt_one t
      fun h ↦ hxy.ne (congrArg (fun z ↦ Sum.inr (Sum.inl z)) h)
  · change wassersteinDist1 L (lazyEEMeasure L (1 / 2) (swapAC t (Sum.inl p)))
        (lazyEEMeasure L (1 / 2) (swapAC t (linearNonuniformB t))) < 1
    rw [wassersteinDist1_lazyEEMeasure_swapAC, wassersteinDist1_comm]
    exact h_b_inl p
  · exact h_b_inl q
  · change wassersteinDist1 L (lazyEEMeasure L (1 / 2) (swapAC t (linearNonuniformB t)))
        (lazyEEMeasure L (1 / 2) (swapAC t (Sum.inl q))) < 1
    rw [wassersteinDist1_lazyEEMeasure_swapAC]
    exact h_b_inl q
  · exact absurd rfl hxy.ne

/-- Existence of finite connected Sperner linear nonuniform hypergraphs with hyperedges of
cardinalities `2` and `3`, strictly positive Lin--Lu--Yau curvature, and arbitrary gap `t ≥ 1`
between minimum incidence degree and edge-connectivity. -/
theorem exists_linear_nonuniform_sharpness {t : ℕ} (ht : 1 ≤ t) :
    ∃ (V : Type) (L : Hypergraph V),
      V(L).Finite ∧ L.IsConnected ∧ L.IsSperner ∧ L.IsLinear ∧
      (∀ r, ¬ L.IsUniform r) ∧
      HasPosLLYCurvature L ∧
      (∀ e ∈ E(L), e.ncard = 2 ∨ e.ncard = 3) ∧
      t ≤ L.minDegree ∧ edgeConnectivity L = L.minDegree - t ∧
      (edgeConnectivity L : ℤ) = (L.minDegree : ℤ) - (t : ℤ) := by
  refine ⟨LinearNonuniformVert t, linearNonuniformHypergraph t,
    linearNonuniformHypergraph_finite_vertexSet t,
    linearNonuniformHypergraph_isConnected t,
    linearNonuniformHypergraph_isSperner t,
    linearNonuniformHypergraph_isLinear t,
    linearNonuniformHypergraph_not_isUniform ht,
    hasPosLLYCurvature_linearNonuniformHypergraph t,
    fun _ he ↦ linearNonuniformHypergraph_ncard_edge t he,
    ?_, edgeConnectivity_linearNonuniformHypergraph_eq_minDegree_sub ht, ?_⟩
  · rw [linearNonuniformHypergraph_minDegree]; omega
  · rw [edgeConnectivity_linearNonuniformHypergraph ht, linearNonuniformHypergraph_minDegree]
    push_cast; ring

end PositiveCurvature

end Papers.arxiv_2608_06029
