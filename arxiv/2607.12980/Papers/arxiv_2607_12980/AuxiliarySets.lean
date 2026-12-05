module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Marcelo
   Sales, "Even smaller universal posets", arXiv:2607.12980, https://arxiv.org/abs/2607.12980v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2607_12980.PosetConstruction
public import Papers.arxiv_2607_12980.PosetDecomp
public import Papers.arxiv_2607_12980.PosetLayering
public import Papers.arxiv_2607_12980.RefinedRegularity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_12980.AsymptoticCounting

/-!
# Auxiliary Graph, High-Degree Set, and Template-Determined Auxiliary Sets

Section 4 of *Even smaller universal posets* (`arXiv:2607.12980`): auxiliary graph
$G_{\mathrm{aux}}(P)$, edge bound $e(G_{\mathrm{aux}}) \le 2n^2/k$,
high-degree set $S_1(P)$ (`\eqref{eq:S1_small}`), template-determined set $S_2(X)$
(`\eqref{eq:property_S2}`), combined auxiliary set $\varphi(P) = S_1 \cup S_2$
(`\eqref{eq:size_S}`), and family bound $|\mathcal{S}| \le 2^{\eta n / 5}$ (`\eqref{eq:size_cS}`).

## Main declarations

* `Papers.arxiv_2607_12980.auxGraph`, `Papers.arxiv_2607_12980.card_edgeFinset_auxGraph_le`
* `Papers.arxiv_2607_12980.auxHighDegSet`, `Papers.arxiv_2607_12980.card_auxHighDegSet_le`
* `Papers.arxiv_2607_12980.templateSetS2`, `Papers.arxiv_2607_12980.card_templateSetS2_le`,
  `Papers.arxiv_2607_12980.degree_grey_le_of_not_subset_templateSetS2`
* `Papers.arxiv_2607_12980.partitionAuxSet`,
  `Papers.arxiv_2607_12980.card_auxiliarySetFinset_le_two_rpow`

## Formalization Notes

None. Formalized under standard Lean axioms.
-/

public section
open Finset
namespace Papers.arxiv_2607_12980

/-! ### Auxiliary Graph $G_{\mathrm{aux}}(P)$ and Non-Neighbor Structure -/

section AuxGraph
private lemma card_filter_offDiag_le {t : ℕ} (p : Fin t × Fin t → Prop) [DecidablePred p] :
    (#(Finset.univ.offDiag.filter p) : ℝ) ≤ (t : ℝ) ^ 2 := by
  have hc := Finset.card_le_card (Finset.subset_univ (Finset.univ.offDiag.filter p))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hc; exact_mod_cast hc

variable {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n))
  [DecidableRel (posetCompGraph inst).Adj] {ε : ℝ}
  (P : RegularPartition (posetCompGraph inst) ε) (δ : ℝ) (ψ : Fin n ≃ Fin n)

private def auxPreAdj (u v : Fin n) : Prop :=
  u ≠ v ∧ ((∃ j : Fin k, u ∈ layerBlock hk inst j ∧ v ∈ layerBlock hk inst j) ∨
    (u ∈ P.V0 ∨ v ∈ P.V0) ∨
    (∃ i j : Fin P.t, u ∈ P.part i ∧ v ∈ P.part j ∧
      pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .red) ∨
    (∃ i j : Fin P.t, u ∈ P.part i ∧ v ∈ P.part j ∧
      pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .white ∧
      (posetCompGraph inst).Adj u v) ∨
    (∃ i j : Fin P.t, u ∈ P.part i ∧ v ∈ P.part j ∧
      pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .black ∧
      ¬ (posetCompGraph inst).Adj u v))

private lemma auxPreAdj_symm {u v : Fin n} (h : auxPreAdj hk inst P δ u v) :
    auxPreAdj hk inst P δ v u := by
  let sym (i j : Fin P.t) := pairColorOf_symm (posetCompGraph inst) ε δ (P.part i) (P.part j)
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with ⟨j, hu, hv⟩ | hV0 | ⟨i, j, hu, hv, hc⟩ |
      ⟨i, j, hu, hv, hc, hadj⟩ | ⟨i, j, hu, hv, hc, hnadj⟩
  · exact Or.inl ⟨j, hv, hu⟩
  · exact Or.inr (Or.inl hV0.symm)
  · exact Or.inr (Or.inr (Or.inl ⟨j, i, hv, hu, sym i j ▸ hc⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, hv, hu, sym i j ▸ hc, hadj.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, i, hv, hu, sym i j ▸ hc, fun ha ↦ hnadj ha.symm⟩)))
/-- Auxiliary graph $G_{\mathrm{aux}}(P)$ on `Fin n` connecting `x ≠ y` when their `ψ`-preimages
share a layer block, meet `P.V0`, lie in a red pair, form a white edge, or form a black
non-edge. -/
def auxGraph : SimpleGraph (Fin n) where
  Adj x y := auxPreAdj hk inst P δ (ψ.symm x) (ψ.symm y)
  symm := ⟨fun _ _ h ↦ auxPreAdj_symm hk inst P δ h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Classical decidability of adjacency in `auxGraph`. -/
noncomputable instance instDecidableRelAuxGraphAdj :
    DecidableRel (auxGraph hk inst P δ ψ).Adj := Classical.decRel _
/-- Characterization of adjacency in `auxGraph` via conditions on `ψ.symm x` and `ψ.symm y`. -/
@[simp, grind =] lemma auxGraph_adj (x y : Fin n) :
    (auxGraph hk inst P δ ψ).Adj x y ↔ x ≠ y ∧
      ((∃ j : Fin k, ψ.symm x ∈ layerBlock hk inst j ∧ ψ.symm y ∈ layerBlock hk inst j) ∨
       (ψ.symm x ∈ P.V0 ∨ ψ.symm y ∈ P.V0) ∨
       (∃ i j : Fin P.t, ψ.symm x ∈ P.part i ∧ ψ.symm y ∈ P.part j ∧
         pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .red) ∨
       (∃ i j : Fin P.t, ψ.symm x ∈ P.part i ∧ ψ.symm y ∈ P.part j ∧
         pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .white ∧
         (posetCompGraph inst).Adj (ψ.symm x) (ψ.symm y)) ∨
       (∃ i j : Fin P.t, ψ.symm x ∈ P.part i ∧ ψ.symm y ∈ P.part j ∧
         pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .black ∧
         ¬ (posetCompGraph inst).Adj (ψ.symm x) (ψ.symm y))) := by
  change auxPreAdj _ _ _ _ _ _ ↔ _; simp [auxPreAdj, ψ.symm.injective.ne_iff]
/-- Every vertex outside `P.V0` lies in some part `P.part i`. -/
theorem exists_mem_part_of_notMem_V0 {u : Fin n} (hu : u ∉ P.V0) :
    ∃ i : Fin P.t, u ∈ P.part i := by
  rcases Finset.mem_union.1 (P.cover ▸ Finset.mem_univ u) with h0 | hbi
  · exact absurd h0 hu
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hbi; exact ⟨i, hi⟩
/-- For `i ≠ j`, `symChi (partitionChi inst P δ) i j` agrees with `pairColorOf`. -/
theorem symChi_partitionChi_of_ne {i j : Fin P.t} (hij : i ≠ j) :
    symChi (partitionChi inst P δ) i j =
      pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [symChi_of_lt _ hlt, partitionChi_apply]
  · exact absurd rfl hij
  · rw [symChi_of_gt _ hgt, partitionChi_apply, pairColorOf_symm]
/-- Distinct non-adjacent vertices in `auxGraph` both have preimages outside `P.V0`. -/
theorem notMem_V0_of_not_adj_auxGraph {x y : Fin n} (hxy : x ≠ y)
    (hnadj : ¬ (auxGraph hk inst P δ ψ).Adj x y) : ψ.symm x ∉ P.V0 ∧ ψ.symm y ∉ P.V0 := by
  rw [auxGraph_adj] at hnadj; exact ⟨fun hx0 ↦ hnadj ⟨hxy, Or.inr (Or.inl (Or.inl hx0))⟩,
    fun hy0 ↦ hnadj ⟨hxy, Or.inr (Or.inl (Or.inr hy0))⟩⟩
/-- Any vertex whose preimage under `ψ` belongs to `P.V0` has degree `n - 1` in `auxGraph`. -/
theorem degree_auxGraph_of_mem_V0 {x : Fin n} (hx0 : ψ.symm x ∈ P.V0) :
    (auxGraph hk inst P δ ψ).degree x = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (auxGraph hk inst P δ ψ).neighborFinset x = Finset.univ.erase x := by
    ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      auxGraph_adj]; exact ⟨fun h ↦ h.1.symm, fun hyx ↦ ⟨hyx.symm, Or.inr (Or.inl (Or.inl hx0))⟩⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]

section NonAdj
variable {x y : Fin n} {i j : Fin P.t}
/-- Non-adjacent distinct vertices in `auxGraph` under a block refinement have `ω i ≠ ω j`. -/
theorem omega_ne_of_not_adj_auxGraph {ω : Fin P.t → Fin k}
    (hsub : ∀ r : Fin P.t, P.part r ⊆ layerBlock hk inst (ω r)) (hxy : x ≠ y)
    (hnadj : ¬ (auxGraph hk inst P δ ψ).Adj x y) (hx : ψ.symm x ∈ P.part i)
    (hy : ψ.symm y ∈ P.part j) : ω i ≠ ω j := fun heq ↦
  hnadj ((auxGraph_adj hk inst P δ ψ x y).2 ⟨hxy, Or.inl ⟨ω i, hsub i hx, heq ▸ hsub j hy⟩⟩)
/-- Non-adjacent distinct vertices in `auxGraph` under a block refinement lie in `i ≠ j`. -/
theorem part_ne_of_not_adj_auxGraph {ω : Fin P.t → Fin k}
    (hsub : ∀ r : Fin P.t, P.part r ⊆ layerBlock hk inst (ω r)) (hxy : x ≠ y)
    (hnadj : ¬ (auxGraph hk inst P δ ψ).Adj x y) (hx : ψ.symm x ∈ P.part i)
    (hy : ψ.symm y ∈ P.part j) : i ≠ j :=
  fun hij ↦ omega_ne_of_not_adj_auxGraph hk inst P δ ψ hsub hxy hnadj hx hy (congrArg ω hij)
/-- Non-adjacent distinct vertices in `auxGraph` cannot have preimages in a red pair. -/
theorem pairColorOf_ne_red_of_not_adj_auxGraph (hxy : x ≠ y)
    (hnadj : ¬ (auxGraph hk inst P δ ψ).Adj x y) (hx : ψ.symm x ∈ P.part i)
    (hy : ψ.symm y ∈ P.part j) :
    pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) ≠ .red := fun hred ↦
  hnadj ((auxGraph_adj hk inst P δ ψ x y).2 ⟨hxy, Or.inr (Or.inr (Or.inl ⟨i, j, hx, hy, hred⟩))⟩)
/-- Non-adjacent distinct vertices in `auxGraph` in a white pair are non-adjacent in $G_P$. -/
theorem not_adj_posetCompGraph_of_not_adj_auxGraph_white (hxy : x ≠ y)
    (hnadj : ¬ (auxGraph hk inst P δ ψ).Adj x y) (hx : ψ.symm x ∈ P.part i)
    (hy : ψ.symm y ∈ P.part j)
    (hwhite : pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .white) :
    ¬ (posetCompGraph inst).Adj (ψ.symm x) (ψ.symm y) := fun hadj ↦ hnadj
  ((auxGraph_adj hk inst P δ ψ x y).2
    ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hx, hy, hwhite, hadj⟩)))⟩)
/-- Non-adjacent distinct vertices in `auxGraph` in a white pair have incomparable preimages. -/
theorem incomparable_of_not_adj_auxGraph_white (hxy : x ≠ y)
    (hnadj : ¬ (auxGraph hk inst P δ ψ).Adj x y) (hx : ψ.symm x ∈ P.part i)
    (hy : ψ.symm y ∈ P.part j)
    (hwhite : pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .white) :
    ¬ inst.le (ψ.symm x) (ψ.symm y) ∧ ¬ inst.le (ψ.symm y) (ψ.symm x) := by
  have hn := (posetCompGraph_adj inst _ _).not.1
    (not_adj_posetCompGraph_of_not_adj_auxGraph_white hk inst P δ ψ hxy hnadj hx hy hwhite)
  exact ⟨fun hle ↦ hn ⟨ψ.symm.injective.ne hxy, Or.inl hle⟩,
    fun hle ↦ hn ⟨ψ.symm.injective.ne hxy, Or.inr hle⟩⟩
/-- Non-adjacent distinct vertices in `auxGraph` in a black pair are adjacent in $G_P$. -/
theorem adj_posetCompGraph_of_not_adj_auxGraph_black (hxy : x ≠ y)
    (hnadj : ¬ (auxGraph hk inst P δ ψ).Adj x y) (hx : ψ.symm x ∈ P.part i)
    (hy : ψ.symm y ∈ P.part j)
    (hblack : pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .black) :
    (posetCompGraph inst).Adj (ψ.symm x) (ψ.symm y) := by
  by_contra hn
  exact hnadj ((auxGraph_adj hk inst P δ ψ x y).2
    ⟨hxy, Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hx, hy, hblack, hn⟩)))⟩)
/-- Non-adjacent distinct vertices in `auxGraph` in a black pair with `ω i < ω j` satisfy `<`. -/
theorem posetLt_of_not_adj_auxGraph_black_lt {ω : Fin P.t → Fin k}
    (hsub : ∀ r : Fin P.t, P.part r ⊆ layerBlock hk inst (ω r)) (hxy : x ≠ y)
    (hnadj : ¬ (auxGraph hk inst P δ ψ).Adj x y) (hx : ψ.symm x ∈ P.part i)
    (hy : ψ.symm y ∈ P.part j)
    (hblack : pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .black)
    (hω : ω i < ω j) : inst.lt (ψ.symm x) (ψ.symm y) :=
  layerBlock_lt_of_comparable hk inst hω (hsub i hx) (hsub j hy) ((posetCompGraph_adj inst _ _).1
    (adj_posetCompGraph_of_not_adj_auxGraph_black hk inst P δ ψ hxy hnadj hx hy hblack)).2
/-- Non-adjacent distinct vertices in `auxGraph` in a black pair with `ω j < ω i` satisfy `>`. -/
theorem posetLt_of_not_adj_auxGraph_black_gt {ω : Fin P.t → Fin k}
    (hsub : ∀ r : Fin P.t, P.part r ⊆ layerBlock hk inst (ω r)) (hxy : x ≠ y)
    (hnadj : ¬ (auxGraph hk inst P δ ψ).Adj x y) (hx : ψ.symm x ∈ P.part i)
    (hy : ψ.symm y ∈ P.part j)
    (hblack : pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) = .black)
    (hω : ω j < ω i) : inst.lt (ψ.symm y) (ψ.symm x) :=
  layerBlock_lt_of_comparable hk inst hω (hsub j hy) (hsub i hx) (((posetCompGraph_adj inst _ _).1
    (adj_posetCompGraph_of_not_adj_auxGraph_black hk inst P δ ψ hxy hnadj hx hy hblack)).2.symm)
end NonAdj

/-! ### Edge Sparsity Bound for $G_{\mathrm{aux}}(P)$ -/

private lemma card_interedges_le_of_density_lt {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A B : Finset (Fin n)} {m : ℕ} (hA : #A = m) (hB : #B = m)
    {δ : ℝ} (hd : (G.edgeDensity A B : ℝ) < δ) :
    (#((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2) : ℝ) ≤ δ * (m : ℝ) ^ 2 := by
  rw [← G.interedges_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.card_eq_zero.1 hA, SimpleGraph.interedges_empty_left]; simp
  · have hdens : (G.edgeDensity A B : ℝ) = (#(G.interedges A B) : ℝ) / (m : ℝ) ^ 2 := by
      rw [G.edgeDensity_def, hA, hB]; push_cast; ring
    exact ((div_lt_iff₀ (by positivity)).1 (hdens ▸ hd)).le

private lemma card_nonedges_le_of_one_sub_lt_density
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {A B : Finset (Fin n)} {m : ℕ}
    (hA : #A = m) (hB : #B = m) {δ : ℝ} (hd : 1 - δ < (G.edgeDensity A B : ℝ)) :
    (#((A ×ˢ B).filter fun p ↦ ¬ G.Adj p.1 p.2) : ℝ) ≤ δ * (m : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.card_eq_zero.1 hA]; simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have hsum_nat : #((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2) +
        #((A ×ˢ B).filter fun p ↦ ¬ G.Adj p.1 p.2) = m ^ 2 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_product, hA, hB, sq]
    have hsum : (#(G.interedges A B) : ℝ) +
        (#((A ×ˢ B).filter fun p ↦ ¬ G.Adj p.1 p.2) : ℝ) = (m : ℝ) ^ 2 := by
      rw [G.interedges_def]; exact_mod_cast hsum_nat
    have hdens : (G.edgeDensity A B : ℝ) = (#(G.interedges A B) : ℝ) / (m : ℝ) ^ 2 := by
      rw [G.edgeDensity_def, hA, hB]; push_cast; ring
    rw [hdens, lt_div_iff₀ hm_pos] at hd; linarith

private lemma two_mul_card_edgeFinset_eq_preAdj
    [DecidablePred fun p : Fin n × Fin n ↦ auxPreAdj hk inst P δ p.1 p.2] :
    2 * #(auxGraph hk inst P δ ψ).edgeFinset =
      #(Finset.univ.filter fun p : Fin n × Fin n ↦ auxPreAdj hk inst P δ p.1 p.2) := by
  let G := auxGraph hk inst P δ ψ
  calc 2 * #G.edgeFinset = ∑ x : Fin n, G.degree x := G.sum_degrees_eq_twice_card_edges.symm
    _ = ∑ x ∈ (Finset.univ : Finset (Fin n)), ∑ y ∈ (Finset.univ : Finset (Fin n)),
          if G.Adj x y then 1 else 0 := Finset.sum_congr rfl fun x _ ↦ by
        rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          if G.Adj p.1 p.2 then 1 else 0 := (Finset.sum_product Finset.univ Finset.univ
          (fun p : Fin n × Fin n ↦ if G.Adj p.1 p.2 then 1 else 0)).symm
    _ = ∑ q : Fin n × Fin n, if auxPreAdj hk inst P δ q.1 q.2 then 1 else 0 := by
        rw [Finset.univ_product_univ]
        convert (Equiv.prodCongr ψ.symm ψ.symm).sum_comp
          (fun q : Fin n × Fin n ↦ if auxPreAdj hk inst P δ q.1 q.2 then 1 else 0) using 2
        exact if_congr Iff.rfl rfl rfl
    _ = #(Finset.univ.filter fun p : Fin n × Fin n ↦ auxPreAdj hk inst P δ p.1 p.2) := by
        rw [Finset.card_filter]

private lemma card_biUnion_offDiag_sparse_le {m : ℕ}
    (htm_sq : (P.t : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2) (hδ : 0 ≤ δ)
    (p : Fin P.t × Fin P.t → Prop) [DecidablePred p]
    (f : Fin P.t × Fin P.t → Finset (Fin n × Fin n))
    (hf : ∀ q ∈ Finset.univ.offDiag.filter p, (#(f q) : ℝ) ≤ δ * (m : ℝ) ^ 2) :
    (#((Finset.univ.offDiag.filter p).biUnion f) : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
  let S := Finset.univ.offDiag.filter p
  have h1 : (#(S.biUnion f) : ℝ) ≤ (#S : ℝ) * (δ * (m : ℝ) ^ 2) :=
    (Nat.cast_le.2 Finset.card_biUnion_le).trans
      (by push_cast; simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hf)
  calc (#(S.biUnion f) : ℝ) ≤ (P.t : ℝ) ^ 2 * (δ * (m : ℝ) ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_right (card_filter_offDiag_le p) (by positivity))
    _ ≤ δ * (n : ℝ) ^ 2 := by linarith [mul_le_mul_of_nonneg_left htm_sq hδ]

/-- General upper bound on the number of edges in `auxGraph`: when `P` refines
`layerBlock hk inst` via `ω`, the edge count is at most `(1 / k + 2 * ε + 2 * δ) * n ^ 2`. -/
theorem card_edgeFinset_auxGraph_le_general {ω : Fin P.t → Fin k}
    (hkn : k ≤ n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hsub : ∀ i : Fin P.t, P.part i ⊆ layerBlock hk inst (ω i)) :
    (#(auxGraph hk inst P δ ψ).edgeFinset : ℝ) ≤
      (1 / (k : ℝ) + 2 * ε + 2 * δ) * (n : ℝ) ^ 2 := by
  classical
  let G₀ := posetCompGraph inst
  let m : ℕ := (n - #P.V0) / P.t
  have hm_eq : ∀ i : Fin P.t, #(P.part i) = m := fun i ↦ by simpa [m] using card_part_eq_div P i
  have htm_sq : (P.t : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have htm_r : (P.t : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.mul_div_le (n - #P.V0) P.t).trans (Nat.sub_le n #P.V0)
    nlinarith [show 0 ≤ (P.t : ℝ) * (m : ℝ) by positivity]
  let S_all := Finset.univ.filter fun p : Fin n × Fin n ↦ auxPreAdj hk inst P δ p.1 p.2
  let A₁ := Finset.univ.biUnion fun j : Fin k ↦ layerBlock hk inst j ×ˢ layerBlock hk inst j
  let A₂ := (P.V0 ×ˢ (Finset.univ : Finset (Fin n))) ∪ ((Finset.univ : Finset (Fin n)) ×ˢ P.V0)
  let Irreg := Finset.univ.offDiag.filter fun q : Fin P.t × Fin P.t ↦
    ¬ G₀.IsUniform ε (P.part q.1) (P.part q.2)
  let A₃ := Irreg.biUnion fun q ↦ P.part q.1 ×ˢ P.part q.2
  let A₄ := (Finset.univ.offDiag.filter fun q : Fin P.t × Fin P.t ↦
    (G₀.edgeDensity (P.part q.1) (P.part q.2) : ℝ) < δ).biUnion
      fun q ↦ (P.part q.1 ×ˢ P.part q.2).filter fun p ↦ G₀.Adj p.1 p.2
  let A₅ := (Finset.univ.offDiag.filter fun q : Fin P.t × Fin P.t ↦
    1 - δ < (G₀.edgeDensity (P.part q.1) (P.part q.2) : ℝ)).biUnion
      fun q ↦ (P.part q.1 ×ˢ P.part q.2).filter fun p ↦ ¬ G₀.Adj p.1 p.2
  have hcov : S_all ⊆ A₁ ∪ (A₂ ∪ (A₃ ∪ (A₄ ∪ A₅))) := by
    intro ⟨u, v⟩ hp
    simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h1 : ∃ j : Fin k, u ∈ layerBlock hk inst j ∧ v ∈ layerBlock hk inst j
    · obtain ⟨j, hu, hv⟩ := h1
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_product.2 ⟨hu, hv⟩⟩)
    · apply Finset.mem_union_right
      have hne_ij {i j : Fin P.t} (hu : u ∈ P.part i) (hv : v ∈ P.part j) :
          (i, j) ∈ (Finset.univ : Finset (Fin P.t)).offDiag :=
        Finset.mem_offDiag.2 ⟨Finset.mem_univ i, Finset.mem_univ j,
          fun (heq : i = j) ↦ h1 ⟨ω i, hsub i hu, heq ▸ hsub j hv⟩⟩
      rcases hp.2 with hj | (hu0 | hv0) | ⟨i, j, hu, hv, hc⟩ |
          ⟨i, j, hu, hv, hc, hadj⟩ | ⟨i, j, hu, hv, hc, hnadj⟩
      · exact absurd hj h1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.2 ⟨hu0, Finset.mem_univ v⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.2 ⟨Finset.mem_univ u, hv0⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
          ⟨(i, j), Finset.mem_filter.2 ⟨hne_ij hu hv, (pairColorOf_eq_red ..).1 hc⟩,
            Finset.mem_product.2 ⟨hu, hv⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_filter.2
            ⟨hne_ij hu hv, ((pairColorOf_eq_white ..).1 hc).2⟩,
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, hadj⟩⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_filter.2
            ⟨hne_ij hu hv, ((pairColorOf_eq_black ..).1 hc).2.2⟩,
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, hnadj⟩⟩)))
  have hS_nat : #S_all ≤ #A₁ + #A₂ + #A₃ + #A₄ + #A₅ := by
    have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have := Finset.card_union_le A₂ (A₃ ∪ (A₄ ∪ A₅))
    have := Finset.card_union_le A₃ (A₄ ∪ A₅)
    have := Finset.card_union_le A₄ A₅; omega
  have hA₁ : (#A₁ : ℝ) ≤ 2 * ((1 / (k : ℝ)) * (n : ℝ) ^ 2) := by
    have h1 : #A₁ ≤ ∑ j : Fin k, #(layerBlock hk inst j) ^ 2 :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ by rw [Finset.card_product, sq])
    have h1r : (#A₁ : ℝ) ≤ ∑ j : Fin k, (#(layerBlock hk inst j) : ℝ) ^ 2 := by exact_mod_cast h1
    linarith [half_sum_sq_card_layerBlock_le hk inst hkn,
      show (n : ℝ) ^ 2 / (k : ℝ) = (1 / (k : ℝ)) * (n : ℝ) ^ 2 by ring]
  have hA₂ : (#A₂ : ℝ) ≤ 2 * (ε * (n : ℝ) ^ 2) := by
    have hu := Finset.card_union_le
      (P.V0 ×ˢ (Finset.univ : Finset (Fin n))) ((Finset.univ : Finset (Fin n)) ×ˢ P.V0)
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hu
    have h2 : #A₂ ≤ 2 * (#P.V0 * n) := by linarith [Nat.mul_comm n #P.V0]
    have h2r : (#A₂ : ℝ) ≤ 2 * ((#P.V0 : ℝ) * (n : ℝ)) := by exact_mod_cast h2
    nlinarith [show (#P.V0 : ℝ) ≤ ε * (n : ℝ) by simpa using P.card_V0_le]
  have hA₃ : (#A₃ : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    have h3 : #A₃ ≤ #Irreg * m ^ 2 := Finset.card_biUnion_le_card_mul Irreg _ (m ^ 2) fun q _ ↦ by
      rw [Finset.card_product, hm_eq, hm_eq, sq]
    have h3r : (#A₃ : ℝ) ≤ (#Irreg : ℝ) * (m : ℝ) ^ 2 := by exact_mod_cast h3
    nlinarith [mul_le_mul_of_nonneg_right P.irregular_pairs_le (sq_nonneg (m : ℝ)),
      mul_le_mul_of_nonneg_left htm_sq hε]
  have hA₄ : (#A₄ : ℝ) ≤ δ * (n : ℝ) ^ 2 :=
    card_biUnion_offDiag_sparse_le inst P δ htm_sq hδ _ _ fun q hq ↦
      card_interedges_le_of_density_lt (hm_eq q.1) (hm_eq q.2) (Finset.mem_filter.1 hq).2
  have hA₅ : (#A₅ : ℝ) ≤ δ * (n : ℝ) ^ 2 :=
    card_biUnion_offDiag_sparse_le inst P δ htm_sq hδ _ _ fun q hq ↦
      card_nonedges_le_of_one_sub_lt_density (hm_eq q.1) (hm_eq q.2) (Finset.mem_filter.1 hq).2
  have htwo : 2 * (#(auxGraph hk inst P δ ψ).edgeFinset : ℝ) = (#S_all : ℝ) := by
    exact_mod_cast two_mul_card_edgeFinset_eq_preAdj hk inst P δ ψ
  have hS_r : (#S_all : ℝ) ≤ (#A₁ : ℝ) + (#A₂ : ℝ) + (#A₃ : ℝ) + (#A₄ : ℝ) + (#A₅ : ℝ) := by
    exact_mod_cast hS_nat
  linarith [mul_nonneg hε (sq_nonneg (n : ℝ)), mul_nonneg hδ (sq_nonneg (n : ℝ)),
    show (1 / (k : ℝ) + 2 * ε + 2 * δ) * (n : ℝ) ^ 2 =
      (1 / (k : ℝ)) * (n : ℝ) ^ 2 + 2 * (ε * (n : ℝ) ^ 2) + 2 * (δ * (n : ℝ) ^ 2) by ring]

/-- Edge-count bound $e(G_{\mathrm{aux}}) \le 2 n^2 / k$ whenever `2 * ε + 2 * δ ≤ 1 / k`. -/
theorem card_edgeFinset_auxGraph_le {ω : Fin P.t → Fin k}
    (hkn : k ≤ n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hparam : 2 * ε + 2 * δ ≤ 1 / (k : ℝ))
    (hsub : ∀ i : Fin P.t, P.part i ⊆ layerBlock hk inst (ω i)) :
    (#(auxGraph hk inst P δ ψ).edgeFinset : ℝ) ≤ 2 * (n : ℝ) ^ 2 / (k : ℝ) :=
  (card_edgeFinset_auxGraph_le_general hk inst P δ ψ hkn hε hδ hsub).trans <|
    (mul_le_mul_of_nonneg_right
      ((add_assoc (1 / (k : ℝ)) _ _).trans_le (add_le_add (le_refl _) hparam))
      (sq_nonneg _)).trans_eq (by ring)
end AuxGraph

/-! ### High-Degree Set $S_1(P)$ -/

section HighDegSet
variable {n k : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n))
  [DecidableRel (posetCompGraph inst).Adj] {ε : ℝ}
  (P : RegularPartition (posetCompGraph inst) ε) (δ : ℝ) (ψ : Fin n ≃ Fin n)
/-- High-degree set $S_1(P) = \{x \in \mathrm{Fin}\,n : \deg_{G_{\mathrm{aux}}}(x) \ge
2 n / \sqrt{k}\}$. -/
noncomputable def auxHighDegSet : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦
    2 * (n : ℝ) / Real.sqrt (k : ℝ) ≤ ((auxGraph hk inst P δ ψ).degree x : ℝ)
/-- Definitional expansion of `auxHighDegSet`. -/
lemma auxHighDegSet_def : auxHighDegSet hk inst P δ ψ = Finset.univ.filter fun x : Fin n ↦
    2 * (n : ℝ) / Real.sqrt (k : ℝ) ≤ ((auxGraph hk inst P δ ψ).degree x : ℝ) := by rfl
/-- Membership characterization for `auxHighDegSet`. -/
@[simp, grind =] lemma mem_auxHighDegSet (x : Fin n) : x ∈ auxHighDegSet hk inst P δ ψ ↔
    2 * (n : ℝ) / Real.sqrt (k : ℝ) ≤ ((auxGraph hk inst P δ ψ).degree x : ℝ) := by
  simp [auxHighDegSet_def]
/-- Any vertex outside `auxHighDegSet` has degree strictly below `2 * n / √k` in `auxGraph`. -/
theorem degree_auxGraph_lt_of_notMem_auxHighDegSet {x : Fin n}
    (hx : x ∉ auxHighDegSet hk inst P δ ψ) :
    ((auxGraph hk inst P δ ψ).degree x : ℝ) < 2 * (n : ℝ) / Real.sqrt (k : ℝ) :=
  lt_of_not_ge ((mem_auxHighDegSet hk inst P δ ψ x).not.1 hx)
/-- When `2 * n / √k ≤ n - 1`, any vertex outside `auxHighDegSet` has preimage outside `P.V0`. -/
theorem notMem_V0_of_notMem_auxHighDegSet {x : Fin n} (hx : x ∉ auxHighDegSet hk inst P δ ψ)
    (hbound : 2 * (n : ℝ) / Real.sqrt (k : ℝ) ≤ (n : ℝ) - 1) : ψ.symm x ∉ P.V0 := by
  intro hx0
  have hlt := degree_auxGraph_lt_of_notMem_auxHighDegSet hk inst P δ ψ hx
  have hn1 : 1 ≤ (n : ℝ) := by linarith [show 0 ≤ 2 * (n : ℝ) / Real.sqrt (k : ℝ) by positivity]
  have hn_pos : 1 ≤ n := by exact_mod_cast hn1
  have hdeg_r : ((auxGraph hk inst P δ ψ).degree x : ℝ) = (n : ℝ) - 1 := by
    rw [degree_auxGraph_of_mem_V0 hk inst P δ ψ hx0, Nat.cast_sub hn_pos, Nat.cast_one]
  linarith
/-- Handshaking bound $|S_1(P)| \le 2 n / \sqrt{k}$ when $e(G_{\mathrm{aux}}) \le 2 n^2 / k$. -/
theorem card_auxHighDegSet_le
    (hedge : (#(auxGraph hk inst P δ ψ).edgeFinset : ℝ) ≤ 2 * (n : ℝ) ^ 2 / (k : ℝ)) :
    (#(auxHighDegSet hk inst P δ ψ) : ℝ) ≤ 2 * (n : ℝ) / Real.sqrt (k : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Finset.eq_empty_of_isEmpty (auxHighDegSet hk inst P δ ψ)]
  · let S₁ := auxHighDegSet hk inst P δ ψ
    let G := auxGraph hk inst P δ ψ
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hk_pos
    have hthr_pos : 0 < 2 * (n : ℝ) / Real.sqrt (k : ℝ) := by positivity
    have hsum_ge :
        (#S₁ : ℝ) * (2 * (n : ℝ) / Real.sqrt (k : ℝ)) ≤ ∑ x ∈ S₁, (G.degree x : ℝ) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun x hx ↦ (mem_auxHighDegSet hk inst P δ ψ x).1 hx
    have hsum_le : ∑ x ∈ S₁, (G.degree x : ℝ) ≤ ∑ x : Fin n, (G.degree x : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have hshake : ∑ x : Fin n, (G.degree x : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hedge2 : 2 * (#G.edgeFinset : ℝ) ≤
        (2 * (n : ℝ) / Real.sqrt (k : ℝ)) * (2 * (n : ℝ) / Real.sqrt (k : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left hedge zero_le_two).trans_eq ?_
      calc 2 * (2 * (n : ℝ) ^ 2 / (k : ℝ))
          = 4 * (n : ℝ) ^ 2 / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
            rw [Real.mul_self_sqrt hk_pos.le]; ring
        _ = (2 * (n : ℝ) / Real.sqrt (k : ℝ)) * (2 * (n : ℝ) / Real.sqrt (k : ℝ)) := by ring
    exact le_of_mul_le_mul_right (by linarith) hthr_pos
/-- Natural-number floor version of `card_auxHighDegSet_le`. -/
theorem card_auxHighDegSet_le_floor
    (hedge : (#(auxGraph hk inst P δ ψ).edgeFinset : ℝ) ≤ 2 * (n : ℝ) ^ 2 / (k : ℝ)) :
    #(auxHighDegSet hk inst P δ ψ) ≤ ⌊2 * (n : ℝ) / Real.sqrt (k : ℝ)⌋₊ :=
  Nat.le_floor (card_auxHighDegSet_le hk inst P δ ψ hedge)
end HighDegSet

/-! ### Template-Determined Set $S_2(X)$ and Grey-Degree Bound -/

section TemplateSetS2
/-- Computable decidability of adjacency in `greyReducedGraphOfChi chi`. -/
instance instDecidableRelGreyReducedGraphOfChiAdj {t : ℕ}
    (chi : {p : Fin t × Fin t // p.1 < p.2} → PairColor) :
    DecidableRel (greyReducedGraphOfChi chi).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ symChi chi i j = .grey))
/-- Canonical maximum-degree vertex $i_\star \in \mathrm{Fin}\,t$ in `greyReducedGraphOfChi`. -/
noncomputable def templateMaxDegVertex {n k M : ℕ} (X : RegularTemplate n k M)
    (ht : 0 < X.t) : Fin X.t :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun i : Fin X.t ↦ (greyReducedGraphOfChi X.chi).degree i) ⟨⟨0, ht⟩, Finset.mem_univ _⟩)
/-- Every vertex in `greyReducedGraphOfChi X.chi` has degree at most `templateMaxDegVertex`. -/
theorem degree_le_templateMaxDegVertex {n k M : ℕ} (X : RegularTemplate n k M)
    (ht : 0 < X.t) (i : Fin X.t) : (greyReducedGraphOfChi X.chi).degree i ≤
      (greyReducedGraphOfChi X.chi).degree (templateMaxDegVertex X ht) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun j : Fin X.t ↦ (greyReducedGraphOfChi X.chi).degree j)
    ⟨⟨0, ht⟩, Finset.mem_univ _⟩)).2 i (Finset.mem_univ i)
/-- Template-determined subset $S_2(X) \subseteq \mathrm{Fin}\,n$. -/
noncomputable def templateSetS2 {n k M : ℕ} (X : RegularTemplate n k M) : Finset (Fin n) :=
  if ht : 0 < X.t then
    if (X.t : ℝ) / 2 ≤ ((greyReducedGraphOfChi X.chi).degree (templateMaxDegVertex X ht) : ℝ) then
      (Finset.univ.filter fun i : Fin X.t ↦
        i ∉ (greyReducedGraphOfChi X.chi).neighborFinset (templateMaxDegVertex X ht)).biUnion
          (templateInterval X)
    else ∅
  else ∅
/-- Definitional expansion of `templateSetS2`. -/
lemma templateSetS2_def {n k M : ℕ} (X : RegularTemplate n k M) : templateSetS2 X =
    if ht : 0 < X.t then
      if (X.t : ℝ) / 2 ≤ ((greyReducedGraphOfChi X.chi).degree (templateMaxDegVertex X ht) : ℝ)
      then (Finset.univ.filter fun i : Fin X.t ↦
        i ∉ (greyReducedGraphOfChi X.chi).neighborFinset (templateMaxDegVertex X ht)).biUnion
          (templateInterval X)
      else ∅
    else ∅ := by rfl
private lemma degree_add_card_nonNeighbors {t : ℕ} (R : SimpleGraph (Fin t))
    [DecidableRel R.Adj] (v : Fin t) :
    R.degree v + #(Finset.univ.filter fun i : Fin t ↦ i ∉ R.neighborFinset v) = t := by
  rw [← R.card_neighborFinset_eq_degree]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin t))) (fun i : Fin t ↦ i ∈ R.neighborFinset v)
  have hW : (Finset.univ.filter fun i : Fin t ↦ i ∈ R.neighborFinset v) = R.neighborFinset v := by
    ext i; simp
  rwa [hW, Finset.card_univ, Fintype.card_fin] at h
/-- Any union of at most `X.t / 2` intervals `templateInterval X i` has size `≤ n / 2`. -/
theorem card_biUnion_templateInterval_le {n k M : ℕ} (X : RegularTemplate n k M)
    (I : Finset (Fin X.t)) (hI : (#I : ℝ) ≤ (X.t : ℝ) / 2) :
    (#(I.biUnion (templateInterval X)) : ℝ) ≤ (n : ℝ) / 2 := by
  rcases Nat.eq_zero_or_pos X.t with ht0 | ht
  · have : IsEmpty (Fin X.t) := ht0 ▸ inferInstance
    rw [Finset.eq_empty_of_isEmpty I, Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · let m : ℕ := (n - X.ell) / X.t
    have hbi_nat : #(I.biUnion (templateInterval X)) ≤ #I * m :=
      Finset.card_biUnion_le_card_mul I (templateInterval X) m fun i _ ↦ by
        rw [templateInterval_def, card_intervalPart X.hell_le]
    have hbi_r : (#(I.biUnion (templateInterval X)) : ℝ) ≤ (#I : ℝ) * (m : ℝ) := by
      exact_mod_cast hbi_nat
    have htm_r : (X.t : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.mul_div_le (n - X.ell) X.t).trans (Nat.sub_le n X.ell)
    have ht_pos : (0 : ℝ) < (X.t : ℝ) := by exact_mod_cast ht
    calc (#(I.biUnion (templateInterval X)) : ℝ) ≤ ((X.t : ℝ) / 2) * (m : ℝ) :=
          hbi_r.trans (mul_le_mul_of_nonneg_right hI (Nat.cast_nonneg m))
      _ ≤ ((X.t : ℝ) / 2) * ((n : ℝ) / (X.t : ℝ)) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀' ht_pos).2 htm_r) (by positivity)
      _ = (n : ℝ) / 2 := by have ht_ne : (X.t : ℝ) ≠ 0 := ht_pos.ne'; field_simp [ht_ne]
/-- Union of grey-neighbor intervals of `i` has size `≤ n / 2` when grey degree is `≤ X.t / 2`. -/
theorem card_biUnion_neighborFinset_templateInterval_le {n k M : ℕ}
    (X : RegularTemplate n k M) (i : Fin X.t)
    (hdeg : ((greyReducedGraphOfChi X.chi).degree i : ℝ) ≤ (X.t : ℝ) / 2) :
    (#(((greyReducedGraphOfChi X.chi).neighborFinset i).biUnion (templateInterval X)) : ℝ) ≤
      (n : ℝ) / 2 :=
  card_biUnion_templateInterval_le X _ (by rwa [SimpleGraph.card_neighborFinset_eq_degree])
/-- The template-determined set `templateSetS2 X` always satisfies `|templateSetS2 X| ≤ n / 2`. -/
theorem card_templateSetS2_le {n k M : ℕ} (X : RegularTemplate n k M) :
    (#(templateSetS2 X) : ℝ) ≤ (n : ℝ) / 2 := by
  rw [templateSetS2_def]; split_ifs with ht hdeg
  · let iStar := templateMaxDegVertex X ht
    let R := greyReducedGraphOfChi X.chi
    let Wc := Finset.univ.filter fun i : Fin X.t ↦ i ∉ R.neighborFinset iStar
    have hsum_r : (R.degree iStar : ℝ) + (#Wc : ℝ) = (X.t : ℝ) := by
      exact_mod_cast degree_add_card_nonNeighbors R iStar
    exact card_biUnion_templateInterval_le X Wc (by linarith)
  all_goals simp only [Finset.card_empty, Nat.cast_zero]; positivity
/-- When `greyReducedGraphOfChi X.chi` is triangle-free, any `i` with `templateInterval X i` not
contained in `templateSetS2 X` has grey degree at most `X.t / 2`. -/
theorem degree_grey_le_of_not_subset_templateSetS2 {n k M : ℕ} (X : RegularTemplate n k M)
    (hcf : (greyReducedGraphOfChi X.chi).CliqueFree 3) (i : Fin X.t)
    (hnsub : ¬ (templateInterval X i ⊆ templateSetS2 X)) :
    ((greyReducedGraphOfChi X.chi).degree i : ℝ) ≤ (X.t : ℝ) / 2 := by
  rw [templateSetS2_def] at hnsub; split_ifs at hnsub with ht hdeg
  · let iStar := templateMaxDegVertex X ht
    let R := greyReducedGraphOfChi X.chi
    let Wc := Finset.univ.filter fun j : Fin X.t ↦ j ∉ R.neighborFinset iStar
    have hi_mem : i ∈ R.neighborFinset iStar := by
      by_contra hni; exact hnsub (Finset.subset_biUnion_of_mem (templateInterval X)
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, hni⟩))
    have hsub_Wc : R.neighborFinset i ⊆ Wc := fun j hj ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ j, fun hj_star ↦ hcf {iStar, i, j} (R.is3Clique_triple_iff.2
        ⟨(R.mem_neighborFinset iStar i).1 hi_mem, (R.mem_neighborFinset iStar j).1 hj_star,
         (R.mem_neighborFinset i j).1 hj⟩)⟩
    have hdeg_r : (R.degree i : ℝ) ≤ (#Wc : ℝ) := by
      rw [← R.card_neighborFinset_eq_degree]; exact_mod_cast Finset.card_le_card hsub_Wc
    have hsum_r : (R.degree iStar : ℝ) + (#Wc : ℝ) = (X.t : ℝ) := by
      exact_mod_cast degree_add_card_nonNeighbors R iStar
    linarith
  · linarith [show ((greyReducedGraphOfChi X.chi).degree i : ℝ) ≤
        ((greyReducedGraphOfChi X.chi).degree (templateMaxDegVertex X ht) : ℝ) from
      Nat.cast_le.2 (degree_le_templateMaxDegVertex X ht i)]
  · exact Fin.elim0 (Nat.eq_zero_of_not_pos ht ▸ i)
/-- Partition-level form of `degree_grey_le_of_not_subset_templateSetS2`. -/
theorem degree_grey_le_of_image_part_not_subset {n k M : ℕ}
    (inst : PartialOrder (Fin n)) [DecidableRel (posetCompGraph inst).Adj]
    {ε : ℝ} (P : RegularPartition (posetCompGraph inst) ε)
    (ht_ge : k ≤ P.t) (ht_le : P.t ≤ M) (ω : Fin P.t → Fin k) (δ : ℝ)
    (hcf : (greyReducedGraphOfChi (partitionChi inst P δ)).CliqueFree 3) (i : Fin P.t)
    (hnsub : ¬ (Finset.image (regularPartitionBijection inst P ω) (P.part i) ⊆
      templateSetS2 (templateOfPartition inst P ht_ge ht_le ω δ))) :
    ((greyReducedGraphOfChi (partitionChi inst P δ)).degree i : ℝ) ≤ (P.t : ℝ) / 2 := by
  rw [regularPartitionBijection_image_part_eq_templateInterval inst P ht_ge ht_le ω δ i] at hnsub
  exact degree_grey_le_of_not_subset_templateSetS2
    (templateOfPartition inst P ht_ge ht_le ω δ) hcf i hnsub
end TemplateSetS2

/-! ### Full Auxiliary Set $\varphi(P) = S_1(P) \cup S_2(P)$ and Family Cardinality Bound -/

section PartitionAuxSet
section SinglePartition
variable {n k M : ℕ} (hk : 1 ≤ k) (inst : PartialOrder (Fin n))
  [DecidableRel (posetCompGraph inst).Adj] {ε : ℝ}
  (P : RegularPartition (posetCompGraph inst) ε)
  (ht_ge : k ≤ P.t) (ht_le : P.t ≤ M) (ω : Fin P.t → Fin k) (δ : ℝ)
/-- Full auxiliary set $\varphi(P) = S_1(P) \cup S_2(X(P)) \subseteq \mathrm{Fin}\,n$. -/
noncomputable def partitionAuxSet : Finset (Fin n) :=
  auxHighDegSet hk inst P δ (regularPartitionBijection inst P ω) ∪
    templateSetS2 (templateOfPartition inst P ht_ge ht_le ω δ)
/-- Definitional expansion of `partitionAuxSet` as `S₁ ∪ S₂`. -/
lemma partitionAuxSet_def : partitionAuxSet hk inst P ht_ge ht_le ω δ =
    auxHighDegSet hk inst P δ (regularPartitionBijection inst P ω) ∪
      templateSetS2 (templateOfPartition inst P ht_ge ht_le ω δ) := by rfl
/-- Membership in `partitionAuxSet` is membership in `auxHighDegSet` or `templateSetS2`. -/
@[simp, grind =] lemma mem_partitionAuxSet (x : Fin n) :
    x ∈ partitionAuxSet hk inst P ht_ge ht_le ω δ ↔
      x ∈ auxHighDegSet hk inst P δ (regularPartitionBijection inst P ω) ∨
        x ∈ templateSetS2 (templateOfPartition inst P ht_ge ht_le ω δ) := by
  simp [partitionAuxSet_def]
/-- Size bound $|\varphi(P)| \le n / 2 + 2 n / \sqrt{k}$ when $e(G_{\mathrm{aux}}) \le 2n^2/k$. -/
theorem card_partitionAuxSet_le
    (hedge : (#(auxGraph hk inst P δ (regularPartitionBijection inst P ω)).edgeFinset : ℝ) ≤
      2 * (n : ℝ) ^ 2 / (k : ℝ)) :
    (#(partitionAuxSet hk inst P ht_ge ht_le ω δ) : ℝ) ≤
      (n : ℝ) / 2 + 2 * (n : ℝ) / Real.sqrt (k : ℝ) := by
  rw [partitionAuxSet_def]
  have hu : (#(auxHighDegSet hk inst P δ (regularPartitionBijection inst P ω) ∪
      templateSetS2 (templateOfPartition inst P ht_ge ht_le ω δ)) : ℝ) ≤
      (#(auxHighDegSet hk inst P δ (regularPartitionBijection inst P ω)) : ℝ) +
        (#(templateSetS2 (templateOfPartition inst P ht_ge ht_le ω δ)) : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  linarith [card_auxHighDegSet_le hk inst P δ (regularPartitionBijection inst P ω) hedge,
    card_templateSetS2_le (templateOfPartition inst P ht_ge ht_le ω δ)]
end SinglePartition
/-- Combinatorial product bound on `auxiliarySetFinset ℱ φ` via choices of `(S₁, X)`. -/
theorem card_auxiliarySetFinset_le_mul {n k M m₁ : ℕ} {ε : ℝ}
    (ℱ : Set (PartialOrder (Fin n))) (φ : PartialOrder (Fin n) → Finset (Fin n))
    (hdecomp : ∀ inst ∈ ℱ, ∃ (S₁ : Finset (Fin n)) (X : RegularTemplate n k M),
      #S₁ ≤ m₁ ∧ X ∈ templateFinset n k M ε ∧ φ inst = S₁ ∪ templateSetS2 X) :
    #(auxiliarySetFinset ℱ φ) ≤
      (∑ i ∈ Finset.range (m₁ + 1), n.choose i) * #(templateFinset n k M ε) := by
  classical
  let smallSets : Finset (Finset (Fin n)) := {S : Finset (Fin n) | #S ≤ m₁}
  have hsub : auxiliarySetFinset ℱ φ ⊆
      (smallSets ×ˢ templateFinset n k M ε).image (fun p ↦ p.1 ∪ templateSetS2 p.2) := by
    intro S hS; obtain ⟨inst, hinst, rfl⟩ := mem_auxiliarySetFinset.1 hS
    obtain ⟨S₁, X, hS₁, hX, hφ⟩ := hdecomp inst hinst
    exact Finset.mem_image.2 ⟨(S₁, X), Finset.mem_product.2 ⟨by simp [smallSets, hS₁], hX⟩,
      hφ.symm⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans_eq <|
    (Finset.card_product _ _).trans (by rw [card_finset_subset_le])
/-- Exponential bound $|\mathcal{S}| \le 2^{\eta n / 5}$ on `auxiliarySetFinset ℱ φ`. -/
theorem card_auxiliarySetFinset_le_two_rpow {n k M m₁ : ℕ} {ε η : ℝ}
    (ℱ : Set (PartialOrder (Fin n))) (φ : PartialOrder (Fin n) → Finset (Fin n))
    (hdecomp : ∀ inst ∈ ℱ, ∃ (S₁ : Finset (Fin n)) (X : RegularTemplate n k M),
      #S₁ ≤ m₁ ∧ X ∈ templateFinset n k M ε ∧ φ inst = S₁ ∪ templateSetS2 X)
    (hS₁_choices :
      (∑ i ∈ Finset.range (m₁ + 1), (n.choose i : ℝ)) ≤ (2 : ℝ) ^ (η * (n : ℝ) / 10))
    (hX_choices : (#(templateFinset n k M ε) : ℝ) ≤ (2 : ℝ) ^ (η * (n : ℝ) / 10)) :
    (#(auxiliarySetFinset ℱ φ) : ℝ) ≤ (2 : ℝ) ^ (η * (n : ℝ) / 5) := by
  have hmul : (#(auxiliarySetFinset ℱ φ) : ℝ) ≤
      (∑ i ∈ Finset.range (m₁ + 1), (n.choose i : ℝ)) * (#(templateFinset n k M ε) : ℝ) := by
    exact_mod_cast card_auxiliarySetFinset_le_mul ℱ φ hdecomp
  refine hmul.trans
    ((mul_le_mul hS₁_choices hX_choices (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add two_pos]; ring_nf
end PartitionAuxSet
end Papers.arxiv_2607_12980
