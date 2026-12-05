module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2609_20961.HardCore

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Induced Subgraphs, Vertex Conditioning, and Component Factorization

Reusable paper-internal bridges for induced subgraphs on vertex finsets, single-vertex conditioning
(`G - v` vs `G - N[v]`) for the partition function, mean, and variance, factorization across
pairwise non-adjacent vertex subsets, and basic bipartite/forest bounds on independent sets and
degree sums.

## Main declarations

- `Papers.arxiv_2609_20961.setToFinset`, `Papers.arxiv_2609_20961.indepFinsetsIn`,
  `Papers.arxiv_2609_20961.deleteVertex`, `Papers.arxiv_2609_20961.deleteClosedNhbd`: induced
  subgraphs obtained by restricting to a vertex subset or deleting a vertex / closed neighborhood.
- `Papers.arxiv_2609_20961.partitionFun_eq_deleteVertex_add`,
  `Papers.arxiv_2609_20961.hardCoreMean_eq_deleteVertex_add`,
  `Papers.arxiv_2609_20961.hardCoreVar_eq_deleteVertex_add`: single-vertex conditioning formulas
  for $Z_G$, $\mu_G$, and $\sigma^2_G$.
- `Papers.arxiv_2609_20961.independencePolynomial_biUnion_eq_prod`,
  `Papers.arxiv_2609_20961.partitionFun_biUnion_eq_prod`,
  `Papers.arxiv_2609_20961.hardCoreMean_biUnion_eq_sum`,
  `Papers.arxiv_2609_20961.hardCoreVar_biUnion_eq_sum`: factorization across pairwise disjoint,
  mutually non-adjacent vertex finsets.
- `Papers.arxiv_2609_20961.bipartite_card_le_two_mul_indepNum`,
  `Papers.arxiv_2609_20961.acyclic_card_edgeFinset_le_card`,
  `Papers.arxiv_2609_20961.acyclic_sum_degree_le_two_mul_card`,
  `Papers.arxiv_2609_20961.indepSetCount_pos_of_le_indepNum`: bipartite and forest structural
  bounds.

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 3, Section 4, Section 5, and
  Section 8.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open Polynomial SimpleGraph

/-! ### 1. Finset Coercion Helper and Induced Subgraphs -/

section InducedFinset

/-- Canonical `Finset V` materializing a subset `S : Set V` on a `Fintype`. -/
noncomputable def setToFinset {V : Type*} [Fintype V] (S : Set V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ S)

@[simp]
lemma mem_setToFinset {V : Type*} [Fintype V] {S : Set V} {v : V} :
    v ∈ setToFinset S ↔ v ∈ S := by
  classical
  change v ∈ Finset.univ.filter (· ∈ S) ↔ v ∈ S
  simp

@[simp]
lemma coe_setToFinset {V : Type*} [Fintype V] (S : Set V) :
    ((setToFinset S : Finset V) : Set V) = S := by
  ext v; simp

lemma card_setToFinset {V : Type*} [Fintype V] (S : Set V) :
    (setToFinset S).card = S.ncard := by
  rw [← Set.ncard_coe_finset, coe_setToFinset]

/-- Finset of independent sets of `G` contained in a vertex finset `U`. -/
noncomputable def indepFinsetsIn {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    Finset (Finset V) := by
  classical exact U.powerset.filter fun J : Finset V ↦ G.IsIndepSet (J : Set V)

@[simp]
lemma mem_indepFinsetsIn {V : Type*} {G : SimpleGraph V} {U J : Finset V} :
    J ∈ indepFinsetsIn G U ↔ G.IsIndepSet (J : Set V) ∧ (J : Set V) ⊆ (U : Set V) := by
  classical
  change J ∈ U.powerset.filter (fun J : Finset V ↦ G.IsIndepSet (J : Set V)) ↔ _
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.coe_subset, and_comm]

private noncomputable def induceIndepEquiv {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    {I : Finset ↥U // I ∈ (G.induce (U : Set V)).indepFinsets} ≃
      {J : Finset V // J ∈ indepFinsetsIn G U} where
  toFun I :=
    ⟨I.1.map ⟨Subtype.val, Subtype.val_injective⟩, by
      rw [mem_indepFinsetsIn]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy hadj
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨x₀, hx₀, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨y₀, hy₀, rfl⟩
        exact ((G.induce (U : Set V)).mem_indepFinsets I.1).mp I.2 hx₀ hy₀
          (fun h ↦ hxy (congrArg Subtype.val h)) hadj
      · intro x hx
        rcases Finset.mem_map.mp hx with ⟨x₀, _, rfl⟩
        exact x₀.2⟩
  invFun J :=
    ⟨by classical exact Finset.univ.filter fun u : ↥U ↦ u.1 ∈ J.1, by
      classical
      have hJ := (mem_indepFinsetsIn.mp J.2).1
      rw [(G.induce (U : Set V)).mem_indepFinsets]
      intro x hx y hy hxy hadj
      have hxJ : x.1 ∈ J.1 := by simpa using hx
      have hyJ : y.1 ∈ J.1 := by simpa using hy
      exact hJ hxJ hyJ (Subtype.val_injective.ne hxy) hadj⟩
  left_inv I := by
    classical
    apply Subtype.ext
    ext u
    simp
  right_inv J := by
    classical
    have hsub : (J.1 : Set V) ⊆ (U : Set V) := (mem_indepFinsetsIn.mp J.2).2
    apply Subtype.ext
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, hvu⟩ ↦ hvu ▸ hu, fun hv ↦ ⟨⟨v, hsub hv⟩, hv, rfl⟩⟩

private lemma card_induceIndepEquiv {V : Type*} (G : SimpleGraph V) (U : Finset V)
    (I : {I : Finset ↥U // I ∈ (G.induce (U : Set V)).indepFinsets}) :
    ((induceIndepEquiv G U I).1).card = I.1.card := by
  change (I.1.map ⟨Subtype.val, Subtype.val_injective⟩).card = I.1.card
  exact Finset.card_map _

/-- Independence polynomial of `G.induce (U : Set V)` as a sum over `indepFinsetsIn G U`. -/
theorem independencePolynomial_induce_finset {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    (G.induce (U : Set V)).independencePolynomial =
      ∑ J ∈ indepFinsetsIn G U, (X : ℤ[X]) ^ J.card := by
  rw [(G.induce (U : Set V)).independencePolynomial_def,
    ← Finset.sum_coe_sort (G.induce (U : Set V)).indepFinsets,
    ← Finset.sum_coe_sort (indepFinsetsIn G U)]
  exact Fintype.sum_equiv (induceIndepEquiv G U) _ _ fun I ↦ by
    rw [card_induceIndepEquiv]

/-- Partition function of `G.induce (U : Set V)` as a sum over `indepFinsetsIn G U`. -/
theorem partitionFun_induce_finset {V : Type*} (G : SimpleGraph V) (U : Finset V) (lam : ℝ) :
    partitionFun (G.induce (U : Set V)) lam =
      ∑ J ∈ indepFinsetsIn G U, lam ^ J.card := by
  rw [partitionFun_eq_aeval_independencePolynomial, independencePolynomial_induce_finset, map_sum]
  exact Finset.sum_congr rfl fun J _ ↦ by simp

/-- First moment numerator of `G.induce (U : Set V)` over `indepFinsetsIn G U`. -/
theorem sum_card_mul_pow_induce_finset {V : Type*} (G : SimpleGraph V) (U : Finset V) (lam : ℝ) :
    (∑ I ∈ (G.induce (U : Set V)).indepFinsets, (I.card : ℝ) * lam ^ I.card) =
      ∑ J ∈ indepFinsetsIn G U, (J.card : ℝ) * lam ^ J.card := by
  rw [← Finset.sum_coe_sort (G.induce (U : Set V)).indepFinsets,
    ← Finset.sum_coe_sort (indepFinsetsIn G U)]
  exact Fintype.sum_equiv (induceIndepEquiv G U) _ _ fun I ↦ by
    rw [card_induceIndepEquiv]

@[simp]
lemma hardCoreMean_zero {W : Type*} [Fintype W] (H : SimpleGraph W) :
    hardCoreMean H 0 = 0 := by
  rw [hardCoreMean_def, partitionFun_zero, div_one]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  rcases Nat.eq_zero_or_pos J.card with h0 | hp
  · simp [h0]
  · simp [zero_pow hp.ne']

@[simp]
lemma hardCoreVar_zero {W : Type*} [Fintype W] (H : SimpleGraph W) :
    hardCoreVar H 0 = 0 := by
  rw [hardCoreVar_eq_second_moment_sub_sq H le_rfl, hardCoreMean_zero, partitionFun_zero, div_one]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  rcases Nat.eq_zero_or_pos J.card with h0 | hp
  · simp [h0]
  · simp [zero_pow hp.ne']

end InducedFinset

/-! ### 2. Single-Vertex Deletion and Root Conditioning Identities -/

section VertexConditioning

variable {V : Type*} [Fintype V]

/-- Induced subgraph $G - v$ obtained by deleting vertex `v`. -/
noncomputable abbrev deleteVertex (G : SimpleGraph V) (v : V) :
    SimpleGraph ↥(setToFinset ({v}ᶜ : Set V)) :=
  G.induce (setToFinset ({v}ᶜ : Set V) : Set V)

/-- Induced subgraph $G - N[v]$ obtained by deleting the closed neighborhood of `v`. -/
noncomputable abbrev deleteClosedNhbd (G : SimpleGraph V) (v : V) :
    SimpleGraph ↥(setToFinset ((G.closedNeighborSet v)ᶜ)) :=
  G.induce (setToFinset ((G.closedNeighborSet v)ᶜ) : Set V)

private lemma indepFinsetsIn_compl_singleton [DecidableEq V] (G : SimpleGraph V) (v : V) :
    indepFinsetsIn G (setToFinset ({v}ᶜ : Set V)) =
      G.indepFinsets.filter fun J : Finset V ↦ v ∉ J := by
  ext J
  simp only [mem_indepFinsetsIn, coe_setToFinset, Finset.mem_filter, G.mem_indepFinsets]
  refine and_congr_right fun _ ↦ ?_
  simp [Set.subset_def]

private noncomputable def occupiedBijection [DecidableEq V] (G : SimpleGraph V) (v : V) :
    {J : Finset V // J ∈ G.indepFinsets.filter fun J : Finset V ↦ v ∈ J} ≃
      {K : Finset V // K ∈ indepFinsetsIn G (setToFinset ((G.closedNeighborSet v)ᶜ))} where
  toFun J :=
    ⟨J.1.erase v, by
      have hJ := Finset.mem_filter.mp J.2
      have hind := (G.mem_indepFinsets J.1).mp hJ.1
      rw [mem_indepFinsetsIn, coe_setToFinset]
      refine ⟨hind.mono (fun x hx ↦ Finset.mem_of_mem_erase hx), ?_⟩
      intro x hx hmem
      have hx' : x ∈ J.1.erase v := hx
      rw [G.closedNeighborSet_def, Set.mem_insert_iff, mem_neighborSet] at hmem
      rcases hmem with rfl | hadj
      · exact Finset.notMem_erase x J.1 hx'
      · exact hind hJ.2 (Finset.mem_of_mem_erase hx') (Finset.ne_of_mem_erase hx').symm hadj⟩
  invFun K :=
    ⟨insert v K.1, by
      have hK := mem_indepFinsetsIn.mp K.2
      have hind := hK.1
      have hsub : (K.1 : Set V) ⊆ (G.closedNeighborSet v)ᶜ := by
        simpa [coe_setToFinset] using hK.2
      rw [Finset.mem_filter, G.mem_indepFinsets]
      refine ⟨?_, Finset.mem_insert_self v K.1⟩
      intro x hx y hy hxy hadj
      rcases Finset.mem_insert.mp hx with rfl | hxK <;>
        rcases Finset.mem_insert.mp hy with rfl | hyK
      · exact hxy rfl
      · exact hsub hyK (by rw [G.closedNeighborSet_def]; exact Or.inr hadj)
      · exact hsub hxK (by rw [G.closedNeighborSet_def]; exact Or.inr hadj.symm)
      · exact hind hxK hyK hxy hadj⟩
  left_inv J := by
    apply Subtype.ext
    exact Finset.insert_erase (Finset.mem_filter.mp J.2).2
  right_inv K := by
    apply Subtype.ext
    have hsub : (K.1 : Set V) ⊆ (G.closedNeighborSet v)ᶜ := by
      simpa [coe_setToFinset] using (mem_indepFinsetsIn.mp K.2).2
    have hv : v ∉ K.1 := fun hvK ↦ hsub hvK (by simp [G.closedNeighborSet_def])
    exact Finset.erase_insert hv

/-- Independence polynomial recursion $Z_G(x) = Z_{G - v}(x) + x Z_{G - N[v]}(x)$. -/
theorem independencePolynomial_eq_deleteVertex_add (G : SimpleGraph V) (v : V) :
    G.independencePolynomial =
      (deleteVertex G v).independencePolynomial +
        X * (deleteClosedNhbd G v).independencePolynomial := by
  classical
  rw [G.independencePolynomial_def, independencePolynomial_induce_finset,
    independencePolynomial_induce_finset, indepFinsetsIn_compl_singleton,
    ← Finset.sum_filter_add_sum_filter_not G.indepFinsets (fun J ↦ v ∉ J)]
  congr 1
  have hnot : (G.indepFinsets.filter fun J ↦ ¬ v ∉ J) =
      G.indepFinsets.filter fun J ↦ v ∈ J := by ext J; simp
  rw [hnot, Finset.mul_sum,
    ← Finset.sum_coe_sort (G.indepFinsets.filter fun J ↦ v ∈ J),
    ← Finset.sum_coe_sort (indepFinsetsIn G (setToFinset ((G.closedNeighborSet v)ᶜ)))]
  refine Fintype.sum_equiv (occupiedBijection G v) _ _ fun J ↦ ?_
  have hv : v ∈ J.1 := (Finset.mem_filter.mp J.2).2
  change X ^ J.1.card = X * X ^ (J.1.erase v).card
  rw [← Finset.card_erase_add_one hv, pow_succ']

/-- Partition function recursion
$Z_G(\lambda) = Z_{G - v}(\lambda) + \lambda Z_{G - N[v]}(\lambda)$. -/
theorem partitionFun_eq_deleteVertex_add (G : SimpleGraph V) (v : V) (lam : ℝ) :
    partitionFun G lam =
      partitionFun (deleteVertex G v) lam + lam * partitionFun (deleteClosedNhbd G v) lam := by
  rw [partitionFun_eq_aeval_independencePolynomial,
    partitionFun_eq_aeval_independencePolynomial,
    partitionFun_eq_aeval_independencePolynomial,
    independencePolynomial_eq_deleteVertex_add G v, map_add, map_mul, aeval_X]

/-- Marginal vertex occupation probability in terms of $Z_{G - N[v]}$ and $Z_G$. -/
theorem hardCoreOccProb_eq_div (G : SimpleGraph V) (v : V) (lam : ℝ) :
    hardCoreOccProb G lam v =
      lam * partitionFun (deleteClosedNhbd G v) lam / partitionFun G lam := by
  classical
  rw [hardCoreOccProb_eq_filter, partitionFun_induce_finset]
  congr 1
  rw [Finset.mul_sum,
    ← Finset.sum_coe_sort (G.indepFinsets.filter fun J ↦ v ∈ J),
    ← Finset.sum_coe_sort (indepFinsetsIn G (setToFinset ((G.closedNeighborSet v)ᶜ)))]
  refine Fintype.sum_equiv (occupiedBijection G v) _ _ fun J ↦ ?_
  have hv : v ∈ J.1 := (Finset.mem_filter.mp J.2).2
  change lam ^ J.1.card = lam * lam ^ (J.1.erase v).card
  rw [← Finset.card_erase_add_one hv, pow_succ']

lemma one_sub_hardCoreOccProb_eq_div (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    1 - hardCoreOccProb G lam v =
      partitionFun (deleteVertex G v) lam / partitionFun G lam := by
  have hZ := (partitionFun_pos G hlam).ne'
  rw [hardCoreOccProb_eq_div, one_sub_div hZ, partitionFun_eq_deleteVertex_add G v lam]
  ring_nf

/-- Conditional mean mixture identity:
$\mu_G = \mu_{G - v} + q_v (1 + \mu_{G - N[v]} - \mu_{G - v})$. -/
theorem hardCoreMean_eq_deleteVertex_add (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreMean G lam =
      hardCoreMean (deleteVertex G v) lam +
        hardCoreOccProb G lam v *
          (1 + hardCoreMean (deleteClosedNhbd G v) lam - hardCoreMean (deleteVertex G v) lam) := by
  classical
  have hZ := (partitionFun_pos G hlam).ne'
  have hZ0 := (partitionFun_pos (deleteVertex G v) hlam).ne'
  have hZ1 := (partitionFun_pos (deleteClosedNhbd G v) hlam).ne'
  have hsplit : (∑ J ∈ G.indepFinsets, (J.card : ℝ) * lam ^ J.card) =
      partitionFun (deleteVertex G v) lam * hardCoreMean (deleteVertex G v) lam +
        lam * partitionFun (deleteClosedNhbd G v) lam *
          (1 + hardCoreMean (deleteClosedNhbd G v) lam) := by
    rw [← Finset.sum_filter_add_sum_filter_not G.indepFinsets (fun J ↦ v ∉ J)]
    have habs : (∑ J ∈ G.indepFinsets with v ∉ J, (J.card : ℝ) * lam ^ J.card) =
        partitionFun (deleteVertex G v) lam * hardCoreMean (deleteVertex G v) lam := by
      rw [hardCoreMean_def, mul_div_cancel₀ _ hZ0, ← indepFinsetsIn_compl_singleton]
      exact (sum_card_mul_pow_induce_finset G (setToFinset ({v}ᶜ : Set V)) lam).symm
    have hnot : (G.indepFinsets.filter fun J ↦ ¬ v ∉ J) =
        G.indepFinsets.filter fun J ↦ v ∈ J := by ext J; simp
    have hocc : (∑ J ∈ G.indepFinsets with v ∈ J, (J.card : ℝ) * lam ^ J.card) =
        lam * partitionFun (deleteClosedNhbd G v) lam *
          (1 + hardCoreMean (deleteClosedNhbd G v) lam) := by
      let S1 := indepFinsetsIn G (setToFinset ((G.closedNeighborSet v)ᶜ))
      have hsum_eq : (∑ J ∈ G.indepFinsets with v ∈ J, (J.card : ℝ) * lam ^ J.card) =
          ∑ K ∈ S1, ((K.card : ℝ) + 1) * (lam * lam ^ K.card) := by
        rw [← Finset.sum_coe_sort (G.indepFinsets.filter fun J ↦ v ∈ J),
          ← Finset.sum_coe_sort S1]
        refine Fintype.sum_equiv (occupiedBijection G v) _ _ fun J ↦ ?_
        have hv : v ∈ J.1 := (Finset.mem_filter.mp J.2).2
        change (J.1.card : ℝ) * lam ^ J.1.card =
          ((J.1.erase v).card + 1 : ℝ) * (lam * lam ^ (J.1.erase v).card)
        rw [← Finset.card_erase_add_one hv, pow_succ', Nat.cast_add, Nat.cast_one]
      have hlin : (∑ K ∈ S1, ((K.card : ℝ) + 1) * (lam * lam ^ K.card)) =
          lam * (∑ K ∈ S1, (K.card : ℝ) * lam ^ K.card) + lam * (∑ K ∈ S1, lam ^ K.card) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun K _ ↦ by ring
      rw [hsum_eq, hlin, ← sum_card_mul_pow_induce_finset, ← partitionFun_induce_finset]
      have hm1 : (∑ I ∈ (deleteClosedNhbd G v).indepFinsets, (I.card : ℝ) * lam ^ I.card) =
          partitionFun (deleteClosedNhbd G v) lam * hardCoreMean (deleteClosedNhbd G v) lam := by
        rw [hardCoreMean_def, mul_div_cancel₀ _ hZ1]
      dsimp [deleteClosedNhbd] at hm1 ⊢
      rw [hm1]
      ring
    rw [habs, hnot, hocc]
  have hZrel := partitionFun_eq_deleteVertex_add G v lam
  rw [hardCoreMean_def, hsplit, hardCoreOccProb_eq_div]
  field_simp [hZ]
  rw [hZrel]
  ring

/-- Conditional variance mixture identity (law of total variance at vertex `v`):
$\sigma^2_G = \sigma^2_{G - v} + q_v (\sigma^2_{G - N[v]} - \sigma^2_{G - v}) +
q_v (1 - q_v) \delta_v^2$. -/
theorem hardCoreVar_eq_deleteVertex_add (G : SimpleGraph V) (v : V) {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreVar G lam =
      hardCoreVar (deleteVertex G v) lam +
        hardCoreOccProb G lam v *
          (hardCoreVar (deleteClosedNhbd G v) lam - hardCoreVar (deleteVertex G v) lam) +
        hardCoreOccProb G lam v * (1 - hardCoreOccProb G lam v) *
          (1 + hardCoreMean (deleteClosedNhbd G v) lam -
            hardCoreMean (deleteVertex G v) lam) ^ 2 := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [hardCoreOccProb_eq_div]
  · have hZ := (partitionFun_pos G hpos.le).ne'
    have hnum_deriv : HasDerivAt (fun x ↦ x * partitionFun (deleteClosedNhbd G v) x)
        (partitionFun (deleteClosedNhbd G v) lam *
          (1 + hardCoreMean (deleteClosedNhbd G v) lam)) lam := by
      have hd := (hasDerivAt_id' lam).mul (hasDerivAt_partitionFun (deleteClosedNhbd G v) hpos)
      have hval : 1 * partitionFun (deleteClosedNhbd G v) lam +
          lam * (partitionFun (deleteClosedNhbd G v) lam *
            hardCoreMean (deleteClosedNhbd G v) lam / lam) =
          partitionFun (deleteClosedNhbd G v) lam *
            (1 + hardCoreMean (deleteClosedNhbd G v) lam) := by
        field_simp [hpos.ne']
      rw [hval] at hd
      exact hd
    have hq_deriv : HasDerivAt (fun x ↦ hardCoreOccProb G x v)
        (hardCoreOccProb G lam v * (1 - hardCoreOccProb G lam v) *
          (1 + hardCoreMean (deleteClosedNhbd G v) lam -
            hardCoreMean (deleteVertex G v) lam) / lam) lam := by
      have hfn : (fun x ↦ hardCoreOccProb G x v) =
          fun x ↦ (x * partitionFun (deleteClosedNhbd G v) x) / partitionFun G x := by
        ext x; exact hardCoreOccProb_eq_div G v x
      rw [hfn]
      have hquot := hnum_deriv.div (hasDerivAt_partitionFun G hpos) hZ
      have hval : ((partitionFun (deleteClosedNhbd G v) lam *
            (1 + hardCoreMean (deleteClosedNhbd G v) lam) * partitionFun G lam -
          lam * partitionFun (deleteClosedNhbd G v) lam *
            (partitionFun G lam * hardCoreMean G lam / lam)) /
          partitionFun G lam ^ 2) =
          hardCoreOccProb G lam v * (1 - hardCoreOccProb G lam v) *
            (1 + hardCoreMean (deleteClosedNhbd G v) lam -
              hardCoreMean (deleteVertex G v) lam) / lam := by
        rw [one_sub_hardCoreOccProb_eq_div G v hpos.le,
          hardCoreMean_eq_deleteVertex_add G v hpos.le, hardCoreOccProb_eq_div]
        field_simp [hZ, hpos.ne']
        rw [partitionFun_eq_deleteVertex_add G v lam]
        ring
      rw [hval] at hquot
      exact hquot
    have hrhs_deriv : HasDerivAt
        (fun x ↦ hardCoreMean (deleteVertex G v) x +
          hardCoreOccProb G x v *
            (1 + hardCoreMean (deleteClosedNhbd G v) x - hardCoreMean (deleteVertex G v) x))
        ((hardCoreVar (deleteVertex G v) lam +
          hardCoreOccProb G lam v *
            (hardCoreVar (deleteClosedNhbd G v) lam - hardCoreVar (deleteVertex G v) lam) +
          hardCoreOccProb G lam v * (1 - hardCoreOccProb G lam v) *
            (1 + hardCoreMean (deleteClosedNhbd G v) lam -
              hardCoreMean (deleteVertex G v) lam) ^ 2) / lam) lam := by
      have hd0 := hasDerivAt_hardCoreMean (deleteVertex G v) hpos
      have hd1 := hasDerivAt_hardCoreMean (deleteClosedNhbd G v) hpos
      have hdiff : HasDerivAt
          (fun x ↦ 1 + hardCoreMean (deleteClosedNhbd G v) x - hardCoreMean (deleteVertex G v) x)
          ((hardCoreVar (deleteClosedNhbd G v) lam -
            hardCoreVar (deleteVertex G v) lam) / lam) lam := by
        have h := ((hasDerivAt_const lam (1 : ℝ)).add hd1).sub hd0
        have hv : 0 + hardCoreVar (deleteClosedNhbd G v) lam / lam -
            hardCoreVar (deleteVertex G v) lam / lam =
            (hardCoreVar (deleteClosedNhbd G v) lam -
              hardCoreVar (deleteVertex G v) lam) / lam := by ring
        rw [hv] at h
        exact h
      have htot := hd0.add (hq_deriv.mul hdiff)
      have hv : hardCoreVar (deleteVertex G v) lam / lam +
          (hardCoreOccProb G lam v * (1 - hardCoreOccProb G lam v) *
              (1 + hardCoreMean (deleteClosedNhbd G v) lam -
                hardCoreMean (deleteVertex G v) lam) / lam *
              (1 + hardCoreMean (deleteClosedNhbd G v) lam -
                hardCoreMean (deleteVertex G v) lam) +
            hardCoreOccProb G lam v *
              ((hardCoreVar (deleteClosedNhbd G v) lam -
                hardCoreVar (deleteVertex G v) lam) / lam)) =
          (hardCoreVar (deleteVertex G v) lam +
            hardCoreOccProb G lam v *
              (hardCoreVar (deleteClosedNhbd G v) lam - hardCoreVar (deleteVertex G v) lam) +
            hardCoreOccProb G lam v * (1 - hardCoreOccProb G lam v) *
              (1 + hardCoreMean (deleteClosedNhbd G v) lam -
                hardCoreMean (deleteVertex G v) lam) ^ 2) / lam := by
        field_simp [hpos.ne']
        ring
      rw [hv] at htot
      exact htot
    have heq_nhds : (hardCoreMean G) =ᶠ[nhds lam]
        fun x ↦ hardCoreMean (deleteVertex G v) x +
          hardCoreOccProb G x v *
            (1 + hardCoreMean (deleteClosedNhbd G v) x - hardCoreMean (deleteVertex G v) x) := by
      filter_upwards [Ici_mem_nhds hpos] with x hx
      exact hardCoreMean_eq_deleteVertex_add G v hx
    have hlhs_deriv := (hasDerivAt_hardCoreMean G hpos).congr_of_eventuallyEq heq_nhds.symm
    have hderiv_eq := hrhs_deriv.unique hlhs_deriv
    exact (div_left_inj₀ hpos.ne').mp hderiv_eq.symm

end VertexConditioning

/-! ### 3. Disjoint Non-Adjacent Subset Factorization -/

section DisjointFactorization

variable {V ι : Type*}

/-- Independence polynomial multiplies across pairwise disjoint, mutually non-adjacent finsets. -/
theorem independencePolynomial_biUnion_eq_prod [DecidableEq V]
    (G : SimpleGraph V) (s : Finset ι) (U : ι → Finset V)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (hnoadj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, ¬ G.Adj u w) :
    (G.induce ((s.biUnion U : Finset V) : Set V)).independencePolynomial =
      ∏ i ∈ s, (G.induce (U i : Set V)).independencePolynomial := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [independencePolynomial_induce_finset, Finset.prod_empty, Finset.biUnion_empty]
    have hset : indepFinsetsIn G ∅ = {∅} := by
      ext J
      simp only [mem_indepFinsetsIn, Finset.coe_empty, Set.subset_empty_iff, Finset.coe_eq_empty,
        Finset.mem_singleton]
      exact ⟨And.right, fun h ↦ ⟨by simp [h, IsIndepSet], h⟩⟩
    rw [hset, Finset.sum_singleton, Finset.card_empty, pow_zero]
  | @insert i₀ s hi₀ ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint U :=
      hdisj.subset (Finset.subset_insert i₀ s)
    have hnoadj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, ¬ G.Adj u w :=
      fun i hi j hj hij ↦ hnoadj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [Finset.prod_insert hi₀, ← ih hdisj_s hnoadj_s, Finset.biUnion_insert]
    let A := U i₀
    let B := s.biUnion U
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (Finset.mem_insert_self i₀ s) (Finset.mem_insert_of_mem hj)
        (fun h ↦ hi₀ (h ▸ hj))
    have hAB_noadj : ∀ u ∈ A, ∀ w ∈ B, ¬ G.Adj u w := by
      intro u hu w hw
      rcases Finset.mem_biUnion.mp hw with ⟨j, hj, hwj⟩
      exact hnoadj i₀ (Finset.mem_insert_self i₀ s) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ hi₀ (h ▸ hj)) u hu w hwj
    rw [independencePolynomial_induce_finset G (A ∪ B),
      independencePolynomial_induce_finset G A,
      independencePolynomial_induce_finset G B, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun J ↦ (J ∩ A, J ∩ B)) (fun p ↦ p.1 ∪ p.2)
      (fun J hJ ↦ ?_) (fun p hp ↦ ?_) (fun J hJ ↦ ?_) (fun p hp ↦ ?_) (fun J hJ ↦ ?_)
    · have hJi : G.IsIndepSet (J : Set V) := (mem_indepFinsetsIn.mp hJ).1
      rw [Finset.mem_product]
      refine ⟨mem_indepFinsetsIn.mpr
        ⟨hJi.mono (fun x hx ↦ (Finset.mem_inter.mp hx).1),
          fun x hx ↦ (Finset.mem_inter.mp hx).2⟩,
        mem_indepFinsetsIn.mpr
        ⟨hJi.mono (fun x hx ↦ (Finset.mem_inter.mp hx).1),
          fun x hx ↦ (Finset.mem_inter.mp hx).2⟩⟩
    · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1 := mem_indepFinsetsIn.mp hp1
      have h2 := mem_indepFinsetsIn.mp hp2
      refine mem_indepFinsetsIn.mpr ⟨?_, ?_⟩
      · intro x hx y hy hxy hadj
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx1 | hx2 <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hy1 | hy2
        · exact h1.1 hx1 hy1 hxy hadj
        · exact hAB_noadj x (h1.2 hx1) y (h2.2 hy2) hadj
        · exact hAB_noadj y (h1.2 hy1) x (h2.2 hx2) hadj.symm
        · exact h2.1 hx2 hy2 hxy hadj
      · intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_coe.mpr (Finset.mem_union_left B (h1.2 hx1))
        · exact Finset.mem_coe.mpr (Finset.mem_union_right A (h2.2 hx2))
    · have hsub : J ⊆ A ∪ B := Finset.coe_subset.mp (mem_indepFinsetsIn.mp hJ).2
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ (Finset.mem_union.mp (hsub hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
    · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hsub1 : p.1 ⊆ A := Finset.coe_subset.mp (mem_indepFinsetsIn.mp hp1).2
      have hsub2 : p.2 ⊆ B := Finset.coe_subset.mp (mem_indepFinsetsIn.mp hp2).2
      have hdisj1 : Disjoint p.2 A := (hAB_disj.mono_right hsub2).symm
      have hdisj2 : Disjoint p.1 B := hAB_disj.mono_left hsub1
      ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
      · exact ⟨fun ⟨hx, hxA⟩ ↦ hx.resolve_right (Finset.disjoint_left.mp hdisj1 · hxA),
          fun hx ↦ ⟨Or.inl hx, hsub1 hx⟩⟩
      · exact ⟨fun ⟨hx, hxB⟩ ↦ hx.resolve_left (Finset.disjoint_left.mp hdisj2 · hxB),
          fun hx ↦ ⟨Or.inr hx, hsub2 hx⟩⟩
    · have hsub : J ⊆ A ∪ B := Finset.coe_subset.mp (mem_indepFinsetsIn.mp hJ).2
      have hunion : (J ∩ A) ∪ (J ∩ B) = J := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hx ↦ (Finset.mem_union.mp (hsub hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
      have hdisjJ : Disjoint (J ∩ A) (J ∩ B) :=
        hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← pow_add, ← Finset.card_union_of_disjoint hdisjJ, hunion]

/-- Partition function multiplies across pairwise disjoint, mutually non-adjacent finsets. -/
theorem partitionFun_biUnion_eq_prod [DecidableEq V]
    (G : SimpleGraph V) (s : Finset ι) (U : ι → Finset V)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (hnoadj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, ¬ G.Adj u w) (lam : ℝ) :
    partitionFun (G.induce ((s.biUnion U : Finset V) : Set V)) lam =
      ∏ i ∈ s, partitionFun (G.induce (U i : Set V)) lam := by
  simp_rw [partitionFun_eq_aeval_independencePolynomial]
  rw [independencePolynomial_biUnion_eq_prod G s U hdisj hnoadj, map_prod]

/-- Hard-core mean adds across pairwise disjoint, mutually non-adjacent finsets. -/
theorem hardCoreMean_biUnion_eq_sum [DecidableEq V]
    (G : SimpleGraph V) (s : Finset ι) (U : ι → Finset V)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (hnoadj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, ¬ G.Adj u w)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreMean (G.induce ((s.biUnion U : Finset V) : Set V)) lam =
      ∑ i ∈ s, hardCoreMean (G.induce (U i : Set V)) lam := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp
  · have hlog_eq : (fun x ↦ Real.log (partitionFun (G.induce ((s.biUnion U : Finset V) : Set V)) x))
        =ᶠ[nhds lam] fun x ↦ ∑ i ∈ s, Real.log (partitionFun (G.induce (U i : Set V)) x) := by
      filter_upwards [Ioi_mem_nhds hpos] with x hx
      rw [partitionFun_biUnion_eq_prod G s U hdisj hnoadj x,
        Real.log_prod fun i _ ↦ (partitionFun_pos _ hx.le).ne']
    have hd_lhs := (hasDerivAt_log_partitionFun
      (G.induce ((s.biUnion U : Finset V) : Set V)) hpos).congr_of_eventuallyEq hlog_eq.symm
    have hd_rhs : HasDerivAt (fun x ↦ ∑ i ∈ s, Real.log (partitionFun (G.induce (U i : Set V)) x))
        ((∑ i ∈ s, hardCoreMean (G.induce (U i : Set V)) lam) / lam) lam := by
      have h := HasDerivAt.fun_sum fun i (_ : i ∈ s) ↦
        hasDerivAt_log_partitionFun (G.induce (U i : Set V)) hpos
      rw [← Finset.sum_div] at h
      exact h
    exact (div_left_inj₀ hpos.ne').mp (hd_lhs.unique hd_rhs)

/-- Hard-core variance adds across pairwise disjoint, mutually non-adjacent finsets. -/
theorem hardCoreVar_biUnion_eq_sum [DecidableEq V]
    (G : SimpleGraph V) (s : Finset ι) (U : ι → Finset V)
    (hdisj : (s : Set ι).PairwiseDisjoint U)
    (hnoadj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, ¬ G.Adj u w)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    hardCoreVar (G.induce ((s.biUnion U : Finset V) : Set V)) lam =
      ∑ i ∈ s, hardCoreVar (G.induce (U i : Set V)) lam := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp
  · have hmean_eq : hardCoreMean (G.induce ((s.biUnion U : Finset V) : Set V)) =ᶠ[nhds lam]
        fun x ↦ ∑ i ∈ s, hardCoreMean (G.induce (U i : Set V)) x := by
      filter_upwards [Ici_mem_nhds hpos] with x hx
      exact hardCoreMean_biUnion_eq_sum G s U hdisj hnoadj hx
    have hd_lhs := (hasDerivAt_hardCoreMean
      (G.induce ((s.biUnion U : Finset V) : Set V)) hpos).congr_of_eventuallyEq hmean_eq.symm
    have hd_rhs : HasDerivAt (fun x ↦ ∑ i ∈ s, hardCoreMean (G.induce (U i : Set V)) x)
        ((∑ i ∈ s, hardCoreVar (G.induce (U i : Set V)) lam) / lam) lam := by
      have h := HasDerivAt.fun_sum fun i (_ : i ∈ s) ↦
        hasDerivAt_hardCoreMean (G.induce (U i : Set V)) hpos
      rw [← Finset.sum_div] at h
      exact h
    exact (div_left_inj₀ hpos.ne').mp (hd_lhs.unique hd_rhs)

end DisjointFactorization

/-! ### 4. Bipartite and Forest Structural Bounds -/

section ForestBounds

/-- Every finite bipartite graph on $n$ vertices satisfies $n \le 2 \alpha(G)$. -/
theorem bipartite_card_le_two_mul_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : Fintype.card V ≤ 2 * G.indepNum := by
  classical
  obtain ⟨f⟩ := hG
  let L : Finset V := Finset.univ.filter fun v ↦ f v = 0
  let R : Finset V := Finset.univ.filter fun v ↦ f v = 1
  have hL : G.IsIndepSet (L : Set V) := by
    intro u hu v hv _ hadj
    have hu0 : f u = 0 := (Finset.mem_filter.mp hu).2
    have hv0 : f v = 0 := (Finset.mem_filter.mp hv).2
    exact f.valid hadj (hu0.trans hv0.symm)
  have hR : G.IsIndepSet (R : Set V) := by
    intro u hu v hv _ hadj
    have hu1 : f u = 1 := (Finset.mem_filter.mp hu).2
    have hv1 : f v = 1 := (Finset.mem_filter.mp hv).2
    exact f.valid hadj (hu1.trans hv1.symm)
  have hpart : L ∪ R = Finset.univ := by
    ext v
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    match f v with
    | 0 => simp
    | 1 => simp
  have hcard : Fintype.card V ≤ L.card + R.card := by
    rw [← Finset.card_univ, ← hpart]
    exact Finset.card_union_le L R
  have hL_le := hL.card_le_indepNum
  have hR_le := hR.card_le_indepNum
  omega

/-- Every finite forest on $n$ vertices satisfies $n \le 2 \alpha(F)$. -/
lemma acyclic_card_le_two_mul_indepNum {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) : Fintype.card V ≤ 2 * F.indepNum :=
  bipartite_card_le_two_mul_indepNum hF.isBipartite

/-- Every size $0 \le k \le \alpha(G)$ has at least one independent set. -/
theorem indepSetCount_pos_of_le_indepNum {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ G.indepNum) : 0 < G.indepSetCount k := by
  classical
  cases nonempty_fintype V
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hk.trans_eq hS.card_eq.symm)
  rw [G.indepSetCount_eq_card_indepSetFinset]
  exact Finset.card_pos.mpr ⟨T, G.mem_indepSetFinset_iff.mpr
    ⟨hS.isIndepSet.mono (Finset.coe_subset.mpr hTS), hTcard⟩⟩

lemma indepSetCount_eq_zero_of_gt_indepNum {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : G.indepNum < k) : G.indepSetCount k = 0 := by
  classical
  cases nonempty_fintype V
  rw [G.indepSetCount_eq_card_indepSetFinset, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro T hT
  have hTi : G.IsNIndepSet k T := G.mem_indepSetFinset_iff.mp hT
  exact absurd (hTi.card_eq ▸ hTi.isIndepSet.card_le_indepNum) (not_le.mpr hk)

/-- Every forest $F$ can be rooted by choosing one representative in each connected component. -/
theorem exists_isRootedForest {V : Type*} {F : SimpleGraph V} (hF : F.IsAcyclic) :
    ∃ roots : Set V, F.IsRootedForest roots := by
  refine ⟨Set.range (fun c : F.ConnectedComponent ↦ c.out), ?_⟩
  rw [F.isRootedForest_iff]
  refine ⟨hF, fun c ↦ ⟨c.out, ⟨⟨c, rfl⟩, Quot.out_eq c⟩, ?_⟩⟩
  rintro r ⟨⟨c', rfl⟩, hc'⟩
  have heq : c' = c := (Quot.out_eq c').symm.trans hc'
  rw [heq]

/-- Every finite forest $G$ on $n$ vertices has $|E(G)| \le n$. -/
theorem acyclic_card_edgeFinset_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) : G.edgeFinset.card ≤ Fintype.card V := by
  classical
  obtain ⟨roots, hrf⟩ := exists_isRootedForest hG
  calc
    G.edgeFinset.card = Fintype.card G.edgeSet := by
      rw [← Fintype.card_coe G.edgeFinset]
      exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, G.mem_edgeFinset.mp x.2⟩, fun x ↦ ⟨x.1, G.mem_edgeFinset.mpr x.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    _ = Fintype.card {v : V // v ∉ roots} := Fintype.card_congr hrf.edgeEquivNonRoot
    _ ≤ Fintype.card V := Fintype.card_subtype_le _

/-- In any finite forest $G$, the sum of vertex degrees is at most $2 |V(G)|$. -/
theorem acyclic_sum_degree_le_two_mul_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) : ∑ v : V, G.degree v ≤ 2 * Fintype.card V := by
  rw [G.sum_degrees_eq_twice_card_edges]
  exact Nat.mul_le_mul_left 2 (acyclic_card_edgeFinset_le_card hG)

end ForestBounds

end Papers.arxiv_2609_20961
