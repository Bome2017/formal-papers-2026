module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Chaitanya, Cameron Musco, Aristides
   Gionis, "CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs",
   arXiv:2609.09255 (v1), https://arxiv.org/abs/2609.09255v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.PruferCode
public import Papers.arxiv_2609_09255.Defs

/-!
# Weighted Prüfer Code Sampling on Product-Conductance Cliques

Formalizes the weighted Prüfer code correspondence and exact random spanning-tree law for complete
graphs with endpoint-product edge weights from Section 3.2, Appendix A, and Appendix B.1 of
*CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs* (`arXiv:2609.09255v1`):

1. **Product-form edge weights and tree weight factorization**:
   - `productEdgeWeight`, `expandedCliqueWeight_eq_productEdgeWeight`,
     `spanningTreeWeight_productEdgeWeight_of_isTree`, `spanningTreeWeight_productEdgeWeight`, and
     `spanningTreeWeight_expandedCliqueWeight`.
2. **Weighted Prüfer sequence law, Cayley's weighted enumerator, and exact WUST pushforward**:
   - `pruferSeqProb`, `sum_pruferSeqProb_eq_one`, `pruferDecodeEquiv`, `isTree_pruferDecodeEquiv`,
     `pruferEquivOfEquiv`, `pruferDecodedProb`, `pruferDecodedProb_fin_of_isTree`,
     `pruferDecodedProb_of_isTree`, `spanningTreeWeight_eq_const_mul_pruferDecodedProb`,
     `spanningTreeWeight_div_pruferDecodedProb`, `spanningTreePartitionFun_productEdgeWeight`,
     `weighted_prufer_sampling_exact`, `weighted_prufer_sampling_exact_fin`, `auxVertexEquiv`,
     `weighted_prufer_sampling_expandedClique`,
     `weighted_prufer_sampling_expandedClique_auxVertexEquiv`, `appendixExampleTree`,
     `isTree_appendixExampleTree`, and `pruferCode_appendixExampleTree`.

## Main declarations

- `Papers.arxiv_2609_09255.productEdgeWeight`,
  `Papers.arxiv_2609_09255.spanningTreeWeight_productEdgeWeight`: endpoint-product edge weights
  `w_{pq} = β θ_p θ_q` and spanning-tree weight factorization `β^{|P|-1} ∏_p θ_p^{\deg_T(p)}`.
- `Papers.arxiv_2609_09255.pruferSeqProb`, `Papers.arxiv_2609_09255.pruferDecodeEquiv`,
  `Papers.arxiv_2609_09255.pruferEquivOfEquiv`, `Papers.arxiv_2609_09255.pruferDecodedProb`:
  i.i.d. Prüfer code law, transported Prüfer decoding/bijection, and decoded tree law.
- `Papers.arxiv_2609_09255.spanningTreePartitionFun_productEdgeWeight`,
  `Papers.arxiv_2609_09255.weighted_prufer_sampling_exact`,
  `Papers.arxiv_2609_09255.weighted_prufer_sampling_expandedClique`: Cayley's weighted partition
  function and exact WUST pushforward on general product cliques and the expanded Schur clique.
- `Papers.arxiv_2609_09255.appendixExampleTree`,
  `Papers.arxiv_2609_09255.isTree_appendixExampleTree`,
  `Papers.arxiv_2609_09255.pruferCode_appendixExampleTree`: concrete 5-vertex Prüfer encoding and
  decoding witness.

## Source correspondence

`Preprint.tex` (`arXiv:2609.09255v1`):
- `\label{sec:prufer}` (`§3.2, L444–464`) and `\label{app:prop_cost}` (`Appendix B.1, L1272–1292`):
  `spanningTreeWeight_productEdgeWeight`, `spanningTreeWeight_expandedCliqueWeight`,
  `pruferDecodedProb_of_isTree`, `auxVertexEquiv`, `weighted_prufer_sampling_expandedClique`,
  `weighted_prufer_sampling_expandedClique_auxVertexEquiv`.
- `\label{app:prufer-background}` (`Appendix A, L1172–1219`): `pruferDecodeEquiv`,
  `pruferEquivOfEquiv`, `pruferSeqProb`, `sum_pruferSeqProb_eq_one`, `pruferDecodedProb`,
  `appendixExampleTree`, `isTree_appendixExampleTree`, `pruferCode_appendixExampleTree`.
- `\label{lem:prufer}` (`Appendix A, Lemma A.1, L1220–1263`): `productEdgeWeight`,
  `expandedCliqueWeight_eq_productEdgeWeight`, `spanningTreeWeight_productEdgeWeight_of_isTree`,
  `pruferDecodedProb_fin_of_isTree`, `spanningTreeWeight_eq_const_mul_pruferDecodedProb`,
  `spanningTreeWeight_div_pruferDecodedProb`, `spanningTreePartitionFun_productEdgeWeight`,
  `weighted_prufer_sampling_exact`, `weighted_prufer_sampling_exact_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09255

open Matrix SimpleGraph ElectricalNetwork
open scoped BigOperators

/-! ### 1. Product-Form Edge Weights and Tree Weight Factorization -/

section ProductTreeWeight

/-- Endpoint-product edge weight `w_{pq} = β θ_p θ_q` for distinct vertices `p ≠ q` (and `0` on
self-pairs `p = q`) on `Sym2 P`. -/
noncomputable def productEdgeWeight {P : Type*} (β : ℝ) (θ : P → ℝ) : Sym2 P → ℝ :=
  Sym2.lift ⟨fun p q ↦ @ite ℝ (p = q) (Classical.propDecidable _) 0 (β * θ p * θ q),
    fun p q ↦ by
      by_cases h : p = q
      · subst h; rfl
      · have h' : q ≠ p := Ne.symm h
        simp only [h, h', ↓reduceIte]; ring⟩

/-- Evaluation of `productEdgeWeight` on an unordered pair `s(p, q)`. -/
theorem productEdgeWeight_mk {P : Type*} [DecidableEq P] (β : ℝ) (θ : P → ℝ) (p q : P) :
    productEdgeWeight β θ s(p, q) = if p = q then 0 else β * θ p * θ q := by
  rw [productEdgeWeight]
  change @ite ℝ (p = q) (Classical.propDecidable _) 0 (β * θ p * θ q) = _
  by_cases h : p = q <;> simp only [h, ↓reduceIte]

/-- Off-diagonal evaluation `productEdgeWeight β θ s(p, q) = β * θ p * θ q` when `p ≠ q`. -/
theorem productEdgeWeight_mk_of_ne {P : Type*} (β : ℝ) (θ : P → ℝ) {p q : P} (hpq : p ≠ q) :
    productEdgeWeight β θ s(p, q) = β * θ p * θ q := by
  rw [productEdgeWeight]
  change @ite ℝ (p = q) (Classical.propDecidable _) 0 (β * θ p * θ q) = _
  simp only [hpq, ↓reduceIte]

/-- Diagonal evaluation `productEdgeWeight β θ s(p, p) = 0`. -/
@[simp]
theorem productEdgeWeight_mk_self {P : Type*} (β : ℝ) (θ : P → ℝ) (p : P) :
    productEdgeWeight β θ s(p, p) = 0 := by
  rw [productEdgeWeight]
  change @ite ℝ (p = p) (Classical.propDecidable _) 0 (β * θ p * θ p) = _
  simp only [↓reduceIte]

/-- For `β > 0` and strictly positive vertex weights `θ > 0`, `productEdgeWeight β θ` is strictly
positive on every edge of the complete graph `(⊤ : SimpleGraph P)`. -/
theorem productEdgeWeight_pos {P : Type*} {β : ℝ} (hβ : 0 < β) {θ : P → ℝ}
    (hθ : ∀ p : P, 0 < θ p) {e : Sym2 P} (he : e ∈ (⊤ : SimpleGraph P).edgeSet) :
    0 < productEdgeWeight β θ e := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [productEdgeWeight_mk_of_ne β θ ((SimpleGraph.mem_edgeSet _).mp he)]
    exact mul_pos (mul_pos hβ (hθ p)) (hθ q)

/-- `expandedCliqueWeight a` is the specialization of `productEdgeWeight` to scale factor
`β = 1 / weightSum a` and vertex weights `θ = auxConductance a`. -/
theorem expandedCliqueWeight_eq_productEdgeWeight {d ρ : ℕ} (a : Fin d → ℝ) :
    expandedCliqueWeight (d := d) (ρ := ρ) a =
      productEdgeWeight (1 / weightSum a) (auxConductance a) := by
  funext e; induction e using Sym2.ind with
  | _ p q =>
    by_cases hpq : p = q
    · subst hpq; rw [expandedCliqueWeight_mk_self, productEdgeWeight_mk_self]
    · rw [expandedCliqueWeight_mk_of_ne a hpq, productEdgeWeight_mk_of_ne _ _ hpq]; ring

private lemma prod_edgeSet_productEdgeWeight_eq {P : Type*} [Fintype P]
    (G : SimpleGraph P) [DecidableRel G.Adj] (β : ℝ) (θ : P → ℝ) :
    G.spanningTreeWeight (productEdgeWeight β θ) =
      β ^ G.edgeFinset.card * ∏ p : P, (θ p) ^ (G.degree p) := by
  classical
  have hdart_fst : (∏ d : G.Dart, θ d.fst) = ∏ p : P, (θ p) ^ (G.degree p) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hc : ∏ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = p), θ d.fst =
        ∏ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = p), θ p :=
      Finset.prod_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    have hdeg : (Finset.univ.filter (fun d : G.Dart ↦ d.fst = p)).card = G.degree p := by
      simpa using G.dart_fst_fiber_card_eq_degree p
    rw [hc, Finset.prod_const, hdeg]
  let endpointProd : Sym2 P → ℝ := Sym2.lift ⟨fun p q ↦ θ p * θ q, fun p q ↦ mul_comm _ _⟩
  have hdart_edge : (∏ d : G.Dart, θ d.fst) = ∏ e ∈ G.edgeFinset, endpointProd e := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
      (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ p q =>
      let d₀ : G.Dart := ⟨(p, q), he'⟩
      have hfib : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(p, q)) = {d₀, d₀.symm} :=
        d₀.edge_fiber
      rw [hfib, Finset.prod_pair d₀.symm_ne.symm]; rfl
  rw [G.spanningTreeWeight_def]
  have hsplit : (∏ e ∈ G.edgeFinset, productEdgeWeight β θ e) =
      (∏ _e ∈ G.edgeFinset, β) * ∏ e ∈ G.edgeFinset, endpointProd e := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ p q =>
      rw [productEdgeWeight_mk_of_ne β θ (G.mem_edgeSet.mp he').ne]
      change β * θ p * θ q = β * (θ p * θ q); ring
  rw [hsplit, Finset.prod_const, ← hdart_edge, hdart_fst]

/-- For any tree `T` on a finite vertex set `P`, `T.spanningTreeWeight (productEdgeWeight β θ)`
factors over vertex degrees as `β ^ (Fintype.card P - 1) * ∏ p : P, (θ p) ^ (T.degree p)`. -/
theorem spanningTreeWeight_productEdgeWeight_of_isTree {P : Type*} [Fintype P]
    (T : SimpleGraph P) [DecidableRel T.Adj] (hT : T.IsTree) (β : ℝ) (θ : P → ℝ) :
    T.spanningTreeWeight (productEdgeWeight β θ) =
      β ^ (Fintype.card P - 1) * ∏ p : P, (θ p) ^ (T.degree p) := by
  classical
  rw [prod_edgeSet_productEdgeWeight_eq T β θ]
  have hcard : T.edgeFinset.card = Fintype.card P - 1 := by
    have h1 := hT.card_edgeFinset; omega
  rw [hcard]

/-- Spanning-tree weight factorization on `(⊤ : SimpleGraph P)`: for every spanning tree
`T ∈ (⊤ : SimpleGraph P).spanningTrees`, `T.spanningTreeWeight (productEdgeWeight β θ)` equals
`β ^ (Fintype.card P - 1) * ∏ p : P, (θ p) ^ (T.degree p)`. -/
theorem spanningTreeWeight_productEdgeWeight {P : Type*} [Fintype P]
    (T : SimpleGraph P) [DecidableRel T.Adj]
    (hT : T ∈ (⊤ : SimpleGraph P).spanningTrees) (β : ℝ) (θ : P → ℝ) :
    T.spanningTreeWeight (productEdgeWeight β θ) =
      β ^ (Fintype.card P - 1) * ∏ p : P, (θ p) ^ (T.degree p) :=
  spanningTreeWeight_productEdgeWeight_of_isTree T (SimpleGraph.mem_spanningTrees_iff.mp hT).2 β θ

/-- Specialization of the spanning-tree weight factorization to the expanded Schur clique on
`AuxVertex d ρ`, yielding `(weightSum a) ^ (-((ρ * d - 1 : ℕ) : ℤ)) * ∏ p, c_p ^ deg_T(p)`. -/
theorem spanningTreeWeight_expandedCliqueWeight {d ρ : ℕ}
    (T : SimpleGraph (AuxVertex d ρ)) [DecidableRel T.Adj]
    (hT : T ∈ (⊤ : SimpleGraph (AuxVertex d ρ)).spanningTrees) (a : Fin d → ℝ) :
    T.spanningTreeWeight (expandedCliqueWeight a) =
      (weightSum a) ^ (-((ρ * d - 1 : ℕ) : ℤ)) *
        ∏ p : AuxVertex d ρ, (auxConductance a p) ^ (T.degree p) := by
  rw [expandedCliqueWeight_eq_productEdgeWeight, spanningTreeWeight_productEdgeWeight T hT]
  have hcard : Fintype.card (AuxVertex d ρ) = ρ * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  rw [hcard, one_div, inv_pow, zpow_neg (α := ℝ), zpow_natCast]

end ProductTreeWeight

/-! ### 2. Weighted Prüfer Sequence Law, Partition Function, and Exact WUST Pushforward -/

section WeightedPruferLaw

/-- Product probability mass `∏_{t : Fin n} (θ (S t) / weightSum θ)` of an i.i.d. Prüfer sequence
`S : Fin n → P` under vertex weights `θ : P → ℝ`. -/
noncomputable def pruferSeqProb {P : Type*} [Fintype P] {n : ℕ}
    (θ : P → ℝ) (S : Fin n → P) : ℝ :=
  ∏ t : Fin n, (θ (S t) / weightSum θ)

theorem pruferSeqProb_def {P : Type*} [Fintype P] {n : ℕ} (θ : P → ℝ) (S : Fin n → P) :
    pruferSeqProb θ S = ∏ t : Fin n, (θ (S t) / weightSum θ) := by
  rw [pruferSeqProb]

/-- For strictly positive vertex weights `θ` on a nonempty finite vertex set `P`, every Prüfer
sequence `S : Fin n → P` has strictly positive probability mass. -/
theorem pruferSeqProb_pos {P : Type*} [Fintype P] [Nonempty P] {n : ℕ}
    {θ : P → ℝ} (hθ : ∀ p : P, 0 < θ p) (S : Fin n → P) :
    0 < pruferSeqProb θ S := by
  rw [pruferSeqProb_def]
  exact Finset.prod_pos fun t _ ↦ div_pos (hθ (S t)) (weightSum_pos hθ)

/-- For strictly positive vertex weights `θ` on a nonempty finite set `P`, `pruferSeqProb θ` sums
to `1` over all length-`n` sequences `S : Fin n → P`. -/
theorem sum_pruferSeqProb_eq_one {P : Type*} [Fintype P] [Nonempty P] (n : ℕ)
    {θ : P → ℝ} (hθ : ∀ p : P, 0 < θ p) :
    ∑ S : Fin n → P, pruferSeqProb θ S = 1 := by
  simp_rw [pruferSeqProb_def]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (p : P) ↦ θ p / weightSum θ)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [← Finset.sum_div, ← weightSum_def, div_self (weightSum_pos hθ).ne']

/-- Decodes a length-`n` Prüfer sequence `S : Fin n → P` into a labeled tree on `P` via a total
ordering bijection `equiv : P ≃ Fin (n + 2)`. -/
def pruferDecodeEquiv {P : Type*} {n : ℕ} (equiv : P ≃ Fin (n + 2))
    (S : Fin n → P) : SimpleGraph P :=
  equiv.simpleGraph.symm (SimpleGraph.ofPruferCode (equiv ∘ S))

theorem pruferDecodeEquiv_def {P : Type*} {n : ℕ} (equiv : P ≃ Fin (n + 2))
    (S : Fin n → P) :
    pruferDecodeEquiv equiv S = equiv.simpleGraph.symm (SimpleGraph.ofPruferCode (equiv ∘ S)) := by
  rw [pruferDecodeEquiv]

@[simp]
theorem pruferDecodeEquiv_refl {n : ℕ} (S : Fin n → Fin (n + 2)) :
    pruferDecodeEquiv (Equiv.refl (Fin (n + 2))) S = SimpleGraph.ofPruferCode S := by
  rw [pruferDecodeEquiv_def, Equiv.simpleGraph_refl]; rfl

private def simpleGraphIsoOfEquiv {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    G ≃g e.simpleGraph G where
  toEquiv := e
  map_rel_iff' := by simp [Equiv.simpleGraph_apply]

/-- Every sequence `S : Fin n → P` decodes under `pruferDecodeEquiv equiv` to a tree on `P`. -/
theorem isTree_pruferDecodeEquiv {P : Type*} {n : ℕ} (equiv : P ≃ Fin (n + 2))
    (S : Fin n → P) :
    (pruferDecodeEquiv equiv S).IsTree := by
  rw [pruferDecodeEquiv_def]
  exact (simpleGraphIsoOfEquiv equiv.symm (SimpleGraph.ofPruferCode (equiv ∘ S))).isTree_iff.mp
    (SimpleGraph.isTree_ofPruferCode (equiv ∘ S))

/-- Transported Prüfer bijection `{T : SimpleGraph P // T.IsTree} ≃ (Fin n → P)` along an ordering
bijection `equiv : P ≃ Fin (n + 2)`. -/
noncomputable def pruferEquivOfEquiv {P : Type*} {n : ℕ} (equiv : P ≃ Fin (n + 2)) :
    {T : SimpleGraph P // T.IsTree} ≃ (Fin n → P) :=
  let treeCongr : {T : SimpleGraph P // T.IsTree} ≃ {T' : SimpleGraph (Fin (n + 2)) // T'.IsTree} :=
    { toFun := fun T ↦ ⟨equiv.simpleGraph T.1, (simpleGraphIsoOfEquiv equiv T.1).isTree_iff.mp T.2⟩
      invFun := fun T' ↦
        ⟨equiv.simpleGraph.symm T'.1, (simpleGraphIsoOfEquiv equiv.symm T'.1).isTree_iff.mp T'.2⟩
      left_inv := fun T ↦ Subtype.ext (equiv.simpleGraph.left_inv T.1)
      right_inv := fun T' ↦ Subtype.ext (equiv.simpleGraph.right_inv T'.1) }
  (treeCongr.trans (SimpleGraph.pruferEquiv n)).trans
    (Equiv.arrowCongr (Equiv.refl (Fin n)) equiv.symm)

@[simp]
theorem pruferEquivOfEquiv_symm_coe {P : Type*} {n : ℕ} (equiv : P ≃ Fin (n + 2))
    (S : Fin n → P) :
    ((pruferEquivOfEquiv equiv).symm S).1 = pruferDecodeEquiv equiv S := by
  simp only [pruferEquivOfEquiv, pruferDecodeEquiv_def, Equiv.symm_trans_apply,
    Equiv.arrowCongr_symm, Equiv.refl_symm, Equiv.symm_symm, SimpleGraph.pruferEquiv_symm_apply]
  rfl

/-- Pushforward probability on `SimpleGraph P` of `pruferSeqProb θ` along `pruferDecodeEquiv equiv`.
-/
noncomputable def pruferDecodedProb {P : Type*} [Fintype P] {n : ℕ}
    (equiv : P ≃ Fin (n + 2)) (θ : P → ℝ) (T : SimpleGraph P) : ℝ :=
  ∑ S : Fin n → P,
    @ite ℝ (pruferDecodeEquiv equiv S = T) (Classical.propDecidable _) (pruferSeqProb θ S) 0

theorem pruferDecodedProb_def {P : Type*} [Fintype P] {n : ℕ}
    (equiv : P ≃ Fin (n + 2)) (θ : P → ℝ) (T : SimpleGraph P) :
    pruferDecodedProb equiv θ T =
      ∑ S : Fin n → P,
        @ite ℝ (pruferDecodeEquiv equiv S = T) (Classical.propDecidable _) (pruferSeqProb θ S) 0 :=
  by rw [pruferDecodedProb]

/-- Any graph `T` on `P` that is not a tree receives zero decoded Prüfer probability. -/
theorem pruferDecodedProb_of_not_isTree {P : Type*} [Fintype P] {n : ℕ}
    (equiv : P ≃ Fin (n + 2)) (θ : P → ℝ) {T : SimpleGraph P} (hT : ¬ T.IsTree) :
    pruferDecodedProb equiv θ T = 0 := by
  rw [pruferDecodedProb_def]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have hne : pruferDecodeEquiv equiv S ≠ T := fun h ↦ hT (h ▸ isTree_pruferDecodeEquiv equiv S)
  simp only [hne, ↓reduceIte]

private lemma sum_degree_sub_one_eq_fin {n : ℕ} (T : SimpleGraph (Fin (n + 2)))
    [DecidableRel T.Adj] (hT : T.IsTree) :
    ∑ p : Fin (n + 2), (T.degree p - 1) = n := by
  have hcard : ∀ p : Fin (n + 2), T.degree p - 1 =
      (Finset.univ.filter (fun t : Fin n ↦ SimpleGraph.pruferCode T hT t = p)).card := fun p ↦ by
    rw [SimpleGraph.degree_eq_card_pruferCode_add_one T hT p]; omega
  simp_rw [hcard]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := SimpleGraph.pruferCode T hT) (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin (n + 2)))) (fun _ _ ↦ Finset.mem_univ _)
  simpa using hfib.symm

/-- On `Fin (n + 2)`, for every tree `T`, the pushforward probability of decoding `T` from an
i.i.d. `θ`-weighted Prüfer code equals both `∏ p, (θ p / weightSum θ) ^ (T.degree p - 1)` and
`(weightSum θ) ^ (-(n : ℤ)) * ∏ p, (θ p) ^ (T.degree p - 1)`. -/
theorem pruferDecodedProb_fin_of_isTree {n : ℕ} (T : SimpleGraph (Fin (n + 2)))
    [DecidableRel T.Adj] (hT : T.IsTree) (θ : Fin (n + 2) → ℝ) :
    pruferDecodedProb (Equiv.refl (Fin (n + 2))) θ T =
        ∏ p : Fin (n + 2), (θ p / weightSum θ) ^ (T.degree p - 1) ∧
      ∏ p : Fin (n + 2), (θ p / weightSum θ) ^ (T.degree p - 1) =
        (weightSum θ) ^ (-(n : ℤ)) * ∏ p : Fin (n + 2), (θ p) ^ (T.degree p - 1) := by
  let S₀ : Fin n → Fin (n + 2) := SimpleGraph.pruferCode T hT
  have hiff : ∀ S : Fin n → Fin (n + 2), SimpleGraph.ofPruferCode S = T ↔ S = S₀ := fun S ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ SimpleGraph.ofPruferCode_pruferCode T hT⟩
    have hsub : (SimpleGraph.pruferEquiv n).symm S = ⟨T, hT⟩ := by
      rw [SimpleGraph.pruferEquiv_symm_apply]; exact Subtype.ext h
    have happ := (SimpleGraph.pruferEquiv n).symm_apply_eq.mp hsub
    rw [SimpleGraph.pruferEquiv_apply] at happ
    exact happ
  have hp1 : pruferDecodedProb (Equiv.refl (Fin (n + 2))) θ T = pruferSeqProb θ S₀ := by
    rw [pruferDecodedProb_def, Finset.sum_eq_single S₀]
    · simp only [pruferDecodeEquiv_refl, (hiff S₀).mpr rfl, ↓reduceIte]
    · intro S _ hne
      simp only [pruferDecodeEquiv_refl, mt (hiff S).mp hne, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ S₀) hm
  have hp2 : pruferSeqProb θ S₀ =
      ∏ p : Fin (n + 2), (θ p / weightSum θ) ^ (T.degree p - 1) := by
    rw [pruferSeqProb_def, ← Finset.prod_fiberwise_of_maps_to (g := S₀)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hc : ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ S₀ t = p), (θ (S₀ t) / weightSum θ) =
        ∏ _t ∈ Finset.univ.filter (fun t : Fin n ↦ S₀ t = p), (θ p / weightSum θ) :=
      Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    rw [hc, Finset.prod_const, SimpleGraph.degree_eq_card_pruferCode_add_one T hT p]; rfl
  refine ⟨hp1.trans hp2, ?_⟩
  simp_rw [div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_degree_sub_one_eq_fin T hT,
    div_eq_inv_mul, zpow_neg (α := ℝ), zpow_natCast]

/-- Transported degree-product formula for `pruferDecodedProb equiv θ T` along any ordering
bijection `equiv : P ≃ Fin (n + 2)`. -/
theorem pruferDecodedProb_of_isTree {P : Type*} [Fintype P] {n : ℕ}
    (equiv : P ≃ Fin (n + 2)) (T : SimpleGraph P) [DecidableRel T.Adj]
    (hT : T.IsTree) (θ : P → ℝ) :
    pruferDecodedProb equiv θ T = ∏ p : P, (θ p / weightSum θ) ^ (T.degree p - 1) ∧
      ∏ p : P, (θ p / weightSum θ) ^ (T.degree p - 1) =
        (weightSum θ) ^ (-(n : ℤ)) * ∏ p : P, (θ p) ^ (T.degree p - 1) := by
  classical
  let T' : SimpleGraph (Fin (n + 2)) := equiv.simpleGraph T
  let hiso : T ≃g T' := simpleGraphIsoOfEquiv equiv T
  have hT' : T'.IsTree := hiso.isTree_iff.mp hT
  let θ' : Fin (n + 2) → ℝ := θ ∘ equiv.symm
  have hW : weightSum θ' = weightSum θ := by
    rw [weightSum_def, weightSum_def]; exact Equiv.sum_comp equiv.symm θ
  have hprob_eq : pruferDecodedProb equiv θ T =
      pruferDecodedProb (Equiv.refl (Fin (n + 2))) θ' T' := by
    rw [pruferDecodedProb_def, pruferDecodedProb_def,
      ← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin n)) equiv)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hseq : (Equiv.arrowCongr (Equiv.refl (Fin n)) equiv) S = equiv ∘ S := rfl
    have htree_iff : pruferDecodeEquiv equiv S = T ↔ SimpleGraph.ofPruferCode (equiv ∘ S) = T' := by
      rw [pruferDecodeEquiv_def]
      exact ⟨fun h ↦ by simpa [T'] using congrArg equiv.simpleGraph h,
        fun h ↦ by simpa [T'] using congrArg equiv.simpleGraph.symm h⟩
    have hseq_prob : pruferSeqProb θ' (equiv ∘ S) = pruferSeqProb θ S := by
      rw [pruferSeqProb_def, pruferSeqProb_def, hW]
      exact Finset.prod_congr rfl fun t _ ↦ by simp [θ']
    rw [hseq]
    exact if_congr (by rw [pruferDecodeEquiv_refl]; exact htree_iff) hseq_prob.symm rfl
  have hdeg : ∀ p : P, T'.degree (equiv p) = T.degree p := fun p ↦ by
    have hd := hiso.degree_eq p
    have hl : T'.degree (hiso p) = T'.degree (equiv p) := rfl
    have hr : @SimpleGraph.degree P T p _ = T.degree p :=
      congrArg (@SimpleGraph.degree P T p) (Subsingleton.elim _ _)
    exact hl.symm.trans (hd.trans hr)
  obtain ⟨hfin1, hfin2⟩ := pruferDecodedProb_fin_of_isTree T' hT' θ'
  have hprod1 : (∏ q : Fin (n + 2), (θ' q / weightSum θ') ^ (T'.degree q - 1)) =
      ∏ p : P, (θ p / weightSum θ) ^ (T.degree p - 1) := by
    rw [← Equiv.prod_comp equiv]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [θ', Function.comp_apply, Equiv.symm_apply_apply, hW, hdeg p]
  have hprod2 : (∏ q : Fin (n + 2), (θ' q) ^ (T'.degree q - 1)) =
      ∏ p : P, (θ p) ^ (T.degree p - 1) := by
    rw [← Equiv.prod_comp equiv]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [θ', Function.comp_apply, Equiv.symm_apply_apply, hdeg p]
  rw [hprob_eq, hfin1, hprod1]
  refine ⟨rfl, ?_⟩
  rw [← hprod1, hfin2, hW, hprod2]

/-- Tree-independent proportionality identity: for every tree `T` on `P` (`equiv : P ≃ Fin (n + 2)`)
and strictly positive weights `θ > 0`, `T.spanningTreeWeight (productEdgeWeight β θ)` equals
`(β ^ (n + 1) * (weightSum θ) ^ n * ∏ p, θ p) * pruferDecodedProb equiv θ T`. -/
theorem spanningTreeWeight_eq_const_mul_pruferDecodedProb {P : Type*} [Fintype P] {n : ℕ}
    (equiv : P ≃ Fin (n + 2)) {T : SimpleGraph P} (hT : T.IsTree) (β : ℝ)
    {θ : P → ℝ} (hθ : ∀ p : P, 0 < θ p) :
    T.spanningTreeWeight (productEdgeWeight β θ) =
      (β ^ (n + 1) * (weightSum θ) ^ n * ∏ p : P, θ p) * pruferDecodedProb equiv θ T := by
  classical
  have : Nonempty P := ⟨equiv.symm 0⟩
  have hWpos : 0 < weightSum θ := weightSum_pos hθ
  have hcard : Fintype.card P - 1 = n + 1 := by
    rw [Fintype.card_congr equiv, Fintype.card_fin]; omega
  obtain ⟨hp1, hp2⟩ := pruferDecodedProb_of_isTree equiv T hT θ
  rw [hp1, hp2, spanningTreeWeight_productEdgeWeight_of_isTree T hT β θ, hcard]
  have hdeg_pos : ∀ p : P, 1 ≤ T.degree p := fun p ↦ by
    let T' : SimpleGraph (Fin (n + 2)) := equiv.simpleGraph T
    let hiso : T ≃g T' := simpleGraphIsoOfEquiv equiv T
    have hT' : T'.IsTree := hiso.isTree_iff.mp hT
    have hd : T'.degree (equiv p) = T.degree p := hiso.degree_eq p
    rw [← hd, SimpleGraph.degree_eq_card_pruferCode_add_one T' hT' (equiv p)]; omega
  have hprod_deg : (∏ p : P, (θ p) ^ (T.degree p)) =
      (∏ p : P, (θ p) ^ (T.degree p - 1)) * ∏ p : P, θ p := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← pow_succ, Nat.sub_add_cancel (hdeg_pos p)]
  have hWn : (weightSum θ) ^ n ≠ 0 := pow_ne_zero n hWpos.ne'
  rw [hprod_deg, zpow_neg (α := ℝ), zpow_natCast]
  calc β ^ (n + 1) * ((∏ p : P, θ p ^ (T.degree p - 1)) * ∏ p : P, θ p)
      = β ^ (n + 1) * (((weightSum θ) ^ n * ((weightSum θ) ^ n)⁻¹) *
          (∏ p : P, θ p ^ (T.degree p - 1))) * ∏ p : P, θ p := by
        rw [mul_inv_cancel₀ hWn, one_mul]; ring
    _ = (β ^ (n + 1) * (weightSum θ) ^ n * ∏ p : P, θ p) *
          (((weightSum θ) ^ n)⁻¹ * ∏ p : P, θ p ^ (T.degree p - 1)) := by ring

/-- Exact tree-independent ratio: for every tree `T` on `P` (`equiv : P ≃ Fin (n + 2)`) and
`θ > 0`, `T.spanningTreeWeight (productEdgeWeight β θ) / pruferDecodedProb equiv θ T` equals
`β ^ (n + 1) * (weightSum θ) ^ n * ∏ p : P, θ p`. -/
theorem spanningTreeWeight_div_pruferDecodedProb {P : Type*} [Fintype P] {n : ℕ}
    (equiv : P ≃ Fin (n + 2)) {T : SimpleGraph P} (hT : T.IsTree) (β : ℝ)
    {θ : P → ℝ} (hθ : ∀ p : P, 0 < θ p) :
    T.spanningTreeWeight (productEdgeWeight β θ) / pruferDecodedProb equiv θ T =
      β ^ (n + 1) * (weightSum θ) ^ n * ∏ p : P, θ p := by
  have : Nonempty P := ⟨equiv.symm 0⟩
  let S₀ := pruferEquivOfEquiv equiv ⟨T, hT⟩
  have hS₀ : pruferDecodeEquiv equiv S₀ = T := by
    rw [← pruferEquivOfEquiv_symm_coe equiv S₀]
    exact congrArg Subtype.val ((pruferEquivOfEquiv equiv).symm_apply_apply ⟨T, hT⟩)
  have hp_pos : 0 < pruferDecodedProb equiv θ T := by
    rw [pruferDecodedProb_def]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun S ↦
      @ite ℝ (pruferDecodeEquiv equiv S = T) (Classical.propDecidable _) (pruferSeqProb θ S) 0)
      (fun S _ ↦ by
        by_cases h : pruferDecodeEquiv equiv S = T
        · simp only [h, ↓reduceIte]; exact (pruferSeqProb_pos hθ S).le
        · simp only [h, ↓reduceIte, le_refl]) (Finset.mem_univ S₀))
    simp only [hS₀, ↓reduceIte]; exact pruferSeqProb_pos hθ S₀
  rw [spanningTreeWeight_eq_const_mul_pruferDecodedProb equiv hT β hθ,
    mul_div_cancel_right₀ _ hp_pos.ne']

/-- Cayley's weighted spanning-tree enumerator: on `(⊤ : SimpleGraph P)` with
`equiv : P ≃ Fin (n + 2)` and `θ > 0`, the spanning-tree partition function of
`productEdgeWeight β θ` equals `β ^ (n + 1) * (weightSum θ) ^ n * ∏ p : P, θ p`. -/
theorem spanningTreePartitionFun_productEdgeWeight {P : Type*} [Fintype P] {n : ℕ}
    (equiv : P ≃ Fin (n + 2)) (β : ℝ) {θ : P → ℝ} (hθ : ∀ p : P, 0 < θ p) :
    (⊤ : SimpleGraph P).spanningTreePartitionFun (productEdgeWeight β θ) =
      β ^ (n + 1) * (weightSum θ) ^ n * ∏ p : P, θ p := by
  have : Nonempty P := ⟨equiv.symm 0⟩
  rw [SimpleGraph.spanningTreePartitionFun_def]
  have hcongr : ∑ T ∈ (⊤ : SimpleGraph P).spanningTrees,
        T.spanningTreeWeight (productEdgeWeight β θ) =
      ∑ T ∈ (⊤ : SimpleGraph P).spanningTrees,
        (β ^ (n + 1) * (weightSum θ) ^ n * ∏ p : P, θ p) * pruferDecodedProb equiv θ T :=
    Finset.sum_congr rfl fun T hT ↦
      spanningTreeWeight_eq_const_mul_pruferDecodedProb equiv
        (SimpleGraph.mem_spanningTrees_iff.mp hT).2 β hθ
  rw [hcongr, ← Finset.mul_sum]
  have hsum_trees : (∑ T ∈ (⊤ : SimpleGraph P).spanningTrees, pruferDecodedProb equiv θ T) = 1 := by
    simp_rw [pruferDecodedProb_def]; rw [Finset.sum_comm]
    have hinner : ∀ S : Fin n → P,
        (∑ T ∈ (⊤ : SimpleGraph P).spanningTrees,
          @ite ℝ (pruferDecodeEquiv equiv S = T) (Classical.propDecidable _)
            (pruferSeqProb θ S) 0) = pruferSeqProb θ S := fun S ↦ by
      rw [Finset.sum_eq_single (pruferDecodeEquiv equiv S)]
      · simp only [↓reduceIte]
      · intro T _ hne; simp only [hne.symm, ↓reduceIte]
      · intro hnot
        exact absurd (SimpleGraph.mem_spanningTrees_iff.mpr
          ⟨le_top, isTree_pruferDecodeEquiv equiv S⟩) hnot
    simp_rw [hinner]; exact sum_pruferSeqProb_eq_one n hθ
  rw [hsum_trees, mul_one]

/-- Exactness of weighted Prüfer sampling on `P` via `equiv : P ≃ Fin (n + 2)`: for `β > 0` and
`θ > 0`, pushing forward `pruferSeqProb θ` along `pruferDecodeEquiv equiv` yields the exact
weighted random spanning-tree distribution `wustTreeProb ⊤ (productEdgeWeight β θ)`. -/
theorem weighted_prufer_sampling_exact {P : Type*} [Fintype P] {n : ℕ}
    (equiv : P ≃ Fin (n + 2)) {β : ℝ} (hβ : 0 < β) {θ : P → ℝ} (hθ : ∀ p : P, 0 < θ p)
    (T : SimpleGraph P) :
    pruferDecodedProb equiv θ T = wustTreeProb ⊤ (productEdgeWeight β θ) T := by
  have : Nonempty P := ⟨equiv.symm 0⟩
  by_cases hT : T.IsTree
  · have hmem : T ∈ (⊤ : SimpleGraph P).spanningTrees :=
      SimpleGraph.mem_spanningTrees_iff.mpr ⟨le_top, hT⟩
    rw [wustTreeProb_def]; simp only [hmem, ↓reduceIte]
    have hZ := spanningTreePartitionFun_productEdgeWeight equiv β hθ
    have hZ_pos : 0 < (⊤ : SimpleGraph P).spanningTreePartitionFun (productEdgeWeight β θ) :=
      SimpleGraph.Connected.spanningTreePartitionFun_pos SimpleGraph.connected_top
        (fun _ he ↦ productEdgeWeight_pos hβ hθ he)
    rw [spanningTreeWeight_eq_const_mul_pruferDecodedProb equiv hT β hθ, ← hZ,
      mul_div_cancel_left₀ _ hZ_pos.ne']
  · have hnot : T ∉ (⊤ : SimpleGraph P).spanningTrees := fun hm ↦
      hT (SimpleGraph.mem_spanningTrees_iff.mp hm).2
    rw [pruferDecodedProb_of_not_isTree equiv θ hT, wustTreeProb_def]
    simp only [hnot, ↓reduceIte]

/-- Exactness of weighted Prüfer sampling on `Fin (n + 2)`: decoding an i.i.d. `θ`-weighted Prüfer
sequence via `SimpleGraph.ofPruferCode` samples `wustTreeProb ⊤ (productEdgeWeight β θ)`
exactly. -/
theorem weighted_prufer_sampling_exact_fin {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {θ : Fin (n + 2) → ℝ} (hθ : ∀ p : Fin (n + 2), 0 < θ p) (T : SimpleGraph (Fin (n + 2))) :
    (∑ S : Fin n → Fin (n + 2),
        @ite ℝ (SimpleGraph.ofPruferCode S = T) (Classical.propDecidable _)
          (pruferSeqProb θ S) 0) =
      wustTreeProb ⊤ (productEdgeWeight β θ) T := by
  classical
  rw [← weighted_prufer_sampling_exact (Equiv.refl (Fin (n + 2))) hβ hθ T, pruferDecodedProb_def]
  exact Finset.sum_congr rfl fun S _ ↦ if_congr (by rw [pruferDecodeEquiv_refl]) rfl rfl

/-- Canonical lexicographic bijection `AuxVertex d ρ ≃ Fin ((ρ * d - 2) + 2)` constructed from
`finProdFinEquiv` when `2 ≤ d` and `1 ≤ ρ`. -/
def auxVertexEquiv {d ρ : ℕ} (hd : 2 ≤ d) (hρ : 1 ≤ ρ) :
    AuxVertex d ρ ≃ Fin ((ρ * d - 2) + 2) :=
  have h2 : 2 ≤ ρ * d := by nlinarith
  have hcomm : d * ρ = ρ * d := Nat.mul_comm d ρ
  finProdFinEquiv.trans (finCongr (by omega))

/-- Exact weighted Prüfer sampling for the expanded Schur clique on `AuxVertex d ρ` along any
ordering bijection `equiv : AuxVertex d ρ ≃ Fin (n + 2)` when `1 ≤ ρ` and `a > 0`. -/
theorem weighted_prufer_sampling_expandedClique {d ρ n : ℕ} (hρ : 1 ≤ ρ)
    (equiv : AuxVertex d ρ ≃ Fin (n + 2)) {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    (T : SimpleGraph (AuxVertex d ρ)) :
    pruferDecodedProb equiv (auxConductance a) T =
      wustTreeProb ⊤ (expandedCliqueWeight a) T := by
  have : Nonempty (Fin d) := ⟨(equiv.symm 0).1⟩
  rw [expandedCliqueWeight_eq_productEdgeWeight]
  exact weighted_prufer_sampling_exact equiv (one_div_pos.mpr (weightSum_pos ha))
    (auxConductance_pos hρ ha) T

/-- Exact weighted Prüfer sampling for the expanded Schur clique on `AuxVertex d ρ` via the
canonical ordering `auxVertexEquiv hd hρ` when `2 ≤ d`, `1 ≤ ρ`, and `a > 0`. -/
theorem weighted_prufer_sampling_expandedClique_auxVertexEquiv {d ρ : ℕ}
    (hd : 2 ≤ d) (hρ : 1 ≤ ρ) {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    (T : SimpleGraph (AuxVertex d ρ)) :
    pruferDecodedProb (auxVertexEquiv hd hρ) (auxConductance a) T =
      wustTreeProb ⊤ (expandedCliqueWeight a) T :=
  weighted_prufer_sampling_expandedClique hρ (auxVertexEquiv hd hρ) ha T

/-! #### Concrete `Fin 5` Prüfer Example -/

/-- Concrete 5-vertex tree on `Fin 5` with edges `{s(0, 2), s(1, 2), s(2, 3), s(3, 4)}`. -/
@[expose]
def appendixExampleTree : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) ∈ ({s(0, 2), s(1, 2), s(2, 3), s(3, 4)} : Finset (Sym2 (Fin 5)))
  symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap (a := v) (b := u)]⟩
  loopless := ⟨fun v ↦ by fin_cases v <;> decide⟩

/-- Decidability of adjacency in `appendixExampleTree`. -/
instance instDecidableRelAppendixExampleTreeAdj : DecidableRel appendixExampleTree.Adj :=
  fun u v ↦ Finset.decidableMem s(u, v) {s(0, 2), s(1, 2), s(2, 3), s(3, 4)}

/-- `appendixExampleTree` is a tree on `Fin 5`. -/
theorem isTree_appendixExampleTree : appendixExampleTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach : ∀ u : Fin 5, appendixExampleTree.Reachable u 2 := fun u ↦ by
    fin_cases u
    · exact SimpleGraph.Adj.reachable (by decide : appendixExampleTree.Adj 0 2)
    · exact SimpleGraph.Adj.reachable (by decide : appendixExampleTree.Adj 1 2)
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by decide : appendixExampleTree.Adj 3 2)
    · exact (SimpleGraph.Adj.reachable (by decide : appendixExampleTree.Adj 4 3)).trans
        (SimpleGraph.Adj.reachable (by decide : appendixExampleTree.Adj 3 2))
  refine ⟨⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← Set.toFinset_card]
  have hedge : appendixExampleTree.edgeSet.toFinset =
      ({s(0, 2), s(1, 2), s(2, 3), s(3, 4)} : Finset (Sym2 (Fin 5))) := by
    ext e; induction e using Sym2.ind with
    | _ u v => rw [Set.mem_toFinset, SimpleGraph.mem_edgeSet]; rfl
  rw [hedge]; decide

/-- The 5-vertex tree `appendixExampleTree` on `Fin 5` has Prüfer code `![2, 2, 3]` (`(3, 3, 4)` in
1-indexed vertex labels), and decoding `![2, 2, 3]` via `SimpleGraph.ofPruferCode` recovers the
tree. -/
theorem pruferCode_appendixExampleTree :
    SimpleGraph.pruferCode appendixExampleTree isTree_appendixExampleTree = ![2, 2, 3] ∧
      SimpleGraph.ofPruferCode (![2, 2, 3] : Fin 3 → Fin 5) = appendixExampleTree := by
  let T := appendixExampleTree
  let hT := isTree_appendixExampleTree
  have hℓ0 : SimpleGraph.pruferLeafSeq T hT 0 = 0 := by
    refine le_antisymm ((SimpleGraph.pruferLeafSeq_def T hT 0).2
      ⟨fun j hj ↦ absurd hj (Fin.not_lt_zero j), 2,
        ⟨fun j hj ↦ absurd hj (Fin.not_lt_zero j), by decide⟩,
        fun w ⟨_, hw⟩ ↦ ?_⟩) (Fin.zero_le _)
    fin_cases w <;> revert hw <;> decide
  have hc0 : SimpleGraph.pruferCode T hT 0 = 2 := by
    symm; rw [← SimpleGraph.pruferCode_def T hT 0 2, hℓ0]
    exact ⟨fun j hj ↦ absurd hj (Fin.not_lt_zero j), by decide⟩
  have hℓ1 : SimpleGraph.pruferLeafSeq T hT 1 = 1 := by
    have hle : SimpleGraph.pruferLeafSeq T hT 1 ≤ 1 := (SimpleGraph.pruferLeafSeq_def T hT 1).2
      ⟨fun j hj ↦ by obtain rfl : j = 0 := by omega
                     rw [hℓ0]; decide,
       2, ⟨fun j hj ↦ by obtain rfl : j = 0 := by omega
                         rw [hℓ0]; decide, by decide⟩,
       fun w ⟨_, hw⟩ ↦ by fin_cases w <;> revert hw <;> decide⟩
    have hne0 : (SimpleGraph.pruferLeafSeq T hT 1).val ≠ 0 := by
      intro h0
      have heq : SimpleGraph.pruferLeafSeq T hT 1 = 0 := Fin.ext h0
      exact (SimpleGraph.pruferLeafSeq_def T hT 1).1.1 0 (by decide) (hℓ0.trans heq.symm)
    have hle' : (SimpleGraph.pruferLeafSeq T hT 1).val ≤ 1 := by simpa using Fin.le_def.mp hle
    apply Fin.ext; change (SimpleGraph.pruferLeafSeq T hT 1).val = 1; omega
  have hc1 : SimpleGraph.pruferCode T hT 1 = 2 := by
    symm; rw [← SimpleGraph.pruferCode_def T hT 1 2, hℓ1]
    exact ⟨fun j hj ↦ by obtain rfl : j = 0 := by omega
                         rw [hℓ0]; decide, by decide⟩
  have hℓ2 : SimpleGraph.pruferLeafSeq T hT 2 = 2 := by
    have hrem : ∀ j : Fin 3, j < 2 → ∀ x : Fin 5, x ≠ 0 → x ≠ 1 →
        SimpleGraph.pruferLeafSeq T hT j ≠ x := fun j hj x hx0 hx1 ↦ by
      have hjv : j = 0 ∨ j = 1 := by omega
      rcases hjv with rfl | rfl
      · rw [hℓ0]; exact hx0.symm
      · rw [hℓ1]; exact hx1.symm
    have hle : SimpleGraph.pruferLeafSeq T hT 2 ≤ 2 := (SimpleGraph.pruferLeafSeq_def T hT 2).2
      ⟨fun j hj ↦ hrem j hj 2 (by decide) (by decide),
       3, ⟨fun j hj ↦ hrem j hj 3 (by decide) (by decide), by decide⟩,
       fun w ⟨hw_rem, hw⟩ ↦ by
         have hw0 : w ≠ 0 := fun h ↦ by subst h; exact hw_rem 0 (by decide) hℓ0
         have hw1 : w ≠ 1 := fun h ↦ by subst h; exact hw_rem 1 (by decide) hℓ1
         fin_cases w <;> revert hw hw0 hw1 <;> decide⟩
    have hne0 : (SimpleGraph.pruferLeafSeq T hT 2).val ≠ 0 := by
      intro h0
      have heq : SimpleGraph.pruferLeafSeq T hT 2 = 0 := Fin.ext h0
      exact (SimpleGraph.pruferLeafSeq_def T hT 2).1.1 0 (by decide) (hℓ0.trans heq.symm)
    have hne1 : (SimpleGraph.pruferLeafSeq T hT 2).val ≠ 1 := by
      intro h1
      have heq : SimpleGraph.pruferLeafSeq T hT 2 = 1 := Fin.ext h1
      exact (SimpleGraph.pruferLeafSeq_def T hT 2).1.1 1 (by decide) (hℓ1.trans heq.symm)
    have hle' : (SimpleGraph.pruferLeafSeq T hT 2).val ≤ 2 := by simpa using Fin.le_def.mp hle
    apply Fin.ext; change (SimpleGraph.pruferLeafSeq T hT 2).val = 2; omega
  have hc2 : SimpleGraph.pruferCode T hT 2 = 3 := by
    symm; rw [← SimpleGraph.pruferCode_def T hT 2 3, hℓ2]
    refine ⟨fun j hj ↦ ?_, by decide⟩
    have hjv : j = 0 ∨ j = 1 := by omega
    rcases hjv with rfl | rfl
    · rw [hℓ0]; decide
    · rw [hℓ1]; decide
  have hcode : SimpleGraph.pruferCode T hT = ![2, 2, 3] := by
    funext i; fin_cases i <;> [exact hc0; exact hc1; exact hc2]
  exact ⟨hcode, by rw [← hcode, SimpleGraph.ofPruferCode_pruferCode]⟩

end WeightedPruferLaw

end Papers.arxiv_2609_09255

end
