module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjiang Bu, Haotian Zeng, Qingying
   Zhang, "The eigenvector centrality of hypergraphs", arXiv:2604.19466 (v1),
   https://arxiv.org/abs/2604.19466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.BergeFuredi
public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import PaperLib.Topology.MetricSpace.JaccardMetric
public import Papers.arxiv_2604_19466.CentralityTheory

/-!
# Baseline Centralities, Tensor Injectivity, Jaccard Overlap, and Connectivity Sharpness

Formalizes Sections 4.2 and 4.4 of Changjiang Bu, Haotian Zeng, and Qingying Zhang, *The
eigenvector centrality of hypergraphs* (`arXiv:2604.19466v1`), plus connectivity sharpness:
bijective recovery from `adjacencyTensor`, the four baseline centralities (`degreeCentrality`,
`hyperDegreeCentrality`, `cliqueExpansionCentrality`, `vectorCentrality`), top-`k` Jaccard overlap
(`IsTopKVertexSet`, `Finset.jaccardSimilarity`), and `disconnectedPairHypergraph` on `Fin 4`.

## Source correspondence
* `1126.tex`, Sections 4.2 (lines 407–435) and 4.4 (461–464,
  617–629).
-/

public section

namespace Papers.arxiv_2604_19466
open Finset Hypergraph Hypermatrix Matrix Relation

/-! ### Section 4.4 (Opening): Bijective Hypergraph Recovery from `adjacencyTensor` -/
section TensorRecovery
variable {V : Type*} [Fintype V]

/-- Every hyperedge `e ∈ H.edgeFinset` of a loopless finite hypergraph is recovered as the vertex
image of an index tuple `m` with `0 < adjacencyTensor H m`, and conversely. -/
theorem mem_edgeFinset_iff_exists_adjacencyTensor_pos {H : Hypergraph V}
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) {e : Finset V} : e ∈ H.edgeFinset ↔
      ∃ m : Fin (lcmOrder H + 1) → V, e = (by classical exact univ.image m) ∧
        0 < adjacencyTensor H m := by
  classical
  refine ⟨fun he ↦ ?_, fun ⟨m, h_eq, hpos⟩ ↦ ?_⟩
  · have hcard2 : 2 ≤ #e := by
      simpa [Set.ncard_coe_finset] using h2 (e : Set V) (Hypergraph.mem_edgeFinset.mp he)
    obtain ⟨u, hu⟩ : e.Nonempty := Finset.card_pos.mp (by omega)
    set s : ℕ := lcmOrder H; set q : ℕ := s / (#e - 1)
    have hmul : #(e.erase u) * q = s :=
      Finset.card_erase_of_mem hu ▸ Nat.mul_div_cancel' (dvd_lcmOrder_of_mem_edgeFinset he)
    have hp : Fintype.card (↥(e.erase u) × Fin q) = Fintype.card (Fin s) := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, hmul]
    let eqv : Fin s ≃ ↥(e.erase u) × Fin q := (Fintype.equivOfCardEq hp).symm
    let t : Fin s → V := fun j ↦ (eqv j).1.1
    have ht_map : Finset.univ.val.map t = q • (e.erase u).val := by
      rw [Multiset.ext]; intro v
      rw [Multiset.count_map, Multiset.count_nsmul, Multiset.count_eq_of_nodup (e.erase u).nodup,
        ← Finset.filter_val, ← Finset.card_def, ← Fintype.card_coe, Fintype.card_congr
          { toFun := fun j ↦ ⟨eqv j.1, (Finset.mem_filter.mp j.2).2.symm⟩,
            invFun := fun p : {p : ↥(e.erase u) × Fin q // p.1.1 = v} ↦ ⟨eqv.symm p.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [t] using p.2.symm⟩⟩,
            left_inv := fun j ↦ Subtype.ext (eqv.symm_apply_apply j.1),
            right_inv := fun p ↦ Subtype.ext (eqv.apply_symm_apply p.1) }]
      by_cases hv : v ∈ e.erase u
      · simp only [Finset.mem_val.mpr hv, ↓reduceIte, mul_one]; simpa using Fintype.card_congr
          { toFun := fun p : {p : ↥(e.erase u) × Fin q // p.1.1 = v} ↦ p.1.2,
            invFun := fun r ↦ ⟨(⟨v, hv⟩, r), rfl⟩,
            left_inv := fun ⟨⟨⟨_, _⟩, _⟩, h⟩ ↦ by subst h; rfl, right_inv := fun _ ↦ rfl }
      · simp only [Finset.mem_val, hv, ↓reduceIte, mul_zero, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨⟨⟨_, hw⟩, _⟩, rfl⟩ ↦ hv hw⟩
    have hseq : IsHyperedgeIndexSeq H e (Fin.cons u t) :=
      (isHyperedgeIndexSeq_def H e _).mpr ⟨he, hcard2, hu, by simpa using ht_map⟩
    exact ⟨Fin.cons u t, eq_image_of_isHyperedgeIndexSeq (one_le_lcmOrder h2) hseq,
      (adjacencyTensor_pos_iff h2 _).mpr ⟨e, hseq⟩⟩
  · subst h_eq; obtain ⟨e', hm⟩ := (adjacencyTensor_pos_iff h2 m).mp hpos
    exact eq_image_of_isHyperedgeIndexSeq (one_le_lcmOrder h2) hm ▸
      ((isHyperedgeIndexSeq_def H e' m).mp hm).1

/-- **Injectivity of `adjacencyTensor`** (Section 4.4, line 462): spanning loopless hypergraphs on
`V` with equal LCM order and equal adjacency tensors coincide. -/
theorem eq_of_adjacencyTensor_castOrder_eq {H₁ H₂ : Hypergraph V} (hV₁ : V(H₁) = Set.univ)
    (hV₂ : V(H₂) = Set.univ) (h2₁ : ∀ f ∈ E(H₁), 2 ≤ f.ncard) (h2₂ : ∀ f ∈ E(H₂), 2 ≤ f.ncard)
    (hs : lcmOrder H₁ = lcmOrder H₂)
    (hA : castOrder (congrArg (· + 1) hs) (adjacencyTensor H₁) = adjacencyTensor H₂) :
    H₁ = H₂ := by
  classical
  have hord : lcmOrder H₁ + 1 = lcmOrder H₂ + 1 := congrArg (· + 1) hs
  have hedge : H₁.edgeFinset = H₂.edgeFinset := by
    ext e; rw [mem_edgeFinset_iff_exists_adjacencyTensor_pos h2₁,
      mem_edgeFinset_iff_exists_adjacencyTensor_pos h2₂]
    refine ⟨fun ⟨m₁, h₁, hpos₁⟩ ↦ ⟨m₁ ∘ Fin.cast hord.symm, ?_, ?_⟩, fun ⟨m₂, h₂, hpos₂⟩ ↦
      ⟨m₂ ∘ Fin.cast hord, ?_, by rwa [← hA, castOrder_apply] at hpos₂⟩⟩
    · subst h₁; ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hord i, by simpa using hi⟩, fun ⟨j, hj⟩ ↦ ⟨_, hj⟩⟩
    · rw [← hA, castOrder_apply]
      rwa [show (m₁ ∘ Fin.cast hord.symm) ∘ Fin.cast hord = m₁ by ext i; simp]
    · subst h₂; ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hord.symm j, by simpa using hj⟩, fun ⟨i, hi⟩ ↦ ⟨_, hi⟩⟩
  refine Hypergraph.ext (hV₁.trans hV₂.symm) (Set.ext fun s ↦ ?_)
  have hfin : s.Finite := Set.toFinite s
  rw [show (s ∈ E(H₁)) ↔ hfin.toFinset ∈ H₁.edgeFinset by
        rw [Hypergraph.mem_edgeFinset, Set.Finite.coe_toFinset],
      show (s ∈ E(H₂)) ↔ hfin.toFinset ∈ H₂.edgeFinset by
        rw [Hypergraph.mem_edgeFinset, Set.Finite.coe_toFinset], hedge]
end TensorRecovery

/-! ### Section 4.2: Degree Centrality (DC) and Hyper Degree Centrality (HDC) -/
section DegreeBaselines
variable {V : Type*}

/-- **Degree Centrality (DC)** (Section 4.2, lines 408–413, `k_i = |N(i)|`). -/
noncomputable def degreeCentrality (H : Hypergraph V) (i : V) : ℝ := (H.twoSectionDegree i : ℝ)
lemma degreeCentrality_def (H : Hypergraph V) :
    degreeCentrality H = fun i ↦ (H.twoSectionDegree i : ℝ) := by rfl
@[simp] theorem degreeCentrality_apply (H : Hypergraph V) (i : V) :
    degreeCentrality H i = (H.twoSectionDegree i : ℝ) := by rfl
theorem degreeCentrality_eq_ncard_neighborSet (H : Hypergraph V) (i : V) :
    degreeCentrality H i = ((H.neighborSet i).ncard : ℝ) := by
  rw [degreeCentrality_apply, H.twoSectionDegree_def]
theorem degreeCentrality_eq_primalGraph_degree [Fintype V] (H : Hypergraph V)
    [DecidableRel H.primalGraph.Adj] (i : V) :
    degreeCentrality H i = (H.primalGraph.degree i : ℝ) := by
  rw [degreeCentrality_apply, H.primalGraph_degree_eq_twoSectionDegree]
theorem degreeCentrality_eq_card_biUnion_incEdgeFinset [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (i : V) :
    degreeCentrality H i = (#((H.incEdgeFinset i).biUnion fun e ↦ e.erase i) : ℝ) := by
  rw [degreeCentrality_eq_ncard_neighborSet, show H.neighborSet i =
      (((H.incEdgeFinset i).biUnion fun e ↦ e.erase i : Finset V) : Set V) by
    ext w; simp only [Hypergraph.mem_neighborSet_iff, Finset.coe_biUnion, Finset.mem_coe,
      Hypergraph.mem_incEdgeFinset, Set.mem_iUnion, Finset.mem_erase]
    exact ⟨fun ⟨hwi, s, hsE, hi, hw⟩ ↦ ⟨(Set.toFinite s).toFinset,
        ⟨by simpa using hsE, by simpa using hi⟩, hwi, by simpa using hw⟩,
      fun ⟨e, ⟨heE, hi⟩, hwi, hw⟩ ↦ ⟨hwi, (e : Set V), heE, hi, hw⟩⟩, Set.ncard_coe_finset]

/-- **Hyper Degree Centrality (HDC)** (Section 4.2, lines 415–420, `k_i^H = |E(i)|`). -/
noncomputable def hyperDegreeCentrality (H : Hypergraph V) (i : V) : ℝ := (H.degree i : ℝ)
lemma hyperDegreeCentrality_def (H : Hypergraph V) :
    hyperDegreeCentrality H = fun i ↦ (H.degree i : ℝ) := by rfl
@[simp] theorem hyperDegreeCentrality_apply (H : Hypergraph V) (i : V) :
    hyperDegreeCentrality H i = (H.degree i : ℝ) := by rfl
theorem hyperDegreeCentrality_eq_ncard_incEdges (H : Hypergraph V) (i : V) :
    hyperDegreeCentrality H i = ((H.incEdges i).ncard : ℝ) := by
  rw [hyperDegreeCentrality_apply, H.degree_def]
theorem hyperDegreeCentrality_eq_card_incEdgeFinset [Fintype V] (H : Hypergraph V) (i : V) :
    hyperDegreeCentrality H i = (#(H.incEdgeFinset i) : ℝ) := by
  rw [hyperDegreeCentrality_apply, ← H.card_incEdgeFinset]
end DegreeBaselines

/-! ### Section 4.2: Clique-Expansion Centrality (CC) -/
section CliqueExpansionCentrality

private lemma isNonneg_ofMatrix_adjMatrix {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] :
    (ofMatrix (G.adjMatrix ℝ)).IsNonneg := (isNonneg_ofMatrix_iff (G.adjMatrix ℝ)).mpr fun i j ↦ by
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
private lemma digraph_ofMatrix_adjMatrix_adj {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (u v : W) : (ofMatrix (G.adjMatrix ℝ)).digraph.Adj u v ↔ G.Adj u v := by
  rw [digraph_adj]; refine ⟨?_, fun hadj ↦ ⟨![u, v], ?_, ⟨by decide, rfl⟩, 1, le_rfl, rfl⟩⟩
  · rintro ⟨m, hm_ne, ⟨_, rfl⟩, j, hj1, rfl⟩
    rw [ofMatrix_apply, SimpleGraph.adjMatrix_apply] at hm_ne
    rw [show m j = m 1 from congrArg m (Fin.ext (by omega))]
    change G.Adj (m 0) (m 1); by_contra hnot
    exact hm_ne (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  · rw [ofMatrix_apply]; simp [SimpleGraph.adjMatrix_apply, hadj]
private lemma isWeaklyIrreducible_ofMatrix_adjMatrix {W : Type*} {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.Connected) : (ofMatrix (G.adjMatrix ℝ)).IsWeaklyIrreducible := by
  rw [isWeaklyIrreducible_iff_isStronglyConnected_digraph (by decide : 2 ≤ 2)
      (isNonneg_ofMatrix_adjMatrix G), Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro u v; obtain ⟨w⟩ := hG u v; induction w with
  | nil => exact ReflTransGen.refl
  | @cons a b _ hadj _ ih =>
    exact ReflTransGen.head ((digraph_ofMatrix_adjMatrix_adj G a b).mpr hadj) ih
private lemma isEigenvector_ofMatrix_iff {W : Type*} [Fintype W] (M : Matrix W W ℝ) (μ : ℝ)
    (x : W → ℝ) : (ofMatrix M).IsEigenvector μ x ↔ x ≠ 0 ∧ M *ᵥ x = μ • x := by
  rw [isEigenvector_iff, contract_ofMatrix]; simp [powVec_one_exp]
private lemma perronEigenvector_ofMatrix_adjMatrix_props {W : Type*} [Fintype W] [Nonempty W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.Connected) :
    let p := perronEigenvector (by decide : 2 ≤ 2) (ofMatrix (G.adjMatrix ℝ))
    (ofMatrix (G.adjMatrix ℝ)).spectralRadius = G.adjSpectralRadius ∧
      G.adjMatrix ℝ *ᵥ p = G.adjSpectralRadius • p ∧
      ∀ {μ : ℝ} {x : W → ℝ}, x ∈ posOrthant W → G.adjMatrix ℝ *ᵥ x = μ • x →
        μ = G.adjSpectralRadius ∧ ∃ c : ℝ, 0 < c ∧ x = c • p := by
  intro p; have hnn := isNonneg_ofMatrix_adjMatrix G
  have hIrr := isWeaklyIrreducible_ofMatrix_adjMatrix hG
  obtain ⟨vG, hvG_pos, hvG_dot, hvG_eig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  have hvG_sph : vG ∈ unitSphereNonneg 2 W :=
    mem_unitSphereNonneg.mpr ⟨fun i ↦ (hvG_pos i).le, by simpa [dotProduct, sq] using hvG_dot⟩
  have hvG_heig : (ofMatrix (G.adjMatrix ℝ)).IsEigenvector G.adjSpectralRadius vG :=
    (isEigenvector_ofMatrix_iff _ _ _).mpr
      ⟨ne_zero_of_mem_unitSphereNonneg (by decide) hvG_sph, hvG_eig⟩
  have hρ : G.adjSpectralRadius = (ofMatrix (G.adjMatrix ℝ)).spectralRadius :=
    eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (by decide) hnn
      (mem_posOrthant.mpr hvG_pos) hvG_heig
  have hvG_eq : vG = p := eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg
    (by decide : 2 ≤ 2) hnn hIrr hvG_sph (hρ ▸ hvG_heig)
  refine ⟨hρ.symm, hvG_eq ▸ hvG_eig, fun {μ x} hx_pos hx_eig ↦ ?_⟩; obtain ⟨w₀⟩ := ‹Nonempty W›
  have hx_heig : (ofMatrix (G.adjMatrix ℝ)).IsEigenvector μ x := (isEigenvector_ofMatrix_iff _ _ _)
    |>.mpr ⟨fun h0 ↦ ((mem_posOrthant.mp hx_pos) w₀).ne' (congrFun h0 w₀), hx_eig⟩
  exact ⟨(eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (by decide) hnn hx_pos
      hx_heig).trans hρ.symm, exists_pos_smul_perronEigenvector_of_isEigenvector_of_mem_posOrthant
      (by decide : 2 ≤ 2) hnn hIrr hx_pos hx_heig⟩
private lemma perronEigenvector_castOrder {r₁ r₂ : ℕ} {W : Type*} [Fintype W] [Nonempty W]
    (h : r₁ = r₂) (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (A : Hypermatrix r₁ W ℝ) :
    perronEigenvector hr₂ (castOrder h A) = perronEigenvector hr₁ A := by subst h; rfl

/-- Every hyperedge `e ∈ E(H)` induces a clique in `H.primalGraph`. -/
theorem isClique_primalGraph_of_mem {V : Type*} {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) :
    H.primalGraph.IsClique e := fun _ hx _ hy hxy ↦ H.primalGraph_adj.mpr ⟨hxy, e, he, hx, hy⟩

/-- If `H` is a connected spanning hypergraph, its clique expansion `H.primalGraph` is connected. -/
theorem connected_primalGraph_of_isConnected {V : Type*} {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) : H.primalGraph.Connected := by
  obtain ⟨⟨v₀, _⟩, hreach⟩ := (Hypergraph.isConnected_def H).mp hConn
  have _ : Nonempty V := ⟨v₀⟩; refine ⟨fun u v ↦ ?_⟩
  have hrt : ReflTransGen H.Adj u v := (Hypergraph.vertReachable_def H u v |>.mp
    (hreach (hV ▸ Set.mem_univ u) (hV ▸ Set.mem_univ v))).2.2
  induction hrt with
  | refl => exact SimpleGraph.Reachable.refl u
  | @tail b c _ hadj ih =>
    by_cases hbc : b = c; · exact hbc ▸ ih
    exact ih.trans (H.primalGraph_adj.mpr ⟨hbc, hadj⟩).reachable

variable {V : Type*} [Fintype V]

/-- **Clique-expansion Centrality (CC)** (Section 4.2, lines 429–435). -/
noncomputable def cliqueExpansionCentrality [Nonempty V] (H : Hypergraph V) : V → ℝ := by
  classical exact perronEigenvector (by decide : 2 ≤ 2) (ofMatrix (H.primalGraph.adjMatrix ℝ))
lemma cliqueExpansionCentrality_def [Nonempty V] (H : Hypergraph V)
    [DecidableRel H.primalGraph.Adj] : cliqueExpansionCentrality H =
      perronEigenvector (by decide : 2 ≤ 2) (ofMatrix (H.primalGraph.adjMatrix ℝ)) := by
  unfold cliqueExpansionCentrality; congr! 2; ext i j; simp [SimpleGraph.adjMatrix_apply]
theorem cliqueExpansionCentrality_mem_posOrthant [Nonempty V] (H : Hypergraph V) :
    cliqueExpansionCentrality H ∈ posOrthant V := by
  classical rw [cliqueExpansionCentrality_def]; exact perronEigenvector_mem_posOrthant _ _
theorem cliqueExpansionCentrality_mem_unitSphereNonneg [Nonempty V] (H : Hypergraph V) :
    cliqueExpansionCentrality H ∈ unitSphereNonneg 2 V := by
  classical rw [cliqueExpansionCentrality_def]; exact perronEigenvector_mem_unitSphereNonneg _ _
theorem cliqueExpansionCentrality_dotProduct_self [Nonempty V] (H : Hypergraph V) :
    cliqueExpansionCentrality H ⬝ᵥ cliqueExpansionCentrality H = 1 := by
  simpa [dotProduct, sq] using
    (mem_unitSphereNonneg.mp (cliqueExpansionCentrality_mem_unitSphereNonneg H)).2
/-- Spectral radius `ρ(A)` of the clique-expansion graph `H.primalGraph`. -/
noncomputable def cliqueExpansionSpectralRadius (H : Hypergraph V) : ℝ := by
  classical exact H.primalGraph.adjSpectralRadius
lemma cliqueExpansionSpectralRadius_def (H : Hypergraph V) [DecidableRel H.primalGraph.Adj] :
    cliqueExpansionSpectralRadius H = H.primalGraph.adjSpectralRadius := by
  unfold cliqueExpansionSpectralRadius; exact SimpleGraph.adjSpectralRadius_congr _ _
theorem adjSpectralRadius_primalGraph_pos [Nontrivial V] (H : Hypergraph V)
    [DecidableRel H.primalGraph.Adj] (hV : V(H) = Set.univ) (hConn : H.IsConnected) :
    0 < H.primalGraph.adjSpectralRadius := by
  have hG := connected_primalGraph_of_isConnected hV hConn
  rw [← (perronEigenvector_ofMatrix_adjMatrix_props hG).1]
  exact (isWeaklyIrreducible_ofMatrix_adjMatrix hG).spectralRadius_pos (by decide : 2 ≤ 2)
    (isNonneg_ofMatrix_adjMatrix H.primalGraph)
theorem adjMatrix_primalGraph_mulVec_cliqueExpansionCentrality [Nonempty V] (H : Hypergraph V)
    [DecidableRel H.primalGraph.Adj] (hV : V(H) = Set.univ) (hConn : H.IsConnected) :
    H.primalGraph.adjMatrix ℝ *ᵥ cliqueExpansionCentrality H =
      H.primalGraph.adjSpectralRadius • cliqueExpansionCentrality H := by
  rw [cliqueExpansionCentrality_def]; exact (perronEigenvector_ofMatrix_adjMatrix_props
    (connected_primalGraph_of_isConnected hV hConn)).2.1

/-- **Equation (4.4)** (Section 4.2, lines 430–433): `x = (1 / ρ(A)) A x`. -/
theorem cliqueExpansionCentrality_eq_inv_spectralRadius_smul [Nontrivial V] (H : Hypergraph V)
    [DecidableRel H.primalGraph.Adj] (hV : V(H) = Set.univ) (hConn : H.IsConnected) :
    cliqueExpansionCentrality H = (1 / H.primalGraph.adjSpectralRadius) •
      (H.primalGraph.adjMatrix ℝ *ᵥ cliqueExpansionCentrality H) := by
  rw [adjMatrix_primalGraph_mulVec_cliqueExpansionCentrality H hV hConn, smul_smul,
    one_div_mul_cancel (adjSpectralRadius_primalGraph_pos H hV hConn).ne', one_smul]
theorem exists_pos_smul_cliqueExpansionCentrality_of_mulVec [Nonempty V] (H : Hypergraph V)
    [DecidableRel H.primalGraph.Adj] (hV : V(H) = Set.univ) (hConn : H.IsConnected) {μ : ℝ}
    {x : V → ℝ} (hx : x ∈ posOrthant V) (heig : H.primalGraph.adjMatrix ℝ *ᵥ x = μ • x) :
    μ = H.primalGraph.adjSpectralRadius ∧ ∃ c : ℝ, 0 < c ∧ x = c • cliqueExpansionCentrality H := by
  rw [cliqueExpansionCentrality_def]; exact (perronEigenvector_ofMatrix_adjMatrix_props
    (connected_primalGraph_of_isConnected hV hConn)).2.2 hx heig
theorem exists_pos_smul_cliqueExpansionCentrality [Nonempty V] (H : Hypergraph V)
    [DecidableRel H.primalGraph.Adj] (hV : V(H) = Set.univ) (hConn : H.IsConnected) {x : V → ℝ}
    (hx : x ∈ posOrthant V)
    (heig : H.primalGraph.adjMatrix ℝ *ᵥ x = H.primalGraph.adjSpectralRadius • x) :
    ∃ c : ℝ, 0 < c ∧ x = c • cliqueExpansionCentrality H :=
  (exists_pos_smul_cliqueExpansionCentrality_of_mulVec H hV hConn hx heig).2

/-- On any `2`-uniform hypergraph `H`, `cliqueExpansionCentrality H` equals `hec H`. -/
theorem cliqueExpansionCentrality_eq_hec_of_isUniform_two [Nonempty V] {H : Hypergraph V}
    (hU : H.IsUniform 2) : cliqueExpansionCentrality H = hec H := by
  classical
  have hs := lcmOrder_of_isUniform_two hU; have hord : 2 = lcmOrder H + 1 := by omega
  have h2_le : 2 ≤ lcmOrder H + 1 := by omega
  have hcast : castOrder hord (ofMatrix (H.primalGraph.adjMatrix ℝ)) = adjacencyTensor H := by
    funext m; rw [castOrder_apply]
    rcases E(H).eq_empty_or_nonempty with hemp | hE
    · have hno_adj : ¬ H.primalGraph.Adj (m (Fin.cast hord 0)) (m (Fin.cast hord 1)) := by
        rintro ⟨_, e, he, _⟩; exact Set.notMem_empty e (hemp ▸ he)
      have hno_seq : ¬ ∃ e : Finset V, IsHyperedgeIndexSeq H e m := fun ⟨e, he⟩ ↦ Set.notMem_empty
        (e : Set V) (hemp ▸ Hypergraph.mem_edgeFinset.mp ((isHyperedgeIndexSeq_def H e m).mp he).1)
      rw [ofMatrix_apply, SimpleGraph.adjMatrix_apply, adjacencyTensor_eq_zero_of_not_exists
        hno_seq]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hno_adj
    · have hadjT := adjacencyTensor_cast_eq_adjTensor (by decide : 2 ≤ 2) hU hE (m ∘ Fin.cast hord)
      rw [show (m ∘ Fin.cast hord) ∘ Fin.cast hord.symm = m by ext k; simp] at hadjT
      rw [hadjT, ofMatrix_apply, SimpleGraph.adjMatrix_apply, Hypergraph.adjTensor_apply]
      have hiff : Set.range (m ∘ Fin.cast hord) ∈ E(H) ↔
          H.primalGraph.Adj (m (Fin.cast hord 0)) (m (Fin.cast hord 1)) := by
        rw [show Set.range (m ∘ Fin.cast hord) = {m (Fin.cast hord 0), m (Fin.cast hord 1)} by
          ext w; simp [Fin.exists_fin_two, eq_comm], H.primalGraph_adj]
        refine ⟨fun he ↦ ⟨fun h ↦ ?_, _, he, by simp, by simp⟩, fun ⟨hne, f, hfE, h0, h1⟩ ↦ ?_⟩
        · have hnc := hU.ncard_eq he; rw [h, Set.pair_eq_singleton, Set.ncard_singleton] at hnc
          omega
        · have hsub : ({m (Fin.cast hord 0), m (Fin.cast hord 1)} : Set V) ⊆ f := by
            rintro z (rfl | rfl) <;> assumption
          exact Set.eq_of_subset_of_ncard_le hsub
            (by rw [hU.ncard_eq hfE, Set.ncard_pair hne]) (hU.finite_of_mem hfE) ▸ hfE
      simp [hiff]
  rw [cliqueExpansionCentrality_def, hec_def]; simp only [h2_le, ↓reduceDIte]
  rw [← hcast, perronEigenvector_castOrder hord (by decide : 2 ≤ 2) h2_le]
end CliqueExpansionCentrality

/-! ### Section 4.2: Vector Centrality (VC) via the Hypergraph Line Graph -/
section VectorCentrality

/-- If `H` is connected with nonempty edge set and nonempty hyperedges, `H.lineGraph` is
connected. -/
theorem connected_lineGraph_of_isConnected {V : Type*} {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hE : E(H).Nonempty) (hConn : H.IsConnected) :
    H.lineGraph.Connected := by
  classical
  have _ : Nonempty E(H) := hE.to_subtype
  have hstep : ∀ {x y : V}, ReflTransGen H.Adj x y →
      ∀ (f₁ f₂ : E(H)), x ∈ (f₁ : Set V) → y ∈ (f₂ : Set V) → H.lineGraph.Reachable f₁ f₂ := by
    intro x y hpath; induction hpath with
    | refl => exact fun f₁ f₂ hx₁ hx₂ ↦ if hff : f₁ = f₂ then hff ▸ .refl f₁
        else (H.lineGraph_adj.mpr ⟨hff, x, hx₁, hx₂⟩).reachable
    | @tail b c _ hadj ih =>
      rintro f₁ f₂ hx₁ hc₂; obtain ⟨g, hgE, hb, hc⟩ := hadj
      exact (ih f₁ ⟨g, hgE⟩ hx₁ hb).trans (if hmf : (⟨g, hgE⟩ : E(H)) = f₂ then hmf ▸ .refl _
        else (H.lineGraph_adj.mpr ⟨hmf, c, hc, hc₂⟩).reachable)
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  obtain ⟨u, hu⟩ := (Hypergraph.hasNonemptyEdges_def H).mp hne e₁.1 e₁.2
  obtain ⟨v, hv⟩ := (Hypergraph.hasNonemptyEdges_def H).mp hne e₂.1 e₂.2
  exact hstep ((Hypergraph.vertReachable_def H u v).mp (((Hypergraph.isConnected_def H).mp hConn).2
    (H.mem_vertexSet_of_mem_edgeSet e₁.2 hu) (H.mem_vertexSet_of_mem_edgeSet e₂.2 hv))).2.2
    e₁ e₂ hu hv

variable {V : Type*} [Fintype V]

private noncomputable def edgeFinsetEquiv (H : Hypergraph V) : H.edgeFinset ≃ E(H) where
  toFun e := ⟨(e.1 : Set V), Hypergraph.mem_edgeFinset.mp e.2⟩
  invFun s := ⟨(Set.toFinite s.1).toFinset, Hypergraph.mem_edgeFinset.mpr (by simp [s.2])⟩
  left_inv e := Subtype.ext (by simp)
  right_inv s := Subtype.ext (by simp)

/-- **Hyperedge eigenvector centrality** (Section 4.2, lines 422–427) via `H.lineGraph`. -/
noncomputable def hyperedgeCentrality (H : Hypergraph V) (e : Finset V) : ℝ := by
  classical exact if he : (e : Set V) ∈ E(H) then
    let _ : Fintype E(H) := Fintype.ofFinite E(H); let _ : Nonempty E(H) := ⟨⟨(e : Set V), he⟩⟩
    perronEigenvector (by decide : 2 ≤ 2) (ofMatrix (H.lineGraph.adjMatrix ℝ)) ⟨(e : Set V), he⟩
  else 0
lemma hyperedgeCentrality_def (H : Hypergraph V) (e : Finset V) :
    hyperedgeCentrality H e = by
      classical exact if he : (e : Set V) ∈ E(H) then
        let _ : Fintype E(H) := Fintype.ofFinite E(H); let _ : Nonempty E(H) := ⟨⟨(e : Set V), he⟩⟩
        perronEigenvector (by decide : 2 ≤ 2) (ofMatrix (H.lineGraph.adjMatrix ℝ)) ⟨(e : Set V), he⟩
      else 0 := by rfl
theorem hyperedgeCentrality_pos_of_mem {H : Hypergraph V} {e : Finset V} (he : e ∈ H.edgeFinset) :
    0 < hyperedgeCentrality H e := by
  classical
  have heE : (e : Set V) ∈ E(H) := Hypergraph.mem_edgeFinset.mp he
  rw [hyperedgeCentrality_def]; simp only [heE, ↓reduceDIte]
  let _ : Fintype E(H) := Fintype.ofFinite E(H); let _ : Nonempty E(H) := ⟨⟨(e : Set V), heE⟩⟩
  exact (mem_posOrthant.mp (perronEigenvector_mem_posOrthant (by decide : 2 ≤ 2) _)) _

/-- **Distributed hyperedge-to-vertex centrality** `c_{i, e}` (Section 4.2, lines 423–427). -/
noncomputable def distributedEdgeCentrality (H : Hypergraph V) (i : V) (e : Finset V) : ℝ := by
  classical exact if i ∈ e then hyperedgeCentrality H e / (#e : ℝ) else 0
lemma distributedEdgeCentrality_def [DecidableEq V] (H : Hypergraph V) (i : V) (e : Finset V) :
    distributedEdgeCentrality H i e = if i ∈ e then hyperedgeCentrality H e / (#e : ℝ) else 0 := by
  unfold distributedEdgeCentrality; congr!
@[simp] theorem distributedEdgeCentrality_apply [DecidableEq V] (H : Hypergraph V) (i : V)
    (e : Finset V) :
    distributedEdgeCentrality H i e = if i ∈ e then hyperedgeCentrality H e / (#e : ℝ) else 0 :=
  distributedEdgeCentrality_def H i e
theorem distributedEdgeCentrality_of_mem (H : Hypergraph V) {i : V} {e : Finset V} (hi : i ∈ e) :
    distributedEdgeCentrality H i e = hyperedgeCentrality H e / (#e : ℝ) := by
  classical simp [distributedEdgeCentrality_apply, hi]

/-- **Vector Centrality (VC)** (Section 4.2, lines 422–427, `c_i = ∑_{e ∈ E(i)} c_{i,e}`). -/
noncomputable def vectorCentrality (H : Hypergraph V) (i : V) : ℝ :=
  ∑ e ∈ H.incEdgeFinset i, distributedEdgeCentrality H i e
lemma vectorCentrality_def (H : Hypergraph V) :
    vectorCentrality H = fun i ↦ ∑ e ∈ H.incEdgeFinset i, distributedEdgeCentrality H i e := by rfl
@[simp] theorem vectorCentrality_apply (H : Hypergraph V) (i : V) :
    vectorCentrality H i = ∑ e ∈ H.incEdgeFinset i, distributedEdgeCentrality H i e := by rfl
theorem vectorCentrality_eq_sum_incEdgeFinset (H : Hypergraph V) (i : V) :
    vectorCentrality H i = ∑ e ∈ H.incEdgeFinset i, hyperedgeCentrality H e / (#e : ℝ) :=
  Finset.sum_congr rfl fun _ he ↦
    distributedEdgeCentrality_of_mem H (Hypergraph.mem_incEdgeFinset.mp he).2

private lemma exists_smul_and_norm_hyperedgeCentrality {H : Hypergraph V}
    (hLG : H.lineGraph.Connected) {w : Finset V → ℝ} (hw_pos : ∀ e ∈ H.edgeFinset, 0 < w e)
    (heig : ∃ μ : ℝ, ∀ e ∈ H.edgeFinset,
      (by classical exact ∑ f ∈ H.edgeFinset.filter (fun f ↦ f ≠ e ∧ (e ∩ f).Nonempty), w f) =
        μ * w e) : ∃ c : ℝ, 0 < c ∧ (∀ e ∈ H.edgeFinset, hyperedgeCentrality H e = c * w e) ∧
      c ^ 2 * (∑ e ∈ H.edgeFinset, w e ^ 2) = 1 := by
  classical
  let _ : Fintype E(H) := Fintype.ofFinite E(H); let _ : Nonempty E(H) := hLG.nonempty
  obtain ⟨μ, hμ⟩ := heig; let w' : E(H) → ℝ := fun s ↦ w ((edgeFinsetEquiv H).symm s).1
  have hw'_pos : w' ∈ posOrthant E(H) :=
    mem_posOrthant.mpr fun s ↦ hw_pos _ ((edgeFinsetEquiv H).symm s).2
  have hw'_eig : H.lineGraph.adjMatrix ℝ *ᵥ w' = μ • w' := by
    funext s; rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    set e : Finset V := ((edgeFinsetEquiv H).symm s).1
    have he_coe : (e : Set V) = s.1 := by simp [e, edgeFinsetEquiv]
    rw [← hμ e ((edgeFinsetEquiv H).symm s).2]
    refine Finset.sum_bij (fun t _ ↦ ((edgeFinsetEquiv H).symm t).1) (fun t ht ↦ ?_)
      (fun _ _ _ _ h ↦ (edgeFinsetEquiv H).symm.injective (Subtype.ext h))
      (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
    · rcases H.lineGraph_adj.mp ((H.lineGraph.mem_neighborFinset s t).mp ht) with ⟨hst, hinter⟩
      have ht_coe : (((edgeFinsetEquiv H).symm t).1 : Set V) = t.1 := by simp [edgeFinsetEquiv]
      exact Finset.mem_filter.mpr ⟨((edgeFinsetEquiv H).symm t).2,
        fun hfe ↦ hst (Subtype.ext (by rw [← he_coe, ← ht_coe, hfe])),
        Finset.coe_nonempty.mp (by rwa [Finset.coe_inter, he_coe, ht_coe])⟩
    · rcases Finset.mem_filter.mp hf with ⟨hfE, hfe, hinter⟩
      let t : E(H) := edgeFinsetEquiv H ⟨f, hfE⟩
      have hsymm : ((edgeFinsetEquiv H).symm t).1 = f :=
        congrArg Subtype.val ((edgeFinsetEquiv H).symm_apply_apply ⟨f, hfE⟩)
      refine ⟨t, (H.lineGraph.mem_neighborFinset s t).mpr (H.lineGraph_adj.mpr ⟨fun hst ↦ hfe
        (hsymm.symm.trans (congrArg (fun x ↦ ((edgeFinsetEquiv H).symm x).1) hst).symm), ?_⟩),
        hsymm⟩
      rw [← he_coe, show t.1 = (f : Set V) from rfl, ← Finset.coe_inter]
      exact Finset.coe_nonempty.mpr hinter
  obtain ⟨_, d, hd_pos, hw'_eq⟩ :=
    (perronEigenvector_ofMatrix_adjMatrix_props hLG).2.2 hw'_pos hw'_eig
  have h_eq : ∀ e ∈ H.edgeFinset, hyperedgeCentrality H e = d⁻¹ * w e := fun e he ↦ by
    have heE : (e : Set V) ∈ E(H) := Hypergraph.mem_edgeFinset.mp he
    have hval := congrFun hw'_eq ⟨(e : Set V), heE⟩
    have hw'_eval : w' ⟨(e : Set V), heE⟩ = w e := by
      change w ((edgeFinsetEquiv H).symm (edgeFinsetEquiv H ⟨e, he⟩)).1 = w e
      rw [(edgeFinsetEquiv H).symm_apply_apply]
    rw [hw'_eval, Pi.smul_apply, smul_eq_mul] at hval; rw [hyperedgeCentrality_def]
    simp only [heE, ↓reduceDIte]
    change perronEigenvector (by decide : 2 ≤ 2) (ofMatrix (H.lineGraph.adjMatrix ℝ)) _ = _
    rw [hval, inv_mul_cancel_left₀ hd_pos.ne']
  refine ⟨d⁻¹, inv_pos.mpr hd_pos, h_eq, ?_⟩
  have hsum_p : ∑ e ∈ H.edgeFinset, hyperedgeCentrality H e ^ 2 = 1 := by
    rw [← (mem_unitSphereNonneg.mp (perronEigenvector_mem_unitSphereNonneg (by decide : 2 ≤ 2)
      (ofMatrix (H.lineGraph.adjMatrix ℝ)))).2, ← (edgeFinsetEquiv H).sum_comp, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hxE : (x.1 : Set V) ∈ E(H) := Hypergraph.mem_edgeFinset.mp x.2
    rw [hyperedgeCentrality_def]; simp only [hxE, ↓reduceDIte]; rfl
  rw [← hsum_p, Finset.mul_sum]; exact Finset.sum_congr rfl fun e he ↦ by rw [h_eq e he, mul_pow]

/-- Positive scalar uniqueness of `hyperedgeCentrality` on `H.edgeFinset` for connected `H`. -/
theorem eq_smul_hyperedgeCentrality_of_lineGraph_eigenvector {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hE : E(H).Nonempty) (hConn : H.IsConnected) {w : Finset V → ℝ}
    (hw_pos : ∀ e ∈ H.edgeFinset, 0 < w e) (heig : ∃ μ : ℝ, ∀ e ∈ H.edgeFinset,
      (by classical exact ∑ f ∈ H.edgeFinset.filter (fun f ↦ f ≠ e ∧ (e ∩ f).Nonempty), w f) =
        μ * w e) : ∃ c : ℝ, 0 < c ∧ ∀ e ∈ H.edgeFinset, hyperedgeCentrality H e = c * w e := by
  obtain ⟨c, hc, h_eq, _⟩ := exists_smul_and_norm_hyperedgeCentrality
    (connected_lineGraph_of_isConnected hne hE hConn) hw_pos heig
  exact ⟨c, hc, h_eq⟩

/-- When all hyperedges in `H.edgeFinset` pairwise intersect (as in any sunflower/star hypergraph),
`hyperedgeCentrality H` is constant on `H.edgeFinset`, equal to `(#H.edgeFinset : ℝ) ^ (-1 / 2)`. -/
theorem hyperedgeCentrality_eq_of_pairwise_inter_nonempty [DecidableEq V] {H : Hypergraph V}
    (hinter : ∀ e₁ ∈ H.edgeFinset, ∀ e₂ ∈ H.edgeFinset, (e₁ ∩ e₂).Nonempty)
    {e : Finset V} (he : e ∈ H.edgeFinset) :
    hyperedgeCentrality H e = (#H.edgeFinset : ℝ) ^ (-(1 : ℝ) / 2) := by
  classical
  have _ : Nonempty E(H) := ⟨⟨(e : Set V), Hypergraph.mem_edgeFinset.mp he⟩⟩
  have hLG : H.lineGraph.Connected := ⟨fun x y ↦ if hxy : x = y then hxy ▸ .refl x else by
    let ex := (edgeFinsetEquiv H).symm x; let ey := (edgeFinsetEquiv H).symm y
    refine (H.lineGraph_adj.mpr ⟨hxy, ?_⟩).reachable
    rw [← show (ex.1 : Set V) = x.1 by simp [ex, edgeFinsetEquiv],
      ← show (ey.1 : Set V) = y.1 by simp [ey, edgeFinsetEquiv], ← Finset.coe_inter]
    exact Finset.coe_nonempty.mpr (hinter ex.1 ex.2 ey.1 ey.2)⟩
  obtain ⟨c, hc_pos, h_eq, hnorm⟩ := exists_smul_and_norm_hyperedgeCentrality hLG (w := fun _ ↦ 1)
    (fun _ _ ↦ zero_lt_one) ⟨((#H.edgeFinset - 1 : ℕ) : ℝ), fun f hf ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one]; congr 1
      rw [← Finset.card_erase_of_mem hf]; congr 1; ext g; simp only [Finset.mem_filter, mem_erase]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by convert hinter f hf g h.2⟩⟩⟩
  set m : ℝ := (#H.edgeFinset : ℝ); set c₀ : ℝ := m ^ (-(1 : ℝ) / 2)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e, he⟩)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hm_pos _
  have hc₀_sq : c₀ ^ 2 * m = 1 := by
    rw [← Real.rpow_natCast c₀ 2, ← Real.rpow_mul hm_pos.le,
      show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, inv_mul_cancel₀ hm_pos.ne']
  rw [show (∑ _ ∈ H.edgeFinset, (1 : ℝ) ^ 2) = m by simp [m], ← hc₀_sq] at hnorm
  rw [h_eq e he, mul_one, (sq_eq_sq₀ hc_pos.le hc₀_pos.le).mp (mul_right_cancel₀ hm_pos.ne' hnorm)]
theorem hyperedgeCentrality_eq_one_div_sqrt_of_pairwise_inter_nonempty [DecidableEq V]
    {H : Hypergraph V} (hinter : ∀ e₁ ∈ H.edgeFinset, ∀ e₂ ∈ H.edgeFinset, (e₁ ∩ e₂).Nonempty)
    {e : Finset V} (he : e ∈ H.edgeFinset) :
    hyperedgeCentrality H e = 1 / Real.sqrt (#H.edgeFinset : ℝ) := by
  rw [hyperedgeCentrality_eq_of_pairwise_inter_nonempty hinter he, Real.sqrt_eq_rpow,
    show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
theorem vectorCentrality_eq_of_pairwise_inter_nonempty [DecidableEq V] {H : Hypergraph V}
    (hinter : ∀ e₁ ∈ H.edgeFinset, ∀ e₂ ∈ H.edgeFinset, (e₁ ∩ e₂).Nonempty) (i : V) :
    vectorCentrality H i =
      (#H.edgeFinset : ℝ) ^ (-(1 : ℝ) / 2) * ∑ e ∈ H.incEdgeFinset i, 1 / (#e : ℝ) := by
  rw [vectorCentrality_eq_sum_incEdgeFinset, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he ↦ by
    rw [hyperedgeCentrality_eq_of_pairwise_inter_nonempty hinter
      (Hypergraph.mem_edgeFinset.mpr (Hypergraph.mem_incEdgeFinset.mp he).1), div_eq_mul_one_div]
end VectorCentrality

/-! ### Section 4.4: Top-`k` Vertex Sets and Canonical `Finset.jaccardSimilarity` -/
section JaccardTopK
variable {V : Type*}

/-- `IsTopKVertexSet score k S` holds when `#S = k` and every `u ∈ S` scores at least every
`v ∉ S`. -/
def IsTopKVertexSet (score : V → ℝ) (k : ℕ) (S : Finset V) : Prop :=
  #S = k ∧ ∀ u ∈ S, ∀ v ∉ S, score v ≤ score u
lemma isTopKVertexSet_def (score : V → ℝ) (k : ℕ) (S : Finset V) :
    IsTopKVertexSet score k S = (#S = k ∧ ∀ u ∈ S, ∀ v ∉ S, score v ≤ score u) := by rfl
@[simp, grind =] theorem isTopKVertexSet_iff {score : V → ℝ} {k : ℕ} {S : Finset V} :
    IsTopKVertexSet score k S ↔ #S = k ∧ ∀ u ∈ S, ∀ v ∉ S, score v ≤ score u := by rfl
theorem exists_isTopKVertexSet [Fintype V] (score : V → ℝ) {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ S : Finset V, IsTopKVertexSet score k S := by
  classical
  induction k with
  | zero => exact ⟨∅, rfl, fun _ hu ↦ absurd hu (Finset.notMem_empty _)⟩
  | succ k ih =>
    obtain ⟨S₀, hcard₀, htop₀⟩ := ih (by omega)
    have hne : (Finset.univ \ S₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard₀]; omega
    obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image (Finset.univ \ S₀) score hne
    have hw_notMem : w ∉ S₀ := (Finset.mem_sdiff.mp hw_mem).2
    refine ⟨insert w S₀, by rw [Finset.card_insert_of_notMem hw_notMem, hcard₀], fun u hu v hv ↦ ?_⟩
    have hv_notMem : v ∉ S₀ := fun hv0 ↦ hv (Finset.mem_insert_of_mem hv0)
    rcases Finset.mem_insert.mp hu with rfl | hu0
    · exact hw_max v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_notMem⟩)
    · exact htop₀ u hu0 v hv_notMem
theorem eq_of_isTopKVertexSet_of_strict {score : V → ℝ} {k : ℕ} {S T : Finset V}
    (hcard : #S = k) (hstrict : ∀ u ∈ S, ∀ v ∉ S, score v < score u)
    (hT : IsTopKVertexSet score k T) : T = S := by
  classical
  rcases isTopKVertexSet_iff.mp hT with ⟨hcardT, htopT⟩; by_contra hne
  obtain ⟨v, hvT, hvS⟩ := Finset.not_subset.mp fun h ↦
    hne (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨u, huS, huT⟩ := Finset.not_subset.mp fun h ↦
    hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  exact not_lt_of_ge (htopT v hvT u huT) (hstrict u huS v hvS)
theorem isTopKVertexSet_iff_eq_of_strict {score : V → ℝ} {k : ℕ} {S T : Finset V}
    (hcard : #S = k) (hstrict : ∀ u ∈ S, ∀ v ∉ S, score v < score u) :
    IsTopKVertexSet score k T ↔ T = S :=
  ⟨eq_of_isTopKVertexSet_of_strict hcard hstrict,
    fun h ↦ h ▸ ⟨hcard, fun u hu v hv ↦ (hstrict u hu v hv).le⟩⟩
theorem jaccardSimilarity_topK_bounds [DecidableEq V] (A B : Finset V) :
    0 ≤ Finset.jaccardSimilarity A B ∧ Finset.jaccardSimilarity A B ≤ 1 :=
  ⟨Finset.jaccardSimilarity_nonneg A B, Finset.jaccardSimilarity_le_one A B⟩
private lemma jaccardSimilarity_topK_eq_div_union [DecidableEq V] {A B : Finset V}
    (h : (A ∪ B).Nonempty) : Finset.jaccardSimilarity A B = (#(A ∩ B) : ℝ) / (#(A ∪ B) : ℝ) :=
  Finset.jaccardSimilarity_eq_div_union h
private lemma jaccardSimilarity_topK_eq_one_iff [DecidableEq V] {A B : Finset V} :
    Finset.jaccardSimilarity A B = 1 ↔ A = B := Finset.jaccardSimilarity_eq_one_iff
end JaccardTopK

/-! ### Sharpness of Connectivity in Theorems 3.5 and 3.6 -/
section DisconnectedSharpness

/-- Disconnected `2`-uniform hypergraph on `Fin 4` with disjoint edges `{0, 1}` and `{2, 3}`. -/
def disconnectedPairHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {(({0, 1} : Finset (Fin 4)) : Set (Fin 4)), (({2, 3} : Finset (Fin 4)) : Set (Fin 4))}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
@[simp] theorem disconnectedPairHypergraph_vertexSet :
    V(disconnectedPairHypergraph) = Set.univ := by rfl
theorem disconnectedPairHypergraph_edgeFinset :
    disconnectedPairHypergraph.edgeFinset = {{0, 1}, {2, 3}} := by
  ext e; simp [Hypergraph.mem_edgeFinset, show E(disconnectedPairHypergraph) =
    {(({0, 1} : Finset (Fin 4)) : Set (Fin 4)), (({2, 3} : Finset (Fin 4)) : Set (Fin 4))} from rfl]
theorem disconnectedPairHypergraph_isUniform_two : disconnectedPairHypergraph.IsUniform 2 := by
  rw [Hypergraph.isUniform_def]
  rintro f (rfl | rfl) <;> exact ⟨Set.toFinite _, by rw [Set.ncard_coe_finset]; decide⟩
theorem disconnectedPairHypergraph_two_le_ncard :
    ∀ f ∈ E(disconnectedPairHypergraph), 2 ≤ f.ncard :=
  fun f hf ↦ by rw [disconnectedPairHypergraph_isUniform_two.ncard_eq hf]
theorem not_isConnected_disconnectedPairHypergraph : ¬ disconnectedPairHypergraph.IsConnected := by
  rw [Hypergraph.isConnected_iff_forall_cut disconnectedPairHypergraph_vertexSet]; push Not
  refine ⟨(({0, 1} : Finset (Fin 4)) : Set (Fin 4)), ⟨0, by simp⟩, fun huniv ↦
    absurd (Finset.mem_coe.mp (huniv ▸ Set.mem_univ (2 : Fin 4))) (by decide), ?_⟩
  rintro e (rfl | rfl) ⟨x, hx, hxI⟩ _ hy
  · exact hy
  · exfalso; revert hx hxI; rw [Finset.mem_coe, Finset.mem_coe]; revert x; decide
theorem not_isWeaklyIrreducible_adjacencyTensor_disconnectedPairHypergraph :
    ¬ (adjacencyTensor disconnectedPairHypergraph).IsWeaklyIrreducible := by
  rw [isWeaklyIrreducible_adjacencyTensor_iff disconnectedPairHypergraph_vertexSet
    disconnectedPairHypergraph_two_le_ncard]
  exact not_isConnected_disconnectedPairHypergraph

private lemma contract_disconnectedPairHypergraph_pairVec (a b : ℝ) :
    contract (adjacencyTensor disconnectedPairHypergraph) ![a, a, b, b] = ![a, a, b, b] := by
  have hs := lcmOrder_of_isUniform_two disconnectedPairHypergraph_isUniform_two
  have hinc : ∀ j : Fin 4, disconnectedPairHypergraph.incEdgeFinset j =
      if j = 0 ∨ j = 1 then ({{0, 1}} : Finset (Finset (Fin 4))) else {{2, 3}} := fun j ↦ by
    ext e; rw [Hypergraph.mem_incEdgeFinset, ← Hypergraph.mem_edgeFinset,
      disconnectedPairHypergraph_edgeFinset]; revert j e; decide
  funext i; rw [contract_adjacencyTensor_eq_sum_incEdgeFinset
    disconnectedPairHypergraph_two_le_ncard, hinc i, hs]
  fin_cases i <;> simp [edgeComplementProd_def,
    show ({0, 1} : Finset (Fin 4)).erase 0 = {1} by decide,
    show ({0, 1} : Finset (Fin 4)).erase 1 = {0} by decide,
    show ({2, 3} : Finset (Fin 4)).erase 2 = {3} by decide,
    show ({2, 3} : Finset (Fin 4)).erase 3 = {2} by decide]
theorem satisfiesLiftedCentralityEq_disconnectedPairHypergraph_pairVec {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : ![a, a, b, b] ∈ posOrthant (Fin 4) ∧
      (adjacencyTensor disconnectedPairHypergraph).IsEigenvector 1 ![a, a, b, b] ∧
      SatisfiesLiftedCentralityEq disconnectedPairHypergraph 1 ![a, a, b, b] := by
  have hpos : ![a, a, b, b] ∈ posOrthant (Fin 4) :=
    mem_posOrthant.mpr fun i ↦ by fin_cases i <;> simp [ha, hb]
  have hne : (![a, a, b, b] : Fin 4 → ℝ) ≠ 0 := fun h0 ↦ ha.ne' (congrFun h0 0)
  have hs := lcmOrder_of_isUniform_two disconnectedPairHypergraph_isUniform_two
  have heig : (adjacencyTensor disconnectedPairHypergraph).IsEigenvector 1 ![a, a, b, b] :=
    (isEigenvector_iff _ _ _).mpr ⟨hne, by rw [contract_disconnectedPairHypergraph_pairVec, hs,
      Nat.add_sub_cancel, powVec_one_exp, one_smul]⟩
  exact ⟨hpos, heig, (satisfiesLiftedCentralityEq_iff_isEigenvector
    disconnectedPairHypergraph_two_le_ncard one_ne_zero hne).mpr heig⟩
theorem spectralRadius_adjacencyTensor_disconnectedPairHypergraph :
    (adjacencyTensor disconnectedPairHypergraph).spectralRadius = 1 := by
  obtain ⟨hpos, heig, _⟩ :=
    satisfiesLiftedCentralityEq_disconnectedPairHypergraph_pairVec zero_lt_one zero_lt_one
  exact (eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (Nat.succ_pos _)
    (isNonneg_adjacencyTensor disconnectedPairHypergraph) hpos heig).symm

/-- **Sharpness of connectivity in Theorem 3.6**: on `disconnectedPairHypergraph`,
`ρ(𝒜_H) = 1`, yet for any `0 < a`, `0 < b` with `a ≠ b`, both `![a, a, b, b]` and `![1, 1, 1, 1]`
lie in `posOrthant (Fin 4)` and solve `SatisfiesLiftedCentralityEq` at `λ = ρ(𝒜_H) = 1` without
being scalar multiples of one another. -/
theorem disconnectedPairHypergraph_nonproportional_pos_solutions {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) :
    ![a, a, b, b] ∈ posOrthant (Fin 4) ∧ ![(1 : ℝ), 1, 1, 1] ∈ posOrthant (Fin 4) ∧
      SatisfiesLiftedCentralityEq disconnectedPairHypergraph
        (adjacencyTensor disconnectedPairHypergraph).spectralRadius ![a, a, b, b] ∧
      SatisfiesLiftedCentralityEq disconnectedPairHypergraph
        (adjacencyTensor disconnectedPairHypergraph).spectralRadius ![(1 : ℝ), 1, 1, 1] ∧
      ¬ (∃ c : ℝ, ![a, a, b, b] = c • ![(1 : ℝ), 1, 1, 1]) ∧
      ¬ (∃ c : ℝ, ![(1 : ℝ), 1, 1, 1] = c • ![a, a, b, b]) := by
  rw [spectralRadius_adjacencyTensor_disconnectedPairHypergraph]
  obtain ⟨hpos_ab, _, heq_ab⟩ :=
    satisfiesLiftedCentralityEq_disconnectedPairHypergraph_pairVec ha hb
  obtain ⟨hpos_1, _, heq_1⟩ :=
    satisfiesLiftedCentralityEq_disconnectedPairHypergraph_pairVec zero_lt_one zero_lt_one
  refine ⟨hpos_ab, hpos_1, heq_ab, heq_1, fun ⟨c, hc⟩ ↦ hab
    ((by simpa using congrFun hc 0 : a = c).trans (by simpa using congrFun hc 2 : b = c).symm),
    fun ⟨c, hc⟩ ↦ ?_⟩
  have h0 : 1 = c * a := by simpa using congrFun hc 0
  exact hab (mul_left_cancel₀ (fun h ↦ by simp [h] at h0) (h0.symm.trans
    (by simpa using congrFun hc 2 : 1 = c * b)))
end DisconnectedSharpness

end Papers.arxiv_2604_19466
