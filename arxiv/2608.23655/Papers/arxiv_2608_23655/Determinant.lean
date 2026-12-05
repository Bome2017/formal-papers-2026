module

public import Papers.arxiv_2608_23655.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Tushar Parab, Tarkeshwar Singh,
   Mukesh Kumar Nagar, "On Spectra of $\mathbb{T}$-Gain Digraphs", arXiv:2608.23655,
   https://arxiv.org/abs/2608.23655. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Sachs Determinant Formula and Spectral Balance Characterizations

This module formalizes Theorems 2.4–2.7, Corollary 2.5, and Example 2.8 from Section 2 of
*"On Spectra of $\mathbb{T}$-Gain Digraphs"* (`arXiv:2608.23655`):

- Elementary subdigraphs $\mathcal{E}_k(D)$ and $\mathcal{E}_n(D)$ (`spanningElemSubdigraphs`,
  `elemSubdigraphs`, `elemCycleCount`, `elemSubdigraphGain`, `subdigraphElemGain`, `sachsCoeff`).
- **Theorem 2.4 (`thm:sachs-det`)**: Sachs determinant expansion
  $\det(A(\Phi)) =
  \sum_{\mathsf{E} \in \mathcal{E}_n(D)} (-1)^{n - c(\mathsf{E})} \varphi(\mathsf{E})$.
- **Corollary 2.5 (`cor:sachs-charpoly`)**: Characteristic polynomial coefficient formula
  $\det(\lambda I - A(\Phi)) = \sum_{k=0}^n a_k(\Phi)\,\lambda^{n-k}$ (together with the
  counterexample `cor25_sign_counterexample` to the spurious $(-1)^k$ factor in line 199).
- **Theorem 2.6 (`thm:main1`)**: $\Phi$ is cycle balanced iff $A(\Phi)$ is cospectral with $A(D)$.
- **Theorem 2.7 (`thm:main2`)**: For strongly connected $D$, cycle balance $\iff$
  $\Phi \sim (D, \mathbf{1})$ (potential function) $\iff$ $A(\Phi)$ is cospectral with $A(D)$.
- **Example 2.8 (`ex:diamond`)**: 4-vertex diamond DAG counterexample showing strong connectivity
  cannot be dropped from Theorem 2.7.
-/

@[expose] public section

open Finset Function Complex Polynomial
open scoped Matrix

namespace Papers.arxiv_2608_23655

section ElementarySubdigraphs

variable {V : Type*}

/-- Spanning elementary subdigraphs $\mathcal{E}_n(D)$ of a finite digraph $D$:
permutations `σ : Equiv.Perm V` forming a directed 1-factor `D.IsOneFactor σ`. -/
noncomputable def spanningElemSubdigraphs [Fintype V] (D : Digraph V) :
    Finset (Equiv.Perm V) := by
  classical exact Finset.univ.filter fun σ : Equiv.Perm V ↦ D.IsOneFactor σ

theorem spanningElemSubdigraphs_def [Fintype V] (D : Digraph V) :
    spanningElemSubdigraphs D =
      by classical exact Finset.univ.filter fun σ : Equiv.Perm V ↦ D.IsOneFactor σ :=
  rfl

@[simp]
theorem mem_spanningElemSubdigraphs_iff [Fintype V] {D : Digraph V} {σ : Equiv.Perm V} :
    σ ∈ spanningElemSubdigraphs D ↔ D.IsOneFactor σ := by
  classical simp [spanningElemSubdigraphs]

/-- Number of disjoint directed cycles $c(\mathsf{E})$ of an elementary subdigraph represented
by `σ : Equiv.Perm S`. -/
noncomputable def elemCycleCount {S : Type*} (σ : Equiv.Perm S) : ℕ :=
  TauCeti.orbitCount σ

theorem elemCycleCount_def {S : Type*} (σ : Equiv.Perm S) :
    elemCycleCount σ = TauCeti.orbitCount σ := rfl

theorem elemCycleCount_eq_permCycleCount {S : Type*} [Fintype S] (σ : Equiv.Perm S) :
    elemCycleCount σ = Digraph.permCycleCount σ := by
  rw [elemCycleCount, TauCeti.orbitCount_def, Digraph.permCycleCount_def]
  let T : Set (Set S) := {s : Set S | ∃ v : S, s = {w : S | σ.SameCycle v w}}
  let f : Quotient (Equiv.Perm.SameCycle.setoid σ) → Set S :=
    fun q ↦ Quotient.liftOn q (fun v ↦ {w : S | σ.SameCycle v w}) fun a b hab ↦ by
      ext w
      exact ⟨fun haw ↦ Equiv.Perm.SameCycle.trans hab.symm haw,
        fun hbw ↦ Equiv.Perm.SameCycle.trans hab hbw⟩
  have heq : T = Set.range f := by
    ext s
    simp only [T, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨Quotient.mk _ v, rfl⟩
    · rintro ⟨q, rfl⟩
      exact Quotient.inductionOn q fun v ↦ ⟨v, rfl⟩
  have hinj : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h a =>
      induction q₂ using Quotient.inductionOn with
      | h b =>
        dsimp only [f] at hq
        simp only [Quotient.liftOn_mk] at hq
        have hb : b ∈ ({w : S | σ.SameCycle b w} : Set S) := .rfl
        rw [← hq] at hb
        exact Quotient.sound hb
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = T.ncard
  rw [heq, Set.ncard_range_of_injective hinj]

/-- Gain $\varphi(\mathsf{E}) = \prod_{C \in \mathcal{C}(\mathsf{E})} \varphi(C) \in \mathbb{T}$
of a spanning elementary subdigraph `σ`, equal to $\prod_{v \in V} \varphi(v, \sigma v)$. -/
noncomputable def elemSubdigraphGain [Fintype V] (Φ : TGainDigraph V) (σ : Equiv.Perm V) :
    Circle :=
  ∏ v : V, Φ.gain v (σ v)

theorem elemSubdigraphGain_def [Fintype V] (Φ : TGainDigraph V) (σ : Equiv.Perm V) :
    elemSubdigraphGain Φ σ = ∏ v : V, Φ.gain v (σ v) := rfl

/-- Elementary subdigraphs $\mathcal{E}_k(D)$ of `D` covering exactly `k` vertices: pairs `(S, σ)`
where `S ⊆ Finset.univ` has cardinality `k` and `σ : Equiv.Perm S` is a 1-factor of `D.induce S`. -/
noncomputable def elemSubdigraphs [Fintype V] (D : Digraph V) (k : ℕ) :
    Finset (Σ S : Finset V, Equiv.Perm S) := by
  classical
  exact (Finset.univ.powersetCard k).sigma fun S ↦
    Finset.univ.filter fun σ : Equiv.Perm S ↦ (D.induce (S : Set V)).IsOneFactor σ

theorem elemSubdigraphs_def [Fintype V] (D : Digraph V) (k : ℕ) :
    elemSubdigraphs D k =
      by
        classical
        exact (Finset.univ.powersetCard k).sigma fun S ↦
          Finset.univ.filter fun σ : Equiv.Perm S ↦ (D.induce (S : Set V)).IsOneFactor σ :=
  rfl

@[simp]
theorem mem_elemSubdigraphs_iff [Fintype V] {D : Digraph V} {k : ℕ}
    {E : Σ S : Finset V, Equiv.Perm S} :
    E ∈ elemSubdigraphs D k ↔ E.1.card = k ∧ (D.induce (E.1 : Set V)).IsOneFactor E.2 := by
  classical
  simp [elemSubdigraphs, Finset.mem_powersetCard]

/-- Gain $\varphi(\mathsf{E})$ of an elementary subdigraph `E = (S, σ)` covering `S`. -/
noncomputable def subdigraphElemGain (Φ : TGainDigraph V) (E : Σ S : Finset V, Equiv.Perm S) :
    Circle :=
  ∏ v : E.1, Φ.gain v.1 (E.2 v).1

theorem subdigraphElemGain_def (Φ : TGainDigraph V) (E : Σ S : Finset V, Equiv.Perm S) :
    subdigraphElemGain Φ E = ∏ v : E.1, Φ.gain v.1 (E.2 v).1 := rfl

private theorem prod_list_range_map {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ih, Finset.prod_range_succ]

private theorem list_range_succ_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    conv_lhs => rw [List.range_succ, ih, List.cons_append]
    conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]

/-- Along any single cycle list `Digraph.permCycleList σ v`, `cycleGain` equals the list product
of `φ w (σ w)` over `w` in `Digraph.permCycleList σ v`. -/
private theorem cycleGain_permCycleList_eq_list_prod [Finite V] (Φ : TGainDigraph V)
    (σ : Equiv.Perm V) (v : V) :
    cycleGain Φ (Digraph.permCycleList σ v) =
      ((Digraph.permCycleList σ v).map fun w ↦ Φ.gain w (σ w)).prod := by
  set p := Function.minimalPeriod σ v
  have hne_nil : Digraph.permCycleList σ v ≠ [] := by
    have hmem : v ∈ Digraph.permCycleList σ v :=
      (Digraph.mem_permCycleList_iff_sameCycle σ v v).mpr .rfl
    exact List.ne_nil_of_mem hmem
  have hp : 0 < p := by
    calc 0 < (Digraph.permCycleList σ v).length := List.length_pos_of_ne_nil hne_nil
      _ = p := Digraph.permCycleList_length σ v
  have hshift : ∀ k (x : V),
      (List.range (k + 1)).map (fun i ↦ (σ^[i]) x) =
        x :: (List.range k).map (fun i ↦ (σ^[i]) (σ x)) := by
    intro k x
    rw [list_range_succ_cons, List.map_cons, Function.iterate_zero_apply, List.map_map]
    congr 1
  have haux : ∀ (n : ℕ) (a : V),
      listGain Φ.gain ((List.range (n + 1)).map fun i ↦ (σ^[i]) a) =
        ∏ i ∈ Finset.range n, Φ.gain ((σ^[i]) a) (σ ((σ^[i]) a)) := by
    intro n
    induction n with
    | zero =>
      intro a
      simp [listGain_singleton]
    | succ m ih =>
      intro a
      rw [hshift (m + 1) a, hshift m (σ a), listGain_cons_cons, ← hshift m (σ a), ih (σ a),
        Finset.prod_range_succ', mul_comm]
      simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]
  have hcyc_eq : cycleGain Φ (Digraph.permCycleList σ v) =
      listGain Φ.gain ((List.range (p + 1)).map fun i ↦ (σ^[i]) v) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hcons : Digraph.permCycleList σ v =
        v :: ((List.range m).map fun i ↦ (σ^[i]) (σ v)) := by
      dsimp only [p] at hm
      rw [Digraph.permCycleList_def, hm, hshift m v]
    rw [hcons, cycleGain_cons, ← hcons, Digraph.permCycleList_def, List.range_succ,
      List.map_append, List.map_singleton]
    have hper : (σ^[p]) v = v := Function.iterate_minimalPeriod
    rw [hper]
  rw [hcyc_eq, haux p v, Digraph.permCycleList_def, List.map_map, prod_list_range_map]
  rfl

/-- Gain of an elementary subdigraph `σ` equals the product of cycle gains over its orbits. -/
theorem elemSubdigraphGain_eq_prod_cycleGain [Fintype V] (Φ : TGainDigraph V)
    (σ : Equiv.Perm V) :
    elemSubdigraphGain Φ σ =
      let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
      ∏ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
        cycleGain Φ (Digraph.permCycleList σ (Quotient.out q)) := by
  classical
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  have hpart :
      (Finset.univ : Finset V) =
        Finset.univ.biUnion fun q : Quotient (Equiv.Perm.SameCycle.setoid σ) ↦
          (Digraph.permCycleList σ (Quotient.out q)).toFinset := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, List.mem_toFinset,
      Digraph.mem_permCycleList_iff_sameCycle, true_iff]
    refine ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) v, ?_⟩
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) v))
  rw [elemSubdigraphGain]
  nth_rw 1 [hpart]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [List.prod_toFinset _ (Digraph.permCycleList_nodup σ (Quotient.out q))]
    exact (cycleGain_permCycleList_eq_list_prod Φ σ (Quotient.out q)).symm
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [List.mem_toFinset, Digraph.mem_permCycleList_iff_sameCycle] at hw₁ hw₂
    have hq₁ : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) w = q₁ := by
      rw [← Quotient.out_eq q₁]
      exact Quotient.sound hw₁.symm
    have hq₂ : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) w = q₂ := by
      rw [← Quotient.out_eq q₂]
      exact Quotient.sound hw₂.symm
    exact hne (hq₁.symm.trans hq₂)

/-- If `Φ` is cycle balanced and `σ` is a spanning 1-factor of `Φ.digraph`, then
`elemSubdigraphGain Φ σ = 1`. -/
theorem IsCycleBalanced.elemSubdigraphGain_eq_one [Fintype V] {Φ : TGainDigraph V}
    (hbal : IsCycleBalanced Φ) {σ : Equiv.Perm V} (hσ : Φ.digraph.IsOneFactor σ) :
    elemSubdigraphGain Φ σ = 1 := by
  classical
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  rw [elemSubdigraphGain_eq_prod_cycleGain]
  refine Finset.prod_eq_one fun q _ ↦ ?_
  exact hbal _ (hσ.isDirectedCycle_permCycleList (Quotient.out q))

/-- Induced `TGainDigraph` on a vertex subset `S : Finset V`. -/
noncomputable def induceTGain (Φ : TGainDigraph V) (S : Finset V) : TGainDigraph S :=
  TGainDigraph.ofFun (Φ.digraph.induce (S : Set V)) (Φ.loopless.induce (S : Set V))
    (fun u v ↦ Φ.gain u.1 v.1)

theorem induceTGain_def (Φ : TGainDigraph V) (S : Finset V) :
    induceTGain Φ S =
      TGainDigraph.ofFun (Φ.digraph.induce (S : Set V)) (Φ.loopless.induce (S : Set V))
        (fun u v ↦ Φ.gain u.1 v.1) :=
  rfl

@[simp]
theorem induceTGain_digraph (Φ : TGainDigraph V) (S : Finset V) :
    (induceTGain Φ S).digraph = Φ.digraph.induce (S : Set V) := rfl

@[simp]
theorem induceTGain_gain_of_adj {Φ : TGainDigraph V} {S : Finset V} {u v : S}
    (h : Φ.digraph.Adj u.1 v.1) : (induceTGain Φ S).gain u v = Φ.gain u.1 v.1 :=
  TGainDigraph.ofFun_gain_of_adj (Φ.loopless.induce (S : Set V)) (fun a b ↦ Φ.gain a.1 b.1)
    (Digraph.induce_adj.mpr h)

theorem induceTGain_isCycleBalanced {Φ : TGainDigraph V} (hbal : IsCycleBalanced Φ)
    (S : Finset V) : IsCycleBalanced (induceTGain Φ S) := by
  intro C hC
  have hmap : Φ.digraph.IsDirectedCycle (C.map Subtype.val) := by
    refine ⟨fun h ↦ hC.ne_nil (List.map_eq_nil_iff.mp h), hC.nodup.map Subtype.val_injective,
      ?_, ?_⟩
    · rw [List.isChain_map]
      exact hC.isChain.imp fun _ _ h ↦ Digraph.induce_adj.mp h
    · rw [List.getLast_map, List.head_map]
      exact Digraph.induce_adj.mp hC.adj_getLast_head
  have hcg := hbal (C.map Subtype.val) hmap
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a rest =>
    have hch : ((a :: rest) ++ [a]).IsChain (induceTGain Φ S).digraph.Adj :=
      isChain_append_head_of_isDirectedCycle hC
    have heq_fn : listGain (induceTGain Φ S).gain ((a :: rest) ++ [a]) =
        listGain (fun x y ↦ Φ.gain x.1 y.1) ((a :: rest) ++ [a]) :=
      listGain_congr hch fun _ _ h ↦
        TGainDigraph.ofFun_gain_of_adj (Φ.loopless.induce (S : Set V)) _ h
    have hmap2 : (a :: rest).map Subtype.val ++ [a.1] =
        ((a :: rest) ++ [a]).map Subtype.val := by simp
    have heq : cycleGain (induceTGain Φ S) (a :: rest) =
        cycleGain Φ ((a :: rest).map Subtype.val) := by
      rw [cycleGain_cons, List.map_cons, cycleGain_cons, heq_fn, ← List.map_cons, hmap2]
      suffices ∀ (L : List S),
          listGain (fun x y ↦ Φ.gain x.1 y.1) L = listGain Φ.gain (L.map Subtype.val) from
        this ((a :: rest) ++ [a])
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys =>
          simp only [List.map_cons, listGain_cons_cons] at ih ⊢
          rw [ih]
    rw [heq]
    exact hcg

/-- If `Φ` is cycle balanced and `(S, σ) ∈ elemSubdigraphs Φ.digraph k`, then
`subdigraphElemGain Φ ⟨S, σ⟩ = 1`. -/
theorem IsCycleBalanced.subdigraphElemGain_eq_one [Fintype V] {Φ : TGainDigraph V}
    (hbal : IsCycleBalanced Φ) {k : ℕ} {E : Σ S : Finset V, Equiv.Perm S}
    (hE : E ∈ elemSubdigraphs Φ.digraph k) :
    subdigraphElemGain Φ E = 1 := by
  classical
  have h1f : (Φ.digraph.induce (E.1 : Set V)).IsOneFactor E.2 :=
    (mem_elemSubdigraphs_iff.mp hE).2
  have heq : subdigraphElemGain Φ E = elemSubdigraphGain (induceTGain Φ E.1) E.2 := by
    rw [subdigraphElemGain, elemSubdigraphGain]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    exact (induceTGain_gain_of_adj (Digraph.induce_adj.mp (h1f v))).symm
  rw [heq]
  exact (induceTGain_isCycleBalanced hbal E.1).elemSubdigraphGain_eq_one h1f

end ElementarySubdigraphs

section DeterminantAndCharpoly

/-- Construct the closed `ArrowWalk` corresponding to traversing a directed cycle `C` once from
its head back to itself, with length `C.length` and `arrowWalkGain` equal to `cycleGain Φ C`. -/
private theorem exists_closed_arrowWalk_of_isDirectedCycle {V : Type*} (Φ : TGainDigraph V)
    {C : List V} (hC : Φ.digraph.IsDirectedCycle C) :
    ∃ (v₀ : V) (w : TauCeti.ArrowWalk Φ.digraph.AdjHom v₀ v₀),
      w.length = C.length ∧ arrowWalkGain Φ w = cycleGain Φ C := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons v₀ rest =>
    have hch : ((v₀ :: rest) ++ [v₀]).IsChain Φ.digraph.Adj :=
      isChain_append_head_of_isDirectedCycle hC
    have hhead : ((v₀ :: rest) ++ [v₀]).head? = some v₀ := rfl
    have hlast_aux : ∀ (a : V) (L : List V), (a :: L ++ [v₀]).getLast? = some v₀ := by
      intro a L
      induction L generalizing a with
      | nil => rfl
      | cons b t ih => exact ih b
    have hlast : ((v₀ :: rest) ++ [v₀]).getLast? = some v₀ := hlast_aux v₀ rest
    let l : {l : List V // l.IsChain Φ.digraph.Adj ∧ l.head? = some v₀ ∧ l.getLast? = some v₀} :=
      ⟨(v₀ :: rest) ++ [v₀], hch, hhead, hlast⟩
    let w := (Φ.digraph.arrowWalkEquiv v₀ v₀).symm l
    have hverts : w.vertices = (v₀ :: rest) ++ [v₀] :=
      Φ.digraph.vertices_arrowWalkEquiv_symm_apply l
    have hlen : w.length = (v₀ :: rest).length := by
      have hvlen : w.vertices.length = w.length + 1 :=
        @Quiver.Path.vertices_length V ⟨Φ.digraph.AdjHom⟩ v₀ v₀ w
      rw [hverts] at hvlen
      simp only [List.length_append, List.length_cons, List.length_nil] at hvlen
      simp only [List.length_cons]
      omega
    have hgain : arrowWalkGain Φ w = cycleGain Φ (v₀ :: rest) := by
      rw [← listGain_vertices_eq_arrowWalkGain Φ w, hverts, cycleGain_cons]
    exact ⟨v₀, w, hlen, hgain⟩

/-- **Theorem 2.4 (`thm:sachs-det`)**: Sachs-type determinant expansion
$$\det(A(\Phi)) = \sum_{\mathsf{E} \in \mathcal{E}_n(D)}
  (-1)^{n - c(\mathsf{E})} \varphi(\mathsf{E}).$$ -/
theorem det_gainAdjMatrix_eq_sum_elemSubdigraph {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) :
    (gainAdjMatrix Φ).det =
      ∑ σ ∈ spanningElemSubdigraphs Φ.digraph,
        (-1 : ℂ) ^ (Fintype.card V - elemCycleCount σ) * (elemSubdigraphGain Φ σ : ℂ) := by
  classical
  rw [Matrix.det_apply]
  have hinv_sum :
      (∑ σ : Equiv.Perm V, Equiv.Perm.sign σ • ∏ i : V, gainAdjMatrix Φ (σ i) i) =
        ∑ σ : Equiv.Perm V,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : V, gainAdjMatrix Φ i (σ i) := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm V)) _ _ fun σ ↦ ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
    simp
  rw [hinv_sum]
  have hterm : ∀ σ : Equiv.Perm V,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : V, gainAdjMatrix Φ i (σ i) =
        if Φ.digraph.IsOneFactor σ then
          (-1 : ℂ) ^ (Fintype.card V - elemCycleCount σ) * (elemSubdigraphGain Φ σ : ℂ)
        else 0 := by
    intro σ
    by_cases hσ : Φ.digraph.IsOneFactor σ
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hσ hn)]
      have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) =
          (-1 : ℂ) ^ (Fintype.card V - elemCycleCount σ) := by
        rw [elemCycleCount, Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount]
        push_cast
        rfl
      have hprod : ∏ i : V, gainAdjMatrix Φ i (σ i) = (elemSubdigraphGain Φ σ : ℂ) := by
        rw [elemSubdigraphGain]
        change ∏ i : V, gainAdjMatrix Φ i (σ i) = Circle.coeHom (∏ v : V, Φ.gain v (σ v))
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact gainAdjMatrix_apply_of_adj (hσ i)
      rw [hsign, hprod]
    · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hσ)]
      have hex : ∃ i : V, ¬ Φ.digraph.Adj i (σ i) := by
        by_contra hall
        push Not at hall
        exact hσ hall
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : ∏ i : V, gainAdjMatrix Φ i (σ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (gainAdjMatrix_apply_of_not_adj hi₀)
      rw [hzero, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext σ
  simp [spanningElemSubdigraphs]

/-- Sachs coefficient $a_k(\Phi)$ appearing in Corollary 2.5 (`cor:sachs-charpoly`):
$a_0(\Phi) = 1$ and $a_k(\Phi) = \sum_{\mathsf{E} \in \mathcal{E}_k(D)} (-1)^{c(\mathsf{E})}
\varphi(\mathsf{E})$ for $k \ge 1$. -/
noncomputable def sachsCoeff {V : Type*} [Fintype V] (Φ : TGainDigraph V) (k : ℕ) : ℂ :=
  if k = 0 then 1
  else ∑ E ∈ elemSubdigraphs Φ.digraph k,
    (-1 : ℂ) ^ elemCycleCount E.2 * (subdigraphElemGain Φ E : ℂ)

theorem sachsCoeff_def {V : Type*} [Fintype V] (Φ : TGainDigraph V) (k : ℕ) :
    sachsCoeff Φ k =
      if k = 0 then 1
      else ∑ E ∈ elemSubdigraphs Φ.digraph k,
        (-1 : ℂ) ^ elemCycleCount E.2 * (subdigraphElemGain Φ E : ℂ) :=
  rfl

@[simp]
theorem sachsCoeff_zero {V : Type*} [Fintype V] (Φ : TGainDigraph V) : sachsCoeff Φ 0 = 1 := by
  simp [sachsCoeff]

theorem sachsCoeff_of_ne_zero {V : Type*} [Fintype V] (Φ : TGainDigraph V) {k : ℕ}
    (hk : k ≠ 0) :
    sachsCoeff Φ k =
      ∑ E ∈ elemSubdigraphs Φ.digraph k,
        (-1 : ℂ) ^ elemCycleCount E.2 * (subdigraphElemGain Φ E : ℂ) := by
  simp [sachsCoeff, hk]

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_fintype_congr {β M : Type*} [AddCommMonoid M]
    (inst₁ inst₂ : Fintype β) (f g : β → M) (h : ∀ x : β, f x = g x) :
    @Finset.sum β M _ (@Finset.univ β inst₁) f =
      @Finset.sum β M _ (@Finset.univ β inst₂) g := by
  have : inst₁ = inst₂ := Subsingleton.elim inst₁ inst₂
  subst this
  exact Finset.sum_congr rfl fun x _ ↦ h x

/-- **Corollary 2.5 (`cor:sachs-charpoly`, coefficient form)**: the $(n - k)$-th coefficient of
$\det(\lambda I - A(\Phi))$ equals `sachsCoeff Φ k` (i.e., $1$ for $k = 0$, and
$\sum_{\mathsf{E} \in \mathcal{E}_k(D)} (-1)^{c(\mathsf{E})}\varphi(\mathsf{E})$ for $k \ge 1$).
Notice that in the source preprint (`main-5.tex` line 199), the expansion writes
$\sum_{k=0}^n (-1)^k a_k(\Phi) \lambda^{n-k}$, which introduces a spurious $(-1)^k$ factor when
$a_k$ is defined with $(-1)^{c(\mathsf{E})}$ rather than $(-1)^{k - c(\mathsf{E})}$. -/
theorem charpoly_gainAdjMatrix_coeff (Φ : TGainDigraph V) (k : ℕ) (hk : k ≤ Fintype.card V) :
    (gainAdjMatrix Φ).charpoly.coeff (Fintype.card V - k) = sachsCoeff Φ k := by
  classical
  rw [Matrix.charpoly_coeff_eq_sum_minors _ k hk]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [sachsCoeff]
  · simp only [sachsCoeff, hk0, ↓reduceIte]
    have hsub (S : Finset V) (hS : S.card = k) :
        ((gainAdjMatrix Φ).submatrix (Subtype.val : S → V) (Subtype.val : S → V)).det =
          ∑ σ ∈ spanningElemSubdigraphs (induceTGain Φ S).digraph,
            (-1 : ℂ) ^ (k - elemCycleCount σ) *
              (elemSubdigraphGain (induceTGain Φ S) σ : ℂ) := by
      have hmat : (gainAdjMatrix Φ).submatrix (Subtype.val : S → V) (Subtype.val : S → V) =
          gainAdjMatrix (induceTGain Φ S) := by
        ext i j
        rw [Matrix.submatrix_apply, gainAdjMatrix_apply, gainAdjMatrix_apply]
        by_cases hij : Φ.digraph.Adj i.1 j.1
        · have hijS : (induceTGain Φ S).digraph.Adj i j := Digraph.induce_adj.mpr hij
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hij hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hijS hn)]
          exact congrArg (fun z : Circle ↦ (z : ℂ)) (induceTGain_gain_of_adj hij).symm
        · have hijS : ¬ (induceTGain Φ S).digraph.Adj i j :=
            fun h ↦ hij (Digraph.induce_adj.mp h)
          rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hij),
            ite_eq_right_iff.mpr (fun hn ↦ absurd hn hijS)]
      rw [hmat, det_gainAdjMatrix_eq_sum_elemSubdigraph]
      simp only [Fintype.card_coe, hS]
    rw [elemSubdigraphs, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hsub S (Finset.mem_powersetCard.mp hS).2, Finset.mul_sum]
    rw [spanningElemSubdigraphs, Finset.sum_filter, Finset.sum_filter]
    refine sum_fintype_congr _ _ _ _ fun σ ↦ ?_
    simp only [induceTGain_digraph]
    by_cases hσ1f : (Φ.digraph.induce (S : Set V)).IsOneFactor σ
    · simp only [hσ1f, ↓reduceIte]
      have hc_le : elemCycleCount σ ≤ k := by
        have hle : elemCycleCount σ ≤ Nat.card S := σ.orbitCount_le_card
        rwa [Nat.card_eq_fintype_card, Fintype.card_coe, (Finset.mem_powersetCard.mp hS).2] at hle
      have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k - elemCycleCount σ) =
          (-1 : ℂ) ^ elemCycleCount σ := by
        have h1 : (-1 : ℂ) ^ elemCycleCount σ * (-1 : ℂ) ^ elemCycleCount σ = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        calc (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k - elemCycleCount σ)
            = (-1 : ℂ) ^ (k + (k - elemCycleCount σ)) := (pow_add _ _ _).symm
          _ = (-1 : ℂ) ^ (2 * k - elemCycleCount σ) := by congr 1; omega
          _ = (-1 : ℂ) ^ (2 * k - elemCycleCount σ) *
                ((-1 : ℂ) ^ elemCycleCount σ * (-1 : ℂ) ^ elemCycleCount σ) := by
                  rw [h1, mul_one]
          _ = ((-1 : ℂ) ^ (2 * k - elemCycleCount σ) * (-1 : ℂ) ^ elemCycleCount σ) *
                (-1 : ℂ) ^ elemCycleCount σ := by ring
          _ = (-1 : ℂ) ^ (2 * k) * (-1 : ℂ) ^ elemCycleCount σ := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
          _ = (-1 : ℂ) ^ elemCycleCount σ := by rw [pow_mul]; norm_num
      have hg : elemSubdigraphGain (induceTGain Φ S) σ = subdigraphElemGain Φ ⟨S, σ⟩ := by
        rw [elemSubdigraphGain, subdigraphElemGain]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        exact induceTGain_gain_of_adj (Digraph.induce_adj.mp (hσ1f v))
      rw [← mul_assoc, hpow, hg]
    · simp only [hσ1f, ↓reduceIte]

/-- **Corollary 2.5 (`cor:sachs-charpoly`, polynomial sum form)**:
$p_A(\Phi, \lambda) = \sum_{k=0}^n a_k(\Phi)\,\lambda^{n-k}$. -/
theorem charpoly_gainAdjMatrix_eq_sum (Φ : TGainDigraph V) :
    (gainAdjMatrix Φ).charpoly =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C (sachsCoeff Φ k) * Polynomial.X ^ (Fintype.card V - k) := by
  ext m
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → ℂ[X]),
      (∑ k ∈ s, f k).coeff m = ∑ k ∈ s, (f k).coeff m := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Polynomial.coeff_add, ih, Finset.sum_cons]
  rw [hsum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ Fintype.card V
  · rw [Finset.sum_eq_single (Fintype.card V - m)]
    · have hsub : Fintype.card V - (Fintype.card V - m) = m := Nat.sub_sub_self hm
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hsub.symm hn)]
      rw [← hsub, charpoly_gainAdjMatrix_coeff Φ (Fintype.card V - m) (Nat.sub_le _ _), hsub]
    · intro k hk_mem hk
      rw [Finset.mem_range] at hk_mem
      have hne : m ≠ Fintype.card V - k := by omega
      simp [hne]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · have hdeg : (gainAdjMatrix Φ).charpoly.natDegree < m := by
      rw [Matrix.charpoly_natDegree_eq_dim]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : m ≠ Fintype.card V - k := by omega
    simp [hne]

/-- Entry `(u, v)` of `(gainAdjMatrix Φ) ^ k` equals the sum of gains of all directed walks of
length `k` from `u` to `v` in `Φ.digraph`. -/
theorem gainAdjMatrix_pow_apply_eq_sum_walkGain (Φ : TGainDigraph V) (k : ℕ) (u v : V) :
    ((gainAdjMatrix Φ ^ k) u v) =
      ∑ p ∈ Φ.digraph.finsetWalkLength k u v, (arrowWalkGain Φ p : ℂ) := by
  induction k generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv
      simp
    · simp [Matrix.one_apply_ne huv, Digraph.finsetWalkLength_zero_of_ne Φ.digraph huv]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Digraph.finsetWalkLength_succ]
    let _ : DecidableEq (TauCeti.ArrowWalk Φ.digraph.AdjHom u v) :=
      @Quiver.Path.instDecidableEq V ⟨Φ.digraph.AdjHom⟩
        (fun a b ↦ Classical.propDecidable (a = b))
        (fun _ _ a b ↦ Classical.propDecidable (a = b)) u v
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : Φ.digraph.Adj w v
      · simp only [hw, ↓reduceDIte, Finset.sum_map]
        rw [ih u w, gainAdjMatrix_apply_of_adj hw, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change (arrowWalkGain Φ p : ℂ) * (Φ.gain w v : ℂ) =
          (arrowWalkGain Φ (p.cons ⟨hw⟩) : ℂ)
        rw [arrowWalkGain_cons, Circle.coe_mul]
      · simp only [hw, ↓reduceDIte, Finset.sum_empty, gainAdjMatrix_apply_of_not_adj hw, mul_zero]
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      split_ifs at hp₁ with hw₁
      · split_ifs at hp₂ with hw₂
        · simp only [Finset.mem_map] at hp₁ hp₂
          rcases hp₁ with ⟨q₁, _, hq₁⟩
          rcases hp₂ with ⟨q₂, _, hq₂⟩
          exact hne (@Quiver.Path.obj_eq_of_cons_eq_cons V ⟨Φ.digraph.AdjHom⟩
            u w₁ w₂ v q₁ q₂ ⟨hw₁⟩ ⟨hw₂⟩ (hq₁.trans hq₂.symm))
        · exact (Finset.notMem_empty p hp₂).elim
      · exact (Finset.notMem_empty p hp₁).elim

/-- Trace formula for `(gainAdjMatrix Φ) ^ p`:
$\mathrm{tr}(A(\Phi)^p) = \sum_{v \in V} \sum_{W : v \to^p v} \varphi(W)$. -/
theorem trace_gainAdjMatrix_pow_eq_sum_closedWalks (Φ : TGainDigraph V) (k : ℕ) :
    Matrix.trace (gainAdjMatrix Φ ^ k) =
      ∑ v : V, ∑ p ∈ Φ.digraph.finsetWalkLength k v v, (arrowWalkGain Φ p : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, gainAdjMatrix_pow_apply_eq_sum_walkGain]

/-- Triangle-inequality rigidity on a finite sum of unit complex numbers:
if $\sum_{x \in s} f(x) = \#s$ and $\|f(x)\| = 1$ for all $x \in s$, then $f(x) = 1$ on $s$. -/
theorem eq_one_of_sum_eq_card_of_norm_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hnorm : ∀ x ∈ s, ‖f x‖ = 1) (hsum : ∑ x ∈ s, f x = s.card) :
    ∀ x ∈ s, f x = 1 := by
  have hre_le : ∀ x ∈ s, (f x).re ≤ 1 := fun x hx ↦
    (Complex.re_le_norm (f x)).trans_eq (hnorm x hx)
  have hre_sum : ∑ x ∈ s, (f x).re = ∑ _x ∈ s, (1 : ℝ) := by
    have h1 := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h1
  have hre_eq : ∀ x ∈ s, (f x).re = 1 :=
    (Finset.sum_eq_sum_iff_of_le hre_le).mp hre_sum
  intro x hx
  have hxnorm := hnorm x hx
  have hxre := hre_eq x hx
  have him_sq : (f x).im ^ 2 = 0 := by
    have hns := Complex.normSq_apply (f x)
    rw [Complex.normSq_eq_norm_sq, hxnorm, hxre] at hns
    nlinarith
  have him : (f x).im = 0 := sq_eq_zero_iff.mp him_sq
  exact Complex.ext hxre him

/-- Helper extracted from Theorem 2.6: if $A(\Phi)$ and $A(D)$ are cospectral, then every closed
directed walk of length $p$ in $D$ has gain $1$. -/
theorem arrowWalkGain_eq_one_of_areCospectral {Φ : TGainDigraph V}
    (hcos : AreCospectral (gainAdjMatrix Φ)
      (gainAdjMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless)))
    {v₀ : V} (w : TauCeti.ArrowWalk Φ.digraph.AdjHom v₀ v₀) :
    arrowWalkGain Φ w = 1 := by
  classical
  rw [areCospectral_iff] at hcos
  have hroots : (gainAdjMatrix Φ).charpoly.roots =
      (gainAdjMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless)).charpoly.roots := by
    rw [hcos]
  set p := w.length
  have htr : Matrix.trace (gainAdjMatrix Φ ^ p) =
      Matrix.trace (gainAdjMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless) ^ p) := by
    have hsplitΦ := IsAlgClosed.splits (gainAdjMatrix Φ).charpoly
    have hsplitD := IsAlgClosed.splits
      (gainAdjMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless)).charpoly
    have h1 := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hsplitΦ (Polynomial.X ^ p)
    have h2 := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hsplitD (Polynomial.X ^ p)
    simp only [map_pow, Polynomial.aeval_X, Polynomial.eval_pow, Polynomial.eval_X] at h1 h2
    rw [h1, h2, hroots]
  rw [trace_gainAdjMatrix_pow_eq_sum_closedWalks,
    trace_gainAdjMatrix_pow_eq_sum_closedWalks] at htr
  simp only [TGainDigraph.trivial_digraph] at htr
  have htriv_sum :
      (∑ v : V, ∑ q ∈ Φ.digraph.finsetWalkLength p v v,
        ((arrowWalkGain (TGainDigraph.trivial Φ.digraph Φ.loopless) q : Circle) : ℂ)) =
      (∑ v : V, (Φ.digraph.finsetWalkLength p v v).card : ℂ) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hall : ∀ (a b : V) (q : TauCeti.ArrowWalk Φ.digraph.AdjHom a b),
        arrowWalkGain (TGainDigraph.trivial Φ.digraph Φ.loopless) q = 1 := by
      intro a b q
      refine @Quiver.Path.rec V ⟨Φ.digraph.AdjHom⟩ a
        (fun x p ↦ arrowWalkGain (TGainDigraph.trivial Φ.digraph Φ.loopless) p = 1)
        rfl (fun {x y} p' e ih ↦ ?_) b q
      have hcons : arrowWalkGain (TGainDigraph.trivial Φ.digraph Φ.loopless)
          (@Quiver.Path.cons V ⟨Φ.digraph.AdjHom⟩ a x y p' e) =
          arrowWalkGain (TGainDigraph.trivial Φ.digraph Φ.loopless) p' *
            (TGainDigraph.trivial Φ.digraph Φ.loopless).gain x y := rfl
      rw [hcons, ih, TGainDigraph.trivial_gain, one_mul]
    simp [hall]
  rw [htriv_sum] at htr
  let S : Finset (Σ v : V, TauCeti.ArrowWalk Φ.digraph.AdjHom v v) :=
    Finset.univ.sigma fun v ↦ Φ.digraph.finsetWalkLength p v v
  have hS_sum : (∑ x ∈ S, (arrowWalkGain Φ x.2 : ℂ)) = (S.card : ℂ) := by
    simp only [S]
    rw [Finset.sum_sigma, Finset.card_sigma, Nat.cast_sum]
    exact htr
  have hS_norm : ∀ x ∈ S, ‖(arrowWalkGain Φ x.2 : ℂ)‖ = 1 := fun x _ ↦ Circle.norm_coe _
  have hAll := eq_one_of_sum_eq_card_of_norm_eq_one S (fun x ↦ (arrowWalkGain Φ x.2 : ℂ))
    hS_norm hS_sum
  have hw_mem : ⟨v₀, w⟩ ∈ S := by
    simp [S, p]
  have hcoe := hAll ⟨v₀, w⟩ hw_mem
  exact Circle.ext (by simpa using hcoe)

/-- **Theorem 2.6 (`thm:main1`)**: a $\mathbb{T}$-gain digraph $\Phi = (D, \varphi)$ is cycle
balanced if and only if $A(\Phi)$ is cospectral with $A(D)$. -/
theorem isCycleBalanced_iff_cospectral (Φ : TGainDigraph V) :
    IsCycleBalanced Φ ↔
      AreCospectral (gainAdjMatrix Φ)
        (gainAdjMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless)) := by
  constructor
  · intro hbal
    rw [areCospectral_iff, charpoly_gainAdjMatrix_eq_sum, charpoly_gainAdjMatrix_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [sachsCoeff_zero, sachsCoeff_zero]
    · rw [sachsCoeff_of_ne_zero _ hk0, sachsCoeff_of_ne_zero _ hk0]
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      rw [hbal.subdigraphElemGain_eq_one hE]
      have htriv : IsCycleBalanced (TGainDigraph.trivial Φ.digraph Φ.loopless) := by
        intro C _
        cases C with
        | nil => rfl
        | cons v rest =>
          rw [cycleGain_cons]
          suffices ∀ (L : List V),
              listGain (TGainDigraph.trivial Φ.digraph Φ.loopless).gain L = 1 from this _
          intro L
          induction L with
          | nil => rfl
          | cons a t ih =>
            cases t with
            | nil => rfl
            | cons b t' =>
              simp only [listGain_cons_cons, TGainDigraph.trivial_gain, one_mul]
              exact ih
      rw [htriv.subdigraphElemGain_eq_one hE]
  · intro hcos C hC
    obtain ⟨v₀, w, _, hwgain⟩ := exists_closed_arrowWalk_of_isDirectedCycle Φ hC
    rw [← hwgain]
    exact arrowWalkGain_eq_one_of_areCospectral hcos w

/-- **Theorem 2.7 (`thm:main2`)**: for a $\mathbb{T}$-gain digraph $\Phi = (D, \varphi)$ whose
underlying digraph $D$ is strongly connected, the following are equivalent:
1. $\Phi$ is cycle balanced;
2. $\Phi \sim (D, \mathbf{1})$, equivalently $\Phi$ admits a potential function;
3. $A(\Phi)$ is cospectral with $A(D)$. -/
theorem isCycleBalanced_tfae_of_isStronglyConnected {Φ : TGainDigraph V}
    (hsc : Φ.digraph.IsStronglyConnected) :
    List.TFAE
      [ IsCycleBalanced Φ
      , IsSwitchingEquiv Φ (TGainDigraph.trivial Φ.digraph Φ.loopless)
      , AreCospectral (gainAdjMatrix Φ)
          (gainAdjMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless)) ] := by
  have h13 : IsCycleBalanced Φ ↔
      AreCospectral (gainAdjMatrix Φ)
        (gainAdjMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless)) :=
    isCycleBalanced_iff_cospectral Φ
  have h23 : IsSwitchingEquiv Φ (TGainDigraph.trivial Φ.digraph Φ.loopless) →
      AreCospectral (gainAdjMatrix Φ)
        (gainAdjMatrix (TGainDigraph.trivial Φ.digraph Φ.loopless)) := by
    rintro ⟨σ, hσ⟩
    rw [areCospectral_iff, hσ, charpoly_gainAdjMatrix_switch]
  have h12 : IsCycleBalanced Φ →
      IsSwitchingEquiv Φ (TGainDigraph.trivial Φ.digraph Φ.loopless) := by
    intro hbal
    rw [← exists_isPotential_iff_isSwitchingEquiv_trivial]
    by_cases hne : IsEmpty V
    · refine ⟨fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u⟩
    · rw [not_isEmpty_iff] at hne
      obtain ⟨r⟩ := hne
      classical
      have hcos := h13.mp hbal
      have hpath : ∀ v : V, Nonempty (TauCeti.ArrowWalk Φ.digraph.AdjHom r v) := fun v ↦
        Φ.digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hsc r v)
      have hret : ∀ v : V, Nonempty (TauCeti.ArrowWalk Φ.digraph.AdjHom v r) := fun v ↦
        Φ.digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hsc v r)
      let ψ : V → Circle := fun v ↦ arrowWalkGain Φ (hpath v).some
      have hindep : ∀ {v : V} (p₁ p₂ : TauCeti.ArrowWalk Φ.digraph.AdjHom r v),
          arrowWalkGain Φ p₁ = arrowWalkGain Φ p₂ := by
        intro v p₁ p₂
        let q := (hret v).some
        have h1 : arrowWalkGain Φ (p₁.comp q) = 1 :=
          arrowWalkGain_eq_one_of_areCospectral hcos (p₁.comp q)
        have h2 : arrowWalkGain Φ (p₂.comp q) = 1 :=
          arrowWalkGain_eq_one_of_areCospectral hcos (p₂.comp q)
        rw [arrowWalkGain_comp] at h1 h2
        calc arrowWalkGain Φ p₁
            = arrowWalkGain Φ p₁ * arrowWalkGain Φ q * (arrowWalkGain Φ q)⁻¹ := by group
          _ = 1 * (arrowWalkGain Φ q)⁻¹ := by rw [h1]
          _ = arrowWalkGain Φ p₂ * arrowWalkGain Φ q * (arrowWalkGain Φ q)⁻¹ := by rw [h2]
          _ = arrowWalkGain Φ p₂ := by group
      refine ⟨ψ, fun u v hadj ↦ ?_⟩
      have heq : ψ v = arrowWalkGain Φ ((hpath u).some.cons ⟨hadj⟩) :=
        hindep (hpath v).some ((hpath u).some.cons ⟨hadj⟩)
      rw [arrowWalkGain_cons] at heq
      calc Φ.gain u v
          = (ψ u)⁻¹ * (ψ u * Φ.gain u v) := by group
        _ = (ψ u)⁻¹ * (arrowWalkGain Φ (hpath u).some * Φ.gain u v) := rfl
        _ = (ψ u)⁻¹ * ψ v := by rw [← heq]
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 → 3 := h23
  tfae_have 1 → 2 := h12
  tfae_finish

end DeterminantAndCharpoly

section ExamplesAndWitnesses

/-- Primitive sixth root of unity $\zeta = e^{\mathrm{i}\pi / 3} \in \mathbb{T}$ used in
Example 2.8 (`ex:diamond`). -/
noncomputable def zetaSix : Circle := Circle.exp (Real.pi / 3)

private lemma zetaSix_pow_two_ne_inv_two : zetaSix ^ 2 ≠ zetaSix⁻¹ ^ 2 := by
  intro h
  have h1 : zetaSix ^ 4 = 1 := by
    calc zetaSix ^ 4 = zetaSix ^ 2 * zetaSix ^ 2 := by rw [← pow_add]
      _ = zetaSix ^ 2 * (zetaSix⁻¹) ^ 2 := by rw [← h]
      _ = (zetaSix * zetaSix⁻¹) ^ 2 := by rw [← mul_pow]
      _ = 1 := by simp
  have hcoe : ((zetaSix ^ 4 : Circle) : ℂ) = 1 := by simp [h1]
  rw [Circle.coe_pow, zetaSix, Circle.coe_exp, ← Complex.exp_nat_mul] at hcoe
  have harg : ((4 : ℕ) : ℂ) * ((↑(Real.pi / 3) : ℂ) * Complex.I) =
      ↑(4 * Real.pi / 3 : ℝ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I] at hcoe
  have hre := congrArg Complex.re hcoe
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, Complex.one_re] at hre
  have hcos : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  linarith

/-- Underlying diamond digraph on `Fin 4` (`u = 0, x = 1, y = 2, w = 3`) in Example 2.8:
arcs `0 → 1`, `1 → 3`, `0 → 2`, `2 → 3`. -/
def exDiamondDigraph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3)

theorem exDiamondDigraph_loopless : exDiamondDigraph.IsLoopless := by
  intro v hv
  fin_cases v <;> simp [exDiamondDigraph] at hv

/-- Gain assignment for Example 2.8 (`ex:diamond`). -/
noncomputable def exDiamondGain (i j : Fin 4) : Circle :=
  if i = 0 ∧ j = 1 then zetaSix
  else if i = 1 ∧ j = 3 then zetaSix
  else if i = 0 ∧ j = 2 then zetaSix⁻¹
  else if i = 2 ∧ j = 3 then zetaSix⁻¹
  else 1

/-- **Example 2.8 (`ex:diamond`)**: the diamond digraph on 4 vertices with gains
$\varphi(u, x) = \varphi(x, w) = \zeta$, $\varphi(u, y) = \varphi(y, w) = \overline{\zeta}$
is acyclic (not strongly connected), cycle balanced, and cospectral with $A(D)$, yet admits no
potential function ($\Phi \not\sim (D, \mathbf{1})$). -/
noncomputable def exDiamond : TGainDigraph (Fin 4) :=
  TGainDigraph.ofFun exDiamondDigraph exDiamondDigraph_loopless exDiamondGain

theorem exDiamond_isAcyclic : exDiamond.digraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  refine ⟨inferInstance, fun u v h ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp [exDiamond, exDiamondDigraph] at h ⊢

theorem exDiamond_not_isStronglyConnected : ¬ exDiamond.digraph.IsStronglyConnected := by
  intro h
  have h30 : Relation.ReflTransGen exDiamond.digraph.Adj 3 0 := h 3 0
  have heq : ∀ x : Fin 4, Relation.ReflTransGen exDiamond.digraph.Adj 3 x → x = 3 := by
    intro x hx
    induction hx with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      simp [exDiamond, exDiamondDigraph] at hstep
  have h03 : (0 : Fin 4) = 3 := heq 0 h30
  contradiction

theorem exDiamond_isCycleBalanced : IsCycleBalanced exDiamond := by
  intro C hC
  have hno := exDiamond_isAcyclic
  rw [Digraph.isAcyclic_iff_not_exists_isCycle] at hno
  exfalso
  apply hno
  obtain ⟨v₀, w, hwlen, _⟩ := exists_closed_arrowWalk_of_isDirectedCycle exDiamond hC
  have hlen_pos : 0 < w.length := by
    rw [hwlen]
    exact List.length_pos_of_ne_nil hC.ne_nil
  obtain ⟨c, hc, _⟩ :=
    (w : TauCeti.ArrowWalk exDiamond.digraph.AdjHom v₀ v₀).exists_isCycle_arrows_subset hlen_pos
  exact ⟨v₀, c, hc⟩

theorem exDiamond_cospectral :
    AreCospectral (gainAdjMatrix exDiamond)
      (gainAdjMatrix (TGainDigraph.trivial exDiamond.digraph exDiamond.loopless)) :=
  (isCycleBalanced_iff_cospectral exDiamond).mp exDiamond_isCycleBalanced

theorem exDiamond_no_potential :
    ¬ IsSwitchingEquiv exDiamond (TGainDigraph.trivial exDiamond.digraph exDiamond.loopless) := by
  rw [← exists_isPotential_iff_isSwitchingEquiv_trivial]
  rintro ⟨ψ, hψ⟩
  have h01 : exDiamondDigraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h13 : exDiamondDigraph.Adj 1 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h02 : exDiamondDigraph.Adj 0 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : exDiamondDigraph.Adj 2 3 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hg01 : exDiamond.gain 0 1 = zetaSix := by
    rw [exDiamond, TGainDigraph.ofFun_gain_of_adj _ _ h01]; rfl
  have hg13 : exDiamond.gain 1 3 = zetaSix := by
    rw [exDiamond, TGainDigraph.ofFun_gain_of_adj _ _ h13]; rfl
  have hg02 : exDiamond.gain 0 2 = zetaSix⁻¹ := by
    rw [exDiamond, TGainDigraph.ofFun_gain_of_adj _ _ h02]; rfl
  have hg23 : exDiamond.gain 2 3 = zetaSix⁻¹ := by
    rw [exDiamond, TGainDigraph.ofFun_gain_of_adj _ _ h23]; rfl
  have hp01 := hψ h01
  have hp13 := hψ h13
  have hp02 := hψ h02
  have hp23 := hψ h23
  rw [hg01] at hp01
  rw [hg13] at hp13
  rw [hg02] at hp02
  rw [hg23] at hp23
  have hleft : (ψ 0)⁻¹ * ψ 3 = zetaSix ^ 2 := by
    calc (ψ 0)⁻¹ * ψ 3 = ((ψ 0)⁻¹ * ψ 1) * ((ψ 1)⁻¹ * ψ 3) := by group
      _ = zetaSix * zetaSix := by rw [← hp01, ← hp13]
      _ = zetaSix ^ 2 := by rw [← sq]
  have hright : (ψ 0)⁻¹ * ψ 3 = zetaSix⁻¹ ^ 2 := by
    calc (ψ 0)⁻¹ * ψ 3 = ((ψ 0)⁻¹ * ψ 2) * ((ψ 2)⁻¹ * ψ 3) := by group
      _ = zetaSix⁻¹ * zetaSix⁻¹ := by rw [← hp02, ← hp23]
      _ = zetaSix⁻¹ ^ 2 := by rw [← sq]
  exact zetaSix_pow_two_ne_inv_two (hleft.symm.trans hright)

/-- Genuine counterexample showing the `(-1)^k` factor in the displayed formula of Corollary 2.5
(`main-5.tex` line 199) is spurious: on the directed $3$-cycle $C_3$ with trivial gains $1$,
$\mathcal{E}_3(C_3)$ consists of the single $3$-cycle of $1$ cycle ($c(\mathsf{E}) = 1$), so
$a_3 = (-1)^1 \cdot 1 = -1$ and $\det(\lambda I - A) = \lambda^3 - 1$, matching $+a_3 \lambda^0$
whereas $(-1)^3 a_3 = +1 \neq -1$. -/
theorem cor25_sign_counterexample :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
    have hD : D.IsLoopless := by intro v h; fin_cases v <;> simp [D] at h
    let Φ := TGainDigraph.trivial D hD
    (gainAdjMatrix Φ).charpoly.coeff 0 ≠ (-1 : ℂ) ^ 3 * sachsCoeff Φ 3 := by
  intro D hD Φ
  have hcoeff := charpoly_gainAdjMatrix_coeff Φ 3 (by simp)
  simp only [Fintype.card_fin, Nat.sub_self] at hcoeff
  rw [hcoeff]
  have hsach : sachsCoeff Φ 3 = (-1 : ℂ) := by
    let c3 : Equiv.Perm (Finset.univ : Finset (Fin 3)) :=
      { toFun := fun v ↦ ⟨v.1 + 1, Finset.mem_univ _⟩
        invFun := fun v ↦ ⟨v.1 - 1, Finset.mem_univ _⟩
        left_inv := fun v ↦ Subtype.ext (add_sub_cancel_right v.1 1)
        right_inv := fun v ↦ Subtype.ext (sub_add_cancel v.1 1) }
    have hset : elemSubdigraphs D 3 = {⟨Finset.univ, c3⟩} := by
      ext ⟨S, σ⟩
      simp only [mem_elemSubdigraphs_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hcard, h1f⟩
        have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
        subst hSu
        refine Sigma.ext rfl (heq_of_eq ?_)
        refine Equiv.ext fun i ↦ Subtype.ext ?_
        have hi := h1f i
        rw [Digraph.induce_adj] at hi
        exact hi
      · intro h
        cases h
        refine ⟨by simp, fun v ↦ ?_⟩
        rw [Digraph.induce_adj]
        rfl
    have hd : Φ.digraph = D := rfl
    rw [sachsCoeff_of_ne_zero _ (by norm_num), hd, hset, Finset.sum_singleton]
    have horb : elemCycleCount c3 = 1 := by
      let s0 : (Finset.univ : Finset (Fin 3)) := ⟨0, Finset.mem_univ 0⟩
      rw [elemCycleCount]
      refine @TauCeti.orbitCount_eq_one_of_forall_sameCycle _ ⟨s0⟩ _ fun x y ↦ ?_
      rcases x with ⟨x, hx⟩
      rcases y with ⟨y, hy⟩
      have h0x : Equiv.Perm.SameCycle c3 s0 ⟨x, hx⟩ := by
        fin_cases x
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      have h0y : Equiv.Perm.SameCycle c3 s0 ⟨y, hy⟩ := by
        fin_cases y
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      exact h0x.symm.trans h0y
    have hgain : subdigraphElemGain Φ ⟨Finset.univ, c3⟩ = 1 := by
      simp [subdigraphElemGain, Φ]
    rw [horb, hgain]
    norm_num
  rw [hsach]
  norm_num

end ExamplesAndWitnesses

end Papers.arxiv_2608_23655
