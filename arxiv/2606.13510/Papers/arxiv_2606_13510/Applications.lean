module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Hong-Jun Ge, "Wang-Qiu-Hu
   switching and isomorphism", arXiv:2606.13510, https://arxiv.org/abs/2606.13510. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13510.CliqueExtension
public import Papers.arxiv_2606_13510.WeakTensor
public import Papers.arxiv_2606_13510.OtherMatrices
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Applications of Wang-Qiu-Hu Switching to Spectral Non-Determination

Consequences of the clique-extension and weak-tensor Wang-Qiu-Hu (WQH) switching non-isomorphism
criteria for cospectral mates and graphs not determined by their adjacency spectrum, together with
explicit 10-vertex non-vacuity witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_13510.instDecidableRelWithLoopsAdj`,
  `Papers.arxiv_2606_13510.instDecidableRelToLoopedGraphAdj`: paper-scoped decidable adjacency
  instances for `SimpleGraph.withLoops` and `SimpleGraph.toLoopedGraph`.
* `Papers.arxiv_2606_13510.not_isDeterminedBySpectrum_weakTensorProd`,
  `Papers.arxiv_2606_13510.not_isDeterminedByGeneralizedSpectrum_weakTensorProd`,
  `Papers.arxiv_2606_13510.twoWalkCount_pathGraph_three_endpoints`,
  `Papers.arxiv_2606_13510.pathGraph_three_weakTensorProd_cospectral_noniso`,
  `Papers.arxiv_2606_13510.twoWalkCount_completeGraph_toLoopedGraph`,
  `Papers.arxiv_2606_13510.completeGraph_weakTensorProd_cospectral_noniso`: spectral
  non-determination of weak tensor products $\mathcal{H} \times G$, specialized to $P_3$ and $K_m$
  ($m \ge 3$).
* `Papers.arxiv_2606_13510.completeLoopedGraph`, `Papers.arxiv_2606_13510.cocliqueExt`,
  `Papers.arxiv_2606_13510.adjMatrix_weakTensorProd_completeLoopedGraph`,
  `Papers.arxiv_2606_13510.weakTensorCompleteLoopedIsoCocliqueExt`,
  `Papers.arxiv_2606_13510.cocliqueExt_exists_cospectral_noniso`,
  `Papers.arxiv_2606_13510.not_isDeterminedBySpectrum_cocliqueExt`: the complete looped graph
  $\mathcal{K}_t^\circ$, the $t$-coclique extension, their canonical isomorphism, and cospectral
  non-isomorphic mates for $t \ge 2$.
* `Papers.arxiv_2606_13510.not_isDeterminedBySpectrum_cliqueExt`,
  `Papers.arxiv_2606_13510.not_isDeterminedByGeneralizedSpectrum_cliqueExt`,
  `Papers.arxiv_2606_13510.twoCliqueExt_wqhSwitch_cospectral_noniso`: spectral non-determination
  of $t$-clique extensions ($t \ge 2$) and $2$-clique extensions.
* `Papers.arxiv_2606_13510.witnessPartition10`, `Papers.arxiv_2606_13510.cliqueWitnessGraph`,
  `Papers.arxiv_2606_13510.cliqueWitnessGraph_cliqueExt_cospectral_noniso`,
  `Papers.arxiv_2606_13510.weakTensorWitnessGraph`,
  `Papers.arxiv_2606_13510.weakTensorWitnessBaseIso`,
  `Papers.arxiv_2606_13510.weakTensorWitnessGraph_applications`: concrete 10-vertex graphs
  jointly satisfying all clique-extension and weak-tensor WQH hypotheses.

## Source correspondence

Section 4 (`\label{sec:weak-tensor}`, lines 798–803) and Section 6 (`\label{sec:applications}`,
lines 1137–1182) of `arXiv:2606.13510`:
* Weak tensor products $\mathcal{H} \times G$ with $\mathcal{H} = P_3$ and $\mathcal{H} = K_m$
  ($m \ge 3$) (lines 1143–1150).
* Complete looped graph $\mathcal{K}_t^\circ$, $A_{\mathcal{K}_t^\circ \times G} = J_t \otimes A_G$,
  and $t$-coclique extensions for $t \ge 2$ (lines 798–802, 1151–1162).
* $t$-clique extensions and $2$-clique extensions under WQH switching (lines 1164–1171).

## Formalization Notes

None.
-/

public section
open scoped Matrix Kronecker
open PaperLib.SimpleGraph

namespace Papers.arxiv_2606_13510

/-! ### 1. Paper-Scoped Decidable Adjacency Instances for `LoopedGraph` Lifts -/

section LoopedGraphDecidable

/-- Paper-scoped decidable adjacency instance on `K.withLoops U` when `K.Adj`, vertex equality,
and membership in `U` are decidable. -/
instance instDecidableRelWithLoopsAdj {W : Type*} [DecidableEq W] (K : SimpleGraph W)
    [DecidableRel K.Adj] (U : Set W) [DecidablePred (· ∈ U)] :
    DecidableRel (K.withLoops U).Adj := fun u v ↦
  decidable_of_iff ((u = v ∧ u ∈ U) ∨ K.Adj u v) (withLoops_adj K U u v).symm

/-- Paper-scoped decidable adjacency instance on `K.toLoopedGraph` lifted from `K.Adj`. -/
instance instDecidableRelToLoopedGraphAdj {W : Type*} (K : SimpleGraph W) [DecidableRel K.Adj] :
    DecidableRel K.toLoopedGraph.Adj := fun u v ↦
  decidable_of_iff (K.Adj u v) (toLoopedGraph_adj K u v).symm

end LoopedGraphDecidable

/-! ### 2. Spectral Non-Determination of Weak Tensor Products ($P_3$ and $K_m$) -/

section WeakTensorGeneral
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- If `G` is WQH-type with respect to `P` with `|D₁| = |D₂|`, satisfies the weak-tensor
switching conditions, and `H` has distinct vertices `i, j` with `0 < twoWalkCount H i j`, then
`weakTensorProd H G` is not determined by its adjacency spectrum. -/
theorem not_isDeterminedBySpectrum_weakTensorProd {H : LoopedGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (hW2 : extCommonNeighborMultiset G P.S = extCommonNeighborMultiset (wqhSwitch G P) P.S)
    (hW3 : ∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ))
    (hD : P.D₁.card = P.D₂.card)
    (hj : ∃ i j : W, j ≠ i ∧ 0 < twoWalkCount H i j) :
    ¬ (weakTensorProd H G).IsDeterminedBySpectrum := by
  intro hDS
  obtain ⟨i, j, hji, hpos⟩ := hj
  have hcos := areCospectral_weakTensorProd_wqhSwitch (H := H) hG hW1 i
  have hempty := isEmpty_iso_weakTensorProd_wqhSwitch hG hW1 hW2 hW3 ⟨j, hji, hpos⟩ hD
  exact hempty.false (hDS.nonempty_iso hcos).some

/-- Combining weak-tensor WQH switching with generalized-adjacency cospectrality of WQH-type
graphs shows that `weakTensorProd H G` is not determined by its generalized spectrum either. -/
theorem not_isDeterminedByGeneralizedSpectrum_weakTensorProd {H : LoopedGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (hW2 : extCommonNeighborMultiset G P.S = extCommonNeighborMultiset (wqhSwitch G P) P.S)
    (hW3 : ∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ))
    (hD : P.D₁.card = P.D₂.card)
    (hj : ∃ i j : W, j ≠ i ∧ 0 < twoWalkCount H i j) :
    ¬ (weakTensorProd H G).IsDeterminedByGeneralizedSpectrum := by
  intro hDGS
  obtain ⟨i, j, hji, hpos⟩ := hj
  have hgcos := (isWQHType_weakTensorProd (H := H) hG hW1 i).areGeneralizedCospectral_wqhSwitch
  have hempty := isEmpty_iso_weakTensorProd_wqhSwitch hG hW1 hW2 hW3 ⟨j, hji, hpos⟩ hD
  exact hempty.false (hDGS.nonempty_iso hgcos).some

end WeakTensorGeneral

section WeakTensorPathAndComplete

/-- Between the two endpoints `0` and `2` of the path graph $P_3$ (`SimpleGraph.pathGraph 3`), the
length-two walk count equals `1`. -/
theorem twoWalkCount_pathGraph_three_endpoints :
    twoWalkCount (SimpleGraph.pathGraph 3).toLoopedGraph 0 2 = 1 := by
  rw [twoWalkCount_toLoopedGraph_eq_commonNeighborsCount, commonNeighborsCount_eq_card_filter]
  decide

/-- Between any two distinct vertices `i ≠ j` of the complete graph $K_m$ on `Fin m`, the
length-two walk count equals `m - 2`. -/
theorem twoWalkCount_completeGraph_toLoopedGraph {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    twoWalkCount (⊤ : SimpleGraph (Fin m)).toLoopedGraph i j = m - 2 := by
  rw [twoWalkCount_toLoopedGraph_eq_commonNeighborsCount, commonNeighborsCount_eq_card_filter]
  have hfilt : (Finset.univ.filter fun w : Fin m ↦
      (⊤ : SimpleGraph (Fin m)).Adj i w ∧ (⊤ : SimpleGraph (Fin m)).Adj j w) =
      (Finset.univ.erase i).erase j := by
    ext w
    simp [eq_comm, and_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

/-- For `3 ≤ m` and distinct vertices `i ≠ j` in `Fin m`, `K_m` has a positive number of
length-two walks between `i` and `j`. -/
theorem twoWalkCount_completeGraph_toLoopedGraph_pos {m : ℕ} (hm : 3 ≤ m) {i j : Fin m}
    (hij : i ≠ j) :
    0 < twoWalkCount (⊤ : SimpleGraph (Fin m)).toLoopedGraph i j := by
  rw [twoWalkCount_completeGraph_toLoopedGraph hij]
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Specialization of weak-tensor WQH switching to $\mathcal{H} = P_3$ at endpoint fibre `0`:
`weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph G` and its fibre WQH-switched graph are
cospectral and non-isomorphic, so the product graph is not determined by its adjacency spectrum. -/
theorem pathGraph_three_weakTensorProd_cospectral_noniso
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (hW2 : extCommonNeighborMultiset G P.S = extCommonNeighborMultiset (wqhSwitch G P) P.S)
    (hW3 : ∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ))
    (hD : P.D₁.card = P.D₂.card) :
    (weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph G).AreCospectral
      (wqhSwitch (weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph G)
        (fibreWQHPartition (SimpleGraph.pathGraph 3).toLoopedGraph P 0)) ∧
    IsEmpty (weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph G ≃g
      wqhSwitch (weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph G)
        (fibreWQHPartition (SimpleGraph.pathGraph 3).toLoopedGraph P 0)) ∧
    ¬ (weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph G).IsDeterminedBySpectrum := by
  have hj : ∃ j : Fin 3, j ≠ 0 ∧ 0 < twoWalkCount (SimpleGraph.pathGraph 3).toLoopedGraph 0 j :=
    ⟨2, by decide, by rw [twoWalkCount_pathGraph_three_endpoints]; omega⟩
  exact ⟨areCospectral_weakTensorProd_wqhSwitch hG hW1 0,
    isEmpty_iso_weakTensorProd_wqhSwitch hG hW1 hW2 hW3 hj hD,
    not_isDeterminedBySpectrum_weakTensorProd hG hW1 hW2 hW3 hD ⟨0, hj⟩⟩

/-- Specialization of weak-tensor WQH switching to $\mathcal{H} = K_m$ (`3 ≤ m`) at fibre `0`:
`weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph G` and its fibre WQH-switched graph are
cospectral and non-isomorphic, so the product graph is not determined by its adjacency spectrum. -/
theorem completeGraph_weakTensorProd_cospectral_noniso
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (hW2 : extCommonNeighborMultiset G P.S = extCommonNeighborMultiset (wqhSwitch G P) P.S)
    (hW3 : ∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ))
    (hD : P.D₁.card = P.D₂.card) {m : ℕ} (hm : 3 ≤ m) :
    (weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph G).AreCospectral
      (wqhSwitch (weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph G)
        (fibreWQHPartition (⊤ : SimpleGraph (Fin m)).toLoopedGraph P ⟨0, by omega⟩)) ∧
    IsEmpty (weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph G ≃g
      wqhSwitch (weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph G)
        (fibreWQHPartition (⊤ : SimpleGraph (Fin m)).toLoopedGraph P ⟨0, by omega⟩)) ∧
    ¬ (weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph G).IsDeterminedBySpectrum := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin m := ⟨1, by omega⟩
  have hne : j₀ ≠ i₀ := by simp [i₀, j₀, Fin.ext_iff]
  have hj : ∃ j : Fin m, j ≠ i₀ ∧ 0 < twoWalkCount (⊤ : SimpleGraph (Fin m)).toLoopedGraph i₀ j :=
    ⟨j₀, hne, twoWalkCount_completeGraph_toLoopedGraph_pos hm hne.symm⟩
  exact ⟨areCospectral_weakTensorProd_wqhSwitch hG hW1 i₀,
    isEmpty_iso_weakTensorProd_wqhSwitch hG hW1 hW2 hW3 hj hD,
    not_isDeterminedBySpectrum_weakTensorProd hG hW1 hW2 hW3 hD ⟨i₀, hj⟩⟩

end WeakTensorPathAndComplete

/-! ### 3. Complete Looped Graph $\mathcal{K}_t^\circ$ and $t$-Coclique Extensions -/

section CompleteLoopedAndCocliqueDefs

/-- The complete looped graph $\mathcal{K}_t^\circ$ on `Fin t` with an edge between every pair of
distinct vertices and a self-loop at every vertex. -/
def completeLoopedGraph (t : ℕ) : LoopedGraph (Fin t) :=
  (⊤ : SimpleGraph (Fin t)).withLoops Set.univ

/-- Definitional expansion of `completeLoopedGraph`. -/
lemma completeLoopedGraph_def (t : ℕ) :
    completeLoopedGraph t = (⊤ : SimpleGraph (Fin t)).withLoops Set.univ := by rfl

/-- Every pair of vertices in `completeLoopedGraph t` is adjacent. -/
@[simp, grind =]
lemma completeLoopedGraph_adj {t : ℕ} {i j : Fin t} :
    (completeLoopedGraph t).Adj i j ↔ True := by
  rw [completeLoopedGraph_def, withLoops_adj]
  by_cases hij : i = j <;> simp [hij]

/-- Decidable adjacency on `completeLoopedGraph t`. -/
instance instDecidableRelCompleteLoopedGraphAdj (t : ℕ) :
    DecidableRel (completeLoopedGraph t).Adj := fun _ _ ↦
  decidable_of_iff True completeLoopedGraph_adj.symm

/-- Over any type `R` with `0` and `1`, the adjacency matrix of `completeLoopedGraph t` equals the
all-ones matrix `AssociationScheme.allOnes (Fin t) R`. -/
lemma adjMatrix_completeLoopedGraph (t : ℕ) (R : Type*) [Zero R] [One R] :
    (completeLoopedGraph t).adjMatrix R = AssociationScheme.allOnes (Fin t) R := by
  ext i j
  rw [LoopedGraph.adjMatrix_apply_of_adj (completeLoopedGraph_adj.mpr trivial),
    AssociationScheme.allOnes_apply]

/-- Between any two vertices `i, j : Fin t`, the length-two walk count in `completeLoopedGraph t`
equals `t`. -/
@[simp]
lemma twoWalkCount_completeLoopedGraph (t : ℕ) (i j : Fin t) :
    twoWalkCount (completeLoopedGraph t) i j = t := by
  rw [twoWalkCount_eq_card_filter]
  simp

variable {V : Type*}

/-- The $t$-coclique extension of a simple graph `G` on `V × Fin t`, where `(u, a)` and `(v, b)`
are adjacent if and only if `G.Adj u v`. -/
def cocliqueExt (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) where
  Adj p q := G.Adj p.1 q.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.1 h⟩

/-- Definitional expansion of adjacency in `cocliqueExt G t`. -/
lemma cocliqueExt_def (G : SimpleGraph V) (t : ℕ) (p q : V × Fin t) :
    (cocliqueExt G t).Adj p q = G.Adj p.1 q.1 := by rfl

/-- Adjacency characterization for `cocliqueExt G t`. -/
@[simp, grind =]
lemma cocliqueExt_adj {G : SimpleGraph V} {t : ℕ} {p q : V × Fin t} :
    (cocliqueExt G t).Adj p q ↔ G.Adj p.1 q.1 := by rfl

/-- Decidable adjacency on `cocliqueExt G t`. -/
instance instDecidableRelCocliqueExtAdj (G : SimpleGraph V) (t : ℕ) [DecidableRel G.Adj] :
    DecidableRel (cocliqueExt G t).Adj := fun p q ↦
  decidable_of_iff (G.Adj p.1 q.1) cocliqueExt_adj.symm

/-- The adjacency matrix of `weakTensorProd (completeLoopedGraph t) G` over `R` equals the
Kronecker product `AssociationScheme.allOnes (Fin t) R ⊗ₖ G.adjMatrix R`. -/
lemma adjMatrix_weakTensorProd_completeLoopedGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (R : Type*) [MulZeroOneClass R] :
    (weakTensorProd (completeLoopedGraph t) G).adjMatrix R =
      AssociationScheme.allOnes (Fin t) R ⊗ₖ G.adjMatrix R := by
  rw [adjMatrix_weakTensorProd, adjMatrix_completeLoopedGraph]

/-- Canonical graph isomorphism `weakTensorProd (completeLoopedGraph t) G ≃g cocliqueExt G t`
given by swapping factors via `Equiv.prodComm (Fin t) V`. -/
def weakTensorCompleteLoopedIsoCocliqueExt (G : SimpleGraph V) (t : ℕ) :
    weakTensorProd (completeLoopedGraph t) G ≃g cocliqueExt G t where
  toEquiv := Equiv.prodComm (Fin t) V
  map_rel_iff' := by
    intro p q
    simp

/-- Forward evaluation of `weakTensorCompleteLoopedIsoCocliqueExt`. -/
@[simp]
lemma weakTensorCompleteLoopedIsoCocliqueExt_apply (G : SimpleGraph V) (t : ℕ)
    (p : Fin t × V) :
    weakTensorCompleteLoopedIsoCocliqueExt G t p = p.swap := by rfl

/-- Inverse evaluation of `weakTensorCompleteLoopedIsoCocliqueExt`. -/
@[simp]
lemma weakTensorCompleteLoopedIsoCocliqueExt_symm_apply (G : SimpleGraph V) (t : ℕ)
    (q : V × Fin t) :
    (weakTensorCompleteLoopedIsoCocliqueExt G t).symm q = q.swap := by rfl

end CompleteLoopedAndCocliqueDefs

section CocliqueExtApplications
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Explicit cospectral non-isomorphic mate of `cocliqueExt G t` (`2 ≤ t`) on `V × Fin t`,
obtained by transporting the fibre WQH-switching of `weakTensorProd (completeLoopedGraph t) G` at
`0` along `Equiv.prodComm V (Fin t)`. -/
theorem cocliqueExt_comap_wqhSwitch_cospectral_noniso
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (hW2 : extCommonNeighborMultiset G P.S = extCommonNeighborMultiset (wqhSwitch G P) P.S)
    (hW3 : ∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ))
    (hD : P.D₁.card = P.D₂.card) {t : ℕ} (ht : 2 ≤ t) :
    (cocliqueExt G t).AreCospectral
      ((wqhSwitch (weakTensorProd (completeLoopedGraph t) G)
        (fibreWQHPartition (completeLoopedGraph t) P ⟨0, by omega⟩)).comap
        (Equiv.prodComm V (Fin t))) ∧
    IsEmpty (cocliqueExt G t ≃g
      (wqhSwitch (weakTensorProd (completeLoopedGraph t) G)
        (fibreWQHPartition (completeLoopedGraph t) P ⟨0, by omega⟩)).comap
        (Equiv.prodComm V (Fin t))) := by
  let i₀ : Fin t := ⟨0, by omega⟩
  let j₀ : Fin t := ⟨1, by omega⟩
  let K := wqhSwitch (weakTensorProd (completeLoopedGraph t) G)
    (fibreWQHPartition (completeLoopedGraph t) P i₀)
  let e₁ := weakTensorCompleteLoopedIsoCocliqueExt G t
  let e₂ := SimpleGraph.Iso.comap (Equiv.prodComm V (Fin t)) K
  have hj : ∃ j : Fin t, j ≠ i₀ ∧ 0 < twoWalkCount (completeLoopedGraph t) i₀ j :=
    ⟨j₀, by simp [i₀, j₀, Fin.ext_iff], by rw [twoWalkCount_completeLoopedGraph]; omega⟩
  have hcosK : (weakTensorProd (completeLoopedGraph t) G).AreCospectral K :=
    areCospectral_weakTensorProd_wqhSwitch hG hW1 i₀
  have hempK : IsEmpty (weakTensorProd (completeLoopedGraph t) G ≃g K) :=
    isEmpty_iso_weakTensorProd_wqhSwitch hG hW1 hW2 hW3 hj hD
  exact ⟨e₁.symm.areCospectral.trans (hcosK.trans e₂.symm.areCospectral),
    ⟨fun f ↦ hempK.false (e₁.trans (f.trans e₂))⟩⟩

/-- For every `t ≥ 2` and every WQH-type graph `G` with `|D₁| = |D₂|` satisfying the weak-tensor
switching conditions, `cocliqueExt G t` admits a cospectral non-isomorphic mate on `V × Fin t`. -/
theorem cocliqueExt_exists_cospectral_noniso
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (hW2 : extCommonNeighborMultiset G P.S = extCommonNeighborMultiset (wqhSwitch G P) P.S)
    (hW3 : ∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ))
    (hD : P.D₁.card = P.D₂.card) {t : ℕ} (ht : 2 ≤ t) :
    ∃ (H' : SimpleGraph (V × Fin t)) (_ : DecidableRel H'.Adj),
      (cocliqueExt G t).AreCospectral H' ∧ IsEmpty (cocliqueExt G t ≃g H') :=
  ⟨_, inferInstance, cocliqueExt_comap_wqhSwitch_cospectral_noniso hG hW1 hW2 hW3 hD ht⟩

/-- Under the weak-tensor WQH switching hypotheses and `|D₁| = |D₂|`, the $t$-coclique extension
`cocliqueExt G t` (`t ≥ 2`) is not determined by its adjacency spectrum. -/
theorem not_isDeterminedBySpectrum_cocliqueExt
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P)
    (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (hW2 : extCommonNeighborMultiset G P.S = extCommonNeighborMultiset (wqhSwitch G P) P.S)
    (hW3 : ∃ x₀ ∈ P.S,
      sSup ((fun p : V × V ↦ (rowSwitchedMatrix G P * G.adjMatrix ℝ) p.1 p.2) ''
        ((P.S : Set V) ×ˢ (P.S : Set V))) < (G.degree x₀ : ℝ))
    (hD : P.D₁.card = P.D₂.card) {t : ℕ} (ht : 2 ≤ t) :
    ¬ (cocliqueExt G t).IsDeterminedBySpectrum := by
  rw [← (weakTensorCompleteLoopedIsoCocliqueExt G t).isDeterminedBySpectrum_iff]
  refine not_isDeterminedBySpectrum_weakTensorProd hG hW1 hW2 hW3 hD
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
  rw [twoWalkCount_completeLoopedGraph]
  omega

end CocliqueExtApplications

/-! ### 4. Spectral Non-Determination of $t$-Clique Extensions and $2$-Clique Extensions -/

section CliqueExtApplications
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under the clique-extension WQH switching hypotheses, `cliqueExt G t` (`t ≥ 2`) is not
determined by its adjacency spectrum. -/
theorem not_isDeterminedBySpectrum_cliqueExt {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hD_pos : 0 < P.D₁.card) (hD_eq : P.D₁.card = P.D₂.card)
    (hC : 3 ≤ P.C₁.card) (hClique : G.IsClique (P.S : Set V))
    (hC2 : ∃ s : ℤ, (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 0 s A.1) ≠
      (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 1 s A.1))
    (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s) :
    ¬ (cliqueExt G t).IsDeterminedBySpectrum := by
  intro hDS
  obtain ⟨_, hcos, hempty⟩ :=
    cliqueExt_wqhSwitch_cospectral_noniso hG ht hD_pos hD_eq hC hClique hC2 hC3
  exact hempty.false (hDS.nonempty_iso hcos).some

/-- Combining clique-extension WQH switching with generalized-adjacency cospectrality of WQH-type
graphs shows that `cliqueExt G t` (`t ≥ 2`) is not determined by its generalized spectrum. -/
theorem not_isDeterminedByGeneralizedSpectrum_cliqueExt {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P) {t : ℕ} (ht : 2 ≤ t)
    (hD_pos : 0 < P.D₁.card) (hD_eq : P.D₁.card = P.D₂.card)
    (hC : 3 ≤ P.C₁.card) (hClique : G.IsClique (P.S : Set V))
    (hC2 : ∃ s : ℤ, (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 0 s A.1) ≠
      (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 1 s A.1))
    (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s) :
    ¬ (cliqueExt G t).IsDeterminedByGeneralizedSpectrum := by
  intro hDGS
  obtain ⟨hWQH, _, hempty⟩ :=
    cliqueExt_wqhSwitch_cospectral_noniso hG ht hD_pos hD_eq hC hClique hC2 hC3
  exact hempty.false (hDGS.nonempty_iso hWQH.areGeneralizedCospectral_wqhSwitch).some

/-- Specialization of the clique-extension WQH theorem to $2$-clique extensions: under the
clique-extension WQH hypotheses, `cliqueExt G 2` and its WQH-switched graph are cospectral and
non-isomorphic, and `cliqueExt G 2` is not determined by its adjacency spectrum. -/
theorem twoCliqueExt_wqhSwitch_cospectral_noniso {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : WQHPartition V} (hG : IsWQHType G P)
    (hD_pos : 0 < P.D₁.card) (hD_eq : P.D₁.card = P.D₂.card)
    (hC : 3 ≤ P.C₁.card) (hClique : G.IsClique (P.S : Set V))
    (hC2 : ∃ s : ℤ, (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 0 s A.1) ≠
      (fun A : {A : Finset V // A ⊆ P.D₃} ↦ d3TypeCount G P 1 s A.1))
    (hC3 : ∀ w ∈ P.D₃, ∃ s ∈ P.S, ¬ G.Adj w s) :
    (cliqueExt G 2).AreCospectral (wqhSwitch (cliqueExt G 2) (cliqueExtWQHPartition P 2)) ∧
      IsEmpty (cliqueExt G 2 ≃g wqhSwitch (cliqueExt G 2) (cliqueExtWQHPartition P 2)) ∧
      ¬ (cliqueExt G 2).IsDeterminedBySpectrum := by
  obtain ⟨_, hcos, hempty⟩ :=
    cliqueExt_wqhSwitch_cospectral_noniso hG (by omega : 2 ≤ 2) hD_pos hD_eq hC hClique hC2 hC3
  exact ⟨hcos, hempty,
    not_isDeterminedBySpectrum_cliqueExt hG (by omega : 2 ≤ 2) hD_pos hD_eq hC hClique hC2 hC3⟩

end CliqueExtApplications

/-! ### 5. Concrete 10-Vertex Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete 10-vertex WQH partition of `Fin 10` with `C₁ = {0, 1, 2}`, `C₂ = {3, 4, 5}`,
`D₁ = {6}`, `D₂ = {7}`, and `D₃ = {8, 9}`. -/
def witnessPartition10 : WQHPartition (Fin 10) where
  C₁ := {0, 1, 2}
  C₂ := {3, 4, 5}
  D₁ := {6}
  D₂ := {7}
  D₃ := {8, 9}
  disj_C₁_C₂ := by decide
  disj_C₁_D₁ := by decide
  disj_C₁_D₂ := by decide
  disj_C₁_D₃ := by decide
  disj_C₂_D₁ := by decide
  disj_C₂_D₂ := by decide
  disj_C₂_D₃ := by decide
  disj_D₁_D₂ := by decide
  disj_D₁_D₃ := by decide
  disj_D₂_D₃ := by decide
  union_eq_univ := by decide

/-- `witnessPartition10` satisfies `0 < |D₁|`, `|D₁| = |D₂|`, and `3 ≤ |C₁|`. -/
lemma witnessPartition10_cards :
    0 < witnessPartition10.D₁.card ∧
      witnessPartition10.D₁.card = witnessPartition10.D₂.card ∧
      3 ≤ witnessPartition10.C₁.card := by
  decide

/-! #### 5A. Clique-Extension Witness on `Fin 10` -/

/-- Boolean adjacency test for `cliqueWitnessGraph` on `Fin 10`: `{0, 1, 2, 3, 4, 5}` is a
6-clique, `6` joins `{0, 1, 2}`, `7` joins `{3, 4, 5}`, `8` joins `{0, 3}`, and `9` joins
`{0, 4}`. -/
def cliqueWitnessAdjBool (u v : Fin 10) : Bool :=
  (u != v) &&
    ((decide (u.val < 6) && decide (v.val < 6)) ||
      ((u == 6) && decide (v.val < 3)) || ((v == 6) && decide (u.val < 3)) ||
      ((u == 7) && decide (3 ≤ v.val) && decide (v.val < 6)) ||
      ((v == 7) && decide (3 ≤ u.val) && decide (u.val < 6)) ||
      ((u == 8) && ((v == 0) || (v == 3))) || ((v == 8) && ((u == 0) || (u == 3))) ||
      ((u == 9) && ((v == 0) || (v == 4))) || ((v == 9) && ((u == 0) || (u == 4))))

/-- Concrete 10-vertex simple graph on `Fin 10` witnessing all hypotheses of the clique-extension
WQH theorem on `witnessPartition10`. -/
def cliqueWitnessGraph : SimpleGraph (Fin 10) where
  Adj u v := cliqueWitnessAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable decidable adjacency instance on `cliqueWitnessGraph`. -/
instance instDecidableRelCliqueWitnessGraphAdj : DecidableRel cliqueWitnessGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable (cliqueWitnessAdjBool u v = true)

/-- `cliqueWitnessGraph` is WQH-type with respect to `witnessPartition10`. -/
lemma isWQHType_cliqueWitnessGraph : IsWQHType cliqueWitnessGraph witnessPartition10 := by
  rw [isWQHType_def]
  simp_rw [setDegree_eq_card_filter]
  decide

/-- The switching set `witnessPartition10.S = {0, 1, 2, 3, 4, 5}` is a clique in
`cliqueWitnessGraph`. -/
lemma isClique_cliqueWitnessGraph_S :
    cliqueWitnessGraph.IsClique (witnessPartition10.S : Set (Fin 10)) := by
  change ∀ x ∈ witnessPartition10.S, ∀ y ∈ witnessPartition10.S, x ≠ y →
    cliqueWitnessGraph.Adj x y
  rw [WQHPartition.S_def]
  decide

/-- Explicit `D₃`-type count asymmetry in `cliqueWitnessGraph` at degree `8` and subset `{8, 9}`:
vertex `0 ∈ C₁` has degree `8` and `D₃`-neighbourhood `{8, 9}`, whereas no vertex in `C₂` has
degree `8`. -/
lemma d3TypeCount_cliqueWitnessGraph_eight :
    d3TypeCount cliqueWitnessGraph witnessPartition10 0 8 {8, 9} = 1 ∧
      d3TypeCount cliqueWitnessGraph witnessPartition10 1 8 {8, 9} = 0 := by
  rw [d3TypeCount_def, d3TypeCount_def, WQHPartition.side_zero, WQHPartition.side_one]
  simp_rw [d3Type_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  decide

/-- `cliqueWitnessGraph` satisfies the degree-refined `D₃`-type asymmetry hypothesis on
`witnessPartition10`. -/
lemma exists_d3TypeCount_ne_cliqueWitnessGraph :
    ∃ s : ℤ,
      (fun A : {A : Finset (Fin 10) // A ⊆ witnessPartition10.D₃} ↦
        d3TypeCount cliqueWitnessGraph witnessPartition10 0 s A.1) ≠
      (fun A : {A : Finset (Fin 10) // A ⊆ witnessPartition10.D₃} ↦
        d3TypeCount cliqueWitnessGraph witnessPartition10 1 s A.1) := by
  have hsub : ({8, 9} : Finset (Fin 10)) ⊆ witnessPartition10.D₃ := by decide
  refine ⟨8, fun heq ↦ ?_⟩
  have h := congrFun heq ⟨{8, 9}, hsub⟩
  dsimp only at h
  have hc := d3TypeCount_cliqueWitnessGraph_eight
  omega

/-- Every vertex in `witnessPartition10.D₃` has a non-neighbour in `witnessPartition10.S` inside
`cliqueWitnessGraph`. -/
lemma forall_D₃_exists_nonAdj_S_cliqueWitnessGraph :
    ∀ w ∈ witnessPartition10.D₃, ∃ s ∈ witnessPartition10.S, ¬ cliqueWitnessGraph.Adj w s := by
  rw [WQHPartition.S_def]
  decide

/-- For every `t ≥ 2`, `cliqueExt cliqueWitnessGraph t` and its WQH-switched graph are concrete
cospectral non-isomorphic graphs, and `cliqueExt cliqueWitnessGraph t` is not determined by its
adjacency spectrum. -/
theorem cliqueWitnessGraph_cliqueExt_cospectral_noniso {t : ℕ} (ht : 2 ≤ t) :
    IsWQHType (cliqueExt cliqueWitnessGraph t) (cliqueExtWQHPartition witnessPartition10 t) ∧
      (cliqueExt cliqueWitnessGraph t).AreCospectral
        (wqhSwitch (cliqueExt cliqueWitnessGraph t)
          (cliqueExtWQHPartition witnessPartition10 t)) ∧
      IsEmpty (cliqueExt cliqueWitnessGraph t ≃g
        wqhSwitch (cliqueExt cliqueWitnessGraph t)
          (cliqueExtWQHPartition witnessPartition10 t)) ∧
      ¬ (cliqueExt cliqueWitnessGraph t).IsDeterminedBySpectrum := by
  obtain ⟨hD_pos, hD_eq, hC⟩ := witnessPartition10_cards
  obtain ⟨hWQH, hcos, hempty⟩ := cliqueExt_wqhSwitch_cospectral_noniso
    isWQHType_cliqueWitnessGraph ht hD_pos hD_eq hC isClique_cliqueWitnessGraph_S
    exists_d3TypeCount_ne_cliqueWitnessGraph forall_D₃_exists_nonAdj_S_cliqueWitnessGraph
  exact ⟨hWQH, hcos, hempty,
    not_isDeterminedBySpectrum_cliqueExt isWQHType_cliqueWitnessGraph ht hD_pos hD_eq hC
      isClique_cliqueWitnessGraph_S exists_d3TypeCount_ne_cliqueWitnessGraph
      forall_D₃_exists_nonAdj_S_cliqueWitnessGraph⟩

/-! #### 5B. Weak-Tensor and Coclique-Extension Witness on `Fin 10` -/

/-- Boolean adjacency test for `weakTensorWitnessGraph` on `Fin 10`: `{0, 1, 2, 3, 4, 5}` is
independent, `6` joins `{0, 1, 2}`, `7` joins `{3, 4, 5}`, `8` joins `{0, 3}`, and `9` joins
`{0, 4}`. -/
def weakTensorWitnessAdjBool (u v : Fin 10) : Bool :=
  (u != v) &&
    (((u == 6) && decide (v.val < 3)) || ((v == 6) && decide (u.val < 3)) ||
      ((u == 7) && decide (3 ≤ v.val) && decide (v.val < 6)) ||
      ((v == 7) && decide (3 ≤ u.val) && decide (u.val < 6)) ||
      ((u == 8) && ((v == 0) || (v == 3))) || ((v == 8) && ((u == 0) || (u == 3))) ||
      ((u == 9) && ((v == 0) || (v == 4))) || ((v == 9) && ((u == 0) || (u == 4))))

/-- Concrete 10-vertex bipartite simple graph on `Fin 10` witnessing all hypotheses of the
weak-tensor and coclique-extension WQH theorems on `witnessPartition10`. -/
def weakTensorWitnessGraph : SimpleGraph (Fin 10) where
  Adj u v := weakTensorWitnessAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable decidable adjacency instance on `weakTensorWitnessGraph`. -/
instance instDecidableRelWeakTensorWitnessGraphAdj :
    DecidableRel weakTensorWitnessGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable (weakTensorWitnessAdjBool u v = true)

/-- `weakTensorWitnessGraph` is WQH-type with respect to `witnessPartition10`. -/
lemma isWQHType_weakTensorWitnessGraph : IsWQHType weakTensorWitnessGraph witnessPartition10 := by
  rw [isWQHType_def]
  simp_rw [setDegree_eq_card_filter]
  decide

/-- Every vertex `u ∈ witnessPartition10.S` has `setDegree` equal to `0` into both `C₁` and `C₂`
in `weakTensorWitnessGraph`. -/
lemma setDegree_weakTensorWitnessGraph_S_zero :
    (∀ u ∈ witnessPartition10.S,
      setDegree weakTensorWitnessGraph witnessPartition10.C₁ u = 0 ∧
        setDegree weakTensorWitnessGraph witnessPartition10.C₂ u = 0) ∧
    (∀ u ∈ witnessPartition10.S,
      setDegree weakTensorWitnessGraph witnessPartition10.C₁ u =
        setDegree weakTensorWitnessGraph witnessPartition10.C₂ u) := by
  rw [WQHPartition.S_def]
  simp_rw [setDegree_eq_card_filter]
  decide

private lemma weakTensorWitnessBaseIso_map_rel :
    ∀ a b : Fin 10,
      (wqhSwitch weakTensorWitnessGraph witnessPartition10).Adj
        (Equiv.swap 6 7 a) (Equiv.swap 6 7 b) ↔
        weakTensorWitnessGraph.Adj a b := by
  simp_rw [wqhSwitch_def, WQHPartition.S_def]
  decide

/-- Explicit graph isomorphism `weakTensorWitnessGraph ≃g wqhSwitch weakTensorWitnessGraph
witnessPartition10` given by `Equiv.swap 6 7`, showing that base WQH switching on
`weakTensorWitnessGraph` yields an isomorphic graph while fixing `witnessPartition10.S`
pointwise. -/
def weakTensorWitnessBaseIso :
    weakTensorWitnessGraph ≃g wqhSwitch weakTensorWitnessGraph witnessPartition10 where
  toEquiv := Equiv.swap 6 7
  map_rel_iff' {a b} := weakTensorWitnessBaseIso_map_rel a b

/-- `weakTensorWitnessGraph` satisfies the external common-neighbour multiset invariance condition
across `witnessPartition10.S`. -/
lemma extCommonNeighborMultiset_weakTensorWitnessGraph_eq :
    extCommonNeighborMultiset weakTensorWitnessGraph witnessPartition10.S =
      extCommonNeighborMultiset (wqhSwitch weakTensorWitnessGraph witnessPartition10)
        witnessPartition10.S := by
  rw [extCommonNeighborMultiset_def, extCommonNeighborMultiset_def]
  refine commonNeighborMultiset_congr ?_
  simp_rw [commonNeighborsCount_eq_card_filter, wqhSwitch_def, WQHPartition.S_def]
  decide

private lemma rowSwitchedMatrix_mul_adjMatrix_eq_card_filter {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {P : WQHPartition V}
    (hG : IsWQHType G P) (hW1 : ∀ u ∈ P.S, setDegree G P.C₁ u = setDegree G P.C₂ u)
    (x y : V) :
    (rowSwitchedMatrix G P * G.adjMatrix ℝ) x y =
      ((Finset.univ.filter fun z : V ↦
        (if x ∈ P.S ∧ z ∈ P.D₁ ∪ P.D₂ then (wqhSwitch G P).Adj x z else G.Adj x z) ∧
          G.Adj z y).card : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ z : V, rowSwitchedMatrix G P x z * G.adjMatrix ℝ z y =
      if (if x ∈ P.S ∧ z ∈ P.D₁ ∪ P.D₂ then (wqhSwitch G P).Adj x z else G.Adj x z) ∧
        G.Adj z y then 1 else 0 := fun z ↦ by
    rw [rowSwitchedMatrix_apply hG hW1 x z]
    by_cases hcut : x ∈ P.S ∧ z ∈ P.D₁ ∪ P.D₂
    · simp only [hcut, ↓reduceIte, true_and, SimpleGraph.adjMatrix_apply]
      by_cases hw : (wqhSwitch G P).Adj x z <;> by_cases hGz : G.Adj z y <;> simp [hw, hGz]
    · simp only [hcut, ↓reduceIte, SimpleGraph.adjMatrix_apply]
      by_cases hg : G.Adj x z <;> by_cases hGz : G.Adj z y <;> simp [hg, hGz]
  simp_rw [hterm]
  simp [Finset.sum_boole]

/-- `weakTensorWitnessGraph` satisfies the row-switched supremum bound on `witnessPartition10.S`,
witnessed at vertex `0` where `degree 0 = 3` while every entry on `S × S` is at most `2`. -/
lemma exists_sSup_rowSwitchedMatrix_lt_weakTensorWitnessGraph :
    ∃ x₀ ∈ witnessPartition10.S,
      sSup ((fun p : Fin 10 × Fin 10 ↦
        (rowSwitchedMatrix weakTensorWitnessGraph witnessPartition10 *
          weakTensorWitnessGraph.adjMatrix ℝ) p.1 p.2) ''
        ((witnessPartition10.S : Set (Fin 10)) ×ˢ (witnessPartition10.S : Set (Fin 10)))) <
        (weakTensorWitnessGraph.degree x₀ : ℝ) := by
  rw [exists_sSup_rowSwitchedMatrix_lt_iff]
  have hx₀ : (0 : Fin 10) ∈ witnessPartition10.S := by rw [WQHPartition.S_def]; decide
  have hdeg₀ : weakTensorWitnessGraph.degree 0 = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    decide
  have hlt_nat : ∀ x ∈ witnessPartition10.S, ∀ y ∈ witnessPartition10.S,
      (Finset.univ.filter fun z : Fin 10 ↦
        (if x ∈ witnessPartition10.S ∧ z ∈ witnessPartition10.D₁ ∪ witnessPartition10.D₂ then
          (wqhSwitch weakTensorWitnessGraph witnessPartition10).Adj x z
        else weakTensorWitnessGraph.Adj x z) ∧
          weakTensorWitnessGraph.Adj z y).card < 3 := by
    simp_rw [wqhSwitch_def, WQHPartition.S_def]
    decide
  refine ⟨0, hx₀, fun x hx y hy ↦ ?_⟩
  rw [rowSwitchedMatrix_mul_adjMatrix_eq_card_filter isWQHType_weakTensorWitnessGraph
      setDegree_weakTensorWitnessGraph_S_zero.2 x y, hdeg₀]
  exact_mod_cast hlt_nat x hx y hy

/-- Concrete applications on `weakTensorWitnessGraph`: even though `weakTensorWitnessGraph` is
isomorphic to its own base WQH-switched graph via `weakTensorWitnessBaseIso`, its weak tensor
products with $P_3$ and $K_m$ (`3 ≤ m`) and its $t$-coclique extensions (`2 ≤ t`) have
cospectral non-isomorphic mates and fail to be determined by their adjacency spectra. -/
theorem weakTensorWitnessGraph_applications {m t : ℕ} (hm : 3 ≤ m) (ht : 2 ≤ t) :
    ((weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph weakTensorWitnessGraph).AreCospectral
        (wqhSwitch (weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph weakTensorWitnessGraph)
          (fibreWQHPartition (SimpleGraph.pathGraph 3).toLoopedGraph witnessPartition10 0)) ∧
      IsEmpty (weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph weakTensorWitnessGraph ≃g
        wqhSwitch (weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph weakTensorWitnessGraph)
          (fibreWQHPartition (SimpleGraph.pathGraph 3).toLoopedGraph witnessPartition10 0)) ∧
      ¬ (weakTensorProd (SimpleGraph.pathGraph 3).toLoopedGraph
          weakTensorWitnessGraph).IsDeterminedBySpectrum) ∧
    ((weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph weakTensorWitnessGraph).AreCospectral
        (wqhSwitch (weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph weakTensorWitnessGraph)
          (fibreWQHPartition (⊤ : SimpleGraph (Fin m)).toLoopedGraph witnessPartition10
            ⟨0, by omega⟩)) ∧
      IsEmpty (weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph weakTensorWitnessGraph ≃g
        wqhSwitch (weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph weakTensorWitnessGraph)
          (fibreWQHPartition (⊤ : SimpleGraph (Fin m)).toLoopedGraph witnessPartition10
            ⟨0, by omega⟩)) ∧
      ¬ (weakTensorProd (⊤ : SimpleGraph (Fin m)).toLoopedGraph
          weakTensorWitnessGraph).IsDeterminedBySpectrum) ∧
    ((∃ (H' : SimpleGraph (Fin 10 × Fin t)) (_ : DecidableRel H'.Adj),
        (cocliqueExt weakTensorWitnessGraph t).AreCospectral H' ∧
          IsEmpty (cocliqueExt weakTensorWitnessGraph t ≃g H')) ∧
      ¬ (cocliqueExt weakTensorWitnessGraph t).IsDeterminedBySpectrum) := by
  have hG := isWQHType_weakTensorWitnessGraph
  have hW1 := setDegree_weakTensorWitnessGraph_S_zero.2
  have hW2 := extCommonNeighborMultiset_weakTensorWitnessGraph_eq
  have hW3 := exists_sSup_rowSwitchedMatrix_lt_weakTensorWitnessGraph
  have hD := witnessPartition10_cards.2.1
  exact ⟨pathGraph_three_weakTensorProd_cospectral_noniso hG hW1 hW2 hW3 hD,
    completeGraph_weakTensorProd_cospectral_noniso hG hW1 hW2 hW3 hD hm,
    cocliqueExt_exists_cospectral_noniso hG hW1 hW2 hW3 hD ht,
    not_isDeterminedBySpectrum_cocliqueExt hG hW1 hW2 hW3 hD ht⟩

end ConcreteWitnesses

end Papers.arxiv_2606_13510
