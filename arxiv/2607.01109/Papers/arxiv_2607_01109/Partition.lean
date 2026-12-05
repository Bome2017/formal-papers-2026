module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Aliabadi, Elliot Krop, "A $2/3$
   Bound for Vizing's Conjecture", arXiv:2607.01109, https://arxiv.org/abs/2607.01109. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01109.Prelims

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The Partition Framework and Counting Inequalities

Formalizes Section 3 of Mohsen Aliabadi and Elliot Krop,
*A $2/3$ Bound for Vizing's Conjecture* (`arXiv:2607.01109`): the partition of $V(H)$ into
packing parts $N_H[p]$ ($p \in P$) and leftover parts $\pi_q \subseteq N_H[q] \cap W$
($q \in Q$), vertical domination sets $L_i$, layer counts $(a, b, w)$, and the six counting
lemmas underlying Theorems 1.1 and 1.4.

## Main declarations

- **Setting 3.1**: `leftoverRegion`, `IsLeftoverPartition`,
  `exists_isLeftoverPartition`, `partDomSet`, `IsVerticallyDominated`, `verticallyDominatedSet`,
  `packingLayerCard`, `packingNeighborLayerCard`, `leftoverLayerCard`, `card_eq_layer_sum`,
  `sum_packing_partDomSet_card`, `sum_leftover_partDomSet_card`.
- **Lemma 3.2**: `horizontal_domination`,
  `subsetDominationNumber_compl_verticallyDominatedSet_le`.
- **Lemma 3.3**:
  `verticallyDominatedSet_closedNeighbor_eq_empty`, `dominationNumber_le_packing_partDomSet_card`.
- **Lemma 3.4**: `sum_card_verticallyDominatedSet_le`.
- **Lemma 3.5**: `packing_blocks_bound`.
- **Lemma 3.6**: `second_count_packing`,
  `second_count_packing_function`.
- **Lemma 3.7**: `leftover_parts_packing`,
  `leftover_parts_packing_function`.

## Source correspondence

Corresponds to `Aliabadi_Krop_two-thirds_bound_for_Vizing_s_conjecture.tex`
(`arXiv:2607.01109`, Section 3, lines 365–581):
- `\label{setting:partition}` (L367–414): `leftoverRegion`, `IsLeftoverPartition`,
  `exists_isLeftoverPartition`, `partDomSet`, `IsVerticallyDominated`, `verticallyDominatedSet`,
  `packingLayerCard`, `packingNeighborLayerCard`, `leftoverLayerCard`, `card_eq_layer_sum`,
  `sum_packing_partDomSet_card`, `sum_leftover_partDomSet_card`
- `\label{lem:horizontal}` (L419–435): `horizontal_domination`,
  `subsetDominationNumber_compl_verticallyDominatedSet_le`
- `\label{lem:packing-L-empty}` (L437–448): `verticallyDominatedSet_closedNeighbor_eq_empty`,
  `dominationNumber_le_packing_partDomSet_card`
- `\label{lem:sum-L}` (L454–489): `sum_card_verticallyDominatedSet_le`
- `\label{lem:packing-blocks}` (L493–503): `packing_blocks_bound`
- `\label{lem:second-count}` (`\label{eq:second-rho}`, L505–544):
  `second_count_packing`, `second_count_packing_function`
- `\label{lem:leftover}` (`\label{eq:leftover-rho}`, L546–568):
  `leftover_parts_packing`, `leftover_parts_packing_function`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01109

open SimpleGraph

/-! ### 1. Partition Definitions and Setting 3.1 Identities -/

section PartitionDefs

variable {V W : Type*}

/-- The leftover vertex set $W := V(H) \setminus N_H[P]$ outside the closed neighborhood of a
`2`-packing `P` in `H`. -/
def leftoverRegion (H : SimpleGraph W) (P : Finset W) : Set W :=
  Set.univ \ H.setClosedNeighborSet (P : Set W)

/-- Definitional expansion of `leftoverRegion`. -/
lemma leftoverRegion_def (H : SimpleGraph W) (P : Finset W) :
    leftoverRegion H P = Set.univ \ H.setClosedNeighborSet (P : Set W) := by rfl

@[simp]
lemma mem_leftoverRegion (H : SimpleGraph W) (P : Finset W) (u : W) :
    u ∈ leftoverRegion H P ↔ u ∉ H.setClosedNeighborSet (P : Set W) := by
  simp [leftoverRegion_def]

/-- A family `π : W → Finset W` indexed by `Q` is a **leftover partition** of
$W = V(H) \setminus N_H[P]$ if each part $\pi_q$ is contained in $N_H[q] \cap W$, the parts
$\pi_q$ ($q \in Q$) are pairwise disjoint, and their union is $W$. -/
def IsLeftoverPartition (H : SimpleGraph W) (P Q : Finset W) (π : W → Finset W) : Prop :=
  (∀ q ∈ Q, (π q : Set W) ⊆ H.closedNeighborSet q ∩ leftoverRegion H P) ∧
    (Q : Set W).PairwiseDisjoint π ∧
    ∀ u : W, u ∈ leftoverRegion H P ↔ ∃ q ∈ Q, u ∈ π q

/-- Definitional expansion of `IsLeftoverPartition`. -/
lemma isLeftoverPartition_def (H : SimpleGraph W) (P Q : Finset W) (π : W → Finset W) :
    IsLeftoverPartition H P Q π =
      ((∀ q ∈ Q, (π q : Set W) ⊆ H.closedNeighborSet q ∩ leftoverRegion H P) ∧
        (Q : Set W).PairwiseDisjoint π ∧
        ∀ u : W, u ∈ leftoverRegion H P ↔ ∃ q ∈ Q, u ∈ π q) := by rfl

@[simp]
lemma isLeftoverPartition_iff (H : SimpleGraph W) (P Q : Finset W) (π : W → Finset W) :
    IsLeftoverPartition H P Q π ↔
      (∀ q ∈ Q, (π q : Set W) ⊆ H.closedNeighborSet q ∩ leftoverRegion H P) ∧
        (Q : Set W).PairwiseDisjoint π ∧
        ∀ u : W, u ∈ leftoverRegion H P ↔ ∃ q ∈ Q, u ∈ π q := by rfl

/-- Any finset `Q` dominating `leftoverRegion H P` induces a leftover partition of
`leftoverRegion H P`. -/
theorem exists_isLeftoverPartition [Finite W] (H : SimpleGraph W) (P Q : Finset W)
    (hQ : H.IsSubsetDominatingSet (leftoverRegion H P) (Q : Set W)) :
    ∃ π : W → Finset W, IsLeftoverPartition H P Q π := by
  classical
  have : Fintype W := Fintype.ofFinite W
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q₀, _⟩
  · refine ⟨fun _ ↦ ∅, ?_, ?_, fun u ↦ ?_⟩
    · intro q hq; exact absurd hq (Finset.notMem_empty q)
    · simp
    · simp only [Finset.notMem_empty, false_and, exists_false, iff_false]
      intro hu
      have hdom := (H.isSubsetDominatingSet_iff _ _).mp hQ u hu
      simp at hdom
  · have hpick : ∀ u : W, u ∈ leftoverRegion H P → ∃ q ∈ Q, u ∈ H.closedNeighborSet q := by
      intro u hu
      rcases (H.isSubsetDominatingSet_iff _ _).mp hQ u hu with huQ | ⟨q, hqQ, hadj⟩
      · exact ⟨u, Finset.mem_coe.mp huQ, H.self_mem_closedNeighborSet u⟩
      · exact ⟨q, Finset.mem_coe.mp hqQ, (H.mem_closedNeighborSet q u).mpr (Or.inr hadj)⟩
    let assign : W → W := fun u ↦
      if hu : u ∈ leftoverRegion H P then (hpick u hu).choose else q₀
    let π : W → Finset W := fun q ↦
      Finset.univ.filter fun u ↦ u ∈ leftoverRegion H P ∧ assign u = q
    refine ⟨π, ?_, ?_, ?_⟩
    · intro q _ u hu
      rw [Finset.mem_coe, Finset.mem_filter] at hu
      obtain ⟨_, huW, hassign⟩ := hu
      have hspec := (hpick u huW).choose_spec
      simp only [assign, huW, ↓reduceDIte] at hassign
      exact ⟨hassign ▸ hspec.2, huW⟩
    · intro q₁ _ q₂ _ hne
      refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
      rw [Finset.mem_filter] at hu₁ hu₂
      exact hu₁.2.2.symm.trans hu₂.2.2
    · intro u
      constructor
      · intro huW
        have hspec := (hpick u huW).choose_spec
        refine ⟨(hpick u huW).choose, hspec.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huW, ?_⟩⟩
        simp only [assign, huW, ↓reduceDIte]
      · rintro ⟨q, _, huq⟩
        exact (Finset.mem_filter.mp huq).2.1

/-- The portion $D \cap (V(G) \times S)$ of a dominating finset `D` lying above a vertex set
`S ⊆ V(H)`. -/
noncomputable def partDomSet (D : Finset (V × W)) (S : Set W) : Finset (V × W) := by
  classical exact D.filter fun x ↦ x.2 ∈ S

@[simp]
lemma mem_partDomSet (D : Finset (V × W)) (S : Set W) (x : V × W) :
    x ∈ partDomSet D S ↔ x ∈ D ∧ x.2 ∈ S := by
  classical simp [partDomSet]

/-- The cell $C_g^S = \{g\} \times S$ is **vertically dominated** by `D` if every $h \in S$ has
a neighbor $h' \notin S$ with $(g, h') \in D$. -/
def IsVerticallyDominated (H : SimpleGraph W) (D : Finset (V × W)) (S : Set W) (g : V) : Prop :=
  ∀ h ∈ S, ∃ h' : W, h' ∉ S ∧ (g, h') ∈ D ∧ H.Adj h h'

/-- Definitional expansion of `IsVerticallyDominated`. -/
lemma isVerticallyDominated_def (H : SimpleGraph W) (D : Finset (V × W)) (S : Set W) (g : V) :
    IsVerticallyDominated H D S g =
      (∀ h ∈ S, ∃ h' : W, h' ∉ S ∧ (g, h') ∈ D ∧ H.Adj h h') := by rfl

@[simp]
lemma isVerticallyDominated_iff (H : SimpleGraph W) (D : Finset (V × W)) (S : Set W) (g : V) :
    IsVerticallyDominated H D S g ↔
      ∀ h ∈ S, ∃ h' : W, h' ∉ S ∧ (g, h') ∈ D ∧ H.Adj h h' := by rfl

/-- The set $L_S = \{g \in V(G) : C_g^S \text{ is vertically dominated}\}$ of fibers where the
cell over `S` is vertically dominated by `D`. -/
noncomputable def verticallyDominatedSet [Fintype V] (H : SimpleGraph W)
    (D : Finset (V × W)) (S : Set W) : Finset V := by
  classical exact Finset.univ.filter (IsVerticallyDominated H D S)

@[simp]
lemma mem_verticallyDominatedSet [Fintype V] (H : SimpleGraph W) (D : Finset (V × W))
    (S : Set W) (g : V) :
    g ∈ verticallyDominatedSet H D S ↔ IsVerticallyDominated H D S g := by
  classical simp [verticallyDominatedSet]

/-- Layer count $a := |D \cap (V(G) \times P)|$. -/
noncomputable def packingLayerCard (D : Finset (V × W)) (P : Finset W) : ℕ :=
  (partDomSet D (P : Set W)).card

/-- Layer count $b := |D \cap (V(G) \times (N_H[P] \setminus P))|$. -/
noncomputable def packingNeighborLayerCard (H : SimpleGraph W) (D : Finset (V × W))
    (P : Finset W) : ℕ :=
  (partDomSet D (H.setClosedNeighborSet (P : Set W) \ (P : Set W))).card

/-- Layer count $w := |D \cap (V(G) \times W)|$. -/
noncomputable def leftoverLayerCard (H : SimpleGraph W) (D : Finset (V × W))
    (P : Finset W) : ℕ :=
  (partDomSet D (leftoverRegion H P)).card

/-- Layer partition identity $|D| = a + b + w$. -/
theorem card_eq_layer_sum (H : SimpleGraph W) (D : Finset (V × W)) (P : Finset W) :
    D.card = packingLayerCard D P + packingNeighborLayerCard H D P + leftoverLayerCard H D P := by
  classical
  let A := partDomSet D (P : Set W)
  let B := partDomSet D (H.setClosedNeighborSet (P : Set W) \ (P : Set W))
  let C := partDomSet D (leftoverRegion H P)
  have hP_sub : (P : Set W) ⊆ H.setClosedNeighborSet (P : Set W) := fun x hx ↦
    (H.mem_setClosedNeighborSet _ x).mpr (Or.inl hx)
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_
    rw [mem_partDomSet] at hxA hxB
    exact hxB.2.2 hxA.2
  have hABC : Disjoint (A ∪ B) C := by
    refine Finset.disjoint_left.mpr fun x hxAB hxC ↦ ?_
    rw [Finset.mem_union, mem_partDomSet, mem_partDomSet] at hxAB
    rw [mem_partDomSet, mem_leftoverRegion] at hxC
    rcases hxAB with ⟨_, hxP⟩ | ⟨_, hxN, _⟩
    · exact hxC.2 (hP_sub hxP)
    · exact hxC.2 hxN
  have hunion : A ∪ B ∪ C = D := by
    ext x
    simp only [Finset.mem_union, mem_partDomSet, mem_leftoverRegion, Set.mem_sdiff, A, B, C]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hxD
      by_cases hxN : x.2 ∈ H.setClosedNeighborSet (P : Set W)
      · by_cases hxP : x.2 ∈ (P : Set W)
        · exact Or.inl (Or.inl ⟨hxD, hxP⟩)
        · exact Or.inl (Or.inr ⟨hxD, hxN, hxP⟩)
      · exact Or.inr ⟨hxD, hxN⟩
  rw [packingLayerCard, packingNeighborLayerCard, leftoverLayerCard, ← Finset.card_union_of_disjoint
    hAB, ← Finset.card_union_of_disjoint hABC, hunion]

/-- Sum of packing part sizes: when `P` is a `2`-packing of `H`,
$\sum_{p \in P} |D_p| = a + b$. -/
theorem sum_packing_partDomSet_card (H : SimpleGraph W) (D : Finset (V × W)) (P : Finset W)
    (hP : H.IsTwoPacking (P : Set W)) :
    ∑ p ∈ P, (partDomSet D (H.closedNeighborSet p)).card =
      packingLayerCard D P + packingNeighborLayerCard H D P := by
  classical
  have hdisj : (P : Set W).PairwiseDisjoint fun p ↦ partDomSet D (H.closedNeighborSet p) := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [mem_partDomSet] at hx₁ hx₂
    exact Set.disjoint_left.mp ((H.isTwoPacking_iff _).mp hP hp₁ hp₂ hne) hx₁.2 hx₂.2
  rw [← Finset.card_biUnion hdisj]
  let A := partDomSet D (P : Set W)
  let B := partDomSet D (H.setClosedNeighborSet (P : Set W) \ (P : Set W))
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_
    rw [mem_partDomSet] at hxA hxB
    exact hxB.2.2 hxA.2
  rw [packingLayerCard, packingNeighborLayerCard, ← Finset.card_union_of_disjoint hAB]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, mem_partDomSet, Finset.mem_union, Set.mem_sdiff, A, B]
  constructor
  · rintro ⟨p, hpP, hxD, hxN⟩
    have hxNP : x.2 ∈ H.setClosedNeighborSet (P : Set W) := by
      rw [H.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
      exact Set.mem_biUnion (Finset.mem_coe.mpr hpP) hxN
    by_cases hxP : x.2 ∈ (P : Set W)
    · exact Or.inl ⟨hxD, hxP⟩
    · exact Or.inr ⟨hxD, hxNP, hxP⟩
  · rintro (⟨hxD, hxP⟩ | ⟨hxD, hxNP, _⟩)
    · exact ⟨x.2, Finset.mem_coe.mp hxP, hxD, H.self_mem_closedNeighborSet x.2⟩
    · rw [H.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂] at hxNP
      obtain ⟨p, hpP, hxp⟩ := hxNP
      exact ⟨p, Finset.mem_coe.mp hpP, hxD, hxp⟩

/-- Sum of leftover part sizes: for any leftover partition `π` indexed by `Q`,
$\sum_{q \in Q} |D_q| = w$. -/
theorem sum_leftover_partDomSet_card (H : SimpleGraph W) (D : Finset (V × W))
    (P Q : Finset W) (π : W → Finset W) (hπ : IsLeftoverPartition H P Q π) :
    ∑ q ∈ Q, (partDomSet D (π q : Set W)).card = leftoverLayerCard H D P := by
  classical
  have hdisj : (Q : Set W).PairwiseDisjoint fun q ↦ partDomSet D (π q : Set W) := by
    intro q₁ hq₁ q₂ hq₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [mem_partDomSet] at hx₁ hx₂
    exact Finset.disjoint_left.mp (hπ.2.1 hq₁ hq₂ hne)
      (Finset.mem_coe.mp hx₁.2) (Finset.mem_coe.mp hx₂.2)
  rw [← Finset.card_biUnion hdisj, leftoverLayerCard]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, mem_partDomSet, Finset.mem_coe]
  constructor
  · rintro ⟨q, hqQ, hxD, hxq⟩
    exact ⟨hxD, (hπ.2.2 x.2).mpr ⟨q, hqQ, hxq⟩⟩
  · rintro ⟨hxD, hxW⟩
    obtain ⟨q, hqQ, hxq⟩ := (hπ.2.2 x.2).mp hxW
    exact ⟨q, hqQ, hxD, hxq⟩

end PartitionDefs

/-! ### 2. Horizontal Domination, Packing Parts, and Vertical-Domination Sum (Lemmas 3.2–3.4) -/

section HorizontalAndSumL

variable {V W : Type*}

/-- **Lemma 3.2 (horizontal domination)**: for any subset $S \subseteq V(H)$ and any dominating
finset `D` of $G \mathbin{\square} H$, the projection $P_G(D \cap (V(G) \times S))$ dominates
$V(G) \setminus L_S$. -/
theorem horizontal_domination [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} (hD : (G □ H).IsDominatingSet (D : Set (V × W))) (S : Set W) :
    G.IsSubsetDominatingSet (Set.univ \ (verticallyDominatedSet H D S : Set V))
      (Prod.fst '' (partDomSet D S : Set (V × W))) := by
  rw [SimpleGraph.isSubsetDominatingSet_iff]
  intro g hg
  have hgNotL : ¬ IsVerticallyDominated H D S g := by
    intro hL
    exact hg.2 (Finset.mem_coe.mpr ((mem_verticallyDominatedSet H D S g).mpr hL))
  rw [isVerticallyDominated_iff] at hgNotL
  push Not at hgNotL
  obtain ⟨h, hhS, hno⟩ := hgNotL
  by_cases hghD : (g, h) ∈ D
  · exact Or.inl ⟨(g, h), Finset.mem_coe.mpr ((mem_partDomSet D S (g, h)).mpr ⟨hghD, hhS⟩), rfl⟩
  · obtain ⟨⟨g', h'⟩, hmemD, hadj⟩ :=
      (SimpleGraph.isDominatingSet_iff (G □ H) (D : Set (V × W))).mp hD (g, h) hghD
    have hmemD' : (g', h') ∈ D := Finset.mem_coe.mp hmemD
    rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hgg', hhh'⟩ | ⟨hhh', hgg'⟩
    · dsimp only at hhh'
      subst hhh'
      refine Or.inr ⟨g', ⟨(g', h), Finset.mem_coe.mpr ?_, rfl⟩, hgg'.symm⟩
      exact (mem_partDomSet D S (g', h)).mpr ⟨hmemD', hhS⟩
    · dsimp only at hgg'
      subst hgg'
      have hh'S : h' ∈ S := by
        by_contra hh'NotS
        exact hno h' hh'NotS hmemD' hhh'
      exact Or.inl ⟨(g, h'), Finset.mem_coe.mpr ((mem_partDomSet D S (g, h')).mpr ⟨hmemD', hh'S⟩),
        rfl⟩

/-- Consequence of Lemma 3.2: $\gamma_G(V(G) \setminus L_S) \le |D \cap (V(G) \times S)|$. -/
theorem subsetDominationNumber_compl_verticallyDominatedSet_le [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    (hD : (G □ H).IsDominatingSet (D : Set (V × W))) (S : Set W) :
    G.subsetDominationNumber (Set.univ \ (verticallyDominatedSet H D S : Set V)) ≤
      (partDomSet D S).card := by
  classical
  have hdom : G.IsSubsetDominatingSet (Set.univ \ (verticallyDominatedSet H D S : Set V))
      (((partDomSet D S).image Prod.fst : Finset V) : Set V) := by
    rw [Finset.coe_image]
    exact horizontal_domination hD S
  exact (G.subsetDominationNumber_le_of_isSubsetDominatingSet hdom).trans Finset.card_image_le

/-- **Lemma 3.3 (packing parts have empty vertical domination)**: for every $h \in V(H)$,
$L_{N_H[h]} = \varnothing$. -/
theorem verticallyDominatedSet_closedNeighbor_eq_empty [Fintype V] (H : SimpleGraph W)
    (D : Finset (V × W)) (h : W) :
    verticallyDominatedSet H D (H.closedNeighborSet h) = ∅ := by
  ext g
  simp only [mem_verticallyDominatedSet, isVerticallyDominated_iff, Finset.notMem_empty, iff_false]
  push Not
  refine ⟨h, H.self_mem_closedNeighborSet h, fun h' hh'Not _ hadj ↦ hh'Not ?_⟩
  exact (H.mem_closedNeighborSet h h').mpr (Or.inr hadj)

/-- Consequence of Lemma 3.3: for every $h \in V(H)$ and every dominating set `D` of
$G \mathbin{\square} H$, $\gamma(G) \le |D \cap (V(G) \times N_H[h])|$. -/
theorem dominationNumber_le_packing_partDomSet_card [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {D : Finset (V × W)}
    (hD : (G □ H).IsDominatingSet (D : Set (V × W))) (h : W) :
    G.dominationNumber ≤ (partDomSet D (H.closedNeighborSet h)).card := by
  have hle := subsetDominationNumber_compl_verticallyDominatedSet_le hD (H.closedNeighborSet h)
  rw [verticallyDominatedSet_closedNeighbor_eq_empty, Finset.coe_empty, Set.sdiff_empty,
    G.subsetDominationNumber_univ] at hle
  exact hle

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp
  have hunion : s.filter p ∪ s.filter (fun x ↦ ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (em (p x)).imp (And.intro hx) (And.intro hx)⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Lemma 3.4**: for a `2`-packing `P` of `H`, a minimum $W$-dominating set `Q`
($|Q| = \gamma_H(W)$), and a leftover partition `π` of $W = V(H) \setminus N_H[P]$,
$\sum_{q \in Q} |L_q| \le |D| - a = b + w$. -/
theorem sum_card_verticallyDominatedSet_le [Fintype V] [Fintype W]
    {H : SimpleGraph W} {D : Finset (V × W)} {P Q : Finset W} {π : W → Finset W}
    (hQcard : Q.card = H.subsetDominationNumber (leftoverRegion H P))
    (hπ : IsLeftoverPartition H P Q π) :
    ∑ q ∈ Q, (verticallyDominatedSet H D (π q : Set W)).card ≤
      packingNeighborLayerCard H D P + leftoverLayerCard H D P := by
  classical
  let Dg : V → Finset (V × W) := fun g ↦ D.filter fun x ↦ x.1 = g
  let mg : V → ℕ := fun g ↦ (Q.filter fun q ↦ g ∈ verticallyDominatedSet H D (π q : Set W)).card
  have hswap : ∑ q ∈ Q, (verticallyDominatedSet H D (π q : Set W)).card = ∑ g : V, mg g := by
    have h1 : ∀ q ∈ Q, (verticallyDominatedSet H D (π q : Set W)).card =
        ∑ g : V, if g ∈ verticallyDominatedSet H D (π q : Set W) then 1 else 0 := by
      intro q _
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [mg, Finset.sum_boole, Nat.cast_id]
  have hfiber_bound : ∀ g : V, mg g ≤ ((Dg g).filter fun x ↦ x.2 ∉ P).card := by
    intro g
    let X : Finset W := ((Dg g).image Prod.snd) \ P
    let Qnot : Finset W := Q.filter fun q ↦ g ∉ verticallyDominatedSet H D (π q : Set W)
    let Y : Finset W := X ∪ Qnot
    have hY_dom : H.IsSubsetDominatingSet (leftoverRegion H P) (Y : Set W) := by
      rw [SimpleGraph.isSubsetDominatingSet_iff]
      intro u huW
      obtain ⟨q, hqQ, huq⟩ := (hπ.2.2 u).mp huW
      by_cases hgL : g ∈ verticallyDominatedSet H D (π q : Set W)
      · rw [mem_verticallyDominatedSet, isVerticallyDominated_iff] at hgL
        obtain ⟨h', hh'Not, hgh'D, hadj⟩ := hgL u (Finset.mem_coe.mpr huq)
        have hh'NotP : h' ∉ P := by
          intro hh'P
          have huNP : u ∈ H.setClosedNeighborSet (P : Set W) :=
            (H.mem_setClosedNeighborSet _ u).mpr (Or.inr ⟨h', Finset.mem_coe.mpr hh'P, hadj.symm⟩)
          exact (mem_leftoverRegion H P u).mp huW huNP
        have hh'X : h' ∈ X := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨(g, h'), ?_, rfl⟩, hh'NotP⟩
          exact Finset.mem_filter.mpr ⟨hgh'D, rfl⟩
        exact Or.inr ⟨h', Finset.mem_coe.mpr (Finset.mem_union_left Qnot hh'X), hadj.symm⟩
      · have hqY : q ∈ Y := Finset.mem_union_right X (Finset.mem_filter.mpr ⟨hqQ, hgL⟩)
        have huNq : u ∈ H.closedNeighborSet q := (hπ.1 q hqQ (Finset.mem_coe.mpr huq)).1
        rcases (H.mem_closedNeighborSet q u).mp huNq with rfl | hadj
        · exact Or.inl (Finset.mem_coe.mpr hqY)
        · exact Or.inr ⟨q, Finset.mem_coe.mpr hqY, hadj⟩
    have hleY : Q.card ≤ Y.card := by
      rw [hQcard]
      exact H.subsetDominationNumber_le_of_isSubsetDominatingSet hY_dom
    have hY_le : Y.card ≤ X.card + Qnot.card := Finset.card_union_le X Qnot
    have hQsplit : mg g + Qnot.card = Q.card :=
      card_filter_add_card_filter_not Q (fun q ↦ g ∈ verticallyDominatedSet H D (π q : Set W))
    have hX_eq : X.card = ((Dg g).filter fun x ↦ x.2 ∉ P).card := by
      have himg : ((Dg g).filter fun x ↦ x.2 ∉ P).image Prod.snd = X := by
        ext h
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff, X, Dg]
        constructor
        · rintro ⟨⟨g', h'⟩, ⟨⟨hD', hg'⟩, hh'P⟩, hh'⟩
          dsimp only at hg' hh'
          subst hg'; subst hh'
          exact ⟨⟨(g', h'), ⟨hD', rfl⟩, rfl⟩, hh'P⟩
        · rintro ⟨⟨⟨g', h'⟩, ⟨hD', hg'⟩, hh'⟩, hh'P⟩
          dsimp only at hg' hh'
          subst hg'; subst hh'
          exact ⟨(g', h'), ⟨⟨hD', rfl⟩, hh'P⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injOn]
      intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
      exact Prod.ext (hx₁.1.2.trans hx₂.1.2.symm) heq
    omega
  have hsum_fibers : ∑ g : V, ((Dg g).filter fun x ↦ x.2 ∉ P).card =
      (D.filter fun x ↦ x.2 ∉ P).card := by
    have hdisj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint
        fun g ↦ (Dg g).filter fun x ↦ x.2 ∉ P := by
      intro g₁ _ g₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      rw [Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
      exact hx₁.1.2.symm.trans hx₂.1.2
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Dg]
    exact ⟨fun ⟨_, ⟨hxD, _⟩, hxP⟩ ↦ ⟨hxD, hxP⟩, fun ⟨hxD, hxP⟩ ↦ ⟨x.1, ⟨hxD, rfl⟩, hxP⟩⟩
  have hcompl_eq : (D.filter fun x ↦ x.2 ∉ P).card =
      packingNeighborLayerCard H D P + leftoverLayerCard H D P := by
    have hD_split : (D.filter fun x ↦ x.2 ∈ P).card + (D.filter fun x ↦ x.2 ∉ P).card = D.card :=
      card_filter_add_card_filter_not D (fun x ↦ x.2 ∈ P)
    have hP_eq : (D.filter fun x ↦ x.2 ∈ P).card = packingLayerCard D P := by
      rw [packingLayerCard]
      congr 1
      ext x
      simp [mem_partDomSet]
    have hlayer := card_eq_layer_sum H D P
    omega
  calc
    ∑ q ∈ Q, (verticallyDominatedSet H D (π q : Set W)).card
        = ∑ g : V, mg g := hswap
    _ ≤ ∑ g : V, ((Dg g).filter fun x ↦ x.2 ∉ P).card :=
          Finset.sum_le_sum fun g _ ↦ hfiber_bound g
    _ = (D.filter fun x ↦ x.2 ∉ P).card := hsum_fibers
    _ = packingNeighborLayerCard H D P + leftoverLayerCard H D P := hcompl_eq

end HorizontalAndSumL

/-! ### 3. The Four Counting Inequalities (Lemmas 3.5–3.7) -/

section CountingInequalities

variable {V W : Type*}

/-- **Lemma 3.5 (Packing blocks)**: $a + b \ge r \cdot \gamma(G)$. -/
theorem packing_blocks_bound [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {P : Finset W}
    (hD : (G □ H).IsDominatingSet (D : Set (V × W)))
    (hP : H.IsTwoPacking (P : Set W)) :
    P.card * G.dominationNumber ≤ packingLayerCard D P + packingNeighborLayerCard H D P := by
  rw [← sum_packing_partDomSet_card H D P hP]
  calc
    P.card * G.dominationNumber = ∑ _p ∈ P, G.dominationNumber := by simp
    _ ≤ ∑ p ∈ P, (partDomSet D (H.closedNeighborSet p)).card :=
          Finset.sum_le_sum fun p _ ↦ dominationNumber_le_packing_partDomSet_card hD p

/-- Helper for Lemma 3.6: for a fixed vertex $p \in V(H)$, letting
$A_p = \{g \in V(G) : D \cap (\{g\} \times N_H(p)) \neq \varnothing\}$, we have
$\gamma(G) \le |D \cap (V(G) \times \{p\})| + \gamma_G(A_p)$ and
$|A_p| \le |D \cap (V(G) \times N_H(p))|$. -/
private lemma single_packing_vertex_split [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} (hD : (G □ H).IsDominatingSet (D : Set (V × W))) (p : W) :
    ∃ A : Finset V,
      G.dominationNumber ≤ (partDomSet D {p}).card + G.subsetDominationNumber (A : Set V) ∧
      A.card ≤ (partDomSet D (H.neighborSet p)).card := by
  classical
  let A : Finset V := (partDomSet D (H.neighborSet p)).image Prod.fst
  refine ⟨A, ?_, Finset.card_image_le⟩
  have hdom : G.IsSubsetDominatingSet (Set.univ \ (A : Set V))
      (((partDomSet D {p}).image Prod.fst : Finset V) : Set V) := by
    rw [SimpleGraph.isSubsetDominatingSet_iff]
    intro g hg
    have hgNotA : g ∉ A := fun h ↦ hg.2 (Finset.mem_coe.mpr h)
    by_cases hgpD : (g, p) ∈ D
    · refine Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(g, p), ?_, rfl⟩))
      exact (mem_partDomSet D {p} (g, p)).mpr ⟨hgpD, rfl⟩
    · obtain ⟨⟨g', h'⟩, hmemD, hadj⟩ :=
        (SimpleGraph.isDominatingSet_iff (G □ H) (D : Set (V × W))).mp hD (g, p) hgpD
      have hmemD' : (g', h') ∈ D := Finset.mem_coe.mp hmemD
      rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hgg', hpp'⟩ | ⟨hpp', hgg'⟩
      · dsimp only at hpp'
        subst hpp'
        refine Or.inr ⟨g', Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(g', p), ?_, rfl⟩), hgg'.symm⟩
        exact (mem_partDomSet D {p} (g', p)).mpr ⟨hmemD', rfl⟩
      · dsimp only at hgg'
        subst hgg'
        exfalso
        refine hgNotA (Finset.mem_image.mpr ⟨(g, h'), ?_, rfl⟩)
        exact (mem_partDomSet D (H.neighborSet p) (g, h')).mpr ⟨hmemD', hpp'⟩
  have h1 : G.subsetDominationNumber (Set.univ \ (A : Set V)) ≤ (partDomSet D {p}).card :=
    (G.subsetDominationNumber_le_of_isSubsetDominatingSet hdom).trans Finset.card_image_le
  have huniv : (Set.univ : Set V) = (Set.univ \ (A : Set V)) ∪ (A : Set V) := by
    ext g; simp
  calc
    G.dominationNumber = G.subsetDominationNumber Set.univ := G.subsetDominationNumber_univ.symm
    _ = G.subsetDominationNumber ((Set.univ \ (A : Set V)) ∪ (A : Set V)) := by rw [← huniv]
    _ ≤ G.subsetDominationNumber (Set.univ \ (A : Set V)) + G.subsetDominationNumber (A : Set V) :=
          G.subsetDominationNumber_union_le _ _
    _ ≤ (partDomSet D {p}).card + G.subsetDominationNumber (A : Set V) :=
          Nat.add_le_add_right h1 _

/-- Partition of `a` across singletons `{p}` for `p ∈ P`. -/
private lemma sum_singleton_partDomSet_card (D : Finset (V × W)) (P : Finset W) :
    ∑ p ∈ P, (partDomSet D {p}).card = packingLayerCard D P := by
  classical
  have hdisj : (P : Set W).PairwiseDisjoint fun p ↦ partDomSet D {p} := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rw [mem_partDomSet, Set.mem_singleton_iff] at hx₁ hx₂
    exact hx₁.2.symm.trans hx₂.2
  rw [← Finset.card_biUnion hdisj, packingLayerCard]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, mem_partDomSet, Set.mem_singleton_iff, Finset.mem_coe]
  exact ⟨fun ⟨p, hpP, hxD, hxp⟩ ↦ ⟨hxD, hxp ▸ hpP⟩, fun ⟨hxD, hxP⟩ ↦ ⟨x.2, hxP, hxD, rfl⟩⟩

/-- Partition of `b` across open neighborhoods `N_H(p)` for `p ∈ P` when `P` is a `2`-packing. -/
private lemma sum_neighborSet_partDomSet_card (H : SimpleGraph W) (D : Finset (V × W))
    (P : Finset W) (hP : H.IsTwoPacking (P : Set W)) :
    ∑ p ∈ P, (partDomSet D (H.neighborSet p)).card = packingNeighborLayerCard H D P := by
  classical
  have hdisj : (P : Set W).PairwiseDisjoint fun p ↦ partDomSet D (H.neighborSet p) := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [mem_partDomSet] at hx₁ hx₂
    exact Set.disjoint_left.mp ((H.isTwoPacking_iff _).mp hP hp₁ hp₂ hne)
      (H.neighborSet_subset_closedNeighborSet p₁ hx₁.2)
      (H.neighborSet_subset_closedNeighborSet p₂ hx₂.2)
  rw [← Finset.card_biUnion hdisj, packingNeighborLayerCard]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, mem_partDomSet, Set.mem_sdiff, Finset.mem_coe]
  constructor
  · rintro ⟨p, hpP, hxD, hxp⟩
    refine ⟨hxD, ?_, ?_⟩
    · exact (H.mem_setClosedNeighborSet _ x.2).mpr (Or.inr ⟨p, Finset.mem_coe.mpr hpP, hxp⟩)
    · intro hxP
      have hne : p ≠ x.2 := H.ne_of_adj hxp
      exact Set.disjoint_left.mp
        ((H.isTwoPacking_iff _).mp hP (Finset.mem_coe.mpr hpP) (Finset.mem_coe.mpr hxP) hne)
        (H.neighborSet_subset_closedNeighborSet p hxp) (H.self_mem_closedNeighborSet x.2)
  · rintro ⟨hxD, hxNP, hxNotP⟩
    rcases (H.mem_setClosedNeighborSet _ x.2).mp hxNP with hxP | ⟨p, hpP, hxp⟩
    · exact absurd (Finset.mem_coe.mp hxP) hxNotP
    · exact ⟨p, Finset.mem_coe.mp hpP, hxD, hxp⟩

/-- **Lemma 3.6, part 1**:
$a + \frac{b}{2} \ge r \left(\gamma(G) - \frac{\rho(G)}{2}\right)$. -/
theorem second_count_packing [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {P : Finset W}
    (hD : (G □ H).IsDominatingSet (D : Set (V × W)))
    (hP : H.IsTwoPacking (P : Set W)) :
    (packingLayerCard D P : ℝ) + (packingNeighborLayerCard H D P : ℝ) / 2 ≥
      (P.card : ℝ) * ((G.dominationNumber : ℝ) - (G.packingNumber : ℝ) / 2) := by
  have hpoint : ∀ p ∈ P,
      (G.dominationNumber : ℝ) ≤
        ((partDomSet D {p}).card : ℝ) +
          (((partDomSet D (H.neighborSet p)).card : ℝ) + (G.packingNumber : ℝ)) / 2 := by
    intro p _
    obtain ⟨A, hdom, hAcard⟩ := single_packing_vertex_split hD p
    have hdomR : (G.dominationNumber : ℝ) ≤
        ((partDomSet D {p}).card : ℝ) + (G.subsetDominationNumber (A : Set V) : ℝ) := by
      exact_mod_cast hdom
    have hAR : (A.card : ℝ) ≤ ((partDomSet D (H.neighborSet p)).card : ℝ) := by
      exact_mod_cast hAcard
    have hbs := subset_domination_bresar_steiner G A
    linarith [hbs.1, hbs.2]
  have hsum : ∑ p ∈ P, (G.dominationNumber : ℝ) ≤
      ∑ p ∈ P, (((partDomSet D {p}).card : ℝ) +
        (((partDomSet D (H.neighborSet p)).card : ℝ) + (G.packingNumber : ℝ)) / 2) :=
    Finset.sum_le_sum hpoint
  have hsum_a : ∑ p ∈ P, ((partDomSet D {p}).card : ℝ) = (packingLayerCard D P : ℝ) := by
    exact_mod_cast sum_singleton_partDomSet_card D P
  have hsum_b : ∑ p ∈ P, ((partDomSet D (H.neighborSet p)).card : ℝ) =
      (packingNeighborLayerCard H D P : ℝ) := by
    exact_mod_cast sum_neighborSet_partDomSet_card H D P hP
  have hrhs : ∑ p ∈ P, (((partDomSet D {p}).card : ℝ) +
      (((partDomSet D (H.neighborSet p)).card : ℝ) + (G.packingNumber : ℝ)) / 2) =
      (packingLayerCard D P : ℝ) + (packingNeighborLayerCard H D P : ℝ) / 2 +
        (P.card : ℝ) * (G.packingNumber : ℝ) / 2 := by
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul, hsum_a, hsum_b]
    ring
  rw [Finset.sum_const, nsmul_eq_mul, hrhs] at hsum
  linarith

/-- **Lemma 3.6, part 2**:
$a + \frac{b}{3} \ge r \left(\gamma(G) - \frac{\rho^{\{2\}}(G)}{3}\right)$. -/
theorem second_count_packing_function [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {P : Finset W}
    (hD : (G □ H).IsDominatingSet (D : Set (V × W)))
    (hP : H.IsTwoPacking (P : Set W)) :
    (packingLayerCard D P : ℝ) + (packingNeighborLayerCard H D P : ℝ) / 3 ≥
      (P.card : ℝ) * ((G.dominationNumber : ℝ) - (G.kPackingNumber 2 : ℝ) / 3) := by
  have hpoint : ∀ p ∈ P,
      (G.dominationNumber : ℝ) ≤
        ((partDomSet D {p}).card : ℝ) +
          (((partDomSet D (H.neighborSet p)).card : ℝ) + (G.kPackingNumber 2 : ℝ)) / 3 := by
    intro p _
    obtain ⟨A, hdom, hAcard⟩ := single_packing_vertex_split hD p
    have hdomR : (G.dominationNumber : ℝ) ≤
        ((partDomSet D {p}).card : ℝ) + (G.subsetDominationNumber (A : Set V) : ℝ) := by
      exact_mod_cast hdom
    have hAR : (A.card : ℝ) ≤ ((partDomSet D (H.neighborSet p)).card : ℝ) := by
      exact_mod_cast hAcard
    have hst := subset_domination_steiner G A
    linarith
  have hsum : ∑ p ∈ P, (G.dominationNumber : ℝ) ≤
      ∑ p ∈ P, (((partDomSet D {p}).card : ℝ) +
        (((partDomSet D (H.neighborSet p)).card : ℝ) + (G.kPackingNumber 2 : ℝ)) / 3) :=
    Finset.sum_le_sum hpoint
  have hsum_a : ∑ p ∈ P, ((partDomSet D {p}).card : ℝ) = (packingLayerCard D P : ℝ) := by
    exact_mod_cast sum_singleton_partDomSet_card D P
  have hsum_b : ∑ p ∈ P, ((partDomSet D (H.neighborSet p)).card : ℝ) =
      (packingNeighborLayerCard H D P : ℝ) := by
    exact_mod_cast sum_neighborSet_partDomSet_card H D P hP
  have hrhs : ∑ p ∈ P, (((partDomSet D {p}).card : ℝ) +
      (((partDomSet D (H.neighborSet p)).card : ℝ) + (G.kPackingNumber 2 : ℝ)) / 3) =
      (packingLayerCard D P : ℝ) + (packingNeighborLayerCard H D P : ℝ) / 3 +
        (P.card : ℝ) * (G.kPackingNumber 2 : ℝ) / 3 := by
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul, hsum_a, hsum_b]
    ring
  rw [Finset.sum_const, nsmul_eq_mul, hrhs] at hsum
  linarith

/-- Helper for Lemma 3.7: for any subset $S \subseteq V(H)$,
$\gamma(G) \le |D_S| + \gamma_G(L_S)$. -/
private lemma dominationNumber_le_partDomSet_add_verticallyDominated [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    (hD : (G □ H).IsDominatingSet (D : Set (V × W))) (S : Set W) :
    G.dominationNumber ≤
      (partDomSet D S).card +
        G.subsetDominationNumber (verticallyDominatedSet H D S : Set V) := by
  have huniv : (Set.univ : Set V) =
      (Set.univ \ (verticallyDominatedSet H D S : Set V)) ∪
        (verticallyDominatedSet H D S : Set V) := by
    ext g; simp
  calc
    G.dominationNumber = G.subsetDominationNumber Set.univ := G.subsetDominationNumber_univ.symm
    _ = G.subsetDominationNumber ((Set.univ \ (verticallyDominatedSet H D S : Set V)) ∪
          (verticallyDominatedSet H D S : Set V)) := by rw [← huniv]
    _ ≤ G.subsetDominationNumber (Set.univ \ (verticallyDominatedSet H D S : Set V)) +
          G.subsetDominationNumber (verticallyDominatedSet H D S : Set V) :=
          G.subsetDominationNumber_union_le _ _
    _ ≤ (partDomSet D S).card +
          G.subsetDominationNumber (verticallyDominatedSet H D S : Set V) :=
          Nat.add_le_add_right (subsetDominationNumber_compl_verticallyDominatedSet_le hD S) _

/-- **Lemma 3.7, part 1**:
$s \gamma(G) \le w + \frac{1}{2} \sum_{q \in Q} |L_q| + \frac{s \rho(G)}{2}$. -/
theorem leftover_parts_packing [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {P Q : Finset W} {π : W → Finset W}
    (hD : (G □ H).IsDominatingSet (D : Set (V × W)))
    (hπ : IsLeftoverPartition H P Q π) :
    (Q.card : ℝ) * (G.dominationNumber : ℝ) ≤
      (leftoverLayerCard H D P : ℝ) +
        (1 / 2 : ℝ) * (∑ q ∈ Q, ((verticallyDominatedSet H D (π q : Set W)).card : ℝ)) +
        (Q.card : ℝ) * (G.packingNumber : ℝ) / 2 := by
  have hpoint : ∀ q ∈ Q,
      (G.dominationNumber : ℝ) ≤
        ((partDomSet D (π q : Set W)).card : ℝ) +
          (((verticallyDominatedSet H D (π q : Set W)).card : ℝ) + (G.packingNumber : ℝ)) / 2 := by
    intro q _
    have h1 := dominationNumber_le_partDomSet_add_verticallyDominated hD (π q : Set W)
    have h1R : (G.dominationNumber : ℝ) ≤
        ((partDomSet D (π q : Set W)).card : ℝ) +
          (G.subsetDominationNumber (verticallyDominatedSet H D (π q : Set W) : Set V) : ℝ) := by
      exact_mod_cast h1
    have hbs := subset_domination_bresar_steiner G (verticallyDominatedSet H D (π q : Set W))
    linarith [hbs.1, hbs.2]
  have hsum : ∑ q ∈ Q, (G.dominationNumber : ℝ) ≤
      ∑ q ∈ Q, (((partDomSet D (π q : Set W)).card : ℝ) +
        (((verticallyDominatedSet H D (π q : Set W)).card : ℝ) + (G.packingNumber : ℝ)) / 2) :=
    Finset.sum_le_sum hpoint
  have hsum_w : ∑ q ∈ Q, ((partDomSet D (π q : Set W)).card : ℝ) =
      (leftoverLayerCard H D P : ℝ) := by
    exact_mod_cast sum_leftover_partDomSet_card H D P Q π hπ
  have hrhs : ∑ q ∈ Q, (((partDomSet D (π q : Set W)).card : ℝ) +
      (((verticallyDominatedSet H D (π q : Set W)).card : ℝ) + (G.packingNumber : ℝ)) / 2) =
      (leftoverLayerCard H D P : ℝ) +
        (1 / 2 : ℝ) * (∑ q ∈ Q, ((verticallyDominatedSet H D (π q : Set W)).card : ℝ)) +
        (Q.card : ℝ) * (G.packingNumber : ℝ) / 2 := by
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul, hsum_w]
    ring
  rw [Finset.sum_const, nsmul_eq_mul, hrhs] at hsum
  exact hsum

/-- **Lemma 3.7, part 2**:
$s \gamma(G) \le w + \frac{1}{3} \sum_{q \in Q} |L_q| + \frac{s \rho^{\{2\}}(G)}{3}$. -/
theorem leftover_parts_packing_function [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {P Q : Finset W} {π : W → Finset W}
    (hD : (G □ H).IsDominatingSet (D : Set (V × W)))
    (hπ : IsLeftoverPartition H P Q π) :
    (Q.card : ℝ) * (G.dominationNumber : ℝ) ≤
      (leftoverLayerCard H D P : ℝ) +
        (1 / 3 : ℝ) * (∑ q ∈ Q, ((verticallyDominatedSet H D (π q : Set W)).card : ℝ)) +
        (Q.card : ℝ) * (G.kPackingNumber 2 : ℝ) / 3 := by
  have hpoint : ∀ q ∈ Q,
      (G.dominationNumber : ℝ) ≤
        ((partDomSet D (π q : Set W)).card : ℝ) +
          (((verticallyDominatedSet H D (π q : Set W)).card : ℝ) +
            (G.kPackingNumber 2 : ℝ)) / 3 := by
    intro q _
    have h1 := dominationNumber_le_partDomSet_add_verticallyDominated hD (π q : Set W)
    have h1R : (G.dominationNumber : ℝ) ≤
        ((partDomSet D (π q : Set W)).card : ℝ) +
          (G.subsetDominationNumber (verticallyDominatedSet H D (π q : Set W) : Set V) : ℝ) := by
      exact_mod_cast h1
    have hst := subset_domination_steiner G (verticallyDominatedSet H D (π q : Set W))
    linarith
  have hsum : ∑ q ∈ Q, (G.dominationNumber : ℝ) ≤
      ∑ q ∈ Q, (((partDomSet D (π q : Set W)).card : ℝ) +
        (((verticallyDominatedSet H D (π q : Set W)).card : ℝ) +
          (G.kPackingNumber 2 : ℝ)) / 3) :=
    Finset.sum_le_sum hpoint
  have hsum_w : ∑ q ∈ Q, ((partDomSet D (π q : Set W)).card : ℝ) =
      (leftoverLayerCard H D P : ℝ) := by
    exact_mod_cast sum_leftover_partDomSet_card H D P Q π hπ
  have hrhs : ∑ q ∈ Q, (((partDomSet D (π q : Set W)).card : ℝ) +
      (((verticallyDominatedSet H D (π q : Set W)).card : ℝ) +
        (G.kPackingNumber 2 : ℝ)) / 3) =
      (leftoverLayerCard H D P : ℝ) +
        (1 / 3 : ℝ) * (∑ q ∈ Q, ((verticallyDominatedSet H D (π q : Set W)).card : ℝ)) +
        (Q.card : ℝ) * (G.kPackingNumber 2 : ℝ) / 3 := by
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul, hsum_w]
    ring
  rw [Finset.sum_const, nsmul_eq_mul, hrhs] at hsum
  exact hsum

end CountingInequalities

end Papers.arxiv_2607_01109
