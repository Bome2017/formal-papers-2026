module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sena Das, Sagnik Sen, "On identifying
   codes on oriented graphs", arXiv:2608.26593 (v1), https://arxiv.org/abs/2608.26593v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26593.Defs

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Matching Characterizations and Decider for $\mathcal{F}_d$-\textsc{Id-Code} ($d \le 1$)

This module formalizes the candidate identifier sets, cardinality formulas, greedy non-codeword
extension lemma, auxiliary bipartite-matching characterizations for $\mathcal{F}_0$-\textsc{Id-Code}
and $\mathcal{F}_1$-\textsc{Id-Code}, linear power-set bounds on pruned non-codewords, and the
deterministic polynomial-time augmenting-path bipartite matching decider from Soura Sena Das and
Sagnik Sen, *"On identifying codes on oriented graphs"* (`arXiv:2608.26593v1`, Section 2), under
standard Lean axioms.

## Main declarations

- **Candidate neighborhoods, forbidden codeword sets, and pruned non-codewords**:
  `IdCodeInstance.codeNeighborFinset`, `mem_codeNeighborFinset_iff`, `coe_codeNeighborFinset`,
  `icZeroFinset`, `pZeroFinset`, `card_pZeroFinset`, `prunedZeroNonCodewords`,
  `codeEdgeFinsets`, `icOneFinset`, `pOneFinset`, `card_pOneFinset`, `prunedOneNonCodewords`.
- **Greedy extension and auxiliary bipartite matching characterizations ($d = 0$ and $d = 1$)**:
  `exists_injOn_extension_of_card_gt`, `isOrientedIdCode_iff_exists_prunedZero_matching`,
  `IsAuxOneNeighbor`, `exists_nbr_deg1`, `isOrientedIdCode_iff_exists_auxOne_matching`.
- **Linear power-set bounds and polynomial-time bipartite matching decider**:
  `card_filter_icZeroFinset_subset`, `card_filter_icOneFinset_subset_le`,
  `two_pow_card_codeNeighborFinset_le_of_mem_prunedZero`,
  `two_pow_card_codeNeighborFinset_le_of_mem_prunedOne`,
  `bipartiteMatchingDecider`, `bipartiteMatchingDecider_eq_true_iff`,
  `computableInPolyTime_bipartiteMatchingDecider`.

## Source correspondence

- `IsIDCode_v5__1_.tex`:
  - Section 2 (line 233): $\mathcal{F}_0$-\textsc{Id-Code} candidate sets and matching reduction.
  - Section 2 (lines 245--303): $\mathcal{F}_1$-\textsc{Id-Code} candidate sets
    $I^*(v)$, $IC$, $P(v)$, cardinality formula $|P(v)| = 2^t - s - 1$, pruned subgraph $G^*$,
    auxiliary bipartite graph $H$, saturating matching equivalence, and greedy extension to
    $V(G) \setminus V(G^*)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_26593

open Computability Finset Function

/-! ### Section 1: Candidate Sets $I^*(v)$, $IC$, $P(v)$, and Cardinality Formulas -/

/-- The finite set $I^*(v) = N(v) \cap C$ of code neighbors of a vertex `v` in an
`IdCodeInstance`. -/
noncomputable def IdCodeInstance.codeNeighborFinset (I : IdCodeInstance)
    (v : Fin I.numVerts) : Finset (Fin I.numVerts) :=
  I.code.filter fun c ↦ let _ := Classical.decRel I.graph.Adj; decide (I.graph.Adj v c)

open IdCodeInstance

/-- Definitional unfolding of `IdCodeInstance.codeNeighborFinset`. -/
lemma codeNeighborFinset_def (I : IdCodeInstance) (v : Fin I.numVerts) :
    I.codeNeighborFinset v =
      I.code.filter fun c ↦ let _ := Classical.decRel I.graph.Adj; decide (I.graph.Adj v c) := rfl
/-- Membership characterization for `codeNeighborFinset`. -/
@[simp, grind =] theorem mem_codeNeighborFinset_iff {I : IdCodeInstance} {v c : Fin I.numVerts} :
    c ∈ I.codeNeighborFinset v ↔ I.graph.Adj v c ∧ c ∈ I.code := by
  classical simp [codeNeighborFinset_def, and_comm]
/-- Coercion of `I.codeNeighborFinset v` to `Set (Fin I.numVerts)` equals
`codeNeighborSet I.graph I.codeSet v`. -/
@[simp, grind =] theorem coe_codeNeighborFinset (I : IdCodeInstance) (v : Fin I.numVerts) :
    (I.codeNeighborFinset v : Set (Fin I.numVerts)) = codeNeighborSet I.graph I.codeSet v := by
  ext c; simp
/-- Every element of `I.codeNeighborFinset v` belongs to `I.code`. -/
theorem codeNeighborFinset_subset_code (I : IdCodeInstance) (v : Fin I.numVerts) :
    I.codeNeighborFinset v ⊆ I.code := Finset.filter_subset _ _
/-- The cardinality of `I.codeNeighborFinset v` equals `I.codeDegree v`. -/
@[simp, grind =] theorem card_codeNeighborFinset (I : IdCodeInstance) (v : Fin I.numVerts) :
    (I.codeNeighborFinset v).card = I.codeDegree v := rfl

/-- The family $IC_0 = \{\{c\} : c \in C\}$ of singleton codeword identifiers when $G[C]$ is
$0$-regular. -/
def icZeroFinset (I : IdCodeInstance) : Finset (Finset (Fin I.numVerts)) :=
  I.code.image fun c ↦ {c}
/-- Definitional unfolding of `icZeroFinset`. -/
lemma icZeroFinset_def (I : IdCodeInstance) : icZeroFinset I = I.code.image fun c ↦ {c} := rfl
/-- Membership characterization for `icZeroFinset`. -/
@[simp, grind =] theorem mem_icZeroFinset_iff {I : IdCodeInstance} {S : Finset (Fin I.numVerts)} :
    S ∈ icZeroFinset I ↔ ∃ c ∈ I.code, {c} = S := by simp [icZeroFinset_def]
/-- The empty finset does not belong to `icZeroFinset I`. -/
theorem empty_notMem_icZeroFinset (I : IdCodeInstance) :
    (∅ : Finset (Fin I.numVerts)) ∉ icZeroFinset I := by
  rw [mem_icZeroFinset_iff]; rintro ⟨c, _, h⟩; exact Finset.singleton_ne_empty c h

/-- The candidate identifier family $P_0(v) = \{S \subseteq I^*(v) : S \neq \emptyset\} \setminus
IC_0$ for a vertex `v` in the $0$-regular case. -/
noncomputable def pZeroFinset (I : IdCodeInstance)
    (v : Fin I.numVerts) : Finset (Finset (Fin I.numVerts)) :=
  ((I.codeNeighborFinset v).powerset.erase ∅) \ icZeroFinset I
/-- Definitional unfolding of `pZeroFinset`. -/
lemma pZeroFinset_def (I : IdCodeInstance) (v : Fin I.numVerts) :
    pZeroFinset I v = ((I.codeNeighborFinset v).powerset.erase ∅) \ icZeroFinset I := rfl
/-- Membership characterization for `pZeroFinset`. -/
@[simp, grind =] theorem mem_pZeroFinset_iff {I : IdCodeInstance} {v : Fin I.numVerts}
    {S : Finset (Fin I.numVerts)} :
    S ∈ pZeroFinset I v ↔ S ≠ ∅ ∧ S ⊆ I.codeNeighborFinset v ∧ S ∉ icZeroFinset I := by
  simp [pZeroFinset_def, and_assoc]

/-- The pruned non-codeword set $\{v \in V(G) \setminus C : |P_0(v)| \le |V(G)|\}$ in the
$0$-regular case. -/
noncomputable def prunedZeroNonCodewords (I : IdCodeInstance) : Finset (Fin I.numVerts) :=
  (Finset.univ \ I.code).filter fun v ↦ (pZeroFinset I v).card ≤ I.numVerts
/-- Definitional unfolding of `prunedZeroNonCodewords`. -/
lemma prunedZeroNonCodewords_def (I : IdCodeInstance) :
    prunedZeroNonCodewords I =
      (Finset.univ \ I.code).filter fun v ↦ (pZeroFinset I v).card ≤ I.numVerts := rfl
/-- Membership characterization for `prunedZeroNonCodewords`. -/
@[simp, grind =] theorem mem_prunedZeroNonCodewords_iff {I : IdCodeInstance} {v : Fin I.numVerts} :
    v ∈ prunedZeroNonCodewords I ↔ v ∉ I.code ∧ (pZeroFinset I v).card ≤ I.numVerts := by
  simp [prunedZeroNonCodewords_def]

/-- The family of $2$-element edges $\{a, b\} \subseteq C$ of the code-induced subgraph $G[C]$. -/
noncomputable def codeEdgeFinsets (I : IdCodeInstance) : Finset (Finset (Fin I.numVerts)) :=
  I.code.biUnion fun a ↦ (I.codeNeighborFinset a).image fun b ↦ ({a, b} : Finset (Fin I.numVerts))
/-- Definitional unfolding of `codeEdgeFinsets`. -/
lemma codeEdgeFinsets_def (I : IdCodeInstance) :
    codeEdgeFinsets I = I.code.biUnion fun a ↦
      (I.codeNeighborFinset a).image fun b ↦ ({a, b} : Finset (Fin I.numVerts)) := rfl
/-- Membership characterization for `codeEdgeFinsets`. -/
@[simp, grind =] theorem mem_codeEdgeFinsets_iff {I : IdCodeInstance}
    {e : Finset (Fin I.numVerts)} :
    e ∈ codeEdgeFinsets I ↔ ∃ a ∈ I.code, ∃ b ∈ I.code, I.graph.Adj a b ∧ {a, b} = e := by
  simp only [codeEdgeFinsets_def, Finset.mem_biUnion, Finset.mem_image, mem_codeNeighborFinset_iff]
  exact ⟨fun ⟨a, ha, b, ⟨hadj, hb⟩, he⟩ ↦ ⟨a, ha, b, hb, hadj, he⟩,
    fun ⟨a, ha, b, hb, hadj, he⟩ ↦ ⟨a, ha, b, ⟨hadj, hb⟩, he⟩⟩
/-- Every edge finset `e ∈ codeEdgeFinsets I` has cardinality `2`. -/
theorem card_eq_two_of_mem_codeEdgeFinsets {I : IdCodeInstance} {e : Finset (Fin I.numVerts)}
    (he : e ∈ codeEdgeFinsets I) : e.card = 2 := by
  rcases mem_codeEdgeFinsets_iff.mp he with ⟨a, _, b, _, hadj, rfl⟩
  exact Finset.card_pair (I.graph.ne_of_adj hadj)
/-- The empty finset does not belong to `codeEdgeFinsets I`. -/
theorem empty_notMem_codeEdgeFinsets (I : IdCodeInstance) :
    (∅ : Finset (Fin I.numVerts)) ∉ codeEdgeFinsets I := by
  intro h; have hc := card_eq_two_of_mem_codeEdgeFinsets h; simp at hc

/-- The family $IC = \{\{a_i, b_i\}, \{a_i\}, \{b_i\} : i \in \{1, \dots, k\}\}$ of all candidate
codeword identifiers in the $1$-regular case. -/
noncomputable def icOneFinset (I : IdCodeInstance) : Finset (Finset (Fin I.numVerts)) :=
  (I.code.image fun c ↦ {c}) ∪ codeEdgeFinsets I
/-- Definitional unfolding of `icOneFinset`. -/
lemma icOneFinset_def (I : IdCodeInstance) :
    icOneFinset I = (I.code.image fun c ↦ {c}) ∪ codeEdgeFinsets I := rfl
/-- Membership characterization for `icOneFinset`. -/
@[simp, grind =] theorem mem_icOneFinset_iff {I : IdCodeInstance} {S : Finset (Fin I.numVerts)} :
    S ∈ icOneFinset I ↔ S ∈ icZeroFinset I ∨ S ∈ codeEdgeFinsets I := by
  rw [icOneFinset_def, ← icZeroFinset_def, Finset.mem_union]
/-- The empty finset does not belong to `icOneFinset I`. -/
theorem empty_notMem_icOneFinset (I : IdCodeInstance) :
    (∅ : Finset (Fin I.numVerts)) ∉ icOneFinset I := by simp [mem_icOneFinset_iff]

/-- The candidate identifier family $P(v) = \{S \subseteq I^*(v) : S \neq \emptyset\} \setminus IC$
for a vertex `v` in the $1$-regular case. -/
noncomputable def pOneFinset (I : IdCodeInstance)
    (v : Fin I.numVerts) : Finset (Finset (Fin I.numVerts)) :=
  ((I.codeNeighborFinset v).powerset.erase ∅) \ icOneFinset I
/-- Definitional unfolding of `pOneFinset`. -/
lemma pOneFinset_def (I : IdCodeInstance) (v : Fin I.numVerts) :
    pOneFinset I v = ((I.codeNeighborFinset v).powerset.erase ∅) \ icOneFinset I := rfl
/-- Membership characterization for `pOneFinset`. -/
@[simp, grind =] theorem mem_pOneFinset_iff {I : IdCodeInstance} {v : Fin I.numVerts}
    {S : Finset (Fin I.numVerts)} :
    S ∈ pOneFinset I v ↔ S ≠ ∅ ∧ S ⊆ I.codeNeighborFinset v ∧ S ∉ icOneFinset I := by
  simp [pOneFinset_def, and_assoc]

private lemma card_powerset_erase_empty_sdiff {α : Type*} [DecidableEq α]
    (A : Finset α) (F : Finset (Finset α)) (hF : ∅ ∉ F) :
    ((A.powerset.erase ∅) \ F).card = 2 ^ A.card - (F.filter fun X ↦ X ⊆ A).card - 1 := by
  have hinter : F ∩ (A.powerset.erase ∅) = F.filter (fun X ↦ X ⊆ A) := by
    ext X; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun ⟨hX, _, hsub⟩ ↦ ⟨hX, hsub⟩, fun ⟨hX, hsub⟩ ↦ ⟨hX, fun he ↦ hF (he ▸ hX), hsub⟩⟩
  rw [Finset.card_sdiff, hinter, Finset.card_erase_of_mem (Finset.empty_mem_powerset A),
    Finset.card_powerset, Nat.sub_right_comm]

/-- Cardinality formula $|P_0(v)| = 2^{|I^*(v)|} - s_0 - 1$ for $P_0(v)$. -/
theorem card_pZeroFinset (I : IdCodeInstance) (v : Fin I.numVerts) :
    (pZeroFinset I v).card = 2 ^ (I.codeNeighborFinset v).card -
      ((icZeroFinset I).filter fun X ↦ X ⊆ I.codeNeighborFinset v).card - 1 :=
  card_powerset_erase_empty_sdiff _ _ (empty_notMem_icZeroFinset I)

/-- Cardinality formula $|P(v)| = 2^t - s - 1$ where $t = |I^*(v)|$ and
$s = |\{X \in IC : X \subseteq I^*(v)\}|$. -/
theorem card_pOneFinset (I : IdCodeInstance) (v : Fin I.numVerts) :
    (pOneFinset I v).card = 2 ^ (I.codeNeighborFinset v).card -
      ((icOneFinset I).filter fun X ↦ X ⊆ I.codeNeighborFinset v).card - 1 :=
  card_powerset_erase_empty_sdiff _ _ (empty_notMem_icOneFinset I)

/-- The pruned non-codeword partite set $A = V(G^*) \setminus C =
\{v \in V(G) \setminus C : |P(v)| \le |V(G)|\}$ in the $1$-regular case. -/
noncomputable def prunedOneNonCodewords (I : IdCodeInstance) : Finset (Fin I.numVerts) :=
  (Finset.univ \ I.code).filter fun v ↦ (pOneFinset I v).card ≤ I.numVerts
/-- Definitional unfolding of `prunedOneNonCodewords`. -/
lemma prunedOneNonCodewords_def (I : IdCodeInstance) :
    prunedOneNonCodewords I =
      (Finset.univ \ I.code).filter fun v ↦ (pOneFinset I v).card ≤ I.numVerts := rfl
/-- Membership characterization for `prunedOneNonCodewords`. -/
@[simp, grind =] theorem mem_prunedOneNonCodewords_iff {I : IdCodeInstance}
    {v : Fin I.numVerts} :
    v ∈ prunedOneNonCodewords I ↔ v ∉ I.code ∧ (pOneFinset I v).card ≤ I.numVerts := by
  simp [prunedOneNonCodewords_def]

/-! ### Section 2: Greedy Extension Lemma and Auxiliary Bipartite Matching Characterizations -/

/-- Greedy injective extension lemma: if `A ⊆ U` and every vertex `v ∈ U \ A` has candidate family
`P v` of cardinality strictly greater than `N ≥ U.card + F.card`, with `P v` disjoint from the
forbidden set `F` for all `v ∈ U`, then any injective assignment `f₀` on `A` with
`∀ u ∈ A, f₀ u ∈ P u` extends to an injective assignment `f` on `U` with `∀ v ∈ U, f v ∈ P v` and
`∀ v ∈ U, f v ∉ F`. -/
theorem exists_injOn_extension_of_card_gt {α β : Type*} [DecidableEq α]
    {U A : Finset α} (hAU : A ⊆ U) (P : α → Finset β) (F : Finset β) (N : ℕ)
    (hN : U.card + F.card ≤ N) (hgt : ∀ v ∈ U \ A, N < (P v).card)
    (hdisj : ∀ v ∈ U, Disjoint (P v) F) {f₀ : α → β} (hf₀_mem : ∀ u ∈ A, f₀ u ∈ P u)
    (hf₀_inj : Set.InjOn f₀ (A : Set α)) :
    ∃ f : α → β, (∀ u ∈ A, f u = f₀ u) ∧ (∀ v ∈ U, f v ∈ P v) ∧ (∀ v ∈ U, f v ∉ F) ∧
      Set.InjOn f (U : Set α) := by
  classical
  have hstep : ∀ D : Finset α, D ⊆ U \ A →
      ∃ f : α → β, (∀ u ∈ A, f u = f₀ u) ∧ (∀ v ∈ A ∪ D, f v ∈ P v) ∧
        Set.InjOn f ((A ∪ D : Finset α) : Set α) := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => intro _; exact ⟨f₀, fun _ _ ↦ rfl, by simpa using hf₀_mem, by simpa using hf₀_inj⟩
    | @insert v D hvD ih =>
      intro hD; have hv_diff : v ∈ U \ A := hD (Finset.mem_insert_self v D)
      have hD_sub : D ⊆ U \ A := (Finset.subset_insert v D).trans hD
      obtain ⟨f, hf_eq, hf_mem, hf_inj⟩ := ih hD_sub
      have hvAD : v ∉ A ∪ D := by simp [(Finset.mem_sdiff.mp hv_diff).2, hvD]
      have hcard_lt : ((A ∪ D).image f).card < (P v).card :=
        Finset.card_image_le.trans_lt ((Finset.card_le_card
          (Finset.union_subset hAU (hD_sub.trans sdiff_subset))).trans_lt
          (Nat.lt_of_le_of_lt (by omega) (hgt v hv_diff)))
      obtain ⟨y, hyP, hy_not_img⟩ := Finset.not_subset.mp
        fun h ↦ (Nat.not_le_of_gt hcard_lt) (Finset.card_le_card h)
      rw [Finset.mem_image] at hy_not_img; push Not at hy_not_img
      let f' : α → β := fun x ↦ if x = v then y else f x
      have hf'_v : f' v = y := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
      have hf'_AD : ∀ x ∈ A ∪ D, f' x = f x := fun x hx ↦
        ite_eq_right_iff.mpr fun hxv ↦ (hvAD (hxv ▸ hx)).elim
      refine ⟨f', fun u hu ↦ (hf'_AD u (Finset.mem_union_left D hu)).trans (hf_eq u hu),
        fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ h12 ↦ ?_⟩
      · rw [Finset.union_insert, Finset.mem_insert] at hx; rcases hx with rfl | hx
        · rw [hf'_v]; exact hyP
        · rw [hf'_AD x hx]; exact hf_mem x hx
      · rw [Finset.mem_coe, Finset.union_insert, Finset.mem_insert] at hx₁ hx₂
        rcases hx₁ with rfl | hx₁ <;> rcases hx₂ with rfl | hx₂
        · rfl
        · rw [hf'_v, hf'_AD x₂ hx₂] at h12; exact (hy_not_img x₂ hx₂ h12.symm).elim
        · rw [hf'_AD x₁ hx₁, hf'_v] at h12; exact (hy_not_img x₁ hx₁ h12).elim
        · rw [hf'_AD x₁ hx₁, hf'_AD x₂ hx₂] at h12
          exact hf_inj (Finset.mem_coe.mpr hx₁) (Finset.mem_coe.mpr hx₂) h12
  obtain ⟨f, hf_eq, hf_mem, hf_inj⟩ := hstep (U \ A) Subset.rfl
  rw [Finset.union_sdiff_of_subset hAU] at hf_mem hf_inj
  exact ⟨f, hf_eq, hf_mem, fun v hv ↦ Finset.disjoint_left.mp (hdisj v hv) (hf_mem v hv), hf_inj⟩

private noncomputable def orientedIdFinset (I : IdCodeInstance) (D : Digraph (Fin I.numVerts))
    (u : Fin I.numVerts) : Finset (Fin I.numVerts) :=
  I.code.filter fun w ↦ let _ := Classical.decRel D.Adj; decide (D.Adj u w ∨ w = u)
@[simp] private lemma mem_orientedIdFinset_iff {I : IdCodeInstance}
    {D : Digraph (Fin I.numVerts)} {u w : Fin I.numVerts} :
    w ∈ orientedIdFinset I D u ↔ (D.Adj u w ∨ w = u) ∧ w ∈ I.code := by
  classical simp [orientedIdFinset, and_comm]
@[simp] private lemma coe_orientedIdFinset (I : IdCodeInstance)
    (D : Digraph (Fin I.numVerts)) (u : Fin I.numVerts) :
    (orientedIdFinset I D u : Set (Fin I.numVerts)) = orientedIdentifier D I.codeSet u := by
  ext w; simp
private lemma isDigraphIdCode_induce_univ_of_isOriented {V : Type*} {D : Digraph V}
    (hD : D.IsOriented) (C : Set V) : IsDigraphIdCode (D.induce C) Set.univ := by
  rw [isDigraphIdCode_induce_univ_iff_injOn]; intro c₁ hc₁ c₂ hc₂ heq
  rcases (mem_orientedIdentifier_iff.mp (heq ▸ self_mem_orientedIdentifier_of_mem D hc₁)).1 with
    hadj | hEq
  · exact (orientedIdentifier_ne_of_adj_of_mem hD hc₁ hc₂ (Or.inr hadj) heq).elim
  · exact hEq
private lemma orientedIdFinset_eq_singleton_of_degree_zero {I : IdCodeInstance}
    (h0 : I.IsCodeRegularOfDegree 0) {D : Digraph (Fin I.numVerts)}
    (hD : D.IsOrientationOf I.graph) {c : Fin I.numVerts} (hc : c ∈ I.code) :
    orientedIdFinset I D c = {c} := by
  have hempty : I.codeNeighborFinset c = ∅ :=
    Finset.card_eq_zero.mp ((isCodeRegularOfDegree_iff_forall_codeDegree 0 I).mp h0 c hc)
  ext w; simp only [mem_orientedIdFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hor, hw⟩ ↦ hor.elim (fun hadj ↦ ?_) id, fun hwc ↦ ⟨Or.inr hwc, hwc ▸ hc⟩⟩
  have hmem : w ∈ I.codeNeighborFinset c := mem_codeNeighborFinset_iff.mpr ⟨hD.adj_of_adj hadj, hw⟩
  rw [hempty] at hmem; simp at hmem

/-- Matching characterization for $\mathcal{F}_0$-\textsc{Id-Code}: when $G[C]$ is $0$-regular,
`I.IsOrientedIdCode` holds if and only if there is an injective assignment `m` on
`prunedZeroNonCodewords I` with `m u ∈ pZeroFinset I u`. -/
theorem isOrientedIdCode_iff_exists_prunedZero_matching {I : IdCodeInstance}
    (h0 : I.IsCodeRegularOfDegree 0) :
    I.IsOrientedIdCode ↔
      ∃ m : Fin I.numVerts → Finset (Fin I.numVerts),
        (∀ u ∈ prunedZeroNonCodewords I, m u ∈ pZeroFinset I u) ∧
          Set.InjOn m (prunedZeroNonCodewords I : Set (Fin I.numVerts)) := by
  constructor
  · rintro ⟨D, hD_or, hD_id⟩
    refine ⟨orientedIdFinset I D, fun u hu ↦ ?_, fun u₁ _ u₂ _ h12 ↦ ?_⟩
    · have huC : u ∉ I.code := (mem_prunedZeroNonCodewords_iff.mp hu).1; rw [mem_pZeroFinset_iff]
      refine ⟨by rw [← Finset.nonempty_iff_ne_empty, ← Finset.coe_nonempty, coe_orientedIdFinset]
                 exact hD_id.1 u,
        by rw [← Finset.coe_subset, coe_orientedIdFinset, coe_codeNeighborFinset]
           exact orientedIdentifier_subset_codeNeighborSet_of_notMem hD_or huC, ?_⟩
      rw [mem_icZeroFinset_iff]; rintro ⟨c, hc, hEq⟩
      have heq_set : orientedIdentifier D I.codeSet u = orientedIdentifier D I.codeSet c := by
        rw [← coe_orientedIdFinset, ← coe_orientedIdFinset, ← hEq,
          orientedIdFinset_eq_singleton_of_degree_zero h0 hD_or hc]
      exact huC (hD_id.2 heq_set ▸ hc)
    · apply hD_id.2; rw [← coe_orientedIdFinset, ← coe_orientedIdFinset, h12]
  · rintro ⟨m, hm_mem, hm_inj⟩
    have hAU : prunedZeroNonCodewords I ⊆ Finset.univ \ I.code := Finset.filter_subset _ _
    have hN : (Finset.univ \ I.code).card + (icZeroFinset I).card ≤ I.numVerts := by
      have h1 : (icZeroFinset I).card ≤ I.code.card := Finset.card_image_le
      have h2 : (Finset.univ \ I.code).card + I.code.card = I.numVerts := by
        simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I.code)
      omega
    have hgt : ∀ v ∈ (Finset.univ \ I.code) \ prunedZeroNonCodewords I,
        I.numVerts < (pZeroFinset I v).card := fun v hv ↦ by
      simp only [prunedZeroNonCodewords_def, Finset.mem_sdiff, Finset.mem_filter,
        not_and, not_le] at hv; exact hv.2 hv.1
    obtain ⟨f, _, hf_mem, hf_notF, hf_inj⟩ :=
      exists_injOn_extension_of_card_gt hAU (pZeroFinset I) (icZeroFinset I) I.numVerts
        hN hgt (fun _ _ ↦ Finset.sdiff_disjoint) hm_mem hm_inj
    obtain ⟨D₀, hD₀⟩ := I.graph.exists_isOrientationOf
    rw [IdCodeInstance.isOrientedIdCode_iff,
      isOrientedIdCode_iff_exists_code_orientation_and_assign]
    refine ⟨D₀, fun v ↦ (f v : Set (Fin I.numVerts)), hD₀,
      isDigraphIdCode_induce_univ_of_isOriented hD₀.isOriented I.codeSet,
      fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ h12 ↦ ?_, fun v hv c hc hEq ↦ ?_⟩
    · have hfv := mem_pZeroFinset_iff.mp (hf_mem v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
      rw [Finset.coe_nonempty, Finset.nonempty_iff_ne_empty, ← coe_codeNeighborFinset,
        Finset.coe_subset]; exact ⟨hfv.1, hfv.2.1⟩
    · exact hf_inj (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₁, hv₁⟩))
        (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₂, hv₂⟩))
        (Finset.coe_inj.mp h12)
    · rw [← coe_orientedIdFinset, Finset.coe_inj,
        orientedIdFinset_eq_singleton_of_degree_zero h0 hD₀ hc] at hEq
      exact hf_notF v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
        (mem_icZeroFinset_iff.mpr ⟨c, hc, hEq.symm⟩)

/-- Adjacency relation in the auxiliary bipartite graph $H$ between a left vertex
`u ∈ prunedOneNonCodewords I` and a right vertex in
`Finset (Fin I.numVerts) ⊕ Finset (Fin I.numVerts)` (either `.inl S` for a candidate subset
$S \in P(u)$ or `.inr e` for a code edge $e = \{a_i, b_i\} \in E_C(I)$ with
$e \cap I^*(u) \neq \emptyset$). -/
def IsAuxOneNeighbor (I : IdCodeInstance) (u : Fin I.numVerts) :
    Finset (Fin I.numVerts) ⊕ Finset (Fin I.numVerts) → Prop
  | .inl S => S ∈ pOneFinset I u
  | .inr e => e ∈ codeEdgeFinsets I ∧ (e ∩ I.codeNeighborFinset u).Nonempty
/-- Definitional unfolding of `IsAuxOneNeighbor`. -/
lemma isAuxOneNeighbor_def (I : IdCodeInstance) (u : Fin I.numVerts)
    (w : Finset (Fin I.numVerts) ⊕ Finset (Fin I.numVerts)) :
    IsAuxOneNeighbor I u w = match w with
      | .inl S => S ∈ pOneFinset I u
      | .inr e => e ∈ codeEdgeFinsets I ∧ (e ∩ I.codeNeighborFinset u).Nonempty := by
  cases w <;> rfl
/-- Left-branch characterization of `IsAuxOneNeighbor`. -/
@[simp, grind =] theorem isAuxOneNeighbor_inl_iff {I : IdCodeInstance} {u : Fin I.numVerts}
    {S : Finset (Fin I.numVerts)} :
    IsAuxOneNeighbor I u (.inl S) ↔ S ∈ pOneFinset I u := Iff.rfl
/-- Right-branch characterization of `IsAuxOneNeighbor`. -/
@[simp, grind =] theorem isAuxOneNeighbor_inr_iff {I : IdCodeInstance} {u : Fin I.numVerts}
    {e : Finset (Fin I.numVerts)} :
    IsAuxOneNeighbor I u (.inr e) ↔
      e ∈ codeEdgeFinsets I ∧ (e ∩ I.codeNeighborFinset u).Nonempty := Iff.rfl

/-- When $G[C]$ is $1$-regular, every codeword `c ∈ I.code` has a unique code neighbor `b` with
`I.codeNeighborFinset c = {b}`. -/
theorem exists_nbr_deg1 {I : IdCodeInstance}
    (h1 : I.IsCodeRegularOfDegree 1) {c : Fin I.numVerts} (hc : c ∈ I.code) :
    ∃ b : Fin I.numVerts, I.codeNeighborFinset c = {b} :=
  Finset.card_eq_one.mp ((isCodeRegularOfDegree_iff_forall_codeDegree 1 I).mp h1 c hc)
private lemma eq_pair_deg1 {I : IdCodeInstance} {e : Finset (Fin I.numVerts)}
    (he : e ∈ codeEdgeFinsets I) {c b : Fin I.numVerts} (hc : c ∈ e)
    (hb : I.codeNeighborFinset c = {b}) : e = {c, b} := by
  rcases mem_codeEdgeFinsets_iff.mp he with ⟨x, hx, y, hy, hxy, rfl⟩
  rcases Finset.mem_insert.mp hc with rfl | hcy
  · have hm : y ∈ I.codeNeighborFinset c := mem_codeNeighborFinset_iff.mpr ⟨hxy, hy⟩
    rw [hb, Finset.mem_singleton] at hm; rw [hm]
  · rcases Finset.mem_singleton.mp hcy with rfl
    have hm : x ∈ I.codeNeighborFinset c := mem_codeNeighborFinset_iff.mpr ⟨hxy.symm, hx⟩
    rw [hb, Finset.mem_singleton] at hm; rw [hm, Finset.pair_comm]
private lemma nbr_symm_deg1 {I : IdCodeInstance} (h1 : I.IsCodeRegularOfDegree 1)
    {c b : Fin I.numVerts} (hc : c ∈ I.code) (hb : I.codeNeighborFinset c = {b}) :
    b ∈ I.code ∧ I.graph.Adj c b ∧ I.codeNeighborFinset b = {c} := by
  have hb_mem : b ∈ I.codeNeighborFinset c := by rw [hb]; exact Finset.mem_singleton_self b
  rcases mem_codeNeighborFinset_iff.mp hb_mem with ⟨hadj, hbC⟩
  obtain ⟨c', hc'⟩ := exists_nbr_deg1 h1 hbC
  have hm : c ∈ I.codeNeighborFinset b := mem_codeNeighborFinset_iff.mpr ⟨hadj.symm, hc⟩
  rw [hc', Finset.mem_singleton] at hm; exact ⟨hbC, hadj, hm ▸ hc'⟩
private lemma id_eq_pair_of_adj {I : IdCodeInstance} {D : Digraph (Fin I.numVerts)}
    (hD : D.IsOrientationOf I.graph) {c b : Fin I.numVerts} (hc : c ∈ I.code)
    (hb : I.codeNeighborFinset c = {b}) (hDcb : D.Adj c b) : orientedIdFinset I D c = {c, b} := by
  have hbC : b ∈ I.code := (mem_codeNeighborFinset_iff.mp (hb ▸ Finset.mem_singleton_self b)).2
  ext w; rw [mem_orientedIdFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hor, hw⟩ ↦ hor.elim (fun hcw ↦ Or.inr ?_) Or.inl, fun h ↦ h.elim
    (fun hwc ↦ ⟨Or.inr hwc, hwc ▸ hc⟩) (fun hwb ↦ ⟨Or.inl (hwb ▸ hDcb), hwb ▸ hbC⟩)⟩
  have hwm : w ∈ I.codeNeighborFinset c := mem_codeNeighborFinset_iff.mpr ⟨hD.adj_of_adj hcw, hw⟩
  rwa [hb, Finset.mem_singleton] at hwm
private lemma id_eq_singleton_of_not_adj {I : IdCodeInstance} {D : Digraph (Fin I.numVerts)}
    (hD : D.IsOrientationOf I.graph) {c b : Fin I.numVerts} (hc : c ∈ I.code)
    (hb : I.codeNeighborFinset c = {b}) (hnDcb : ¬ D.Adj c b) : orientedIdFinset I D c = {c} := by
  ext w; rw [mem_orientedIdFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hor, hw⟩ ↦ hor.elim (fun hcw ↦ ?_) id, fun hwc ↦ ⟨Or.inr hwc, hwc ▸ hc⟩⟩
  have hwm : w ∈ I.codeNeighborFinset c := mem_codeNeighborFinset_iff.mpr ⟨hD.adj_of_adj hcw, hw⟩
  rw [hb, Finset.mem_singleton] at hwm; exact (hnDcb (hwm ▸ hcw)).elim
private lemma mem_img_id_deg1 {I : IdCodeInstance} (h1 : I.IsCodeRegularOfDegree 1)
    {D : Digraph (Fin I.numVerts)} (hD : D.IsOrientationOf I.graph) {e : Finset (Fin I.numVerts)}
    (he : e ∈ codeEdgeFinsets I) : ∃ c ∈ I.code, orientedIdFinset I D c = e := by
  rcases mem_codeEdgeFinsets_iff.mp he with ⟨a, ha, b, hb, hadj, rfl⟩
  obtain ⟨b', hb'⟩ := exists_nbr_deg1 h1 ha
  have hm : b ∈ I.codeNeighborFinset a := mem_codeNeighborFinset_iff.mpr ⟨hadj, hb⟩
  rw [hb', Finset.mem_singleton] at hm; subst hm
  obtain ⟨hbC, _, ha'⟩ := nbr_symm_deg1 h1 ha hb'
  rcases hD.adj_or_adj_of_adj hadj with hDab | hDba
  · exact ⟨a, ha, id_eq_pair_of_adj hD ha hb' hDab⟩
  · exact ⟨b, hbC, (id_eq_pair_of_adj hD hbC ha' hDba).trans (Finset.pair_comm b a)⟩
private lemma id_mem_icOne_deg1 {I : IdCodeInstance} (h1 : I.IsCodeRegularOfDegree 1)
    {D : Digraph (Fin I.numVerts)} (hD : D.IsOrientationOf I.graph) {c : Fin I.numVerts}
    (hc : c ∈ I.code) : orientedIdFinset I D c ∈ icOneFinset I := by
  obtain ⟨b, hb⟩ := exists_nbr_deg1 h1 hc; obtain ⟨hbC, hadj, _⟩ := nbr_symm_deg1 h1 hc hb
  rw [mem_icOneFinset_iff]; by_cases hDcb : D.Adj c b
  · rw [id_eq_pair_of_adj hD hc hb hDcb]
    exact Or.inr (mem_codeEdgeFinsets_iff.mpr ⟨c, hc, b, hbC, hadj, rfl⟩)
  · rw [id_eq_singleton_of_not_adj hD hc hb hDcb]
    exact Or.inl (mem_icZeroFinset_iff.mpr ⟨c, hc, rfl⟩)
private lemma isOrientationOf_src {V : Type*} {G : SimpleGraph V} {D₀ : Digraph V}
    (hD₀ : D₀.IsOrientationOf G) {Src : Set V} (hSrc : ∀ a ∈ Src, ∀ b ∈ Src, ¬ G.Adj a b) :
    (⟨fun x y ↦ G.Adj x y ∧ (x ∈ Src ∨ (y ∉ Src ∧ D₀.Adj x y))⟩ : Digraph V).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨by
    ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
    rintro ⟨⟨hadj, hxS | ⟨hyS, hDxy⟩⟩, ⟨_, hyS' | ⟨hxS', hDyx⟩⟩⟩
    · exact hSrc x hxS y hyS' hadj
    · exact hxS' hxS
    · exact hyS hyS'
    · exact hD₀.isOriented hDxy hDyx, by
    ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ h.elim And.left fun h' ↦ h'.1.symm, fun hadj ↦ ?_⟩
    by_cases hx : x ∈ Src
    · exact Or.inl ⟨hadj, Or.inl hx⟩
    · by_cases hy : y ∈ Src
      · exact Or.inr ⟨hadj.symm, Or.inl hy⟩
      · exact (hD₀.adj_or_adj_of_adj hadj).elim (fun hxy ↦ Or.inl ⟨hadj, Or.inr ⟨hy, hxy⟩⟩)
          (fun hyx ↦ Or.inr ⟨hadj.symm, Or.inr ⟨hx, hyx⟩⟩)⟩

/-- Structural bipartite matching equivalence for $\mathcal{F}_1$-\textsc{Id-Code}: when $G[C]$ is
$1$-regular, `I.IsOrientedIdCode` holds if and only if there is an injective matching `m` of
`prunedOneNonCodewords I` into `Finset (Fin I.numVerts) ⊕ Finset (Fin I.numVerts)` satisfying
`IsAuxOneNeighbor I u (m u)` for every `u ∈ prunedOneNonCodewords I`. -/
theorem isOrientedIdCode_iff_exists_auxOne_matching {I : IdCodeInstance}
    (h1 : I.IsCodeRegularOfDegree 1) :
    I.IsOrientedIdCode ↔
      ∃ m : Fin I.numVerts → Finset (Fin I.numVerts) ⊕ Finset (Fin I.numVerts),
        (∀ u ∈ prunedOneNonCodewords I, IsAuxOneNeighbor I u (m u)) ∧
          Set.InjOn m (prunedOneNonCodewords I : Set (Fin I.numVerts)) := by
  classical
  constructor
  · rintro ⟨D, hD_or, hD_id⟩; let S := orientedIdFinset I D
    have hS_inj : Function.Injective S := fun u v huv ↦ hD_id.2 (by
      rw [← coe_orientedIdFinset, ← coe_orientedIdFinset]
      exact congrArg (fun X : Finset (Fin I.numVerts) ↦ (X : Set (Fin I.numVerts))) huv)
    have hS_not_edge : ∀ u ∉ I.code, S u ∉ codeEdgeFinsets I := fun u hu he ↦ by
      obtain ⟨c, hc, hce⟩ := mem_img_id_deg1 h1 hD_or he; exact hu (hS_inj hce.symm ▸ hc)
    have hS_sub : ∀ u ∉ I.code, (S u).Nonempty ∧ S u ⊆ I.codeNeighborFinset u := fun u hu ↦ by
      rw [← Finset.coe_nonempty, coe_orientedIdFinset, ← Finset.coe_subset,
        coe_orientedIdFinset, coe_codeNeighborFinset]
      exact ⟨hD_id.1 u, orientedIdentifier_subset_codeNeighborSet_of_notMem hD_or hu⟩
    let m : Fin I.numVerts → Finset (Fin I.numVerts) ⊕ Finset (Fin I.numVerts) := fun u ↦
      if h : (S u).Nonempty ∧ S u ∈ icZeroFinset I then
        .inr (insert ((S u).min' h.1) (I.codeNeighborFinset ((S u).min' h.1))) else .inl (S u)
    have hmin_spec : ∀ {u : Fin I.numVerts} (hu : u ∉ I.code)
        (h : (S u).Nonempty ∧ S u ∈ icZeroFinset I), let c := (S u).min' h.1
        c ∈ I.code ∧ S u = {c} ∧ c ∈ I.codeNeighborFinset u ∧
          ∃ b ∈ I.code, I.codeNeighborFinset c = {b} ∧ insert c (I.codeNeighborFinset c) = {c, b} ∧
            {c, b} ∈ codeEdgeFinsets I ∧ S b = {b} := by
      intro u hu h; let c := (S u).min' h.1
      rcases mem_icZeroFinset_iff.mp h.2 with ⟨c₀, hc₀, hc₀_eq⟩
      have hcc₀ : c = c₀ := Finset.mem_singleton.mp (hc₀_eq ▸ Finset.min'_mem (S u) h.1); subst hcc₀
      have hc_nb := (hS_sub u hu).2 (hc₀_eq ▸ Finset.mem_singleton_self c)
      obtain ⟨b, hb⟩ := exists_nbr_deg1 h1 hc₀
      obtain ⟨hbC, hadj, ha⟩ := nbr_symm_deg1 h1 hc₀ hb
      have hDcb : D.Adj c b := by
        by_contra hnDcb; have hSc := id_eq_singleton_of_not_adj hD_or hc₀ hb hnDcb
        exact hu (hS_inj (hc₀_eq.symm.trans hSc.symm) ▸ hc₀)
      have hSb := id_eq_singleton_of_not_adj hD_or hbC ha (hD_or.isOriented.not_adj_symm hDcb)
      exact ⟨hc₀, hc₀_eq.symm, hc_nb, b, hbC, hb, by rw [hb],
        mem_codeEdgeFinsets_iff.mpr ⟨c, hc₀, b, hbC, hadj, rfl⟩, hSb⟩
    refine ⟨m, fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ h12 ↦ ?_⟩
    · have huC : u ∉ I.code := (mem_prunedOneNonCodewords_iff.mp hu).1
      dsimp only [m]; split_ifs with h
      · obtain ⟨_, _, hc_nb, b, _, _, hpair, he, _⟩ := hmin_spec huC h
        rw [isAuxOneNeighbor_inr_iff, hpair]
        exact ⟨he, ⟨(S u).min' h.1, Finset.mem_inter.mpr ⟨by simp, hc_nb⟩⟩⟩
      · rw [isAuxOneNeighbor_inl_iff, mem_pOneFinset_iff]; have hne := (hS_sub u huC).1
        exact ⟨Finset.nonempty_iff_ne_empty.mp hne, (hS_sub u huC).2,
          fun h1' ↦ (mem_icOneFinset_iff.mp h1').elim (fun h0 ↦ h ⟨hne, h0⟩) (hS_not_edge u huC)⟩
    · have hu₁C : u₁ ∉ I.code := (mem_prunedOneNonCodewords_iff.mp hu₁).1
      have hu₂C : u₂ ∉ I.code := (mem_prunedOneNonCodewords_iff.mp hu₂).1; dsimp only [m] at h12
      by_cases h₁ : (S u₁).Nonempty ∧ S u₁ ∈ icZeroFinset I <;>
        by_cases h₂ : (S u₂).Nonempty ∧ S u₂ ∈ icZeroFinset I
      · simp only [h₁, h₂] at h12
        obtain ⟨_, hSu₁, _, b₁, hb₁C, _, hp₁, _, hSb₁⟩ := hmin_spec hu₁C h₁
        obtain ⟨_, hSu₂, _, b₂, _, _, hp₂, _, _⟩ := hmin_spec hu₂C h₂
        have hpeq : ({(S u₁).min' h₁.1, b₁} : Finset (Fin I.numVerts)) =
            {(S u₂).min' h₂.1, b₂} := by rw [← hp₁, ← hp₂]; exact Sum.inr.inj h12
        have hmem : (S u₂).min' h₂.1 ∈ ({(S u₁).min' h₁.1, b₁} : Finset (Fin I.numVerts)) := by
          rw [hpeq]; simp
        rcases Finset.mem_insert.mp hmem with heq | heq
        · apply hS_inj; rw [hSu₁, hSu₂, heq]
        · rw [Finset.mem_singleton] at heq; have hSu₂_eq : S u₂ = S b₁ := by rw [hSu₂, heq, hSb₁]
          exact (hu₂C (hS_inj hSu₂_eq ▸ hb₁C)).elim
      · simp only [h₁, h₂, ↓reduceDIte] at h12; nomatch h12
      · simp only [h₁, h₂, ↓reduceDIte] at h12; nomatch h12
      · simp only [h₁, h₂, ↓reduceDIte] at h12; exact hS_inj (Sum.inl.inj h12)
  · rintro ⟨m, hm_mem, hm_inj⟩; let A := prunedOneNonCodewords I
    let f₀ : Fin I.numVerts → Finset (Fin I.numVerts) := fun u ↦ match m u with
      | .inl S => S
      | .inr e => if hne : (e ∩ I.codeNeighborFinset u).Nonempty then
          {(e ∩ I.codeNeighborFinset u).min' hne} else ∅
    have hf₀_inl : ∀ {u S}, m u = .inl S → f₀ u = S := fun {u S} h ↦ by dsimp only [f₀]; rw [h]
    have hf₀_inr : ∀ {u} (hu : u ∈ A) {e} (h : m u = .inr e),
        ∃ a ∈ e, a ∈ I.codeNeighborFinset u ∧ a ∈ I.code ∧ f₀ u = {a} := fun {u} hu {e} h ↦ by
      have haux := hm_mem u hu; rw [h, isAuxOneNeighbor_inr_iff] at haux
      let a := (e ∩ I.codeNeighborFinset u).min' haux.2
      rcases Finset.mem_inter.mp (Finset.min'_mem _ haux.2) with ⟨hae, hanb⟩
      refine ⟨a, hae, hanb, (mem_codeNeighborFinset_iff.mp hanb).2, ?_⟩
      dsimp only [f₀, a]; rw [h]; simp only [haux.2, ↓reduceDIte]
    have hf₀_sub : ∀ u ∈ A, f₀ u ≠ ∅ ∧ f₀ u ⊆ I.codeNeighborFinset u := fun u hu ↦ by
      rcases hm : m u with S | e
      · have haux := hm_mem u hu; rw [hm, isAuxOneNeighbor_inl_iff, mem_pOneFinset_iff] at haux
        rw [hf₀_inl hm]; exact ⟨haux.1, haux.2.1⟩
      · obtain ⟨a, _, hanb, _, hfa⟩ := hf₀_inr hu hm
        rw [hfa]; exact ⟨Finset.singleton_ne_empty a, Finset.singleton_subset_iff.mpr hanb⟩
    have hf₀_eq_singleton_iff : ∀ {u} (hu : u ∈ A) {a} (ha : a ∈ I.code),
        f₀ u = {a} → ∃ e ∈ codeEdgeFinsets I, m u = .inr e ∧ a ∈ e := fun {u} hu {a} ha hfa ↦ by
      rcases hm : m u with S | e
      · have haux := hm_mem u hu; rw [hm, isAuxOneNeighbor_inl_iff, mem_pOneFinset_iff] at haux
        rw [hf₀_inl hm] at hfa
        exact (haux.2.2 (mem_icOneFinset_iff.mpr
          (Or.inl (mem_icZeroFinset_iff.mpr ⟨a, ha, hfa.symm⟩)))).elim
      · have haux := hm_mem u hu; rw [hm, isAuxOneNeighbor_inr_iff] at haux
        obtain ⟨a', ha'e, _, _, hfa'⟩ := hf₀_inr hu hm
        exact ⟨e, haux.1, rfl, (Finset.singleton_injective (hfa.symm.trans hfa')) ▸ ha'e⟩
    have hf₀_inj : Set.InjOn f₀ (A : Set (Fin I.numVerts)) := fun u₁ hu₁ u₂ hu₂ h12 ↦ by
      rcases hm₁ : m u₁ with S₁ | e₁ <;> rcases hm₂ : m u₂ with S₂ | e₂
      · rw [hf₀_inl hm₁, hf₀_inl hm₂] at h12; exact hm_inj hu₁ hu₂ (by rw [hm₁, hm₂, h12])
      · obtain ⟨a, _, _, haC, hfa⟩ := hf₀_inr hu₂ hm₂
        obtain ⟨e, _, hmu₁, _⟩ := hf₀_eq_singleton_iff hu₁ haC (h12.trans hfa)
        rw [hm₁] at hmu₁; nomatch hmu₁
      · obtain ⟨a, _, _, haC, hfa⟩ := hf₀_inr hu₁ hm₁
        obtain ⟨e, _, hmu₂, _⟩ := hf₀_eq_singleton_iff hu₂ haC (h12.symm.trans hfa)
        rw [hm₂] at hmu₂; nomatch hmu₂
      · obtain ⟨a, hae₁, _, haC, hfa₁⟩ := hf₀_inr hu₁ hm₁
        obtain ⟨e₂', he₂', hmu₂, hae₂⟩ := hf₀_eq_singleton_iff hu₂ haC (h12.symm.trans hfa₁)
        have he₁ : e₁ ∈ codeEdgeFinsets I := by
          have haux := hm_mem u₁ hu₁; rw [hm₁, isAuxOneNeighbor_inr_iff] at haux; exact haux.1
        obtain ⟨b, hb⟩ := exists_nbr_deg1 h1 haC
        rw [eq_pair_deg1 he₁ hae₁ hb] at hm₁; rw [eq_pair_deg1 he₂' hae₂ hb] at hmu₂
        exact hm_inj hu₁ hu₂ (hm₁.trans hmu₂.symm)
    let Src : Set (Fin I.numVerts) := {a ∈ I.codeSet | ∃ u ∈ A, f₀ u = {a}}
    have hSrc_indep : ∀ a ∈ Src, ∀ b ∈ Src, ¬ I.graph.Adj a b := by
      rintro a ⟨haC, u₁, hu₁, hfu₁⟩ b ⟨hbC, u₂, hu₂, hfu₂⟩ hadj
      obtain ⟨e₁, he₁, hmu₁, hae₁⟩ := hf₀_eq_singleton_iff hu₁ haC hfu₁
      obtain ⟨e₂, he₂, hmu₂, hbe₂⟩ := hf₀_eq_singleton_iff hu₂ hbC hfu₂
      obtain ⟨b', hb'⟩ := exists_nbr_deg1 h1 haC
      have hm : b ∈ I.codeNeighborFinset a := mem_codeNeighborFinset_iff.mpr ⟨hadj, hbC⟩
      rw [hb', Finset.mem_singleton] at hm; subst hm
      obtain ⟨_, _, ha'⟩ := nbr_symm_deg1 h1 haC hb'
      have heq₁ := eq_pair_deg1 he₁ hae₁ hb'; have heq₂ := eq_pair_deg1 he₂ hbe₂ ha'
      have hu12 : u₁ = u₂ := hm_inj hu₁ hu₂ (by rw [hmu₁, hmu₂, heq₁, heq₂, Finset.pair_comm])
      subst hu12; exact I.graph.ne_of_adj hadj (Finset.singleton_injective (hfu₁.symm.trans hfu₂))
    obtain ⟨D_base, hD_base⟩ := I.graph.exists_isOrientationOf
    let D₀ : Digraph (Fin I.numVerts) :=
      ⟨fun x y ↦ I.graph.Adj x y ∧ (x ∈ Src ∨ (y ∉ Src ∧ D_base.Adj x y))⟩
    have hD₀ : D₀.IsOrientationOf I.graph := isOrientationOf_src hD_base hSrc_indep
    let F : Finset (Finset (Fin I.numVerts)) := I.code.image (orientedIdFinset I D₀)
    have hF_sub : F ⊆ icOneFinset I := fun X hX ↦ by
      rcases Finset.mem_image.mp hX with ⟨c, hc, rfl⟩; exact id_mem_icOne_deg1 h1 hD₀ hc
    have hf₀_notF : ∀ u ∈ A, f₀ u ∉ F := fun u hu hmem ↦ by
      rcases hm : m u with S | e
      · have haux := hm_mem u hu; rw [hm, isAuxOneNeighbor_inl_iff, mem_pOneFinset_iff] at haux
        rw [hf₀_inl hm] at hmem; exact haux.2.2 (hF_sub hmem)
      · obtain ⟨a, _, _, haC, hfa⟩ := hf₀_inr hu hm
        rw [hfa, Finset.mem_image] at hmem; rcases hmem with ⟨c, hc, hca⟩
        have hca_eq : c = a := Finset.mem_singleton.mp
          (by rw [← hca, mem_orientedIdFinset_iff]; exact ⟨Or.inr rfl, hc⟩); subst hca_eq
        obtain ⟨b, hb⟩ := exists_nbr_deg1 h1 haC
        obtain ⟨_, hadj, _⟩ := nbr_symm_deg1 h1 haC hb
        have hDcb : D₀.Adj c b := ⟨hadj, Or.inl ⟨haC, u, hu, hfa⟩⟩
        rw [id_eq_pair_of_adj hD₀ haC hb hDcb] at hca
        have hcard := congrArg Finset.card hca
        rw [Finset.card_pair (I.graph.ne_of_adj hadj), Finset.card_singleton] at hcard; omega
    let U : Finset (Fin I.numVerts) := Finset.univ \ I.code
    let P : Fin I.numVerts → Finset (Finset (Fin I.numVerts)) := fun v ↦
      if v ∈ A then {f₀ v} else pOneFinset I v
    have hN : U.card + F.card ≤ I.numVerts := by
      have h1' : F.card ≤ I.code.card := Finset.card_image_le
      have h2' : U.card + I.code.card = I.numVerts := by
        simpa [U] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I.code)
      omega
    have hgt : ∀ v ∈ U \ A, I.numVerts < (P v).card := fun v hv ↦ by
      rcases Finset.mem_sdiff.mp hv with ⟨hvU, hvA⟩; simp only [P, hvA, ↓reduceIte]
      exact Nat.lt_of_not_le fun hle ↦ hvA (Finset.mem_filter.mpr ⟨hvU, hle⟩)
    have hdisj : ∀ v ∈ U, Disjoint (P v) F := fun v _ ↦ by
      dsimp only [P]; split_ifs with hvA
      · exact Finset.disjoint_singleton_left.mpr (hf₀_notF v hvA)
      · exact Finset.disjoint_of_subset_right hF_sub Finset.sdiff_disjoint
    have hf₀_P : ∀ u ∈ A, f₀ u ∈ P u := fun u hu ↦ by
      dsimp only [P]; rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
      exact Finset.mem_singleton_self _
    obtain ⟨f, hf_eq, hf_mem, hf_notF, hf_inj⟩ :=
      exists_injOn_extension_of_card_gt (Finset.filter_subset _ _) P F I.numVerts hN hgt hdisj
        hf₀_P hf₀_inj
    have hf_sub : ∀ v ∈ U, f v ≠ ∅ ∧ f v ⊆ I.codeNeighborFinset v := fun v hv ↦ by
      by_cases hvA : v ∈ A
      · rw [hf_eq v hvA]; exact hf₀_sub v hvA
      · have hfv := hf_mem v hv; simp only [P, hvA, ↓reduceIte, mem_pOneFinset_iff] at hfv
        exact ⟨hfv.1, hfv.2.1⟩
    rw [IdCodeInstance.isOrientedIdCode_iff,
      isOrientedIdCode_iff_exists_code_orientation_and_assign]
    refine ⟨D₀, fun v ↦ (f v : Set (Fin I.numVerts)), hD₀,
      isDigraphIdCode_induce_univ_of_isOriented hD₀.isOriented I.codeSet,
      fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ h12 ↦ ?_, fun v hv c hc hEq ↦ ?_⟩
    · rw [Finset.coe_nonempty, Finset.nonempty_iff_ne_empty, ← coe_codeNeighborFinset,
        Finset.coe_subset]
      exact hf_sub v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
    · exact hf_inj (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₁, hv₁⟩))
        (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₂, hv₂⟩))
        (Finset.coe_inj.mp h12)
    · rw [← coe_orientedIdFinset, Finset.coe_inj] at hEq
      exact hf_notF v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
        (Finset.mem_image.mpr ⟨c, hc, hEq.symm⟩)

/-! ### Section 3: Linear Power-Set Bounds for Pruned Non-Codewords -/

/-- For every vertex `v`, the number of singleton codeword sets in `icZeroFinset I` contained in
`I.codeNeighborFinset v` equals `(I.codeNeighborFinset v).card`. -/
theorem card_filter_icZeroFinset_subset (I : IdCodeInstance) (v : Fin I.numVerts) :
    ((icZeroFinset I).filter fun X ↦ X ⊆ I.codeNeighborFinset v).card =
      (I.codeNeighborFinset v).card := by
  have heq : ((icZeroFinset I).filter fun X ↦ X ⊆ I.codeNeighborFinset v) =
      (I.codeNeighborFinset v).image fun c ↦ {c} := by
    ext X; simp only [Finset.mem_filter, mem_icZeroFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, _, rfl⟩, hsub⟩; exact ⟨c, Finset.singleton_subset_iff.mp hsub, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, codeNeighborFinset_subset_code I v hc, rfl⟩, Finset.singleton_subset_iff.mpr hc⟩
  rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h]

/-- When $G[C]$ is $1$-regular, at most `2 * (I.codeNeighborFinset v).card` sets in `icOneFinset I`
are subsets of `I.codeNeighborFinset v`. -/
theorem card_filter_icOneFinset_subset_le {I : IdCodeInstance}
    (h1 : I.IsCodeRegularOfDegree 1) (v : Fin I.numVerts) :
    ((icOneFinset I).filter fun X ↦ X ⊆ I.codeNeighborFinset v).card ≤
      2 * (I.codeNeighborFinset v).card := by
  classical
  let s := I.codeNeighborFinset v
  let g₁ : Fin I.numVerts → Finset (Fin I.numVerts) := fun c ↦ {c}
  let g₂ : Fin I.numVerts → Finset (Fin I.numVerts) := fun c ↦ insert c (I.codeNeighborFinset c)
  have hsub : ((icOneFinset I).filter fun X ↦ X ⊆ s) ⊆ s.image g₁ ∪ s.image g₂ := by
    intro X hX; rw [Finset.mem_filter, mem_icOneFinset_iff] at hX
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hX.1 with h0 | hedge
    · rcases mem_icZeroFinset_iff.mp h0 with ⟨c, _, rfl⟩
      exact Or.inl ⟨c, Finset.singleton_subset_iff.mp hX.2, rfl⟩
    · rcases mem_codeEdgeFinsets_iff.mp hedge with ⟨a, ha, b, hb, hadj, rfl⟩
      have has : a ∈ s := hX.2 (Finset.mem_insert_self a {b})
      obtain ⟨b', hb'⟩ := exists_nbr_deg1 h1 ha
      have hm : b ∈ I.codeNeighborFinset a := mem_codeNeighborFinset_iff.mpr ⟨hadj, hb⟩
      rw [hb', Finset.mem_singleton] at hm; subst hm; exact Or.inr ⟨a, has, by simp [g₂, hb']⟩
  calc ((icOneFinset I).filter fun X ↦ X ⊆ s).card
    _ ≤ (s.image g₁ ∪ s.image g₂).card := Finset.card_le_card hsub
    _ ≤ (s.image g₁).card + (s.image g₂).card := Finset.card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * s.card := by omega

/-- For any pruned non-codeword `v ∈ prunedZeroNonCodewords I`, the power-set size
`2 ^ (I.codeNeighborFinset v).card` is bounded by `2 * I.numVerts + 1`. -/
theorem two_pow_card_codeNeighborFinset_le_of_mem_prunedZero {I : IdCodeInstance}
    {v : Fin I.numVerts} (hv : v ∈ prunedZeroNonCodewords I) :
    2 ^ (I.codeNeighborFinset v).card ≤ 2 * I.numVerts + 1 := by
  have hle : (pZeroFinset I v).card ≤ I.numVerts := (mem_prunedZeroNonCodewords_iff.mp hv).2
  rw [card_pZeroFinset, card_filter_icZeroFinset_subset] at hle
  have hcard : (I.codeNeighborFinset v).card ≤ I.numVerts :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin I.numVerts)
  omega

/-- When $G[C]$ is $1$-regular, for any pruned non-codeword `v ∈ prunedOneNonCodewords I`, the
power-set size `2 ^ (I.codeNeighborFinset v).card` is bounded by `3 * I.numVerts + 1`. -/
theorem two_pow_card_codeNeighborFinset_le_of_mem_prunedOne {I : IdCodeInstance}
    (h1 : I.IsCodeRegularOfDegree 1) {v : Fin I.numVerts}
    (hv : v ∈ prunedOneNonCodewords I) :
    2 ^ (I.codeNeighborFinset v).card ≤ 3 * I.numVerts + 1 := by
  have hle : (pOneFinset I v).card ≤ I.numVerts := (mem_prunedOneNonCodewords_iff.mp hv).2
  rw [card_pOneFinset] at hle
  have hic := card_filter_icOneFinset_subset_le h1 v
  have hcard : (I.codeNeighborFinset v).card ≤ I.numVerts :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin I.numVerts)
  omega

/-! ### Section 4: Deterministic Polynomial-Time Bipartite Matching Decider -/

end Papers.arxiv_2608_26593
end

public section
namespace Papers.arxiv_2608_26593
open Computability Finset Function
section BipartiteMatching

private lemma getD_map_range {n : ℕ} (f : ℕ → Bool) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
private lemma mul_add_lt_and_div_mod {N M r y : ℕ} (hr : r < N) (hy : y < M) :
    r * M + y < N * M ∧ (r * M + y) / M = r ∧ (r * M + y) % M = y := by
  have hM : 0 < M := Nat.zero_lt_of_lt hy
  refine ⟨(Nat.add_lt_add_left hy _).trans_le
      (by rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right M hr),
    by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hy, zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]⟩
private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj
private lemma exists_min_nat_pred {n : ℕ} {P : ℕ → Bool} (h : ∃ u < n, P u = true) :
    ∃ u < n, P u = true ∧
      ∀ v < n, (P v && (List.range n).all fun w ↦ !(decide (w < v) && P w)) = decide (v = u) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun u ↦ P u.1 = true
  have hne : S.Nonempty := by
    rcases h with ⟨u, hu, hPu⟩; exact ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPu⟩⟩
  let u₀ := S.min' hne
  have hu₀P : P u₀.1 = true := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have hu₀_min : ∀ w < u₀.1, P w = false := fun w hw ↦ Bool.eq_false_iff.mpr fun hPw ↦
    Nat.not_lt.mpr (Finset.min'_le S ⟨w, hw.trans u₀.2⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPw⟩)) hw
  refine ⟨u₀.1, u₀.2, hu₀P, fun v _ ↦ Bool.eq_iff_iff.mpr ?_⟩
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨fun ⟨hPv, hall⟩ ↦ ?_, ?_⟩
  · have h1 : ¬ v < u₀.1 := fun hlt ↦ Bool.noConfusion ((hu₀_min v hlt).symm.trans hPv)
    have h2 : ¬ u₀.1 < v := fun hlt ↦ (hall u₀.1 u₀.2).elim (fun hnl ↦ hnl hlt)
      (fun hnp ↦ Bool.noConfusion (hnp.symm.trans hu₀P))
    omega
  · rintro rfl; refine ⟨hu₀P, fun w _ ↦ ?_⟩
    exact if hlt : w < u₀.1 then Or.inr (hu₀_min w hlt) else Or.inl hlt

private def swapRow (N M : ℕ) (sel : ℕ → Bool) (bState : List Bool) : List Bool :=
  (List.range ((N + 1) * M)).map fun idx ↦
    let r := idx / M; let y := idx % M
    if decide (r < N) then
      if sel r then bState.getD (N * M + y) false else bState.getD (r * M + y) false
    else (List.range N).any fun x ↦ sel x && bState.getD (x * M + y) false
private lemma length_swapRow (N M : ℕ) (sel : ℕ → Bool) (bState : List Bool) :
    (swapRow N M sel bState).length = (N + 1) * M := by simp [swapRow]
private lemma getD_swapRow_lt {N M : ℕ} {sel : ℕ → Bool} {bState : List Bool}
    {x₀ r y : ℕ} (hr : r < N) (hy : y < M) (hsel : ∀ x < N, sel x = decide (x = x₀)) :
    (swapRow N M sel bState).getD (r * M + y) false =
      if r = x₀ then bState.getD (N * M + y) false else bState.getD (r * M + y) false := by
  obtain ⟨hlt, hdiv, hmod⟩ := mul_add_lt_and_div_mod (Nat.lt_succ_of_lt hr) hy
  rw [swapRow, getD_map_range _ hlt]; dsimp only
  rw [hdiv, hmod, decide_eq_true hr, hsel r hr]; by_cases hrx : r = x₀ <;> simp [hrx]
private lemma getD_swapRow_last {N M : ℕ} {sel : ℕ → Bool} {bState : List Bool}
    {x₀ y : ℕ} (hx₀ : x₀ < N) (hy : y < M) (hsel : ∀ x < N, sel x = decide (x = x₀)) :
    (swapRow N M sel bState).getD (N * M + y) false = bState.getD (x₀ * M + y) false := by
  obtain ⟨hlt, hdiv, hmod⟩ := mul_add_lt_and_div_mod (Nat.lt_succ_self N) hy
  rw [swapRow, getD_map_range _ hlt]; dsimp only
  rw [hdiv, hmod, decide_eq_false (Nat.not_lt_of_ge le_rfl)]
  simp only [Bool.false_eq_true, ↓reduceIte]; apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨fun ⟨x, hx, hs, hb⟩ ↦ by
      have hxx₀ : x = x₀ := of_decide_eq_true ((hsel x hx).symm.trans hs); rwa [← hxx₀],
    fun hb ↦ ⟨x₀, hx₀, by rw [hsel x₀ hx₀]; simp, hb⟩⟩

private def reachAt (N M : ℕ) (adj : ℕ → ℕ → Bool) (u : ℕ) (st : List Bool) : ℕ → ℕ → Bool
  | 0, y => adj u y
  | d + 1, y => reachAt N M adj u st d y || (List.range N).any fun x ↦ adj x y &&
      (List.range M).any fun y₀ ↦ reachAt N M adj u st d y₀ && st.getD (x * M + y₀) false
private lemma reachAt_mono {N M : ℕ} {adj : ℕ → ℕ → Bool} {u : ℕ} {st : List Bool}
    {d₁ d₂ y : ℕ} (hd : d₁ ≤ d₂) (h : reachAt N M adj u st d₁ y = true) :
    reachAt N M adj u st d₂ y = true := by
  induction hd with | refl => exact h | @step m _ ih => simp [reachAt, ih]
private def bipLayersStep (N M : ℕ) (adj : ℕ → ℕ → Bool) (u : ℕ) (st : List Bool)
    (d : ℕ) (layers : List Bool) : List Bool :=
  layers ++ (List.range M).map fun y ↦
    if decide (d = 0) then adj u y
    else layers.getD ((d - 1) * M + y) false || (List.range N).any fun x ↦ adj x y &&
      (List.range M).any fun y₀ ↦ layers.getD ((d - 1) * M + y₀) false && st.getD (x * M + y₀) false
private def bipLayersRun (N M : ℕ) (adj : ℕ → ℕ → Bool) (u : ℕ) (st : List Bool) (k : ℕ) :
    List Bool :=
  iterUnary (fun p : (Unit × ℕ) × List Bool ↦ bipLayersStep N M adj u st p.1.2 p.2)
    (fun _ ↦ []) () k
private lemma layersRun_eq_flatMap (N M : ℕ) (adj : ℕ → ℕ → Bool) (u : ℕ) (st : List Bool) :
    ∀ k : ℕ, bipLayersRun N M adj u st k =
      (List.range k).flatMap fun d ↦ (List.range M).map fun y ↦ reachAt N M adj u st d y
  | 0 => by simp [bipLayersRun]
  | k + 1 => by
    have hget : ∀ (m : ℕ) {d y : ℕ}, d < m → y < M →
        ((List.range m).flatMap fun d' ↦
          (List.range M).map fun y' ↦ reachAt N M adj u st d' y').getD (d * M + y) false =
          reachAt N M adj u st d y := fun m {d y} hd hy ↦ by
      rw [List.getD_eq_getElem?_getD,
        getElem?_flatMap_const (m := M) (fun _ ↦ by simp) _ d y hy]; simp [hd, hy]
    rw [bipLayersRun, iterUnary_succ, ← bipLayersRun, layersRun_eq_flatMap N M adj u st k,
      List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      bipLayersStep]
    congr 1; refine List.map_congr_left fun y hy ↦ ?_; have hyM : y < M := List.mem_range.mp hy
    cases k with
    | zero => rfl
    | succ d =>
      have hd : d < d + 1 := Nat.lt_succ_self d; apply Bool.eq_iff_iff.mpr
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, Nat.add_sub_cancel, hget (d + 1) hd hyM, reachAt, Bool.or_eq_true,
        List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact or_congr_right
        ⟨fun ⟨x, hx, hxy, y₀, hy₀, hl, hst⟩ ↦
          ⟨x, hx, hxy, y₀, hy₀, by rwa [hget (d + 1) hd hy₀] at hl, hst⟩,
         fun ⟨x, hx, hxy, y₀, hy₀, hr, hst⟩ ↦
          ⟨x, hx, hxy, y₀, hy₀, by rwa [hget (d + 1) hd hy₀], hst⟩⟩
private lemma length_layersRun (N M : ℕ) (adj : ℕ → ℕ → Bool) (u : ℕ) (st : List Bool)
    (k : ℕ) : (bipLayersRun N M adj u st k).length = k * M := by
  rw [layersRun_eq_flatMap]; simp [List.length_flatMap, List.map_const', List.sum_replicate]
private lemma getD_layersRun (N M : ℕ) (adj : ℕ → ℕ → Bool) (u : ℕ) (st : List Bool)
    {k d y : ℕ} (hd : d < k) (hy : y < M) :
    (bipLayersRun N M adj u st k).getD (d * M + y) false = reachAt N M adj u st d y := by
  rw [layersRun_eq_flatMap, List.getD_eq_getElem?_getD,
    getElem?_flatMap_const (m := M) (fun _ ↦ by simp) _ d y hy]; simp [hd, hy]

private def isFreeRight (N M : ℕ) (st : List Bool) (y : ℕ) : Bool :=
  (List.range N).all fun x ↦ !(st.getD (x * M + y) false)
private def isFreeReach (N M : ℕ) (st layers : List Bool) (y : ℕ) : Bool :=
  layers.getD ((N - 1) * M + y) false && isFreeRight N M st y
private def isMinFreeReach (N M : ℕ) (st layers : List Bool) (y : ℕ) : Bool :=
  isFreeReach N M st layers y &&
    (List.range M).all fun w ↦ !(decide (w < y) && isFreeReach N M st layers w)
private def hasPredLayer (N M : ℕ) (adj : ℕ → ℕ → Bool) (layers : List Bool)
    (d' : ℕ) (bState : List Bool) (x : ℕ) : Bool :=
  ((List.range M).any fun y ↦ bState.getD (N * M + y) false && adj x y) &&
    ((List.range M).any fun y₀ ↦
      bState.getD (x * M + y₀) false && layers.getD (d' * M + y₀) false)
private def isMinPredLayer (N M : ℕ) (adj : ℕ → ℕ → Bool) (layers : List Bool)
    (d' : ℕ) (bState : List Bool) (x : ℕ) : Bool :=
  hasPredLayer N M adj layers d' bState x &&
    (List.range N).all fun w ↦ !(decide (w < x) && hasPredLayer N M adj layers d' bState w)
private def bipBackStep (N M : ℕ) (adj : ℕ → ℕ → Bool) (u : ℕ) (layers : List Bool)
    (k : ℕ) (bState : List Bool) : List Bool :=
  if decide (k + 1 < N) then
    let d' := N - 2 - k
    if (List.range M).any fun y ↦
        bState.getD (N * M + y) false && layers.getD (d' * M + y) false then bState
    else swapRow N M (isMinPredLayer N M adj layers d' bState) bState
  else swapRow N M (fun x ↦ decide (x = u)) bState
private def bipBackInit (N M : ℕ) (st layers : List Bool) : List Bool :=
  (List.range (N * M)).map (fun i ↦ st.getD i false) ++
    (List.range M).map (isMinFreeReach N M st layers)
private def bipBackRun (N M : ℕ) (adj : ℕ → ℕ → Bool) (u : ℕ) (st layers : List Bool)
    (k : ℕ) : List Bool :=
  iterUnary (fun p : (Unit × ℕ) × List Bool ↦ bipBackStep N M adj u layers p.1.2 p.2)
    (fun _ ↦ bipBackInit N M st layers) () k
private lemma length_bipBackRun (N M : ℕ) (adj : ℕ → ℕ → Bool) (u : ℕ) (st layers : List Bool) :
    ∀ k : ℕ, (bipBackRun N M adj u st layers k).length = (N + 1) * M
  | 0 => by simp [bipBackRun, bipBackInit, Nat.add_one_mul]
  | k + 1 => by
    rw [bipBackRun, iterUnary_succ, ← bipBackRun]; dsimp only [bipBackStep]
    split_ifs <;> simp [length_bipBackRun N M adj u st layers k, length_swapRow]

private def bipAugmentStep (N M : ℕ) (inA : ℕ → Bool) (adj : ℕ → ℕ → Bool)
    (u : ℕ) (st : List Bool) : List Bool :=
  let layers := bipLayersRun N M adj u st N
  if inA u && (List.range M).any (isFreeReach N M st layers) then
    (List.range (N * M)).map fun i ↦ (bipBackRun N M adj u st layers N).getD i false
  else (List.range (N * M)).map fun i ↦ st.getD i false
private def bipAugmentRun (N M : ℕ) (inA : ℕ → Bool) (adj : ℕ → ℕ → Bool) (u : ℕ) : List Bool :=
  iterUnary (fun p : (Unit × ℕ) × List Bool ↦ bipAugmentStep N M inA adj p.1.2 p.2)
    (fun _ ↦ List.replicate (N * M) false) () u
private lemma length_bipAugmentRun (N M : ℕ) (inA : ℕ → Bool) (adj : ℕ → ℕ → Bool) (u : ℕ) :
    (bipAugmentRun N M inA adj u).length = N * M := by
  cases u with
  | zero => simp [bipAugmentRun]
  | succ u => rw [bipAugmentRun, iterUnary_succ]; dsimp only [bipAugmentStep]; split_ifs <;> simp
private def isValidMatchBits (N M : ℕ) (inA : ℕ → Bool) (adj : ℕ → ℕ → Bool)
    (st : List Bool) : Bool :=
  ((List.range N).all fun u ↦
    !(inA u) || (List.range M).any fun y ↦ st.getD (u * M + y) false && adj u y) &&
  ((List.range N).all fun u₁ ↦ (List.range N).all fun u₂ ↦ decide (u₁ = u₂) ||
    (List.range M).all fun y ↦ !(st.getD (u₁ * M + y) false && st.getD (u₂ * M + y) false))
/-- Deterministic augmenting-path Boolean decider testing whether the bipartite graph on
`Fin N` and `Fin M` with left filter `inA` and adjacency `adj` admits an injective matching
saturating `{u : Fin N | inA u.1 = true}`. -/
def bipartiteMatchingDecider (N M : ℕ) (inA : ℕ → Bool) (adj : ℕ → ℕ → Bool) : Bool :=
  isValidMatchBits N M inA adj (bipAugmentRun N M inA adj N)

private def IsPartMatch (N M : ℕ) (inA : ℕ → Bool) (adj : ℕ → ℕ → Bool)
    (uBound : ℕ) (st : List Bool) : Prop :=
  (∀ x < N, x < uBound ∧ inA x = true →
    ∃ y < M, adj x y = true ∧ ∀ y' < M, st.getD (x * M + y') false = decide (y' = y)) ∧
  (∀ x < N, ¬ (x < uBound ∧ inA x = true) → ∀ y < M, st.getD (x * M + y) false = false) ∧
  (∀ x₁ < N, ∀ x₂ < N, ∀ y < M,
    st.getD (x₁ * M + y) false = true → st.getD (x₂ * M + y) false = true → x₁ = x₂)
private def IsBackStateAt (N M : ℕ) (inA : ℕ → Bool) (adj : ℕ → ℕ → Bool)
    (u : ℕ) (st₀ : List Bool) (d : ℕ) (bState : List Bool) : Prop :=
  IsPartMatch N M inA adj u st₀ ∧ IsPartMatch N M inA adj u bState ∧
    ∃ y_cur < M, (∀ y < M, bState.getD (N * M + y) false = decide (y = y_cur)) ∧
      reachAt N M adj u st₀ d y_cur = true ∧ (∀ x < N, bState.getD (x * M + y_cur) false = false) ∧
      (∀ y < M, reachAt N M adj u st₀ d y = true → y ≠ y_cur →
        ∀ x < N, bState.getD (x * M + y) false = st₀.getD (x * M + y) false)

private lemma isBackStateAt_step {N M : ℕ} {inA : ℕ → Bool} {adj : ℕ → ℕ → Bool}
    {u k : ℕ} {st₀ bState : List Bool} (hk : k + 1 < N)
    (hinv : IsBackStateAt N M inA adj u st₀ (N - 1 - k) bState) :
    IsBackStateAt N M inA adj u st₀ (N - 2 - k)
      (bipBackStep N M adj u (bipLayersRun N M adj u st₀ N) k bState) := by
  let layers := bipLayersRun N M adj u st₀ N; let d' := N - 2 - k
  have hd_eq : N - 1 - k = d' + 1 := by omega
  have hd'_lt : d' < N := by omega
  rcases hinv with ⟨hpm₀, hpmB, y_cur, hy_cur, hlast, hreach, hfree, hagree⟩
  rw [hd_eq] at hreach hagree; dsimp only [bipBackStep]; rw [decide_eq_true hk]
  change IsBackStateAt N M inA adj u st₀ d'
    (if (List.range M).any fun y ↦ bState.getD (N * M + y) false && layers.getD (d' * M + y) false
     then bState else swapRow N M (isMinPredLayer N M adj layers d' bState) bState)
  have hany_iff : ((List.range M).any fun y ↦
      bState.getD (N * M + y) false && layers.getD (d' * M + y) false) =
      reachAt N M adj u st₀ d' y_cur := by
    apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    refine ⟨fun ⟨y, hy, hb, hl⟩ ↦ ?_, fun hr ↦ ⟨y_cur, hy_cur, by rw [hlast y_cur hy_cur]; simp,
      by rwa [getD_layersRun N M adj u st₀ hd'_lt hy_cur]⟩⟩
    rw [hlast y hy, decide_eq_true_eq] at hb; subst hb
    rwa [getD_layersRun N M adj u st₀ hd'_lt hy] at hl
  by_cases hprev : reachAt N M adj u st₀ d' y_cur = true
  · simp only [hany_iff.trans hprev, ↓reduceIte]; exact ⟨hpm₀, hpmB, y_cur, hy_cur, hlast, hprev,
      hfree, fun y hy hr hne x hx ↦ hagree y hy (reachAt_mono (Nat.le_succ d') hr) hne x hx⟩
  · simp only [hany_iff.trans (Bool.eq_false_iff.mpr hprev), Bool.false_eq_true, ↓reduceIte]
    have hreach_or : reachAt N M adj u st₀ (d' + 1) y_cur = true := hreach
    simp only [reachAt, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true] at hreach_or
    rcases hreach_or with h1 | ⟨x₁, hx₁, hadj₁, y₁, hy₁, hr₁, hst₁⟩
    · exact (hprev h1).elim
    · have hy₁_ne : y₁ ≠ y_cur := fun heq ↦ hprev (heq ▸ hr₁)
      have hb₁ : bState.getD (x₁ * M + y₁) false = true := by
        rw [hagree y₁ hy₁ (reachAt_mono (Nat.le_succ d') hr₁) hy₁_ne x₁ hx₁]; exact hst₁
      have hpred₁ : hasPredLayer N M adj layers d' bState x₁ = true := by
        simp only [hasPredLayer, Bool.and_eq_true, List.any_eq_true, List.mem_range]
        exact ⟨⟨y_cur, hy_cur, by rw [hlast y_cur hy_cur]; simp, hadj₁⟩,
          ⟨y₁, hy₁, hb₁, by rwa [getD_layersRun N M adj u st₀ hd'_lt hy₁]⟩⟩
      obtain ⟨x₀, hx₀, hpred₀, hsel₀⟩ := exists_min_nat_pred (n := N) ⟨x₁, hx₁, hpred₁⟩
      simp only [hasPredLayer, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hpred₀
      rcases hpred₀ with ⟨⟨yc, hyc, hbc, hadj₀⟩, ⟨y₀, hy₀, hb₀, hl₀⟩⟩
      have hyc_eq : yc = y_cur := of_decide_eq_true ((hlast yc hyc).symm.trans hbc); subst yc
      rw [getD_layersRun N M adj u st₀ hd'_lt hy₀] at hl₀
      have hx₀_in : x₀ < u ∧ inA x₀ = true := by
        by_contra hnot; exact Bool.noConfusion ((hpmB.2.1 x₀ hx₀ hnot y₀ hy₀).symm.trans hb₀)
      obtain ⟨y₀', _, _, hrow₀⟩ := hpmB.1 x₀ hx₀ hx₀_in
      have hy₀_eq : y₀ = y₀' := of_decide_eq_true ((hrow₀ y₀ hy₀).symm.trans hb₀); subst y₀'
      let bState' := swapRow N M (isMinPredLayer N M adj layers d' bState) bState
      have hget_lt : ∀ r < N, ∀ y < M, bState'.getD (r * M + y) false =
          if r = x₀ then decide (y = y_cur) else bState.getD (r * M + y) false :=
        fun r hr y hy ↦ (getD_swapRow_lt hr hy hsel₀).trans (by rw [hlast y hy])
      have hget_last : ∀ y < M, bState'.getD (N * M + y) false = decide (y = y₀) :=
        fun y hy ↦ (getD_swapRow_last hx₀ hy hsel₀).trans (hrow₀ y hy)
      have hy₀_ne : y₀ ≠ y_cur := fun heq ↦ hprev (heq ▸ hl₀)
      refine ⟨hpm₀, ⟨fun x hx hxin ↦ ?_, fun x hx hxnin y hy ↦ ?_,
          fun r₁ hr₁ r₂ hr₂ y hy h1 h2 ↦ ?_⟩,
        y₀, hy₀, hget_last, hl₀, fun x hx ↦ ?_, fun y hy hr_y hne_y x hx ↦ ?_⟩
      · by_cases hxx₀ : x = x₀
        · subst hxx₀; refine ⟨y_cur, hy_cur, hadj₀, fun y' hy' ↦ ?_⟩
          change bState'.getD (x * M + y') false = _
          rw [hget_lt x hx y' hy', ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        · obtain ⟨yx, hyx, hadjx, hrowx⟩ := hpmB.1 x hx hxin
          refine ⟨yx, hyx, hadjx, fun y' hy' ↦ ?_⟩; change bState'.getD (x * M + y') false = _
          rw [hget_lt x hx y' hy', ite_eq_right_iff.mpr fun h ↦ (hxx₀ h).elim, hrowx y' hy']
      · have hne₀ : x ≠ x₀ := fun h ↦ hxnin (h ▸ hx₀_in); change bState'.getD (x * M + y) false = _
        rw [hget_lt x hx y hy, ite_eq_right_iff.mpr fun h ↦ (hne₀ h).elim]
        exact hpmB.2.1 x hx hxnin y hy
      · change bState'.getD (r₁ * M + y) false = _ at h1
        change bState'.getD (r₂ * M + y) false = _ at h2
        rw [hget_lt r₁ hr₁ y hy] at h1; rw [hget_lt r₂ hr₂ y hy] at h2
        by_cases h10 : r₁ = x₀ <;> by_cases h20 : r₂ = x₀
        · omega
        · simp only [h10, h20, ↓reduceIte, decide_eq_true_eq] at h1 h2; subst h1
          exact False.elim (Bool.noConfusion ((hfree r₂ hr₂).symm.trans h2))
        · simp only [h10, h20, ↓reduceIte, decide_eq_true_eq] at h1 h2; subst h2
          exact False.elim (Bool.noConfusion ((hfree r₁ hr₁).symm.trans h1))
        · simp only [h10, h20, ↓reduceIte] at h1 h2; exact hpmB.2.2 r₁ hr₁ r₂ hr₂ y hy h1 h2
      · change bState'.getD (x * M + y₀) false = _; rw [hget_lt x hx y₀ hy₀]
        by_cases hxx₀ : x = x₀
        · simp [hxx₀, hy₀_ne]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hxx₀ h).elim]
          exact Bool.eq_false_iff.mpr fun hbx ↦ hxx₀ (hpmB.2.2 x hx x₀ hx₀ y₀ hy₀ hbx hb₀)
      · have hy_ne_cur : y ≠ y_cur := fun heq ↦ hprev (heq ▸ hr_y)
        change bState'.getD (x * M + y) false = _; rw [hget_lt x hx y hy]
        by_cases hxx₀ : x = x₀
        · subst hxx₀; simp only [↓reduceIte, decide_eq_false hy_ne_cur]
          rw [← hagree y hy (reachAt_mono (Nat.le_succ d') hr_y) hy_ne_cur x hx,
            hrow₀ y hy, decide_eq_false hne_y]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hxx₀ h).elim]
          exact hagree y hy (reachAt_mono (Nat.le_succ d') hr_y) hy_ne_cur x hx

private lemma pm_after_backRun {N M : ℕ} {inA : ℕ → Bool}
    {adj : ℕ → ℕ → Bool} {u : ℕ} {st₀ : List Bool} (hu : u < N) (hinA : inA u = true)
    (hpm₀ : IsPartMatch N M inA adj u st₀)
    (haug : (List.range M).any (isFreeReach N M st₀ (bipLayersRun N M adj u st₀ N)) = true) :
    IsPartMatch N M inA adj (u + 1) ((List.range (N * M)).map fun i ↦
      (bipBackRun N M adj u st₀ (bipLayersRun N M adj u st₀ N) N).getD i false) := by
  let layers := bipLayersRun N M adj u st₀ N; simp only [List.any_eq_true, List.mem_range] at haug
  obtain ⟨yS, hyS, hfreeS, hminS⟩ := exists_min_nat_pred (n := M) haug
  simp only [isFreeReach, isFreeRight, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at hfreeS
  have hN1 : N - 1 < N := Nat.sub_lt (Nat.zero_lt_of_lt hu) Nat.one_pos
  rw [getD_layersRun N M adj u st₀ hN1 hyS] at hfreeS
  have hinit : IsBackStateAt N M inA adj u st₀ (N - 1 - 0) (bipBackInit N M st₀ layers) := by
    have hget_lt : ∀ x < N, ∀ y < M,
        (bipBackInit N M st₀ layers).getD (x * M + y) false = st₀.getD (x * M + y) false := by
      intro x hx y hy; obtain ⟨hlt, _, _⟩ := mul_add_lt_and_div_mod hx hy
      rw [bipBackInit, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlt]),
        ← List.getD_eq_getElem?_getD, getD_map_range _ hlt]
    have hget_last : ∀ y < M,
        (bipBackInit N M st₀ layers).getD (N * M + y) false = decide (y = yS) := fun y hy ↦ by
      rw [bipBackInit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
        show N * M + y - ((List.range (N * M)).map _).length = y by simp,
        ← List.getD_eq_getElem?_getD, getD_map_range _ hy, isMinFreeReach, hminS y hy]
    refine ⟨hpm₀, ⟨fun x hx hxin ↦ ?_, fun x hx hxnin y hy ↦ ?_,
        fun x₁ hx₁ x₂ hx₂ y hy h1 h2 ↦ ?_⟩,
      yS, hyS, hget_last, hfreeS.1, fun x hx ↦ ?_, fun y hy _ _ x hx ↦ hget_lt x hx y hy⟩
    · obtain ⟨yx, hyx, hadjx, hrowx⟩ := hpm₀.1 x hx hxin
      exact ⟨yx, hyx, hadjx, fun y' hy' ↦ by rw [hget_lt x hx y' hy', hrowx y' hy']⟩
    · rw [hget_lt x hx y hy]; exact hpm₀.2.1 x hx hxnin y hy
    · rw [hget_lt x₁ hx₁ y hy] at h1; rw [hget_lt x₂ hx₂ y hy] at h2
      exact hpm₀.2.2 x₁ hx₁ x₂ hx₂ y hy h1 h2
    · rw [hget_lt x hx yS hyS]; exact hfreeS.2 x hx
  have hloop : ∀ k < N,
      IsBackStateAt N M inA adj u st₀ (N - 1 - k) (bipBackRun N M adj u st₀ layers k) := fun k ↦ by
    induction k with
    | zero => intro _; simpa [bipBackRun] using hinit
    | succ k ih =>
      intro hk1; rw [bipBackRun, iterUnary_succ, ← bipBackRun]
      simpa [show N - 2 - k = N - 1 - (k + 1) by omega] using
        isBackStateAt_step hk1 (ih (Nat.lt_of_succ_lt hk1))
  have h0 : IsBackStateAt N M inA adj u st₀ 0 (bipBackRun N M adj u st₀ layers (N - 1)) := by
    simpa [Nat.sub_self] using hloop (N - 1) hN1
  rcases h0 with ⟨_, hpmB, y_cur, hy_cur, hlast, hreach0, hfree, _⟩
  change adj u y_cur = true at hreach0
  let bPrev := bipBackRun N M adj u st₀ layers (N - 1)
  let bFinal := bipBackRun N M adj u st₀ layers N
  have hbFinal_eq : bFinal = swapRow N M (fun x ↦ decide (x = u)) bPrev := by
    have hstep : bipBackRun N M adj u st₀ layers ((N - 1) + 1) =
        bipBackStep N M adj u layers (N - 1) bPrev := by
      rw [bipBackRun, iterUnary_succ, ← bipBackRun]
    have hN_eq : N = (N - 1) + 1 := by omega
    have hnot : decide ((N - 1) + 1 < N) = false := decide_eq_false (by omega)
    change bipBackRun N M adj u st₀ layers N = _
    rw [← hN_eq] at hstep; rw [hstep, bipBackStep, hnot]; rfl
  let st' := (List.range (N * M)).map fun i ↦ bFinal.getD i false
  have hget_st' : ∀ r < N, ∀ y < M, st'.getD (r * M + y) false =
      if r = u then decide (y = y_cur) else bPrev.getD (r * M + y) false := fun r hr y hy ↦ by
    obtain ⟨hlt, _, _⟩ := mul_add_lt_and_div_mod hr hy
    rw [getD_map_range _ hlt, hbFinal_eq, getD_swapRow_lt hr hy (fun _ _ ↦ rfl), hlast y hy]
  refine ⟨fun x hx hxin ↦ ?_, fun x hx hxnin y hy ↦ ?_, fun r₁ hr₁ r₂ hr₂ y hy h1 h2 ↦ ?_⟩
  · by_cases hxu : x = u
    · subst hxu; refine ⟨y_cur, hy_cur, hreach0, fun y' hy' ↦ ?_⟩
      change st'.getD (x * M + y') false = _
      rw [hget_st' x hx y' hy', ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · obtain ⟨yx, hyx, hadjx, hrowx⟩ := hpmB.1 x hx ⟨by omega, hxin.2⟩
      refine ⟨yx, hyx, hadjx, fun y' hy' ↦ ?_⟩; change st'.getD (x * M + y') false = _
      rw [hget_st' x hx y' hy', ite_eq_right_iff.mpr fun h ↦ (hxu h).elim, hrowx y' hy']
  · have hxu : x ≠ u := fun h ↦ hxnin ⟨by omega, h ▸ hinA⟩; change st'.getD (x * M + y) false = _
    rw [hget_st' x hx y hy, ite_eq_right_iff.mpr fun h ↦ (hxu h).elim]
    exact hpmB.2.1 x hx (fun h ↦ hxnin ⟨Nat.lt_succ_of_lt h.1, h.2⟩) y hy
  · change st'.getD (r₁ * M + y) false = _ at h1; change st'.getD (r₂ * M + y) false = _ at h2
    rw [hget_st' r₁ hr₁ y hy] at h1; rw [hget_st' r₂ hr₂ y hy] at h2
    by_cases h1u : r₁ = u <;> by_cases h2u : r₂ = u
    · omega
    · simp only [h1u, h2u, ↓reduceIte, decide_eq_true_eq] at h1 h2; subst h1
      exact False.elim (Bool.noConfusion ((hfree r₂ hr₂).symm.trans h2))
    · simp only [h1u, h2u, ↓reduceIte, decide_eq_true_eq] at h1 h2; subst h2
      exact False.elim (Bool.noConfusion ((hfree r₁ hr₁).symm.trans h1))
    · simp only [h1u, h2u, ↓reduceIte] at h1 h2; exact hpmB.2.2 r₁ hr₁ r₂ hr₂ y hy h1 h2

private lemma any_freeReach_of_match {N M : ℕ} {inA : ℕ → Bool}
    {adj : ℕ → ℕ → Bool} {u : ℕ} {st₀ : List Bool} (hu : u < N) (hinA : inA u = true)
    (hpm₀ : IsPartMatch N M inA adj u st₀) {m : Fin N → ℕ}
    (hm_adj : ∀ x : Fin N, inA x.1 = true → m x < M ∧ adj x.1 (m x) = true)
    (hm_inj : Set.InjOn m {x : Fin N | inA x.1 = true}) :
    (List.range M).any (isFreeReach N M st₀ (bipLayersRun N M adj u st₀ N)) = true := by
  classical
  by_contra hno
  have hnoF : ∀ y : Fin M, reachAt N M adj u st₀ (N - 1) y.1 = true →
      ∃ x : Fin N, x.1 < u ∧ inA x.1 = true ∧ st₀.getD (x.1 * M + y.1) false = true :=
    fun y hr ↦ by
      have hnot_all : ¬ isFreeRight N M st₀ y.1 = true := fun hfr ↦ hno (by
        simp only [List.any_eq_true, List.mem_range, isFreeReach, Bool.and_eq_true]
        have hN1 : N - 1 < N := Nat.sub_lt (Nat.zero_lt_of_lt hu) Nat.one_pos
        exact ⟨y.1, y.2, by rwa [getD_layersRun N M adj u st₀ hN1 y.2], hfr⟩)
      simp only [isFreeRight, List.all_eq_true, List.mem_range, Bool.not_eq_true',
        not_forall, Bool.not_eq_false] at hnot_all
      rcases hnot_all with ⟨x, hx, hstx⟩
      have hxin : x < u ∧ inA x = true := by
        by_contra hnin; exact Bool.noConfusion ((hpm₀.2.1 x hx hnin y.1 y.2).symm.trans hstx)
      exact ⟨⟨x, hx⟩, hxin.1, hxin.2, hstx⟩
  let R (d : ℕ) : Finset (Fin M) := Finset.univ.filter fun y ↦ reachAt N M adj u st₀ d y.1 = true
  let X (d : ℕ) : Finset (Fin N) := Finset.univ.filter fun x ↦
    x.1 < u ∧ inA x.1 = true ∧ ∃ y ∈ R d, st₀.getD (x.1 * M + y.1) false = true
  have hR_sub : ∀ d₁ d₂, d₁ ≤ d₂ → R d₁ ⊆ R d₂ := fun d₁ d₂ hd y hy ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, reachAt_mono hd (Finset.mem_filter.mp hy).2⟩
  let partner : Fin N → ℕ := fun x ↦
    if h : x.1 < u ∧ inA x.1 = true then (hpm₀.1 x.1 x.2 h).choose else 0
  have hcard_RX : ∀ d < N, (R d).card ≤ (X d).card := fun d hd ↦ by
    have hsub : (R d).image Fin.val ⊆ (X d).image partner := fun yv hyv ↦ by
      rcases Finset.mem_image.mp hyv with ⟨y, hyR, rfl⟩
      obtain ⟨x, hxu, hxin, hstx⟩ :=
        hnoF y (Finset.mem_filter.mp (hR_sub d (N - 1) (by omega) hyR)).2
      have hp : partner x = y.1 := by
        dsimp only [partner]; simp only [hxu, hxin, and_self, ↓reduceDIte]
        exact (of_decide_eq_true
          (((hpm₀.1 x.1 x.2 ⟨hxu, hxin⟩).choose_spec.2.2 y.1 y.2).symm.trans hstx)).symm
      exact Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, hxin, y, hyR, hstx⟩, hp⟩
    rw [← Finset.card_image_of_injective (R d) Fin.val_injective]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hX_lt : ∀ d, (X d).card < N := fun d ↦ by
    have hsub : X d ⊆ Finset.univ.erase ⟨u, hu⟩ := fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ Nat.lt_irrefl u (Finset.mem_filter.mp (heq ▸ hx)).2.1, Finset.mem_univ x⟩
    calc (X d).card ≤ (Finset.univ.erase (⟨u, hu⟩ : Fin N)).card := Finset.card_le_card hsub
      _ = N - 1 := by simp [Finset.card_erase_of_mem]
      _ < N := Nat.sub_lt (Nat.zero_lt_of_lt hu) Nat.one_pos
  have hmu := hm_adj ⟨u, hu⟩ hinA
  have hmu_R0 : (⟨m ⟨u, hu⟩, hmu.1⟩ : Fin M) ∈ R 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu.2⟩
  have hex_stab : ∃ d < N, ∀ x ∈ X d, ∃ hmx : m x < M, (⟨m x, hmx⟩ : Fin M) ∈ R d := by
    by_contra hnostab; push Not at hnostab
    have hgrow : ∀ d < N, d + 1 ≤ (R d).card := fun d ↦ by
      induction d with
      | zero => intro _; exact Finset.card_pos.mpr ⟨⟨m ⟨u, hu⟩, hmu.1⟩, hmu_R0⟩
      | succ d ih =>
        intro hd1; have hd : d < N := Nat.lt_of_succ_lt hd1
        obtain ⟨x, hxX, hmx_not⟩ := hnostab d hd
        rcases (Finset.mem_filter.mp hxX).2 with ⟨_, hxin, y₀, hy₀R, hsty₀⟩
        have hmx := hm_adj x hxin
        have hmx_next : (⟨m x, hmx.1⟩ : Fin M) ∈ R (d + 1) := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [reachAt, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
          exact Or.inr ⟨x.1, x.2, hmx.2, y₀.1, y₀.2, (Finset.mem_filter.mp hy₀R).2, hsty₀⟩
        have hlt := Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset (hR_sub d (d + 1) (Nat.le_succ d))).mpr
            ⟨⟨m x, hmx.1⟩, hmx_next, hmx_not hmx.1⟩)
        have hle := ih hd; omega
    have hN1 : N - 1 < N := Nat.sub_lt (Nat.zero_lt_of_lt hu) Nat.one_pos
    have hge := hgrow (N - 1) hN1; have hle_RX := hcard_RX (N - 1) hN1
    have hlt := hX_lt (N - 1); omega
  obtain ⟨d, hd, hstab⟩ := hex_stab; let S : Finset (Fin N) := insert ⟨u, hu⟩ (X d)
  have hu_not_X : (⟨u, hu⟩ : Fin N) ∉ X d := fun hm ↦ Nat.lt_irrefl u (Finset.mem_filter.mp hm).2.1
  have himg_sub : S.image m ⊆ (R d).image Fin.val := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩; rw [Finset.mem_image]
    rcases Finset.mem_insert.mp hxS with rfl | hxX
    · exact ⟨⟨m ⟨u, hu⟩, hmu.1⟩, hR_sub 0 d (Nat.zero_le d) hmu_R0, rfl⟩
    · obtain ⟨hmx, hmR⟩ := hstab x hxX; exact ⟨⟨m x, hmx⟩, hmR, rfl⟩
  have hinj_S : Set.InjOn m (S : Set (Fin N)) := hm_inj.mono fun x hx ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxX
    · exact hinA
    · exact (Finset.mem_filter.mp hxX).2.2.1
  have hcard_le : (X d).card + 1 ≤ (R d).card := by
    rw [← Finset.card_insert_of_notMem hu_not_X, ← Finset.card_image_of_injOn hinj_S]
    exact (Finset.card_le_card himg_sub).trans Finset.card_image_le
  have hle_RX := hcard_RX d hd; omega

/-- `bipartiteMatchingDecider N M inA adj = true` if and only if there exists an injective map
`m : Fin N → ℕ` saturating `{u : Fin N | inA u.1 = true}` with `m u < M` and
`adj u.1 (m u) = true`. -/
theorem bipartiteMatchingDecider_eq_true_iff (N M : ℕ) (inA : ℕ → Bool)
    (adj : ℕ → ℕ → Bool) :
    bipartiteMatchingDecider N M inA adj = true ↔
      ∃ m : Fin N → ℕ, (∀ u : Fin N, inA u.1 = true → m u < M ∧ adj u.1 (m u) = true) ∧
        Set.InjOn m {u : Fin N | inA u.1 = true} := by
  classical
  constructor
  · intro hdec; let st := bipAugmentRun N M inA adj N
    change isValidMatchBits N M inA adj st = true at hdec
    simp only [isValidMatchBits, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq,
      Bool.and_eq_false_iff] at hdec
    rcases hdec with ⟨hrow, hcol⟩
    let m : Fin N → ℕ := fun u ↦
      if h : ∃ y < M, st.getD (u.1 * M + y) false = true ∧ adj u.1 y = true then h.choose else 0
    have hm_spec : ∀ u : Fin N, inA u.1 = true →
        m u < M ∧ st.getD (u.1 * M + m u) false = true ∧ adj u.1 (m u) = true := fun u huA ↦ by
      have hex : ∃ y < M, st.getD (u.1 * M + y) false = true ∧ adj u.1 y = true :=
        (hrow u.1 u.2).resolve_left (by simp [huA])
      dsimp only [m]; simp only [hex, ↓reduceDIte]
      exact ⟨hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2⟩
    refine ⟨m, fun u huA ↦ ⟨(hm_spec u huA).1, (hm_spec u huA).2.2⟩,
      fun u₁ hu₁ u₂ hu₂ h12 ↦ ?_⟩
    obtain ⟨hy₁, hst₁, _⟩ := hm_spec u₁ hu₁; obtain ⟨_, hst₂, _⟩ := hm_spec u₂ hu₂
    rw [← h12] at hst₂
    rcases hcol u₁.1 u₁.2 u₂.1 u₂.2 with heq | hall
    · exact Fin.ext heq
    · exact (hall (m u₁) hy₁).elim (fun h1 ↦ Bool.noConfusion (h1.symm.trans hst₁))
        (fun h2 ↦ Bool.noConfusion (h2.symm.trans hst₂))
  · rintro ⟨m, hm_adj, hm_inj⟩
    have hrun : ∀ u ≤ N, IsPartMatch N M inA adj u (bipAugmentRun N M inA adj u) := fun u ↦ by
      induction u with
      | zero =>
        intro _; refine ⟨fun _ _ ⟨h, _⟩ ↦ (Nat.not_lt_zero _ h).elim, fun x hx _ y hy ↦ ?_,
          fun x₁ hx₁ _ _ y hy h1 _ ↦ ?_⟩
        · obtain ⟨hlt, _, _⟩ := mul_add_lt_and_div_mod hx hy
          rw [bipAugmentRun, iterUnary_zero, List.getD_eq_getElem?_getD,
            List.getElem?_replicate, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]; rfl
        · obtain ⟨hlt, _, _⟩ := mul_add_lt_and_div_mod hx₁ hy
          rw [bipAugmentRun, iterUnary_zero, List.getD_eq_getElem?_getD,
            List.getElem?_replicate, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim] at h1
          exact False.elim (Bool.noConfusion h1)
      | succ u ih =>
        intro hu1; have hu : u < N := Nat.lt_of_succ_le hu1; have hpm := ih (le_of_lt hu)
        rw [bipAugmentRun, iterUnary_succ, ← bipAugmentRun]; dsimp only [bipAugmentStep]
        by_cases hinA : inA u = true
        · have haug := any_freeReach_of_match hu hinA hpm hm_adj hm_inj
          simp only [hinA, haug, Bool.and_self, ↓reduceIte]
          exact pm_after_backRun hu hinA hpm haug
        · simp only [Bool.eq_false_iff.mpr hinA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          let st₀ := bipAugmentRun N M inA adj u
          have hget : ∀ x < N, ∀ y < M,
              ((List.range (N * M)).map fun i ↦ st₀.getD i false).getD (x * M + y) false =
                st₀.getD (x * M + y) false := fun x hx y hy ↦
            getD_map_range _ (mul_add_lt_and_div_mod hx hy).1
          refine ⟨fun x hx ⟨hxu1, hxA⟩ ↦ ?_, fun x hx hxnin y hy ↦ ?_,
            fun x₁ hx₁ x₂ hx₂ y hy h1 h2 ↦ ?_⟩
          · have hxu : x < u :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hxu1) fun h ↦ hinA (h ▸ hxA)
            obtain ⟨yx, hyx, hadjx, hrowx⟩ := hpm.1 x hx ⟨hxu, hxA⟩
            exact ⟨yx, hyx, hadjx, fun y' hy' ↦ by rw [hget x hx y' hy', hrowx y' hy']⟩
          · rw [hget x hx y hy]
            exact hpm.2.1 x hx (fun h ↦ hxnin ⟨Nat.lt_succ_of_lt h.1, h.2⟩) y hy
          · rw [hget x₁ hx₁ y hy] at h1; rw [hget x₂ hx₂ y hy] at h2
            exact hpm.2.2 x₁ hx₁ x₂ hx₂ y hy h1 h2
    have hpmN := hrun N le_rfl
    change isValidMatchBits N M inA adj (bipAugmentRun N M inA adj N) = true
    simp only [isValidMatchBits, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq,
      Bool.and_eq_false_iff]
    refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    · by_cases huA : inA u = true
      · obtain ⟨y, hy, hadj, hrow⟩ := hpmN.1 u hu ⟨hu, huA⟩
        exact Or.inr ⟨y, hy, by rw [hrow y hy]; simp, hadj⟩
      · exact Or.inl (Bool.eq_false_iff.mpr huA)
    · by_cases heq : u₁ = u₂
      · exact Or.inl heq
      · refine Or.inr fun y hy ↦ ?_
        by_cases h1 : (bipAugmentRun N M inA adj N).getD (u₁ * M + y) false = true
        · exact Or.inr (Bool.eq_false_iff.mpr fun h2 ↦ heq (hpmN.2.2 u₁ hu₁ u₂ hu₂ y hy h1 h2))
        · exact Or.inl (Bool.eq_false_iff.mpr h1)

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma iterUnary_ctx {α : Type} (step : α → ℕ → List Bool → List Bool)
    (init : α → List Bool) (x : α) :
    ∀ k : ℕ, iterUnary (fun p : (α × ℕ) × List Bool ↦ step p.1.1 p.1.2 p.2) init x k =
      iterUnary (fun p : (Unit × ℕ) × List Bool ↦ step x p.1.2 p.2) (fun _ ↦ init x) () k
  | 0 => by simp
  | k + 1 => by rw [iterUnary_succ, iterUnary_succ, iterUnary_ctx step init x k]
private lemma poly_swapRow {Γ γΓ : Type} [Finite γΓ]
    {eΓ : Γ → List γΓ} {N M : Γ → ℕ} {sel : Γ → ℕ → Bool} {bState : Γ → List Bool}
    (hN : ComputableInPolyTime eΓ unaryUnit N) (hM : ComputableInPolyTime eΓ unaryUnit M)
    (hsel : ComputableInPolyTime (encodeProdList eΓ unaryUnit) encodeBool (fun p ↦ sel p.1 p.2))
    (hb : ComputableInPolyTime eΓ (id : List Bool → List Bool) bState) :
    ComputableInPolyTime eΓ (id : List Bool → List Bool)
      (fun g ↦ swapRow (N g) (M g) (sel g) (bState g)) := by
  let enc1 := encodeProdList eΓ unaryUnit
  have h0 : ComputableInPolyTime enc1 eΓ Prod.fst := pfst
  have hr := pdiv psnd (h0.comp hM); have hy := pmod psnd (h0.comp hM)
  have h00 : ComputableInPolyTime (encodeProdList enc1 unaryUnit) eΓ (fun q ↦ q.1.1) :=
    pfst.comp pfst
  exact ((pmul (padd hN (pconst 1)) hM).build_bool_list
    (ComputableInPolyTime.ite (plt hr (h0.comp hN))
      (ComputableInPolyTime.ite ((h0.prodMk hr).comp hsel)
        (pgetD (h0.comp hb) (padd (pmul (h0.comp hN) (h0.comp hM)) hy))
        (pgetD (h0.comp hb) (padd (pmul hr (h0.comp hM)) hy)))
      ((h0.comp hN).exists_lt (((h00.prodMk psnd).comp hsel).and
        (pgetD (h00.comp hb) (padd (pmul psnd (h00.comp hM)) (pfst.comp hy))))))).of_eq fun _ ↦ rfl

/-- `bipartiteMatchingDecider` is computable in polynomial time whenever the bounds `N, M`, the
left-set filter `inA`, and the adjacency test `adj` are computable in polynomial time. -/
theorem computableInPolyTime_bipartiteMatchingDecider {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {N M : α → ℕ} {inA : α → ℕ → Bool} {adj : α → ℕ → ℕ → Bool}
    (hN : ComputableInPolyTime ea unaryUnit N) (hM : ComputableInPolyTime ea unaryUnit M)
    (hinA : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ inA p.1 p.2))
    (hadj : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool (fun p ↦ adj p.1.1 p.1.2 p.2)) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ bipartiteMatchingDecider (N x) (M x) (inA x) (adj x)) := by
  rcases hN.exists_output_length_poly with ⟨BN, hBN⟩
  rcases hM.exists_output_length_poly with ⟨BM, hBM⟩
  have hN_le : ∀ x, N x ≤ BN.eval (ea x).length := fun x ↦ by simpa [length_unaryUnit] using hBN x
  have hM_le : ∀ x, M x ≤ BM.eval (ea x).length := fun x ↦ by simpa [length_unaryUnit] using hBM x
  let Γ₁ := (α × ℕ) × List Bool
  let eΓ₁ : Γ₁ → List ((αΓ ⊕ Unit) ⊕ Bool) :=
    encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hx₁ : ComputableInPolyTime eΓ₁ ea (fun p : Γ₁ ↦ p.1.1) := pfst.comp pfst
  have hu₁ : ComputableInPolyTime eΓ₁ unaryUnit (fun p : Γ₁ ↦ p.1.2) := pfst.comp psnd
  have hst₁ : ComputableInPolyTime eΓ₁ (id : List Bool → List Bool) Prod.snd := psnd
  have hN₁ : ComputableInPolyTime eΓ₁ unaryUnit (fun p : Γ₁ ↦ N p.1.1) := hx₁.comp hN
  have hM₁ : ComputableInPolyTime eΓ₁ unaryUnit (fun p : Γ₁ ↦ M p.1.1) := hx₁.comp hM
  have hlen₁ : ∀ p : Γ₁, (ea p.1.1).length ≤ (eΓ₁ p).length := fun p ↦ by
    simp [eΓ₁, length_encodeProdList]; omega
  let Γ₂ := (Γ₁ × ℕ) × List Bool
  let eΓ₂ := encodeProdList (encodeProdList eΓ₁ unaryUnit) (id : List Bool → List Bool)
  have hp₂ : ComputableInPolyTime eΓ₂ eΓ₁ (fun q : Γ₂ ↦ q.1.1) := pfst.comp pfst
  have hd₂ : ComputableInPolyTime eΓ₂ unaryUnit (fun q : Γ₂ ↦ q.1.2) := pfst.comp psnd
  have hl₂ : ComputableInPolyTime eΓ₂ (id : List Bool → List Bool) Prod.snd := psnd
  let stepL (q : Γ₁) := bipLayersStep (N q.1.1) (M q.1.1) (adj q.1.1) q.1.2 q.2
  have hLayersStep : ComputableInPolyTime eΓ₂ (id : List Bool → List Bool)
       (fun q : Γ₂ ↦ stepL q.1.1 q.1.2 q.2) := by
    let eΓ₂y := encodeProdList eΓ₂ unaryUnit
    have hq : ComputableInPolyTime eΓ₂y eΓ₂ Prod.fst := pfst
    have hy : ComputableInPolyTime eΓ₂y unaryUnit Prod.snd := psnd
    have hxp : ComputableInPolyTime eΓ₂y ea (fun r ↦ r.1.1.1.1.1) := hq.comp (hp₂.comp hx₁)
    have hMp : ComputableInPolyTime eΓ₂y unaryUnit (fun r ↦ M r.1.1.1.1.1) := hq.comp (hp₂.comp hM₁)
    have hdp : ComputableInPolyTime eΓ₂y unaryUnit (fun r ↦ r.1.1.2) := hq.comp hd₂
    have hlp : ComputableInPolyTime eΓ₂y (id : List Bool → List Bool) (fun r ↦ r.1.2) := hq.comp hl₂
    let eΓ₂yx := encodeProdList eΓ₂y unaryUnit
    have hr : ComputableInPolyTime eΓ₂yx eΓ₂y Prod.fst := pfst
    have hx : ComputableInPolyTime eΓ₂yx unaryUnit Prod.snd := psnd
    have hs : ComputableInPolyTime (encodeProdList eΓ₂yx unaryUnit) eΓ₂y (fun s ↦ s.1.1) :=
      pfst.comp pfst
    have hexX := (hq.comp (hp₂.comp hN₁)).exists_lt
      ((((hr.comp hxp).prodMk hx).prodMk (hr.comp hy) |>.comp hadj).and
        ((hr.comp hMp).exists_lt ((pgetD (hs.comp hlp)
          (padd (pmul (psub (hs.comp hdp) (pconst 1)) (hs.comp hMp)) psnd)).and
          (pgetD (hs.comp (hq.comp (hp₂.comp hst₁)))
            (padd (pmul (pfst.comp psnd) (hs.comp hMp)) psnd)))))
    exact (hl₂.prodMk ((hp₂.comp hM₁).build_bool_list
      (ComputableInPolyTime.ite (peq hdp (pconst 0))
        (((hxp.prodMk (hq.comp (hp₂.comp hu₁))).prodMk hy).comp hadj)
        ((pgetD hlp (padd (pmul (psub hdp (pconst 1)) hMp) hy)).or hexX)))).comp
      computableInPolyTime_list_append
  let runL (p : Γ₁) := bipLayersRun (N p.1.1) (M p.1.1) (adj p.1.1) p.1.2 p.2 (N p.1.1)
  have hLayers : ComputableInPolyTime eΓ₁ (id : List Bool → List Bool) runL := by
    refine (hN₁.iterate_unary (pconst []) hLayersStep (BN * BM) fun p j hj ↦ ?_).of_eq fun p ↦
      iterUnary_ctx stepL (fun _ ↦ []) p (N p.1.1)
    rw [iterUnary_ctx stepL (fun _ ↦ []) p j, ← bipLayersRun, length_layersRun,
      Polynomial.eval_mul]
    exact Nat.mul_le_mul (hj.trans ((hN_le p.1.1).trans (BN.monotone_eval_nat (hlen₁ p))))
      ((hM_le p.1.1).trans (BM.monotone_eval_nat (hlen₁ p)))
  let eΓ₁y := encodeProdList eΓ₁ unaryUnit
  have hFreeReach : ComputableInPolyTime eΓ₁y encodeBool
      (fun p : Γ₁ × ℕ ↦ isFreeReach (N p.1.1.1) (M p.1.1.1) p.1.2 (runL p.1) p.2) :=
    (pgetD (pfst.comp hLayers)
      (padd (pmul (psub (pfst.comp hN₁) (pconst 1)) (pfst.comp hM₁)) psnd)).and
      ((pfst.comp hN₁).forall_lt (pgetD ((pfst.comp pfst).comp hst₁)
        (padd (pmul psnd ((pfst.comp pfst).comp hM₁)) (pfst.comp psnd))).not)
  have hMinFreeReach := hFreeReach.and ((pfst.comp hM₁).forall_lt
    ((plt psnd (pfst.comp psnd)).and (((pfst.comp pfst).prodMk psnd).comp hFreeReach)).not)
  let initB (q : Γ₁) := bipBackInit (N q.1.1) (M q.1.1) q.2 (runL q)
  let stepB (q : Γ₁) := bipBackStep (N q.1.1) (M q.1.1) (adj q.1.1) q.1.2 (runL q)
  have hBackInit : ComputableInPolyTime eΓ₁ (id : List Bool → List Bool) initB :=
    (((pmul hN₁ hM₁).build_bool_list (pgetD (pfst.comp hst₁) psnd)).prodMk
      (hM₁.build_bool_list hMinFreeReach)).comp computableInPolyTime_list_append
  have hBackStep : ComputableInPolyTime eΓ₂ (id : List Bool → List Bool)
      (fun q : Γ₂ ↦ stepB q.1.1 q.1.2 q.2) := by
    have hN₂ := hp₂.comp hN₁; have hM₂ := hp₂.comp hM₁; have hL₂ := hp₂.comp hLayers
    have hd' := psub (psub hN₂ (pconst 2)) hd₂
    have hq : ComputableInPolyTime (encodeProdList eΓ₂ unaryUnit) eΓ₂ Prod.fst := pfst
    have hq0 : ComputableInPolyTime
        (encodeProdList (encodeProdList eΓ₂ unaryUnit) unaryUnit) eΓ₂ (fun s ↦ s.1.1) :=
      pfst.comp pfst
    have hHasPred : ComputableInPolyTime (encodeProdList eΓ₂ unaryUnit) encodeBool
        (fun r : Γ₂ × ℕ ↦ hasPredLayer (N r.1.1.1.1.1) (M r.1.1.1.1.1) (adj r.1.1.1.1.1)
          (runL r.1.1.1) (N r.1.1.1.1.1 - 2 - r.1.1.2) r.1.2 r.2) :=
      ((hq.comp hM₂).exists_lt
        ((pgetD (hq0.comp hl₂) (padd (pmul (hq0.comp hN₂) (hq0.comp hM₂)) psnd)).and
          ((((hq0.comp (hp₂.comp hx₁)).prodMk (pfst.comp psnd)).prodMk psnd).comp hadj))).and
      ((hq.comp hM₂).exists_lt
        ((pgetD (hq0.comp hl₂) (padd (pmul (pfst.comp psnd) (hq0.comp hM₂)) psnd)).and
          (pgetD (hq0.comp hL₂) (padd (pmul (hq0.comp hd') (hq0.comp hM₂)) psnd))))
    have hMinPred := hHasPred.and ((pfst.comp hN₂).forall_lt
      ((plt psnd (pfst.comp psnd)).and (((pfst.comp pfst).prodMk psnd).comp hHasPred)).not)
    have hCond2 := hM₂.exists_lt
      ((pgetD (pfst.comp hl₂) (padd (pmul (pfst.comp hN₂) (pfst.comp hM₂)) psnd)).and
        (pgetD (pfst.comp hL₂) (padd (pmul (pfst.comp hd') (pfst.comp hM₂)) psnd)))
    exact ComputableInPolyTime.ite (plt (padd hd₂ (pconst 1)) hN₂)
      (ComputableInPolyTime.ite hCond2 hl₂ (poly_swapRow hN₂ hM₂ hMinPred hl₂))
      (poly_swapRow hN₂ hM₂ (peq psnd (pfst.comp (hp₂.comp hu₁))) hl₂)
  have hBack : ComputableInPolyTime eΓ₁ (id : List Bool → List Bool)
      (fun p : Γ₁ ↦ bipBackRun (N p.1.1) (M p.1.1) (adj p.1.1) p.1.2 p.2 (runL p) (N p.1.1)) := by
    refine (hN₁.iterate_unary hBackInit hBackStep ((BN + Polynomial.C 1) * BM)
      fun p j _ ↦ ?_).of_eq fun p ↦ iterUnary_ctx stepB initB p (N p.1.1)
    rw [iterUnary_ctx stepB initB p j, ← bipBackRun, length_bipBackRun, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C]
    exact Nat.mul_le_mul
      (Nat.add_le_add_right ((hN_le p.1.1).trans (BN.monotone_eval_nat (hlen₁ p))) 1)
      ((hM_le p.1.1).trans (BM.monotone_eval_nat (hlen₁ p)))
  let stepA (y : α) := bipAugmentStep (N y) (M y) (inA y) (adj y)
  let initA (y : α) := List.replicate (N y * M y) false
  have hAugStep : ComputableInPolyTime eΓ₁ (id : List Bool → List Bool)
      (fun p : Γ₁ ↦ stepA p.1.1 p.1.2 p.2) :=
    ComputableInPolyTime.ite (((hx₁.prodMk hu₁).comp hinA).and (hM₁.exists_lt hFreeReach))
      ((pmul hN₁ hM₁).build_bool_list (pgetD (pfst.comp hBack) psnd))
      ((pmul hN₁ hM₁).build_bool_list (pgetD (pfst.comp hst₁) psnd))
  have hAugRun : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x : α ↦ bipAugmentRun (N x) (M x) (inA x) (adj x) (N x)) := by
    have hInit0 : ComputableInPolyTime ea (id : List Bool → List Bool) initA :=
      ((pmul hN hM).prodMk (pconst false)).comp computableInPolyTime_list_replicate
    refine (hN.iterate_unary hInit0 hAugStep (BN * BM) fun x j _ ↦ ?_).of_eq fun x ↦
      iterUnary_ctx stepA initA x (N x)
    rw [iterUnary_ctx stepA initA x j, ← bipAugmentRun, length_bipAugmentRun, Polynomial.eval_mul]
    exact Nat.mul_le_mul (hN_le x) (hM_le x)
  let enc3 := encodeProdList (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) unaryUnit
  have hx3 : ComputableInPolyTime enc3 ea (fun r ↦ r.1.1.1) := (pfst.comp pfst).comp pfst
  have hu1 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.1.2) := (pfst.comp pfst).comp psnd
  have hu2 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  exact (hN.forall_lt (hinA.not.or ((pfst.comp hM).exists_lt
      ((pgetD ((pfst.comp pfst).comp hAugRun)
        (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hM)) psnd)).and hadj)))).and
    (hN.forall_lt ((pfst.comp hN).forall_lt
      ((peq (pfst.comp psnd) psnd).or (((pfst.comp pfst).comp hM).forall_lt
        ((pgetD (hx3.comp hAugRun) (padd (pmul hu1 (hx3.comp hM)) psnd)).and
          (pgetD (hx3.comp hAugRun) (padd (pmul hu2 (hx3.comp hM)) psnd))).not))))

end BipartiteMatching

end Papers.arxiv_2608_26593
