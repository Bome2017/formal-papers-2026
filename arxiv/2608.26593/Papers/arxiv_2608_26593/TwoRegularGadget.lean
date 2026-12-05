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

public import Papers.arxiv_2608_26593.TwoRegularCycles

/-!
# Claim 1 and Equivalence for the $2$-Regular $(3,4)$-SAT Reduction

This module formalizes Claim 1(a)--(c) and the forward and backward equivalence between
$(3,4)$-SAT satisfiability and oriented identifying code existence on `twoRegularIdCodeOf Φ` from
Soura Sena Das and Sagnik Sen, *"On identifying codes on oriented graphs"* (`arXiv:2608.26593v1`,
Section 2), under standard Lean axioms.

## Main declarations

- `s1Elem`, `s2Elem`, `s3Elem`, `S_i_1`, `S_i_2`, `S_i_3`, `S_i`, `card_S_i_1`, `card_S_i_2`,
  `card_S_i_3`, `card_S_i`.
- `claim_one_a_source_or_sink`, `claim_one_b_twelve_sources_and_sinks`,
  `claim_one_c_alternating_orientation`,
  `exists_varGadget_orientedIdentifier_of_mem_S_i_1_union_S_i_2`,
  `varBlockFinset_eq_orientedIdFinset_outside_clauses_iff_isCycleSource`.
- `isSatisfiable_of_isOrientedIdCode_twoRegularIdCodeOf`,
  `isOrientedIdCode_twoRegularIdCodeOf_of_isSatisfiable`,
  `isOrientedIdCode_twoRegularIdCodeOf_iff`,
  `twoRegularIdCodeOf_mem_regularIdCodeLanguage_iff`.

## Source correspondence

- `IsIDCode_v5__1_.tex`: Section 2 (lines 375--550, Claim 1(a)--(c), and `\label{cor 2-regular
  bipartite}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_26593

open Computability Finset Function
variable {Φ : ThreeSATInstance}

/-! ### Section 4: Candidate Families $S_{i,1}, S_{i,2}, S_{i,3}, S_i$ and Claim 1 -/
variable {D : Digraph (Fin (twoRegularNumVerts Φ))}
/-- Singleton code subset `{a_{i,j}}` embedded into `Fin (twoRegularNumVerts Φ)`. -/
def s1Elem (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    Finset (Fin (twoRegularNumVerts Φ)) := finsetMapEmb (varCycleVertEmb Φ i) {j}
/-- Adjacent pair subset `{a_{i,j}, a_{i,j+1}}` in variable cycle `i`. -/
def s2Elem (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    Finset (Fin (twoRegularNumVerts Φ)) := finsetMapEmb (varCycleVertEmb Φ i) {j, cycleNext j}
/-- Centered triple `{a_{i,j-1}, a_{i,j}, a_{i,j+1}}` in variable cycle `i`. -/
def s3Elem (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) : Finset (Fin (twoRegularNumVerts
    Φ)) :=
  finsetMapEmb (varCycleVertEmb Φ i) {cyclePrev j, j, cycleNext j}
theorem s1Elem_eq (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    s1Elem Φ i j = {varCycleVert Φ i j} := by ext x; simp [s1Elem]
theorem s2Elem_eq (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    s2Elem Φ i j = {varCycleVert Φ i j, varCycleVert Φ i (cycleNext j)} := by ext x; simp [s2Elem]
theorem s3Elem_eq (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) : s3Elem Φ i j =
    {varCycleVert Φ i (cyclePrev j), varCycleVert Φ i j, varCycleVert Φ i (cycleNext j)} := by
  ext x; simp [s3Elem]
@[simp, grind =] theorem card_s1Elem (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    (s1Elem Φ i j).card = 1 := by simp [s1Elem]
@[simp, grind =] theorem card_s2Elem (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    (s2Elem Φ i j).card = 2 := by
  rw [s2Elem, finsetMapEmb_apply, Finset.card_map]
  exact Finset.card_pair (cycleNext_ne_self j).symm
@[simp, grind =] theorem card_s3Elem (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    (s3Elem Φ i j).card = 3 := by rw [s3Elem, finsetMapEmb_apply, Finset.card_map]; revert j; decide
theorem s1Elem_injective (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    Function.Injective (s1Elem Φ i) := fun _ _ h ↦
  Finset.singleton_injective ((finsetMapEmb (varCycleVertEmb Φ i)).injective h)
theorem s2Elem_injective (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    Function.Injective (s2Elem Φ i) := fun _ _ h ↦
  rawPair_injective ((finsetMapEmb (varCycleVertEmb Φ i)).injective h)
theorem s3Elem_injective (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    Function.Injective (s3Elem Φ i) := fun _ _ h ↦
  rawTriple_injective ((finsetMapEmb (varCycleVertEmb Φ i)).injective h)
private lemma var_eq_of_mem_map_cycleEmb {i₁ i₂ : Fin Φ.numVars} {s₁ s₂ : Finset (Fin 24)} {j₁ : Fin
    24} (hj₁ : j₁ ∈ s₁) (h : finsetMapEmb (varCycleVertEmb Φ i₁) s₁ = finsetMapEmb (varCycleVertEmb
    Φ i₂) s₂) : i₁ = i₂ := by
  have hmem : varCycleVert Φ i₁ j₁ ∈ finsetMapEmb (varCycleVertEmb Φ i₂) s₂ :=
    h ▸ Finset.mem_map.mpr ⟨j₁, hj₁, rfl⟩
  rcases Finset.mem_map.mp hmem with ⟨j₂, _, heq⟩; exact (varCycleVert_inj.mp heq).1.symm
theorem s1Elem_inj {i₁ i₂ : Fin Φ.numVars} {j₁ j₂ : Fin 24} (h : s1Elem Φ i₁ j₁ = s1Elem Φ i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi := var_eq_of_mem_map_cycleEmb (mem_singleton_self j₁) h
  subst hi; exact ⟨rfl, s1Elem_injective Φ i₁ h⟩
theorem s2Elem_inj {i₁ i₂ : Fin Φ.numVars} {j₁ j₂ : Fin 24} (h : s2Elem Φ i₁ j₁ = s2Elem Φ i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi := var_eq_of_mem_map_cycleEmb (mem_insert_self j₁ _) h
  subst hi; exact ⟨rfl, s2Elem_injective Φ i₁ h⟩
theorem s3Elem_inj {i₁ i₂ : Fin Φ.numVars} {j₁ j₂ : Fin 24} (h : s3Elem Φ i₁ j₁ = s3Elem Φ i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi := var_eq_of_mem_map_cycleEmb (mem_insert_self _ _) h
  subst hi; exact ⟨rfl, s3Elem_injective Φ i₁ h⟩
theorem s3Elem_blockCenterIdx (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (b : Fin 8) : s3Elem Φ i
    (blockCenterIdx b) = varBlockFinset Φ i b := by
  rw [s3Elem, finsetMapEmb_apply, varBlockFinset_def, rawBlock_eq_triple]
/-- All 24 singleton candidate identifier subsets on variable cycle `i`. -/
def S_i_1 (Φ : ThreeSATInstance) (i : Fin Φ.numVars) : Finset (Finset (Fin (twoRegularNumVerts Φ)))
    :=
  rawS1.map (finsetMapEmb (varCycleVertEmb Φ i))
/-- All 24 doubleton candidate identifier subsets on variable cycle `i`. -/
def S_i_2 (Φ : ThreeSATInstance) (i : Fin Φ.numVars) : Finset (Finset (Fin (twoRegularNumVerts Φ)))
    :=
  rawS2.map (finsetMapEmb (varCycleVertEmb Φ i))
/-- All 24 triple candidate identifier subsets on variable cycle `i`. -/
def S_i_3 (Φ : ThreeSATInstance) (i : Fin Φ.numVars) : Finset (Finset (Fin (twoRegularNumVerts Φ)))
    :=
  rawS3.map (finsetMapEmb (varCycleVertEmb Φ i))
/-- All 72 candidate identifier subsets $S_i = S_{i,1} \cup S_{i,2} \cup S_{i,3}$ on cycle `i`. -/
def S_i (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    Finset (Finset (Fin (twoRegularNumVerts Φ))) := S_i_1 Φ i ∪ S_i_2 Φ i ∪ S_i_3 Φ i
@[simp, grind =] theorem card_S_i_1 (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    (S_i_1 Φ i).card = 24 := by rw [S_i_1, Finset.card_map, card_rawS1]
@[simp, grind =] theorem card_S_i_2 (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    (S_i_2 Φ i).card = 24 := by rw [S_i_2, Finset.card_map, card_rawS2]
@[simp, grind =] theorem card_S_i_3 (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    (S_i_3 Φ i).card = 24 := by rw [S_i_3, Finset.card_map, card_rawS3]
@[simp, grind =] theorem card_S_i_1_union_S_i_2 (Φ : ThreeSATInstance) (i : Fin Φ.numVars) : (S_i_1
    Φ i ∪ S_i_2 Φ i).card = 48 := by
  rw [S_i_1, S_i_2, ← Finset.map_union, Finset.card_map, card_rawS1_union_rawS2]
@[simp, grind =] theorem card_S_i (Φ : ThreeSATInstance) (i : Fin Φ.numVars) : (S_i Φ i).card = 72
    := by
  rw [S_i, S_i_1, S_i_2, S_i_3, ← Finset.map_union, ← Finset.map_union, Finset.card_map]
  exact card_rawS
@[simp, grind =] theorem mem_S_i_1_iff {i : Fin Φ.numVars} {F : Finset (Fin (twoRegularNumVerts Φ))}
    : F ∈ S_i_1 Φ i ↔ ∃ j : Fin 24, s1Elem Φ i j = F := by simp [S_i_1, rawS1_def, s1Elem]
@[simp, grind =] theorem mem_S_i_2_iff {i : Fin Φ.numVars} {F : Finset (Fin (twoRegularNumVerts Φ))}
    : F ∈ S_i_2 Φ i ↔ ∃ j : Fin 24, s2Elem Φ i j = F := by simp [S_i_2, rawS2_def, s2Elem]
@[simp, grind =] theorem mem_S_i_3_iff {i : Fin Φ.numVars} {F : Finset (Fin (twoRegularNumVerts Φ))}
    : F ∈ S_i_3 Φ i ↔ ∃ j : Fin 24, s3Elem Φ i j = F := by simp [S_i_3, rawS3_def, s3Elem]
/-- Predicate that cycle vertex $a_{i,j}$ has outgoing arcs to both neighbors on $A_i$. -/
def IsCycleSource (D : Digraph (Fin (twoRegularNumVerts Φ))) (i : Fin Φ.numVars) (j : Fin 24) : Prop
    :=
  D.Adj (varCycleVert Φ i j) (varCycleVert Φ i (cycleNext j)) ∧
    D.Adj (varCycleVert Φ i j) (varCycleVert Φ i (cyclePrev j))
/-- Predicate that cycle vertex $a_{i,j}$ has incoming arcs from both neighbors on $A_i$. -/
def IsCycleSink (D : Digraph (Fin (twoRegularNumVerts Φ))) (i : Fin Φ.numVars) (j : Fin 24) : Prop
    :=
  D.Adj (varCycleVert Φ i (cycleNext j)) (varCycleVert Φ i j) ∧
    D.Adj (varCycleVert Φ i (cyclePrev j)) (varCycleVert Φ i j)
/-- Finite set of codewords in the oriented identifier $I_D(u)$ of vertex `u`. -/
noncomputable def orientedIdFinset (D : Digraph (Fin (twoRegularNumVerts Φ))) (u : Fin
    (twoRegularNumVerts Φ)) : Finset (Fin (twoRegularNumVerts Φ)) :=
  (twoRegularCode Φ).filter fun c ↦
    let _ := Classical.decRel D.Adj; decide (D.Adj u c ∨ c = u)
@[simp, grind =] theorem mem_orientedIdFinset_iff {u c : Fin (twoRegularNumVerts Φ)} : c ∈
    orientedIdFinset D u ↔ c ∈ orientedIdentifier D (twoRegularIdCodeOf Φ).codeSet u := by
  change c ∈ orientedIdFinset D u ↔ (c = u ∨ D.Adj u c) ∧ c ∈ twoRegularCode Φ
  classical simp [orientedIdFinset, or_comm, and_comm]
@[simp, grind =] theorem coe_orientedIdFinset (D : Digraph (Fin (twoRegularNumVerts Φ))) (u : Fin
    (twoRegularNumVerts Φ)) : (orientedIdFinset D u : Set (Fin (twoRegularNumVerts Φ))) =
    orientedIdentifier D (twoRegularIdCodeOf Φ).codeSet u :=
    by
  ext c; exact mem_orientedIdFinset_iff
theorem idFinset_ne_empty (hId : IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (u : Fin
    (twoRegularNumVerts Φ)) : orientedIdFinset D u ≠ ∅ := by
  rw [← nonempty_iff_ne_empty, ← Finset.coe_nonempty, coe_orientedIdFinset]; exact hId.1 u
theorem idFinset_injective (hId : IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) :
    Function.Injective (orientedIdFinset D) := fun _ _ h ↦
  hId.2 (by rw [← coe_orientedIdFinset, ← coe_orientedIdFinset, h])
theorem idFinset_subset_nonCode (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) {u : Fin
    (twoRegularNumVerts Φ)}
    (hu : u ∉ twoRegularCode Φ) : orientedIdFinset D u ⊆ nonCodeNeighborFinset Φ u := by
  rw [← Finset.coe_subset, coe_orientedIdFinset, ← codeNeighborSet_twoRegularGraph_of_notMem hu]
  exact orientedIdentifier_subset_codeNeighborSet_of_notMem hD hu
private lemma mem_S12_of_subset_s2Elem {i : Fin Φ.numVars} (j : Fin 24) {F : Finset (Fin
    (twoRegularNumVerts Φ))} (hne :
    F ≠ ∅) (hsub : F ⊆ s2Elem Φ i j) : F ∈ S_i_1 Φ i ∪ S_i_2 Φ i := by
  rw [mem_union, mem_S_i_1_iff, mem_S_i_2_iff]
  by_cases h1 : varCycleVert Φ i j ∈ F <;> by_cases h2 : varCycleVert Φ i (cycleNext j) ∈ F
  · right; refine ⟨j, Finset.Subset.antisymm ?_ hsub⟩
    rw [s2Elem_eq, insert_subset_iff, singleton_subset_iff]; exact ⟨h1, h2⟩
  · left; refine ⟨j, Finset.Subset.antisymm ?_ fun x hx ↦ ?_⟩
    · rw [s1Elem_eq, singleton_subset_iff]; exact h1
    · rcases mem_insert.mp (by rw [← s2Elem_eq]; exact hsub hx) with rfl | h'
      · simp [s1Elem_eq]
      · exact (h2 (mem_singleton.mp h' ▸ hx)).elim
  · left; refine ⟨cycleNext j, Finset.Subset.antisymm ?_ fun x hx ↦ ?_⟩
    · rw [s1Elem_eq, singleton_subset_iff]; exact h2
    · rcases mem_insert.mp (by rw [← s2Elem_eq]; exact hsub hx) with rfl | h'
      · exact (h1 hx).elim
      · simpa [s1Elem_eq] using h'
  · exfalso; apply hne; rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    rcases mem_insert.mp (by rw [← s2Elem_eq]; exact hsub hx) with rfl | h'
    · exact h1 hx
    · exact h2 (mem_singleton.mp h' ▸ hx)
theorem idFinset_varB_mem_S12 (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (hId :
    IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin Φ.numVars) (j : Fin 24) :
    orientedIdFinset D (varBVert Φ i j) ∈ S_i_1 Φ i ∪ S_i_2 Φ i := by
  refine mem_S12_of_subset_s2Elem j (idFinset_ne_empty hId _) ?_
  have hsub := idFinset_subset_nonCode hD (varBVert_notMem_twoRegularCode Φ i j)
  rwa [nonCodeNeighborFinset_varBVert, ← s2Elem_eq] at hsub
theorem idFinset_varBPrime_mem_S12 (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (hId :
    IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin Φ.numVars) (m : Fin 12) :
    orientedIdFinset D (varBPrimeVert Φ i m) ∈ S_i_1 Φ i ∪ S_i_2 Φ i := by
  refine mem_S12_of_subset_s2Elem (bPrimeFst m) (idFinset_ne_empty hId _) ?_
  have hsub := idFinset_subset_nonCode hD (varBPrimeVert_notMem_twoRegularCode Φ i m)
  rwa [nonCodeNeighborFinset_varBPrimeVert, bPrimeSnd_def, ← s2Elem_eq] at hsub
theorem mem_idFinset_varCycleVert_iff (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (i : Fin
    Φ.numVars) (j : Fin 24) (c : Fin (twoRegularNumVerts Φ)) : c ∈ orientedIdFinset D (varCycleVert
    Φ i j) ↔ c = varCycleVert Φ i j ∨ (c = varCycleVert Φ i (cycleNext j) ∧ D.Adj (varCycleVert Φ i
    j) (varCycleVert Φ i (cycleNext j))) ∨ (c = varCycleVert Φ i (cyclePrev j) ∧ D.Adj (varCycleVert
    Φ i j) (varCycleVert Φ i (cyclePrev j))) := by
  simp only [orientedIdFinset, mem_filter, decide_eq_true_eq]; constructor
  · rintro ⟨hc, hadj | rfl⟩
    · rcases mem_twoRegularCode_iff_exists.mp hc with ⟨i', j', rfl⟩
      have hadjG := hD.adj_of_adj hadj
      rw [twoRegularIdCodeOf_graph, twoRegularGraph_adj_varCycleVert] at hadjG
      rcases hadjG with ⟨rfl, rfl | rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, hadj⟩)
      · exact Or.inr (Or.inr ⟨rfl, hadj⟩)
    · exact Or.inl rfl
  · rintro (rfl | ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩)
    · exact ⟨varCycleVert_mem_twoRegularCode Φ i j, Or.inr rfl⟩
    · exact ⟨varCycleVert_mem_twoRegularCode Φ i _, Or.inl hadj⟩
    · exact ⟨varCycleVert_mem_twoRegularCode Φ i _, Or.inl hadj⟩
theorem idFinset_cycle_of_source (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) {i : Fin
    Φ.numVars} {j : Fin 24} (hsrc : IsCycleSource D i j) : orientedIdFinset D (varCycleVert Φ i j) =
    s3Elem Φ i j := by
  ext c; rw [mem_idFinset_varCycleVert_iff hD, s3Elem_eq]
  simp only [hsrc.1, hsrc.2, and_true, mem_insert, mem_singleton]; tauto
theorem idFinset_cycle_of_sink (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) {i : Fin
    Φ.numVars} {j : Fin 24} (hsnk : IsCycleSink D i j) : orientedIdFinset D (varCycleVert Φ i j) =
    s1Elem Φ i j := by
  have hn1 := hD.isOriented.not_adj_symm hsnk.1; have hn2 := hD.isOriented.not_adj_symm hsnk.2
  ext c; rw [mem_idFinset_varCycleVert_iff hD, s1Elem_eq]; simp [hn1, hn2]
theorem idFinset_cycle_mem_S12_of_not_src (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) {i :
    Fin Φ.numVars} {j : Fin 24} (hnsrc : ¬IsCycleSource D i j) : orientedIdFinset D (varCycleVert Φ
    i j) ∈ S_i_1 Φ i ∪ S_i_2 Φ i := by
  rw [mem_union, mem_S_i_1_iff, mem_S_i_2_iff]
  by_cases h1 : D.Adj (varCycleVert Φ i j) (varCycleVert Φ i (cycleNext j))
  · have hn2 : ¬D.Adj (varCycleVert Φ i j) (varCycleVert Φ i (cyclePrev j)) :=
      fun h2 ↦ hnsrc ⟨h1, h2⟩
    right; refine ⟨j, ?_⟩; ext c; rw [mem_idFinset_varCycleVert_iff hD, s2Elem_eq]; simp [h1, hn2]
  · by_cases h2 : D.Adj (varCycleVert Φ i j) (varCycleVert Φ i (cyclePrev j))
    · right; refine ⟨cyclePrev j, ?_⟩
      ext c; rw [mem_idFinset_varCycleVert_iff hD, s2Elem_eq, cycleNext_cyclePrev]
      simp [h1, h2, or_comm]
    · left; refine ⟨j, ?_⟩; ext c; rw [mem_idFinset_varCycleVert_iff hD, s1Elem_eq]; simp [h1, h2]
/-- The 36 non-codewords ($24$ $b$-vertices and $12$ $b'$-vertices) of variable gadget `i`. -/
def varNonCodeFinset (Φ : ThreeSATInstance) (i : Fin Φ.numVars) : Finset (Fin (twoRegularNumVerts
    Φ)) :=
  ((Finset.univ : Finset (Fin 24)).image (varBVert Φ i)) ∪
    ((Finset.univ : Finset (Fin 12)).image (varBPrimeVert Φ i))
@[simp, grind =] theorem card_varNonCodeFinset (Φ : ThreeSATInstance) (i : Fin Φ.numVars) :
    (varNonCodeFinset Φ i).card = 36 := by
  rw [varNonCodeFinset, card_union_of_disjoint]
  · rw [card_image_of_injective _ (fun _ _ h ↦ (varBVert_inj.mp h).2),
      card_image_of_injective _ (fun _ _ h ↦ (varBPrimeVert_inj.mp h).2)]; simp
  · rw [disjoint_left]; intro u hu1 hu2; rcases mem_image.mp hu1 with ⟨j, _, rfl⟩
    rcases mem_image.mp hu2 with ⟨m, _, heq⟩
    have hval := congrArg Fin.val heq; rw [varBVert_val, varBPrimeVert_val] at hval; omega
theorem notMem_code_of_varNonCode {i : Fin Φ.numVars} {u : Fin (twoRegularNumVerts Φ)} (hu : u ∈
    varNonCodeFinset Φ i) : u ∉ twoRegularCode Φ := by
  rcases mem_union.mp hu with h1 | h2
  · rcases mem_image.mp h1 with ⟨j, _, rfl⟩; exact varBVert_notMem_twoRegularCode Φ i j
  · rcases mem_image.mp h2 with ⟨m, _, rfl⟩; exact varBPrimeVert_notMem_twoRegularCode Φ i m
theorem idFinset_mem_S12_of_varNonCode (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (hId :
    IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) {i : Fin Φ.numVars} {u : Fin
      (twoRegularNumVerts Φ)} (hu : u ∈
    varNonCodeFinset Φ i) : orientedIdFinset D u ∈ S_i_1 Φ i ∪ S_i_2 Φ i := by
  rcases mem_union.mp hu with h1 | h2
  · rcases mem_image.mp h1 with ⟨j, _, rfl⟩; exact idFinset_varB_mem_S12 hD hId i j
  · rcases mem_image.mp h2 with ⟨m, _, rfl⟩; exact idFinset_varBPrime_mem_S12 hD hId i m
/-- Finset of cycle indices `j : Fin 24` that are sources in variable cycle `i`. -/
noncomputable def cycleSourceFinset (D : Digraph (Fin (twoRegularNumVerts Φ))) (i : Fin Φ.numVars) :
    Finset (Fin 24) :=
  let _ := Classical.decPred (IsCycleSource D i)
  (Finset.univ : Finset (Fin 24)).filter (IsCycleSource D i)
/-- Finset of cycle indices `j : Fin 24` that are not sources in variable cycle `i`. -/
noncomputable def cycleNonSourceFinset (D : Digraph (Fin (twoRegularNumVerts Φ))) (i : Fin
    Φ.numVars) : Finset (Fin 24) :=
  let _ := Classical.decPred (IsCycleSource D i)
  (Finset.univ : Finset (Fin 24)).filter fun j ↦ ¬IsCycleSource D i j
/-- Finset of cycle indices `j : Fin 24` that are sinks in variable cycle `i`. -/
noncomputable def cycleSinkFinset (D : Digraph (Fin (twoRegularNumVerts Φ))) (i : Fin Φ.numVars) :
    Finset (Fin 24) :=
  let _ := Classical.decPred (IsCycleSink D i)
  (Finset.univ : Finset (Fin 24)).filter (IsCycleSink D i)
@[simp, grind =] theorem mem_cycleSourceFinset_iff {i : Fin Φ.numVars} {j : Fin 24} :
    j ∈ cycleSourceFinset D i ↔ IsCycleSource D i j := by classical simp [cycleSourceFinset]
@[simp, grind =] theorem mem_cycleNonSourceFinset_iff {i : Fin Φ.numVars} {j : Fin 24} :
    j ∈ cycleNonSourceFinset D i ↔ ¬IsCycleSource D i j := by classical simp [cycleNonSourceFinset]
@[simp, grind =] theorem mem_cycleSinkFinset_iff {i : Fin Φ.numVars} {j : Fin 24} :
    j ∈ cycleSinkFinset D i ↔ IsCycleSink D i j := by classical simp [cycleSinkFinset]
private lemma card_source_add_nonSource (D : Digraph (Fin (twoRegularNumVerts Φ))) (i : Fin
    Φ.numVars) : (cycleSourceFinset D i).card + (cycleNonSourceFinset D i).card = 24 := by
  let _ := Classical.decPred (IsCycleSource D i)
  exact Finset.card_filter_add_card_filter_not (IsCycleSource D i)
private lemma image_nonSources_subset_S12 (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (hId
    : IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin Φ.numVars) :
    ((((cycleNonSourceFinset D i).image (varCycleVert Φ i)) ∪ varNonCodeFinset Φ i).image
    (orientedIdFinset D)) ⊆ S_i_1 Φ i ∪ S_i_2 Φ i := by
  rw [image_subset_iff]; intro u hu; rcases mem_union.mp hu with hcyc | hnc
  · rcases mem_image.mp hcyc with ⟨j, hj, rfl⟩
    exact idFinset_cycle_mem_S12_of_not_src hD (mem_cycleNonSourceFinset_iff.mp hj)
  · exact idFinset_mem_S12_of_varNonCode hD hId hnc
private lemma card_nonSources_union_varNonCode (D : Digraph (Fin (twoRegularNumVerts Φ))) (i : Fin
    Φ.numVars) : (((cycleNonSourceFinset D i).image (varCycleVert Φ i)) ∪ varNonCodeFinset Φ
      i).card =
    (cycleNonSourceFinset D i).card + 36 := by
  rw [card_union_of_disjoint, card_image_of_injective _ (fun _ _ h ↦ (varCycleVert_inj.mp h).2),
    card_varNonCodeFinset]
  rw [disjoint_left]; intro u hu1 hu2; rcases mem_image.mp hu1 with ⟨j, _, rfl⟩
  exact notMem_code_of_varNonCode hu2 (varCycleVert_mem_twoRegularCode Φ i j)
private lemma card_nonSource_le_twelve (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (hId :
    IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin Φ.numVars) : (cycleNonSourceFinset D
    i).card ≤ 12 := by
  have hsub := card_le_card (image_nonSources_subset_S12 hD hId i)
  rw [card_image_of_injective _ (idFinset_injective hId),
    card_nonSources_union_varNonCode, card_S_i_1_union_S_i_2] at hsub; omega
private lemma cycleNext_mem_nonSource (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) {i : Fin
    Φ.numVars} {j : Fin 24} (hj : j ∈ cycleSourceFinset D i) : cycleNext j ∈ cycleNonSourceFinset D
    i := by
  rw [mem_cycleNonSourceFinset_iff]; rw [mem_cycleSourceFinset_iff] at hj
  intro hnext; have h2 := hnext.2; rw [cyclePrev_cycleNext] at h2
  exact hD.isOriented.not_adj_symm hj.1 h2
private lemma cyclePrev_mem_nonSource (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) {i : Fin
    Φ.numVars} {j : Fin 24} (hj : j ∈ cycleSourceFinset D i) : cyclePrev j ∈ cycleNonSourceFinset D
    i := by
  rw [mem_cycleNonSourceFinset_iff]; rw [mem_cycleSourceFinset_iff] at hj
  intro hprev; have h1 := hprev.1; rw [cycleNext_cyclePrev] at h1
  exact hD.isOriented.not_adj_symm hj.2 h1
private lemma image_cycleNext_sources_sub (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (i :
    Fin Φ.numVars) : (cycleSourceFinset D i).image cycleNext ⊆ cycleNonSourceFinset D i :=
  image_subset_iff.mpr fun _ hj ↦ cycleNext_mem_nonSource hD hj
private lemma image_cyclePrev_sources_sub (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (i :
    Fin Φ.numVars) : (cycleSourceFinset D i).image cyclePrev ⊆ cycleNonSourceFinset D i :=
  image_subset_iff.mpr fun _ hj ↦ cyclePrev_mem_nonSource hD hj
private lemma card_sources_eq_twelve (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (hId :
    IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin Φ.numVars) : (cycleSourceFinset D
    i).card = 12 ∧ (cycleNonSourceFinset D i).card = 12 := by
  have hsum := card_source_add_nonSource D i; have hle1 := card_nonSource_le_twelve hD hId i
  have hle2 := card_le_card (image_cycleNext_sources_sub hD i)
  rw [card_image_of_injective _ cycleNext_injective] at hle2; omega
/-- In any identifying orientation `D` of `twoRegularIdCodeOf Φ`, every cycle vertex
$a_{i,j} \in A_i$ is either a cycle source or a cycle sink in $\overrightarrow{G_\phi}[A_i]$. -/
theorem claim_one_a_source_or_sink (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (hId :
    IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin Φ.numVars) (j : Fin 24) :
    IsCycleSource D i j ∨ IsCycleSink D i j := by
  by_cases hsrc : IsCycleSource D i j
  · exact Or.inl hsrc
  · right; have hj : j ∈ cycleNonSourceFinset D i := mem_cycleNonSourceFinset_iff.mpr hsrc
    have hcards := card_sources_eq_twelve hD hId i
    have himg1 : (cycleSourceFinset D i).image cycleNext = cycleNonSourceFinset D i :=
      eq_of_subset_of_card_le (image_cycleNext_sources_sub hD i)
        (by rw [card_image_of_injective _ cycleNext_injective, hcards.1, hcards.2])
    have himg2 : (cycleSourceFinset D i).image cyclePrev = cycleNonSourceFinset D i :=
      eq_of_subset_of_card_le (image_cyclePrev_sources_sub hD i)
        (by rw [card_image_of_injective _ cyclePrev_injective, hcards.1, hcards.2])
    rcases mem_image.mp (himg1.symm ▸ hj) with ⟨j₁, hj₁, hnext⟩
    rcases mem_image.mp (himg2.symm ▸ hj) with ⟨j₂, hj₂, hprev⟩
    have hj₁_eq : j₁ = cyclePrev j := by rw [← hnext, cyclePrev_cycleNext]
    have hj₂_eq : j₂ = cycleNext j := by rw [← hprev, cycleNext_cyclePrev]
    subst hj₁_eq hj₂_eq
    have hsrc1 := mem_cycleSourceFinset_iff.mp hj₁; have hsrc2 := mem_cycleSourceFinset_iff.mp hj₂
    refine ⟨?_, ?_⟩
    · have h := hsrc2.2; rwa [cyclePrev_cycleNext] at h
    · have h := hsrc1.1; rwa [cycleNext_cyclePrev] at h
theorem isCycleSink_iff_not_isCycleSource (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph)
    (hId : IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin Φ.numVars) (j : Fin 24) :
    IsCycleSink D i j ↔ ¬IsCycleSource D i j :=
  ⟨fun hsnk hsrc ↦ hD.isOriented.not_adj_symm hsnk.1 hsrc.1, fun hnsrc ↦
    (claim_one_a_source_or_sink hD hId i j).resolve_left hnsrc⟩
/-- In any identifying orientation `D` of `twoRegularIdCodeOf Φ`, every oriented variable cycle
$\overrightarrow{G_\phi}[A_i]$ has exactly $12$ sources and $12$ sinks. -/
theorem claim_one_b_twelve_sources_and_sinks (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph)
    (hId : IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin Φ.numVars) :
    (cycleSourceFinset D i).card = 12 ∧ (cycleSinkFinset D i).card = 12 := by
  have heq : cycleSinkFinset D i = cycleNonSourceFinset D i := by
    ext j; rw [mem_cycleSinkFinset_iff, mem_cycleNonSourceFinset_iff,
      isCycleSink_iff_not_isCycleSource hD hId i j]
  rw [heq]; exact card_sources_eq_twelve hD hId i
private lemma isCycleSource_cycleNext_iff (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph) (hId
    : IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin Φ.numVars) (j : Fin 24) :
    IsCycleSource D i (cycleNext j) ↔ ¬IsCycleSource D i j := by
  constructor
  · intro hnext hsrc; exact mem_cycleNonSourceFinset_iff.mp
      (cycleNext_mem_nonSource hD (mem_cycleSourceFinset_iff.mpr hsrc)) hnext
  · intro hnsrc; have hsnk := (isCycleSink_iff_not_isCycleSource hD hId i j).mpr hnsrc
    by_contra hnext_nsrc
    have hnext_snk := (isCycleSink_iff_not_isCycleSource hD hId i (cycleNext j)).mpr hnext_nsrc
    have hprev := hnext_snk.2; rw [cyclePrev_cycleNext] at hprev
    exact hD.isOriented.not_adj_symm hsnk.1 hprev
private lemma alternating_fin24 {P : Fin 24 → Prop} (hstep : ∀ j : Fin 24, P (cycleNext j) ↔ ¬P j) :
    ((∀ j : Fin 24, j.1 % 2 = 1 → P j) ∧ (∀ j : Fin 24, j.1 % 2 = 0 → ¬P j)) ∨ ((∀ j : Fin 24, j.1 %
    2 = 1 → ¬P j) ∧ (∀ j : Fin 24, j.1 % 2 = 0 → P j)) := by
  have hind : ∀ (n : ℕ) (hn : n < 24), P ⟨n, hn⟩ ↔ (if n % 2 = 0 then P 0 else ¬P 0) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn; have hn' : n < 24 := by omega
      have hnext : cycleNext ⟨n, hn'⟩ = ⟨n + 1, hn⟩ :=
        (by ext; simp only [cycleNext_val]; omega)
      rw [← hnext, hstep, ih hn']; by_cases hmod : n % 2 = 0
      · have hmod1 : (n + 1) % 2 ≠ 0 := by omega
        simp [hmod, hmod1]
      · have hmod1 : (n + 1) % 2 = 0 := by omega
        simp [hmod, hmod1]
  by_cases h0 : P 0
  · right; refine ⟨fun ⟨n, hn⟩ hodd ↦ ?_, fun ⟨n, hn⟩ heven ↦ ?_⟩
    · dsimp at hodd; rw [hind n hn, ite_eq_right (by omega)]; exact not_not.mpr h0
    · dsimp at heven; rw [hind n hn, ite_eq_left heven]; exact h0
  · left; refine ⟨fun ⟨n, hn⟩ hodd ↦ ?_, fun ⟨n, hn⟩ heven ↦ ?_⟩
    · dsimp at hodd; rw [hind n hn, ite_eq_right (by omega)]; exact h0
    · dsimp at heven; rw [hind n hn, ite_eq_left heven]; exact h0
/-- In any identifying orientation `D` of `twoRegularIdCodeOf Φ`, every oriented variable cycle
$\overrightarrow{G_\phi}[A_i]$ alternates between sources and sinks by index parity. -/
theorem claim_one_c_alternating_orientation (hD : D.IsOrientationOf (twoRegularIdCodeOf Φ).graph)
    (hId : IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin Φ.numVars) : ((∀ j : Fin 24,
    j.1 % 2 = 1 → IsCycleSource D i j) ∧ (∀ j : Fin 24, j.1 % 2 = 0 → IsCycleSink D i j)) ∨ ((∀ j :
    Fin 24, j.1 % 2 = 1 → IsCycleSink D i j) ∧ (∀ j : Fin 24, j.1 % 2 = 0 → IsCycleSource D i j)) :=
    by
  have halt := alternating_fin24 (isCycleSource_cycleNext_iff hD hId i)
  simp_rw [← isCycleSink_iff_not_isCycleSource hD hId i] at halt; exact halt
/-- Variable-gadget exhaustion of $S_{i,1} \cup S_{i,2}$: in any identifying
orientation `D` of `twoRegularIdCodeOf Φ`, every candidate set `F ∈ S_i_1 Φ i ∪ S_i_2 Φ i` is the
oriented identifier of some vertex `u` of variable gadget `i` (`u.1 < 60 * Φ.numVars`). -/
theorem exists_varGadget_orientedIdFinset_of_mem_S_i_1_union_S_i_2 (hD : D.IsOrientationOf
    (twoRegularIdCodeOf Φ).graph) (hId : IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) {i : Fin
    Φ.numVars} {F : Finset (Fin (twoRegularNumVerts Φ))} (hF : F ∈ S_i_1 Φ i ∪ S_i_2 Φ i) : ∃ u :
    Fin (twoRegularNumVerts Φ), u.1 < 60 * Φ.numVars ∧ orientedIdFinset D u = F := by
  have hcards := card_sources_eq_twelve hD hId i
  have himg : ((((cycleNonSourceFinset D i).image (varCycleVert Φ i)) ∪ varNonCodeFinset Φ i).image
    (orientedIdFinset D)) = S_i_1 Φ i ∪ S_i_2 Φ i := by
    refine eq_of_subset_of_card_le (image_nonSources_subset_S12 hD hId i) ?_
    rw [card_image_of_injective _ (idFinset_injective hId),
      card_nonSources_union_varNonCode, hcards.2, card_S_i_1_union_S_i_2]
  rcases mem_image.mp (himg.symm ▸ hF) with ⟨u, hu, rfl⟩; refine ⟨u, ?_, rfl⟩
  rcases mem_union.mp hu with hcyc | hnc
  · rcases mem_image.mp hcyc with ⟨j, _, rfl⟩; rw [varCycleVert_val]; omega
  · rcases mem_union.mp hnc with hb | hbp
    · rcases mem_image.mp hb with ⟨j, _, rfl⟩; rw [varBVert_val]; omega
    · rcases mem_image.mp hbp with ⟨m, _, rfl⟩; rw [varBPrimeVert_val]; omega
theorem exists_varGadget_orientedIdentifier_of_mem_S_i_1_union_S_i_2 (hD : D.IsOrientationOf
    (twoRegularIdCodeOf Φ).graph) (hId : IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) {i : Fin
    Φ.numVars} {F : Finset (Fin (twoRegularNumVerts Φ))} (hF : F ∈ S_i_1 Φ i ∪ S_i_2 Φ i) : ∃ u :
    Fin (twoRegularNumVerts Φ), u.1 < 60 * Φ.numVars ∧ orientedIdentifier D (twoRegularIdCodeOf
    Φ).codeSet u = (F : Set (Fin (twoRegularNumVerts Φ))) := by
  obtain ⟨u, hu, rfl⟩ := exists_varGadget_orientedIdFinset_of_mem_S_i_1_union_S_i_2 hD hId hF
  exact ⟨u, hu, (coe_orientedIdFinset D u).symm⟩
private lemma notMem_S12_of_card_three {i : Fin Φ.numVars} {F : Finset (Fin (twoRegularNumVerts Φ))}
    (hcard : F.card = 3) : F ∉ S_i_1 Φ i ∪ S_i_2 Φ i := by
  rw [mem_union, mem_S_i_1_iff, mem_S_i_2_iff]; rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> simp at hcard
/-- **Block 3-element identifier characterization** (lines 474 & 514--516): For any variable `i` and
block `b : Fin 8`, the 3-element block `varBlockFinset Φ i b` equals `orientedIdFinset D u` for some
vertex `u` outside the clause gadgets (`u.1 < 60 * Φ.numVars`) if and only if its center
`blockCenterIdx b` is a cycle source (`IsCycleSource D i (blockCenterIdx b)`). -/
theorem varBlockFinset_eq_orientedIdFinset_outside_clauses_iff_isCycleSource (hD : D.IsOrientationOf
    (twoRegularIdCodeOf Φ).graph) (hId : IsDigraphIdCode D (twoRegularIdCodeOf Φ).codeSet) (i : Fin
    Φ.numVars) (b : Fin 8) : (∃ u : Fin (twoRegularNumVerts Φ), u.1 < 60 * Φ.numVars ∧
    orientedIdFinset D u = varBlockFinset Φ i b) ↔ IsCycleSource D i (blockCenterIdx b) := by
  constructor
  · rintro ⟨u, hu, heq⟩; rcases eq_var_or_clause_vert Φ u with
      ⟨i', j', rfl⟩ | ⟨i', j', rfl⟩ | ⟨i', m', rfl⟩ | ⟨q, w, rfl⟩
    · have hsrc' : IsCycleSource D i' j' := by
        by_contra hnsrc; exact notMem_S12_of_card_three (card_varBlockFinset Φ i b)
          (heq ▸ idFinset_cycle_mem_S12_of_not_src hD hnsrc)
      rw [idFinset_cycle_of_source hD hsrc', ← s3Elem_blockCenterIdx] at heq
      rcases s3Elem_inj heq with ⟨rfl, rfl⟩; exact hsrc'
    · exact (notMem_S12_of_card_three (card_varBlockFinset Φ i b)
        (heq ▸ idFinset_varB_mem_S12 hD hId i' j')).elim
    · exact (notMem_S12_of_card_three (card_varBlockFinset Φ i b)
        (heq ▸ idFinset_varBPrime_mem_S12 hD hId i' m')).elim
    · exfalso; rw [clauseZVert_val] at hu; omega
  · intro hsrc; refine ⟨varCycleVert Φ i (blockCenterIdx b), by rw [varCycleVert_val]; omega, ?_⟩
    rw [idFinset_cycle_of_source hD hsrc, s3Elem_blockCenterIdx]

/-! ### Section 5: Equivalence Between $(3,4)$-SAT Satisfiability and Oriented Identifying Code -/
/-- The 5 identifier subsets in $S_{i,1} \cup S_{i,2}$ contained in block $B_{i,b}$. -/
def blockLocalUsed (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (b : Fin 8) : Finset (Finset (Fin
    (twoRegularNumVerts Φ))) :=
  (rawLocalUsed b).map (finsetMapEmb (varCycleVertEmb Φ i))
@[simp, grind =] theorem card_blockLocalUsed (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (b : Fin 8)
    : (blockLocalUsed Φ i b).card = 5 := by rw [blockLocalUsed, Finset.card_map, card_rawLocalUsed]
theorem blockLocalUsed_subset_powerset (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (b : Fin 8) :
    blockLocalUsed Φ i b ⊆ (varBlockFinset Φ i b).powerset.erase ∅ := by
  intro F hF; rcases Finset.mem_map.mp hF with ⟨F₀, hF₀, rfl⟩
  have hsub₀ := rawLocalUsed_subset_powerset b hF₀; rw [mem_erase, mem_powerset] at hsub₀ ⊢
  refine ⟨by simpa using hsub₀.1, ?_⟩
  rw [varBlockFinset_def, finsetMapEmb_apply, Finset.map_subset_map]; exact hsub₀.2
theorem blockLocalUsed_subset_S_i_1_union_S_i_2 (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (b : Fin
    8) : blockLocalUsed Φ i b ⊆ S_i_1 Φ i ∪ S_i_2 Φ i := by
  rw [blockLocalUsed, S_i_1, S_i_2, ← Finset.map_union, Finset.map_subset_map]
  exact rawLocalUsed_subset_rawS1_union_rawS2 b
theorem card_le_two_of_mem_blockLocalUsed {i : Fin Φ.numVars} {b : Fin 8} {F : Finset (Fin
    (twoRegularNumVerts Φ))} (hF : F ∈ blockLocalUsed Φ i b) : F.card ≤ 2 := by
  rcases Finset.mem_map.mp hF with ⟨F₀, hF₀, rfl⟩; simpa using card_le_two_of_mem_rawLocalUsed hF₀
theorem disjoint_blockLocalUsed {i₁ i₂ : Fin Φ.numVars} {b₁ b₂ : Fin 8} (h : (i₁, b₁) ≠ (i₂, b₂)) :
    Disjoint (blockLocalUsed Φ i₁ b₁) (blockLocalUsed Φ i₂ b₂) := by
  rw [disjoint_left]; intro F hF₁ hF₂; have h1 := blockLocalUsed_subset_powerset Φ i₁ b₁ hF₁
  have h2 := blockLocalUsed_subset_powerset Φ i₂ b₂ hF₂; rw [mem_erase, mem_powerset] at h1 h2
  obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr h1.1
  exact disjoint_left.mp (disjoint_varBlockFinset h) (h1.2 hu) (h2.2 hu)
/-- Union of the 15 block-local identifier subsets used across the three blocks of clause `q`. -/
def clauseLocalUsed (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) : Finset (Finset (Fin
    (twoRegularNumVerts Φ))) :=
  (Finset.univ : Finset (Fin 3)).biUnion fun t ↦
    blockLocalUsed Φ (clauseLitVar Φ q t) (clauseLitBlock Φ q t)
/-- The three 3-element variable block finsets adjacent to clause gadget `q`. -/
def clauseAllBlocks (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) : Finset (Finset (Fin
    (twoRegularNumVerts Φ))) :=
  (Finset.univ : Finset (Fin 3)).image fun t ↦
    varBlockFinset Φ (clauseLitVar Φ q t) (clauseLitBlock Φ q t)
theorem card_clauseLocalUsed (hΦ : IsThreeFourSAT Φ) (q : Fin Φ.clauses.length) : (clauseLocalUsed Φ
    q).card = 15 := by
  have hdis := hΦ.1 (Φ.clauses[q.1]'q.2) (List.getElem_mem q.2)
  rw [clauseLocalUsed, Finset.card_biUnion]
  · simp [card_blockLocalUsed]
  · intro t₁ _ t₂ _ hne; refine disjoint_blockLocalUsed fun hp ↦ hne ?_
    exact clauseLitVar_injective hdis (Prod.ext_iff.mp hp).1
theorem card_clauseAllBlocks (hΦ : IsThreeFourSAT Φ) (q : Fin Φ.clauses.length) : (clauseAllBlocks Φ
    q).card = 3 := by
  have hdis := hΦ.1 (Φ.clauses[q.1]'q.2) (List.getElem_mem q.2)
  rw [clauseAllBlocks, card_image_of_injective]
  · simp
  · intro t₁ t₂ h; exact clauseLitVar_injective hdis (varBlockFinset_inj h).1
theorem disjoint_clauseUsed_blocks (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) : Disjoint
    (clauseLocalUsed Φ q) (clauseAllBlocks Φ q) := by
  rw [disjoint_left]; intro F hF₁ hF₂; rcases mem_biUnion.mp hF₁ with ⟨t₁, _, ht₁⟩
  rcases mem_image.mp hF₂ with ⟨t₂, _, rfl⟩
  have hle := card_le_two_of_mem_blockLocalUsed ht₁; rw [card_varBlockFinset] at hle; omega
theorem clauseUsed_union_blocks_subset (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) :
    clauseLocalUsed Φ q ∪ clauseAllBlocks Φ q ⊆ (clauseNeighborFinset Φ q).powerset.erase ∅ := by
  rw [union_subset_iff]; refine ⟨?_, ?_⟩
  · rw [clauseLocalUsed, biUnion_subset_iff_forall_subset]; intro t _ F hF
    have h1 := blockLocalUsed_subset_powerset Φ (clauseLitVar Φ q t) (clauseLitBlock Φ q t) hF
    rw [mem_erase, mem_powerset] at h1 ⊢
    exact ⟨h1.1, Finset.Subset.trans h1.2 (varBlockFinset_subset_clauseNeighborFinset Φ q t)⟩
  · rw [clauseAllBlocks, image_subset_iff]; intro t _; rw [mem_erase, mem_powerset]
    exact ⟨nonempty_iff_ne_empty.mp (varBlockFinset_nonempty Φ _ _),
      varBlockFinset_subset_clauseNeighborFinset Φ q t⟩
/-- Backward direction of the $2$-regular reduction: under `IsThreeFourSAT Φ`, if
`twoRegularIdCodeOf Φ` admits an oriented identifying code, then `Φ` is satisfiable. -/
theorem isSatisfiable_of_isOrientedIdCode_twoRegularIdCodeOf (hΦ : IsThreeFourSAT Φ) (hOr :
    (twoRegularIdCodeOf Φ).IsOrientedIdCode) : Φ.IsSatisfiable := by
  classical
  rcases hOr with ⟨D, hD, hId⟩
  let τ : Fin Φ.numVars → Bool := fun i ↦ decide (IsCycleSink D i ⟨1, by omega⟩)
  have hsrc_of_ne (q : Fin Φ.clauses.length) (t : Fin 3) (hne : τ (clauseLitVar Φ q t) ≠
    clauseLitPol Φ q t) : IsCycleSource D (clauseLitVar Φ q t) (blockCenterIdx (clauseLitBlock Φ q
    t)) := by
    have hbm : (clauseLitBlock Φ q t).1 % 2 = if clauseLitPol Φ q t then 0 else 1 :=
      clauseBlockIdx_mod_two Φ q.1 (clauseLitVar Φ q t) (clauseLitPol Φ q t)
    have hcm := blockCenterIdx_mod_two (clauseLitBlock Φ q t)
    rcases claim_one_c_alternating_orientation hD hId (clauseLitVar Φ q t) with
      ⟨hodd_src, _⟩ | ⟨hodd_snk, heven_src⟩
    · have h1src := hodd_src ⟨1, by omega⟩ rfl
      have h1nsnk : ¬IsCycleSink D (clauseLitVar Φ q t) ⟨1, by omega⟩ :=
        fun hsnk ↦ (isCycleSink_iff_not_isCycleSource hD hId _ _).mp hsnk h1src
      have hτv : τ (clauseLitVar Φ q t) = false := decide_eq_false h1nsnk
      rw [hτv] at hne; cases hpol : clauseLitPol Φ q t
      · exact (hne hpol.symm).elim
      · rw [hpol] at hbm; exact hodd_src _ (hcm.1.mpr hbm)
    · have h1snk := hodd_snk ⟨1, by omega⟩ rfl
      have hτv : τ (clauseLitVar Φ q t) = true := decide_eq_true h1snk
      rw [hτv] at hne; cases hpol : clauseLitPol Φ q t
      · rw [hpol] at hbm; exact heven_src _ (hcm.2.mpr hbm)
      · exact (hne hpol.symm).elim
  refine ⟨τ, fun c hc ↦ ?_⟩
  obtain ⟨q_idx, hq, rfl⟩ := List.getElem_of_mem hc; let q : Fin Φ.clauses.length := ⟨q_idx, hq⟩
  rw [satisfies_clause_iff_exists_fin3 Φ q τ]; by_contra hnsat; push Not at hnsat
  have hall_src (t : Fin 3) := hsrc_of_ne q t (hnsat t)
  have hused_var : ∀ F ∈ clauseLocalUsed Φ q ∪ clauseAllBlocks Φ q, ∃ u : Fin (twoRegularNumVerts
    Φ), u.1 < 60 * Φ.numVars ∧ orientedIdFinset D u = F := by
    intro F hF; rcases mem_union.mp hF with hloc | hblk
    · rcases mem_biUnion.mp hloc with ⟨t, _, ht⟩
      exact exists_varGadget_orientedIdFinset_of_mem_S_i_1_union_S_i_2 hD hId
        (blockLocalUsed_subset_S_i_1_union_S_i_2 Φ _ _ ht)
    · rcases mem_image.mp hblk with ⟨t, _, rfl⟩
      exact (varBlockFinset_eq_orientedIdFinset_outside_clauses_iff_isCycleSource hD hId _ _).mpr
        (hall_src t)
  let Zimg := (Finset.univ : Finset (Fin 494)).image
    (fun w ↦ orientedIdFinset D (clauseZVert Φ q w))
  have hZ_sub : Zimg ⊆ ((clauseNeighborFinset Φ q).powerset.erase ∅) \ (clauseLocalUsed Φ q ∪
    clauseAllBlocks Φ q) := by
    intro F hF; rcases mem_image.mp hF with ⟨w, _, rfl⟩; rw [mem_sdiff, mem_erase, mem_powerset]
    refine ⟨⟨idFinset_ne_empty hId _, ?_⟩, fun hmem ↦ ?_⟩
    · have hsub := idFinset_subset_nonCode hD (clauseZVert_notMem_twoRegularCode Φ q w)
      rwa [nonCodeNeighborFinset_clauseZVert] at hsub
    · obtain ⟨u, hu, heq⟩ := hused_var _ hmem; have hzu := idFinset_injective hId heq
      rw [hzu] at hu; rw [clauseZVert_val] at hu; omega
  have hZ_card : Zimg.card = 494 := by
    rw [card_image_of_injective]; · simp
    · intro w₁ w₂ h; exact (clauseZVert_inj.mp (idFinset_injective hId h)).2
  have hle := card_le_card hZ_sub; have hsub_all := clauseUsed_union_blocks_subset Φ q
  rw [hZ_card, Finset.card_sdiff_of_subset hsub_all, card_powerset_clauseNeighbor hΦ q,
    card_union_of_disjoint (disjoint_clauseUsed_blocks Φ q),
    card_clauseLocalUsed hΦ q, card_clauseAllBlocks hΦ q] at hle; omega
/-- Source-orientation bit for cycle vertex $a_{i,j}$ under truth assignment `τ`. -/
def isTauSource (τ : Fin Φ.numVars → Bool) (i : Fin Φ.numVars)
    (j : Fin 24) : Bool := decide (j.1 % 2 = 1) != τ i
theorem isTauSource_cycleNext (τ : Fin Φ.numVars → Bool) (i : Fin Φ.numVars) (j : Fin 24) :
    isTauSource τ i (cycleNext j) = !isTauSource τ i j := by
  have hmod := cycleNext_mod_two j; dsimp [isTauSource]; by_cases hj : j.1 % 2 = 1
  · have hnext : ¬((cycleNext j).1 % 2 = 1) := by omega
    simp only [hj, hnext, decide_true, decide_false]; cases τ i <;> rfl
  · have hnext : (cycleNext j).1 % 2 = 1 := by omega
    simp only [hj, hnext, decide_true, decide_false]; cases τ i <;> rfl
theorem isTauSource_cyclePrev (τ : Fin Φ.numVars → Bool) (i : Fin Φ.numVars) (j : Fin 24) :
    isTauSource τ i (cyclePrev j) = !isTauSource τ i j := by
  have h := isTauSource_cycleNext τ i (cyclePrev j); rw [cycleNext_cyclePrev] at h
  exact (Bool.not_inj_iff.mp (by rw [← h, Bool.not_not])).symm
theorem isTauSource_clauseLitBlock (τ : Fin Φ.numVars → Bool) (q : Fin Φ.clauses.length) (t : Fin 3)
    : isTauSource τ (clauseLitVar Φ q t) (blockCenterIdx (clauseLitBlock Φ q t)) = (τ (clauseLitVar
    Φ q t) != clauseLitPol Φ q t) := by
  have hbm := clauseBlockIdx_mod_two Φ q.1 (clauseLitVar Φ q t) (clauseLitPol Φ q t)
  have hcm := (blockCenterIdx_mod_two (clauseLitBlock Φ q t)).1; dsimp [isTauSource]
  have hdec : decide ((blockCenterIdx (clauseLitBlock Φ q t)).1 % 2 = 1) = clauseLitPol Φ q t := by
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, hcm, clauseLitBlock_def, hbm]
    cases clauseLitPol Φ q t <;> simp
  rw [hdec]; cases τ (clauseLitVar Φ q t) <;> cases clauseLitPol Φ q t <;> rfl
/-- Base orientation of $G_\phi$ orienting each variable cycle $A_i$ according to `τ`. -/
def tauBaseDigraph (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) : Digraph (Fin
    (twoRegularNumVerts Φ)) where
  Adj u v := (twoRegularGraph Φ).Adj u v ∧
      if hu : u ∈ twoRegularCode Φ ∧ v ∈ twoRegularCode Φ then
        isTauSource τ ⟨u.1 / 60, by have := (mem_twoRegularCode_iff.mp hu.1).1; omega⟩
          ⟨u.1 % 60, (mem_twoRegularCode_iff.mp hu.1).2⟩ = true
      else u.1 < v.1
theorem tauBaseDigraph_adj_varCycleVert (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (i : Fin
    Φ.numVars) (j₁ j₂ : Fin 24) : (tauBaseDigraph Φ τ).Adj (varCycleVert Φ i j₁) (varCycleVert Φ i
    j₂) ↔ (j₂ = cycleNext j₁ ∨ j₂ = cyclePrev j₁) ∧ isTauSource τ i j₁ = true := by
  have h1 := varCycleVert_mem_twoRegularCode Φ i j₁
  have h2 := varCycleVert_mem_twoRegularCode Φ i j₂
  have hi : (⟨(varCycleVert Φ i j₁).1 / 60, by rw [varCycleVert_val]; omega⟩ :
    Fin Φ.numVars) = i := (by ext; dsimp only; rw [varCycleVert_val]; omega)
  have hj : (⟨(varCycleVert Φ i j₁).1 % 60, by rw [varCycleVert_val]; omega⟩ : Fin 24) = j₁ := by
    ext; dsimp only; rw [varCycleVert_val]; omega
  dsimp [tauBaseDigraph]; simp [h1, h2, hi, hj]
theorem isOrientationOf_tauBaseDigraph (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    (tauBaseDigraph Φ τ).IsOrientationOf (twoRegularIdCodeOf Φ).graph := by
  change (tauBaseDigraph Φ τ).IsOrientationOf (twoRegularGraph Φ)
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
  · ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
    intro huv hvu; by_cases hcode : u ∈ twoRegularCode Φ ∧ v ∈ twoRegularCode Φ
    · rcases mem_twoRegularCode_iff_exists.mp hcode.1 with ⟨i₁, j₁, rfl⟩
      rcases mem_twoRegularCode_iff_exists.mp hcode.2 with ⟨i₂, j₂, rfl⟩
      rcases (twoRegularGraph_adj_varCycleVert Φ i₁ i₂ j₁ j₂).mp huv.1 with
        ⟨rfl, rfl | rfl⟩
      · have hs1 := ((tauBaseDigraph_adj_varCycleVert Φ τ i₁ j₁ _).mp huv).2
        have hs2 := ((tauBaseDigraph_adj_varCycleVert Φ τ i₁ _ j₁).mp hvu).2
        rw [isTauSource_cycleNext, hs1] at hs2; exact Bool.noConfusion hs2
      · have hs1 := ((tauBaseDigraph_adj_varCycleVert Φ τ i₁ j₁ _).mp huv).2
        have hs2 := ((tauBaseDigraph_adj_varCycleVert Φ τ i₁ _ j₁).mp hvu).2
        rw [isTauSource_cyclePrev, hs1] at hs2; exact Bool.noConfusion hs2
    · have hcode' : ¬(v ∈ twoRegularCode Φ ∧ u ∈ twoRegularCode Φ) := fun h ↦ hcode ⟨h.2, h.1⟩
      have h1 : u.1 < v.1 := by simpa [tauBaseDigraph, hcode] using huv.2
      have h2 : v.1 < u.1 := by simpa [tauBaseDigraph, hcode'] using hvu.2
      omega
  · ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ h.elim And.left fun h' ↦ h'.1.symm, fun hadj ↦ ?_⟩
    by_cases hcode : u ∈ twoRegularCode Φ ∧ v ∈ twoRegularCode Φ
    · rcases mem_twoRegularCode_iff_exists.mp hcode.1 with ⟨i₁, j₁, rfl⟩
      rcases mem_twoRegularCode_iff_exists.mp hcode.2 with ⟨i₂, j₂, rfl⟩
      rcases (twoRegularGraph_adj_varCycleVert Φ i₁ i₂ j₁ j₂).mp hadj with ⟨rfl, rfl | rfl⟩
      · rw [tauBaseDigraph_adj_varCycleVert, tauBaseDigraph_adj_varCycleVert, isTauSource_cycleNext]
        cases isTauSource τ i₁ j₁
        · exact Or.inr ⟨Or.inr (cyclePrev_cycleNext j₁).symm, rfl⟩
        · exact Or.inl ⟨Or.inl rfl, rfl⟩
      · rw [tauBaseDigraph_adj_varCycleVert, tauBaseDigraph_adj_varCycleVert, isTauSource_cyclePrev]
        cases isTauSource τ i₁ j₁
        · exact Or.inr ⟨Or.inl (cycleNext_cyclePrev j₁).symm, rfl⟩
        · exact Or.inl ⟨Or.inr rfl, rfl⟩
    · have hcode' : ¬(v ∈ twoRegularCode Φ ∧ u ∈ twoRegularCode Φ) := fun h ↦ hcode ⟨h.2, h.1⟩
      have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne ((twoRegularGraph Φ).ne_of_adj hadj)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hadj, by simp [hcode, hlt]⟩
      · exact Or.inr ⟨hadj.symm, by simp [hcode', hgt]⟩
theorem idFinset_tauBase_varCycleVert (Φ : ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) (i : Fin Φ.numVars) (j : Fin 24) :
    orientedIdFinset (tauBaseDigraph Φ τ) (varCycleVert Φ i j) =
    if isTauSource τ i j then s3Elem Φ i j else s1Elem Φ i j := by
  have hD := isOrientationOf_tauBaseDigraph Φ τ; by_cases hs : isTauSource τ i j = true
  · rw [ite_eq_left hs]; refine idFinset_cycle_of_source hD
      ⟨(tauBaseDigraph_adj_varCycleVert Φ τ i j _).mpr ⟨Or.inl rfl, hs⟩,
       (tauBaseDigraph_adj_varCycleVert Φ τ i j _).mpr ⟨Or.inr rfl, hs⟩⟩
  · have hsf : isTauSource τ i j = false := Bool.eq_false_iff.mpr hs
    rw [ite_eq_right hs]; refine idFinset_cycle_of_sink hD ⟨?_, ?_⟩
    · rw [tauBaseDigraph_adj_varCycleVert, isTauSource_cycleNext, hsf]
      exact ⟨Or.inr (cyclePrev_cycleNext j).symm, rfl⟩
    · rw [tauBaseDigraph_adj_varCycleVert, isTauSource_cyclePrev, hsf]
      exact ⟨Or.inl (cycleNext_cyclePrev j).symm, rfl⟩
/-- Choice of cycle endpoint index for $b'_{i,m}$ whose singleton set is available under `τ`. -/
def bPrimeSourceIdx (τ : Fin Φ.numVars → Bool) (i : Fin Φ.numVars)
    (m : Fin 12) : Fin 24 := if τ i then bPrimeSnd m else bPrimeFst m
theorem isTauSource_bPrimeSourceIdx (τ : Fin Φ.numVars → Bool) (i : Fin Φ.numVars) (m : Fin 12) :
    isTauSource τ i (bPrimeSourceIdx τ i m) = true := by
  dsimp [bPrimeSourceIdx, isTauSource]; cases h : τ i
  · simp [bPrimeFst_mod_two m]
  · simp [bPrimeSnd_mod_two m]
theorem bPrimeSourceIdx_injective (τ : Fin Φ.numVars → Bool) (i : Fin Φ.numVars) :
    Function.Injective (bPrimeSourceIdx τ i) := by
  intro m₁ m₂ h; dsimp [bPrimeSourceIdx] at h; cases hτ : τ i <;> rw [hτ] at h
  · exact bPrimeFst_injective h
  · exact bPrimeSnd_injective h
theorem s1Elem_bPrimeSourceIdx_subset (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (i : Fin
    Φ.numVars) (m : Fin 12) : s1Elem Φ i (bPrimeSourceIdx τ i m) ⊆ nonCodeNeighborFinset Φ
    (varBPrimeVert Φ i m) := by
  rw [nonCodeNeighborFinset_varBPrimeVert, s1Elem_eq, singleton_subset_iff]
  dsimp [bPrimeSourceIdx]; cases τ i <;> simp
/-- All identifier subsets realized on variable gadgets under truth assignment `τ`. -/
def varGadgetUsedFinsets (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    Finset (Finset (Fin (twoRegularNumVerts Φ))) :=
  (Finset.univ : Finset (Fin Φ.numVars)).biUnion fun i ↦ S_i_1 Φ i ∪ S_i_2 Φ i ∪
      (((Finset.univ : Finset (Fin 24)).filter fun j ↦ isTauSource τ i j).image (s3Elem Φ i))
/-- Non-empty subsets of `clauseNeighborFinset Φ q` avoiding `varGadgetUsedFinsets Φ τ`. -/
def availClauseFinsets (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (q : Fin Φ.clauses.length)
    : Finset (Finset (Fin (twoRegularNumVerts Φ))) :=
  ((clauseNeighborFinset Φ q).powerset.erase ∅) \ varGadgetUsedFinsets Φ τ
private lemma exists_lit_of_subset_clause {q : Fin Φ.clauses.length} (hdis : clauseHasDistinctVars
    (Φ.clauses[q.1]'q.2)) {i : Fin Φ.numVars} {F₀ : Finset (Fin 24)} (hne : F₀.Nonempty) (hsub :
    finsetMapEmb (varCycleVertEmb Φ i) F₀ ⊆ clauseNeighborFinset Φ q) : ∃ t : Fin 3, clauseLitVar Φ
    q t = i ∧ F₀ ⊆ rawBlock (clauseLitBlock Φ q t) := by
  obtain ⟨j₀, hj₀⟩ := hne; have hmem₀ : varCycleVert Φ i j₀ ∈ clauseNeighborFinset Φ q :=
    hsub (Finset.mem_map.mpr ⟨j₀, hj₀, rfl⟩)
  rcases mem_biUnion.mp hmem₀ with ⟨t, _, ht₀⟩
  rcases mem_varBlockFinset_iff.mp ht₀ with ⟨k₀, _, hk₀⟩
  have hvi : clauseLitVar Φ q t = i := (varCycleVert_inj.mp hk₀).1; refine ⟨t, hvi, fun j hj ↦ ?_⟩
  have hmem : varCycleVert Φ i j ∈ clauseNeighborFinset Φ q :=
    hsub (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
  rcases mem_biUnion.mp hmem with ⟨t', _, ht'⟩
  rcases mem_varBlockFinset_iff.mp ht' with ⟨k, hk, heq⟩
  rcases varCycleVert_inj.mp heq with ⟨hvi', rfl⟩
  have htt' : t' = t := clauseLitVar_injective hdis (hvi'.trans hvi.symm); subst htt'; exact hk
private lemma powerset_inter_varUsed_subset (hΦ : IsThreeFourSAT Φ) (τ : Fin Φ.numVars → Bool) (q :
    Fin Φ.clauses.length) : ((clauseNeighborFinset Φ q).powerset.erase ∅) ∩ varGadgetUsedFinsets Φ τ
    ⊆ clauseLocalUsed Φ q ∪ (((Finset.univ : Finset (Fin 3)).filter fun t ↦ τ (clauseLitVar Φ q t)
    != clauseLitPol Φ q t).image fun t ↦ varBlockFinset Φ (clauseLitVar Φ q t) (clauseLitBlock Φ q
    t)) := by
  have hdis := hΦ.1 (Φ.clauses[q.1]'q.2) (List.getElem_mem q.2)
  intro F hF; rcases Finset.mem_inter.mp hF with ⟨hpow, hused⟩; rw [mem_erase, mem_powerset] at hpow
  rcases mem_biUnion.mp hused with ⟨i, _, hi⟩
  rw [mem_union, mem_union] at hi; rcases hi with (h1 | h2) | h3
  · rcases mem_S_i_1_iff.mp h1 with ⟨j, rfl⟩
    obtain ⟨t, rfl, hsub₀⟩ := exists_lit_of_subset_clause hdis (Finset.singleton_nonempty j) hpow.2
    refine mem_union_left _ (mem_biUnion.mpr ⟨t, mem_univ t, ?_⟩)
    exact Finset.mem_map.mpr ⟨{j}, mem_rawLocalUsed_singleton (clauseLitBlock Φ q t) j hsub₀, rfl⟩
  · rcases mem_S_i_2_iff.mp h2 with ⟨j, rfl⟩
    obtain ⟨t, rfl, hsub₀⟩ := exists_lit_of_subset_clause hdis (Finset.insert_nonempty _ _) hpow.2
    refine mem_union_left _ (mem_biUnion.mpr ⟨t, mem_univ t, ?_⟩)
    exact Finset.mem_map.mpr
      ⟨{j, cycleNext j}, mem_rawLocalUsed_pair (clauseLitBlock Φ q t) j hsub₀, rfl⟩
  · rcases mem_image.mp h3 with ⟨j, hj, rfl⟩
    have hsrc : isTauSource τ i j = true := (mem_filter.mp hj).2
    obtain ⟨t, rfl, hsub₀⟩ := exists_lit_of_subset_clause hdis (Finset.insert_nonempty _ _) hpow.2
    have hj_eq := eq_blockCenterIdx_of_triple hsub₀; subst hj_eq
    rw [isTauSource_clauseLitBlock] at hsrc
    refine mem_union_right _ (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ t, hsrc⟩,
       (s3Elem_blockCenterIdx Φ (clauseLitVar Φ q t) (clauseLitBlock Φ q t)).symm⟩)
theorem card_availClauseFinsets_ge (hΦ : IsThreeFourSAT Φ) {τ : Fin Φ.numVars → Bool} (hτ : ∀ c ∈
    Φ.clauses, c.Satisfies τ) (q : Fin Φ.clauses.length) : 494 ≤ (availClauseFinsets Φ τ q).card :=
    by
  obtain ⟨t₀, ht₀⟩ := (satisfies_clause_iff_exists_fin3 Φ q τ).mp
    (hτ (Φ.clauses[q.1]'q.2) (List.getElem_mem q.2))
  have hflt_sub : ((Finset.univ : Finset (Fin 3)).filter fun t ↦ τ (clauseLitVar Φ q t) !=
    clauseLitPol Φ q t) ⊆ (Finset.univ : Finset (Fin 3)).erase t₀ := by
    intro t ht; have hne : τ (clauseLitVar Φ q t) != clauseLitPol Φ q t := (mem_filter.mp ht).2
    refine mem_erase.mpr ⟨fun heq ↦ ?_, mem_univ t⟩; subst heq; simp [ht₀] at hne
  have hflt_card : (((Finset.univ : Finset (Fin 3)).filter fun t ↦ τ (clauseLitVar Φ q t) !=
    clauseLitPol Φ q t).image fun t ↦ varBlockFinset Φ (clauseLitVar Φ q t) (clauseLitBlock Φ q
    t)).card ≤ 2 := by
    refine le_trans Finset.card_image_le (le_trans (card_le_card hflt_sub) ?_); simp
  have hinter_card : (((clauseNeighborFinset Φ q).powerset.erase ∅) ∩ varGadgetUsedFinsets Φ τ).card
    ≤ 17 := by
    refine le_trans (card_le_card (powerset_inter_varUsed_subset hΦ τ q)) ?_
    refine le_trans (Finset.card_union_le _ _) ?_; rw [card_clauseLocalUsed hΦ q]; omega
  have hadd := card_sdiff_add_card_inter
    ((clauseNeighborFinset Φ q).powerset.erase ∅) (varGadgetUsedFinsets Φ τ)
  rw [← availClauseFinsets, card_powerset_clauseNeighbor hΦ q] at hadd; omega
lemma card_availClause_fintype_ge (hΦ : IsThreeFourSAT Φ) {τ : Fin Φ.numVars → Bool} (hτ : ∀ c ∈
    Φ.clauses, c.Satisfies τ) (q : Fin Φ.clauses.length) : 494 ≤ Fintype.card (availClauseFinsets Φ
    τ q) := by rw [Fintype.card_coe]; exact card_availClauseFinsets_ge hΦ hτ q
/-- Distinct choice of `494` available identifier finsets for clause gadget `q` under `τ`. -/
noncomputable def pickAvailClauseFinset (hΦ : IsThreeFourSAT Φ) {τ : Fin Φ.numVars → Bool} (hτ : ∀ c
    ∈ Φ.clauses, c.Satisfies τ) (q : Fin Φ.clauses.length) (w : Fin 494) : Finset (Fin
      (twoRegularNumVerts Φ)) :=
  ((Fintype.equivFin (availClauseFinsets Φ τ q)).symm
    (Fin.castLE (card_availClause_fintype_ge hΦ hτ q) w)).1
theorem pickAvailClauseFinset_mem (hΦ : IsThreeFourSAT Φ)
    {τ : Fin Φ.numVars → Bool} (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ)
    (q : Fin Φ.clauses.length) (w : Fin 494) :
    pickAvailClauseFinset hΦ hτ q w ∈ availClauseFinsets Φ τ q := Subtype.prop _
theorem pickAvailClauseFinset_injective (hΦ : IsThreeFourSAT Φ)
    {τ : Fin Φ.numVars → Bool} (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ)
    (q : Fin Φ.clauses.length) : Function.Injective (pickAvailClauseFinset hΦ hτ q) := fun _ _ h ↦
  Fin.castLE_injective _
    ((Fintype.equivFin (availClauseFinsets Φ τ q)).symm.injective (Subtype.ext h))
/-- Non-codeword identifier assignment for all $b_{i,j}$, $b'_{i,m}$, and $z_{q,w}$ under `τ`. -/
noncomputable def tauNonCodeAssign (hΦ : IsThreeFourSAT Φ) {τ : Fin Φ.numVars → Bool} (hτ : ∀ c ∈
    Φ.clauses, c.Satisfies τ) (u : Fin (twoRegularNumVerts Φ)) : Finset (Fin (twoRegularNumVerts Φ))
    :=
  if hvar : u.1 < 60 * Φ.numVars then
    let i : Fin Φ.numVars := ⟨u.1 / 60, by omega⟩; let k := u.1 % 60
    if k < 24 then ∅
    else if hk48 : k < 48 then s2Elem Φ i ⟨k - 24, by omega⟩
    else s1Elem Φ i (bPrimeSourceIdx τ i ⟨k - 48, by omega⟩)
  else
    let d := u.1 - 60 * Φ.numVars; pickAvailClauseFinset hΦ hτ
      ⟨d / 494, by
        have hlt := Nat.lt_of_lt_of_eq u.2 (twoRegularNumVerts_def Φ); omega⟩ ⟨d % 494, by omega⟩
@[simp] theorem tauNonCodeAssign_varBVert (hΦ : IsThreeFourSAT Φ) {τ : Fin Φ.numVars → Bool} (hτ : ∀
    c ∈ Φ.clauses, c.Satisfies τ) (i : Fin Φ.numVars) (j : Fin 24) : tauNonCodeAssign hΦ hτ
    (varBVert Φ i j) = s2Elem Φ i j := by
  have h1 : (varBVert Φ i j).1 < 60 * Φ.numVars := (by rw [varBVert_val]; omega)
  have h2 : ¬((varBVert Φ i j).1 % 60 < 24) := (by rw [varBVert_val]; omega)
  have h3 : (varBVert Φ i j).1 % 60 < 48 := (by rw [varBVert_val]; omega)
  have hi : (⟨(varBVert Φ i j).1 / 60, by omega⟩ : Fin Φ.numVars) = i := by
    ext; dsimp only; rw [varBVert_val]; omega
  have hj : (⟨(varBVert Φ i j).1 % 60 - 24, by omega⟩ : Fin 24) = j := by
    ext; dsimp only; rw [varBVert_val]; omega
  simp [tauNonCodeAssign, h1, h2, h3, hi, hj]
@[simp] theorem tauNonCodeAssign_varBPrimeVert (hΦ : IsThreeFourSAT Φ) {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) (i : Fin Φ.numVars) (m : Fin 12) : tauNonCodeAssign hΦ hτ
    (varBPrimeVert Φ i m) = s1Elem Φ i (bPrimeSourceIdx τ i m) := by
  have h1 : (varBPrimeVert Φ i m).1 < 60 * Φ.numVars := (by rw [varBPrimeVert_val]; omega)
  have h2 : ¬((varBPrimeVert Φ i m).1 % 60 < 24) := (by rw [varBPrimeVert_val]; omega)
  have h3 : ¬((varBPrimeVert Φ i m).1 % 60 < 48) := (by rw [varBPrimeVert_val]; omega)
  have hi : (⟨(varBPrimeVert Φ i m).1 / 60, by omega⟩ : Fin Φ.numVars) = i := by
    ext; dsimp only; rw [varBPrimeVert_val]; omega
  have hm : (⟨(varBPrimeVert Φ i m).1 % 60 - 48, by omega⟩ : Fin 12) = m := by
    ext; dsimp only; rw [varBPrimeVert_val]; omega
  simp [tauNonCodeAssign, h1, h2, h3, hi, hm]
@[simp] theorem tauNonCodeAssign_clauseZVert (hΦ : IsThreeFourSAT Φ) {τ : Fin Φ.numVars → Bool} (hτ
    : ∀ c ∈ Φ.clauses, c.Satisfies τ) (q : Fin Φ.clauses.length) (w : Fin 494) : tauNonCodeAssign hΦ
    hτ (clauseZVert Φ q w) = pickAvailClauseFinset hΦ hτ q w := by
  have h1 : ¬((clauseZVert Φ q w).1 < 60 * Φ.numVars) := (by rw [clauseZVert_val]; omega)
  have hq : (⟨((clauseZVert Φ q w).1 - 60 * Φ.numVars) / 494, by
    have hlt := Nat.lt_of_lt_of_eq (clauseZVert Φ q w).2 (twoRegularNumVerts_def Φ); omega⟩ :
      Fin Φ.clauses.length) = q := (by ext; dsimp only; rw [clauseZVert_val]; omega)
  have hw : (⟨((clauseZVert Φ q w).1 - 60 * Φ.numVars) % 494, by omega⟩ : Fin
    494) = w := by ext; dsimp only; rw [clauseZVert_val]; omega
  simp [tauNonCodeAssign, h1, hq, hw]
/-- Forward direction of the $2$-regular reduction: under `IsThreeFourSAT Φ`, if `Φ` is
satisfiable, then `twoRegularIdCodeOf Φ` admits an oriented identifying code. -/
theorem isOrientedIdCode_twoRegularIdCodeOf_of_isSatisfiable (hΦ : IsThreeFourSAT Φ) (hSat :
    Φ.IsSatisfiable) : (twoRegularIdCodeOf Φ).IsOrientedIdCode := by
  rcases hSat with ⟨τ, hτ⟩
  change IsOrientedIdCode (twoRegularGraph Φ) (twoRegularCode Φ : Set (Fin (twoRegularNumVerts Φ)))
  rw [isOrientedIdCode_iff_exists_code_orientation_and_assign]; let D₀ := tauBaseDigraph Φ τ
  let S : Fin (twoRegularNumVerts Φ) → Set (Fin (twoRegularNumVerts Φ)) := fun u ↦ (tauNonCodeAssign
    hΦ hτ u : Set (Fin (twoRegularNumVerts Φ)))
  have hC_id (i : Fin Φ.numVars) (j : Fin 24) : orientedIdFinset D₀ (varCycleVert Φ i j) ∈
    varGadgetUsedFinsets Φ τ := by
    rw [idFinset_tauBase_varCycleVert]; by_cases hs : isTauSource τ i j = true
    · rw [ite_eq_left hs]; exact mem_biUnion.mpr ⟨i, mem_univ i, mem_union_right _
        (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hs⟩, rfl⟩)⟩
    · rw [ite_eq_right hs]; exact mem_biUnion.mpr ⟨i, mem_univ i,
        mem_union_left _ (mem_union_left _ (mem_S_i_1_iff.mpr ⟨j, rfl⟩))⟩
  have hC_inj : Set.InjOn (orientedIdentifier D₀ (twoRegularCode Φ : Set _)) (twoRegularCode Φ : Set
    _) := by
    intro u₁ hu₁ u₂ hu₂ heq; have hfin : orientedIdFinset D₀ u₁ = orientedIdFinset D₀ u₂ :=
      Finset.coe_inj.mp (by rw [coe_orientedIdFinset, coe_orientedIdFinset]; exact heq)
    rcases mem_twoRegularCode_iff_exists.mp hu₁ with ⟨i₁, j₁, rfl⟩
    rcases mem_twoRegularCode_iff_exists.mp hu₂ with ⟨i₂, j₂, rfl⟩
    rw [idFinset_tauBase_varCycleVert, idFinset_tauBase_varCycleVert] at hfin
    by_cases hs₁ : isTauSource τ i₁ j₁ = true <;> by_cases hs₂ : isTauSource τ i₂ j₂ = true
    · rw [ite_eq_left hs₁, ite_eq_left hs₂] at hfin; rcases s3Elem_inj hfin with ⟨rfl, rfl⟩; rfl
    · rw [ite_eq_left hs₁, ite_eq_right hs₂] at hfin
      have hc := congrArg Finset.card hfin; simp at hc
    · rw [ite_eq_right hs₁, ite_eq_left hs₂] at hfin
      have hc := congrArg Finset.card hfin; simp at hc
    · rw [ite_eq_right hs₁, ite_eq_right hs₂] at hfin; rcases s1Elem_inj hfin with ⟨rfl, rfl⟩; rfl
  have hZ_avail (q : Fin Φ.clauses.length) (w : Fin 494) : tauNonCodeAssign hΦ hτ (clauseZVert Φ q
    w) ∈ availClauseFinsets Φ τ q := by
    rw [tauNonCodeAssign_clauseZVert]; exact pickAvailClauseFinset_mem hΦ hτ q w
  have hvar_used {u : Fin (twoRegularNumVerts Φ)} (hu : u ∉ twoRegularCode Φ) (hvar : u.1 < 60 *
    Φ.numVars) : tauNonCodeAssign hΦ hτ u ∈ varGadgetUsedFinsets Φ τ := by
    rcases eq_varB_or_BPrime_of_lt hu hvar with ⟨i, j, rfl⟩ | ⟨i, m, rfl⟩
    · rw [tauNonCodeAssign_varBVert]; exact mem_biUnion.mpr ⟨i, mem_univ i,
        mem_union_left _ (mem_union_right _ (mem_S_i_2_iff.mpr ⟨j, rfl⟩))⟩
    · rw [tauNonCodeAssign_varBPrimeVert]; exact mem_biUnion.mpr ⟨i, mem_univ i,
        mem_union_left _ (mem_union_left _ (mem_S_i_1_iff.mpr ⟨_, rfl⟩))⟩
  refine ⟨D₀, S, isOrientationOf_tauBaseDigraph Φ τ,
    (isDigraphIdCode_induce_univ_iff_injOn D₀ _).mpr hC_inj,
    fun v hv ↦ ?_, fun u₁ hu₁ u₂ hu₂ heq ↦ ?_, fun v hv c hc heq ↦ ?_⟩
  · dsimp only [S]
    rw [Finset.coe_nonempty, codeNeighborSet_twoRegularGraph_of_notMem hv, Finset.coe_subset]
    by_cases hvar : v.1 < 60 * Φ.numVars
    · rcases eq_varB_or_BPrime_of_lt hv hvar with ⟨i, j, rfl⟩ | ⟨i, m, rfl⟩
      · rw [tauNonCodeAssign_varBVert, nonCodeNeighborFinset_varBVert]
        exact ⟨by rw [← Finset.card_pos, card_s2Elem]; omega, by rw [s2Elem_eq]⟩
      · rw [tauNonCodeAssign_varBPrimeVert]
        exact ⟨by rw [← Finset.card_pos, card_s1Elem]; omega, s1Elem_bPrimeSourceIdx_subset Φ τ i m⟩
    · rcases eq_clauseZVert_of_not_lt hvar with ⟨q, w, rfl⟩; have hav := hZ_avail q w
      rw [availClauseFinsets, mem_sdiff, mem_erase, mem_powerset] at hav
      rw [nonCodeNeighborFinset_clauseZVert]; exact ⟨nonempty_iff_ne_empty.mpr hav.1.1, hav.1.2⟩
  · have hfin : tauNonCodeAssign hΦ hτ u₁ = tauNonCodeAssign hΦ hτ u₂ := Finset.coe_inj.mp heq
    by_cases hvar₁ : u₁.1 < 60 * Φ.numVars <;> by_cases hvar₂ : u₂.1 < 60 * Φ.numVars
    · rcases eq_varB_or_BPrime_of_lt hu₁ hvar₁ with
        ⟨i₁, j₁, rfl⟩ | ⟨i₁, m₁, rfl⟩ <;>
        rcases eq_varB_or_BPrime_of_lt hu₂ hvar₂ with
          ⟨i₂, j₂, rfl⟩ | ⟨i₂, m₂, rfl⟩
      · rw [tauNonCodeAssign_varBVert, tauNonCodeAssign_varBVert] at hfin
        rcases s2Elem_inj hfin with ⟨rfl, rfl⟩; rfl
      · rw [tauNonCodeAssign_varBVert, tauNonCodeAssign_varBPrimeVert] at hfin
        have hc := congrArg Finset.card hfin; simp at hc
      · rw [tauNonCodeAssign_varBPrimeVert, tauNonCodeAssign_varBVert] at hfin
        have hc := congrArg Finset.card hfin; simp at hc
      · rw [tauNonCodeAssign_varBPrimeVert, tauNonCodeAssign_varBPrimeVert] at hfin
        rcases s1Elem_inj hfin with ⟨rfl, hm⟩; rw [bPrimeSourceIdx_injective τ i₁ hm]
    · rcases eq_clauseZVert_of_not_lt hvar₂ with ⟨q₂, w₂, rfl⟩; exfalso; have hav := hZ_avail q₂ w₂
      rw [← hfin, availClauseFinsets, mem_sdiff] at hav; exact hav.2 (hvar_used hu₁ hvar₁)
    · rcases eq_clauseZVert_of_not_lt hvar₁ with ⟨q₁, w₁, rfl⟩; exfalso; have hav := hZ_avail q₁ w₁
      rw [hfin, availClauseFinsets, mem_sdiff] at hav; exact hav.2 (hvar_used hu₂ hvar₂)
    · rcases eq_clauseZVert_of_not_lt hvar₁ with ⟨q₁, w₁, rfl⟩
      rcases eq_clauseZVert_of_not_lt hvar₂ with ⟨q₂, w₂, rfl⟩
      have hav₁ := hZ_avail q₁ w₁; have hav₂ := hZ_avail q₂ w₂
      rw [availClauseFinsets, mem_sdiff, mem_erase, mem_powerset] at hav₁ hav₂
      have hq : q₁ = q₂ := by
        by_contra hne; obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hav₁.1.1
        exact disjoint_left.mp (disjoint_clauseNeighborFinset hΦ hne)
          (hav₁.1.2 hx) (hav₂.1.2 (hfin ▸ hx))
      subst hq; rw [tauNonCodeAssign_clauseZVert, tauNonCodeAssign_clauseZVert] at hfin
      rw [pickAvailClauseFinset_injective hΦ hτ q₁ hfin]
  · have hfin : tauNonCodeAssign hΦ hτ v = orientedIdFinset D₀ c :=
      Finset.coe_inj.mp (by rw [coe_orientedIdFinset]; exact heq)
    rcases mem_twoRegularCode_iff_exists.mp hc with ⟨i₂, j₂, rfl⟩
    by_cases hvar : v.1 < 60 * Φ.numVars
    · rcases eq_varB_or_BPrime_of_lt hv hvar with ⟨i₁, j₁, rfl⟩ | ⟨i₁, m₁, rfl⟩
      · rw [tauNonCodeAssign_varBVert, idFinset_tauBase_varCycleVert] at hfin
        have hc_card := congrArg Finset.card hfin
        by_cases hs : isTauSource τ i₂ j₂ = true
        · rw [ite_eq_left hs] at hc_card; simp at hc_card
        · rw [ite_eq_right hs] at hc_card; simp at hc_card
      · rw [tauNonCodeAssign_varBPrimeVert, idFinset_tauBase_varCycleVert] at hfin
        by_cases hs : isTauSource τ i₂ j₂ = true
        · rw [ite_eq_left hs] at hfin; have hc_card := congrArg Finset.card hfin; simp at hc_card
        · rw [ite_eq_right hs] at hfin; rcases s1Elem_inj hfin with ⟨rfl, hj⟩
          rw [← hj, isTauSource_bPrimeSourceIdx] at hs; exact hs rfl
    · rcases eq_clauseZVert_of_not_lt hvar with ⟨q, w, rfl⟩; have hav := hZ_avail q w
      rw [hfin, availClauseFinsets, mem_sdiff] at hav; exact hav.2 (hC_id i₂ j₂)
/-- Satisfiability equivalence for the $2$-regular reduction: under `IsThreeFourSAT Φ`, the
designated code subset $C_\phi$ is an oriented identifying code of $G_\phi$
(`(twoRegularIdCodeOf Φ).IsOrientedIdCode`) if and only if `Φ` is satisfiable
(`Φ.IsSatisfiable`). -/
theorem isOrientedIdCode_twoRegularIdCodeOf_iff (hΦ : IsThreeFourSAT Φ) : (twoRegularIdCodeOf
    Φ).IsOrientedIdCode ↔ Φ.IsSatisfiable :=
  ⟨isSatisfiable_of_isOrientedIdCode_twoRegularIdCodeOf hΦ,
    isOrientedIdCode_twoRegularIdCodeOf_of_isSatisfiable hΦ⟩
/-- Under `IsThreeFourSAT Φ` and `0 < Φ.numVars`, `twoRegularIdCodeOf Φ` belongs to
`regularIdCodeLanguage 2` if and only if `Φ` is satisfiable. -/
theorem twoRegularIdCodeOf_mem_regularIdCodeLanguage_iff (hΦ : IsThreeFourSAT Φ)
    (hVars : 0 < Φ.numVars) :
    twoRegularIdCodeOf Φ ∈ regularIdCodeLanguage 2 ↔ Φ.IsSatisfiable := by
  rw [mem_regularIdCodeLanguage_iff, isOrientedIdCode_twoRegularIdCodeOf_iff hΦ]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨isCode_twoRegularIdCodeOf hVars, isCodeRegularOfDegree_twoRegularIdCodeOf Φ, h⟩⟩
end Papers.arxiv_2608_26593
