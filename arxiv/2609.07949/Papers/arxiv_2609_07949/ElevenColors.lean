module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs
import Papers.arxiv_2609_07949.StarContractionPaths
import Papers.arxiv_2609_07949.LeafBinPacking

/-!
# Greedy 11-Coloring and Contraction Step Bound for Leaf-to-Leaf Tree Paths

This module formalizes the greedy 11-color reinsertion step, the inductive prescribed-bin
11-coloring theorem (`thm_bins`), the unconditional 11-coloring theorem (`thm_eleven`) under
edge-load bound `4 * u_e + 2`, and the internal-node termination bound for repeated attached-star
contractions (`IsStarContractionStep`, `exists_starContraction_chain`), all proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_07949.exists_elevenColor_extension_respectsLeafBins`: greedy 11-color
  extension coloring remaining leaf-to-leaf paths one by one while preserving pairwise distinct
  colors within every bin of size at most `6`.
- `Papers.arxiv_2609_07949.thm_bins`: prescribed-bin 11-coloring theorem for labeled
  leaf-to-leaf paths on capacitated trees.
- `Papers.arxiv_2609_07949.thm_eleven`: unconditional 11-coloring theorem for labeled
  leaf-to-leaf paths under edge-load bound `4 * u_e + 2`.
- `Papers.arxiv_2609_07949.IsStarContractionStep`,
  `Papers.arxiv_2609_07949.isTree_and_card_internalNodes_lt_of_isStarContractionStep`,
  `Papers.arxiv_2609_07949.exists_starContraction_chain`: attached-star contraction steps and
  termination in at most `T.internalNodes.card - 1` contractions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:rounding` (`thm:eleven`, lines 181--183), `sec:trees` (`thm:bins`, lines 189--270), and
`sec:algorithm` (contraction termination bound, lines 273--279).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### 1. Greedy 11-Color Completion -/

section GreedyElevenColors

variable {V ι : Type*}

private theorem exists_elevenColor_insert_path {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] {P Q : Finset ι} {s t : ι → V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, B.card ≤ 6)
    {p₀ : ι} (hp₀P : p₀ ∈ P) (hp₀Q : p₀ ∉ Q) (hs₀ : s p₀ ∈ T.leaves) (ht₀ : t p₀ ∈ T.leaves)
    {col₀ : ι → Fin 11}
    (hcol₀ : ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts,
      Set.InjOn col₀ ((B ∩ Q : Finset ι) : Set ι)) :
    ∃ col₁ : ι → Fin 11,
      (∀ q ∈ Q, col₁ q = col₀ q) ∧
      ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts,
        Set.InjOn col₁ ((B ∩ insert p₀ Q : Finset ι) : Set ι) := by
  have hp₀_s : p₀ ∈ pathsEndingAt P s t (s p₀) := mem_pathsEndingAt_iff.mpr ⟨hp₀P, Or.inl rfl⟩
  have hp₀_t : p₀ ∈ pathsEndingAt P s t (t p₀) := mem_pathsEndingAt_iff.mpr ⟨hp₀P, Or.inr rfl⟩
  set B₁ := (bins (s p₀)).part p₀
  set B₂ := (bins (t p₀)).part p₀
  have hB₁_mem : B₁ ∈ (bins (s p₀)).parts := ((bins (s p₀)).part_mem).mpr hp₀_s
  have hB₂_mem : B₂ ∈ (bins (t p₀)).parts := ((bins (t p₀)).part_mem).mpr hp₀_t
  have hp₀_B₁ : p₀ ∈ B₁ := ((bins (s p₀)).mem_part_self).mpr hp₀_s
  have hp₀_B₂ : p₀ ∈ B₂ := ((bins (t p₀)).mem_part_self).mpr hp₀_t
  have hB₁Q_le : (B₁ ∩ Q).card ≤ 5 := by
    have hsub : B₁ ∩ Q ⊆ B₁.erase p₀ := fun q hq ↦ by
      obtain ⟨hqB, hqQ⟩ := Finset.mem_inter.mp hq
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hp₀Q (heq ▸ hqQ), hqB⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_erase_add_one hp₀_B₁
    have hc3 := hbins_six (s p₀) hs₀ B₁ hB₁_mem
    omega
  have hB₂Q_le : (B₂ ∩ Q).card ≤ 5 := by
    have hsub : B₂ ∩ Q ⊆ B₂.erase p₀ := fun q hq ↦ by
      obtain ⟨hqB, hqQ⟩ := Finset.mem_inter.mp hq
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hp₀Q (heq ▸ hqQ), hqB⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_erase_add_one hp₀_B₂
    have hc3 := hbins_six (t p₀) ht₀ B₂ hB₂_mem
    omega
  let forbid : Finset (Fin 11) := ((B₁ ∩ Q) ∪ (B₂ ∩ Q)).image col₀
  have hforbid_card : forbid.card ≤ 10 := by
    calc
      forbid.card ≤ ((B₁ ∩ Q) ∪ (B₂ ∩ Q)).card := Finset.card_image_le
      _ ≤ (B₁ ∩ Q).card + (B₂ ∩ Q).card := Finset.card_union_le _ _
      _ ≤ 10 := by omega
  have havail : (Finset.univ \ forbid).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have huniv : (Finset.univ : Finset (Fin 11)) ⊆ forbid :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have h11 : 11 ≤ forbid.card := by simpa using Finset.card_le_card huniv
    omega
  obtain ⟨c₀, hc₀⟩ := havail
  have hc₀_not : c₀ ∉ forbid := (Finset.mem_sdiff.mp hc₀).2
  let col₁ : ι → Fin 11 := fun q ↦ if q = p₀ then c₀ else col₀ q
  refine ⟨col₁, fun q hq ↦ ite_eq_right_iff.mpr (fun (heq : q = p₀) ↦ (hp₀Q (heq ▸ hq)).elim),
    ?_⟩
  intro a ha B hB
  by_cases hp₀B : p₀ ∈ B
  · have hB_sub_forbid : ∀ q ∈ B ∩ Q, col₀ q ≠ c₀ := by
      intro q hq heq
      apply hc₀_not
      refine Finset.mem_image.mpr ⟨q, ?_, heq⟩
      rcases (mem_pathsEndingAt_iff.mp ((bins a).subset hB hp₀B)).2 with rfl | rfl
      · have hBeq : B = B₁ := ((bins (s p₀)).part_eq_of_mem hB hp₀B).symm
        exact Finset.mem_union_left _ (hBeq ▸ hq)
      · have hBeq : B = B₂ := ((bins (t p₀)).part_eq_of_mem hB hp₀B).symm
        exact Finset.mem_union_right _ (hBeq ▸ hq)
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_insert] at hq₁ hq₂
    by_cases h1 : q₁ = p₀ <;> by_cases h2 : q₂ = p₀
    · exact h1.trans h2.symm
    · exfalso
      have hq₂Q : q₂ ∈ B ∩ Q := Finset.mem_inter.mpr ⟨hq₂.1, hq₂.2.resolve_left h2⟩
      simp only [col₁, h1, h2, ↓reduceIte] at heq
      exact hB_sub_forbid q₂ hq₂Q heq.symm
    · exfalso
      have hq₁Q : q₁ ∈ B ∩ Q := Finset.mem_inter.mpr ⟨hq₁.1, hq₁.2.resolve_left h1⟩
      simp only [col₁, h1, h2, ↓reduceIte] at heq
      exact hB_sub_forbid q₁ hq₁Q heq
    · have hq₁Q : q₁ ∈ (B ∩ Q : Finset ι) := Finset.mem_inter.mpr ⟨hq₁.1, hq₁.2.resolve_left h1⟩
      have hq₂Q : q₂ ∈ (B ∩ Q : Finset ι) := Finset.mem_inter.mpr ⟨hq₂.1, hq₂.2.resolve_left h2⟩
      simp only [col₁, h1, h2, ↓reduceIte] at heq
      exact hcol₀ a ha B hB hq₁Q hq₂Q heq
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_insert] at hq₁ hq₂
    have h1 : q₁ ≠ p₀ := fun h ↦ hp₀B (h ▸ hq₁.1)
    have h2 : q₂ ≠ p₀ := fun h ↦ hp₀B (h ▸ hq₂.1)
    have hq₁Q : q₁ ∈ (B ∩ Q : Finset ι) := Finset.mem_inter.mpr ⟨hq₁.1, hq₁.2.resolve_left h1⟩
    have hq₂Q : q₂ ∈ (B ∩ Q : Finset ι) := Finset.mem_inter.mpr ⟨hq₂.1, hq₂.2.resolve_left h2⟩
    simp only [col₁, h1, h2, ↓reduceIte] at heq
    exact hcol₀ a ha B hB hq₁Q hq₂Q heq

/-- Greedy 11-color reinsertion: if every bin at every leaf has size at most `6` and `col₀`
already assigns pairwise distinct colors within `B ∩ Q` (`Q ⊆ P`), then `col₀` extends to a
coloring `col : ι → Fin 11` agreeing with `col₀` on `Q` and satisfying
`RespectsLeafBins T bins col`. -/
theorem exists_elevenColor_extension_respectsLeafBins {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] [DecidableEq ι] {P Q : Finset ι}
    (hQP : Q ⊆ P) {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, B.card ≤ 6)
    (col₀ : ι → Fin 11)
    (hcol₀ : ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts,
      Set.InjOn col₀ ((B ∩ Q : Finset ι) : Set ι)) :
    ∃ col : ι → Fin 11, (∀ p ∈ Q, col p = col₀ p) ∧ RespectsLeafBins T bins col := by
  generalize hk : (P \ Q).card = k
  induction k generalizing Q col₀ with
  | zero =>
    have hPQ_sub : P ⊆ Q := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
    have hQP_eq : Q = P := Finset.Subset.antisymm hQP hPQ_sub
    subst hQP_eq
    refine ⟨col₀, fun _ _ ↦ rfl, respectsLeafBins_iff.mpr fun a ha B hB ↦ ?_⟩
    have hBP : B ∩ Q = B := Finset.inter_eq_left.mpr
      (fun p hp ↦ (mem_pathsEndingAt_iff.mp ((bins a).subset hB hp)).1)
    simpa [hBP] using hcol₀ a ha B hB
  | succ k ih =>
    have hne : (P \ Q).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨hp₀P, hp₀Q⟩ := Finset.mem_sdiff.mp hp₀
    obtain ⟨hs₀, ht₀, -⟩ := (isLeafPathSystem_iff.mp hP) p₀ hp₀P
    obtain ⟨col₁, hagree₁, hcol₁⟩ :=
      exists_elevenColor_insert_path hbins_six hp₀P hp₀Q hs₀ ht₀ hcol₀
    have hQ'P : insert p₀ Q ⊆ P := Finset.insert_subset hp₀P hQP
    have hsdiff_eq : P \ insert p₀ Q = (P \ Q).erase p₀ := by
      ext q
      simp [and_left_comm]
    have hcard' : (P \ insert p₀ Q).card = k := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hp₀]
      omega
    obtain ⟨col, hagree₂, hresp⟩ := ih hQ'P col₁ hcol₁ hcard'
    exact ⟨col, fun p hp ↦ (hagree₂ p (Finset.mem_insert_of_mem hp)).trans (hagree₁ p hp), hresp⟩

end GreedyElevenColors

/-! ### 2. Main 11-Coloring Theorems -/

section MainTheorems

universe u v

private theorem thm_bins_aux {ι : Type v} [DecidableEq ι] (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
      (hT : T.IsTree) {u_cap : Sym2 V → ℕ} (_hu : ∀ e ∈ T.edgeSet, 1 ≤ u_cap e)
      (P : Finset ι) (s t : ι → V) (_hP : IsLeafPathSystem T P s t)
      (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a))
      (_hbins : IsValidLeafBinning T hT u_cap P s t bins),
      T.internalNodes.card = n →
      ∃ col : ι → Fin 11,
        RespectsLeafBins T bins col ∧ IsValidPathColoring T hT u_cap P s t col := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ T _ hT u_cap hu P s t hP bins hbins hn
    obtain ⟨hbins_six, hbins_cap, -⟩ := isValidLeafBinning_iff.mp hbins
    by_cases hle1 : n ≤ 1
    · obtain ⟨col, -, hresp⟩ := exists_elevenColor_extension_respectsLeafBins
        (Finset.empty_subset P) hP hbins_six (fun _ ↦ 0) (fun _ _ _ _ ↦ by simp)
      exact ⟨col, hresp,
        isValidPathColoring_of_card_internalNodes_le_one hT (hn ▸ hle1) hP hbins_cap hresp⟩
    · obtain ⟨v, w, hv, hw, hadj, hleaves⟩ := exists_attachedStar_starLeaves hT (by omega)
      have hlt : (T.contractStar v w).internalNodes.card < n :=
        hn ▸ hT.card_internalNodes_contractStar_lt hadj hleaves hv
      have hu_vw : 1 ≤ u_cap s(v, w) := hu s(v, w) (T.mem_edgeSet.mpr hadj)
      obtain ⟨bins', hbins', -, hparts_ne, hcoarsen⟩ :=
        exists_contractStar_validLeafBinning hT hv hw hadj hleaves hu_vw hP bins hbins
      have hP' := isLeafPathSystem_survivingPaths hT hv hadj hleaves hP
      obtain ⟨col₀, hresp', hvalid'⟩ := ih (T.contractStar v w).internalNodes.card hlt
        (hT.isTree_contractStar hadj hleaves) (one_le_contractCap hu)
        (survivingPaths T v w P s t) (contractEnd T v w ∘ s) (contractEnd T v w ∘ t)
        hP' bins' hbins' rfl
      have hinj_surv := injOn_survivingPaths_of_respectsLeafBins_contractStar hT hv hadj hleaves
        hparts_ne hcoarsen hresp'
      obtain ⟨col, hagree, hresp⟩ := exists_elevenColor_extension_respectsLeafBins
        survivingPaths_subset hP hbins_six col₀ hinj_surv
      exact ⟨col, hresp,
        isValidPathColoring_of_contractStar hT hv hadj hleaves hP hbins_cap hvalid' hagree hresp⟩

/-- Prescribed-bin 11-coloring theorem: on any finite tree `T` with positive integer edge
capacities `u_e ≥ 1`, any collection `P` of labeled paths joining pairs of distinct leaves, and
any prescribed leaf bin partitions `bins` satisfying:
(i) every bin has size at most `6`,
(ii) every leaf with incident edge `e` has at most `u_e` bins, and
(iii) every internal edge `e` has load at most `4 * u_e + 2`,
there exists an 11-coloring `col : ι → Fin 11` assigning pairwise distinct colors within each
prescribed bin and using at most `u_e` paths of any color on every edge `e`. -/
theorem thm_bins {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u_cap : Sym2 V → ℕ} (hu : ∀ e ∈ T.edgeSet, 1 ≤ u_cap e)
    (P : Finset ι) [DecidableEq ι] (s t : ι → V) (hP : IsLeafPathSystem T P s t)
    (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a))
    (hbins : IsValidLeafBinning T hT u_cap P s t bins) :
    ∃ col : ι → Fin 11,
      RespectsLeafBins T bins col ∧ IsValidPathColoring T hT u_cap P s t col :=
  thm_bins_aux T.internalNodes.card hT hu P s t hP bins hbins rfl

/-- Unconditional 11-coloring theorem for leaf-to-leaf tree paths: on any finite tree `T` with
positive integer edge capacities `u_e ≥ 1` and any finite collection `P` of labeled paths joining
pairs of distinct leaves, if every edge `e` is used by at most `4 * u_e + 2` paths in `P`, then
there exists an 11-coloring `col : ι → Fin 11` such that for every color and every edge `e`, at
most `u_e` paths of that color use `e`. -/
theorem thm_eleven {V : Type u} {ι : Type v} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {u_cap : Sym2 V → ℕ} (hu : ∀ e ∈ T.edgeSet, 1 ≤ u_cap e)
    (P : Finset ι) (s t : ι → V) (hP : IsLeafPathSystem T P s t)
    (hload : ∀ e ∈ T.edgeSet, edgeLoad hT s t P e ≤ 4 * u_cap e + 2) :
    ∃ col : ι → Fin 11, IsValidPathColoring T hT u_cap P s t col := by
  classical
  obtain ⟨bins, hbins, -⟩ := exists_initial_validLeafBinning hT hu P s t hP hload
  obtain ⟨col, -, hvalid⟩ := thm_bins hT hu P s t hP bins hbins
  exact ⟨col, hvalid⟩

end MainTheorems

/-! ### 3. Contraction Chain and Internal-Vertex Step Bound -/

section ContractionStepBound

variable {V : Type*}

/-- Predicate asserting that `U₂ ⊆ U₁` is obtained from `U₁ : Finset V` by contracting one
attached star `(v, w)` of the induced subtree `T.induce (U₁ : Set V)` (deleting its attached leaf
set `starLeaves v w`). -/
def IsStarContractionStep (T : SimpleGraph V) [DecidableEq V] [DecidableRel T.Adj]
    (U₁ U₂ : Finset V) : Prop :=
  ∃ v w : (U₁ : Set V),
    v ∈ (T.induce (U₁ : Set V)).internalNodes ∧
    w ∈ (T.induce (U₁ : Set V)).internalNodes ∧
    (T.induce (U₁ : Set V)).Adj v w ∧
    (∀ x ∈ (T.induce (U₁ : Set V)).starLeaves v w, x ∈ (T.induce (U₁ : Set V)).leaves) ∧
    U₂ = U₁ \ ((T.induce (U₁ : Set V)).starLeaves v w).map ⟨Subtype.val, Subtype.val_injective⟩

theorem isStarContractionStep_def (T : SimpleGraph V) [DecidableEq V]
    [DecidableRel T.Adj] (U₁ U₂ : Finset V) :
    IsStarContractionStep T U₁ U₂ =
      (∃ v w : (U₁ : Set V),
        v ∈ (T.induce (U₁ : Set V)).internalNodes ∧
        w ∈ (T.induce (U₁ : Set V)).internalNodes ∧
        (T.induce (U₁ : Set V)).Adj v w ∧
        (∀ x ∈ (T.induce (U₁ : Set V)).starLeaves v w, x ∈ (T.induce (U₁ : Set V)).leaves) ∧
        U₂ = U₁ \
          ((T.induce (U₁ : Set V)).starLeaves v w).map
            ⟨Subtype.val, Subtype.val_injective⟩) := by rfl

@[simp, grind =]
theorem isStarContractionStep_iff {T : SimpleGraph V} [DecidableEq V]
    [DecidableRel T.Adj] {U₁ U₂ : Finset V} :
    IsStarContractionStep T U₁ U₂ ↔
      ∃ v w : (U₁ : Set V),
        v ∈ (T.induce (U₁ : Set V)).internalNodes ∧
        w ∈ (T.induce (U₁ : Set V)).internalNodes ∧
        (T.induce (U₁ : Set V)).Adj v w ∧
        (∀ x ∈ (T.induce (U₁ : Set V)).starLeaves v w, x ∈ (T.induce (U₁ : Set V)).leaves) ∧
        U₂ = U₁ \
          ((T.induce (U₁ : Set V)).starLeaves v w).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by rfl

private def induceSdiffStarLeavesIso {T : SimpleGraph V} [DecidableEq V]
    [DecidableRel T.Adj] (U₁ : Finset V) (v w : (U₁ : Set V)) :
    T.induce ((U₁ \
      ((T.induce (U₁ : Set V)).starLeaves v w).map ⟨Subtype.val, Subtype.val_injective⟩ :
        Finset V) : Set V) ≃g
      (T.induce (U₁ : Set V)).contractStar v w where
  toFun z := ⟨⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩, by
    rw [mem_contractStarVerts_iff]
    intro hmem
    exact (Finset.mem_sdiff.mp z.2).2 (Finset.mem_map.mpr ⟨⟨z.1, _⟩, hmem, rfl⟩)⟩
  invFun z := ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨z.1.2, by
    intro hmem
    obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hmem
    have hueq : u = z.1 := Subtype.ext heq
    exact ((mem_contractStarVerts_iff _).mp z.2) (hueq ▸ hu)⟩)⟩
  left_inv z := Subtype.ext rfl
  right_inv z := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' := by simp

/-- Each attached-star contraction step preserves the tree property and strictly decreases the
number of internal vertices. -/
theorem isTree_and_card_internalNodes_lt_of_isStarContractionStep {T : SimpleGraph V}
    [DecidableEq V] [DecidableRel T.Adj] {U₁ U₂ : Finset V}
    (hT₁ : (T.induce (U₁ : Set V)).IsTree) (hstep : IsStarContractionStep T U₁ U₂) :
    (T.induce (U₂ : Set V)).IsTree ∧
      (T.induce (U₂ : Set V)).internalNodes.card <
        (T.induce (U₁ : Set V)).internalNodes.card := by
  obtain ⟨v, w, hv, -, hadj, hleaves, rfl⟩ := isStarContractionStep_iff.mp hstep
  let e := induceSdiffStarLeavesIso (T := T) U₁ v w
  have hT' : ((T.induce (U₁ : Set V)).contractStar v w).IsTree :=
    hT₁.isTree_contractStar hadj hleaves
  exact ⟨e.isTree_iff.mpr hT',
    (e.card_internalNodes_eq).trans_lt (hT₁.card_internalNodes_contractStar_lt hadj hleaves hv)⟩

private theorem exists_starContraction_chain_from {T : SimpleGraph V} [DecidableEq V]
    [DecidableRel T.Adj] (n : ℕ) :
    ∀ {U₀ : Finset V}, (T.induce (U₀ : Set V)).IsTree →
      (T.induce (U₀ : Set V)).internalNodes.card = n →
      ∃ (k : ℕ) (seq : Fin (k + 1) → Finset V),
        k ≤ n - 1 ∧
        seq 0 = U₀ ∧
        (∀ i : Fin k, IsStarContractionStep T (seq i.castSucc) (seq i.succ)) ∧
        (∀ i : Fin (k + 1), (T.induce (seq i : Set V)).IsTree) ∧
        (T.induce (seq (Fin.last k) : Set V)).internalNodes.card ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U₀ hT₀ hn
    by_cases hle1 : n ≤ 1
    · exact ⟨0, fun _ ↦ U₀, Nat.zero_le _, rfl, fun i ↦ Fin.elim0 i, fun _ ↦ hT₀, hn ▸ hle1⟩
    · obtain ⟨v, w, hv, hw, hadj, hleaves⟩ :=
        exists_attachedStar_starLeaves hT₀ (by omega)
      set U₁ := U₀ \ ((T.induce (U₀ : Set V)).starLeaves v w).map
        ⟨Subtype.val, Subtype.val_injective⟩
      have hstep₀ : IsStarContractionStep T U₀ U₁ :=
        isStarContractionStep_iff.mpr ⟨v, w, hv, hw, hadj, hleaves, rfl⟩
      obtain ⟨hT₁, hlt⟩ := isTree_and_card_internalNodes_lt_of_isStarContractionStep hT₀ hstep₀
      rw [hn] at hlt
      obtain ⟨k', seq', hk', hseq0, hsteps, htrees, hlast⟩ :=
        ih (T.induce (U₁ : Set V)).internalNodes.card hlt hT₁ rfl
      let seq : Fin (k' + 1 + 1) → Finset V :=
        fun i ↦ if hi : i = 0 then U₀ else seq' (i.pred hi)
      have hsucc : ∀ j : Fin (k' + 1), seq j.succ = seq' j := fun j ↦ by
        simp [seq, Fin.succ_ne_zero]
      have hlast_eq : seq (Fin.last (k' + 1)) = seq' (Fin.last k') := by
        have hne : Fin.last (k' + 1) ≠ 0 := Fin.last_pos.ne'
        simp only [seq, hne, ↓reduceDIte]
        congr 1
      refine ⟨k' + 1, seq, by omega, rfl, ?_, ?_, hlast_eq ▸ hlast⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.castSucc_zero, hsucc, hseq0]
          exact hstep₀
        · simp only [Fin.castSucc_succ, hsucc]
          exact hsteps j
      · intro i
        refine Fin.cases hT₀ (fun j ↦ ?_) i
        rw [hsucc]
        exact htrees j

/-- Repeatedly contracting an attached star from `T` terminates in `k ≤ T.internalNodes.card`
steps (in fact `k ≤ T.internalNodes.card - 1`) at an induced star or single-edge tree
(`internalNodes.card ≤ 1`), with every step strictly reducing the number of internal vertices. -/
theorem exists_starContraction_chain {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → Finset V),
      k ≤ T.internalNodes.card - 1 ∧
      k ≤ T.internalNodes.card ∧
      seq 0 = Finset.univ ∧
      (∀ i : Fin k, IsStarContractionStep T (seq i.castSucc) (seq i.succ)) ∧
      (∀ i : Fin k,
        (T.induce (seq i.succ : Set V)).internalNodes.card <
          (T.induce (seq i.castSucc : Set V)).internalNodes.card) ∧
      (∀ i : Fin (k + 1), (T.induce (seq i : Set V)).IsTree) ∧
      (T.induce (seq (Fin.last k) : Set V)).internalNodes.card ≤ 1 := by
  let e₀ : T.induce ((Finset.univ : Finset V) : Set V) ≃g T :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hT₀ : (T.induce ((Finset.univ : Finset V) : Set V)).IsTree := e₀.isTree_iff.mpr hT
  have hcard₀ : (T.induce ((Finset.univ : Finset V) : Set V)).internalNodes.card =
      T.internalNodes.card := e₀.card_internalNodes_eq
  obtain ⟨k, seq, hk, h0, hsteps, htrees, hlast⟩ :=
    exists_starContraction_chain_from T.internalNodes.card hT₀ hcard₀
  refine ⟨k, seq, hk, by omega, h0, hsteps, fun i ↦ ?_, htrees, hlast⟩
  exact (isTree_and_card_internalNodes_lt_of_isStarContractionStep
    (htrees i.castSucc) (hsteps i)).2

end ContractionStepBound

end Papers.arxiv_2609_07949
