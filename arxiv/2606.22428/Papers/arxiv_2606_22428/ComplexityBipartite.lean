module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Tepeh, "On $k$-limited
   domination: complexity and Cartesian products", arXiv:2606.22428 (v2),
   https://arxiv.org/abs/2606.22428v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.Combinatorics.Domination.Limited
public import PaperLib.Computability.Complexity.DominatingSet
public import PaperLib.Computability.Complexity.VertexCover
public import Papers.arxiv_2606_22428.Complexity

import PaperLib.Computability.Complexity.Bipartite
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic

/-!
# $\mathrm{NP}$-Completeness of `2`-Limited Domination on Bipartite Graphs

Formalization of the bipartite restriction at `k = 2` in Section 3 of Aleksandra Tepeh,
*On $k$-limited domination: complexity and Cartesian products*
(`k-limited-CP-1102026.tex`, `arXiv:2606.22428v2`), under standard
Lean axioms:

1. Explicit proper 2-coloring witnessing that `Papers.arxiv_2606_22428.tepehGraph 2 G` is
   bipartite for every finite simple graph `G`
   (`Papers.arxiv_2606_22428.tepehGraph_two_isBipartite`).
2. Unconditional $\mathrm{NP}$-completeness of `2`-Limited Dominating Set restricted to bipartite
   graphs, proved both as an ambient sublanguage of
   `DominatingSetInstance`
   (`Papers.arxiv_2606_22428.corollary_bipartite_twoLimited_isNPComplete`) and on the canonical
   restricted subtype carrier
   `Computability.RestrictedGraphParam (fun G : SimpleGraph.FinGraph ↦ G.2.IsBipartite)`
   (`Papers.arxiv_2606_22428.corollary_bipartite_twoLimited_subtype_isNPComplete`), reusing the
   polynomial-time bipartite graph decider `Computability.isBipartiteFinGraphDecider` /
   `Computability.isBipartite_independentSet_inP` and `Computability.restrictGraphLanguage`.

## Main declarations

- `Papers.arxiv_2606_22428.tepehGraph_two_isBipartite`.
- `Papers.arxiv_2606_22428.bipartiteTwoLimitedDominatingSetLanguage`,
  `Papers.arxiv_2606_22428.bipartiteTwoLimitedDominatingSetLanguage_inNP`,
  `Papers.arxiv_2606_22428.corollary_bipartite_twoLimited_isNPComplete`.
- `Papers.arxiv_2606_22428.bipartiteTwoLimitedSubtypeLanguage`,
  `Papers.arxiv_2606_22428.exists_mem_and_not_mem_bipartiteTwoLimitedSubtypeLanguage`,
  `Papers.arxiv_2606_22428.corollary_bipartite_twoLimited_subtype_isNPComplete`.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`, Section 3):
- `\label{cor:NP-bip-k2}` (lines 625–627):
  `Papers.arxiv_2606_22428.tepehGraph_two_isBipartite`,
  `Papers.arxiv_2606_22428.bipartiteTwoLimitedDominatingSetLanguage`,
  `Papers.arxiv_2606_22428.corollary_bipartite_twoLimited_isNPComplete`,
  `Papers.arxiv_2606_22428.bipartiteTwoLimitedSubtypeLanguage`,
  `Papers.arxiv_2606_22428.corollary_bipartite_twoLimited_subtype_isNPComplete`.
-/

public section

namespace Papers.arxiv_2606_22428

open Computability

/-! ### 1. Bipartiteness of `tepehGraph 2 G` and Ambient $\mathrm{NP}$-Completeness -/

/-- For every finite simple graph `G : SimpleGraph.FinGraph`, `tepehGraph 2 G` is bipartite,
witnessed by the explicit 2-coloring assigning color `0` to original vertices (`u < G.1`) and
gadget slots `b^e` (`s = 1`), `d_1^e` (`s = 3`), and `y^e_t` (`s = 6, 7`), and color `1` to
`c^e` (`s = 0`), `a^e` (`s = 2`), and `x^e_t` (`s = 4, 5`). -/
theorem tepehGraph_two_isBipartite (G : SimpleGraph.FinGraph) :
    (tepehGraph 2 G).2.IsBipartite := by
  let colorFn (u : Fin (tepehGraph 2 G).1) : Fin 2 :=
    if u.1 < G.1 then 0 else
      let s := (u.1 - G.1) % 8
      if s = 1 ∨ s = 3 ∨ s = 6 ∨ s = 7 then 0 else 1
  refine ⟨SimpleGraph.Coloring.mk colorFn fun {u v} hadj ↦ ?_⟩
  rcases tepeh_classify u with ⟨vu, rfl⟩ | ⟨eu, su, hsu, rfl⟩ <;>
    rcases tepeh_classify v with ⟨vv, rfl⟩ | ⟨ev, sv, hsv, rfl⟩
  · exact (tepeh_adj_orig_orig vu vv hadj).elim
  · obtain ⟨rfl, _⟩ := (tepeh_adj_orig_gad_iff vu ev sv hsv).mp hadj
    have h1 : (origVert 2 G vu).1 < G.1 := by rw [origVert_val]; exact vu.2
    have h2 : ¬ (gadVert 2 G ev 0 hsv).1 < G.1 := by rw [gadVert_val]; omega
    have hmod : ((gadVert 2 G ev 0 hsv).1 - G.1) % 8 = 0 := by rw [gadVert_val]; omega
    simp only [colorFn, h1, ↓reduceIte, h2, hmod]
    decide
  · obtain ⟨rfl, _⟩ := (tepeh_adj_orig_gad_iff vv eu su hsu).mp hadj.symm
    have h1 : ¬ (gadVert 2 G eu 0 hsu).1 < G.1 := by rw [gadVert_val]; omega
    have h2 : (origVert 2 G vv).1 < G.1 := by rw [origVert_val]; exact vv.2
    have hmod : ((gadVert 2 G eu 0 hsu).1 - G.1) % 8 = 0 := by rw [gadVert_val]; omega
    simp only [colorFn, h1, ↓reduceIte, h2, hmod]
    decide
  · obtain ⟨rfl, hg⟩ := (tepeh_adj_gad_gad_iff eu ev su sv hsu hsv).mp hadj
    have hu_ge : ¬ (gadVert 2 G eu su hsu).1 < G.1 := by rw [gadVert_val]; omega
    have hv_ge : ¬ (gadVert 2 G eu sv hsv).1 < G.1 := by rw [gadVert_val]; omega
    have hmu : ((gadVert 2 G eu su hsu).1 - G.1) % 8 = su := by
      rw [gadVert_val, show G.1 + (3 * 2 + 2) * eu.1 + su - G.1 = 8 * eu.1 + su by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : su < 8)]
    have hmv : ((gadVert 2 G eu sv hsv).1 - G.1) % 8 = sv := by
      rw [gadVert_val, show G.1 + (3 * 2 + 2) * eu.1 + sv - G.1 = 8 * eu.1 + sv by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : sv < 8)]
    simp only [colorFn, hu_ge, hv_ge, ↓reduceIte, hmu, hmv]
    have hsu8 : su < 8 := by omega
    have hsv8 : sv < 8 := by omega
    have hdec : ∀ a b : Fin 8, gadSlotAdj 2 a.1 b.1 = true →
        (if a.1 = 1 ∨ a.1 = 3 ∨ a.1 = 6 ∨ a.1 = 7 then (0 : Fin 2) else 1) ≠
        (if b.1 = 1 ∨ b.1 = 3 ∨ b.1 = 6 ∨ b.1 = 7 then (0 : Fin 2) else 1) := by
      intro a b h
      simp only [gadSlotAdj_def, gadSlotDirAdj_def, isCliqueSlot_def] at h
      revert a b h
      decide
    exact hdec ⟨su, hsu8⟩ ⟨sv, hsv8⟩ hg

/-- Ambient bipartite `2`-limited Dominating Set language: instances `(G, ℓ)` with `G` bipartite
belonging to `kLimitedDominatingSetLanguage 2`. -/
def bipartiteTwoLimitedDominatingSetLanguage : Set DominatingSetInstance :=
  {I | I.1.2.IsBipartite ∧ I ∈ kLimitedDominatingSetLanguage 2}

lemma bipartiteTwoLimitedDominatingSetLanguage_def :
    bipartiteTwoLimitedDominatingSetLanguage =
      {I : DominatingSetInstance | I.1.2.IsBipartite ∧ I ∈ kLimitedDominatingSetLanguage 2} := by
  rfl

@[simp, grind =]
lemma mem_bipartiteTwoLimitedDominatingSetLanguage_iff {I : DominatingSetInstance} :
    I ∈ bipartiteTwoLimitedDominatingSetLanguage ↔
      I.1.2.IsBipartite ∧ I ∈ kLimitedDominatingSetLanguage 2 := by rfl

/-- `bipartiteTwoLimitedDominatingSetLanguage` belongs to `InNP encodeDominatingSet` by
intersecting `kLimitedDominatingSetLanguage 2` with the canonical deterministic polynomial-time
bipartiteness predicate `Computability.isBipartite_independentSet_inP`. -/
theorem bipartiteTwoLimitedDominatingSetLanguage_inNP :
    InNP encodeDominatingSet bipartiteTwoLimitedDominatingSetLanguage := by
  have heq : bipartiteTwoLimitedDominatingSetLanguage =
      kLimitedDominatingSetLanguage 2 ∩ {I : DominatingSetInstance | I.1.2.IsBipartite} := by
    ext I; simp [and_comm]
  rw [heq]
  exact (kLimitedDominatingSetLanguage_inNP 2).inter_inP
    (by change InP encodeIndependentSet {I : IndependentSetInstance | I.1.2.IsBipartite}
        exact isBipartite_independentSet_inP)

/-- Ambient bipartite `2`-Limited Dominating Set (`bipartiteTwoLimitedDominatingSetLanguage`) is
$\mathrm{NP}$-complete under `encodeDominatingSet`. -/
theorem corollary_bipartite_twoLimited_isNPComplete :
    IsNPComplete encodeDominatingSet bipartiteTwoLimitedDominatingSetLanguage := by
  refine IsNPComplete.of_threeSAT_reducible bipartiteTwoLimitedDominatingSetLanguage_inNP ?_
  refine polyTimeManyOneReducible_threeSAT_posDominatingSet.trans
    (polyTimeManyOneReducible_iff.mpr
      ⟨tepehPosReduction 2, computableInPolyTime_tepehPosReduction 2, fun I ↦ ?_⟩)
  rw [mem_bipartiteTwoLimitedDominatingSetLanguage_iff]
  have hbip : (tepehPosReduction 2 I).1.2.IsBipartite := by
    by_cases hpos : 1 ≤ I.2
    · rw [tepehPosReduction_def, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
      exact tepehGraph_two_isBipartite I.1
    · rw [tepehPosReduction_def, ite_eq_right_iff.mpr fun h ↦ (hpos h).elim]
      exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun hadj ↦ False.elim hadj⟩
  exact ⟨fun hI ↦ ⟨hbip, (tepehPosReduction_mem_iff (k := 2) le_rfl I).mpr hI⟩,
    fun ⟨_, hRed⟩ ↦ (tepehPosReduction_mem_iff (k := 2) le_rfl I).mp hRed⟩

/-! ### 2. Canonical Restricted Carrier `RestrictedGraphParam` & $\mathrm{NP}$-Completeness -/

/-- Bipartite `2`-Limited Dominating Set language on the canonical restricted graph-parameter
carrier `RestrictedGraphParam (fun G : SimpleGraph.FinGraph ↦ G.2.IsBipartite)`. -/
def bipartiteTwoLimitedSubtypeLanguage :
    Set (RestrictedGraphParam (fun G : SimpleGraph.FinGraph ↦ G.2.IsBipartite)) :=
  restrictGraphLanguage (fun G : SimpleGraph.FinGraph ↦ G.2.IsBipartite)
    (kLimitedDominatingSetLanguage 2)

lemma bipartiteTwoLimitedSubtypeLanguage_def :
    bipartiteTwoLimitedSubtypeLanguage =
      restrictGraphLanguage (fun G : SimpleGraph.FinGraph ↦ G.2.IsBipartite)
        (kLimitedDominatingSetLanguage 2) := by
  rfl

@[simp, grind =]
lemma mem_bipartiteTwoLimitedSubtypeLanguage_iff
    {I : RestrictedGraphParam (fun G : SimpleGraph.FinGraph ↦ G.2.IsBipartite)} :
    I ∈ bipartiteTwoLimitedSubtypeLanguage ↔ I.1 ∈ kLimitedDominatingSetLanguage 2 := by
  rfl

/-- Non-vacuity: `bipartiteTwoLimitedSubtypeLanguage` contains both a positive instance and a
negative instance on `RestrictedGraphParam (fun G : SimpleGraph.FinGraph ↦ G.2.IsBipartite)`
with positive target `1 ≤ I.1.2`. -/
theorem exists_mem_and_not_mem_bipartiteTwoLimitedSubtypeLanguage :
    ∃ I₁ I₂ : RestrictedGraphParam (fun G : SimpleGraph.FinGraph ↦ G.2.IsBipartite),
      1 ≤ I₁.1.2 ∧ 1 ≤ I₂.1.2 ∧
        I₁ ∈ bipartiteTwoLimitedSubtypeLanguage ∧
        I₂ ∉ bipartiteTwoLimitedSubtypeLanguage :=
  ⟨⟨yesWitnessDominatingSet, ⟨SimpleGraph.selfColoring ⊤⟩⟩,
    ⟨noWitnessDominatingSet,
      ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun hadj ↦ False.elim hadj⟩⟩,
    one_le_target_yesWitnessDominatingSet, one_le_target_noWitnessDominatingSet,
    mem_bipartiteTwoLimitedSubtypeLanguage_iff.mpr
      (yesWitnessDominatingSet_mem_kLimited (by decide)),
    fun h ↦ noWitnessDominatingSet_not_mem_kLimited 2
      (mem_bipartiteTwoLimitedSubtypeLanguage_iff.mp h)⟩

/-- Bipartite `2`-Limited Dominating Set (`bipartiteTwoLimitedSubtypeLanguage`) on the canonical
subtype carrier `RestrictedGraphParam (fun G : SimpleGraph.FinGraph ↦ G.2.IsBipartite)` is
$\mathrm{NP}$-complete with respect to `encodeRestrictedGraphParam`. -/
theorem corollary_bipartite_twoLimited_subtype_isNPComplete :
    IsNPComplete (encodeRestrictedGraphParam (fun G : SimpleGraph.FinGraph ↦ G.2.IsBipartite))
      bipartiteTwoLimitedSubtypeLanguage := by
  let P : SimpleGraph.FinGraph → Prop := fun G ↦ G.2.IsBipartite
  have hInNP : InNP (encodeRestrictedGraphParam P) bipartiteTwoLimitedSubtypeLanguage := by
    change InNP (encodeRestrictedGraphParam P)
      (restrictGraphLanguage P (kLimitedDominatingSetLanguage 2))
    exact InNP.restrictGraphLanguage (kLimitedDominatingSetLanguage_inNP 2)
  let bipRetract (I : DominatingSetInstance) : RestrictedGraphParam P :=
    let _ := Classical.dec (P I.1)
    if h : P I.1 then ⟨I, h⟩
    else ⟨noWitnessDominatingSet,
      ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun hadj ↦ False.elim hadj⟩⟩
  have hRetractDom : ComputableInPolyTime encodeDominatingSet encodeDominatingSet
      (fun I ↦ (bipRetract I).1) := by
    have hcond : ComputableInPolyTime encodeDominatingSet encodeBool
        (fun I : DominatingSetInstance ↦ isBipartiteFinGraphDecider I.1) :=
      computableInPolyTime_isBipartite_independentSet
    have hid := computableInPolyTime_id encodeDominatingSet
    have hno : ComputableInPolyTime encodeDominatingSet encodeDominatingSet
        (fun _ : DominatingSetInstance ↦ noWitnessDominatingSet) :=
      computableInPolyTime_const encodeDominatingSet encodeDominatingSet noWitnessDominatingSet
    refine (ComputableInPolyTime.ite hcond hid hno).of_eq fun I ↦ ?_
    dsimp only [bipRetract, id]
    let _ := Classical.dec (P I.1)
    by_cases h : P I.1
    · have hd : isBipartiteFinGraphDecider I.1 = true :=
        (isBipartiteFinGraphDecider_eq_true_iff I.1).mpr h
      simp [h, hd]
    · have hd : isBipartiteFinGraphDecider I.1 = false :=
        Bool.eq_false_iff.mpr fun ht ↦ h ((isBipartiteFinGraphDecider_eq_true_iff I.1).mp ht)
      simp [h, hd]
  have hRetract : ComputableInPolyTime encodeDominatingSet (encodeRestrictedGraphParam P)
      bipRetract := by
    change ComputableInPolyTime encodeDominatingSet
      (fun x : RestrictedGraphParam P ↦ encodeIndependentSet x.1) bipRetract
    rcases computableInPolyTime_iff.mp hRetractDom with ⟨M⟩
    exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun I ↦ M.outputsFun I }⟩
  let redFn : DominatingSetInstance → RestrictedGraphParam P := fun I ↦
    ⟨tepehPosReduction 2 I, by
      by_cases hpos : 1 ≤ I.2
      · rw [tepehPosReduction_def, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
        exact tepehGraph_two_isBipartite I.1
      · rw [tepehPosReduction_def, ite_eq_right_iff.mpr fun h ↦ (hpos h).elim]
        exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun hadj ↦ False.elim hadj⟩⟩
  have hRedPoly : ComputableInPolyTime encodeDominatingSet (encodeRestrictedGraphParam P)
      redFn := by
    change ComputableInPolyTime encodeDominatingSet
      (fun x : RestrictedGraphParam P ↦ encodeIndependentSet x.1) redFn
    rcases computableInPolyTime_iff.mp (computableInPolyTime_tepehPosReduction 2) with ⟨M⟩
    exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun I ↦ M.outputsFun I }⟩
  have hRedPos : PolyTimeManyOneReducible encodeDominatingSet (encodeRestrictedGraphParam P)
      posDominatingSetLanguage bipartiteTwoLimitedSubtypeLanguage :=
    polyTimeManyOneReducible_iff.mpr
      ⟨redFn, hRedPoly, fun I ↦
        (tepehPosReduction_mem_iff (k := 2) le_rfl I).symm.trans
          (mem_bipartiteTwoLimitedSubtypeLanguage_iff (I := redFn I)).symm⟩
  have hHard : IsNPHard (encodeRestrictedGraphParam P) bipartiteTwoLimitedSubtypeLanguage := by
    change IsNPHard (fun x : RestrictedGraphParam P ↦ encodeIndependentSet x.1)
      bipartiteTwoLimitedSubtypeLanguage
    exact posDominatingSetLanguage_isNPHard.of_subset_manyOneReducible
      (S := {I : DominatingSetInstance | P I.1})
      hRedPos bipRetract hRetract fun y ↦ by
        apply Subtype.ext; dsimp only [bipRetract]
        let _ := Classical.dec (P y.1.1)
        split_ifs with h
        · rfl
        · exact (h y.2).elim
  exact isNPComplete_iff.mpr ⟨hInNP, hHard⟩

end Papers.arxiv_2606_22428
