module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Lecomte, "An improved lower bound
   for the blowup defective chromatic separation constant", arXiv:2609.17557,
   https://arxiv.org/abs/2609.17557. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17557.Defs
public import Papers.arxiv_2609_17557.BaseInstance

import Mathlib.Tactic

/-!
# Main Separation Theorem: $\chi(W) = 11$ and $\chi^2(W \boxtimes K_3) = 10$

Formalization of the `40`-vertex Norin–Steiner lift graph `W` on `Fin 30 ⊕ Fin 10` (and its
isomorphic `Fin 40` copy `witnessWFin40`) and the lower bound $C^\star \ge C_2 \ge 11/10$ from
Lecomte (`arXiv:2609.17557`), proved under standard Lean axioms:

- **The lift graph `W`**: `witnessW` (`witnessW_card_vertices` giving `40` vertices and
  `witnessW_card_edgeFinset` giving `327` edges) and `witnessWFin40`, linked by the graph
  isomorphism `witnessW_iso_witnessWFin40`.
- **Chromatic number**: `witnessW_chromaticNumber_eq` and `witnessWFin40_chromaticNumber_eq`
  showing $\chi(W) = 11$.
- **2-defective chromatic number of the blowup**: `witnessW_strongProd_improperChromaticNumber_eq`
  and `witnessWFin40_strongProd_improperChromaticNumber_eq` showing $\chi^2(W \boxtimes K_3) = 10$.
- **Main separation bound and arithmetic remark**: `blowupChromaticRatio_witnessWFin40`,
  `exists_graph_blowup_separation_eleven_tenths`,
  `eleven_div_ten_le_blowupSeparationConst_two_toReal`, and `improving_pairs_min_chi_iff`.
-/

public section

namespace Papers.arxiv_2609_17557

open SimpleGraph
open scoped Finset ENNReal

/-! ### 1. The 40-Vertex Witness Graph `W` and Structural Counts -/

section WitnessConstruction

/-- The `40`-vertex Norin–Steiner lift graph `W` constructed from `(baseGraph, baseLists)`. -/
def witnessW : SimpleGraph (Fin 30 ⊕ Fin 10) :=
  liftGraph baseGraph baseLists

/-- Definitional expansion of `witnessW`. -/
lemma witnessW_def : witnessW = liftGraph baseGraph baseLists := by
  rfl

/-- Characterization of adjacency in `witnessW`. -/
theorem witnessW_adj_iff {x y : Fin 30 ⊕ Fin 10} :
    witnessW.Adj x y ↔ (liftGraph baseGraph baseLists).Adj x y :=
  Iff.rfl

/-- Decidable adjacency instance for `witnessW`. -/
instance instDecidableRelWitnessWAdj : DecidableRel witnessW.Adj := fun x y ↦
  decidable_of_iff ((liftGraph baseGraph baseLists).Adj x y) witnessW_adj_iff.symm

/-- The isomorphic copy of `witnessW` on `Fin 40` via `finSumFinEquiv`. -/
def witnessWFin40 : SimpleGraph (Fin 40) :=
  witnessW.comap (finSumFinEquiv (m := 30) (n := 10)).symm

/-- Definitional expansion of `witnessWFin40`. -/
lemma witnessWFin40_def :
    witnessWFin40 = witnessW.comap (finSumFinEquiv (m := 30) (n := 10)).symm := by
  rfl

/-- Decidable adjacency instance for `witnessWFin40`. -/
instance instDecidableRelWitnessWFin40Adj : DecidableRel witnessWFin40.Adj := fun x y ↦
  decidable_of_iff
    (witnessW.Adj ((finSumFinEquiv (m := 30) (n := 10)).symm x)
      ((finSumFinEquiv (m := 30) (n := 10)).symm y))
    (by simp [witnessWFin40_def])

/-- Graph isomorphism between `witnessW` on `Fin 30 ⊕ Fin 10` and `witnessWFin40` on `Fin 40`. -/
def witnessW_iso_witnessWFin40 : witnessW ≃g witnessWFin40 where
  toEquiv := finSumFinEquiv (m := 30) (n := 10)
  map_rel_iff' := by
    intro a b
    simp [witnessWFin40_def]

/-- `witnessW` has `40` vertices. -/
theorem witnessW_card_vertices : Fintype.card (Fin 30 ⊕ Fin 10) = 40 := by
  simp

/-- `witnessW` has `327` edges. -/
theorem witnessW_card_edgeFinset : #witnessW.edgeFinset = 327 := by
  have hfin : witnessW.edgeFinset = (liftGraph baseGraph baseLists).edgeFinset := by
    ext e
    simp only [mem_edgeFinset]
    induction e using Sym2.ind with
    | h u v => simp [witnessW_def]
  have hcard := liftGraph_card_edgeFinset baseGraph baseLists baseLists_card (by simp)
  rw [hfin, hcard, baseGraph_edgeFinset_card, Fintype.card_fin, Fintype.card_fin]
  decide

/-- `witnessWFin40` has `327` edges. -/
theorem witnessWFin40_card_edgeFinset : #witnessWFin40.edgeFinset = 327 := by
  classical
  have hcard : #witnessW.edgeFinset = #witnessWFin40.edgeFinset := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map witnessW_iso_witnessWFin40 e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | h u v =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        rw [Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
        exact witnessW_iso_witnessWFin40.map_rel_iff.mpr he
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective witnessW_iso_witnessWFin40.injective heq
    · intro e he
      induction e using Sym2.ind with
      | h x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        refine ⟨s(witnessW_iso_witnessWFin40.symm x, witnessW_iso_witnessWFin40.symm y), ?_, ?_⟩
        · rw [mem_edgeFinset, mem_edgeSet]
          exact witnessW_iso_witnessWFin40.symm.map_rel_iff.mpr he
        · simp only [Sym2.map_mk, RelIso.apply_symm_apply]
  exact hcard.symm.trans witnessW_card_edgeFinset

end WitnessConstruction

/-! ### 2. Chromatic Number of `W` -/

section ChromaticNumber

/-- `witnessW` has chromatic number `11`. -/
theorem witnessW_chromaticNumber_eq : witnessW.chromaticNumber = 11 := by
  rw [witnessW_def]
  have hge := liftGraph_chromaticNumber_ge_of_not_hasListColoring not_hasListColoring_baseGraph
  simp only [Fintype.card_fin] at hge
  norm_num at hge
  have hcol : (liftGraph baseGraph baseLists).Colorable 11 := by
    simpa using
      liftGraph_colorable_of_punctured_hasListColoring 0 punctured_hasListColoring_baseGraph
  have hle : (liftGraph baseGraph baseLists).chromaticNumber ≤ 11 := by
    simpa using hcol.chromaticNumber_le
  exact le_antisymm hle hge

/-- `witnessWFin40` has chromatic number `11`. -/
theorem witnessWFin40_chromaticNumber_eq : witnessWFin40.chromaticNumber = 11 := by
  have hchi : witnessW.chromaticNumber = witnessWFin40.chromaticNumber := by
    rw [chromaticNumber_eq_biInf, chromaticNumber_eq_biInf]
    exact iInf_congr fun n ↦ iInf_congr_Prop
      ⟨fun ⟨c⟩ ↦ ⟨c.comap witnessW_iso_witnessWFin40.symm.toHom⟩,
       fun ⟨c⟩ ↦ ⟨c.comap witnessW_iso_witnessWFin40.toHom⟩⟩ fun _ ↦ rfl
  exact hchi.symm.trans witnessW_chromaticNumber_eq

end ChromaticNumber

/-! ### 3. 2-Defective Chromatic Number of `W ⊠ K_3` -/

section ImproperChromaticNumber

/-- The `3`-fold clique blowup `witnessW ⊠ K_3` has `2`-defective chromatic number `10`. -/
theorem witnessW_strongProd_improperChromaticNumber_eq :
    (witnessW ⊠ (⊤ : SimpleGraph (Fin 3))).improperChromaticNumber 2 = 10 := by
  rw [witnessW_def]
  have h := liftGraph_strongProd_improperChromaticNumber_eq
    baseLists_card baseLists_hasColorDegreeLe_two
  simpa using h

/-- The `3`-fold clique blowup `witnessWFin40 ⊠ K_3` has `2`-defective chromatic number `10`. -/
theorem witnessWFin40_strongProd_improperChromaticNumber_eq :
    (witnessWFin40 ⊠ (⊤ : SimpleGraph (Fin 3))).improperChromaticNumber 2 = 10 := by
  rw [← (Iso.strongProdCongr witnessW_iso_witnessWFin40 Iso.refl).improperChromaticNumber_eq 2]
  exact witnessW_strongProd_improperChromaticNumber_eq

end ImproperChromaticNumber

/-! ### 4. Main Separation Theorem and Arithmetic Remark -/

section MainTheorem

/-- The `2`-defective blowup chromatic ratio of `witnessW` equals `11 / 10`. -/
theorem blowupChromaticRatio_witnessW :
    blowupChromaticRatio 2 witnessW = (11 : ℝ≥0∞) / 10 := by
  rw [blowupChromaticRatio_def, witnessW_chromaticNumber_eq,
    witnessW_strongProd_improperChromaticNumber_eq]
  simp

/-- The `2`-defective blowup chromatic ratio of `witnessWFin40` equals `11 / 10`. -/
theorem blowupChromaticRatio_witnessWFin40 :
    blowupChromaticRatio 2 witnessWFin40 = (11 : ℝ≥0∞) / 10 := by
  rw [← Iso.blowupChromaticRatio_eq witnessW_iso_witnessWFin40 2, blowupChromaticRatio_witnessW]

/-- There exists an explicit `40`-vertex graph `W` with `χ(W) = 11` and `χ^2(W ⊠ K_3) = 10`,
yielding `11 / 10 ≤ C_2 ≤ C^\star`. -/
theorem exists_graph_blowup_separation_eleven_tenths :
    ∃ W : SimpleGraph (Fin 40),
      W.chromaticNumber = 11 ∧
      (W ⊠ (⊤ : SimpleGraph (Fin 3))).improperChromaticNumber 2 = 10 ∧
      (11 : ℝ≥0∞) / 10 ≤ blowupSeparationConst 2 ∧
      blowupSeparationConst 2 ≤ blowupDefectiveSeparationConst := by
  refine ⟨witnessWFin40, witnessWFin40_chromaticNumber_eq,
    witnessWFin40_strongProd_improperChromaticNumber_eq, ?_, blowupSeparationConst_le_defective 2⟩
  rw [← blowupChromaticRatio_witnessWFin40]
  exact blowupChromaticRatio_le_blowupSeparationConst 2 witnessWFin40

/-- Lower bound `11 / 10 ≤ C^\star` on the universal blowup defective separation constant. -/
theorem eleven_div_ten_le_blowupDefectiveSeparationConst :
    (11 : ℝ≥0∞) / 10 ≤ blowupDefectiveSeparationConst :=
  exists_graph_blowup_separation_eleven_tenths.choose_spec.2.2.1.trans
    (blowupSeparationConst_le_defective 2)

/-- Real-valued lower bound `11 / 10 ≤ (blowupSeparationConst 2).toReal`. -/
theorem eleven_div_ten_le_blowupSeparationConst_two_toReal :
    (11 : ℝ) / 10 ≤ (blowupSeparationConst 2).toReal := by
  have hle : (11 : ℝ≥0∞) / 10 ≤ blowupSeparationConst 2 := by
    rw [← blowupChromaticRatio_witnessWFin40]
    exact blowupChromaticRatio_le_blowupSeparationConst 2 witnessWFin40
  have hreal := ENNReal.toReal_mono (blowupSeparationConst_ne_top 2) hle
  simpa using hreal

/-- Comparison with the Norin–Steiner lower bound: `30 / 29 < 11 / 10`. -/
theorem thirty_div_twenty_nine_lt_eleven_div_ten : (30 : ℝ) / 29 < 11 / 10 := by
  norm_num

/-- Arithmetic characterization of minimal `(q, k)` pairs with `4 ≤ q ≤ 10` improving on
`11 / 10`. -/
theorem improving_pairs_min_chi_iff (q k : ℕ) (hq4 : 4 ≤ q) (hq10 : q ≤ 10) :
    ((11 : ℚ) / 10 < (k : ℚ) / q ↔
      (q = 4 ∧ 5 ≤ k) ∨ (q = 5 ∧ 6 ≤ k) ∨ (q = 6 ∧ 7 ≤ k) ∨
      (q = 7 ∧ 8 ≤ k) ∨ (q = 8 ∧ 9 ≤ k) ∨ (q = 9 ∧ 10 ≤ k) ∨
      (q = 10 ∧ 12 ≤ k)) := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hq4
  rw [div_lt_div_iff₀ (by norm_num) hqpos]
  have hnat : (11 : ℚ) * q < k * 10 ↔ 11 * q < 10 * k := by
    norm_cast
    omega
  rw [hnat]
  interval_cases q <;> omega

end MainTheorem

end Papers.arxiv_2609_17557
