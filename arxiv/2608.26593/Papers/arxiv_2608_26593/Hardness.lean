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

public import Papers.arxiv_2608_26593.AgentReduction
public import Papers.arxiv_2608_26593.TwoRegularGadget

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{NP}$-Completeness of Oriented Identifying Codes on $d$-Regular Subgraphs ($d \ge 2$)

This module assembles the polynomial-time reductions and $\mathrm{NP}$-completeness theorems for the
oriented identifying code problem on $2$-regular subgraphs ($\mathcal{F}_2$-\textsc{Id-Code}),
$2$-regular bipartite even-code subgraphs ($\mathcal{B}_2$-\textsc{Id-Code}), and $d$-regular
subgraphs ($\mathcal{F}_d$-\textsc{Id-Code} for every $d \ge 3$ and $d \ge 2$) from Soura Sena Das
and Sagnik Sen, *"On identifying codes on oriented graphs"* (`arXiv:2608.26593v1`, Section 2), under
standard Lean axioms.

## Main declarations

- **Polynomial-time $(3,4)$-SAT reduction and $\mathrm{NP}$-completeness for $d = 2$**:
  `computableInPolyTime_twoRegularIdCodeOf`, `threeFourSATToTwoRegular`,
  `isCode_threeFourSATToTwoRegular`, `isCodeRegularOfDegree_threeFourSATToTwoRegular`,
  `isBipartite_codeSubgraph_threeFourSATToTwoRegular`,
  `even_card_code_threeFourSATToTwoRegular`,
  `threeFourSATToTwoRegular_isOrientedIdCode_iff`,
  `threeFourSATToTwoRegular_mem_regularIdCodeLanguage_two_iff`,
  `computableInPolyTime_threeFourSATToTwoRegular`,
  `polyTimeManyOneReducible_threeFourSAT_regularTwo`,
  `polyTimeManyOneReducible_threeSAT_regularTwo`,
  `regularIdCodeLanguage_two_isNPHard`, `regularIdCodeLanguage_two_isNPComplete`.
- **$2$-regular bipartite even-code family $\mathcal{B}_2$ and $\mathrm{NP}$-completeness**:
  `IdCodeInstance.codeSpanningGraph`, `IdCodeInstance.codeSpanningFinGraph`,
  `isBipartite_codeSubgraph_iff_codeSpanningFinGraph`,
  `computableInPolyTime_codeSpanningFinGraph`, `inP_isCodeBipartite`, `inP_evenCodeCard`,
  `IsCodeTwoRegularBipartiteEven`, `bipartiteTwoRegularEvenIdCodeLanguage`,
  `inP_isCodeTwoRegularBipartiteEven`, `bipartiteTwoRegularEvenIdCodeLanguage_inNP`,
  `isCodeTwoRegularBipartiteEven_twoRegularIdCodeOf`,
  `threeFourSATToTwoRegular_mem_bipartiteTwoRegularEven_iff`,
  `polyTimeManyOneReducible_threeFourSAT_bipartiteTwoRegularEven`,
  `polyTimeManyOneReducible_threeSAT_bipartiteTwoRegularEven`,
  `bipartiteTwoRegularEvenIdCodeLanguage_isNPHard`,
  `bipartiteTwoRegularEvenIdCodeLanguage_isNPComplete`.
- **Degree-boosting reduction and $\mathrm{NP}$-completeness for $d \ge 3$ and all $d \ge 2$**:
  `bipartiteTwoRegularToDRegular`, `computableInPolyTime_bipartiteTwoRegularToDRegular`,
  `bipartiteTwoRegularToDRegular_mem_iff`,
  `bipartiteTwoRegularEvenToDRegular`,
  `polyTimeManyOneReducible_bipartiteTwoRegularEven_regularIdCode`,
  `regularIdCodeLanguage_isNPHard_of_three_le`,
  `regularIdCodeLanguage_isNPComplete_of_three_le`,
  `regularIdCodeLanguage_isNPHard_of_two_le`,
  `regularIdCodeLanguage_isNPComplete_of_two_le`,
  `exists_mem_and_not_mem_bipartiteTwoRegularEvenIdCodeLanguage`,
  `exists_mem_and_not_mem_regularIdCodeLanguage_of_two_le`,
  `agentBoost_paperDisplayBound_ne`.

## Source correspondence

- `IsIDCode_v5__1_.tex`:
  - Section 2 (`\label{thm 2-regular NP-c}`, lines 313--537): $\mathcal{F}_2$-\textsc{Id-Code} is
    $\mathrm{NP}$-complete.
  - Section 2 (`\label{cor 2-regular bipartite}`, lines 544--550): $\mathcal{B}_2$-\textsc{Id-Code}
    is $\mathrm{NP}$-complete.
  - Section 2 (`\label{thm d-regular NP-c}`, lines 552--681): For every $d \ge 3$,
    $\mathcal{F}_d$-\textsc{Id-Code} is $\mathrm{NP}$-complete.

## Formalization Notes

- `IsIDCode_v5__1_.tex` (lines 665--666): in the vertex count of
  $G^*$ in Theorem 2.4, the printed display overcounts each agent's non-codewords as $2(2^d - 1)$
  rather than $(2^{d-1}-1) + 2^{d-1} + 2^{d-1} = 3 \cdot 2^{d-1} - 1$. The concrete discrepancy
  witness on `twoRegularIdCodeOf satWitnessThreeFourSAT` at $d = 3$ is formalized in
  `agentBoost_paperDisplayBound_ne` (and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2608_26593

open Computability Finset Function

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
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

/-! ### Section 1: Polynomial-Time Computability of `twoRegularIdCodeOf` and Theorem 2.2 -/

private def twoRegularCodeBool (Φ : ThreeSATInstance) (u : ℕ) : Bool :=
  decide (u < 60 * Φ.numVars) && decide (u % 60 < 24)
private lemma twoRegularCodeBool_eq_true_iff (Φ : ThreeSATInstance)
    (u : Fin (twoRegularNumVerts Φ)) :
    twoRegularCodeBool Φ u.1 = true ↔ u ∈ twoRegularCode Φ := by
  simp [twoRegularCodeBool, mem_twoRegularCode_iff]
private def codeCycleAdjBool (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  twoRegularCodeBool Φ u && twoRegularCodeBool Φ v &&
    decide (u / 60 = v / 60) &&
    (decide (v % 60 = (u % 60 + 1) % 24) || decide (v % 60 = (u % 60 + 23) % 24))
private lemma val_varCycleVert (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    (varCycleVert Φ i j).1 = 60 * i.1 + j.1 := rfl
private lemma val_varBVert (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (j : Fin 24) :
    (varBVert Φ i j).1 = 60 * i.1 + (24 + j.1) := rfl
private lemma val_varBPrimeVert (Φ : ThreeSATInstance) (i : Fin Φ.numVars) (m : Fin 12) :
    (varBPrimeVert Φ i m).1 = 60 * i.1 + (48 + m.1) := rfl
private lemma val_clauseZVert (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) (w : Fin 494) :
    (clauseZVert Φ q w).1 = 60 * Φ.numVars + 494 * q.1 + w.1 := rfl
private lemma val_cycleNext (j : Fin 24) : (cycleNext j).1 = (j.1 + 1) % 24 := rfl
private lemma val_cyclePrev (j : Fin 24) : (cyclePrev j).1 = (j.1 + 23) % 24 := rfl
private lemma occRank_eq (Φ : ThreeSATInstance) (q : ℕ) (v : Fin Φ.numVars) :
    occRank Φ q v =
      ((List.range q).filter fun q' ↦
        (Φ.clauses[q']?.map fun c' ↦ clauseContainsVar c' v).getD false).length := rfl
private lemma val_clauseBlockIdx (Φ : ThreeSATInstance) (q : ℕ) (v : Fin Φ.numVars) (pol : Bool) :
    (clauseBlockIdx Φ q v pol).1 = 2 * (occRank Φ q v % 4) + (if pol then 0 else 1) := rfl
private lemma clauseNeighborFinset_eq (Φ : ThreeSATInstance) (q : Fin Φ.clauses.length) :
    clauseNeighborFinset Φ q =
      (Finset.univ : Finset (Fin 3)).biUnion fun t ↦
        varBlockFinset Φ (clauseLitVar Φ q t) (clauseLitBlock Φ q t) := rfl

private lemma codeCycleAdjBool_eq_true_iff (Φ : ThreeSATInstance)
    (u v : Fin (twoRegularNumVerts Φ)) :
    codeCycleAdjBool Φ u.1 v.1 = true ↔ codeCycleAdj Φ u v := by
  dsimp only [codeCycleAdjBool]
  simp only [Bool.and_eq_true, Bool.or_eq_true, twoRegularCodeBool_eq_true_iff,
    decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hu, hv, hdiv, hmod⟩
    rw [mem_twoRegularCode_iff] at hu hv
    let i : Fin Φ.numVars := ⟨u.1 / 60, by omega⟩
    let ju : Fin 24 := ⟨u.1 % 60, hu.2⟩
    have hu_eq : u = varCycleVert Φ i ju := by ext; rw [val_varCycleVert]; dsimp [i, ju]; omega
    refine ⟨i, ju, hu_eq, ?_⟩
    rcases hmod with hnext | hprev
    · left; ext; rw [val_varCycleVert, val_cycleNext]; dsimp [i, ju]; omega
    · right; ext; rw [val_varCycleVert, val_cyclePrev]; dsimp [i, ju]; omega
  · rintro ⟨i, j, rfl, rfl | rfl⟩
    · refine ⟨varCycleVert_mem_twoRegularCode Φ i j,
        varCycleVert_mem_twoRegularCode Φ i (cycleNext j), ?_, Or.inl ?_⟩
      · rw [val_varCycleVert, val_varCycleVert]; omega
      · rw [val_varCycleVert, val_varCycleVert, val_cycleNext]; omega
    · refine ⟨varCycleVert_mem_twoRegularCode Φ i j,
        varCycleVert_mem_twoRegularCode Φ i (cyclePrev j), ?_, Or.inr ?_⟩
      · rw [val_varCycleVert, val_varCycleVert]; omega
      · rw [val_varCycleVert, val_varCycleVert, val_cyclePrev]; omega

private def occRankNat (Φ : ThreeSATInstance) (q v : ℕ) : ℕ :=
  ((List.range q).filter fun q' ↦
    decide (clauseLit1Var Φ q' = v) || decide (clauseLit2Var Φ q' = v) ||
      decide (clauseLit3Var Φ q' = v)).length
private lemma occRankNat_eq_occRank {Φ : ThreeSATInstance} {q : ℕ} (hq : q ≤ Φ.clauses.length)
    (v : Fin Φ.numVars) : occRankNat Φ q v.1 = occRank Φ q v := by
  rw [occRank_eq]; dsimp only [occRankNat]; congr 1
  refine List.filter_congr fun q' hq' ↦ ?_
  have hlt : q' < Φ.clauses.length := lt_of_lt_of_le (List.mem_range.mp hq') hq
  rw [List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
    clauseLit1Var_of_lt hlt, clauseLit2Var_of_lt hlt, clauseLit3Var_of_lt hlt,
    clauseContainsVar_def]
private def clauseBlockIdxNat (Φ : ThreeSATInstance) (q v : ℕ) (pol : Bool) : ℕ :=
  2 * (occRankNat Φ q v % 4) + if pol then 0 else 1
private lemma clauseBlockIdxNat_eq_val {Φ : ThreeSATInstance} {q : ℕ} (hq : q ≤ Φ.clauses.length)
    (v : Fin Φ.numVars) (pol : Bool) :
    clauseBlockIdxNat Φ q v.1 pol = (clauseBlockIdx Φ q v pol).1 := by
  rw [val_clauseBlockIdx]; dsimp only [clauseBlockIdxNat]; rw [occRankNat_eq_occRank hq v]
private lemma mem_rawBlock_iff_div_three (b : Fin 8) (j : Fin 24) :
    j ∈ rawBlock b ↔ j.1 / 3 = b.1 := by revert b j; decide
private lemma varCycleVert_mem_varBlockFinset_iff (Φ : ThreeSATInstance)
    (iv i : Fin Φ.numVars) (jv : Fin 24) (b : Fin 8) :
    varCycleVert Φ iv jv ∈ varBlockFinset Φ i b ↔ iv.1 = i.1 ∧ jv.1 / 3 = b.1 := by
  rw [mem_varBlockFinset_iff]
  refine ⟨fun ⟨j, hj, heq⟩ ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
  · rcases varCycleVert_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨rfl, (mem_rawBlock_iff_div_three b j).mp hj⟩
  · obtain rfl : iv = i := Fin.ext hi
    exact ⟨jv, (mem_rawBlock_iff_div_three b jv).mpr hj, rfl⟩
private def memLitBlockBool (Φ : ThreeSATInstance) (q litVar : ℕ) (litPol : Bool)
    (iv jv : ℕ) : Bool :=
  decide (iv = litVar) && decide (jv / 3 = clauseBlockIdxNat Φ q litVar litPol)
private def clauseNeighborBool (Φ : ThreeSATInstance) (q iv jv : ℕ) : Bool :=
  memLitBlockBool Φ q (clauseLit1Var Φ q) (clauseLit1Pol Φ q) iv jv ||
    memLitBlockBool Φ q (clauseLit2Var Φ q) (clauseLit2Pol Φ q) iv jv ||
    memLitBlockBool Φ q (clauseLit3Var Φ q) (clauseLit3Pol Φ q) iv jv

private lemma clauseNeighborBool_eq_true_iff (Φ : ThreeSATInstance)
    (q : Fin Φ.clauses.length) (iv : Fin Φ.numVars) (jv : Fin 24) :
    clauseNeighborBool Φ q.1 iv.1 jv.1 = true ↔
      varCycleVert Φ iv jv ∈ clauseNeighborFinset Φ q := by
  have hle : q.1 ≤ Φ.clauses.length := le_of_lt q.2
  have ht0_var : clauseLit1Var Φ q.1 = (clauseLitVar Φ q 0).1 := clauseLit1Var_of_lt q.2
  have ht0_pol : clauseLit1Pol Φ q.1 = clauseLitPol Φ q 0 := clauseLit1Pol_of_lt q.2
  have ht1_var : clauseLit2Var Φ q.1 = (clauseLitVar Φ q 1).1 := clauseLit2Var_of_lt q.2
  have ht1_pol : clauseLit2Pol Φ q.1 = clauseLitPol Φ q 1 := clauseLit2Pol_of_lt q.2
  have ht2_var : clauseLit3Var Φ q.1 = (clauseLitVar Φ q 2).1 := clauseLit3Var_of_lt q.2
  have ht2_pol : clauseLit3Pol Φ q.1 = clauseLitPol Φ q 2 := clauseLit3Pol_of_lt q.2
  dsimp only [clauseNeighborBool, memLitBlockBool]
  rw [ht0_var, ht0_pol, ht1_var, ht1_pol, ht2_var, ht2_pol,
    clauseBlockIdxNat_eq_val hle (clauseLitVar Φ q 0) (clauseLitPol Φ q 0),
    clauseBlockIdxNat_eq_val hle (clauseLitVar Φ q 1) (clauseLitPol Φ q 1),
    clauseBlockIdxNat_eq_val hle (clauseLitVar Φ q 2) (clauseLitPol Φ q 2)]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]
  change (iv.1 = (clauseLitVar Φ q 0).1 ∧ jv.1 / 3 = (clauseLitBlock Φ q 0).1) ∨
      (iv.1 = (clauseLitVar Φ q 1).1 ∧ jv.1 / 3 = (clauseLitBlock Φ q 1).1) ∨
      (iv.1 = (clauseLitVar Φ q 2).1 ∧ jv.1 / 3 = (clauseLitBlock Φ q 2).1) ↔
    varCycleVert Φ iv jv ∈ clauseNeighborFinset Φ q
  rw [← varCycleVert_mem_varBlockFinset_iff, ← varCycleVert_mem_varBlockFinset_iff,
    ← varCycleVert_mem_varBlockFinset_iff, clauseNeighborFinset_eq, Finset.mem_biUnion]
  refine ⟨fun h ↦ ?_, fun ⟨t, _, ht⟩ ↦ ?_⟩
  · rcases h with h0 | h1 | h2
    · exact ⟨0, Finset.mem_univ 0, h0⟩
    · exact ⟨1, Finset.mem_univ 1, h1⟩
    · exact ⟨2, Finset.mem_univ 2, h2⟩
  · fin_cases t <;> [exact Or.inl ht; exact Or.inr (Or.inl ht); exact Or.inr (Or.inr ht)]

private def nonCodeNeighborBool (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  twoRegularCodeBool Φ v &&
    let iv := v / 60; let jv := v % 60
    if decide (u < 60 * Φ.numVars) then
      let iu := u / 60; let k := u % 60
      if decide (k < 24) then false
      else if decide (k < 48) then
        let j := k - 24
        decide (iv = iu) && (decide (jv = j) || decide (jv = (j + 1) % 24))
      else
        let m := k - 48
        decide (iv = iu) && (decide (jv = 2 * m + 1) || decide (jv = (2 * m + 2) % 24))
    else
      let q := (u - 60 * Φ.numVars) / 494
      clauseNeighborBool Φ q iv jv

private lemma nonCodeNeighborBool_eq_true_iff (Φ : ThreeSATInstance)
    (u v : Fin (twoRegularNumVerts Φ)) :
    nonCodeNeighborBool Φ u.1 v.1 = true ↔ v ∈ nonCodeNeighborFinset Φ u := by
  by_cases hv : v ∈ twoRegularCode Φ
  · have hv_bool : twoRegularCodeBool Φ v.1 = true :=
      (twoRegularCodeBool_eq_true_iff Φ v).mpr hv
    rcases mem_twoRegularCode_iff_exists.mp hv with ⟨iv, jv, rfl⟩
    have hiv_div : (varCycleVert Φ iv jv).1 / 60 = iv.1 := by rw [val_varCycleVert]; omega
    have hjv_mod : (varCycleVert Φ iv jv).1 % 60 = jv.1 := by rw [val_varCycleVert]; omega
    dsimp only [nonCodeNeighborBool]
    rw [hv_bool, Bool.true_and, hiv_div, hjv_mod]
    rcases eq_var_or_clause_vert Φ u with
      ⟨iu, j, rfl⟩ | ⟨iu, j, rfl⟩ | ⟨iu, m, rfl⟩ | ⟨q, w, rfl⟩
    · have h1 : (varCycleVert Φ iu j).1 < 60 * Φ.numVars := by rw [val_varCycleVert]; omega
      have h2 : (varCycleVert Φ iu j).1 % 60 < 24 := by rw [val_varCycleVert]; omega
      simp [h1, h2]
    · have h1 : (varBVert Φ iu j).1 < 60 * Φ.numVars := by rw [val_varBVert]; omega
      have h2 : ¬ ((varBVert Φ iu j).1 % 60 < 24) := by rw [val_varBVert]; omega
      have h3 : (varBVert Φ iu j).1 % 60 < 48 := by rw [val_varBVert]; omega
      have hdiv : (varBVert Φ iu j).1 / 60 = iu.1 := by rw [val_varBVert]; omega
      have hsub : (varBVert Φ iu j).1 % 60 - 24 = j.1 := by rw [val_varBVert]; omega
      rw [nonCodeNeighborFinset_varBVert, Finset.mem_insert, Finset.mem_singleton,
        varCycleVert_inj, varCycleVert_inj]
      simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3, ↓reduceIte,
        Bool.false_eq_true, hdiv, hsub, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Fin.ext_iff]
      change (iv.1 = iu.1 ∧ (jv.1 = j.1 ∨ jv.1 = (j.1 + 1) % 24)) ↔
        (iv.1 = iu.1 ∧ jv.1 = j.1) ∨ (iv.1 = iu.1 ∧ jv.1 = (j.1 + 1) % 24)
      exact and_or_left
    · have h1 : (varBPrimeVert Φ iu m).1 < 60 * Φ.numVars := by rw [val_varBPrimeVert]; omega
      have h2 : ¬ ((varBPrimeVert Φ iu m).1 % 60 < 24) := by rw [val_varBPrimeVert]; omega
      have h3 : ¬ ((varBPrimeVert Φ iu m).1 % 60 < 48) := by rw [val_varBPrimeVert]; omega
      have hdiv : (varBPrimeVert Φ iu m).1 / 60 = iu.1 := by rw [val_varBPrimeVert]; omega
      have hsub : (varBPrimeVert Φ iu m).1 % 60 - 48 = m.1 := by rw [val_varBPrimeVert]; omega
      have hfst : (bPrimeFst m).1 = 2 * m.1 + 1 := rfl
      have hsnd : (bPrimeSnd m).1 = (2 * m.1 + 2) % 24 := rfl
      rw [nonCodeNeighborFinset_varBPrimeVert, Finset.mem_insert, Finset.mem_singleton,
        varCycleVert_inj, varCycleVert_inj]
      simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_false h3, ↓reduceIte,
        Bool.false_eq_true, hdiv, hsub, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Fin.ext_iff, hfst, hsnd]
      exact and_or_left
    · have h1 : ¬ ((clauseZVert Φ q w).1 < 60 * Φ.numVars) := by rw [val_clauseZVert]; omega
      have hq : ((clauseZVert Φ q w).1 - 60 * Φ.numVars) / 494 = q.1 := by
        rw [val_clauseZVert]; omega
      simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, hq,
        nonCodeNeighborFinset_clauseZVert, clauseNeighborBool_eq_true_iff]
  · have hv_bool : twoRegularCodeBool Φ v.1 = false :=
      Bool.eq_false_iff.mpr fun h ↦ hv ((twoRegularCodeBool_eq_true_iff Φ v).mp h)
    have hnot : v ∉ nonCodeNeighborFinset Φ u :=
      fun h ↦ hv (nonCodeNeighborFinset_subset_twoRegularCode Φ u h)
    simp [nonCodeNeighborBool, hv_bool, hnot]

private def twoRegularAdjBool (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  codeCycleAdjBool Φ u v || nonCodeNeighborBool Φ u v || nonCodeNeighborBool Φ v u
private lemma twoRegularAdjBool_eq_true_iff (Φ : ThreeSATInstance)
    (u v : Fin (twoRegularNumVerts Φ)) :
    twoRegularAdjBool Φ u.1 v.1 = true ↔ (twoRegularGraph Φ).Adj u v := by
  simp only [twoRegularAdjBool, Bool.or_eq_true, codeCycleAdjBool_eq_true_iff,
    nonCodeNeighborBool_eq_true_iff, or_assoc]; rfl
private lemma computableInPolyTime_twoRegularNumVerts :
    ComputableInPolyTime encodeThreeSAT unaryUnit twoRegularNumVerts :=
  padd (pmul (pconst 60) computableInPolyTime_numVars_threeSAT)
    (pmul (pconst 494) computableInPolyTime_numClauses_threeSAT)
private lemma computableInPolyTime_twoRegularCodeBool :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ twoRegularCodeBool p.1 p.2) :=
  (plt psnd (pmul (pconst 60) (pfst.comp computableInPolyTime_numVars_threeSAT))).and
    (plt (pmod psnd (pconst 60)) (pconst 24))

private lemma computableInPolyTime_codeCycleAdjBool :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit) encodeBool
      (fun q ↦ codeCycleAdjBool q.1.1 q.1.2 q.2) := by
  let enc2 := encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
  have hΦ : ComputableInPolyTime enc2 encodeThreeSAT (fun q ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
  have hcu := (hΦ.prodMk hu).comp computableInPolyTime_twoRegularCodeBool
  have hcv := (hΦ.prodMk hv).comp computableInPolyTime_twoRegularCodeBool
  have hdiv := peq (pdiv hu (pconst 60)) (pdiv hv (pconst 60))
  have humod := pmod hu (pconst 60); have hvmod := pmod hv (pconst 60)
  have hnext := peq hvmod (pmod (padd humod (pconst 1)) (pconst 24))
  have hprev := peq hvmod (pmod (padd humod (pconst 23)) (pconst 24))
  exact ((hcu.and hcv).and hdiv).and (hnext.or hprev)

private lemma computableInPolyTime_occRankNat :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit) unaryUnit
      (fun p ↦ occRankNat p.1.1 p.1.2 p.2) := by
  let enc2 := encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hq : ComputableInPolyTime enc2 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hv : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hΦq' : ComputableInPolyTime enc3 (encodeProdList encodeThreeSAT unaryUnit)
      (fun r ↦ (r.1.1.1, r.2)) := ((pfst.comp pfst).comp pfst).prodMk psnd
  have h1 := hΦq'.comp computableInPolyTime_clauseLit1Var
  have h2 := hΦq'.comp computableInPolyTime_clauseLit2Var
  have h3 := hΦq'.comp computableInPolyTime_clauseLit3Var
  exact hq.count_lt (((peq h1 hv).or (peq h2 hv)).or (peq h3 hv))

private lemma computableInPolyTime_clauseNeighborBool :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit) unaryUnit)
      encodeBool
      (fun r ↦ clauseNeighborBool r.1.1.1 r.1.1.2 r.1.2 r.2) := by
  let enc3 := encodeProdList
    (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit) unaryUnit
  have hΦq : ComputableInPolyTime enc3 (encodeProdList encodeThreeSAT unaryUnit)
      (fun r ↦ (r.1.1.1, r.1.1.2)) := pfst.comp pfst
  have hiv : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hjv3 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.2 / 3) := pdiv psnd (pconst 3)
  have hlit {fVar : ThreeSATInstance × ℕ → ℕ} {fPol : ThreeSATInstance × ℕ → Bool}
      (hVar : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit fVar)
      (hPol : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool fPol) :
      ComputableInPolyTime enc3 encodeBool
        (fun r ↦ memLitBlockBool r.1.1.1 r.1.1.2 (fVar (r.1.1.1, r.1.1.2))
          (fPol (r.1.1.1, r.1.1.2)) r.1.2 r.2) := by
    have hv := hΦq.comp hVar; have hp := hΦq.comp hPol
    have hocc := (hΦq.prodMk hv).comp computableInPolyTime_occRankNat
    have hblk := padd (pmul (pconst 2) (pmod hocc (pconst 4)))
      (ComputableInPolyTime.ite hp (pconst 0) (pconst 1))
    exact (peq hiv hv).and (peq hjv3 hblk)
  exact ((hlit computableInPolyTime_clauseLit1Var computableInPolyTime_clauseLit1Pol).or
    (hlit computableInPolyTime_clauseLit2Var computableInPolyTime_clauseLit2Pol)).or
    (hlit computableInPolyTime_clauseLit3Var computableInPolyTime_clauseLit3Pol)

private lemma computableInPolyTime_nonCodeNeighborBool :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit) encodeBool
      (fun q ↦ nonCodeNeighborBool q.1.1 q.1.2 q.2) := by
  let enc2 := encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
  have hΦ : ComputableInPolyTime enc2 encodeThreeSAT (fun q ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
  have hcv := (hΦ.prodMk hv).comp computableInPolyTime_twoRegularCodeBool
  have hiv := pdiv hv (pconst 60); have hjv := pmod hv (pconst 60)
  have hiu := pdiv hu (pconst 60); have hk := pmod hu (pconst 60)
  have h60r := pmul (pconst 60) (hΦ.comp computableInPolyTime_numVars_threeSAT)
  have hj := psub hk (pconst 24); have hm := psub hk (pconst 48)
  have hB := (peq hiv hiu).and
    ((peq hjv hj).or (peq hjv (pmod (padd hj (pconst 1)) (pconst 24))))
  have hBP := (peq hiv hiu).and
    ((peq hjv (padd (pmul (pconst 2) hm) (pconst 1))).or
      (peq hjv (pmod (padd (pmul (pconst 2) hm) (pconst 2)) (pconst 24))))
  have hvarBranch := ComputableInPolyTime.ite (plt hk (pconst 24)) (pconst false)
    (ComputableInPolyTime.ite (plt hk (pconst 48)) hB hBP)
  have hqIdx := pdiv (psub hu h60r) (pconst 494)
  have hclBranch := (((hΦ.prodMk hqIdx).prodMk hiv).prodMk hjv).comp
    computableInPolyTime_clauseNeighborBool
  exact hcv.and (ComputableInPolyTime.ite (plt hu h60r) hvarBranch hclBranch)

private lemma computableInPolyTime_twoRegularAdjBool :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit) encodeBool
      (fun q ↦ twoRegularAdjBool q.1.1 q.1.2 q.2) := by
  let enc2 := encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
  have hswap : ComputableInPolyTime enc2 enc2 (fun q ↦ ((q.1.1, q.2), q.1.2)) :=
    ((pfst.comp pfst).prodMk psnd).prodMk (pfst.comp psnd)
  exact (computableInPolyTime_codeCycleAdjBool.or computableInPolyTime_nonCodeNeighborBool).or
    (hswap.comp computableInPolyTime_nonCodeNeighborBool)

/-- The reduction graph construction `twoRegularIdCodeOf : ThreeSATInstance → IdCodeInstance` is
computable in polynomial time. -/
theorem computableInPolyTime_twoRegularIdCodeOf :
    ComputableInPolyTime encodeThreeSAT encodeIdCodeInstance twoRegularIdCodeOf := by
  classical
  let enc1 := encodeProdList encodeThreeSAT unaryUnit
  have hN := computableInPolyTime_twoRegularNumVerts
  have hrow : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ (List.range (twoRegularNumVerts p.1)).map
        (fun v ↦ twoRegularAdjBool p.1 p.2 v)) :=
    (pfst.comp hN).build_bool_list computableInPolyTime_twoRegularAdjBool
  have hmat : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ (List.range (twoRegularNumVerts Φ)).flatMap fun u ↦
        (List.range (twoRegularNumVerts Φ)).map fun v ↦ twoRegularAdjBool Φ u v) :=
    hN.build_flatMap_bool hrow
  have hcode : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ (List.range (twoRegularNumVerts Φ)).map fun u ↦ twoRegularCodeBool Φ u) :=
    hN.build_bool_list computableInPolyTime_twoRegularCodeBool
  rcases computableInPolyTime_iff.mp (hmat.prodMk hcode) with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun Φ ↦ ?_ }⟩
  have hout := M.outputsFun Φ
  have hmap : List.range (twoRegularNumVerts Φ) =
      (List.finRange (twoRegularNumVerts Φ)).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have heq : encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
      ((List.range (twoRegularNumVerts Φ)).flatMap (fun u ↦
        (List.range (twoRegularNumVerts Φ)).map (fun v ↦ twoRegularAdjBool Φ u v)),
       (List.range (twoRegularNumVerts Φ)).map (fun u ↦ twoRegularCodeBool Φ u)) =
      encodeIdCodeInstance (twoRegularIdCodeOf Φ) := by
    rw [encodeIdCodeInstance_apply, encodeProdList_apply]; dsimp only [id_eq]; congr 2
    · rw [SimpleGraph.encodeFinGraph_def]
      change (List.range (twoRegularNumVerts Φ)).flatMap (fun u ↦
        (List.range (twoRegularNumVerts Φ)).map (fun v ↦ twoRegularAdjBool Φ u v)) =
        (List.finRange (twoRegularNumVerts Φ)).flatMap (fun u ↦
          (List.finRange (twoRegularNumVerts Φ)).map fun v ↦
            decide ((twoRegularGraph Φ).Adj u v))
      rw [hmap, List.flatMap_map]
      refine List.flatMap_congr fun u _ ↦ ?_
      rw [List.map_map]; refine List.map_congr_left fun v _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact twoRegularAdjBool_eq_true_iff Φ u v
    · change (List.range (twoRegularNumVerts Φ)).map (fun u ↦ twoRegularCodeBool Φ u) =
        (List.finRange (twoRegularNumVerts Φ)).map fun u ↦ decide (u ∈ twoRegularCode Φ)
      rw [hmap, List.map_map]; refine List.map_congr_left fun u _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact twoRegularCodeBool_eq_true_iff Φ u
  rwa [heq] at hout

/-- Total polynomial-time reduction from $(3,4)$-SAT (`threeFourSATLanguage`) to
$\mathcal{F}_2$-\textsc{Id-Code} (`regularIdCodeLanguage 2`), mapping valid $(3,4)$-SAT instances
`Φ` to `twoRegularIdCodeOf Φ` and non-$(3,4)$-SAT instances to the fixed unsatisfiable $(3,4)$-SAT
gadget `twoRegularIdCodeOf unsatWitnessThreeFourSAT`. -/
def threeFourSATToTwoRegular (Φ : ThreeSATInstance) : IdCodeInstance :=
  if decide (IsThreeFourSAT Φ) then
    if decide (Φ.numVars = 0) then twoRegularIdCodeOf satWitnessThreeFourSAT
    else twoRegularIdCodeOf Φ
  else twoRegularIdCodeOf unsatWitnessThreeFourSAT
/-- Definitional unfolding of `threeFourSATToTwoRegular`. -/
lemma threeFourSATToTwoRegular_def (Φ : ThreeSATInstance) :
    threeFourSATToTwoRegular Φ =
      (if decide (IsThreeFourSAT Φ) then
        if decide (Φ.numVars = 0) then twoRegularIdCodeOf satWitnessThreeFourSAT
        else twoRegularIdCodeOf Φ
       else twoRegularIdCodeOf unsatWitnessThreeFourSAT) := rfl

/-- For every 3-SAT instance `Φ`, the code-induced subgraph of `threeFourSATToTwoRegular Φ` is
$2$-regular. -/
theorem isCodeRegularOfDegree_threeFourSATToTwoRegular (Φ : ThreeSATInstance) :
    (threeFourSATToTwoRegular Φ).IsCodeRegularOfDegree 2 := by
  unfold threeFourSATToTwoRegular; split_ifs <;> exact isCodeRegularOfDegree_twoRegularIdCodeOf _

private lemma threeFourSATToTwoRegular_eq_sat {Φ : ThreeSATInstance}
    (hΦ : IsThreeFourSAT Φ) (h0 : Φ.numVars = 0) :
    threeFourSATToTwoRegular Φ = twoRegularIdCodeOf satWitnessThreeFourSAT := by
  rw [threeFourSATToTwoRegular_def, ite_eq_left (decide_eq_true hΦ),
    ite_eq_left (decide_eq_true h0)]

private lemma threeFourSATToTwoRegular_eq_self {Φ : ThreeSATInstance}
    (hΦ : IsThreeFourSAT Φ) (h0 : Φ.numVars ≠ 0) :
    threeFourSATToTwoRegular Φ = twoRegularIdCodeOf Φ := by
  rw [threeFourSATToTwoRegular_def, ite_eq_left (decide_eq_true hΦ),
    ite_eq_right (by rw [decide_eq_false h0]; decide)]

private lemma threeFourSATToTwoRegular_eq_unsat {Φ : ThreeSATInstance}
    (hΦ : ¬IsThreeFourSAT Φ) :
    threeFourSATToTwoRegular Φ = twoRegularIdCodeOf unsatWitnessThreeFourSAT := by
  rw [threeFourSATToTwoRegular_def, ite_eq_right (by rw [decide_eq_false hΦ]; decide)]

/-- For every 3-SAT instance `Φ`, the code-induced subgraph of `threeFourSATToTwoRegular Φ` is
bipartite. -/
theorem isBipartite_codeSubgraph_threeFourSATToTwoRegular (Φ : ThreeSATInstance) :
    (threeFourSATToTwoRegular Φ).codeSubgraph.IsBipartite := by
  by_cases hΦ : IsThreeFourSAT Φ
  · by_cases h0 : Φ.numVars = 0
    · rw [threeFourSATToTwoRegular_eq_sat hΦ h0]
      exact isBipartite_codeSubgraph_twoRegularIdCodeOf _
    · rw [threeFourSATToTwoRegular_eq_self hΦ h0]
      exact isBipartite_codeSubgraph_twoRegularIdCodeOf _
  · rw [threeFourSATToTwoRegular_eq_unsat hΦ]
    exact isBipartite_codeSubgraph_twoRegularIdCodeOf _

/-- For every 3-SAT instance `Φ`, the designated code of `threeFourSATToTwoRegular Φ` has even
cardinality. -/
theorem even_card_code_threeFourSATToTwoRegular (Φ : ThreeSATInstance) :
    Even (threeFourSATToTwoRegular Φ).code.card := by
  by_cases hΦ : IsThreeFourSAT Φ
  · by_cases h0 : Φ.numVars = 0
    · rw [threeFourSATToTwoRegular_eq_sat hΦ h0]
      exact even_card_code_twoRegularIdCodeOf _
    · rw [threeFourSATToTwoRegular_eq_self hΦ h0]
      exact even_card_code_twoRegularIdCodeOf _
  · rw [threeFourSATToTwoRegular_eq_unsat hΦ]
    exact even_card_code_twoRegularIdCodeOf _

/-- For every 3-SAT instance `Φ`, the designated code of `threeFourSATToTwoRegular Φ` is non-empty
(`IsCode`). -/
theorem isCode_threeFourSATToTwoRegular (Φ : ThreeSATInstance) :
    IsCode (threeFourSATToTwoRegular Φ).codeSet := by
  by_cases hΦ : IsThreeFourSAT Φ
  · by_cases h0 : Φ.numVars = 0
    · rw [threeFourSATToTwoRegular_eq_sat hΦ h0]
      exact isCode_twoRegularIdCodeOf satWitnessThreeFourSAT_numVars_pos
    · rw [threeFourSATToTwoRegular_eq_self hΦ h0]
      exact isCode_twoRegularIdCodeOf (Nat.pos_of_ne_zero h0)
  · rw [threeFourSATToTwoRegular_eq_unsat hΦ]
    exact isCode_twoRegularIdCodeOf unsatWitnessThreeFourSAT_numVars_pos

private lemma isSatisfiable_of_numVars_eq_zero {Φ : ThreeSATInstance} (h0 : Φ.numVars = 0) :
    Φ.IsSatisfiable := by
  rw [ThreeSATInstance.isSatisfiable_iff]
  refine ⟨fun v ↦ Fin.elim0 ⟨v.1, h0 ▸ v.2⟩, fun c _ ↦ Fin.elim0 ⟨c.1.1.1, h0 ▸ c.1.1.2⟩⟩

/-- `threeFourSATToTwoRegular Φ` admits an oriented identifying code if and only if
`Φ ∈ threeFourSATLanguage`. -/
theorem threeFourSATToTwoRegular_isOrientedIdCode_iff (Φ : ThreeSATInstance) :
    (threeFourSATToTwoRegular Φ).IsOrientedIdCode ↔ Φ ∈ threeFourSATLanguage := by
  rw [mem_threeFourSATLanguage_iff]
  by_cases hΦ : IsThreeFourSAT Φ
  · by_cases h0 : Φ.numVars = 0
    · rw [threeFourSATToTwoRegular_eq_sat hΦ h0,
        isOrientedIdCode_twoRegularIdCodeOf_iff isThreeFourSAT_satWitnessThreeFourSAT]
      exact ⟨fun _ ↦ ⟨hΦ, isSatisfiable_of_numVars_eq_zero h0⟩,
        fun _ ↦ satWitnessThreeFourSAT_isSatisfiable⟩
    · rw [threeFourSATToTwoRegular_eq_self hΦ h0, isOrientedIdCode_twoRegularIdCodeOf_iff hΦ]
      exact ⟨fun h ↦ ⟨hΦ, h⟩, And.right⟩
  · rw [threeFourSATToTwoRegular_eq_unsat hΦ,
      isOrientedIdCode_twoRegularIdCodeOf_iff isThreeFourSAT_unsatWitnessThreeFourSAT]
    exact ⟨fun h ↦ (unsatWitnessThreeFourSAT_not_isSatisfiable h).elim,
      fun ⟨h, _⟩ ↦ (hΦ h).elim⟩

/-- `threeFourSATToTwoRegular Φ` belongs to `regularIdCodeLanguage 2` if and only if
`Φ ∈ threeFourSATLanguage`. -/
theorem threeFourSATToTwoRegular_mem_regularIdCodeLanguage_two_iff (Φ : ThreeSATInstance) :
    threeFourSATToTwoRegular Φ ∈ regularIdCodeLanguage 2 ↔ Φ ∈ threeFourSATLanguage := by
  rw [mem_regularIdCodeLanguage_iff, threeFourSATToTwoRegular_isOrientedIdCode_iff]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨isCode_threeFourSATToTwoRegular Φ,
      isCodeRegularOfDegree_threeFourSATToTwoRegular Φ, h⟩⟩

/-- `threeFourSATToTwoRegular` is computable in polynomial time. -/
theorem computableInPolyTime_threeFourSATToTwoRegular :
    ComputableInPolyTime encodeThreeSAT encodeIdCodeInstance threeFourSATToTwoRegular :=
  ComputableInPolyTime.ite computableInPolyTime_isThreeFourSAT
    (ComputableInPolyTime.ite (peq computableInPolyTime_numVars_threeSAT (pconst 0))
      (pconst (twoRegularIdCodeOf satWitnessThreeFourSAT))
      computableInPolyTime_twoRegularIdCodeOf)
    (pconst (twoRegularIdCodeOf unsatWitnessThreeFourSAT))

/-- Polynomial-time many-one reduction from $(3,4)$-SAT (`threeFourSATLanguage`) to
$\mathcal{F}_2$-\textsc{Id-Code} (`regularIdCodeLanguage 2`). -/
theorem polyTimeManyOneReducible_threeFourSAT_regularTwo :
    PolyTimeManyOneReducible encodeThreeSAT encodeIdCodeInstance
      threeFourSATLanguage (regularIdCodeLanguage 2) :=
  polyTimeManyOneReducible_iff.mpr ⟨threeFourSATToTwoRegular,
    computableInPolyTime_threeFourSATToTwoRegular,
    fun Φ ↦ (threeFourSATToTwoRegular_mem_regularIdCodeLanguage_two_iff Φ).symm⟩

/-- Polynomial-time many-one reduction from canonical 3-SAT (`threeSATLanguage`) to
$\mathcal{F}_2$-\textsc{Id-Code} (`regularIdCodeLanguage 2`). -/
theorem polyTimeManyOneReducible_threeSAT_regularTwo :
    PolyTimeManyOneReducible encodeThreeSAT encodeIdCodeInstance
      threeSATLanguage (regularIdCodeLanguage 2) :=
  polyTimeManyOneReducible_threeSAT_threeFourSAT.trans
    polyTimeManyOneReducible_threeFourSAT_regularTwo

/-- **$\mathrm{NP}$-Hardness of $\mathcal{F}_2$-\textsc{Id-Code}**: The oriented identifying code
problem on instances whose code-induced subgraph $G[C]$ is $2$-regular (`regularIdCodeLanguage 2`)
is $\mathrm{NP}$-hard. -/
theorem regularIdCodeLanguage_two_isNPHard :
    IsNPHard encodeIdCodeInstance (regularIdCodeLanguage 2) :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_regularTwo

/-- **$\mathrm{NP}$-Completeness of $\mathcal{F}_2$-\textsc{Id-Code}**: The oriented identifying
code problem on instances whose code-induced subgraph $G[C]$ is $2$-regular
(`regularIdCodeLanguage 2`) is $\mathrm{NP}$-complete. -/
theorem regularIdCodeLanguage_two_isNPComplete :
    IsNPComplete encodeIdCodeInstance (regularIdCodeLanguage 2) :=
  IsNPComplete.of_threeSAT_reducible (regularIdCodeLanguage_inNP 2)
    polyTimeManyOneReducible_threeSAT_regularTwo

/-! ### Section 2: $2$-Regular Bipartite Even-Code Graphs $\mathcal{B}_2$ -/

namespace IdCodeInstance

/-- Spanning graph on `Fin I.numVerts` retaining only edges of `I.graph` with both endpoints in
`I.code` (isomorphic to `I.codeSubgraph` together with isolated non-codeword vertices). -/
def codeSpanningGraph (I : IdCodeInstance) : SimpleGraph (Fin I.numVerts) where
  Adj u v := u ∈ I.code ∧ v ∈ I.code ∧ I.graph.Adj u v
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun u ⟨_, _, hadj⟩ ↦ I.graph.loopless.irrefl u hadj⟩
/-- Adjacency characterization for `IdCodeInstance.codeSpanningGraph`. -/
@[simp, grind =] theorem codeSpanningGraph_adj (I : IdCodeInstance) (u v : Fin I.numVerts) :
    I.codeSpanningGraph.Adj u v ↔ u ∈ I.code ∧ v ∈ I.code ∧ I.graph.Adj u v := Iff.rfl
/-- The `SimpleGraph.FinGraph` pair `⟨I.numVerts, I.codeSpanningGraph⟩`. -/
def codeSpanningFinGraph (I : IdCodeInstance) : SimpleGraph.FinGraph :=
  ⟨I.numVerts, I.codeSpanningGraph⟩
/-- Definitional unfolding of `IdCodeInstance.codeSpanningFinGraph`. -/
lemma codeSpanningFinGraph_def (I : IdCodeInstance) :
    I.codeSpanningFinGraph = ⟨I.numVerts, I.codeSpanningGraph⟩ := rfl
/-- First projection of `I.codeSpanningFinGraph`. -/
@[simp, grind =] theorem codeSpanningFinGraph_fst (I : IdCodeInstance) :
    I.codeSpanningFinGraph.1 = I.numVerts := rfl
/-- Second projection of `I.codeSpanningFinGraph`. -/
@[simp, grind =] theorem codeSpanningFinGraph_snd (I : IdCodeInstance) :
    I.codeSpanningFinGraph.2 = I.codeSpanningGraph := rfl

end IdCodeInstance

/-- The code-induced subgraph `I.codeSubgraph` is bipartite if and only if the spanning graph
`I.codeSpanningFinGraph.2` on `Fin I.numVerts` is bipartite. -/
theorem isBipartite_codeSubgraph_iff_codeSpanningFinGraph (I : IdCodeInstance) :
    I.codeSubgraph.IsBipartite ↔ I.codeSpanningFinGraph.2.IsBipartite := by
  constructor
  · rintro ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun u : Fin I.numVerts ↦ if hu : u ∈ I.code then c ⟨u, hu⟩ else 0) ?_⟩
    rintro u v ⟨hu, hv, hadj⟩; simp only [hu, hv, ↓reduceDIte]; exact c.valid hadj
  · rintro ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk (fun u : I.code ↦ c u.1) ?_⟩
    intro u v hadj; exact c.valid ⟨u.2, v.2, hadj⟩

/-- Constructing `IdCodeInstance.codeSpanningFinGraph` is computable in polynomial time. -/
theorem computableInPolyTime_codeSpanningFinGraph :
    ComputableInPolyTime encodeIdCodeInstance SimpleGraph.encodeFinGraph
      IdCodeInstance.codeSpanningFinGraph := by
  classical
  let enc1 := encodeProdList encodeIdCodeInstance unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hN := computableInPolyTime_numVerts
  have hcodeU : ComputableInPolyTime enc2 encodeBool (fun q ↦ instanceCodeBit q.1.1 q.1.2) :=
    pfst.comp computableInPolyTime_codeBit
  have hcodeV : ComputableInPolyTime enc2 encodeBool (fun q ↦ instanceCodeBit q.1.1 q.2) :=
    ((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_codeBit
  have hbit : ComputableInPolyTime enc2 encodeBool
      (fun q ↦ instanceCodeBit q.1.1 q.1.2 && instanceCodeBit q.1.1 q.2 &&
        instanceAdjBit q.1.1 q.1.2 q.2) :=
    (hcodeU.and hcodeV).and computableInPolyTime_adjBit
  have hrow : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ (List.range p.1.numVerts).map fun v ↦
        instanceCodeBit p.1 p.2 && instanceCodeBit p.1 v && instanceAdjBit p.1 p.2 v) :=
    (pfst.comp hN).build_bool_list hbit
  have hmat : ComputableInPolyTime encodeIdCodeInstance (id : List Bool → List Bool)
      (fun I ↦ (List.range I.numVerts).flatMap fun u ↦
        (List.range I.numVerts).map fun v ↦
          instanceCodeBit I u && instanceCodeBit I v && instanceAdjBit I u v) :=
    hN.build_flatMap_bool hrow
  rcases computableInPolyTime_iff.mp hmat with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have hmap : List.range I.numVerts = (List.finRange I.numVerts).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have heq : (List.range I.numVerts).flatMap (fun u ↦
      (List.range I.numVerts).map (fun v ↦
        instanceCodeBit I u && instanceCodeBit I v && instanceAdjBit I u v)) =
      SimpleGraph.encodeFinGraph I.codeSpanningFinGraph := by
    rw [SimpleGraph.encodeFinGraph_def, IdCodeInstance.codeSpanningFinGraph_def,
      hmap, List.flatMap_map]
    refine List.flatMap_congr fun u _ ↦ ?_
    rw [List.map_map]; refine List.map_congr_left fun v _ ↦ ?_
    dsimp only [Function.comp_apply]; rw [Bool.eq_iff_iff]
    simp [Bool.and_eq_true, instanceCodeBit_eq_true_iff I u.2, instanceCodeBit_eq_true_iff I v.2,
      instanceAdjBit_eq_true_iff I u.2 v.2, and_assoc]
  rwa [heq] at hout

/-- Deciding whether `I.codeSubgraph` is bipartite is computable in polynomial time. -/
theorem computableInPolyTime_isCodeBipartite :
    ComputableInPolyTime encodeIdCodeInstance encodeBool
      (fun I ↦ isBipartiteFinGraphDecider I.codeSpanningFinGraph) :=
  computableInPolyTime_codeSpanningFinGraph.comp computableInPolyTime_isBipartiteFinGraph

/-- The set `{I : IdCodeInstance | I.codeSubgraph.IsBipartite}` belongs to
`InP encodeIdCodeInstance`. -/
theorem inP_isCodeBipartite :
    InP encodeIdCodeInstance {I : IdCodeInstance | I.codeSubgraph.IsBipartite} :=
  inP_iff.mpr ⟨fun I ↦ isBipartiteFinGraphDecider I.codeSpanningFinGraph,
    fun I ↦ (isBipartite_codeSubgraph_iff_codeSpanningFinGraph I).trans
      (isBipartiteFinGraphDecider_eq_true_iff I.codeSpanningFinGraph).symm,
    computableInPolyTime_isCodeBipartite⟩

private lemma codeCard_eq_range_filter (I : IdCodeInstance) :
    I.code.card = ((List.range I.numVerts).filter (fun u ↦ instanceCodeBit I u)).length := by
  have hmap : List.range I.numVerts = (List.finRange I.numVerts).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have hflt : ((List.range I.numVerts).filter fun u ↦ instanceCodeBit I u) =
      ((List.finRange I.numVerts).filter fun u : Fin I.numVerts ↦ decide (u ∈ I.code)).map
        Fin.val := by
    rw [hmap, List.filter_map]; congr 1
    exact List.filter_congr fun u _ ↦ instanceCodeBit_eq_decide I u.2
  rw [hflt, List.length_map]
  have hnodup : ((List.finRange I.numVerts).filter fun u : Fin I.numVerts ↦
      decide (u ∈ I.code)).Nodup := (List.nodup_finRange I.numVerts).filter _
  rw [← List.toFinset_card_of_nodup hnodup]; congr 1; ext u; simp

/-- Computing the code cardinality `I.code.card` in unary is polynomial-time computable. -/
theorem computableInPolyTime_codeCard :
    ComputableInPolyTime encodeIdCodeInstance unaryUnit (fun I ↦ I.code.card) :=
  (computableInPolyTime_numVerts.count_lt computableInPolyTime_codeBit).of_eq fun I ↦
    (codeCard_eq_range_filter I).symm
/-- Deciding whether `I.code.card` is even (`decide (I.code.card % 2 = 0)`) is computable in
polynomial time. -/
theorem computableInPolyTime_evenCodeCard :
    ComputableInPolyTime encodeIdCodeInstance encodeBool (fun I ↦ decide (I.code.card % 2 = 0)) :=
  peq (pmod computableInPolyTime_codeCard (pconst 2)) (pconst 0)
/-- The set `{I : IdCodeInstance | Even I.code.card}` belongs to `InP encodeIdCodeInstance`. -/
theorem inP_evenCodeCard :
    InP encodeIdCodeInstance {I : IdCodeInstance | Even I.code.card} :=
  inP_iff.mpr ⟨fun I ↦ decide (I.code.card % 2 = 0),
    fun _ ↦ by simp [Nat.even_iff], computableInPolyTime_evenCodeCard⟩

/-- The $\mathcal{B}_2$ family predicate: instances `(G, C)` whose code-induced subgraph $G[C]$ is
$2$-regular, bipartite, and has an even number of vertices (`Even I.code.card`). -/
def IsCodeTwoRegularBipartiteEven (I : IdCodeInstance) : Prop :=
  I.IsCodeRegularOfDegree 2 ∧ I.codeSubgraph.IsBipartite ∧ Even I.code.card
/-- Definitional unfolding of `IsCodeTwoRegularBipartiteEven`. -/
lemma isCodeTwoRegularBipartiteEven_def (I : IdCodeInstance) :
    IsCodeTwoRegularBipartiteEven I =
      (I.IsCodeRegularOfDegree 2 ∧ I.codeSubgraph.IsBipartite ∧ Even I.code.card) := rfl
/-- Equivalence characterization of `IsCodeTwoRegularBipartiteEven`. -/
@[simp, grind =] theorem isCodeTwoRegularBipartiteEven_iff {I : IdCodeInstance} :
    IsCodeTwoRegularBipartiteEven I ↔
      I.IsCodeRegularOfDegree 2 ∧ I.codeSubgraph.IsBipartite ∧ Even I.code.card := Iff.rfl

/-- The $\mathcal{B}_2$-\textsc{Id-Code} decision language of instances `(G, C)` whose code-induced
subgraph $G[C]$ is $2$-regular, bipartite, and of even order, and for which `C` is an oriented
identifying code of `G`. -/
def bipartiteTwoRegularEvenIdCodeLanguage : Set IdCodeInstance :=
  fIdCodeLanguage IsCodeTwoRegularBipartiteEven
/-- Definitional unfolding of `bipartiteTwoRegularEvenIdCodeLanguage`. -/
lemma bipartiteTwoRegularEvenIdCodeLanguage_def :
    bipartiteTwoRegularEvenIdCodeLanguage = fIdCodeLanguage IsCodeTwoRegularBipartiteEven := rfl
/-- Membership characterization for `bipartiteTwoRegularEvenIdCodeLanguage`. -/
@[simp, grind =] theorem mem_bipartiteTwoRegularEvenIdCodeLanguage_iff {I : IdCodeInstance} :
    I ∈ bipartiteTwoRegularEvenIdCodeLanguage ↔
      IsCode I.codeSet ∧ IsCodeTwoRegularBipartiteEven I ∧ I.IsOrientedIdCode := Iff.rfl

/-- Boolean decider for `IsCodeTwoRegularBipartiteEven`. -/
noncomputable def isCodeTwoRegularBipartiteEvenDecider (I : IdCodeInstance) : Bool :=
  isCodeRegularOfDegreeDecider 2 I &&
    isBipartiteFinGraphDecider I.codeSpanningFinGraph &&
    decide (I.code.card % 2 = 0)
/-- `isCodeTwoRegularBipartiteEvenDecider I = true` iff `IsCodeTwoRegularBipartiteEven I`. -/
@[simp, grind =] theorem isCodeTwoRegularBipartiteEvenDecider_eq_true_iff (I : IdCodeInstance) :
    isCodeTwoRegularBipartiteEvenDecider I = true ↔ IsCodeTwoRegularBipartiteEven I := by
  simp only [isCodeTwoRegularBipartiteEvenDecider, Bool.and_eq_true,
    isCodeRegularOfDegreeDecider_eq_true_iff, isBipartiteFinGraphDecider_eq_true_iff,
    ← isBipartite_codeSubgraph_iff_codeSpanningFinGraph, decide_eq_true_eq, ← Nat.even_iff,
    isCodeTwoRegularBipartiteEven_iff, and_assoc]
/-- `isCodeTwoRegularBipartiteEvenDecider` is computable in polynomial time. -/
theorem computableInPolyTime_isCodeTwoRegularBipartiteEven :
    ComputableInPolyTime encodeIdCodeInstance encodeBool isCodeTwoRegularBipartiteEvenDecider :=
  ((computableInPolyTime_isCodeRegularOfDegree 2).and
    computableInPolyTime_isCodeBipartite).and computableInPolyTime_evenCodeCard
/-- The family property `{I | IsCodeTwoRegularBipartiteEven I}` belongs to
`InP encodeIdCodeInstance`. -/
theorem inP_isCodeTwoRegularBipartiteEven :
    InP encodeIdCodeInstance {I : IdCodeInstance | IsCodeTwoRegularBipartiteEven I} :=
  inP_iff.mpr ⟨isCodeTwoRegularBipartiteEvenDecider,
    fun I ↦ (isCodeTwoRegularBipartiteEvenDecider_eq_true_iff I).symm,
    computableInPolyTime_isCodeTwoRegularBipartiteEven⟩
/-- `bipartiteTwoRegularEvenIdCodeLanguage` belongs to `InNP encodeIdCodeInstance`. -/
theorem bipartiteTwoRegularEvenIdCodeLanguage_inNP :
    InNP encodeIdCodeInstance bipartiteTwoRegularEvenIdCodeLanguage :=
  fIdCodeLanguage_inNP_of_inP inP_isCodeTwoRegularBipartiteEven

/-- For every 3-SAT instance `Φ`, `twoRegularIdCodeOf Φ` satisfies
`IsCodeTwoRegularBipartiteEven`. -/
theorem isCodeTwoRegularBipartiteEven_twoRegularIdCodeOf (Φ : ThreeSATInstance) :
    IsCodeTwoRegularBipartiteEven (twoRegularIdCodeOf Φ) :=
  ⟨isCodeRegularOfDegree_twoRegularIdCodeOf Φ,
    isBipartite_codeSubgraph_twoRegularIdCodeOf Φ,
    even_card_code_twoRegularIdCodeOf Φ⟩
/-- For every 3-SAT instance `Φ`, `threeFourSATToTwoRegular Φ` satisfies
`IsCodeTwoRegularBipartiteEven`. -/
theorem isCodeTwoRegularBipartiteEven_threeFourSATToTwoRegular (Φ : ThreeSATInstance) :
    IsCodeTwoRegularBipartiteEven (threeFourSATToTwoRegular Φ) :=
  ⟨isCodeRegularOfDegree_threeFourSATToTwoRegular Φ,
    isBipartite_codeSubgraph_threeFourSATToTwoRegular Φ,
    even_card_code_threeFourSATToTwoRegular Φ⟩
/-- `threeFourSATToTwoRegular Φ` belongs to `bipartiteTwoRegularEvenIdCodeLanguage` if and only if
`Φ ∈ threeFourSATLanguage`. -/
theorem threeFourSATToTwoRegular_mem_bipartiteTwoRegularEven_iff (Φ : ThreeSATInstance) :
    threeFourSATToTwoRegular Φ ∈ bipartiteTwoRegularEvenIdCodeLanguage ↔
      Φ ∈ threeFourSATLanguage := by
  rw [mem_bipartiteTwoRegularEvenIdCodeLanguage_iff, threeFourSATToTwoRegular_isOrientedIdCode_iff]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨isCode_threeFourSATToTwoRegular Φ,
      isCodeTwoRegularBipartiteEven_threeFourSATToTwoRegular Φ, h⟩⟩
/-- Polynomial-time many-one reduction from $(3,4)$-SAT (`threeFourSATLanguage`) to
$\mathcal{B}_2$-\textsc{Id-Code} (`bipartiteTwoRegularEvenIdCodeLanguage`). -/
theorem polyTimeManyOneReducible_threeFourSAT_bipartiteTwoRegularEven :
    PolyTimeManyOneReducible encodeThreeSAT encodeIdCodeInstance
      threeFourSATLanguage bipartiteTwoRegularEvenIdCodeLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threeFourSATToTwoRegular,
    computableInPolyTime_threeFourSATToTwoRegular,
    fun Φ ↦ (threeFourSATToTwoRegular_mem_bipartiteTwoRegularEven_iff Φ).symm⟩
/-- Polynomial-time many-one reduction from canonical 3-SAT (`threeSATLanguage`) to
$\mathcal{B}_2$-\textsc{Id-Code} (`bipartiteTwoRegularEvenIdCodeLanguage`). -/
theorem polyTimeManyOneReducible_threeSAT_bipartiteTwoRegularEven :
    PolyTimeManyOneReducible encodeThreeSAT encodeIdCodeInstance
      threeSATLanguage bipartiteTwoRegularEvenIdCodeLanguage :=
  polyTimeManyOneReducible_threeSAT_threeFourSAT.trans
    polyTimeManyOneReducible_threeFourSAT_bipartiteTwoRegularEven
/-- **$\mathrm{NP}$-Hardness of $\mathcal{B}_2$-\textsc{Id-Code}**: The oriented identifying code
problem on instances whose code-induced subgraph $G[C]$ is $2$-regular, bipartite, and of even
order (`bipartiteTwoRegularEvenIdCodeLanguage`) is $\mathrm{NP}$-hard. -/
theorem bipartiteTwoRegularEvenIdCodeLanguage_isNPHard :
    IsNPHard encodeIdCodeInstance bipartiteTwoRegularEvenIdCodeLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_bipartiteTwoRegularEven
/-- **$\mathrm{NP}$-Completeness of $\mathcal{B}_2$-\textsc{Id-Code}**: The oriented identifying
code problem on instances whose code-induced subgraph $G[C]$ is $2$-regular, bipartite, and of even
order (`bipartiteTwoRegularEvenIdCodeLanguage`) is $\mathrm{NP}$-complete. -/
theorem bipartiteTwoRegularEvenIdCodeLanguage_isNPComplete :
    IsNPComplete encodeIdCodeInstance bipartiteTwoRegularEvenIdCodeLanguage :=
  IsNPComplete.of_threeSAT_reducible bipartiteTwoRegularEvenIdCodeLanguage_inNP
    polyTimeManyOneReducible_threeSAT_bipartiteTwoRegularEven

/-! ### Section 3: $\mathrm{NP}$-Completeness for $d \ge 3$ and All $d \ge 2$ -/

/-- Total polynomial-time degree-boosting map to $\mathcal{F}_d$-\textsc{Id-Code} ($d \ge 3$)
testing $2$-regularity and even code cardinality: applies `agentBoost d` when `I` is
code-$2$-regular with `Even I.code.card`, and falls back to the fixed negative instance
`agentBoost d (twoRegularIdCodeOf unsatWitnessThreeFourSAT)` otherwise. -/
noncomputable def bipartiteTwoRegularToDRegular (d : ℕ) (I : IdCodeInstance) : IdCodeInstance :=
  if hasNonemptyCodeDecider I && isCodeRegularOfDegreeDecider 2 I &&
      decide (I.code.card % 2 = 0) then
    agentBoost d I
  else agentBoost d (twoRegularIdCodeOf unsatWitnessThreeFourSAT)
/-- Definitional unfolding of `bipartiteTwoRegularToDRegular`. -/
lemma bipartiteTwoRegularToDRegular_def (d : ℕ) (I : IdCodeInstance) :
    bipartiteTwoRegularToDRegular d I =
      (if hasNonemptyCodeDecider I && isCodeRegularOfDegreeDecider 2 I &&
          decide (I.code.card % 2 = 0) then
        agentBoost d I
       else agentBoost d (twoRegularIdCodeOf unsatWitnessThreeFourSAT)) := rfl
/-- `bipartiteTwoRegularToDRegular d` is computable in polynomial time. -/
theorem computableInPolyTime_bipartiteTwoRegularToDRegular (d : ℕ) :
    ComputableInPolyTime encodeIdCodeInstance encodeIdCodeInstance
      (bipartiteTwoRegularToDRegular d) :=
  ComputableInPolyTime.ite
    ((computableInPolyTime_hasNonemptyCodeDecider.and
      (computableInPolyTime_isCodeRegularOfDegree 2)).and computableInPolyTime_evenCodeCard)
    (computableInPolyTime_agentBoost d)
    (pconst (agentBoost d (twoRegularIdCodeOf unsatWitnessThreeFourSAT)))

private lemma agentBoost_unsatWitness_notMem_regularIdCodeLanguage {d : ℕ} (hd : 3 ≤ d) :
    agentBoost d (twoRegularIdCodeOf unsatWitnessThreeFourSAT) ∉ regularIdCodeLanguage d := by
  rw [mem_regularIdCodeLanguage_iff,
    isOrientedIdCode_agentBoost_iff hd (even_card_code_twoRegularIdCodeOf _),
    isOrientedIdCode_twoRegularIdCodeOf_iff isThreeFourSAT_unsatWitnessThreeFourSAT]
  exact fun ⟨_, _, h⟩ ↦ unsatWitnessThreeFourSAT_not_isSatisfiable h

/-- For every $d \ge 3$ and every `I : IdCodeInstance`, `bipartiteTwoRegularToDRegular d I` belongs
to `regularIdCodeLanguage d` if and only if `I` has a non-empty $2$-regular code of even
cardinality and `I.IsOrientedIdCode`. -/
theorem bipartiteTwoRegularToDRegular_mem_iff {d : ℕ} (hd : 3 ≤ d) (I : IdCodeInstance) :
    bipartiteTwoRegularToDRegular d I ∈ regularIdCodeLanguage d ↔
      IsCode I.codeSet ∧ I.IsCodeRegularOfDegree 2 ∧ Even I.code.card ∧ I.IsOrientedIdCode := by
  unfold bipartiteTwoRegularToDRegular
  by_cases hcond : (hasNonemptyCodeDecider I && isCodeRegularOfDegreeDecider 2 I &&
      decide (I.code.card % 2 = 0)) = true
  · rw [ite_eq_left hcond]
    have hcond' : IsCode I.codeSet ∧ I.IsCodeRegularOfDegree 2 ∧ Even I.code.card := by
      simpa only [Bool.and_eq_true, hasNonemptyCodeDecider_eq_true_iff,
        isCodeRegularOfDegreeDecider_eq_true_iff, decide_eq_true_eq, ← Nat.even_iff,
        and_assoc] using hcond
    rw [mem_regularIdCodeLanguage_iff, isOrientedIdCode_agentBoost_iff hd hcond'.2.2]
    exact ⟨fun ⟨_, _, h⟩ ↦ ⟨hcond'.1, hcond'.2.1, hcond'.2.2, h⟩,
      fun ⟨_, _, _, h⟩ ↦
        ⟨isCode_agentBoost_of_isCode hcond'.1,
          isCodeRegularOfDegree_agentBoost hd hcond'.2.2 hcond'.2.1, h⟩⟩
  · rw [ite_eq_right hcond]
    refine ⟨fun hmem ↦ (agentBoost_unsatWitness_notMem_regularIdCodeLanguage hd hmem).elim,
      fun ⟨hcode, hreg, heven, _⟩ ↦ (hcond ?_).elim⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, hasNonemptyCodeDecider_eq_true_iff,
      isCodeRegularOfDegreeDecider_eq_true_iff, decide_eq_true_eq, ← Nat.even_iff]
    exact ⟨⟨hcode, hreg⟩, heven⟩

/-- Total polynomial-time reduction from $\mathcal{B}_2$-\textsc{Id-Code}
(`bipartiteTwoRegularEvenIdCodeLanguage`) to $\mathcal{F}_d$-\textsc{Id-Code}
(`regularIdCodeLanguage d`) for $d \ge 3$. -/
noncomputable def bipartiteTwoRegularEvenToDRegular (d : ℕ) (I : IdCodeInstance) :
    IdCodeInstance :=
  if hasNonemptyCodeDecider I && isCodeTwoRegularBipartiteEvenDecider I then agentBoost d I
  else agentBoost d (twoRegularIdCodeOf unsatWitnessThreeFourSAT)
/-- Definitional unfolding of `bipartiteTwoRegularEvenToDRegular`. -/
lemma bipartiteTwoRegularEvenToDRegular_def (d : ℕ) (I : IdCodeInstance) :
    bipartiteTwoRegularEvenToDRegular d I =
      (if hasNonemptyCodeDecider I && isCodeTwoRegularBipartiteEvenDecider I then agentBoost d I
       else agentBoost d (twoRegularIdCodeOf unsatWitnessThreeFourSAT)) := rfl
/-- `bipartiteTwoRegularEvenToDRegular d` is computable in polynomial time. -/
theorem computableInPolyTime_bipartiteTwoRegularEvenToDRegular (d : ℕ) :
    ComputableInPolyTime encodeIdCodeInstance encodeIdCodeInstance
      (bipartiteTwoRegularEvenToDRegular d) :=
  ComputableInPolyTime.ite
    (computableInPolyTime_hasNonemptyCodeDecider.and
      computableInPolyTime_isCodeTwoRegularBipartiteEven)
    (computableInPolyTime_agentBoost d)
    (pconst (agentBoost d (twoRegularIdCodeOf unsatWitnessThreeFourSAT)))

/-- For every $d \ge 3$ and every `I : IdCodeInstance`,
`bipartiteTwoRegularEvenToDRegular d I ∈ regularIdCodeLanguage d` if and only if
`I ∈ bipartiteTwoRegularEvenIdCodeLanguage`. -/
theorem bipartiteTwoRegularEvenToDRegular_mem_regularIdCodeLanguage_iff {d : ℕ} (hd : 3 ≤ d)
    (I : IdCodeInstance) :
    bipartiteTwoRegularEvenToDRegular d I ∈ regularIdCodeLanguage d ↔
      I ∈ bipartiteTwoRegularEvenIdCodeLanguage := by
  unfold bipartiteTwoRegularEvenToDRegular
  by_cases hcond : (hasNonemptyCodeDecider I && isCodeTwoRegularBipartiteEvenDecider I) = true
  · rw [ite_eq_left hcond]
    rw [Bool.and_eq_true, hasNonemptyCodeDecider_eq_true_iff,
      isCodeTwoRegularBipartiteEvenDecider_eq_true_iff] at hcond
    rw [mem_regularIdCodeLanguage_iff, mem_bipartiteTwoRegularEvenIdCodeLanguage_iff,
      isOrientedIdCode_agentBoost_iff hd hcond.2.2.2]
    exact ⟨fun ⟨_, _, h⟩ ↦ ⟨hcond.1, hcond.2, h⟩,
      fun ⟨_, _, h⟩ ↦
        ⟨isCode_agentBoost_of_isCode hcond.1,
          isCodeRegularOfDegree_agentBoost hd hcond.2.2.2 hcond.2.1, h⟩⟩
  · rw [ite_eq_right hcond]
    refine ⟨fun hmem ↦ (agentBoost_unsatWitness_notMem_regularIdCodeLanguage hd hmem).elim,
      fun ⟨hcode, hB2, _⟩ ↦ (hcond ?_).elim⟩
    rw [Bool.and_eq_true, hasNonemptyCodeDecider_eq_true_iff,
      isCodeTwoRegularBipartiteEvenDecider_eq_true_iff]
    exact ⟨hcode, hB2⟩

/-- For every $d \ge 3$, $\mathcal{B}_2$-\textsc{Id-Code} (`bipartiteTwoRegularEvenIdCodeLanguage`)
is polynomial-time many-one reducible to $\mathcal{F}_d$-\textsc{Id-Code}
(`regularIdCodeLanguage d`). -/
theorem polyTimeManyOneReducible_bipartiteTwoRegularEven_regularIdCode {d : ℕ} (hd : 3 ≤ d) :
    PolyTimeManyOneReducible encodeIdCodeInstance encodeIdCodeInstance
      bipartiteTwoRegularEvenIdCodeLanguage (regularIdCodeLanguage d) :=
  polyTimeManyOneReducible_iff.mpr ⟨bipartiteTwoRegularEvenToDRegular d,
    computableInPolyTime_bipartiteTwoRegularEvenToDRegular d,
    fun I ↦ (bipartiteTwoRegularEvenToDRegular_mem_regularIdCodeLanguage_iff hd I).symm⟩
/-- For every $d \ge 3$, canonical 3-SAT (`threeSATLanguage`) is polynomial-time many-one reducible
to $\mathcal{F}_d$-\textsc{Id-Code} (`regularIdCodeLanguage d`). -/
theorem polyTimeManyOneReducible_threeSAT_regularIdCode_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    PolyTimeManyOneReducible encodeThreeSAT encodeIdCodeInstance
      threeSATLanguage (regularIdCodeLanguage d) :=
  polyTimeManyOneReducible_threeSAT_bipartiteTwoRegularEven.trans
    (polyTimeManyOneReducible_bipartiteTwoRegularEven_regularIdCode hd)
/-- **$\mathrm{NP}$-Hardness of $\mathcal{F}_d$-\textsc{Id-Code} for $d \ge 3$**: For every degree
$d \ge 3$, the oriented identifying code problem on instances whose code-induced subgraph $G[C]$ is
$d$-regular (`regularIdCodeLanguage d`) is $\mathrm{NP}$-hard. -/
theorem regularIdCodeLanguage_isNPHard_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    IsNPHard encodeIdCodeInstance (regularIdCodeLanguage d) :=
  IsNPHard.of_threeSAT_reducible (polyTimeManyOneReducible_threeSAT_regularIdCode_of_three_le hd)
/-- **$\mathrm{NP}$-Completeness of $\mathcal{F}_d$-\textsc{Id-Code} for $d \ge 3$**: For every
degree $d \ge 3$, the oriented identifying code problem on instances whose code-induced subgraph
$G[C]$ is $d$-regular (`regularIdCodeLanguage d`) is $\mathrm{NP}$-complete. -/
theorem regularIdCodeLanguage_isNPComplete_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    IsNPComplete encodeIdCodeInstance (regularIdCodeLanguage d) :=
  IsNPComplete.of_threeSAT_reducible (regularIdCodeLanguage_inNP d)
    (polyTimeManyOneReducible_threeSAT_regularIdCode_of_three_le hd)

/-- For every degree $d \ge 2$, $\mathcal{F}_d$-\textsc{Id-Code} (`regularIdCodeLanguage d`) is
$\mathrm{NP}$-hard. -/
theorem regularIdCodeLanguage_isNPHard_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    IsNPHard encodeIdCodeInstance (regularIdCodeLanguage d) := by
  by_cases hd2 : d = 2
  · subst hd2; exact regularIdCodeLanguage_two_isNPHard
  · exact regularIdCodeLanguage_isNPHard_of_three_le (by omega)
/-- For every degree $d \ge 2$, $\mathcal{F}_d$-\textsc{Id-Code} (`regularIdCodeLanguage d`) is
$\mathrm{NP}$-complete. -/
theorem regularIdCodeLanguage_isNPComplete_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    IsNPComplete encodeIdCodeInstance (regularIdCodeLanguage d) := by
  by_cases hd2 : d = 2
  · subst hd2; exact regularIdCodeLanguage_two_isNPComplete
  · exact regularIdCodeLanguage_isNPComplete_of_three_le (by omega)

/-- Non-vacuity of `bipartiteTwoRegularEvenIdCodeLanguage`: both a yes-instance and a no-instance
with non-empty codes satisfying `IsCodeTwoRegularBipartiteEven` exist. -/
theorem exists_mem_and_not_mem_bipartiteTwoRegularEvenIdCodeLanguage :
    ∃ I₁ I₂ : IdCodeInstance,
      IsCode I₁.codeSet ∧ IsCode I₂.codeSet ∧
        IsCodeTwoRegularBipartiteEven I₁ ∧ IsCodeTwoRegularBipartiteEven I₂ ∧
        I₁ ∈ bipartiteTwoRegularEvenIdCodeLanguage ∧
        I₂ ∉ bipartiteTwoRegularEvenIdCodeLanguage := by
  have hcode₁ : IsCode (twoRegularIdCodeOf satWitnessThreeFourSAT).codeSet :=
    isCode_twoRegularIdCodeOf satWitnessThreeFourSAT_numVars_pos
  have hcode₂ : IsCode (twoRegularIdCodeOf unsatWitnessThreeFourSAT).codeSet :=
    isCode_twoRegularIdCodeOf unsatWitnessThreeFourSAT_numVars_pos
  refine ⟨twoRegularIdCodeOf satWitnessThreeFourSAT,
    twoRegularIdCodeOf unsatWitnessThreeFourSAT, hcode₁, hcode₂,
    isCodeTwoRegularBipartiteEven_twoRegularIdCodeOf _,
    isCodeTwoRegularBipartiteEven_twoRegularIdCodeOf _, ?_, ?_⟩
  · rw [mem_bipartiteTwoRegularEvenIdCodeLanguage_iff]
    exact ⟨hcode₁, isCodeTwoRegularBipartiteEven_twoRegularIdCodeOf _,
      (isOrientedIdCode_twoRegularIdCodeOf_iff isThreeFourSAT_satWitnessThreeFourSAT).mpr
        satWitnessThreeFourSAT_isSatisfiable⟩
  · rw [mem_bipartiteTwoRegularEvenIdCodeLanguage_iff,
      isOrientedIdCode_twoRegularIdCodeOf_iff isThreeFourSAT_unsatWitnessThreeFourSAT]
    exact fun ⟨_, _, h⟩ ↦ unsatWitnessThreeFourSAT_not_isSatisfiable h

/-- Non-vacuity of `regularIdCodeLanguage d` for every $d \ge 2$: both a member and a non-member
with non-empty codes satisfying `IsCodeRegularOfDegree d` exist. -/
theorem exists_mem_and_not_mem_regularIdCodeLanguage_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ I₁ I₂ : IdCodeInstance,
      IsCode I₁.codeSet ∧ IsCode I₂.codeSet ∧
        I₁.IsCodeRegularOfDegree d ∧ I₂.IsCodeRegularOfDegree d ∧
        I₁ ∈ regularIdCodeLanguage d ∧ I₂ ∉ regularIdCodeLanguage d := by
  have hcodeSat : IsCode (twoRegularIdCodeOf satWitnessThreeFourSAT).codeSet :=
    isCode_twoRegularIdCodeOf satWitnessThreeFourSAT_numVars_pos
  have hcodeUnsat : IsCode (twoRegularIdCodeOf unsatWitnessThreeFourSAT).codeSet :=
    isCode_twoRegularIdCodeOf unsatWitnessThreeFourSAT_numVars_pos
  by_cases hd2 : d = 2
  · subst hd2
    refine ⟨twoRegularIdCodeOf satWitnessThreeFourSAT,
      twoRegularIdCodeOf unsatWitnessThreeFourSAT, hcodeSat, hcodeUnsat,
      isCodeRegularOfDegree_twoRegularIdCodeOf _,
      isCodeRegularOfDegree_twoRegularIdCodeOf _, ?_, ?_⟩
    · rw [twoRegularIdCodeOf_mem_regularIdCodeLanguage_iff isThreeFourSAT_satWitnessThreeFourSAT
        satWitnessThreeFourSAT_numVars_pos]
      exact satWitnessThreeFourSAT_isSatisfiable
    · rw [twoRegularIdCodeOf_mem_regularIdCodeLanguage_iff isThreeFourSAT_unsatWitnessThreeFourSAT
        unsatWitnessThreeFourSAT_numVars_pos]
      exact unsatWitnessThreeFourSAT_not_isSatisfiable
  · have hd3 : 3 ≤ d := by omega
    let I₁ := agentBoost d (twoRegularIdCodeOf satWitnessThreeFourSAT)
    let I₂ := agentBoost d (twoRegularIdCodeOf unsatWitnessThreeFourSAT)
    have hc₁ : IsCode I₁.codeSet := isCode_agentBoost_of_isCode hcodeSat
    have hc₂ : IsCode I₂.codeSet := isCode_agentBoost_of_isCode hcodeUnsat
    have hreg₁ : I₁.IsCodeRegularOfDegree d :=
      isCodeRegularOfDegree_agentBoost hd3 (even_card_code_twoRegularIdCodeOf _)
        (isCodeRegularOfDegree_twoRegularIdCodeOf _)
    have hreg₂ : I₂.IsCodeRegularOfDegree d :=
      isCodeRegularOfDegree_agentBoost hd3 (even_card_code_twoRegularIdCodeOf _)
        (isCodeRegularOfDegree_twoRegularIdCodeOf _)
    refine ⟨I₁, I₂, hc₁, hc₂, hreg₁, hreg₂, ⟨hc₁, hreg₁, ?_⟩,
      agentBoost_unsatWitness_notMem_regularIdCodeLanguage hd3⟩
    rw [isOrientedIdCode_agentBoost_iff hd3 (even_card_code_twoRegularIdCodeOf _),
      isOrientedIdCode_twoRegularIdCodeOf_iff isThreeFourSAT_satWitnessThreeFourSAT]
    exact satWitnessThreeFourSAT_isSatisfiable

/-- Case-1 witness for `IsIDCode_v5__1_.tex` (lines 665--666): on the valid $\mathcal{B}_2$
instance `twoRegularIdCodeOf satWitnessThreeFourSAT` and `d = 3`, the exact vertex count of
`agentBoost 3` differs strictly from the printed formula
`n + ((d - 2) * k / 2) * (2 + (d - 1) + 2 * (2 ^ d - 1))`. -/
theorem agentBoost_paperDisplayBound_ne :
    let I := twoRegularIdCodeOf satWitnessThreeFourSAT
    (agentBoost 3 I).numVerts ≠
      I.numVerts + (I.code.card / 2) * (3 - 2) * (2 + (3 - 1) + 2 * (2 ^ 3 - 1)) := by
  refine (numVerts_agentBoost_lt_paperDisplayBound (d := 3)
    (I := twoRegularIdCodeOf satWitnessThreeFourSAT) (by omega) ?_).ne
  have hpos := satWitnessThreeFourSAT_numVars_pos
  rw [card_code_twoRegularIdCodeOf]; omega

end Papers.arxiv_2608_26593
