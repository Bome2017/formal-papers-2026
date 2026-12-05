module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agon Hajdari, Johannes Niederhauser,
   "SATisfying the High School Identities but not Wilkie's Identity", arXiv:2608.16406,
   https://arxiv.org/abs/2608.16406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.LRAT
public import Papers.arxiv_2608_16406.SATDefs
import Papers.arxiv_2608_16406.Pruning
import Papers.arxiv_2608_16406.Table12

/-!
# SAT Encoding Equisatisfiability and Certified LRAT Unsatisfiability Bridge

Equisatisfiability of the Section 3 SAT encoding (`wilkieCNF` / `wilkieCNFNat`) with the existence
of an `n`-element HSI countermodel to Wilkie's identity (`main.tex:277–442`), satisfiability at
`n = 12`, and the certified LRAT/LRUP unsatisfiability bridge (`main.tex:526–542`) built on
`Cslib.Logic.PL.CNF.not_satisfiable_of_checkLRAT`.

## Main results

* `wilkieCNF_satisfiable_iff`: for all `n ≥ 5`, `(wilkieCNF n hn).Satisfiable ↔ ExistsGBAOfCard n`.
* `wilkieCNFNat_satisfiable_iff`: identical equisatisfiability for the `ℕ`-indexed CNF
  `wilkieCNFNat n hn`.
* `wilkieCNF_12_satisfiable`, `wilkieCNFNat_12_satisfiable`: non-vacuity witnesses at `n = 12`.
* `no_gba_of_checkLRAT`: any LRAT/LRUP proof accepted by `Cslib.Logic.PL.CNF.checkLRAT` on
  `wilkieCNFNat n hn` certifies `¬ ExistsGBAOfCard n`.
-/

public section

namespace Papers.arxiv_2608_16406

open Cslib.Logic.PL

private theorem existsGBAOfCard_of_wilkieCNF_sat {n : ℕ} (hn : 5 ≤ n)
    (hsat : (wilkieCNF n hn).Satisfiable) : ExistsGBAOfCard n := by
  classical
  rcases hsat with ⟨σ, hσ⟩
  rcases (eval_wilkieCNF_iff hn σ).1 hσ with ⟨hfunc, hhsi, hdag, hneq, _, _⟩
  rcases (eval_funcClauses_iff σ).1 hfunc with ⟨haddU, hmulU, hexpU⟩
  have haddEx : ∀ p : UpperPair n, ∃ k : Fin n, ∀ k' : Fin n, σ (.add p k') = true ↔ k' = k :=
    fun p ↦ (eval_exactlyOne_iff σ n _).1 (haddU p)
  have hmulEx : ∀ p : UpperPair n, ∃ k : Fin n, ∀ k' : Fin n, σ (.mul p k') = true ↔ k' = k :=
    fun p ↦ (eval_exactlyOne_iff σ n _).1 (hmulU p)
  have hexpEx : ∀ i j : Fin n, ∃ k : Fin n, ∀ k' : Fin n, σ (.exp i j k') = true ↔ k' = k :=
    fun i j ↦ (eval_exactlyOne_iff σ n _).1 (hexpU i j)
  let c1 : Fin n := ⟨0, by omega⟩
  let cA : Fin n := ⟨3, by omega⟩
  let cB : Fin n := ⟨4, by omega⟩
  let ops : HSIOps (Fin n) :=
    { add := fun i j ↦ Classical.choose (haddEx (mkUpperPair i j))
      mul := fun i j ↦ Classical.choose (hmulEx (mkUpperPair i j))
      exp := fun i j ↦ Classical.choose (hexpEx i j)
      one := c1 }
  have hadd_iff : ∀ i j k : Fin n, σ (addVar i j k) = true ↔ ops.add i j = k := by
    intro i j k
    rw [addVar_eq, Classical.choose_spec (haddEx (mkUpperPair i j)) k, eq_comm]
  have hmul_iff : ∀ i j k : Fin n, σ (mulVar i j k) = true ↔ ops.mul i j = k := by
    intro i j k
    rw [mulVar_eq, Classical.choose_spec (hmulEx (mkUpperPair i j)) k, eq_comm]
  have hexp_iff : ∀ i j k : Fin n, σ (expVar i j k) = true ↔ ops.exp i j = k := by
    intro i j k
    rw [expVar_eq, Classical.choose_spec (hexpEx i j) k, eq_comm]
  have hHSI : IsHSIAlgebra ops :=
    isHSIAlgebra_of_hsiClauses_eval hn σ ops rfl hadd_iff hmul_iff hexp_iff hhsi
  rcases termDAGClauses_eval_lhs_rhs hn σ ops rfl hadd_iff hmul_iff hexp_iff hdag with
    ⟨tLHS, tRHS⟩
  have hne : wilkieLHS ops cA cB ≠ wilkieRHS ops cA cB := by
    intro heq
    have hdisj := (eval_wilkieNeqClauses_iff σ).1 hneq (wilkieLHS ops cA cB)
    rw [← heq] at tRHS
    rcases hdisj with hL | hR
    · exact Bool.false_ne_true (hL.symm.trans tLHS)
    · exact Bool.false_ne_true (hR.symm.trans tRHS)
  exact (existsGBAOfCard_iff n).2 ⟨ops, hHSI, fun hW ↦ hne (satisfiesWilkie_iff.1 hW cA cB)⟩

private theorem wilkieCNF_sat_of_existsGBAOfCard {n : ℕ} (hn : 5 ≤ n)
    (hgba : ExistsGBAOfCard n) : (wilkieCNF n hn).Satisfiable := by
  classical
  rcases (exists_canonical_gba_on_fin hn).1 hgba with ⟨ops, h, hone, h11, h21, hw⟩
  let c1 : Fin n := ⟨0, by omega⟩
  let c2 : Fin n := ⟨1, by omega⟩
  let cA : Fin n := ⟨3, by omega⟩
  let cB : Fin n := ⟨4, by omega⟩
  have htwo : ops.two = c2 := by rw [HSIOps.two_eq, hone]; exact h11
  let σ : WilkieVar n → Bool
    | .add p k => decide (ops.add p.fst p.snd = k)
    | .mul p k => decide (ops.mul p.fst p.snd = k)
    | .exp i j k => decide (ops.exp i j = k)
    | .term t k => decide (t.eval ops cA cB = k)
  have hσ_add : ∀ i j k : Fin n, σ (addVar i j k) = true ↔ ops.add i j = k := by
    intro i j k
    rw [addVar_eq]
    change decide (ops.add (mkUpperPair i j).fst (mkUpperPair i j).snd = k) = true ↔ _
    rw [decide_eq_true_iff, apply_mkUpperPair_of_comm ops.add h.add_comm]
  have hσ_mul : ∀ i j k : Fin n, σ (mulVar i j k) = true ↔ ops.mul i j = k := by
    intro i j k
    rw [mulVar_eq]
    change decide (ops.mul (mkUpperPair i j).fst (mkUpperPair i j).snd = k) = true ↔ _
    rw [decide_eq_true_iff, apply_mkUpperPair_of_comm ops.mul h.mul_comm]
  have hσ_exp : ∀ i j k : Fin n, σ (expVar i j k) = true ↔ ops.exp i j = k := by
    intro i j k
    rw [expVar_eq]
    change decide (ops.exp i j = k) = true ↔ _
    exact decide_eq_true_iff
  have hσ_term : ∀ t k, σ (termVar t k) = true ↔ t.eval ops cA cB = k := by
    intro t k
    rw [termVar_eq]
    change decide (t.eval ops cA cB = k) = true ↔ _
    exact decide_eq_true_iff
  refine ⟨σ, (eval_wilkieCNF_iff hn σ).2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine (eval_funcClauses_iff σ).2 ⟨?_, ?_, ?_⟩
    · intro p
      exact (eval_exactlyOne_iff σ n _).2 ⟨ops.add p.fst p.snd, fun k ↦ by
        change decide (ops.add p.fst p.snd = k) = true ↔ _
        rw [decide_eq_true_iff, eq_comm]⟩
    · intro p
      exact (eval_exactlyOne_iff σ n _).2 ⟨ops.mul p.fst p.snd, fun k ↦ by
        change decide (ops.mul p.fst p.snd = k) = true ↔ _
        rw [decide_eq_true_iff, eq_comm]⟩
    · intro i j
      exact (eval_exactlyOne_iff σ n _).2 ⟨ops.exp i j, fun k ↦ by
        change decide (ops.exp i j = k) = true ↔ _
        rw [decide_eq_true_iff, eq_comm]⟩
  · exact hsiClauses_eval_of_isHSIAlgebra hn σ ops h hone hσ_add hσ_mul hσ_exp
  · exact termDAGClauses_eval_of_ops hn σ ops hone hσ_add hσ_mul hσ_exp hσ_term
  · rw [eval_wilkieNeqClauses_iff]
    intro k
    by_cases hL : wilkieLHS ops cA cB = k
    · right
      have hne : σ (termVar .RHS k) ≠ true := by
        rw [ne_eq, hσ_term]
        exact fun hR ↦ (isWilkieWitness_iff.1 hw) (hL.trans hR.symm)
      cases hv : σ (termVar .RHS k)
      · rfl
      · exact absurd hv hne
    · left
      have hne : σ (termVar .LHS k) ≠ true := by
        rw [ne_eq, hσ_term]
        exact hL
      cases hv : σ (termVar .LHS k)
      · rfl
      · exact absurd hv hne
  · exact pruningClauses_eval_of_ineqs hn σ ops hone htwo hσ_add hσ_mul hσ_term
      (lemma_L1 h hw) (lemma_L2 h hw) (lemma_L3 h hw) (lemma_L4 h hw) (lemma_L5 h hw)
      (lemma_M01 h hw) (lemma_M02 h hw) (lemma_M03 h hw) (lemma_M04 h hw) (lemma_M05 h hw)
      (lemma_M06 h hw) (lemma_M07 h hw) (lemma_M08 h hw) (lemma_M09 h hw) (lemma_M10 h hw)
      (lemma_M11 h hw) (lemma_M12 h hw) (lemma_M13 h hw) (lemma_M14 h hw) (lemma_M15 h hw)
      (lemma_M16 h hw) (lemma_M17 h hw)
  · exact (eval_canonIntClauses_iff hn σ).2 ⟨(hσ_add _ _ _).2 h11, (hσ_add _ _ _).2 h21⟩

/-- **Equisatisfiability Theorem** (`main.tex:441–442`): for every `n ≥ 5`, the CNF encoding
`wilkieCNF n hn` is satisfiable if and only if there exists an `n`-element HSI-algebra refuting
Wilkie's identity. -/
public theorem wilkieCNF_satisfiable_iff {n : ℕ} (hn : 5 ≤ n) :
    (wilkieCNF n hn).Satisfiable ↔ ExistsGBAOfCard n :=
  ⟨existsGBAOfCard_of_wilkieCNF_sat hn, wilkieCNF_sat_of_existsGBAOfCard hn⟩

/-- **Equisatisfiability for the `ℕ`-relabeled CNF** (`main.tex:441–442`): for every `n ≥ 5`,
`wilkieCNFNat n hn` is satisfiable if and only if an `n`-element GBA exists. -/
public theorem wilkieCNFNat_satisfiable_iff {n : ℕ} (hn : 5 ≤ n) :
    (wilkieCNFNat n hn).Satisfiable ↔ ExistsGBAOfCard n := by
  rw [wilkieCNFNat_eq_relabel, CNF.satisfiable_relabel (wilkieVarToNat_injective n),
    wilkieCNF_satisfiable_iff hn]

/-- Non-vacuity witness for the SAT encoding: `wilkieCNF 12` is satisfiable, witnessed by the
repaired Table 1 12-element countermodel (`main.tex:550–556`). -/
public theorem wilkieCNF_12_satisfiable : (wilkieCNF 12 (by omega)).Satisfiable :=
  (wilkieCNF_satisfiable_iff (by omega)).2 exists_gba_card_12

/-- Non-vacuity witness for `wilkieCNFNat 12`. -/
public theorem wilkieCNFNat_12_satisfiable : (wilkieCNFNat 12 (by omega)).Satisfiable :=
  (wilkieCNFNat_satisfiable_iff (by omega)).2 exists_gba_card_12

/-- **Certified LRAT/LRUP Unsatisfiability Bridge** (`main.tex:526–542`): for every `n ≥ 5`, any
LRAT/LRUP certificate accepted by `Cslib.Logic.PL.CNF.checkLRAT` on `wilkieCNFNat n hn` proves
that no `n`-element HSI-algebra refutes Wilkie's identity. -/
public theorem no_gba_of_checkLRAT {n : ℕ} (hn : 5 ≤ n)
    (cert : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hcert : (wilkieCNFNat n hn).checkLRAT cert = true) : ¬ ExistsGBAOfCard n :=
  (wilkieCNFNat_satisfiable_iff hn).not.1 (CNF.not_satisfiable_of_checkLRAT hcert)

private theorem checkLRAT_nonvacuity_example :
    CNF.checkLRAT ([[(0, true)], [(0, false)]] : CNF ℕ)
      #[(.addEmpty 3 #[1, 2] : Std.Tactic.BVDecide.LRAT.IntAction)] = true := by
  decide

end Papers.arxiv_2608_16406
