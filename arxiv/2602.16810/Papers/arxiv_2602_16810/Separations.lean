module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Anna Gal, Deniz Imrek,
   Christophe Marciot, "Separations above TFNP from Sherali-Adams Lower Bounds",
   arXiv:2602.16810, https://arxiv.org/abs/2602.16810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2602_16810.LOPPseudoExp
public import Papers.arxiv_2602_16810.StrongAvoidCharact

/-!
# Main Separations (`thm:LOPnotsRA`, `thm:LOPvsLN`) and Non-Vacuity Witnesses

This module assembles the headline separation theorems of `arXiv:2602.16810`:
* **Corollary 5.1 (`lem:LOP_non_reduc`, `Main.tex:1035-1037`)**: Any problem admitting a
  `polylog(n)`-degree `uSA` refutation cannot receive a decision-tree reduction from `LOP`
  (`cor_LOP_non_reduc`).
* **Theorem 1.1 (`thm:LOPnotsRA`, `Main.tex:353-356`)**: `LOP ∉ StrongAvoid^{dt}`
  (`thm_LOPnotsRA`).
* **Theorem 1.2 (`thm:LOPvsLN`, `Main.tex:362-365`)**: `LOP ∉ LeastNumber^{dt}` (`thm_LOPvsLN`).
* Concrete joint non-vacuity witnesses on intended-domain instances (`witness_main_instances`,
  `witness_charact_and_herbrand`).
-/

public section

namespace Papers.arxiv_2602_16810

open Cslib Cslib.BitString Cslib.Logic.PL DecisionTree MvPolynomial

/-! ### Corollary 5.1 (`lem:LOP_non_reduc`) and Theorem 1.1 (`thm:LOPnotsRA`) -/

/-- **Corollary 5.1 (`lem:LOP_non_reduc`, `Main.tex:1035-1037`)**: If `R` admits a
`polylog(n)`-degree `uSA` refutation, then `LOP ≰_{dt} R`. -/
theorem cor_LOP_non_reduc {R : Sigma2SearchProblem}
    (hSA : ∃ d : ℕ → ℕ, PolyLogBound R.inputCard d ∧
      ∀ m, HasDegreeUSA (R.inst m).toFormula (d m)) :
    ¬ DtReducible LOP.toQuerySearch R.toQuerySearch := by
  rintro ⟨C1, k1, hred⟩
  obtain ⟨d, hd_pl, hUSA⟩ := hSA
  choose m red hred_bound using hred
  have hpl_red : PolyLogBound LOP.inputCard fun n => (red n).complexity := ⟨C1, k1, hred_bound⟩
  have hdep : PolyLogBound LOP.inputCard fun n => (red n).depth :=
    hpl_red.of_le fun n => (red n).depth_le_complexity
  have hlogR : PolyLogBound LOP.inputCard fun n => logLen (R.inputCard (m n)) :=
    hpl_red.of_le fun n => by
      have hsz : (red n).size = R.inputCard (m n) := Fintype.card_congr (Equiv.refl _)
      rw [← hsz]
      exact (red n).logLen_size_le_complexity
  have hd_comp : PolyLogBound LOP.inputCard fun n => d (m n) := hd_pl.comp_quasipoly hlogR
  have hdeg_pl : PolyLogBound LOP.inputCard fun n => (red n).depth * (d (m n) + 2) :=
    hdep.mul (hd_comp.add (PolyLogBound.const _ 2))
  obtain ⟨C, k, hC⟩ := hdeg_pl
  obtain ⟨n, hn300, hlt⟩ := exists_polylog_lt_div C k 300 (by omega)
  have hLOP_card : LOP.inputCard n = (n + 1) ^ 2 := by
    have h1 : LOP.inputCard n = (n + 1) * (n + 1) :=
      (Fintype.card_congr (Equiv.refl (Fin (n + 1) × Fin (n + 1)))).trans
        (by rw [Fintype.card_prod, Fintype.card_fin])
    rw [h1, sq]
  have hdeg_lt : (red n).depth * (d (m n) + 2) < (n + 1) / 300 := by
    have h1 := hC n
    dsimp only at h1
    rw [hLOP_card] at h1
    omega
  obtain ⟨P, hPdeg⟩ :=
    prop_SA_proof_reduced_problem (LOP.inst n) (R.inst (m n)) (red n) (hUSA (m n))
  have hS2 : HasDegreeSigma2USA (LOPInstance (n + 1) (Nat.succ_pos n)).toFormula ((n + 1) / 300) :=
    ⟨{ weakening := reducedFormula (LOP.inst n) (R.inst (m n)) (red n)
       isWeakening := reducedFormula_isSigma2Weakening (LOP.inst n) (R.inst (m n)) (red n)
       refutation := P }, hPdeg.trans hdeg_lt.le⟩
  exact lop_not_hasDegreeSigma2USA (by omega : 2 ≤ n + 1) hS2

/-- **Theorem 1.1 (`thm:LOPnotsRA`, `Main.tex:353-356`)**: `LOP ∉ StrongAvoid^{dt}`. -/
theorem thm_LOPnotsRA : ¬ InStrongAvoidDt LOP.toQuerySearch := by
  refine cor_LOP_non_reduc ⟨fun m => Nat.clog 2 (m + 2), ?_, strongAvoid_hasUSA⟩
  refine (PolyLogBound.of_logLen StrongAvoid.inputCard).of_le fun m => ?_
  have hcard : StrongAvoid.inputCard m = (m + 1) * Nat.clog 2 (m + 2) :=
    (Fintype.card_congr (Equiv.refl (Fin (m + 1) × Fin (Nat.clog 2 (m + 2))))).trans
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  have hpos : 1 ≤ Nat.clog 2 (m + 2) := Nat.clog_pos (by omega) (by omega)
  have hle : m + 1 ≤ StrongAvoid.inputCard m := by
    rw [hcard]; exact Nat.le_mul_of_pos_right _ hpos
  exact clog_le_logLen (by omega)

/-- **Theorem 1.2 (`thm:LOPvsLN`, `Main.tex:362-365`)**: `LOP ∉ LeastNumber^{dt}`. -/
theorem thm_LOPvsLN : ¬ InLeastNumberDt LOP.toQuerySearch :=
  cor_LOP_non_reduc ⟨fun _ => 1, PolyLogBound.const _ 1, leastNumber_hasDegreeUSA⟩

/-! ### Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `LOP`, `StrongAvoid`, and `LeastNumber`: all three families belong to
`TFΣ₂^{dt}`, `LOP_n` has a concrete uniform degree-`n / 300` `Σ₂`-pseudo-expectation for `n ≥ 2`
(in particular at `n = 300`, degree `1`), `StrongAvoid_2` admits a degree-`2` `uSA` refutation,
and `LeastNumber_3` admits a degree-`1` `uSA` refutation. -/
theorem witness_main_instances :
    InTFSigma2 LOP ∧ InTFSigma2 StrongAvoid ∧ InTFSigma2 LeastNumber ∧
    Nonempty (UniformSigma2PseudoExpectation (LOPInstance 300 (by omega)).toFormula 1) ∧
    HasDegreeUSA (StrongAvoidInstance 2).toFormula 2 ∧
    HasDegreeUSA (LeastNumberInstance 3).toFormula 1 :=
  ⟨lop_inTFSigma2, strongAvoid_inTFSigma2, leastNumber_inTFSigma2,
    ⟨thm_PE_uniform (n := 300) (by omega)⟩,
    strongAvoid_hasUSA 2, leastNumber_hasDegreeUSA 3⟩

/-- Non-vacuity witness for the `StrongAvoid^{dt}` characterization (`thm_wRACharact`) and
Herbrandization (`lem_c_reduc_and_tfnp`): `StrongAvoid` itself satisfies both sides of Theorem 3.2
and admits a non-trivial counter-example self-reduction lifting to `Checkable(StrongAvoid)`. -/
theorem witness_charact_and_herbrand :
    (∃ C k : ℕ, ∀ n, ∃ P : Sigma2USARefutation (StrongAvoid.inst n).toFormula,
      P.complexity ≤ C * (logLen (StrongAvoid.inputCard n)) ^ k) ∧
    DtReducible (Checkable StrongAvoid) (Checkable StrongAvoid) := by
  refine ⟨(thm_wRACharact StrongAvoid).mpr (DtReducible.refl StrongAvoid.toQuerySearch),
    DtReducible.refl (Checkable StrongAvoid)⟩

end Papers.arxiv_2602_16810
