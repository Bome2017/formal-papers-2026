module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melki Bino, "Probabilistic-bit Guided CDCL
   for SAT Solving using Ising Consensus Assumptions", arXiv:2605.04033,
   https://arxiv.org/abs/2605.04033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04033.HybridCDCL
import Mathlib.Tactic.NormNum

/-!
# Explicit Limitation Counterexamples and Joint Non-Vacuity Witnesses

Formally proves the paper's explicit mathematical limitations on concrete non-degenerate 3-CNF
instances together with an unconditional end-to-end non-vacuity witness exercising every stage
of the p-bit-guided CDCL pipeline (`arXiv:2605.04033`, `main.tex:318-320`, `350-356`, `587-600`,
`607-618`, `644-649`).

## Main results

* `unsat_under_assumptions_does_not_imply_unsat`: a satisfiable 3-CNF formula `backboneCNF3`
  with a consistent assumption list `A` such that `F ∧ ⋀ A` is unsatisfiable while `F` is
  satisfiable (`main.tex:318-320`).
* `low_energy_does_not_guarantee_satisfiable`: an unsatisfiable 8-clause 3-CNF `unsatCNF3`
  admitting an assignment with minimal positive clause-violation energy `V(s) = 1`
  (`main.tex:350`).
* `high_agreement_and_full_polarization_do_not_guarantee_sat`: a satisfiable 3-CNF with a
  4-replica ensemble achieving maximal polarization `q_abs = 1` and universal top-`k`
  unanimity `|s̄_i^(k)| = 1` whose consensus assumptions `ρ_pbit` are inconsistent with every
  satisfying assignment (`main.tex:350-352`, `644-649`).
* `bcp_strict_subcube_contraction_witness`: a 3-variable CNF where BCP strictly shrinks the
  subcube from `|Ω(ρ)| = 4` to `|Ω(trail)| = 1` while preserving all solutions (`main.tex:587-589`).
* `joint_nonvacuity_pipeline_witness`: unconditional non-degenerate witness verifying
  Rosenberg Ising energy, p-bit Gibbs probabilities, replica quality weights, subcube size,
  Stage-1 guided success, Stage-3 fallback recovery, and suitability-gate discrimination.
-/

public section

namespace Papers.arxiv_2605_04033

open Cslib.Logic.PL
open Cslib.Algorithms.Lean

/-! ### Concrete 3-CNF benchmark formulas -/

/-- A 3-variable, 4-clause 3-CNF whose backbone forces `x₀ = true` while leaving `x₁, x₂` free:
all 4 assignments with `x₀ = true` satisfy it, and every assignment with `x₀ = false` violates
exactly one clause. -/
@[expose] def backboneCNF3 : CNF (Fin 3) :=
  [ [(0, true), (1, true), (2, true)],
    [(0, true), (1, false), (2, true)],
    [(0, true), (1, true), (2, false)],
    [(0, true), (1, false), (2, false)] ]

/-- The complete 8-clause unsatisfiable 3-CNF over `Fin 3` containing all sign combinations of
`(±x₀ ∨ ±x₁ ∨ ±x₂)`: every Boolean assignment violates exactly `1` of the `8` clauses. -/
@[expose] def unsatCNF3 : CNF (Fin 3) :=
  [ [(0, true),  (1, true),  (2, true)],
    [(0, true),  (1, true),  (2, false)],
    [(0, true),  (1, false), (2, true)],
    [(0, true),  (1, false), (2, false)],
    [(0, false), (1, true),  (2, true)],
    [(0, false), (1, true),  (2, false)],
    [(0, false), (1, false), (2, true)],
    [(0, false), (1, false), (2, false)] ]

/-- Implication-chain CNF `(x₀ → x₁) ∧ (x₁ → x₂)` on `Fin 3` demonstrating strict BCP subcube
contraction from `x₀ = true`. -/
@[expose] def chainCNF3 : CNF (Fin 3) :=
  [ [(0, false), (1, true)],
    [(1, false), (2, true)] ]

/-- Every clause of `backboneCNF3` has length `≤ 3`. -/
theorem backboneCNF3_is3CNF : ∀ c ∈ backboneCNF3, c.length ≤ 3 := by
  intro c hc
  simp only [backboneCNF3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- `backboneCNF3` is satisfied iff `σ 0 = true`. -/
theorem backboneCNF3_eval_iff (σ : Fin 3 → Bool) :
    backboneCNF3.eval σ = true ↔ σ 0 = true := by
  simp only [backboneCNF3, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, Bool.and_true]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> decide

/-- `backboneCNF3` is satisfiable (with `4` satisfying assignments). -/
theorem backboneCNF3_satisfiable : backboneCNF3.Satisfiable :=
  ⟨fun _ ↦ true, (backboneCNF3_eval_iff _).mpr rfl⟩

/-- `unsatCNF3` is unsatisfiable, yet every assignment violates exactly `1` of its `8` clauses. -/
theorem unsatCNF3_totalViolation (σ : Fin 3 → Bool) :
    totalViolation σ unsatCNF3 = 1 := by
  have hσ : σ = fun i : Fin 3 ↦ match i.1 with | 0 => σ 0 | 1 => σ 1 | _ => σ 2 := by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  rw [hσ]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> decide

theorem unsatCNF3_not_satisfiable : ¬unsatCNF3.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have h0 := totalViolation_eq_zero_iff.mpr hσ
  rw [unsatCNF3_totalViolation σ] at h0
  exact Nat.one_ne_zero h0

/-! ### Formal proofs of the paper's explicit negative claims -/

/-- Unsatisfiability under assumptions does not imply unsatisfiability of `F`
(`main.tex:318-320`). -/
theorem unsat_under_assumptions_does_not_imply_unsat :
    ∃ (φ : CNF (Fin 3)) (A : List (Literal (Fin 3))),
      (A.map Prod.fst).Nodup ∧ φ.Satisfiable ∧ ¬(withAssumptions φ A).Satisfiable := by
  refine ⟨backboneCNF3, [(0, false)], by decide, backboneCNF3_satisfiable, ?_⟩
  rintro ⟨σ, hσ⟩
  obtain ⟨hφ, hA⟩ := (eval_withAssumptions_iff backboneCNF3 [(0, false)] σ).mp hσ
  have h0true : σ 0 = true := (backboneCNF3_eval_iff σ).mp hφ
  have h0false : σ 0 = false := hA (0, false) List.mem_cons_self
  rw [h0true] at h0false
  cases h0false

/-- Low positive violation energy (`V(s) = 1` out of `8` clauses) does not guarantee
satisfiability (`main.tex:350`). -/
theorem low_energy_does_not_guarantee_satisfiable :
    ∃ (φ : CNF (Fin 3)) (σ : Fin 3 → Bool),
      φ.length = 8 ∧ totalViolation σ φ = 1 ∧ ¬φ.Satisfiable :=
  ⟨unsatCNF3, fun _ ↦ true, rfl, unsatCNF3_totalViolation _, unsatCNF3_not_satisfiable⟩

/-- A polarized 4-replica ensemble collapsed onto the low-violation local minimum
`x = (false, false, false)` of `backboneCNF3`. -/
@[expose] def misleadingSamples : Fin 4 → (Fin 3 → Bool) :=
  fun _ _ ↦ false

/-- High top-`k` agreement (`|s̄_i^(k)| = 1` for all `i`) and maximal polarization (`q_abs = 1`)
do not guarantee that the resulting consensus assumptions `ρ_pbit` belong to any satisfying
assignment (`main.tex:350-352`, `644-649`). -/
theorem high_agreement_and_full_polarization_do_not_guarantee_sat :
    ∃ (φ : CNF (Fin 3)) (samples : Fin 4 → (Fin 3 → Bool)),
      let topK := topKReplicas φ samples 2
      let ρ := consensusAssumptions φ samples topK 3
      φ.Satisfiable ∧
      (∀ r : Fin 4, totalViolation (samples r) φ = 1) ∧
      (∀ i : Fin 3, |topAgreementScore samples topK i| = 1) ∧
      meanAbsMagnetization φ samples = 1 ∧
      ρ.length = 3 ∧
      ¬(withAssumptions φ ρ).Satisfiable := by
  refine ⟨backboneCNF3, misleadingSamples, ?_⟩
  dsimp only
  have htop_ne : (topKReplicas backboneCNF3 misleadingSamples 2).Nonempty :=
    topKReplicas_nonempty backboneCNF3 misleadingSamples (by omega) (by omega)
  have hviol : ∀ r : Fin 4, totalViolation (misleadingSamples r) backboneCNF3 = 1 := fun _ ↦ by
    unfold misleadingSamples
    decide
  have hha : ∀ i : Fin 3,
      |topAgreementScore misleadingSamples (topKReplicas backboneCNF3 misleadingSamples 2) i| =
        1 :=
    fun i ↦ (abs_topAgreementScore_eq_one_iff misleadingSamples htop_ne i).mpr
      ⟨false, fun _ _ ↦ rfl⟩
  have hq : meanAbsMagnetization backboneCNF3 misleadingSamples = 1 :=
    (meanAbsMagnetization_eq_one_iff (by omega) (by omega) backboneCNF3 misleadingSamples).mpr
      fun _ _ ↦ rfl
  have hlen : (consensusAssumptions backboneCNF3 misleadingSamples
      (topKReplicas backboneCNF3 misleadingSamples 2) 3).length = 3 := by
    rw [consensusAssumptions_length_of_all_highAgreement _ _ _ _ hha]
    decide
  have hmem0 : (0, false) ∈ consensusAssumptions backboneCNF3 misleadingSamples
      (topKReplicas backboneCNF3 misleadingSamples 2) 3 :=
    mem_consensusAssumptions_of_all_highAgreement backboneCNF3 misleadingSamples htop_ne
      le_rfl hha (fun _ _ ↦ rfl)
  refine ⟨backboneCNF3_satisfiable, hviol, hha, hq, hlen, ?_⟩
  rintro ⟨σ, hσ⟩
  obtain ⟨hφ, hρ⟩ := (eval_withAssumptions_iff _ _ σ).mp hσ
  have h0t : σ 0 = true := (backboneCNF3_eval_iff σ).mp hφ
  have h0f : σ 0 = false := hρ (0, false) hmem0
  rw [h0t] at h0f
  cases h0f

/-! ### Strict BCP subcube contraction witness (`main.tex:587-589`) -/

/-- Concrete witness showing unit propagation strictly shrinks `Ω(ρ)` from `4` assignments to `1`
assignment while preserving `𝒮(F) ∩ Ω(ρ)` (`main.tex:587-589`). -/
theorem bcp_strict_subcube_contraction_witness :
    let ρ : List (Literal (Fin 3)) := [(0, true)]
    (restrictedSubcube 3 ρ).card = 4 ∧
    (restrictedSubcube 3 (withAssumptions chainCNF3 ρ).unitTrail).card = 1 ∧
    solutionSet 3 chainCNF3 ∩ restrictedSubcube 3 (withAssumptions chainCNF3 ρ).unitTrail =
      solutionSet 3 chainCNF3 ∩ restrictedSubcube 3 ρ := by
  dsimp only
  have hnoconf : [] ∉ (withAssumptions chainCNF3 [(0, true)]).unitPropagate := by decide
  have hcard1 : (restrictedSubcube 3 [(0, true)]).card = 4 := by
    rw [card_restrictedSubcube 3 (by decide)]
    norm_num
  have htrail_len : (withAssumptions chainCNF3 [(0, true)]).unitTrail.length = 3 := by decide
  have hcard2 :
      (restrictedSubcube 3 (withAssumptions chainCNF3 [(0, true)]).unitTrail).card = 1 := by
    rw [card_bcp_subcube_eq 3 chainCNF3 [(0, true)], htrail_len]
    norm_num
  exact ⟨hcard1, hcard2, (bcp_extends_subcube hnoconf).2⟩

/-! ### Unconditional joint non-vacuity witness across the full pipeline -/

/-- A 4-replica ensemble on `backboneCNF3` with three satisfying replicas (`V = 0`) and one
violating replica (`V = 1`), all top-`2` replicas agreeing on the backbone variable `x₀ = true`.
-/
@[expose] def realisticSamples : Fin 4 → (Fin 3 → Bool)
  | 0 => fun _ ↦ true
  | 1 => fun i ↦ if i = 1 then false else true
  | 2 => fun i ↦ if i = 2 then false else true
  | 3 => fun _ ↦ false

/-- Unconditional end-to-end joint non-vacuity witness on the non-degenerate 3-CNF
`backboneCNF3` exercising:
1. Canonical Rosenberg quadratic Ising Hamiltonian `cnf3ToIsing 2 backboneCNF3` with exact
   ground-state correspondence `E(s*, z*) = 0` and non-solution minimum energy `1`;
2. Strict p-bit Gibbs probability bounds `0 < p < 1` and detailed balance;
3. Strict quality-weight ordering `w_3 < w_0` favoring zero-violation replicas;
4. Consensus assumption extraction with exact subcube cardinality `2^{3 - |ρ|}`;
5. Guided Stage-1 CDCL success on good assumptions (`usedFallback = false`) AND Stage-3
   unrestricted fallback recovery on bad assumptions (`usedFallback = true`);
6. Suitability-gate positive and negative label discrimination (`main.tex:609-613`). -/
theorem joint_nonvacuity_pipeline_witness :
    let H := cnf3ToIsing 2 backboneCNF3
    let topK := topKReplicas backboneCNF3 realisticSamples 2
    let ρ := consensusAssumptions backboneCNF3 realisticSamples topK 2
    let outGood := hybridCDCL {} (liftCNF backboneCNF3) [(0, true)] [(0, true)]
    let outBad := hybridCDCL {} (liftCNF backboneCNF3) [(0, false)] [(0, false)]
    H.IsCanonical ∧
    (∃ z : Fin backboneCNF3.length → Bool,
      H.energy (Sum.elim (assignmentToSpin (fun _ ↦ true)) (assignmentToSpin z)) = 0) ∧
    (∃ z : Fin backboneCNF3.length → Bool,
      H.energy (Sum.elim (assignmentToSpin (fun _ ↦ false)) (assignmentToSpin z)) = 1) ∧
    (0 < pbitUpdateProb 1 (H.localField (fun _ ↦ 1) (Sum.inl 0)) ∧
      pbitUpdateProb 1 (H.localField (fun _ ↦ 1) (Sum.inl 0)) < 1) ∧
    replicaWeight backboneCNF3 realisticSamples 3 <
      replicaWeight backboneCNF3 realisticSamples 0 ∧
    (restrictedSubcube 3 ρ).card = 2 ^ (3 - ρ.length) ∧
    (outGood.stage = .guided1 ∧ outGood.usedFallback = false ∧ outGood.result.isSat = true) ∧
    (outBad.stage = .fallback ∧ outBad.usedFallback = true ∧ outBad.result.isSat = true) ∧
    suitabilityLabel 259.5 43.0 6012.0 1015.5 = true ∧
    suitabilityLabel 100.0 75.0 100.0 101.8 = false := by
  dsimp only
  have hcan : (cnf3ToIsing 2 backboneCNF3).IsCanonical := cnf3ToIsing_isCanonical 2 backboneCNF3
  have hz0 : ∃ z : Fin backboneCNF3.length → Bool,
      (cnf3ToIsing 2 backboneCNF3).energy
        (Sum.elim (assignmentToSpin (fun _ ↦ true)) (assignmentToSpin z)) = 0 := by
    obtain ⟨z, hz⟩ := cnf3ToIsing_min_energy_eq_violation 2 backboneCNF3_is3CNF (fun _ ↦ true)
    have hv : totalViolation (fun _ ↦ true) backboneCNF3 = 0 := by decide
    exact ⟨z, by simpa [hv] using hz⟩
  have hz1 : ∃ z : Fin backboneCNF3.length → Bool,
      (cnf3ToIsing 2 backboneCNF3).energy
        (Sum.elim (assignmentToSpin (fun _ ↦ false)) (assignmentToSpin z)) = 1 := by
    obtain ⟨z, hz⟩ := cnf3ToIsing_min_energy_eq_violation 2 backboneCNF3_is3CNF (fun _ ↦ false)
    have hv : totalViolation (fun _ ↦ false) backboneCNF3 = 1 := by decide
    exact ⟨z, by simpa [hv] using hz⟩
  have hw : replicaWeight backboneCNF3 realisticSamples 3 <
      replicaWeight backboneCNF3 realisticSamples 0 :=
    (replicaWeight_lt_iff (by omega) backboneCNF3 realisticSamples 0 3).mpr (by decide)
  have hsub : (restrictedSubcube 3
      (consensusAssumptions backboneCNF3 realisticSamples
        (topKReplicas backboneCNF3 realisticSamples 2) 2)).card =
      2 ^ (3 - (consensusAssumptions backboneCNF3 realisticSamples
        (topKReplicas backboneCNF3 realisticSamples 2) 2).length) :=
    card_restrictedSubcube_consensus backboneCNF3 realisticSamples _ 2
  have hgood_sat : (hybridCDCL {} (liftCNF backboneCNF3) [(0, true)] [(0, true)]).result.isSat =
      true :=
    (isSat_hybridCDCL_iff {} (liftCNF backboneCNF3) [(0, true)] [(0, true)]).mpr
      ((liftCNF_satisfiable_iff backboneCNF3).mpr backboneCNF3_satisfiable)
  have hgood_stage : (hybridCDCL {} (liftCNF backboneCNF3) [(0, true)] [(0, true)]).stage =
      .guided1 := by
    decide
  have hbad_sat : (hybridCDCL {} (liftCNF backboneCNF3) [(0, false)] [(0, false)]).result.isSat =
      true :=
    (isSat_hybridCDCL_iff {} (liftCNF backboneCNF3) [(0, false)] [(0, false)]).mpr
      ((liftCNF_satisfiable_iff backboneCNF3).mpr backboneCNF3_satisfiable)
  have hbad_unsat : ¬(withAssumptions (liftCNF backboneCNF3) [(0, false)]).Satisfiable := by
    rintro ⟨σ, hσ⟩
    obtain ⟨hφ, hA⟩ := (eval_withAssumptions_iff _ _ σ).mp hσ
    have h0t : σ 0 = true := by
      rw [eval_liftCNF] at hφ
      exact (backboneCNF3_eval_iff (σ ∘ Fin.val)).mp hφ
    have h0f : σ 0 = false := hA (0, false) List.mem_cons_self
    rw [h0t] at h0f
    cases h0f
  have hbad_fb := hybridCDCL_fallback_of_unsat_assumptions (opts := {}) hbad_unsat hbad_unsat
  have hsuit_pos : suitabilityLabel 259.5 43.0 6012.0 1015.5 = true := by
    rw [suitabilityLabel_eq_true_iff (by norm_num) (by norm_num)]
    norm_num
  have hsuit_neg : suitabilityLabel 100.0 75.0 100.0 101.8 = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [suitabilityLabel_eq_true_iff (by norm_num) (by norm_num)] at h
    norm_num at h
  have hgood_nofb :
      (hybridCDCL {} (liftCNF backboneCNF3) [(0, true)] [(0, true)]).usedFallback = false :=
    (HybridOutcome.usedFallback_eq_false_iff _).mpr (by rw [hgood_stage]; decide)
  exact ⟨hcan, hz0, hz1, ⟨pbitUpdateProb_pos _ _, pbitUpdateProb_lt_one _ _⟩, hw, hsub,
    ⟨hgood_stage, hgood_nofb, hgood_sat⟩,
    ⟨hbad_fb.1, hbad_fb.2, hbad_sat⟩,
    hsuit_pos, hsuit_neg⟩

end Papers.arxiv_2605_04033
