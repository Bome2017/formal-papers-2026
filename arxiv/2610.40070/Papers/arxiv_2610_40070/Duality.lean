module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.KKT

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Entropic and Unregularized Duality for Gaussian Graphical Optimal Transport

This module formalizes the dual problems associated with the entropic and unregularized
Gaussian multi-marginal graphical optimal transport problems (`prop:dual_problem`,
`eq:dual_prob_laplace`, `eq:dual_noreg`), proves weak and strong duality in both settings, and
establishes a Case-1 disproof of the literal dual constant `m_D(ε)` stated in `appendix.tex`.

## Main declarations

* `entropicDualConst`, `literalEntropicDualConst`, `entropicDualObj`, `literalEntropicDualObj`:
  corrected and literal entropic dual constants and objectives.
* `entropic_weak_duality`, `entropic_strong_duality`, `entropicOT_strong_duality`:
  weak duality, dual attainment by the KKT multiplier, and strong duality in `ℝ` and `EReal`.
* `not_prop_dual_problem_literal`, `not_prop_dual_problem_literal_forall`:
  standard-axiom disproof of the literal `m_D(ε)` formula at `p = 2, d = 1, ε = 1, G = ⊥, S = 1`.
* `unregularizedDualObj`, `unregularizedDualSet`, `unregularized_weak_duality`,
  `unregularized_strong_duality`, `unregularizedOT_strong_duality`:
  unregularized dual objective, feasible value set, weak duality, and strong duality via
  Hahn–Banach separation.

## Source correspondence

* Appendix A.3 (`appendix.tex:59-146`, `prop:dual_problem`, `eq:dual_prob_laplace`,
  `eq:dual_noreg`).

## Formalization notes

* In `appendix.tex:64,112-118`, the constant `m_D(ε)` omits `+ ε * p * d` because
  `m_P(ε)` is recalled with an extra `- ε * p * d` at line 112; see
  `not_prop_dual_problem_literal` and `Papers/arxiv_2610_40070/README.md`.
-/

namespace Papers.arxiv_2610_40070

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

public section

/-! ### Entropic Dual Objectives and Weak/Strong Duality -/

/-- Corrected additive constant `m_D(ε) = ε * ∑ i, log det (ε⁻¹ • Σ_i) + ε * p * d` for the
entropic graphical optimal transport dual (`eq:dual_prob_laplace`). -/
noncomputable def entropicDualConst {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) : ℝ :=
  ε * (∑ i : Fin p, Real.log ((ε⁻¹ • S i).det)) + ε * (p : ℝ) * (d : ℝ)

lemma entropicDualConst_def {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    entropicDualConst S ε =
      ε * (∑ i : Fin p, Real.log ((ε⁻¹ • S i).det)) + ε * (p : ℝ) * (d : ℝ) := by rfl

/-- Literal additive constant `ε * ∑ i, log det (ε⁻¹ • Σ_i)` printed in `appendix.tex:64,118`,
missing the `+ ε * p * d` term. -/
noncomputable def literalEntropicDualConst {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (ε : ℝ) : ℝ :=
  ε * (∑ i : Fin p, Real.log ((ε⁻¹ • S i).det))

lemma literalEntropicDualConst_def {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    literalEntropicDualConst S ε = ε * (∑ i : Fin p, Real.log ((ε⁻¹ • S i).det)) := by rfl

/-- Corrected dual objective for the entropic graphical optimal transport problem. -/
noncomputable def entropicDualObj {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (Λ : Fin p → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i : Fin p, frobInner (-S i) (Λ i)) +
    ε * Real.log ((tensorLaplacian G d + blockDiagAdj Λ).det) + entropicDualConst S ε

lemma entropicDualObj_def {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (Λ : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    entropicDualObj G S ε Λ = (∑ i : Fin p, frobInner (-S i) (Λ i)) +
      ε * Real.log ((tensorLaplacian G d + blockDiagAdj Λ).det) + entropicDualConst S ε := by rfl

/-- Literal dual objective from `eq:dual_prob_laplace` without `+ ε * p * d`. -/
noncomputable def literalEntropicDualObj {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (Λ : Fin p → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i : Fin p, frobInner (-S i) (Λ i)) +
    ε * Real.log ((tensorLaplacian G d + blockDiagAdj Λ).det) + literalEntropicDualConst S ε

lemma literalEntropicDualObj_def {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (Λ : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    literalEntropicDualObj G S ε Λ = (∑ i : Fin p, frobInner (-S i) (Λ i)) +
      ε * Real.log ((tensorLaplacian G d + blockDiagAdj Λ).det) +
      literalEntropicDualConst S ε := by rfl

lemma entropicDualObj_eq_literal_add {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) (Λ : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    entropicDualObj G S ε Λ = literalEntropicDualObj G S ε Λ + ε * (p : ℝ) * (d : ℝ) := by
  rw [entropicDualObj_def, literalEntropicDualObj_def, entropicDualConst_def,
    literalEntropicDualConst_def]; ring

private lemma entropicDualConst_eq {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef) {ε : ℝ} (hε : 0 < ε) :
    entropicDualConst S ε =
      -ε * (p : ℝ) * (d : ℝ) * Real.log ε +
        ε * Real.log (blockDiagAdj S).det + ε * (p : ℝ) * (d : ℝ) := by
  have hterm : ∀ i : Fin p,
      Real.log ((ε⁻¹ • S i).det) = -(d : ℝ) * Real.log ε + Real.log (S i).det := fun i ↦ by
    rw [Matrix.det_smul, Fintype.card_fin,
      Real.log_mul (pow_ne_zero d (inv_ne_zero hε.ne')) (hS i).det_pos.ne',
      Real.log_pow, Real.log_inv]
    ring
  rw [entropicDualConst_def, det_blockDiagAdj, Real.log_prod fun i _ ↦ (hS i).det_pos.ne']
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma sum_frobInner_neg_eq {p d : ℕ} (S Λ : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    ∑ i : Fin p, frobInner (-S i) (Λ i) = -tupleFrobInner Λ S := by
  rw [tupleFrobInner_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_one_smul ℝ (S i), frobInner_smul_left, frobInner_comm]
  ring

private lemma trace_add_blockDiagAdj_mul {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hdiag : blockDiag C = S) {Λ : Fin p → Matrix (Fin d) (Fin d) ℝ} (hΛ : ∀ i, (Λ i).IsSymm) :
    ((tensorLaplacian G d + blockDiagAdj Λ) * C).trace =
      frobInner (tensorLaplacian G d) C - ∑ i : Fin p, frobInner (-S i) (Λ i) := by
  have hA_symm : (tensorLaplacian G d + blockDiagAdj Λ).IsSymm :=
    (tensorLaplacian_isSymm G d).add ((isSymm_blockDiagAdj_iff Λ).mpr hΛ)
  rw [Matrix.trace_mul_comm, ← frobInner_eq_trace_mul_of_isSymm hA_symm C, frobInner_comm,
    frobInner_add_left, frobInner_blockDiagAdj_left, hdiag, sum_frobInner_neg_eq]
  ring

private lemma log_det_smul_inv {p d : ℕ} {M : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    {ε : ℝ} (hε : 0 < ε) (hM : M.PosDef) :
    Real.log (ε • M⁻¹).det = (p : ℝ) * (d : ℝ) * Real.log ε - Real.log M.det := by
  rw [Matrix.det_smul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    Real.log_mul (pow_ne_zero _ hε.ne') (inv_ne_zero hM.det_pos.ne'), Real.log_pow, Real.log_inv]
  push_cast; ring

/-- Weak duality for the corrected entropic dual problem (`prop:dual_problem`). -/
theorem entropic_weak_duality {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC_mem : C ∈ CovConstraintSet S) (hC_pd : C.PosDef)
    {Λ : Fin p → Matrix (Fin d) (Fin d) ℝ} (hΛ : ∀ i, (Λ i).IsSymm)
    (hA_pd : (tensorLaplacian G d + blockDiagAdj Λ).PosDef) :
    entropicDualObj G S ε Λ ≤ entropicCovObj G S ε C := by
  set A : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := tensorLaplacian G d + blockDiagAdj Λ
  set C₀ : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := ε • A⁻¹
  have hC₀_pd : C₀.PosDef := hA_pd.inv.smul hε
  have hC₀_inv : C₀⁻¹ = ε⁻¹ • A := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_pd.det_pos.ne')]
  have htan := mul_le_mul_of_nonneg_left (Matrix.log_det_le_add_trace_mul_sub hC₀_pd hC_pd) hε.le
  have htr : ε * (C₀⁻¹ * (C - C₀)).trace =
      frobInner (tensorLaplacian G d) C - ∑ i : Fin p, frobInner (-S i) (Λ i) -
        ε * (p : ℝ) * (d : ℝ) := by
    have h1 : C₀⁻¹ * (C - C₀) = ε⁻¹ • (A * C) - 1 := by
      rw [Matrix.mul_sub, hC₀_inv, Matrix.smul_mul]
      congr 1
      rw [show C₀ = ε • A⁻¹ from rfl, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hε.ne', one_smul,
        Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_pd.det_pos.ne')]
    rw [h1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
      trace_add_blockDiagAdj_mul G (mem_covConstraintSet_iff.mp hC_mem).2 hΛ]
    push_cast; field_simp [hε.ne']
  have hcov : entropicCovObj G S ε C =
      frobInner (tensorLaplacian G d) C - ε * Real.log C.det +
        ε * Real.log (blockDiagAdj S).det := by
    rw [entropicCovObj_eq_weightedCovObj_add G hS ε hC_pd, weightedCovObj_def,
      weightedLaplacian_defaultGraphWeights]
  rw [show C₀ = ε • A⁻¹ from rfl, log_det_smul_inv hε hA_pd, mul_add] at htan
  rw [entropicDualObj_def, entropicDualConst_eq hS hε, hcov]
  linarith

/-- Strong duality for the corrected entropic dual problem (`prop:dual_problem`):
the KKT multiplier tuple `Λ*` attains the dual supremum and matches the primal minimum. -/
theorem entropic_strong_duality {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    ∃ Λopt : Fin p → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (Λopt i).IsSymm) ∧
      (tensorLaplacian G d + blockDiagAdj Λopt).PosDef ∧
      (∀ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (Λ i).IsSymm) → (tensorLaplacian G d + blockDiagAdj Λ).PosDef →
          entropicDualObj G S ε Λ ≤ entropicDualObj G S ε Λopt) ∧
      entropicDualObj G S ε Λopt = entropicCovObj G S ε (graphSolution G S ε) ∧
      entropicCovObj G S ε (graphSolution G S ε) =
        sSup { v : ℝ | ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
          (∀ i, (Λ i).IsSymm) ∧ (tensorLaplacian G d + blockDiagAdj Λ).PosDef ∧
            v = entropicDualObj G S ε Λ } := by
  obtain ⟨Λopt, hΛ_symm, hA_pd, hkkt, _, hdiag⟩ := exists_kkt_graphSolution G hε hS
  set Copt := graphSolution G S ε
  have hCopt_mem : Copt ∈ CovConstraintSet S := graphSolution_mem G hε hS
  have hCopt_pd : Copt.PosDef := graphSolution_posDef G hε hS
  have heq : entropicDualObj G S ε Λopt = entropicCovObj G S ε Copt := by
    set A := tensorLaplacian G d + blockDiagAdj Λopt
    have hA_eq : A = ε • Copt⁻¹ := hkkt.symm
    have htr : (A * Copt).trace = ε * (p : ℝ) * (d : ℝ) := by
      rw [hA_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.nonsing_inv_mul Copt (isUnit_iff_ne_zero.mpr hCopt_pd.det_pos.ne'),
        Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast; ring
    have hfrob := trace_add_blockDiagAdj_mul G hdiag hΛ_symm
    have hdet : ε * Real.log A.det =
        ε * (p : ℝ) * (d : ℝ) * Real.log ε - ε * Real.log Copt.det := by
      rw [hA_eq, log_det_smul_inv hε hCopt_pd]; ring
    have hcov : entropicCovObj G S ε Copt =
        frobInner (tensorLaplacian G d) Copt - ε * Real.log Copt.det +
          ε * Real.log (blockDiagAdj S).det := by
      rw [entropicCovObj_eq_weightedCovObj_add G hS ε hCopt_pd, weightedCovObj_def,
        weightedLaplacian_defaultGraphWeights]
    rw [entropicDualObj_def, show tensorLaplacian G d + blockDiagAdj Λopt = A from rfl,
      hdet, entropicDualConst_eq hS hε, hcov]
    linarith
  have hmax : ∀ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (Λ i).IsSymm) → (tensorLaplacian G d + blockDiagAdj Λ).PosDef →
        entropicDualObj G S ε Λ ≤ entropicDualObj G S ε Λopt := fun Λ hΛ hApd ↦
    (entropic_weak_duality G hε hS hCopt_mem hCopt_pd hΛ hApd).trans_eq heq.symm
  have hsup : IsGreatest
      { v : ℝ | ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (Λ i).IsSymm) ∧ (tensorLaplacian G d + blockDiagAdj Λ).PosDef ∧
          v = entropicDualObj G S ε Λ }
      (entropicDualObj G S ε Λopt) :=
    ⟨⟨Λopt, hΛ_symm, hA_pd, rfl⟩, fun _ ⟨Λ, hΛ, hApd, hv⟩ ↦ hv ▸ hmax Λ hΛ hApd⟩
  exact ⟨Λopt, hΛ_symm, hA_pd, hmax, heq, heq.symm.trans hsup.csSup_eq.symm⟩

/-- Extended-real strong duality linking the optimal transport infimum in `entropicOT_reduction`
to the corrected entropic dual supremum (`prop:dual_problem`, `eq:dual_prob_laplace`). -/
theorem entropicOT_strong_duality {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosDef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i)) {ε : ℝ} (hε : 0 < ε) :
    ((sSup { v : ℝ | ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (Λ i).IsSymm) ∧ (tensorLaplacian G d + blockDiagAdj Λ).PosDef ∧
          v = entropicDualObj G S ε Λ } : ℝ) : EReal) =
      sInf { v : EReal | ∃ π ∈ CouplingSet μ, v = entropicCost G S ε π } := by
  obtain ⟨_, _, _, _, _, hsup⟩ := entropic_strong_duality G hε hS
  have hleast :
      IsLeast { v : ℝ | ∃ C ∈ CovConstraintSet S, C.PosDef ∧ v = entropicCovObj G S ε C }
        (entropicCovObj G S ε (graphSolution G S ε)) :=
    ⟨⟨graphSolution G S ε, graphSolution_mem G hε hS, graphSolution_posDef G hε hS, rfl⟩,
      fun _ ⟨_, hCm, hCpd, hv⟩ ↦ hv ▸ graphSolution_isMin G hε hS hCm hCpd⟩
  rw [← hsup, ← hleast.csInf_eq, (entropicOT_reduction G hS hμ hε).2]

/-! ### Case-1 Disproof of the Literal `m_D(ε)` Formula -/

/-- Case-1 disproof of the literal `m_D(ε)` formula (`appendix.tex:64,112-118`) under standard
Lean axioms: for `p = 2, d = 1, ε = 1, G = ⊥, S _ = 1`, the primal infimum is `0` whereas the
literal dual supremum is `-2`. -/
theorem not_prop_dual_problem_literal :
    let G : SimpleGraph (Fin 2) := ⊥
    let S : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let ε : ℝ := 1
    let primalInf :=
      sInf { v : ℝ | ∃ C ∈ CovConstraintSet S, C.PosDef ∧ v = entropicCovObj G S ε C }
    let literalDualSup :=
      sSup { v : ℝ | ∃ Λ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ,
        (∀ i, (Λ i).IsSymm) ∧ (tensorLaplacian G 1 + blockDiagAdj Λ).PosDef ∧
          v = literalEntropicDualObj G S ε Λ }
    0 < ε ∧ (∀ i, (S i).PosDef) ∧
      primalInf = 0 ∧ literalDualSup = -2 ∧ primalInf ≠ literalDualSup := by
  intro G S ε primalInf literalDualSup
  have hε : 0 < ε := zero_lt_one
  have hS : ∀ i : Fin 2, (S i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hLap : tensorLaplacian G 1 = 0 := by ext ⟨i, a⟩ ⟨j, b⟩; simp [G, tensorLaplacian_apply]
  have hSinv : blockDiagAdj (fun i : Fin 2 ↦ (S i)⁻¹) = 1 := by simp [S, inv_one]
  have hprimal_val : ∀ C ∈ CovConstraintSet S, C.PosDef → 0 ≤ entropicCovObj G S ε C := by
    intro C hC_mem hC_pd
    have htan := Matrix.log_det_le_trace_sub_card hC_pd
    have htr : C.trace = 2 := by
      have hdiag : ∀ i : Fin 2, C (i, 0) (i, 0) = 1 := fun i ↦ by
        have hi := congrFun (congrFun (congrFun (mem_covConstraintSet_iff.mp hC_mem).2 i) 0) 0
        simpa [S, blockDiag_apply] using hi
      simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, hdiag]
    have hcard : (Fintype.card (Fin 2 × Fin 1) : ℝ) = 2 := by norm_num
    rw [entropicCovObj_def, hLap, frobInner_zero_left, hSinv, one_mul, zero_sub, one_mul]
    linarith
  have h1_mem : (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) ∈ CovConstraintSet S := by
    simpa [S] using blockDiagAdj_mem_covConstraintSet (fun i : Fin 2 ↦ (hS i).posSemidef)
  have h1_obj : entropicCovObj G S ε 1 = 0 := by
    simp only [entropicCovObj_def, hLap, frobInner_zero_left, hSinv, one_mul, Matrix.det_one,
      Real.log_one, mul_zero, sub_zero]
  have hprimal_least :
      IsLeast { v : ℝ | ∃ C ∈ CovConstraintSet S, C.PosDef ∧ v = entropicCovObj G S ε C } 0 :=
    ⟨⟨1, h1_mem, Matrix.PosDef.one, h1_obj.symm⟩,
      fun _ ⟨C, hCm, hCpd, hv⟩ ↦ hv ▸ hprimal_val C hCm hCpd⟩
  have hdual_le : ∀ Λ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ,
      (∀ i, (Λ i).IsSymm) → (tensorLaplacian G 1 + blockDiagAdj Λ).PosDef →
        literalEntropicDualObj G S ε Λ ≤ -2 := by
    intro Λ _ hApd
    rw [hLap, zero_add, posDef_blockDiagAdj_iff] at hApd
    have hpos : ∀ i : Fin 2, 0 < Λ i 0 0 := fun i ↦ by
      have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp (hApd i)).2 (x := fun _ ↦ 1)
        (fun h0 ↦ one_ne_zero (congrFun h0 0))
      simpa [dotProduct, Matrix.mulVec] using hq
    have hconst : literalEntropicDualConst S ε = 0 := by simp [literalEntropicDualConst_def, S, ε]
    have hfrob : ∑ i : Fin 2, frobInner (-S i) (Λ i) = -(Λ 0 0 0 + Λ 1 0 0) := by
      simp only [frobInner_apply, S, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.neg_apply,
        Matrix.one_apply, ↓reduceIte]; ring
    have hdet : Real.log (blockDiagAdj Λ).det = Real.log (Λ 0 0 0) + Real.log (Λ 1 0 0) := by
      rw [det_blockDiagAdj, Fin.prod_univ_two, Matrix.det_fin_one, Matrix.det_fin_one,
        Real.log_mul (hpos 0).ne' (hpos 1).ne']
    rw [literalEntropicDualObj_def, hLap, zero_add, hfrob, hdet, hconst]; dsimp only [ε]
    linarith [Real.log_le_sub_one_of_pos (hpos 0), Real.log_le_sub_one_of_pos (hpos 1)]
  let Λstar : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hΛstar_val : literalEntropicDualObj G S ε Λstar = -2 := by
    rw [literalEntropicDualObj_def, hLap, zero_add]
    simp only [literalEntropicDualConst_def, frobInner_apply, S, Λstar, ε, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, blockDiagAdj_one,
      Matrix.det_one, Real.log_one, mul_zero, add_zero]
    norm_num
  have hdual_greatest :
      IsGreatest { v : ℝ | ∃ Λ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ,
        (∀ i, (Λ i).IsSymm) ∧ (tensorLaplacian G 1 + blockDiagAdj Λ).PosDef ∧
          v = literalEntropicDualObj G S ε Λ } (-2) :=
    ⟨⟨Λstar, fun _ ↦ Matrix.isSymm_one, by rw [hLap, zero_add]; simpa [Λstar] using
        Matrix.PosDef.one, hΛstar_val.symm⟩,
      fun _ ⟨Λ, hΛ, hApd, hv⟩ ↦ hv ▸ hdual_le Λ hΛ hApd⟩
  refine ⟨hε, hS, hprimal_least.csInf_eq, hdual_greatest.csSup_eq, ?_⟩
  dsimp only [primalInf, literalDualSup]
  rw [hprimal_least.csInf_eq, hdual_greatest.csSup_eq]
  norm_num

/-- Universal negation of the literal `m_D(ε)` duality identity (`appendix.tex:64,112-118`). -/
theorem not_prop_dual_problem_literal_forall :
    ¬ ∀ (p d : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
        (S : Fin p → Matrix (Fin d) (Fin d) ℝ) (ε : ℝ),
        0 < ε → (∀ i, (S i).PosDef) →
          sInf { v : ℝ | ∃ C ∈ CovConstraintSet S, C.PosDef ∧ v = entropicCovObj G S ε C } =
            sSup { v : ℝ | ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
              (∀ i, (Λ i).IsSymm) ∧ (tensorLaplacian G d + blockDiagAdj Λ).PosDef ∧
                v = literalEntropicDualObj G S ε Λ } := by
  intro hall
  obtain ⟨hε, hS, _, _, hne⟩ := not_prop_dual_problem_literal
  exact hne (hall 2 1 ⊥ (fun _ ↦ 1) 1 hε hS)

/-! ### Unregularized Dual Problem and Weak/Strong Duality -/

/-- Dual objective `\sum_{i=1}^p \langle -\Sigma_i, \Lambda_i \rangle_{\mathrm{F}}` for the
unregularized graphical optimal transport problem (`eq:dual_noreg`). -/
noncomputable def unregularizedDualObj {p d : ℕ}
    (S Λ : Fin p → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin p, frobInner (-S i) (Λ i)

lemma unregularizedDualObj_def {p d : ℕ} (S Λ : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    unregularizedDualObj S Λ = ∑ i : Fin p, frobInner (-S i) (Λ i) := by rfl

/-- Set of dual objective values attained by dual multipliers `Λ` satisfying `Λ_i = Λ_iᵀ` and
`L + diag*(Λ) ⪰ 0` (`eq:dual_noreg`). -/
def unregularizedDualSet {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  { v : ℝ | ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
    (∀ i, (Λ i).IsSymm) ∧ (tensorLaplacian G d + blockDiagAdj Λ).PosSemidef ∧
      v = unregularizedDualObj S Λ }

lemma unregularizedDualSet_def {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    unregularizedDualSet G S =
      { v : ℝ | ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (Λ i).IsSymm) ∧ (tensorLaplacian G d + blockDiagAdj Λ).PosSemidef ∧
          v = unregularizedDualObj S Λ } := by rfl

@[simp]
lemma mem_unregularizedDualSet_iff {p d : ℕ} {G : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {v : ℝ} :
    v ∈ unregularizedDualSet G S ↔
      ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (Λ i).IsSymm) ∧ (tensorLaplacian G d + blockDiagAdj Λ).PosSemidef ∧
          v = unregularizedDualObj S Λ := by rfl

private lemma posSemidef_trace_mul_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  open scoped MatrixOrder in
  have htr : (A * B).trace = (CFC.sqrt A * B * CFC.sqrt A).trace := by
    rw [Matrix.PosSemidef.trace_sqrt_mul_mul_sqrt hA B, Matrix.trace_mul_comm]
  open scoped MatrixOrder in
  have hsqrt_symm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq]
  have hsand : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hsqrt_symm] using
      hB.mul_mul_conjTranspose_same (CFC.sqrt A)
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsand).2 (Pi.single i 1)

/-- Weak duality for the unregularized graphical optimal transport dual (`eq:dual_noreg`). -/
theorem unregularized_weak_duality {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC_mem : C ∈ CovConstraintSet S)
    {Λ : Fin p → Matrix (Fin d) (Fin d) ℝ} (hΛ : ∀ i, (Λ i).IsSymm)
    (hA_psd : (tensorLaplacian G d + blockDiagAdj Λ).PosSemidef) :
    unregularizedDualObj S Λ ≤ frobInner (tensorLaplacian G d) C := by
  have h0 : 0 ≤ ((tensorLaplacian G d + blockDiagAdj Λ) * C).trace :=
    posSemidef_trace_mul_nonneg hA_psd (mem_covConstraintSet_iff.mp hC_mem).1
  rw [trace_add_blockDiagAdj_mul G (mem_covConstraintSet_iff.mp hC_mem).2 hΛ] at h0
  rw [unregularizedDualObj_def]
  linarith

private def unregularizedEpi {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] :
    Set (ℝ × (Fin p → Matrix (Fin d) (Fin d) ℝ)) :=
  { x | ∃ C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ,
    C.PosSemidef ∧ frobInner (tensorLaplacian G d) C ≤ x.1 ∧ blockDiag C = x.2 }

private lemma convex_unregularizedEpi {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] :
    Convex ℝ (unregularizedEpi (d := d) G) := by
  rintro ⟨r₁, B₁⟩ ⟨C₁, hC₁, hr₁, hB₁⟩ ⟨r₂, B₂⟩ ⟨C₂, hC₂, hr₂, hB₂⟩ a b ha hb hab
  refine ⟨a • C₁ + b • C₂, (hC₁.smul ha).add (hC₂.smul hb), ?_, ?_⟩
  · rw [frobInner_add_right, frobInner_smul_right, frobInner_smul_right]
    dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; nlinarith
  · rw [blockDiag_add, blockDiag_smul, blockDiag_smul, hB₁, hB₂]; rfl

private lemma isClosed_unregularizedEpi {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] :
    IsClosed (unregularizedEpi (d := d) G) := by
  rw [← closure_subset_iff_isClosed]
  rintro x hx
  rw [mem_closure_iff_clusterPt] at hx
  let F : Filter (ℝ × (Fin p → Matrix (Fin d) (Fin d) ℝ)) := 𝓝 x ⊓ 𝓟 (unregularizedEpi G)
  have hF_ne : F.NeBot := hx
  let wit : (ℝ × (Fin p → Matrix (Fin d) (Fin d) ℝ)) →
      Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := fun y ↦ by
    classical exact if h : y ∈ unregularizedEpi G then Classical.choose h else 0
  have hwit_spec : ∀ y ∈ unregularizedEpi G,
      (wit y).PosSemidef ∧ frobInner (tensorLaplacian G d) (wit y) ≤ y.1 ∧
        blockDiag (wit y) = y.2 := fun y hy ↦ by
    have heq : wit y = Classical.choose hy := by classical simp [wit, hy]
    rw [heq]; exact Classical.choose_spec hy
  let R : ℝ := 1 + ∑ i : Fin p, ∑ a : Fin d, |x.2 i a a|
  have hR_nonneg : 0 ≤ R := by positivity
  let K : Set (Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-R) R
  have hK_comp : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hev_epi : ∀ᶠ y in F, y ∈ unregularizedEpi G :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hev_bd : ∀ᶠ y in F, ∀ i : Fin p, ∀ a : Fin d, |y.2 i a a - x.2 i a a| < 1 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro a
    have hcont : Continuous (fun y : ℝ × (Fin p → Matrix (Fin d) (Fin d) ℝ) ↦ y.2 i a a) := by
      fun_prop
    exact (Metric.tendsto_nhds.mp ((hcont.tendsto x).mono_left inf_le_left)) 1 zero_lt_one
  have hev_K : ∀ᶠ y in F, wit y ∈ K := by
    filter_upwards [hev_epi, hev_bd] with y hy hbd ⟨i, a⟩ _ ⟨j, b⟩ _
    rcases hwit_spec y hy with ⟨hC_psd, _, hC_diag⟩
    have hdiag_le : ∀ k : Fin p, ∀ c : Fin d, |y.2 k c c| ≤ R := fun k c ↦ by
      have hxk : |x.2 k c c| ≤ ∑ i' : Fin p, ∑ a' : Fin d, |x.2 i' a' a'| :=
        (Finset.single_le_sum (f := fun c' ↦ |x.2 k c' c'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ c)).trans
          (Finset.single_le_sum (f := fun k' ↦ ∑ c', |x.2 k' c' c'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
      have htri : |y.2 k c c| ≤ |y.2 k c c - x.2 k c c| + |x.2 k c c| := by
        simpa [sub_add_cancel] using abs_add_le (y.2 k c c - x.2 k c c) (x.2 k c c)
      linarith [hbd k c]
    have hia_le : wit y (i, a) (i, a) ≤ R := by
      have hi := congrFun (congrFun (congrFun hC_diag i) a) a
      rw [blockDiag_apply] at hi; exact hi ▸ (le_abs_self _).trans (hdiag_le i a)
    have hjb_le : wit y (j, b) (j, b) ≤ R := by
      have hj := congrFun (congrFun (congrFun hC_diag j) b) b
      rw [blockDiag_apply] at hj; exact hj ▸ (le_abs_self _).trans (hdiag_le j b)
    have h0jb : 0 ≤ wit y (j, b) (j, b) := by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 (Pi.single (j, b) 1)
    refine abs_le.mp ?_
    rw [← sq_le_sq₀ (abs_nonneg _) hR_nonneg, sq_abs]
    exact (posSemidef_entry_sq_le hC_psd (i, a) (j, b)).trans
      ((mul_le_mul hia_le hjb_le h0jb hR_nonneg).trans_eq (sq R).symm)
  obtain ⟨C₀, _, hC₀_cl⟩ :=
    hK_comp.exists_clusterPt (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hev_K))
  let G' : Filter (ℝ × (Fin p → Matrix (Fin d) (Fin d) ℝ)) := F ⊓ Filter.comap wit (𝓝 C₀)
  have hG'_ne : G'.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    rw [Filter.inf_eq_bot_iff] at hbot
    obtain ⟨U, hU, V, hV, hdisj⟩ := hbot
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hV
    have hWc : Wᶜ ∈ F.map wit := Filter.mem_map.mpr <|
      Filter.mem_of_superset hU fun y hyU hyW ↦
        Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hdisj) hyU (hWV hyW)
    have hmem : W ∩ Wᶜ ∈ 𝓝 C₀ ⊓ F.map wit := Filter.inter_mem_inf hW hWc
    simp only [Set.inter_compl_self, Filter.empty_mem_iff_bot] at hmem
    exact Filter.neBot_iff.mp hC₀_cl.neBot hmem
  have hG'_tend_x : Tendsto id G' (𝓝 x) := tendsto_id.mono_left (inf_le_left.trans inf_le_left)
  have hG'_tend_C : Tendsto wit G' (𝓝 C₀) := Filter.tendsto_comap.mono_left inf_le_right
  have hev_G'_epi : ∀ᶠ y in G', y ∈ unregularizedEpi G := hev_epi.filter_mono inf_le_left
  refine ⟨C₀, isClosed_setOfPred_posSemidef.mem_of_tendsto hG'_tend_C
      (hev_G'_epi.mono fun y hy ↦ (hwit_spec y hy).1),
    le_of_tendsto_of_tendsto
      ((continuous_frobInner_left (tensorLaplacian G d)).tendsto C₀ |>.comp hG'_tend_C)
      (continuous_fst.tendsto x |>.comp hG'_tend_x)
      (hev_G'_epi.mono fun y hy ↦ (hwit_spec y hy).2.1), ?_⟩
  have hbd_cont : Continuous (blockDiag : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ →
      Fin p → Matrix (Fin d) (Fin d) ℝ) := by
    have hf : (blockDiag : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ →
        Fin p → Matrix (Fin d) (Fin d) ℝ) = fun C i a b ↦ C (i, a) (i, b) := by
      ext C i a b; exact blockDiag_apply C i a b
    rw [hf]; fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq ((hbd_cont.tendsto C₀).comp hG'_tend_C)
    (continuous_snd.tendsto x |>.comp hG'_tend_x)
    (hev_G'_epi.mono fun y hy ↦ (hwit_spec y hy).2.2)

/-- Strong duality for the unregularized graphical optimal transport dual (`eq:dual_noreg`):
the dual value set is nonempty and bounded above, and its supremum equals
`unregularizedCovValue G S`. -/
theorem unregularized_strong_duality {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosSemidef) :
    BddAbove (unregularizedDualSet G S) ∧
      (unregularizedDualSet G S).Nonempty ∧
      unregularizedCovValue G S = sSup (unregularizedDualSet G S) := by
  have hne : (unregularizedDualSet G S).Nonempty :=
    ⟨unregularizedDualObj S 0, 0, fun _ ↦ Matrix.isSymm_zero,
      by simpa [blockDiagAdj_zero] using tensorLaplacian_posSemidef G d, rfl⟩
  obtain ⟨Copt, hCopt_mem, hCopt_least⟩ := exists_isLeast_unregularizedCovValue G hS
  have hcov_eq : unregularizedCovValue G S = frobInner (tensorLaplacian G d) Copt := by
    rw [unregularizedCovValue_def, hCopt_least.csInf_eq]
  have hub : ∀ v ∈ unregularizedDualSet G S, v ≤ unregularizedCovValue G S := by
    rintro v ⟨Λ, hΛ, hApsd, rfl⟩
    rw [hcov_eq]
    exact unregularized_weak_duality G hCopt_mem hΛ hApsd
  have hbdd : BddAbove (unregularizedDualSet G S) := ⟨unregularizedCovValue G S, hub⟩
  have hle_sup : unregularizedCovValue G S ≤ sSup (unregularizedDualSet G S) := by
    refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    have hnot_mem : (t, S) ∉ unregularizedEpi (d := d) G := by
      rintro ⟨C, hC_psd, hC_le, hC_diag⟩
      have hmin : unregularizedCovValue G S ≤ frobInner (tensorLaplacian G d) C := by
        rw [hcov_eq]; exact hCopt_least.2 ⟨C, mem_covConstraintSet_iff.mpr ⟨hC_psd, hC_diag⟩, rfl⟩
      linarith
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨f, u, hft, hfb⟩ := geometric_hahn_banach_point_closed
      (convex_unregularizedEpi (d := d) G) (isClosed_unregularizedEpi (d := d) G) hnot_mem
    let α : ℝ := f ((1 : ℝ), 0)
    let g : (Fin p → Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] ℝ :=
      f.toLinearMap.comp (LinearMap.inr ℝ ℝ (Fin p → Matrix (Fin d) (Fin d) ℝ))
    let M : Fin p → Matrix (Fin d) (Fin d) ℝ := fun i a b ↦
      g (Function.update (0 : Fin p → Matrix (Fin d) (Fin d) ℝ) i (Matrix.single a b (1 : ℝ)))
    have hf_eq : ∀ r : ℝ, ∀ B : Fin p → Matrix (Fin d) (Fin d) ℝ,
        f (r, B) = α * r + tupleFrobInner M B := by
      intro r B
      have hsplit : (r, B) = r • ((1 : ℝ), (0 : Fin p → Matrix (Fin d) (Fin d) ℝ)) + (0, B) := by
        ext <;> simp
      have hB_decomp : B = ∑ i : Fin p, ∑ a : Fin d, ∑ b : Fin d, B i a b •
          Function.update (0 : Fin p → Matrix (Fin d) (Fin d) ℝ) i
            (Matrix.single a b (1 : ℝ)) := by
        ext i a b
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Function.update_apply]
        rw [Finset.sum_eq_single i]
        · simp [Matrix.single_apply, ite_and]
        · intro i' _ hi'; simp [hi'.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsplit, map_add, map_smul, smul_eq_mul, show f (0, B) = g B from rfl]
      conv_lhs => rw [hB_decomp]
      simp only [map_sum, map_smul, smul_eq_mul, tupleFrobInner_def, frobInner_apply]
      have hcomm : ∑ i : Fin p, ∑ a : Fin d, ∑ b : Fin d, B i a b *
          g (Function.update (0 : Fin p → Matrix (Fin d) (Fin d) ℝ) i (Matrix.single a b 1)) =
          ∑ i : Fin p, ∑ a : Fin d, ∑ b : Fin d, M i a b * B i a b :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      rw [hcomm]; ring
    have hα_pos : 0 < α := by
      let C₀ := blockDiagAdj S
      let r₀ := frobInner (tensorLaplacian G d) C₀
      have hr₀_ge : unregularizedCovValue G S ≤ r₀ := by
        rw [hcov_eq]; exact hCopt_least.2 ⟨C₀, blockDiagAdj_mem_covConstraintSet hS, rfl⟩
      have hlt := hft.trans (hfb (r₀, S)
        ⟨C₀, (posSemidef_blockDiagAdj_iff S).mpr hS, le_rfl, blockDiag_blockDiagAdj S⟩)
      rw [hf_eq t S, hf_eq r₀ S] at hlt
      exact pos_of_mul_pos_left (by linarith : 0 < α * (r₀ - t)) (by linarith : 0 ≤ r₀ - t)
    let Λ : Fin p → Matrix (Fin d) (Fin d) ℝ := fun i ↦ α⁻¹ • ((2 : ℝ)⁻¹ • (M i + (M i)ᵀ))
    have hΛ_symm : ∀ i, (Λ i).IsSymm := fun i ↦ by ext a b; simp [Λ, Matrix.transpose_apply]; ring
    have hsym_inner : ∀ B : Fin p → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (B i).IsSymm) → tupleFrobInner Λ B = α⁻¹ * tupleFrobInner M B := fun B hB ↦ by
      simp only [tupleFrobInner_def, Λ, frobInner_smul_left, ← Finset.mul_sum]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hMT : frobInner (M i)ᵀ (B i) = frobInner (M i) (B i) := by
        rw [← frobInner_transpose, Matrix.transpose_transpose, (hB i).eq]
      rw [frobInner_add_left, hMT]; ring
    have hA_psd : (tensorLaplacian G d + blockDiagAdj Λ).PosSemidef := by
      have hA_symm : (tensorLaplacian G d + blockDiagAdj Λ).IsSymm :=
        (tensorLaplacian_isSymm G d).add ((isSymm_blockDiagAdj_iff Λ).mpr hΛ_symm)
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨Matrix.isHermitian_iff_isSymm.mpr hA_symm, fun v ↦ ?_⟩
      let C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := Matrix.vecMulVec v v
      have hC_psd : C.PosSemidef := by
        simpa [C, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
      have hBC_symm : ∀ i : Fin p, (blockDiag C i).IsSymm := fun i ↦ by
        rw [blockDiag_def]
        exact (Matrix.isHermitian_iff_isSymm.mp hC_psd.isHermitian).submatrix (Prod.mk i)
      let c : ℝ := α * frobInner (tensorLaplacian G d) C + tupleFrobInner M (blockDiag C)
      have hc_nonneg : 0 ≤ c := by
        by_contra hneg; rw [not_le] at hneg
        let s : ℝ := max 0 (u / c) + 1
        have hu_lt : u < s * c := by
          have h1 := hfb (s * frobInner (tensorLaplacian G d) C, s • blockDiag C)
            ⟨s • C, hC_psd.smul (by positivity), by rw [frobInner_smul_right], blockDiag_smul s C⟩
          rw [hf_eq, tupleFrobInner_smul_right] at h1; linarith
        have hsc : s * c < u := by
          have := mul_lt_mul_of_neg_right ((le_max_right 0 (u / c)).trans_lt (lt_add_one _)) hneg
          rwa [div_mul_cancel₀ _ hneg.ne] at this
        linarith
      have hinner_nonneg : 0 ≤ frobInner (tensorLaplacian G d + blockDiagAdj Λ) C := by
        rw [frobInner_add_left, frobInner_blockDiagAdj_left, hsym_inner _ hBC_symm]
        have := mul_nonneg (inv_pos.mpr hα_pos).le hc_nonneg
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at this
        exact this
      have hquad : star v ⬝ᵥ (tensorLaplacian G d + blockDiagAdj Λ) *ᵥ v =
          frobInner (tensorLaplacian G d + blockDiagAdj Λ) C := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, frobInner_apply, C,
          Matrix.vecMulVec_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      rwa [hquad]
    have hft_neg : α * t + tupleFrobInner M S < 0 := by
      have hu_neg : u < 0 := by
        simpa [hf_eq] using hfb 0 ⟨0, Matrix.PosSemidef.zero, by simp, blockDiag_zero⟩
      have := hft.trans hu_neg; rwa [hf_eq] at this
    have ht_lt : t < unregularizedDualObj S Λ := by
      rw [unregularizedDualObj_def, sum_frobInner_neg_eq,
        hsym_inner S fun i ↦ (hS i).isHermitian.isSymm]
      have hmul := mul_lt_mul_of_pos_left hft_neg (inv_pos.mpr hα_pos)
      rw [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at hmul
      linarith
    exact ht_lt.le.trans (le_csSup hbdd ⟨Λ, hΛ_symm, hA_psd, rfl⟩)
  exact ⟨hbdd, hne, le_antisymm hle_sup (csSup_le hne hub)⟩

/-- Measure-level strong duality linking `unregularizedOTValue G μ` to
`sSup (unregularizedDualSet G S)` (`prop:dual_problem`, `eq:dual_noreg`). -/
theorem unregularizedOT_strong_duality {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosSemidef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i)) :
    unregularizedOTValue G μ = sSup (unregularizedDualSet G S) :=
  (unregularizedOT_eq_cov G hS hμ).1.trans (unregularized_strong_duality G hS).2.2

end

end Papers.arxiv_2610_40070
