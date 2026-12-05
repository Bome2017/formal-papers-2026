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

public import Papers.arxiv_2610_40070.EntropicReduction

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.Matrix.LogDetConcavity
import TauCeti.Analysis.Matrix.PosDef

/-!
# Karush–Kuhn–Tucker Conditions and Scaling for Weighted and Graph Entropic OT

This module establishes the first-order Karush–Kuhn–Tucker (KKT) characterization of the unique
positive-definite covariance solutions to the weighted and graph entropic multi-marginal optimal
transport problems, together with precision-matrix off-diagonal sparsity and scale-invariance
identities.

## Main declarations

* `frobInner_blockDiagAdj_left`: adjoint identity for `blockDiagAdj` on the left.
* `exists_kkt_weightedSolution`, `weightedSolution_of_kkt`, `weightedSolution_iff_kkt`:
  necessary and sufficient KKT conditions for `weightedSolution w S ε`.
* `weightedSolution_smul_inv`: scale invariance `C_{w, ε} = C_{ε⁻¹ • w, 1}`.
* `exists_kkt_graphSolution`, `graphSolution_of_kkt`, `graphSolution_iff_kkt`:
  specialization of the KKT characterization to `graphSolution G S ε`.
* `blockOffDiag_inv_weightedSolution`, `blockOffDiag_inv_graphSolution`,
  `blockOffDiag_inv_graphSolution_eq_zero`, `graphSolution_mem_graphicalModelClass`:
  off-diagonal precision block formulas and membership of `graphSolution G S ε` in
  `GraphicalModelClass G S`.

## Source correspondence

* Section 2.3 (`multimargins_main.tex:145-154`, `thm:graph_transport_optimality_condition`,
  `eq:kkt_conditions`).
* Section 2.4 (`multimargins_main.tex:200-204`, `subsec:weighted`).
* Section 3.1 (`multimargins_main.tex:229,242-243`, `prop:identifiability` scaling remark).

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open Matrix Filter Topology

public section

/-! ### Block-Diagonal Adjoint Identity -/

/-- Adjointness between `blockDiagAdj` and `blockDiag` written with `blockDiagAdj` on the left. -/
theorem frobInner_blockDiagAdj_left {p d : ℕ} (Λ : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    frobInner (blockDiagAdj Λ) M = tupleFrobInner Λ (blockDiag M) :=
  (tupleFrobInner_blockDiag Λ M).symm

/-! ### Weighted KKT Characterization and Scaling -/

private lemma weightedCovObj_hasDerivAt_add_smul {p d : ℕ} (w : WeightTuple p d) (ε : ℝ)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.PosDef)
    (H : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    HasDerivAt (fun t : ℝ ↦ weightedCovObj w ε (C + t • H))
      (frobInner (weightedLaplacian w) H - ε * (C⁻¹ * H).trace) 0 := by
  have hobj : (fun t : ℝ ↦ weightedCovObj w ε (C + t • H)) =
      fun t : ℝ ↦ (frobInner (weightedLaplacian w) C + t * frobInner (weightedLaplacian w) H) -
        ε * Real.log (C + t • H).det := by
    funext t
    rw [weightedCovObj_def, frobInner_add_right, frobInner_smul_right]
  have hlin := ((hasDerivAt_id (0 : ℝ)).mul_const (frobInner (weightedLaplacian w) H)).const_add
    (frobInner (weightedLaplacian w) C)
  have hlog : HasDerivAt (fun t : ℝ ↦ ε * Real.log (C + t • H).det)
      (ε * (C⁻¹ * H).trace) 0 :=
    (Matrix.hasDerivAt_log_det_add_smul hC H).const_mul ε
  rw [hobj]
  exact (hlin.sub hlog).congr_deriv (by simp)

private lemma frobInner_sub_weighted_eq_zero {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {H : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hH_symm : H.IsSymm)
    (hH_diag : blockDiag H = 0) :
    frobInner (ε • (weightedSolution w S ε)⁻¹ - weightedLaplacian w) H = 0 := by
  set C := weightedSolution w S ε
  have hC_pd : C.PosDef := weightedSolution_posDef w hε hS
  have hC_diag : blockDiag C = S := weightedSolution_blockDiag w hε hS
  let Cs : selfAdjoint (Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :=
    ⟨C, Matrix.isHermitian_iff_isSelfAdjoint.mp hC_pd.isHermitian⟩
  let Hs : selfAdjoint (Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :=
    ⟨H, Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_iff_isSymm.mpr hH_symm)⟩
  let path : ℝ → selfAdjoint (Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) := fun t ↦ Cs + t • Hs
  have hpath_cont : Continuous path :=
    continuous_induced_rng.mpr (show Continuous (fun t : ℝ ↦ C + t • H) by fun_prop)
  have hev_pd : ∀ᶠ t : ℝ in 𝓝 0, (C + t • H).PosDef :=
    ((Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin p × Fin d) (𝕜 := ℝ)).preimage
      hpath_cont).mem_nhds (by simpa [path, Cs] using hC_pd)
  have hev_min : ∀ᶠ t : ℝ in 𝓝 0, weightedCovObj w ε C ≤ weightedCovObj w ε (C + t • H) := by
    refine hev_pd.mono fun t hpd ↦ ?_
    have hmem : C + t • H ∈ CovConstraintSet S := by
      refine mem_covConstraintSet_iff.mpr ⟨hpd.posSemidef, ?_⟩
      rw [blockDiag_add, blockDiag_smul, hC_diag, hH_diag, smul_zero, add_zero]
    exact weightedSolution_isMin w hε hS hmem hpd
  have hloc : IsLocalMin (fun t : ℝ ↦ weightedCovObj w ε (C + t • H)) 0 := by
    simpa only [IsLocalMin, IsMinFilter, zero_smul, add_zero] using hev_min
  have hzero : frobInner (weightedLaplacian w) H - ε * (C⁻¹ * H).trace = 0 :=
    hloc.hasDerivAt_eq_zero (weightedCovObj_hasDerivAt_add_smul w ε hC_pd H)
  have htr : frobInner (ε • C⁻¹) H = ε * (C⁻¹ * H).trace := by
    rw [frobInner_eq_trace_mul_of_isSymm hH_symm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [frobInner_sub_left, htr]
  linarith

/-- Necessary KKT optimality conditions for `weightedSolution w S ε` (`subsec:weighted`):
there exists a tuple `Λ` of symmetric `d × d` dual blocks such that
`weightedLaplacian w + blockDiagAdj Λ` is positive definite and equals `ε • C⁻¹`. -/
theorem exists_kkt_weightedSolution {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (Λ i).IsSymm) ∧
        (weightedLaplacian w + blockDiagAdj Λ).PosDef ∧
        ε • (weightedSolution w S ε)⁻¹ = weightedLaplacian w + blockDiagAdj Λ ∧
        weightedSolution w S ε = ε • (weightedLaplacian w + blockDiagAdj Λ)⁻¹ ∧
        blockDiag (weightedSolution w S ε) = S := by
  set C := weightedSolution w S ε
  have hC_pd : C.PosDef := weightedSolution_posDef w hε hS
  have hC_diag : blockDiag C = S := weightedSolution_blockDiag w hε hS
  set M : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := ε • C⁻¹ - weightedLaplacian w
  let Λ : Fin p → Matrix (Fin d) (Fin d) ℝ := blockDiag M
  let H : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := M - blockDiagAdj Λ
  have hCinv_symm : C⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC_pd.inv.isHermitian
  have hM_symm : M.IsSymm := (hCinv_symm.smul ε).sub (weightedLaplacian_isSymm w)
  have hΛ_symm : ∀ i, (Λ i).IsSymm := fun i ↦ by
    rw [show Λ i = M.submatrix (Prod.mk i) (Prod.mk i) from blockDiag_def M i]
    exact hM_symm.submatrix (Prod.mk i)
  have hAdj_symm : (blockDiagAdj Λ).IsSymm := (isSymm_blockDiagAdj_iff Λ).mpr hΛ_symm
  have hH_symm : H.IsSymm := hM_symm.sub hAdj_symm
  have hH_diag : blockDiag H = 0 := by
    simp only [H, Λ, blockDiag_sub, blockDiag_blockDiagAdj, sub_self]
  have hMH : frobInner M H = 0 := frobInner_sub_weighted_eq_zero w hε hS hH_symm hH_diag
  have hH_norm : frobNormSq H = 0 := by
    rw [frobNormSq_def]
    conv_lhs => rw [show H = M - blockDiagAdj Λ from rfl]
    rw [frobInner_sub_left, hMH, frobInner_blockDiagAdj_left, hH_diag, tupleFrobInner_zero_right,
      sub_zero]
  have hH_zero : H = 0 := (frobNormSq_eq_zero_iff H).mp hH_norm
  have hkkt : ε • C⁻¹ = weightedLaplacian w + blockDiagAdj Λ := by
    have hM_eq : M = blockDiagAdj Λ := sub_eq_zero.mp hH_zero
    exact eq_add_of_sub_eq' hM_eq
  have hL_pd : (weightedLaplacian w + blockDiagAdj Λ).PosDef := by
    rw [← hkkt]
    exact hC_pd.inv.smul hε
  have hC_inv : C = ε • (weightedLaplacian w + blockDiagAdj Λ)⁻¹ := by
    have hmul : (weightedLaplacian w + blockDiagAdj Λ) * (ε⁻¹ • C) = 1 := by
      rw [← hkkt, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul,
        Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC_pd.det_pos.ne')]
    rw [Matrix.inv_eq_right_inv hmul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  exact ⟨Λ, hΛ_symm, hL_pd, hkkt, hC_inv, hC_diag⟩

/-- Sufficient KKT optimality condition for `weightedSolution w S ε` (`subsec:weighted`). -/
theorem weightedSolution_of_kkt {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC_mem : C ∈ CovConstraintSet S)
    (hC_pd : C.PosDef)
    (hkkt : ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (Λ i).IsSymm) ∧ ε • C⁻¹ = weightedLaplacian w + blockDiagAdj Λ) :
    C = weightedSolution w S ε := by
  obtain ⟨Λ, _, hEq⟩ := hkkt
  refine eq_weightedSolution_of_isMin w hε hS hC_mem hC_pd fun B hB_mem hB_pd ↦ ?_
  have hlog : ε * (Real.log B.det - Real.log C.det) ≤ ε * (C⁻¹ * (B - C)).trace :=
    mul_le_mul_of_nonneg_left (Matrix.PosDef.logDet_sub_le_trace_inv_mul hC_pd hB_pd) hε.le
  have hBC_symm : (B - C).IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp hB_pd.isHermitian).sub
      (Matrix.isHermitian_iff_isSymm.mp hC_pd.isHermitian)
  have hBC_diag : blockDiag (B - C) = 0 := by
    rw [blockDiag_sub, (mem_covConstraintSet_iff.mp hB_mem).2,
      (mem_covConstraintSet_iff.mp hC_mem).2, sub_self]
  have htr : ε * (C⁻¹ * (B - C)).trace =
      frobInner (weightedLaplacian w) B - frobInner (weightedLaplacian w) C := by
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hEq,
      ← frobInner_eq_trace_mul_of_isSymm hBC_symm, frobInner_add_left,
      frobInner_blockDiagAdj_left, hBC_diag, tupleFrobInner_zero_right, add_zero,
      frobInner_sub_right]
  rw [htr] at hlog
  rw [weightedCovObj_def, weightedCovObj_def]
  linarith

/-- KKT characterization of the unique weighted entropic covariance solution (`subsec:weighted`). -/
theorem weightedSolution_iff_kkt {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} :
    C = weightedSolution w S ε ↔
      C.PosDef ∧ blockDiag C = S ∧
        ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
          (∀ i, (Λ i).IsSymm) ∧ ε • C⁻¹ = weightedLaplacian w + blockDiagAdj Λ := by
  constructor
  · rintro rfl
    obtain ⟨Λ, hΛ_symm, _, hkkt, _, hdiag⟩ := exists_kkt_weightedSolution w hε hS
    exact ⟨weightedSolution_posDef w hε hS, hdiag, Λ, hΛ_symm, hkkt⟩
  · rintro ⟨hC_pd, hdiag, hkkt⟩
    exact weightedSolution_of_kkt w hε hS (mem_covConstraintSet_iff.mpr ⟨hC_pd.posSemidef, hdiag⟩)
      hC_pd hkkt

/-- Scale invariance of the weighted entropic solution: `C_{w, ε} = C_{ε⁻¹ • w, 1}`
(`prop:identifiability` scaling remark). -/
theorem weightedSolution_smul_inv {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    weightedSolution w S ε = weightedSolution (ε⁻¹ • w) S 1 := by
  obtain ⟨Λ, hΛ_symm, _, hkkt, _, _⟩ := exists_kkt_weightedSolution w hε hS
  refine weightedSolution_of_kkt (ε⁻¹ • w) zero_lt_one hS
    (weightedSolution_mem w hε hS) (weightedSolution_posDef w hε hS)
    ⟨ε⁻¹ • Λ, fun i ↦ (hΛ_symm i).smul ε⁻¹, ?_⟩
  rw [one_smul, weightedLaplacian_smul, blockDiagAdj_smul, ← smul_add, ← hkkt, smul_smul,
    inv_mul_cancel₀ hε.ne', one_smul]

/-! ### Graph KKT Conditions and Precision Sparsity -/

/-- Necessary KKT optimality conditions for `graphSolution G S ε`
(`thm:graph_transport_optimality_condition`, `eq:kkt_conditions`). -/
theorem exists_kkt_graphSolution {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (Λ i).IsSymm) ∧
        (tensorLaplacian G d + blockDiagAdj Λ).PosDef ∧
        ε • (graphSolution G S ε)⁻¹ = tensorLaplacian G d + blockDiagAdj Λ ∧
        graphSolution G S ε = ε • (tensorLaplacian G d + blockDiagAdj Λ)⁻¹ ∧
        blockDiag (graphSolution G S ε) = S := by
  rw [graphSolution_def, ← weightedLaplacian_defaultGraphWeights G d]
  exact exists_kkt_weightedSolution (defaultGraphWeights G d) hε hS

/-- Sufficient KKT optimality condition for `graphSolution G S ε`
(`thm:graph_transport_optimality_condition`, `eq:kkt_conditions`). -/
theorem graphSolution_of_kkt {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC_mem : C ∈ CovConstraintSet S)
    (hC_pd : C.PosDef)
    (hkkt : ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (Λ i).IsSymm) ∧ ε • C⁻¹ = tensorLaplacian G d + blockDiagAdj Λ) :
    C = graphSolution G S ε := by
  rw [graphSolution_def]
  rw [← weightedLaplacian_defaultGraphWeights G d] at hkkt
  exact weightedSolution_of_kkt (defaultGraphWeights G d) hε hS hC_mem hC_pd hkkt

/-- KKT characterization of the unique graph entropic covariance solution
(`thm:graph_transport_optimality_condition`, `eq:kkt_conditions`). -/
theorem graphSolution_iff_kkt {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} :
    C = graphSolution G S ε ↔
      C.PosDef ∧ blockDiag C = S ∧
        ∃ Λ : Fin p → Matrix (Fin d) (Fin d) ℝ,
          (∀ i, (Λ i).IsSymm) ∧ ε • C⁻¹ = tensorLaplacian G d + blockDiagAdj Λ := by
  rw [graphSolution_def, ← weightedLaplacian_defaultGraphWeights G d]
  exact weightedSolution_iff_kkt (defaultGraphWeights G d) hε hS

/-- Off-diagonal precision blocks of the weighted entropic covariance solution (`subsec:weighted`):
`(C_w^ε)⁻¹_{ij} = -ε⁻¹ • w_{ij}` for `i ≠ j`. -/
theorem blockOffDiag_inv_weightedSolution {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {i j : Fin p} (hij : i ≠ j) :
    blockOffDiag (weightedSolution w S ε)⁻¹ i j = (-ε⁻¹) • w.val i j := by
  obtain ⟨Λ, _, _, hkkt, _, _⟩ := exists_kkt_weightedSolution w hε hS
  have hinv : (weightedSolution w S ε)⁻¹ = ε⁻¹ • (weightedLaplacian w + blockDiagAdj Λ) := by
    rw [← hkkt, inv_smul_smul₀ hε.ne']
  rw [hinv, blockOffDiag_smul, blockOffDiag_add, blockOffDiag_weightedLaplacian_of_ne w hij,
    blockOffDiag_blockDiagAdj_of_ne Λ hij, add_zero, smul_neg, neg_smul]

/-- Off-diagonal precision blocks of the graph entropic covariance solution
(`multimargins_main.tex:229`): `(C_G^ε)⁻¹_{ij} = -ε⁻¹ 1_{i ~ j} I_d` for `i ≠ j`. -/
theorem blockOffDiag_inv_graphSolution {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {i j : Fin p} (hij : i ≠ j) :
    blockOffDiag (graphSolution G S ε)⁻¹ i j =
      if G.Adj i j then (-ε⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) else 0 := by
  rw [graphSolution_def, blockOffDiag_inv_weightedSolution (defaultGraphWeights G d) hε hS hij,
    defaultGraphWeights_val]
  by_cases hadj : G.Adj i j <;> simp [hadj]

/-- Vanishing of off-graph precision blocks of `graphSolution G S ε`. -/
theorem blockOffDiag_inv_graphSolution_eq_zero {p d : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) {i j : Fin p} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    blockOffDiag (graphSolution G S ε)⁻¹ i j = 0 := by
  rw [blockOffDiag_inv_graphSolution G hε hS hij, ite_eq_right_iff]
  intro hadj
  exact absurd hadj hnadj

/-- The graph entropic covariance solution belongs to `GraphicalModelClass G S`
(`multimargins_main.tex:229`). -/
theorem graphSolution_mem_graphicalModelClass {p d : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    graphSolution G S ε ∈ GraphicalModelClass G S :=
  mem_graphicalModelClass_iff.mpr
    ⟨graphSolution_posDef G hε hS, graphSolution_blockDiag G hε hS,
      fun _ _ hij hnadj ↦ blockOffDiag_inv_graphSolution_eq_zero G hε hS hij hnadj⟩

end

end Papers.arxiv_2610_40070
