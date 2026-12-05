module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharina Kormann, Murtazo Nazarov, Junjie
   Wen, "Positivity-preserving dynamical low-rank methods for the Vlasov equation",
   arXiv:2606.31662 (v1), https://arxiv.org/abs/2606.31662. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31662.ConservativeCorrectionS
public import Papers.arxiv_2606_31662.PositivityCorrectionKL

/-!
# Intended-Domain Non-Vacuity and Feasibility Sharpness Witnesses

Constructs concrete non-degenerate low-rank Vlasov states demonstrating joint satisfiability of the
main theorems and sharpness of the feasibility remarks in Kormann, Nazarov, and Wen
(`arXiv:2606.31662v1`):

1. **Concrete rank-$2$ low-rank Vlasov state on $4 \times 4$ phase space**:
   orthonormal frames $\mathbf{X}, \mathbf{V} \in \mathbb{R}^{4 \times 2}$
   ($\mathbf{X}^\top\mathbf{X} = \mathbf{I}_2$, $\mathbf{V}^\top\mathbf{V} = \mathbf{I}_2$) and
   invertible core $\widetilde{\mathbf{S}} = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ whose
   uncorrected distribution matrix $\widetilde{\mathbf{F}} = \mathbf{X}\widetilde{\mathbf{S}}
   \mathbf{V}^\top$ exhibits strictly negative entries ($-1/2 < 0$) and momentum drift.
2. **Exact `PP-KL` global minimizer and active-set sparsity witness**:
   explicit optimal correction $\delta\mathbf{K}^\star$ satisfying `IsPositivityKLOpt`, verified
   via row-wise `Optimization.IsQPKKT` with at most $r = 2$ active constraints per row and
   nonnegative corrected distribution
   $(\widetilde{\mathbf{K}} + \delta\mathbf{K}^\star)\mathbf{V}^\top \succeq \mathbf{0}$.
3. **Exact `MMC-PP-S` global minimizer witness**:
   explicit optimal core correction $\delta\mathbf{S}^\star = \begin{pmatrix} 0 & -2 \\ 0 & 0
   \end{pmatrix}$ satisfying `IsMMCPPSOpt` and `IsVectorizedMMCPPSOpt`, simultaneously enforcing
   positivity $\mathbf{X}(\widetilde{\mathbf{S}} + \delta\mathbf{S}^\star)\mathbf{V}^\top \succeq
   \mathbf{0}$, discrete mass conservation $\mathcal{M}_h = 4$, and discrete momentum conservation
   $\mathcal{J}_h = 0$.
4. **Rank-$1$ infeasibility sharpness witness (Remark 2 & Section 6)**:
   a rank-$1$ low-rank state with $\mathbf{V} = \frac{1}{\sqrt{2}}(1, -1)^\top$ where positive-mass
   `MMC-PP-S` (`M₀ > 0`) and $\epsilon$-strict positivity ($\epsilon > 0$) admit no feasible
   rank-$1$ correction, justifying basis switching in Algorithm 2 and rank enrichment in
   Algorithm 3.
5. **Counterexample for the sign discrepancy in `\label{eq:CFPD}` (`vlasov.tex:368–373`)**:
   an explicit rank-$1$ active subproblem ($\mathbf{A}_{\mathcal{S}} = -\mathbf{V} = (-1)$,
   $\mathbf{y}_{\mathcal{S}} = (-1)$) showing that the un-repaired formula
   $-\mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}
   \mathbf{y}_{\mathcal{S}}$ violates both active feasibility and KKT stationarity, whereas
   `closedFormPrimal` satisfies full KKT and global optimality.

## Main declarations

- `Papers.«arxiv-2606.31662».witnessFrameX`, `Papers.«arxiv-2606.31662».witnessFrameV`,
  `Papers.«arxiv-2606.31662».witnessVelocityGrid`, `Papers.«arxiv-2606.31662».witnessCoreS`,
  `Papers.«arxiv-2606.31662».witnessFrameX_orthonormal`,
  `Papers.«arxiv-2606.31662».witnessFrameV_orthonormal`,
  `Papers.«arxiv-2606.31662».witness_uncorrected_has_negative_entry`.
- `Papers.«arxiv-2606.31662».witnessOptimalDeltaK`,
  `Papers.«arxiv-2606.31662».exists_rank2_ppkl_opt_witness`.
- `Papers.«arxiv-2606.31662».witnessOptimalDeltaS`,
  `Papers.«arxiv-2606.31662».exists_rank2_mmcpps_opt_witness`.
- `Papers.«arxiv-2606.31662».exists_rank1_infeasible_witness`.
- `Papers.«arxiv-2606.31662».cfpd_unrepaired_sign_counterexample`.

## Source correspondence

- `vlasov.tex` (`arXiv:2606.31662v1`):
  - Section 3 (`\label{eq:OP}`, `\label{eq:SOPi}`, `\label{eq:CFPD}`, Propositions 1–2, Remark 2).
    In Section 3.2 (`vlasov.tex:368–373`, `\label{eq:CFPD}`),
    `cfpd_unrepaired_sign_counterexample` instantiates the sign discrepancy; see
    `README.md#formalization-notes`.
  - Section 4 (`\label{eq:S_op}`, `\label{eq:QP_S}`, Algorithm 3).
  - Section 6 (`\label{sec:CON}`, feasibility discussion).
-/

@[expose] public section

namespace Papers.arxiv_2606_31662

open Matrix Set Optimization
open scoped BigOperators Matrix.Norms.Frobenius

/-! ### Concrete Rank-2 Low-Rank Vlasov State on $4 \times 4$ Phase Space -/

section Rank2State

/-- Rank-$2$ spatial orthonormal frame $\mathbf{X} \in \mathbb{R}^{4 \times 2}$ with constant
and oscillatory modes. -/
noncomputable def witnessFrameX : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i k ↦
    if k = 0 then (1 / 2 : ℝ) else if i.val < 2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- Rank-$2$ velocity orthonormal frame $\mathbf{V} \in \mathbb{R}^{4 \times 2}$ with even and
odd velocity modes. -/
noncomputable def witnessFrameV : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun j k ↦
    if k = 0 then (1 / 2 : ℝ) else if j.val % 2 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- Discrete velocity grid $\mathbf{v} = (1, -1, 1, -1)^\top \in \mathbb{R}^4$. -/
def witnessVelocityGrid : Fin 4 → ℝ :=
  fun j ↦ if j.val % 2 = 0 then (1 : ℝ) else -(1 : ℝ)

/-- Invertible rank-$2$ core matrix $\widetilde{\mathbf{S}} = \begin{pmatrix} 1 & 2 \\ 0 & 1
\end{pmatrix}$ prior to correction. -/
def witnessCoreS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else 2) else (if j = 0 then 0 else 1)

/-- Verification that `witnessFrameX` has orthonormal columns ($\mathbf{X}^\top \mathbf{X} =
\mathbf{I}_2$). -/
theorem witnessFrameX_orthonormal : HasOrthonormalCols witnessFrameX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessFrameX, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Verification that `witnessFrameV` has orthonormal columns ($\mathbf{V}^\top \mathbf{V} =
\mathbf{I}_2$). -/
theorem witnessFrameV_orthonormal : HasOrthonormalCols witnessFrameV := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessFrameV, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Verification that the uncompressed rank-$2$ distribution $\widetilde{\mathbf{F}} =
\mathbf{X}\widetilde{\mathbf{S}}\mathbf{V}^\top$ contains strictly negative entries
($\widetilde{F}_{0,1} = -1/2 < 0$). -/
theorem witness_uncorrected_has_negative_entry :
    lowRankMatrix witnessFrameX witnessCoreS witnessFrameV 0 1 < 0 := by
  simp [lowRankMatrix_def, witnessFrameX, witnessCoreS, witnessFrameV, Matrix.mul_apply,
    Fin.sum_univ_two]

end Rank2State

/-! ### Exact `PP-KL` Global Minimizer and Active-Set Sparsity Witness -/

section PPKLWitness

/-- Exact optimal $\mathbf{K}$-correction $\delta\mathbf{K}^\star \in \mathbb{R}^{4 \times 2}$
with rows $(1/2, -1/2)$ on rows $0, 1$ and $(0, 0)$ on rows $2, 3$. -/
noncomputable def witnessOptimalDeltaK : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i k ↦
    if i.val < 2 then (if k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0

/-- KKT Lagrange multipliers $\boldsymbol{\lambda}_i \in \mathbb{R}^4_{\ge 0}$ certifying
row-wise optimality of `witnessOptimalDeltaK` with at most $1 \le r = 2$ active constraints per
row. -/
def witnessRowMultiplier (i : Fin 4) : Fin 4 → ℝ :=
  fun j ↦ if i.val < 2 ∧ j = 1 then (2 : ℝ) else 0

private lemma witnessRow_isQPKKT (i : Fin 4) :
    IsQPKKT (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 (-witnessFrameV)
      ((factorK witnessFrameX witnessCoreS * witnessFrameVᵀ) i)
      (witnessOptimalDeltaK i) (witnessRowMultiplier i) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [witnessOptimalDeltaK, factorK_def, witnessFrameX, witnessCoreS, witnessFrameV,
        mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · fin_cases i <;> fin_cases j <;> simp [witnessRowMultiplier]
  · fin_cases i <;> fin_cases j <;>
      simp [witnessOptimalDeltaK, factorK_def, witnessFrameX, witnessCoreS, witnessFrameV,
        witnessRowMultiplier, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · ext k
    fin_cases i <;> fin_cases k <;>
      simp [witnessOptimalDeltaK, witnessFrameV, witnessRowMultiplier, mulVec, dotProduct,
        Function.swap]

/-- **Non-vacuity witness for `PP-KL` (Section 3, Propositions 1 & 2, Algorithm 2)**:
on the non-degenerate rank-$2$ state $(\mathbf{X}, \widetilde{\mathbf{S}}, \mathbf{V})$ whose
uncorrected matrix has negative entries, `witnessOptimalDeltaK` is a global minimizer of
`\label{eq:OP}`, restores entrywise nonnegativity
$(\widetilde{\mathbf{K}} + \delta\mathbf{K}^\star)\mathbf{V}^\top \succeq \mathbf{0}$, and has
at most $1 \le r = 2$ strictly active constraints per row. -/
theorem exists_rank2_ppkl_opt_witness :
    ∃ (X : Matrix (Fin 4) (Fin 2) ℝ) (S_tilde : Matrix (Fin 2) (Fin 2) ℝ)
      (V : Matrix (Fin 4) (Fin 2) ℝ) (δK : Matrix (Fin 4) (Fin 2) ℝ),
      HasOrthonormalCols X ∧ HasOrthonormalCols V ∧
      (∃ i j, lowRankMatrix X S_tilde V i j < 0) ∧
      IsPositivityKLOpt (factorK X S_tilde) V δK ∧
      EntrywiseNonneg ((factorK X S_tilde + δK) * Vᵀ) ∧
      ∀ i : Fin 4, ∀ j : Fin 4, 0 < witnessRowMultiplier i j → j = 1 := by
  have hpsd : (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_nsmul, Matrix.isHermitian_one]
    · rw [smul_mulVec, one_mulVec, dotProduct_smul, nsmul_eq_mul, dotProduct]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k))
  refine ⟨witnessFrameX, witnessCoreS, witnessFrameV, witnessOptimalDeltaK,
    witnessFrameX_orthonormal, witnessFrameV_orthonormal,
    ⟨0, 1, witness_uncorrected_has_negative_entry⟩, ?_, ?_, ?_⟩
  · exact (rowSeparability_opt_iff _ _ _).mpr fun i ↦
      isQPPrimalOpt_of_isQPKKT hpsd (witnessRow_isQPKKT i)
  · exact (isPositivityKLFeasible_iff_entrywiseNonneg _ _ _).mp
      ((rowSeparability_opt_iff _ _ _).mpr fun i ↦
        isQPPrimalOpt_of_isQPKKT hpsd (witnessRow_isQPKKT i)).1
  · intro i j hj
    simp only [witnessRowMultiplier] at hj
    split_ifs at hj with h
    · exact h.2
    · linarith

end PPKLWitness

/-! ### Exact `MMC-PP-S` Global Minimizer Witness -/

section MMCPPSWitness

/-- Exact optimal core correction $\delta\mathbf{S}^\star = \begin{pmatrix} 0 & -2 \\ 0 & 0
\end{pmatrix}$ for `MMC-PP-S` with conserved mass $M_0 = 4$ and momentum $J_0 = 0$. -/
def witnessOptimalDeltaS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -(2 : ℝ) else 0

private def witnessMMCPPSMultiplier :
    ((Fin 4 × Fin 4) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ()) => 0
  | Sum.inr (Sum.inr (Sum.inl ())) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => 0

private lemma witnessMMCPPS_isQPKKT :
    IsQPKKT (2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) 0
      (mmcppsIneqMat witnessFrameX witnessFrameV witnessVelocityGrid)
      (mmcppsIneqRhs witnessFrameX witnessCoreS witnessFrameV witnessVelocityGrid 4 0)
      (Matrix.vec witnessOptimalDeltaS) witnessMMCPPSMultiplier := by
  refine ⟨fun idx ↦ ?_, fun idx ↦ ?_, fun idx ↦ ?_, ?_⟩
  · rcases idx with ⟨j, i⟩ | u | u | u | u
    · fin_cases i <;> fin_cases j <;>
        simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerPositivityMat_def, witnessFrameX,
          witnessCoreS, witnessFrameV, witnessOptimalDeltaS, mulVec, dotProduct,
          Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
        norm_num
    · cases u
      simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerMassMat_def, witnessFrameX,
        witnessCoreS, witnessFrameV, witnessOptimalDeltaS, mulVec, dotProduct, vecMul,
        Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
      norm_num
    · cases u
      simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerMassMat_def, witnessFrameX,
        witnessCoreS, witnessFrameV, witnessOptimalDeltaS, mulVec, dotProduct, vecMul,
        Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
      norm_num
    · cases u
      simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerMomentumMat_def, witnessFrameX,
        witnessCoreS, witnessFrameV, witnessVelocityGrid, witnessOptimalDeltaS, mulVec, dotProduct,
        vecMul, Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
    · cases u
      simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerMomentumMat_def, witnessFrameX,
        witnessCoreS, witnessFrameV, witnessVelocityGrid, witnessOptimalDeltaS, mulVec, dotProduct,
        vecMul, Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
  · rcases idx with _ | u | u | u | u <;> simp [witnessMMCPPSMultiplier]
  · rcases idx with _ | u | u | u | u
    · simp [witnessMMCPPSMultiplier]
    · cases u; simp [witnessMMCPPSMultiplier]
    · cases u; simp [witnessMMCPPSMultiplier]
    · cases u
      simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerMomentumMat_def, witnessFrameX,
        witnessCoreS, witnessFrameV, witnessVelocityGrid, witnessOptimalDeltaS,
        witnessMMCPPSMultiplier, mulVec, dotProduct, vecMul, Matrix.kroneckerMap,
        Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
    · cases u; simp [witnessMMCPPSMultiplier]
  · ext ⟨c, r⟩
    simp only [Pi.add_apply, Pi.zero_apply, zero_add]
    have h2 : ((2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) *ᵥ
        Matrix.vec witnessOptimalDeltaS) (c, r) = 2 * witnessOptimalDeltaS r c := by
      rw [smul_mulVec, one_mulVec, Pi.smul_apply, nsmul_eq_mul]
      rfl
    have hmul : ((mmcppsIneqMat witnessFrameX witnessFrameV witnessVelocityGrid)ᵀ *ᵥ
        witnessMMCPPSMultiplier) (c, r) =
        (witnessVelocityGrid ᵥ* witnessFrameV) c *
          ((fun _ : Fin 4 ↦ (1 : ℝ)) ᵥ* witnessFrameX) r := by
      rw [mulVec, dotProduct, Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))]
      · rw [Matrix.transpose_apply]
        simp [mmcppsIneqMat_def, kroneckerMomentumMat_def, witnessMMCPPSMultiplier]
      · intro b _ hb
        rcases b with _ | u | u | u | u
        · simp [witnessMMCPPSMultiplier]
        · cases u; simp [witnessMMCPPSMultiplier]
        · cases u; simp [witnessMMCPPSMultiplier]
        · cases u; exact absurd rfl hb
        · cases u; simp [witnessMMCPPSMultiplier]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h2, hmul]
    fin_cases c <;> fin_cases r <;>
      simp [witnessOptimalDeltaS, witnessVelocityGrid, witnessFrameV, witnessFrameX,
        vecMul, dotProduct, Fin.sum_univ_four]
    norm_num

/-- **Non-vacuity witness for `MMC-PP-S` (Section 4, `\label{eq:S_op}`, `\label{eq:QP_S}`,
Algorithm 3)**: on the non-degenerate rank-$2$ state $(\mathbf{X}, \widetilde{\mathbf{S}},
\mathbf{V})$ whose uncorrected matrix has negative entries and perturbed momentum $8 \ne 0$,
`witnessOptimalDeltaS` is the global minimizer of both the matrix problem \eqref{eq:S_op} and the
Kronecker-product QP \eqref{eq:QP_S}, simultaneously restoring entrywise nonnegativity
$\mathbf{F} \succeq \mathbf{0}$, discrete mass $\mathcal{M}_h(\mathbf{F}) = 4$, and discrete
momentum $\mathcal{J}_h(\mathbf{F}, \mathbf{v}) = 0$. -/
theorem exists_rank2_mmcpps_opt_witness :
    ∃ (X : Matrix (Fin 4) (Fin 2) ℝ) (S_tilde : Matrix (Fin 2) (Fin 2) ℝ)
      (V : Matrix (Fin 4) (Fin 2) ℝ) (δS : Matrix (Fin 2) (Fin 2) ℝ),
      HasOrthonormalCols X ∧ HasOrthonormalCols V ∧
      (∃ i j, lowRankMatrix X S_tilde V i j < 0) ∧
      IsMMCPPSOpt X S_tilde V witnessVelocityGrid 4 0 δS ∧
      IsVectorizedMMCPPSOpt X S_tilde V witnessVelocityGrid 4 0 (Matrix.vec δS) ∧
      EntrywiseNonneg (lowRankMatrix X (S_tilde + δS) V) ∧
      discreteMass (lowRankMatrix X (S_tilde + δS) V) = 4 ∧
      discreteMomentum witnessVelocityGrid (lowRankMatrix X (S_tilde + δS) V) = 0 := by
  have hpsd : (2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_nsmul, Matrix.isHermitian_one]
    · rw [smul_mulVec, one_mulVec, dotProduct_smul, nsmul_eq_mul, dotProduct]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k))
  have hopt : IsMMCPPSOpt witnessFrameX witnessCoreS witnessFrameV witnessVelocityGrid 4 0
      witnessOptimalDeltaS :=
    (isMMCPPSOpt_iff_isQPPrimalOpt _ _ _ _ _ _ _).mpr
      (isQPPrimalOpt_of_isQPKKT hpsd witnessMMCPPS_isQPKKT)
  obtain ⟨hpos, hmass, hmom⟩ := (isMMCPPSFeasible_iff _ _ _ _ _ _ _).mp hopt.1
  exact ⟨witnessFrameX, witnessCoreS, witnessFrameV, witnessOptimalDeltaS,
    witnessFrameX_orthonormal, witnessFrameV_orthonormal,
    ⟨0, 1, witness_uncorrected_has_negative_entry⟩,
    hopt, (mmcpps_equiv_vectorizedQP _ _ _ _ _ _ _).mp hopt, hpos, hmass, hmom⟩

end MMCPPSWitness

/-! ### Rank-1 Feasibility Sharpness Witness (Remark 2 & Section 6) -/

section FeasibilitySharpness

/-- **Feasibility sharpness witness (Remark 2 & Section 6)**: for a rank-$1$ frame
$\mathbf{V} = \frac{1}{\sqrt{2}}(1, -1)^\top$, any rank-$1$ matrix $\mathbf{F} = \mathbf{K}
\mathbf{V}^\top$ with $\mathbf{F} \succeq \mathbf{0}$ must vanish identically ($\mathbf{F} =
\mathbf{0}$), so neither $\epsilon$-strict positivity ($\epsilon > 0$, Remark 1) nor positive-mass
`MMC-PP-S` ($M_0 > 0$, Section 4) is feasible without switching bases or increasing rank. -/
theorem exists_rank1_infeasible_witness :
    ∃ (X : Matrix (Fin 2) (Fin 1) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
      HasOrthonormalCols X ∧ HasOrthonormalCols V ∧
      (∀ K : Matrix (Fin 2) (Fin 1) ℝ, EntrywiseNonneg (K * Vᵀ) → K * Vᵀ = 0) ∧
      (∀ (S_tilde δS : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 2 → ℝ) {M₀ J₀ : ℝ},
        0 < M₀ → ¬ IsMMCPPSFeasible X S_tilde V v M₀ J₀ δS) := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc_sq : c ^ 2 = 1 / 2 := by
    simp only [c, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then c else -c
  have hX : HasOrthonormalCols X := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, Matrix.mul_apply, of_apply]
    linarith [show c * c + c * c = 2 * c ^ 2 by ring]
  have hV : HasOrthonormalCols V := by
    ext i j
    fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, of_apply, Fin.sum_univ_two]
    linarith [show c * c + -c * -c = 2 * c ^ 2 by ring]
  have hzero : ∀ K : Matrix (Fin 2) (Fin 1) ℝ, EntrywiseNonneg (K * Vᵀ) → K * Vᵀ = 0 := by
    intro K hnn
    ext i j
    have h0 : 0 ≤ K i 0 * c := by
      simpa [V, Matrix.mul_apply, transpose_apply, of_apply] using hnn i 0
    have h1 : K i 0 * c ≤ 0 := by
      have h1' := hnn i 1
      simpa [V, Matrix.mul_apply, transpose_apply, of_apply] using h1'
    have hzero_entry : K i 0 * c = 0 := le_antisymm h1 h0
    fin_cases j
    · change (K * Vᵀ) i 0 = 0
      simp [V, Matrix.mul_apply, of_apply, hzero_entry]
    · change (K * Vᵀ) i 1 = 0
      simp [V, Matrix.mul_apply, of_apply, hzero_entry]
  refine ⟨X, V, hX, hV, hzero, ?_⟩
  intro S_tilde δS v M₀ J₀ hM₀ hfeas
  obtain ⟨hpos, hmass, _⟩ := (isMMCPPSFeasible_iff X S_tilde V v M₀ J₀ δS).mp hfeas
  rw [lowRankMatrix_def] at hpos hmass
  have hF0 : X * (S_tilde + δS) * Vᵀ = 0 := hzero (X * (S_tilde + δS)) hpos
  rw [hF0, discreteMass_zero] at hmass
  linarith

end FeasibilitySharpness

/-! ### Counterexample for the Sign Discrepancy in `\label{eq:CFPD}` (`vlasov.tex:368–373`) -/

section CFPDErratumCounterexample

/-- **Counterexample for `\label{eq:CFPD}` (`vlasov.tex:368–373`, `arXiv:2606.31662v1`)**:
for a rank-$1$ low-rank state $\mathbf{X} = (1)$, $\mathbf{V} = (1)$, $\widetilde{\mathbf{S}} =
(-1)$ on $1 \times 1$ phase space (satisfying $\mathbf{X}^\top\mathbf{X} = \mathbf{I}_1$,
$\mathbf{V}^\top\mathbf{V} = \mathbf{I}_1$, and $\det\widetilde{\mathbf{S}} = -1 \ne 0$), the row
subproblem `\label{eq:SOPi}` has $\mathbf{A}_{\mathcal{S}} = -\mathbf{V} = (-1)$ and
$\mathbf{y}_{\mathcal{S}} = (\widetilde{\mathbf{K}}\mathbf{V}^\top)_0 = (-1)$.
With $\boldsymbol{\mu}^\star = -2(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}
\mathbf{y}_{\mathcal{S}} = (2) > \mathbf{0}$, the un-repaired expression
$\delta\mathbf{K}_{\mathrm{raw}} = \frac{1}{2}\mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star
= -\mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}
\mathbf{y}_{\mathcal{S}} = (-1)$ violates active equality
$\mathbf{A}_{\mathcal{S}}\delta\mathbf{K}_{\mathrm{raw}} = \mathbf{y}_{\mathcal{S}}$, primal
feasibility, and KKT stationarity $2\delta\mathbf{K}_{\mathrm{raw}} +
\mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star = \mathbf{0}$, whereas the repaired step
`closedFormPrimal A_S y_S` $= (1)$ satisfies all KKT and global optimality conditions. -/
theorem cfpd_unrepaired_sign_counterexample :
    ∃ (X : Matrix (Fin 1) (Fin 1) ℝ) (S_tilde : Matrix (Fin 1) (Fin 1) ℝ)
      (V : Matrix (Fin 1) (Fin 1) ℝ),
      HasOrthonormalCols X ∧ HasOrthonormalCols V ∧ IsUnit S_tilde ∧
      let A_S : Matrix (Fin 1) (Fin 1) ℝ := -V
      let y_S : Fin 1 → ℝ := (factorK X S_tilde * Vᵀ) 0
      let muStar : Fin 1 → ℝ := closedFormDual A_S y_S
      let xUnrepaired : Fin 1 → ℝ := (1 / 2 : ℝ) • (A_Sᵀ *ᵥ muStar)
      let xRepaired : Fin 1 → ℝ := closedFormPrimal A_S y_S
      LinearIndependent ℝ A_S ∧
      (0 : ℝ) < muStar 0 ∧
      xUnrepaired = -(A_Sᵀ *ᵥ ((A_S * A_Sᵀ)⁻¹ *ᵥ y_S)) ∧
      (A_S *ᵥ xUnrepaired) 0 ≠ y_S 0 ∧
      ¬ IsQPFeasible A_S y_S xUnrepaired ∧
      (((2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ xUnrepaired + A_Sᵀ *ᵥ muStar : Fin 1 → ℝ) 0) ≠ 0 ∧
      IsQPKKT (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 A_S y_S xRepaired muStar ∧
      IsQPPrimalOpt (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 A_S y_S xRepaired := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S_tilde : Matrix (Fin 1) (Fin 1) ℝ := -1
  let V : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hX : HasOrthonormalCols X := by
    rw [hasOrthonormalCols_def]
    simp [X]
  have hV : HasOrthonormalCols V := by
    rw [hasOrthonormalCols_def]
    simp [V]
  have hS : IsUnit S_tilde := ⟨⟨-1, -1, by norm_num, by norm_num⟩, rfl⟩
  refine ⟨X, S_tilde, V, hX, hV, hS, ?_⟩
  dsimp only
  have hA_S : (-V : Matrix (Fin 1) (Fin 1) ℝ) = -1 := rfl
  have hy_S : (factorK X S_tilde * Vᵀ) 0 = fun _ ↦ (-1 : ℝ) := by
    ext j
    fin_cases j
    simp [factorK_def, X, S_tilde, V]
  have hli : LinearIndependent ℝ (-V : Matrix (Fin 1) (Fin 1) ℝ) := by
    change LinearIndependent ℝ (fun i j ↦ (-V : Matrix (Fin 1) (Fin 1) ℝ) i j)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    simp [V] at h0
    intro i
    fin_cases i
    simpa using h0
  have hgram : ((-V : Matrix (Fin 1) (Fin 1) ℝ) * (-V)ᵀ)⁻¹ = 1 := by
    rw [hA_S]
    have hmul : (-1 : Matrix (Fin 1) (Fin 1) ℝ) * (-1)ᵀ = 1 := by simp
    rw [hmul, inv_one]
  have hmu : closedFormDual (-V) ((factorK X S_tilde * Vᵀ) 0) = fun _ ↦ (2 : ℝ) := by
    ext i
    fin_cases i
    rw [closedFormDual_def, hgram, hy_S]
    simp
  have hx_unrep_val :
      (1 / 2 : ℝ) • ((-V)ᵀ *ᵥ closedFormDual (-V) ((factorK X S_tilde * Vᵀ) 0)) =
        fun _ ↦ (-1 : ℝ) := by
    ext i
    fin_cases i
    rw [hA_S, hmu]
    simp [mulVec, dotProduct]
  have hx_unrep_eq :
      (1 / 2 : ℝ) • ((-V)ᵀ *ᵥ closedFormDual (-V) ((factorK X S_tilde * Vᵀ) 0)) =
        -((-V)ᵀ *ᵥ ((-V * (-V)ᵀ)⁻¹ *ᵥ (factorK X S_tilde * Vᵀ) 0)) := by
    rw [hx_unrep_val, hA_S, hgram, hy_S]
    ext i
    fin_cases i
    simp [mulVec, dotProduct]
  have hrep_val : closedFormPrimal (-V) ((factorK X S_tilde * Vᵀ) 0) = fun _ ↦ (1 : ℝ) := by
    ext i
    fin_cases i
    rw [closedFormPrimal_def, hA_S, hmu]
    simp [mulVec, dotProduct]
  have hkkt :
      IsQPKKT (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 (-V) ((factorK X S_tilde * Vᵀ) 0)
        (closedFormPrimal (-V) ((factorK X S_tilde * Vᵀ) 0))
        (closedFormDual (-V) ((factorK X S_tilde * Vᵀ) 0)) := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · fin_cases j
      rw [hA_S, hrep_val, hy_S]
      simp [mulVec, dotProduct]
    · fin_cases j
      rw [hmu]
      norm_num
    · fin_cases j
      rw [hA_S, hrep_val, hy_S]
      simp [mulVec, dotProduct]
    · ext k
      fin_cases k
      rw [hA_S, hrep_val, hmu]
      simp [mulVec, dotProduct]
  have hpsd : (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_nsmul, Matrix.isHermitian_one]
    · rw [smul_mulVec, one_mulVec, dotProduct_smul, nsmul_eq_mul, dotProduct]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k))
  refine ⟨hli, ?_, hx_unrep_eq, ?_, ?_, ?_, hkkt, isQPPrimalOpt_of_isQPKKT hpsd hkkt⟩
  · rw [hmu]
    norm_num
  · rw [hA_S, hx_unrep_val, hy_S]
    simp [mulVec, dotProduct]
    norm_num
  · intro hfeas
    have h0 := hfeas 0
    rw [hA_S, hx_unrep_val, hy_S] at h0
    simp [mulVec, dotProduct] at h0
    linarith
  · rw [hA_S, hx_unrep_val, hmu]
    simp [mulVec, dotProduct]

end CFPDErratumCounterexample

end Papers.arxiv_2606_31662
