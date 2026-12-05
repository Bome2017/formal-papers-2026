module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjiao Zhu, Xianchao Xiu, Yongyang Xiong,
   Wanquan Liu, "An Alternating Minimization Algorithm for Federated Sparse Orthogonal
   Nonnegative Matrix Factorization", arXiv:2610.21455 (v1), https://arxiv.org/abs/2610.21455.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21455.Convergence

/-!
# Joint Intended-Domain Non-Vacuity Witnesses and Source-Errata Counterexamples

Constructs explicit Algorithm 2 trajectories on canonical `Matrix` carriers:

1. **Multi-rank intended-domain non-vacuity witness** (`nonvacuitySeq`, `nonvacuity_example`,
   `nonvacuity_theorems_instantiated`): a heterogeneous two-client (`m = 2`, `τ = 2`, `r = 2`,
   `d_p = 3`, `n = 3`, `r < n`) trajectory with `X 0 ≠ X 1`, `∀ p, X p ≠ 0`, and non-zero
   post-proximal shared iterates `V s ≠ 0` (`Vloc p s k ≠ 0`) simultaneously satisfying
   `IsAlg2Trajectory`, `HasCrossULip`, `HasBasisGlobalMin`, `HasBoundedProxSubgrad`,
   `HasBoundedAnalysisProxSubgrad`, and `Alg2ParamConditions`.
2. **Formalization-note counterexamples** (referenced in `README.md#formalization-notes`):
   - `hasBoundedProxSubgrad_not_imp_analysis`: an explicit Algorithm 2 trajectory (`m = 1`,
     `τ = 2`, `r = 2`, `d = 2`, `n = 1`) satisfying `IsAlg2Trajectory`, `HasCrossULip`,
     `HasBasisGlobalMin`, `Alg2ParamConditions`, `∀ p, seq.X p ≠ 0`, and
     `HasBoundedProxSubgrad seq 10` (every server proximal step `‖(Vbar^s - V^s) / \tilde{η}‖_F` is
     at most `10`) for which `¬ HasBoundedAnalysisProxSubgrad seq 10`
     (`‖vpgdSubgrad 1 0‖_F^2 = 104 > 10^2`).
   - `zeroDataSeq_c3_neg`: an explicit multi-client trajectory with `∀ p, seq.X p = 0`
     (`L_{3,a} = 0`) satisfying `IsAlg2Trajectory`, `HasCrossULip`, `HasBasisGlobalMin`,
     `HasBoundedProxSubgrad`, `HasBoundedAnalysisProxSubgrad`, and `Alg2ParamConditions` on which
     `seq.c3 L₁ < 0`.
   - `mixedZeroClientSeq_L3_min_eq_zero`: an explicit heterogeneous two-client trajectory
     (`X 0 ≠ 0`, `X 1 = 0`) satisfying all Theorem 2 hypotheses on which `seq.L3_min = 0` while
     `0 < seq.L3_max` and `0 < seq.L3_minPos`.

## Main declarations

- `Papers.«arxiv-2610.21455».nonvacuitySeq`, `nonvacuity_example`,
  `nonvacuity_theorems_instantiated`.
- `Papers.«arxiv-2610.21455».hasBoundedProxSubgrad_not_imp_analysis`.
- `Papers.«arxiv-2610.21455».zeroDataSeq_c3_neg`.
- `Papers.«arxiv-2610.21455».mixedZeroClientSeq_L3_min_eq_zero`.

## Source correspondence

Joint consistency and boundary-case verification for `JOTA.tex` (`arXiv:2610.21455v1`).
See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_21455

section MultiRankNonVacuityWitness

private def mrU (p : Fin 2) : Matrix (Fin 3) (Fin 2) ℝ :=
  if p = 0 then
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
  else
    Matrix.of fun i j ↦ if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0

private def mrVstar : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

private def mrTarget : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 3 / 2 else 0

private def mrX (p : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  mrU p * mrTarget

private def mrVbar : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 26 / 25 else 0

private def mrVhat (k : ℕ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 + (k : ℝ) / 100 else 0

private lemma mrU_mem_orth (p : Fin 2) : mrU p ∈ orthogonalNonnegSet 3 2 := by
  rw [mem_orthogonalNonnegSet_iff]
  refine ⟨mem_nonnegMatrices_iff.2 fun i j ↦ ?_, ?_⟩
  · fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [mrU]
  · rw [Matrix.isOrthonormalCols_iff]
    ext a b
    fin_cases p <;> fin_cases a <;> fin_cases b <;> simp [mrU, Matrix.mul_apply]

private lemma mrTarget_mem_nonneg : mrTarget ∈ nonnegMatrices (Fin 2) (Fin 3) := by
  rw [mem_nonnegMatrices_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mrTarget] <;> norm_num

private lemma mrVbar_mem_nonneg : mrVbar ∈ nonnegMatrices (Fin 2) (Fin 3) := by
  rw [mem_nonnegMatrices_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mrVbar] <;> norm_num

private lemma mrVstar_ne_zero : mrVstar ≠ 0 := by
  intro h
  have h0 : mrVstar 0 0 = (0 : Matrix (Fin 2) (Fin 3) ℝ) 0 0 := congrFun (congrFun h 0) 0
  simp [mrVstar] at h0

private lemma mrX_mem_nonneg (p : Fin 2) : mrX p ∈ nonnegMatrices (Fin 3) (Fin 3) := by
  rw [mem_nonnegMatrices_iff]
  intro i j
  dsimp [mrX]
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (mem_nonnegMatrices_iff.1 (mem_orthogonalNonnegSet_iff.1 (mrU_mem_orth p)).1 i a)
      (mem_nonnegMatrices_iff.1 mrTarget_mem_nonneg a j)

private lemma mrX_zero_ne_one : mrX 0 ≠ mrX 1 := by
  intro h
  have h0 : mrX 0 0 0 = mrX 1 0 0 := congrFun (congrFun h 0) 0
  simp [mrX, mrU, mrTarget, Matrix.mul_apply] at h0

private lemma norm_mrX_sq (p : Fin 2) : ‖mrX p‖ ^ 2 = 9 / 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  fin_cases p <;>
    simp [mrX, mrU, mrTarget, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    norm_num

private lemma norm_mrX (p : Fin 2) : ‖mrX p‖ = 3 / Real.sqrt 2 := by
  have hsq : ‖mrX p‖ ^ 2 = (3 / Real.sqrt 2) ^ 2 := by
    rw [norm_mrX_sq p, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq

private lemma mrX_ne_zero (p : Fin 2) : mrX p ≠ 0 := by
  intro h
  have hsq := norm_mrX_sq p
  rw [h, norm_zero] at hsq
  norm_num at hsq

private lemma gradV_mr_at_Vstar (p : Fin 2) :
    gradVLocalLoss (mrX p) (mrU p) mrVstar =
      Matrix.of fun i j ↦ if i.1 = j.1 then -1 else 0 := by
  have horth : (mrU p).IsOrthonormalCols := (mem_orthogonalNonnegSet_iff.1 (mrU_mem_orth p)).2
  rw [gradVLocalLoss_of_isOrthonormalCols (mrX p) horth mrVstar]
  have hUX : (mrU p)ᵀ * mrX p = mrTarget := by
    rw [mrX, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.1 horth, Matrix.one_mul]
  rw [hUX]
  ext i j
  simp only [mrVstar, mrTarget, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> norm_num

private lemma norm_diag_row (c : ℝ) (hc : 0 ≤ c) (i : Fin 2) :
    ‖(WithLp.toLp 2 (fun j : Fin 3 ↦ if i.1 = j.1 then c else 0) :
        EuclideanSpace ℝ (Fin 3))‖ = c := by
  have hsq : ‖(WithLp.toLp 2 (fun j : Fin 3 ↦ if i.1 = j.1 then c else 0) :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> simp [Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) hc).1 hsq

private lemma prox_diag_eq_mrVstar {η : ℝ} (hη : 0 < η) :
    sparseNonnegProx 1 η (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      if i.1 = j.1 then 1 + η else 0) = mrVstar := by
  have hnn : 0 ≤ 1 + η := by linarith
  rw [sparseNonnegProx_eq_rowSoftThresh_posPart zero_le_one hη]
  have hpos : posPartMatrix (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      if i.1 = j.1 then 1 + η else 0) =
      Matrix.of fun i j ↦ if i.1 = j.1 then 1 + η else 0 := by
    ext i j
    simp only [posPartMatrix_apply, Matrix.of_apply]
    split_ifs <;> simp [max_eq_left hnn]
  rw [hpos]
  ext i j
  rw [rowSoftThresh_apply]
  have hrow : (Matrix.of fun (a : Fin 2) (b : Fin 3) ↦ if a.1 = b.1 then 1 + η else 0) i =
      fun b : Fin 3 ↦ if i.1 = b.1 then 1 + η else 0 := rfl
  rw [hrow, norm_diag_row (1 + η) hnn i, mul_one]
  have h1 : 1 - η / (1 + η) = (1 + η)⁻¹ := by
    have hne : 1 + η ≠ 0 := by linarith
    field_simp [hne]; ring
  rw [h1, max_eq_left (inv_nonneg.2 hnn)]
  simp only [mrVstar, Matrix.of_apply]
  split_ifs
  · exact inv_mul_cancel₀ (by linarith)
  · simp

private lemma isMinOn_mrU (p : Fin 2) :
    IsMinOn (fun U ↦ basisSubproblemObj (mrX p) mrVstar 2000 (mrU p) U)
      (orthogonalNonnegSet 3 2) (mrU p) := by
  intro U hU
  change basisSubproblemObj (mrX p) mrVstar 2000 (mrU p) (mrU p) ≤
    basisSubproblemObj (mrX p) mrVstar 2000 (mrU p) U
  have horth_U : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.1 (mem_orthogonalNonnegSet_iff.1 hU).2
  have horth_mrU : (mrU p)ᵀ * mrU p = 1 :=
    Matrix.isOrthonormalCols_iff.1 (mem_orthogonalNonnegSet_iff.1 (mrU_mem_orth p)).2
  have hnorm_UV : ∀ W : Matrix (Fin 3) (Fin 2) ℝ, Wᵀ * W = 1 → ‖W * mrVstar‖ ^ 2 = 2 := by
    intro W hW
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have htr : ∑ i : Fin 3, ∑ j : Fin 3, (W * mrVstar) i j * (W * mrVstar) i j =
        Matrix.trace (mrVstar * mrVstarᵀ * (Wᵀ * W)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    rw [htr, hW, Matrix.mul_one]
    simp [mrVstar, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hloss_diff : localLoss (mrX p) (mrU p) mrVstar - localLoss (mrX p) U mrVstar =
      -(3 : ℝ) * ∑ k : Fin 2, (((mrU p)ᵀ * (mrU p - U)) k k) := by
    rw [localLoss_def, localLoss_def,
      norm_sub_sq_real (mrX p) (mrU p * mrVstar),
      norm_sub_sq_real (mrX p) (U * mrVstar),
      hnorm_UV (mrU p) horth_mrU, hnorm_UV U horth_U]
    have hinner : ∀ W : Matrix (Fin 3) (Fin 2) ℝ,
        ⟪mrX p, W * mrVstar⟫_ℝ = (3 / 2 : ℝ) * ∑ k : Fin 2, ((mrU p)ᵀ * W) k k := by
      intro W
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      fin_cases p <;>
        simp [mrX, mrU, mrTarget, mrVstar, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_three] <;>
        ring
    rw [hinner (mrU p), hinner U]
    simp only [Matrix.mul_sub, Matrix.sub_apply, Fin.sum_univ_two]
    ring
  have horth_diff : ∑ k : Fin 2, (((mrU p)ᵀ * (mrU p - U)) k k) =
      (1 / 2 : ℝ) * ‖U - mrU p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hU1 : ∑ i : Fin 3, ∑ j : Fin 2, U i j * U i j = 2 := by
      have h0 := congrFun (congrFun horth_U 0) 0
      have h1 := congrFun (congrFun horth_U 1) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply_eq] at h0 h1
      simp only [Fin.sum_univ_three, Fin.sum_univ_two]
      linarith
    have hmr1 : ∑ i : Fin 3, ∑ j : Fin 2, mrU p i j * mrU p i j = 2 := by
      have h0 := congrFun (congrFun horth_mrU 0) 0
      have h1 := congrFun (congrFun horth_mrU 1) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply_eq] at h0 h1
      simp only [Fin.sum_univ_three, Fin.sum_univ_two]
      linarith
    have hcross : ∑ k : Fin 2, (((mrU p)ᵀ * (mrU p - U)) k k) =
        ∑ i : Fin 3, ∑ j : Fin 2, mrU p i j * mrU p i j -
          ∑ i : Fin 3, ∑ j : Fin 2, mrU p i j * U i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
        Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    have hnorm_exp : ∑ i : Fin 3, ∑ j : Fin 2, (U - mrU p) i j * (U - mrU p) i j =
        ∑ i : Fin 3, ∑ j : Fin 2, U i j * U i j +
          ∑ i : Fin 3, ∑ j : Fin 2, mrU p i j * mrU p i j -
          2 * ∑ i : Fin 3, ∑ j : Fin 2, mrU p i j * U i j := by
      simp only [Matrix.sub_apply, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    rw [hcross, hnorm_exp, hU1, hmr1]
    ring
  rw [basisSubproblemObj_def, basisSubproblemObj_def, sub_self, norm_zero, zero_pow two_ne_zero,
    mul_zero, add_zero]
  have hle : localLoss (mrX p) (mrU p) mrVstar - localLoss (mrX p) U mrVstar ≤
      (2000 / 2 : ℝ) * ‖U - mrU p‖ ^ 2 := by
    rw [hloss_diff, horth_diff]
    nlinarith [sq_nonneg ‖U - mrU p‖]
  linarith

/-- Multi-rank (`m = 2`, `τ = 2`, `r = 2`, `d_p = 3`, `n = 3`) Algorithm 2 trajectory with
heterogeneous nonzero data matrices `X 0 ≠ X 1` and nonzero shared factor `V s = mrVstar ≠ 0`. -/
def nonvacuitySeq : FedSONMFSeq 2 (fun _ ↦ 3) 2 3 where
  τ := 2
  α := 1 / 100
  ηg := 2
  μ := 1
  ρ₁ := 2000
  X := mrX
  U := fun p _ _ ↦ mrU p
  Vbar := fun _ ↦ mrVbar
  V := fun _ ↦ mrVstar
  Vhat := fun _ _ k ↦ mrVhat k
  Vloc := fun _ _ _ ↦ mrVstar
  C := fun _ _ ↦ 0

private lemma nonvacuitySeq_ηTilde : nonvacuitySeq.ηTilde = 1 / 25 := by
  rw [FedSONMFSeq.ηTilde_def]
  simp [nonvacuitySeq]
  norm_num

private lemma nonvacuitySeq_localAvgGrad (p : Fin 2) {s : ℕ} (hs : 1 ≤ s) :
    nonvacuitySeq.localAvgGrad p s = Matrix.of fun i j ↦ if i.1 = j.1 then -1 else 0 := by
  rw [nonvacuitySeq.localAvgGrad_of_pos p hs]
  dsimp [nonvacuitySeq]
  rw [Finset.sum_range_succ, Finset.sum_range_one, gradV_mr_at_Vstar p]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- Joint intended-domain non-vacuity witness: there exists a genuine multi-client, multi-rank
(`m = 2`, `τ = 2`, `r = 2`, `d_p = 3`, `n = 3`, `r < n`) federated alternating-minimization
trajectory with heterogeneous nonzero data matrices `X 0 ≠ X 1` and nonzero post-proximal iterates
`V s ≠ 0` simultaneously satisfying `IsAlg2Trajectory`, `HasCrossULip`, `HasBasisGlobalMin`,
`HasBoundedProxSubgrad`, `HasBoundedAnalysisProxSubgrad`, and `Alg2ParamConditions`. -/
theorem nonvacuity_example :
    ∃ (seq : FedSONMFSeq 2 (fun _ ↦ 3) 2 3) (L₁ : Fin 2 → ℝ) (ch : ℝ),
      seq.X 0 ≠ seq.X 1 ∧
      (∀ p, seq.X p ≠ 0) ∧
      (∀ s, 1 ≤ s → seq.V s ≠ 0) ∧
      IsAlg2Trajectory seq ∧
      HasCrossULip seq L₁ ∧
      HasBasisGlobalMin seq ∧
      HasBoundedProxSubgrad seq ch ∧
      HasBoundedAnalysisProxSubgrad seq ch ∧
      Alg2ParamConditions seq L₁ := by
  have hparam_hold : Alg2ParamConditions nonvacuitySeq (fun _ ↦ 1) := by
    rw [alg2ParamConditions_iff, nonvacuitySeq_ηTilde]
    have hL1 : FedSONMFSeq.L1_max (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
      rw [FedSONMFSeq.L1_max_def]; simp [Fin.univ_succ]
    have hL3 : nonvacuitySeq.L3_max = 6 / Real.sqrt 2 := by
      rw [FedSONMFSeq.L3_max_def]
      have hp : ∀ p : Fin 2, localUGradLip (nonvacuitySeq.X p) = 6 / Real.sqrt 2 := fun p ↦ by
        rw [localUGradLip_def]; dsimp [nonvacuitySeq]; rw [norm_mrX p]; ring
      simp [hp, Fin.univ_succ]
    have hL3_sq : nonvacuitySeq.L3_max ^ 2 = 18 := by
      rw [hL3, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hL3_le : nonvacuitySeq.L3_max ≤ 6 := by
      rw [hL3]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact div_le_self (by norm_num) hsq2
    have hsq3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hprod : Real.sqrt 3 * nonvacuitySeq.L3_max ≤ 2 * 6 :=
      mul_le_mul hsq3 hL3_le nonvacuitySeq.L3_max_nonneg (by norm_num)
    have hprod_lt :
        8 * Real.sqrt 3 * nonvacuitySeq.L3_max * 1 * (1 / 100) * (2 : ℝ) ^ 2 < 2000 := by
      have h8 : 8 * Real.sqrt 3 * nonvacuitySeq.L3_max * 1 * (1 / 100) * (2 : ℝ) ^ 2 =
          (8 / 25 : ℝ) * (Real.sqrt 3 * nonvacuitySeq.L3_max) := by ring
      linarith
    rw [hL1, hL3_sq, L2_eq]
    dsimp [nonvacuitySeq]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    exact max_lt (by norm_num) (max_lt (by norm_num) hprod_lt)
  have htraj_hold : IsAlg2Trajectory nonvacuitySeq := by
    rw [isAlg2Trajectory_iff]
    have hη : nonvacuitySeq.ηTilde = 1 / 25 := nonvacuitySeq_ηTilde
    refine ⟨by norm_num, by decide, by norm_num [nonvacuitySeq], by norm_num [nonvacuitySeq],
      by norm_num [nonvacuitySeq], by norm_num [nonvacuitySeq], mrX_mem_nonneg, mrVbar_mem_nonneg,
      ?_, fun _ ↦ rfl, ?_, mrU_mem_orth, fun _ _ _ ↦ rfl, ?_,
      fun p _ _ _ _ ↦ mrU_mem_orth p, ?_, ?_, ?_⟩
    · intro s _
      rw [hη]
      dsimp [nonvacuitySeq]
      have hbar : mrVbar = Matrix.of fun i j ↦ if i.1 = j.1 then 1 + (1 / 25 : ℝ) else 0 := by
        ext i j; simp only [mrVbar, Matrix.of_apply]; split_ifs <;> norm_num
      rw [hbar]
      exact (prox_diag_eq_mrVstar (by norm_num : (0 : ℝ) < 1 / 25)).symm
    · intro p s hs
      rw [hη, nonvacuitySeq_localAvgGrad p hs]
      dsimp [nonvacuitySeq]
      ext i j
      simp only [mrVstar, mrVbar, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.zero_apply, smul_eq_mul]
      split_ifs <;> norm_num
    · intro p s _
      dsimp [nonvacuitySeq]
      refine ⟨?_, rfl⟩
      ext i j; simp [mrVhat, mrVstar]
    · intro p s k _ _
      dsimp [nonvacuitySeq]
      rw [add_zero, gradV_mr_at_Vstar p]
      ext i j
      simp only [mrVhat, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      split_ifs <;> ring
    · intro p s k _ _
      dsimp [nonvacuitySeq]
      have hstep : 0 < ((k : ℝ) + 1) * (1 / 100) := by positivity
      have hhat : mrVhat (k + 1) =
          Matrix.of fun i j ↦ if i.1 = j.1 then 1 + ((k : ℝ) + 1) * (1 / 100) else 0 := by
        ext i j; simp only [mrVhat, Matrix.of_apply, Nat.cast_add, Nat.cast_one]; split_ifs <;> ring
      rw [hhat]
      exact (prox_diag_eq_mrVstar hstep).symm
    · intro s _
      dsimp [nonvacuitySeq]
      rw [Fin.sum_univ_two]
      ext i j
      simp only [mrVbar, mrVstar, mrVhat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, Nat.cast_ofNat]
      split_ifs <;> norm_num
  refine ⟨nonvacuitySeq, fun _ ↦ 1, nonvacuitySeq.chBound, mrX_zero_ne_one, mrX_ne_zero,
    fun _ _ ↦ mrVstar_ne_zero, htraj_hold, ?_, ?_, ?_,
    hasBoundedAnalysisProxSubgrad_of_trajectory htraj_hold hparam_hold, hparam_hold⟩
  · rw [hasCrossULip_iff]
    refine ⟨fun _ ↦ by norm_num, fun p U V₁ V₂ _ hV₁ hV₂ ↦ ?_⟩
    have hconst : ∀ V, IsGeneratedV nonvacuitySeq V → V = mrVstar := by
      intro V hV
      rw [isGeneratedV_iff] at hV
      rcases hV with ⟨_, _, _, _, _, rfl | rfl⟩ <;> rfl
    rw [hconst V₁ hV₁, hconst V₂ hV₂, sub_self, sub_self, norm_zero, norm_zero, mul_zero]
  · rw [hasBasisGlobalMin_iff]
    intro p s k _ _
    exact isMinOn_mrU p
  · rw [hasBoundedProxSubgrad_iff, nonvacuitySeq_ηTilde, FedSONMFSeq.chBound_def]
    refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s _ ↦ ?_⟩
    dsimp [nonvacuitySeq]
    have hdiff : ((1 / 25 : ℝ)⁻¹ • (mrVbar - mrVstar)) = mrVstar := by
      ext i j
      simp only [mrVbar, mrVstar, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      split_ifs <;> norm_num
    rw [hdiff, mul_one]
    have hnorm : ‖mrVstar‖ = Real.sqrt 2 := by
      have hsq : ‖mrVstar‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
          Real.sq_sqrt (by norm_num)]
        simp [mrVstar, Fin.sum_univ_two, Fin.sum_univ_three]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    rw [hnorm]
    exact le_max_right _ _

/-- Direct instantiation of all three finite-round stationarity convergence theorems (including
positive joint-descent constants `c_1, c_2, c_3 > 0`) on the multi-rank witness
`nonvacuity_example`. -/
theorem nonvacuity_theorems_instantiated :
    ∃ (seq : FedSONMFSeq 2 (fun _ ↦ 3) 2 3) (L₁ : Fin 2 → ℝ) (ch : ℝ),
      seq.X 0 ≠ seq.X 1 ∧
      (∀ s, 1 ≤ s → seq.V s ≠ 0) ∧
      0 < seq.c1 L₁ ∧ 0 < seq.c2 L₁ ∧ 0 < seq.c3 L₁ ∧
      ∀ T : ℕ, 1 ≤ T →
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T,
          (seq.c1 L₁ * seq.resV s + seq.c2 L₁ * seq.driftCs s + seq.c3 L₁ * seq.basisAs s) ≤
          seq.lyapunov 1 / (T : ℝ) + seq.c4 L₁ * ch ^ 2 ∧
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resV s ≤
          seq.lyapunov 1 / (seq.c1 L₁ * (T : ℝ)) + (seq.c4 L₁ / seq.c1 L₁) * ch ^ 2 ∧
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resU s ≤
          seq.kappa L₁ * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
            (seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2 ∧
        (T : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 T, seq.resCombined s ≤
          ((seq.c1 L₁)⁻¹ + seq.kappa L₁) * (seq.lyapunov 1 - seq.lyapunovInf) / (T : ℝ) +
            (seq.c4 L₁ / seq.c1 L₁ + seq.kappa L₁ * seq.c4 L₁ + seq.b1 L₁) * ch ^ 2 := by
  rcases nonvacuity_example with
    ⟨seq, L₁, ch, hdiff, hXne, hVne, htraj, hL₁, hmin, _, hch, hparam⟩
  have hL3 : 0 < seq.L3_max := (localUGradLip_pos (hXne 0)).trans_le (seq.le_L3_max 0)
  exact ⟨seq, L₁, ch, hdiff, hVne, c1_pos htraj hparam, c2_pos htraj hparam,
    c3_pos htraj hparam hL3, fun T hT ↦
    ⟨(theorem1_joint_descent htraj hL₁ hmin hch hparam hL3 hT).2.2.2,
     theorem1_V_convergence htraj hL₁ hmin hch hparam hT,
     theorem2_U_convergence htraj hL₁ hmin hch hparam hT,
     theorem3_combined_convergence htraj hL₁ hmin hch hparam hT⟩⟩

end MultiRankNonVacuityWitness

section ErrataCounterexamples

private lemma colVec2_prox_row0 {μ η a b : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η)
    (ha : η * μ < a) (hb0 : 0 ≤ b) (hb : b ≤ η * μ) :
    sparseNonnegProx μ η (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then a else b) =
      Matrix.of fun i _ ↦ if i = 0 then a - η * μ else 0 := by
  have ha_pos : 0 < a := lt_of_le_of_lt (by positivity) ha
  have ha0 : 0 ≤ a := ha_pos.le
  rw [sparseNonnegProx_eq_rowSoftThresh_posPart hμ hη]
  have hpos : posPartMatrix (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then a else b) =
      Matrix.of fun i _ ↦ if i = 0 then a else b := by
    ext i j
    simp only [posPartMatrix_apply, Matrix.of_apply]
    split_ifs <;> simp [max_eq_left ha0, max_eq_left hb0]
  rw [hpos]
  ext i j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  rw [rowSoftThresh_apply]
  have hnorm0 : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ a) : EuclideanSpace ℝ (Fin 1))‖ = a := by
    have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ a) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = a ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) ha0).1 hsq
  have hnorm1 : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ b) : EuclideanSpace ℝ (Fin 1))‖ = b := by
    have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ b) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) hb0).1 hsq
  fin_cases i
  · change max (1 - η * μ /
        ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ a) : EuclideanSpace ℝ (Fin 1))‖) 0 * a = a - η * μ
    rw [hnorm0]
    have hpos_fac : 0 ≤ 1 - η * μ / a := by
      rw [sub_nonneg, div_le_one ha_pos]; exact ha.le
    rw [max_eq_left hpos_fac]
    field_simp [ha_pos.ne']
  · change max (1 - η * μ /
        ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ b) : EuclideanSpace ℝ (Fin 1))‖) 0 * b = 0
    rw [hnorm1]
    by_cases hbeq : b = 0
    · simp [hbeq]
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbeq)
      have hle : 1 - η * μ / b ≤ 0 := by
        rw [sub_nonpos, one_le_div hb_pos]; exact hb
      rw [max_eq_right hle, zero_mul]

private lemma colVec2_prox_zero {μ η a b : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η)
    (ha0 : 0 ≤ a) (ha : a ≤ η * μ) (hb0 : 0 ≤ b) (hb : b ≤ η * μ) :
    sparseNonnegProx μ η (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then a else b) = 0 := by
  rw [sparseNonnegProx_eq_rowSoftThresh_posPart hμ hη]
  have hpos : posPartMatrix (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then a else b) =
      Matrix.of fun i _ ↦ if i = 0 then a else b := by
    ext i j
    simp only [posPartMatrix_apply, Matrix.of_apply]
    split_ifs <;> simp [max_eq_left ha0, max_eq_left hb0]
  rw [hpos]
  ext i j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  rw [rowSoftThresh_apply]
  have hnorm0 : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ a) : EuclideanSpace ℝ (Fin 1))‖ = a := by
    have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ a) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = a ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) ha0).1 hsq
  have hnorm1 : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ b) : EuclideanSpace ℝ (Fin 1))‖ = b := by
    have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ b) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) hb0).1 hsq
  fin_cases i
  · change max (1 - η * μ /
        ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ a) : EuclideanSpace ℝ (Fin 1))‖) 0 * a = 0
    rw [hnorm0]
    by_cases haeq : a = 0
    · simp [haeq]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haeq)
      have hle : 1 - η * μ / a ≤ 0 := by
        rw [sub_nonpos, one_le_div ha_pos]; exact ha
      rw [max_eq_right hle, zero_mul]
  · change max (1 - η * μ /
        ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ b) : EuclideanSpace ℝ (Fin 1))‖) 0 * b = 0
    rw [hnorm1]
    by_cases hbeq : b = 0
    · simp [hbeq]
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbeq)
      have hle : 1 - η * μ / b ≤ 0 := by
        rw [sub_nonpos, one_le_div hb_pos]; exact hb
      rw [max_eq_right hle, zero_mul]

private def subgradSepSeq : FedSONMFSeq 1 (fun _ ↦ 2) 2 1 where
  τ := 2
  α := 1 / 100
  ηg := 2
  μ := 10
  ρ₁ := 2000
  X := fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  U := fun _ _ _ ↦ 1
  Vbar := fun s ↦
    if s = 1 then Matrix.of fun i _ ↦ if i = 0 then 81 / 100 else 0
    else if s = 2 then Matrix.of fun i _ ↦ if i = 0 then 47691 / 125000 else 2 / 25
    else Matrix.of fun i _ ↦ if i = 0 then 0 else 2 / 25
  V := fun s ↦
    if s = 1 then Matrix.of fun i _ ↦ if i = 0 then 41 / 100 else 0
    else 0
  Vhat := fun _ s k ↦
    if s = 1 then
      if k = 0 then Matrix.of fun i _ ↦ if i = 0 then 41 / 100 else 0
      else if k = 1 then Matrix.of fun i _ ↦ if i = 0 then 4018 / 10000 else 1 / 50
      else Matrix.of fun i _ ↦ if i = 0 then 98941 / 250000 else 1 / 25
    else Matrix.of fun i _ ↦ if i = 0 then 0 else (k : ℝ) / 50
  Vloc := fun _ s k ↦
    if s = 1 then
      if k = 0 then Matrix.of fun i _ ↦ if i = 0 then 41 / 100 else 0
      else if k = 1 then Matrix.of fun i _ ↦ if i = 0 then 3018 / 10000 else 0
      else Matrix.of fun i _ ↦ if i = 0 then 48941 / 250000 else 0
    else 0
  C := fun _ _ ↦ 0

private lemma subgradSep_orth_one : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalNonnegSet 2 2 := by
  rw [mem_orthogonalNonnegSet_iff]
  refine ⟨mem_nonnegMatrices_iff.2 fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_one, Matrix.mul_one]

private lemma subgradSep_isMinOn (V : Matrix (Fin 2) (Fin 1) ℝ) (hV1 : V 1 0 = 0)
    (_hV0 : 0 ≤ V 0 0) (_hV0_le : V 0 0 ≤ 1) :
    IsMinOn (fun U ↦ basisSubproblemObj (subgradSepSeq.X 0) V 2000 1 U)
      (orthogonalNonnegSet 2 2) 1 := by
  intro U hU
  change basisSubproblemObj (subgradSepSeq.X 0) V 2000 1 1 ≤
    basisSubproblemObj (subgradSepSeq.X 0) V 2000 1 U
  have hUnn := mem_nonnegMatrices_iff.1 (mem_orthogonalNonnegSet_iff.1 hU).1
  have horth_U := Matrix.isOrthonormalCols_iff.1 (mem_orthogonalNonnegSet_iff.1 hU).2
  have hcol0 : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ← sq,
      Matrix.one_apply_eq] using congrFun (congrFun horth_U 0) 0
  have hcol1 : U 0 1 ^ 2 + U 1 1 ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ← sq,
      Matrix.one_apply_eq] using congrFun (congrFun horth_U 1) 1
  have hrow : U 0 0 * U 0 1 + U 1 0 * U 1 1 = 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne] using
      congrFun (congrFun horth_U 0) 1
  have hp1 : U 0 0 * U 0 1 = 0 :=
    le_antisymm (by linarith [mul_nonneg (hUnn 1 0) (hUnn 1 1)]) (mul_nonneg (hUnn 0 0) (hUnn 0 1))
  rw [basisSubproblemObj_def, basisSubproblemObj_def, localLoss_def, localLoss_def,
    sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [subgradSepSeq, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.one_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    zero_ne_one, hV1, mul_zero, add_zero, one_mul]
  rcases mul_eq_zero.1 hp1 with h00 | h01
  · have h10 : U 1 0 = 1 := by nlinarith [hUnn 1 0]
    have h11 : U 1 1 = 0 := by nlinarith
    have h01' : U 0 1 = 1 := by nlinarith [hUnn 0 1]
    rw [h00, h10, h01', h11]
    nlinarith
  · have h11 : U 1 1 = 1 := by nlinarith [hUnn 1 1]
    have h10 : U 1 0 = 0 := by nlinarith
    have h00 : U 0 0 = 1 := by nlinarith [hUnn 0 0]
    rw [h00, h10, h01, h11]
    nlinarith

/-- Explicit trajectory (`m = 1`, `τ = 2`, `r = 2`, `d = 2`, `n = 1`) with nonzero data `X ≠ 0`
satisfying `IsAlg2Trajectory`, `HasCrossULip`, `HasBasisGlobalMin`, `Alg2ParamConditions`, and
`HasBoundedProxSubgrad seq 10` (every server proximal evaluation has subgradient Frobenius norm
`≤ 10`), yet `¬ HasBoundedAnalysisProxSubgrad seq 10` (the virtual proximal subgradient
`vpgdSubgrad 1 0` has squared Frobenius norm `104 > 10^2`). -/
theorem hasBoundedProxSubgrad_not_imp_analysis :
    ∃ (seq : FedSONMFSeq 1 (fun _ ↦ 2) 2 1) (L₁ : Fin 1 → ℝ),
      (∀ p, seq.X p ≠ 0) ∧
      IsAlg2Trajectory seq ∧
      HasCrossULip seq L₁ ∧
      HasBasisGlobalMin seq ∧
      Alg2ParamConditions seq L₁ ∧
      HasBoundedProxSubgrad seq 10 ∧
      ¬ HasBoundedAnalysisProxSubgrad seq 10 := by
  have hη : subgradSepSeq.ηTilde = 1 / 25 := by
    rw [FedSONMFSeq.ηTilde_def]; simp [subgradSepSeq]; norm_num
  have horth1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsOrthonormalCols :=
    (mem_orthogonalNonnegSet_iff.1 subgradSep_orth_one).2
  have hgradV : ∀ c : ℝ,
      gradVLocalLoss (subgradSepSeq.X 0) 1
        (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then c else 0) =
      Matrix.of fun i _ ↦ if i = 0 then 2 * c else -2 := fun c ↦ by
    rw [gradVLocalLoss_of_isOrthonormalCols _ horth1, Matrix.transpose_one, Matrix.one_mul]
    ext i j
    simp only [subgradSepSeq, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> ring
  have hXne : ∀ p : Fin 1, subgradSepSeq.X p ≠ 0 := by
    intro p h
    have h1 : subgradSepSeq.X p 1 0 = (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 0 :=
      congrFun (congrFun h 1) 0
    simp [subgradSepSeq] at h1
  have hnormX : ‖subgradSepSeq.X 0‖ = 1 := by
    have hsq : ‖subgradSepSeq.X 0‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [subgradSepSeq, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  refine ⟨subgradSepSeq, fun _ ↦ 10, hXne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsAlg2Trajectory
    rw [isAlg2Trajectory_iff, hη]
    refine ⟨by norm_num, by decide, by norm_num [subgradSepSeq], by norm_num [subgradSepSeq],
      by norm_num [subgradSepSeq], by norm_num [subgradSepSeq],
      fun _ ↦ mem_nonnegMatrices_iff.2 fun i j ↦ by simp [subgradSepSeq]; split_ifs <;> norm_num,
      mem_nonnegMatrices_iff.2 fun i j ↦ by simp [subgradSepSeq]; split_ifs <;> norm_num,
      ?_, fun _ ↦ rfl, ?_, fun _ ↦ subgradSep_orth_one, fun _ _ _ ↦ rfl, ?_,
      fun _ _ _ _ _ ↦ subgradSep_orth_one, ?_, ?_, ?_⟩
    · intro s _
      dsimp [subgradSepSeq]
      by_cases hs1 : s = 1
      · simp only [hs1, ↓reduceIte]
        have hp := colVec2_prox_row0 (μ := 10) (η := 1 / 25) (a := 81 / 100) (b := 0)
          (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
        rw [hp]
        ext i j; simp only [Matrix.of_apply]; split_ifs <;> norm_num
      · by_cases hs2 : s = 2
        · simp only [hs2, ↓reduceIte]
          exact (colVec2_prox_zero (μ := 10) (η := 1 / 25) (a := 47691 / 125000) (b := 2 / 25)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)).symm
        · simp only [hs1, hs2, ↓reduceIte]
          exact (colVec2_prox_zero (μ := 10) (η := 1 / 25) (a := 0) (b := 2 / 25)
            (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)).symm
    · intro p s hs
      have hp0 : p = 0 := Subsingleton.elim p 0
      subst hp0
      rw [subgradSepSeq.localAvgGrad_of_pos 0 hs]
      dsimp [subgradSepSeq]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      by_cases hs1 : s = 1
      · subst hs1
        simp only [↓reduceIte, (by decide : (1 : ℕ) ≠ 0), (by decide : ¬(1 + 1 = 1)),
          (by decide : 1 + 1 = 2)]
        have hgrad0 := hgradV (41 / 100)
        have hgrad1 := hgradV (3018 / 10000)
        dsimp [subgradSepSeq] at hgrad0 hgrad1
        rw [hgrad0, hgrad1]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.zero_apply, smul_eq_mul]
        split_ifs <;> norm_num
      · have hs1_ne : s + 1 ≠ 1 := by omega
        have hs2_ne : s + 1 ≠ 2 := by omega
        have hg0 : gradVLocalLoss (subgradSepSeq.X 0) (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (0 : Matrix (Fin 2) (Fin 1) ℝ) =
            Matrix.of fun i _ ↦ if i = 0 then 0 else -2 := by
          have h0 : (0 : Matrix (Fin 2) (Fin 1) ℝ) =
              Matrix.of fun i _ ↦ if i = 0 then 0 else 0 := by ext; simp
          rw [h0, hgradV 0]
          ext i j; simp only [Matrix.of_apply]; split_ifs <;> norm_num
        simp only [hs1, hs1_ne, hs2_ne, ↓reduceIte]
        have hV0 : (0 : Matrix (Fin 2) (Fin 1) ℝ) =
            (1 / 25 : ℝ)⁻¹ •
              (0 - Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 2 / 25) -
              (2 : ℝ)⁻¹ • (gradVLocalLoss (subgradSepSeq.X 0) 1 0 +
                gradVLocalLoss (subgradSepSeq.X 0) 1 0) := by
          rw [hg0]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
          split_ifs <;> norm_num
        exact hV0
    · intro p s _
      dsimp [subgradSepSeq]
      split_ifs with hs1
      · exact ⟨rfl, rfl⟩
      · refine ⟨?_, rfl⟩
        ext i j; simp
    · intro p s k _ hk
      dsimp [subgradSepSeq] at hk ⊢
      rw [add_zero]
      by_cases hs1 : s = 1
      · simp only [hs1, ↓reduceIte]
        have hk2 : k = 0 ∨ k = 1 := by omega
        rcases hk2 with rfl | rfl
        · simp only [↓reduceIte]
          change _ = _ - (1 / 100 : ℝ) • gradVLocalLoss (subgradSepSeq.X 0) 1
            (Matrix.of fun i _ ↦ if i = 0 then 41 / 100 else 0)
          rw [hgradV (41 / 100)]
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          split_ifs <;> norm_num
        · simp only [↓reduceIte, (by decide : ¬(1 + 1 = 1)), (by decide : (1 : ℕ) ≠ 0)]
          have hgrad1 := hgradV (3018 / 10000)
          dsimp [subgradSepSeq] at hgrad1
          rw [hgrad1]
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
          split_ifs <;> norm_num
      · simp only [hs1, ↓reduceIte]
        have hg0 : gradVLocalLoss (subgradSepSeq.X 0) (1 : Matrix (Fin 2) (Fin 2) ℝ)
              (0 : Matrix (Fin 2) (Fin 1) ℝ) =
            Matrix.of fun i _ ↦ if i = 0 then 0 else -2 := by
          have h0 : (0 : Matrix (Fin 2) (Fin 1) ℝ) =
              Matrix.of fun i _ ↦ if i = 0 then 0 else 0 := by ext; simp
          rw [h0, hgradV 0]
          ext i j; simp only [Matrix.of_apply]; split_ifs <;> norm_num
        change _ = _ - (1 / 100 : ℝ) • gradVLocalLoss (subgradSepSeq.X 0) 1 0
        rw [hg0]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        split_ifs <;> ring
    · intro p s k _ hk
      dsimp [subgradSepSeq] at hk ⊢
      by_cases hs1 : s = 1
      · simp only [hs1, ↓reduceIte]
        have hk2 : k = 0 ∨ k = 1 := by omega
        rcases hk2 with rfl | rfl
        · simp only [↓reduceIte, Nat.cast_zero, zero_add, one_mul]
          have hp := colVec2_prox_row0 (μ := 10) (η := 1 / 100) (a := 4018 / 10000) (b := 1 / 50)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [hp]; ext i j; simp only [Matrix.of_apply]; split_ifs <;> norm_num
        · simp only [↓reduceIte, (by decide : (2 : ℕ) ≠ 1), Nat.cast_one]
          have hstep : (((1 : ℝ) + 1) * (1 / 100)) = 1 / 50 := by norm_num
          rw [hstep]
          have hp := colVec2_prox_row0 (μ := 10) (η := 1 / 50) (a := 98941 / 250000) (b := 1 / 25)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          rw [hp]; ext i j; simp only [Matrix.of_apply]; split_ifs <;> norm_num
      · simp only [hs1, ↓reduceIte]
        have hk_le : ((k : ℝ) + 1) / 50 ≤ (((k : ℝ) + 1) * (1 / 100)) * 10 := by linarith
        have hstep : 0 < ((k : ℝ) + 1) * (1 / 100) := by positivity
        have hp := colVec2_prox_zero (μ := 10) (η := ((k : ℝ) + 1) * (1 / 100))
          (a := 0) (b := ((k : ℝ) + 1) / 50) (by norm_num) hstep le_rfl (by positivity)
          (by positivity) hk_le
        simpa only [Nat.cast_add, Nat.cast_one] using hp.symm
    · intro s _
      dsimp [subgradSepSeq]
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      by_cases hs1 : s = 1
      · subst hs1
        simp only [↓reduceIte, (by decide : ¬(1 + 1 = 1)), (by decide : 1 + 1 = 2)]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul]
        split_ifs <;> norm_num
      · have hs1' : s + 1 ≠ 1 := by omega
        have hs2' : s + 1 ≠ 2 := by omega
        simp only [hs1, hs1', hs2', ↓reduceIte]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
          Matrix.zero_apply, smul_eq_mul]
        split_ifs <;> norm_num
  · -- HasCrossULip
    rw [hasCrossULip_iff]
    refine ⟨fun _ ↦ by norm_num, fun p U V₁ V₂ hU hV₁ hV₂ ↦ ?_⟩
    have horth : U.IsOrthonormalCols := (mem_orthogonalNonnegSet_iff.1 hU).2
    have hnormU : ‖U‖ = Real.sqrt 2 := by
      have hsq : ‖U‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
          Real.sq_sqrt (by norm_num)]
        have htr := Matrix.isOrthonormalCols_iff.1 horth
        have h0 := congrFun (congrFun htr 0) 0
        have h1 := congrFun (congrFun htr 1) 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          Matrix.one_apply_eq] at h0 h1 ⊢
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    have hgen_le : ∀ V, IsGeneratedV subgradSepSeq V → ‖V‖ ≤ 1 := by
      intro V hV
      rw [isGeneratedV_iff] at hV
      rcases hV with ⟨_, s, k, _, _, rfl | rfl⟩
      · dsimp [subgradSepSeq]
        split_ifs
        · have hsq : ‖(Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
              if i = 0 then (41 / 100 : ℝ) else 0)‖ ^ 2 ≤ 1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
            simp; norm_num
          exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hsq
        · simp
      · dsimp [subgradSepSeq]
        split_ifs
        · have hsq : ‖(Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
              if i = 0 then (41 / 100 : ℝ) else 0)‖ ^ 2 ≤ 1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
            simp; norm_num
          exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hsq
        · have hsq : ‖(Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
              if i = 0 then (3018 / 10000 : ℝ) else 0)‖ ^ 2 ≤ 1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
            simp; norm_num
          exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hsq
        · have hsq : ‖(Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
              if i = 0 then (48941 / 250000 : ℝ) else 0)‖ ^ 2 ≤ 1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
            simp; norm_num
          exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hsq
        · simp
    have hp0 : p = 0 := Subsingleton.elim p 0
    subst hp0
    have hdiff_eq : gradULocalLoss (subgradSepSeq.X 0) U V₁ -
          gradULocalLoss (subgradSepSeq.X 0) U V₂ =
        (2 : ℝ) • (U * (V₁ * V₁ᵀ - V₂ * V₂ᵀ) - subgradSepSeq.X 0 * (V₁ - V₂)ᵀ) := by
      rw [gradULocalLoss_def, gradULocalLoss_def, ← smul_sub]
      congr 1; ext i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_one, Fin.sum_univ_two]
      ring
    have hV1V2 : V₁ * V₁ᵀ - V₂ * V₂ᵀ = (V₁ - V₂) * V₁ᵀ + V₂ * (V₁ - V₂)ᵀ := by
      ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]; ring
    rw [hdiff_eq, hV1V2, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 : ‖U * ((V₁ - V₂) * V₁ᵀ + V₂ * (V₁ - V₂)ᵀ)‖ ≤
        ‖U‖ * (‖V₁ - V₂‖ * ‖V₁‖ + ‖V₂‖ * ‖V₁ - V₂‖) := by
      calc ‖U * ((V₁ - V₂) * V₁ᵀ + V₂ * (V₁ - V₂)ᵀ)‖
          ≤ ‖U‖ * ‖(V₁ - V₂) * V₁ᵀ + V₂ * (V₁ - V₂)ᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖U‖ * (‖(V₁ - V₂) * V₁ᵀ‖ + ‖V₂ * (V₁ - V₂)ᵀ‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ ≤ ‖U‖ * (‖V₁ - V₂‖ * ‖V₁ᵀ‖ + ‖V₂‖ * ‖(V₁ - V₂)ᵀ‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
              (norm_nonneg _)
        _ = ‖U‖ * (‖V₁ - V₂‖ * ‖V₁‖ + ‖V₂‖ * ‖V₁ - V₂‖) := by
            rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]
    have h2 : ‖subgradSepSeq.X 0 * (V₁ - V₂)ᵀ‖ ≤ 1 * ‖V₁ - V₂‖ := by
      calc ‖subgradSepSeq.X 0 * (V₁ - V₂)ᵀ‖
          ≤ ‖subgradSepSeq.X 0‖ * ‖(V₁ - V₂)ᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ = 1 * ‖V₁ - V₂‖ := by rw [hnormX, Matrix.frobenius_norm_transpose]
    have htri := norm_sub_le (U * ((V₁ - V₂) * V₁ᵀ + V₂ * (V₁ - V₂)ᵀ))
      (subgradSepSeq.X 0 * (V₁ - V₂)ᵀ)
    rw [hnormU] at h1
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hV1_le := hgen_le V₁ hV₁
    have hV2_le := hgen_le V₂ hV₂
    have hmulV1 : ‖V₁ - V₂‖ * ‖V₁‖ ≤ ‖V₁ - V₂‖ := mul_le_of_le_one_right (norm_nonneg _) hV1_le
    have hmulV2 : ‖V₂‖ * ‖V₁ - V₂‖ ≤ ‖V₁ - V₂‖ := mul_le_of_le_one_left (norm_nonneg _) hV2_le
    have hlin : Real.sqrt 2 * (‖V₁ - V₂‖ * ‖V₁‖ + ‖V₂‖ * ‖V₁ - V₂‖) ≤ 3 * ‖V₁ - V₂‖ := by
      have hsum : ‖V₁ - V₂‖ * ‖V₁‖ + ‖V₂‖ * ‖V₁ - V₂‖ ≤ 2 * ‖V₁ - V₂‖ := by linarith
      have h12 : Real.sqrt 2 * (‖V₁ - V₂‖ * ‖V₁‖ + ‖V₂‖ * ‖V₁ - V₂‖) ≤
          (3 / 2 : ℝ) * (2 * ‖V₁ - V₂‖) :=
        mul_le_mul hsq2 hsum (by positivity) (by norm_num)
      linarith
    have hcomb : ‖U * ((V₁ - V₂) * V₁ᵀ + V₂ * (V₁ - V₂)ᵀ) - subgradSepSeq.X 0 * (V₁ - V₂)ᵀ‖ ≤
        4 * ‖V₁ - V₂‖ := by
      linarith
    calc 2 * ‖U * ((V₁ - V₂) * V₁ᵀ + V₂ * (V₁ - V₂)ᵀ) - subgradSepSeq.X 0 * (V₁ - V₂)ᵀ‖
        ≤ 2 * (4 * ‖V₁ - V₂‖) := mul_le_mul_of_nonneg_left hcomb zero_le_two
      _ ≤ 10 * ‖V₁ - V₂‖ := by linarith [norm_nonneg (V₁ - V₂)]
  · -- HasBasisGlobalMin
    rw [hasBasisGlobalMin_iff]
    intro p s k _ _
    have hp0 : p = 0 := Subsingleton.elim p 0
    subst hp0
    dsimp [subgradSepSeq]
    split_ifs
    · exact subgradSep_isMinOn _ (by simp) (by simp; norm_num) (by simp; norm_num)
    · exact subgradSep_isMinOn _ (by simp) (by simp; norm_num) (by simp; norm_num)
    · exact subgradSep_isMinOn _ (by simp) (by simp; norm_num) (by simp; norm_num)
    · exact subgradSep_isMinOn _ rfl le_rfl zero_le_one
  · -- Alg2ParamConditions
    rw [alg2ParamConditions_iff, hη]
    have hL1 : FedSONMFSeq.L1_max (fun _ : Fin 1 ↦ (10 : ℝ)) = 10 := by
      rw [FedSONMFSeq.L1_max_def]; simp
    have hL3 : subgradSepSeq.L3_max = 2 := by
      rw [FedSONMFSeq.L3_max_def]
      have hp : localUGradLip (subgradSepSeq.X 0) = 2 := by
        rw [localUGradLip_def, hnormX]; ring
      simp [Finset.univ_unique, Fin.default_eq_zero, hp]
    have hsq3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [hL1, hL3, L2_eq]
    dsimp [subgradSepSeq]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    exact max_lt (by norm_num) (max_lt (by norm_num) (by nlinarith))
  · -- HasBoundedProxSubgrad seq 10
    rw [hasBoundedProxSubgrad_iff, hη]
    refine ⟨by norm_num, fun s _ ↦ ?_⟩
    dsimp [subgradSepSeq]
    by_cases hs1 : s = 1
    · simp only [hs1, ↓reduceIte]
      have hsq : ‖(1 / 25 : ℝ)⁻¹ •
          ((Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (81 / 100 : ℝ) else 0) -
            Matrix.of fun i _ ↦ if i = 0 then 41 / 100 else 0)‖ ^ 2 ≤ 10 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        simp [Fin.sum_univ_two]; norm_num
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
    · by_cases hs2 : s = 2
      · simp only [hs2, ↓reduceIte]
        have hsq : ‖(1 / 25 : ℝ)⁻¹ •
            ((Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
              if i = 0 then (47691 / 125000 : ℝ) else 2 / 25) - 0)‖ ^ 2 ≤ 10 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
          simp [Fin.sum_univ_two]; norm_num
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
      · simp only [hs1, hs2, ↓reduceIte]
        have hsq : ‖(1 / 25 : ℝ)⁻¹ •
            ((Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
              if i = 0 then (0 : ℝ) else 2 / 25) - 0)‖ ^ 2 ≤ 10 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
          simp [Fin.sum_univ_two]; norm_num
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  · -- ¬ HasBoundedAnalysisProxSubgrad subgradSepSeq 10
    intro hch
    have hle := (hasBoundedAnalysisProxSubgrad_iff.1 hch).2.2 1 0 le_rfl (by decide)
    have hH1 : subgradSepSeq.H_global 1 =
        Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 41 / 50 else -2 := by
      rw [subgradSepSeq.H_global_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Nat.cast_one, inv_one, one_smul, FedSONMFSeq.H_local_def]
      have hgrad := hgradV (41 / 100)
      dsimp [subgradSepSeq] at hgrad ⊢
      rw [hgrad]
      ext i j; simp only [Matrix.of_apply]; split_ifs <;> norm_num
    have hpre : subgradSepSeq.V 1 - ((((0 : ℕ) : ℝ) + 1) * subgradSepSeq.α) •
          subgradSepSeq.H_global 1 =
        Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 4018 / 10000 else 1 / 50 := by
      rw [hH1]
      dsimp [subgradSepSeq]
      simp only [Nat.cast_zero, zero_add, one_mul]
      ext i j
      by_cases hi : i = 0 <;> simp [hi] <;> norm_num
    have hp := colVec2_prox_row0 (μ := 10) (η := 1 / 100) (a := 4018 / 10000) (b := 1 / 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hvpgd : (subgradSepSeq.vpgdSubgrad 1 0 : Matrix (Fin 2) (Fin 1) ℝ) =
        Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 10 else 2 := by
      rw [FedSONMFSeq.vpgdSubgrad_def]
      ext i j
      change proxRowSubgrad 10 ((((0 : ℕ) : ℝ) + 1) * (1 / 100))
        (subgradSepSeq.V 1 - ((((0 : ℕ) : ℝ) + 1) * (1 / 100)) • subgradSepSeq.H_global 1) i j = _
      have hstep : (((0 : ℕ) : ℝ) + 1) * (1 / 100) = 1 / 100 := by norm_num
      have hpre' : subgradSepSeq.V 1 -
          ((((0 : ℕ) : ℝ) + 1) * (1 / 100)) • subgradSepSeq.H_global 1 =
          Matrix.of fun (r : Fin 2) (_ : Fin 1) ↦ if r = 0 then 4018 / 10000 else 1 / 50 := by
        have ha : subgradSepSeq.α = 1 / 100 := rfl
        rw [ha] at hpre
        exact hpre
      rw [hpre', hstep, proxRowSubgrad_def, hp]
      simp only [Matrix.of_apply]
      split_ifs <;> norm_num
    have hsq_le : ‖subgradSepSeq.vpgdSubgrad 1 0‖ ^ 2 ≤ 10 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hsq_eq : ‖subgradSepSeq.vpgdSubgrad 1 0‖ ^ 2 = 104 := by
      rw [hvpgd, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Fin.sum_univ_two]; norm_num
    linarith

private def zeroDataSeq : FedSONMFSeq 2 (fun _ ↦ 2) 1 2 where
  τ := 2
  α := 1 / 100
  ηg := 2
  μ := 1
  ρ₁ := 10
  X := fun _ ↦ 0
  U := fun _ _ _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  Vbar := fun _ ↦ 0
  V := fun _ ↦ 0
  Vhat := fun _ _ _ ↦ 0
  Vloc := fun _ _ _ ↦ 0
  C := fun _ _ ↦ 0

/-- Explicit all-zero client-data trajectory (`∀ p, seq.X p = 0`) satisfying `IsAlg2Trajectory`,
`HasCrossULip`, `HasBasisGlobalMin`, `HasBoundedProxSubgrad`, `HasBoundedAnalysisProxSubgrad`, and
`Alg2ParamConditions`, for which `seq.L3_max = 0` and `seq.c3 L₁ < 0`. -/
theorem zeroDataSeq_c3_neg :
    ∃ (seq : FedSONMFSeq 2 (fun _ ↦ 2) 1 2) (L₁ : Fin 2 → ℝ) (ch : ℝ),
      (∀ p, seq.X p = 0) ∧
      IsAlg2Trajectory seq ∧
      HasCrossULip seq L₁ ∧
      HasBasisGlobalMin seq ∧
      HasBoundedProxSubgrad seq ch ∧
      HasBoundedAnalysisProxSubgrad seq ch ∧
      Alg2ParamConditions seq L₁ ∧
      seq.L3_max = 0 ∧
      seq.c3 L₁ < 0 := by
  have hη : zeroDataSeq.ηTilde = 1 / 25 := by
    rw [FedSONMFSeq.ηTilde_def]; simp [zeroDataSeq]; norm_num
  have hU_orth : (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0) ∈
      orthogonalNonnegSet 2 1 := by
    rw [mem_orthogonalNonnegSet_iff]
    refine ⟨mem_nonnegMatrices_iff.2 fun i _ ↦ by simp; split_ifs <;> norm_num, ?_⟩
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
  have hprox0 : ∀ {η : ℝ}, 0 < η →
      sparseNonnegProx 1 η (0 : Matrix (Fin 1) (Fin 2) ℝ) = 0 := fun hη' ↦ by
    rw [sparseNonnegProx_eq_rowSoftThresh_posPart zero_le_one hη']
    ext i j; simp [rowSoftThresh_apply, posPartMatrix_apply]
  have hgrad0 : gradVLocalLoss (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0)
      (0 : Matrix (Fin 1) (Fin 2) ℝ) = 0 := by
    rw [gradVLocalLoss_def]; simp
  have hL3 : zeroDataSeq.L3_max = 0 := by
    rw [FedSONMFSeq.L3_max_def]
    have hp : ∀ p : Fin 2, localUGradLip (zeroDataSeq.X p) = 0 := fun p ↦ by
      rw [localUGradLip_def]; simp [zeroDataSeq]
    simp [hp, Fin.univ_succ]
  have hL1 : FedSONMFSeq.L1_max (fun _ : Fin 2 ↦ (1 / 10 : ℝ)) = 1 / 10 := by
    rw [FedSONMFSeq.L1_max_def]; simp [Fin.univ_succ]
  have hparam : Alg2ParamConditions zeroDataSeq (fun _ ↦ 1 / 10) := by
    rw [alg2ParamConditions_iff, hη, hL1, hL3, L2_eq]
    dsimp [zeroDataSeq]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    exact max_lt (by norm_num) (max_lt (by norm_num) (by norm_num))
  have htraj : IsAlg2Trajectory zeroDataSeq := by
    rw [isAlg2Trajectory_iff, hη]
    refine ⟨by norm_num, by decide, by norm_num [zeroDataSeq], by norm_num [zeroDataSeq],
      by norm_num [zeroDataSeq], by norm_num [zeroDataSeq],
      fun _ ↦ zero_mem_nonnegMatrices, zero_mem_nonnegMatrices,
      fun _ _ ↦ (hprox0 (by norm_num)).symm, fun _ ↦ rfl, ?_,
      fun _ ↦ hU_orth, fun _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩,
      fun _ _ _ _ _ ↦ hU_orth, ?_, ?_, ?_⟩
    · intro p s hs
      rw [zeroDataSeq.localAvgGrad_of_pos p hs]
      dsimp [zeroDataSeq]; simp [hgrad0]
    · intro p s k _ _
      dsimp [zeroDataSeq]; simp [hgrad0]
    · intro p s k _ _
      dsimp [zeroDataSeq]
      exact (hprox0 (by positivity)).symm
    · intro s _
      dsimp [zeroDataSeq]; simp
  refine ⟨zeroDataSeq, fun _ ↦ 1 / 10, zeroDataSeq.chBound, fun _ ↦ rfl, htraj, ?_, ?_, ?_,
    hasBoundedAnalysisProxSubgrad_of_trajectory htraj hparam, hparam, hL3, ?_⟩
  · rw [hasCrossULip_iff]
    refine ⟨fun _ ↦ by norm_num, fun p U V₁ V₂ _ hV₁ hV₂ ↦ ?_⟩
    have hz : ∀ V, IsGeneratedV zeroDataSeq V → V = 0 := fun V hV ↦ by
      rw [isGeneratedV_iff] at hV; rcases hV with ⟨_, _, _, _, _, rfl | rfl⟩ <;> rfl
    rw [hz V₁ hV₁, hz V₂ hV₂, sub_self, sub_self, norm_zero, norm_zero, mul_zero]
  · rw [hasBasisGlobalMin_iff]
    intro p s k _ _ U _
    dsimp [zeroDataSeq]
    change basisSubproblemObj 0 0 10 _ _ ≤ basisSubproblemObj 0 0 10 _ U
    rw [basisSubproblemObj_def, basisSubproblemObj_def, localLoss_def, localLoss_def]
    simp only [Matrix.mul_zero, norm_zero, zero_pow two_ne_zero, sub_self, mul_zero, zero_add]
    positivity
  · rw [hasBoundedProxSubgrad_iff, FedSONMFSeq.chBound_def]
    refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s _ ↦ ?_⟩
    dsimp [zeroDataSeq]
    rw [sub_self, smul_zero, norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  · rw [FedSONMFSeq.c3_def, hη, hL1, hL3, L2_eq]
    dsimp [zeroDataSeq]
    norm_num

private def mixedZeroClientSeq : FedSONMFSeq 2 (fun _ ↦ 2) 1 2 where
  τ := 2
  α := 1 / 100
  ηg := 2
  μ := 3
  ρ₁ := 1000
  X := fun p ↦ if p = 0 then Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 else 0
  U := fun _ _ _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  Vbar := fun s ↦
    if s = 1 then 0 else Matrix.of fun _ j ↦ if j = 0 then 1 / 25 else 0
  V := fun _ ↦ 0
  Vhat := fun p s k ↦
    if p = 0 then
      if s = 1 then Matrix.of fun _ j ↦ if j = 0 then (k : ℝ) / 50 else 0
      else Matrix.of fun _ j ↦ if j = 0 then (k : ℝ) / 100 else 0
    else
      if s = 1 then 0
      else Matrix.of fun _ j ↦ if j = 0 then (k : ℝ) / 100 else 0
  Vloc := fun _ _ _ ↦ 0
  C := fun p s ↦
    if s = 1 then 0
    else if p = 0 then Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    else Matrix.of fun _ j ↦ if j = 0 then -1 else 0

private lemma rowVec2_prox_zero {μ η c : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η)
    (hc0 : 0 ≤ c) (hc : c ≤ η * μ) :
    sparseNonnegProx μ η (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then c else 0) = 0 := by
  rw [sparseNonnegProx_eq_rowSoftThresh_posPart hμ hη]
  have hpos : posPartMatrix (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then c else 0) =
      Matrix.of fun _ j ↦ if j = 0 then c else 0 := by
    ext i j; simp only [posPartMatrix_apply, Matrix.of_apply]; split_ifs <;> simp [max_eq_left hc0]
  rw [hpos]
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [rowSoftThresh_apply]
  have hnorm : ‖(WithLp.toLp 2 ((Matrix.of fun (_ : Fin 1) (b : Fin 2) ↦
      if b = 0 then c else 0) 0) : EuclideanSpace ℝ (Fin 2))‖ = c := by
    have hsq : ‖(WithLp.toLp 2 ((Matrix.of fun (_ : Fin 1) (b : Fin 2) ↦
        if b = 0 then c else 0) 0) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) hc0).1 hsq
  rw [hnorm]
  by_cases hceq : c = 0
  · simp [hceq]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hceq)
    have hle : 1 - η * μ / c ≤ 0 := by
      rw [sub_nonpos, one_le_div hc_pos]; exact hc
    rw [max_eq_right hle, zero_mul, Matrix.zero_apply]

/-- Explicit mixed-client trajectory (`seq.X 0 ≠ 0`, `seq.X 1 = 0`) satisfying `IsAlg2Trajectory`,
`HasCrossULip`, `HasBasisGlobalMin`, `HasBoundedProxSubgrad`, `HasBoundedAnalysisProxSubgrad`, and
`Alg2ParamConditions` with `0 < seq.L3_max` and `0 < seq.L3_minPos`, while `seq.L3_min = 0`. -/
theorem mixedZeroClientSeq_L3_min_eq_zero :
    ∃ (seq : FedSONMFSeq 2 (fun _ ↦ 2) 1 2) (L₁ : Fin 2 → ℝ) (ch : ℝ),
      seq.X 0 ≠ 0 ∧ seq.X 1 = 0 ∧
      IsAlg2Trajectory seq ∧
      HasCrossULip seq L₁ ∧
      HasBasisGlobalMin seq ∧
      HasBoundedProxSubgrad seq ch ∧
      HasBoundedAnalysisProxSubgrad seq ch ∧
      Alg2ParamConditions seq L₁ ∧
      0 < seq.L3_max ∧
      seq.L3_min = 0 ∧
      0 < seq.L3_minPos := by
  have hη : mixedZeroClientSeq.ηTilde = 1 / 25 := by
    rw [FedSONMFSeq.ηTilde_def]; simp [mixedZeroClientSeq]; norm_num
  have hU_orth : (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0) ∈
      orthogonalNonnegSet 2 1 := by
    rw [mem_orthogonalNonnegSet_iff]
    refine ⟨mem_nonnegMatrices_iff.2 fun i _ ↦ by simp; split_ifs <;> norm_num, ?_⟩
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
  have hX0_ne : mixedZeroClientSeq.X 0 ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [mixedZeroClientSeq] at h0
  have hnormX0 : ‖mixedZeroClientSeq.X 0‖ = 1 := by
    have hsq : ‖mixedZeroClientSeq.X 0‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [mixedZeroClientSeq, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  have hgrad0 : gradVLocalLoss (mixedZeroClientSeq.X 0)
      (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0)
      (0 : Matrix (Fin 1) (Fin 2) ℝ) =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (-2 : ℝ) else 0 := by
    rw [gradVLocalLoss_of_isOrthonormalCols _ (mem_orthogonalNonnegSet_iff.1 hU_orth).2 0]
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [mixedZeroClientSeq, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, smul_eq_mul]
    fin_cases j <;> simp
  have hgrad1 : gradVLocalLoss (mixedZeroClientSeq.X 1)
      (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0)
      (0 : Matrix (Fin 1) (Fin 2) ℝ) = 0 := by
    rw [gradVLocalLoss_def]; simp [mixedZeroClientSeq]
  have hL3_max : mixedZeroClientSeq.L3_max = 2 := by
    rw [FedSONMFSeq.L3_max_def]
    have hp0 : localUGradLip (mixedZeroClientSeq.X 0) = 2 := by
      rw [localUGradLip_def, hnormX0]; ring
    have hp1 : localUGradLip (mixedZeroClientSeq.X 1) = 0 := by
      rw [localUGradLip_def]; simp [mixedZeroClientSeq]
    simp [Fin.univ_succ, hp0, hp1]
  have hL3_min : mixedZeroClientSeq.L3_min = 0 := by
    rw [FedSONMFSeq.L3_min_def]
    have hp0 : localUGradLip (mixedZeroClientSeq.X 0) = 2 := by
      rw [localUGradLip_def, hnormX0]; ring
    have hp1 : localUGradLip (mixedZeroClientSeq.X 1) = 0 := by
      rw [localUGradLip_def]; simp [mixedZeroClientSeq]
    simp [Fin.univ_succ, hp0, hp1]
  have hL1 : FedSONMFSeq.L1_max (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
    rw [FedSONMFSeq.L1_max_def]; simp [Fin.univ_succ]
  have hparam : Alg2ParamConditions mixedZeroClientSeq (fun _ ↦ 1) := by
    rw [alg2ParamConditions_iff, hη, hL1, hL3_max, L2_eq]
    have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    dsimp [mixedZeroClientSeq]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    exact max_lt (by norm_num) (max_lt (by norm_num) (by nlinarith))
  have htraj : IsAlg2Trajectory mixedZeroClientSeq := by
    rw [isAlg2Trajectory_iff, hη]
    refine ⟨by norm_num, by decide, by norm_num [mixedZeroClientSeq],
      by norm_num [mixedZeroClientSeq], by norm_num [mixedZeroClientSeq],
      by norm_num [mixedZeroClientSeq],
      fun p ↦ mem_nonnegMatrices_iff.2 fun i j ↦ by
        dsimp [mixedZeroClientSeq]
        split_ifs
        · simp only [Matrix.of_apply]; split_ifs <;> norm_num
        · exact le_rfl,
      zero_mem_nonnegMatrices, ?_, fun _ ↦ rfl, ?_, fun _ ↦ hU_orth, fun _ _ _ ↦ rfl, ?_,
      fun _ _ _ _ _ ↦ hU_orth, ?_, ?_, ?_⟩
    · intro s _
      dsimp [mixedZeroClientSeq]
      split_ifs with hs1
      · have h0 : (0 : Matrix (Fin 1) (Fin 2) ℝ) =
            Matrix.of fun _ j ↦ if j = 0 then 0 else 0 := by ext; simp
        have hz : sparseNonnegProx 3 (1 / 25)
            (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (0 : ℝ) else 0) = 0 :=
          rowVec2_prox_zero (μ := 3) (η := 1 / 25) (c := 0) (by norm_num) (by norm_num)
            le_rfl (by norm_num)
        rw [← h0] at hz
        exact hz.symm
      · exact (rowVec2_prox_zero (μ := 3) (η := 1 / 25) (c := 1 / 25) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).symm
    · intro p s hs
      have hs1_ne : s + 1 ≠ 1 := by omega
      rw [mixedZeroClientSeq.localAvgGrad_of_pos p hs]
      dsimp [mixedZeroClientSeq]
      simp only [hs1_ne, ↓reduceIte]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      fin_cases p
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        change Matrix.of (fun _ j ↦ if j = 0 then 1 else 0) =
          (1 / 25 : ℝ)⁻¹ • (0 - Matrix.of fun _ j ↦ if j = 0 then (1 / 25 : ℝ) else 0) -
            (2 : ℝ)⁻¹ •
              (gradVLocalLoss (mixedZeroClientSeq.X 0) _ 0 +
               gradVLocalLoss (mixedZeroClientSeq.X 0) _ 0)
        rw [hgrad0]
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.zero_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> norm_num
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        change Matrix.of (fun _ j ↦ if j = 0 then -1 else 0) =
          (1 / 25 : ℝ)⁻¹ • (0 - Matrix.of fun _ j ↦ if j = 0 then (1 / 25 : ℝ) else 0) -
            (2 : ℝ)⁻¹ •
              (gradVLocalLoss (mixedZeroClientSeq.X 1) _ 0 +
               gradVLocalLoss (mixedZeroClientSeq.X 1) _ 0)
        rw [hgrad1]
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.zero_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> norm_num
    · intro p s _
      dsimp [mixedZeroClientSeq]
      refine ⟨?_, rfl⟩
      split_ifs <;> (ext i j; simp)
    · intro p s k _ _
      dsimp [mixedZeroClientSeq]
      fin_cases p
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        split_ifs with hs1
        · change Matrix.of (fun _ j ↦ if j = 0 then ((k + 1 : ℕ) : ℝ) / 50 else 0) =
            Matrix.of (fun _ j ↦ if j = 0 then (k : ℝ) / 50 else 0) -
              (1 / 100 : ℝ) • (gradVLocalLoss (mixedZeroClientSeq.X 0) _ 0 + 0)
          rw [hgrad0, add_zero]
          ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
            Nat.cast_add, Nat.cast_one]; split_ifs <;> ring
        · change Matrix.of (fun _ j ↦ if j = 0 then ((k + 1 : ℕ) : ℝ) / 100 else 0) =
            Matrix.of (fun _ j ↦ if j = 0 then (k : ℝ) / 100 else 0) -
              (1 / 100 : ℝ) • (gradVLocalLoss (mixedZeroClientSeq.X 0) _ 0 +
                Matrix.of fun _ j ↦ if j = 0 then 1 else 0)
          rw [hgrad0]
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.of_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]; split_ifs <;> ring
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        split_ifs with hs1
        · simp only [add_zero]
          change (0 : Matrix (Fin 1) (Fin 2) ℝ) =
            0 - (1 / 100 : ℝ) • gradVLocalLoss (mixedZeroClientSeq.X 1) _ 0
          rw [hgrad1]
          simp
        · change Matrix.of (fun _ j ↦ if j = 0 then ((k + 1 : ℕ) : ℝ) / 100 else 0) =
            Matrix.of (fun _ j ↦ if j = 0 then (k : ℝ) / 100 else 0) -
              (1 / 100 : ℝ) • (gradVLocalLoss (mixedZeroClientSeq.X 1) _ 0 +
                Matrix.of fun _ j ↦ if j = 0 then -1 else 0)
          rw [hgrad1]
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.zero_apply, Matrix.of_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
          split_ifs <;> ring
    · intro p s k _ _
      dsimp [mixedZeroClientSeq]
      have hstep : 0 < ((k : ℝ) + 1) * (1 / 100) := by positivity
      fin_cases p
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        split_ifs
        · have hp := rowVec2_prox_zero (μ := 3) (η := ((k : ℝ) + 1) * (1 / 100))
            (c := ((k : ℝ) + 1) / 50) (by norm_num) hstep (by positivity) (by linarith)
          simpa only [Nat.cast_add, Nat.cast_one] using hp.symm
        · have hp := rowVec2_prox_zero (μ := 3) (η := ((k : ℝ) + 1) * (1 / 100))
            (c := ((k : ℝ) + 1) / 100) (by norm_num) hstep (by positivity) (by linarith)
          simpa only [Nat.cast_add, Nat.cast_one] using hp.symm
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        split_ifs
        · have h0 : (0 : Matrix (Fin 1) (Fin 2) ℝ) =
              Matrix.of fun _ j ↦ if j = 0 then 0 else 0 := by ext; simp
          have hz := rowVec2_prox_zero (μ := 3) (η := ((k : ℝ) + 1) * (1 / 100)) (c := 0)
            (by norm_num) hstep le_rfl (by positivity)
          rw [← h0] at hz
          exact hz.symm
        · have hp := rowVec2_prox_zero (μ := 3) (η := ((k : ℝ) + 1) * (1 / 100))
            (c := ((k : ℝ) + 1) / 100) (by norm_num) hstep (by positivity) (by linarith)
          simpa only [Nat.cast_add, Nat.cast_one] using hp.symm
    · intro s _
      have hs1_ne : s + 1 ≠ 1 := by omega
      dsimp [mixedZeroClientSeq]
      simp only [hs1_ne, ↓reduceIte]
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero]
      split_ifs <;>
        (ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.zero_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> norm_num)
  refine ⟨mixedZeroClientSeq, fun _ ↦ 1, mixedZeroClientSeq.chBound, hX0_ne, rfl, htraj,
    ?_, ?_, ?_, hasBoundedAnalysisProxSubgrad_of_trajectory htraj hparam, hparam,
    by rw [hL3_max]; norm_num, hL3_min, mixedZeroClientSeq.L3_minPos_pos⟩
  · rw [hasCrossULip_iff]
    refine ⟨fun _ ↦ by norm_num, fun p U V₁ V₂ _ hV₁ hV₂ ↦ ?_⟩
    have hz : ∀ V, IsGeneratedV mixedZeroClientSeq V → V = 0 := fun V hV ↦ by
      rw [isGeneratedV_iff] at hV; rcases hV with ⟨_, _, _, _, _, rfl | rfl⟩ <;> rfl
    rw [hz V₁ hV₁, hz V₂ hV₂, sub_self, sub_self, norm_zero, norm_zero, mul_zero]
  · rw [hasBasisGlobalMin_iff]
    intro p s k _ _ U _
    dsimp [mixedZeroClientSeq]
    change basisSubproblemObj _ 0 1000 _ _ ≤ basisSubproblemObj _ 0 1000 _ U
    rw [basisSubproblemObj_def, basisSubproblemObj_def, localLoss_def, localLoss_def,
      Matrix.mul_zero, Matrix.mul_zero, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero]
    have hnn : 0 ≤ (1000 / 2 : ℝ) * ‖U - Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · rw [hasBoundedProxSubgrad_iff, hη, FedSONMFSeq.chBound_def]
    refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s _ ↦ ?_⟩
    dsimp [mixedZeroClientSeq]
    split_ifs
    · simp only [sub_self, smul_zero, norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)
    · rw [sub_zero]
      have hnorm1 : ‖(1 / 25 : ℝ)⁻¹ •
          (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 / 25 : ℝ) else 0)‖ = 1 := by
        have hsq : ‖(1 / 25 : ℝ)⁻¹ •
            (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 / 25 : ℝ) else 0)‖ ^ 2 =
            1 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
          simp
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
      rw [hnorm1]
      exact le_max_left _ _

end ErrataCounterexamples

end Papers.arxiv_2610_21455
