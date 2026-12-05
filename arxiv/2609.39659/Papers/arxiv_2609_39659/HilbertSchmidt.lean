module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Eun-Young Lee, "A
   Grassmann formula for the spectral order of matrices", arXiv:2609.39659,
   https://arxiv.org/abs/2609.39659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39659.SchattenNorms

/-!
# Hilbert–Schmidt Identities, Operator-Norm Counterexample, and Projection Comparison (Section 3)

This module formalizes the remaining results and examples of Section 3 ("Schatten $p$-norms and
spectral order") of Mohamed Amine Aouichaoui and Eun-Young Lee, *"A Grassmann formula for the
spectral order of matrices"* (`arXiv:2609.39659`):

1. **Operator-norm ($p = \infty$) counterexample (Section 3, lines 384–390)**:
   For $A = \mathrm{diag}(2, 1)$ (`opNormExampleA`) and $B = \mathrm{diag}(0, 1)$
   (`opNormExampleB`), $A \vee B = A$ (`spectralJoin_opNormExampleA_opNormExampleB`),
   $\|A \vee B\|_\infty = \|A + B\|_\infty = 2$, and $A B \ne 0$
   (`opNormExample_norm_eq_two_and_mul_ne_zero`).
2. **Hilbert–Schmidt difference formula `(3.2)` (`\label{eq:hilbert-schmidt}`, lines 392–402)**:
   For $A_0, \dots, A_m \in \mathbb{M}_n^+$, $C_m = \bigvee_{j=0}^m A_j$, and
   $S = \sum_{j=0}^m A_j$,
   $$\|S\|_2^2 - \|C_m\|_2^2 = \sum_{j=0}^{m-1} \|D_{j+1}\|_2^2 +
     2 \sum_{0 \le i < j \le m} \|A_i^{1/2} A_j^{1/2}\|_2^2$$
   (`schattenNorm_two_sq_sum_sub_familyJoinSeq`).
3. **Proposition 3.2 (Frobenius inner product formula, lines 405–411)**:
   For $A, B \in \mathbb{M}_n^+$,
   $$\mathrm{Tr}(A B) =
     \frac{1}{2}\left(\|A + B\|_2^2 - \|A \vee B\|_2^2 - \|A \wedge B\|_2^2\right)$$
   (`re_trace_mul_eq_half_schattenNorm_two_sq` and `trace_mul_eq_half_schattenNorm_two_sq`).
4. **Two-dimensional nonorthogonal rank-one projection comparison (lines 414–432)**:
   For $0 < c < 1$, $P = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ (`projExampleP`) and
   $Q = \begin{pmatrix} c^2 & c\sqrt{1-c^2} \\ c\sqrt{1-c^2} & 1-c^2 \end{pmatrix}$
   (`tiltedProjQ c`) satisfy $P \vee Q = I_2$, $P \wedge Q = 0_2$,
   $\mathrm{Tr}(P \vee Q) = \mathrm{Tr}(P + Q) = 2$, and for every $p > 1$,
   $$\|P \vee Q\|_p^p = 2 < (1 + c)^p + (1 - c)^p = \|P + Q\|_p^p,$$
   with difference $2 c^2 = 2\,\mathrm{Tr}(P Q)$ at $p = 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39659

open Matrix Set Submodule
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Polynomial

variable {n : Type*} {𝕜 : Type*} [RCLike 𝕜]

private lemma posSemidef_of_isStarProjection {m : Type*} [Fintype m]
    {P : Matrix m m 𝕜} (hP : IsStarProjection P) : P.PosSemidef := by
  have h : Pᴴ * P = P := by rw [hP.isHermitian.eq, hP.isIdempotentElem.eq]
  rw [← h]
  exact posSemidef_conjTranspose_mul_self P

private lemma spectrum_eq_zero_or_one_of_isStarProjection {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m 𝕜} (hP : IsStarProjection P) {x : ℝ} (hx : x ∈ spectrum ℝ P) :
    x = 0 ∨ x = 1 := by
  rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  exact Matrix.isStarProjection_eigenvalues_eq_zero_or_one hP i

/-! ### 1. Operator-Norm ($p = \infty$) Counterexample (Section 3, lines 384–390) -/

section OpNormCounterexample

/-- The diagonal matrix $A = \mathrm{diag}(2, 1)$ in Section 3 (line 385). -/
def opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![2, 0; 0, 1]

theorem opNormExampleA_def :
    (opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜) = !![2, 0; 0, 1] := by
  rfl

/-- The diagonal matrix $B = \mathrm{diag}(0, 1)$ in Section 3 (line 385). -/
def opNormExampleB : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![0, 0; 0, 1]

theorem opNormExampleB_def :
    (opNormExampleB : Matrix (Fin 2) (Fin 2) 𝕜) = !![0, 0; 0, 1] := by
  rfl

theorem opNormExampleB_eq_projExampleQ :
    (opNormExampleB : Matrix (Fin 2) (Fin 2) 𝕜) = projExampleQ := by
  rw [opNormExampleB_def, projExampleQ_def]

theorem opNormExampleA_eq_two_smul_projExampleP_add_projExampleQ :
    (opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜) =
      (2 : ℝ) • (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) + projExampleQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [opNormExampleA_def, projExampleP_def, projExampleQ_def, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_ofNat]

theorem posSemidef_opNormExampleB :
    (opNormExampleB : Matrix (Fin 2) (Fin 2) 𝕜).PosSemidef := by
  rw [opNormExampleB_eq_projExampleQ]
  exact posSemidef_of_isStarProjection isStarProjection_projExampleQ

theorem posSemidef_opNormExampleA :
    (opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜).PosSemidef := by
  rw [opNormExampleA_eq_two_smul_projExampleP_add_projExampleQ]
  exact ((posSemidef_of_isStarProjection isStarProjection_projExampleP).smul (by positivity)).add
    (posSemidef_of_isStarProjection isStarProjection_projExampleQ)

/-- In the operator-norm counterexample (Section 3, line 385), $A \vee B = A$. -/
theorem spectralJoin_opNormExampleA_opNormExampleB :
    spectralJoin (opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜) opNormExampleB = opNormExampleA := by
  have hmul :
      ((2 : ℝ) • (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜)) *
        (projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExampleP_def, projExampleQ_def, Matrix.mul_apply, Fin.sum_univ_two]
  have h2P : ((2 : ℝ) • (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜)).PosSemidef :=
    (posSemidef_of_isStarProjection isStarProjection_projExampleP).smul (by positivity)
  have hQ : (projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜).PosSemidef :=
    posSemidef_of_isStarProjection isStarProjection_projExampleQ
  have hjoin :
      spectralJoin ((2 : ℝ) • (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜)) projExampleQ =
        (opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [spectralJoin_eq_add_of_mul_eq_zero h2P hQ hmul,
      ← opNormExampleA_eq_two_smul_projExampleP_add_projExampleQ]
  rw [opNormExampleB_eq_projExampleQ, ← hjoin]
  rw [eq_iff_forall_spectralProj_eq
    (isHermitian_spectralJoin _ _) (isHermitian_spectralJoin _ _)]
  intro t
  rw [spectralProj_spectralJoin (isHermitian_spectralJoin _ _) hQ.isHermitian t,
    spectralProj_spectralJoin h2P.isHermitian hQ.isHermitian t]
  rw [projJoin_def, projJoin_def, matRange_subspaceProj, sup_assoc, sup_idem]

/-- **Operator-norm ($p = \infty$) counterexample** (Section 3, lines 384–390):
For $A = \mathrm{diag}(2, 1)$ and $B = \mathrm{diag}(0, 1)$,
$$A \vee B = A, \qquad \|A \vee B\|_\infty = \|A + B\|_\infty = 2, \qquad A B \ne 0.$$ -/
theorem opNormExample_norm_eq_two_and_mul_ne_zero :
    spectralJoin (opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜) opNormExampleB = opNormExampleA ∧
      ‖spectralJoin (opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜) opNormExampleB‖ = 2 ∧
      ‖(opNormExampleA + opNormExampleB : Matrix (Fin 2) (Fin 2) 𝕜)‖ = 2 ∧
      (opNormExampleA * opNormExampleB : Matrix (Fin 2) (Fin 2) 𝕜) ≠ 0 := by
  have hsum :
      (opNormExampleA + opNormExampleB : Matrix (Fin 2) (Fin 2) 𝕜) =
        (2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [opNormExampleA_def, opNormExampleB_def, one_add_one_eq_two]
  have hnorm_sum : ‖(opNormExampleA + opNormExampleB : Matrix (Fin 2) (Fin 2) 𝕜)‖ = 2 := by
    rw [hsum, norm_smul, norm_one, RCLike.norm_ofNat, mul_one]
  have hle : ‖(opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜)‖ ≤ 2 := by
    rw [← spectralJoin_opNormExampleA_opNormExampleB, ← hnorm_sum]
    exact l2_opNorm_spectralJoin_le_l2_opNorm_add
      posSemidef_opNormExampleA posSemidef_opNormExampleB
  have hge : 2 ≤ ‖(opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜)‖ := by
    let e0 : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![(1 : 𝕜), 0]
    have he0 : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0, Fin.sum_univ_two]
    have hAe0 : (opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜).toEuclideanLin e0 = (2 : 𝕜) • e0 := by
      ext i
      fin_cases i <;>
        simp [e0, opNormExampleA_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hbound := ContinuousLinearMap.le_opNorm
      (opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜).toEuclideanLin.toContinuousLinearMap e0
    have hop :
        ‖(opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜).toEuclideanLin.toContinuousLinearMap‖ =
          ‖(opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜)‖ := rfl
    rw [LinearMap.coe_toContinuousLinearMap', hAe0, norm_smul, RCLike.norm_ofNat, he0, mul_one,
      mul_one, hop] at hbound
    exact hbound
  have hnormA : ‖(opNormExampleA : Matrix (Fin 2) (Fin 2) 𝕜)‖ = 2 := le_antisymm hle hge
  have hmul_ne : (opNormExampleA * opNormExampleB : Matrix (Fin 2) (Fin 2) 𝕜) ≠ 0 := by
    intro h0
    have h11 := congrFun (congrFun h0 1) 1
    simp [opNormExampleA_def, opNormExampleB_def, Matrix.mul_apply, Fin.sum_univ_two] at h11
  exact ⟨spectralJoin_opNormExampleA_opNormExampleB,
    by rw [spectralJoin_opNormExampleA_opNormExampleB, hnormA], hnorm_sum, hmul_ne⟩

end OpNormCounterexample

/-! ### 2. Hilbert–Schmidt Difference Formula `(3.2)` and Proposition 3.2 -/

section HilbertSchmidtFormula

variable [Fintype n] [DecidableEq n]

/-- For positive semidefinite matrices $A, B \in \mathbb{M}_n^+$,
$\|A^{1/2} B^{1/2}\|_2^2 = \mathrm{re}\,\mathrm{Tr}(A B)$ (Section 3, line 402). -/
theorem schattenNorm_two_sq_sqrt_mul_sqrt_eq_re_trace_mul
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    schattenNorm 2 (CFC.sqrt A * CFC.sqrt B) ^ 2 = RCLike.re (A * B).trace := by
  have hAs : (CFC.sqrt A).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hBs : (CFC.sqrt B).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, conjTranspose_mul, hAs.eq, hBs.eq]
  have htr :
      (CFC.sqrt B * CFC.sqrt A * (CFC.sqrt A * CFC.sqrt B)).trace = (A * B).trace := by
    calc (CFC.sqrt B * CFC.sqrt A * (CFC.sqrt A * CFC.sqrt B)).trace
        = ((CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt B * CFC.sqrt B)).trace := by
          rw [Matrix.mul_assoc (CFC.sqrt B), ← Matrix.mul_assoc (CFC.sqrt A),
            Matrix.trace_mul_comm (CFC.sqrt B), Matrix.mul_assoc]
      _ = (A * B).trace := by
          rw [CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  rw [htr]

/-- For a Hermitian matrix $X \in \mathbb{M}_n^{\mathrm{h}}$,
$\|X\|_2^2 = \mathrm{re}\,\mathrm{Tr}(X^2) =
\mathrm{re}\,\mathrm{Tr}(\mathrm{cfc}\,(t \mapsto t^2)\,X)$. -/
theorem schattenNorm_two_sq_eq_re_trace_sq_of_isHermitian
    {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    schattenNorm 2 X ^ 2 = RCLike.re (X ^ 2).trace := by
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hX.eq, sq]

theorem cfc_sq_eq_sq {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    cfc (fun t : ℝ ↦ t ^ 2) X = X ^ 2 := by
  have h : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ (Polynomial.X ^ 2 : ℝ[X]).eval t := by
    ext t
    simp
  rw [h, cfc_polynomial (Polynomial.X ^ 2 : ℝ[X]) X hX.isSelfAdjoint]
  simp

private lemma re_trace_sum_sq_eq {m : ℕ} (A : ℕ → Matrix n n 𝕜) :
    RCLike.re ((∑ k : Fin (m + 1), A k.1) ^ 2).trace =
      (∑ k : Fin (m + 1), RCLike.re ((A k.1) ^ 2).trace) +
        2 * ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, RCLike.re (A i.1 * A j.1).trace := by
  induction m with
  | zero =>
    simp
  | succ m ihm =>
    rw [Fin.sum_univ_castSucc (n := m + 1)]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    set S := ∑ i : Fin (m + 1), A i.1
    have hsq :
        (S + A (m + 1)) ^ 2 = S ^ 2 + A (m + 1) ^ 2 + (S * A (m + 1) + A (m + 1) * S) := by
      simp only [sq, Matrix.add_mul, Matrix.mul_add]
      abel
    have htr_add :
        RCLike.re ((S + A (m + 1)) ^ 2).trace =
          RCLike.re (S ^ 2).trace + RCLike.re (A (m + 1) ^ 2).trace +
            2 * ∑ i : Fin (m + 1), RCLike.re (A i.1 * A (m + 1)).trace := by
      have hcomm : (A (m + 1) * S).trace = (S * A (m + 1)).trace :=
        Matrix.trace_mul_comm (A (m + 1)) S
      have hSA :
          RCLike.re (S * A (m + 1)).trace =
            ∑ i : Fin (m + 1), RCLike.re (A i.1 * A (m + 1)).trace := by
        simp [S, Matrix.sum_mul, Matrix.trace_sum]
      rw [hsq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        map_add, map_add, map_add, hcomm, ← two_mul, hSA]
    have hsum_sq :
        (∑ k : Fin (m + 2), RCLike.re ((A k.1) ^ 2).trace) =
          (∑ k : Fin (m + 1), RCLike.re ((A k.1) ^ 2).trace) +
            RCLike.re ((A (m + 1)) ^ 2).trace := by
      rw [Fin.sum_univ_castSucc (n := m + 1)]
      rfl
    have hpairs :
        (∑ i : Fin (m + 2), ∑ j ∈ Finset.Ioi i, RCLike.re (A i.1 * A j.1).trace) =
          (∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, RCLike.re (A i.1 * A j.1).trace) +
            ∑ i : Fin (m + 1), RCLike.re (A i.1 * A (m + 1)).trace := by
      rw [Fin.sum_univ_castSucc (n := m + 1)]
      have hlast :
          (∑ j ∈ Finset.Ioi (Fin.last (m + 1)),
            RCLike.re (A (Fin.last (m + 1)).1 * A j.1).trace) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact (not_le_of_gt (Finset.mem_Ioi.mp hj) (Fin.le_last j)).elim
      rw [hlast, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hIoi :
          Finset.Ioi (i.castSucc) =
            insert (Fin.last (m + 1)) (Finset.map Fin.castSuccEmb (Finset.Ioi i)) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        refine Fin.lastCases (n := m + 1)
          (motive := fun j ↦ (i.castSucc < j ↔ j = Fin.last (m + 1) ∨ ∃ a > i, a.castSucc = j))
          (by simp [Fin.castSucc_lt_last])
          (fun k ↦ by
            simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, false_or,
              Fin.castSucc_inj, exists_eq_right])
          j
      have hnotMem : Fin.last (m + 1) ∉ Finset.map Fin.castSuccEmb (Finset.Ioi i) := by
        simp
      rw [hIoi, Finset.sum_insert hnotMem, Finset.sum_map, add_comm]
      rfl
    rw [htr_add, ihm, hsum_sq, hpairs]
    ring

/-- **Hilbert–Schmidt difference formula `(3.2)`** (`\label{eq:hilbert-schmidt}`, Section 3,
lines 395–400):
For $A_0, \dots, A_m \in \mathbb{M}_n^+$, $C_m = \bigvee_{j=0}^m A_j$, and
$S = \sum_{j=0}^m A_j$,
$$\|S\|_2^2 - \|C_m\|_2^2 = \sum_{j=0}^{m-1} \|D_{j+1}\|_2^2 +
  2 \sum_{0 \le i < j \le m} \|A_i^{1/2} A_j^{1/2}\|_2^2.$$ -/
theorem schattenNorm_two_sq_sum_sub_familyJoinSeq
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) :
    schattenNorm 2 (∑ k : Fin (m + 1), A k.1) ^ 2 - schattenNorm 2 (familyJoinSeq A m) ^ 2 =
      (∑ j : Fin m, schattenNorm 2 (familyMeetSeq A (j.1 + 1)) ^ 2) +
        2 * ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i,
          schattenNorm 2 (CFC.sqrt (A i.1) * CFC.sqrt (A j.1)) ^ 2 := by
  have hS_herm : (∑ k : Fin (m + 1), A k.1).IsHermitian :=
    (posSemidef_sum _ fun k _ ↦ hA k.1 (Nat.le_of_lt_succ k.2)).isHermitian
  have hC_herm : (familyJoinSeq A m).IsHermitian :=
    isHermitian_familyJoinSeq m fun j hj ↦ (hA j hj).isHermitian
  have hfam := congrArg RCLike.re
    (trace_cfc_familyJoinSeq_add_sum_trace_cfc_familyMeetSeq
      m (fun j hj ↦ (hA j hj).isHermitian) (fun t : ℝ ↦ t ^ 2))
  rw [map_add, map_sum, map_sum, cfc_sq_eq_sq hC_herm,
    ← schattenNorm_two_sq_eq_re_trace_sq_of_isHermitian hC_herm] at hfam
  have hD :
      (∑ j : Fin m, RCLike.re (cfc (fun t : ℝ ↦ t ^ 2) (familyMeetSeq A (j.1 + 1))).trace) =
        ∑ j : Fin m, schattenNorm 2 (familyMeetSeq A (j.1 + 1)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [cfc_sq_eq_sq (isHermitian_familyMeetSeq A (j.1 + 1)),
        schattenNorm_two_sq_eq_re_trace_sq_of_isHermitian (isHermitian_familyMeetSeq A (j.1 + 1))]
  have hA_sq :
      (∑ k : Fin (m + 1), RCLike.re (cfc (fun t : ℝ ↦ t ^ 2) (A k.1)).trace) =
        ∑ k : Fin (m + 1), RCLike.re ((A k.1) ^ 2).trace :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [cfc_sq_eq_sq (hA k.1 (Nat.le_of_lt_succ k.2)).isHermitian]
  rw [hD, hA_sq] at hfam
  have hpairs :
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, RCLike.re (A i.1 * A j.1).trace) =
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i,
          schattenNorm 2 (CFC.sqrt (A i.1) * CFC.sqrt (A j.1)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      (schattenNorm_two_sq_sqrt_mul_sqrt_eq_re_trace_mul
        (hA i.1 (Nat.le_of_lt_succ i.2)) (hA j.1 (Nat.le_of_lt_succ j.2))).symm
  rw [schattenNorm_two_sq_eq_re_trace_sq_of_isHermitian hS_herm,
    re_trace_sum_sq_eq A, ← hfam, hpairs]
  ring

/-- **Proposition 3.2, real trace form** (Section 3, lines 405–411):
For $A, B \in \mathbb{M}_n^{\mathrm{h}}$ (and in particular for $A, B \in \mathbb{M}_n^+$),
$$\mathrm{re}\,\mathrm{Tr}(A B) =
  \frac{1}{2}\left(\|A + B\|_2^2 - \|A \vee B\|_2^2 - \|A \wedge B\|_2^2\right).$$ -/
theorem re_trace_mul_eq_half_schattenNorm_two_sq
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (A * B).trace =
      (1 / 2 : ℝ) *
        (schattenNorm 2 (A + B) ^ 2 -
          schattenNorm 2 (spectralJoin A B) ^ 2 -
          schattenNorm 2 (spectralMeet A B) ^ 2) := by
  have htr := congrArg RCLike.re
    (trace_cfc_spectralJoin_add_trace_cfc_spectralMeet hA hB (fun t : ℝ ↦ t ^ 2))
  rw [map_add, map_add, cfc_sq_eq_sq (isHermitian_spectralJoin A B),
    cfc_sq_eq_sq (isHermitian_spectralMeet A B), cfc_sq_eq_sq hA, cfc_sq_eq_sq hB,
    ← schattenNorm_two_sq_eq_re_trace_sq_of_isHermitian (isHermitian_spectralJoin A B),
    ← schattenNorm_two_sq_eq_re_trace_sq_of_isHermitian (isHermitian_spectralMeet A B)] at htr
  have hsum_sq :
      (A + B) ^ 2 = A ^ 2 + B ^ 2 + (A * B + B * A) := by
    simp only [sq, Matrix.add_mul, Matrix.mul_add]
    abel
  have hAB : RCLike.re ((A + B) ^ 2).trace =
      RCLike.re (A ^ 2).trace + RCLike.re (B ^ 2).trace + 2 * RCLike.re (A * B).trace := by
    rw [hsum_sq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      map_add, map_add, map_add, Matrix.trace_mul_comm B A, ← two_mul]
  rw [schattenNorm_two_sq_eq_re_trace_sq_of_isHermitian (hA.add hB), hAB, ← htr]
  ring

/-- **Proposition 3.2, scalar trace form** (Section 3, lines 405–411):
For $A, B \in \mathbb{M}_n^+$,
$$\mathrm{Tr}(A B) =
  \frac{1}{2}\left(\|A + B\|_2^2 - \|A \vee B\|_2^2 - \|A \wedge B\|_2^2\right).$$ -/
theorem trace_mul_eq_half_schattenNorm_two_sq
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace =
      (((1 / 2 : ℝ) *
        (schattenNorm 2 (A + B) ^ 2 -
          schattenNorm 2 (spectralJoin A B) ^ 2 -
          schattenNorm 2 (spectralMeet A B) ^ 2) : ℝ) : 𝕜) := by
  have hself : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA.isHermitian.eq, hB.isHermitian.eq,
      Matrix.trace_mul_comm]
  have hre : ((RCLike.re (A * B).trace : ℝ) : 𝕜) = (A * B).trace :=
    RCLike.conj_eq_iff_re.mp hself
  rw [← hre, re_trace_mul_eq_half_schattenNorm_two_sq hA.isHermitian hB.isHermitian]

end HilbertSchmidtFormula

/-! ### 3. Two-Dimensional Nonorthogonal Rank-One Projection Comparison (lines 414–432) -/

section TiltedProjectionExample

/-- The rank-one orthogonal projection
$Q(c) = \begin{pmatrix} c^2 & c\sqrt{1-c^2} \\ c\sqrt{1-c^2} & 1-c^2 \end{pmatrix}$ in Section 3
(lines 419–422). -/
def tiltedProjQ (c : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![((c ^ 2 : ℝ) : 𝕜), ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜);
    ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜), ((1 - c ^ 2 : ℝ) : 𝕜)]

theorem tiltedProjQ_def (c : ℝ) :
    (tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) =
      !![((c ^ 2 : ℝ) : 𝕜), ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜);
        ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜), ((1 - c ^ 2 : ℝ) : 𝕜)] := by
  rfl

/-- For $0 \le c \le 1$, `tiltedProjQ c` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_tiltedProjQ {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsStarProjection (tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) := by
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 :=
    Real.mul_self_sqrt h1c
  have h00 : ((c ^ 2 : ℝ) : 𝕜) * ((c ^ 2 : ℝ) : 𝕜) +
      ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) * ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) =
      ((c ^ 2 : ℝ) : 𝕜) := by
    norm_cast
    calc c ^ 2 * c ^ 2 + c * Real.sqrt (1 - c ^ 2) * (c * Real.sqrt (1 - c ^ 2))
        = c ^ 4 + c ^ 2 * (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2)) := by ring
      _ = c ^ 2 := by rw [hsqrt]; ring
  have h01 : ((c ^ 2 : ℝ) : 𝕜) * ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) +
      ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) * ((1 - c ^ 2 : ℝ) : 𝕜) =
      ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) := by
    norm_cast
    ring
  have h10 : ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) * ((c ^ 2 : ℝ) : 𝕜) +
      ((1 - c ^ 2 : ℝ) : 𝕜) * ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) =
      ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) := by
    norm_cast
    ring
  have h11 : ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) * ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) +
      ((1 - c ^ 2 : ℝ) : 𝕜) * ((1 - c ^ 2 : ℝ) : 𝕜) =
      ((1 - c ^ 2 : ℝ) : 𝕜) := by
    norm_cast
    calc c * Real.sqrt (1 - c ^ 2) * (c * Real.sqrt (1 - c ^ 2)) + (1 - c ^ 2) * (1 - c ^ 2)
        = c ^ 2 * (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2)) + (1 - c ^ 2) ^ 2 := by ring
      _ = 1 - c ^ 2 := by rw [hsqrt]; ring
  rw [isStarProjection_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j
    · simpa [tiltedProjQ_def, Matrix.mul_apply, Fin.sum_univ_two] using h00
    · simpa [tiltedProjQ_def, Matrix.mul_apply, Fin.sum_univ_two] using h01
    · simpa [tiltedProjQ_def, Matrix.mul_apply, Fin.sum_univ_two] using h10
    · simpa [tiltedProjQ_def, Matrix.mul_apply, Fin.sum_univ_two] using h11
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [tiltedProjQ_def]

/-- `projExampleP` has rank $1$ (Section 3, line 424). -/
theorem rank_projExampleP :
    (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜).rank = 1 := by
  have htr : RCLike.re (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜).trace = 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, projExampleP_def]
  have hrank := Matrix.isStarProjection_re_trace_eq_rank
    (𝕜 := 𝕜) isStarProjection_projExampleP
  rw [htr] at hrank
  exact_mod_cast hrank.symm

/-- For $0 \le c \le 1$, `tiltedProjQ c` has rank $1$ (Section 3, line 424). -/
theorem rank_tiltedProjQ {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).rank = 1 := by
  have htr : RCLike.re (tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).trace = 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, tiltedProjQ_def]
  have hrank := Matrix.isStarProjection_re_trace_eq_rank
    (isStarProjection_tiltedProjQ (𝕜 := 𝕜) hc0 hc1)
  rw [htr] at hrank
  exact_mod_cast hrank.symm

/-- For every $c \in \mathbb{R}$, $\mathrm{Tr}(P Q(c)) = c^2$ (Section 3, line 431). -/
theorem trace_projExampleP_mul_tiltedProjQ {c : ℝ} :
    (projExampleP * tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).trace = ((c ^ 2 : ℝ) : 𝕜) := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    projExampleP_def, tiltedProjQ_def]

/-- For $0 < c < 1$, $P Q(c) \ne 0$, so $P$ and $Q(c)$ are nonorthogonal
(Section 3, line 424). -/
theorem projExampleP_mul_tiltedProjQ_ne_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (projExampleP * tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) ≠ 0 := by
  intro hzero
  have h01 := congrFun (congrFun hzero 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, projExampleP_def, tiltedProjQ_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply,
    one_mul, zero_mul, add_zero] at h01
  have hpos : 0 < c * Real.sqrt (1 - c ^ 2) :=
    mul_pos hc0 (Real.sqrt_pos.mpr (by nlinarith))
  have hreal : c * Real.sqrt (1 - c ^ 2) = 0 := by
    exact_mod_cast h01
  exact hpos.ne' hreal

/-- For $0 < c < 1$, $\mathrm{Ran}\,P \sqcap \mathrm{Ran}\,Q(c) = \{0\}$ (Section 3, line 424). -/
theorem matRange_projExampleP_inf_tiltedProjQ_eq_bot {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    matRange (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) ⊓ matRange (tiltedProjQ c) = ⊥ := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  rw [eq_bot_iff]
  rintro x ⟨hxP, hxQ⟩
  rw [SetLike.mem_coe, mem_matRange_iff] at hxP hxQ
  rcases hxP with ⟨u, rfl⟩
  rcases hxQ with ⟨v, hv⟩
  have h0 := congrFun (congrArg WithLp.ofLp hv) 0
  have h1 := congrFun (congrArg WithLp.ofLp hv) 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, projExampleP_def, tiltedProjQ_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_zero, zero_mul] at h0 h1
  have hcoeff :
      ((1 - c ^ 2 : ℝ) : 𝕜) * ((c ^ 2 : ℝ) : 𝕜) =
        ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) * ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) := by
    norm_cast
    calc (1 - c ^ 2) * c ^ 2
        = c ^ 2 * (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2)) := by
          rw [Real.mul_self_sqrt h1c.le]
          ring
      _ = c * Real.sqrt (1 - c ^ 2) * (c * Real.sqrt (1 - c ^ 2)) := by ring
  have hrel :
      ((1 - c ^ 2 : ℝ) : 𝕜) * (1 * u.ofLp 0) =
        ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) * 0 := by
    rw [← h0, ← h1]
    linear_combination (v.ofLp 0) * hcoeff
  rw [one_mul, mul_zero] at hrel
  have hu0 : u.ofLp 0 = 0 := by
    have h1c_ne : ((1 - c ^ 2 : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast h1c.ne'
    exact (mul_eq_zero.mp hrel).resolve_left h1c_ne
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_two, projExampleP_def, hu0]

/-- For $0 < c < 1$, $P \wedge Q(c) = 0_2$ (Section 3, line 425). -/
theorem spectralMeet_projExampleP_tiltedProjQ {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    spectralMeet (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c) = 0 := by
  rw [spectralMeet_eq_projMeet isStarProjection_projExampleP
    (isStarProjection_tiltedProjQ hc0.le hc1.le),
    projMeet_def, matRange_projExampleP_inf_tiltedProjQ_eq_bot hc0 hc1, subspaceProj_bot]

/-- For $0 < c < 1$, $\mathrm{Tr}(P \vee Q(c)) = \mathrm{Tr}(P + Q(c)) = 2$
(Section 3, line 426). -/
theorem trace_spectralJoin_eq_trace_add_tiltedProjQ {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c)).trace =
      (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).trace ∧
    (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).trace = 2 := by
  have h1 := (trace_spectralJoin_eq_trace_add_iff_matRange_inf_eq_bot (𝕜 := 𝕜)
    (posSemidef_of_isStarProjection isStarProjection_projExampleP)
    (posSemidef_of_isStarProjection (isStarProjection_tiltedProjQ hc0.le hc1.le))).mpr
    (matRange_projExampleP_inf_tiltedProjQ_eq_bot hc0 hc1)
  have h2 : (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).trace = 2 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.add_apply,
      projExampleP_def, tiltedProjQ_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  exact ⟨h1, h2⟩

/-- For $0 < c < 1$, $P \vee Q(c) = I_2$ (Section 3, line 425). -/
theorem spectralJoin_projExampleP_tiltedProjQ {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c) = 1 := by
  have hproj :
      IsStarProjection
        (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c)) := by
    rw [spectralJoin_eq_projJoin isStarProjection_projExampleP
      (isStarProjection_tiltedProjQ hc0.le hc1.le)]
    exact isStarProjection_projJoin _ _
  have htr :
      RCLike.re
        (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c)).trace = 2 := by
    rcases trace_spectralJoin_eq_trace_add_tiltedProjQ (𝕜 := 𝕜) hc0 hc1 with ⟨h1, h2⟩
    rw [h1, h2]
    norm_num
  have hrank := Matrix.isStarProjection_re_trace_eq_rank hproj
  rw [htr, rank_eq_finrank_matRange] at hrank
  have hfinrank :
      Module.finrank 𝕜
        (matRange (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c))) =
      Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast hrank.symm
  have htop :
      matRange (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfinrank
  rw [← subspaceProj_matRange_of_isStarProjection hproj, htop, subspaceProj_top]

/-- For $0 < p$ and $0 < c < 1$, $\|P \vee Q(c)\|_p^p = 2$ (Section 3, line 429). -/
theorem schattenNorm_rpow_spectralJoin_projExampleP_tiltedProjQ
    {p c : ℝ} (hp : 0 < p) (hc0 : 0 < c) (hc1 : c < 1) :
    schattenNorm p
      (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c)) ^ p = 2 := by
  rw [spectralJoin_projExampleP_tiltedProjQ hc0 hc1,
    schattenNorm_rpow_eq_re_trace_cfc_of_posSemidef Matrix.PosSemidef.one hp]
  have hcfc :
      cfc (fun t : ℝ ↦ t ^ p) (1 : Matrix (Fin 2) (Fin 2) 𝕜) = 1 := by
    have h1 :
        cfc (fun t : ℝ ↦ t ^ p) (1 : Matrix (Fin 2) (Fin 2) 𝕜) =
          cfc (id : ℝ → ℝ) (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      refine cfc_congr fun x hx ↦ ?_
      rcases spectrum_eq_zero_or_one_of_isStarProjection
        (IsStarProjection.one (Matrix (Fin 2) (Fin 2) 𝕜)) hx with rfl | rfl
      · simp [Real.zero_rpow hp.ne']
      · simp
    rw [h1, cfc_id ℝ (1 : Matrix (Fin 2) (Fin 2) 𝕜) isHermitian_one.isSelfAdjoint]
  rw [hcfc, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- The $2 \times 2$ rotation matrix
$U(c) = \begin{pmatrix} \sqrt{\frac{1+c}{2}} & -\sqrt{\frac{1-c}{2}} \\
\sqrt{\frac{1-c}{2}} & \sqrt{\frac{1+c}{2}} \end{pmatrix}$ diagonalizing $P + Q(c)$ to
$\mathrm{diag}(1 + c, 1 - c)$. -/
def tiltedProjEigUnitary (c : ℝ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜), -((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜);
    ((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜), ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜)]

theorem tiltedProjEigUnitary_def (c : ℝ) :
    (tiltedProjEigUnitary c : Matrix (Fin 2) (Fin 2) 𝕜) =
      !![((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜), -((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜);
        ((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜), ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜)] := by
  rfl

theorem tiltedProjEigUnitary_mem_unitaryGroup {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    tiltedProjEigUnitary (𝕜 := 𝕜) c ∈ Matrix.unitaryGroup (Fin 2) 𝕜 := by
  have hplus : 0 ≤ (1 + c) / 2 := by linarith
  have hminus : 0 ≤ (1 - c) / 2 := by linarith
  have hsq :
      ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) * ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) +
        ((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜) * ((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜) = 1 := by
    norm_cast
    rw [Real.mul_self_sqrt hplus, Real.mul_self_sqrt hminus]
    ring
  have hsq' :
      -((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜) * -((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜) +
        ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) * ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) = 1 := by
    rw [neg_mul_neg, add_comm, hsq]
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [tiltedProjEigUnitary_def, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, conjTranspose_apply,
      Matrix.one_apply, RCLike.star_def, map_neg, RCLike.conj_ofReal, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
  · exact hsq
  · ring
  · ring
  · exact hsq'

/-- For $0 \le c \le 1$, $P + Q(c) = U(c)\,\mathrm{diag}(1 + c, 1 - c)\,U(c)^{\mathrm{H}}$
(Section 3, lines 425–426). -/
theorem add_projExampleP_tiltedProjQ_eq_conj_diagonal {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) =
      tiltedProjEigUnitary c *
        ((1 + c : ℝ) • (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) +
          (1 - c : ℝ) • (projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜)) *
        (tiltedProjEigUnitary c)ᴴ := by
  have hplus : 0 ≤ (1 + c) / 2 := by linarith
  have hminus : 0 ≤ (1 - c) / 2 := by linarith
  have hu2 : Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 + c) / 2) = (1 + c) / 2 :=
    Real.mul_self_sqrt hplus
  have hv2 : Real.sqrt ((1 - c) / 2) * Real.sqrt ((1 - c) / 2) = (1 - c) / 2 :=
    Real.mul_self_sqrt hminus
  have huv : 2 * (Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2)) = Real.sqrt (1 - c ^ 2) := by
    rw [← Real.sqrt_mul hplus]
    have hprod : (1 + c) / 2 * ((1 - c) / 2) = (1 - c ^ 2) / 4 := by ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hprod, Real.sqrt_div (by nlinarith), hsqrt4]
    ring
  have h00 :
      1 + ((c ^ 2 : ℝ) : 𝕜) =
        ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) * ((1 + c : ℝ) : 𝕜) *
          ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) +
        (-((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜)) * ((1 - c : ℝ) : 𝕜) *
          (-((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜)) := by
    norm_cast
    calc 1 + c ^ 2
        = (1 + c) * (Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 + c) / 2)) +
          (1 - c) * (Real.sqrt ((1 - c) / 2) * Real.sqrt ((1 - c) / 2)) := by
          rw [hu2, hv2]
          ring
      _ = _ := by ring
  have h01 :
      ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) =
        ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) * ((1 + c : ℝ) : 𝕜) *
          ((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜) +
        (-((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜)) * ((1 - c : ℝ) : 𝕜) *
          ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) := by
    norm_cast
    calc c * Real.sqrt (1 - c ^ 2)
        = c * (2 * (Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2))) := by rw [huv]
      _ = _ := by ring
  have h10 :
      ((c * Real.sqrt (1 - c ^ 2) : ℝ) : 𝕜) =
        ((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜) * ((1 + c : ℝ) : 𝕜) *
          ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) +
        ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) * ((1 - c : ℝ) : 𝕜) *
          (-((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜)) := by
    norm_cast
    calc c * Real.sqrt (1 - c ^ 2)
        = c * (2 * (Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2))) := by rw [huv]
      _ = _ := by ring
  have h11 :
      ((1 - c ^ 2 : ℝ) : 𝕜) =
        ((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜) * ((1 + c : ℝ) : 𝕜) *
          ((Real.sqrt ((1 - c) / 2) : ℝ) : 𝕜) +
        ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) * ((1 - c : ℝ) : 𝕜) *
          ((Real.sqrt ((1 + c) / 2) : ℝ) : 𝕜) := by
    norm_cast
    calc 1 - c ^ 2
        = (1 + c) * (Real.sqrt ((1 - c) / 2) * Real.sqrt ((1 - c) / 2)) +
          (1 - c) * (Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 + c) / 2)) := by
          rw [hu2, hv2]
          ring
      _ = _ := by ring
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (1 + c),
    RCLike.real_smul_eq_coe_smul (K := 𝕜) (1 - c)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [projExampleP_def, projExampleQ_def, tiltedProjQ_def, tiltedProjEigUnitary_def,
      Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      conjTranspose_apply, smul_eq_mul,
      mul_zero, add_zero, zero_add, mul_one,
      RCLike.star_def, map_neg, RCLike.conj_ofReal, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma cfc_rpow_smul_isStarProjection {P : Matrix (Fin 2) (Fin 2) 𝕜}
    (hP : IsStarProjection P) {a p : ℝ} (hp : 0 < p) :
    cfc (fun t : ℝ ↦ t ^ p) (a • P) = (a ^ p) • P := by
  classical
  set q : ℝ[X] := Polynomial.C (a ^ p) * Polynomial.X
  have h1 :
      cfc (fun t : ℝ ↦ t ^ p) (a • P) =
        cfc (fun t : ℝ ↦ (a * t) ^ p) P := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) ((a • ·) '' spectrum ℝ P) :=
      (P.finite_real_spectrum.image (a • ·)).continuousOn _
    simpa [smul_eq_mul] using
      (cfc_comp_smul a (fun t : ℝ ↦ t ^ p) P
        (hf := hcont) (ha := hP.isHermitian.isSelfAdjoint)).symm
  have h2 :
      cfc (fun t : ℝ ↦ (a * t) ^ p) P = Polynomial.aeval P q := by
    rw [← cfc_polynomial q P hP.isHermitian.isSelfAdjoint]
    refine cfc_congr fun x hx ↦ ?_
    rcases spectrum_eq_zero_or_one_of_isStarProjection hP hx with rfl | rfl
    · simp [q, Real.zero_rpow hp.ne']
    · simp [q]
  have haeval : Polynomial.aeval P q = (a ^ p) • P := by
    simp only [q, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    ext i j
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h1, h2, haeval]

/-- For $0 < p$ and $0 < c < 1$, $\|P + Q(c)\|_p^p = (1 + c)^p + (1 - c)^p$
(Section 3, line 429). -/
theorem schattenNorm_rpow_add_projExampleP_tiltedProjQ
    {p c : ℝ} (hp : 0 < p) (hc0 : 0 < c) (hc1 : c < 1) :
    schattenNorm p (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) ^ p =
      (1 + c) ^ p + (1 - c) ^ p := by
  let U : Matrix.unitaryGroup (Fin 2) 𝕜 :=
    ⟨tiltedProjEigUnitary c, tiltedProjEigUnitary_mem_unitaryGroup hc0.le hc1.le⟩
  set D : Matrix (Fin 2) (Fin 2) 𝕜 :=
    (1 + c : ℝ) • (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) +
      (1 - c : ℝ) • (projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜)
  have h1c_pos : 0 ≤ 1 + c := by linarith
  have h1mc_pos : 0 ≤ 1 - c := by linarith
  have hP_psd := posSemidef_of_isStarProjection (𝕜 := 𝕜) isStarProjection_projExampleP
  have hQ_psd := posSemidef_of_isStarProjection (𝕜 := 𝕜) isStarProjection_projExampleQ
  have hD_psd : D.PosSemidef :=
    (hP_psd.smul h1c_pos).add (hQ_psd.smul h1mc_pos)
  have hnorm_eq :
      schattenNorm p (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) =
        schattenNorm p D := by
    rw [add_projExampleP_tiltedProjQ_eq_conj_diagonal hc0.le hc1.le]
    change schattenNorm p
        ((U : Matrix (Fin 2) (Fin 2) 𝕜) * D *
          ((star U : Matrix.unitaryGroup (Fin 2) 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜)) =
      schattenNorm p D
    rw [schattenNorm_mul_unitary p ((U : Matrix (Fin 2) (Fin 2) 𝕜) * D) (star U),
      schattenNorm_unitary_mul p U D]
  have hmul :
      ((1 + c : ℝ) • (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜)) *
        ((1 - c : ℝ) • (projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExampleP_def, projExampleQ_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hf0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  rw [hnorm_eq, schattenNorm_rpow_eq_re_trace_cfc_of_posSemidef hD_psd hp,
    cfc_add_of_mul_eq_zero
      (hP_psd.smul h1c_pos).isHermitian
      (hQ_psd.smul h1mc_pos).isHermitian hmul hf0,
    cfc_rpow_smul_isStarProjection isStarProjection_projExampleP hp,
    cfc_rpow_smul_isStarProjection isStarProjection_projExampleQ hp,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, map_add]
  have htrP : (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜).trace = 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, projExampleP_def]
  have htrQ : (projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜).trace = 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, projExampleQ_def]
  rw [htrP, htrQ]
  simp [Algebra.smul_def]

/-- **Strict Schatten $p$-norm inequality for two nonorthogonal rank-one projections**
(Section 3, lines 427–430):
For $1 < p < \infty$ and $0 < c < 1$,
$$\|P \vee Q(c)\|_p^p = 2 < (1 + c)^p + (1 - c)^p = \|P + Q(c)\|_p^p.$$ -/
theorem schattenNorm_rpow_spectralJoin_lt_add_tiltedProjQ
    {p c : ℝ} (hp : 1 < p) (hc0 : 0 < c) (hc1 : c < 1) :
    schattenNorm p (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c)) ^ p <
      schattenNorm p (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [schattenNorm_rpow_spectralJoin_projExampleP_tiltedProjQ hp0 hc0 hc1,
    schattenNorm_rpow_add_projExampleP_tiltedProjQ hp0 hc0 hc1]
  have hstrict := (strictConvexOn_rpow hp).2
    (show (1 + c : ℝ) ∈ Set.Ici (0 : ℝ) by change 0 ≤ 1 + c; linarith)
    (show (1 - c : ℝ) ∈ Set.Ici (0 : ℝ) by change 0 ≤ 1 - c; linarith)
    (show (1 + c : ℝ) ≠ 1 - c by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (1 + c) + (1 / 2 : ℝ) • (1 - c) = 1 := by
    simp only [smul_eq_mul]
    ring
  dsimp only at hstrict
  rw [hmid, Real.one_rpow] at hstrict
  simp only [smul_eq_mul] at hstrict
  linarith

/-- At $p = 2$, the Hilbert–Schmidt squared-norm difference is
$\|P + Q(c)\|_2^2 - \|P \vee Q(c)\|_2^2 = 2 c^2 = 2\,\mathrm{re}\,\mathrm{Tr}(P Q(c))$
(Section 3, lines 431–432). -/
theorem schattenNorm_two_sq_add_sub_spectralJoin_tiltedProjQ
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    schattenNorm 2 (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) ^ 2 -
        schattenNorm 2
          (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c)) ^ 2 =
      2 * c ^ 2 ∧
    2 * RCLike.re (projExampleP * tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).trace =
      2 * c ^ 2 := by
  have h1 := schattenNorm_rpow_add_projExampleP_tiltedProjQ
    (𝕜 := 𝕜) two_pos hc0 hc1
  have h2 := schattenNorm_rpow_spectralJoin_projExampleP_tiltedProjQ
    (𝕜 := 𝕜) two_pos hc0 hc1
  simp only [Real.rpow_two] at h1 h2
  have htr : RCLike.re (projExampleP * tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).trace = c ^ 2 := by
    rw [trace_projExampleP_mul_tiltedProjQ, RCLike.ofReal_re]
  refine ⟨?_, by rw [htr]⟩
  rw [h1, h2]
  ring

/-- Scalar trace form at $p = 2$ (Section 3, line 431):
$\bigl(\|P + Q(c)\|_2^2 - \|P \vee Q(c)\|_2^2 : \mathbb{K}\bigr) =
  2 c^2 = 2\,\mathrm{Tr}(P Q(c))$. -/
theorem schattenNorm_two_sq_add_sub_spectralJoin_eq_two_mul_trace_tiltedProjQ
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ((schattenNorm 2 (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) ^ 2 -
        schattenNorm 2
          (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c)) ^ 2 : ℝ) :
        𝕜) =
      ((2 * c ^ 2 : ℝ) : 𝕜) ∧
    2 * (projExampleP * tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).trace =
      ((2 * c ^ 2 : ℝ) : 𝕜) ∧
    ((schattenNorm 2 (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) ^ 2 -
        schattenNorm 2
          (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c)) ^ 2 : ℝ) :
        𝕜) =
      2 * (projExampleP * tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).trace := by
  have hdiff := (schattenNorm_two_sq_add_sub_spectralJoin_tiltedProjQ (𝕜 := 𝕜) hc0 hc1).1
  have h1 :
      ((schattenNorm 2 (projExampleP + tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜) ^ 2 -
          schattenNorm 2
            (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) (tiltedProjQ c)) ^ 2 : ℝ) :
          𝕜) =
        ((2 * c ^ 2 : ℝ) : 𝕜) := by
    rw [hdiff]
  have h2 :
      2 * (projExampleP * tiltedProjQ c : Matrix (Fin 2) (Fin 2) 𝕜).trace =
        ((2 * c ^ 2 : ℝ) : 𝕜) := by
    rw [trace_projExampleP_mul_tiltedProjQ]
    push_cast
    ring
  exact ⟨h1, h2, h1.trans h2.symm⟩

end TiltedProjectionExample

end Papers.arxiv_2609_39659

end
