module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addison Ballif, Christino Tamon, Gabriel
   Tucker, "Controlling quantum state transfer in rooted products", arXiv:2609.14537 (v1),
   https://arxiv.org/abs/2609.14537. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14537.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5 Counterexamples, Refutations, and Non-Vacuity Witnesses

Formal disproofs of Lemma 6 (`lemma:controllable-condition`), Claim 2 (`claim:matrix-inverse`),
and Theorem 6 (final theorem) from Section 5 of Addison Ballif, Christino Tamon, and Gabriel
Tucker, *Controlling quantum state transfer in rooted products* (`arXiv:2609.14537v1`), together
with the joint non-vacuity witness `section5_hypotheses_inhabited` on
`(shiftedPathTwoMatrix, counterexampleGraphY, 5)`. All proofs use standard Lean axioms only.
-/

public section

open scoped Matrix ComplexOrder Kronecker

namespace Papers.arxiv_2609_14537

/-! ### 0. Private Spectral and Matrix Helpers -/

private lemma mem_spectrumFinset_of_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) {μ : ℝ} {v : V → ℂ} (hv : v ≠ 0)
    (heig : A *ᵥ v = (μ : ℂ) • v) : μ ∈ spectrumFinset hA := by
  by_contra hnot; have hfix := (spectralProj_mulVec_eq_self_iff hA μ v).mpr heig
  rw [spectralProj_eq_zero_of_notMem hA hnot, Matrix.zero_mulVec] at hfix; exact hv hfix.symm

private lemma det_sub_eq_zero_of_eigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (i : V) :
    ((hA.eigenvalues i : ℂ) • (1 : Matrix V V ℂ) - A).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]; refine ⟨⇑(hA.eigenvectorBasis i), fun h0 ↦ ?_, ?_⟩
  · have hnorm := hA.eigenvectorBasis.orthonormal.1 i
    rw [show hA.eigenvectorBasis i = 0 by ext j; exact congr_fun h0 j, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA.mulVec_eigenvectorBasis i]
    ext j; simp [Complex.real_smul]

private lemma lambdaMax_pos_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (hne : A ≠ 0) : 0 < lambdaMax hA := by
  refine lt_of_le_of_ne (lambdaMax_nonneg hA) fun h0 ↦ hne ?_
  rw [← sum_smul_spectralProj_eq hA]; refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  obtain ⟨i, rfl⟩ := (mem_spectrumFinset_iff hA).mp hμ
  simp [abs_eq_zero.mp (le_antisymm (h0 ▸ abs_eigenvalue_le_lambdaMax hA i) (abs_nonneg _))]

private lemma spectralProj_comm_of_involutive {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (P : Matrix V V ℂ) (hA : A.IsHermitian) (hP : P.IsHermitian)
    (hP2 : P * P = 1) (hcomm : P * A = A * P) (μ : ℝ) :
    P * spectralProj hA μ = spectralProj hA μ * P := by
  have hQ : P * spectralProj hA μ * P = spectralProj hA μ :=
    spectralProj_eq_of_eigenspace hA μ
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hP.eq, (spectralProj_isHermitian hA μ).eq, Matrix.mul_assoc])
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc P A,
        mul_spectralProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]) fun v hv ↦ by
      have hPv : A *ᵥ (P *ᵥ v) = (μ : ℂ) • (P *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        (spectralProj_mulVec_eq_self_iff hA μ _).mpr hPv, Matrix.mulVec_mulVec, hP2,
        Matrix.one_mulVec]
  rw [← Matrix.mul_one (P * spectralProj hA μ), ← hP2, ← Matrix.mul_assoc, hQ]

private lemma stronglyCospectral_of_involutive {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (P : Matrix V V ℂ) (hA : A.IsHermitian) (hP : P.IsHermitian)
    (hP2 : P * P = 1) (hcomm : P * A = A * P) {a b : V}
    (hPab : P *ᵥ Pi.single a 1 = Pi.single b 1) (Q : ℝ → Prop)
    (hQ : ∀ μ : ℝ, ∀ u : V → ℂ, A *ᵥ u = (μ : ℂ) • u →
      (Q μ → P *ᵥ u = u) ∧ (¬ Q μ → P *ᵥ u = -u)) : AreStronglyCospectral hA a b := by
  classical
  rw [areStronglyCospectral_def]; refine ⟨fun μ ↦ if Q μ then 0 else Real.pi, ?_⟩
  rw [hasQuarrel_def]; intro μ; set u := spectralProj hA μ *ᵥ Pi.single a (1 : ℂ)
  have hu_eig : A *ᵥ u = (μ : ℂ) • u := by
    rw [Matrix.mulVec_mulVec, mul_spectralProj, Matrix.smul_mulVec]
  rw [← show P *ᵥ u = spectralProj hA μ *ᵥ Pi.single b (1 : ℂ) by
    rw [Matrix.mulVec_mulVec, spectralProj_comm_of_involutive P hA hP hP2 hcomm μ,
      ← Matrix.mulVec_mulVec, hPab]]
  split_ifs with hμ
  · rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, (hQ μ u hu_eig).1 hμ]
  · rw [show Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 by
      rw [mul_comm]; exact Complex.exp_pi_mul_I, (hQ μ u hu_eig).2 hμ, neg_one_smul, neg_neg]

private def swapMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private lemma swapMat_props : swapMat.IsHermitian ∧ swapMat * swapMat = 1 :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.conjTranspose_apply],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma twoByTwo_symm_isHermitian (a b : ℝ) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (a : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

private lemma twoByTwo_symm_spectrumFinset (a b : ℝ) :
    spectrumFinset (twoByTwo_symm_isHermitian a b) = {a - b, a + b} := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), (b : ℂ); (b : ℂ), (a : ℂ)]
  have hM : M.IsHermitian := twoByTwo_symm_isHermitian a b
  ext μ; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · intro hμ; obtain ⟨i, rfl⟩ := (mem_spectrumFinset_iff hM).mp hμ
    have hdet := det_sub_eq_zero_of_eigenvalue hM i
    rw [show ((hM.eigenvalues i : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det =
        ((hM.eigenvalues i : ℂ) - ((a - b : ℝ) : ℂ)) *
        ((hM.eigenvalues i : ℂ) - ((a + b : ℝ) : ℂ)) by
      simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Complex.ofReal_sub, Complex.ofReal_add]; norm_num; ring,
      mul_eq_zero, sub_eq_zero, sub_eq_zero] at hdet
    exact hdet.imp (fun h ↦ by exact_mod_cast h) (fun h ↦ by exact_mod_cast h)
  · rintro (rfl | rfl)
    · exact mem_spectrumFinset_of_mulVec_eq_smul hM (v := ![1, -1])
        (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        (by ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
    · exact mem_spectrumFinset_of_mulVec_eq_smul hM (v := ![1, 1])
        (fun h0 ↦ by have := congr_fun h0 0; norm_num at this)
        (by ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)

private lemma twoByTwo_symm_posDef_lambdaMax {a b : ℝ} (h1 : 0 < a - b) (hb : 0 ≤ b) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (a : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosDef ∧
      lambdaMax (twoByTwo_symm_isHermitian a b) = a + b := by
  set hM := twoByTwo_symm_isHermitian a b
  have heig (i : Fin 2) : hM.eigenvalues i = a - b ∨ hM.eigenvalues i = a + b := by
    simpa [twoByTwo_symm_spectrumFinset] using (mem_spectrumFinset_iff hM).mpr ⟨i, rfl⟩
  refine ⟨hM.posDef_iff_eigenvalues_pos.mpr fun i ↦ by rcases heig i with h | h <;> linarith,
    le_antisymm ?_ ?_⟩
  · rw [lambdaMax_def, Finset.sup'_le_iff]; intro i _
    rcases heig i with h | h
    · rw [h, abs_of_nonneg (by linarith)]; linarith
    · rw [h, abs_of_nonneg (by linarith)]
  · obtain ⟨i, hi⟩ := (mem_spectrumFinset_iff hM).mp
      (by rw [twoByTwo_symm_spectrumFinset]; simp : a + b ∈ spectrumFinset hM)
    exact (by rw [hi, abs_of_nonneg (by linarith)] : a + b = |hM.eigenvalues i|).le.trans
      (by rw [lambdaMax_def]; exact Finset.le_sup' (fun j ↦ |hM.eigenvalues j|) (Finset.mem_univ i))

private lemma twoByTwo_symm_stronglyCospectral (a b : ℝ) (hb : b ≠ 0) :
    AreStronglyCospectral (twoByTwo_symm_isHermitian a b) 0 1 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), (b : ℂ); (b : ℂ), (a : ℂ)]
  refine stronglyCospectral_of_involutive swapMat (twoByTwo_symm_isHermitian a b)
    swapMat_props.1 swapMat_props.2
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i; fin_cases i <;> simp [swapMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (fun μ ↦ μ = a + b) fun μ u hu_eig ↦ ?_
  have h0 : (a : ℂ) * u 0 + (b : ℂ) * u 1 = (μ : ℂ) * u 0 := by
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hu_eig 0
  have h1 : (b : ℂ) * u 0 + (a : ℂ) * u 1 = (μ : ℂ) * u 1 := by
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hu_eig 1
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · subst hμ; have heq : u 0 = u 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      push_cast at h0 h1 ⊢; linear_combination h1 - h0 : ((2 * b : ℝ) : ℂ) * (u 0 - u 1) = 0)
      ).resolve_left (by exact_mod_cast mul_ne_zero two_ne_zero hb))
    ext i; fin_cases i <;> simp [swapMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, heq]
  · have h01 : u 0 = -u 1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by
      push_cast; linear_combination h0 + h1 : (((a + b : ℝ) : ℂ) - (μ : ℂ)) * (u 0 + u 1) = 0)
      ).resolve_left fun h ↦ hμ (by exact_mod_cast (sub_eq_zero.mp h).symm))
    ext i; fin_cases i <;> simp [swapMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]

/-! ### 1. Connected Controllable Graph `counterexampleGraphY` & `shiftedPathTwoMatrix` -/

/-- The 6-vertex connected controllable graph with edges
`{0, 2}, {0, 3}, {0, 5}, {1, 2}, {1, 4}, {2, 3}`, root `5`, and pendant leaf `4` on `1`. -/
@[expose] def counterexampleGraphY : SimpleGraph (Fin 6) where
  Adj i j :=
    (i = 0 ∧ (j = 2 ∨ j = 3 ∨ j = 5)) ∨ (i = 1 ∧ (j = 2 ∨ j = 4)) ∨
    (i = 2 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 2)) ∨
    (i = 4 ∧ j = 1) ∨ (i = 5 ∧ j = 0)
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Decidability of adjacency for `counterexampleGraphY`. -/
instance instDecidableRelCounterexampleGraphYAdj : DecidableRel counterexampleGraphY.Adj :=
  fun _ _ ↦ by unfold counterexampleGraphY; infer_instance

theorem counterexampleGraphY_adj (i j : Fin 6) :
    counterexampleGraphY.Adj i j ↔
      (i = 0 ∧ (j = 2 ∨ j = 3 ∨ j = 5)) ∨ (i = 1 ∧ (j = 2 ∨ j = 4)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 2)) ∨
      (i = 4 ∧ j = 1) ∨ (i = 5 ∧ j = 0) := Iff.rfl

/-- Positive-definite shifted adjacency matrix `(α I + A(P_2)) / (3 α)` with `α = 2`. -/
noncomputable def shiftedPathTwoMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 3, 1 / 6; 1 / 6, 1 / 3]

theorem shiftedPathTwoMatrix_def :
    shiftedPathTwoMatrix = !![(1 / 3 : ℂ), (1 / 6 : ℂ); (1 / 6 : ℂ), (1 / 3 : ℂ)] := by rfl

theorem counterexampleGraphY_connected : counterexampleGraphY.Connected := by
  have hr {x y : Fin 6} (h : counterexampleGraphY.Adj x y) := SimpleGraph.Adj.reachable h
  have h02 := hr (by simp [counterexampleGraphY_adj] : counterexampleGraphY.Adj 0 2)
  have h01 := h02.trans (hr (by simp [counterexampleGraphY_adj] : counterexampleGraphY.Adj 2 1))
  have h0 (w : Fin 6) : counterexampleGraphY.Reachable 0 w := by
    fin_cases w; exacts [SimpleGraph.Reachable.refl 0, h01, h02,
      hr (by simp [counterexampleGraphY_adj]), h01.trans (hr (by simp [counterexampleGraphY_adj])),
      hr (by simp [counterexampleGraphY_adj])]
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

theorem counterexampleGraphY_inv_root : ((counterexampleGraphY.adjMatrix ℂ)⁻¹ 5 5).re = 2 := by
  set B : Matrix (Fin 6) (Fin 6) ℂ :=
    !![0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0; 0, 0, 0, 1, 0, -1;
       0, 0, 1, 0, -1, -1; 0, 1, 0, -1, 0, 1; 1, 0, -1, -1, 1, 2]
  rw [Matrix.inv_eq_right_inv (show counterexampleGraphY.adjMatrix ℂ * B = 1 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_six,
      SimpleGraph.adjMatrix_apply, counterexampleGraphY_adj]; norm_num)]; simp [B]

theorem counterexampleGraphY_controllable :
    IsControllable (counterexampleGraphY.adjMatrix ℂ) 5 := by
  rw [isControllable_fin_iff_det_ne_zero]
  set A := counterexampleGraphY.adjMatrix ℂ; set e5 : Fin 6 → ℂ := Pi.single 5 1
  have hAmv (v : Fin 6 → ℂ) :
      A *ᵥ v = ![v 2 + v 3 + v 5, v 2 + v 4, v 0 + v 1 + v 3, v 0 + v 2, v 1, v 0] := by
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      SimpleGraph.adjMatrix_apply, counterexampleGraphY_adj]
  have h1 : A *ᵥ e5 = ![1, 0, 0, 0, 0, 0] := by rw [hAmv]; ext i; fin_cases i <;> simp [e5]
  have h2 : A ^ 2 *ᵥ e5 = ![0, 0, 1, 1, 0, 1] := by
    rw [pow_two, ← Matrix.mulVec_mulVec, h1, hAmv]; ext i; fin_cases i <;> norm_num
  have h3 : A ^ 3 *ᵥ e5 = ![3, 1, 1, 1, 0, 0] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, h2, hAmv]; ext i; fin_cases i <;> norm_num
  have h4 : A ^ 4 *ᵥ e5 = ![2, 1, 5, 4, 1, 3] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, h3, hAmv]; ext i; fin_cases i <;> norm_num
  have h5 : A ^ 5 *ᵥ e5 = ![12, 6, 7, 7, 1, 2] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, h4, hAmv]; ext i; fin_cases i <;> norm_num
  have hW : walkMatrixFin A e5 =
      !![0, 1, 0, 3, 2, 12; 0, 0, 0, 1, 1, 6; 0, 0, 1, 1, 5, 7;
         0, 0, 1, 1, 4, 7; 0, 0, 0, 0, 1, 1; 1, 0, 1, 0, 3, 2] := by
    ext i k; rw [walkMatrixFin_def]; simp only [Matrix.of_apply]
    fin_cases k <;> simp only [pow_zero, pow_one, Matrix.one_mulVec, h1, h2, h3, h4, h5] <;>
      (fin_cases i <;> simp [e5])
  have hmul : walkMatrixFin A e5 *
      !![0, 1, 1, -2, -1, 1; 1, -3, -5, 5, 6, 0; 0, -1, -2, 3, -1, 0;
         0, 1, 5, -5, -6, 0; 0, 0, 1, -1, 0, 0; 0, 0, -1, 1, 1, 0] = 1 := by
    rw [hW]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_six]; all_goals norm_num
  exact left_ne_zero_of_mul_eq_one (by simpa [Matrix.det_mul] using congr_arg Matrix.det hmul)

private lemma det_fin5_counterexample (t : ℂ) :
    (!![t, 0, -1, -1, 0; 0, t, -1, 0, -1; -1, -1, t, -1, 0;
        -1, 0, -1, t, 0; 0, -1, 0, 0, t] : Matrix (Fin 5) (Fin 5) ℂ).det =
      (t - 1) * (t + 1) * (t ^ 3 - 4 * t - 2) := by
  rw [Matrix.det_succ_row _ 4]
  simp only [Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Fin.isValue, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

private lemma det_sub_deleteVertex_counterexampleGraphY (t : ℂ) :
    (t • (1 : Matrix {w : Fin 6 // w ≠ 5} {w : Fin 6 // w ≠ 5} ℂ) -
      deleteVertex (counterexampleGraphY.adjMatrix ℂ) 5).det =
      (t - 1) * (t + 1) * (t ^ 3 - 4 * t - 2) := by
  let e : {w : Fin 6 // w ≠ 5} ≃ Fin 5 :=
    ⟨fun x ↦ ⟨x.1.1, by omega⟩, fun i ↦ ⟨⟨i.1, by omega⟩, fun h ↦ by
      have := congr_arg Fin.val h; dsimp at this; omega⟩, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  rw [← Matrix.det_reindex_self e]; convert det_fin5_counterexample t using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [e, deleteVertex_def, SimpleGraph.adjMatrix_apply,
    counterexampleGraphY_adj]

theorem counterexampleGraphY_deleteVertex_det :
    (deleteVertex (counterexampleGraphY.adjMatrix ℂ) 5).det = -2 := by
  have hneg : (-(deleteVertex (counterexampleGraphY.adjMatrix ℂ) 5)).det = 2 := by
    simpa using det_sub_deleteVertex_counterexampleGraphY 0
  rw [Matrix.det_neg, Fintype.card_of_subtype (s := Finset.univ.erase (5 : Fin 6)) (by simp),
    show (Finset.univ.erase (5 : Fin 6)).card = 5 by decide] at hneg
  norm_num at hneg; linear_combination -hneg

private lemma det_sub_rankOnePerturb_counterexampleGraphY (lam t : ℂ) :
    (t • (1 : Matrix (Fin 6) (Fin 6) ℂ) -
      rankOnePerturb (counterexampleGraphY.adjMatrix ℂ) 5 lam).det =
      (t ^ 6 - 6 * t ^ 4 - 2 * t ^ 3 + 7 * t ^ 2 + 2 * t - 1) -
        lam * ((t - 1) * (t + 1) * (t ^ 3 - 4 * t - 2)) := by
  set M : Matrix (Fin 6) (Fin 6) ℂ :=
    t • 1 - rankOnePerturb (counterexampleGraphY.adjMatrix ℂ) 5 lam
  have hM : M = !![t, 0, -1, -1, 0, -1; 0, t, -1, 0, -1, 0; -1, -1, t, -1, 0, 0;
                   -1, 0, -1, t, 0, 0; 0, -1, 0, 0, t, 0; -1, 0, 0, 0, 0, t - lam] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, rankOnePerturb_def,
      SimpleGraph.adjMatrix_apply, counterexampleGraphY_adj, Matrix.single]
  have h50 : (M.submatrix (Fin.succAbove 5) (Fin.succAbove 0)).det = -(t ^ 4 - 3 * t ^ 2 + 1) := by
    rw [show M.submatrix (Fin.succAbove 5) (Fin.succAbove 0) =
        !![0, -1, -1, 0, -1; t, -1, 0, -1, 0; -1, t, -1, 0, 0;
           0, -1, t, 0, 0; -1, 0, 0, t, 0] by
      rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.succAbove],
      Matrix.det_succ_column _ 4, Fin.sum_univ_five]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Fin.isValue,
      Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.submatrix_apply,
      Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  rw [Matrix.det_succ_row M 5, Fin.sum_univ_six, h50,
    show (M.submatrix (Fin.succAbove 5) (Fin.succAbove 5)).det =
        (t - 1) * (t + 1) * (t ^ 3 - 4 * t - 2) by
      rw [← det_fin5_counterexample t, hM]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.succAbove], hM]; simp; ring

theorem counterexampleGraphY_det : (counterexampleGraphY.adjMatrix ℂ).det = -1 := by
  have hneg : (-(counterexampleGraphY.adjMatrix ℂ)).det = -1 := by
    simpa [rankOnePerturb_def] using det_sub_rankOnePerturb_counterexampleGraphY 0 0
  rw [Matrix.det_neg, Fintype.card_fin] at hneg; norm_num at hneg; exact hneg

theorem counterexampleGraphY_deleteVertex_lambdaMin_gt_half :
    (1 / 2 : ℝ) < @lambdaMin {w : Fin 6 // w ≠ 5} _ _ ⟨⟨0, by decide⟩⟩ _
      (deleteVertex_isHermitian (isHermitian_simpleGraph_adjMatrix counterexampleGraphY) 5) := by
  let _ : Nonempty {w : Fin 6 // w ≠ 5} := ⟨⟨0, by decide⟩⟩
  set hYr := deleteVertex_isHermitian (isHermitian_simpleGraph_adjMatrix counterexampleGraphY) 5
  rw [lambdaMin_def, Finset.lt_inf'_iff]; intro i _; set μ : ℝ := hYr.eigenvalues i
  have hdet := det_sub_eq_zero_of_eigenvalue hYr i
  rw [det_sub_deleteVertex_counterexampleGraphY (μ : ℂ)] at hdet
  have hpoly : (μ - 1) * (μ + 1) * (μ ^ 3 - 4 * μ - 2) = 0 := by exact_mod_cast hdet
  by_contra hle; push Not at hle; have hbounds := abs_le.mp hle
  have hsq : μ ^ 2 ≤ 1 / 4 := by nlinarith
  exact mul_ne_zero (mul_ne_zero (by linarith : μ - 1 ≠ 0) (by linarith : μ + 1 ≠ 0))
    (ne_of_lt (by nlinarith : μ ^ 3 - 4 * μ - 2 < 0)) hpoly

theorem shiftedPathTwoMatrix_isHermitian : shiftedPathTwoMatrix.IsHermitian := by
  rw [shiftedPathTwoMatrix_def]; simpa using twoByTwo_symm_isHermitian (1 / 3) (1 / 6)

theorem shiftedPathTwoMatrix_eigenvalues :
    spectrumFinset shiftedPathTwoMatrix_isHermitian = {1 / 6, 1 / 2} := by
  convert twoByTwo_symm_spectrumFinset (1 / 3) (1 / 6) using 1
  · ext μ; simp [mem_spectrumFinset_iff, shiftedPathTwoMatrix_def]
  · ext μ; simp only [one_div, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl) <;> norm_num)

theorem shiftedPathTwoMatrix_posDef : shiftedPathTwoMatrix.PosDef := by
  have h := twoByTwo_symm_posDef_lambdaMax (a := 1 / 3) (b := 1 / 6) (by norm_num) (by norm_num)
  simpa [shiftedPathTwoMatrix_def] using h.1

theorem shiftedPathTwoMatrix_lambdaMax : lambdaMax shiftedPathTwoMatrix_isHermitian = 1 / 2 := by
  have h := twoByTwo_symm_posDef_lambdaMax (a := 1 / 3) (b := 1 / 6) (by norm_num) (by norm_num)
  rw [show lambdaMax shiftedPathTwoMatrix_isHermitian =
    lambdaMax (twoByTwo_symm_isHermitian (1 / 3) (1 / 6)) by
      simp [lambdaMax_def, shiftedPathTwoMatrix_def], h.2]; norm_num

theorem shiftedPathTwoMatrix_stronglyCospectral :
    AreStronglyCospectral shiftedPathTwoMatrix_isHermitian 0 1 := by
  simpa [shiftedPathTwoMatrix_def] using
    twoByTwo_symm_stronglyCospectral (1 / 3) (1 / 6) (by norm_num)

/-- Joint non-vacuity witness showing all standing and local hypotheses on the base matrix and
rooted controllable graph hold on `(shiftedPathTwoMatrix, counterexampleGraphY, 5)`. -/
theorem section5_hypotheses_inhabited :
    shiftedPathTwoMatrix.PosDef ∧ lambdaMax shiftedPathTwoMatrix_isHermitian ≤ 1 ∧
    AreStronglyCospectral shiftedPathTwoMatrix_isHermitian 0 1 ∧
    counterexampleGraphY.Connected ∧ IsControllable (counterexampleGraphY.adjMatrix ℂ) 5 ∧
    (counterexampleGraphY.adjMatrix ℂ).det ≠ 0 ∧
    (deleteVertex (counterexampleGraphY.adjMatrix ℂ) 5).det ≠ 0 ∧
    0 < ((counterexampleGraphY.adjMatrix ℂ)⁻¹ 5 5).re ∧
    (1 / 2 : ℝ) < @lambdaMin {w : Fin 6 // w ≠ 5} _ _ ⟨⟨0, by decide⟩⟩ _
      (deleteVertex_isHermitian (isHermitian_simpleGraph_adjMatrix counterexampleGraphY) 5) :=
  ⟨shiftedPathTwoMatrix_posDef, by rw [shiftedPathTwoMatrix_lambdaMax]; norm_num,
   shiftedPathTwoMatrix_stronglyCospectral, counterexampleGraphY_connected,
   counterexampleGraphY_controllable, by rw [counterexampleGraphY_det]; norm_num,
   by rw [counterexampleGraphY_deleteVertex_det]; norm_num,
   by rw [counterexampleGraphY_inv_root]; norm_num,
   counterexampleGraphY_deleteVertex_lambdaMin_gt_half⟩

/-! ### 2. Mode Decomposition and Disproof of Literal Lemma 6 (`lemma:controllable-condition`) -/

private lemma rootedProduct_counterexample_mode_eq (u : Fin 6 × Fin 2 → ℂ) (y : Fin 6) :
    ((rootedProductMatrix shiftedPathTwoMatrix (counterexampleGraphY.adjMatrix ℂ) 5 *ᵥ u) (y, 0) +
      (rootedProductMatrix shiftedPathTwoMatrix (counterexampleGraphY.adjMatrix ℂ) 5 *ᵥ u) (y, 1)
      = (rankOnePerturb (counterexampleGraphY.adjMatrix ℂ) 5 (1 / 2 : ℂ) *ᵥ
        (fun w ↦ u (w, 0) + u (w, 1))) y) ∧
    ((rootedProductMatrix shiftedPathTwoMatrix (counterexampleGraphY.adjMatrix ℂ) 5 *ᵥ u) (y, 0) -
      (rootedProductMatrix shiftedPathTwoMatrix (counterexampleGraphY.adjMatrix ℂ) 5 *ᵥ u) (y, 1)
      = (rankOnePerturb (counterexampleGraphY.adjMatrix ℂ) 5 (1 / 6 : ℂ) *ᵥ
        (fun w ↦ u (w, 0) - u (w, 1))) y) := by
  have hstep (s : ℂ) (hs : s = 1 ∨ s = -1) :
      (rootedProductMatrix shiftedPathTwoMatrix (counterexampleGraphY.adjMatrix ℂ) 5 *ᵥ u) (y, 0) +
        s * (rootedProductMatrix shiftedPathTwoMatrix
          (counterexampleGraphY.adjMatrix ℂ) 5 *ᵥ u) (y, 1) =
        (rankOnePerturb (counterexampleGraphY.adjMatrix ℂ) 5 ((1 / 3 : ℂ) + s * (1 / 6)) *ᵥ
          (fun w ↦ u (w, 0) + s * u (w, 1))) y := by
    simp only [rootedProductMatrix_def, rankOnePerturb_def, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
      shiftedPathTwoMatrix_def, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h5 : (5 : Fin 6) = y ∧ (5 : Fin 6) = w
    · rcases h5 with ⟨rfl, rfl⟩; rcases hs with rfl | rfl <;> simp <;> ring
    · simp only [h5, ↓reduceIte, zero_mul, add_zero, Fin.isValue, zero_ne_one, one_ne_zero,
        mul_zero]; ring
  exact ⟨by have h := hstep 1 (Or.inl rfl); simp only [one_mul] at h
            exact h.trans (by congr 2; norm_num),
         by have h := hstep (-1) (Or.inr rfl); simp only [neg_one_mul, ← sub_eq_add_neg] at h
            exact h.trans (by congr 2; norm_num)⟩

theorem refutation_lemma_controllable_condition :
    lambdaMin (rootedProductMatrix_isHermitian shiftedPathTwoMatrix_isHermitian
      (isHermitian_simpleGraph_adjMatrix counterexampleGraphY) 5) <
      @lambdaMin {w : Fin 6 // w ≠ 5} _ _ ⟨⟨0, by decide⟩⟩ _
        (deleteVertex_isHermitian (isHermitian_simpleGraph_adjMatrix counterexampleGraphY) 5) := by
  set A_Y := counterexampleGraphY.adjMatrix ℂ
  set hXY := rootedProductMatrix_isHermitian shiftedPathTwoMatrix_isHermitian
    (isHermitian_simpleGraph_adjMatrix counterexampleGraphY) 5
  let p : ℝ → ℝ := fun t ↦ (t ^ 6 - 6 * t ^ 4 - 2 * t ^ 3 + 7 * t ^ 2 + 2 * t - 1) -
    (1 / 6 : ℝ) * ((t - 1) * (t + 1) * (t ^ 3 - 4 * t - 2))
  obtain ⟨μ, hμ_Ioo, hμ_root⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by unfold p; fun_prop : ContinuousOn p (Set.Icc 0 (1 / 2)))
    (by constructor <;> norm_num [p] : (0 : ℝ) ∈ Set.Ioo (p 0) (p (1 / 2)))
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (by
    rw [det_sub_rankOnePerturb_counterexampleGraphY (1 / 6 : ℂ) (μ : ℂ)]
    simpa [p] using congr_arg Complex.ofReal hμ_root :
    ((μ : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) - rankOnePerturb A_Y 5 (1 / 6 : ℂ)).det = 0)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_ker
  let u : Fin 6 × Fin 2 → ℂ := fun q ↦ if q.2 = 0 then w q.1 else -w q.1
  have hu_eig : rootedProductMatrix shiftedPathTwoMatrix A_Y 5 *ᵥ u = (μ : ℂ) • u := by
    ext ⟨y, x⟩; have ⟨hm1, hm2⟩ := rootedProduct_counterexample_mode_eq u y
    rw [show (fun w' ↦ u (w', 0) + u (w', 1)) = 0 by ext w'; simp [u],
      Matrix.mulVec_zero, Pi.zero_apply] at hm1
    rw [show (fun w' ↦ u (w', 0) - u (w', 1)) = (2 : ℂ) • w by ext w'; simp [u]; ring,
      Matrix.mulVec_smul, hw_ker.symm] at hm2; simp only [Pi.smul_apply, smul_eq_mul] at hm2
    fin_cases x
    · simpa [u] using sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hm1 + hm2 :
        (2 : ℂ) * ((rootedProductMatrix shiftedPathTwoMatrix A_Y 5 *ᵥ u) (y, 0) -
          (μ : ℂ) * w y) = 0)).resolve_left two_ne_zero)
    · simp [u]; linear_combination (mul_eq_zero.mp (by linear_combination hm1 - hm2 :
        (2 : ℂ) * ((rootedProductMatrix shiftedPathTwoMatrix A_Y 5 *ᵥ u) (y, 1) +
          (μ : ℂ) * w y) = 0)).resolve_left two_ne_zero
  obtain ⟨i, hi⟩ := (mem_spectrumFinset_iff hXY).mp (mem_spectrumFinset_of_mulVec_eq_smul hXY
    (fun h0 ↦ hw_ne (by ext y; simpa [u] using congr_fun h0 (y, 0))) hu_eig)
  exact lt_trans (lt_of_le_of_lt (hi ▸ lambdaMin_le_abs_eigenvalue hXY i)
    (by rw [abs_of_pos hμ_Ioo.1]; exact hμ_Ioo.2))
    counterexampleGraphY_deleteVertex_lambdaMin_gt_half

/-- Universal negation of the literal spectral-gap inequality for rooted products with a
controllable graph. -/
theorem not_lemma_controllable_condition :
    ¬ (∀ (n m : ℕ) [NeZero n] [NeZero m] (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
        (Y : SimpleGraph (Fin m)) [DecidableRel Y.Adj] (r : Fin m)
        [Nonempty {w : Fin m // w ≠ r}],
        A.PosDef → lambdaMax hA ≤ 1 → Y.Connected → IsControllable (Y.adjMatrix ℂ) r →
        (Y.adjMatrix ℂ).det ≠ 0 → (deleteVertex (Y.adjMatrix ℂ) r).det ≠ 0 →
        0 < ((Y.adjMatrix ℂ)⁻¹ r r).re →
        lambdaMin (deleteVertex_isHermitian (isHermitian_simpleGraph_adjMatrix Y) r) ≤
          lambdaMin (rootedProductMatrix_isHermitian hA
            (isHermitian_simpleGraph_adjMatrix Y) r)) := fun hall ↦ by
  let _ : Nonempty {w : Fin 6 // w ≠ 5} := ⟨⟨0, by decide⟩⟩
  exact not_lt_of_ge (hall 2 6 shiftedPathTwoMatrix shiftedPathTwoMatrix_isHermitian
    counterexampleGraphY 5 shiftedPathTwoMatrix_posDef
    (by rw [shiftedPathTwoMatrix_lambdaMax]; norm_num) counterexampleGraphY_connected
    counterexampleGraphY_controllable (by rw [counterexampleGraphY_det]; norm_num)
    (by rw [counterexampleGraphY_deleteVertex_det]; norm_num)
    (by rw [counterexampleGraphY_inv_root]; norm_num)) refutation_lemma_controllable_condition

/-! ### 3. Disproofs of Claim 2 (`claim:matrix-inverse`) -/

theorem refutation_claim_matrix_inverse_pathGraph_four :
    (SimpleGraph.pathGraph 4).Connected ∧ ((SimpleGraph.pathGraph 4).adjMatrix ℂ).det = 1 ∧
    AreStronglyCospectral (isHermitian_simpleGraph_adjMatrix (SimpleGraph.pathGraph 4)) 1 2 ∧
    ‖((SimpleGraph.pathGraph 4).adjMatrix ℂ)⁻¹ 2 1‖ = 0 ∧
    ‖((SimpleGraph.pathGraph 4).adjMatrix ℂ)⁻¹ 2 1‖ <
      1 / lambdaMax (isHermitian_simpleGraph_adjMatrix (SimpleGraph.pathGraph 4)) := by
  set G := SimpleGraph.pathGraph 4; set A := G.adjMatrix ℂ
  set hA := isHermitian_simpleGraph_adjMatrix G
  have hentry : ‖A⁻¹ 2 1‖ = 0 := by
    rw [Matrix.inv_eq_right_inv (show A * !![0, 1, 0, -1; 1, 0, 0, 0; 0, 0, 0, 1; -1, 0, 1, 0] = 1
      by ext i j; fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_four,
        SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj])]; simp
  have hdet : A.det = 1 := by
    rw [show A = !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, G, SimpleGraph.adjMatrix_apply,
        SimpleGraph.pathGraph_adj], Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_succ_row_zero, Fin.sum_univ_three,
      Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.isValue]; norm_num
  have hsc : AreStronglyCospectral hA 1 2 := by
    set P : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
    refine stronglyCospectral_of_involutive P hA
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.conjTranspose_apply])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_four])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [P, G, Matrix.mul_apply,
        Fin.sum_univ_four, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj])
      (by ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
      (fun μ ↦ μ ^ 2 - μ - 1 = 0) fun μ u hu_eig ↦ ?_
    have he (k : Fin 4) := congr_fun hu_eig k
    simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_four, SimpleGraph.adjMatrix_apply,
      SimpleGraph.pathGraph_adj, Pi.smul_apply, smul_eq_mul] at he
    have he0 : u 1 = (μ : ℂ) * u 0 := by simpa using he 0
    have he1 : u 0 + u 2 = (μ : ℂ) * u 1 := by simpa using he 1
    have he2 : u 1 + u 3 = (μ : ℂ) * u 2 := by simpa using he 2
    have he3 : u 2 = (μ : ℂ) * u 3 := by simpa using he 3
    refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
    · have hu03 : u 0 = u 3 := sub_eq_zero.mp ((mul_eq_zero.mp (by
        linear_combination -((μ : ℂ) + 1) * (he0 - he3) - (he1 - he2) :
        ((μ : ℂ) ^ 2 + (μ : ℂ) - 1) * (u 0 - u 3) = 0)).resolve_left fun h0 ↦ by
        have : μ ^ 2 + μ - 1 = 0 := by exact_mod_cast h0
        nlinarith)
      have hu12 : u 1 = u 2 := by linear_combination he0 - he3 + (μ : ℂ) * hu03
      ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hu03, hu12]
    · have hu03 : u 0 + u 3 = 0 := (mul_eq_zero.mp (by
        linear_combination -((μ : ℂ) - 1) * (he0 + he3) - (he1 + he2) :
        ((μ : ℂ) ^ 2 - (μ : ℂ) - 1) * (u 0 + u 3) = 0)).resolve_left
        fun h0 ↦ hμ (by exact_mod_cast h0)
      have h03 := eq_neg_of_add_eq_zero_left hu03
      have h12 : u 1 = -u 2 :=
        eq_neg_of_add_eq_zero_left (by linear_combination he0 + he3 + (μ : ℂ) * hu03)
      ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h03, h12]
  exact ⟨SimpleGraph.connected_pathGraph.mpr (by decide), hdet, hsc, hentry, by
    rw [hentry]; exact div_pos one_pos (lambdaMax_pos_of_ne_zero hA fun h0 ↦ by
      have := congr_fun (congr_fun h0 0) 1
      simp [G, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj] at this)⟩

theorem refutation_claim_matrix_inverse_posDef :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![10, 1; 1, 10]
    ∃ hM : M.IsHermitian, M.PosDef ∧ AreStronglyCospectral hM 0 1 ∧ lambdaMax hM = 11 ∧
      ‖M⁻¹ 1 0‖ = 1 / 99 ∧ ‖M⁻¹ 1 0‖ < 1 / lambdaMax hM := by
  intro M; have hM : M.IsHermitian := by simpa [M] using twoByTwo_symm_isHermitian 10 1
  have h22 := twoByTwo_symm_posDef_lambdaMax (a := 10) (b := 1) (by norm_num) (by norm_num)
  have hlmax : lambdaMax hM = 11 := by
    rw [show lambdaMax hM = lambdaMax (twoByTwo_symm_isHermitian 10 1) by simp [lambdaMax_def, M],
      h22.2]; norm_num
  have hnorm : ‖M⁻¹ 1 0‖ = 1 / 99 := by
    rw [Matrix.inv_eq_right_inv (show M * !![10 / 99, -(1 / 99); -(1 / 99), 10 / 99] = 1 by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Fin.isValue, norm_neg]; norm_num
  exact ⟨hM, by simpa [M] using h22.1,
    by simpa [M] using twoByTwo_symm_stronglyCospectral 10 1 one_ne_zero, hlmax, hnorm,
    by rw [hnorm, hlmax]; norm_num⟩

private lemma rootedProduct_mulVec_pendantLeaf {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (a : V) :
    rootedProductMatrix A (counterexampleGraphY.adjMatrix ℂ) 5 *ᵥ Pi.single (4, a) 1 =
      Pi.single (1, a) 1 := by
  ext ⟨y, x⟩; rw [Matrix.mulVec_single_one, Matrix.col_apply, rootedProductMatrix_def]
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single,
    Matrix.of_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hx : x = a
  · subst hx; fin_cases y <;> simp [SimpleGraph.adjMatrix_apply, counterexampleGraphY_adj]
  · simp [hx, show (5 : Fin 6) ≠ 4 by decide]

private lemma rootedProduct_inv_pendant_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (a b : V)
    (hunit : IsUnit (rootedProductMatrix A (counterexampleGraphY.adjMatrix ℂ) 5).det) :
    (rootedProductMatrix A (counterexampleGraphY.adjMatrix ℂ) 5)⁻¹ (1, b) (1, a) = 0 := by
  set M := rootedProductMatrix A (counterexampleGraphY.adjMatrix ℂ) 5
  have hmul : M⁻¹ *ᵥ Pi.single ((1 : Fin 6), a) 1 = Pi.single ((4 : Fin 6), a) 1 := by
    rw [← rootedProduct_mulVec_pendantLeaf A a, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hcoord := congr_fun hmul ((1 : Fin 6), b)
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcoord; rw [hcoord]; simp

private lemma rootedProduct_counterexample_isUnit :
    IsUnit
      (rootedProductMatrix shiftedPathTwoMatrix (counterexampleGraphY.adjMatrix ℂ) 5).det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdet_ne (lam : ℂ) (hne : -1 - lam * 2 ≠ 0) (v : Fin 6 → ℂ)
      (hv : rankOnePerturb (counterexampleGraphY.adjMatrix ℂ) 5 lam *ᵥ v = 0) : v = 0 := by
    by_contra hvn
    have hneg : (-(rankOnePerturb (counterexampleGraphY.adjMatrix ℂ) 5 lam)).det = -1 - lam * 2 :=
      by simpa using (det_sub_rankOnePerturb_counterexampleGraphY lam 0).trans (by ring)
    rw [Matrix.det_neg, Fintype.card_fin] at hneg; norm_num at hneg
    exact hne (hneg ▸ Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvn, hv⟩)
  have hp0 := hdet_ne (1 / 2) (by norm_num) (fun w ↦ u (w, 0) + u (w, 1)) (by
    ext y; rw [← (rootedProduct_counterexample_mode_eq u y).1]
    simp [congr_fun hu_zero (y, 0), congr_fun hu_zero (y, 1)])
  have hm0 := hdet_ne (1 / 6) (by norm_num) (fun w ↦ u (w, 0) - u (w, 1)) (by
    ext y; rw [← (rootedProduct_counterexample_mode_eq u y).2]
    simp [congr_fun hu_zero (y, 0), congr_fun hu_zero (y, 1)])
  apply hu_ne; ext ⟨w, x⟩; have hpw := congr_fun hp0 w; have hmw := congr_fun hm0 w
  dsimp at hpw hmw; fin_cases x
  · exact (mul_eq_zero.mp (by linear_combination hpw + hmw : (2 : ℂ) * u (w, 0) = 0)).resolve_left
      two_ne_zero
  · exact (mul_eq_zero.mp (by linear_combination hpw - hmw : (2 : ℂ) * u (w, 1) = 0)).resolve_left
      two_ne_zero

theorem refutation_claim_matrix_inverse_rootedProduct :
    let A_XY := rootedProductMatrix shiftedPathTwoMatrix (counterexampleGraphY.adjMatrix ℂ) 5
    let hXY := rootedProductMatrix_isHermitian shiftedPathTwoMatrix_isHermitian
      (isHermitian_simpleGraph_adjMatrix counterexampleGraphY) 5
    A_XY.det ≠ 0 ∧ AreStronglyCospectral hXY (1, 0) (1, 1) ∧
    ‖A_XY⁻¹ (1, 1) (1, 0)‖ = 0 ∧ ‖A_XY⁻¹ (1, 1) (1, 0)‖ < 1 / lambdaMax hXY := by
  intro A_XY hXY; have hunit : IsUnit A_XY.det := rootedProduct_counterexample_isUnit
  have hnorm : ‖A_XY⁻¹ (1, 1) (1, 0)‖ = 0 := by
    rw [rootedProduct_inv_pendant_zero shiftedPathTwoMatrix 0 1 hunit, norm_zero]
  have hsc : AreStronglyCospectral hXY (1, 0) (1, 1) := by
    set P : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) ℂ := (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ swapMat
    set Jhalf := rankOnePerturb (counterexampleGraphY.adjMatrix ℂ) 5 (((1 / 2 : ℝ) : ℂ))
    set Jsixth := rankOnePerturb (counterexampleGraphY.adjMatrix ℂ) 5 (((1 / 6 : ℝ) : ℂ))
    have hJhalf : Jhalf.IsHermitian :=
      rankOnePerturb_isHermitian (isHermitian_simpleGraph_adjMatrix counterexampleGraphY) 5 (1 / 2)
    have hdisj (μ : ℝ) : ¬ (((μ : ℂ) • 1 - Jhalf).det = 0 ∧ ((μ : ℂ) • 1 - Jsixth).det = 0) := by
      rintro ⟨h1, h2⟩; rw [det_sub_rankOnePerturb_counterexampleGraphY _ (μ : ℂ)] at h1 h2
      let f := μ ^ 6 - 6 * μ ^ 4 - 2 * μ ^ 3 + 7 * μ ^ 2 + 2 * μ - 1
      let g := (μ - 1) * (μ + 1) * (μ ^ 3 - 4 * μ - 2)
      have h1R : f - (1 / 2 : ℝ) * g = 0 :=
        Complex.ofReal_eq_zero.mp (by dsimp [f, g]; push_cast at h1 ⊢; exact h1)
      have h2R : f - (1 / 6 : ℝ) * g = 0 :=
        Complex.ofReal_eq_zero.mp (by dsimp [f, g]; push_cast at h2 ⊢; exact h2)
      have hg : g = 0 := by linarith
      have hP4 : μ ^ 4 - 3 * μ ^ 2 + 1 = 0 := by linear_combination -h1R + (μ - 1 / 2) * hg
      rcases mul_eq_zero.mp hg with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · rw [sub_eq_zero.mp h1'] at hP4; norm_num at hP4
        · rw [eq_neg_of_add_eq_zero_left h2'] at hP4; norm_num at hP4
      · rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp
          (by linear_combination hP4 - μ * h3 : (μ + 1) ^ 2 = 0))] at h3; norm_num at h3
    refine stronglyCospectral_of_involutive P hXY
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        swapMat_props.1.eq])
      (by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, swapMat_props.2,
        Matrix.one_kronecker_one])
      (by have hSX : swapMat * shiftedPathTwoMatrix = shiftedPathTwoMatrix * swapMat := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [swapMat, shiftedPathTwoMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
          simp only [P, rootedProductMatrix_def, Matrix.mul_add, Matrix.add_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hSX])
      (by ext ⟨y, x⟩; rw [Matrix.mulVec_single_one, Matrix.col_apply]
          fin_cases x <;> by_cases hy : y = 1 <;> simp [P, swapMat, Matrix.kroneckerMap_apply, hy])
      (fun μ ↦ μ ∈ spectrumFinset hJhalf) fun μ u hu_eig ↦ ?_
    have hPu (y : Fin 6) (x : Fin 2) : (P *ᵥ u) (y, x) = u (y, 1 - x) := by
      simp only [P, swapMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fin.sum_univ_two]
      rw [Finset.sum_eq_single y (fun _ _ hw ↦ by simp [Ne.symm hw])
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]; fin_cases x <;> simp
    refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
    · obtain ⟨i, hi⟩ := (mem_spectrumFinset_iff hJhalf).mp hμ
      have hm0 : (fun w ↦ u (w, 0) - u (w, 1)) = 0 := by
        by_contra hne; refine hdisj μ ⟨hi ▸ det_sub_eq_zero_of_eigenvalue hJhalf i,
          Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, by
            ext w; have h := (rootedProduct_counterexample_mode_eq u w).2.symm
            rw [congr_fun hu_eig (w, 0), congr_fun hu_eig (w, 1)] at h
            simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
            simpa [Jsixth, mul_sub] using h.symm⟩⟩
      ext ⟨y, x⟩; rw [hPu]; have heq := sub_eq_zero.mp (congr_fun hm0 y); fin_cases x <;> simp [heq]
    · have hp0 : (fun w ↦ u (w, 0) + u (w, 1)) = 0 := by
        by_contra hne; refine hμ (mem_spectrumFinset_of_mulVec_eq_smul hJhalf hne (by
          ext w; have h := (rootedProduct_counterexample_mode_eq u w).1.symm
          rw [congr_fun hu_eig (w, 0), congr_fun hu_eig (w, 1)] at h
          simpa [Jhalf, mul_add] using h))
      ext ⟨y, x⟩; rw [hPu, Pi.neg_apply]; have hsum := congr_fun hp0 y
      fin_cases x; exacts [eq_neg_of_add_eq_zero_right hsum, eq_neg_of_add_eq_zero_left hsum]
  exact ⟨isUnit_iff_ne_zero.mp hunit, hsc, hnorm, by
    rw [hnorm]; exact div_pos one_pos (lambdaMax_pos_of_ne_zero hXY fun h0 ↦ by
      have := congr_fun (congr_fun h0 (0, 0)) (5, 0)
      simp [rootedProductMatrix_def, SimpleGraph.adjMatrix_apply,
        counterexampleGraphY_adj] at this)⟩

/-- Universal negation of the inverse-entry lower bound for strongly cospectral vertices in
connected nonsingular simple graphs. -/
theorem not_claim_matrix_inverse :
    ¬ (∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : Fin n),
        G.Connected → (G.adjMatrix ℂ).det ≠ 0 → a ≠ b →
        AreStronglyCospectral (isHermitian_simpleGraph_adjMatrix G) a b →
        1 / lambdaMax (isHermitian_simpleGraph_adjMatrix G) ≤ ‖(G.adjMatrix ℂ)⁻¹ b a‖) := by
  intro hall; obtain ⟨hconn, hdet, hsc, _, hlt⟩ := refutation_claim_matrix_inverse_pathGraph_four
  exact not_lt_of_ge (hall 4 (SimpleGraph.pathGraph 4) 1 2 hconn
    (by rw [hdet]; norm_num) (by decide) hsc) hlt

/-! ### 4. Universal Pendant-Leaf Fidelity Ceiling and Disproof of Theorem 6 -/

private lemma quantumWalk_mulVec_eq_self_of_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {v : ι → ℂ} (hv : H *ᵥ v = 0) (t : ℝ) :
    quantumWalk H t *ᵥ v = v := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hv_eig : H *ᵥ v = ((0 : ℝ) : ℂ) • v := by simpa using hv
  have hfix : spectralProj hH 0 *ᵥ v = v := (spectralProj_mulVec_eq_self_iff hH 0 v).mpr hv_eig
  rw [quantumWalk_eq_sum_spectralProj hH t, Matrix.sum_mulVec, Finset.sum_eq_single (0 : ℝ)
    (fun μ _ hne ↦ by rw [Matrix.smul_mulVec, ← hfix, Matrix.mulVec_mulVec,
      spectralProj_mul_of_ne hH hne, Matrix.zero_mulVec, smul_zero])
    (fun hnot ↦ absurd (mem_spectrumFinset_of_mulVec_eq_smul hH hv0 hv_eig) hnot)]; simp [hfix]

private lemma star_dotProduct_mulVec_eq {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (x y : ι → ℂ) : star x ⬝ᵥ (U *ᵥ y) = star (Uᴴ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul', star_star, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma star_dotProduct_self_re {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : ι, ‖x i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Universal fidelity ceiling when attachment vertices `ya, yb` each have distinct pendant leaves
`la, lb` disjoint from `{ya, yb}`: transfer fidelity between `z_a` and `z_b` never exceeds
`δ ^ 2 / (1 + δ ^ 2)` for any `δ, t : ℝ`. -/
theorem quantumWalk_pendantExtension_le_of_pendantLeaf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {ya yb la lb : ι}
    (hla_ne_lb : la ≠ lb) (hla_ne_ya : la ≠ ya) (hla_ne_yb : la ≠ yb)
    (hlb_ne_ya : lb ≠ ya) (hlb_ne_yb : lb ≠ yb)
    (hla : M *ᵥ Pi.single la 1 = Pi.single ya 1)
    (hlb : M *ᵥ Pi.single lb 1 = Pi.single yb 1) (δ t : ℝ) :
    ‖quantumWalk (pendantExtensionMatrix M ya yb δ) t (Sum.inr true) (Sum.inr false)‖ ≤
      δ ^ 2 / (1 + δ ^ 2) := by
  set H := pendantExtensionMatrix M ya yb δ; set U := quantumWalk H t
  set hH := pendantExtensionMatrix_isHermitian hM ya yb δ
  have hden_pos : (0 : ℝ) < 1 + δ ^ 2 := by positivity
  let wOf (b : Bool) (l : ι) : ι ⊕ Bool → ℂ :=
    ((δ ^ 2 / (1 + δ ^ 2) : ℝ) : ℂ) • Pi.single (Sum.inr b) 1 +
      ((δ / (1 + δ ^ 2) : ℝ) : ℂ) • Pi.single (Sum.inl l) 1
  let vOf (b : Bool) (l : ι) : ι ⊕ Bool → ℂ :=
    Pi.single (Sum.inr b) 1 - (δ : ℂ) • Pi.single (Sum.inl l) 1
  have hker (b : Bool) (l : ι) (hlya : l ≠ ya) (hlyb : l ≠ yb)
      (hl : M *ᵥ Pi.single l 1 = Pi.single (if b then yb else ya) 1) : H *ᵥ vOf b l = 0 := by
    ext p; simp only [vOf, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one,
      Pi.sub_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
    rcases p with u | (⟨⟩ | ⟨⟩)
    · have hMu : M u l = if u = (if b then yb else ya) then 1 else 0 := by
        simpa [Matrix.mulVec_single_one, Pi.single_apply] using congr_fun hl u
      cases b <;> simp [H, pendantExtensionMatrix_def, hMu]
    · cases b <;> simp [H, pendantExtensionMatrix_def, hlya]
    · cases b <;> simp [H, pendantExtensionMatrix_def, hlyb]
  have hdecomp (b : Bool) (l : ι) : (Pi.single (Sum.inr b) 1 : ι ⊕ Bool → ℂ) =
      (1 / ((1 + δ ^ 2 : ℝ) : ℂ)) • vOf b l + wOf b l := by
    ext p; simp only [wOf, vOf, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast; field_simp [show (1 : ℂ) + (δ : ℂ) ^ 2 ≠ 0 by exact_mod_cast ne_of_gt hden_pos]; ring
  have horth : star (wOf true lb) ⬝ᵥ vOf false la = 0 := Finset.sum_eq_zero fun p _ ↦ by
    rcases p with u | (⟨⟩ | ⟨⟩)
    · by_cases hu : u = la; · subst hu; simp [wOf, vOf, hla_ne_lb.symm]
      · simp [wOf, vOf, hu]
    all_goals simp [wOf, vOf]
  have hUva := quantumWalk_mulVec_eq_self_of_ker hH
    (hker false la hla_ne_ya hla_ne_yb (by simpa using hla)) t
  have hUvb : Uᴴ *ᵥ vOf true lb = vOf true lb := quantumWalk_conjTranspose hH t ▸
    quantumWalk_mulVec_eq_self_of_ker hH
      (hker true lb hlb_ne_ya hlb_ne_yb (by simpa using hlb)) (-t)
  have hentry : U (Sum.inr true) (Sum.inr false) = star (wOf true lb) ⬝ᵥ (U *ᵥ wOf false la) := by
    rw [show U (Sum.inr true) (Sum.inr false) =
        star (Pi.single (Sum.inr true) 1 : ι ⊕ Bool → ℂ) ⬝ᵥ (U *ᵥ Pi.single (Sum.inr false) 1) by
        simp [dotProduct],
      hdecomp true lb, star_add, star_smul, add_dotProduct, smul_dotProduct,
      star_dotProduct_mulVec_eq U (vOf true lb), hUvb,
      show star (vOf true lb) ⬝ᵥ Pi.single (Sum.inr false) 1 = 0 by simp [vOf, dotProduct],
      smul_zero, zero_add, hdecomp false la, Matrix.mulVec_add, Matrix.mulVec_smul, hUva,
      dotProduct_add, dotProduct_smul, horth, smul_zero, zero_add]
  have hpair (b : Bool) (l : ι) : ∑ p : ι ⊕ Bool, ‖wOf b l p‖ ^ 2 = δ ^ 2 / (1 + δ ^ 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ {(Sum.inr b : ι ⊕ Bool), Sum.inl l})
      (fun x _ hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                       simp [wOf, hx.1, hx.2]), Finset.sum_pair (by simp),
      show wOf b l (Sum.inr b) = ((δ ^ 2 / (1 + δ ^ 2) : ℝ) : ℂ) by simp [wOf],
      show wOf b l (Sum.inl l) = ((δ / (1 + δ ^ 2) : ℝ) : ℂ) by simp [wOf],
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp [ne_of_gt hden_pos]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : ι ⊕ Bool ↦ ‖wOf true lb p‖) (fun p : ι ⊕ Bool ↦ ‖(U *ᵥ wOf false la) p‖)
  rw [hpair true lb, show ∑ p : ι ⊕ Bool, ‖(U *ᵥ wOf false la) p‖ ^ 2 = δ ^ 2 / (1 + δ ^ 2) by
    rw [← star_dotProduct_self_re, star_dotProduct_mulVec_eq, Matrix.mulVec_mulVec,
      quantumWalk_conjTranspose_mul hH t, Matrix.one_mulVec, star_dotProduct_self_re,
      hpair false la]] at hcs
  nlinarith [norm_nonneg (U (Sum.inr true) (Sum.inr false)),
    show (0 : ℝ) ≤ δ ^ 2 / (1 + δ ^ 2) by positivity,
    show ‖U (Sum.inr true) (Sum.inr false)‖ ^ 2 ≤ (δ ^ 2 / (1 + δ ^ 2)) ^ 2 from
      hentry ▸ (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl
        fun _ _ ↦ by rw [norm_mul, Pi.star_apply, norm_star])) 2).trans (by simpa [sq] using hcs)]

/-- Family-level disproof of high-fidelity pendant state transfer for any Hermitian base matrix `A`
on any finite type `V` and any distinct `a ≠ b : V`. -/
theorem refutation_theorem_high_fidelity_transfer_forall_base
    {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} (hA : A.IsHermitian) {a b : V} (hab : a ≠ b) :
    let A_AY := rootedProductMatrix A (counterexampleGraphY.adjMatrix ℂ) 5
    (IsUnit A_AY.det → A_AY⁻¹ (1, b) (1, a) = 0) ∧
    (∀ δ t : ℝ, ‖quantumWalk (pendantExtensionMatrix A_AY (1, a) (1, b) δ) t
      (Sum.inr true) (Sum.inr false)‖ ≤ δ ^ 2 / (1 + δ ^ 2)) := by
  have h41 {x y : V} : ((4 : Fin 6), x) ≠ (1, y) := fun h ↦ absurd (Prod.mk.inj h).1 (by decide)
  exact ⟨fun hunit ↦ rootedProduct_inv_pendant_zero A a b hunit, fun δ t ↦
    quantumWalk_pendantExtension_le_of_pendantLeaf
      (rootedProductMatrix_isHermitian hA
        (isHermitian_simpleGraph_adjMatrix counterexampleGraphY) 5)
      (fun h ↦ hab (Prod.mk.inj h).2) h41 h41 h41 h41
      (rootedProduct_mulVec_pendantLeaf A a) (rootedProduct_mulVec_pendantLeaf A b) δ t⟩

/-- Disproof of the high-fidelity pendant state-transfer claim on the rooted product of
`shiftedPathTwoMatrix` with `(counterexampleGraphY, 5)`. -/
theorem refutation_theorem_high_fidelity_transfer :
    let A_XY := rootedProductMatrix shiftedPathTwoMatrix (counterexampleGraphY.adjMatrix ℂ) 5
    A_XY.det ≠ 0 ∧ A_XY⁻¹ (1, 1) (1, 0) = 0 ∧
    (∀ δ t : ℝ, ‖quantumWalk (pendantExtensionMatrix A_XY (1, 0) (1, 1) δ) t
      (Sum.inr true) (Sum.inr false)‖ ≤ δ ^ 2 / (1 + δ ^ 2)) ∧
    (∀ C : ℝ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀, ∀ t : ℝ,
      ‖quantumWalk (pendantExtensionMatrix A_XY (1, 0) (1, 1) δ) t
        (Sum.inr true) (Sum.inr false)‖ < 1 - C * δ) := by
  intro A_XY; have hunit : IsUnit A_XY.det := rootedProduct_counterexample_isUnit
  obtain ⟨hinv, hbound⟩ := refutation_theorem_high_fidelity_transfer_forall_base
    shiftedPathTwoMatrix_isHermitian (by decide : (0 : Fin 2) ≠ 1)
  refine ⟨isUnit_iff_ne_zero.mp hunit, hinv hunit, hbound, fun C ↦
    ⟨min (1 / 2) (1 / (2 * (max C 0 + 1))), lt_min (by norm_num) (by positivity), fun δ hδ t ↦ ?_⟩⟩
  have h1 : (max C 0 + 1) * δ < 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (max C 0 + 1))).mp
      (lt_of_lt_of_le hδ.2 (min_le_right _ _)); linarith
  have hfrac : δ ^ 2 / (1 + δ ^ 2) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + δ ^ 2)]
    nlinarith [hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)]
  exact lt_of_le_of_lt (hbound δ t) (by nlinarith [hδ.1, le_max_left C 0])

end Papers.arxiv_2609_14537
