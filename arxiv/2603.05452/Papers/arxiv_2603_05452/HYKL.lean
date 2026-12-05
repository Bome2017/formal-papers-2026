module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tathagata Gupta, Ankith Mohan, Shayeef
   Murshid, Vincent Russo, Jamie Sikora, Alice Zheng, "Local strategies are pretty good at
   computing Boolean properties of quantum sequences", arXiv:2603.05452,
   https://arxiv.org/abs/2603.05452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05452.QuantumEnsemble
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holevo-Yuen-Kennedy-Lax Optimality and Functional Calculus Commutation

This module proves:
1. Commutation preservation under Hermitian continuous functional calculus (`comm_cfc_of_comm`).
2. The Holevo-Yuen-Kennedy-Lax (HYKL) necessary and sufficient optimality criterion for
   minimum-error quantum state discrimination (`isOptimalPOVM_iff_hykl`), proved directly via
   elementary Cayley unitary perturbations and exact rank-1 POVM perturbations.

## Main results

* `Papers.arxiv_2603_05452.comm_cfc_of_comm`: if a Hermitian matrix `A` commutes with `B`,
  then `cfc f A` commutes with `B` for every `f : ℝ → ℝ`.
* `Papers.arxiv_2603_05452.isOptimalPOVM_iff_hykl`: a POVM `M` achieves `optSuccessProb E`
  if and only if `Y = ∑_a p_a ρ_a M_a` is Hermitian and dominates every `p_b ρ_b`.
-/

public section

namespace Papers.arxiv_2603_05452

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

section MatrixL1Helpers

variable {ι : Type*} [Fintype ι]

/-- Entrywise `ℓ¹` norm on matrices, submultiplicative and bounding `‖(A * B).trace‖`. -/
private noncomputable def matL1 (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖A i j‖

private theorem matL1_nonneg (A : Matrix ι ι ℂ) : 0 ≤ matL1 A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private theorem matL1_conjTranspose (A : Matrix ι ι ℂ) : matL1 Aᴴ = matL1 A := by
  unfold matL1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

private theorem matL1_add_le (A B : Matrix ι ι ℂ) : matL1 (A + B) ≤ matL1 A + matL1 B := by
  unfold matL1
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ norm_add_le _ _

private theorem matL1_sub_le (A B : Matrix ι ι ℂ) : matL1 (A - B) ≤ matL1 A + matL1 B := by
  unfold matL1
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ norm_sub_le _ _

private theorem matL1_smul (c : ℂ) (A : Matrix ι ι ℂ) : matL1 (c • A) = ‖c‖ * matL1 A := by
  unfold matL1
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]

private theorem matL1_mul_le (A B : Matrix ι ι ℂ) : matL1 (A * B) ≤ matL1 A * matL1 B := by
  unfold matL1
  calc
    ∑ i : ι, ∑ j : ι, ‖(A * B) i j‖
        ≤ ∑ i : ι, ∑ j : ι, ∑ k : ι, ‖A i k‖ * ‖B k j‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
    _ ≤ (∑ i : ι, ∑ k : ι, ‖A i k‖) * (∑ l : ι, ∑ j : ι, ‖B l j‖) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ k)

private theorem norm_trace_mul_le_matL1 (A B : Matrix ι ι ℂ) :
    ‖(A * B).trace‖ ≤ matL1 A * matL1 B := by
  calc
    ‖(A * B).trace‖ = ‖∑ i : ι, (A * B) i i‖ := rfl
    _ ≤ ∑ i : ι, ‖(A * B) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ j : ι, ‖(A * B) i j‖ :=
      Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    _ ≤ matL1 A * matL1 B := matL1_mul_le A B

private theorem re_star_dotProduct_self (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

end MatrixL1Helpers

section CommAndCayley

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If a Hermitian matrix `A` commutes with `B`, then `cfc f A` also commutes with `B` for any
real function `f : ℝ → ℝ`. -/
theorem comm_cfc_of_comm {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hcomm : A * B = B * A)
    (f : ℝ → ℝ) : cfc f A * B = B * cfc f A := by
  let U := hA.eigenvectorUnitary
  let e := hA.eigenvalues
  let B' := Unitary.conjStarAlgAut ℂ _ (star U) B
  let D : Matrix ι ι ℂ := diagonal fun i ↦ (e i : ℂ)
  let Df : Matrix ι ι ℂ := diagonal fun i ↦ (f (e i) : ℂ)
  have hD_comm : D * B' = B' * D := by
    have h1 := congrArg (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star U)) hcomm
    rw [map_mul, map_mul, hA.conjStarAlgAut_star_eigenvectorUnitary] at h1
    exact h1
  have hDf_comm : Df * B' = B' * Df := by
    ext i j
    have hij := congrFun (congrFun hD_comm i) j
    simp only [D, Df, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hB : B' i j = 0
    · simp [hB]
    · have he : (e i : ℂ) = (e j : ℂ) := mul_right_cancel₀ hB (by simpa [mul_comm] using hij)
      have her : e i = e j := Complex.ofReal_injective he
      rw [her, mul_comm]
  have hcfc : cfc f A = Unitary.conjStarAlgAut ℂ _ U Df := by
    rw [hA.cfc_eq f]
    rfl
  have hB : B = Unitary.conjStarAlgAut ℂ _ U B' := by
    have hUU : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    dsimp only [B']
    rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
    simp only [Unitary.coe_star, star_star, ← Matrix.mul_assoc]
    rw [hUU, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [hcfc, hB, ← map_mul, hDf_comm, map_mul]

private theorem norm_sq_one_sub_I_smul_mulVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (t : ℝ) (v : ι → ℂ) :
    (star ((1 - (Complex.I * t) • H) *ᵥ v) ⬝ᵥ ((1 - (Complex.I * t) • H) *ᵥ v)).re =
      (star v ⬝ᵥ v).re + t ^ 2 * (star (H *ᵥ v) ⬝ᵥ (H *ᵥ v)).re := by
  have hstar_it : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    simp [mul_comm]
  have hHv : star (H *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (H *ᵥ v) := by
    rw [star_mulVec, dotProduct_mulVec, hH.eq]
  have hexp :
      star ((1 - (Complex.I * t) • H) *ᵥ v) ⬝ᵥ ((1 - (Complex.I * t) • H) *ᵥ v) =
        star v ⬝ᵥ v + ((t ^ 2 : ℝ) : ℂ) * (star (H *ᵥ v) ⬝ᵥ (H *ᵥ v)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, star_sub, star_smul, hstar_it,
      neg_smul, sub_neg_eq_add, dotProduct_sub, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hHv]
    simp only [smul_eq_mul]
    have hI2 : (Complex.I * (t : ℂ)) * (Complex.I * (t : ℂ)) = -((t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    linear_combination -(star (H *ᵥ v) ⬝ᵥ (H *ᵥ v)) * hI2
  rw [hexp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

private theorem isUnit_det_one_sub_I_smul {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    IsUnit (1 - (Complex.I * t) • H).det := by
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hnorm := norm_sq_one_sub_I_smul_mulVec hH t v
  rw [hv0, dotProduct_zero, Complex.zero_re, re_star_dotProduct_self,
    re_star_dotProduct_self] at hnorm
  have hnn2 : 0 ≤ t ^ 2 * ∑ i, ‖(H *ᵥ v) i‖ ^ 2 :=
    mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum0 : ∑ i, ‖v i‖ ^ 2 = 0 := by
    have hnn1 : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hvzero : v = 0 := by
    ext i
    have hi : ‖v i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  exact hvne hvzero

private noncomputable def cayleyB (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (1 - (Complex.I * t) • H)⁻¹

private noncomputable def cayleyU (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (1 + (Complex.I * t) • H) * cayleyB H t

private theorem cayleyU_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    cayleyU H t ∈ unitaryGroup ι ℂ := by
  have hdet := isUnit_det_one_sub_I_smul hH t
  have hBA : cayleyB H t * (1 - (Complex.I * t) • H) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hAB : (1 - (Complex.I * t) • H) * cayleyB H t = 1 := Matrix.mul_nonsing_inv _ hdet
  have hcomm_A : (1 + (Complex.I * t) • H) * (1 - (Complex.I * t) • H) =
      (1 - (Complex.I * t) • H) * (1 + (Complex.I * t) • H) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
    abel
  have hcomm_B : (1 + (Complex.I * t) • H) * cayleyB H t =
      cayleyB H t * (1 + (Complex.I * t) • H) := by
    calc
      (1 + (Complex.I * t) • H) * cayleyB H t
          = cayleyB H t * (1 - (Complex.I * t) • H) * (1 + (Complex.I * t) • H) * cayleyB H t := by
            rw [hBA, Matrix.one_mul]
      _ = cayleyB H t * ((1 - (Complex.I * t) • H) * (1 + (Complex.I * t) • H)) * cayleyB H t := by
            simp only [Matrix.mul_assoc]
      _ = cayleyB H t * ((1 + (Complex.I * t) • H) * (1 - (Complex.I * t) • H)) * cayleyB H t := by
            rw [hcomm_A]
      _ = cayleyB H t * (1 + (Complex.I * t) • H) * ((1 - (Complex.I * t) • H) * cayleyB H t) := by
            simp only [Matrix.mul_assoc]
      _ = cayleyB H t * (1 + (Complex.I * t) • H) := by rw [hAB, Matrix.mul_one]
  have hstar_it : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    simp [mul_comm]
  have hA_conj : (1 - (Complex.I * t) • H)ᴴ = 1 + (Complex.I * t) • H := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hH.eq, hstar_it, neg_smul,
      sub_neg_eq_add]
  have hAp_conj : (1 + (Complex.I * t) • H)ᴴ = 1 - (Complex.I * t) • H := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, hH.eq, hstar_it, neg_smul,
      sub_eq_add_neg]
  have hBconj_mul : (1 + (Complex.I * t) • H) * (cayleyB H t)ᴴ = 1 := by
    have h := congrArg Matrix.conjTranspose hBA
    rw [conjTranspose_mul, hA_conj, conjTranspose_one] at h
    exact h
  rw [Matrix.mem_unitaryGroup_iff]
  change cayleyU H t * (cayleyU H t)ᴴ = 1
  calc
    cayleyU H t * (cayleyU H t)ᴴ
        = (cayleyB H t * (1 + (Complex.I * t) • H)) *
            ((cayleyB H t)ᴴ * (1 - (Complex.I * t) • H)) := by
          rw [cayleyU, conjTranspose_mul, hAp_conj, hcomm_B]
    _ = cayleyB H t * ((1 + (Complex.I * t) • H) * (cayleyB H t)ᴴ) *
          (1 - (Complex.I * t) • H) := by simp only [Matrix.mul_assoc]
    _ = cayleyB H t * (1 - (Complex.I * t) • H) := by rw [hBconj_mul, Matrix.mul_one]
    _ = 1 := hBA

private theorem cayleyB_entry_norm_le_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (t : ℝ) (i j : ι) : ‖cayleyB H t i j‖ ≤ 1 := by
  have hAB : (1 - (Complex.I * t) • H) * cayleyB H t = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_one_sub_I_smul hH t)
  let w : ι → ℂ := (cayleyB H t).col j
  have hAw : (1 - (Complex.I * t) • H) *ᵥ w = Pi.single j 1 := by
    ext k
    have hk := congrFun (congrFun hAB k) j
    simpa [w, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.one_apply,
      Pi.single_apply, eq_comm] using hk
  have hnorm := norm_sq_one_sub_I_smul_mulVec hH t w
  rw [hAw, re_star_dotProduct_self, re_star_dotProduct_self, re_star_dotProduct_self] at hnorm
  have h1 : ∑ k : ι, ‖(Pi.single j (1 : ℂ) : ι → ℂ) k‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1] at hnorm
  have hnn2 : 0 ≤ t ^ 2 * ∑ k, ‖(H *ᵥ w) k‖ ^ 2 :=
    mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_le : ∑ k, ‖w k‖ ^ 2 ≤ 1 := by linarith
  have hi_le : ‖w i‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun k ↦ ‖w k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans hsum_le
  have hsq : ‖cayleyB H t i j‖ ^ 2 ≤ 1 ^ 2 := by simpa [w] using hi_le
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private theorem matL1_cayleyB_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    matL1 (cayleyB H t) ≤ (Fintype.card ι : ℝ) ^ 2 := by
  unfold matL1
  calc
    ∑ i : ι, ∑ j : ι, ‖cayleyB H t i j‖ ≤ ∑ _ : ι, ∑ _ : ι, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ cayleyB_entry_norm_le_one hH t i j
    _ = (Fintype.card ι : ℝ) ^ 2 := by simp [sq]

private theorem cayleyU_expand {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    cayleyU H t = 1 + (2 * Complex.I * t) • H - (2 * (t : ℂ) ^ 2) • (H * H * cayleyB H t) := by
  have hAB : (1 - (Complex.I * t) • H) * cayleyB H t = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_one_sub_I_smul hH t)
  have hBsub : cayleyB H t - 1 = (Complex.I * t) • (H * cayleyB H t) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hAB
    exact sub_eq_of_eq_add' (eq_add_of_sub_eq hAB)
  have hUsub : cayleyU H t - 1 = (2 * Complex.I * t) • (H * cayleyB H t) := by
    have hdiff : (1 + (Complex.I * t) • H) - (1 - (Complex.I * t) • H) =
        (2 * Complex.I * t) • H := by
      ext i j; simp; ring
    calc
      cayleyU H t - 1
          = (1 + (Complex.I * t) • H) * cayleyB H t -
              (1 - (Complex.I * t) • H) * cayleyB H t := by rw [cayleyU, hAB]
      _ = ((1 + (Complex.I * t) • H) - (1 - (Complex.I * t) • H)) * cayleyB H t :=
            (Matrix.sub_mul _ _ _).symm
      _ = (2 * Complex.I * t) • (H * cayleyB H t) := by rw [hdiff, Matrix.smul_mul]
  have hHB : H * cayleyB H t = H + (Complex.I * t) • (H * H * cayleyB H t) := by
    calc
      H * cayleyB H t = H * (1 + (cayleyB H t - 1)) := by rw [add_sub_cancel]
      _ = H + H * (cayleyB H t - 1) := by rw [Matrix.mul_add, Matrix.mul_one]
      _ = H + H * ((Complex.I * t) • (H * cayleyB H t)) := by rw [hBsub]
      _ = H + (Complex.I * t) • (H * H * cayleyB H t) := by
            rw [Matrix.mul_smul, Matrix.mul_assoc]
  have hUeq : cayleyU H t = 1 + (2 * Complex.I * t) • (H * cayleyB H t) :=
    eq_add_of_sub_eq' hUsub
  rw [hUeq, hHB, smul_add, smul_smul]
  have hcoef : (2 * Complex.I * (t : ℂ)) * (Complex.I * (t : ℂ)) = -(2 * (t : ℂ) ^ 2) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hcoef, neg_smul, ← add_assoc, ← sub_eq_add_neg]

end CommAndCayley

section HYKL

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- **Holevo-Yuen-Kennedy-Lax (HYKL) optimality condition**: a POVM `M` is optimal for
discriminating `E` if and only if `Y = ∑_a p_a ρ_a M_a` is Hermitian and dominates every
weighted state `p_b ρ_b` in the Loewner order. -/
theorem isOptimalPOVM_iff_hykl (E : QuantumEnsemble α ι) (M : POVM α ι) :
    let Y := ∑ a, E.weightedState a * M.effect a
    E.successProb M = E.optSuccessProb ↔
      Y.IsHermitian ∧ ∀ b, (Y - E.weightedState b).PosSemidef := by
  classical
  dsimp only
  let Y := ∑ a, E.weightedState a * M.effect a
  have hY_tr : Y.trace.re = E.successProb M := by
    rw [E.successProb_eq_sum_re_trace]
    simp only [Y, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.trace_mul_comm]
  constructor
  · intro hopt
    have hmax : ∀ N : POVM α ι, E.successProb N ≤ E.successProb M := fun N ↦
      hopt ▸ E.successProb_le_optSuccessProb N
    -- Step 1: `Y` is Hermitian via Cayley unitary perturbations.
    have hY_herm : Y.IsHermitian := by
      let H : Matrix ι ι ℂ := Complex.I • (Y - Yᴴ)
      have hH : H.IsHermitian := by
        rw [IsHermitian]
        dsimp only [H]
        rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
        simp only [Complex.star_def, Complex.conj_I, neg_smul, smul_sub, sub_neg_eq_add]
        abel
      let L : ℝ := (Complex.I * (H * (Yᴴ - Y)).trace).re
      let cH := matL1 H
      let cK := cH * cH * (Fintype.card ι : ℝ) ^ 2
      let C_err : ℝ := ∑ a : α,
          (4 * cK * matL1 (M.effect a) + 4 * cH * matL1 (M.effect a) * cH +
            8 * cK * matL1 (M.effect a) * cH + 4 * cK * matL1 (M.effect a) * cK) *
            matL1 (E.weightedState a) + 1
      have hC_pos : 0 < C_err := by
        dsimp only [C_err]
        have hsum_nn : 0 ≤ ∑ a : α,
            (4 * cK * matL1 (M.effect a) + 4 * cH * matL1 (M.effect a) * cH +
              8 * cK * matL1 (M.effect a) * cH + 4 * cK * matL1 (M.effect a) * cK) *
              matL1 (E.weightedState a) := by
          refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ?_ (matL1_nonneg _)
          have := matL1_nonneg H
          have := matL1_nonneg (M.effect a)
          have : 0 ≤ cK := by dsimp only [cK]; positivity
          positivity
        linarith
      have hquad : ∀ t : ℝ, |t| ≤ 1 → 2 * t * L ≤ t ^ 2 * C_err := by
        intro t ht
        let U := cayleyU H t
        have hU : U ∈ unitaryGroup ι ℂ := cayleyU_mem_unitaryGroup hH t
        have hUstar : Uᴴ ∈ unitaryGroup ι ℂ := by
          simpa [star_eq_conjTranspose] using Unitary.star_mem hU
        have hsub_le : E.successProb (M.comap Uᴴ hUstar) - E.successProb M ≤ 0 := by
          linarith [hmax (M.comap Uᴴ hUstar)]
        let K := H * H * cayleyB H t
        have hU_eq : U = 1 + (2 * Complex.I * t) • H - (2 * (t : ℂ) ^ 2) • K :=
          cayleyU_expand hH t
        have hUstar_eq : Uᴴ = 1 - (2 * Complex.I * t) • H - (2 * (t : ℂ) ^ 2) • Kᴴ := by
          have h1 : star (2 * Complex.I * (t : ℂ)) = -(2 * Complex.I * (t : ℂ)) := by simp
          have h2 : star (2 * (t : ℂ) ^ 2) = 2 * (t : ℂ) ^ 2 := by simp
          have hHK : ((2 * Complex.I * (t : ℂ)) • H)ᴴ = -((2 * Complex.I * (t : ℂ)) • H) := by
            rw [conjTranspose_smul, hH.eq, h1, neg_smul]
          have hKK : ((2 * (t : ℂ) ^ 2) • K)ᴴ = (2 * (t : ℂ) ^ 2) • Kᴴ := by
            rw [conjTranspose_smul, h2]
          rw [hU_eq, conjTranspose_sub, conjTranspose_add, conjTranspose_one, hHK, hKK,
            ← sub_eq_add_neg]
        let R : α → Matrix ι ι ℂ := fun a ↦
          -(2 : ℂ) • (K * M.effect a + M.effect a * Kᴴ) +
          (4 : ℂ) • (H * M.effect a * H) +
          (4 * Complex.I * (t : ℂ)) • (K * M.effect a * H - H * M.effect a * Kᴴ) +
          (4 * (t : ℂ) ^ 2) • (K * M.effect a * Kᴴ)
        have hUMU : ∀ a, U * M.effect a * Uᴴ - M.effect a =
            (2 * Complex.I * (t : ℂ)) • (H * M.effect a - M.effect a * H) +
              ((t : ℂ) ^ 2) • R a := by
          intro a
          rw [hUstar_eq, hU_eq]
          dsimp only [R]
          have hI2 : (2 * Complex.I * (t : ℂ)) * (2 * Complex.I * (t : ℂ)) =
              -(4 * (t : ℂ) ^ 2) := by ring_nf; rw [Complex.I_sq]; ring
          simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
            Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_smul,
            smul_add, smul_sub, neg_smul]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
            smul_eq_mul]
          linear_combination -(H * M.effect a * H) i j * hI2
        have hdiff_eq : E.successProb (M.comap Uᴴ hUstar) - E.successProb M =
            2 * t * L + t ^ 2 * ∑ a, (R a * E.weightedState a).trace.re := by
          rw [E.successProb_eq_sum_re_trace, E.successProb_eq_sum_re_trace,
            ← Finset.sum_sub_distrib]
          have hterm : ∀ a, ((M.comap Uᴴ hUstar).effect a * E.weightedState a).trace.re -
              (M.effect a * E.weightedState a).trace.re =
              (((2 * Complex.I * (t : ℂ)) • (H * M.effect a - M.effect a * H)) *
                E.weightedState a).trace.re +
              t ^ 2 * (R a * E.weightedState a).trace.re := by
            intro a
            have heff : (M.comap Uᴴ hUstar).effect a = U * M.effect a * Uᴴ := by
              simp [POVM.comap, conjTranspose_conjTranspose]
            rw [heff, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul, hUMU a,
              Matrix.add_mul, Matrix.trace_add, Complex.add_re]
            congr 1
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
            have : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          have htr : ∑ a, ((H * M.effect a - M.effect a * H) * E.weightedState a).trace =
              (H * (Yᴴ - Y)).trace := by
            have hsum_eq : ∑ a, (H * M.effect a - M.effect a * H) * E.weightedState a =
                H * (∑ a, M.effect a * E.weightedState a) -
                  (∑ a, M.effect a * H * E.weightedState a) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.sub_mul, Matrix.mul_assoc]
            have h1 : (∑ a, M.effect a * E.weightedState a) = Yᴴ := by
              rw [conjTranspose_sum]
              refine Finset.sum_congr rfl fun a _ ↦ by
                rw [conjTranspose_mul, (M.posSemidef a).isHermitian.eq,
                  (E.posSemidef_weightedState a).isHermitian.eq]
            have h2 : (∑ a, M.effect a * H * E.weightedState a).trace = (H * Y).trace := by
              rw [Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
              refine Finset.sum_congr rfl fun a _ ↦ by
                calc
                  (M.effect a * H * E.weightedState a).trace
                      = (E.weightedState a * (M.effect a * H)).trace := Matrix.trace_mul_comm _ _
                  _ = ((E.weightedState a * M.effect a) * H).trace := by rw [Matrix.mul_assoc]
                  _ = (H * (E.weightedState a * M.effect a)).trace := Matrix.trace_mul_comm _ _
            rw [← Matrix.trace_sum, hsum_eq, Matrix.trace_sub, h1, h2, ← Matrix.trace_sub,
              ← Matrix.mul_sub]
          have hpull : ∑ a, (((2 * Complex.I * (t : ℂ)) •
              (H * M.effect a - M.effect a * H)) * E.weightedState a).trace =
              (2 * (t : ℂ)) * (Complex.I * (H * (Yᴴ - Y)).trace) := by
            simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum, htr]
            ring
          rw [← Complex.re_sum, hpull, Complex.mul_re]
          have h2t : (2 * (t : ℂ)).re = 2 * t ∧ (2 * (t : ℂ)).im = 0 := by simp
          rw [h2t.1, h2t.2, zero_mul, sub_zero]
        have hK_l1 : matL1 K ≤ cK := by
          calc
            matL1 K ≤ matL1 (H * H) * matL1 (cayleyB H t) := matL1_mul_le _ _
            _ ≤ (cH * cH) * (Fintype.card ι : ℝ) ^ 2 :=
              mul_le_mul (matL1_mul_le H H) (matL1_cayleyB_le hH t) (matL1_nonneg _)
                (mul_nonneg (matL1_nonneg H) (matL1_nonneg H))
        have hR_bound : ∀ a, |(R a * E.weightedState a).trace.re| ≤
            (4 * cK * matL1 (M.effect a) + 4 * cH * matL1 (M.effect a) * cH +
              8 * cK * matL1 (M.effect a) * cH + 4 * cK * matL1 (M.effect a) * cK) *
              matL1 (E.weightedState a) := by
          intro a
          have hM := matL1_nonneg (M.effect a)
          have hH0 := matL1_nonneg H
          have hK0 : 0 ≤ cK := by dsimp only [cK]; positivity
          have ht1 : ‖(t : ℂ)‖ ≤ 1 := by simpa using ht
          have ht2 : ‖(t : ℂ) ^ 2‖ ≤ 1 := by
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht1
          have h4It : ‖4 * Complex.I * (t : ℂ)‖ ≤ 4 := by
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one]; norm_num; linarith
          have h4t2 : ‖4 * (t : ℂ) ^ 2‖ ≤ 4 := by
            rw [norm_mul, Complex.norm_ofNat]; linarith
          have hKM : matL1 (K * M.effect a) ≤ cK * matL1 (M.effect a) :=
            (matL1_mul_le _ _).trans (mul_le_mul_of_nonneg_right hK_l1 hM)
          have hMK : matL1 (M.effect a * Kᴴ) ≤ matL1 (M.effect a) * cK :=
            (matL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left
              (by rwa [matL1_conjTranspose]) hM)
          have hHMH : matL1 (H * M.effect a * H) ≤ cH * matL1 (M.effect a) * cH :=
            (matL1_mul_le _ _).trans (mul_le_mul_of_nonneg_right (matL1_mul_le _ _) hH0)
          have hKMH : matL1 (K * M.effect a * H) ≤ cK * matL1 (M.effect a) * cH :=
            (matL1_mul_le _ _).trans (mul_le_mul_of_nonneg_right hKM hH0)
          have hHMK : matL1 (H * M.effect a * Kᴴ) ≤ cH * matL1 (M.effect a) * cK :=
            (matL1_mul_le _ _).trans (mul_le_mul (matL1_mul_le _ _)
              (by rwa [matL1_conjTranspose]) (matL1_nonneg _) (mul_nonneg hH0 hM))
          have hKMK : matL1 (K * M.effect a * Kᴴ) ≤ cK * matL1 (M.effect a) * cK :=
            (matL1_mul_le _ _).trans (mul_le_mul hKM (by rwa [matL1_conjTranspose])
              (matL1_nonneg _) (mul_nonneg hK0 hM))
          have hRa : matL1 (R a) ≤
              4 * cK * matL1 (M.effect a) + 4 * cH * matL1 (M.effect a) * cH +
                8 * cK * matL1 (M.effect a) * cH + 4 * cK * matL1 (M.effect a) * cK := by
            dsimp only [R]
            have h1 := matL1_add_le
              (-(2 : ℂ) • (K * M.effect a + M.effect a * Kᴴ) + (4 : ℂ) • (H * M.effect a * H) +
                (4 * Complex.I * (t : ℂ)) • (K * M.effect a * H - H * M.effect a * Kᴴ))
              ((4 * (t : ℂ) ^ 2) • (K * M.effect a * Kᴴ))
            have h2 := matL1_add_le
              (-(2 : ℂ) • (K * M.effect a + M.effect a * Kᴴ) + (4 : ℂ) • (H * M.effect a * H))
              ((4 * Complex.I * (t : ℂ)) • (K * M.effect a * H - H * M.effect a * Kᴴ))
            have h3 := matL1_add_le
              (-(2 : ℂ) • (K * M.effect a + M.effect a * Kᴴ))
              ((4 : ℂ) • (H * M.effect a * H))
            have hs1 : matL1 (-(2 : ℂ) • (K * M.effect a + M.effect a * Kᴴ)) ≤
                2 * (cK * matL1 (M.effect a) + matL1 (M.effect a) * cK) := by
              have hneg_eq : -(2 : ℂ) • (K * M.effect a + M.effect a * Kᴴ) =
                  (-(2 : ℂ)) • (K * M.effect a + M.effect a * Kᴴ) := by
                rw [neg_smul]
              rw [hneg_eq, matL1_smul, norm_neg, Complex.norm_ofNat]
              linarith [matL1_add_le (K * M.effect a) (M.effect a * Kᴴ)]
            have hs2 : matL1 ((4 : ℂ) • (H * M.effect a * H)) ≤
                4 * (cH * matL1 (M.effect a) * cH) := by
              rw [matL1_smul, Complex.norm_ofNat]; linarith
            have hs3 : matL1 ((4 * Complex.I * (t : ℂ)) •
                (K * M.effect a * H - H * M.effect a * Kᴴ)) ≤
                4 * (cK * matL1 (M.effect a) * cH + cH * matL1 (M.effect a) * cK) := by
              rw [matL1_smul]
              exact mul_le_mul h4It
                ((matL1_sub_le _ _).trans (by linarith)) (matL1_nonneg _) (by norm_num)
            have hs4 : matL1 ((4 * (t : ℂ) ^ 2) • (K * M.effect a * Kᴴ)) ≤
                4 * (cK * matL1 (M.effect a) * cK) := by
              rw [matL1_smul]
              exact mul_le_mul h4t2 hKMK (matL1_nonneg _) (by norm_num)
            linarith
          calc
            |(R a * E.weightedState a).trace.re| ≤ ‖(R a * E.weightedState a).trace‖ :=
              Complex.abs_re_le_norm _
            _ ≤ matL1 (R a) * matL1 (E.weightedState a) := norm_trace_mul_le_matL1 _ _
            _ ≤ _ := mul_le_mul_of_nonneg_right hRa (matL1_nonneg _)
        have hsum_err : |∑ a, (R a * E.weightedState a).trace.re| ≤ C_err := by
          calc
            |∑ a, (R a * E.weightedState a).trace.re|
                ≤ ∑ a, |(R a * E.weightedState a).trace.re| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ C_err := by
              dsimp only [C_err]
              linarith [Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hR_bound a]
        have hneg_err : -(t ^ 2 * C_err) ≤ t ^ 2 * ∑ a, (R a * E.weightedState a).trace.re := by
          have := (abs_le.mp hsum_err).1
          nlinarith [sq_nonneg t]
        linarith
      -- Deduce `L = 0`.
      have hL0 : L = 0 := by
        by_contra hLne
        let ε : ℝ := min (1 / 2) (|L| / C_err)
        have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (abs_pos.mpr hLne) hC_pos)
        have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
        have hε_C : ε * C_err ≤ |L| :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le).trans_eq
            (div_mul_cancel₀ _ hC_pos.ne')
        rcases lt_or_gt_of_ne hLne with hLneg | hLpos
        · have hq := hquad (-ε) (by rw [abs_neg, abs_of_pos hε_pos]; exact hε_le1)
          rw [neg_sq] at hq
          rw [abs_of_neg hLneg] at hε_C
          nlinarith
        · have hq := hquad ε (by rw [abs_of_pos hε_pos]; exact hε_le1)
          rw [abs_of_pos hLpos] at hε_C
          nlinarith
      -- `L = -Re Tr((Y - Yᴴ)(Y - Yᴴ)ᴴ)`, hence `Y = Yᴴ`.
      have hL_eq : L = -((Y - Yᴴ) * (Y - Yᴴ)ᴴ).trace.re := by
        dsimp only [L, H]
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I,
          conjTranspose_sub, conjTranspose_conjTranspose]
        simp
      have hre0 : ((Y - Yᴴ) * (Y - Yᴴ)ᴴ).trace.re = 0 := by linarith
      have htr0 : ((Y - Yᴴ) * (Y - Yᴴ)ᴴ).trace = 0 := by
        have hpsd := Matrix.posSemidef_self_mul_conjTranspose (Y - Yᴴ)
        exact Complex.ext hre0 (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
      have htr0' : ((Y - Yᴴ)ᴴ * (Y - Yᴴ)).trace = 0 := by
        rw [Matrix.trace_mul_comm]; exact htr0
      have hdiff0 : Y - Yᴴ = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr0'
      exact (sub_eq_zero.mp hdiff0).symm
    refine ⟨hY_herm, ?_⟩
    -- Step 2: `Y ≥ E.weightedState b` via exact rank-1 POVM perturbations.
    intro b
    have hD_herm : (Y - E.weightedState b).IsHermitian :=
      hY_herm.sub (E.posSemidef_weightedState b).isHermitian
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hD_herm, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
        rw [re_star_dotProduct_self]
        by_contra hle
        push Not at hle
        have hsum0 : ∑ i, ‖v i‖ ^ 2 = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        apply hv
        ext i
        have hi : ‖v i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      let r : ℝ := Real.sqrt (star v ⬝ᵥ v).re
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
      let u : ι → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
      have hu_norm : star u ⬝ᵥ u = 1 := by
        have him : (star v ⬝ᵥ v).im = 0 := by
          rw [dotProduct, Complex.im_sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            Complex.ofReal_im]
        have hv_eq : star v ⬝ᵥ v = ((r ^ 2 : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [r, Real.sq_sqrt hnorm_pos.le]
          · rw [him, Complex.ofReal_im]
        dsimp only [u]
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal, hv_eq]
        push_cast
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        field_simp [hr_ne]
      let P : Matrix ι ι ℂ := vecMulVec u (star u)
      have hP_psd : P.PosSemidef := posSemidef_vecMulVec_self_star u
      have hP_mul : P * P = P := by
        ext i j
        simp only [P, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
        have hsum : ∑ k : ι, u i * star (u k) * (u k * star (u j)) =
            u i * (star u ⬝ᵥ u) * star (u j) := by
          rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.star_apply]; ring
        rw [hsum, hu_norm, mul_one]
      have htr_P : ∀ (A : Matrix ι ι ℂ), (P * A).trace = star u ⬝ᵥ (A *ᵥ u) := by
        intro A
        rw [Matrix.trace_mul_comm]
        simp only [P, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
      have hquad_u : (P * E.weightedState b).trace.re ≤ (P * Y).trace.re := by
        let D : ℝ := ∑ a, (P * M.effect a * P * E.weightedState a).trace.re
        have hstep : ∀ t : ℝ, 0 < t → t < 1 →
            t * ((P * E.weightedState b).trace.re - (P * Y).trace.re) +
              (1 - Real.sqrt (1 - t)) ^ 2 * (D - (P * Y).trace.re) ≤ 0 := by
          intro t ht0 ht1
          let c : ℝ := 1 - Real.sqrt (1 - t)
          have hc_id : 2 * c - c ^ 2 = t := by
            have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
            dsimp only [c]; nlinarith
          let S : Matrix ι ι ℂ := 1 - (c : ℂ) • P
          have hS_herm : Sᴴ = S := by
            rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hP_psd.isHermitian.eq,
              Complex.star_def, Complex.conj_ofReal]
          have hS_sq : S * S = 1 - (t : ℂ) • P := by
            simp only [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_smul, hP_mul]
            have hcoef : (c : ℂ) + (c : ℂ) - (c : ℂ) * (c : ℂ) = (t : ℂ) := by
              have : (2 * c - c ^ 2 : ℝ) = t := hc_id
              exact_mod_cast (by linarith : c + c - c * c = t)
            ext i j
            simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
            linear_combination -P i j * hcoef
          let N : POVM α ι :=
            { effect := fun a ↦ S * M.effect a * S + if a = b then (t : ℂ) • P else 0
              posSemidef := fun a ↦ by
                have h1 : (S * M.effect a * S).PosSemidef := by
                  have heq : S * M.effect a * S = S * M.effect a * Sᴴ := by rw [hS_herm]
                  rw [heq]
                  exact (M.posSemidef a).mul_mul_conjTranspose_same S
                split_ifs
                · have htP : ((t : ℂ) • P).PosSemidef := by
                    have h : (t : ℂ) • P = t • P := by ext i j; simp [Complex.real_smul]
                    rw [h]
                    exact hP_psd.smul ht0.le
                  exact h1.add htP
                · simpa using h1
              sum_effect := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, M.sum_effect,
                  Matrix.mul_one, hS_sq]
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_add_cancel] }
          have hle := hmax N
          have hdiff : E.successProb N - E.successProb M =
              t * (P * E.weightedState b).trace.re - 2 * c * (P * Y).trace.re + c ^ 2 * D := by
            rw [E.successProb_eq_sum_re_trace, E.successProb_eq_sum_re_trace,
              ← Finset.sum_sub_distrib]
            have hterm : ∀ a, (N.effect a * E.weightedState a).trace.re -
                (M.effect a * E.weightedState a).trace.re =
                (if a = b then t * (P * E.weightedState b).trace.re else 0) -
                c * ((P * M.effect a + M.effect a * P) * E.weightedState a).trace.re +
                c ^ 2 * (P * M.effect a * P * E.weightedState a).trace.re := by
              intro a
              have hSMS : S * M.effect a * S - M.effect a =
                  -(c : ℂ) • (P * M.effect a + M.effect a * P) +
                    ((c ^ 2 : ℝ) : ℂ) • (P * M.effect a * P) := by
                simp only [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                  Matrix.smul_mul, Matrix.mul_smul, smul_add, neg_smul]
                ext i j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
                  smul_eq_mul, Complex.ofReal_pow]
                ring
              have hN_sub : N.effect a - M.effect a =
                  (if a = b then (t : ℂ) • P else 0) + (S * M.effect a * S - M.effect a) := by
                dsimp only [N]; abel
              rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul, hN_sub, Matrix.add_mul,
                Matrix.trace_add, Complex.add_re, hSMS, Matrix.add_mul, Matrix.trace_add,
                Complex.add_re]
              have h1 : ((if a = b then (t : ℂ) • P else 0) * E.weightedState a).trace.re =
                  if a = b then t * (P * E.weightedState b).trace.re else 0 := by
                split_ifs with hab
                · subst hab
                  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
                    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                · simp
              have h2 : ((-(c : ℂ) • (P * M.effect a + M.effect a * P)) *
                  E.weightedState a).trace.re =
                  -c * ((P * M.effect a + M.effect a * P) * E.weightedState a).trace.re := by
                rw [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_smul,
                  smul_eq_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                  zero_mul, sub_zero]
                ring
              have h3 : ((((c ^ 2 : ℝ) : ℂ) • (P * M.effect a * P)) *
                  E.weightedState a).trace.re =
                  c ^ 2 * (P * M.effect a * P * E.weightedState a).trace.re := by
                rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
                  Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              rw [h1, h2, h3]; ring
            rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib,
              Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hmid : ∑ a, ((P * M.effect a + M.effect a * P) * E.weightedState a).trace.re =
                2 * (P * Y).trace.re := by
              have h1 : ∑ a, (P * M.effect a * E.weightedState a).trace.re = (P * Y).trace.re := by
                have hYconj : ∑ a, M.effect a * E.weightedState a = Y := by
                  have h1' : (∑ a, M.effect a * E.weightedState a) = Yᴴ := by
                    rw [conjTranspose_sum]
                    refine Finset.sum_congr rfl fun a _ ↦ by
                      rw [conjTranspose_mul, (M.posSemidef a).isHermitian.eq,
                        (E.posSemidef_weightedState a).isHermitian.eq]
                  rw [h1', hY_herm.eq]
                rw [← Complex.re_sum, ← Matrix.trace_sum]
                have hsum : ∑ a, P * M.effect a * E.weightedState a = P * Y := by
                  rw [← hYconj, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun a _ ↦ Matrix.mul_assoc _ _ _
                rw [hsum]
              have h2 : ∑ a, (M.effect a * P * E.weightedState a).trace.re = (P * Y).trace.re := by
                rw [← Complex.re_sum, ← Matrix.trace_sum]
                have hsum : ∑ a, (M.effect a * P * E.weightedState a).trace = (P * Y).trace := by
                  rw [Matrix.mul_sum, Matrix.trace_sum]
                  refine Finset.sum_congr rfl fun a _ ↦ by
                    calc
                      (M.effect a * P * E.weightedState a).trace
                          = (E.weightedState a * (M.effect a * P)).trace :=
                            Matrix.trace_mul_comm _ _
                      _ = ((E.weightedState a * M.effect a) * P).trace := by rw [Matrix.mul_assoc]
                      _ = (P * (E.weightedState a * M.effect a)).trace := Matrix.trace_mul_comm _ _
                rw [Matrix.trace_sum, hsum]
              have hadd : ∑ a, ((P * M.effect a + M.effect a * P) * E.weightedState a).trace.re =
                  (∑ a, (P * M.effect a * E.weightedState a).trace.re) +
                    (∑ a, (M.effect a * P * E.weightedState a).trace.re) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a _ ↦ by
                  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
              rw [hadd, h1, h2]; ring
            rw [hmid]; dsimp only [D]; ring
          have h2c : 2 * c = t + c ^ 2 := by linarith
          have h2cY : 2 * c * (P * Y).trace.re = (t + c ^ 2) * (P * Y).trace.re := by rw [h2c]
          change t * ((P * E.weightedState b).trace.re - (P * Y).trace.re) +
            c ^ 2 * (D - (P * Y).trace.re) ≤ 0
          linarith
        by_contra hlt
        push Not at hlt
        let gap := (P * E.weightedState b).trace.re - (P * Y).trace.re
        have hgap : 0 < gap := sub_pos.mpr hlt
        let B := |D - (P * Y).trace.re| + 1
        have hB : 0 < B := by positivity
        let t := min (1 / 2) (gap / (2 * B))
        have ht0 : 0 < t := lt_min (by norm_num) (div_pos hgap (by positivity))
        have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have hle := hstep t ht0 ht1
        have hc_nn : 0 ≤ 1 - Real.sqrt (1 - t) := by
          have : Real.sqrt (1 - t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
          linarith
        have hc_le_t : 1 - Real.sqrt (1 - t) ≤ t := by
          have hsq : (1 - t) ^ 2 ≤ 1 - t := by nlinarith
          have : 1 - t ≤ Real.sqrt (1 - t) := (Real.le_sqrt (by linarith) (by linarith)).mpr hsq
          linarith
        have hc2_le : (1 - Real.sqrt (1 - t)) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ hc_nn hc_le_t 2
        have htB : t * B ≤ gap / 2 := by
          have h1 : t ≤ gap / (2 * B) := min_le_right _ _
          have h2 := mul_le_mul_of_nonneg_right h1 hB.le
          have h3 : gap / (2 * B) * B = gap / 2 := by field_simp [hB.ne']
          linarith
        have hD_lower : -(t ^ 2 * B) ≤ (1 - Real.sqrt (1 - t)) ^ 2 * (D - (P * Y).trace.re) := by
          have h1 : -B ≤ D - (P * Y).trace.re := by
            have := (abs_le.mp (le_rfl : |D - (P * Y).trace.re| ≤ |D - (P * Y).trace.re|)).1
            dsimp only [B]; linarith
          have h2 : -(1 - Real.sqrt (1 - t)) ^ 2 * B ≤
              (1 - Real.sqrt (1 - t)) ^ 2 * (D - (P * Y).trace.re) := by
            nlinarith [sq_nonneg (1 - Real.sqrt (1 - t))]
          nlinarith
        nlinarith
      have hre_u : 0 ≤ (star u ⬝ᵥ ((Y - E.weightedState b) *ᵥ u)).re := by
        have hsub : (P * (Y - E.weightedState b)).trace.re =
            (P * Y).trace.re - (P * E.weightedState b).trace.re := by
          rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
        rw [← htr_P, hsub]
        linarith
      have him_v : (star v ⬝ᵥ ((Y - E.weightedState b) *ᵥ v)).im = 0 := by
        have hconj : star (star v ⬝ᵥ ((Y - E.weightedState b) *ᵥ v)) =
            star v ⬝ᵥ ((Y - E.weightedState b) *ᵥ v) := by
          calc
            star (star v ⬝ᵥ ((Y - E.weightedState b) *ᵥ v))
                = star ((Y - E.weightedState b) *ᵥ v) ⬝ᵥ v := by
                  simp [dotProduct, mul_comm]
            _ = (star v ᵥ* (Y - E.weightedState b)ᴴ) ⬝ᵥ v := by
                  rw [star_mulVec]
            _ = star v ⬝ᵥ ((Y - E.weightedState b)ᴴ *ᵥ v) := (dotProduct_mulVec _ _ _).symm
            _ = star v ⬝ᵥ ((Y - E.weightedState b) *ᵥ v) := by rw [hD_herm.eq]
        have him := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      have hscale : star u ⬝ᵥ ((Y - E.weightedState b) *ᵥ u) =
          (((r⁻¹ ^ 2 : ℝ) : ℂ)) * (star v ⬝ᵥ ((Y - E.weightedState b) *ᵥ v)) := by
        dsimp only [u]
        rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      have hre_v : 0 ≤ (star v ⬝ᵥ ((Y - E.weightedState b) *ᵥ v)).re := by
        rw [hscale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          at hre_u
        have hinv_pos : 0 < r⁻¹ ^ 2 := by positivity
        nlinarith
      exact Complex.nonneg_iff.mpr ⟨hre_v, him_v.symm⟩
  · intro ⟨_, hdom⟩
    apply le_antisymm (E.successProb_le_optSuccessProb M)
    refine E.optSuccessProb_le_of_forall fun N ↦ ?_
    rw [E.successProb_eq_sum_re_trace, ← hY_tr]
    have hsum : Y.trace.re = ∑ b, (N.effect b * Y).trace.re := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, N.sum_effect, Matrix.one_mul]
    rw [hsum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hnn : 0 ≤ (N.effect b * (Y - E.weightedState b)).trace.re :=
      (Complex.nonneg_iff.mp ((N.posSemidef b).trace_mul_nonneg (hdom b))).1
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
    linarith

end HYKL

end Papers.arxiv_2603_05452
