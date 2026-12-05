module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, Damjana Kokol Bukovšek,
   Nik Stopar, "On diagonal sections of Markov products of copulas", arXiv:2610.13846,
   https://arxiv.org/abs/2610.13846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diananda
public import PaperLib.Probability.Copula.MarkovProduct
public import Papers.arxiv_2610_13846.Matrices
public import Papers.arxiv_2610_13846.OrdinalSum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Properties of the $\Psi$ Transformation and Checkerboard Range Characterization

This module formalizes Section 4 (`\label{sec:properties}`,
`Diagonal_sections_of_Markov_products.tex:318-510`) of `arXiv:2610.13846` (*On diagonal sections
of Markov products of copulas* by Roman Drnovšek, Damjana Kokol Bukovšek, and Nik Stopar),
complementing Proposition `\ref{prop:ordinal}` in `Papers.arxiv_2610_13846.OrdinalSum`.

## Main declarations

* `Papers.arxiv_2610_13846.psi_survival`: Lemma `\ref{lem:psi_hat}` showing that `Ψ` commutes
  with taking survival copulas (`C.survival.psi = C.psi.survival`).
* `Papers.arxiv_2610_13846.valMatrix_psi_posSemidef`,
  `Papers.arxiv_2610_13846.valMatrix_posSemidef_of_eq_psi`,
  `Papers.arxiv_2610_13846.massMatrix_posSemidef_of_eq_psi`,
  `Papers.arxiv_2610_13846.densityMatrix_posSemidef_of_eq_psi`,
  `Papers.arxiv_2610_13846.checkerboard_matrices_posSemidef_of_eq_psi`: Theorem `\ref{thm:psd}`
  and Figure `\ref{fig:results}` `(P2)`, proving that `S_A`, `M_A`, and `G_A` are positive
  semidefinite for any symmetric-mesh checkerboard copula `A = Ψ(C)`.
* `Papers.arxiv_2610_13846.psi_apply_of_isCheckerboardOn`,
  `Papers.arxiv_2610_13846.isCheckerboardOn_psi`,
  `Papers.arxiv_2610_13846.densityMatrix_psi`,
  `Papers.arxiv_2610_13846.densityMatrix_psi_isCompletelyPositiveMatrix`,
  `Papers.arxiv_2610_13846.massMatrix_psi_isCompletelyPositiveMatrix`,
  `Papers.arxiv_2610_13846.checkerboard_psi_isCompletelyPositive`: Theorem `\ref{thm:cb_cp}` and
  `\eqref{eq:G_psi}`, proving that `Ψ(A₁)` is a symmetric-mesh checkerboard copula with completely
  positive mass and density matrices satisfying `G_{Ψ(A₁)} = G_{A₁}ᵀ * D_P * G_{A₁}`.
* `Papers.arxiv_2610_13846.exists_checkerboard_psi_of_isCompletelyPositiveMatrix`,
  `Papers.arxiv_2610_13846.isCheckerboardOn_eq_psi_checkerboard_iff_cp`,
  `Papers.arxiv_2610_13846.isCheckerboardOn_eq_psi_any_checkerboard_iff_cp`:
  Theorem `\ref{thm:cp-psi}` and Figure `\ref{fig:results}` `(P1)` characterizing when a
  checkerboard copula equals `Ψ(A₁)` for a checkerboard copula `A₁`.
* `Papers.arxiv_2610_13846.checkerboardExtend_mem_range_psi`,
  `Papers.arxiv_2610_13846.exists_psi_of_isCheckerboardOn_eq_pts`: Proposition `\ref{prop:3.6}`
  showing that symmetric checkerboard approximations of copulas in the range of `Ψ` remain in the
  range of `Ψ`.

## Source correspondence

* Lemma `\ref{lem:psi_hat}` (`Diagonal_sections_of_Markov_products.tex:322-338`):
  `psi_survival`.
* Proposition `\ref{prop:ordinal}` (`Diagonal_sections_of_Markov_products.tex:340-380`):
  formalized as `Papers.arxiv_2610_13846.psi_ordinalSum` in
  `Papers.arxiv_2610_13846.OrdinalSum`.
* Theorem `\ref{thm:psd}` (`Diagonal_sections_of_Markov_products.tex:384-398`) and
  Figure `\ref{fig:results}` `(P2)` (`Diagonal_sections_of_Markov_products.tex:465-467`):
  `valMatrix_psi_posSemidef`, `valMatrix_posSemidef_of_eq_psi`,
  `massMatrix_posSemidef_of_eq_psi`, `densityMatrix_posSemidef_of_eq_psi`,
  `checkerboard_matrices_posSemidef_of_eq_psi`.
* Theorem `\ref{thm:cb_cp}` and `\eqref{eq:G_psi}`
  (`Diagonal_sections_of_Markov_products.tex:400-426`):
  `psi_apply_of_isCheckerboardOn`, `isCheckerboardOn_psi`, `densityMatrix_psi`,
  `densityMatrix_psi_isCompletelyPositiveMatrix`, `massMatrix_psi_isCompletelyPositiveMatrix`,
  `checkerboard_psi_isCompletelyPositive`.
* Theorem `\ref{thm:cp-psi}` (`Diagonal_sections_of_Markov_products.tex:428-450`) and
  Figure `\ref{fig:results}` `(P1)` (`Diagonal_sections_of_Markov_products.tex:462-464`):
  `exists_checkerboard_psi_of_isCompletelyPositiveMatrix`,
  `isCheckerboardOn_eq_psi_checkerboard_iff_cp`,
  `isCheckerboardOn_eq_psi_any_checkerboard_iff_cp`.
* Proposition `\ref{prop:3.6}` (`Diagonal_sections_of_Markov_products.tex:485-510`):
  `checkerboardExtend_mem_range_psi`, `exists_psi_of_isCheckerboardOn_eq_pts`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2610_13846

private lemma monotone_cdf_left (C : Copula) (v : ℝ) : Monotone (fun s : ℝ ↦ C.cdf s v) := by
  intro s₁ s₂ hs
  dsimp only
  rw [Copula.cdf_def, Copula.cdf_def]
  exact C.mono_left (Set.monotone_projIcc zero_le_one hs) _

private lemma fin_sum_sub_univ {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  cases m with
  | zero => simp
  | succ k =>
    have huniv : (Finset.univ : Finset (Fin (k + 1))) = Finset.Iic (Fin.last k) := by
      ext i; simp [Fin.le_last]
    rw [huniv, Fin.sum_Iic_sub]
    rfl

/-! ### 1. Compatibility of `Ψ` with Survival Copulas (`\ref{lem:psi_hat}`) -/

section Survival

private lemma firstPartial_survival_of_differentiableAt (C : Copula) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (u : unitInterval)
    (hd : DifferentiableAt ℝ (fun s : ℝ ↦ C.cdf s (unitInterval.symm u : ℝ)) (1 - t)) :
    C.survival.firstPartial t (u : ℝ) =
      1 - C.firstPartial (1 - t) (unitInterval.symm u : ℝ) := by
  have hev : (fun s : ℝ ↦ C.survival.cdf s (u : ℝ)) =ᶠ[𝓝 t]
      fun s ↦ s + (u : ℝ) - 1 + C.cdf (1 - s) (unitInterval.symm u : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have h1s01 : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [Copula.cdf_of_mem_Icc C.survival hs01 u.2, Copula.survival_apply,
      Copula.cdf_of_mem_Icc C h1s01 (unitInterval.symm u).2]
    rfl
  have hcomp : HasDerivAt (fun s : ℝ ↦ C.cdf (1 - s) (unitInterval.symm u : ℝ))
      (-C.firstPartial (1 - t) (unitInterval.symm u : ℝ)) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hderiv := hd.hasDerivAt.comp t hsub
    rw [Copula.firstPartial_apply]
    simpa [Function.comp_def, mul_neg_one] using hderiv
  have hlin : HasDerivAt (fun s : ℝ ↦ s + (u : ℝ) - 1) 1 t := by
    simpa using ((hasDerivAt_id t).add_const (u : ℝ)).sub_const (1 : ℝ)
  have htot : HasDerivAt (fun s : ℝ ↦ s + (u : ℝ) - 1 + C.cdf (1 - s) (unitInterval.symm u : ℝ))
      (1 - C.firstPartial (1 - t) (unitInterval.symm u : ℝ)) t := by
    simpa [sub_eq_add_neg] using hlin.fun_add hcomp
  rw [Copula.firstPartial_apply]
  exact (htot.congr_of_eventuallyEq hev).deriv

private lemma ae_differentiableAt_sub_one (C : Copula) (v : ℝ) :
    ∀ᵐ t ∂volume, DifferentiableAt ℝ (fun s : ℝ ↦ C.cdf s v) (1 - t) := by
  have hae : ∀ᵐ x ∂volume, DifferentiableAt ℝ (fun s : ℝ ↦ C.cdf s v) x :=
    (monotone_cdf_left C v).ae_differentiableAt
  exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).quasiMeasurePreserving.ae hae

/-- **Lemma `\ref{lem:psi_hat}`**: the transformation `Ψ(C) = C^⊤ * C` commutes with taking
survival copulas: `Ψ(C.survival) = Ψ(C).survival`. -/
theorem psi_survival (C : Copula) : C.survival.psi = C.psi.survival := by
  ext u v
  rw [Copula.psi_apply, Copula.survival_apply, Copula.psi_apply]
  have hae_u := ae_differentiableAt_sub_one C (unitInterval.symm u : ℝ)
  have hae_v := ae_differentiableAt_sub_one C (unitInterval.symm v : ℝ)
  have hae_prod : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      C.survival.firstPartial t (u : ℝ) * C.survival.firstPartial t (v : ℝ) =
        (1 - C.firstPartial (1 - t) (unitInterval.symm u : ℝ)) *
          (1 - C.firstPartial (1 - t) (unitInterval.symm v : ℝ)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_u, hae_v] with t htu htv ht_mem
    rw [firstPartial_survival_of_differentiableAt C ht_mem u htu,
      firstPartial_survival_of_differentiableAt C ht_mem v htv]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae_prod,
    ← intervalIntegral.integral_of_le zero_le_one]
  let f : ℝ → ℝ := fun s ↦
    (1 - C.firstPartial s (unitInterval.symm u : ℝ)) *
      (1 - C.firstPartial s (unitInterval.symm v : ℝ))
  change (∫ t in (0 : ℝ)..1, f (1 - t)) = _
  rw [intervalIntegral.integral_comp_sub_left f 1, sub_self, sub_zero]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hu_int : IntervalIntegrable (fun s : ℝ ↦ C.firstPartial s (unitInterval.symm u : ℝ))
      volume 0 1 := C.intervalIntegrable_firstPartial 0 1 _
  have hv_int : IntervalIntegrable (fun s : ℝ ↦ C.firstPartial s (unitInterval.symm v : ℝ))
      volume 0 1 := C.intervalIntegrable_firstPartial 0 1 _
  have huv_int : IntervalIntegrable (fun s : ℝ ↦
      C.firstPartial s (unitInterval.symm u : ℝ) * C.firstPartial s (unitInterval.symm v : ℝ))
      volume 0 1 := C.intervalIntegrable_firstPartial_mul C 0 1 _ _
  have hexp : f = fun s ↦
      1 - C.firstPartial s (unitInterval.symm v : ℝ) -
        C.firstPartial s (unitInterval.symm u : ℝ) +
        C.firstPartial s (unitInterval.symm u : ℝ) *
          C.firstPartial s (unitInterval.symm v : ℝ) := by
    ext s; dsimp only [f]; ring
  rw [hexp, intervalIntegral.integral_add ((h1.sub hv_int).sub hu_int) huv_int,
    intervalIntegral.integral_sub (h1.sub hv_int) hu_int,
    intervalIntegral.integral_sub h1 hv_int, intervalIntegral.integral_const, sub_zero, one_smul,
    C.intervalIntegral_firstPartial_eq_sub 0 1 _, C.intervalIntegral_firstPartial_eq_sub 0 1 _,
    C.cdf_of_one_le_left le_rfl, C.cdf_of_nonpos_left le_rfl,
    C.cdf_of_one_le_left le_rfl, C.cdf_of_nonpos_left le_rfl, sub_zero, sub_zero,
    Set.projIcc_val, Set.projIcc_val, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
  ring

end Survival

/-! ### 2. Positive Semidefiniteness of Associated Matrices (`\ref{thm:psd}`) -/

section PositiveSemidefinite

private lemma posSemidef_transpose_mul_mul_same {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (B : Matrix (Fin m) (Fin n) ℝ) : (Bᵀ * A * B).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same B

/-- For any copula `C` and symmetric strict partition `P`, the value matrix `valMatrix C.psi P P`
is positive semidefinite. -/
theorem valMatrix_psi_posSemidef (C : Copula) {n : ℕ} (P : StrictUnitPartition n) :
    (valMatrix C.psi P P).PosSemidef := by
  have hsym : (valMatrix C.psi P P).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    rw [Matrix.transpose_apply, valMatrix_apply, valMatrix_apply,
      (Copula.isSymmetric_iff.mp (Copula.isSymmetric_psi C)) (P.pts j.succ) (P.pts i.succ)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, valMatrix_apply, Copula.psi_apply]
  have hterm (i j : Fin n) :
      x i * (x j * ∫ t in (0 : ℝ)..1,
        C.firstPartial t (P.pts i.succ : ℝ) * C.firstPartial t (P.pts j.succ : ℝ)) =
      ∫ t in (0 : ℝ)..1,
        (x i * C.firstPartial t (P.pts i.succ : ℝ)) *
          (x j * C.firstPartial t (P.pts j.succ : ℝ)) := by
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  have hquad :
      (∑ i : Fin n, x i * ∑ j : Fin n,
          (∫ t in (0 : ℝ)..1,
            C.firstPartial t (P.pts i.succ : ℝ) * C.firstPartial t (P.pts j.succ : ℝ)) * x j) =
        ∫ t in (0 : ℝ)..1, (∑ i : Fin n, x i * C.firstPartial t (P.pts i.succ : ℝ)) ^ 2 := by
    have h1 :
        (∑ i : Fin n, x i * ∑ j : Fin n,
          (∫ t in (0 : ℝ)..1,
            C.firstPartial t (P.pts i.succ : ℝ) * C.firstPartial t (P.pts j.succ : ℝ)) * x j) =
          ∑ i : Fin n, ∑ j : Fin n, ∫ t in (0 : ℝ)..1,
            (x i * C.firstPartial t (P.pts i.succ : ℝ)) *
              (x j * C.firstPartial t (P.pts j.succ : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm _ (x j), hterm i j]
    have hint_ij (i j : Fin n) : IntervalIntegrable (fun t : ℝ ↦
        (x i * C.firstPartial t (P.pts i.succ : ℝ)) *
          (x j * C.firstPartial t (P.pts j.succ : ℝ))) volume 0 1 := by
      have heq : (fun t : ℝ ↦ (x i * C.firstPartial t (P.pts i.succ : ℝ)) *
          (x j * C.firstPartial t (P.pts j.succ : ℝ))) =
          fun t ↦ (x i * x j) *
            (C.firstPartial t (P.pts i.succ : ℝ) * C.firstPartial t (P.pts j.succ : ℝ)) := by
        ext t; ring
      rw [heq]
      exact (C.intervalIntegrable_firstPartial_mul C 0 1 _ _).const_mul (x i * x j)
    have hint_i (i : Fin n) : IntervalIntegrable (fun t : ℝ ↦
        ∑ j : Fin n, (x i * C.firstPartial t (P.pts i.succ : ℝ)) *
          (x j * C.firstPartial t (P.pts j.succ : ℝ))) volume 0 1 := by
      have heq : (fun t : ℝ ↦ ∑ j : Fin n, (x i * C.firstPartial t (P.pts i.succ : ℝ)) *
          (x j * C.firstPartial t (P.pts j.succ : ℝ))) =
          ∑ j : Fin n, fun t : ℝ ↦ (x i * C.firstPartial t (P.pts i.succ : ℝ)) *
            (x j * C.firstPartial t (P.pts j.succ : ℝ)) :=
        funext fun t ↦ by simp only [Finset.sum_apply]
      rw [heq]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j
    rw [h1]
    simp_rw [← intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij _ j]
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
    congr 1; ext t
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hquad]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- If `A = Ψ(C)` on a symmetric mesh `P × P`, its value matrix `valMatrix A P P` is positive
semidefinite. -/
theorem valMatrix_posSemidef_of_eq_psi {A C : Copula} {n : ℕ} (P : StrictUnitPartition n)
    (hC : A = C.psi) : (valMatrix A P P).PosSemidef := by
  subst hC
  exact valMatrix_psi_posSemidef C P

/-- If `A = Ψ(C)` on a symmetric mesh `P × P`, its mass matrix `massMatrix A P P` is positive
semidefinite. -/
theorem massMatrix_posSemidef_of_eq_psi {A C : Copula} {n : ℕ} (P : StrictUnitPartition n)
    (hC : A = C.psi) : (massMatrix A P P).PosSemidef := by
  rw [massMatrix_eq_JMat_transpose_mul_valMatrix_mul_JMat A P P]
  exact posSemidef_transpose_mul_mul_same (valMatrix_posSemidef_of_eq_psi P hC) (JMat n)

/-- If `A` is a checkerboard copula on `P × P` with `A = Ψ(C)`, its density matrix
`densityMatrix A P P` is positive semidefinite. -/
theorem densityMatrix_posSemidef_of_eq_psi {A C : Copula} {n : ℕ} {P : StrictUnitPartition n}
    (hA : IsCheckerboardOn A P P) (hC : A = C.psi) : (densityMatrix A P P).PosSemidef := by
  have h : densityMatrix A P P =
      (diagInvPieceMat P)ᵀ * massMatrix A P P * diagInvPieceMat P := by
    rw [densityMatrix_eq_diagInvPieceMat_mul_massMatrix hA, diagInvPieceMat_transpose]
  rw [h]
  exact posSemidef_transpose_mul_mul_same (massMatrix_posSemidef_of_eq_psi P hC)
    (diagInvPieceMat P)

/-- **Theorem `\ref{thm:psd}`** and **Figure `\ref{fig:results}` `(P2)`**: if `A` is a
checkerboard copula on a symmetric mesh `P × P` with `A = Ψ(C)` for some copula `C`, then its
value matrix, mass matrix, and density matrix are all positive semidefinite. -/
theorem checkerboard_matrices_posSemidef_of_eq_psi {A C : Copula} {n : ℕ}
    {P : StrictUnitPartition n} (hA : IsCheckerboardOn A P P) (hC : A = C.psi) :
    (valMatrix A P P).PosSemidef ∧ (massMatrix A P P).PosSemidef ∧
      (densityMatrix A P P).PosSemidef :=
  ⟨valMatrix_posSemidef_of_eq_psi P hC, massMatrix_posSemidef_of_eq_psi P hC,
    densityMatrix_posSemidef_of_eq_psi hA hC⟩

end PositiveSemidefinite

/-! ### 3. Complete Positivity of `Ψ(A₁)` for Checkerboard `A₁` (`\ref{thm:cb_cp}`) -/

section CheckerboardPsi

/-- Explicit cellwise mass expansion of `A₁.psi u v` for a checkerboard copula `A₁` on `P × Q`.
-/
theorem psi_apply_of_isCheckerboardOn {A₁ : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA₁ : IsCheckerboardOn A₁ P Q) (u v : unitInterval) :
    A₁.psi u v =
      ∑ i : Fin n, ∑ j : Fin n,
        (((densityMatrix A₁ P Q)ᵀ * diagPieceMat P * densityMatrix A₁ P Q) i j *
          Q.pieceLen i * Q.pieceLen j) *
          (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ) := by
  rw [Copula.psi_apply]
  let G₁ : Matrix (Fin m) (Fin n) ℝ := densityMatrix A₁ P Q
  let a : ℕ → ℝ := fun r ↦ if h : r ≤ m then (P.pts ⟨r, Nat.lt_succ_of_le h⟩ : ℝ) else 1
  have ha0 : a 0 = 0 := by
    simp only [a, Nat.zero_le, ↓reduceDIte]
    change (P.pts 0 : ℝ) = 0
    simp
  have ham : a m = 1 := by
    simp only [a, le_rfl, ↓reduceDIte]
    change (P.pts (Fin.last m) : ℝ) = 1
    simp
  have hint_sub (k : ℕ) (hk : k < m) :
      IntervalIntegrable (fun t : ℝ ↦ A₁.firstPartial t u * A₁.firstPartial t v)
        volume (a k) (a (k + 1)) :=
    A₁.intervalIntegrable_firstPartial_mul A₁ (a k) (a (k + 1)) u v
  have hsplit : (∫ t in (0 : ℝ)..1, A₁.firstPartial t u * A₁.firstPartial t v) =
      ∑ k : Fin m, ∫ t in (P.pts k.castSucc : ℝ)..(P.pts k.succ : ℝ),
        A₁.firstPartial t u * A₁.firstPartial t v := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint_sub
    rw [ha0, ham] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : k.1 ≤ m := k.isLt.le
    have hk1 : k.1 + 1 ≤ m := k.isLt
    have hak0 : a k.1 = (P.pts k.castSucc : ℝ) := by
      simp only [a, hk0, ↓reduceDIte]; rfl
    have hak1 : a (k.1 + 1) = (P.pts k.succ : ℝ) := by
      simp only [a, hk1, ↓reduceDIte]; rfl
    rw [hak0, hak1]
  have hpiece (k : Fin m) :
      (∫ t in (P.pts k.castSucc : ℝ)..(P.pts k.succ : ℝ),
        A₁.firstPartial t u * A₁.firstPartial t v) =
        P.pieceLen k *
          ((∑ i : Fin n, G₁ k i * Q.pieceLen i * (Q.cellCov i u : ℝ)) *
            (∑ j : Fin n, G₁ k j * Q.pieceLen j * (Q.cellCov j v : ℝ))) := by
    let c : ℝ :=
      (∑ i : Fin n, G₁ k i * Q.pieceLen i * (Q.cellCov i u : ℝ)) *
        (∑ j : Fin n, G₁ k j * Q.pieceLen j * (Q.cellCov j v : ℝ))
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (P.pts k.castSucc : ℝ) (P.pts k.succ : ℝ)),
        A₁.firstPartial t u * A₁.firstPartial t v = c := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [checkerboard_firstPartial_eq_sum hA₁ ht u, checkerboard_firstPartial_eq_sum hA₁ ht v]
    have hle : (P.pts k.castSucc : ℝ) ≤ P.pts k.succ := P.pts_castSucc_le_pts_succ k
    rw [intervalIntegral.integral_of_le hle, integral_congr_ae hae, setIntegral_const,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul,
      UnitPartition.pieceLen_apply]
  rw [hsplit]
  simp_rw [hpiece]
  have hgram (i j : Fin n) :
      ((densityMatrix A₁ P Q)ᵀ * diagPieceMat P * densityMatrix A₁ P Q) i j =
        ∑ k : Fin m, G₁ k i * P.pieceLen k * G₁ k j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [G₁]
    rw [diagPieceMat_def, Matrix.mul_diagonal, Matrix.transpose_apply]
  have halg :
      (∑ k : Fin m, P.pieceLen k *
        ((∑ i : Fin n, G₁ k i * Q.pieceLen i * (Q.cellCov i u : ℝ)) *
          (∑ j : Fin n, G₁ k j * Q.pieceLen j * (Q.cellCov j v : ℝ)))) =
      ∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin m, G₁ k i * P.pieceLen k * G₁ k j) * Q.pieceLen i * Q.pieceLen j *
          (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ) := by
    calc (∑ k : Fin m, P.pieceLen k *
          ((∑ i : Fin n, G₁ k i * Q.pieceLen i * (Q.cellCov i u : ℝ)) *
            (∑ j : Fin n, G₁ k j * Q.pieceLen j * (Q.cellCov j v : ℝ))))
        = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            (G₁ k i * P.pieceLen k * G₁ k j) * Q.pieceLen i * Q.pieceLen j *
              (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m,
            (G₁ k i * P.pieceLen k * G₁ k j) * Q.pieceLen i * Q.pieceLen j *
              (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (∑ k : Fin m, G₁ k i * P.pieceLen k * G₁ k j) * Q.pieceLen i * Q.pieceLen j *
              (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [← Finset.sum_mul]
  refine halg.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← hgram i j]

private lemma exists_checkerboard_psi_witness {A₁ : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA₁ : IsCheckerboardOn A₁ P Q) :
    ∃ B : Copula, IsCheckerboardOn B Q Q ∧ B = A₁.psi ∧
      densityMatrix B Q Q = (densityMatrix A₁ P Q)ᵀ * diagPieceMat P * densityMatrix A₁ P Q := by
  let G₁ : Matrix (Fin m) (Fin n) ℝ := densityMatrix A₁ P Q
  let G' : Matrix (Fin n) (Fin n) ℝ := G₁ᵀ * diagPieceMat P * G₁
  obtain ⟨hG₁_nn, hG₁_row, hG₁_col⟩ := (isDensityMatrix_iff P Q G₁).mp ⟨A₁, hA₁, rfl⟩
  have hG'_nn (i j : Fin n) : 0 ≤ G' i j := by
    dsimp only [G']
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [diagPieceMat_def, Matrix.mul_diagonal, Matrix.transpose_apply]
    exact mul_nonneg (mul_nonneg (hG₁_nn k i) (P.pieceLen_pos k).le) (hG₁_nn k j)
  have hG'_row : G' *ᵥ pieceVec Q = onesVec n := by
    dsimp only [G']
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hG₁_row,
      diagPieceMat_mulVec_onesVec, hG₁_col]
  have hG'_symm : G'ᵀ = G' := by
    dsimp only [G']
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      diagPieceMat_transpose, Matrix.mul_assoc]
  have hG'_col : G'ᵀ *ᵥ pieceVec Q = onesVec n := by
    rw [hG'_symm, hG'_row]
  obtain ⟨B, hB, hGB⟩ := (isDensityMatrix_iff Q Q G').mpr ⟨hG'_nn, hG'_row, hG'_col⟩
  have hB_eq : B = A₁.psi := by
    ext u v
    rw [hB.apply_eq_sum, psi_apply_of_isCheckerboardOn hA₁ u v]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hM := congrFun₂ (massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat hB) i j
    rw [massMatrix_apply, hGB, diagPieceMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul] at hM
    rw [hM]
    dsimp only [G', G₁]
    ring
  exact ⟨B, hB, hB_eq, hGB⟩

/-- If `A₁` is a checkerboard copula on `P × Q`, then `A₁.psi` is a checkerboard copula on the
symmetric mesh `Q × Q`. -/
theorem isCheckerboardOn_psi {A₁ : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA₁ : IsCheckerboardOn A₁ P Q) :
    IsCheckerboardOn A₁.psi Q Q := by
  obtain ⟨B, hB, rfl, _⟩ := exists_checkerboard_psi_witness hA₁
  exact hB

/-- **Equation `\eqref{eq:G_psi}`**: for a checkerboard copula `A₁` on `P × Q`, the density
matrix of `A₁.psi` on `Q × Q` equals
`(densityMatrix A₁ P Q)ᵀ * diagPieceMat P * densityMatrix A₁ P Q`. -/
theorem densityMatrix_psi {A₁ : Copula} {m n : ℕ} {P : StrictUnitPartition m}
    {Q : StrictUnitPartition n} (hA₁ : IsCheckerboardOn A₁ P Q) :
    densityMatrix A₁.psi Q Q =
      (densityMatrix A₁ P Q)ᵀ * diagPieceMat P * densityMatrix A₁ P Q := by
  obtain ⟨B, _, rfl, hG⟩ := exists_checkerboard_psi_witness hA₁
  exact hG

/-- The density matrix of `A₁.psi` on `Q × Q` is completely positive when `A₁` is checkerboard on
`P × Q`. -/
theorem densityMatrix_psi_isCompletelyPositiveMatrix {A₁ : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA₁ : IsCheckerboardOn A₁ P Q) :
    (densityMatrix A₁.psi Q Q).IsCompletelyPositiveMatrix := by
  rw [densityMatrix_psi hA₁, Matrix.isCompletelyPositiveMatrix_iff]
  let V : Matrix (Fin n) (Fin m) ℝ :=
    (densityMatrix A₁ P Q)ᵀ * Matrix.diagonal fun k ↦ Real.sqrt (P.pieceLen k)
  refine ⟨m, V, fun i k ↦ ?_, ?_⟩
  · dsimp only [V]
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    exact mul_nonneg (densityMatrix_nonneg_of_isCheckerboardOn hA₁ k i) (Real.sqrt_nonneg _)
  · ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply]
    dsimp only [V]
    simp_rw [diagPieceMat_def, Matrix.mul_diagonal, Matrix.transpose_apply]
    calc (densityMatrix A₁ P Q k i * P.pieceLen k) * densityMatrix A₁ P Q k j
        = densityMatrix A₁ P Q k i * (Real.sqrt (P.pieceLen k) * Real.sqrt (P.pieceLen k)) *
            densityMatrix A₁ P Q k j := by rw [Real.mul_self_sqrt (P.pieceLen_pos k).le]
      _ = (densityMatrix A₁ P Q k i * Real.sqrt (P.pieceLen k)) *
            (densityMatrix A₁ P Q k j * Real.sqrt (P.pieceLen k)) := by ring

/-- The mass matrix of `A₁.psi` on `Q × Q` is completely positive when `A₁` is checkerboard on
`P × Q`. -/
theorem massMatrix_psi_isCompletelyPositiveMatrix {A₁ : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA₁ : IsCheckerboardOn A₁ P Q) :
    (massMatrix A₁.psi Q Q).IsCompletelyPositiveMatrix := by
  obtain ⟨k, V, hV, hG⟩ := Matrix.isCompletelyPositiveMatrix_iff.mp
    (densityMatrix_psi_isCompletelyPositiveMatrix hA₁)
  rw [massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat (isCheckerboardOn_psi hA₁),
    hG, Matrix.isCompletelyPositiveMatrix_iff]
  refine ⟨k, diagPieceMat Q * V, fun i r ↦ ?_, ?_⟩
  · rw [diagPieceMat_def, Matrix.diagonal_mul]
    exact mul_nonneg (Q.pieceLen_pos i).le (hV i r)
  · rw [Matrix.transpose_mul, diagPieceMat_transpose]
    simp only [Matrix.mul_assoc]

/-- **Theorem `\ref{thm:cb_cp}`** and **Equation `\eqref{eq:G_psi}`**: if `A₁` is a checkerboard
copula on `P × Q`, then `A₁.psi` is a checkerboard copula on `Q × Q`, its mass and density
matrices are completely positive, and `G_{A₁.psi} = G_{A₁}ᵀ * D_P * G_{A₁}`. -/
theorem checkerboard_psi_isCompletelyPositive {A₁ : Copula} {m n : ℕ}
    {P : StrictUnitPartition m} {Q : StrictUnitPartition n} (hA₁ : IsCheckerboardOn A₁ P Q) :
    IsCheckerboardOn A₁.psi Q Q ∧
      (massMatrix A₁.psi Q Q).IsCompletelyPositiveMatrix ∧
      (densityMatrix A₁.psi Q Q).IsCompletelyPositiveMatrix ∧
      densityMatrix A₁.psi Q Q =
        (densityMatrix A₁ P Q)ᵀ * diagPieceMat P * densityMatrix A₁ P Q :=
  ⟨isCheckerboardOn_psi hA₁, massMatrix_psi_isCompletelyPositiveMatrix hA₁,
    densityMatrix_psi_isCompletelyPositiveMatrix hA₁, densityMatrix_psi hA₁⟩

end CheckerboardPsi

/-! ### 4. Converse Characterization and Summary (`\ref{thm:cp-psi}`, `\ref{fig:results}`) -/

section CompletelyPositiveConverse

/-- **Theorem `\ref{thm:cp-psi}`**: if `A` is a checkerboard copula on a symmetric mesh `Q × Q`
whose density matrix `densityMatrix A Q Q` is completely positive, then `A = A₁.psi` for some
strict partition `P` and checkerboard copula `A₁` on `P × Q`. -/
theorem exists_checkerboard_psi_of_isCompletelyPositiveMatrix {A : Copula} {n : ℕ}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A Q Q)
    (hcp : (densityMatrix A Q Q).IsCompletelyPositiveMatrix) :
    ∃ (m : ℕ) (P : StrictUnitPartition m) (A₁ : Copula),
      IsCheckerboardOn A₁ P Q ∧ A = A₁.psi := by
  classical
  let G_A : Matrix (Fin n) (Fin n) ℝ := densityMatrix A Q Q
  obtain ⟨_, hG_row, _⟩ := (isDensityMatrix_iff Q Q G_A).mp ⟨A, hA, rfl⟩
  obtain ⟨m₀, V, hV_nn, hV_eq⟩ := Matrix.isCompletelyPositiveMatrix_iff.mp hcp
  let H : Matrix (Fin m₀) (Fin n) ℝ := Vᵀ
  have hH_nn (k : Fin m₀) (j : Fin n) : 0 ≤ H k j := hV_nn j k
  have hH_eq : Hᵀ * H = G_A := by
    dsimp only [H]
    rw [Matrix.transpose_transpose, ← hV_eq]
  let S : Finset (Fin m₀) := Finset.univ.filter fun k : Fin m₀ ↦ ∃ l : Fin n, H k l ≠ 0
  let K : Type := ↥S
  have hK_ne : Nonempty K := by
    by_contra hK_empty
    rw [not_nonempty_iff] at hK_empty
    have hH_zero (k : Fin m₀) (j : Fin n) : H k j = 0 := by
      by_contra hne
      exact hK_empty.false ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, j, hne⟩⟩
    have hG_zero : G_A = 0 := by
      rw [← hH_eq]
      ext i j
      simp [Matrix.mul_apply, hH_zero]
    have hj0 : Fin n := ⟨0, Q.pos⟩
    have h1 := congrFun hG_row hj0
    rw [hG_zero, Matrix.zero_mulVec, Pi.zero_apply, onesVec_apply] at h1
    exact zero_ne_one h1
  let m : ℕ := Fintype.card K
  let e : K ≃ Fin m := Fintype.equivFin K
  let H' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun k j ↦ H (e.symm k).1 j
  have hH'_nn (k : Fin m) (j : Fin n) : 0 ≤ H' k j := hH_nn _ j
  have hH'_nz (k : Fin m) : ∃ j : Fin n, H' k j ≠ 0 :=
    (Finset.mem_filter.mp (e.symm k).2).2
  have hH'_gram : H'ᵀ * H' = G_A := by
    rw [← hH_eq]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hK_sum :
        (∑ k : Fin m, H'ᵀ i k * H' k j) = ∑ x : K, H x.1 i * H x.1 j := by
      refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
      simp [H', Matrix.transpose_apply]
    have hK_filter :
        (∑ x : K, H x.1 i * H x.1 j) = ∑ k ∈ S, H k i * H k j := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach S (fun k ↦ H k i * H k j)
    rw [hK_sum, hK_filter]
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rfl
    · push Not at hk
      simp [hk i]
  let d : Fin m → ℝ := H' *ᵥ pieceVec Q
  have hd_pos (k : Fin m) : 0 < d k := by
    obtain ⟨j₀, hj₀⟩ := hH'_nz k
    have hj₀_pos : 0 < H' k j₀ := lt_of_le_of_ne (hH'_nn k j₀) hj₀.symm
    have hterm_pos : 0 < H' k j₀ * Q.pieceLen j₀ := mul_pos hj₀_pos (Q.pieceLen_pos j₀)
    have hle : H' k j₀ * Q.pieceLen j₀ ≤ ∑ j : Fin n, H' k j * Q.pieceLen j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hH'_nn k j) (Q.pieceLen_pos j).le)
        (Finset.mem_univ j₀)
    dsimp only [d]
    rw [Matrix.mulVec_apply_eq_sum]
    simp_rw [pieceVec_apply]
    exact hterm_pos.trans_le hle
  let vP : Fin m → ℝ := fun k ↦ (d k) ^ 2
  have hvP_pos (k : Fin m) : 0 < vP k := sq_pos_of_pos (hd_pos k)
  have hvP_sum : ∑ k : Fin m, vP k = 1 := by
    have hdot : (∑ k : Fin m, (d k) ^ 2) = d ⬝ᵥ d := by
      simp [dotProduct, sq]
    rw [show (∑ k : Fin m, vP k) = d ⬝ᵥ d from hdot]
    dsimp only [d]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hH'_gram,
      hG_row, dotProduct_comm]
    simpa [dotProduct, onesVec_apply, pieceVec_apply] using Q.sum_pieceLen
  let P : StrictUnitPartition m := StrictUnitPartition.ofPieceLens vP hvP_pos hvP_sum
  have hP_len (k : Fin m) : P.pieceLen k = (d k) ^ 2 :=
    StrictUnitPartition.pieceLen_ofPieceLens vP hvP_pos hvP_sum k
  let G₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun k j ↦ (d k)⁻¹ * H' k j
  have hG₁_nn (k : Fin m) (j : Fin n) : 0 ≤ G₁ k j :=
    mul_nonneg (inv_nonneg.mpr (hd_pos k).le) (hH'_nn k j)
  have hG₁_row : G₁ *ᵥ pieceVec Q = onesVec m := by
    ext k
    rw [Matrix.mulVec_apply_eq_sum, onesVec_apply]
    simp only [G₁, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    change (d k)⁻¹ * d k = 1
    exact inv_mul_cancel₀ (hd_pos k).ne'
  have hG₁_col : G₁ᵀ *ᵥ pieceVec P = onesVec n := by
    ext j
    rw [Matrix.mulVec_apply_eq_sum, onesVec_apply]
    have hterm (k : Fin m) : G₁ᵀ j k * pieceVec P k = H'ᵀ j k * d k := by
      rw [Matrix.transpose_apply, Matrix.transpose_apply, pieceVec_apply, hP_len k]
      simp only [G₁, Matrix.of_apply]
      have hdk : d k ≠ 0 := (hd_pos k).ne'
      field_simp [hdk]
    simp_rw [hterm, ← Matrix.mulVec_apply_eq_sum]
    dsimp only [d]
    rw [Matrix.mulVec_mulVec, hH'_gram, hG_row, onesVec_apply]
  obtain ⟨A₁, hA₁, hGA₁⟩ := (isDensityMatrix_iff P Q G₁).mpr ⟨hG₁_nn, hG₁_row, hG₁_col⟩
  refine ⟨m, P, A₁, hA₁, ?_⟩
  refine eq_of_densityMatrix_eq hA (isCheckerboardOn_psi hA₁) ?_
  dsimp only [G_A] at hH'_gram
  rw [densityMatrix_psi hA₁, hGA₁, ← hH'_gram]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [diagPieceMat_def, Matrix.mul_diagonal, Matrix.transpose_apply, hP_len k]
  simp only [G₁, Matrix.of_apply]
  have hdk : d k ≠ 0 := (hd_pos k).ne'
  field_simp [hdk]

/-- **Figure `\ref{fig:results}` `(P1)`**: a checkerboard copula `A` on `Q × Q` equals `A₁.psi`
for some checkerboard copula `A₁` on `P × Q` if and only if its mass matrix `M_A` and density
matrix `G_A` are completely positive. -/
theorem isCheckerboardOn_eq_psi_checkerboard_iff_cp {A : Copula} {n : ℕ}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A Q Q) :
    (∃ (m : ℕ) (P : StrictUnitPartition m) (A₁ : Copula),
        IsCheckerboardOn A₁ P Q ∧ A = A₁.psi) ↔
      (massMatrix A Q Q).IsCompletelyPositiveMatrix ∧
        (densityMatrix A Q Q).IsCompletelyPositiveMatrix := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, P, A₁, hA₁, rfl⟩
    exact ⟨massMatrix_psi_isCompletelyPositiveMatrix hA₁,
      densityMatrix_psi_isCompletelyPositiveMatrix hA₁⟩
  · rintro ⟨_, hGcp⟩
    exact exists_checkerboard_psi_of_isCompletelyPositiveMatrix hA hGcp

/-- **Figure `\ref{fig:results}` `(P1)` (arbitrary mesh on `A₁`)**: a checkerboard copula `A` on
`Q × Q` equals `A₁.psi` for some checkerboard copula `A₁` on some mesh `P × Q'` if and only if
`M_A` and `G_A` (with respect to `Q × Q`) are completely positive. -/
theorem isCheckerboardOn_eq_psi_any_checkerboard_iff_cp {A : Copula} {n : ℕ}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A Q Q) :
    (∃ (m n' : ℕ) (P : StrictUnitPartition m) (Q' : StrictUnitPartition n') (A₁ : Copula),
        IsCheckerboardOn A₁ P Q' ∧ A = A₁.psi) ↔
      (massMatrix A Q Q).IsCompletelyPositiveMatrix ∧
        (densityMatrix A Q Q).IsCompletelyPositiveMatrix := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, n', P, Q', A₁, hA₁, rfl⟩
    obtain ⟨r, V, hV_nn, hG'⟩ := Matrix.isCompletelyPositiveMatrix_iff.mp
      (densityMatrix_psi_isCompletelyPositiveMatrix hA₁)
    let B : Matrix (Fin n') (Fin n) ℝ := Matrix.of fun k i ↦
      Q'.pieceLen k * ((Q'.cellCov k (Q.pts i.succ) : ℝ) - Q'.cellCov k (Q.pts i.castSucc))
    have hB_nn (k : Fin n') (i : Fin n) : 0 ≤ B k i :=
      mul_nonneg (Q'.pieceLen_pos k).le
        (sub_nonneg.mpr (Q'.monotone_cellCov k (Q.mono (Fin.castSucc_le_succ i))))
    have hM_eq : massMatrix A₁.psi Q Q = Bᵀ * densityMatrix A₁.psi Q' Q' * B := by
      ext i j
      rw [massMatrix_apply, Copula.rectVol_def, psi_apply_of_isCheckerboardOn hA₁,
        psi_apply_of_isCheckerboardOn hA₁, psi_apply_of_isCheckerboardOn hA₁,
        psi_apply_of_isCheckerboardOn hA₁, densityMatrix_psi hA₁]
      have hfac :
          (∑ k : Fin n', ∑ l : Fin n',
            ((densityMatrix A₁ P Q')ᵀ * diagPieceMat P * densityMatrix A₁ P Q') k l *
              Q'.pieceLen k * Q'.pieceLen l *
              (Q'.cellCov k (Q.pts i.succ) : ℝ) * (Q'.cellCov l (Q.pts j.succ) : ℝ)) -
          (∑ k : Fin n', ∑ l : Fin n',
            ((densityMatrix A₁ P Q')ᵀ * diagPieceMat P * densityMatrix A₁ P Q') k l *
              Q'.pieceLen k * Q'.pieceLen l *
              (Q'.cellCov k (Q.pts i.succ) : ℝ) * (Q'.cellCov l (Q.pts j.castSucc) : ℝ)) -
          (∑ k : Fin n', ∑ l : Fin n',
            ((densityMatrix A₁ P Q')ᵀ * diagPieceMat P * densityMatrix A₁ P Q') k l *
              Q'.pieceLen k * Q'.pieceLen l *
              (Q'.cellCov k (Q.pts i.castSucc) : ℝ) * (Q'.cellCov l (Q.pts j.succ) : ℝ)) +
          (∑ k : Fin n', ∑ l : Fin n',
            ((densityMatrix A₁ P Q')ᵀ * diagPieceMat P * densityMatrix A₁ P Q') k l *
              Q'.pieceLen k * Q'.pieceLen l *
              (Q'.cellCov k (Q.pts i.castSucc) : ℝ) * (Q'.cellCov l (Q.pts j.castSucc) : ℝ)) =
          ∑ k : Fin n', ∑ l : Fin n',
            B k i *
              (((densityMatrix A₁ P Q')ᵀ * diagPieceMat P * densityMatrix A₁ P Q') k l) *
              B l j := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [B]
        rw [Matrix.of_apply, Matrix.of_apply]
        ring
      rw [hfac, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hM_cp : (massMatrix A₁.psi Q Q).IsCompletelyPositiveMatrix := by
      rw [hM_eq, hG', Matrix.isCompletelyPositiveMatrix_iff]
      refine ⟨r, Bᵀ * V, fun i s ↦ ?_, ?_⟩
      · rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by simpa using hB_nn k i) (hV_nn k s)
      · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
    have hG_cp : (densityMatrix A₁.psi Q Q).IsCompletelyPositiveMatrix := by
      obtain ⟨r', W, hW_nn, hW_eq⟩ := Matrix.isCompletelyPositiveMatrix_iff.mp hM_cp
      rw [densityMatrix_eq_diagInvPieceMat_mul_massMatrix hA, hW_eq,
        Matrix.isCompletelyPositiveMatrix_iff]
      refine ⟨r', diagInvPieceMat Q * W, fun i s ↦ ?_, ?_⟩
      · rw [diagInvPieceMat_def, Matrix.diagonal_mul]
        exact mul_nonneg (inv_nonneg.mpr (Q.pieceLen_pos i).le) (hW_nn i s)
      · rw [Matrix.transpose_mul, diagInvPieceMat_transpose]
        simp only [Matrix.mul_assoc]
    exact ⟨hM_cp, hG_cp⟩
  · rintro ⟨_, hGcp⟩
    obtain ⟨m, P, A₁, hA₁, hAA₁⟩ := exists_checkerboard_psi_of_isCompletelyPositiveMatrix hA hGcp
    exact ⟨m, n, P, Q, A₁, hA₁, hAA₁⟩

end CompletelyPositiveConverse

/-! ### 5. Symmetric Checkerboard Approximation in the Range of `Ψ` (`\ref{prop:3.6}`) -/

section CheckerboardApproximation

private def linearSecondExtensionFun (C₁ : Copula) {n : ℕ} (Q : StrictUnitPartition n)
    (t v : unitInterval) : ℝ :=
  ∑ j : Fin n, (C₁ t (Q.pts j.succ) - C₁ t (Q.pts j.castSucc)) * (Q.cellCov j v : ℝ)

private lemma isCopula_linearSecondExtensionFun (C₁ : Copula) {n : ℕ}
    (Q : StrictUnitPartition n) : IsCopula (linearSecondExtensionFun C₁ Q) := by
  rw [isCopula_iff]
  refine ⟨fun t ↦ ?_, fun v ↦ ?_, fun t ↦ ?_, fun v ↦ ?_, fun t₁ t₂ v₁ v₂ ht hv ↦ ?_⟩
  · simp [linearSecondExtensionFun]
  · simp [linearSecondExtensionFun]
  · simp only [linearSecondExtensionFun, StrictUnitPartition.cellCov_one, Icc.coe_one, mul_one]
    rw [fin_sum_sub_univ (fun q : Fin (n + 1) ↦ C₁ t (Q.pts q)), Q.pts_last_eq, Q.pts_zero_eq,
      C₁.one_right, C₁.zero_right, sub_zero]
  · simp only [linearSecondExtensionFun, C₁.one_left]
    have hlen : (∑ j : Fin n, ((Q.pts j.succ : ℝ) - Q.pts j.castSucc) * (Q.cellCov j v : ℝ)) =
        ∑ j : Fin n, Q.pieceLen j * (Q.cellCov j v : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [UnitPartition.pieceLen_apply]
    rw [hlen, Q.sum_pieceLen_mul_cellCov]
  · have hfac :
        linearSecondExtensionFun C₁ Q t₂ v₂ - linearSecondExtensionFun C₁ Q t₂ v₁ -
          linearSecondExtensionFun C₁ Q t₁ v₂ + linearSecondExtensionFun C₁ Q t₁ v₁ =
          ∑ j : Fin n,
            C₁.rectVol t₁ t₂ (Q.pts j.castSucc) (Q.pts j.succ) *
              ((Q.cellCov j v₂ : ℝ) - Q.cellCov j v₁) := by
      simp only [linearSecondExtensionFun, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Copula.rectVol_def]
      ring
    rw [hfac]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (C₁.rectVol_nonneg ht (Q.mono (Fin.castSucc_le_succ j)))
        (sub_nonneg.mpr (Q.monotone_cellCov j hv))

private lemma cdf_linearSecondExtension (C₁ : Copula) {n : ℕ} (Q : StrictUnitPartition n)
    (s : ℝ) (v : unitInterval) :
    (Copula.ofIsCopula (linearSecondExtensionFun C₁ Q)
        (isCopula_linearSecondExtensionFun C₁ Q)).cdf s (v : ℝ) =
      ∑ j : Fin n,
        (C₁.cdf s (Q.pts j.succ : ℝ) - C₁.cdf s (Q.pts j.castSucc : ℝ)) *
          (Q.cellCov j v : ℝ) := by
  rw [Copula.cdf_def, Set.projIcc_val, Copula.ofIsCopula_apply]
  dsimp only [linearSecondExtensionFun]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Copula.cdf_def, Copula.cdf_def, Set.projIcc_val, Set.projIcc_val]

private lemma firstPartial_linearSecondExtension_ae (C₁ : Copula) {n : ℕ}
    (Q : StrictUnitPartition n) (v : unitInterval) :
    ∀ᵐ t ∂volume,
      (Copula.ofIsCopula (linearSecondExtensionFun C₁ Q)
          (isCopula_linearSecondExtensionFun C₁ Q)).firstPartial t (v : ℝ) =
        ∑ j : Fin n,
          (C₁.firstPartial t (Q.pts j.succ : ℝ) -
            C₁.firstPartial t (Q.pts j.castSucc : ℝ)) * (Q.cellCov j v : ℝ) := by
  have hae : ∀ᵐ t ∂volume, ∀ q : Fin (n + 1),
      DifferentiableAt ℝ (fun s : ℝ ↦ C₁.cdf s (Q.pts q : ℝ)) t :=
    ae_all_iff.mpr fun q ↦ (monotone_cdf_left C₁ (Q.pts q : ℝ)).ae_differentiableAt
  filter_upwards [hae] with t ht
  have hfun :
      (fun s : ℝ ↦
        (Copula.ofIsCopula (linearSecondExtensionFun C₁ Q)
          (isCopula_linearSecondExtensionFun C₁ Q)).cdf s (v : ℝ)) =
      fun s ↦ ∑ j : Fin n,
        (C₁.cdf s (Q.pts j.succ : ℝ) - C₁.cdf s (Q.pts j.castSucc : ℝ)) *
          (Q.cellCov j v : ℝ) :=
    funext fun s ↦ cdf_linearSecondExtension C₁ Q s v
  have hd : HasDerivAt
      (fun s : ℝ ↦ ∑ j : Fin n,
        (C₁.cdf s (Q.pts j.succ : ℝ) - C₁.cdf s (Q.pts j.castSucc : ℝ)) *
          (Q.cellCov j v : ℝ))
      (∑ j : Fin n,
        (C₁.firstPartial t (Q.pts j.succ : ℝ) - C₁.firstPartial t (Q.pts j.castSucc : ℝ)) *
          (Q.cellCov j v : ℝ)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hj : HasDerivAt
        (fun s : ℝ ↦ C₁.cdf s (Q.pts j.succ : ℝ) - C₁.cdf s (Q.pts j.castSucc : ℝ))
        (C₁.firstPartial t (Q.pts j.succ : ℝ) - C₁.firstPartial t (Q.pts j.castSucc : ℝ)) t := by
      rw [Copula.firstPartial_apply, Copula.firstPartial_apply]
      exact (ht j.succ).hasDerivAt.sub (ht j.castSucc).hasDerivAt
    exact hj.mul_const _
  rw [Copula.firstPartial_apply, hfun]
  exact hd.deriv

/-- **Proposition `\ref{prop:3.6}`**: if `C = Ψ(C₁)` for some copula `C₁`, then for any symmetric
strict partition `Q`, the bilinear checkerboard extension of `C|_{Q × Q}` also lies in the range
of `Ψ`. -/
theorem checkerboardExtend_mem_range_psi {C C₁ : Copula} (hC : C = C₁.psi) {n : ℕ}
    (Q : StrictUnitPartition n) :
    ∃ D₁ : Copula,
      checkerboardExtend Q Q (fun i j ↦ C (Q.pts i) (Q.pts j))
        (IsDiscreteCopula.of_copula Q Q C) = D₁.psi := by
  let D₁ : Copula := Copula.ofIsCopula (linearSecondExtensionFun C₁ Q)
    (isCopula_linearSecondExtensionFun C₁ Q)
  refine ⟨D₁, ?_⟩
  ext u v
  rw [checkerboardExtend_apply, checkerboardExtendFun_def, Copula.psi_apply]
  have hae_u : ∀ᵐ t ∂volume,
      D₁.firstPartial t (u : ℝ) =
        ∑ i : Fin n,
          (C₁.firstPartial t (Q.pts i.succ : ℝ) -
            C₁.firstPartial t (Q.pts i.castSucc : ℝ)) * (Q.cellCov i u : ℝ) :=
    firstPartial_linearSecondExtension_ae C₁ Q u
  have hae_v : ∀ᵐ t ∂volume,
      D₁.firstPartial t (v : ℝ) =
        ∑ j : Fin n,
          (C₁.firstPartial t (Q.pts j.succ : ℝ) -
            C₁.firstPartial t (Q.pts j.castSucc : ℝ)) * (Q.cellCov j v : ℝ) :=
    firstPartial_linearSecondExtension_ae C₁ Q v
  have hae_prod : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      D₁.firstPartial t (u : ℝ) * D₁.firstPartial t (v : ℝ) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((C₁.firstPartial t (Q.pts i.succ : ℝ) -
              C₁.firstPartial t (Q.pts i.castSucc : ℝ)) *
            (C₁.firstPartial t (Q.pts j.succ : ℝ) -
              C₁.firstPartial t (Q.pts j.castSucc : ℝ))) *
            (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hae_u, hae_v] with t htu htv
    rw [htu, htv, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae_prod,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint_ij (i j : Fin n) : IntervalIntegrable (fun t : ℝ ↦
      ((C₁.firstPartial t (Q.pts i.succ : ℝ) - C₁.firstPartial t (Q.pts i.castSucc : ℝ)) *
        (C₁.firstPartial t (Q.pts j.succ : ℝ) - C₁.firstPartial t (Q.pts j.castSucc : ℝ))) *
        (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ)) volume 0 1 := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦
        C₁.firstPartial t (Q.pts i.succ : ℝ) * C₁.firstPartial t (Q.pts j.succ : ℝ))
        volume 0 1 := C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 _ _
    have h2 : IntervalIntegrable (fun t : ℝ ↦
        C₁.firstPartial t (Q.pts i.succ : ℝ) * C₁.firstPartial t (Q.pts j.castSucc : ℝ))
        volume 0 1 := C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 _ _
    have h3 : IntervalIntegrable (fun t : ℝ ↦
        C₁.firstPartial t (Q.pts i.castSucc : ℝ) * C₁.firstPartial t (Q.pts j.succ : ℝ))
        volume 0 1 := C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 _ _
    have h4 : IntervalIntegrable (fun t : ℝ ↦
        C₁.firstPartial t (Q.pts i.castSucc : ℝ) * C₁.firstPartial t (Q.pts j.castSucc : ℝ))
        volume 0 1 := C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 _ _
    have hexp : (fun t : ℝ ↦
        ((C₁.firstPartial t (Q.pts i.succ : ℝ) - C₁.firstPartial t (Q.pts i.castSucc : ℝ)) *
          (C₁.firstPartial t (Q.pts j.succ : ℝ) - C₁.firstPartial t (Q.pts j.castSucc : ℝ))) *
          (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ)) =
        fun t ↦
          ((C₁.firstPartial t (Q.pts i.succ : ℝ) * C₁.firstPartial t (Q.pts j.succ : ℝ) -
            C₁.firstPartial t (Q.pts i.succ : ℝ) * C₁.firstPartial t (Q.pts j.castSucc : ℝ)) -
          (C₁.firstPartial t (Q.pts i.castSucc : ℝ) * C₁.firstPartial t (Q.pts j.succ : ℝ) -
            C₁.firstPartial t (Q.pts i.castSucc : ℝ) *
              C₁.firstPartial t (Q.pts j.castSucc : ℝ))) *
            ((Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ)) := by
      ext t; ring
    rw [hexp]
    exact ((h1.sub h2).sub (h3.sub h4)).mul_const _
  have hint_i (i : Fin n) : IntervalIntegrable (fun t : ℝ ↦
      ∑ j : Fin n,
        ((C₁.firstPartial t (Q.pts i.succ : ℝ) - C₁.firstPartial t (Q.pts i.castSucc : ℝ)) *
          (C₁.firstPartial t (Q.pts j.succ : ℝ) - C₁.firstPartial t (Q.pts j.castSucc : ℝ))) *
          (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ)) volume 0 1 := by
    have heq : (fun t : ℝ ↦ ∑ j : Fin n,
        ((C₁.firstPartial t (Q.pts i.succ : ℝ) - C₁.firstPartial t (Q.pts i.castSucc : ℝ)) *
          (C₁.firstPartial t (Q.pts j.succ : ℝ) - C₁.firstPartial t (Q.pts j.castSucc : ℝ))) *
          (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ)) =
        ∑ j : Fin n, fun t : ℝ ↦
          ((C₁.firstPartial t (Q.pts i.succ : ℝ) - C₁.firstPartial t (Q.pts i.castSucc : ℝ)) *
            (C₁.firstPartial t (Q.pts j.succ : ℝ) - C₁.firstPartial t (Q.pts j.castSucc : ℝ))) *
            (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ) :=
      funext fun t ↦ by simp only [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : IntervalIntegrable (fun t : ℝ ↦
      C₁.firstPartial t (Q.pts i.succ : ℝ) * C₁.firstPartial t (Q.pts j.succ : ℝ))
      volume 0 1 := C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 _ _
  have h2 : IntervalIntegrable (fun t : ℝ ↦
      C₁.firstPartial t (Q.pts i.succ : ℝ) * C₁.firstPartial t (Q.pts j.castSucc : ℝ))
      volume 0 1 := C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 _ _
  have h3 : IntervalIntegrable (fun t : ℝ ↦
      C₁.firstPartial t (Q.pts i.castSucc : ℝ) * C₁.firstPartial t (Q.pts j.succ : ℝ))
      volume 0 1 := C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 _ _
  have h4 : IntervalIntegrable (fun t : ℝ ↦
      C₁.firstPartial t (Q.pts i.castSucc : ℝ) * C₁.firstPartial t (Q.pts j.castSucc : ℝ))
      volume 0 1 := C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 _ _
  have hexp : (fun t : ℝ ↦
      ((C₁.firstPartial t (Q.pts i.succ : ℝ) - C₁.firstPartial t (Q.pts i.castSucc : ℝ)) *
        (C₁.firstPartial t (Q.pts j.succ : ℝ) - C₁.firstPartial t (Q.pts j.castSucc : ℝ))) *
        (Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ)) =
      fun t ↦
        ((C₁.firstPartial t (Q.pts i.succ : ℝ) * C₁.firstPartial t (Q.pts j.succ : ℝ) -
          C₁.firstPartial t (Q.pts i.succ : ℝ) * C₁.firstPartial t (Q.pts j.castSucc : ℝ)) -
        (C₁.firstPartial t (Q.pts i.castSucc : ℝ) * C₁.firstPartial t (Q.pts j.succ : ℝ) -
          C₁.firstPartial t (Q.pts i.castSucc : ℝ) * C₁.firstPartial t (Q.pts j.castSucc : ℝ))) *
          ((Q.cellCov i u : ℝ) * (Q.cellCov j v : ℝ)) := by
    ext t; ring
  rw [hexp, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (h1.sub h2) (h3.sub h4),
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_sub h3 h4,
    ← C₁.psi_apply, ← C₁.psi_apply, ← C₁.psi_apply, ← C₁.psi_apply, ← hC,
    discreteCellMass_def]
  ring

/-- Corollary of Proposition `\ref{prop:3.6}`: any checkerboard copula `A` on a symmetric mesh
`Q × Q` that agrees at the mesh points `Q × Q` with a copula `C = Ψ(C₁)` also lies in the range
of `Ψ`. -/
theorem exists_psi_of_isCheckerboardOn_eq_pts {A C C₁ : Copula} (hC : C = C₁.psi) {n : ℕ}
    {Q : StrictUnitPartition n} (hA : IsCheckerboardOn A Q Q)
    (hpts : ∀ i j : Fin (n + 1), A (Q.pts i) (Q.pts j) = C (Q.pts i) (Q.pts j)) :
    ∃ D₁ : Copula, A = D₁.psi := by
  have hAeq :
      A = checkerboardExtend Q Q (fun i j ↦ C (Q.pts i) (Q.pts j))
        (IsDiscreteCopula.of_copula Q Q C) := by
    ext u v
    rw [hA.apply_eq_sum, checkerboardExtend_apply, checkerboardExtendFun_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Copula.rectVol_def, discreteCellMass_def, hpts i.succ j.succ, hpts i.succ j.castSucc,
      hpts i.castSucc j.succ, hpts i.castSucc j.castSucc]
  rw [hAeq]
  exact checkerboardExtend_mem_range_psi hC Q

end CheckerboardApproximation

end Papers.arxiv_2610_13846
